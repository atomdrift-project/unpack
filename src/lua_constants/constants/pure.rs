//! Pure helper functions run at fold time: a function whose body only
//! computes on its arguments and constants is evaluated, statement by
//! statement, with loops unrolled up to `MAX_LOOP`.

use super::{
    BlockTrace, Env, Flow, Folder, ITEMS_PER_STEP, Key, MAX_DEPTH, MAX_LOOP, MAX_TABLE,
    SCANNED_PER_STEP, Scope, Value, child, children, number, replace_aliases, text, truth,
};
use std::collections::BTreeSet;
use std::rc::Rc;
use tree_sitter::Node;

impl<'s> Folder<'s> {
    pub(super) fn helper(
        &mut self,
        f: Node<'s>,
        args: &[Value<'s>],
        outer: &Env<'s>,
        depth: usize,
    ) -> Value<'s> {
        if depth > MAX_DEPTH {
            return Value::Unknown;
        }
        let Some(body) = f.child_by_field_name("body") else {
            return Value::Unknown;
        };
        // No calls, closures, conditionals or mutation through captured tables.
        // This recognises literal permutation/join and array lookup helpers.
        self.charge(f.named_child_count() / ITEMS_PER_STEP);
        let source = self.source;
        let pure = *self
            .pure_shapes
            .entry(f.id())
            .or_insert_with(|| pure_shape(body, f.child_by_field_name("parameters"), source));
        if !pure {
            return Value::Unknown;
        }
        let mut env = self.snapshot(outer);
        let Some(params) = f.child_by_field_name("parameters") else {
            return Value::Unknown;
        };
        for (i, p) in self.children(params).into_iter().enumerate() {
            env.insert(
                text(p, self.source),
                args.get(i).cloned().unwrap_or(Value::Nil),
            );
        }
        let inserted_mark = self.pure_inserted.len();
        let scope = self.scope(body);
        let flow = self.pure_statements(&scope.statements, &mut env, depth);
        self.pure_inserted.truncate(inserted_mark);
        match flow {
            Some(Flow::Return(v)) => v,
            _ => Value::Unknown,
        }
    }
    /// The statements and locals of block `body`, read once.
    fn scope(&mut self, body: Node<'s>) -> Rc<Scope<'s>> {
        if let Some(known) = self.scopes.get(&body.id()) {
            return Rc::clone(known);
        }
        let statements = self.children(body);
        let mut locals = Vec::new();
        for &st in &statements {
            if st.kind() == "variable_declaration"
                && let Some(vars) = declared(st)
            {
                locals.extend(children(vars).into_iter().map(|v| text(v, self.source)));
            }
        }
        locals.sort_unstable();
        locals.dedup();
        let scope = Rc::new(Scope { statements, locals });
        self.scopes.insert(body.id(), Rc::clone(&scope));
        scope
    }
    /// Run block `scope` with `bindings` added, then restore the names it
    /// declared.
    fn scoped(
        &mut self,
        scope: &Scope<'s>,
        env: &mut Env<'s>,
        bindings: &[(&'s str, Value<'s>)],
        depth: usize,
    ) -> Option<Flow<'s>> {
        self.charge(scope.locals.len() / ITEMS_PER_STEP);
        // When a shadowed name currently holds a table or closure capturing a
        // table, `replace_aliases` on another alias inside the block must also
        // update that outer binding after exit; fall back to snapshot cloning.
        let shadows_aliased = bindings.iter().any(|(name, _)| {
            matches!(
                env.get(*name),
                Some(Value::Table(_) | Value::Function(_, _))
            )
        }) || scope.locals.iter().any(|name| {
            matches!(
                env.get(*name),
                Some(Value::Table(_) | Value::Function(_, _))
            )
        });
        if shadows_aliased {
            return self.scoped_cloned(scope, env, bindings, depth);
        }

        let inserted_mark = self.pure_inserted.len();
        let mut saved: Vec<(&str, Option<Value<'s>>)> = Vec::new();
        for (name, value) in bindings {
            saved.push((*name, env.insert(name, value.clone())));
        }
        for &name in &scope.locals {
            if !bindings.iter().any(|(b, _)| *b == name) {
                saved.push((name, env.get(name).cloned()));
            }
        }
        let result = self.pure_statements(&scope.statements, env, depth + 1);
        let Some(flow) = result else {
            self.pure_inserted.truncate(inserted_mark);
            return None;
        };
        while self.pure_inserted.len() > inserted_mark {
            if let Some(key) = self.pure_inserted.pop() {
                env.remove(key);
            }
        }
        for (name, old) in saved.into_iter().rev() {
            match old {
                Some(value) => {
                    env.insert(name, value);
                }
                None => {
                    env.remove(name);
                }
            }
        }
        Some(flow)
    }

    fn scoped_cloned(
        &mut self,
        scope: &Scope<'s>,
        env: &mut Env<'s>,
        bindings: &[(&'s str, Value<'s>)],
        depth: usize,
    ) -> Option<Flow<'s>> {
        let mut local = self.snapshot(env);
        for (name, value) in bindings {
            local.insert(name, value.clone());
        }
        let inserted_mark = self.pure_inserted.len();
        let result = self.pure_statements(&scope.statements, &mut local, depth + 1);
        self.pure_inserted.truncate(inserted_mark);
        let flow = result?;
        let is_hidden = |name: &str| {
            scope.locals.binary_search(&name).is_ok() || bindings.iter().any(|(b, _)| *b == name)
        };
        // Carry table mutations through aliases even when the loop iterator
        // shadows one alias. Branch snapshots retain their own old Rc values.
        let mut changed = Vec::new();
        for (name, old) in env.iter() {
            if let Value::Table(old) = old
                && !is_hidden(name)
                && let Some(Value::Table(new)) = local.get(name)
                && !Rc::ptr_eq(old, new)
            {
                changed.push((Rc::clone(old), Rc::clone(new)));
            }
        }
        for (old, new) in changed {
            let scanned = replace_aliases(env, &old, &Value::Table(new));
            self.charge(scanned / SCANNED_PER_STEP);
        }
        for (name, value) in env.iter_mut() {
            if !is_hidden(name)
                && let Some(updated) = local.remove(name)
            {
                *value = updated;
            }
        }
        Some(flow)
    }
    /// The branch an `if` or `elseif` takes, run to completion.
    pub(super) fn pure_if(
        &mut self,
        st: Node<'s>,
        env: &mut Env<'s>,
        depth: usize,
        trace: &mut BlockTrace,
    ) -> Option<Flow<'s>> {
        let condition = self.eval(
            st.child_by_field_name("condition")?,
            env,
            depth + 1,
            true,
            trace,
        );
        if truth(&condition)? {
            return match st.child_by_field_name("consequence") {
                Some(body) => {
                    let scope = self.scope(body);
                    self.scoped(&scope, env, &[], depth + 1)
                }
                None => Some(Flow::Continue),
            };
        }
        let mut cursor = st.walk();
        for alt in st.named_children(&mut cursor) {
            match alt.kind() {
                "else_statement" => return self.pure_statements(&[alt], env, depth + 1),
                "elseif_statement" => {
                    let c = self.eval(
                        alt.child_by_field_name("condition")?,
                        env,
                        depth + 1,
                        true,
                        trace,
                    );
                    if truth(&c)? {
                        return self.pure_statements(&[alt], env, depth + 1);
                    }
                }
                _ => {}
            }
        }
        Some(Flow::Continue)
    }
    /// A numeric `for`, or a `for` over `ipairs(t)`, unrolled up to `MAX_LOOP`
    /// iterations.
    pub(super) fn pure_for(
        &mut self,
        st: Node<'s>,
        env: &mut Env<'s>,
        depth: usize,
        trace: &mut BlockTrace,
    ) -> Option<Flow<'s>> {
        let cl = st.child_by_field_name("clause")?;
        let body = st.child_by_field_name("body")?;
        self.charge(cl.named_child_count() / ITEMS_PER_STEP);
        if cl.kind() == "for_numeric_clause" {
            let start = self.eval(
                cl.child_by_field_name("start")?,
                env,
                depth + 1,
                true,
                trace,
            );
            let end = self.eval(cl.child_by_field_name("end")?, env, depth + 1, true, trace);
            let step = cl
                .child_by_field_name("step")
                .map_or(Value::Number(1.), |n| {
                    self.eval(n, env, depth + 1, true, trace)
                });
            let (mut x, end, step) = (number(&start)?, number(&end)?, number(&step)?);
            if step == 0. || (end - x).abs() / step.abs() > MAX_LOOP as f64 {
                return None;
            }
            let name = text(cl.child_by_field_name("name")?, self.source);
            let scope = self.scope(body);
            let mut count = 0;
            while if step > 0. { x <= end } else { x >= end } {
                count += 1;
                if count > MAX_LOOP {
                    return None;
                }
                match self.scoped(&scope, env, &[(name, Value::Number(x))], depth + 1)? {
                    Flow::Continue => (),
                    Flow::Break => break,
                    f @ Flow::Return(_) => return Some(f),
                }
                x += step;
            }
        } else {
            let expr = self.child(cl, "expression_list")?;
            let args = self.children(expr);
            let [call] = args.as_slice() else {
                return None;
            };
            if call.kind() != "function_call" {
                return None;
            }
            let call = *call;
            let name = self.eval(
                call.child_by_field_name("name")?,
                env,
                depth + 1,
                true,
                trace,
            );
            if !matches!(name,Value::Native(ref n) if &**n=="ipairs") {
                return None;
            }
            let args = self.children(call.child_by_field_name("arguments")?);
            let [table_arg] = args.as_slice() else {
                return None;
            };
            let Value::Table(table) = self.eval(*table_arg, env, depth + 1, true, trace) else {
                return None;
            };
            let var_list = self.child(cl, "variable_list")?;
            let mut vc = var_list.walk();
            let names: Vec<&str> = var_list
                .named_children(&mut vc)
                .map(|n| text(n, self.source))
                .collect();
            let (first_name, second_name) = match names.as_slice() {
                [first] => (*first, None),
                [first, second] => (*first, Some(*second)),
                _ => return None,
            };
            let scope = self.scope(body);
            for i in 1..=MAX_LOOP {
                let Ok(index) = i64::try_from(i) else {
                    break;
                };
                let Some(value) = table.get(&Key::Number(index)) else {
                    break;
                };
                let flow = if let Some(second_name) = second_name {
                    self.scoped(
                        &scope,
                        env,
                        &[
                            (first_name, Value::Number(i as f64)),
                            (second_name, value.clone()),
                        ],
                        depth + 1,
                    )?
                } else {
                    self.scoped(
                        &scope,
                        env,
                        &[(first_name, Value::Number(i as f64))],
                        depth + 1,
                    )?
                };
                match flow {
                    Flow::Continue => (),
                    Flow::Break => break,
                    f @ Flow::Return(_) => return Some(f),
                }
            }
        }
        Some(Flow::Continue)
    }
    pub(super) fn pure_statements(
        &mut self,
        statements: &[Node<'s>],
        env: &mut Env<'s>,
        depth: usize,
    ) -> Option<Flow<'s>> {
        let mut trace = BlockTrace::default();
        for &st in statements {
            let flow = self.pure_statement(st, env, depth, &mut trace)?;
            if !matches!(flow, Flow::Continue) {
                return Some(flow);
            }
        }
        Some(Flow::Continue)
    }

    fn pure_statement(
        &mut self,
        st: Node<'s>,
        env: &mut Env<'s>,
        depth: usize,
        trace: &mut BlockTrace,
    ) -> Option<Flow<'s>> {
        if !self.budget(depth) {
            return None;
        }
        self.charge(st.named_child_count() / ITEMS_PER_STEP);
        let flow = match st.kind() {
            "comment" | "empty_statement" => Flow::Continue,
            "variable_declaration" => {
                if let Some(a) = self.child(st, "assignment_statement") {
                    if !self.assign(a, env, depth + 1, true, trace) {
                        return None;
                    }
                } else if let Some(vars) = self.child(st, "variable_list") {
                    for v in self.children(vars) {
                        let name = text(v, self.source);
                        if let Some(slot) = env.get_mut(name) {
                            *slot = Value::Nil;
                        } else {
                            self.pure_inserted.push(name);
                            env.insert(name, Value::Nil);
                        }
                    }
                }
                Flow::Continue
            }
            "assignment_statement" => {
                if !self.assign(st, env, depth + 1, true, trace) {
                    return None;
                }
                Flow::Continue
            }
            "return_statement" => {
                let v = self
                    .child(st, "expression_list")
                    .and_then(|e| self.children(e).first().copied())
                    .map_or(Value::Nil, |e| self.eval(e, env, depth + 1, true, trace));
                if matches!(v, Value::Unknown) {
                    return None;
                }
                Flow::Return(v)
            }
            "break_statement" => Flow::Break,
            "do_statement" | "else_statement" => {
                let scope = self.scope(st.child_by_field_name("body")?);
                self.scoped(&scope, env, &[], depth + 1)?
            }
            "if_statement" | "elseif_statement" => self.pure_if(st, env, depth, trace)?,
            "while_statement" => {
                let cond_node = st.child_by_field_name("condition")?;
                let body_node = st.child_by_field_name("body")?;
                let scope = self.scope(body_node);
                let mut count = 0;
                loop {
                    let c = self.eval(cond_node, env, depth + 1, true, trace);
                    if !truth(&c)? {
                        break;
                    }
                    count += 1;
                    if count > MAX_LOOP {
                        return None;
                    }
                    match self.scoped(&scope, env, &[], depth + 1)? {
                        Flow::Continue => (),
                        Flow::Break => break,
                        f @ Flow::Return(_) => return Some(f),
                    }
                }
                Flow::Continue
            }
            "for_statement" => self.pure_for(st, env, depth, trace)?,
            "function_call" => {
                let name = self.eval(st.child_by_field_name("name")?, env, depth + 1, true, trace);
                if !matches!(name,Value::Native(ref n) if &**n=="table.insert") {
                    return None;
                }
                let nodes = self.children(st.child_by_field_name("arguments")?);
                let args: Vec<_> = nodes
                    .iter()
                    .map(|n| self.eval(*n, env, depth + 1, true, trace))
                    .collect();
                let (Ok([Value::Table(table), value]), Some(target)) =
                    (<[_; 2]>::try_from(args), nodes.first())
                else {
                    return None;
                };
                if matches!(value, Value::Unknown) || table.len() >= MAX_TABLE {
                    return None;
                }
                let index = i64::try_from(table.sequence_len() + 1).ok()?;
                // An expression is never a bound name, so it takes the copy.
                self.write_table(env, text(*target, self.source), table, |table| {
                    table.insert(Key::Number(index), value);
                });
                Flow::Continue
            }
            _ => {
                return None;
            }
        };
        Some(flow)
    }
}

/// The variable list of declaration `st`.
fn declared(st: Node<'_>) -> Option<Node<'_>> {
    child(st, "assignment_statement")
        .and_then(|a| child(a, "variable_list"))
        .or_else(|| child(st, "variable_list"))
}

fn pure_shape(n: Node<'_>, params: Option<Node<'_>>, source: &str) -> bool {
    let mut locals: BTreeSet<String> = params
        .map(children)
        .unwrap_or_default()
        .iter()
        .map(|n| text(*n, source).to_owned())
        .collect();
    let mut declarations = vec![n];
    let mut visited = 0;
    while let Some(node) = declarations.pop() {
        visited += 1;
        if visited > 2000 {
            return false;
        }
        if node.kind() == "variable_declaration" {
            locals.extend(
                declared(node)
                    .map(children)
                    .unwrap_or_default()
                    .iter()
                    .map(|v| text(*v, source).to_owned()),
            );
        }
        if node.kind() == "for_numeric_clause"
            && let Some(v) = node.child_by_field_name("name")
        {
            locals.insert(text(v, source).to_owned());
        }
        declarations.extend(children(node));
        if declarations.len() > 2000 {
            return false;
        }
    }
    let mut stack = vec![n];
    let mut count = 0;
    while let Some(n) = stack.pop() {
        count += 1;
        if count > 2000 {
            return false;
        }
        if matches!(
            n.kind(),
            "function_call"
                | "function_definition"
                | "function_declaration"
                | "if_statement"
                | "while_statement"
                | "do_statement"
                | "goto_statement"
        ) {
            return false;
        }
        if n.kind() == "assignment_statement"
            && let Some(vars) = child(n, "variable_list")
            && children(vars)
                .iter()
                .any(|n| n.kind() != "identifier" || !locals.contains(text(*n, source)))
        {
            return false;
        }
        stack.extend(children(n));
    }
    true
}
