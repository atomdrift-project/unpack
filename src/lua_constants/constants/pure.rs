//! Pure helper functions run at fold time: a function whose body only
//! computes on its arguments and constants is evaluated, statement by
//! statement, with loops unrolled up to `MAX_LOOP`.

use super::{
    BlockTrace, Env, Flow, Folder, Key, MAX_DEPTH, MAX_LOOP, MAX_TABLE, Value, child, children,
    number, replace_aliases, text, truth,
};
use std::collections::BTreeSet;
use std::rc::Rc;
use tree_sitter::Node;

impl Folder<'_> {
    pub(super) fn helper<'t>(
        &mut self,
        f: Node<'t>,
        args: &[Value<'t>],
        outer: &Env<'t>,
        depth: usize,
    ) -> Value<'t> {
        if depth > MAX_DEPTH {
            return Value::Unknown;
        }
        let Some(body) = f.child_by_field_name("body") else {
            return Value::Unknown;
        };
        // No calls, closures, conditionals or mutation through captured tables.
        // This recognises literal permutation/join and array lookup helpers.
        if !pure_shape(body, f.child_by_field_name("parameters"), self.source) {
            return Value::Unknown;
        }
        let mut env = outer.clone();
        let Some(params) = f.child_by_field_name("parameters") else {
            return Value::Unknown;
        };
        for (i, p) in children(params).into_iter().enumerate() {
            env.insert(
                text(p, self.source).to_string(),
                args.get(i).cloned().unwrap_or(Value::Nil),
            );
        }
        let inserted_mark = self.pure_inserted.len();
        let flow = self.pure_block(body, &mut env, depth);
        self.pure_inserted.truncate(inserted_mark);
        match flow {
            Some(Flow::Return(v)) => v,
            _ => Value::Unknown,
        }
    }
    pub(super) fn pure_block<'t>(
        &mut self,
        n: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
    ) -> Option<Flow<'t>> {
        self.pure_block_cursor(n, env, depth)
    }
    pub(super) fn scoped<'t>(
        &mut self,
        body: Node<'t>,
        env: &mut Env<'t>,
        bindings: &[(&str, Value<'t>)],
        depth: usize,
    ) -> Option<Flow<'t>> {
        let hidden = collect_body_locals(body, self.source);
        self.scoped_run(ScopeBody::Node(body), &hidden, env, bindings, depth)
    }

    fn scoped_prepared<'t>(
        &mut self,
        statements: &[Node<'t>],
        body_hidden: &[&str],
        env: &mut Env<'t>,
        bindings: &[(&str, Value<'t>)],
        depth: usize,
    ) -> Option<Flow<'t>> {
        self.scoped_run(
            ScopeBody::Slice(statements),
            body_hidden,
            env,
            bindings,
            depth,
        )
    }

    fn scoped_run<'t>(
        &mut self,
        body: ScopeBody<'_, 't>,
        body_hidden: &[&str],
        env: &mut Env<'t>,
        bindings: &[(&str, Value<'t>)],
        depth: usize,
    ) -> Option<Flow<'t>> {
        // When a shadowed name currently holds a table or closure capturing a
        // table, `replace_aliases` on another alias inside the block must also
        // update that outer binding after exit; fall back to snapshot cloning.
        let shadows_aliased = bindings.iter().any(|(name, _)| {
            matches!(
                env.get(*name),
                Some(Value::Table(_) | Value::Function(_, _))
            )
        }) || body_hidden.iter().any(|name| {
            matches!(
                env.get(*name),
                Some(Value::Table(_) | Value::Function(_, _))
            )
        });
        if shadows_aliased {
            return self.scoped_cloned(body, body_hidden, env, bindings, depth);
        }

        let inserted_mark = self.pure_inserted.len();
        let mut saved: Vec<(String, Option<Value<'t>>)> = Vec::new();
        for (name, value) in bindings {
            if let Some(slot) = env.get_mut(*name) {
                let old = std::mem::replace(slot, value.clone());
                saved.push(((*name).to_owned(), Some(old)));
            } else {
                env.insert((*name).to_owned(), value.clone());
                saved.push(((*name).to_owned(), None));
            }
        }
        for &name in body_hidden {
            if !bindings.iter().any(|(b, _)| *b == name) {
                saved.push((name.to_owned(), env.get(name).cloned()));
            }
        }
        let result = match body {
            ScopeBody::Node(node) => self.pure_block_cursor(node, env, depth + 1),
            ScopeBody::Slice(stmts) => self.pure_statements(stmts, env, depth + 1),
        };
        let Some(flow) = result else {
            self.pure_inserted.truncate(inserted_mark);
            return None;
        };
        while self.pure_inserted.len() > inserted_mark {
            if let Some(key) = self.pure_inserted.pop() {
                env.remove(&key);
            }
        }
        for (name, old) in saved.into_iter().rev() {
            match old {
                Some(value) => {
                    env.insert(name, value);
                }
                None => {
                    env.remove(&name);
                }
            }
        }
        Some(flow)
    }

    fn scoped_cloned<'t>(
        &mut self,
        body: ScopeBody<'_, 't>,
        body_hidden: &[&str],
        env: &mut Env<'t>,
        bindings: &[(&str, Value<'t>)],
        depth: usize,
    ) -> Option<Flow<'t>> {
        let mut local = env.clone();
        for (name, value) in bindings {
            local.insert((*name).to_owned(), value.clone());
        }
        let inserted_mark = self.pure_inserted.len();
        let result = match body {
            ScopeBody::Node(node) => self.pure_block_cursor(node, &mut local, depth + 1),
            ScopeBody::Slice(stmts) => self.pure_statements(stmts, &mut local, depth + 1),
        };
        self.pure_inserted.truncate(inserted_mark);
        let flow = result?;
        let is_hidden =
            |name: &str| body_hidden.contains(&name) || bindings.iter().any(|(b, _)| *b == name);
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
            replace_aliases(env, &old, &new);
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
    pub(super) fn pure_if<'t>(
        &mut self,
        st: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
        trace: &mut BlockTrace,
    ) -> Option<Flow<'t>> {
        let condition = self.eval(
            st.child_by_field_name("condition")?,
            env,
            depth + 1,
            true,
            trace,
        );
        if truth(&condition)? {
            return match st.child_by_field_name("consequence") {
                Some(body) => self.scoped(body, env, &[], depth + 1),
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
    pub(super) fn pure_for<'t>(
        &mut self,
        st: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
        trace: &mut BlockTrace,
    ) -> Option<Flow<'t>> {
        let cl = st.child_by_field_name("clause")?;
        let body = st.child_by_field_name("body")?;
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
            let (body_stmts, body_hidden) = prepare_scope(body, self.source);
            let mut count = 0;
            while if step > 0. { x <= end } else { x >= end } {
                count += 1;
                if count > MAX_LOOP {
                    return None;
                }
                match self.scoped_prepared(
                    &body_stmts,
                    &body_hidden,
                    env,
                    &[(name, Value::Number(x))],
                    depth + 1,
                )? {
                    Flow::Continue => (),
                    Flow::Break => break,
                    f @ Flow::Return(_) => return Some(f),
                }
                x += step;
            }
        } else {
            let expr = child(cl, "expression_list")?;
            let args = children(expr);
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
            if !matches!(name,Value::Native(ref n) if n=="ipairs") {
                return None;
            }
            let args = children(call.child_by_field_name("arguments")?);
            let [table_arg] = args.as_slice() else {
                return None;
            };
            let Value::Table(table) = self.eval(*table_arg, env, depth + 1, true, trace) else {
                return None;
            };
            let var_list = child(cl, "variable_list")?;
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
            let (body_stmts, body_hidden) = prepare_scope(body, self.source);
            for i in 1..=MAX_LOOP {
                let Ok(index) = i64::try_from(i) else {
                    break;
                };
                let Some(value) = table.get(&Key::Number(index)) else {
                    break;
                };
                let flow = if let Some(second_name) = second_name {
                    self.scoped_prepared(
                        &body_stmts,
                        &body_hidden,
                        env,
                        &[
                            (first_name, Value::Number(i as f64)),
                            (second_name, value.clone()),
                        ],
                        depth + 1,
                    )?
                } else {
                    self.scoped_prepared(
                        &body_stmts,
                        &body_hidden,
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
    pub(super) fn pure_statements<'t>(
        &mut self,
        statements: &[Node<'t>],
        env: &mut Env<'t>,
        depth: usize,
    ) -> Option<Flow<'t>> {
        let mut trace = BlockTrace::default();
        for &st in statements {
            let flow = self.pure_statement(st, env, depth, &mut trace)?;
            if !matches!(flow, Flow::Continue) {
                return Some(flow);
            }
        }
        Some(Flow::Continue)
    }

    fn pure_block_cursor<'t>(
        &mut self,
        body: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
    ) -> Option<Flow<'t>> {
        let mut trace = BlockTrace::default();
        let mut cursor = body.walk();
        for st in body.named_children(&mut cursor) {
            let flow = self.pure_statement(st, env, depth, &mut trace)?;
            if !matches!(flow, Flow::Continue) {
                return Some(flow);
            }
        }
        Some(Flow::Continue)
    }

    fn pure_statement<'t>(
        &mut self,
        st: Node<'t>,
        env: &mut Env<'t>,
        depth: usize,
        trace: &mut BlockTrace,
    ) -> Option<Flow<'t>> {
        if !self.budget(depth) {
            return None;
        }
        let flow = match st.kind() {
            "comment" | "empty_statement" => Flow::Continue,
            "variable_declaration" => {
                if let Some(a) = child(st, "assignment_statement") {
                    if !self.assign(a, env, depth + 1, true, trace) {
                        return None;
                    }
                } else if let Some(vars) = child(st, "variable_list") {
                    let mut vc = vars.walk();
                    for v in vars.named_children(&mut vc) {
                        let name = text(v, self.source);
                        if let Some(slot) = env.get_mut(name) {
                            *slot = Value::Nil;
                        } else {
                            let owned = name.to_owned();
                            self.pure_inserted.push(owned.clone());
                            env.insert(owned, Value::Nil);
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
                let v = child(st, "expression_list")
                    .and_then(|e| children(e).first().copied())
                    .map_or(Value::Nil, |e| self.eval(e, env, depth + 1, true, trace));
                if matches!(v, Value::Unknown) {
                    return None;
                }
                Flow::Return(v)
            }
            "break_statement" => Flow::Break,
            "do_statement" | "else_statement" => {
                self.scoped(st.child_by_field_name("body")?, env, &[], depth + 1)?
            }
            "if_statement" | "elseif_statement" => self.pure_if(st, env, depth, trace)?,
            "while_statement" => {
                let cond_node = st.child_by_field_name("condition")?;
                let body_node = st.child_by_field_name("body")?;
                let (body_stmts, body_hidden) = prepare_scope(body_node, self.source);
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
                    match self.scoped_prepared(&body_stmts, &body_hidden, env, &[], depth + 1)? {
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
                if !matches!(name,Value::Native(ref n) if n=="table.insert") {
                    return None;
                }
                let args: Vec<_> = children(st.child_by_field_name("arguments")?)
                    .iter()
                    .map(|n| self.eval(*n, env, depth + 1, true, trace))
                    .collect();
                let [Value::Table(table), value] = args.as_slice() else {
                    return None;
                };
                if matches!(value, Value::Unknown) || table.len() >= MAX_TABLE {
                    return None;
                }
                let mut updated = (**table).clone();
                let index = i64::try_from(updated.sequence_len() + 1).ok()?;
                updated.insert(Key::Number(index), value.clone());
                replace_aliases(env, table, &Rc::new(updated));
                Flow::Continue
            }
            _ => {
                return None;
            }
        };
        Some(flow)
    }
}

#[derive(Clone, Copy)]
enum ScopeBody<'a, 't> {
    Node(Node<'t>),
    Slice(&'a [Node<'t>]),
}

fn collect_body_locals<'s>(body: Node<'_>, source: &'s str) -> Vec<&'s str> {
    let mut hidden = Vec::new();
    let mut cursor = body.walk();
    for st in body.named_children(&mut cursor) {
        if st.kind() == "variable_declaration" {
            let vars = child(st, "assignment_statement")
                .and_then(|a| child(a, "variable_list"))
                .or_else(|| child(st, "variable_list"));
            if let Some(vars) = vars {
                let mut vc = vars.walk();
                for v in vars.named_children(&mut vc) {
                    let name = text(v, source);
                    if !hidden.contains(&name) {
                        hidden.push(name);
                    }
                }
            }
        }
    }
    hidden
}

fn prepare_scope<'t, 's>(body: Node<'t>, source: &'s str) -> (Vec<Node<'t>>, Vec<&'s str>) {
    let statements = children(body);
    let mut hidden = Vec::new();
    for &st in &statements {
        if st.kind() == "variable_declaration" {
            let vars = child(st, "assignment_statement")
                .and_then(|a| child(a, "variable_list"))
                .or_else(|| child(st, "variable_list"));
            if let Some(vars) = vars {
                let mut vc = vars.walk();
                for v in vars.named_children(&mut vc) {
                    let name = text(v, source);
                    if !hidden.contains(&name) {
                        hidden.push(name);
                    }
                }
            }
        }
    }
    (statements, hidden)
}

pub(super) fn pure_shape(n: Node<'_>, params: Option<Node<'_>>, source: &str) -> bool {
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
            let vars = child(node, "assignment_statement")
                .and_then(|a| child(a, "variable_list"))
                .or_else(|| child(node, "variable_list"));
            locals.extend(
                vars.map(children)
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
