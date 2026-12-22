//! Reduce a proved literal-table rotation and its read-only lookup aliases.
//! This only emits source; it never invokes JavaScript, network or process APIs.
use super::{
    HashMap, MAX_NODES, MAX_OUTPUT, Node, children, literal, matches, nodes, number, raw,
    signature_with_globals, unwrap,
};
use std::collections::HashSet;

/// Largest source reduced; inlining may grow it to twice this.
const MAX_SOURCE: usize = 128 * 1024;

/// An error-free JavaScript syntax tree for `source`.
fn parse(source: &str) -> Option<tree_sitter::Tree> {
    crate::script::javascript(source).filter(|tree| !tree.root_node().has_error())
}
fn name(n: Node<'_>, source: &str) -> Option<String> {
    (n.kind() == "identifier").then(|| raw(n, source).map(str::to_owned))?
}
fn field<'a>(n: Node<'a>, key: &str) -> Option<Node<'a>> {
    n.child_by_field_name(key)
}
fn expression(n: Node<'_>) -> Option<Node<'_>> {
    children(n).first().copied().and_then(unwrap)
}
fn call(n: Node<'_>) -> Option<(Node<'_>, Vec<Node<'_>>)> {
    let n = unwrap(n)?;
    (n.kind() == "call_expression").then_some((
        unwrap(field(n, "function")?)?,
        children(field(n, "arguments")?),
    ))
}
fn edits(source: &str, mut replacements: Vec<(std::ops::Range<usize>, String)>) -> Option<String> {
    if replacements.is_empty() {
        return None;
    }
    replacements.sort_by_key(|r| r.0.start);
    let mut end = 0;
    let mut out = String::new();
    for (range, value) in replacements {
        if range.start < end {
            continue;
        }
        out.push_str(source.get(end..range.start)?);
        out.push_str(&value);
        end = range.end;
        if out.len() > MAX_OUTPUT {
            return None;
        }
    }
    out.push_str(source.get(end..)?);
    (out.len() <= MAX_OUTPUT).then_some(out)
}
/// Each node's parent and innermost enclosing function, read once from a
/// source-order node list. `Node::parent` walks down from the root on every
/// call, so asking it per node costs the tree's depth each time.
struct Index<'a> {
    parent: HashMap<usize, Node<'a>>,
    scope: HashMap<usize, usize>,
}
fn is_function(n: Node<'_>) -> bool {
    matches!(
        n.kind(),
        "function_declaration" | "function_expression" | "arrow_function" | "generator_function"
    )
}
impl<'a> Index<'a> {
    fn new(all: &[Node<'a>]) -> Self {
        let mut index = Self {
            parent: HashMap::new(),
            scope: HashMap::new(),
        };
        for &n in all {
            let scope = if is_function(n) {
                n.id()
            } else {
                index.scope(n)
            };
            for child in children(n) {
                index.parent.insert(child.id(), n);
                index.scope.insert(child.id(), scope);
            }
        }
        index
    }
    fn parent(&self, n: Node<'_>) -> Option<Node<'a>> {
        self.parent.get(&n.id()).copied()
    }
    /// The id of the innermost function enclosing `n`, or of the root.
    fn scope(&self, n: Node<'_>) -> usize {
        self.scope.get(&n.id()).copied().unwrap_or(n.id())
    }
}

/// Only complete one-return helpers, immutable and without shadowed free names.
/// Each parameter occurs once, in argument order, so evaluation is preserved.
fn inline_helpers(source: &str) -> Option<String> {
    let tree = parse(source)?;
    let all = nodes(tree.root_node())?;
    let index = Index::new(&all);
    let mut functions = HashMap::new();
    let mut blocked = HashSet::new();
    let mut local_names = HashSet::new();
    for n in &all {
        match n.kind() {
            "function_declaration" => {
                let id = name(field(*n, "name")?, source)?;
                if index.scope(*n) == tree.root_node().id() {
                    if functions.insert(id.clone(), *n).is_some() {
                        blocked.insert(id);
                    }
                } else {
                    local_names.insert(id);
                }
            }
            "variable_declarator" => {
                if let Some(id) = field(*n, "name").and_then(|n| name(n, source)) {
                    local_names.insert(id);
                }
            }
            "assignment_expression" | "augmented_assignment_expression" | "update_expression" => {
                if let Some(id) = field(*n, "left")
                    .or_else(|| field(*n, "argument"))
                    .and_then(|n| name(n, source))
                {
                    blocked.insert(id);
                }
            }
            "formal_parameters" => {
                local_names.extend(children(*n).into_iter().filter_map(|p| name(p, source)));
            }
            _ => {}
        }
    }
    let mut helpers = HashMap::new();
    for (id, n) in functions {
        if blocked.contains(&id) || local_names.contains(&id) {
            continue;
        }
        let parameters = children(field(n, "parameters")?);
        let body = children(field(n, "body")?);
        let &[statement] = body.as_slice() else {
            continue;
        };
        if statement.kind() != "return_statement" {
            continue;
        }
        let Some(value) = expression(statement) else {
            continue;
        };
        let names = |a: Node<'_>, parameter: Node<'_>| raw(a, source) == raw(parameter, source);
        let recipe = if parameters.is_empty()
            && value.kind() == "identifier"
            && !local_names.contains(raw(value, source)?)
        {
            Some((String::new(), raw(value, source)?.to_owned()))
        } else if let &[only] = parameters.as_slice()
            && value.kind() == "unary_expression"
            && field(value, "argument").is_some_and(|a| names(a, only))
        {
            let op = raw(field(value, "operator")?, source)?;
            matches!(op, "!" | "-").then(|| (op.to_owned(), String::new()))
        } else if let &[first, second] = parameters.as_slice()
            && value.kind() == "binary_expression"
            && field(value, "left").is_some_and(|a| names(a, first))
            && field(value, "right").is_some_and(|a| names(a, second))
        {
            let op = raw(field(value, "operator")?, source)?;
            matches!(op, "+" | "-" | "*" | "/" | "%" | "<" | "==" | "===" | "^")
                .then(|| (op.to_owned(), String::new()))
        } else {
            None
        };
        if let Some(recipe) = recipe {
            helpers.insert(id, (parameters.len(), recipe));
        }
    }
    // What each parenthesis finally encloses. Children come after their
    // parents, so going backwards finds the inner answer first; unwrapping
    // every level of a nest on its own would take quadratic time.
    let mut enclosed = HashMap::new();
    for n in all.iter().rev() {
        if n.kind() == "parenthesized_expression" {
            let inner = *children(*n).first()?;
            let value = enclosed.get(&inner.id()).copied().unwrap_or(inner);
            enclosed.insert(n.id(), value);
        }
    }
    let mut replacements = Vec::<(std::ops::Range<usize>, String)>::new();
    for n in all {
        // `edits` keeps only the outermost of nested replacements, so do not
        // render the rest: each would hold a copy of its whole argument.
        if replacements
            .last()
            .is_some_and(|(range, _)| n.start_byte() < range.end)
        {
            continue;
        }
        if n.kind() == "parenthesized_expression" {
            let value = *enclosed.get(&n.id())?;
            if value.kind() == "identifier"
                || value.kind() == "string"
                    && index
                        .parent(n)
                        .is_some_and(|p| p.kind() == "subscript_expression")
            {
                replacements.push((n.byte_range(), raw(value, source)?.to_owned()));
                continue;
            }
        }
        if n.kind() == "call_expression"
            && let Some((callee, args)) = call(n)
            && let Some((arity, (op, getter))) =
                name(callee, source).and_then(|id| helpers.get(&id))
        {
            if args.len() != *arity {
                continue;
            }
            let value = match args.as_slice() {
                [] => format!("({getter})"),
                [a] => format!("({op}({}))", raw(*a, source)?),
                [a, b] => format!("(({}){op}({}))", raw(*a, source)?, raw(*b, source)?),
                _ => continue,
            };
            replacements.push((n.byte_range(), value));
            continue;
        }
        if n.kind() == "binary_expression" && raw(field(n, "operator")?, source) == Some("&&") {
            let left = unwrap(field(n, "left")?)?;
            if number(left, source).is_some_and(|v| v != 0) || left.kind() == "true" {
                replacements.push((
                    n.byte_range(),
                    format!("({})", raw(field(n, "right")?, source)?),
                ));
            }
        }
        if n.kind() == "unary_expression" && raw(field(n, "operator")?, source) == Some("!") {
            let arg = unwrap(field(n, "argument")?)?;
            let known = match arg.kind() {
                "true" => Some(false),
                "false" => Some(true),
                "array" if children(arg).is_empty() => Some(false),
                _ => None,
            };
            if let Some(value) = known {
                replacements.push((n.byte_range(), value.to_string()));
            }
        }
    }
    edits(source, replacements)
}

fn template(source: &str, mask_kind: Option<&str>) -> Option<String> {
    let tree = parse(source)?;
    let f = *children(tree.root_node()).first()?;
    let mask = mask_kind.and_then(|k| {
        nodes(f)?
            .into_iter()
            .find(|n| n.kind() == k)
            .map(|n| n.id())
    });
    signature_with_globals(f, source, mask, &HashMap::new(), MAX_NODES)
}
/// Whether `f` is the template `text`. Parentheses do not alter these parsed
/// function bodies or operator trees; the parent's signature normalizes them
/// but retains all control flow, operators, names, and literal values
/// outside the one mask.
fn same(
    source: &str,
    f: Node<'_>,
    globals: &HashMap<String, String>,
    text: &'static str,
    mask: Option<Node<'_>>,
    kind: Option<&'static str>,
) -> bool {
    let expected = super::once_per_template(text, kind.unwrap_or(""), || template(text, kind));
    expected.is_some_and(|expected| matches(f, source, mask.map(|n| n.id()), globals, &expected))
}

const PRODUCER: &str = "function producer(){var v={};v._=[];TABLE=MAKE_TABLE(v);return TABLE()}";
const MAKE_TABLE: &str = "function make(v){return function(){AFTER();return v._}}";
const AFTER: &str = "function after(){if(ROTATE==0){PRODUCER=\"transactionHash\"}}";
const LOOKUP: &str =
    "function lookup(a,b){var c={};c._=TABLE();return DECODER=MAKE_LOOKUP(c),DECODER(a,b)}";
const MAKE_LOOKUP: &str = "function make(c){return function(input,e){var d={};d._=input;OFFSET(d);let f=c._[d._];return f}}";
const OFFSET: &str = "function offset(d){d._=d._-0}";
const ROTATE: &str = "function rotate(a,b){const o=DECODER,c=a();while(true){try{const d=0;if(d===b){break}else{c[\"push\"](c[\"shift\"]())}}catch(e){c[\"push\"](c[\"shift\"]())}}}";

struct Proof<'a> {
    table: Vec<String>,
    offset: u64,
    rotation: usize,
    decoder: String,
    rotate: Node<'a>,
}
fn prove_within<'a>(
    source: &str,
    root: Node<'a>,
    all: &[Node<'a>],
    fuel: &mut usize,
) -> Option<Proof<'a>> {
    let index = Index::new(all);
    let mut functions = HashMap::new();
    for n in children(root)
        .into_iter()
        .filter(|n| n.kind() == "function_declaration")
    {
        if functions
            .insert(name(field(n, "name")?, source)?, n)
            .is_some()
        {
            return None;
        }
    }
    for producer in functions.values() {
        let body = children(field(*producer, "body")?);
        let &[_, table_statement, alias_statement, _] = body.as_slice() else {
            continue;
        };
        let Some(array) = expression(table_statement)
            .and_then(|n| field(n, "right"))
            .filter(|n| n.kind() == "array")
        else {
            continue;
        };
        let table = children(array)
            .into_iter()
            .map(|n| literal(n, source))
            .collect::<Option<Vec<_>>>()?;
        if !(20..=4096).contains(&table.len()) {
            continue;
        }
        let assignment = expression(alias_statement)?;
        let table_alias = name(field(assignment, "left")?, source)?;
        let table_builder = name(call(field(assignment, "right")?)?.0, source)?;
        let mut globals = HashMap::from([
            (table_alias.clone(), "TABLE".into()),
            (table_builder.clone(), "MAKE_TABLE".into()),
            (name(field(*producer, "name")?, source)?, "PRODUCER".into()),
        ]);
        if !same(
            source,
            *producer,
            &globals,
            PRODUCER,
            Some(array),
            Some("array"),
        ) {
            continue;
        }

        let make_table = *functions.get(&table_builder)?;
        let after = nodes(make_table)?
            .into_iter()
            .find(|n| n.kind() == "call_expression")?;
        let after_name = name(call(after)?.0, source)?;
        globals.insert(after_name.clone(), "AFTER".into());
        if !same(source, make_table, &globals, MAKE_TABLE, None, None) {
            continue;
        }
        let after = *functions.get(&after_name)?;
        let comparison = nodes(after)?
            .into_iter()
            .find(|n| n.kind() == "binary_expression")?;
        let rotate_name = name(unwrap(field(comparison, "left")?)?, source)?;
        globals.insert(rotate_name.clone(), "ROTATE".into());
        if !same(source, after, &globals, AFTER, None, None) {
            continue;
        }

        let rotate = *functions.get(&rotate_name)?;
        let rotate_body = children(field(rotate, "body")?);
        let declarations = children(*rotate_body.first()?);
        let decoder = name(unwrap(field(*declarations.first()?, "value")?)?, source)?;
        globals.insert(decoder.clone(), "DECODER".into());
        let mut allowed_writes = HashSet::from([assignment.id()]);
        let mut lookup = None;
        for n in all
            .iter()
            .filter(|n| n.kind() == "assignment_expression" && index.scope(**n) == root.id())
        {
            if name(field(*n, "left")?, source).as_deref() == Some(decoder.as_str()) {
                let function = name(field(*n, "right")?, source)?;
                lookup = Some(*functions.get(&function)?);
                allowed_writes.insert(n.id());
            }
            if name(field(*n, "left")?, source).as_deref() == Some(table_alias.as_str()) {
                if name(field(*n, "right")?, source) != name(field(*producer, "name")?, source) {
                    return None;
                }
                allowed_writes.insert(n.id());
            }
        }
        let lookup = lookup?;
        let returned = children(field(lookup, "body")?).last().copied()?;
        let sequence = expression(returned)?;
        let assignment = *children(sequence).first()?;
        let lookup_builder = name(call(field(assignment, "right")?)?.0, source)?;
        globals.insert(lookup_builder.clone(), "MAKE_LOOKUP".into());
        allowed_writes.insert(assignment.id());
        if !same(source, lookup, &globals, LOOKUP, None, None) {
            return None;
        }

        let make_lookup = *functions.get(&lookup_builder)?;
        let offset_call = nodes(make_lookup)?
            .into_iter()
            .find(|n| n.kind() == "call_expression")?;
        let offset_name = name(call(offset_call)?.0, source)?;
        globals.insert(offset_name.clone(), "OFFSET".into());
        if !same(source, make_lookup, &globals, MAKE_LOOKUP, None, None) {
            return None;
        }
        let offset_fn = *functions.get(&offset_name)?;
        let offset_value = nodes(offset_fn)?
            .into_iter()
            .find(|n| n.kind() == "number")?;
        let offset = number(offset_value, source)?;
        if !same(
            source,
            offset_fn,
            &globals,
            OFFSET,
            Some(offset_value),
            Some("number"),
        ) {
            return None;
        }

        let checksum = nodes(rotate)?.into_iter().find_map(|n| {
            (n.kind() == "variable_declarator")
                .then(|| field(n, "value"))
                .flatten()
                .filter(|v| unwrap(*v).is_some_and(|v| v.kind() == "binary_expression"))
        })?;
        if !same(
            source,
            rotate,
            &globals,
            ROTATE,
            Some(checksum),
            Some("number"),
        ) {
            return None;
        }

        // Only the documented, impossible function==0/function-falsy branches
        // may assign the producer declaration. Other role mutations reject.
        for n in all.iter().filter(|n| n.kind() == "assignment_expression") {
            let Some(left) = name(field(*n, "left")?, source) else {
                continue;
            };
            if globals.get(&left).map(String::as_str) == Some("PRODUCER") {
                if index.scope(*n) == after.id() {
                    allowed_writes.insert(n.id());
                    continue;
                }
                let parent = index.parent(*n)?;
                if let Some(branch) = index
                    .parent(parent)
                    .filter(|p| p.kind() == "statement_block")
                    .and_then(|p| index.parent(p))
                    .filter(|p| p.kind() == "if_statement")
                {
                    let test = unwrap(field(branch, "condition")?)?;
                    if raw(field(test, "operator")?, source) == Some("!")
                        && name(unwrap(field(test, "argument")?)?, source).as_deref()
                            == Some(left.as_str())
                        && number(field(*n, "right")?, source) == Some(0)
                    {
                        allowed_writes.insert(n.id());
                    }
                }
            }
        }
        for n in all {
            match n.kind() {
                "assignment_expression"
                | "augmented_assignment_expression"
                | "update_expression" => {
                    let left = field(*n, "left").or_else(|| field(*n, "argument"))?;
                    if let Some(id) = name(left, source) {
                        if (globals.contains_key(&id)
                            || functions.contains_key(&id)
                            || id == "parseInt")
                            && !allowed_writes.contains(&n.id())
                        {
                            return None;
                        }
                    } else if let Some(object) = field(left, "object")
                        .and_then(unwrap)
                        .and_then(|n| name(n, source))
                        && (globals.contains_key(&object)
                            || functions.contains_key(&object)
                            || object == "parseInt")
                    {
                        return None;
                    }
                }
                "identifier"
                    if index.parent(*n).is_some_and(|p| {
                        p.kind() == "formal_parameters"
                            || p.kind() == "variable_declarator"
                                && field(p, "name").is_some_and(|v| v.id() == n.id())
                    }) && (globals.contains_key(raw(*n, source)?)
                        || functions.contains_key(raw(*n, source)?)
                        || raw(*n, source) == Some("parseInt")) =>
                {
                    return None;
                }
                _ => {}
            }
        }
        let activations: Vec<_> = all
            .iter()
            .filter_map(|n| {
                if n.kind() != "call_expression" || index.scope(*n) != root.id() {
                    return None;
                }
                let (f, args) = call(*n)?;
                let &[table_arg, count] = args.as_slice() else {
                    return None;
                };
                (name(f, source).as_deref() == Some(rotate_name.as_str())
                    && name(table_arg, source).as_deref() == Some(table_alias.as_str()))
                .then(|| number(count, source))
                .flatten()
            })
            .collect();
        let &[activation] = activations.as_slice() else {
            return None;
        };

        // Before rotation, permit only declarations and the proved alias
        // initializers. The payload IIFE follows rotation in the same sequence.
        // Thus an unknown top-level call cannot mutate the table first.
        let producer_name = raw(field(*producer, "name")?, source)?;
        for statement in children(root) {
            match statement.kind() {
                "function_declaration" => {}
                "variable_declaration" | "lexical_declaration" => {
                    for d in children(statement) {
                        let value = field(d, "value")?;
                        if value.kind() != "array"
                            || children(value)
                                .iter()
                                .any(|v| literal(*v, source).is_none())
                        {
                            return None;
                        }
                    }
                }
                "expression_statement" => {
                    let value = expression(statement)?;
                    if allowed_writes.contains(&value.id()) {
                        continue;
                    }
                    if value.kind() != "sequence_expression" {
                        return None;
                    }
                    let &[rotation, next] = children(value).as_slice() else {
                        return None;
                    };
                    let (f, args) = call(rotation)?;
                    if name(f, source).as_deref() != Some(rotate_name.as_str()) || args.len() != 2 {
                        return None;
                    }
                    let (stage, _) = call(next)?;
                    if stage.kind() != "arrow_function" {
                        return None;
                    }
                }
                "if_statement" => {
                    let condition = unwrap(field(statement, "condition")?)?;
                    if condition.kind() != "unary_expression"
                        || raw(field(condition, "operator")?, source) != Some("!")
                        || name(unwrap(field(condition, "argument")?)?, source).as_deref()
                            != Some(producer_name)
                        || field(statement, "alternative").is_some()
                    {
                        return None;
                    }
                    let &[write] = children(field(statement, "consequence")?).as_slice() else {
                        return None;
                    };
                    if !allowed_writes.contains(&expression(write)?.id()) {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        // The actual table object may only reach the three proved functions.
        // Reject additional reads/escapes, including calls through the producer.
        let mut identifier_counts = HashMap::<&str, usize>::new();
        for n in all.iter().filter(|n| n.kind() == "identifier") {
            *identifier_counts.entry(raw(*n, source)?).or_default() += 1;
        }
        for n in all.iter().filter(|n| n.kind() == "identifier") {
            if raw(*n, source) != Some(table_alias.as_str()) {
                continue;
            }
            if index.scope(*n) == producer.id() || index.scope(*n) == lookup.id() {
                continue;
            }
            let p = index.parent(*n)?;
            if p.kind() == "assignment_expression" && allowed_writes.contains(&p.id()) {
                continue;
            }
            if p.kind() == "arguments"
                && index.parent(p).is_some_and(|p| {
                    call(p).is_some_and(|(f, _)| {
                        name(f, source).as_deref() == Some(rotate_name.as_str())
                    })
                })
            {
                continue;
            }
            let owner = *functions.values().find(|f| f.id() == index.scope(*n))?;
            let &[statement] = children(field(owner, "body")?).as_slice() else {
                return None;
            };
            let own_name = raw(field(owner, "name")?, source)?;
            if statement.kind() != "return_statement"
                || expression(statement)?.id() != n.id()
                || identifier_counts.get(own_name) != Some(&1)
            {
                return None;
            }
        }
        let mut rotations = Vec::new();
        let target = activation as f64;
        for shift in 0..table.len() {
            let checksum_alias = raw(field(*declarations.first()?, "name")?, source)?;
            let rotated = Rotated {
                table: &table,
                rotation: shift,
                offset,
                alias: checksum_alias,
            };
            // The checksum is a JavaScript number, compared exactly.
            #[expect(clippy::float_cmp, reason = "JavaScript `===` on doubles")]
            if eval(checksum, source, &rotated, fuel, 0).is_some_and(|v| v == target) {
                rotations.push(shift);
            }
            if *fuel == 0 {
                tracing::debug!("string table rotation abandoned at its work limit");
                return None;
            }
        }
        let &[rotation] = rotations.as_slice() else {
            return None;
        };
        return Some(Proof {
            table,
            offset,
            rotation,
            decoder,
            rotate,
        });
    }
    None
}

/// A literal table read through a rotation, the way its accessor reads it.
struct Rotated<'a> {
    table: &'a [String],
    rotation: usize,
    /// Subtracted from every index the accessor is called with.
    offset: u64,
    /// The accessor's name.
    alias: &'a str,
}

impl Rotated<'_> {
    /// The entry the accessor returns for `index`.
    fn get(&self, index: u64) -> Option<&str> {
        let index = usize::try_from(index.checked_sub(self.offset)?).ok()?;
        if index >= self.table.len() {
            return None;
        }
        self.table
            .get((index + self.rotation) % self.table.len())
            .map(String::as_str)
    }
}

/// Take `cost` from `fuel`, or empty it, so that a rotation left unchecked
/// is never mistaken for one that failed its checksum.
fn spend(fuel: &mut usize, cost: usize) -> Option<()> {
    let left = fuel.checked_sub(cost);
    *fuel = left.unwrap_or(0);
    left.map(|_| ())
}

fn eval(
    n: Node<'_>,
    source: &str,
    rotated: &Rotated<'_>,
    fuel: &mut usize,
    depth: usize,
) -> Option<f64> {
    if depth > 128 {
        return None;
    }
    spend(fuel, 1)?;
    let mut n = n;
    while n.kind() == "parenthesized_expression" {
        spend(fuel, 1)?;
        n = *children(n).first()?;
    }
    match n.kind() {
        "number" => Some(number(n, source)? as f64),
        "unary_expression" if raw(field(n, "operator")?, source) == Some("-") => Some(-eval(
            field(n, "argument")?,
            source,
            rotated,
            fuel,
            depth + 1,
        )?),
        "binary_expression" => {
            let a = eval(field(n, "left")?, source, rotated, fuel, depth + 1)?;
            let b = eval(field(n, "right")?, source, rotated, fuel, depth + 1)?;
            let value = match raw(field(n, "operator")?, source)? {
                "+" => a + b,
                "-" => a - b,
                "*" => a * b,
                "/" => a / b,
                "%" => a % b,
                _ => return None,
            };
            value.is_finite().then_some(value)
        }
        "call_expression" => {
            let (f, args) = call(n)?;
            let &[read] = args.as_slice() else {
                return None;
            };
            if name(f, source).as_deref() != Some("parseInt") {
                return None;
            }
            let (f, args) = call(read)?;
            let &[index] = args.as_slice() else {
                return None;
            };
            if name(f, source).as_deref() != Some(rotated.alias) {
                return None;
            }
            let text = rotated.get(number(index, source)?)?;
            let digits: String = text.chars().take_while(char::is_ascii_digit).collect();
            spend(fuel, digits.len())?;
            (!digits.is_empty())
                .then(|| digits.parse::<f64>().ok())
                .flatten()
        }
        _ => None,
    }
}

/// `source` with its proved lookups replaced. `fuel` is shared by every layer
/// of one input, so many layers cost no more than one.
pub(super) fn reduce_within(source: &str, fuel: &mut usize) -> Option<String> {
    if source.len() > MAX_SOURCE || !source.contains("parseInt") || !source.contains("shift") {
        return None;
    }
    // Inlining may grow the source; each pass reparses it, so cap the growth.
    let inline = |source: &str| inline_helpers(source).filter(|next| next.len() <= 2 * MAX_SOURCE);
    let mut normalized = source.to_owned();
    for _ in 0..16 {
        let Some(next) = inline(&normalized) else {
            break;
        };
        normalized = next;
    }
    let tree = parse(&normalized)?;
    let all = nodes(tree.root_node())?;
    let proof = prove_within(&normalized, tree.root_node(), &all, fuel)?;
    // The alias reducer below never treats a lexical name as a global binding.
    let mut result = reduce_aliases(&normalized, tree.root_node(), &all, &proof)?;
    for _ in 0..4 {
        let Some(next) = inline(&result) else {
            break;
        };
        result = next;
    }
    Some(result)
}

type Key = (usize, Option<String>);
struct Bindings<'a> {
    index: Index<'a>,
    /// The declaration each identifier refers to, by node id. An identifier
    /// with no declaration in scope, or several in one scope, has none.
    resolved: HashMap<usize, usize>,
}
/// Resolve every identifier in one walk of `all`, which is in source order.
/// Climbing from each identifier through its scopes instead would cost their
/// depth every time.
fn resolve_names<'a>(
    source: &'a str,
    root: Node<'a>,
    all: &[Node<'a>],
    index: &Index<'a>,
    declared: &HashMap<(usize, &'a str), Vec<usize>>,
) -> Option<HashMap<usize, usize>> {
    let mut names = HashMap::<usize, Vec<(&str, Option<usize>)>>::new();
    for (&(scope, name), ids) in declared {
        let only = match ids.as_slice() {
            &[only] => Some(only),
            _ => None,
        };
        names.entry(scope).or_default().push((name, only));
    }
    let mut outer = HashMap::new();
    let mut resolved = HashMap::new();
    // The scopes around the current node, and each name's declarations in
    // them, innermost last.
    let mut open = Vec::new();
    let mut visible = HashMap::<&str, Vec<Option<usize>>>::new();
    for &n in all {
        let scope = index.scope(n);
        while open.last() != Some(&scope) {
            if scope == root.id() && open.is_empty() || outer.get(&scope) == open.last() {
                open.push(scope);
                for &(name, only) in names.get(&scope).into_iter().flatten() {
                    visible.entry(name).or_default().push(only);
                }
            } else {
                let closed = open.pop()?;
                for (name, _) in names.get(&closed).into_iter().flatten() {
                    visible.get_mut(name)?.pop();
                }
            }
        }
        if is_function(n) {
            outer.insert(n.id(), scope);
        } else if n.kind() == "identifier"
            && let Some(&Some(id)) = visible.get(raw(n, source)?).and_then(|ids| ids.last())
        {
            resolved.insert(n.id(), id);
        }
    }
    Some(resolved)
}
impl Bindings<'_> {
    fn key(&self, n: Node<'_>, source: &str) -> Option<Key> {
        let n = unwrap(n)?;
        if n.kind() == "identifier" {
            return Some((*self.resolved.get(&n.id())?, None));
        }
        if !matches!(n.kind(), "member_expression" | "subscript_expression") {
            return None;
        }
        let object = unwrap(field(n, "object")?)?;
        let id = *self.resolved.get(&object.id())?;
        let property = if n.kind() == "member_expression" {
            raw(field(n, "property")?, source)?.to_owned()
        } else {
            literal(field(n, "index")?, source)?
        };
        Some((id, Some(property)))
    }
}
fn reduce_aliases(
    source: &str,
    root: Node<'_>,
    all: &[Node<'_>],
    proof: &Proof<'_>,
) -> Option<String> {
    let index = Index::new(all);
    let decoder_key = (usize::MAX, None);
    let mut declared = HashMap::from([((root.id(), proof.decoder.as_str()), vec![decoder_key.0])]);
    for n in all {
        let declaration = if n.kind() == "variable_declarator" {
            field(*n, "name")
        } else if index
            .parent(*n)
            .is_some_and(|p| p.kind() == "formal_parameters")
        {
            Some(*n)
        } else {
            None
        };
        if let Some(binding) = declaration.filter(|n| n.kind() == "identifier") {
            declared
                .entry((index.scope(*n), raw(binding, source)?))
                .or_default()
                .push(binding.start_byte());
        }
    }
    let bindings = Bindings {
        resolved: resolve_names(source, root, all, &index, &declared)?,
        index,
    };
    let mut writes: HashMap<Key, Vec<Option<Node<'_>>>> = HashMap::new();
    let mut bad_owners = HashSet::new();
    let mut candidates = Vec::new();
    for n in all {
        let pair = match n.kind() {
            "variable_declarator" => Some((field(*n, "name")?, field(*n, "value"))),
            "assignment_expression" => Some((field(*n, "left")?, field(*n, "right"))),
            "augmented_assignment_expression" => Some((field(*n, "left")?, None)),
            "update_expression" => Some((field(*n, "argument")?, None)),
            "unary_expression" if raw(field(*n, "operator")?, source) == Some("delete") => {
                Some((field(*n, "argument")?, None))
            }
            _ => None,
        };
        if let Some((left, value)) = pair {
            if let Some(key) = bindings.key(left, source) {
                writes.entry(key.clone()).or_default().push(value);
                if let Some(value) = value {
                    candidates.push((key, value));
                }
            } else if matches!(left.kind(), "member_expression" | "subscript_expression")
                && let Some(owner) = field(left, "object").and_then(|o| bindings.key(o, source))
            {
                bad_owners.insert(owner.0);
            }
        }
    }
    // A wrapper passed or returned as a whole can be mutated through an alias.
    // Only direct member access and the declaration itself are read-only here.
    let owners: HashSet<_> = candidates
        .iter()
        .filter(|(k, _)| k.1.is_some())
        .map(|(k, _)| k.0)
        .collect();
    for n in all.iter().filter(|n| n.kind() == "identifier") {
        let Some(key) = bindings.key(*n, source) else {
            continue;
        };
        if !owners.contains(&key.0) {
            continue;
        }
        let p = bindings.index.parent(*n)?;
        let declaration =
            p.kind() == "variable_declarator" && field(p, "name").is_some_and(|v| v.id() == n.id());
        let member = matches!(p.kind(), "member_expression" | "subscript_expression")
            && field(p, "object").is_some_and(|v| v.id() == n.id());
        if !declaration && !member {
            bad_owners.insert(key.0);
        }
    }
    let mut aliases = HashSet::from([decoder_key.clone()]);
    for _ in 0..32 {
        let before = aliases.len();
        for (key, value) in &candidates {
            if *key == decoder_key || writes.get(key).is_none_or(|v| v.len() != 1) {
                continue;
            }
            if key.1.is_some()
                && (bad_owners.contains(&key.0)
                    || writes.get(&(key.0, None)).is_none_or(|v| v.len() != 1))
            {
                continue;
            }
            if bindings
                .key(*value, source)
                .is_some_and(|v| aliases.contains(&v))
            {
                aliases.insert(key.clone());
            }
        }
        if aliases.len() == before {
            break;
        }
    }
    let mut replacements = Vec::new();
    for n in all.iter().filter(|n| n.kind() == "call_expression") {
        if n.start_byte() >= proof.rotate.start_byte() && n.end_byte() <= proof.rotate.end_byte() {
            continue;
        }
        let (f, args) = call(*n)?;
        if args.len() != 1
            || !bindings
                .key(f, source)
                .is_some_and(|v| aliases.contains(&v))
        {
            continue;
        }
        let Some(&argument) = args.first() else {
            continue;
        };
        let rotated = Rotated {
            table: &proof.table,
            rotation: proof.rotation,
            offset: proof.offset,
            alias: "",
        };
        let Some(value) = number(unwrap(argument)?, source).and_then(|i| rotated.get(i)) else {
            continue;
        };
        replacements.push((n.byte_range(), serde_json::to_string(value).ok()?));
    }
    edits(source, replacements)
}

/// [`reduce_within`] with the work limit of a whole input.
#[cfg(test)]
fn reduce(source: &str) -> Option<String> {
    reduce_within(source, &mut { super::MAX_FUEL })
}
/// [`prove_within`] with the work limit of a whole input.
#[cfg(test)]
fn prove<'a>(source: &str, root: Node<'a>, all: &[Node<'a>]) -> Option<Proof<'a>> {
    prove_within(source, root, all, &mut { super::MAX_FUEL })
}

#[cfg(test)]
mod tests {
    /// The second stage of a real npm loader, or `None` without the corpus.
    fn stage2() -> Option<String> {
        crate::test_corpus::script("script/jso-permutation-stage2.js.zst")
    }
    fn configuration(source: &str) -> Result<String, Box<dyn std::error::Error>> {
        let tree = super::parse(source).ok_or("parse source")?;
        let all = super::nodes(tree.root_node()).ok_or("nodes")?;
        super::super::literal_table(source, tree.root_node(), &all)
            .ok_or_else(|| "literal table".into())
    }
    #[test]
    fn exposes_reviewed_stage_calls_without_running_them() -> Result<(), Box<dyn std::error::Error>>
    {
        let Some(input) = stage2() else { return Ok(()) };
        let config = super::super::reduce_literal_table(&input).ok_or("configuration")?;
        let mut normalized = config.clone();
        for _ in 0..16 {
            let Some(next) = super::inline_helpers(&normalized) else {
                break;
            };
            normalized = next;
        }
        let tree = super::parse(&normalized).ok_or("parse")?;
        let all = super::nodes(tree.root_node()).ok_or("nodes")?;
        assert!(
            super::prove(&normalized, tree.root_node(), &all).is_some(),
            "proof failed: {normalized}"
        );
        assert!(config.contains("[\"spawn\"]("), "{config}");
        assert!(config.contains("[\"get\"]("));
        assert!(config.contains("[\"Buffer\"][\"from\"]("));
        let renamed = configuration(&input)?
            .replace("a0b", "lookup_index")
            .replace("a0a", "get_words")
            .replace("const o=", "const integer_lookup=")
            .replace("o(0x", "integer_lookup(0x");
        assert!(
            super::reduce(&renamed)
                .ok_or("renamed decoder")?
                .contains("[\"spawn\"](")
        );
        Ok(())
    }
    #[test]
    fn refuses_changed_recipes_and_ambiguous_table_state() -> Result<(), Box<dyn std::error::Error>>
    {
        let Some(source) = stage2() else {
            return Ok(());
        };
        let input = configuration(&source)?;
        for changed in [
            format!("{input};a0b=unknown;"),
            format!("{input};parseInt=unknown;"),
            format!("{input};mutate(a0a());"),
            input.replace(
                "try{const c=( await",
                "a0a().push('changed');try{const c=( await",
            ),
            input.replace("jso$ft$boe$_45(d._,0x11c)", "jso$ft$boe$_43(d._,0x11c)"),
            input.replace("0x938b0", "0x938b1"),
            input.replace("return v._}}", "return unknown(v._)}}"),
            serde_json::to_string(&input)?,
        ] {
            assert_ne!(changed, input, "negative control changed no source");
            assert!(
                super::reduce(&changed).is_none(),
                "accepted changed recipe: {changed}"
            );
        }
        assert!(super::reduce(&"x".repeat(128 * 1024 + 1)).is_none());
        Ok(())
    }
    #[test]
    fn tracks_read_only_aliases_in_their_own_lexical_scope()
    -> Result<(), Box<dyn std::error::Error>> {
        let Some(source) = stage2() else {
            return Ok(());
        };
        let input = configuration(&source)?;
        for extra in ["t._=unknown;", "mutate(t);", "t=unknown;"] {
            let changed = input.replace(
                "t._= jso$ft$giden$a_48b();",
                &format!("t._= jso$ft$giden$a_48b();{extra}"),
            );
            assert_ne!(changed, input);
            let reduced =
                super::reduce(&changed).ok_or("other read-only lookups remain available")?;
            assert!(
                !reduced.contains("[\"spawn\"]("),
                "rewrote a mutated/escaped launch alias"
            );
        }
        let changed = input.replace(
            "try{const c=( await",
            "function noise(){var t={};t._=unknown;}try{const c=( await",
        );
        assert_ne!(changed, input);
        assert!(
            super::reduce(&changed)
                .ok_or("different lexical binding")?
                .contains("[\"spawn\"](")
        );
        Ok(())
    }
    #[test]
    fn nested_calls_and_parentheses_inline_from_the_outside() {
        let helper = "function not(a){return !a}";
        let nest = |open: &str, depth: usize| {
            format!("{helper} x={}y{};", open.repeat(depth), ")".repeat(depth))
        };
        // Only the outermost call is rewritten in one pass; rendering every
        // level would build a gigabyte of text here.
        let depth = 20_000;
        let inlined = super::inline_helpers(&nest("not(", depth)).expect("inlined");
        let inner = format!("{}y{}", "not(".repeat(depth - 1), ")".repeat(depth - 1));
        assert_eq!(inlined, format!("{helper} x=(!({inner}));"));
        // A nest of parentheses is read once, not once per level.
        assert_eq!(
            super::inline_helpers(&nest("(", depth)).expect("unwrapped"),
            format!("{helper} x=y;")
        );
    }
    #[test]
    fn table_proof_spends_the_callers_fuel() {
        let source = "((((1))))+2";
        let tree = super::parse(source).expect("syntax tree");
        let sum = super::nodes(tree.root_node())
            .and_then(|all| all.into_iter().find(|n| n.kind() == "binary_expression"))
            .expect("sum");
        let rotated = super::Rotated {
            table: &[],
            rotation: 0,
            offset: 0,
            alias: "",
        };
        let mut fuel = 100;
        assert_eq!(super::eval(sum, source, &rotated, &mut fuel, 0), Some(3.0));
        // Three evaluations and four parentheses.
        assert_eq!(fuel, 93);
        fuel = 5;
        assert_eq!(super::eval(sum, source, &rotated, &mut fuel, 0), None);
        assert_eq!(fuel, 0);
    }
    #[test]
    fn names_resolve_to_their_innermost_declaration() {
        // Shadowed, hoisted, undeclared and twice-declared names, and a use
        // after a nested scope has closed.
        let source = "var a=1;function f(b){a;b;var a=2;(()=>{a;c})()}a;b;function*g(){a}";
        let tree = super::parse(source).expect("syntax tree");
        let all = super::nodes(tree.root_node()).expect("nodes");
        let index = super::Index::new(&all);
        let at = |n: &super::Node<'_>| n.start_byte();
        let mut declared = super::HashMap::new();
        for n in &all {
            let binds = index.parent(*n).is_some_and(|p| {
                p.kind() == "formal_parameters"
                    || p.kind() == "variable_declarator" && super::field(p, "name") == Some(*n)
            });
            if binds {
                let name = super::raw(*n, source).expect("name");
                declared
                    .entry((index.scope(*n), name))
                    .or_insert_with(Vec::new)
                    .push(at(n));
            }
        }
        let resolved = super::resolve_names(source, tree.root_node(), &all, &index, &declared)
            .expect("one scope chain");
        let uses: Vec<_> = all
            .iter()
            .filter(|n| n.kind() == "identifier")
            .map(|n| (&source[n.byte_range()], resolved.get(&n.id()).copied()))
            .collect();
        let (global, inner) = (Some(4), source.find("a=2"));
        let parameter = source.find("b)");
        assert_eq!(
            uses,
            [
                ("a", global),
                ("f", None),
                ("b", parameter),
                ("a", inner),
                ("b", parameter),
                ("a", inner),
                ("a", inner),
                ("c", None),
                ("a", global),
                ("b", None),
                ("g", None),
                ("a", global),
            ]
        );
    }
}
