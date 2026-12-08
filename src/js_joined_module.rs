//! Static extraction of literal-array Base64 modules passed to import().
//! No JavaScript runs. Arrays with aliases, writes, shadow bindings or other
//! references are rejected, including potential escapes before a deferred join.
use base64::{Engine as _, engine::general_purpose::STANDARD};
use std::collections::HashMap;
use tree_sitter::{Node, Tree};
const MAX_SOURCE: usize = 4 * 1024 * 1024;
const MAX_NODES: usize = 1_000_000;
const PREFIX: &str = "data:text/javascript;base64,";
const MIN_DECODED_BYTES: usize = 64;
// 64 bytes in standard base64 requires at least 86 non-padding chars (88 with padding).
const MIN_BASE64_LEN: usize = 86;
fn text<'a>(n: Node<'_>, s: &'a str) -> Option<&'a str> {
    s.get(n.byte_range())
}
fn children(n: Node<'_>) -> Vec<Node<'_>> {
    let mut c = n.walk();
    n.named_children(&mut c).collect()
}
fn single_named_child(n: Node<'_>) -> Option<Node<'_>> {
    (n.named_child_count() == 1)
        .then(|| n.named_child(0))
        .flatten()
}
fn literal_str<'a>(n: Node<'_>, s: &'a str) -> Option<&'a str> {
    if n.kind() != "string" {
        return None;
    }
    let raw = text(n, s)?;
    let body = raw.get(1..raw.len().checked_sub(1)?)?;
    // Base64 and this data-URL prefix need no escapes. Decline other syntax.
    (!body.contains('\\')).then_some(body)
}
fn literal(n: Node<'_>, s: &str) -> Option<String> {
    literal_str(n, s).map(str::to_owned)
}
struct ConstArray<'t> {
    decl_end: usize,
    scope_start: usize,
    scope_end: usize,
    array: Node<'t>,
}
struct ImportCandidate<'s, 't> {
    call_start: usize,
    object: Node<'t>,
    name: &'s str,
}
fn import_join_target<'s, 't>(call: Node<'t>, s: &'s str) -> Option<(Node<'t>, &'s str)> {
    let arguments = call.child_by_field_name("arguments")?;
    let expr = single_named_child(arguments)?;
    if expr.kind() != "binary_expression" {
        return None;
    }
    if expr
        .child_by_field_name("operator")
        .and_then(|n| text(n, s))
        != Some("+")
    {
        return None;
    }
    let left = expr.child_by_field_name("left")?;
    if literal_str(left, s) != Some(PREFIX) {
        return None;
    }
    let join = expr.child_by_field_name("right")?;
    if join.kind() != "call_expression" {
        return None;
    }
    let member = join.child_by_field_name("function")?;
    if member.kind() != "member_expression"
        || member.child_by_field_name("optional_chain").is_some()
    {
        return None;
    }
    if member
        .child_by_field_name("property")
        .and_then(|n| text(n, s))
        != Some("join")
    {
        return None;
    }
    let object = member.child_by_field_name("object")?;
    if object.kind() != "identifier" {
        return None;
    }
    let joinargs = join.child_by_field_name("arguments")?;
    let only = single_named_child(joinargs)?;
    if literal_str(only, s) != Some("") {
        return None;
    }
    let name = text(object, s)?;
    Some((object, name))
}
/// JavaScript modules a `source` (at most 4 MiB, parsed into `tree`)
/// imports as `data:text/javascript;base64,` URLs joined from a literal
/// array, with the offset of each import. At most four.
#[must_use]
pub fn decode(source: &str, tree: &Tree) -> Vec<(u64, String)> {
    let s = source;
    if s.len() > MAX_SOURCE || !s.contains(PREFIX) || !s.contains("join") {
        return vec![];
    }
    let lang = tree.language();
    let with_statement_id = lang.id_for_node_kind("with_statement", true);
    let call_expression_id = lang.id_for_node_kind("call_expression", true);
    let lexical_declaration_id = lang.id_for_node_kind("lexical_declaration", true);
    let variable_declarator_id = lang.id_for_node_kind("variable_declarator", true);
    let identifier_id = lang.id_for_node_kind("identifier", true);
    let shorthand_prop_id = lang.id_for_node_kind("shorthand_property_identifier", true);
    let shorthand_pattern_id = lang.id_for_node_kind("shorthand_property_identifier_pattern", true);
    let array_id = lang.id_for_node_kind("array", true);
    let import_id = lang.id_for_node_kind("import", true);

    // Single pass: enforce MAX_NODES, reject direct `eval`/`with`, count
    // identifier uses by name, and record `const` array declarations with
    // their enclosing scope plus candidate `import(PREFIX + id.join(''))` calls.
    let mut visited = 0usize;
    let mut ancestors: Vec<Node<'_>> = Vec::with_capacity(64);
    let mut uses: HashMap<&str, u8> = HashMap::new();
    let mut decls: HashMap<&str, ConstArray<'_>> = HashMap::new();
    let mut imports: Vec<ImportCandidate<'_, '_>> = Vec::new();
    let mut cursor = tree.root_node().walk();
    let mut child_cursor = tree.walk();

    'walk: loop {
        visited += 1;
        if visited > MAX_NODES {
            return vec![];
        }
        let n = cursor.node();
        if n.is_named() {
            let kind = n.kind_id();
            if kind == with_statement_id {
                // Code a direct `eval` or a `with` block runs can write any
                // array without naming it in the syntax tree.
                return vec![];
            } else if kind == identifier_id
                || kind == shorthand_prop_id
                || kind == shorthand_pattern_id
            {
                if let Some(name) = text(n, s) {
                    let count = uses.entry(name).or_insert(0);
                    *count = count.saturating_add(1);
                }
            } else if kind == call_expression_id {
                if let Some(function) = n.child_by_field_name("function") {
                    let fkind = function.kind_id();
                    if fkind == identifier_id && text(function, s) == Some("eval") {
                        return vec![];
                    }
                    if ((import_id != 0 && fkind == import_id)
                        || (import_id == 0 && function.kind() == "import"))
                        && let Some((object, name)) = import_join_target(n, s)
                    {
                        imports.push(ImportCandidate {
                            call_start: n.start_byte(),
                            object,
                            name,
                        });
                    }
                }
            } else if kind == lexical_declaration_id
                && n.child_by_field_name("kind").and_then(|k| text(k, s)) == Some("const")
                && let Some(&scope) = ancestors.last()
            {
                for decl in n.named_children(&mut child_cursor) {
                    if decl.kind_id() != variable_declarator_id {
                        continue;
                    }
                    let Some(binding) = decl.child_by_field_name("name") else {
                        continue;
                    };
                    let bkind = binding.kind_id();
                    if bkind != identifier_id
                        && bkind != shorthand_prop_id
                        && bkind != shorthand_pattern_id
                    {
                        continue;
                    }
                    let Some(name) = text(binding, s) else {
                        continue;
                    };
                    let Some(array) = decl.child_by_field_name("value") else {
                        continue;
                    };
                    if array.kind_id() != array_id {
                        continue;
                    }
                    // An array of unescaped string literals holding >= 86 base64
                    // bytes occupies at least `[` + quotes + 86 + `]` = 90 bytes.
                    if array.end_byte().saturating_sub(array.start_byte()) < MIN_BASE64_LEN + 4 {
                        continue;
                    }
                    decls.insert(
                        name,
                        ConstArray {
                            decl_end: decl.end_byte(),
                            scope_start: scope.start_byte(),
                            scope_end: scope.end_byte(),
                            array,
                        },
                    );
                }
            }
        }
        if cursor.goto_first_child() {
            ancestors.push(n);
            continue;
        }
        if cursor.goto_next_sibling() {
            continue;
        }
        loop {
            if !cursor.goto_parent() {
                break 'walk;
            }
            ancestors.pop();
            if cursor.goto_next_sibling() {
                break;
            }
        }
    }

    if decls.is_empty() {
        return vec![];
    }

    let mut out = Vec::new();
    for ImportCandidate {
        call_start,
        object,
        name,
    } in imports
    {
        // Exactly two uses: a const declaration and this join. This deliberately
        // rejects aliases, mutations, shorthand escapes, shadow declarations,
        // deferred mutable arrays and other reads regardless of source order.
        let Some(decl) = decls.get(name) else {
            continue;
        };
        if uses.get(name) != Some(&2) {
            continue;
        }
        // The join must be in the declaration's lexical scope, after its binding.
        if object.start_byte() < decl.decl_end {
            continue;
        }
        if !(decl.scope_start <= object.start_byte() && object.end_byte() <= decl.scope_end) {
            continue;
        }
        let count = decl.array.named_child_count();
        if count == 0 || count > 4096 {
            continue;
        }
        let mut encoded_len = 0usize;
        let mut all_literal = true;
        for item in decl.array.named_children(&mut child_cursor) {
            let Some(part) = literal_str(item, s) else {
                all_literal = false;
                break;
            };
            encoded_len = encoded_len.saturating_add(part.len());
            if encoded_len > 2 * 1024 * 1024 {
                all_literal = false;
                break;
            }
        }
        if !all_literal || encoded_len < MIN_BASE64_LEN {
            continue;
        }
        let mut encoded = String::with_capacity(encoded_len);
        for item in decl.array.named_children(&mut child_cursor) {
            if let Some(part) = literal_str(item, s) {
                encoded.push_str(part);
            }
        }
        let Ok(bytes) = STANDARD.decode(&encoded) else {
            continue;
        };
        if bytes.len() < MIN_DECODED_BYTES
            || bytes
                .iter()
                .any(|b| !matches!(*b, b'\t' | b'\r' | b'\n' | 32..=126))
        {
            continue;
        }
        let Ok(decoded) = String::from_utf8(bytes) else {
            continue;
        };
        if !out.iter().any(|(_, existing)| existing == &decoded) {
            out.push((u64::try_from(call_start).unwrap_or(u64::MAX), decoded));
        }
        if out.len() >= 4 {
            break;
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    fn run(source: &str) -> Vec<(u64, String)> {
        crate::script::javascript(source).map_or_else(Vec::new, |tree| decode(source, &tree))
    }
    fn fixture() -> String {
        let payload = "export async function hello(){ return 'A harmless substantial JavaScript module fixture for static extraction'; }";
        let encoded = STANDARD.encode(payload);
        let mid = encoded.len() / 2;
        format!(
            "const pieces=['{}','{}']; (async()=>{{await import('{}'+pieces.join(''));}})();",
            &encoded[..mid],
            &encoded[mid..],
            PREFIX
        )
    }
    #[test]
    fn extracts_joined_import_without_executing_it() {
        let out = run(&fixture());
        assert_eq!(out.len(), 1);
        assert!(out[0].1.starts_with("export async function hello"));
    }
    #[test]
    fn rejects_mutation_alias_escape_and_shadowing() {
        for extra in [
            "pieces.push('QQ==');",
            "pieces[0]='QQ==';",
            "const alias=pieces;",
            "send(pieces);",
            "const escaped={pieces};",
            "function f(pieces){return pieces;}",
        ] {
            let s = fixture().replace(" (async", &format!(" {extra} (async"));
            assert!(run(&s).is_empty(), "{extra}");
        }
    }
    #[test]
    fn rejects_eval_and_with_which_write_unnamed() {
        for extra in ["eval(code);", "with (scope) { run(); }"] {
            let s = fixture().replace(" (async", &format!(" {extra} (async"));
            assert!(run(&s).is_empty(), "{extra}");
        }
    }
    #[test]
    fn many_import_calls_stay_linear() {
        use std::fmt::Write as _;
        let mut s = String::new();
        for n in 0..20_000 {
            write!(s, "const a{n}=['QQ=='];import('{PREFIX}'+a{n}.join(''));").unwrap_or_default();
        }
        s.push_str(&fixture());
        let tree = crate::script::javascript(&s).unwrap_or_else(|| panic!("parsed"));
        let start = std::time::Instant::now();
        assert_eq!(decode(&s, &tree).len(), 1);
        assert!(
            start.elapsed() < std::time::Duration::from_secs(2),
            "{:?}",
            start.elapsed()
        );
    }
    #[test]
    fn rejects_nonliteral_wrong_sink_and_mutable_binding() {
        for s in [
            fixture().replace("const pieces", "let pieces"),
            fixture().replace("import(", "load("),
            fixture().replace("join('')", "join(':')"),
            fixture().replace("data:text/javascript;base64,", "data:text/plain;base64,"),
            fixture().replace("['", "[getChunk(),'"),
        ] {
            assert!(run(&s).is_empty());
        }
    }
}

/// Decode bounded, explicit `salt:iv:ciphertext` envelopes with Node's default
/// scrypt parameters. This extracts embedded bytes, not a claim that a call runs.
/// Passwords are literal arguments to the just-imported module, or the literal
/// second argument of an envelope-decryption call. No guessing or network I/O.
///
/// `host_source` and `host_tree` are the module that imported `decoded` at
/// `import_offset`. Each layer comes with its decoding chain.
#[must_use]
pub fn encrypted_layers(
    host_source: &str,
    host_tree: &Tree,
    decoded: &str,
    import_offset: u64,
) -> Vec<(String, Vec<String>)> {
    if !decoded.contains("scryptSync") || !decoded.contains("aes-256-cbc") {
        return vec![];
    }
    // The extracted module must have a literal password supplied at its own
    // import binding, rather than mining unrelated strings in the host bundle.
    let mut passwords = Vec::new();
    let all = bounded_nodes(host_tree.root_node());
    for import in all.iter().copied().filter(|n| {
        n.kind() == "call_expression"
            && n.child_by_field_name("function")
                .is_some_and(|f| f.kind() == "import")
    }) {
        let Some(arg) = import
            .child_by_field_name("arguments")
            .and_then(|a| a.named_child(0))
        else {
            continue;
        };
        if u64::try_from(import.start_byte()).ok() != Some(import_offset)
            || !text(arg, host_source).is_some_and(|v| v.contains(PREFIX))
        {
            continue;
        }
        let mut owner = import;
        if let Some(parent) = owner.parent().filter(|p| p.kind() == "await_expression") {
            owner = parent;
        }
        let Some(decl) = owner.parent().filter(|p| {
            p.kind() == "variable_declarator" && p.child_by_field_name("value") == Some(owner)
        }) else {
            continue;
        };
        let Some(binding) = decl
            .child_by_field_name("name")
            .filter(|n| n.kind() == "identifier")
            .and_then(|n| text(n, host_source))
        else {
            continue;
        };
        if all
            .iter()
            .filter(|n| {
                matches!(
                    n.kind(),
                    "identifier"
                        | "shorthand_property_identifier"
                        | "shorthand_property_identifier_pattern"
                ) && text(**n, host_source) == Some(binding)
            })
            .count()
            != 2
        {
            continue;
        }
        for call in all
            .iter()
            .copied()
            .filter(|n| n.kind() == "call_expression")
        {
            let Some(member) = call
                .child_by_field_name("function")
                .filter(|n| n.kind() == "member_expression")
            else {
                continue;
            };
            if member
                .child_by_field_name("object")
                .and_then(|n| text(n, host_source))
                != Some(binding)
            {
                continue;
            }
            if let Some(password) = call
                .child_by_field_name("arguments")
                .and_then(|n| n.named_child(0))
                .and_then(|n| literal(n, host_source))
                .filter(|s| !s.is_empty() && s.len() <= 128)
            {
                if !passwords.contains(&password) {
                    passwords.push(password);
                }
                if passwords.len() >= 4 {
                    break;
                }
            }
        }
    }
    let mut out = Vec::new();
    let mut budget = 4;
    decrypt_layer(decoded, &passwords, &mut budget, 0, &[], &mut out);
    out
}
fn bounded_nodes(root: Node<'_>) -> Vec<Node<'_>> {
    let mut out = Vec::new();
    let mut cursor = root.walk();
    loop {
        out.push(cursor.node());
        if out.len() > MAX_NODES {
            return vec![];
        }
        if cursor.goto_first_child() || cursor.goto_next_sibling() {
            continue;
        }
        loop {
            if !cursor.goto_parent() {
                return out;
            }
            if cursor.goto_next_sibling() {
                break;
            }
        }
    }
}
fn envelope(value: &str) -> Option<(Vec<u8>, Vec<u8>, Vec<u8>)> {
    if value.len() > 256 * 1024 {
        return None;
    }
    let parts: Vec<_> = value.split(':').collect();
    let &[salt, iv, data] = parts.as_slice() else {
        return None;
    };
    let salt = STANDARD.decode(salt).ok()?;
    let iv = STANDARD.decode(iv).ok()?;
    let data = STANDARD.decode(data).ok()?;
    (salt.len() == 16 && iv.len() == 16 && data.len() >= 64 && data.len() % 16 == 0)
        .then_some((salt, iv, data))
}
fn decrypt_layer(
    source: &str,
    external_passwords: &[String],
    budget: &mut usize,
    depth: usize,
    chain: &[String],
    out: &mut Vec<(String, Vec<String>)>,
) {
    if depth >= 2
        || *budget == 0
        || source.len() > MAX_SOURCE
        || !source.contains("scryptSync")
        || !source.contains("aes-256-cbc")
    {
        return;
    }
    let Some(tree) = crate::script::javascript(source) else {
        return;
    };
    let nodes = bounded_nodes(tree.root_node());
    let mut candidates = Vec::new();
    // Prefer an explicit decrypt(envelope, password) pair in the same call.
    for call in nodes
        .iter()
        .copied()
        .filter(|n| n.kind() == "call_expression")
    {
        let Some(args) = call.child_by_field_name("arguments") else {
            continue;
        };
        if let &[blob, password] = children(args).as_slice()
            && let (Some(blob), Some(password)) = (
                literal(blob, source).filter(|s| envelope(s).is_some()),
                literal(password, source).filter(|s| !s.is_empty() && s.len() <= 128),
            )
        {
            candidates.push((blob, password));
        }
    }
    for n in nodes.iter().copied().filter(|n| n.kind() == "string") {
        let Some(blob) = literal(n, source).filter(|s| envelope(s).is_some()) else {
            continue;
        };
        for password in external_passwords.iter().take(4) {
            if !candidates.contains(&(blob.clone(), password.clone())) {
                candidates.push((blob.clone(), password.clone()));
            }
        }
        if candidates.len() >= 8 {
            break;
        }
    }
    for (blob, password) in candidates {
        if *budget == 0 {
            break;
        }
        *budget -= 1;
        let Some((salt, iv, ciphertext)) = envelope(&blob) else {
            continue;
        };
        let Ok(params) = scrypt::Params::new(14, 8, 1, 32) else {
            continue;
        };
        let mut key = [0u8; 32];
        if scrypt::scrypt(password.as_bytes(), &salt, &params, &mut key).is_err() {
            continue;
        }
        let Some(plain) = crate::aes_payload::decrypt_aes_256_cbc(&ciphertext, &key, &iv) else {
            continue;
        };
        let Ok(mut decoded) = String::from_utf8(plain) else {
            continue;
        };
        let mut next = chain.to_vec();
        next.extend(["scrypt".into(), "aes-256-cbc".into()]);
        if let Ok(bytes) = STANDARD.decode(&decoded)
            && let Ok(value) = String::from_utf8(bytes)
            && value.len() >= 64
            && value
                .bytes()
                .all(|b| matches!(b, b'\t' | b'\r' | b'\n' | 32..=126))
        {
            decoded = value;
            next.push("base64".into());
        }
        if decoded.len() < 64
            || !decoded
                .bytes()
                .all(|b| matches!(b, b'\t' | b'\r' | b'\n' | 32..=126))
        {
            continue;
        }
        // Retain only parser-confirmed executable source rather than arbitrary
        // successfully decrypted data or a lone identifier/string expression.
        let Some(tree) = crate::script::javascript(&decoded) else {
            continue;
        };
        if tree.root_node().has_error()
            || !bounded_nodes(tree.root_node()).iter().any(|n| {
                matches!(
                    n.kind(),
                    "call_expression" | "function_declaration" | "import_statement"
                )
            })
        {
            continue;
        }
        if out.iter().any(|(s, _)| s == &decoded) {
            continue;
        }
        out.push((decoded.clone(), next.clone()));
        decrypt_layer(&decoded, &[], budget, depth + 1, &next, out);
    }
}

#[cfg(test)]
#[allow(clippy::expect_used, reason = "invalid fixtures should fail the test")]
mod envelope_tests {
    use super::*;
    const PASSWORD: &str = "changed-fixture-password";
    const OUTER: &str = "import crypto from 'node:crypto'; const mode='aes-256-cbc'; function scryptSync(){} const envelope=\"AAECAwQFBgcICQoLDA0ODw==:EBESExQVFhcYGRobHB0eHw==:kCJ7pxz1RIJQRQV3nLUdGKxYWxjNCNpnxY9RDmrQC86DGP3n4zxU33u0I6o0Vmu8Usr5hPgL5Bs7h1GQ0VnyuYYexZyXSjvm0P/3l00RGTLtAc+3Gdy7QOMpaf+jOJujwn6lkuqkWfVJNv2NpDEr2X88GX+fMC6sygWBAEPDEO40v4iIvRU0pNgJj6jB5+Y6zk9pXtzkLd4PUZgltfVHyDZWr4mGuJ0ubciOmmMhFYZt1ONLoE7z0Bm3+HZ8JfZkDSMS9NDxDAKm9X6YTxe2cWWnpF28XRkdC1svu67ypR/fn05/M/bmQPf2PKfs+THHwyeXKVeE7V4JVj0vnhp+vAHvP/aNM57Kyv3Cg1dp8eeOoyzijPEraBrfBMkcbFwBduNmQbDc0aUMjttz0y9lhSHf5nhhu1mNBQxsVX3qqHyWJRIxTLeEGpQSd+X8dPNFschMbtAQ/T7KDOnnJlnZUN+mEggPKs6cNfBkBSFhlbIRdkmoW+5h60HFwIknHFuBTNpk+7QdrQGHbiDLrCLi3esTEco5MzL8MFHDoU4qDWY/oubOC/0kbE/8EFDDFr6DZUu05oQw1wqZezcYHG+v7ruXk2Hjdfp8766zyV7TiAfqy+S4mWNZ8f4hrZrBJ9iBPUWaVTjf8+aIDMJMGVGWtA==\";";
    const FINAL: &str = "export function fixture(){ return 'A harmless complete JavaScript module used to verify bounded static decryption'; }";
    fn extract(password: &str, receiver: &str) -> Vec<(String, Vec<String>)> {
        let host = format!(
            "const module=await import('{}'+['ignored'].join('')); {}.run('{}');",
            PREFIX, receiver, password
        );
        let tree = crate::script::javascript(&host).expect("parsed JavaScript fixture");
        encrypted_layers(
            &host,
            &tree,
            OUTER,
            host.find("import(").expect("fixture import expression") as u64,
        )
    }
    #[test]
    fn recovers_two_layers_with_changed_password_and_envelope() {
        let layers = extract(PASSWORD, "module");
        assert_eq!(layers.len(), 2);
        assert_eq!(layers[1].0, FINAL);
        assert_eq!(
            layers[1].1,
            vec!["scrypt", "aes-256-cbc", "base64", "scrypt", "aes-256-cbc"]
        );
    }
    #[test]
    fn rejects_wrong_password_and_unrelated_module_argument() {
        assert!(extract("wrong-password", "module").is_empty());
        assert!(extract(PASSWORD, "otherModule").is_empty());
    }
    #[test]
    fn rejects_invalid_envelope_before_deriving_keys() {
        assert!(envelope("YQ==:YQ==:YQ==").is_none());
        assert!(envelope("not-an-envelope").is_none());
    }
    #[test]
    fn enforces_key_attempt_and_recursion_limits() {
        let mut out = Vec::new();
        let mut budget = 0;
        decrypt_layer(OUTER, &[PASSWORD.into()], &mut budget, 0, &[], &mut out);
        assert!(out.is_empty());
        budget = 4;
        decrypt_layer(OUTER, &[PASSWORD.into()], &mut budget, 2, &[], &mut out);
        assert!(out.is_empty());
        budget = 1;
        decrypt_layer(OUTER, &[PASSWORD.into()], &mut budget, 0, &[], &mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(budget, 0);
    }
}
