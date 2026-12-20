use super::*;
/// Real VS Code extension droppers, or `None` without the hostile corpus.
fn base() -> Option<String> {
    crate::test_corpus::script("script/vsix-base64-proxies.js.zst")
}
fn rc4() -> Option<String> {
    crate::test_corpus::script("script/vsix-rc4-proxies.js.zst")
}
fn reduce(source: &str) -> Option<String> {
    decode(source, &crate::script::javascript(source)?)
}
#[test]
fn reduces_proved_plain_string_table_without_executing_code() {
    let source = r#"
function table() {
  const values = ['11a', '22b', 'Chrome', 'User Data', 'chrome.e', 'x5', 'x6', 'x7', 'x8', 'x9', 'x10', 'x11', 'x12', 'x13', 'x14', 'x15', 'x16', 'x17', 'x18', 'x19'];
  table = function() { return values; };
  return table();
}
function decode(i) { i = i - 16; const values = table(); let value = values[i]; return value; }
(function(t, expected) {
  const values = t();
  while (!![]) { try { const result = parseInt(decode(16)); if (result === expected) break; else values.push(values.shift()); } catch (e) { values.push(values.shift()); } }
})(table, 22);
console.log(decode(17), decode(18), decode(19));
"#;
    let out = reduce(source).expect("proved literal table rotation");
    assert!(out.contains("console.log(\"Chrome\", \"User Data\", \"chrome.e\")"));
    assert!(reduce(&source.replace("return value;", "return value + 'changed';")).is_none());
    assert!(
        reduce(&source.replace(
            "let value = values[i];",
            "let value = values[i], ignored = mutate();"
        ))
        .is_none()
    );
    assert!(
        reduce(&source.replace("const values = table();", "const values = table(mutate());"))
            .is_none()
    );
    assert!(reduce(&source.replace("})(table, 22);", "})(table, 999);")).is_none());
    let aliased = source
        .replace(
            "const values = t();",
            "const reader = decode, values = t();",
        )
        .replace("parseInt(decode(16))", "parseInt(reader(16))")
        .replace(
            "console.log(decode(17), decode(18), decode(19));",
            "const read = decode; console.log(read(17), read(18), read(19));",
        );
    let out = reduce(&aliased).expect("immutable decoder aliases");
    assert!(out.contains("console.log(\"Chrome\", \"User Data\", \"chrome.e\")"));
    assert!(reduce(&aliased.replace("const read = decode;", "let read = decode;")).is_none());
    assert!(
        reduce(&aliased.replace(
            "const read = decode;",
            "const read = decode; unknown(read);"
        ))
        .is_none()
    );
    let nested = aliased.replace(
        "const read = decode; console.log(read(17), read(18), read(19));",
        "const read = decode; function invoke() { const nested = read; console.log(nested(17), nested(18), nested(19)); }",
    );
    let out = reduce(&nested).expect("nested immutable decoder aliases");
    assert!(out.contains("console.log(\"Chrome\", \"User Data\", \"chrome.e\")"));
}
#[test]
fn coerces_radix_strings_without_parse_int_prefix_truncation() {
    for (text, want) in [
        ("0x20", 32.),
        ("0Xff", 255.),
        ("0o10", 8.),
        ("0b11", 3.),
        ("", 0.),
    ] {
        assert_eq!(Val::string(text.into()).numeric(), want);
    }
    for text in ["0x20junk", "-0x20", "32junk", "inf", "infinity"] {
        assert!(Val::string(text.into()).numeric().is_nan());
    }
}
#[test]
fn reduces_string_valued_offset_objects_and_obscured_rc4_modulus() {
    let Some(rc4) = rc4() else { return };
    let number_fields =
        regex::Regex::new(r"(:\s*)(0x[0-9a-fA-F]+)\b").expect("valid numeric-field pattern");
    let source = number_fields
        .replace_all(&rc4, r#"$1"$2""#)
        .to_string()
        .replace("0x100", "(0x80+0x80)");
    let out = reduce(&source).expect("constant string offsets and arithmetic RC4 bounds");
    assert!(out.contains("\"runInContext\""));
    assert!(out.contains("\"getSignaturesForAddress\""));
}
#[test]
fn reduces_mixed_decoders_sharing_the_checksum_table() {
    let source = include_str!("../testdata/vsix-string-table/mixed-decoders.js");
    let out = reduce(source).expect("mixed plain/RC4 table checksum");
    assert!(out.contains("\"child_process\""));
    assert!(out.contains("\"runInContext\""));
    assert!(out.contains("\"ordinary text\""));
    let overwritten = source.replace(
        "console.log",
        "B = function() { return 'changed'; }; console.log",
    );
    assert!(reduce(&overwritten).is_none());
    let escaped = source.replace(
        "console.log",
        "var leaked = Z(); leaked.reverse(); console.log",
    );
    assert!(reduce(&escaped).is_none());
    let nested_escape = source.replace(
        "var t = F[B];",
        "var t = F[B]; var leaked = Z(); leaked.reverse();",
    );
    assert!(reduce(&nested_escape).is_none());
    let shadowed = format!(
        "var offsets = {{a:0x1d2}}; function unrelated() {{ var offsets = {{}}; return offsets; }} {}",
        source.replace("B(0x1d2)", "B(offsets.a)")
    );
    let reduced = reduce(&shadowed).expect("independent shadowing object");
    assert!(reduced.contains("\"child_process\""));
    let escaped_object = format!("unknown(offsets); {}", shadowed);
    if let Some(reduced) = reduce(&escaped_object) {
        assert!(reduced.contains("B(offsets.a)"));
    }
}
#[test]
fn reduces_base64_proxy_chains_and_constant_string_joins() {
    let Some(base) = base() else { return };
    let out = reduce(&base).expect("recognized Base64 table");
    assert!(out.contains("require(\n      \"child_process\""));
    assert!(out.contains("--install-extension"));
    assert!(
        out.chars()
            .filter(|c| !c.is_whitespace())
            .collect::<String>()
            .contains("x(c,[\"--install-extension\",u,\"--force\"],F)"),
        "pure call forwarding should reduce"
    );
    assert!(out.contains("autoimport-smart-tool-2.5.8.vsix"));
}
#[test]
fn reduces_rc4_keys_through_numeric_proxies() {
    let Some(rc4) = rc4() else { return };
    let out = reduce(&rc4).expect("recognized RC4 table");
    assert!(out.contains("\"runInContext\""));
    assert!(out.contains("\"getSignaturesForAddress\""));
    assert!(out.contains("\"base64\""));
}
#[test]
fn rejects_unproved_rotation_and_nondecoder_lookalikes() {
    let Some(base) = base() else { return };
    let wrong = base.replace(
        "})(e, -0xb7fb3 + 0xb252c + 0x1 * 0x97d71);",
        "})(e, 9999999999);",
    );
    assert_ne!(wrong, base);
    assert!(reduce(&wrong).is_none());
    assert!(reduce(&base.replace("charAt", "readCharacter")).is_none());
}
#[test]
fn rejects_table_mutation_and_escaped_array_producers() {
    let Some(base) = base() else { return };
    assert!(reduce(&base.replace("return cR;", "cR.reverse(); return cR;")).is_none());
    let escaped = base.replace(
        "var l = require(\"fs\")",
        "const leaked = e(); leaked.reverse(); var l = require(\"fs\")",
    );
    assert_ne!(escaped, base);
    assert!(reduce(&escaped).is_none());
    let mutated = base.replace("const t = a();", "const t = a(); t.reverse();");
    assert_ne!(mutated, base);
    assert!(reduce(&mutated).is_none());
}
#[test]
fn retains_shadowed_proxy_calls_and_rejects_callable_reassignment() {
    let Some(base) = base() else { return };
    let shadowed = base.replace("function V(c) {", "function V(c) { let ad = unknown;");
    let out = reduce(&shadowed).expect("unshadowed calls still reduce");
    assert!(out.contains("let ad = unknown"));
    let changed = base.replace(
        "var l = require(\"fs\")",
        "f = unknown; var l = require(\"fs\")",
    );
    assert!(reduce(&changed).is_none());
    let changed = base.replace(
        "var l = require(\"fs\")",
        "const parseInt = unknown; var l = require(\"fs\")",
    );
    assert!(reduce(&changed).is_none());
}
#[test]
fn preserves_calls_shadowed_by_arrow_and_destructured_bindings() {
    let Some(base) = base() else { return };
    for parameter in ["ad", "(ad)", "({ad})"] {
        let extra =
            format!("function V(c) {{ const callback = {parameter} => ad(-239,-140,-156,-124);");
        let source = base.replace("function V(c) {", &extra);
        let out = reduce(&source).expect("other unshadowed lookups reduce");
        assert!(out.contains("ad(-239,-140,-156,-124)"), "{parameter}");
    }
}
#[test]
fn preserves_indirect_eval_and_async_forwarding() {
    let Some(base) = base() else { return };
    let source = base.replace("            x,", "            eval,");
    assert_ne!(source, base);
    let out = reduce(&source).expect("other lookups reduce");
    assert!(out.contains("z[\"vdfOy\"]("));
    let source = base.replace(
        "vdfOy: function (G, J, K, N)",
        "vdfOy: async function (G, J, K, N)",
    );
    assert_ne!(source, base);
    let out = reduce(&source).expect("other lookups reduce");
    assert!(out.contains("z[\"vdfOy\"]("));
}
#[test]
fn integer_conversion_uses_javascript_wrapping() {
    assert_eq!(js_i32(4294967297.0), 1);
    assert_eq!(js_i32(2147483648.0), i32::MIN);
    assert_eq!(js_i32(-4294967297.0), -1);
    assert_eq!(js_i32(f64::NAN), 0);
}
#[test]
fn preserves_dynamic_calls_and_side_effecting_proxies() {
    let Some(base) = base() else { return };
    let source = base.replace(
        "function ae(a, c, t, u) {",
        "function ae(a, c, t, u) { audit();",
    );
    let out = reduce(&source).expect("other safe proxies still reduce");
    assert!(out.contains("ae(0x415, 0x3aa, 0x3a3, 0x472)"));
    let source = base.replace(
        "ad(-0xef, -0x8c, -0x9c, -0x7c)",
        "ad(-0xef, readKey(), -0x9c, -0x7c)",
    );
    let out = reduce(&source).expect("remaining constants reduce");
    assert!(out.contains("ad(-0xef, readKey(), -0x9c, -0x7c)"));
}
fn escaped_terminal_fixture() -> Option<String> {
    let source = base()?
        .replace(
            "function activate(context) {",
            "function activate(context, e) {",
        )
        .replace(
            "}\nexports.activate = activate;",
            "return external(e);\n}\nexports.activate = activate;",
        );
    Some(source)
}
#[test]
fn recovers_only_immediate_prefix_before_terminal_producer_escape() {
    let Some(input) = escaped_terminal_fixture() else {
        return;
    };
    assert!(input.contains("return external(e);"));
    let out = reduce(&input).expect("stable immediate prefix");
    assert!(out.contains("https://github.com/francesca898/dqwffqw/releases/download/vsx/autoimport-smart-tool-2.5.8.vsix"));
    assert!(out.contains("return external(e);"));
    assert!(
        !out.contains("\"--install-extension\""),
        "deferred installer bodies must remain unreduced after an escape"
    );
}
#[test]
fn accepts_a_simple_parameter_shadowed_by_the_table_function() {
    let Some(base) = base() else { return };
    let input = base.replace(
        "function activate(context) {",
        "function activate(context, e) {",
    );
    assert!(
        reduce(&input)
            .expect("body function shadows parameter")
            .contains("--install-extension")
    );
}
#[test]
fn rejects_earlier_producer_escape_and_mutation_even_with_terminal_return() {
    let Some(fixture) = escaped_terminal_fixture() else {
        return;
    };
    for extra in ["external(e);", "e().push('mutation');"] {
        let input = fixture.replace(
            "return external(e);",
            &format!("{extra} return external(e);"),
        );
        assert!(reduce(&input).is_none(), "{extra}");
    }
}
#[test]
fn terminal_escape_does_not_rewrite_nested_function_bodies() {
    let Some(input) = escaped_terminal_fixture() else {
        return;
    };
    let out = reduce(&input).expect("stable prefix");
    fn deferred(source: &str) -> String {
        let tree = crate::script::javascript(source).expect("parsed JavaScript fixture");
        let node = nodes(tree.root_node())
            .expect("fixture within AST node limit")
            .into_iter()
            .find(|n| {
                n.kind() == "function_declaration"
                    && function_name(*n, source).as_deref() == Some("W")
            })
            .expect("deferred fixture function");
        text(node, source)
            .expect("deferred fixture function source")
            .to_owned()
    }
    let original = deferred(&input);
    let retained = deferred(&out);
    assert_eq!(original, retained);
}
/// The self-redefining decoder current javascript-obfuscator releases emit:
/// the outer function reads the table once and replaces itself with the
/// index-adjusting reader, reached through offset-shifting wrappers.
const LAZY: &str = r"'use strict';
function a1_0x5e(){const v=['x19','44a','22b','Chrome','User Data','chrome.e','eval','raw.githubusercontent.com','x8','x9','x10','x11','x12','x13','x14','x15','x16','x17','x18','x20','x21','x22'];a1_0x5e=function(){return v;};return a1_0x5e();}
(function(t,e){function w(x,y){return a1_0x2f(y-0x7,x);}const a=t();while(!![]){try{const c=parseInt(w(0x1,0x17))/0x1+-parseInt(w(0x2,0x18))/0x2;if(c===e)break;else a['push'](a['shift']());}catch(f){a['push'](a['shift']());}}}(a1_0x5e,0x21));
function a1_0x41(p,q){return a1_0x2f(q-0x3,p);}
function a1_0x2f(p,q){const r=a1_0x5e();return a1_0x2f=function(s,u){s=s-0x10;let v=r[s];return v;},a1_0x2f(p,q);}
function run(){function k(m,n){return a1_0x41(m,n- -0x2);}console.log(k(0x0,0x13),a1_0x41(0x0,0x16)+a1_0x41(0x0,0x17));globalThis[a1_0x41(0x1,0x18)](a1_0x41(0x1,0x19));}
";
#[test]
fn reduces_self_redefining_decoder_through_offset_wrappers() {
    let out = reduce(LAZY).expect("lazy decoder with proved rotation");
    assert!(
        out.contains(r#"console.log("Chrome","User Datachrome.e")"#),
        "{out}"
    );
    assert!(
        out.contains(r#"globalThis["eval"]("raw.githubusercontent.com")"#),
        "{out}"
    );
    let split = LAZY.replace(
        "globalThis[",
        "require('chi'+'ld_'+'pro'+'cess');globalThis[",
    );
    let out = reduce(&split).expect("split strings beside lookups");
    assert!(out.contains(r#"require("child_process")"#), "{out}");
    // A default value is evaluated in the enclosing scope; it declares nothing.
    let defaults = LAZY.replace(
        "function run(){",
        "function late(z=a1_0x41(0x0,0x13),{y:w=a1_0x41(0x0,0x16)}={}){return z+w;}function run(){",
    );
    let out = reduce(&defaults).expect("lookups in parameter defaults");
    assert!(
        out.contains(r#"function late(z="44a",{y:w="User Data"}={})"#),
        "{out}"
    );
    // Destructuring into properties reads the alias; destructuring into the
    // alias writes it.
    let aliased = LAZY
        .replace(
            "function run(){function k(m,n){return a1_0x41(m,n- -0x2);}",
            "function run(){var o={},k=a1_0x2f;[o[k(0x13)],o.b]=[1,2];",
        )
        .replace("k(0x0,0x13)", "k(0x12)");
    let out = reduce(&aliased).expect("var alias read by a destructuring target");
    assert!(
        out.contains(r#"[o["User Data"],o.b]=[1,2];console.log("Chrome","#),
        "{out}"
    );
    // A written alias is no alias: the decoder escapes into a variable.
    assert!(reduce(&aliased.replace("o.b]=[1,2]", "k]=[1,2]")).is_none());
    assert!(reduce(&aliased.replace("o.b]=[1,2]", "o.b]=[1,2];for(k in o);")).is_none());
    // A parameter named like a wrapper still shadows it.
    let shadowed = LAZY.replace(
        "function run(){",
        "console.log(a1_0x41(0x0,0x13),a1_0x41(0x0,0x16),a1_0x41(0x0,0x17));function run(a1_0x41=unknown){",
    );
    let out = reduce(&shadowed).expect("unshadowed lookups reduce");
    assert!(
        out.contains(r#"console.log("44a","User Data","chrome.e")"#),
        "{out}"
    );
    assert!(
        out.contains("console.log(k(0x0,0x13),a1_0x41(0x0,0x16)"),
        "{out}"
    );
}
#[test]
fn rejects_lazy_decoder_lookalikes() {
    for (from, to) in [
        // The rotation target is never reached: every rotation is tried once.
        ("(a1_0x5e,0x21)", "(a1_0x5e,0x7777)"),
        // The reader transforms the value.
        ("return v;},a1_0x2f", "return v+'x';},a1_0x2f"),
        // The first call must forward the outer parameters unchanged.
        ("a1_0x2f(p,q);}", "a1_0x2f(q,p);}"),
        // Extra work before the redefinition.
        (
            "const r=a1_0x5e();return",
            "const r=a1_0x5e();audit();return",
        ),
        // The decoder is replaced again elsewhere.
        ("function run(){", "a1_0x2f=unknown;function run(){"),
        // The redefinition must target the decoder itself.
        ("return a1_0x2f=function", "return a1_0x41=function"),
        // The table escapes the reader.
        ("let v=r[s];", "let v=r[s];r.reverse();"),
    ] {
        let changed = LAZY.replace(from, to);
        assert_ne!(changed, LAZY, "{from}");
        assert!(reduce(&changed).is_none(), "{from} -> {to}");
    }
}
/// Fails if the work started at `started` was not cheap. The slowest case
/// takes ~0.7 s in a debug build sharing the CPU with the whole suite, so
/// the ceiling leaves room for a loaded host while still catching a
/// super-linear regression, which costs minutes on a maximal table.
#[track_caller]
fn assert_cheap(started: std::time::Instant) {
    let elapsed = started.elapsed();
    assert!(
        elapsed < std::time::Duration::from_secs(10),
        "took {elapsed:?}"
    );
}
#[test]
fn adversarial_tables_bail_out_cheaply() {
    // Truncated mid-table.
    for cut in [40, 120, 200, LAZY.len() / 2, LAZY.len() - 30] {
        let _ = reduce(LAZY.get(..cut).expect("ASCII fixture"));
    }
    // A maximal table with an unreachable target: bounded by the table size
    // and the evaluation fuel, not by the checksum.
    let entries: Vec<String> = (0..MAX_TABLE).map(|i| format!("'{i}x'")).collect();
    let huge = LAZY
        .replace(
            "const v=['x19'",
            &format!("const v=[{},'x19'", entries.join(",")),
        )
        .replace("(a1_0x5e,0x21)", "(a1_0x5e,-0x1)");
    let started = std::time::Instant::now();
    assert!(reduce(&huge).is_none());
    assert_cheap(started);
    let mut bounded: Vec<String> = (0..MAX_TABLE - 30).map(|i| format!("'{i}x'")).collect();
    bounded.push("'x19'".into());
    let unreachable = LAZY
        .replace("const v=['x19'", &format!("const v=[{}", bounded.join(",")))
        .replace("(a1_0x5e,0x21)", "(a1_0x5e,-0x1)");
    let started = std::time::Instant::now();
    assert!(reduce(&unreachable).is_none());
    assert_cheap(started);
    // More aliases than decoders are kept, each written once.
    let aliases: String = (0..=MAX_DECODERS)
        .map(|i| format!("var k{i}=a1_0x2f;k{i}=0;"))
        .collect();
    let flooded = LAZY.replace("function run(){", &format!("function run(){{{aliases}"));
    let started = std::time::Instant::now();
    assert!(reduce(&flooded).is_none());
    let unwritten = flooded.replace("=0;", ";");
    assert!(reduce(&unwritten).is_none());
    assert_cheap(started);
}
#[test]
fn producer_text_gate_matches_minified_and_formatted_producers() {
    for yes in [
        "function a(){const v=[];a=function(){return v;};return a();}",
        "function e() {\n  const cR = [];\n  e = function () {\n    return cR;\n  };\n  return e();\n}",
        "x$=function(){return v},return x$()",
    ] {
        assert!(producer_text(yes), "{yes}");
    }
    for no in [
        "a=function(){return v;};return b();",
        "a==function(){return v;};return a();",
        "a=function(x){return v;};return a();",
        "a=function(){return v;};return a(1);",
        "=function(){return v;};return ();",
        "function",
        "=function",
        "a=function(){return",
        "",
    ] {
        assert!(!producer_text(no), "{no}");
    }
    let long = format!(
        "{}=function(){{return v;}};return {}();",
        "a".repeat(300),
        "a".repeat(300)
    );
    assert!(!producer_text(&long));
}
#[test]
fn reduces_log_electron_lazy_decoder_excerpt() {
    // An Electron stealer's bundle: a 3168-entry table, an 11-term checksum,
    // and every lookup through a swapped-argument offset wrapper.
    let Some(source) =
        crate::test_corpus::script("script/obfuscator-io-lazy-decoder-excerpt.js.zst")
    else {
        return;
    };
    let out = reduce(&source).expect("proved rotation");
    assert!(out.contains(r#"const name="log-electron";"#));
    assert!(out.contains(r#"const repository="carfulot/log-electron";"#));
    assert!(out.contains(
        r#"const testing="https://raw.githubusercontent.com/carfulot/log-electron/master/src/core/testing";"#
    ));
    // The checksum is never rewritten.
    assert!(out.contains("parseInt(_0x14ecfa(0xb4f,0xbe1))"));
}
#[test]
fn objects_written_through_patterns_or_with_unknown_keys_stay_unreduced() {
    let Some(base) = base() else { return };
    assert_eq!(reduce(&base).expect("baseline").matches("b5.a").count(), 0);
    let declared = "const b5 = {";
    for source in [
        base.replacen(declared, &format!("[b5.a] = [0]; {declared}"), 1),
        base.replacen(declared, &format!("({{ v: b5.a }} = {{}}); {declared}"), 1),
        base.replacen(declared, &format!("for (b5.a in {{}}); {declared}"), 1),
        base.replacen(declared, "const b5 = { ...extra,", 1),
        base.replacen(declared, "const b5 = { [k]: 1,", 1),
    ] {
        let out = reduce(&source).expect("other lookups still reduce");
        assert!(out.matches("b5.a").count() > 1, "b5 was reduced");
    }
}
#[test]
fn numbers_print_and_parse_as_javascript_does() {
    for (n, text) in [
        (123.0, "123"),
        (-0.0, "0"),
        (0.1, "0.1"),
        (1.5e-6, "0.0000015"),
        (1e-7, "1e-7"),
        (1e20, "100000000000000000000"),
        (1e21, "1e+21"),
        (-2.5e-8, "-2.5e-8"),
        (f64::INFINITY, "Infinity"),
        (f64::NEG_INFINITY, "-Infinity"),
        (f64::NAN, "NaN"),
    ] {
        assert_eq!(js_number_text(n), text, "{n}");
    }
    for (text, n) in [
        ("  12px", 12.0),
        ("\u{feff}-7", -7.0),
        ("0x1f", 31.0),
        ("-0X10", -16.0),
        ("08", 8.0),
    ] {
        assert_eq!(parse_int(text).to_bits(), f64::to_bits(n), "{text}");
    }
    for text in ["", "px", "-", "0x", "\u{85}1"] {
        assert!(parse_int(text).is_nan(), "{text:?}");
    }
}
#[test]
fn many_lookups_and_deep_nesting_stay_linear() {
    let table = r#"
function table() {
  const values = ['11a', '22b', 'Chrome', 'User Data', 'chrome.e', 'x5', 'x6', 'x7', 'x8', 'x9', 'x10', 'x11', 'x12', 'x13', 'x14', 'x15', 'x16', 'x17', 'x18', 'x19'];
  table = function() { return values; };
  return table();
}
function decode(i) { i = i - 16; const values = table(); let value = values[i]; return value; }
(function(t, expected) {
  const values = t();
  while (!![]) { try { const result = parseInt(decode(16)); if (result === expected) break; else values.push(values.shift()); } catch (e) { values.push(values.shift()); } }
})(table, 22);
"#;
    // Each nested function holds a same-named, written object: every scope
    // and object query once walked up the whole nest.
    let depth = 2_000;
    let mut source = table.to_owned();
    for _ in 0..depth {
        source.push_str("function f() { const o = {k: 'v'}; o.k = 'w';\n");
    }
    for _ in 0..20_000 {
        source.push_str("console.log(decode(18));\n");
    }
    source.push_str(&"}".repeat(depth));
    let started = std::time::Instant::now();
    let out = reduce(&source).expect("proved rotation");
    assert_cheap(started);
    assert_eq!(out.matches("console.log(\"User Data\")").count(), 20_000);
}
