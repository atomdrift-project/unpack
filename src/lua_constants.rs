//! Bounded Lua constant folding and public Prometheus string-cipher recovery.
//!
//! This walks a syntax tree, folds data-only constants and pure helper
//! permutations, discovers Prometheus LCG string-cipher parameters from
//! arithmetic structure, and replaces decoded string lookups in a returned
//! source view. It never runs Lua code.

mod constants;
mod prometheus;

use std::sync::LazyLock;
use tree_sitter::{Language, Tree};

const MAX_SOURCE: usize = 1024 * 1024;

static LUA: LazyLock<Language> = LazyLock::new(|| tree_sitter_lua::LANGUAGE.into());

/// `n` as an integer when it is whole and every integer up to it is exactly
/// representable (`|n| <= 2^53`). NaN, infinities and fractions give `None`, so
/// numbers from untrusted source never saturate into valid-looking values.
#[expect(
    clippy::cast_possible_truncation,
    reason = "checked whole and within +/-2^53"
)]
fn whole(n: f64) -> Option<i64> {
    const EXACT: f64 = 9_007_199_254_740_992.;
    if n.fract() == 0. && n.abs() <= EXACT {
        Some(n as i64)
    } else {
        None
    }
}

/// Whether [`decode`] could accept `source`: its textual gates, in one linear
/// scan, so a caller can skip parsing a source it would reject.
pub(crate) fn worth_parsing(source: &str) -> bool {
    source.len() <= MAX_SOURCE
        && source.contains('%')
        && source.contains('^')
        && source.contains("function")
        && source.contains("end")
}

/// An additional source view of a Lua `source` (at most 1 MiB, parsed into
/// `tree`) with folded constants and Prometheus-encrypted string lookups
/// replaced by their recovered literals, when the cipher parameters are
/// uniquely proved and corroborated by multiple decoded strings.
#[must_use]
pub fn decode(source: &str, tree: &Tree) -> Option<String> {
    if !worth_parsing(source) || *tree.language() != *LUA || tree.root_node().has_error() {
        return None;
    }
    let folded = constants::recover(tree, source, None);
    let cipher = folded.discovery.cipher()?;
    let second_tree = if folded.source == source {
        None
    } else {
        let reparsed = crate::script::lua(&folded.source)?;
        if reparsed.root_node().has_error() {
            return None;
        }
        Some(reparsed)
    };
    let pass2_tree = second_tree.as_ref().unwrap_or(tree);
    let recovered = constants::recover(pass2_tree, &folded.source, Some(cipher));
    // Parameter extraction is corroborated by several decoded cache lookups,
    // not by a malware keyword, filename, network address or campaign key.
    if recovered.decoded_strings < 4
        || recovered.decoded_bytes < 64
        || recovered.printable_bytes * 100 < recovered.decoded_bytes * 90
        || recovered.source == source
    {
        return None;
    }
    Some(recovered.source)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(source: &str) -> Option<Tree> {
        if source.len() > MAX_SOURCE {
            return None;
        }
        let tree = crate::script::lua(source)?;
        (!tree.root_node().has_error()).then_some(tree)
    }

    /// unpack must link the tree-sitter fork from the root manifest's
    /// `[patch.crates-io]`; a dependent that omits the patch gets upstream
    /// tree-sitter, whose parser lacks the fork's hostile-input bounds. The
    /// fork's `QueryCursor::pattern_exceeded` does not exist upstream, so
    /// this only compiles against the fork.
    #[test]
    fn links_the_patched_tree_sitter_fork() {
        let fork_only: fn(&tree_sitter::QueryCursor, usize) -> bool =
            tree_sitter::QueryCursor::pattern_exceeded;
        let _ = fork_only;
    }

    #[test]
    fn permutations_are_data_only() {
        let source = r#"local pack=function(t) local out="" for i=1,#t/2,1 do out=out..t[#t/2+t[i]] end return out end local message=pack({2,1,"world","hello "})"#;
        let t = parse(source).unwrap();
        let out = constants::recover(&t, source, None);
        assert!(
            out.source.contains(r#"local message="hello world""#),
            "{}",
            out.source
        );
    }

    #[test]
    fn unknown_calls_and_shadowed_helpers_are_not_folded() {
        let source = r#"local pack=function(t) local out="" for i=1,#t/2 do out=out..t[#t/2+t[i]] end return out end local function inner(pack) return pack({1,"unchanged"}) end os.execute("never run")"#;
        let t = parse(source).unwrap();
        let out = constants::recover(&t, source, None);
        assert!(out.source.contains(r#"return pack({1,"unchanged"})"#));
        assert!(out.source.contains(r#"os.execute("never run")"#));
    }

    #[test]
    fn arithmetic_parameter_discovery_does_not_depend_on_names() {
        for (m, a, k, key) in [
            (5, 12_345_678_901_u64, 3, 73),
            (17, 876_543_210_123_u64, 7, 147),
            (253, 1_234_567_890_123_u64, 11, 199),
        ] {
            let source = format!(
                "local function next45() local m={m} local a={a} return (state*m+a)%(2^45) end local function next8() return (small*{k})%257 end local function recipe() local rotation=small%32 local shifted=2^(13-rotation) return (state%4294967296)%256 end local function init(seed) local r=seed%(2^45) local t=seed%255+2 local previous={key} return r,t,previous end"
            );
            let t = parse(&source).unwrap();
            assert!(
                constants::recover(&t, &source, None)
                    .discovery
                    .cipher()
                    .is_some(),
                "{source}"
            );
        }
    }

    #[test]
    fn table_bootstrap_tracks_aliases_scopes_and_zero_truthiness() {
        let source = r#"local t={"first","second","third"} local alias=t
            for _,range in ipairs({{1,3}}) do while range[1]<range[2] do
                t[range[1]],t[range[2]],range[1],range[2]=t[range[2]],t[range[1]],range[1]+1,range[2]-1
            end end
            do local alias="shadow" local insert=table.insert local target=t
                for t=1,#target do local pieces={} local zero=0
                    if zero then insert(pieces,target[t]); insert(pieces,"!") end
                    target[t]=table.concat(pieces)
                end
            end
            local result=alias[1]..t[3]"#;
        let out = constants::recover(&parse(source).unwrap(), source, None);
        assert!(
            out.source.contains(r#"local result="third!first!""#),
            "{}",
            out.source
        );
    }

    #[test]
    fn captured_mutation_and_missing_parameters_are_not_folded() {
        let source = r#"local value="outside" local t={"old"}
            local function mutate() value="new" return value end
            local function parameter(value) return value end
            local a=mutate() local b=parameter() unknown(t) local c=t[1].."!""#;
        let out = constants::recover(&parse(source).unwrap(), source, None);
        assert!(out.source.contains("local a=mutate()"));
        assert!(out.source.contains("local b=parameter()"));
        assert!(out.source.contains("local c=t[1].."));
    }

    #[test]
    fn full_recovery_handles_independent_keys_and_names() {
        for (m, a, k, key) in [
            (5., 12_345_678_901., 3., 73),
            (17., 876_543_210_123., 7., 147),
            (253., 1_234_567_890_123., 11., 199),
        ] {
            let cipher = prometheus::Cipher {
                mul45: m,
                add45: a,
                mul8: k,
                key,
            };
            let mut source = format!(
                "local function evolve() return (state*{m}+{a})%(2^45) end local function smallstep() return (small*{k})%257 end local function recipe() local r=small%32 local shift=2^(13-r) return (state%4294967296)%256 end local function init(seed) local a=seed%(2^45) local b=seed%255+2 local feedback={key} return a,b,feedback end "
            );
            for (i, plain) in [
                "alpha independent constant",
                "beta independent constant",
                "gamma independent constant",
                "delta independent constant",
            ]
            .iter()
            .enumerate()
            {
                let seed = 817_263_541_209. + i as f64 * 111.;
                let bytes = cipher.encrypt(plain.as_bytes(), seed);
                let escaped: String = bytes.iter().map(|b| format!("\\{b:03}")).collect();
                source.push_str(&format!(
                    "local result{i}=cache[renamed(\"{escaped}\",{seed})] "
                ));
            }
            source = source
                .replace("state", &format!("state_{key}"))
                .replace("small", &format!("small_{key}"))
                .replace("seed", &format!("seed_{key}"))
                .replace("cache", &format!("cache_{key}"))
                .replace("renamed", &format!("decode_{key}"));
            let tree = parse(&source).unwrap();
            let decoded = decode(&source, &tree);
            assert!(decoded.is_some(), "{source}");
            assert!(
                decoded
                    .as_deref()
                    .unwrap()
                    .contains("gamma independent constant")
            );
            if key == 73 {
                let table = format!("local filler={{{}}} ", r#""\084","#.repeat(2000));
                let padded = format!(
                    "{table}local sub=string.sub local join=table.concat local floor=math.floor {source}"
                );
                let outcome = crate::try_all(padded.as_bytes(), &crate::Options::default());
                assert!(outcome.unpacked.iter().any(|u| {
                    u.method == "lua-constant-strings"
                        && std::str::from_utf8(&u.data)
                            .is_ok_and(|s| s.contains("gamma independent constant"))
                }));
            }
            let missing = source.replace(&format!("small_{key}%32"), &format!("small_{key}%31"));
            let missing_tree = parse(&missing).unwrap();
            assert!(decode(&missing, &missing_tree).is_none());
        }
    }

    #[test]
    fn unbounded_loops_and_input_sizes_fail_closed() {
        let source = "local t={1} while true do t[1]=t[1]+1 end local output=t[1]+2";
        let out = constants::recover(&parse(source).unwrap(), source, None);
        assert!(!out.source.contains("local output=(10003)"));
        assert!(parse(&" ".repeat(MAX_SOURCE + 1)).is_none());
    }

    #[test]
    fn captures_survive_parameter_shadowing_and_track_table_mutations() {
        let source = r#"local t={"one","two"} local function reader(i) return t[i] end
            for _,range in ipairs({{1,2}}) do while range[1]<range[2] do
                t[range[1]],t[range[2]],range[1],range[2]=t[range[2]],t[range[1]],range[1]+1,range[2]-1 end end
            local function other(t) return reader(1).."!" end"#;
        let out = constants::recover(&parse(source).unwrap(), source, None);
        assert!(out.source.contains(r#"return "two!""#), "{}", out.source);
        let source = r#"local t={"old"} local function mutate() t[1]="new" return t[1] end
            mutate() local function reader(i) return t[i] end local output=reader(1).."!""#;
        let out = constants::recover(&parse(source).unwrap(), source, None);
        assert!(
            out.source.contains("local output=reader(1).."),
            "{}",
            out.source
        );
    }

    #[test]
    fn loop_handles_large_data_and_stops_on_break() {
        let source = format!(
            "local input=\"{}\" local count=0 for i=1,#input do count=count+1 end local output=count+1",
            "a".repeat(11_000)
        );
        let out = constants::recover(&parse(&source).unwrap(), &source, None);
        assert!(out.source.contains("local output=(11001)"));
        let source = "local count=0 while true do count=count+1 if count==3 then break end end local output=count+1";
        let out = constants::recover(&parse(source).unwrap(), source, None);
        assert!(out.source.contains("local output=(4)"));
    }

    #[test]
    fn overwritten_standard_library_helpers_are_not_folded() {
        let source = r#"local chars=string.char string.char=untrusted local result=chars(65).."!""#;
        let out = constants::recover(&parse(source).unwrap(), source, None);
        assert!(
            out.source.contains("local result=chars(65).."),
            "{}",
            out.source
        );
    }

    #[test]
    fn passing_nested_tables_invalidates_captured_aliases() {
        let source = r#"local t={"original"} local wrapper={t} local function reader() return wrapper[1][1] end unknown({t}) local result=reader().."!""#;
        let out = constants::recover(&parse(source).unwrap(), source, None);
        assert!(
            out.source.contains("local result=reader().."),
            "{}",
            out.source
        );
    }

    #[test]
    fn worth_parsing_and_language_gate_reject_unrelated_inputs() {
        assert!(!worth_parsing("print('hello world')"));
        assert!(!worth_parsing("function f() return 1 + 2 end"));
        assert!(worth_parsing("local function f(x) return (x % 32) ^ 2 end"));
        let js = "function f(x) { return (x % 32) ^ 2; } // end";
        let js_tree = crate::script::javascript(js).unwrap();
        assert!(decode(js, &js_tree).is_none());
    }

    /// The folded source, from a tree the test thread's 2 MiB stack holds.
    fn fold(source: &str) -> String {
        let tree = parse(source).expect("syntax tree");
        constants::recover(&tree, source, None).source
    }

    #[test]
    fn deeply_nested_values_do_not_overflow_the_stack() {
        // Each loop nests one value per iteration; dropping them recursively
        // aborted the process.
        for step in [
            "local u={} table.insert(u,t) t=u",
            "t={function() return t end}",
        ] {
            let source = format!(
                "local t={{1}} for i=1,20000 do {step} end t=nil local done=1+1 return done"
            );
            assert!(fold(&source).contains("local done=(2)"), "{step}");
        }
    }

    #[test]
    fn loops_are_charged_for_the_bodies_they_enter() {
        // Each finishes only because the body is read once; every one of
        // these reread thousands of nodes per iteration.
        let locals: String = (0..500).map(|i| format!("local a{i} ")).collect();
        let bodies = [
            format!("for j=1,0 do {locals} end"),
            format!("g=function() {} end", "x=1 ".repeat(500)),
            "x=h()".to_owned(),
        ];
        for body in bodies {
            let source = format!(
                "local function h() for i=1,0 do local a={{{}}} end return 1 end
                 local t={{1}} local g=1 local x=1
                 for i=1,3000 do {body} end local done=x+1",
                "1,".repeat(900)
            );
            assert!(fold(&source).contains("local done=(2)"), "{body}");
        }
    }

    #[test]
    fn nested_callbacks_are_inspected_once() {
        // Inspecting each level twice took 2^24 visits.
        let source = format!(
            "{}local done=1+1 {}",
            "f(function() ".repeat(24),
            "end) ".repeat(24)
        );
        assert!(fold(&source).contains("local done=(2)"));
    }

    #[test]
    fn scopes_share_strings_and_library_names_stay_short() {
        // Forty nested scopes hold 200 names for one 128 KiB string.
        let names =
            |value: &str| -> String { (0..200).map(|i| format!("a{i}={value} ")).collect() };
        let source = format!(
            "s='aaaaaaaaaaaaaaaa' {}do for i=1,13 do s=s..s end {}end {}local done=#a199+1 x() {}",
            names("1"),
            names("s"),
            "do ".repeat(40),
            "end ".repeat(40)
        );
        assert!(fold(&source).contains("local done=(131073)"));
        // A member name that grew each time would reach 200 MB.
        let source = format!(
            "local m=math for i=1,20000 do m=m.{} end local done=1+1",
            "q".repeat(10_000)
        );
        assert!(fold(&source).contains("local done=(2)"));
    }

    #[test]
    fn table_writes_reach_every_alias() {
        // The first write copies a shared table, later ones may not.
        let source = r#"local t={"a","b"} local u=t
            for i=1,3 do t[i]="x" table.insert(u,"y") end
            local r=t[3]..u[4]..u[1] local s=#u+0
            local function reader() return t[1] end t[1]="z"
            local q=reader()..u[1]"#;
        let out = fold(source);
        assert!(out.contains(r#"local r="xyx""#), "{out}");
        assert!(out.contains("local s=(5)"), "{out}");
        assert!(out.contains(r#"local q="zz""#), "{out}");
    }
}
