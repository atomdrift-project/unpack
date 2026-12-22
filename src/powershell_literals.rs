//! Bounded constant reconstruction for PowerShell character-table obfuscation.
//! Only literal arithmetic and explicit character joins are interpreted. No
//! PowerShell runtime, sample functions, or external resources are invoked.

use std::collections::HashMap;

use regex::Regex;

#[derive(Clone, Copy)]
struct Rational(i128, i128);

/// Arithmetic steps one script may take: bytes parsed and reduction steps.
/// Expressions that never become an integer are evaluated again each pass,
/// and reducing two large coprime numbers takes hundreds of steps.
const MAX_STEPS: usize = 32_000_000;

impl Rational {
    fn new(mut n: i128, mut d: i128, steps: &mut usize) -> Option<Self> {
        if d == 0 {
            return None;
        }
        if d < 0 {
            n = n.checked_neg()?;
            d = d.checked_neg()?;
        }
        let (mut a, mut b) = (n.checked_abs()?, d);
        while b != 0 {
            *steps = steps.checked_sub(1)?;
            (a, b) = (b, a % b);
        }
        Some(Self(n / a, d / a))
    }

    fn combine(self, rhs: Self, op: u8, steps: &mut usize) -> Option<Self> {
        let Self(a, b) = self;
        let Self(c, d) = rhs;
        match op {
            b'+' => Self::new(
                a.checked_mul(d)?.checked_add(c.checked_mul(b)?)?,
                b.checked_mul(d)?,
                steps,
            ),
            b'-' => Self::new(
                a.checked_mul(d)?.checked_sub(c.checked_mul(b)?)?,
                b.checked_mul(d)?,
                steps,
            ),
            b'*' => Self::new(a.checked_mul(c)?, b.checked_mul(d)?, steps),
            b'/' => Self::new(a.checked_mul(d)?, b.checked_mul(c)?, steps),
            _ => None,
        }
    }
}

struct Arithmetic<'a> {
    bytes: &'a [u8],
    pos: usize,
    steps: &'a mut usize,
}

impl Arithmetic<'_> {
    fn whitespace(&mut self) {
        while self
            .bytes
            .get(self.pos)
            .is_some_and(u8::is_ascii_whitespace)
        {
            self.pos += 1;
        }
    }

    fn expression(&mut self, depth: usize) -> Option<Rational> {
        let mut left = self.product(depth)?;
        loop {
            self.whitespace();
            let Some(&op @ (b'+' | b'-')) = self.bytes.get(self.pos) else {
                break;
            };
            self.pos += 1;
            left = left.combine(self.product(depth)?, op, self.steps)?;
        }
        Some(left)
    }

    fn product(&mut self, depth: usize) -> Option<Rational> {
        let mut left = self.value(depth)?;
        loop {
            self.whitespace();
            let Some(&op @ (b'*' | b'/')) = self.bytes.get(self.pos) else {
                break;
            };
            self.pos += 1;
            left = left.combine(self.value(depth)?, op, self.steps)?;
        }
        Some(left)
    }

    fn value(&mut self, depth: usize) -> Option<Rational> {
        if depth > 32 {
            return None;
        }
        self.whitespace();
        match *self.bytes.get(self.pos)? {
            b'+' | b'-' => {
                let negative = self.bytes.get(self.pos) == Some(&b'-');
                self.pos += 1;
                let Rational(n, d) = self.value(depth + 1)?;
                Some(Rational(if negative { n.checked_neg()? } else { n }, d))
            }
            b'(' => {
                self.pos += 1;
                let result = self.expression(depth + 1)?;
                self.whitespace();
                if self.bytes.get(self.pos) != Some(&b')') {
                    return None;
                }
                self.pos += 1;
                Some(result)
            }
            _ => {
                let mut n = 0i128;
                let mut d = 1i128;
                let mut decimal = false;
                let mut digits = 0;
                while let Some(&b) = self.bytes.get(self.pos) {
                    if b == b'.' && !decimal {
                        decimal = true;
                    } else if b.is_ascii_digit() {
                        n = n.checked_mul(10)?.checked_add(i128::from(b - b'0'))?;
                        if decimal {
                            d = d.checked_mul(10)?;
                        }
                        digits += 1;
                    } else {
                        break;
                    }
                    self.pos += 1;
                }
                if digits == 0 {
                    return None;
                }
                Rational::new(n, d, self.steps)
            }
        }
    }
}

fn integer_literal(expression: &str, steps: &mut usize) -> Option<i128> {
    *steps = steps.checked_sub(expression.len())?;
    let mut parser = Arithmetic {
        bytes: expression.as_bytes(),
        pos: 0,
        steps,
    };
    let Rational(n, d) = parser.expression(0)?;
    parser.whitespace();
    (parser.pos == parser.bytes.len() && d == 1).then_some(n)
}

fn character_string(numbers: &str, steps: &mut usize) -> Option<String> {
    if numbers.len() > 262_144 {
        return None;
    }
    let units = numbers
        .split(',')
        .map(|part| integer_literal(part, steps).and_then(|n| u16::try_from(n).ok()))
        .collect::<Option<Vec<_>>>()?;
    if units.len() > 65_536 {
        return None;
    }
    String::from_utf16(&units).ok()
}

fn quote(value: &str) -> String {
    format!("'{}'", value.replace('\'', "''"))
}

/// Largest rendering produced. Alias and type expansions can lengthen the
/// script, so each spends from what remains of this.
const MAX_RENDERED: usize = 4 * 1024 * 1024;
/// Most registered string-type aliases matched in constructor calls.
const MAX_STRING_TYPES: usize = 64;

/// Longest type alias resolved; a pattern built from a longer one could pass
/// the size limit for regexes, and lose every other alias with it.
const MAX_ALIAS: usize = 256;

/// `replacement`, when what it adds over `original` fits in `room`.
fn charge(room: &mut usize, original: &str, replacement: String) -> Option<String> {
    *room = room.checked_sub(replacement.len().saturating_sub(original.len()))?;
    Some(replacement)
}

/// Whether the byte before `at` binds a parenthesized group as an argument
/// or operand (`.Substring(5)`, `$(1)`, `-bxor(7)`), which must keep its
/// parentheses to mean the same thing.
fn attached(rendered: &str, at: usize) -> bool {
    at.checked_sub(1)
        .and_then(|i| rendered.as_bytes().get(i))
        .is_some_and(|&b| b.is_ascii_alphanumeric() || b"_$.)]".contains(&b))
}

/// The script with its character tables, literal arithmetic, aliases and
/// type registrations resolved, when at least three character strings were
/// rebuilt. An analysis rendering of a script of at most 2 MiB; the result
/// is never meant to run.
#[must_use]
pub fn recover(data: &[u8]) -> Option<String> {
    if data.len() > 2 * 1024 * 1024 {
        return None;
    }
    let has = |needle: &[u8]| crate::powershell_payloads::contains_ignore_ascii_case(data, needle);
    if !has(b"[char]") && !has(b"[char[]]") {
        return None;
    }
    let source = std::str::from_utf8(data).ok()?;
    let arithmetic = static_regex!(r"\(([0-9\s+*/.\-]{1,8192})\)")?;
    let joined = static_regex!(r#"(?i)\[char\[\]\]\s*@\(([0-9,\s-]+)\)\s*-join\s*(?:''|"")"#)?;
    let pipeline = static_regex!(
        r"(?i)-join\s*\(@\(([0-9,\s-]+)\)\s*\|\s*([\w-]+)\s*\{\s*\[char\]\s*\$_\s*\}\s*\)"
    )?;
    let alias = static_regex!(r"(?i)&\s*\(*'set-alias'\)*\s+(\w+)\s+\(*'([^']+)'\)*")?;
    let type_alias = static_regex!(r"(?i)::Add\(\(*'([^']+)'\)*,\s*\[type\]\(*'([^']+)'\)*\)")?;
    let mut aliases = HashMap::<String, String>::new();
    let mut types = HashMap::<String, String>::new();
    let mut rendered = source.to_string();
    let mut count = 0;
    let mut steps = MAX_STEPS;
    // The constructor pattern names the string types; rebuilt when they change.
    let mut constructor: Option<(String, Regex)> = None;
    for _ in 0..64 {
        let previous = rendered.clone();
        rendered = arithmetic
            .replace_all(&rendered, |c: &regex::Captures<'_>| {
                let start = c.get(0).map_or(0, |m| m.start());
                if start
                    .checked_sub(1)
                    .is_some_and(|i| rendered.as_bytes().get(i) == Some(&b'@'))
                {
                    return c[0].to_string();
                }
                match integer_literal(&c[1], &mut steps) {
                    Some(n) if attached(&rendered, start) => format!("({n})"),
                    Some(n) => n.to_string(),
                    None => c[0].to_string(),
                }
            })
            .into_owned();
        rendered = joined
            .replace_all(&rendered, |c: &regex::Captures<'_>| {
                character_string(&c[1], &mut steps).map_or_else(
                    || c[0].to_string(),
                    |s| {
                        count += 1;
                        quote(&s)
                    },
                )
            })
            .into_owned();
        rendered = pipeline
            .replace_all(&rendered, |c: &regex::Captures<'_>| {
                let command = c[2].to_ascii_lowercase();
                if aliases
                    .get(&command)
                    .map_or(command.as_str(), String::as_str)
                    != "foreach-object"
                {
                    return c[0].to_string();
                }
                character_string(&c[1], &mut steps).map_or_else(
                    || c[0].to_string(),
                    |s| {
                        count += 1;
                        quote(&s)
                    },
                )
            })
            .into_owned();
        for c in alias.captures_iter(&rendered) {
            aliases.insert(c[1].to_ascii_lowercase(), c[2].to_ascii_lowercase());
        }
        for c in type_alias.captures_iter(&rendered) {
            if c[1].len() > MAX_ALIAS {
                continue;
            }
            types.insert(c[1].to_ascii_lowercase(), c[2].to_string());
        }
        let mut aliases_of_string: Vec<_> = types
            .iter()
            .filter(|(_, v)| matches!(v.to_ascii_lowercase().as_str(), "string" | "system.string"))
            .map(|(k, _)| k.as_str())
            .collect();
        aliases_of_string.sort_unstable();
        let string_types = ["string", "system.string"]
            .into_iter()
            .chain(aliases_of_string.into_iter().take(MAX_STRING_TYPES))
            .map(regex::escape)
            .collect::<Vec<_>>()
            .join("|");
        if constructor
            .as_ref()
            .is_none_or(|(key, _)| *key != string_types)
        {
            let pattern = Regex::new(&format!(
                r"(?i)\[(?:{string_types})\]::(?:new|\(*'new'\)*)\(@\(([0-9,\s-]+)\)\)"
            ))
            .ok()?;
            constructor = Some((string_types, pattern));
        }
        let Some((_, pattern)) = &constructor else {
            return None;
        };
        rendered = pattern
            .replace_all(&rendered, |c: &regex::Captures<'_>| {
                character_string(&c[1], &mut steps).map_or_else(
                    || c[0].to_string(),
                    |s| {
                        count += 1;
                        quote(&s)
                    },
                )
            })
            .into_owned();
        if rendered == previous {
            break;
        }
    }
    if count < 3 {
        return None;
    }
    // Resolve literal type registrations; alias bindings remain in the output
    // as corroboration. This is an analysis rendering, never executed.
    let mut room = MAX_RENDERED.saturating_sub(rendered.len());
    let mut overflow = false;
    let type_reference = static_regex!(r"\[([A-Za-z][A-Za-z0-9_]*)\]")?;
    rendered = type_reference
        .replace_all(&rendered, |c: &regex::Captures<'_>| {
            types
                .get(&c[1].to_ascii_lowercase())
                .and_then(|t| charge(&mut room, &c[0], format!("[{t}]")))
                .unwrap_or_else(|| {
                    overflow |= types.contains_key(&c[1].to_ascii_lowercase());
                    c[0].to_string()
                })
        })
        .into_owned();
    let command_reference = static_regex!(r"(^|[^A-Za-z0-9_$])([A-Za-z][A-Za-z0-9_]*)\b")?;
    rendered = command_reference
        .replace_all(&rendered, |c: &regex::Captures<'_>| {
            aliases
                .get(&c[2].to_ascii_lowercase())
                .and_then(|command| charge(&mut room, &c[0], format!("{}{command}", &c[1])))
                .unwrap_or_else(|| {
                    overflow |= aliases.contains_key(&c[2].to_ascii_lowercase());
                    c[0].to_string()
                })
        })
        .into_owned();
    // A rendering cut short would show only some expansions.
    if overflow {
        return None;
    }
    let literal_wrapper = static_regex!(r"\(('(?:[^']|'')*')\)")?;
    for _ in 0..8 {
        let normalized = literal_wrapper
            .replace_all(&rendered, |c: &regex::Captures<'_>| {
                let preceding = c
                    .get(0)
                    .and_then(|m| m.start().checked_sub(1))
                    .and_then(|i| rendered.as_bytes().get(i).copied());
                if preceding.is_some_and(|b| b.is_ascii_alphanumeric() || b"_'\"]):".contains(&b)) {
                    c[0].to_string()
                } else {
                    c[1].to_string()
                }
            })
            .into_owned();
        if normalized == rendered {
            break;
        }
        rendered = normalized;
    }
    let member = static_regex!(r"(::|\.)\('([A-Za-z][A-Za-z0-9_]*)'\)")?;
    rendered = member.replace_all(&rendered, "$1$2").into_owned();
    Some(rendered)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rebuilds_character_tables_and_literal_arithmetic() {
        let script = "$a = [char[]]@(87,114,105,116,101) -join ''\n\
                      $b = [char[]]@((40+5),79) -join ''\n\
                      $c = [char[]]@(72,111,115,116) -join ''\n";
        assert_eq!(
            recover(script.as_bytes()).as_deref(),
            Some("$a = 'Write'\n$b = '-O'\n$c = 'Host'\n")
        );
        let two = script.lines().take(2).collect::<Vec<_>>().join("\n");
        assert_eq!(recover(two.as_bytes()), None, "fewer than three tables");
        assert_eq!(
            integer_literal("(7*6)/2+0.5*2", &mut { MAX_STEPS }),
            Some(22)
        );
        assert_eq!(integer_literal("1/3", &mut { MAX_STEPS }), None);
        assert_eq!(integer_literal("1/0", &mut { MAX_STEPS }), None);
    }

    #[test]
    fn keeps_argument_parentheses_and_bounds_alias_expansion() {
        let tables = "$a = [char[]]@(72,105) -join ''\n$b = [CHAR[]]@(72,105) -join ''\n$c = [char[]]@(72,105) -join ''\n";
        let script = format!("{tables}$s.Substring((2+3))\n$t = (2+3)\n");
        let out = recover(script.as_bytes()).unwrap_or_default();
        assert!(out.contains("$s.Substring(5)"), "{out}");
        assert!(out.contains("$t = 5"), "{out}");
        // One alias of 64 KiB used 100 000 times would render 6 GiB.
        let alias = format!("&('set-alias') x ('{}')\n", "y".repeat(65_536));
        let bomb = format!("{tables}{alias}{}", "x ".repeat(100_000));
        assert_eq!(recover(bomb.as_bytes()), None);
    }

    const TABLES: &str = "[char[]]@(65,66,67) -join ''\n";

    #[test]
    fn a_long_type_alias_does_not_hide_the_tables() {
        let source = format!(
            "{}::Add('{}',[type]'string')",
            TABLES.repeat(3),
            "k".repeat(100_000)
        );
        assert!(recover(source.as_bytes()).is_some_and(|text| text.contains("'ABC'")));
    }

    /// Reducing two consecutive Fibonacci numbers takes the most steps.
    #[test]
    fn arithmetic_is_charged_for_its_reductions() {
        let (mut a, mut b) = (1i128, 1i128);
        while b < i128::MAX / 4 {
            (a, b) = (b, a + b);
        }
        let mut steps = MAX_STEPS;
        assert_eq!(integer_literal(&format!("{b}/{a}*1*1"), &mut steps), None);
        assert!(MAX_STEPS - steps > 500);
        assert_eq!(integer_literal("1+1", &mut 2), None);
    }
}
