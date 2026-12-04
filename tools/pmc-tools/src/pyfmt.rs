//! Python's text forms, which the committed vectors and the tools' messages are written in.

use regex::Regex;
use std::sync::LazyLock;

static UNPRINTABLE: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"[\p{C}\p{Z}]").expect("a valid pattern"));

/// `repr` of a float: the shortest digits that round-trip, the even ones of two equally near
/// (Rust's own take the upper), with an exponent below 1e-4 and from 1e16 up.
pub fn float_repr(x: f64) -> String {
    if !x.is_finite() {
        return x.to_string().to_lowercase();
    }
    let shortest = format!("{:e}", x.abs());
    let precision = shortest.split('e').next().map_or(0, |mantissa| mantissa.len().saturating_sub(2));
    let nearest = format!("{:.precision$e}", x.abs());
    let scientific = if nearest.parse() == Ok(x.abs()) { nearest } else { shortest };
    let (mantissa, exponent) = scientific.split_once('e').expect("a float in scientific notation");
    let exponent: i32 = exponent.parse().expect("an integer exponent");
    let sign = if x.is_sign_negative() { "-" } else { "" };
    if !(-4..16).contains(&exponent) {
        return format!("{sign}{mantissa}e{exponent:+03}");
    }
    let zeros = "0".repeat(exponent.unsigned_abs() as usize);
    let digits = mantissa.replace('.', "");
    let (digits, point) = if exponent < 0 { (zeros + &digits, 1) } else { (digits + &zeros, exponent as usize + 1) };
    let fraction = digits[point..].trim_end_matches('0');
    format!("{sign}{}.{}", &digits[..point], if fraction.is_empty() { "0" } else { fraction })
}

fn quoted<T: Copy>(text: &str, items: impl Iterator<Item = T>, item: impl Fn(T) -> (char, String)) -> String {
    let quote = if text.contains('\'') && !text.contains('"') { '"' } else { '\'' };
    let body: String = items
        .map(|i| match item(i) {
            ('\\', _) => "\\\\".into(),
            ('\n', _) => "\\n".into(),
            ('\r', _) => "\\r".into(),
            ('\t', _) => "\\t".into(),
            (c, _) if c == quote => format!("\\{c}"),
            (_, shown) => shown,
        })
        .collect();
    format!("{quote}{body}{quote}")
}

/// `repr` of a string.
pub fn str_repr(text: &str) -> String {
    quoted(text, text.chars(), |c| {
        let shown = match c as u32 {
            _ if c == ' ' || !UNPRINTABLE.is_match(c.encode_utf8(&mut [0; 4])) => c.to_string(),
            n @ ..=0xff => format!("\\x{n:02x}"),
            n @ ..=0xffff => format!("\\u{n:04x}"),
            n => format!("\\U{n:08x}"),
        };
        (c, shown)
    })
}

/// `repr` of a bytes object.
pub fn bytes_repr(bytes: &[u8]) -> String {
    let shown = |b: u8| if (b' '..=b'~').contains(&b) { char::from(b).to_string() } else { format!("\\x{b:02x}") };
    format!("b{}", quoted(&String::from_utf8_lossy(bytes), bytes.iter().copied(), |b| (char::from(b), shown(b))))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn floats_switch_to_an_exponent_where_python_does() {
        for (x, text) in [
            (0.0, "0.0"),
            (-0.0, "-0.0"),
            (1.0, "1.0"),
            (7.500561, "7.500561"),
            (0.0001, "0.0001"),
            (0.00001, "1e-05"),
            (0.000123, "0.000123"),
            (9999999999999998.0, "9999999999999998.0"),
            (1e16, "1e+16"),
            (-1.5e300, "-1.5e+300"),
            (f64::NEG_INFINITY, "-inf"),
            (3300617102103905.0 / 4.0, "825154275525976.2"),
            (5e-324, "5e-324"),
            (9007199254740992.0, "9007199254740992.0"),
        ] {
            assert_eq!(float_repr(x), text);
        }
    }

    #[test]
    fn strings_and_bytes_are_quoted_and_escaped_as_python_does() {
        assert_eq!(str_repr("it's"), r#""it's""#);
        assert_eq!(str_repr("'\""), r#"'\'"'"#);
        assert_eq!(str_repr("a\\b\n\r\t\x07\u{a0}é\u{2028}\u{e0001}😀 "), r"'a\\b\n\r\t\x07\xa0é\u2028\U000e0001😀 '");
        assert_eq!(bytes_repr(b"a'\x00\xff\n"), r#"b"a'\x00\xff\n""#);
    }
}
