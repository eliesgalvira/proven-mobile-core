//! Python's text forms, which the committed vectors and the tools' messages are written in.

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
            (825154275525976.25, "825154275525976.2"),
            (5e-324, "5e-324"),
            (9007199254740992.0, "9007199254740992.0"),
        ] {
            assert_eq!(float_repr(x), text);
        }
    }
}
