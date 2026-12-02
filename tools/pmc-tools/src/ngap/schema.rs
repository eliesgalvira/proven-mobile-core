//! The generator's type model as JSON, for the pycrate oracle: how to print each generated
//! type's values in show.bend's normal form, by ASN.1 type name.

use super::gen::{Gen, K};
use std::fmt::Write;

fn s(x: &str) -> String {
    format!("\"{}\"", x.replace('\\', "\\\\").replace('"', "\\\""))
}

fn pairs(items: impl Iterator<Item = (String, String)>) -> String {
    format!("[{}]", items.map(|(a, b)| format!("[{a}, {b}]")).collect::<Vec<_>>().join(", "))
}

/// `{"Name": {"kind": ...}, ...}`: every generated type and the two generic containers.
pub fn schema(g: &Gen) -> String {
    let mut out = String::from("{\n");
    let n = g.types.len();
    for (i, t) in g.types.iter().enumerate() {
        let name = |j: usize| s(&g.types[j].name);
        let body = match &t.kind {
            K::Pseudo { short } => format!("\"kind\": {}", s(&short.to_lowercase())),
            K::Alias(a) => format!(
                "\"kind\": \"alias\", \"prim\": {}, \"lb\": {}, \"ub\": {}, \"values\": [{}], \"root_count\": {}, \"contains\": {}",
                s(a.prim.name()),
                a.lb,
                a.ub,
                a.values.iter().map(|v| s(v)).collect::<Vec<_>>().join(", "),
                a.root_count,
                t.contains.as_deref().map_or("null".into(), s)
            ),
            K::Record { fields, .. } => format!("\"kind\": \"record\", \"fields\": {}", pairs(fields.iter().map(|f| (s(&f.asn), name(f.ty))))),
            K::Choice { alts, .. } => format!("\"kind\": \"choice\", \"alts\": {}", pairs(alts.iter().map(|f| (s(&f.asn), name(f.ty))))),
            K::List { item, .. } => format!("\"kind\": \"list\", \"item\": {}", name(*item)),
            K::Message => format!("\"kind\": \"message\", \"ies\": {}", pairs(g.view_rows(&t.name).into_iter().map(|r| (r.0.to_string(), name(r.2))))),
            K::Pending => unreachable!("built types are described"),
        };
        let _ = writeln!(out, "  {}: {{{body}}}{}", s(&t.name), if i + 1 < n { "," } else { "" });
    }
    out + "}\n"
}
