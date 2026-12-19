//! The generator's type model as JSON, for the pycrate oracle: how to print each generated
//! type's values in show.bend's normal form, by ASN.1 type name.

use super::gen::{Gen, K};
use serde_json::{json, Value};

/// `{"Name": {"kind": ...}, ...}`, one type a line: every generated type and the two generic
/// containers.
pub fn schema(g: &Gen) -> String {
    let name = |t: usize| g.types[t].name.as_str();
    let lines: Vec<String> = g
        .types
        .iter()
        .map(|t| {
            let body = match &t.kind {
                K::Pseudo { short } => json!({"kind": short.to_lowercase()}),
                K::Alias(a) => json!({"kind": "alias", "prim": a.prim.name(), "lb": a.lb, "ub": a.ub, "values": a.values, "root_count": a.root_count, "contains": t.contains}),
                K::Record { fields, .. } => json!({"kind": "record", "fields": fields.iter().map(|f| (&f.asn, name(f.ty))).collect::<Vec<_>>()}),
                K::Choice { alts, .. } => json!({"kind": "choice", "alts": alts.iter().map(|f| (&f.asn, name(f.ty))).collect::<Vec<_>>()}),
                K::List { item, .. } => json!({"kind": "list", "item": name(*item)}),
                K::Message => json!({"kind": "message", "ies": g.view_rows(&t.name).into_iter().map(|r| (r.0, name(r.2))).collect::<Vec<_>>()}),
                K::Pending => unreachable!("built types are described"),
            };
            format!("  {}: {body}", Value::from(t.name.as_str()))
        })
        .collect();
    format!("{{\n{}\n}}\n", lines.join(",\n"))
}
