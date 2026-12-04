//! The names Wireshark gives a capture's messages and IEs, from `tshark -T json -x`, and where
//! NAS-PDUs sit inside NGAP. Every byte used for anything else is the extractor's own reading.

use super::wire::PfcpNames;
use serde_json::{json, Map, Value};
use std::path::Path;
use std::process::Command;
use std::slice;

type Result<T> = std::result::Result<T, String>;

/// tshark's JSON for a capture.
pub fn read(tshark: &Path, capture: &Path) -> Result<Vec<u8>> {
    let out = Command::new(tshark)
        .arg("-r")
        .arg(capture)
        .args(["-o", "nas-5gs.null_decipher:TRUE", "-T", "json", "-x", "--no-duplicate-keys"])
        .output()
        .map_err(|e| format!("{}: {e}", tshark.display()))?;
    if out.status.success() {
        Ok(out.stdout)
    } else {
        Err(format!("tshark: {}", String::from_utf8_lossy(&out.stderr).trim()))
    }
}

/// tshark puts several items of one name in a list, and one alone.
pub fn each(value: Option<&Value>) -> &[Value] {
    match value {
        None => &[],
        Some(Value::Array(items)) => items,
        Some(one) => slice::from_ref(one),
    }
}

fn walk<'a>(value: &'a Value, visit: &mut impl FnMut(&'a Map<String, Value>)) {
    match value {
        Value::Object(fields) => {
            visit(fields);
            fields.values().for_each(|v| walk(v, visit));
        }
        Value::Array(items) => items.iter().for_each(|v| walk(v, visit)),
        _ => {}
    }
}

/// An NGAP message's name, its IEs' names in order, and each NAS-PDU in it with its tree.
pub struct NgapNames<'a> {
    pub message: &'a str,
    pub ies: Vec<&'a str>,
    pub nas: Vec<(&'a str, &'a Value)>,
}

pub fn ngap(layer: &Value) -> Option<NgapNames<'_>> {
    fn ending<'a>(fields: &'a Value, suffix: &str) -> Option<(&'a str, &'a Value)> {
        fields.as_object()?.iter().find(|(k, _)| k.ends_with(suffix)).map(|(k, v)| (k.as_str(), v))
    }
    let (_, choice) = ending(&layer["ngap.NGAP_PDU_tree"], "_element")?;
    let (_, value) = ending(choice, "value_element")?;
    let (message, content) = ending(value, "_element")?;
    let items = &content["ngap.protocolIEs_tree"];
    let ies = items.as_object()?.keys().map(|k| k.split_once(": ").map(|(_, name)| name.trim())).collect::<Option<_>>()?;
    let mut nas = Vec::new();
    walk(items, &mut |fields| {
        for (key, raw) in fields {
            let Some(name) = key.strip_suffix("_raw").filter(|n| n.ends_with("NAS_PDU")) else {
                continue;
            };
            let raws = if raw[0].is_array() { each(Some(raw)) } else { slice::from_ref(raw) };
            let trees = each(fields.get(&format!("{name}_tree")));
            nas.extend(raws.iter().zip(trees).filter_map(|(raw, tree)| Some((raw[0].as_str()?, &tree["nas-5gs"]))));
        }
    });
    Some(NgapNames { message: message.strip_prefix("ngap.")?.strip_suffix("_element")?, ies, nas })
}

/// The top-level IEs of a plain NAS message's tree, each with its IEI when tshark shows one.
pub fn nas_ies(message: &Value) -> Vec<Value> {
    let is_label = |name: &str| !name.starts_with("nas-5gs.") && !name.starts_with("gsm_a.") && !name.ends_with("_raw");
    let iei = |item: &Value| {
        let known = ["nas-5gs.mm.elem_id", "nas-5gs.sm.elem_id"].iter().find_map(|k| item.get(k));
        known.or_else(|| item.as_object()?.iter().rev().find(|(k, v)| k.ends_with("elem_id") && v.is_string()).map(|(_, v)| v)).cloned()
    };
    let labels = message.as_object().into_iter().flatten().filter(|(name, _)| is_label(name));
    let named = labels.flat_map(|(name, items)| each(Some(items)).iter().map(move |item| (name.trim(), item)));
    let ie = |(name, item)| iei(item).map_or_else(|| json!({"name": name}), |iei| json!({"name": name, "iei": iei}));
    named.map(ie).collect()
}

/// The name of each PFCP IE type in the capture, the first time it appears.
pub fn pfcp(layers: &[&Value]) -> PfcpNames {
    let mut names = PfcpNames::new();
    for layer in layers {
        walk(&layer["pfcp"], &mut |fields| {
            for (key, items) in fields {
                let kinds = each(Some(items)).iter().filter_map(|item| each(item.get("pfcp.ie_type")).first()?.as_str()?.parse().ok());
                for kind in kinds {
                    let name = key.split(" : ").next().unwrap_or(key).trim();
                    names.entry(kind).or_insert_with(|| (name.to_string(), false)).1 |= key.contains("[Grouped IE]");
                }
            }
        });
    }
    names
}
