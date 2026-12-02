//! Extract the ASN.1 modules of 3GPP TS 38.413 (NGAP) from the 3GPP zip or docx.
//!
//! The spec marks every ASN.1 block with "-- ASN1START" and "-- ASN1STOP" lines. Each block
//! is one module and is written to OUT_DIR/<ModuleName>.asn, without the marker lines. The
//! input is untrusted: every decompressed part, and the paragraph text taken from it, is bounded.

use quick_xml::events::Event;
use quick_xml::name::{Namespace, ResolveResult};
use quick_xml::NsReader;
use std::collections::HashSet;
use std::io::{Cursor, Read, Seek};
use std::path::Path;

type Result<T> = std::result::Result<T, String>;

const W: &str = "http://schemas.openxmlformats.org/wordprocessingml/2006/main";
const MAX_BYTES: u64 = 64 << 20;

/// Word typography that may leak into code paragraphs, mapped back to ASCII.
fn ascii(c: char) -> char {
    match c {
        '\u{a0}' | '\u{2002}' | '\u{2003}' | '\u{2009}' => ' ',
        '\u{2010}' | '\u{2011}' | '\u{2013}' | '\u{2014}' | '\u{2212}' => '-',
        '\u{2018}' | '\u{2019}' => '\'',
        '\u{201c}' | '\u{201d}' => '"',
        c => c,
    }
}

/// Python's `str.isspace`: Unicode White_Space plus the four ASCII separators.
fn is_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

fn read_bounded<R: Read + Seek>(z: &mut zip::ZipArchive<R>, name: &str) -> Result<Vec<u8>> {
    let f = z.by_name(name).map_err(|e| format!("{name}: {e}"))?;
    if f.size() > MAX_BYTES {
        return Err(format!("{name} is larger than {MAX_BYTES} bytes"));
    }
    let mut out = Vec::new();
    f.take(MAX_BYTES + 1).read_to_end(&mut out).map_err(|e| format!("{name}: {e}"))?;
    if out.len() as u64 > MAX_BYTES {
        return Err(format!("{name} is larger than {MAX_BYTES} bytes"));
    }
    Ok(out)
}

/// word/document.xml of a docx, or of the one docx inside a zip.
fn document_xml(path: &Path) -> Result<Vec<u8>> {
    let file = std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut z = zip::ZipArchive::new(file).map_err(|e| format!("{}: {e}", path.display()))?;
    let names = z.file_names().map(|n| n.map(|n| n.into_owned())).collect::<zip::result::ZipResult<Vec<String>>>().map_err(|e| format!("{}: {e}", path.display()))?;
    let docx: Vec<String> = names.into_iter().filter(|n| n.to_lowercase().ends_with(".docx")).collect();
    match docx.as_slice() {
        [] => read_bounded(&mut z, "word/document.xml"),
        [one] => {
            let inner = read_bounded(&mut z, one)?;
            read_bounded(&mut zip::ZipArchive::new(Cursor::new(inner)).map_err(|e| format!("{one}: {e}"))?, "word/document.xml")
        }
        _ => Err(format!("expected one .docx in {}, found {docx:?}", path.display())),
    }
}

/// The text of every paragraph in the body, in document order. As in ElementTree's
/// `p.iter()`, a paragraph's text includes every `w:t`, `w:tab`, `w:br`, `w:cr` and
/// `w:noBreakHyphen` under it, nested paragraphs and paragraph properties included.
fn paragraphs(xml: &[u8]) -> Result<Vec<String>> {
    let mut reader = NsReader::from_reader(xml);
    let mut paras: Vec<String> = Vec::new();
    let mut open: Vec<usize> = Vec::new();
    // (is w:p, is w:t) of each open element, and the depth of w:body while it is open.
    let mut stack: Vec<(bool, bool)> = Vec::new();
    let mut body: Option<usize> = None;
    // A nested paragraph's text is also its ancestors': bound the copies, not just the input.
    let mut budget = 4 * MAX_BYTES as usize;
    let err = |e: quick_xml::Error| format!("word/document.xml: {e}");
    loop {
        let (ns, ev) = reader.read_resolved_event().map_err(err)?;
        let w = matches!(ns, ResolveResult::Bound(Namespace(n)) if n == W);
        let mut push = |paras: &mut Vec<String>, open: &[usize], s: &str| -> Result<()> {
            budget = budget.checked_sub(s.len() * open.len()).ok_or("word/document.xml: more paragraph text than the limit")?;
            for &i in open {
                paras[i].push_str(s);
            }
            Ok(())
        };
        match ev {
            Event::Start(ref e) | Event::Empty(ref e) => {
                let name = e.local_name();
                let name = name.as_ref();
                let is_p = w && name == "p" && body.is_some();
                if w && name == "body" && stack.len() == 1 && body.is_none() {
                    body = Some(stack.len());
                }
                if is_p {
                    open.push(paras.len());
                    paras.push(String::new());
                }
                match (w, name) {
                    (true, "tab") => push(&mut paras, &open, "\t")?,
                    (true, "br" | "cr") => push(&mut paras, &open, "\n")?,
                    (true, "noBreakHyphen") => push(&mut paras, &open, "-")?,
                    _ => {}
                }
                if matches!(ev, Event::Start(_)) {
                    stack.push((is_p, w && name == "t"));
                } else if is_p {
                    open.pop();
                }
            }
            Event::End(_) => {
                let (is_p, _) = stack.pop().ok_or("word/document.xml: unbalanced end tag")?;
                if is_p {
                    open.pop();
                }
                if body == Some(stack.len()) {
                    body = None;
                }
            }
            Event::Text(t) if stack.last().is_some_and(|s| s.1) => {
                push(&mut paras, &open, &t.xml10_content())?;
            }
            Event::CData(t) if stack.last().is_some_and(|s| s.1) => {
                push(&mut paras, &open, &t.xml10_content())?;
            }
            Event::GeneralRef(r) if stack.last().is_some_and(|s| s.1) => {
                let c = match r.resolve_char_ref().map_err(|e| format!("word/document.xml: {e}"))? {
                    Some(c) => c,
                    None => match &*r {
                        "amp" => '&',
                        "lt" => '<',
                        "gt" => '>',
                        "quot" => '"',
                        "apos" => '\'',
                        other => return Err(format!("word/document.xml: unknown entity &{other};")),
                    },
                };
                push(&mut paras, &open, c.encode_utf8(&mut [0; 4]))?;
            }
            Event::Eof => break,
            _ => {}
        }
    }
    Ok(paras.into_iter().map(|p| p.chars().map(ascii).collect()).collect())
}

/// The lines of every ASN1START ... ASN1STOP block.
fn blocks(paras: &[String]) -> Result<Vec<Vec<String>>> {
    let mut out = Vec::new();
    let mut block: Option<Vec<String>> = None;
    for p in paras {
        for line in p.split('\n') {
            match line.trim_matches(is_space) {
                "-- ASN1START" if block.is_some() => return Err("ASN1START inside an open block".into()),
                "-- ASN1START" => block = Some(Vec::new()),
                "-- ASN1STOP" => out.push(block.take().ok_or("ASN1STOP without ASN1START")?),
                _ => {
                    if let Some(b) = block.as_mut() {
                        b.push(line.trim_end_matches(is_space).to_string());
                    }
                }
            }
        }
    }
    if block.is_some() {
        return Err("unterminated ASN1START block".into());
    }
    Ok(out)
}

/// The module name of the first `Name {oid} DEFINITIONS` header starting a line.
fn module_name(text: &str) -> Option<&str> {
    let starts = std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1));
    starts.into_iter().find_map(|i| {
        let s = text[i..].trim_start_matches(is_space);
        let len = s.find(|c: char| !(c.is_ascii_alphanumeric() || c == '-')).unwrap_or(s.len());
        let (name, rest) = s.split_at(len);
        if !name.starts_with(|c: char| c.is_ascii_uppercase()) {
            return None;
        }
        let mut rest = rest.trim_start_matches(is_space);
        if let Some(oid) = rest.strip_prefix('{') {
            rest = oid[oid.find('}')? + 1..].trim_start_matches(is_space);
        }
        let after = rest.strip_prefix("DEFINITIONS")?;
        (!after.starts_with(|c: char| c.is_alphanumeric() || c == '_')).then_some(name)
    })
}

/// `extract ZIP_OR_DOCX OUT_DIR`: write each module; one `name<TAB>N lines` per module.
pub fn extract(src: &Path, out: &Path) -> Result<Vec<String>> {
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut seen = HashSet::new();
    let mut report = Vec::new();
    for lines in blocks(&paragraphs(&document_xml(src)?)?)? {
        let text = lines.join("\n").trim_matches('\n').to_string() + "\n";
        let name = module_name(&text).ok_or_else(|| format!("block without a module header:\n{}", text.chars().take(300).collect::<String>()))?;
        let mut bad: Vec<char> = text.chars().filter(|&c| c as u32 > 126 || (c as u32) < 32 && c != '\t' && c != '\n').collect();
        bad.sort_unstable();
        bad.dedup();
        if !bad.is_empty() {
            return Err(format!("{name}: non-ASCII characters left: {bad:?}"));
        }
        if !seen.insert(name.to_string()) {
            return Err(format!("module {name} appears twice"));
        }
        let file = format!("{name}.asn");
        std::fs::write(out.join(&file), &text).map_err(|e| format!("{file}: {e}"))?;
        report.push(format!("{file}\t{} lines", text.matches('\n').count()));
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    const DOC: &str = r#"<w:document xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main"><w:body>
<w:p><w:r><w:t>-- ASN1START</w:t></w:r></w:p>
<w:p><w:pPr><w:tabs><w:tab w:val="left"/></w:tabs></w:pPr><w:r><w:t>M </w:t><w:t>DEFINITIONS &amp; </w:t><w:noBreakHyphen/><w:t>&#8212;x</w:t></w:r></w:p>
<w:p><w:r><w:t>BEGIN</w:t><w:br/><w:t>END  </w:t></w:r></w:p>
<w:p><w:r><w:t>-- ASN1STOP</w:t></w:r></w:p>
</w:body></w:document>"#;

    #[test]
    fn paragraphs_count_property_tabs_breaks_and_entities_as_element_tree_does() {
        let paras = paragraphs(DOC.as_bytes()).unwrap();
        assert_eq!(paras[1], "\tM DEFINITIONS & --x");
        assert_eq!(blocks(&paras).unwrap(), [vec!["\tM DEFINITIONS & --x".to_string(), "BEGIN".into(), "END".into()]]);
    }

    #[test]
    fn the_module_header_may_follow_blank_lines_and_an_oid() {
        assert_eq!(module_name("\n  NGAP-IEs {\nitu-t (0) }\nDEFINITIONS AUTOMATIC TAGS ::="), Some("NGAP-IEs"));
        assert_eq!(module_name("-- M DEFINITIONS\n"), None);
        assert_eq!(module_name("M DEFINITIONSX\n"), None);
    }
}
