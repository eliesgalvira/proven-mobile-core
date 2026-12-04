//! Emit the Bend NGAP codec for the milestone message set from the pinned ASN.1.
//!
//! types.bend holds, for every type in the tier M+R closure, a datatype (or alias), `T.read`,
//! `T.write`, `T.after` and `T.valid`, built on kernel/aper.bend and kernel/ngap/frame.bend;
//! plus the per-message IE dispatch the tests use to roundtrip IE values. views.bend holds one
//! view per message; laws.bend and proofs.bend (`proofs`) the codec laws of every type with
//! their proofs; show.bend (`show`) the normal form the oracle compares. The generator is
//! untrusted: the checker judges what it emits.

use super::model::{Model, Result, Row, MESSAGES, TRANSFERS};
use super::{proofs, show};
use crate::asn1::{Constraint, Kind, Type};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;

const KEYWORDS: [&str; 21] = ["def", "type", "match", "case", "import", "as", "is", "for", "law", "return", "if", "else", "do", "with", "true", "false", "lambda", "let", "in", "fn", "use"];

/// The Bend name of an ASN.1 name: hyphens become underscores, keywords get one more.
///
/// ```
/// use pmc_tools::ngap::gen::bname;
/// assert_eq!(bname("NR-CGI"), "NR_CGI");
/// assert_eq!(bname("is"), "is_");
/// ```
pub fn bname(name: &str) -> String {
    let out = name.replace('-', "_");
    if KEYWORDS.contains(&out.as_str()) { out + "_" } else { out }
}

pub fn bitlen(n: i128) -> u32 {
    if n > 0 { 128 - n.leading_zeros() } else { 0 }
}

pub fn flag(b: bool) -> &'static str {
    if b { "True{}" } else { "False{}" }
}

/// A constrained length, count or whole number: aligned, bits, lower bound, range.
#[derive(Clone, Copy, Debug)]
pub struct Size {
    pub al: bool,
    pub n: u32,
    pub lo: i128,
    pub diff: i128,
}

impl Size {
    /// The field of a whole number in `lb..ub`, a range of at most 64K values (X.691 §11.5.7).
    fn new(lb: i128, ub: i128) -> Size {
        let diff = ub - lb;
        let (al, n) = if diff < 255 {
            (false, bitlen(diff))
        } else if diff == 255 {
            (true, 8)
        } else {
            (true, 16)
        };
        Size { al, n, lo: lb, diff }
    }

    /// A length or count in `lb..ub`: constrained only while `ub` is below 64K, however
    /// narrow the range (§11.9.3.3); from there on it is a length in fragments.
    fn length(lb: i128, ub: i128) -> Result<Size> {
        if ub >= 65536 {
            return Err(format!("size range {lb}..{ub} needs an unconstrained length"));
        }
        Ok(Size::new(lb, ub))
    }

    /// `al, nn, lon, diffn`, as the sized primitives take them.
    pub fn args(&self) -> String {
        format!("{}, {}n, {}n, {}n", flag(self.al), self.n, self.lo, self.diff)
    }
}

/// The APER primitive an alias is coded with, and its parameters.
#[derive(Clone, Copy, Debug)]
pub enum Prim {
    /// Int or AInt: a constrained whole number of at most 16 bits.
    Int { aligned: bool, n: u32, diff: i128 },
    Big { n: u32, diff: i128 },
    XInt { al: bool, n: u32, diff: i128 },
    XBig { n: u32, diff: i128 },
    Enum { n: u32, diff: i128, ext: bool },
    /// Bits, ABits, Octets or AOctets: a fixed size, the name says which.
    Fixed { name: &'static str, n: i128 },
    XBits { n: i128 },
    /// BitStr, XBitStr, OctStr, Str or XStr.
    Sized { name: &'static str, size: Size },
    WBitStr { lo: i128, diff: i128 },
    /// UBitStr, Open or UStr.
    Unsized { name: &'static str },
}

impl Prim {
    pub fn name(&self) -> &'static str {
        match self {
            Prim::Int { aligned, .. } => ["Int", "AInt"][usize::from(*aligned)],
            Prim::Big { .. } => "Big",
            Prim::XInt { .. } => "XInt",
            Prim::XBig { .. } => "XBig",
            Prim::Enum { .. } => "Enum",
            Prim::XBits { .. } => "XBits",
            Prim::WBitStr { .. } => "WBitStr",
            Prim::Fixed { name, .. } | Prim::Sized { name, .. } | Prim::Unsized { name } => name,
        }
    }

    /// Read, write, after and valid of a value `v` at cursor `c` / remainder `rem`.
    fn exprs(&self) -> [String; 4] {
        let p = self.name();
        match *self {
            Prim::Int { n, diff, .. } => [format!("Ap.{p}.read({n}n, {diff}, c)"), format!("Ap.{p}.write({n}n, v, rem, rest)"), format!("Ap.{p}.after({n}n, rem)"), format!("Ap.Int.valid({n}n, {diff}, v)")],
            Prim::Big { n, diff } => [format!("Ap.Big.read({n}n, {diff}n, c)"), format!("Ap.Big.write({n}n, v, rem, rest)"), "Ap.Big.after(rem)".into(), format!("Ap.Big.valid({diff}n, v)")],
            Prim::XInt { al, n, diff } => {
                let al = flag(al);
                [format!("Ap.XInt.read({al}, {n}n, {diff}, c)"), format!("Ap.XInt.write({al}, {n}n, v, rem, rest)"), format!("Ap.XInt.after({al}, {n}n, v, rem)"), format!("Ap.XInt.valid({n}n, {diff}, v)")]
            }
            Prim::XBig { n, diff } => [format!("Ap.XBig.read({n}n, {diff}n, c)"), format!("Ap.XBig.write({n}n, v, rem, rest)"), "Ap.XBig.after(v, rem)".into(), format!("Ap.XBig.valid({diff}n, v)")],
            Prim::Enum { n, diff, ext } => {
                let ext = flag(ext);
                [format!("Ap.Enum.read({n}n, {diff}, {ext}, c)"), format!("Ap.Enum.write({n}n, {ext}, v, rem, rest)"), format!("Ap.Enum.after({n}n, {ext}, v, rem)"), format!("Ap.Enum.valid({n}n, {diff}, {ext}, v)")]
            }
            Prim::Fixed { n, .. } if p.ends_with("Bits") => [format!("Ap.{p}.read({n}n, c)"), format!("Ap.{p}.write(v, rem, rest)"), format!("Ap.{p}.after({n}n, rem)"), format!("Nat.is_eq(List.length(&2, Bool, v), {n}n)")],
            Prim::Fixed { n, .. } => [format!("Ap.{p}.read({n}n, c)"), format!("Ap.{p}.write(v, rem, rest)"), format!("Ap.{p}.after(rem)"), format!("Bool.and(Nat.is_eq(List.length(&2, U32, v), {n}n), B.all_bytes(v))")],
            Prim::XBits { n } => [format!("Ap.XBits.read({n}n, c)"), format!("Ap.XBits.write({n}n, v, rem, rest)"), format!("Ap.XBits.after({n}n, v, rem)"), format!("Ap.XBits.valid({n}n, v)")],
            Prim::Sized { size: s, .. } => {
                let (al, n, lo, diff) = (flag(s.al), s.n, s.lo, s.diff);
                let after = if p.ends_with("BitStr") { "Ap.{p}.after(v, rem)" } else { "Ap.{p}.after(rem)" }.replace("{p}", p);
                let wdiff = if p.starts_with('X') { format!("{diff}n, ") } else { String::new() };
                [format!("Ap.{p}.read({al}, {n}n, {lo}n, {diff}n, c)"), format!("Ap.{p}.write({al}, {n}n, {lo}n, {wdiff}v, rem, rest)"), after, format!("Ap.{p}.valid({lo}n, {diff}n, v)")]
            }
            Prim::WBitStr { lo, diff } => [format!("Ap.WBitStr.read({lo}n, {diff}n, c)"), "Ap.UBitStr.write(v, rem, rest)".into(), "Ap.UBitStr.after(v, rem)".into(), format!("Ap.WBitStr.valid({lo}n, {diff}n, v)")],
            Prim::Unsized { .. } => {
                let after = if p == "UBitStr" { format!("Ap.{p}.after(v, rem)") } else { format!("Ap.{p}.after(rem)") };
                [format!("Ap.{p}.read(c)"), format!("Ap.{p}.write(v, rem, rest)"), after, format!("Ap.{p}.valid(v)")]
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct Alias {
    pub prim: Prim,
    pub data: &'static str,
    /// An INTEGER's bounds.
    pub lb: i128,
    pub ub: i128,
    /// An ENUMERATED's names, root then additions, and how many are root.
    pub values: Vec<String>,
    pub root_count: usize,
}

/// A record's field or a choice's alternative: its Bend and ASN.1 names, type and presence.
#[derive(Clone, Debug)]
pub struct Field {
    pub name: String,
    pub asn: String,
    pub ty: usize,
    pub optional: bool,
}

#[derive(Clone, Debug)]
pub enum K {
    /// Being described; only a cyclic type would see it.
    Pending,
    /// A generic container kernel/ngap/frame.bend codes once, its laws in kernel/LAWS.bend:
    /// "Exts" or "Ie".
    Pseudo { short: &'static str },
    Alias(Alias),
    Record { fields: Vec<Field>, ext: bool },
    Choice { alts: Vec<Field>, ext: bool },
    List { item: usize, size: Size },
    /// A protocol IE container.
    Message,
}

/// One emitted type, with the names its codec has in the generated modules.
#[derive(Clone, Debug)]
pub struct T {
    pub name: String,
    pub bend: String,
    pub kind: K,
    pub deps: Vec<usize>,
    /// The type an OCTET STRING (CONTAINING T) holds.
    pub contains: Option<String>,
}

impl T {
    fn pseudo(&self) -> Option<&'static str> {
        match self.kind {
            K::Pseudo { short } => Some(short),
            _ => None,
        }
    }

    /// The module prefix other generated modules name the type with.
    pub fn module(&self) -> &'static str {
        if self.pseudo().is_some() { "" } else { "G." }
    }

    pub fn law(&self) -> String {
        self.pseudo().map_or_else(|| format!("GL.ngap.{}", self.bend), |s| format!("L.ngap.{}", s.to_lowercase()))
    }

    pub fn sx(&self) -> String {
        self.pseudo().map_or_else(|| format!("{}.suffix", self.law()), |s| format!("PF.{s}.sx"))
    }

    pub fn show(&self) -> String {
        self.pseudo().map_or_else(|| format!("{}.show", self.bend), |s| format!("{s}.show"))
    }

    pub fn read(&self, c: &str) -> String {
        format!("{}.read({c})", self.bend)
    }

    pub fn write(&self, v: &str, rem: &str, rest: &str) -> String {
        format!("{}.write({v}, {rem}, {rest})", self.bend)
    }

    pub fn after(&self, v: &str, rem: &str) -> String {
        match self.pseudo() {
            Some(_) => format!("{}.after({rem})", self.bend),
            None => format!("{}.after({v}, {rem})", self.bend),
        }
    }

    pub fn valid(&self, v: &str) -> String {
        format!("{}.valid({v})", self.bend)
    }
}

pub struct Gen {
    pub model: Model,
    pub types: Vec<T>,
    by_name: HashMap<String, usize>,
    order: Vec<usize>,
    /// Every type after the types it needs, as Bend wants them defined.
    pub topo: Vec<usize>,
    /// The protocol IE containers, by name, with their rows.
    pub messages: BTreeMap<String, Vec<Row>>,
    procs: BTreeMap<(usize, i128), String>,
    ids: HashMap<i128, String>,
    lines: Vec<String>,
}

/// A view row: IE id, field name, type, mandatory.
pub type ViewRow = (i128, String, usize, bool);

/// The one SIZE (`size`) or value constraint of `obj`, if any. Two would intersect, which the
/// generator does not compute.
fn only(obj: &Type, size: bool, name: &str) -> Result<Option<crate::asn1::Bounds>> {
    let mut found = obj.constraints.iter().filter_map(|c| match c {
        Constraint::Size(b) if size => Some(b),
        Constraint::Value(b) if !size => Some(b),
        _ => None,
    });
    let first = found.next().cloned();
    if found.next().is_some() {
        return Err(format!("{name}: more than one {} constraint", if size { "SIZE" } else { "value" }));
    }
    Ok(first)
}

/// `lines` as a file: joined, trailing whitespace dropped, one final newline.
pub fn finish(lines: &[String]) -> String {
    lines.join("\n").trim_end().to_string() + "\n"
}

/// `a, b, c`.
pub fn join<S: AsRef<str>>(items: &[S]) -> String {
    items.iter().map(AsRef::as_ref).collect::<Vec<_>>().join(", ")
}

impl Gen {
    /// The Gen of the milestone message set (tiers M and R), its types visited and sorted.
    pub fn build(asn: &Path) -> Result<Gen> {
        Gen::from_model(Model::load(asn)?)
    }

    /// The Gen of the milestone message set in `model`.
    pub fn from_model(model: Model) -> Result<Gen> {
        let procs = model.procedures()?;
        let ids = model.constants("ProtocolIE-ID")?;
        let mut g = Gen { model, types: Vec::new(), by_name: HashMap::new(), order: Vec::new(), topo: Vec::new(), messages: BTreeMap::new(), procs, ids, lines: Vec::new() };
        for (name, short) in [("ProtocolExtensionContainer", "Exts"), ("ProtocolIE-SingleContainer", "Ie")] {
            g.by_name.insert(name.into(), g.types.len());
            g.types.push(T { name: name.into(), bend: format!("Fr.{short}"), kind: K::Pseudo { short }, deps: vec![], contains: None });
        }
        let roots: Vec<&str> = MESSAGES.iter().chain(TRANSFERS.iter()).copied().collect();
        for name in g.model.closure(&roots, 'R')? {
            let def = g.model.find(&name)?.clone();
            g.visit(&name, &def)?;
        }
        g.validate()?;
        g.sort();
        Ok(g)
    }

    pub fn ty(&self, name: &str) -> Option<&T> {
        self.by_name.get(name).map(|&i| &self.types[i])
    }

    /// The type in types.bend, a Maybe of it if optional, under module prefix `module`.
    pub fn tref(&self, t: usize, optional: bool, module: &str) -> String {
        let t = &self.types[t];
        let base = match &t.kind {
            K::Record { .. } | K::Choice { .. } => t.bend.clone(),
            K::Pseudo { short: "Exts" } => "List<&2, Fr.Ie>".into(),
            K::Pseudo { .. } => "Fr.Ie".into(),
            _ => format!("{}()", t.bend),
        };
        let d = format!("{module}{base}");
        if optional { format!("Maybe<&2, {d}>") } else { d }
    }

    pub fn r(&self, t: usize) -> String {
        self.tref(t, false, "")
    }

    /// The type as the other generated modules name it.
    pub fn qref(&self, t: usize, optional: bool) -> String {
        self.tref(t, optional, self.types[t].module())
    }

    /// The Type to emit for `ty`, synthesising one named `inline_name` for an inline type.
    fn type_of(&mut self, ty: &Type, inline_name: &str) -> Result<usize> {
        match self.model.ref_name(ty) {
            None => self.visit(inline_name, ty),
            Some(r) => match self.by_name.get(r) {
                Some(&i) => Ok(i),
                None => {
                    let def = self.model.find(r)?.clone();
                    self.visit(r, &def)
                }
            },
        }
    }

    fn visit(&mut self, name: &str, ty: &Type) -> Result<usize> {
        if let Some(&i) = self.by_name.get(name) {
            return Ok(i);
        }
        let i = self.types.len();
        self.by_name.insert(name.into(), i);
        self.types.push(T { name: name.into(), bend: bname(name), kind: K::Pending, deps: vec![], contains: None });
        self.describe(i, ty)?;
        self.order.push(i);
        Ok(i)
    }

    /// The types t's definitions call in any generated module.
    fn needs(&self, t: usize) -> Vec<usize> {
        let ty = &self.types[t];
        let mut out = ty.deps.clone();
        if matches!(ty.kind, K::Message) {
            out.extend(self.view_rows(&ty.name).into_iter().map(|r| r.2));
        }
        out.extend(ty.contains.as_ref().and_then(|c| self.by_name.get(c)));
        out
    }

    /// Every name the emitters look up exists: each IE id of a message has its `id-` constant,
    /// and each OCTET STRING (CONTAINING T) holds a generated T.
    fn validate(&self) -> Result<()> {
        for (msg, rows) in &self.messages {
            if let Some(r) = rows.iter().find(|r| !self.ids.contains_key(&r.id)) {
                return Err(format!("{msg}: IE {} has no id- constant", r.id));
            }
        }
        for t in &self.types {
            if let Some(c) = t.contains.as_ref().filter(|c| !self.by_name.contains_key(*c)) {
                return Err(format!("{} holds {c}, which the message set does not reach", t.name));
            }
        }
        Ok(())
    }

    fn sort(&mut self) {
        let mut done: HashSet<usize> = (0..self.types.len()).filter(|&i| self.types[i].pseudo().is_some()).collect();
        let mut topo = Vec::new();
        fn place(g: &Gen, t: usize, done: &mut HashSet<usize>, topo: &mut Vec<usize>) {
            if done.insert(t) {
                for d in g.needs(t) {
                    place(g, d, done, topo);
                }
                topo.push(t);
            }
        }
        for &t in &self.order {
            place(self, t, &mut done, &mut topo);
        }
        self.topo = topo;
    }

    fn describe(&mut self, i: usize, ty: &Type) -> Result<()> {
        let obj = self.model.deref(ty)?;
        let name = self.types[i].name.clone();
        let size = |obj: &Type| only(obj, true, &name);
        let alias = |prim, data| K::Alias(Alias { prim, data, lb: 0, ub: 0, values: vec![], root_count: 0 });
        let kind = match &obj.kind {
            Kind::Integer => {
                let b = only(&obj, false, &name)?.ok_or_else(|| format!("{name}: an unconstrained INTEGER"))?;
                let (lb, ub, ext) = self.model.range(&b)?;
                let diff = ub - lb;
                let (prim, data) = if diff < 65536 {
                    let s = Size::new(lb, ub);
                    if ext { (Prim::XInt { al: s.al, n: s.n, diff }, "Ap.XInt") } else { (Prim::Int { aligned: s.al, n: s.n, diff }, "U32") }
                } else {
                    if lb != 0 {
                        return Err(format!("indefinite-length range {lb}..{ub} with a non-zero lower bound"));
                    }
                    let maxl = (i128::from(bitlen(diff)) + 7) / 8;
                    let (n, diff) = (bitlen(maxl - 1), maxl - 1);
                    if ext { (Prim::XBig { n, diff }, "Ap.XBig") } else { (Prim::Big { n, diff }, "B.Bytes()") }
                };
                K::Alias(Alias { prim, data, lb, ub, values: vec![], root_count: 0 })
            }
            Kind::Enumerated { root, ext } => {
                let count = root.len();
                let diff = count as i128 - 1;
                K::Alias(Alias {
                    prim: Prim::Enum { n: bitlen(diff), diff, ext: ext.is_some() },
                    data: "Ap.Enum",
                    lb: 0,
                    ub: 0,
                    values: root.iter().chain(ext.iter().flatten()).cloned().collect(),
                    root_count: count,
                })
            }
            Kind::Basic("BIT STRING") => alias(
                match size(&obj)? {
                    None => Prim::Unsized { name: "UBitStr" },
                    Some(b) => match self.model.range(&b)? {
                        (lb, ub, true) if lb == ub => {
                            if lb > 16 {
                                return Err(format!("{name}: extensible fixed bit string above 16 bits"));
                            }
                            Prim::XBits { n: lb }
                        }
                        (lb, ub, false) if ub >= 65536 => Prim::WBitStr { lo: lb, diff: ub - lb },
                        (lb, ub, false) if lb == ub => Prim::Fixed { name: if lb <= 16 { "Bits" } else { "ABits" }, n: lb },
                        (lb, ub, ext) => Prim::Sized { name: if ext { "XBitStr" } else { "BitStr" }, size: Size::length(lb, ub)? },
                    },
                },
                "Ap.Bits()",
            ),
            Kind::Basic("OCTET STRING") => {
                for c in &obj.constraints {
                    if let Constraint::Containing(t) = c {
                        self.types[i].contains = self.model.ref_name(t).map(String::from);
                    }
                }
                alias(
                    match size(&obj)? {
                        None => Prim::Unsized { name: "Open" },
                        Some(b) => match self.model.range(&b)? {
                            (_, _, true) => return Err(format!("{name}: extensible octet string size")),
                            (lb, ub, _) => match Size::length(lb, ub)? {
                                size if lb < ub => Prim::Sized { name: "OctStr", size },
                                _ => Prim::Fixed { name: if lb <= 2 { "Octets" } else { "AOctets" }, n: lb },
                            },
                        },
                    },
                    "B.Bytes()",
                )
            }
            Kind::Basic("PrintableString") => alias(
                match size(&obj)? {
                    None => Prim::Unsized { name: "UStr" },
                    Some(b) => {
                        let (lb, ub, ext) = self.model.range(&b)?;
                        if (lb == ub && ub <= 2) || (lb < ub && ub < 2) {
                            return Err(format!("{name}: unaligned short PrintableString size {lb}..{ub}"));
                        }
                        Prim::Sized { name: if ext { "XStr" } else { "Str" }, size: Size::length(lb, ub)? }
                    }
                },
                "B.Bytes()",
            ),
            Kind::Sequence(c) if c.root.len() == 1 && c.root[0].name == "protocolIEs" => {
                let rows = self.model.container_rows(&c.root[0].ty)?;
                self.messages.insert(name, rows);
                K::Message
            }
            Kind::Sequence(c) | Kind::Choice(c) if c.root.is_empty() => return Err(format!("{name}: no root components")),
            Kind::Sequence(c) => {
                let mut fields = Vec::new();
                for comp in &c.root {
                    let ft = self.type_of(&comp.ty, &format!("{name}-{}", comp.name))?;
                    fields.push(Field { name: bname(&comp.name), asn: comp.name.clone(), ty: ft, optional: comp.optional });
                    self.types[i].deps.push(ft);
                }
                K::Record { fields, ext: c.ext.is_some() }
            }
            Kind::Choice(c) => {
                let mut alts = Vec::new();
                for comp in &c.root {
                    let at = self.type_of(&comp.ty, &format!("{name}-{}", comp.name))?;
                    alts.push(Field { name: bname(&comp.name), asn: comp.name.clone(), ty: at, optional: false });
                    self.types[i].deps.push(at);
                }
                K::Choice { alts, ext: c.ext.is_some() }
            }
            Kind::SequenceOf(item) => {
                let b = size(&obj)?.ok_or_else(|| format!("{name}: an unconstrained SEQUENCE OF"))?;
                let (lb, ub, ext) = self.model.range(&b)?;
                if ext {
                    return Err(format!("{name}: extensible sequence-of size"));
                }
                let item = self.type_of(item, &format!("{name}-Item"))?;
                self.types[i].deps.push(item);
                K::List { item, size: Size::length(lb, ub)? }
            }
            _ => return Err(format!("{name}: unsupported kind {}", super::model::type_name(&obj))),
        };
        self.types[i].kind = kind;
        Ok(())
    }

    /// `# Name ::= definition` for a named type, `# Name ::= fallback` for an inline one.
    pub fn comment(&self, t: &T, fallback: &str) -> Result<String> {
        let def = if self.model.is_named(&t.name) { self.model.render(self.model.find(&t.name)?)? } else { fallback.to_string() };
        Ok(format!("# {} ::= {def}", t.name))
    }

    fn emit_all(&mut self) -> Result<()> {
        for t in self.topo.clone() {
            let ty = self.types[t].clone();
            match &ty.kind {
                K::Alias(a) => self.emit_alias(&ty, a)?,
                K::Record { fields, ext } => self.emit_record(&ty, fields, *ext)?,
                K::Choice { alts, ext } => self.emit_choice(&ty, alts, *ext)?,
                K::List { item, size } => self.emit_list(&ty, *item, *size)?,
                K::Message => self.emit_message(&ty),
                K::Pending | K::Pseudo { .. } => unreachable!("sort places described types only"),
            }
        }
        Ok(())
    }

    fn emit_alias(&mut self, t: &T, a: &Alias) -> Result<()> {
        let b = &t.bend;
        let [r, w, af, v] = a.prim.exprs();
        o!(self.lines, "{}", self.comment(t, a.prim.name())?);
        o!(self.lines, "def {b}() -> Data:");
        o!(self.lines, "  {}", a.data);
        o!(self.lines);
        if let Prim::Enum { .. } = a.prim {
            for (i, name) in a.values.iter().enumerate() {
                o!(self.lines, "def {b}.{}() -> U32:", bname(name));
                o!(self.lines, "  {i}");
                o!(self.lines);
            }
        }
        if matches!(a.prim, Prim::Int { .. }) && a.lb != 0 {
            o!(self.lines, "# The value is its offset from the lower bound {}.", a.lb);
            o!(self.lines, "def {b}.value(v: {b}()) -> U32:");
            o!(self.lines, "  U32.add({}, v)", a.lb);
            o!(self.lines);
        }
        o!(self.lines, "def {b}.read(c: Ap.Cur) -> Ap.Rd({b}()):");
        o!(self.lines, "  {r}");
        o!(self.lines);
        o!(self.lines, "def {b}.write(+v: {b}(), +rem: Nat, +rest: Ap.Bits()) -> Ap.Bits():");
        o!(self.lines, "  {w}");
        o!(self.lines);
        o!(self.lines, "def {b}.after(+v: {b}(), +rem: Nat) -> Nat:");
        o!(self.lines, "  {af}");
        o!(self.lines);
        o!(self.lines, "def {b}.valid(+v: {b}()) -> Bool:");
        o!(self.lines, "  {v}");
        o!(self.lines);
        Ok(())
    }

    fn emit_message(&mut self, t: &T) {
        let b = &t.bend;
        o!(self.lines, "# {}: a protocol IE container (TS 38.413 §9.2).", t.name);
        o!(self.lines, "def {b}() -> Data:");
        o!(self.lines, "  List<&2, Fr.Ie>");
        o!(self.lines);
        self.emit_r_ext(b, &format!("{b}()"), "Fr.Ies.read(c)");
        o!(self.lines, "def {b}.read(c: Ap.Cur) -> Ap.Rd({b}()):");
        o!(self.lines, "  {b}.r_ext(Ap.Bit.read(c))");
        o!(self.lines);
        o!(self.lines, "def {b}.write(+v: {b}(), +rem: Nat, +rest: Ap.Bits()) -> Ap.Bits():");
        o!(self.lines, "  Ap.Bit.write(False{{}}, rem, Fr.Ies.write(v, Ap.Bit.after(rem), rest))");
        o!(self.lines);
        o!(self.lines, "def {b}.after(+v: {b}(), +rem: Nat) -> Nat:");
        o!(self.lines, "  0n");
        o!(self.lines);
        o!(self.lines, "def {b}.valid(+v: {b}()) -> Bool:");
        o!(self.lines, "  Fr.Ies.valid(v)");
        o!(self.lines);
    }

    /// `b.r_ext`: past a clear extension bit, `body`; a set one is unsupported.
    fn emit_r_ext(&mut self, b: &str, d: &str, body: &str) {
        o!(self.lines, "def {b}.r_ext(r: Ap.Rd(Bool)) -> Ap.Rd({d}):");
        o!(self.lines, "  match r:");
        o!(self.lines, "    case Fail{{e}}:");
        o!(self.lines, "      Fail{{e}}");
        o!(self.lines, "    case Done{{(ext, c)}}:");
        o!(self.lines, "      match ext:");
        o!(self.lines, "        case True{{}}:");
        o!(self.lines, "          Fail{{B.Unsupported{{1}}}}");
        o!(self.lines, "        case False{{}}:");
        o!(self.lines, "          {body}");
        o!(self.lines);
    }

    fn emit_record(&mut self, t: &T, fields: &[Field], ext: bool) -> Result<()> {
        let b = &t.bend;
        let opts: Vec<usize> = (0..fields.len()).filter(|&i| fields[i].optional).collect();
        let k = opts.len();
        let ty = |f: &Field| &self.types[f.ty];
        o!(self.lines, "{}", self.comment(t, "SEQUENCE")?);
        o!(self.lines, "type {b} is Data:");
        o!(self.lines, "  {b}{{{}}}", join(&fields.iter().map(|f| format!("{}: {}", f.name, self.tref(f.ty, f.optional, ""))).collect::<Vec<_>>()));
        o!(self.lines);
        for &i in &opts {
            let (fn_, ft) = (&fields[i].name, ty(&fields[i]));
            let d = self.r(fields[i].ty);
            o!(self.lines, "def {b}.v_{fn_}(m: Maybe<&2, {d}>) -> Bool:");
            o!(self.lines, "  match m:");
            o!(self.lines, "    case None{{}}:");
            o!(self.lines, "      True{{}}");
            o!(self.lines, "    case Some{{v}}:");
            o!(self.lines, "      {}", ft.valid("v"));
            o!(self.lines);
            o!(self.lines, "def {b}.w_{fn_}(m: Maybe<&2, {d}>, +rem: Nat, +rest: Ap.Bits()) -> Ap.Bits():");
            o!(self.lines, "  match m:");
            o!(self.lines, "    case None{{}}:");
            o!(self.lines, "      rest");
            o!(self.lines, "    case Some{{v}}:");
            o!(self.lines, "      {}", ft.write("v", "rem", "rest"));
            o!(self.lines);
            o!(self.lines, "def {b}.a_{fn_}(m: Maybe<&2, {d}>, +rem: Nat) -> Nat:");
            o!(self.lines, "  match m:");
            o!(self.lines, "    case None{{}}:");
            o!(self.lines, "      rem");
            o!(self.lines, "    case Some{{v}}:");
            o!(self.lines, "      {}", ft.after("v", "rem"));
            o!(self.lines);
            o!(self.lines, "def {b}.s_{fn_}(r: Ap.Rd({d})) -> Ap.Rd(Maybe<&2, {d}>):");
            o!(self.lines, "  match r:");
            o!(self.lines, "    case Fail{{e}}:");
            o!(self.lines, "      Fail{{e}}");
            o!(self.lines, "    case Done{{(v, c)}}:");
            o!(self.lines, "      Done{{(Some{{v}}, c)}}");
            o!(self.lines);
            o!(self.lines, "def {b}.o_{fn_}(p: Bool, c: Ap.Cur) -> Ap.Rd(Maybe<&2, {d}>):");
            o!(self.lines, "  match p:");
            o!(self.lines, "    case False{{}}:");
            o!(self.lines, "      Done{{(None{{}}, c)}}");
            o!(self.lines, "    case True{{}}:");
            o!(self.lines, "      {b}.s_{fn_}({})", ft.read("c"));
            o!(self.lines);
        }
        let names: Vec<&str> = fields.iter().map(|f| f.name.as_str()).collect();
        o!(self.lines, "def {b}.valid(x: {b}) -> Bool:");
        o!(self.lines, "  match x:");
        o!(self.lines, "    case {b}{{{}}}:", join(&names));
        let conj: Vec<String> = fields.iter().map(|f| if f.optional { format!("{b}.v_{}({})", f.name, f.name) } else { ty(f).valid(&f.name) }).collect();
        o!(self.lines, "      {}", conj_of(&conj));
        o!(self.lines);
        let m = fields.len();
        let read_field = |i: usize, c: &str| if fields[i].optional { format!("{b}.o_{}(p_{}, {c})", fields[i].name, fields[i].name) } else { self.types[fields[i].ty].read(c) };
        let later_opts = |from: usize| -> Vec<String> { (from..m).filter(|&j| fields[j].optional).map(|j| format!("p_{}", fields[j].name)).collect() };
        for i in (0..m).rev() {
            let f = &fields[i];
            let mut params: Vec<String> = later_opts(i + 1).iter().map(|p| format!("{p}: Bool")).collect();
            params.extend((0..i).map(|j| format!("{}: {}", names[j], self.tref(fields[j].ty, fields[j].optional, ""))));
            params.push(format!("r: Ap.Rd({})", self.tref(f.ty, f.optional, "")));
            o!(self.lines, "def {b}.r_{}({}) -> Ap.Rd({b}):", f.name, join(&params));
            o!(self.lines, "  match r:");
            o!(self.lines, "    case Fail{{e}}:");
            o!(self.lines, "      Fail{{e}}");
            o!(self.lines, "    case Done{{({}, c)}}:", f.name);
            if i == m - 1 {
                o!(self.lines, "      Done{{({b}{{{}}}, c)}}", join(&names));
            } else {
                let mut args = later_opts(i + 2);
                args.extend(names[..=i].iter().map(|s| s.to_string()));
                args.push(read_field(i + 1, "c"));
                o!(self.lines, "      {b}.r_{}({})", fields[i + 1].name, join(&args));
            }
            o!(self.lines);
        }
        let mut first_args = later_opts(1);
        first_args.push(read_field(0, "c"));
        let start = format!("{b}.r_{}({})", names[0], join(&first_args));
        let mut body = start.clone();
        if k > 0 {
            o!(self.lines, "def {b}.r_bm(r: Ap.Rd(Ap.Bits())) -> Ap.Rd({b}):");
            o!(self.lines, "  match r:");
            o!(self.lines, "    case Fail{{e}}:");
            o!(self.lines, "      Fail{{e}}");
            o!(self.lines, "    case Done{{(bm, c)}}:");
            o!(self.lines, "      match bm:");
            o!(self.lines, "        case {} <> Nil{{}}:", opts.iter().map(|&i| format!("p_{}", names[i])).collect::<Vec<_>>().join(" <> "));
            o!(self.lines, "          {start}");
            o!(self.lines, "        case _:");
            o!(self.lines, "          Fail{{B.Short{{}}}}");
            o!(self.lines);
            body = format!("{b}.r_bm(Ap.Bits.read({k}n, c))");
        }
        if ext {
            self.emit_r_ext(b, b, &body);
            body = format!("{b}.r_ext(Ap.Bit.read(c))");
        }
        o!(self.lines, "def {b}.read(c: Ap.Cur) -> Ap.Rd({b}):");
        o!(self.lines, "  {body}");
        o!(self.lines);
        let r0 = if ext { "Ap.Bit.after(rem)" } else { "rem" };
        let rem0 = if k > 0 { format!("Ap.Bits.after({k}n, {r0})") } else { r0.to_string() };
        let after_field = |i: usize, r: &str| if fields[i].optional { format!("{b}.a_{}({}, {r})", names[i], names[i]) } else { self.types[fields[i].ty].after(names[i], r) };
        o!(self.lines, "def {b}.write(x: {b}, +rem: Nat, +rest: Ap.Bits()) -> Ap.Bits():");
        o!(self.lines, "  match x:");
        o!(self.lines, "    case {b}{{{}}}:", join(&names.iter().map(|n| format!("+{n}")).collect::<Vec<_>>()));
        o!(self.lines, "      +r0 = {rem0}");
        for i in 0..m - 1 {
            o!(self.lines, "      +r{} = {}", i + 1, after_field(i, &format!("r{i}")));
        }
        let mut inner = "rest".to_string();
        for i in (0..m).rev() {
            inner = if fields[i].optional { format!("{b}.w_{}({}, r{i}, {inner})", names[i], names[i]) } else { self.types[fields[i].ty].write(names[i], &format!("r{i}"), &inner) };
        }
        if k > 0 {
            let bm = opts.iter().map(|&i| format!("Fr.Present({}, {})", self.r(fields[i].ty), names[i])).collect::<Vec<_>>();
            inner = format!("Ap.Bits.write([{}], {r0}, {inner})", join(&bm));
        }
        if ext {
            inner = format!("Ap.Bit.write(False{{}}, rem, {inner})");
        }
        o!(self.lines, "      {inner}");
        o!(self.lines);
        o!(self.lines, "def {b}.after(x: {b}, +rem: Nat) -> Nat:");
        o!(self.lines, "  match x:");
        o!(self.lines, "    case {b}{{{}}}:", join(&names));
        o!(self.lines, "      +r0 = {rem0}");
        for i in 0..m {
            o!(self.lines, "      +r{} = {}", i + 1, after_field(i, &format!("r{i}")));
        }
        o!(self.lines, "      r{m}");
        o!(self.lines);
        Ok(())
    }

    fn emit_choice(&mut self, t: &T, alts: &[Field], ext: bool) -> Result<()> {
        let b = &t.bend;
        let alts: Vec<(&String, usize)> = alts.iter().map(|a| (&a.name, a.ty)).collect();
        let count = alts.len() as i128;
        let (n, diff) = (bitlen(count - 1), count - 1);
        o!(self.lines, "{}", self.comment(t, "CHOICE")?);
        o!(self.lines, "type {b} is Data:");
        for (an, at) in &alts {
            o!(self.lines, "  {b}_{an}{{v: {}}}", self.r(*at));
        }
        o!(self.lines);
        o!(self.lines, "def {b}.valid(x: {b}) -> Bool:");
        o!(self.lines, "  match x:");
        for (an, at) in &alts {
            o!(self.lines, "    case {b}_{an}{{v}}:");
            o!(self.lines, "      {}", self.types[*at].valid("v"));
        }
        o!(self.lines);
        for (an, at) in &alts {
            o!(self.lines, "def {b}.c_{an}(r: Ap.Rd({})) -> Ap.Rd({b}):", self.r(*at));
            o!(self.lines, "  match r:");
            o!(self.lines, "    case Fail{{e}}:");
            o!(self.lines, "      Fail{{e}}");
            o!(self.lines, "    case Done{{(v, c)}}:");
            o!(self.lines, "      Done{{({b}_{an}{{v}}, c)}}");
            o!(self.lines);
        }
        o!(self.lines, "def {b}.alt(i: Nat, c: Ap.Cur) -> Ap.Rd({b}):");
        o!(self.lines, "  match i:");
        for (j, (an, at)) in alts.iter().enumerate() {
            o!(self.lines, "    case {j}n:");
            o!(self.lines, "      {b}.c_{an}({})", self.types[*at].read("c"));
        }
        o!(self.lines, "    case {count}n+p:");
        o!(self.lines, "      Fail{{B.Invalid{{0}}}}");
        o!(self.lines);
        o!(self.lines, "def {b}.r_idx(r: Ap.Rd(Nat)) -> Ap.Rd({b}):");
        o!(self.lines, "  match r:");
        o!(self.lines, "    case Fail{{e}}:");
        o!(self.lines, "      Fail{{e}}");
        o!(self.lines, "    case Done{{(i, c)}}:");
        o!(self.lines, "      {b}.alt(i, c)");
        o!(self.lines);
        let mut body = format!("{b}.r_idx(Ap.Size.read(False{{}}, {n}n, 0n, {diff}n, c))");
        if ext {
            self.emit_r_ext(b, b, &body);
            body = format!("{b}.r_ext(Ap.Bit.read(c))");
        }
        o!(self.lines, "def {b}.read(c: Ap.Cur) -> Ap.Rd({b}):");
        o!(self.lines, "  {body}");
        o!(self.lines);
        let r0 = if ext { "Ap.Bit.after(rem)" } else { "rem" };
        let r1 = format!("Ap.Size.after(False{{}}, {n}n, {r0})");
        o!(self.lines, "def {b}.write(x: {b}, +rem: Nat, +rest: Ap.Bits()) -> Ap.Bits():");
        o!(self.lines, "  match x:");
        for (j, (an, at)) in alts.iter().enumerate() {
            o!(self.lines, "    case {b}_{an}{{+v}}:");
            let mut inner = format!("Ap.Size.write(False{{}}, {n}n, 0n, {j}n, {r0}, {})", self.types[*at].write("v", &r1, "rest"));
            if ext {
                inner = format!("Ap.Bit.write(False{{}}, rem, {inner})");
            }
            o!(self.lines, "      {inner}");
        }
        o!(self.lines);
        o!(self.lines, "def {b}.after(x: {b}, +rem: Nat) -> Nat:");
        o!(self.lines, "  match x:");
        for (an, at) in &alts {
            o!(self.lines, "    case {b}_{an}{{v}}:");
            o!(self.lines, "      {}", self.types[*at].after("v", &r1));
        }
        o!(self.lines);
        Ok(())
    }

    fn emit_list(&mut self, t: &T, item: usize, s: Size) -> Result<()> {
        let b = &t.bend;
        let it = self.types[item].clone();
        let (al, n, lo, diff) = (flag(s.al), s.n, s.lo, s.diff);
        let d = self.r(item);
        o!(self.lines, "{}", self.comment(t, "SEQUENCE OF")?);
        o!(self.lines, "def {b}() -> Data:");
        o!(self.lines, "  List<&2, {d}>");
        o!(self.lines);
        o!(self.lines, "def {b}.all_valid(xs: {b}()) -> Bool:");
        o!(self.lines, "  match xs:");
        o!(self.lines, "    case Nil{{}}:");
        o!(self.lines, "      True{{}}");
        o!(self.lines, "    case x <> more:");
        o!(self.lines, "      Bool.and({}, {b}.all_valid(more))", it.valid("x"));
        o!(self.lines);
        o!(self.lines, "def {b}.valid(+xs: {b}()) -> Bool:");
        o!(self.lines, "  Bool.and(Ap.Size.valid({lo}n, {diff}n, List.length(&2, {d}, xs)), {b}.all_valid(xs))");
        o!(self.lines);
        o!(self.lines, "def {b}.cons(x: {d}, r: Ap.Rd({b}())) -> Ap.Rd({b}()):");
        o!(self.lines, "  match r:");
        o!(self.lines, "    case Fail{{e}}:");
        o!(self.lines, "      Fail{{e}}");
        o!(self.lines, "    case Done{{(xs, c)}}:");
        o!(self.lines, "      Done{{(x <> xs, c)}}");
        o!(self.lines);
        o!(self.lines, "def {b}.next(r: Ap.Rd({d}), more: Ap.Cur -> Ap.Rd({b}())) -> Ap.Rd({b}()):");
        o!(self.lines, "  match r:");
        o!(self.lines, "    case Fail{{e}}:");
        o!(self.lines, "      Fail{{e}}");
        o!(self.lines, "    case Done{{(x, c)}}:");
        o!(self.lines, "      {b}.cons(x, more(c))");
        o!(self.lines);
        o!(self.lines, "def {b}.items(n: Nat, c: Ap.Cur) -> Ap.Rd({b}()):");
        o!(self.lines, "  match n:");
        o!(self.lines, "    case 0n:");
        o!(self.lines, "      Done{{([], c)}}");
        o!(self.lines, "    case 1n+p:");
        o!(self.lines, "      {b}.next({}, c2 => {b}.items(p, c2))", it.read("c"));
        o!(self.lines);
        o!(self.lines, "def {b}.count(r: Ap.Rd(Nat)) -> Ap.Rd({b}()):");
        o!(self.lines, "  match r:");
        o!(self.lines, "    case Fail{{e}}:");
        o!(self.lines, "      Fail{{e}}");
        o!(self.lines, "    case Done{{(n, c)}}:");
        o!(self.lines, "      {b}.items(n, c)");
        o!(self.lines);
        o!(self.lines, "def {b}.read(c: Ap.Cur) -> Ap.Rd({b}()):");
        o!(self.lines, "  {b}.count(Ap.Size.read({al}, {n}n, {lo}n, {diff}n, c))");
        o!(self.lines);
        o!(self.lines, "def {b}.items_write(xs: {b}(), +rem: Nat, +rest: Ap.Bits()) -> Ap.Bits():");
        o!(self.lines, "  match xs:");
        o!(self.lines, "    case Nil{{}}:");
        o!(self.lines, "      rest");
        o!(self.lines, "    case +x <> more:");
        o!(self.lines, "      {}", it.write("x", "rem", &format!("{b}.items_write(more, {}, rest)", it.after("x", "rem"))));
        o!(self.lines);
        o!(self.lines, "def {b}.write(+xs: {b}(), +rem: Nat, +rest: Ap.Bits()) -> Ap.Bits():");
        o!(self.lines, "  Ap.Size.write({al}, {n}n, {lo}n, List.length(&2, {d}, xs), rem, {b}.items_write(xs, Ap.Size.after({al}, {n}n, rem), rest))");
        o!(self.lines);
        o!(self.lines, "def {b}.items_after(xs: {b}(), +rem: Nat) -> Nat:");
        o!(self.lines, "  match xs:");
        o!(self.lines, "    case Nil{{}}:");
        o!(self.lines, "      rem");
        o!(self.lines, "    case x <> more:");
        o!(self.lines, "      {b}.items_after(more, {})", it.after("x", "rem"));
        o!(self.lines);
        o!(self.lines, "def {b}.after(+xs: {b}(), +rem: Nat) -> Nat:");
        o!(self.lines, "  {b}.items_after(xs, Ap.Size.after({al}, {n}n, rem))");
        o!(self.lines);
        Ok(())
    }

    /// Per-message IE check used by the tests: does the value of a known IE id roundtrip?
    /// Ie.check picks the message from the PDU kind and procedure code.
    fn emit_dispatch(&mut self) {
        let fns = "valid: A -> Bool, write: A -> Ap.Bits(), +bs: B.Bytes()";
        o!(self.lines, "def Ie.roundtrips.end(-A: Data, {fns}, r: Result<&2, &2, B.Err, A>) -> Bool:");
        o!(self.lines, "  match r:");
        o!(self.lines, "    case Fail{{e}}:");
        o!(self.lines, "      False{{}}");
        o!(self.lines, "    case Done{{+v}}:");
        o!(self.lines, "      Bool.and(valid(v), B.bytes_eq(Ap.pack(write(v)), bs))");
        o!(self.lines);
        o!(self.lines, "def Ie.roundtrips(-A: Data, read: Ap.Cur -> Ap.Rd(A), {fns}) -> Bool:");
        o!(self.lines, "  Ie.roundtrips.end(A, valid, write, bs, Fr.View.exact(A, read(Ap.Cur{{0n, Ap.unpack(bs)}})))");
        o!(self.lines);
        for msg in self.messages.keys().cloned().collect::<Vec<_>>() {
            o!(self.lines, "def {}.ie_check(id: Nat, +value: B.Bytes()) -> Maybe<&2, Bool>:", self.ty(&msg).map_or("", |t| &t.bend));
            o!(self.lines, "  match id:");
            for (iid, _, t, _) in self.view_rows(&msg) {
                let tb = &self.types[t].bend;
                o!(self.lines, "    case {iid}n:");
                o!(self.lines, "      Some{{Ie.roundtrips({}, {tb}.read, v => {tb}.valid(v), v => {tb}.write(v, 0n, []), value)}}", self.r(t));
            }
            o!(self.lines, "    case _:");
            o!(self.lines, "      None{{}}");
            o!(self.lines);
        }
        let lines = self.dispatch("Ie.check", "id: Nat, +value: B.Bytes()", "Maybe<&2, Bool>", |b| format!("{b}.ie_check(id, value)"), "None{}");
        self.lines.extend(lines);
        o!(self.lines);
    }

    /// `name(kind, code, ...)`: the per-message function of the PDU type that
    /// NGAP-ELEMENTARY-PROCEDURES binds to (PDU kind, procedure code).
    pub fn dispatch(&self, name: &str, params: &str, result: &str, call: impl Fn(&str) -> String, miss: &str) -> Vec<String> {
        let mut lines = vec![format!("def {name}(kind: Nat, code: Nat, {params}) -> {result}:"), "  match kind code:".to_string()];
        for ((kind, code), msg) in &self.procs {
            if let Some(t) = self.messages.get(msg).and(self.ty(msg)) {
                lines.push(format!("    case {kind}n {code}n:"));
                lines.push(format!("      {}", call(&t.bend)));
            }
        }
        lines.extend(["    case _ _:".to_string(), format!("      {miss}")]);
        lines
    }

    /// (IE id, field name, type, mandatory) for the IEs of msg whose type is generated.
    pub fn view_rows(&self, msg: &str) -> Vec<ViewRow> {
        let mut rows = Vec::new();
        for row in &self.messages[msg] {
            if let Some(&t) = self.model.ref_name(&row.ty).and_then(|n| self.by_name.get(n)) {
                rows.push((row.id, bname(&self.ids[&row.id][3..]).to_lowercase(), t, row.presence == "mandatory"));
            }
        }
        rows
    }

    /// The procedure codes of the generated messages and the ids of their IEs, named as in NGAP-Constants.
    fn emit_constants(&mut self) -> Result<()> {
        let procs = self.model.constants("ProcedureCode")?;
        let codes: Vec<i128> = self.procs.iter().filter(|(_, m)| self.messages.contains_key(*m)).map(|((_, c), _)| *c).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
        let ids: Vec<i128> = self.messages.keys().flat_map(|m| self.view_rows(m)).map(|r| r.0).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
        for (space, names, values) in [("Proc", &procs, codes), ("Id", &self.ids.clone(), ids)] {
            for v in values {
                let name = names.get(&v).ok_or_else(|| format!("{space} {v} has no id- constant"))?;
                o!(self.lines, "def {space}.{}() -> U32:", bname(&name[3..]));
                o!(self.lines, "  {v}");
                o!(self.lines);
            }
        }
        Ok(())
    }

    fn emit_views(&mut self) -> String {
        self.lines.clear();
        for l in ["import Base", "import ../../bytes.bend as B", "import ../../aper.bend as Ap", "import ../frame.bend as Fr", "import ./types.bend as G", ""] {
            o!(self.lines, "{l}");
        }
        o!(self.lines, "# GENERATED by tools/ngap-gen/gen.py from TS 38.413 V17.15.0; do not edit.");
        o!(self.lines, "# One view per message (its object set): mandatory IEs are plain fields,");
        o!(self.lines, "# optional ones Maybe. A view succeeds only past Fr.View.prelude (no");
        o!(self.lines, "# duplicate id, every reject IE comprehended) and with every mandatory IE");
        o!(self.lines, "# present, each value a complete encoding of its type.");
        o!(self.lines);
        for msg in self.messages.keys().cloned().collect::<Vec<_>>() {
            let mb = self.ty(&msg).map_or(String::new(), |t| t.bend.clone());
            let rows = self.view_rows(&msg);
            let n = rows.len();
            o!(self.lines, "# {msg}");
            o!(self.lines, "type {mb}.View is Data:");
            o!(self.lines, "  {mb}.View{{{}}}", join(&rows.iter().map(|(_, f, t, mand)| format!("{f}: {}", self.qref(*t, !mand))).collect::<Vec<_>>()));
            o!(self.lines);
            o!(self.lines, "def {mb}.known() -> List<&2, U32>:");
            o!(self.lines, "  [{}]", join(&rows.iter().map(|r| r.0.to_string()).collect::<Vec<_>>()));
            o!(self.lines);
            let fields: Vec<String> = rows.iter().map(|r| r.1.clone()).collect();
            let nxt = |i: usize, exprs: &[String]| {
                if i == n {
                    format!("Done{{{mb}.View{{{}}}}}", join(exprs))
                } else {
                    let mut args = vec!["ies".to_string()];
                    args.extend_from_slice(exprs);
                    args.push(format!("Fr.Ies.lookup({}, ies)", rows[i].0));
                    format!("{mb}.v_{}({})", fields[i], join(&args))
                }
            };
            for i in (0..n).rev() {
                let (iid, fn_, tn, mand) = &rows[i];
                let d = self.qref(*tn, false);
                let mut prev = vec!["+ies: List<&2, Fr.Ie>".to_string()];
                prev.extend((0..i).map(|j| format!("{}: {}", fields[j], self.qref(rows[j].2, !rows[j].3))));
                let mut dp = prev.clone();
                dp.push(format!("r: Result<&2, &2, B.Err, {d}>"));
                o!(self.lines, "def {mb}.d_{fn_}({}) -> Result<&2, &2, B.Err, {mb}.View>:", join(&dp));
                o!(self.lines, "  match r:");
                o!(self.lines, "    case Fail{{e}}:");
                o!(self.lines, "      Fail{{e}}");
                o!(self.lines, "    case Done{{{fn_}}}:");
                let mut exprs = fields[..i].to_vec();
                exprs.push(if *mand { fn_.clone() } else { format!("Some{{{fn_}}}") });
                o!(self.lines, "      {}", nxt(i + 1, &exprs));
                o!(self.lines);
                let mut vp = prev;
                vp.push("m: Maybe<&2, B.Bytes()>".into());
                o!(self.lines, "def {mb}.v_{fn_}({}) -> Result<&2, &2, B.Err, {mb}.View>:", join(&vp));
                o!(self.lines, "  match m:");
                o!(self.lines, "    case None{{}}:");
                if *mand {
                    o!(self.lines, "      Fail{{B.Invalid{{{iid}}}}}");
                } else {
                    let mut exprs = fields[..i].to_vec();
                    exprs.push("None{}".into());
                    o!(self.lines, "      {}", nxt(i + 1, &exprs));
                }
                o!(self.lines, "    case Some{{bs}}:");
                let exact = format!("Fr.View.exact({d}, G.{})", self.types[*tn].read("Ap.Cur{0n, Ap.unpack(bs)}"));
                let mut args = vec!["ies".to_string()];
                args.extend_from_slice(&fields[..i]);
                args.push(exact);
                o!(self.lines, "      {mb}.d_{fn_}({})", join(&args));
                o!(self.lines);
            }
            o!(self.lines, "def {mb}.v_prelude(r: Result<&2, &2, B.Err, List<&2, Fr.Ie>>) -> Result<&2, &2, B.Err, {mb}.View>:");
            o!(self.lines, "  match r:");
            o!(self.lines, "    case Fail{{e}}:");
            o!(self.lines, "      Fail{{e}}");
            o!(self.lines, "    case Done{{+ies}}:");
            o!(self.lines, "      {}", nxt(0, &[]));
            o!(self.lines);
            o!(self.lines, "def {mb}.view(ies: List<&2, Fr.Ie>) -> Result<&2, &2, B.Err, {mb}.View>:");
            o!(self.lines, "  {mb}.v_prelude(Fr.View.prelude({mb}.known(), ies))");
            o!(self.lines);
        }
        o!(self.lines, "# Whether the view of the message a PDU kind and procedure code name accepts a container (for the tests).");
        let lines = self.dispatch("View.check", "ies: List<&2, Fr.Ie>", "Maybe<&2, Bool>", |b| format!("Some{{Bool.not(Result.is_fail(&2, &2, B.Err, {b}.View, {b}.view(ies)))}}"), "None{}");
        self.lines.extend(lines);
        finish(&self.lines)
    }

    fn emit_types(&mut self) -> Result<String> {
        self.lines.clear();
        for l in ["import Base", "import ../../bytes.bend as B", "import ../../aper.bend as Ap", "import ../frame.bend as Fr", ""] {
            o!(self.lines, "{l}");
        }
        o!(self.lines, "# GENERATED by tools/ngap-gen/gen.py from TS 38.413 V17.15.0; do not edit.");
        o!(self.lines, "# Every type of the milestone message set (tiers M and R): its datatype,");
        o!(self.lines, "# `read`, `write`, `after` and `valid`, on the APER primitives, after the");
        o!(self.lines, "# procedure codes and IE ids they use (TS 38.413 §9.4.7).");
        o!(self.lines);
        self.emit_constants()?;
        self.emit_all()?;
        self.emit_dispatch();
        Ok(finish(&self.lines))
    }

    /// The generated files, by name, in `FILES` order.
    pub fn files(&mut self) -> Result<Vec<(&'static str, String)>> {
        let types = self.emit_types()?;
        let views = self.emit_views();
        Ok(vec![("types.bend", types), ("views.bend", views), ("laws.bend", proofs::laws(self)), ("proofs.bend", proofs::proofs(self)), ("show.bend", show::show(self)?)])
    }
}

/// Nested `Bool.and` of the terms, `True{}` for none.
pub fn conj_of(terms: &[String]) -> String {
    match terms {
        [] => "True{}".into(),
        [t] => t.clone(),
        [t, rest @ ..] => format!("Bool.and({t}, {})", conj_of(rest)),
    }
}

/// `gen ASN_DIR OUT_DIR`: write the generated files; the summary line.
pub fn write(asn: &Path, out: &Path) -> Result<String> {
    let mut g = Gen::build(asn)?;
    let files = g.files()?;
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    for (name, text) in files {
        std::fs::write(out.join(name), text).map_err(|e| format!("{name}: {e}"))?;
    }
    Ok(format!("{} types, {} views, laws, proofs and show -> {}", g.topo.len(), g.messages.len(), out.display()))
}

/// One `ok`/`DIFF` line per file either side has, and whether every file agrees byte for byte.
pub fn compare(fresh: &BTreeMap<String, Vec<u8>>, committed: &BTreeMap<String, Vec<u8>>) -> (Vec<String>, bool) {
    let names: std::collections::BTreeSet<&String> = fresh.keys().chain(committed.keys()).collect();
    let mut ok = true;
    let lines = names
        .into_iter()
        .map(|name| {
            let diff = match (fresh.get(name), committed.get(name)) {
                (Some(a), Some(b)) if a == b => return format!("ok   {name}"),
                (Some(a), Some(b)) => format!("line {} differs", first_diff_line(a, b)),
                (Some(_), None) => "generated, not committed".into(),
                (None, _) => "committed, not generated".into(),
            };
            ok = false;
            format!("DIFF {name}: {diff}")
        })
        .collect();
    (lines, ok)
}

fn first_diff_line(a: &[u8], b: &[u8]) -> usize {
    let i = a.iter().zip(b).position(|(x, y)| x != y).unwrap_or(a.len().min(b.len()));
    1 + a[..i].iter().filter(|&&c| c == b'\n').count()
}

/// `check ASN_DIR GEN_DIR`: regenerate in memory and compare with every `.bend` file in GEN_DIR;
/// true when all agree.
pub fn check(asn: &Path, dir: &Path) -> Result<bool> {
    let fresh = Gen::build(asn)?.files()?.into_iter().map(|(n, t)| (n.to_string(), t.into_bytes())).collect();
    let mut committed = BTreeMap::new();
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let p = e.map_err(|e| e.to_string())?.path();
        if let (Some(name), Some("bend")) = (p.file_name().and_then(|n| n.to_str()), p.extension().and_then(|x| x.to_str())) {
            committed.insert(name.to_string(), std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?);
        }
    }
    let (lines, ok) = compare(&fresh, &committed);
    for line in lines {
        println!("{line}");
    }
    println!("{}", if ok { "generated code is current" } else { "generated code differs: `pmc-tools ngap gen ASN_DIR GEN_DIR` rewrites it" });
    Ok(ok)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn files(entries: &[(&str, &str)]) -> BTreeMap<String, Vec<u8>> {
        entries.iter().map(|(n, t)| (n.to_string(), t.as_bytes().to_vec())).collect()
    }

    #[test]
    fn compare_reports_equal_altered_missing_and_extra_files() {
        let fresh = files(&[("a.bend", "x\ny\n"), ("b.bend", "x\ny\n"), ("c.bend", "")]);
        let committed = files(&[("a.bend", "x\ny\n"), ("b.bend", "x\nY\n"), ("d.bend", "")]);
        let (lines, ok) = compare(&fresh, &committed);
        assert!(!ok);
        assert_eq!(lines, ["ok   a.bend", "DIFF b.bend: line 2 differs", "DIFF c.bend: generated, not committed", "DIFF d.bend: committed, not generated"]);
        assert!(compare(&fresh, &fresh).1);
    }

    #[test]
    fn compare_sees_line_endings() {
        assert_eq!(compare(&files(&[("a.bend", "x\n")]), &files(&[("a.bend", "x\r\n")])).0, ["DIFF a.bend: line 1 differs"]);
    }
}
