//! The NGAP model the generator reads: TS 38.413's six modules linked into one name space,
//! with parameterised types instantiated, constants resolved and object sets read in their
//! class's syntax. `closure` and `ies` print what the generator's message set reaches.

use crate::asn1::{self, Arg, Assignment, Bounds, Class, Constraint, Kind, ObjectSet, Range, SetElem, Setting, Type, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::path::Path;

pub type Result<T> = std::result::Result<T, String>;

pub const MESSAGES: [&str; 31] = [
    "NGSetupRequest", "NGSetupResponse", "NGSetupFailure",
    "InitialUEMessage", "DownlinkNASTransport", "UplinkNASTransport",
    "InitialContextSetupRequest", "InitialContextSetupResponse", "InitialContextSetupFailure",
    "UEContextReleaseRequest", "UEContextReleaseCommand", "UEContextReleaseComplete",
    "PDUSessionResourceSetupRequest", "PDUSessionResourceSetupResponse",
    "ErrorIndication",
    "PathSwitchRequest", "PathSwitchRequestAcknowledge", "PathSwitchRequestFailure",
    "HandoverRequired", "HandoverRequest", "HandoverRequestAcknowledge",
    "HandoverFailure", "HandoverCommand", "HandoverPreparationFailure",
    "HandoverNotify", "HandoverCancel", "HandoverCancelAcknowledge",
    "UplinkRANStatusTransfer", "DownlinkRANStatusTransfer",
    "PDUSessionResourceReleaseCommand", "PDUSessionResourceReleaseResponse",
];
pub const TRANSFERS: [&str; 13] = [
    "PDUSessionResourceSetupRequestTransfer", "PDUSessionResourceSetupResponseTransfer",
    "PathSwitchRequestTransfer", "PathSwitchRequestAcknowledgeTransfer",
    "PathSwitchRequestUnsuccessfulTransfer", "PathSwitchRequestSetupFailedTransfer",
    "HandoverRequiredTransfer", "HandoverCommandTransfer", "HandoverPreparationUnsuccessfulTransfer",
    "HandoverRequestAcknowledgeTransfer", "HandoverResourceAllocationUnsuccessfulTransfer",
    "PDUSessionResourceReleaseCommandTransfer", "PDUSessionResourceReleaseResponseTransfer",
];
/// Sent by the gNB, so decoded by the AMF. ErrorIndication goes both ways.
pub const INBOUND: [&str; 24] = [
    "NGSetupRequest", "InitialUEMessage", "UplinkNASTransport", "InitialContextSetupResponse",
    "InitialContextSetupFailure", "UEContextReleaseRequest", "UEContextReleaseComplete",
    "PDUSessionResourceSetupResponse", "ErrorIndication", "PDUSessionResourceSetupResponseTransfer",
    "PathSwitchRequest", "HandoverRequired", "HandoverRequestAcknowledge", "HandoverFailure",
    "HandoverNotify", "HandoverCancel", "UplinkRANStatusTransfer",
    "PathSwitchRequestTransfer", "PathSwitchRequestSetupFailedTransfer", "HandoverRequiredTransfer",
    "HandoverRequestAcknowledgeTransfer", "HandoverResourceAllocationUnsuccessfulTransfer",
    "PDUSessionResourceReleaseResponse", "PDUSessionResourceReleaseResponseTransfer",
];
/// Optional IEs the milestones need beyond the tiers: the PDU session setup results (75, 58)
/// the SMF receives and the aggregate bit rates (110, 130) it sends; the handover session
/// lists that carry a transfer: the sessions a Path Switch could not set up (57) or released
/// (68), the target's failed sessions (56) and the Handover Command's sessions, handed over
/// (59) and to release (78).
const EXTRA_IES: [i128; 9] = [56, 57, 58, 59, 68, 75, 78, 110, 130];
/// TS 38.413 spells eleven of its iE-Extensions fields "iE-Extension".
const EXT_CONTAINERS: [&str; 3] = ["iE-Extensions", "iE-Extension", "choice-Extensions"];
const CONTAINER_TYPES: [&str; 5] = ["ProtocolExtensionContainer", "ProtocolExtensionField", "ProtocolIE-Container", "ProtocolIE-Field", "ProtocolIE-SingleContainer"];
const TIER_ORDER: &str = "MROX";
const TIERS: [(char, &str); 4] = [
    ('M', "reached from mandatory IEs (and from the fixed components of the types reached)"),
    ('R', "also reached from optional IEs with criticality reject in messages the AMF receives;\n\
           #   an AMF that does not comprehend such an IE must reject the procedure (TS 38.413 10.3.4-10.3.5);\n\
           #   and from the optional IEs the SMF needs (EXTRA_IES)"),
    ('O', "also reached from the remaining optional IEs"),
    ('X', "also reached through iE-Extensions / choice-Extensions rows"),
];

/// The longest chain of references `deref` and `num` follow before calling it a cycle.
const MAX_CHAIN: usize = 64;

/// One row of an IE or extension object set.
#[derive(Clone, Debug)]
pub struct Row {
    pub id: i128,
    pub criticality: String,
    pub presence: String,
    pub ty: Type,
}

type Object = Vec<(String, Setting)>;

pub struct Model {
    types: HashMap<String, (Vec<String>, Type)>,
    values: HashMap<String, Value>,
    classes: HashMap<String, Class>,
    sets: HashMap<String, (String, ObjectSet)>,
    objects: HashMap<String, (String, asn1::Toks)>,
    /// NGAP-Constants' value assignments, in order: name, type name, value.
    constants: Vec<(String, String, Value)>,
}

pub fn is_inbound(name: &str) -> bool {
    INBOUND.contains(&name)
}

impl Model {
    /// The model of the `.asn` modules in `dir`.
    pub fn load(dir: &Path) -> Result<Model> {
        Model::from_texts(&Model::read(dir)?)
    }

    /// The (file name, text) of each `.asn` module in `dir`, by file name.
    pub fn read(dir: &Path) -> Result<Vec<(String, String)>> {
        let mut files: Vec<_> = std::fs::read_dir(dir)
            .map_err(|e| format!("{}: {e}", dir.display()))?
            .map(|e| e.map(|e| e.path()).map_err(|e| e.to_string()))
            .collect::<Result<_>>()?;
        files.retain(|p| p.extension().is_some_and(|x| x == "asn"));
        files.sort();
        let mut texts = Vec::new();
        for f in files {
            texts.push((f.display().to_string(), std::fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?));
        }
        Ok(texts)
    }

    /// The model of the modules in `texts`, each a (file name, text) pair.
    pub fn from_texts(texts: &[(String, String)]) -> Result<Model> {
        let mut m = Model { types: HashMap::new(), values: HashMap::new(), classes: HashMap::new(), sets: HashMap::new(), objects: HashMap::new(), constants: Vec::new() };
        let mut names = HashSet::new();
        for (file, text) in texts {
            let module = asn1::parse_module(text).map_err(|e| format!("{file}: {e}"))?;
            for (name, a) in module.assignments {
                if !names.insert(name.clone()) {
                    return Err(format!("{file}: {name} is assigned twice"));
                }
                match a {
                    Assignment::Type { params, ty } => drop(m.types.insert(name, (params, ty))),
                    Assignment::Value { ty, value } => {
                        if module.name == "NGAP-Constants" {
                            if let Kind::Ref { name: tn, .. } = &ty.kind {
                                m.constants.push((name.clone(), tn.clone(), value.clone()));
                            }
                        }
                        m.values.insert(name, value);
                    }
                    Assignment::Class(c) => drop(m.classes.insert(name, c)),
                    Assignment::ObjectSet { class, set } => drop(m.sets.insert(name, (class, set))),
                    Assignment::Object { class, body } => drop(m.objects.insert(name, (class, body))),
                }
            }
        }
        Ok(m)
    }

    /// The definition of the type assignment `name`.
    pub fn find(&self, name: &str) -> Result<&Type> {
        self.types.get(name).map(|d| &d.1).ok_or_else(|| format!("no type {name}"))
    }

    pub fn is_named(&self, name: &str) -> bool {
        self.types.contains_key(name)
    }

    /// The name of the type assignment `ty` refers to, None for a type written inline.
    pub fn ref_name<'t>(&self, ty: &'t Type) -> Option<&'t str> {
        match &ty.kind {
            Kind::Ref { name, .. } if self.types.contains_key(name) => Some(name),
            _ => None,
        }
    }

    /// `ty` with every reference followed to the definition, parameters substituted.
    pub fn deref(&self, ty: &Type) -> Result<Type> {
        let mut ty = ty.clone();
        for _ in 0..MAX_CHAIN {
            let Kind::Ref { name, args } = &ty.kind else { return Ok(ty) };
            ty = self.expand(name, args)?;
        }
        Err(format!("a chain of more than {MAX_CHAIN} type references"))
    }

    fn expand(&self, name: &str, args: &[Arg]) -> Result<Type> {
        let (params, def) = self.types.get(name).ok_or_else(|| format!("no type {name}"))?;
        if params.len() != args.len() {
            return Err(format!("{name} takes {} parameters, given {}", params.len(), args.len()));
        }
        let env: HashMap<&str, &Arg> = params.iter().map(String::as_str).zip(args).collect();
        Ok(subst(def, &env))
    }

    /// The constraints written on `ty`; an instance of a parameterised type also carries its
    /// definition's.
    pub fn constraints_of(&self, ty: &Type) -> Result<Vec<Constraint>> {
        let mut out = ty.constraints.clone();
        if let Kind::Ref { name, args } = &ty.kind {
            if !args.is_empty() {
                out.extend(self.constraints_of(&self.expand(name, args)?)?);
            }
        }
        Ok(out)
    }

    pub fn num(&self, v: &Value) -> Result<i128> {
        let mut v = v;
        for _ in 0..MAX_CHAIN {
            match v {
                Value::Num(n) => return Ok(*n),
                Value::Ref(r) => v = self.values.get(r).ok_or_else(|| format!("no value {r}"))?,
            }
        }
        Err(format!("a chain of more than {MAX_CHAIN} value references"))
    }

    /// (lb, ub, extensible) of a constraint whose root is one range.
    pub fn range(&self, b: &Bounds) -> Result<(i128, i128, bool)> {
        let [r] = b.root.as_slice() else { return Err("a union of ranges, whose bounds the generator does not compute".into()) };
        let bound = |v: &Option<Value>| v.as_ref().map(|v| self.num(v)).transpose()?.ok_or_else(|| "MIN or MAX in a constraint the generator uses".to_string());
        Ok((bound(&r.lb)?, bound(&r.ub)?, b.ext.is_some()))
    }

    fn objects(&self, set: &ObjectSet, class: Option<&str>, out: &mut Vec<Object>) -> Result<()> {
        for e in set.root.iter().chain(set.ext.iter().flatten()) {
            match e {
                SetElem::Object(body) => {
                    let class = class.ok_or("an object outside a named object set")?;
                    out.push(asn1::object_settings(self.classes.get(class).ok_or_else(|| format!("no class {class}"))?, body)?);
                }
                SetElem::Ref(r) => {
                    if let Some((c, s)) = self.sets.get(r) {
                        self.objects(s, Some(c), out)?;
                    } else if let Some((c, body)) = self.objects.get(r) {
                        out.push(asn1::object_settings(self.classes.get(c).ok_or_else(|| format!("no class {c}"))?, body)?);
                    } else {
                        return Err(format!("no object or object set {r}"));
                    }
                }
            }
        }
        Ok(())
    }

    /// (PDU kind index, procedure code) -> message type name, from NGAP-ELEMENTARY-PROCEDURES.
    pub fn procedures(&self) -> Result<BTreeMap<(usize, i128), String>> {
        let (class, set) = self.sets.get("NGAP-ELEMENTARY-PROCEDURES").ok_or("no NGAP-ELEMENTARY-PROCEDURES")?;
        let mut objs = Vec::new();
        self.objects(set, Some(class), &mut objs)?;
        let mut out = BTreeMap::new();
        for o in objs {
            let code = self.num(value(&o, "procedureCode")?)?;
            for (kind, key) in ["InitiatingMessage", "SuccessfulOutcome", "UnsuccessfulOutcome"].into_iter().enumerate() {
                if let Some((_, Setting::Type(t))) = o.iter().find(|(f, _)| f == key) {
                    out.insert((kind, code), self.ref_name(t).ok_or("an inline procedure message")?.to_string());
                }
            }
        }
        Ok(out)
    }

    /// Value -> name of the `id-` constants of type `ty` (ProcedureCode, ProtocolIE-ID).
    pub fn constants(&self, ty: &str) -> Result<HashMap<i128, String>> {
        let mut out = HashMap::new();
        for (name, t, v) in &self.constants {
            if name.starts_with("id-") && t == ty {
                out.insert(self.num(v)?, name.clone());
            }
        }
        Ok(out)
    }

    /// Rows of the object set constraining an open type (IE or extension value).
    fn table_rows(&self, open: &Type) -> Result<Vec<Row>> {
        let mut objs = Vec::new();
        for c in &open.constraints {
            if let Constraint::Table(set) = c {
                self.objects(set, None, &mut objs)?;
                break;
            }
        }
        objs.iter()
            .map(|o| {
                let ty = o.iter().find_map(|(f, s)| match s {
                    Setting::Type(t) if f == "Value" || f == "Extension" => Some(t.clone()),
                    _ => None,
                });
                Ok(Row {
                    id: self.num(value(o, "id")?)?,
                    criticality: ident(value(o, "criticality")?)?,
                    presence: ident(value(o, "presence")?)?,
                    ty: ty.ok_or("a row without a type")?,
                })
            })
            .collect()
    }

    /// Rows of a ProtocolIE-Container / -SingleContainer / ProtocolExtensionContainer component.
    pub fn container_rows(&self, component: &Type) -> Result<Vec<Row>> {
        let c = self.deref(component)?;
        let field = match c.kind {
            Kind::SequenceOf(item) => self.deref(&item)?,
            _ => c,
        };
        let Kind::Sequence(comps) = &field.kind else { return Err("a container whose field is not a SEQUENCE".into()) };
        let open = comps.root.iter().find(|c| c.name == "value" || c.name == "extensionValue").ok_or("a container field without a value")?;
        self.table_rows(&open.ty)
    }

    /// The components of a SEQUENCE or CHOICE, root then extension additions.
    pub fn components(ty: &Type) -> Vec<&asn1::Component> {
        match &ty.kind {
            Kind::Sequence(c) | Kind::Choice(c) => c.root.iter().chain(c.ext.iter().flatten()).collect(),
            _ => vec![],
        }
    }

    fn bound(&self, r: &Range) -> Result<String> {
        let lb = r.lb.as_ref().map(|v| self.num(v)).transpose()?;
        let ub = r.ub.as_ref().map(|v| self.num(v)).transpose()?;
        let show = |n: Option<i128>, open: &str| n.map_or(open.to_string(), |n| n.to_string());
        Ok(if lb == ub { show(lb, "None") } else { format!("{}..{}", show(lb, "MIN"), show(ub, "MAX")) })
    }

    fn constraints(&self, ty: &Type) -> Result<String> {
        let mut out = Vec::new();
        for c in self.constraints_of(ty)? {
            match &c {
                Constraint::Value(b) | Constraint::Size(b) => {
                    let mut body = b.root.iter().map(|r| self.bound(r)).collect::<Result<Vec<_>>>()?.join(", ");
                    if b.ext.is_some() {
                        body += ", ...";
                    }
                    out.push(if matches!(c, Constraint::Size(_)) { format!("(SIZE({body}))") } else { format!("({body})") });
                }
                Constraint::Containing(t) => out.push(format!("(CONTAINING {})", self.ref_name(t).map_or_else(|| self.render(t), |n| Ok(n.to_string()))?)),
                Constraint::Table(_) => {}
            }
        }
        Ok(out.join(" "))
    }

    fn render_ref_or_inline(&self, ty: &Type) -> Result<String> {
        match self.ref_name(ty) {
            Some(name) if !CONTAINER_TYPES.contains(&name) => Ok(format!("{name} {}", self.constraints(ty)?).trim_end().to_string()),
            _ => self.render(ty),
        }
    }

    /// One-line resolved definition of `ty`, naming referenced types instead of expanding them.
    pub fn render(&self, ty: &Type) -> Result<String> {
        if let Some(name) = self.ref_name(ty).filter(|n| CONTAINER_TYPES.contains(n)) {
            let head = [name.to_string(), self.constraints(ty)?].into_iter().filter(|s| !s.is_empty()).collect::<Vec<_>>().join(" ");
            return Ok(format!("<{head}: {} known rows>", self.container_rows(ty)?.len()));
        }
        let d = self.deref(ty)?;
        Ok(match &d.kind {
            Kind::Sequence(c) | Kind::Choice(c) => {
                let mut parts = Vec::new();
                for comp in &c.root {
                    parts.push(format!("{} {}{}", comp.name, self.render_ref_or_inline(&comp.ty)?, if comp.optional { " OPTIONAL" } else { "" }));
                }
                if let Some(ext) = &c.ext {
                    parts.push("...".into());
                    for comp in ext {
                        parts.push(format!("{} {}", comp.name, self.render_ref_or_inline(&comp.ty)?));
                    }
                }
                format!("{} {{ {} }}", type_name(&d), parts.join(", "))
            }
            Kind::SequenceOf(item) => format!("SEQUENCE {} OF {}", self.constraints(&d)?, self.render_ref_or_inline(item)?),
            Kind::Enumerated { root, ext } => {
                let mut body = root.join(", ");
                if let Some(ext) = ext {
                    body += ", ...";
                    for n in ext {
                        write!(body, ", {n}").map_err(|e| e.to_string())?;
                    }
                }
                format!("ENUMERATED {{ {body} }}")
            }
            _ => format!("{} {}", type_name(&d), self.constraints(&d)?).trim_end().to_string(),
        })
    }

    /// The types `ty`'s encoding directly contains, as far as the tier follows open types.
    fn children(&self, ty: &Type, tier: char, inbound: bool) -> Result<Vec<Type>> {
        let mut constraints = self.constraints_of(ty)?;
        if let Kind::Ref { args, .. } = &ty.kind {
            if args.is_empty() {
                constraints.extend(self.deref(ty)?.constraints);
            }
        }
        let mut out: Vec<Type> = constraints.into_iter().filter_map(|c| if let Constraint::Containing(t) = c { Some(t) } else { None }).collect();
        if self.ref_name(ty) == Some("ProtocolIE-Container") {
            for row in self.container_rows(ty)? {
                if wanted(&row, tier, inbound) {
                    out.push(row.ty);
                }
            }
            return Ok(out);
        }
        let d = self.deref(ty)?;
        if let Kind::SequenceOf(item) = &d.kind {
            out.push((**item).clone());
        }
        for c in Model::components(&d) {
            if !EXT_CONTAINERS.contains(&c.name.as_str()) {
                out.push(c.ty.clone());
            } else if tier == 'X' {
                out.extend(self.container_rows(&c.ty)?.into_iter().map(|r| r.ty));
            }
        }
        Ok(out)
    }

    /// Named NGAP types reachable from the named roots, skipping the generic container types,
    /// in the order they are first reached.
    pub fn closure(&self, roots: &[&str], tier: char) -> Result<Vec<String>> {
        let mut seen = Seen::default();
        for root in roots {
            seen.insert(root);
            self.walk(self.find(root)?.clone(), tier, is_inbound(root), &mut seen)?;
        }
        Ok(seen.order)
    }

    fn walk(&self, start: Type, tier: char, inbound: bool, seen: &mut Seen) -> Result<()> {
        let mut stack = vec![start];
        while let Some(ty) = stack.pop() {
            if let Some(name) = self.ref_name(&ty).filter(|n| !CONTAINER_TYPES.contains(n)) {
                if !seen.insert(name) {
                    continue;
                }
            }
            stack.extend(self.children(&ty, tier, inbound)?);
        }
        Ok(())
    }

    pub fn message_ies(&self, msg: &str) -> Result<Vec<Row>> {
        let def = self.find(msg)?;
        let comp = Model::components(def).into_iter().find(|c| c.name == "protocolIEs").ok_or_else(|| format!("{msg} has no protocolIEs"))?;
        self.container_rows(&comp.ty)
    }

    fn row_type_name(&self, row: &Row) -> Result<String> {
        self.ref_name(&row.ty).map_or_else(|| self.render(&row.ty), |n| Ok(n.to_string()))
    }

    /// `ies MESSAGE...`: the IEs of each message and every named type they reach, printed as
    /// each message is done.
    pub fn ies(&self, msgs: &[&str], out: &mut impl std::io::Write) -> Result<()> {
        let names = self.constants("ProtocolIE-ID")?;
        for msg in msgs {
            let mut o = String::new();
            line(&mut o, format!("== {msg}"));
            for row in self.message_ies(msg)? {
                let name = names.get(&row.id).map_or("?", String::as_str);
                line(&mut o, format!("  IE {:>3} {name:<45} {:<7} {:<11} {}", row.id, row.criticality, row.presence, self.row_type_name(&row)?));
            }
            let mut reached = self.closure(&[msg], 'O')?;
            line(&mut o, format!("  -- {} named types reached, the message included (all IEs, CONTAINING followed, extension containers not followed):", reached.len()));
            reached.sort_by_key(|n| n.to_lowercase());
            for name in reached {
                line(&mut o, format!("  {name} ::= {}", self.render(self.find(&name)?)?));
            }
            out.write_all(o.as_bytes()).map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    /// `closure`: the type closure of the milestone message set, by tier, and what each
    /// optional IE would add to it.
    pub fn closure_report(&self) -> Result<String> {
        let roots: Vec<&str> = MESSAGES.iter().chain(TRANSFERS.iter()).copied().collect();
        let mut tiers = HashMap::new();
        for t in TIER_ORDER.chars() {
            tiers.insert(t, self.closure(&roots, t)?);
        }
        let mut tier_of: HashMap<&str, char> = HashMap::new();
        for t in TIER_ORDER.chars().rev() {
            for name in &tiers[&t] {
                tier_of.insert(name, t);
            }
        }
        let mut kinds: Vec<(&str, usize)> = Vec::new();
        for name in &tiers[&'O'] {
            let k = type_name(self.find(name)?);
            match kinds.iter_mut().find(|(n, _)| *n == k) {
                Some(e) => e.1 += 1,
                None => kinds.push((k, 1)),
            }
        }
        kinds.sort_by_key(|(_, v)| std::cmp::Reverse(*v));
        let mut o = String::new();
        line(&mut o, "# NGAP type closure for the milestone message set".into());
        line(&mut o, format!("# messages ({}): {}", MESSAGES.len(), MESSAGES.join(" ")));
        line(&mut o, format!("# transfers ({}): {}", TRANSFERS.len(), TRANSFERS.join(" ")));
        line(&mut o, "# Counted: named NGAP type assignments, including the messages and transfers themselves.".into());
        line(&mut o, format!("# Not counted: the generic containers {},", CONTAINER_TYPES.join(", ")));
        line(&mut o, "#   which are parameterised framing handled once by the codec library.".into());
        line(&mut o, "# CONTAINING is followed (an OCTET STRING that holds a transfer pulls in that transfer).".into());
        for (t, desc) in TIERS {
            line(&mut o, format!("# tier {t}: {desc}"));
        }
        let counts: Vec<String> = TIER_ORDER.chars().enumerate().map(|(i, t)| format!("{}={}", TIER_ORDER[..=i].chars().map(String::from).collect::<Vec<_>>().join("+"), tiers[&t].len())).collect();
        line(&mut o, format!("# counts (cumulative): {}", counts.join("  ")));
        line(&mut o, format!("# M+R+O by kind: {}", kinds.iter().map(|(k, v)| format!("{k} {v}")).collect::<Vec<_>>().join(", ")));
        line(&mut o, "#".into());
        line(&mut o, "# tier  name  ::=  resolved definition".into());
        let mut names: Vec<&str> = tier_of.keys().copied().collect();
        names.sort_by_key(|n| (TIER_ORDER.find(tier_of[n]), n.to_lowercase(), n.to_string()));
        for name in names {
            line(&mut o, format!("{}  {name} ::= {}", tier_of[name], self.render(self.find(name)?)?));
        }
        line(&mut o, "#".into());
        line(&mut o, "# IE rows. 'adds' = named types the IE's value reaches beyond tier M+R".into());
        line(&mut o, "# (root only, CONTAINING followed), i.e. the cost of comprehending that optional IE.".into());
        let ids = self.constants("ProtocolIE-ID")?;
        let r: HashSet<&String> = tiers[&'R'].iter().collect();
        for msg in roots {
            let def = self.deref(self.find(msg)?)?;
            if !Model::components(&def).iter().any(|c| c.name == "protocolIEs") {
                continue;
            }
            let dir = if is_inbound(msg) { "gNB->AMF" } else { "AMF->gNB" };
            line(&mut o, format!("# {msg} ({dir}{})", if msg == "ErrorIndication" { ", both ways" } else { "" }));
            for row in self.message_ies(msg)? {
                let mut extra = Seen::default();
                self.walk(row.ty.clone(), 'O', is_inbound(msg), &mut extra)?;
                let adds = extra.order.iter().filter(|n| !r.contains(n)).count();
                let name = ids.get(&row.id).map_or("?", String::as_str);
                line(&mut o, format!("#   {:>3} {name:<48} {:<7} {:<10} {:<44} adds {adds}", row.id, row.criticality, row.presence, self.row_type_name(&row)?));
            }
        }
        Ok(o)
    }
}

fn line(o: &mut String, s: String) {
    o.push_str(&s);
    o.push('\n');
}

#[derive(Default)]
struct Seen {
    order: Vec<String>,
    set: HashSet<String>,
}

impl Seen {
    /// Whether `name` is new.
    fn insert(&mut self, name: &str) -> bool {
        let new = self.set.insert(name.to_string());
        if new {
            self.order.push(name.to_string());
        }
        new
    }
}

fn wanted(row: &Row, tier: char, inbound: bool) -> bool {
    if row.presence == "mandatory" || "OX".contains(tier) || EXTRA_IES.contains(&row.id) {
        return true;
    }
    tier == 'R' && inbound && row.criticality == "reject"
}

/// The type's name as TS 38.413 writes its kind.
pub fn type_name(ty: &Type) -> &'static str {
    match &ty.kind {
        Kind::Integer => "INTEGER",
        Kind::Enumerated { .. } => "ENUMERATED",
        Kind::Basic(b) => b,
        Kind::Sequence(_) => "SEQUENCE",
        Kind::Choice(_) => "CHOICE",
        Kind::SequenceOf(_) => "SEQUENCE OF",
        Kind::ClassField => "OPEN_TYPE",
        Kind::Ref { .. } => "REFERENCE",
    }
}

fn value<'o>(o: &'o Object, field: &str) -> Result<&'o Value> {
    match o.iter().find(|(f, _)| f == field) {
        Some((_, Setting::Value(v))) => Ok(v),
        _ => Err(format!("an object without {field}")),
    }
}

fn ident(v: &Value) -> Result<String> {
    match v {
        Value::Ref(r) => Ok(r.clone()),
        Value::Num(n) => Err(format!("{n} where a name was expected")),
    }
}

/// `ty` with the parameters in `env` replaced by their actual values and object sets.
fn subst(ty: &Type, env: &HashMap<&str, &Arg>) -> Type {
    let value = |v: &Value| match v {
        Value::Ref(r) => match env.get(r.as_str()) {
            Some(Arg::Value(a)) => a.clone(),
            _ => v.clone(),
        },
        Value::Num(_) => v.clone(),
    };
    let ranges = |rs: &Vec<Range>| rs.iter().map(|r| Range { lb: r.lb.as_ref().map(value), ub: r.ub.as_ref().map(value) }).collect();
    let bounds = |b: &Bounds| Bounds { root: ranges(&b.root), ext: b.ext.as_ref().map(ranges) };
    let set = |s: &ObjectSet| {
        let elems = |es: &Vec<SetElem>| {
            es.iter()
                .flat_map(|e| match e {
                    SetElem::Ref(r) => match env.get(r.as_str()) {
                        Some(Arg::Set(a)) => a.root.iter().chain(a.ext.iter().flatten()).cloned().collect(),
                        _ => vec![e.clone()],
                    },
                    SetElem::Object(_) => vec![e.clone()],
                })
                .collect()
        };
        ObjectSet { root: elems(&s.root), ext: s.ext.as_ref().map(elems) }
    };
    let comps = |c: &asn1::Components| {
        let one = |cs: &Vec<asn1::Component>| cs.iter().map(|c| asn1::Component { ty: subst(&c.ty, env), ..c.clone() }).collect();
        asn1::Components { root: one(&c.root), ext: c.ext.as_ref().map(one) }
    };
    let kind = match &ty.kind {
        Kind::Ref { name, args } => Kind::Ref {
            name: name.clone(),
            args: args
                .iter()
                .map(|a| match a {
                    Arg::Set(s) => Arg::Set(set(s)),
                    Arg::Value(v) => Arg::Value(value(v)),
                })
                .collect(),
        },
        Kind::Sequence(c) => Kind::Sequence(comps(c)),
        Kind::Choice(c) => Kind::Choice(comps(c)),
        Kind::SequenceOf(item) => Kind::SequenceOf(Box::new(subst(item, env))),
        k => k.clone(),
    };
    let constraints = ty
        .constraints
        .iter()
        .map(|c| match c {
            Constraint::Value(b) => Constraint::Value(bounds(b)),
            Constraint::Size(b) => Constraint::Size(bounds(b)),
            Constraint::Containing(t) => Constraint::Containing(subst(t, env)),
            Constraint::Table(s) => Constraint::Table(set(s)),
        })
        .collect();
    Type { kind, constraints }
}
