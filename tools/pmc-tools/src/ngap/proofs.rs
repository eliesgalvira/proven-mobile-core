//! Emit the laws and proof terms for every generated NGAP type.
//!
//! laws.bend states ngap.<T>.roundtrip, ngap.<T>.decode_valid and ngap.<T>.suffix for each
//! type; proofs.bend fills them by composing the APER primitive laws (kernel/LAWS.bend, proven
//! in kernel/proofs/aper.bend and canon.bend) along the shape of the generated codec: aliases
//! defer to one primitive law, records go field by field, choices by alternative, lists by
//! induction on the items. For each view, ngap.<Message>.mandatory states that it succeeds
//! only when every mandatory IE occurs exactly once; its proof follows the view's lookups.

use super::gen::{bitlen, conj_of, finish, join, Alias, Field, Gen, Prim, Size, ViewRow, K};

const HEADER: &str = "import Base
import ../../bytes.bend as B
import ../../aper.bend as Ap
import ../frame.bend as Fr
import ./types.bend as G
import ./views.bend as GV
";

const PROOF_IMPORTS: &str = "import ./laws.bend as GL
import ../../LAWS.bend as L
import ../../proofs/lib.bend as P
import ../../proofs/aper.bend as PA
import ../../proofs/canon.bend as PC
import ../../proofs/ngap_frame.bend as PF
";

const CUR_ARGS: &str = "rem, bits, v, rem2, bits2, e";

fn prim_prefix(p: &Prim) -> String {
    match *p {
        Prim::Int { n, diff, .. } => format!("{n}n, {diff}"),
        Prim::Big { n, diff } | Prim::XBig { n, diff } => format!("{n}n, {diff}n"),
        Prim::XInt { al, n, diff } => format!("{}, {n}n, {diff}", super::gen::flag(al)),
        Prim::Enum { n, diff, ext } => format!("{n}n, {diff}, {}", super::gen::flag(ext)),
        Prim::Fixed { n, .. } | Prim::XBits { n } => format!("{n}n"),
        Prim::WBitStr { lo, diff } => format!("{lo}n, {diff}n"),
        Prim::Sized { size, .. } => size.args(),
        Prim::Unsized { .. } => String::new(),
    }
}

/// The hypothesis of a suffix law: a reader answered v and a cursor.
fn cur_eq(d: &str, read: &str, v: &str) -> String {
    format!("{{{read} == Done{{({v}, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({d})}}")
}

fn absurd(d: &str, goal: &str, err: &str) -> String {
    format!("PA.Rd.absurd({d}, {goal}, {err}, v, c2, e)")
}

fn absurd_sx(d: &str, goal: &str, err: &str) -> String {
    format!("PA.Rd.absurd({d}, {goal}, {err}, v, Ap.Cur{{rem2, bits2}}, e)")
}

/// ev: the value a reader answered equals the one the hypothesis names.
fn value_eq(d: &str, found: &str) -> String {
    format!("Equal.cong(Ap.Rd({d}), {d}, y => PA.Rd.value({d}, y, v), Done{{({found}, c3)}}, Done{{(v, c2)}}, e)")
}

/// ev, ec, eb, er from e: Done{(found, Cur{r3, b3})} == Done{(v, Cur{rem2, bits2})}.
fn cursor_eqs(d: &str, found: &str) -> [String; 4] {
    let pair = format!("Done{{({found}, Ap.Cur{{r3, b3}})}}, Done{{(v, Ap.Cur{{rem2, bits2}})}}, e");
    [
        format!("ev = Equal.cong(Ap.Rd({d}), {d}, y => PA.Rd.value({d}, y, v), {pair})"),
        format!("+ec = Equal.cong(Ap.Rd({d}), Ap.Cur, y => PA.Rd.cur({d}, y, Ap.Cur{{rem2, bits2}}), {pair})"),
        "eb = Equal.cong(Ap.Cur, Ap.Bits(), x => PA.Cur.bits(x), Ap.Cur{r3, b3}, Ap.Cur{rem2, bits2}, ec)".into(),
        "er = Equal.cong(Ap.Cur, Nat, x => PA.Cur.rem(x), Ap.Cur{r3, b3}, Ap.Cur{rem2, bits2}, ec)".into(),
    ]
}

/// Each mandatory IE from row i on occurs once in ies, as nested conjunctions.
fn once(rows: &[ViewRow], i: usize, ies: &str) -> String {
    let facts: Vec<String> = rows[i..].iter().filter(|r| r.3).map(|r| format!("{{Fr.Ies.occurrences({}, {ies}) == 1n : Nat}}", r.0)).collect();
    let mut goal = facts.last().cloned().unwrap_or_default();
    for fact in facts[..facts.len().saturating_sub(1)].iter().rev() {
        goal = if goal.contains(" & ") { format!("{fact} & ({goal})") } else { format!("{fact} & {goal}") };
    }
    goal
}

/// The names and expressions the proofs use for generated types.
#[derive(Clone, Copy)]
struct X<'g> {
    g: &'g Gen,
}

impl X<'_> {
    fn data(&self, t: usize) -> String {
        self.g.qref(t, false)
    }

    fn read(&self, t: usize, c: &str) -> String {
        let ty = &self.g.types[t];
        format!("{}{}", ty.module(), ty.read(c))
    }

    fn write(&self, t: usize, v: &str, rem: &str, rest: &str) -> String {
        let ty = &self.g.types[t];
        format!("{}{}", ty.module(), ty.write(v, rem, rest))
    }

    fn after(&self, t: usize, v: &str, rem: &str) -> String {
        let ty = &self.g.types[t];
        format!("{}{}", ty.module(), ty.after(v, rem))
    }

    fn valid(&self, t: usize, v: &str) -> String {
        let ty = &self.g.types[t];
        format!("{}{}", ty.module(), ty.valid(v))
    }

    fn rt_law(&self, t: usize, v: &str, rem: &str, rest: &str, ok: &str) -> String {
        format!("{}.roundtrip({v}, {rem}, {rest}, {ok})", self.g.types[t].law())
    }

    fn dv_law(&self, t: usize, c: &str, v: &str, c2: &str, e: &str) -> String {
        format!("{}.decode_valid({c}, {v}, {c2}, {e})", self.g.types[t].law())
    }

    /// The suffix law of `t` applied to rem, bits, v, rem2, bits2 and e.
    fn sx_law(&self, t: usize, args: [&str; 6]) -> String {
        format!("{}({})", self.g.types[t].sx(), args.join(", "))
    }

    /// The type a suffix law gives: bits b are the value's wire form before b3, and r3 follows.
    fn canon(&self, t: usize, b: &str, v: &str, r: &str, b3: &str, r3: &str) -> String {
        format!("{{{b} == {} : Ap.Bits()}} & {{{r3} == {} : Nat}}", self.write(t, v, r, b3), self.after(t, v, r))
    }

    fn mandatory_views(&self) -> Vec<(String, Vec<ViewRow>)> {
        self.g.messages.keys().map(|m| (m.clone(), self.g.view_rows(m))).filter(|(_, rows)| rows.iter().any(|r| r.3)).collect()
    }
}

struct P<'g> {
    x: X<'g>,
    l: Vec<String>,
}

impl P<'_> {
    fn laws(&mut self) -> String {
        let x = self.x;
        self.l = vec![HEADER.to_string()];
        o!(self.l, "# GENERATED by tools/ngap-gen/gen.py from TS 38.413 V17.15.0; do not edit.");
        o!(self.l, "# The standard codec laws (docs/spec/milestone-1.md § Laws) for every");
        o!(self.l, "# generated type; kernel/ngap/gen/proofs.bend proves them. `suffix` is");
        o!(self.l, "# canonical decoding: the bits a value was read from are its encoding.");
        o!(self.l);
        for &t in &x.g.topo {
            let (b, d) = (&x.g.types[t].bend, x.data(t));
            o!(self.l, "law ngap.{b}.roundtrip:");
            o!(self.l, "  for +v: {d}");
            o!(self.l, "  for +rem: Nat");
            o!(self.l, "  for +rest: Ap.Bits()");
            o!(self.l, "  for +ok: {{G.{b}.valid(v) == True{{}} : Bool}}");
            o!(self.l, "  {{G.{b}.read(Ap.Cur{{rem, G.{b}.write(v, rem, rest)}}) == Done{{(v, Ap.Cur{{G.{b}.after(v, rem), rest}})}} : Ap.Rd({d})}}");
            o!(self.l);
            o!(self.l, "law ngap.{b}.decode_valid:");
            o!(self.l, "  for +c: Ap.Cur");
            o!(self.l, "  for +v: {d}");
            o!(self.l, "  for +c2: Ap.Cur");
            o!(self.l, "  for +e: {{G.{b}.read(c) == Done{{(v, c2)}} : Ap.Rd({d})}}");
            o!(self.l, "  {{G.{b}.valid(v) == True{{}} : Bool}}");
            o!(self.l);
            o!(self.l, "law ngap.{b}.suffix:");
            o!(self.l, "  for +rem: Nat");
            o!(self.l, "  for +bits: Ap.Bits()");
            o!(self.l, "  for +v: {d}");
            o!(self.l, "  for +rem2: Nat");
            o!(self.l, "  for +bits2: Ap.Bits()");
            o!(self.l, "  for +e: {}", cur_eq(&d, &format!("G.{b}.read(Ap.Cur{{rem, bits}})"), "v"));
            o!(self.l, "  {}", x.canon(t, "bits", "v", "rem", "bits2", "rem2"));
            o!(self.l);
        }
        for (msg, rows) in x.mandatory_views() {
            let mb = &x.g.ty(&msg).map_or(String::new(), |t| t.bend.clone());
            o!(self.l, "law ngap.{mb}.mandatory:");
            o!(self.l, "  for +ies: List<&2, Fr.Ie>");
            o!(self.l, "  for +v: GV.{mb}.View");
            o!(self.l, "  for +e: {{GV.{mb}.view(ies) == Done{{v}} : Result<&2, &2, B.Err, GV.{mb}.View>}}");
            o!(self.l, "  {}", once(&rows, 0, "ies"));
            o!(self.l);
        }
        finish(&self.l)
    }

    /// The view's chain: v_<f> looks IE f up, d_<f> decodes it. Each step's proof hands the
    /// next one its result, up to the last mandatory IE.
    fn emit_view(&mut self, msg: &str, rows: &[ViewRow]) {
        let x = self.x;
        let mb = x.g.ty(msg).map_or(String::new(), |t| t.bend.clone());
        let view = format!("GV.{mb}.View");
        let last = rows.iter().rposition(|r| r.3).unwrap_or(0);
        let nd = "+nd: {Fr.Ies.no_dups(ies) == True{} : Bool}";
        let prev = |i: usize| -> Vec<String> { rows[..i].iter().map(|(_, f, t, mand)| format!("+{f}: {}", x.g.qref(*t, !mand))).collect() };
        let lookup = |i: usize, args: &[String], ies: &str, nd: &str| {
            let mut a = vec![ies.to_string()];
            a.extend_from_slice(args);
            a.extend([format!("Fr.Ies.lookup({}, {ies})", rows[i].0), "{==}".into(), "v".into(), "e".into(), nd.into()]);
            format!("{mb}.mand.v_{}({})", rows[i].1, join(&a))
        };
        let view_absurd = |goal: &str, err: &str| format!("PF.View.absurd({view}, {goal}, {err}, v, e)");
        for i in (0..=last).rev() {
            let (iid, fn_, tn, mand) = &rows[i];
            let d = x.g.qref(*tn, false);
            let fields: Vec<String> = rows[..i].iter().map(|r| r.1.clone()).collect();
            let goal = once(rows, i, "ies");
            let with_ies = |extra: &[String]| {
                let mut a = vec!["ies".to_string()];
                a.extend_from_slice(&fields);
                a.extend_from_slice(extra);
                join(&a)
            };
            if i < last {
                let after = once(rows, i + 1, "ies");
                let mut params = vec!["+ies: List<&2, Fr.Ie>".to_string()];
                params.extend(prev(i));
                params.extend([
                    format!("r: Result<&2, &2, B.Err, {d}>"),
                    format!("+v: {view}"),
                    format!("+e: {{GV.{mb}.d_{fn_}({}) == Done{{v}} : Result<&2, &2, B.Err, {view}>}}", with_ies(&["r".into()])),
                    nd.into(),
                ]);
                o!(self.l, "def {mb}.mand.d_{fn_}({}) -> {after}:", join(&params));
                o!(self.l, "  match r:");
                o!(self.l, "    case Fail{{err}}:");
                o!(self.l, "      {}", view_absurd(&after, "err"));
                o!(self.l, "    case Done{{+{fn_}}}:");
                let mut next_args = fields.clone();
                next_args.push(if *mand { fn_.clone() } else { format!("Some{{{fn_}}}") });
                o!(self.l, "      {}", lookup(i + 1, &next_args, "ies", "nd"));
                o!(self.l);
            }
            let mut params = vec!["+ies: List<&2, Fr.Ie>".to_string()];
            params.extend(prev(i));
            params.extend([
                "m: Maybe<&2, B.Bytes()>".to_string(),
                format!("+em: {{Fr.Ies.lookup({iid}, ies) == m : Maybe<&2, B.Bytes()>}}"),
                format!("+v: {view}"),
                format!("+e: {{GV.{mb}.v_{fn_}({}) == Done{{v}} : Result<&2, &2, B.Err, {view}>}}", with_ies(&["m".into()])),
                nd.into(),
            ]);
            o!(self.l, "def {mb}.mand.v_{fn_}({}) -> {goal}:", join(&params));
            o!(self.l, "  match m:");
            o!(self.l, "    case None{{}}:");
            let none = if *mand {
                view_absurd(&goal, &format!("B.Invalid{{{iid}}}"))
            } else {
                let mut a = fields.clone();
                a.push("None{}".into());
                lookup(i + 1, &a, "ies", "nd")
            };
            o!(self.l, "      {none}");
            o!(self.l, "    case Some{{+bs}}:");
            let count = format!("PF.Ies.lookup_count({iid}, ies, bs, nd, em)");
            let exact = format!("Fr.View.exact({d}, {})", x.read(*tn, "Ap.Cur{0n, Ap.unpack(bs)}"));
            let decode = format!("{mb}.mand.d_{fn_}({})", with_ies(&[exact, "v".into(), "e".into(), "nd".into()]));
            o!(self.l, "      {}", if i == last { count } else if *mand { format!("({count}, {decode})") } else { decode });
            o!(self.l);
        }
        let known = format!("GV.{mb}.known()");
        let goal = once(rows, 0, "ies");
        o!(self.l, "def {mb}.mand(+ies: List<&2, Fr.Ie>, rp: Result<&2, &2, B.Err, List<&2, Fr.Ie>>, +erp: {{Fr.View.prelude({known}, ies) == rp : Result<&2, &2, B.Err, List<&2, Fr.Ie>>}}, +v: {view}, +e: {{GV.{mb}.v_prelude(rp) == Done{{v}} : Result<&2, &2, B.Err, {view}>}}) -> {goal}:");
        o!(self.l, "  match rp:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      {}", view_absurd(&goal, "err"));
        o!(self.l, "    case Done{{+ies2}}:");
        o!(self.l, "      seq = Equal.sym(List<&2, Fr.Ie>, ies, ies2, PF.Prelude.same({known}, ies, ies2, erp))");
        o!(self.l, "      %seq : {}", once(rows, 0, "_"));
        o!(self.l, "      {}", lookup(0, &[], "ies2", &format!("PF.Prelude.nd({known}, ies, ies2, erp)")));
        o!(self.l);
        o!(self.l, "def GL.ngap.{mb}.mandatory(ies, v, e):");
        o!(self.l, "  {mb}.mand(ies, Fr.View.prelude({known}, ies), {{==}}, v, e)");
        o!(self.l);
    }

    fn proofs(&mut self) -> String {
        let x = self.x;
        self.l = vec![format!("{HEADER}{PROOF_IMPORTS}")];
        o!(self.l, "# GENERATED by tools/ngap-gen/gen.py from TS 38.413 V17.15.0; do not edit.");
        o!(self.l, "# Proofs of kernel/ngap/gen/laws.bend, composed from the APER primitive laws.");
        o!(self.l);
        for &t in &x.g.topo {
            match &x.g.types[t].kind {
                K::Alias(a) => self.emit_alias(t, a),
                K::Record { fields, ext } => self.emit_record(t, fields, *ext),
                K::Choice { alts, ext } => self.emit_choice(t, alts, *ext),
                K::List { item, size } => self.emit_list(t, *item, *size),
                K::Message => self.emit_message(t),
                K::Pending | K::Pseudo { .. } => unreachable!("sort places described types only"),
            }
        }
        for (msg, rows) in x.mandatory_views() {
            self.emit_view(&msg, &rows);
        }
        finish(&self.l)
    }

    /// `T.Sx`: the suffix law's conclusion, named for the helpers that prove it.
    fn emit_sx_type(&mut self, t: usize) {
        let x = self.x;
        o!(self.l, "def {}.Sx(+bits: Ap.Bits(), +v: {}, +rem: Nat, rem2: Nat, bits2: Ap.Bits()) -> Type:", x.g.types[t].bend, x.data(t));
        o!(self.l, "  {}", x.canon(t, "bits", "v", "rem", "bits2", "rem2"));
        o!(self.l);
    }

    fn emit_alias(&mut self, t: usize, a: &Alias) {
        let x = self.x;
        let b = &x.g.types[t].bend;
        let pre = prim_prefix(&a.prim);
        let pre = if pre.is_empty() { pre } else { pre + ", " };
        let p = a.prim.name();
        let (rt, dv, sx) = if let Prim::Fixed { .. } = a.prim {
            (format!("PA.{p}.rt_n({pre}v, rem, rest, ok)"), format!("PA.{p}.dv_n({pre}c, v, c2, e)"), format!("PC.{p}.sx_n({pre}{CUR_ARGS})"))
        } else {
            let law = p.to_lowercase();
            let width = if matches!(a.prim, Prim::Big { .. } | Prim::XBig { .. } | Prim::Sized { .. }) { ", {==}" } else { "" };
            let word = if matches!(a.prim, Prim::Int { .. } | Prim::XInt { .. } | Prim::Enum { .. }) { ", {==}" } else { "" };
            (format!("L.aper.{law}.roundtrip({pre}v, rem, rest, ok{width})"), format!("L.aper.{law}.decode_valid({pre}c, v, c2, e)"), format!("PC.{p}.sx({pre}{CUR_ARGS}{word})"))
        };
        o!(self.l, "def GL.ngap.{b}.roundtrip(v, rem, rest, ok):");
        o!(self.l, "  {rt}");
        o!(self.l);
        o!(self.l, "def GL.ngap.{b}.decode_valid(c, v, c2, e):");
        o!(self.l, "  {dv}");
        o!(self.l);
        o!(self.l, "def GL.ngap.{b}.suffix({CUR_ARGS}):");
        o!(self.l, "  {sx}");
        o!(self.l);
    }

    fn emit_message(&mut self, t: usize) {
        let x = self.x;
        self.emit_sx_type(t);
        let b = &x.g.types[t].bend;
        let gb = format!("G.{b}");
        let d = format!("{gb}()");
        let goal = format!("{{{gb}.valid(v) == True{{}} : Bool}}");
        o!(self.l, "def GL.ngap.{b}.roundtrip(v, rem, rest, ok):");
        o!(self.l, "  L.ngap.ies.roundtrip(v, Ap.Bit.after(rem), rest, ok)");
        o!(self.l);
        o!(self.l, "def {b}.dv(rb: Ap.Rd(Bool), +v: {d}, +c2: Ap.Cur, +e: {{{gb}.r_ext(rb) == Done{{(v, c2)}} : Ap.Rd({d})}}) -> {goal}:");
        o!(self.l, "  match rb:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      {}", absurd(&d, &goal, "err"));
        o!(self.l, "    case Done{{(ext, c)}}:");
        o!(self.l, "      match ext:");
        o!(self.l, "        case True{{}}:");
        o!(self.l, "          {}", absurd(&d, &goal, "B.Unsupported{1}"));
        o!(self.l, "        case False{{}}:");
        o!(self.l, "          L.ngap.ies.decode_valid(c, v, c2, e)");
        o!(self.l);
        o!(self.l, "def GL.ngap.{b}.decode_valid(c, v, c2, e):");
        o!(self.l, "  {b}.dv(Ap.Bit.read(c), v, c2, e)");
        o!(self.l);
        let sx = format!("{b}.Sx");
        o!(self.l, "def {b}.sx.go(+rem: Nat, +rest: Ap.Bits(), +v: {d}, +rem2: Nat, +bits2: Ap.Bits(), s: PC.Canon(rest, Fr.Ies.write(v, Ap.Bit.after(rem), bits2), rem2, 0n)) -> {sx}(False{{}} <> rest, v, rem, rem2, bits2):");
        o!(self.l, "  (s1, s2) = s");
        o!(self.l, "  (Equal.cong(Ap.Bits(), Ap.Bits(), l => False{{}} <> l, rest, Fr.Ies.write(v, Ap.Bit.after(rem), bits2), s1), s2)");
        o!(self.l);
        o!(self.l, "def {b}.sx(+rem: Nat, bits: Ap.Bits(), +v: {d}, +rem2: Nat, +bits2: Ap.Bits(), +e: {}) -> {sx}(bits, v, rem, rem2, bits2):", cur_eq(&d, &format!("{gb}.read(Ap.Cur{{rem, bits}})"), "v"));
        o!(self.l, "  match bits:");
        o!(self.l, "    case Nil{{}}:");
        o!(self.l, "      {}", absurd_sx(&d, &format!("{sx}([], v, rem, rem2, bits2)"), "B.Short{}"));
        o!(self.l, "    case b <> +rest:");
        o!(self.l, "      match b:");
        o!(self.l, "        case True{{}}:");
        o!(self.l, "          {}", absurd_sx(&d, &format!("{sx}(True{{}} <> rest, v, rem, rem2, bits2)"), "B.Unsupported{1}"));
        o!(self.l, "        case False{{}}:");
        o!(self.l, "          {b}.sx.go(rem, rest, v, rem2, bits2, PF.Ies.sx(Ap.Bit.after(rem), rest, v, rem2, bits2, e))");
        o!(self.l);
        o!(self.l, "def GL.ngap.{b}.suffix({CUR_ARGS}):");
        o!(self.l, "  {b}.sx({CUR_ARGS})");
        o!(self.l);
    }

    /// The extension-bit step of a record or choice reader, for decode_valid.
    fn emit_ext(&mut self, b: &str, gb: &str, body: &str) {
        let goal = format!("{{{gb}.valid(v) == True{{}} : Bool}}");
        o!(self.l, "def {b}.dv_ext(rb: Ap.Rd(Bool), +v: {gb}, +c2: Ap.Cur, +e: {{{gb}.r_ext(rb) == Done{{(v, c2)}} : Ap.Rd({gb})}}) -> {goal}:");
        o!(self.l, "  match rb:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      {}", absurd(gb, &goal, "err"));
        o!(self.l, "    case Done{{(ext, +c)}}:");
        o!(self.l, "      match ext:");
        o!(self.l, "        case True{{}}:");
        o!(self.l, "          {}", absurd(gb, &goal, "B.Unsupported{1}"));
        o!(self.l, "        case False{{}}:");
        o!(self.l, "          {body}");
        o!(self.l);
    }

    /// `T.sx` and the suffix filler: past the extension bit (if any), `body(r0, b0, bits)`
    /// continues at cursor (r0, b0) with the original bits named by `bits`.
    fn emit_sx_entry(&mut self, t: usize, ext: bool, body: &dyn Fn(&str, &str, &str) -> String) {
        let x = self.x;
        let b = &x.g.types[t].bend;
        let gb = format!("G.{b}");
        let sx = format!("{b}.Sx");
        if ext {
            o!(self.l, "def {b}.sx(+rem: Nat, bits: Ap.Bits(), +v: {gb}, +rem2: Nat, +bits2: Ap.Bits(), +e: {}) -> {sx}(bits, v, rem, rem2, bits2):", cur_eq(&gb, &format!("{gb}.read(Ap.Cur{{rem, bits}})"), "v"));
            o!(self.l, "  match bits:");
            o!(self.l, "    case Nil{{}}:");
            o!(self.l, "      {}", absurd_sx(&gb, &format!("{sx}([], v, rem, rem2, bits2)"), "B.Short{}"));
            o!(self.l, "    case b <> +rest:");
            o!(self.l, "      match b:");
            o!(self.l, "        case True{{}}:");
            o!(self.l, "          {}", absurd_sx(&gb, &format!("{sx}(True{{}} <> rest, v, rem, rem2, bits2)"), "B.Unsupported{1}"));
            o!(self.l, "        case False{{}}:");
            o!(self.l, "          {}", body("Ap.Bit.after(rem)", "rest", "False{} <> rest"));
            o!(self.l);
            o!(self.l, "def GL.ngap.{b}.suffix({CUR_ARGS}):");
            o!(self.l, "  {b}.sx({CUR_ARGS})");
        } else {
            o!(self.l, "def GL.ngap.{b}.suffix({CUR_ARGS}):");
            o!(self.l, "  {}", body("rem", "bits", "bits"));
        }
        o!(self.l);
    }

    /// Each optional field gets its own three proofs. Roundtrip rewrites the reader chain one
    /// field at a time; decode_valid threads validity evidence through it, last field first;
    /// suffix shows the bits before field i are the writes of the fields before it, each
    /// presence flag being the bit read for fields before i and the field's value from i on.
    fn emit_record(&mut self, t: usize, fields: &[Field], ext: bool) {
        let x = self.x;
        self.emit_sx_type(t);
        let r = Rec::new(x, t, fields, ext);
        let (b, gb, m, k) = (r.b.clone(), r.gb.clone(), fields.len(), r.opts.len());
        let names = &r.names;
        let ctor = format!("{gb}{{{}}}", join(names));
        let goal = format!("{{{gb}.valid(v) == True{{}} : Bool}}");
        let pvar = |i: usize| format!("p_{}", names[i]);
        for &i in &r.opts {
            let (fn_, ft) = (&names[i], fields[i].ty);
            let d = x.data(ft);
            let md = format!("Maybe<&2, {d}>");
            let vgoal = format!("{{{gb}.v_{fn_}(m) == True{{}} : Bool}}");
            o!(self.l, "def {b}.o_rt_{fn_}(m: {md}, +r: Nat, +inner: Ap.Bits(), ok: {vgoal}) -> {{{gb}.o_{fn_}(Fr.Present({d}, m), Ap.Cur{{r, {gb}.w_{fn_}(m, r, inner)}}) == Done{{(m, Ap.Cur{{{gb}.a_{fn_}(m, r), inner}})}} : Ap.Rd({md})}}:");
            o!(self.l, "  match m:");
            o!(self.l, "    case None{{}}:");
            o!(self.l, "      {{==}}");
            o!(self.l, "    case Some{{+x}}:");
            o!(self.l, "      e1 = Equal.sym(Ap.Rd({d}), {}, Done{{(x, Ap.Cur{{{}, inner}})}}, {})", x.read(ft, &format!("Ap.Cur{{r, {}}}", x.write(ft, "x", "r", "inner"))), x.after(ft, "x", "r"), x.rt_law(ft, "x", "r", "inner", "ok"));
            o!(self.l, "      %e1 : {{{gb}.s_{fn_}(_) == Done{{(Some{{x}}, Ap.Cur{{{}, inner}})}} : Ap.Rd({md})}}", x.after(ft, "x", "r"));
            o!(self.l, "      {{==}}");
            o!(self.l);
            o!(self.l, "def {b}.o_dv_{fn_}.some(+c: Ap.Cur, r: Ap.Rd({d}), +er: {{{} == r : Ap.Rd({d})}}, +m: {md}, +c2: Ap.Cur, +e: {{{gb}.s_{fn_}(r) == Done{{(m, c2)}} : Ap.Rd({md})}}) -> {vgoal}:", x.read(ft, "c"));
            o!(self.l, "  match r:");
            o!(self.l, "    case Fail{{err}}:");
            o!(self.l, "      PA.Rd.absurd({md}, {vgoal}, err, m, c2, e)");
            o!(self.l, "    case Done{{(+x, +c3)}}:");
            o!(self.l, "      ev = Equal.cong(Ap.Rd({md}), {md}, y => PA.Rd.value({md}, y, m), Done{{(Some{{x}}, c3)}}, Done{{(m, c2)}}, e)");
            o!(self.l, "      %ev : {{{gb}.v_{fn_}(_) == True{{}} : Bool}}");
            o!(self.l, "      {}", x.dv_law(ft, "c", "x", "c3", "er"));
            o!(self.l);
            o!(self.l, "def {b}.o_dv_{fn_}(p: Bool, +c: Ap.Cur, +m: {md}, +c2: Ap.Cur, +e: {{{gb}.o_{fn_}(p, c) == Done{{(m, c2)}} : Ap.Rd({md})}}) -> {vgoal}:");
            o!(self.l, "  match p:");
            o!(self.l, "    case False{{}}:");
            o!(self.l, "      ev = Equal.cong(Ap.Rd({md}), {md}, y => PA.Rd.value({md}, y, m), Done{{(None{{}}, c)}}, Done{{(m, c2)}}, e)");
            o!(self.l, "      %ev : {{{gb}.v_{fn_}(_) == True{{}} : Bool}}");
            o!(self.l, "      {{==}}");
            o!(self.l, "    case True{{}}:");
            o!(self.l, "      {b}.o_dv_{fn_}.some(c, {}, {{==}}, m, c2, e)", x.read(ft, "c"));
            o!(self.l);
            let ocanon = |pres: &str| format!("({{b == {gb}.w_{fn_}(m, r, b3) : Ap.Bits()}} & {{r3 == {gb}.a_{fn_}(m, r) : Nat}}) & {{{pres} == Fr.Present({d}, m) : Bool}}");
            o!(self.l, "def {b}.o_sx_{fn_}.go(+r: Nat, +b: Ap.Bits(), +x: {d}, +r4: Nat, +b4: Ap.Bits(), +m: {md}, +r3: Nat, +b3: Ap.Bits(), +e: {{Done{{(Some{{x}}, Ap.Cur{{r4, b4}})}} == Done{{(m, Ap.Cur{{r3, b3}})}} : Ap.Rd({md})}}, s: {{b == {} : Ap.Bits()}} & {{r4 == {} : Nat}}) -> {}:", x.write(ft, "x", "r", "b4"), x.after(ft, "x", "r"), ocanon("True{}"));
            o!(self.l, "  (s1, s2) = s");
            o!(self.l, "  ev = Equal.cong(Ap.Rd({md}), {md}, y => PA.Rd.value({md}, y, m), Done{{(Some{{x}}, Ap.Cur{{r4, b4}})}}, Done{{(m, Ap.Cur{{r3, b3}})}}, e)");
            o!(self.l, "  +ec = Equal.cong(Ap.Rd({md}), Ap.Cur, y => PA.Rd.cur({md}, y, Ap.Cur{{r3, b3}}), Done{{(Some{{x}}, Ap.Cur{{r4, b4}})}}, Done{{(m, Ap.Cur{{r3, b3}})}}, e)");
            o!(self.l, "  eb = Equal.cong(Ap.Cur, Ap.Bits(), y => PA.Cur.bits(y), Ap.Cur{{r4, b4}}, Ap.Cur{{r3, b3}}, ec)");
            o!(self.l, "  er = Equal.cong(Ap.Cur, Nat, y => PA.Cur.rem(y), Ap.Cur{{r4, b4}}, Ap.Cur{{r3, b3}}, ec)");
            o!(self.l, "  %ev : ({{b == {gb}.w_{fn_}(_, r, b3) : Ap.Bits()}} & {{r3 == {gb}.a_{fn_}(_, r) : Nat}}) & {{True{{}} == Fr.Present({d}, _) : Bool}}");
            o!(self.l, "  (((%eb : {{b == {} : Ap.Bits()}}; s1), (%er : {{_ == {} : Nat}}; s2)), {{==}})", x.write(ft, "x", "r", "_"), x.after(ft, "x", "r"));
            o!(self.l);
            o!(self.l, "def {b}.o_sx_{fn_}.some(+r: Nat, +b: Ap.Bits(), rd: Ap.Rd({d}), +erd: {{{} == rd : Ap.Rd({d})}}, +m: {md}, +r3: Nat, +b3: Ap.Bits(), +e: {{{gb}.s_{fn_}(rd) == Done{{(m, Ap.Cur{{r3, b3}})}} : Ap.Rd({md})}}) -> {}:", x.read(ft, "Ap.Cur{r, b}"), ocanon("True{}"));
            o!(self.l, "  match rd:");
            o!(self.l, "    case Fail{{err}}:");
            o!(self.l, "      PA.Rd.absurd({md}, {}, err, m, Ap.Cur{{r3, b3}}, e)", ocanon("True{}"));
            o!(self.l, "    case Done{{(+x, c4)}}:");
            o!(self.l, "      match c4:");
            o!(self.l, "        case Ap.Cur{{+r4, +b4}}:");
            o!(self.l, "          {b}.o_sx_{fn_}.go(r, b, x, r4, b4, m, r3, b3, e, {})", x.sx_law(ft, ["r", "b", "x", "r4", "b4", "erd"]));
            o!(self.l);
            o!(self.l, "def {b}.o_sx_{fn_}(p: Bool, +r: Nat, +b: Ap.Bits(), +m: {md}, +r3: Nat, +b3: Ap.Bits(), +e: {{{gb}.o_{fn_}(p, Ap.Cur{{r, b}}) == Done{{(m, Ap.Cur{{r3, b3}})}} : Ap.Rd({md})}}) -> {}:", ocanon("p"));
            o!(self.l, "  match p:");
            o!(self.l, "    case False{{}}:");
            o!(self.l, "      ev = Equal.cong(Ap.Rd({md}), {md}, y => PA.Rd.value({md}, y, m), Done{{(None{{}}, Ap.Cur{{r, b}})}}, Done{{(m, Ap.Cur{{r3, b3}})}}, e)");
            o!(self.l, "      +ec = Equal.cong(Ap.Rd({md}), Ap.Cur, y => PA.Rd.cur({md}, y, Ap.Cur{{r3, b3}}), Done{{(None{{}}, Ap.Cur{{r, b}})}}, Done{{(m, Ap.Cur{{r3, b3}})}}, e)");
            o!(self.l, "      %ev : ({{b == {gb}.w_{fn_}(_, r, b3) : Ap.Bits()}} & {{r3 == {gb}.a_{fn_}(_, r) : Nat}}) & {{False{{}} == Fr.Present({d}, _) : Bool}}");
            o!(self.l, "      ((Equal.cong(Ap.Cur, Ap.Bits(), y => PA.Cur.bits(y), Ap.Cur{{r, b}}, Ap.Cur{{r3, b3}}, ec), Equal.sym(Nat, r, r3, Equal.cong(Ap.Cur, Nat, y => PA.Cur.rem(y), Ap.Cur{{r, b}}, Ap.Cur{{r3, b3}}, ec))), {{==}})");
            o!(self.l, "    case True{{}}:");
            o!(self.l, "      {b}.o_sx_{fn_}.some(r, b, {}, {{==}}, m, r3, b3, e)", x.read(ft, "Ap.Cur{r, b}"));
            o!(self.l);
        }

        let mut rems = vec![r.rem0()];
        for i in 0..m {
            rems.push(r.after(i, &rems[i]));
        }
        let mut inner = vec!["rest".to_string(); m + 1];
        for i in (0..m).rev() {
            inner[i] = r.write(i, &rems[i], &inner[i + 1]);
        }
        let rhs = format!("Done{{({ctor}, Ap.Cur{{{gb}.after({ctor}, rem), rest}})}}");
        let mut params: Vec<String> = (0..m).map(|i| format!("+{}: {}", names[i], r.d(i))).collect();
        params.extend(["+rem: Nat".to_string(), "+rest: Ap.Bits()".into(), format!("+ok: {{{gb}.valid({ctor}) == True{{}} : Bool}}")]);
        o!(self.l, "def {b}.rt({}) -> {{{gb}.read(Ap.Cur{{rem, {gb}.write({ctor}, rem, rest)}}) == {rhs} : Ap.Rd({gb})}}:", join(&params));
        let mut oks = Vec::new();
        let mut cur = "ok".to_string();
        for i in 0..m.saturating_sub(1) {
            o!(self.l, "  ok{i} = P.Bool.and_true_l({}, {}, {cur})", r.v(i), r.rest(i));
            o!(self.l, "  +okr{i} = P.Bool.and_true_r({}, {}, {cur})", r.v(i), r.rest(i));
            oks.push(format!("ok{i}"));
            cur = format!("okr{i}");
        }
        oks.push(cur);
        let pf = |j: usize| r.pf(j);
        for i in 0..m {
            let fn_ = &names[i];
            let mut flags: Vec<String> = ((i + 1)..m).filter(|&j| fields[j].optional).map(|j| r.pf(j)).collect();
            flags.extend(names[..i].iter().cloned());
            flags.push("_".into());
            o!(self.l, "  e{i} = Equal.sym(Ap.Rd({}), {}, Done{{({fn_}, Ap.Cur{{{}, {}}})}}, {})", r.d(i), r.read(i, &format!("Ap.Cur{{{}, {}}}", rems[i], inner[i]), &pf), rems[i + 1], inner[i + 1], r.rt(i, &rems[i], &inner[i + 1], &oks[i]));
            o!(self.l, "  %e{i} : {{{gb}.r_{fn_}({}) == {rhs} : Ap.Rd({gb})}}", join(&flags));
        }
        o!(self.l, "  {{==}}");
        o!(self.l);
        o!(self.l, "def GL.ngap.{b}.roundtrip(v, rem, rest, ok):");
        o!(self.l, "  match v:");
        o!(self.l, "    case {ctor}:");
        let mut args: Vec<String> = names.clone();
        args.extend(["rem".into(), "rest".into(), "ok".into()]);
        o!(self.l, "      {b}.rt({})", join(&args));
        o!(self.l);

        let pflags = |i: usize| -> Vec<String> { (i..m).filter(|&j| fields[j].optional).map(pvar).collect() };
        for i in (0..m).rev() {
            let fn_ = &names[i];
            let mut params: Vec<String> = pflags(i).iter().map(|p| format!("+{p}: Bool")).collect();
            params.extend((0..i).map(|j| format!("+{}: {}", names[j], r.d(j))));
            params.extend(["+c: Ap.Cur".to_string(), format!("r: Ap.Rd({})", r.d(i)), format!("+er: {{{} == r : Ap.Rd({})}}", r.read(i, "c", &pvar), r.d(i)), format!("+v: {gb}"), "+c2: Ap.Cur".into()]);
            let mut e_args = pflags(i + 1);
            e_args.extend(names[..i].iter().cloned());
            e_args.push("r".into());
            params.push(format!("+e: {{{gb}.r_{fn_}({}) == Done{{(v, c2)}} : Ap.Rd({gb})}}", join(&e_args)));
            params.extend((0..i).map(|j| format!("ok{j}: {{{} == True{{}} : Bool}}", r.v(j))));
            o!(self.l, "def {b}.dv_{fn_}({}) -> {goal}:", join(&params));
            o!(self.l, "  match r:");
            o!(self.l, "    case Fail{{err}}:");
            o!(self.l, "      {}", absurd(&gb, &goal, "err"));
            o!(self.l, "    case Done{{(+{fn_}, +c3)}}:");
            if i < m - 1 {
                let mut args = pflags(i + 1);
                args.extend(names[..=i].iter().cloned());
                args.extend(["c3".to_string(), r.read(i + 1, "c3", &pvar), "{==}".into(), "v".into(), "c2".into(), "e".into()]);
                args.extend((0..i).map(|j| format!("ok{j}")));
                args.push(r.dv(i, "c", "c3", "er"));
                o!(self.l, "      {b}.dv_{}({})", names[i + 1], join(&args));
            } else {
                o!(self.l, "      ev = {}", value_eq(&gb, &ctor));
                o!(self.l, "      %ev : {{{gb}.valid(_) == True{{}} : Bool}}");
                let mut terms: Vec<String> = (0..i).map(|j| format!("ok{j}")).collect();
                terms.push(r.dv(i, "c", "c3", "er"));
                let mut conj = terms.last().cloned().unwrap_or_default();
                for j in (0..m - 1).rev() {
                    conj = format!("P.Bool.and_intro({}, {}, {}, {conj})", r.v(j), r.rest(j), terms[j]);
                }
                o!(self.l, "      {conj}");
            }
            o!(self.l);
        }

        let first = |c: &str| {
            let mut a = pflags(0);
            a.extend([c.to_string(), r.read(0, c, &pvar), "{==}".into(), "v".into(), "c2".into(), "e".into()]);
            format!("{b}.dv_{}({})", names[0], join(&a))
        };
        let shorts = |p: &mut P, goal_absurd: &dyn Fn() -> String| {
            for n in 0..k {
                p.l.push(format!("        case {}Nil{{}}:", (0..n).map(|j| format!("q{j} <> ")).collect::<String>()));
                p.l.push(format!("          {}", goal_absurd()));
            }
            p.l.push(format!("        case {}more:", (0..=k).map(|j| format!("q{j} <> ")).collect::<String>()));
            p.l.push(format!("          {}", goal_absurd()));
        };
        let bm_pat = r.opts.iter().map(|&i| format!("{}{}", if i == 0 { "+" } else { "" }, pvar(i))).collect::<Vec<_>>().join(" <> ") + " <> Nil{}";
        let mut body;
        if k > 0 {
            o!(self.l, "def {b}.dv_bm(r: Ap.Rd(Ap.Bits()), +v: {gb}, +c2: Ap.Cur, +e: {{{gb}.r_bm(r) == Done{{(v, c2)}} : Ap.Rd({gb})}}) -> {goal}:");
            o!(self.l, "  match r:");
            o!(self.l, "    case Fail{{err}}:");
            o!(self.l, "      {}", absurd(&gb, &goal, "err"));
            o!(self.l, "    case Done{{(bm, +c3)}}:");
            o!(self.l, "      match bm:");
            o!(self.l, "        case {bm_pat}:");
            o!(self.l, "          {}", first("c3"));
            shorts(self, &|| absurd(&gb, &goal, "B.Short{}"));
            o!(self.l);
            body = format!("{b}.dv_bm(Ap.Bits.read({k}n, c), v, c2, e)");
        } else {
            body = first("c");
        }
        if ext {
            self.emit_ext(&b, &gb, &body);
            body = format!("{b}.dv_ext(Ap.Bit.read(c), v, c2, e)");
        }
        o!(self.l, "def GL.ngap.{b}.decode_valid(c, v, c2, e):");
        o!(self.l, "  {body}");
        o!(self.l);

        let sx = format!("{b}.Sx");
        let sxgoal = format!("{sx}(bits, v, rem, rem2, bits2)");
        let r0p = r.r0();
        let big_r = &rems;
        let sxparams = |i: usize| -> Vec<String> {
            let mut p: Vec<String> = pflags(i).iter().map(|f| format!("+{f}: Bool")).collect();
            p.extend((0..i).map(|j| format!("+{}: {}", names[j], r.d(j))));
            p.extend(["+rem: Nat".into(), "+bits: Ap.Bits()".into()]);
            p
        };
        let tail = format!("+v: {gb}, +rem2: Nat, +bits2: Ap.Bits()");
        for i in (0..m).rev() {
            let (fn_, ft, opt) = (&names[i], fields[i].ty, fields[i].optional);
            let flag = |j: usize| if j < i { r.pf(j) } else { pvar(j) };
            let pre_t = format!("{{bits == {} : Ap.Bits()}}", r.prefix(i, "bi", &flag, big_r));
            let pr_t = format!("{{ri == {} : Nat}}", big_r[i]);
            let e_go = if i < m - 1 {
                let mut a = pflags(i + 2);
                a.extend(names[..=i].iter().cloned());
                a.push(r.read(i + 1, "Ap.Cur{r3, b3}", &pvar));
                format!("{{{gb}.r_{}({}) == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}", names[i + 1], join(&a))
            } else {
                format!("{{Done{{({ctor}, Ap.Cur{{r3, b3}})}} == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}")
            };
            let mut s_t = format!("{{bi == {} : Ap.Bits()}} & {{r3 == {} : Nat}}", r.write(i, "ri", "b3"), r.after(i, "ri"));
            if opt {
                s_t = format!("({s_t}) & {{p_{fn_} == Fr.Present({}, {fn_}) : Bool}}", x.data(ft));
            }
            let mut params = sxparams(i);
            params.extend(["+ri: Nat".to_string(), "+bi: Ap.Bits()".into(), format!("+{fn_}: {}", r.d(i)), "+r3: Nat".into(), "+b3: Ap.Bits()".into(), tail.clone(), format!("+e: {e_go}"), format!("pre: {pre_t}"), format!("+pr: {pr_t}"), format!("s: {s_t}")]);
            o!(self.l, "def {b}.sx_{fn_}.go({}) -> {sxgoal}:", join(&params));
            if opt {
                o!(self.l, "  (s12, s3) = s");
                o!(self.l, "  (s1, s2) = s12");
            } else {
                o!(self.l, "  (s1, s2) = s");
            }
            let mut pre2 = format!("(%pr : {{bits == {} : Ap.Bits()}}; (%s1 : {{bits == {} : Ap.Bits()}}; pre))", r.prefix(i, &r.write(i, "_", "b3"), &flag, big_r), r.prefix(i, "_", &flag, big_r));
            if opt {
                let hole_flag = |j: usize| if j < i { r.pf(j) } else if j == i { "_".to_string() } else { pvar(j) };
                pre2 = format!("(%s3 : {{bits == {} : Ap.Bits()}}; {pre2})", r.prefix(i + 1, "b3", &hole_flag, big_r));
            }
            let pr2 = format!("(%pr : {{r3 == {} : Nat}}; s2)", r.after(i, "_"));
            if i < m - 1 {
                let mut args = pflags(i + 1);
                args.extend(names[..=i].iter().cloned());
                args.extend(["rem".to_string(), "bits".into(), "r3".into(), "b3".into(), r.read(i + 1, "Ap.Cur{r3, b3}", &pvar), "{==}".into(), "v".into(), "rem2".into(), "bits2".into(), "e".into(), pre2, pr2]);
                o!(self.l, "  {b}.sx_{}({})", names[i + 1], join(&args));
            } else {
                for line in cursor_eqs(&gb, &ctor) {
                    o!(self.l, "  {line}");
                }
                o!(self.l, "  %ev : {sx}(bits, _, rem, rem2, bits2)");
                let flag_m = |j: usize| if j < m { r.pf(j) } else { pvar(j) };
                o!(self.l, "  ((%eb : {{bits == {} : Ap.Bits()}}; {pre2}), (%er : {{_ == {} : Nat}}; {pr2}))", r.prefix(m, "_", &flag_m, big_r), big_r[m]);
            }
            o!(self.l);
            let mut params = sxparams(i);
            params.extend(["+ri: Nat".to_string(), "+bi: Ap.Bits()".into(), format!("r: Ap.Rd({})", r.d(i)), format!("+er: {{{} == r : Ap.Rd({})}}", r.read(i, "Ap.Cur{ri, bi}", &pvar), r.d(i)), tail.clone()]);
            let mut e_args = pflags(i + 1);
            e_args.extend(names[..i].iter().cloned());
            e_args.push("r".into());
            params.push(format!("+e: {{{gb}.r_{fn_}({}) == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}", join(&e_args)));
            params.extend([format!("pre: {pre_t}"), format!("pr: {pr_t}")]);
            o!(self.l, "def {b}.sx_{fn_}({}) -> {sxgoal}:", join(&params));
            o!(self.l, "  match r:");
            o!(self.l, "    case Fail{{err}}:");
            o!(self.l, "      {}", absurd_sx(&gb, &sxgoal, "err"));
            o!(self.l, "    case Done{{(+{fn_}, c3)}}:");
            o!(self.l, "      match c3:");
            o!(self.l, "        case Ap.Cur{{+r3, +b3}}:");
            let mut args = pflags(i);
            args.extend(names[..i].iter().cloned());
            args.extend(["rem", "bits", "ri", "bi", fn_.as_str(), "r3", "b3", "v", "rem2", "bits2", "e", "pre", "pr"].map(String::from));
            args.push(r.sx(i, "ri", "bi", "r3", "b3", "er"));
            o!(self.l, "          {b}.sx_{fn_}.go({})", join(&args));
            o!(self.l);
        }

        let start = |r1: &str, b1: &str, pre: &str, pr: &str| {
            let mut a = pflags(0);
            a.extend(["rem".to_string(), "bits".into(), r1.into(), b1.into(), r.read(0, &format!("Ap.Cur{{{r1}, {b1}}}"), &pvar), "{==}".into(), "v".into(), "rem2".into(), "bits2".into(), "e".into(), pre.into(), pr.into()]);
            format!("{b}.sx_{}({})", names[0], join(&a))
        };
        let entry = |r0: &str, b0: &str, bits: &str| {
            if k > 0 {
                format!("{b}.sx_bm(rem, {bits}, {r0}, {b0}, Ap.Bits.read({k}n, Ap.Cur{{{r0}, {b0}}}), {{==}}, v, rem2, bits2, e, {{==}}, {{==}})")
            } else {
                format!("{b}.sx_{}(rem, {bits}, {r0}, {b0}, {}, {{==}}, v, rem2, bits2, e, {{==}}, {{==}})", names[0], r.read(0, &format!("Ap.Cur{{{r0}, {b0}}}"), &pvar))
            }
        };
        if k > 0 {
            let flags: Vec<String> = r.opts.iter().map(|&i| pvar(i)).collect();
            let bm = format!("[{}]", join(&flags));
            let s_t = format!("PC.Canon(b0, Ap.Bits.write({bm}, r0, b1), r1, Ap.Bits.after({k}n, r0)) & {{List.length(&2, Bool, {bm}) == {k}n : Nat}}");
            let mut a = pflags(1);
            a.push(r.read(0, "Ap.Cur{r1, b1}", &pvar));
            let e_go = format!("{{{gb}.r_{}({}) == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}", names[0], join(&a));
            let mut params: Vec<String> = ["+rem: Nat", "+bits: Ap.Bits()", "+r0: Nat", "+b0: Ap.Bits()"].map(String::from).to_vec();
            params.extend(flags.iter().map(|p| format!("+{p}: Bool")));
            params.extend(["+r1: Nat".to_string(), "+b1: Ap.Bits()".into(), tail.clone(), format!("+e: {e_go}"), format!("pre: {{bits == {} : Ap.Bits()}}", r.prefix0("b0")), format!("+pr: {{r0 == {r0p} : Nat}}"), format!("s: {s_t}")]);
            o!(self.l, "def {b}.sx_bm.go({}) -> {sxgoal}:", join(&params));
            o!(self.l, "  (cn, len) = s");
            o!(self.l, "  (s1, s2) = cn");
            let pre2 = format!("(%pr : {{bits == {} : Ap.Bits()}}; (%s1 : {{bits == {} : Ap.Bits()}}; pre))", r.prefix0(&format!("Ap.Bits.write({bm}, _, b1)")), r.prefix0("_"));
            let pr2 = format!("(%pr : {{r1 == Ap.Bits.after({k}n, _) : Nat}}; s2)");
            o!(self.l, "  {}", start("r1", "b1", &pre2, &pr2));
            o!(self.l);
            let params = [
                "+rem: Nat".to_string(),
                "+bits: Ap.Bits()".into(),
                "+r0: Nat".into(),
                "+b0: Ap.Bits()".into(),
                "r: Ap.Rd(Ap.Bits())".into(),
                format!("+er: {{Ap.Bits.read({k}n, Ap.Cur{{r0, b0}}) == r : Ap.Rd(Ap.Bits())}}"),
                tail.clone(),
                format!("+e: {{{gb}.r_bm(r) == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}"),
                format!("pre: {{bits == {} : Ap.Bits()}}", r.prefix0("b0")),
                format!("pr: {{r0 == {r0p} : Nat}}"),
            ];
            o!(self.l, "def {b}.sx_bm({}) -> {sxgoal}:", join(&params));
            o!(self.l, "  match r:");
            o!(self.l, "    case Fail{{err}}:");
            o!(self.l, "      {}", absurd_sx(&gb, &sxgoal, "err"));
            o!(self.l, "    case Done{{(bm, c1)}}:");
            o!(self.l, "      match bm:");
            o!(self.l, "        case {} <> Nil{{}}:", r.opts.iter().map(|&i| format!("+{}", pvar(i))).collect::<Vec<_>>().join(" <> "));
            o!(self.l, "          match c1:");
            o!(self.l, "            case Ap.Cur{{+r1, +b1}}:");
            let mut a: Vec<String> = ["rem", "bits", "r0", "b0"].map(String::from).to_vec();
            a.extend(flags.iter().cloned());
            a.extend(["r1", "b1", "v", "rem2", "bits2", "e", "pre", "pr"].map(String::from));
            a.push(format!("PC.Bits.sx({k}n, r0, b0, {bm}, r1, b1, er)"));
            o!(self.l, "              {b}.sx_bm.go({})", join(&a));
            shorts(self, &|| absurd_sx(&gb, &sxgoal, "B.Short{}"));
            o!(self.l);
        }
        self.emit_sx_entry(t, ext, &entry);
    }

    fn emit_choice(&mut self, t: usize, alts: &[Field], ext: bool) {
        let alts: Vec<(&String, usize)> = alts.iter().map(|a| (&a.name, a.ty)).collect();
        let alts = alts.as_slice();
        let x = self.x;
        self.emit_sx_type(t);
        let b = x.g.types[t].bend.clone();
        let gb = format!("G.{b}");
        let count = alts.len() as i128;
        let (n, diff) = (bitlen(count - 1), count - 1);
        let goal = format!("{{{gb}.valid(v) == True{{}} : Bool}}");
        let r0 = if ext { "Ap.Bit.after(rem)" } else { "rem" };
        let r1 = format!("Ap.Size.after(False{{}}, {n}n, {r0})");
        let size = format!("False{{}}, {n}n, 0n, {diff}n");
        for (j, (an, at)) in alts.iter().enumerate() {
            let at = *at;
            let d = x.data(at);
            let val = format!("{gb}_{an}{{x}}");
            let rhs = format!("Done{{({val}, Ap.Cur{{{gb}.after({val}, rem), rest}})}}");
            let inner = x.write(at, "x", &r1, "rest");
            o!(self.l, "def {b}.rt_{an}(+x: {d}, +rem: Nat, +rest: Ap.Bits(), +ok: {{{} == True{{}} : Bool}}) -> {{{gb}.read(Ap.Cur{{rem, {gb}.write({val}, rem, rest)}}) == {rhs} : Ap.Rd({gb})}}:", x.valid(at, "x"));
            o!(self.l, "  e1 = Equal.sym(Ap.Rd(Nat), Ap.Size.read({size}, Ap.Cur{{{r0}, Ap.Size.write(False{{}}, {n}n, 0n, {j}n, {r0}, {inner})}}), Done{{({j}n, Ap.Cur{{{r1}, {inner}}})}}, L.aper.size.roundtrip({size}, {j}n, {r0}, {inner}, {{==}}, {{==}}))");
            o!(self.l, "  %e1 : {{{gb}.r_idx(_) == {rhs} : Ap.Rd({gb})}}");
            o!(self.l, "  e2 = Equal.sym(Ap.Rd({d}), {}, Done{{(x, Ap.Cur{{{}, rest}})}}, {})", x.read(at, &format!("Ap.Cur{{{r1}, {inner}}}")), x.after(at, "x", &r1), x.rt_law(at, "x", &r1, "rest", "ok"));
            o!(self.l, "  %e2 : {{{gb}.c_{an}(_) == {rhs} : Ap.Rd({gb})}}");
            o!(self.l, "  {{==}}");
            o!(self.l);
        }
        o!(self.l, "def GL.ngap.{b}.roundtrip(v, rem, rest, ok):");
        o!(self.l, "  match v:");
        for (an, _) in alts {
            o!(self.l, "    case {gb}_{an}{{x}}:");
            o!(self.l, "      {b}.rt_{an}(x, rem, rest, ok)");
        }
        o!(self.l);
        for (an, at) in alts {
            let d = x.data(*at);
            o!(self.l, "def {b}.dv_{an}(+c: Ap.Cur, r: Ap.Rd({d}), +er: {{{} == r : Ap.Rd({d})}}, +v: {gb}, +c2: Ap.Cur, +e: {{{gb}.c_{an}(r) == Done{{(v, c2)}} : Ap.Rd({gb})}}) -> {goal}:", x.read(*at, "c"));
            o!(self.l, "  match r:");
            o!(self.l, "    case Fail{{err}}:");
            o!(self.l, "      {}", absurd(&gb, &goal, "err"));
            o!(self.l, "    case Done{{(+x, +c3)}}:");
            o!(self.l, "      ev = {}", value_eq(&gb, &format!("{gb}_{an}{{x}}")));
            o!(self.l, "      %ev : {{{gb}.valid(_) == True{{}} : Bool}}");
            o!(self.l, "      {}", x.dv_law(*at, "c", "x", "c3", "er"));
            o!(self.l);
        }
        o!(self.l, "def {b}.dv_alt(i: Nat, +c: Ap.Cur, +v: {gb}, +c2: Ap.Cur, +e: {{{gb}.alt(i, c) == Done{{(v, c2)}} : Ap.Rd({gb})}}) -> {goal}:");
        o!(self.l, "  match i:");
        for (j, (an, at)) in alts.iter().enumerate() {
            o!(self.l, "    case {j}n:");
            o!(self.l, "      {b}.dv_{an}(c, {}, {{==}}, v, c2, e)", x.read(*at, "c"));
        }
        o!(self.l, "    case {count}n+p:");
        o!(self.l, "      {}", absurd(&gb, &goal, "B.Invalid{0}"));
        o!(self.l);
        o!(self.l, "def {b}.dv_idx(r: Ap.Rd(Nat), +v: {gb}, +c2: Ap.Cur, +e: {{{gb}.r_idx(r) == Done{{(v, c2)}} : Ap.Rd({gb})}}) -> {goal}:");
        o!(self.l, "  match r:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      {}", absurd(&gb, &goal, "err"));
        o!(self.l, "    case Done{{(i, c)}}:");
        o!(self.l, "      {b}.dv_alt(i, c, v, c2, e)");
        o!(self.l);
        let mut body = format!("{b}.dv_idx(Ap.Size.read({size}, c), v, c2, e)");
        if ext {
            self.emit_ext(&b, &gb, &body);
            body = format!("{b}.dv_ext(Ap.Bit.read(c), v, c2, e)");
        }
        o!(self.l, "def GL.ngap.{b}.decode_valid(c, v, c2, e):");
        o!(self.l, "  {body}");
        o!(self.l);

        let sx = format!("{b}.Sx");
        let sxgoal = format!("{sx}(bits, v, rem, rem2, bits2)");
        let prefix0 = |h: &str| if ext { format!("Ap.Bit.write(False{{}}, rem, {h})") } else { h.to_string() };
        let tail = format!("+v: {gb}, +rem2: Nat, +bits2: Ap.Bits()");
        let pre_t = format!("pre: {{bits == {} : Ap.Bits()}}", prefix0("b0"));
        let pr_t = format!("pr: {{r0 == {r0} : Nat}}");
        for (j, (an, at)) in alts.iter().enumerate() {
            let at = *at;
            let d = x.data(at);
            let val = format!("{gb}_{an}{{x}}");
            let ss_t = format!("ss: PC.Canon(b0, Ap.Size.write(False{{}}, {n}n, 0n, {j}n, r0, b1), r1, Ap.Size.after(False{{}}, {n}n, r0))");
            let w = |r: &str, rest: &str| x.write(at, "x", r, rest);
            let sw = |r: &str, inner: &str| format!("Ap.Size.write(False{{}}, {n}n, 0n, {j}n, {r}, {inner})");
            let sa = |r: &str| format!("Ap.Size.after(False{{}}, {n}n, {r})");
            o!(self.l, "def {b}.sx_{an}.go(+rem: Nat, +bits: Ap.Bits(), +r0: Nat, +b0: Ap.Bits(), +r1: Nat, +b1: Ap.Bits(), +x: {d}, +r3: Nat, +b3: Ap.Bits(), {tail}, +e: {{Done{{({val}, Ap.Cur{{r3, b3}})}} == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}, {pre_t}, +{pr_t}, {ss_t}, s: {{b1 == {} : Ap.Bits()}} & {{r3 == {} : Nat}}) -> {sxgoal}:", w("r1", "b3"), x.after(at, "x", "r1"));
            o!(self.l, "  (ss1, +ss2) = ss");
            o!(self.l, "  (s1, s2) = s");
            for line in cursor_eqs(&gb, &val) {
                o!(self.l, "  {line}");
            }
            o!(self.l, "  %ev : {sx}(bits, _, rem, rem2, bits2)");
            let mut steps = "(%ss1 : {bits == ".to_string() + &prefix0("_") + " : Ap.Bits()}; pre)";
            steps = format!("(%s1 : {{bits == {} : Ap.Bits()}}; {steps})", prefix0(&sw("r0", "_")));
            steps = format!("(%eb : {{bits == {} : Ap.Bits()}}; {steps})", prefix0(&sw("r0", &w("r1", "_"))));
            steps = format!("(%ss2 : {{bits == {} : Ap.Bits()}}; {steps})", prefix0(&sw("r0", &w("_", "bits2"))));
            steps = format!("(%pr : {{bits == {} : Ap.Bits()}}; {steps})", prefix0(&sw("_", &w(&sa("_"), "bits2"))));
            let mut rsteps = format!("(%ss2 : {{r3 == {} : Nat}}; s2)", x.after(at, "x", "_"));
            rsteps = format!("(%pr : {{r3 == {} : Nat}}; {rsteps})", x.after(at, "x", &sa("_")));
            rsteps = format!("(%er : {{_ == {} : Nat}}; {rsteps})", x.after(at, "x", &sa(r0)));
            o!(self.l, "  ({steps}, {rsteps})");
            o!(self.l);
            o!(self.l, "def {b}.sx_{an}(+rem: Nat, +bits: Ap.Bits(), +r0: Nat, +b0: Ap.Bits(), +r1: Nat, +b1: Ap.Bits(), rd: Ap.Rd({d}), +erd: {{{} == rd : Ap.Rd({d})}}, {tail}, +e: {{{gb}.c_{an}(rd) == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}, {pre_t}, {pr_t}, {ss_t}) -> {sxgoal}:", x.read(at, "Ap.Cur{r1, b1}"));
            o!(self.l, "  match rd:");
            o!(self.l, "    case Fail{{err}}:");
            o!(self.l, "      {}", absurd_sx(&gb, &sxgoal, "err"));
            o!(self.l, "    case Done{{(+x, c3)}}:");
            o!(self.l, "      match c3:");
            o!(self.l, "        case Ap.Cur{{+r3, +b3}}:");
            o!(self.l, "          {b}.sx_{an}.go(rem, bits, r0, b0, r1, b1, x, r3, b3, v, rem2, bits2, e, pre, pr, ss, {})", x.sx_law(at, ["r1", "b1", "x", "r3", "b3", "erd"]));
            o!(self.l);
        }
        o!(self.l, "def {b}.sx_alt(i: Nat, +rem: Nat, +bits: Ap.Bits(), +r0: Nat, +b0: Ap.Bits(), +r1: Nat, +b1: Ap.Bits(), {tail}, +e: {{{gb}.alt(i, Ap.Cur{{r1, b1}}) == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}, {pre_t}, {pr_t}, ss: PC.Canon(b0, Ap.Size.write(False{{}}, {n}n, 0n, i, r0, b1), r1, Ap.Size.after(False{{}}, {n}n, r0))) -> {sxgoal}:");
        o!(self.l, "  match i:");
        for (j, (an, at)) in alts.iter().enumerate() {
            o!(self.l, "    case {j}n:");
            o!(self.l, "      {b}.sx_{an}(rem, bits, r0, b0, r1, b1, {}, {{==}}, v, rem2, bits2, e, pre, pr, ss)", x.read(*at, "Ap.Cur{r1, b1}"));
        }
        o!(self.l, "    case {count}n+p:");
        o!(self.l, "      {}", absurd_sx(&gb, &sxgoal, "B.Invalid{0}"));
        o!(self.l);
        o!(self.l, "def {b}.sx_idx(+rem: Nat, +bits: Ap.Bits(), +r0: Nat, +b0: Ap.Bits(), r: Ap.Rd(Nat), +er: {{Ap.Size.read({size}, Ap.Cur{{r0, b0}}) == r : Ap.Rd(Nat)}}, {tail}, +e: {{{gb}.r_idx(r) == Done{{(v, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({gb})}}, {pre_t}, {pr_t}) -> {sxgoal}:");
        o!(self.l, "  match r:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      {}", absurd_sx(&gb, &sxgoal, "err"));
        o!(self.l, "    case Done{{(+i, c1)}}:");
        o!(self.l, "      match c1:");
        o!(self.l, "        case Ap.Cur{{+r1, +b1}}:");
        o!(self.l, "          {b}.sx_alt(i, rem, bits, r0, b0, r1, b1, v, rem2, bits2, e, pre, pr, PC.Size.sx({size}, r0, b0, i, r1, b1, er))");
        o!(self.l);
        self.emit_sx_entry(t, ext, &|r0e, b0e, bits| format!("{b}.sx_idx(rem, {bits}, {r0e}, {b0e}, Ap.Size.read({size}, Ap.Cur{{{r0e}, {b0e}}}), {{==}}, v, rem2, bits2, e, {{==}}, {{==}})"));
    }

    fn emit_list(&mut self, t: usize, item: usize, s: Size) {
        let x = self.x;
        self.emit_sx_type(t);
        let b = x.g.types[t].bend.clone();
        let gb = format!("G.{b}");
        let (al, n, lo, diff) = (super::gen::flag(s.al), s.n, s.lo, s.diff);
        let d = x.data(item);
        let ls = format!("List<&2, {d}>");
        let size = s.args();
        let ln = format!("List.length(&2, {d}, xs)");
        let sa = format!("Ap.Size.after({al}, {n}n, rem)");
        let vx = x.valid(item, "x");
        o!(self.l, "def {b}.items_rt(xs: {ls}, +rem: Nat, +rest: Ap.Bits(), +av: {{{gb}.all_valid(xs) == True{{}} : Bool}}) -> {{Done{{(xs, Ap.Cur{{{gb}.items_after(xs, rem), rest}})}} == {gb}.items({ln}, Ap.Cur{{rem, {gb}.items_write(xs, rem, rest)}}) : Ap.Rd({ls})}}:");
        o!(self.l, "  match xs:");
        o!(self.l, "    case Nil{{}}:");
        o!(self.l, "      {{==}}");
        o!(self.l, "    case +x <> +more:");
        let ax = x.after(item, "x", "rem");
        let iw = format!("{gb}.items_write(more, {ax}, rest)");
        o!(self.l, "      ir = Equal.sym(Ap.Rd({d}), {}, Done{{(x, Ap.Cur{{{ax}, {iw}}})}}, {})", x.read(item, &format!("Ap.Cur{{rem, {}}}", x.write(item, "x", "rem", &iw))), x.rt_law(item, "x", "rem", &iw, &format!("P.Bool.and_true_l({vx}, {gb}.all_valid(more), av)")));
        o!(self.l, "      %ir : {{Done{{(x <> more, Ap.Cur{{{gb}.items_after(x <> more, rem), rest}})}} == {gb}.next(_, c2 => {gb}.items(List.length(&2, {d}, more), c2)) : Ap.Rd({ls})}}");
        o!(self.l, "      ih = {b}.items_rt(more, {ax}, rest, P.Bool.and_true_r({vx}, {gb}.all_valid(more), av))");
        o!(self.l, "      %ih : {{Done{{(x <> more, Ap.Cur{{{gb}.items_after(x <> more, rem), rest}})}} == {gb}.cons(x, _) : Ap.Rd({ls})}}");
        o!(self.l, "      {{==}}");
        o!(self.l);
        let iw = format!("{gb}.items_write(xs, {sa}, rest)");
        let sv = format!("Ap.Size.valid({lo}n, {diff}n, {ln})");
        o!(self.l, "def {b}.rt(+xs: {ls}, +rem: Nat, +rest: Ap.Bits(), +ok: {{{gb}.valid(xs) == True{{}} : Bool}}) -> {{{gb}.read(Ap.Cur{{rem, {gb}.write(xs, rem, rest)}}) == Done{{(xs, Ap.Cur{{{gb}.after(xs, rem), rest}})}} : Ap.Rd({ls})}}:");
        o!(self.l, "  sr = Equal.sym(Ap.Rd(Nat), Ap.Size.read({size}, Ap.Cur{{rem, Ap.Size.write({al}, {n}n, {lo}n, {ln}, rem, {iw})}}), Done{{({ln}, Ap.Cur{{{sa}, {iw}}})}}, L.aper.size.roundtrip({size}, {ln}, rem, {iw}, P.Bool.and_true_l({sv}, {gb}.all_valid(xs), ok), {{==}}))");
        o!(self.l, "  %sr : {{{gb}.count(_) == Done{{(xs, Ap.Cur{{{gb}.after(xs, rem), rest}})}} : Ap.Rd({ls})}}");
        o!(self.l, "  Equal.sym(Ap.Rd({ls}), Done{{(xs, Ap.Cur{{{gb}.items_after(xs, {sa}), rest}})}}, {gb}.items({ln}, Ap.Cur{{{sa}, {iw}}}), {b}.items_rt(xs, {sa}, rest, P.Bool.and_true_r({sv}, {gb}.all_valid(xs), ok)))");
        o!(self.l);
        o!(self.l, "def GL.ngap.{b}.roundtrip(v, rem, rest, ok):");
        o!(self.l, "  {b}.rt(v, rem, rest, ok)");
        o!(self.l);
        let spec = format!("{b}.Spec");
        let ih = format!("ih: @c4: Ap.Cur -> @xs2: {ls} -> @c5: Ap.Cur -> {{{gb}.items(p, c4) == Done{{(xs2, c5)}} : Ap.Rd({ls})}} -> {spec}(xs2, p)");
        o!(self.l, "def {spec}(xs: {ls}, n: Nat) -> Type:");
        o!(self.l, "  {{{gb}.all_valid(xs) == True{{}} : Bool}} & {{{ln} == n : Nat}}");
        o!(self.l);
        o!(self.l, "def {b}.spec.finish(+p: Nat, +x: {d}, +xs2: {ls}, vi: {{{vx} == True{{}} : Bool}}, s: {spec}(xs2, p)) -> {spec}(x <> xs2, 1n+p):");
        o!(self.l, "  (av, len) = s");
        o!(self.l, "  (P.Bool.and_intro({vx}, {gb}.all_valid(xs2), vi, av), Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, {d}, xs2), p, len))");
        o!(self.l);
        o!(self.l, "def {b}.spec.cons(+p: Nat, +x: {d}, +c3: Ap.Cur, rl: Ap.Rd({ls}), +erl: {{{gb}.items(p, c3) == rl : Ap.Rd({ls})}}, {ih}, +xs: {ls}, +c2: Ap.Cur, +e: {{{gb}.cons(x, rl) == Done{{(xs, c2)}} : Ap.Rd({ls})}}, vi: {{{vx} == True{{}} : Bool}}) -> {spec}(xs, 1n+p):");
        o!(self.l, "  match rl:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      PA.Rd.absurd({ls}, {spec}(xs, 1n+p), err, xs, c2, e)");
        o!(self.l, "    case Done{{(+xs2, +c5)}}:");
        o!(self.l, "      ev = Equal.cong(Ap.Rd({ls}), {ls}, y => PA.Rd.value({ls}, y, xs), Done{{(x <> xs2, c5)}}, Done{{(xs, c2)}}, e)");
        o!(self.l, "      %ev : {spec}(_, 1n+p)");
        o!(self.l, "      {b}.spec.finish(p, x, xs2, vi, ih(c3, xs2, c5, erl))");
        o!(self.l);
        o!(self.l, "def {b}.spec.step(+p: Nat, +c: Ap.Cur, ri: Ap.Rd({d}), +eri: {{{} == ri : Ap.Rd({d})}}, {ih}, +xs: {ls}, +c2: Ap.Cur, +e: {{{gb}.next(ri, c4 => {gb}.items(p, c4)) == Done{{(xs, c2)}} : Ap.Rd({ls})}}) -> {spec}(xs, 1n+p):", x.read(item, "c"));
        o!(self.l, "  match ri:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      PA.Rd.absurd({ls}, {spec}(xs, 1n+p), err, xs, c2, e)");
        o!(self.l, "    case Done{{(+x, +c3)}}:");
        o!(self.l, "      {b}.spec.cons(p, x, c3, {gb}.items(p, c3), {{==}}, ih, xs, c2, e, {})", x.dv_law(item, "c", "x", "c3", "eri"));
        o!(self.l);
        o!(self.l, "def {b}.spec(n: Nat, +c: Ap.Cur, +xs: {ls}, +c2: Ap.Cur, +e: {{{gb}.items(n, c) == Done{{(xs, c2)}} : Ap.Rd({ls})}}) -> {spec}(xs, n):");
        o!(self.l, "  match n:");
        o!(self.l, "    case 0n:");
        o!(self.l, "      ev = Equal.cong(Ap.Rd({ls}), {ls}, y => PA.Rd.value({ls}, y, xs), Done{{([], c)}}, Done{{(xs, c2)}}, e)");
        o!(self.l, "      %ev : {spec}(_, 0n)");
        o!(self.l, "      ({{==}}, {{==}})");
        o!(self.l, "    case 1n++p:");
        o!(self.l, "      {b}.spec.step(p, c, {}, {{==}}, c4 => xs2 => c5 => e2 => {b}.spec(p, c4, xs2, c5, e2), xs, c2, e)", x.read(item, "c"));
        o!(self.l);
        let goal = format!("{{{gb}.valid(xs) == True{{}} : Bool}}");
        o!(self.l, "def {b}.dv.finish(+n: Nat, +xs: {ls}, sv: {{Ap.Size.valid({lo}n, {diff}n, n) == True{{}} : Bool}}, s: {spec}(xs, n)) -> {goal}:");
        o!(self.l, "  (av, len) = s");
        o!(self.l, "  slen = Equal.sym(Nat, {ln}, n, len)");
        o!(self.l, "  P.Bool.and_intro({sv}, {gb}.all_valid(xs), (%slen : {{Ap.Size.valid({lo}n, {diff}n, _) == True{{}} : Bool}}; sv), av)");
        o!(self.l);
        o!(self.l, "def {b}.dv(+c0: Ap.Cur, rn: Ap.Rd(Nat), +ern: {{Ap.Size.read({size}, c0) == rn : Ap.Rd(Nat)}}, +xs: {ls}, +c2: Ap.Cur, +e: {{{gb}.count(rn) == Done{{(xs, c2)}} : Ap.Rd({ls})}}) -> {goal}:");
        o!(self.l, "  match rn:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      PA.Rd.absurd({ls}, {goal}, err, xs, c2, e)");
        o!(self.l, "    case Done{{(+n, +c)}}:");
        o!(self.l, "      {b}.dv.finish(n, xs, L.aper.size.decode_valid({size}, c0, n, c, ern), {b}.spec(n, c, xs, c2, e))");
        o!(self.l);
        o!(self.l, "def GL.ngap.{b}.decode_valid(c, v, c2, e):");
        o!(self.l, "  {b}.dv(c, Ap.Size.read({size}, c), {{==}}, v, c2, e)");
        o!(self.l);

        let sxi = format!("{b}.Sxi");
        let sx = format!("{b}.Sx");
        let w = |r: &str, rest: &str| x.write(item, "x", r, rest);
        let a = |r: &str| x.after(item, "x", r);
        o!(self.l, "def {sxi}(+bits: Ap.Bits(), +xs: {ls}, +rem: Nat, rem2: Nat, +bits2: Ap.Bits(), k: Nat) -> Type:");
        o!(self.l, "  ({{bits == {gb}.items_write(xs, rem, bits2) : Ap.Bits()}} & {{rem2 == {gb}.items_after(xs, rem) : Nat}}) & {{{ln} == k : Nat}}");
        o!(self.l);
        let ihx = format!("ih: @b4: Ap.Bits() -> @r4: Nat -> @xs2: {ls} -> @r5: Nat -> @b5: Ap.Bits() -> {{{gb}.items(p, Ap.Cur{{r4, b4}}) == Done{{(xs2, Ap.Cur{{r5, b5}})}} : Ap.Rd({ls})}} -> {sxi}(b4, xs2, r4, r5, b5, p)");
        o!(self.l, "def {b}.sx.finish(+p: Nat, +rem: Nat, +bits: Ap.Bits(), +x: {d}, +r3: Nat, +b3: Ap.Bits(), +xs2: {ls}, +r5: Nat, +b5: Ap.Bits(), +rem2: Nat, +bits2: Ap.Bits(), si: {{bits == {} : Ap.Bits()}} & {{r3 == {} : Nat}}, s: {sxi}(b3, xs2, r3, r5, b5, p), eb: {{b5 == bits2 : Ap.Bits()}}, er: {{r5 == rem2 : Nat}}) -> {sxi}(bits, x <> xs2, rem, rem2, bits2, 1n+p):", w("rem", "b3"), a("rem"));
        o!(self.l, "  (i1, +i2) = si");
        o!(self.l, "  (cn, len) = s");
        o!(self.l, "  (h1, h2) = cn");
        o!(self.l, "  (((%i2 : {{bits == {} : Ap.Bits()}}; (%eb : {{bits == {} : Ap.Bits()}}; (%h1 : {{bits == {} : Ap.Bits()}}; i1))), (%er : {{_ == {gb}.items_after(xs2, {}) : Nat}}; (%i2 : {{r5 == {gb}.items_after(xs2, _) : Nat}}; h2))), Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, {d}, xs2), p, len))", w("rem", &format!("{gb}.items_write(xs2, _, bits2)")), w("rem", &format!("{gb}.items_write(xs2, r3, _)")), w("rem", "_"), a("rem"));
        o!(self.l);
        o!(self.l, "def {b}.sx.cons(+p: Nat, +rem: Nat, +bits: Ap.Bits(), +x: {d}, +r3: Nat, +b3: Ap.Bits(), rl: Ap.Rd({ls}), +erl: {{{gb}.items(p, Ap.Cur{{r3, b3}}) == rl : Ap.Rd({ls})}}, {ihx}, +xs: {ls}, +rem2: Nat, +bits2: Ap.Bits(), +e: {{{gb}.cons(x, rl) == Done{{(xs, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({ls})}}, si: {{bits == {} : Ap.Bits()}} & {{r3 == {} : Nat}}) -> {sxi}(bits, xs, rem, rem2, bits2, 1n+p):", w("rem", "b3"), a("rem"));
        o!(self.l, "  match rl:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      PA.Rd.absurd({ls}, {sxi}(bits, xs, rem, rem2, bits2, 1n+p), err, xs, Ap.Cur{{rem2, bits2}}, e)");
        o!(self.l, "    case Done{{(+xs2, c5)}}:");
        o!(self.l, "      match c5:");
        o!(self.l, "        case Ap.Cur{{+r5, +b5}}:");
        o!(self.l, "          ev = Equal.cong(Ap.Rd({ls}), {ls}, y => PA.Rd.value({ls}, y, xs), Done{{(x <> xs2, Ap.Cur{{r5, b5}})}}, Done{{(xs, Ap.Cur{{rem2, bits2}})}}, e)");
        o!(self.l, "          +ec = Equal.cong(Ap.Rd({ls}), Ap.Cur, y => PA.Rd.cur({ls}, y, Ap.Cur{{rem2, bits2}}), Done{{(x <> xs2, Ap.Cur{{r5, b5}})}}, Done{{(xs, Ap.Cur{{rem2, bits2}})}}, e)");
        o!(self.l, "          %ev : {sxi}(bits, _, rem, rem2, bits2, 1n+p)");
        o!(self.l, "          {b}.sx.finish(p, rem, bits, x, r3, b3, xs2, r5, b5, rem2, bits2, si, ih(b3, r3, xs2, r5, b5, erl), Equal.cong(Ap.Cur, Ap.Bits(), y => PA.Cur.bits(y), Ap.Cur{{r5, b5}}, Ap.Cur{{rem2, bits2}}, ec), Equal.cong(Ap.Cur, Nat, y => PA.Cur.rem(y), Ap.Cur{{r5, b5}}, Ap.Cur{{rem2, bits2}}, ec))");
        o!(self.l);
        o!(self.l, "def {b}.sx.step(+p: Nat, +rem: Nat, +bits: Ap.Bits(), ri: Ap.Rd({d}), +eri: {{{} == ri : Ap.Rd({d})}}, {ihx}, +xs: {ls}, +rem2: Nat, +bits2: Ap.Bits(), +e: {{{gb}.next(ri, c4 => {gb}.items(p, c4)) == Done{{(xs, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({ls})}}) -> {sxi}(bits, xs, rem, rem2, bits2, 1n+p):", x.read(item, "Ap.Cur{rem, bits}"));
        o!(self.l, "  match ri:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      PA.Rd.absurd({ls}, {sxi}(bits, xs, rem, rem2, bits2, 1n+p), err, xs, Ap.Cur{{rem2, bits2}}, e)");
        o!(self.l, "    case Done{{(+x, c3)}}:");
        o!(self.l, "      match c3:");
        o!(self.l, "        case Ap.Cur{{+r3, +b3}}:");
        o!(self.l, "          {b}.sx.cons(p, rem, bits, x, r3, b3, {gb}.items(p, Ap.Cur{{r3, b3}}), {{==}}, ih, xs, rem2, bits2, e, {})", x.sx_law(item, ["rem", "bits", "x", "r3", "b3", "eri"]));
        o!(self.l);
        o!(self.l, "def {b}.sx.items(k: Nat, +rem: Nat, +bits: Ap.Bits(), +xs: {ls}, +rem2: Nat, +bits2: Ap.Bits(), +e: {{{gb}.items(k, Ap.Cur{{rem, bits}}) == Done{{(xs, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({ls})}}) -> {sxi}(bits, xs, rem, rem2, bits2, k):");
        o!(self.l, "  match k:");
        o!(self.l, "    case 0n:");
        o!(self.l, "      ev = Equal.cong(Ap.Rd({ls}), {ls}, y => PA.Rd.value({ls}, y, xs), Done{{([], Ap.Cur{{rem, bits}})}}, Done{{(xs, Ap.Cur{{rem2, bits2}})}}, e)");
        o!(self.l, "      +ec = Equal.cong(Ap.Rd({ls}), Ap.Cur, y => PA.Rd.cur({ls}, y, Ap.Cur{{rem2, bits2}}), Done{{([], Ap.Cur{{rem, bits}})}}, Done{{(xs, Ap.Cur{{rem2, bits2}})}}, e)");
        o!(self.l, "      %ev : {sxi}(bits, _, rem, rem2, bits2, 0n)");
        o!(self.l, "      ((Equal.cong(Ap.Cur, Ap.Bits(), y => PA.Cur.bits(y), Ap.Cur{{rem, bits}}, Ap.Cur{{rem2, bits2}}, ec), Equal.sym(Nat, rem, rem2, Equal.cong(Ap.Cur, Nat, y => PA.Cur.rem(y), Ap.Cur{{rem, bits}}, Ap.Cur{{rem2, bits2}}, ec))), {{==}})");
        o!(self.l, "    case 1n++p:");
        o!(self.l, "      {b}.sx.step(p, rem, bits, {}, {{==}}, b4 => r4 => xs2 => r5 => b5 => e2 => {b}.sx.items(p, r4, b4, xs2, r5, b5, e2), xs, rem2, bits2, e)", x.read(item, "Ap.Cur{rem, bits}"));
        o!(self.l);
        let sxgoal = format!("{sx}(bits, xs, rem, rem2, bits2)");
        o!(self.l, "def {b}.sx.go(+rem: Nat, +bits: Ap.Bits(), +k: Nat, +r1: Nat, +b1: Ap.Bits(), +xs: {ls}, +rem2: Nat, +bits2: Ap.Bits(), ss: PC.Canon(bits, Ap.Size.write({al}, {n}n, {lo}n, k, rem, b1), r1, {sa}), s: {sxi}(b1, xs, r1, rem2, bits2, k)) -> {sxgoal}:");
        o!(self.l, "  (s1, +s2) = ss");
        o!(self.l, "  (cn, len) = s");
        o!(self.l, "  (h1, h2) = cn");
        o!(self.l, "  slen = Equal.sym(Nat, {ln}, k, len)");
        o!(self.l, "  ((%slen : {{bits == Ap.Size.write({al}, {n}n, {lo}n, _, rem, {gb}.items_write(xs, {sa}, bits2)) : Ap.Bits()}}; (%s2 : {{bits == Ap.Size.write({al}, {n}n, {lo}n, k, rem, {gb}.items_write(xs, _, bits2)) : Ap.Bits()}}; (%h1 : {{bits == Ap.Size.write({al}, {n}n, {lo}n, k, rem, _) : Ap.Bits()}}; s1))), (%s2 : {{rem2 == {gb}.items_after(xs, _) : Nat}}; h2))");
        o!(self.l);
        o!(self.l, "def {b}.sx.count(+rem: Nat, +bits: Ap.Bits(), rl: Ap.Rd(Nat), +erl: {{Ap.Size.read({size}, Ap.Cur{{rem, bits}}) == rl : Ap.Rd(Nat)}}, +xs: {ls}, +rem2: Nat, +bits2: Ap.Bits(), +e: {{{gb}.count(rl) == Done{{(xs, Ap.Cur{{rem2, bits2}})}} : Ap.Rd({ls})}}) -> {sxgoal}:");
        o!(self.l, "  match rl:");
        o!(self.l, "    case Fail{{err}}:");
        o!(self.l, "      PA.Rd.absurd({ls}, {sxgoal}, err, xs, Ap.Cur{{rem2, bits2}}, e)");
        o!(self.l, "    case Done{{(+k, c1)}}:");
        o!(self.l, "      match c1:");
        o!(self.l, "        case Ap.Cur{{+r1, +b1}}:");
        o!(self.l, "          {b}.sx.go(rem, bits, k, r1, b1, xs, rem2, bits2, PC.Size.sx({size}, rem, bits, k, r1, b1, erl), {b}.sx.items(k, r1, b1, xs, rem2, bits2, e))");
        o!(self.l);
        o!(self.l, "def GL.ngap.{b}.suffix({CUR_ARGS}):");
        o!(self.l, "  {b}.sx.count(rem, bits, Ap.Size.read({size}, Ap.Cur{{rem, bits}}), {{==}}, v, rem2, bits2, e)");
        o!(self.l);
    }
}

/// A record's fields as the proofs name them.
struct Rec<'a> {
    p: X<'a>,
    b: String,
    gb: String,
    fields: &'a [Field],
    names: Vec<String>,
    opts: Vec<usize>,
    ext: bool,
}

impl<'a> Rec<'a> {
    fn new(p: X<'a>, t: usize, fields: &'a [Field], ext: bool) -> Rec<'a> {
        let b = p.g.types[t].bend.clone();
        Rec {
            p,
            gb: format!("G.{b}"),
            b,
            fields,
            names: fields.iter().map(|f| f.name.clone()).collect(),
            opts: (0..fields.len()).filter(|&i| fields[i].optional).collect(),
            ext,
        }
    }

    fn r0(&self) -> &'static str {
        if self.ext { "Ap.Bit.after(rem)" } else { "rem" }
    }

    fn rem0(&self) -> String {
        if self.opts.is_empty() { self.r0().into() } else { format!("Ap.Bits.after({}n, {})", self.opts.len(), self.r0()) }
    }

    fn d(&self, i: usize) -> String {
        let d = self.p.data(self.fields[i].ty);
        if self.fields[i].optional { format!("Maybe<&2, {d}>") } else { d }
    }

    fn pf(&self, i: usize) -> String {
        format!("Fr.Present({}, {})", self.p.data(self.fields[i].ty), self.names[i])
    }

    fn read(&self, i: usize, c: &str, flag: &dyn Fn(usize) -> String) -> String {
        if self.fields[i].optional { format!("{}.o_{}({}, {c})", self.gb, self.names[i], flag(i)) } else { self.p.read(self.fields[i].ty, c) }
    }

    fn write(&self, i: usize, r: &str, inner: &str) -> String {
        let n = &self.names[i];
        if self.fields[i].optional { format!("{}.w_{n}({n}, {r}, {inner})", self.gb) } else { self.p.write(self.fields[i].ty, n, r, inner) }
    }

    fn after(&self, i: usize, r: &str) -> String {
        let n = &self.names[i];
        if self.fields[i].optional { format!("{}.a_{n}({n}, {r})", self.gb) } else { self.p.after(self.fields[i].ty, n, r) }
    }

    fn v(&self, i: usize) -> String {
        let n = &self.names[i];
        if self.fields[i].optional { format!("{}.v_{n}({n})", self.gb) } else { self.p.valid(self.fields[i].ty, n) }
    }

    fn rest(&self, i: usize) -> String {
        conj_of(&((i + 1)..self.fields.len()).map(|j| self.v(j)).collect::<Vec<_>>())
    }

    fn rt(&self, i: usize, r: &str, inner: &str, ok: &str) -> String {
        let n = &self.names[i];
        if self.fields[i].optional { format!("{}.o_rt_{n}({n}, {r}, {inner}, {ok})", self.b) } else { self.p.rt_law(self.fields[i].ty, n, r, inner, ok) }
    }

    fn dv(&self, i: usize, c: &str, c3: &str, er: &str) -> String {
        let n = &self.names[i];
        if self.fields[i].optional { format!("{}.o_dv_{n}(p_{n}, {c}, {n}, {c3}, {er})", self.b) } else { self.p.dv_law(self.fields[i].ty, c, n, c3, er) }
    }

    fn sx(&self, i: usize, r: &str, bi: &str, r3: &str, b3: &str, er: &str) -> String {
        let n = &self.names[i];
        if self.fields[i].optional { format!("{}.o_sx_{n}(p_{n}, {r}, {bi}, {n}, {r3}, {b3}, {er})", self.b) } else { self.p.sx_law(self.fields[i].ty, [r, bi, n, r3, b3, er]) }
    }

    fn prefix0(&self, hole: &str) -> String {
        if self.ext { format!("Ap.Bit.write(False{{}}, rem, {hole})") } else { hole.to_string() }
    }

    /// The bits before field i: the extension bit, the presence bitmap with `flag`'s flags,
    /// then the fields before i written at their remainders `rems`, around `hole`.
    fn prefix(&self, i: usize, hole: &str, flag: &dyn Fn(usize) -> String, rems: &[String]) -> String {
        let mut hole = hole.to_string();
        for j in (0..i).rev() {
            hole = self.write(j, &rems[j], &hole);
        }
        if !self.opts.is_empty() {
            hole = format!("Ap.Bits.write([{}], {}, {hole})", join(&self.opts.iter().map(|&j| flag(j)).collect::<Vec<_>>()), self.r0());
        }
        self.prefix0(&hole)
    }
}

pub fn laws(g: &Gen) -> String {
    P { x: X { g }, l: vec![] }.laws()
}

pub fn proofs(g: &Gen) -> String {
    P { x: X { g }, l: vec![] }.proofs()
}
