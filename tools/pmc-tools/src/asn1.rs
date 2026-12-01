//! A parser for the part of ASN.1 (X.680, X.681, X.683) that TS 38.413's modules use:
//! type and value assignments, parameterised types, information object classes with
//! their WITH SYNTAX, objects and object sets. Anything else is an error naming the line.

use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tok {
    Word(String),
    Num(i128),
    /// `&name`, a class field.
    Field(String),
    Sym(&'static str),
}

impl fmt::Display for Tok {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Tok::Word(w) => f.write_str(w),
            Tok::Num(n) => write!(f, "{n}"),
            Tok::Field(w) => write!(f, "&{w}"),
            Tok::Sym(s) => f.write_str(s),
        }
    }
}

pub type Error = String;

/// Tokens with their line numbers.
pub type Toks = Vec<(Tok, usize)>;

const SYMBOLS: [&str; 12] = ["::=", "...", "..", "{", "}", "(", ")", "[", "]", ",", "|", "@"];

/// The tokens of `text` with their line numbers. Comments run from `--` to the next `--` or
/// the end of the line (X.680 §12.6.4).
pub fn lex(text: &str) -> Result<Toks, Error> {
    let s = text.as_bytes();
    let mut out = Vec::new();
    let (mut i, mut line) = (0, 1);
    let word_end = |mut j: usize| {
        while j < s.len() && (s[j].is_ascii_alphanumeric() || s[j] == b'-' && s.get(j + 1) != Some(&b'-')) {
            j += 1;
        }
        j
    };
    while i < s.len() {
        let c = s[i];
        if c == b'\n' {
            line += 1;
            i += 1;
        } else if c.is_ascii_whitespace() {
            i += 1;
        } else if s[i..].starts_with(b"--") {
            i += 2;
            while i < s.len() && s[i] != b'\n' && !s[i..].starts_with(b"--") {
                i += 1;
            }
            if s[i..].starts_with(b"--") {
                i += 2;
            }
        } else if c.is_ascii_alphabetic() || c == b'&' && s.get(i + 1).is_some_and(u8::is_ascii_alphabetic) {
            let start = i + usize::from(c == b'&');
            let end = word_end(start);
            let word = text[start..end].to_string();
            out.push((if c == b'&' { Tok::Field(word) } else { Tok::Word(word) }, line));
            i = end;
        } else if c.is_ascii_digit() || c == b'-' && s.get(i + 1).is_some_and(u8::is_ascii_digit) {
            let end = i + 1 + s[i + 1..].iter().take_while(|b| b.is_ascii_digit()).count();
            let n = text[i..end].parse().map_err(|_| format!("line {line}: number {} out of range", &text[i..end]))?;
            out.push((Tok::Num(n), line));
            i = end;
        } else if let Some(sym) = SYMBOLS.iter().find(|sym| s[i..].starts_with(sym.as_bytes())) {
            out.push((Tok::Sym(sym), line));
            i += sym.len();
        } else if let Some(sym) = [".", ";", ":"].into_iter().find(|sym| sym.as_bytes()[0] == c) {
            out.push((Tok::Sym(sym), line));
            i += 1;
        } else {
            return Err(format!("line {line}: unexpected character {:?}", c as char));
        }
    }
    Ok(out)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Num(i128),
    Ref(String),
}

/// `lb..ub`, a single value having lb == ub; None is MIN or MAX.
#[derive(Clone, Debug)]
pub struct Range {
    pub lb: Option<Value>,
    pub ub: Option<Value>,
}

/// A constraint's root set and, if it is extensible, its additions.
#[derive(Clone, Debug)]
pub struct Bounds {
    pub root: Vec<Range>,
    pub ext: Option<Vec<Range>>,
}

#[derive(Clone, Debug)]
pub enum Constraint {
    Value(Bounds),
    Size(Bounds),
    Containing(Type),
    /// `({Set})` or `({Set}{@field})`.
    Table(ObjectSet),
}

#[derive(Clone, Debug)]
pub struct Component {
    pub name: String,
    pub ty: Type,
    pub optional: bool,
}

/// A type's root components and, if it is extensible, its additions.
#[derive(Clone, Debug)]
pub struct Components {
    pub root: Vec<Component>,
    pub ext: Option<Vec<Component>>,
}

#[derive(Clone, Debug)]
pub enum Kind {
    Ref { name: String, args: Vec<Arg> },
    Integer,
    Enumerated { root: Vec<String>, ext: Option<Vec<String>> },
    /// BIT STRING, OCTET STRING, NULL, a character string type...: its keyword.
    Basic(&'static str),
    Sequence(Components),
    Choice(Components),
    SequenceOf(Box<Type>),
    /// `CLASS.&field`.
    ClassField,
}

#[derive(Clone, Debug)]
pub struct Type {
    pub kind: Kind,
    pub constraints: Vec<Constraint>,
}

#[derive(Clone, Debug)]
pub enum Arg {
    Set(ObjectSet),
    Value(Value),
}

#[derive(Clone, Debug)]
pub enum SetElem {
    /// An object in its class's defined syntax, kept as tokens until the class is known.
    Object(Toks),
    Ref(String),
}

#[derive(Clone, Debug)]
pub struct ObjectSet {
    pub root: Vec<SetElem>,
    pub ext: Option<Vec<SetElem>>,
}

/// One `[WORDS] &field` of a class's WITH SYNTAX; `optional` inside brackets.
#[derive(Clone, Debug)]
pub struct Clause {
    pub words: Vec<String>,
    pub field: String,
    pub optional: bool,
}

/// A class, as far as reading its objects needs: its WITH SYNTAX.
#[derive(Clone, Debug)]
pub struct Class {
    pub syntax: Vec<Clause>,
}

#[derive(Clone, Debug)]
pub enum Assignment {
    Type { params: Vec<String>, ty: Type },
    Value { ty: Type, value: Value },
    Class(Class),
    ObjectSet { class: String, set: ObjectSet },
    Object { class: String, body: Toks },
}

pub struct Module {
    pub name: String,
    pub assignments: Vec<(String, Assignment)>,
}

/// A field setting of an object: a type for `&Type` fields, a value otherwise.
#[derive(Clone, Debug)]
pub enum Setting {
    Type(Type),
    Value(Value),
}

const BASIC: [&str; 7] = ["NULL", "BOOLEAN", "PrintableString", "VisibleString", "UTF8String", "IA5String", "NumericString"];

/// The module in `text`.
///
/// ```
/// use pmc_tools::asn1::{parse_module, Assignment, Kind};
/// let m = parse_module("M DEFINITIONS AUTOMATIC TAGS ::= BEGIN T ::= SEQUENCE (SIZE(1..8)) OF INTEGER (0..7) END").unwrap();
/// let (name, Assignment::Type { ty, .. }) = &m.assignments[0] else { panic!() };
/// assert_eq!(name, "T");
/// assert!(matches!(ty.kind, Kind::SequenceOf(_)));
/// ```
pub fn parse_module(text: &str) -> Result<Module, Error> {
    let toks = lex(text)?;
    let mut p = Parser { toks: &toks, pos: 0 };
    p.module()
}

/// The settings of an object written in `class`'s defined syntax.
pub fn object_settings(class: &Class, body: &[(Tok, usize)]) -> Result<Vec<(String, Setting)>, Error> {
    let literal = |t: &Tok| matches!(t, Tok::Word(w) if class.syntax.iter().any(|c| c.words.contains(w)));
    let mut out = Vec::new();
    let mut i = 0;
    for clause in &class.syntax {
        let n = clause.words.len();
        let present = body.len() >= i + n && body[i..i + n].iter().zip(&clause.words).all(|((t, _), w)| matches!(t, Tok::Word(x) if x == w));
        if !present {
            if clause.optional {
                continue;
            }
            return Err(format!("line {}: expected {}", body.get(i).map_or(0, |t| t.1), clause.words.join(" ")));
        }
        i += n;
        let start = i;
        let mut depth = 0i32;
        while i < body.len() && (depth > 0 || !literal(&body[i].0)) {
            match body[i].0 {
                Tok::Sym("(" | "{") => depth += 1,
                Tok::Sym(")" | "}") => depth -= 1,
                _ => {}
            }
            i += 1;
        }
        let mut p = Parser { toks: &body[start..i], pos: 0 };
        let setting = if clause.field.starts_with(|c: char| c.is_ascii_uppercase()) { Setting::Type(p.ty()?) } else { Setting::Value(p.value()?) };
        p.end()?;
        out.push((clause.field.clone(), setting));
    }
    if i != body.len() {
        return Err(format!("line {}: unexpected {} in an object", body[i].1, body[i].0));
    }
    Ok(out)
}

struct Parser<'a> {
    toks: &'a [(Tok, usize)],
    pos: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos).map(|t| &t.0)
    }

    fn err<T>(&self, what: &str) -> Result<T, Error> {
        match self.toks.get(self.pos) {
            Some((t, line)) => Err(format!("line {line}: expected {what}, found {t}")),
            None => Err(format!("expected {what}, found the end")),
        }
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.peek().cloned();
        self.pos += 1;
        t
    }

    fn is_sym(&self, s: &str) -> bool {
        matches!(self.peek(), Some(Tok::Sym(x)) if *x == s)
    }

    fn is_word(&self, w: &str) -> bool {
        matches!(self.peek(), Some(Tok::Word(x)) if x == w)
    }

    fn eat_sym(&mut self, s: &str) -> bool {
        let yes = self.is_sym(s);
        self.pos += usize::from(yes);
        yes
    }

    fn eat_word(&mut self, w: &str) -> bool {
        let yes = self.is_word(w);
        self.pos += usize::from(yes);
        yes
    }

    fn sym(&mut self, s: &str) -> Result<(), Error> {
        if self.eat_sym(s) { Ok(()) } else { self.err(&format!("`{s}`")) }
    }

    fn word(&mut self, w: &str) -> Result<(), Error> {
        if self.eat_word(w) { Ok(()) } else { self.err(w) }
    }

    fn ident(&mut self) -> Result<String, Error> {
        match self.peek() {
            Some(Tok::Word(w)) => {
                let w = w.clone();
                self.pos += 1;
                Ok(w)
            }
            _ => self.err("a name"),
        }
    }

    fn end(&self) -> Result<(), Error> {
        if self.pos == self.toks.len() { Ok(()) } else { self.err("the end") }
    }

    /// The tokens of a `{ ... }` group, without its braces.
    fn braced(&mut self) -> Result<&[(Tok, usize)], Error> {
        self.sym("{")?;
        let start = self.pos;
        let mut depth = 1;
        while depth > 0 {
            match self.next() {
                Some(Tok::Sym("{")) => depth += 1,
                Some(Tok::Sym("}")) => depth -= 1,
                Some(_) => {}
                None => return self.err("`}`"),
            }
        }
        Ok(&self.toks[start..self.pos - 1])
    }

    fn module(&mut self) -> Result<Module, Error> {
        let name = self.ident()?;
        if self.is_sym("{") {
            self.braced()?;
        }
        for w in ["DEFINITIONS", "AUTOMATIC", "TAGS"] {
            self.word(w)?;
        }
        self.sym("::=")?;
        self.word("BEGIN")?;
        if self.eat_word("IMPORTS") {
            while !self.eat_sym(";") {
                self.next().map_or_else(|| self.err("`;`"), Ok)?;
            }
        }
        let mut assignments = Vec::new();
        while !self.eat_word("END") {
            assignments.push(self.assignment()?);
        }
        self.end()?;
        Ok(Module { name, assignments })
    }

    fn assignment(&mut self) -> Result<(String, Assignment), Error> {
        let name = self.ident()?;
        let upper = name.starts_with(|c: char| c.is_ascii_uppercase());
        if self.eat_sym("::=") {
            if self.eat_word("CLASS") {
                return Ok((name, Assignment::Class(self.class()?)));
            }
            return Ok((name, Assignment::Type { params: vec![], ty: self.ty()? }));
        }
        if self.is_sym("{") {
            let params = self.params()?;
            self.sym("::=")?;
            return Ok((name, Assignment::Type { params, ty: self.ty()? }));
        }
        let ty = self.ty()?;
        self.sym("::=")?;
        let class = match &ty.kind {
            Kind::Ref { name, .. } if is_class_name(name) => Some(name.clone()),
            _ => None,
        };
        Ok(match (upper, class) {
            (true, Some(class)) => (name, Assignment::ObjectSet { class, set: self.object_set()? }),
            (false, Some(class)) => (name, Assignment::Object { class, body: self.braced()?.to_vec() }),
            (false, None) => (name, Assignment::Value { ty, value: self.value()? }),
            (true, None) => return self.err("a value set, which this parser does not support"),
        })
    }

    /// `{Governor : name, ...}`: the parameter names.
    fn params(&mut self) -> Result<Vec<String>, Error> {
        self.braced()?
            .split(|t| t.0 == Tok::Sym(","))
            .map(|p| match p.last() {
                Some((Tok::Word(w), _)) => Ok(w.clone()),
                Some((t, line)) => Err(format!("line {line}: unexpected {t} in a parameter list")),
                None => Err("an empty parameter".into()),
            })
            .collect()
    }

    fn class(&mut self) -> Result<Class, Error> {
        self.braced()?;
        self.word("WITH")?;
        self.word("SYNTAX")?;
        let mut syntax = Vec::new();
        let (mut words, mut optional) = (Vec::new(), false);
        for (t, line) in self.braced()? {
            match t {
                Tok::Word(w) => words.push(w.clone()),
                Tok::Field(f) => syntax.push(Clause { words: std::mem::take(&mut words), field: f.clone(), optional }),
                Tok::Sym("[") => optional = true,
                Tok::Sym("]") => optional = false,
                _ => return Err(format!("line {line}: unexpected {t} in WITH SYNTAX")),
            }
        }
        Ok(Class { syntax })
    }

    fn object_set(&mut self) -> Result<ObjectSet, Error> {
        self.sym("{")?;
        let mut set = ObjectSet { root: self.set_elems()?, ext: None };
        if self.eat_sym(",") || set.root.is_empty() && self.is_sym("...") {
            self.sym("...")?;
            set.ext = Some(if self.eat_sym(",") { self.set_elems()? } else { vec![] });
        }
        self.sym("}")?;
        Ok(set)
    }

    fn set_elems(&mut self) -> Result<Vec<SetElem>, Error> {
        let mut out = Vec::new();
        if self.is_sym("...") || self.is_sym("}") {
            return Ok(out);
        }
        loop {
            out.push(if self.is_sym("{") { SetElem::Object(self.braced()?.to_vec()) } else { SetElem::Ref(self.ident()?) });
            if !self.eat_sym("|") {
                return Ok(out);
            }
        }
    }

    fn value(&mut self) -> Result<Value, Error> {
        match self.next() {
            Some(Tok::Num(n)) => Ok(Value::Num(n)),
            Some(Tok::Word(w)) => Ok(Value::Ref(w)),
            _ => {
                self.pos -= 1;
                self.err("a value")
            }
        }
    }

    fn ty(&mut self) -> Result<Type, Error> {
        let kind = match self.next() {
            Some(Tok::Word(w)) if BASIC.contains(&w.as_str()) => Kind::Basic(BASIC.into_iter().find(|b| *b == w).unwrap_or_default()),
            Some(Tok::Word(w)) => match w.as_str() {
                "INTEGER" => Kind::Integer,
                "ENUMERATED" => self.enumerated()?,
                "BIT" | "OCTET" => {
                    self.word("STRING")?;
                    Kind::Basic(if w == "BIT" { "BIT STRING" } else { "OCTET STRING" })
                }
                "OBJECT" => {
                    self.word("IDENTIFIER")?;
                    Kind::Basic("OBJECT IDENTIFIER")
                }
                "SEQUENCE" if self.is_sym("{") => Kind::Sequence(self.components()?),
                "SEQUENCE" => {
                    let constraints = self.constraints()?;
                    self.word("OF")?;
                    return Ok(Type { kind: Kind::SequenceOf(Box::new(self.ty()?)), constraints });
                }
                "CHOICE" => Kind::Choice(self.components()?),
                _ if self.is_sym(".") => {
                    self.pos += 1;
                    match self.next() {
                        Some(Tok::Field(_)) => Kind::ClassField,
                        _ => return self.err("a class field"),
                    }
                }
                _ => {
                    let mut args = Vec::new();
                    if self.is_sym("{") && !is_class_name(&w) {
                        self.sym("{")?;
                        loop {
                            args.push(if self.is_sym("{") { Arg::Set(self.object_set()?) } else { Arg::Value(self.value()?) });
                            if !self.eat_sym(",") {
                                break;
                            }
                        }
                        self.sym("}")?;
                    }
                    Kind::Ref { name: w, args }
                }
            },
            _ => {
                self.pos = self.pos.saturating_sub(1);
                return self.err("a type");
            }
        };
        Ok(Type { kind, constraints: self.constraints()? })
    }

    fn enumerated(&mut self) -> Result<Kind, Error> {
        self.sym("{")?;
        let mut root = Vec::new();
        let mut ext = None;
        loop {
            if self.eat_sym("...") {
                ext = Some(Vec::new());
            } else {
                let name = self.ident()?;
                if self.is_sym("(") {
                    return self.err("an enumeration without explicit numbers");
                }
                ext.as_mut().unwrap_or(&mut root).push(name);
            }
            if !self.eat_sym(",") {
                break;
            }
        }
        self.sym("}")?;
        Ok(Kind::Enumerated { root, ext })
    }

    fn components(&mut self) -> Result<Components, Error> {
        self.sym("{")?;
        let mut out = Components { root: vec![], ext: None };
        loop {
            if self.eat_sym("...") {
                if out.ext.is_some() {
                    return self.err("one extension marker");
                }
                out.ext = Some(vec![]);
            } else if !self.is_sym("}") {
                let name = self.ident()?;
                let ty = self.ty()?;
                let optional = self.eat_word("OPTIONAL");
                if self.is_word("DEFAULT") {
                    return self.err("a component without DEFAULT");
                }
                out.ext.as_mut().unwrap_or(&mut out.root).push(Component { name, ty, optional });
            }
            if !self.eat_sym(",") {
                break;
            }
        }
        self.sym("}")?;
        Ok(out)
    }

    fn constraints(&mut self) -> Result<Vec<Constraint>, Error> {
        let mut out = Vec::new();
        while self.eat_sym("(") {
            out.push(if self.eat_word("SIZE") {
                self.sym("(")?;
                let b = self.bounds()?;
                self.sym(")")?;
                Constraint::Size(b)
            } else if self.eat_word("CONTAINING") {
                Constraint::Containing(self.ty()?)
            } else if self.is_sym("{") {
                let set = self.object_set()?;
                if self.is_sym("{") {
                    self.sym("{")?;
                    self.sym("@")?;
                    self.ident()?;
                    self.sym("}")?;
                }
                Constraint::Table(set)
            } else {
                Constraint::Value(self.bounds()?)
            });
            self.sym(")")?;
        }
        Ok(out)
    }

    fn bounds(&mut self) -> Result<Bounds, Error> {
        let mut b = Bounds { root: self.ranges()?, ext: None };
        if self.eat_sym(",") {
            self.sym("...")?;
            b.ext = Some(if self.eat_sym(",") { self.ranges()? } else { vec![] });
        }
        Ok(b)
    }

    fn ranges(&mut self) -> Result<Vec<Range>, Error> {
        let mut out = Vec::new();
        loop {
            let lb = self.bound("MIN")?;
            let ub = if self.eat_sym("..") { self.bound("MAX")? } else { lb.clone() };
            out.push(Range { lb, ub });
            if !self.eat_sym("|") {
                return Ok(out);
            }
        }
    }

    fn bound(&mut self, open: &str) -> Result<Option<Value>, Error> {
        if self.eat_word(open) { Ok(None) } else { self.value().map(Some) }
    }
}

/// X.681 §7.1: class references are upper case letters, digits and hyphens.
pub fn is_class_name(name: &str) -> bool {
    name.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '-') && name.chars().any(|c| c.is_ascii_uppercase())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comments_end_at_a_double_hyphen_or_the_line() {
        let toks: Vec<Tok> = lex("a -- x -- b -- y\nc").unwrap().into_iter().map(|t| t.0).collect();
        assert_eq!(toks, [Tok::Word("a".into()), Tok::Word("b".into()), Tok::Word("c".into())]);
    }

    #[test]
    fn a_hyphenated_name_stops_before_a_comment() {
        let toks: Vec<Tok> = lex("id-X--note\n").unwrap().into_iter().map(|t| t.0).collect();
        assert_eq!(toks, [Tok::Word("id-X".into())]);
    }

    #[test]
    fn numbers_may_be_negative() {
        let toks: Vec<Tok> = lex("(-5..-1)").unwrap().into_iter().map(|t| t.0).collect();
        assert_eq!(toks, [Tok::Sym("("), Tok::Num(-5), Tok::Sym(".."), Tok::Num(-1), Tok::Sym(")")]);
    }

    #[test]
    fn constraints_keep_unions_and_extension_additions() {
        let m = parse_module("M DEFINITIONS AUTOMATIC TAGS ::= BEGIN T ::= INTEGER (1..30|40, ..., 50) END").unwrap();
        let Assignment::Type { ty, .. } = &m.assignments[0].1 else { panic!() };
        let [Constraint::Value(b)] = ty.constraints.as_slice() else { panic!() };
        assert_eq!(b.root.len(), 2);
        assert_eq!(b.ext.as_ref().map(Vec::len), Some(1));
    }
}
