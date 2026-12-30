//! Evaluator B: reads the rules out of the text of `Spec.lean` itself and evaluates them naively
//! over a finite domain (every variable ranges over 0..d, as all of them are `Nat` in the file).
use std::collections::HashMap;

#[derive(Clone, Debug, PartialEq)]
pub enum F {
    Atom(usize, Vec<usize>),
    Not(Box<F>),
    And(Box<F>, Box<F>),
    Or(Box<F>, Box<F>),
    Ex(usize, Box<F>),
    Neq(usize, usize),
}
#[derive(Clone, Debug)]
pub struct Ctor {
    pub name: String,
    pub vars: Vec<String>,
    pub premises: Vec<F>,
    pub concl: Vec<usize>,
}
#[derive(Clone, Debug)]
pub enum Body {
    Ind(Vec<Ctor>),
    Def { vars: Vec<String>, f: F },
}
#[derive(Clone, Debug)]
pub struct Pred {
    pub name: String,
    pub arity: usize,
    pub body: Body,
}
#[derive(Clone, Debug)]
pub struct Spec {
    /// Input relations: name and column sorts (from the doc comments of `Facts`).
    pub rels: Vec<(String, Vec<char>)>,
    pub preds: Vec<Pred>,
}

// ---------------------------------------------------------------- reading the file

fn strip_comments(s: &str) -> String {
    let b: Vec<char> = s.chars().collect();
    let (mut out, mut i, mut depth) = (String::new(), 0, 0);
    while i < b.len() {
        let two = (b[i], *b.get(i + 1).unwrap_or(&' '));
        if two == ('/', '-') {
            depth += 1;
            i += 2;
        } else if two == ('-', '/') && depth > 0 {
            depth -= 1;
            i += 2;
            out.push(' ');
        } else if depth > 0 {
            i += 1;
        } else if two == ('-', '-') {
            while i < b.len() && b[i] != '\n' {
                i += 1;
            }
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    assert_eq!(depth, 0);
    out
}

fn tokens(s: &str) -> Vec<String> {
    let b: Vec<char> = s.chars().collect();
    let (mut out, mut i) = (vec![], 0);
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '.' || c == '\'';
    while i < b.len() {
        if b[i].is_whitespace() {
            i += 1;
        } else if word(b[i]) {
            let st = i;
            while i < b.len() && word(b[i]) {
                i += 1;
            }
            out.push(b[st..i].iter().collect());
        } else if b[i] == ':' && b.get(i + 1) == Some(&'=') {
            out.push(":=".into());
            i += 2;
        } else {
            assert!("→∃∧∨¬≠(){}:,|".contains(b[i]), "unexpected character {:?} in Spec", b[i]);
            out.push(b[i].to_string());
            i += 1;
        }
    }
    out
}

pub fn sort_of(var: &str) -> char {
    match var.trim_end_matches(|c: char| c.is_ascii_digit()) {
        "origin" => 'O',
        "loan" => 'L',
        "point" | "source" | "target" | "other" => 'P',
        "var" => 'V',
        "path" | "parent" | "child" | "grandparent" => 'M',
        v => panic!("variable {v}: unknown sort"),
    }
}

struct Parser<'a> {
    t: &'a [String],
    i: usize,
    names: &'a HashMap<String, usize>,
    me: Option<(&'a str, usize)>,
    vars: Vec<String>,
    /// innermost binding last; a slot is an index into `vars`
    scope: Vec<usize>,
}
impl<'a> Parser<'a> {
    fn peek(&self) -> &str {
        self.t.get(self.i).map(|s| s.as_str()).unwrap_or("<eof>")
    }
    fn next(&mut self) -> String {
        self.i += 1;
        self.t[self.i - 1].clone()
    }
    fn expect(&mut self, s: &str) {
        let n = self.next();
        assert_eq!(n, s, "at token {}", self.i - 1);
    }
    fn is_word(s: &str) -> bool {
        s.chars().next().map_or(false, |c| c.is_alphabetic() || c == '_')
            && !matches!(s, "inductive" | "def" | "end" | "variable")
    }
    fn slot(&self, v: &str) -> usize {
        *self.scope.iter().rev().find(|&&s| self.vars[s] == v)
            .unwrap_or_else(|| panic!("unbound variable {v}"))
    }
    /// Lean's precedences: `→` 25 r, `∨` 30 r, `∧` 35 r, `¬` takes an argument at 40, `≠` 50.
    /// `→` is only allowed between the premises of a constructor.
    fn formula(&mut self, min: u32) -> F {
        let mut lhs = match self.peek() {
            "∃" => {
                self.next();
                let v = self.next();
                assert!(Self::is_word(&v));
                self.expect(",");
                self.vars.push(v);
                let s = self.vars.len() - 1;
                self.scope.push(s);
                let b = self.formula(0);
                self.scope.pop();
                return F::Ex(s, Box::new(b));
            }
            "¬" => {
                self.next();
                F::Not(Box::new(self.formula(40)))
            }
            "(" => {
                self.next();
                let f = self.formula(0);
                self.expect(")");
                f
            }
            _ => self.atom(),
        };
        loop {
            let p = match self.peek() { "∨" => 30, "∧" => 35, _ => return lhs };
            if p < min {
                return lhs;
            }
            let op = self.next();
            let rhs = self.formula(p);
            lhs = if op == "∨" { F::Or(Box::new(lhs), Box::new(rhs)) }
                  else { F::And(Box::new(lhs), Box::new(rhs)) };
        }
    }
    fn atom(&mut self) -> F {
        let h = self.next();
        assert!(Self::is_word(&h), "expected a word, got {h}");
        if self.peek() == "≠" {
            self.next();
            let r = self.next();
            return F::Neq(self.slot(&h), self.slot(&r));
        }
        let table;
        if let Some(rel) = h.strip_prefix("f.") {
            let rel = rel.strip_suffix(".Has").unwrap_or_else(|| panic!("{h}: not a `.Has`"));
            table = self.names[rel];
        } else if self.me.map_or(false, |(n, _)| n == h) {
            // inside its own declaration the parameter `f` is fixed and not written
            table = self.me.unwrap().1;
        } else {
            table = *self.names.get(&h).unwrap_or_else(|| panic!("{h} is not defined yet"));
            assert_eq!(self.next(), "f", "{h} must be applied to f");
        }
        let mut args = vec![];
        while Self::is_word(self.peek()) {
            let v = self.next();
            args.push(self.slot(&v));
        }
        F::Atom(table, args)
    }
}

impl Spec {
    pub fn read(path: &str) -> Spec {
        let raw = std::fs::read_to_string(path).unwrap();

        // The structure `Facts`: relations in order, with arity and column names.
        let st = raw.find("structure Facts where").unwrap();
        let body = &raw[st..st + raw[st..].find("deriving").unwrap()];
        let (mut rels, mut cols): (Vec<(String, Vec<char>)>, Vec<char>) = (vec![], vec![]);
        for l in body.lines() {
            let l = l.trim();
            if let Some(d) = l.strip_prefix("/-- `(") {
                cols = d[..d.find(')').unwrap()].split(',').map(|c| sort_of(c.trim())).collect();
            } else if let Some((n, t)) = l.split_once(" : ") {
                if let Some(k) = t.strip_prefix("Rel") {
                    assert_eq!(k.parse::<usize>().unwrap(), cols.len(), "{n}");
                    rels.push((n.trim().to_string(), std::mem::take(&mut cols)));
                }
            }
        }
        // `subset_everywhere` is the short form of rows of `subset_base`, which the official engine does not have. All inputs
        // here have the long form, so that table is empty, and `SubsetBase` is the same as `subset_base`. That an answer for
        // the short form is right for the long one is proved: `check_written_out` in Check.lean.
        rels.retain(|r| r.0 != "subset_everywhere");
        assert_eq!(rels.len(), 18);

        // The rules, between `namespace Spec` and `end Spec`.
        let mut text = strip_comments(&raw);
        if let Some(from) = text.find("def SubsetBase") {
            let to = from + text[from..].find("inductive Subset").unwrap();
            let what = text[from..to].split_whitespace().collect::<Vec<_>>().join(" ");
            assert_eq!(what, "def SubsetBase (origin1 origin2 point : Nat) : Prop := f.subset_base.Has origin1 origin2 point ∨ \
                              (f.subset_everywhere.Has origin1 origin2 ∧ point < f.nPoints)");
            text.replace_range(from..to, "");
            text = text.replace("SubsetBase f ", "f.subset_base.Has ");
        }
        let a = text.find("namespace Spec").unwrap() + "namespace Spec".len();
        let b = text.find("end Spec").unwrap();
        let t = tokens(&text[a..b]);
        let mut names: HashMap<String, usize> =
            rels.iter().enumerate().map(|(i, r)| (r.0.clone(), i)).collect();
        let mut arity: Vec<usize> = rels.iter().map(|r| r.1.len()).collect();
        let mut preds: Vec<Pred> = vec![];
        assert_eq!(t[..6].join(" "), "variable ( f : Facts )");
        let mut i = 6;
        while i < t.len() {
            let kind = t[i].clone();
            let name = t[i + 1].clone();
            i += 2;
            let me = rels.len() + preds.len();
            let pred = if kind == "inductive" {
                assert_eq!(t[i], ":");
                i += 1;
                let mut ar = 0;
                while t[i] == "Nat" {
                    assert_eq!(t[i + 1], "→");
                    ar += 1;
                    i += 2;
                }
                assert_eq!(t[i], "Prop");
                i += 1;
                arity.push(ar);
                let mut ctors = vec![];
                while i < t.len() && t[i] == "|" {
                    let cname = t[i + 1].clone();
                    assert_eq!(t[i + 2], "{");
                    i += 3;
                    let mut vars = vec![];
                    while t[i] != "}" {
                        vars.push(t[i].clone());
                        i += 1;
                    }
                    assert_eq!(t[i + 1], ":");
                    i += 2;
                    let scope = (0..vars.len()).collect();
                    let mut p = Parser { t: &t, i, names: &names, me: Some((&name, me)), vars, scope };
                    let mut parts = vec![p.formula(26)];
                    while p.peek() == "→" {
                        p.next();
                        parts.push(p.formula(26));
                    }
                    i = p.i;
                    let F::Atom(head, concl) = parts.pop().unwrap() else { panic!() };
                    assert_eq!(head, me, "{name}.{cname}: conclusion of another predicate");
                    ctors.push(Ctor { name: cname, vars: p.vars, premises: parts, concl });
                }
                Pred { name: name.clone(), arity: ar, body: Body::Ind(ctors) }
            } else {
                assert_eq!(kind, "def");
                assert_eq!(t[i], "(");
                i += 1;
                let mut vars = vec![];
                while t[i] != ":" {
                    vars.push(t[i].clone());
                    i += 1;
                }
                assert_eq!(t[i..i + 5].join(" "), ": Nat ) : Prop");
                assert_eq!(t[i + 5], ":=");
                i += 6;
                let ar = vars.len();
                arity.push(ar);
                let scope = (0..ar).collect();
                let mut p = Parser { t: &t, i, names: &names, me: None, vars, scope };
                let f = p.formula(0);
                i = p.i;
                Pred { name: name.clone(), arity: ar, body: Body::Def { vars: p.vars, f } }
            };
            names.insert(name, me);
            preds.push(pred);
        }
        let spec = Spec { rels, preds };
        spec.check(&arity);
        spec
    }

    /// Arity of every atom, and stratification: a predicate mentions itself only positively and
    /// otherwise only predicates defined before it.
    fn check(&self, arity: &[usize]) {
        fn go(f: &F, neg: bool, me: usize, arity: &[usize]) {
            match f {
                F::Atom(t, a) => {
                    assert_eq!(arity[*t], a.len());
                    assert!(*t < me || (*t == me && !neg));
                }
                F::Not(g) => go(g, true, me, arity),
                F::And(a, b) | F::Or(a, b) => {
                    go(a, neg, me, arity);
                    go(b, neg, me, arity)
                }
                F::Ex(_, g) => go(g, neg, me, arity),
                F::Neq(..) => {}
            }
        }
        for (k, p) in self.preds.iter().enumerate() {
            let me = self.rels.len() + k;
            match &p.body {
                Body::Ind(cs) => {
                    for c in cs {
                        assert_eq!(c.concl.len(), p.arity);
                        c.premises.iter().for_each(|f| go(f, false, me, arity));
                    }
                }
                Body::Def { f, .. } => go(f, true, me, arity),
            }
        }
    }

    pub fn show_f(&self, f: &F, v: &[String]) -> String {
        match f {
            F::Atom(t, a) => {
                let n = if *t < self.rels.len() { self.rels[*t].0.clone() }
                        else { self.preds[*t - self.rels.len()].name.clone() };
                format!("{n}({})", a.iter().map(|s| v[*s].as_str()).collect::<Vec<_>>().join(", "))
            }
            F::Not(g) => format!("!{}", self.show_f(g, v)),
            F::And(a, b) => format!("({} & {})", self.show_f(a, v), self.show_f(b, v)),
            F::Or(a, b) => format!("({} | {})", self.show_f(a, v), self.show_f(b, v)),
            F::Ex(s, g) => format!("EX {}. {}", v[*s], self.show_f(g, v)),
            F::Neq(a, b) => format!("{} != {}", v[*a], v[*b]),
        }
    }
    pub fn show(&self) -> String {
        let mut o = String::new();
        for (n, c) in &self.rels {
            o += &format!("input {n}({})\n", c.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(","));
        }
        for p in &self.preds {
            match &p.body {
                Body::Ind(cs) => for c in cs {
                    let head: Vec<_> = c.concl.iter().map(|s| c.vars[*s].as_str()).collect();
                    let prem: Vec<_> = c.premises.iter().map(|f| self.show_f(f, &c.vars)).collect();
                    o += &format!("{}({}) :- {}.   [{}]\n", p.name, head.join(", "), prem.join(", "), c.name);
                },
                Body::Def { vars, f } => {
                    o += &format!("{}({}) := {}\n", p.name, vars[..p.arity].join(", "), self.show_f(f, vars));
                }
            }
        }
        o
    }
}

// ---------------------------------------------------------------- evaluation

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Table {
    pub arity: usize,
    pub d: usize,
    pub bits: Vec<bool>,
}
impl Table {
    pub fn new(arity: usize, d: usize) -> Table {
        Table { arity, d, bits: vec![false; d.pow(arity as u32)] }
    }
    fn at(&self, a: &[usize], env: &[u32]) -> usize {
        a.iter().fold(0, |i, s| i * self.d + env[*s] as usize)
    }
    pub fn rows(&self) -> Vec<Vec<u32>> {
        (0..self.bits.len()).filter(|&i| self.bits[i]).map(|mut i| {
            let mut r = vec![0; self.arity];
            for k in (0..self.arity).rev() {
                r[k] = (i % self.d) as u32;
                i /= self.d;
            }
            r
        }).collect()
    }
}

/// `byteAt`, `u32At` and `Rel1/2/3.Has`, as written in `Spec.lean`, on the bytes of a table.
fn byte_at(b: &[u8], i: usize) -> u64 {
    if i < b.len() { b[i] as u64 } else { 0 }
}
fn u32_at(b: &[u8], i: usize) -> u64 {
    byte_at(b, i) + 256 * byte_at(b, i + 1) + 65536 * byte_at(b, i + 2) + 16777216 * byte_at(b, i + 3)
}
pub fn relation(bytes: &[u8], arity: usize, d: usize) -> Table {
    let mut t = Table::new(arity, d);
    for i in 0..bytes.len() / (4 * arity) {
        let mut k = 0;
        for c in 0..arity {
            let x = u32_at(bytes, 4 * arity * i + 4 * c) as usize;
            assert!(x < d);
            k = k * d + x;
        }
        t.bits[k] = true;
    }
    t
}

fn holds(f: &F, env: &mut Vec<u32>, tabs: &[Table], d: usize) -> bool {
    match f {
        F::Atom(t, a) => tabs[*t].bits[tabs[*t].at(a, env)],
        F::Not(g) => !holds(g, env, tabs, d),
        F::And(a, b) => holds(a, env, tabs, d) && holds(b, env, tabs, d),
        F::Or(a, b) => holds(a, env, tabs, d) || holds(b, env, tabs, d),
        F::Ex(s, g) => (0..d as u32).any(|v| {
            env[*s] = v;
            holds(g, env, tabs, d)
        }),
        F::Neq(a, b) => env[*a] != env[*b],
    }
}
fn max_slot(f: &F) -> usize {
    match f {
        F::Atom(_, a) => a.iter().cloned().max().unwrap(),
        F::Not(g) => max_slot(g),
        F::And(a, b) | F::Or(a, b) => max_slot(a).max(max_slot(b)),
        F::Ex(s, g) => (*s).max(max_slot(g)),
        F::Neq(a, b) => *a.max(b),
    }
}

/// All instances of a constructor whose premises hold now.
fn instances(c: &Ctor, lvl: &[Vec<usize>], k: usize, env: &mut Vec<u32>, tabs: &[Table], me: usize,
             d: usize, out: &mut Vec<usize>) {
    if k == c.vars.len() {
        out.push(tabs[me].at(&c.concl, env));
        return;
    }
    for v in 0..d as u32 {
        env[k] = v;
        if lvl[k].iter().all(|&p| holds(&c.premises[p], env, tabs, d)) {
            instances(c, lvl, k + 1, env, tabs, me, d, out);
        }
    }
}

/// Evaluates the definitions in file order. `fired[p][c]` is set if constructor `c` of predicate
/// `p` had an instance with true premises.
pub fn eval(s: &Spec, inputs: Vec<Table>, d: usize, fired: &mut Vec<Vec<bool>>) -> Vec<Table> {
    let mut tabs = inputs;
    fired.clear();
    for p in &s.preds {
        let me = tabs.len();
        tabs.push(Table::new(p.arity, d));
        match &p.body {
            Body::Ind(cs) => {
                let lvls: Vec<Vec<Vec<usize>>> = cs.iter().map(|c| {
                    let mut l = vec![vec![]; c.vars.len()];
                    for (i, f) in c.premises.iter().enumerate() {
                        l[max_slot(f)].push(i);
                    }
                    l
                }).collect();
                let mut fi = vec![false; cs.len()];
                let mut out = vec![];
                loop {
                    let mut changed = false;
                    for (k, c) in cs.iter().enumerate() {
                        out.clear();
                        instances(c, &lvls[k], 0, &mut vec![0; c.vars.len()], &tabs, me, d, &mut out);
                        fi[k] |= !out.is_empty();
                        for &i in &out {
                            changed |= !std::mem::replace(&mut tabs[me].bits[i], true);
                        }
                    }
                    if !changed {
                        break;
                    }
                }
                fired.push(fi);
            }
            Body::Def { vars, f } => {
                let mut env = vec![0u32; vars.len()];
                let mut any = false;
                for i in 0..tabs[me].bits.len() {
                    let mut x = i;
                    for k in (0..p.arity).rev() {
                        env[k] = (x % d) as u32;
                        x /= d;
                    }
                    let h = holds(f, &mut env, &tabs, d);
                    any |= h;
                    tabs[me].bits[i] = h;
                }
                fired.push(vec![any]);
            }
        }
    }
    tabs
}

// ---------------------------------------------------------------- mutants

pub struct Mutant {
    pub what: String,
    /// `Some((pred, ctor))` if the mutant drops a whole constructor
    pub drops: Option<(usize, usize)>,
    pub spec: Spec,
}

impl Spec {
    fn sig(&self, t: usize) -> Vec<char> {
        if t < self.rels.len() {
            return self.rels[t].1.clone();
        }
        let p = &self.preds[t - self.rels.len()];
        match &p.body {
            Body::Ind(cs) => cs[0].concl.iter().map(|s| sort_of(&cs[0].vars[*s])).collect(),
            Body::Def { vars, .. } => vars[..p.arity].iter().map(|v| sort_of(v)).collect(),
        }
    }
    /// Every formula that differs from `f` by one local change.
    fn changes(&self, f: &F, vars: &[String], scope: &[usize], me: usize, neg: bool, out: &mut Vec<(String, F)>) {
        match f {
            F::Atom(t, a) => {
                for i in 0..a.len() {
                    for &s in scope {
                        if s != a[i] && sort_of(&vars[s]) == sort_of(&vars[a[i]]) {
                            let mut b = a.clone();
                            b[i] = s;
                            out.push(("other variable".into(), F::Atom(*t, b)));
                        }
                    }
                    for j in i + 1..a.len() {
                        if a[i] != a[j] && sort_of(&vars[a[i]]) == sort_of(&vars[a[j]]) {
                            let mut b = a.clone();
                            b.swap(i, j);
                            out.push(("swapped columns".into(), F::Atom(*t, b)));
                        }
                    }
                }
                for u in 0..=me {
                    if u != *t && !(u == me && (neg || matches!(self.preds[me - self.rels.len()].body, Body::Def { .. })))
                        && self.sig(u) == self.sig(*t)
                    {
                        out.push(("other relation".into(), F::Atom(u, a.clone())));
                    }
                }
                if *t != me && !neg {
                    out.push(("negated".into(), F::Not(Box::new(f.clone()))));
                }
            }
            F::Not(g) => {
                out.push(("negation removed".into(), (**g).clone()));
                let mut v = vec![];
                self.changes(g, vars, scope, me, true, &mut v);
                out.extend(v.into_iter().map(|(w, h)| (w, F::Not(Box::new(h)))));
            }
            F::And(a, b) | F::Or(a, b) => {
                let and = matches!(f, F::And(..));
                let w = if and { "conjunct dropped" } else { "disjunct dropped" };
                out.push((w.into(), (**a).clone()));
                out.push((w.into(), (**b).clone()));
                let mk = |x: F, y: F| if and { F::And(Box::new(x), Box::new(y)) } else { F::Or(Box::new(x), Box::new(y)) };
                let mut v = vec![];
                self.changes(a, vars, scope, me, neg, &mut v);
                out.extend(v.into_iter().map(|(w, h)| (w, mk(h, (**b).clone()))));
                let mut v = vec![];
                self.changes(b, vars, scope, me, neg, &mut v);
                out.extend(v.into_iter().map(|(w, h)| (w, mk((**a).clone(), h))));
            }
            F::Ex(s, g) => {
                let mut sc = scope.to_vec();
                sc.push(*s);
                let mut v = vec![];
                self.changes(g, vars, &sc, me, neg, &mut v);
                out.extend(v.into_iter().map(|(w, h)| (w, F::Ex(*s, Box::new(h)))));
            }
            F::Neq(..) => {}
        }
    }
    pub fn mutants(&self) -> Vec<Mutant> {
        let mut out = vec![];
        for (k, p) in self.preds.iter().enumerate() {
            let me = self.rels.len() + k;
            match &p.body {
                Body::Def { vars, f } => {
                    let mut v = vec![];
                    self.changes(f, vars, &(0..p.arity).collect::<Vec<_>>(), me, false, &mut v);
                    for (w, g) in v {
                        let what = format!("{}: {w}: {}", p.name, self.show_f(&g, vars));
                        let mut s = self.clone();
                        s.preds[k].body = Body::Def { vars: vars.clone(), f: g };
                        out.push(Mutant { what, drops: None, spec: s });
                    }
                }
                Body::Ind(cs) => for (ci, c) in cs.iter().enumerate() {
                    let mut add = |w: String, drops, edit: &dyn Fn(&mut Vec<Ctor>)| {
                        let mut s = self.clone();
                        let Body::Ind(cs2) = &mut s.preds[k].body else { panic!() };
                        edit(cs2);
                        out.push(Mutant { what: format!("{}.{}: {w}", p.name, c.name), drops, spec: s });
                    };
                    add("rule dropped".into(), Some((k, ci)), &|cs| { cs.remove(ci); });
                    let scope: Vec<usize> = (0..c.vars.len()).collect();
                    for (pi, f) in c.premises.iter().enumerate() {
                        add(format!("premise dropped: {}", self.show_f(f, &c.vars)), None,
                            &|cs| { cs[ci].premises.remove(pi); });
                        let mut v = vec![];
                        self.changes(f, &c.vars, &scope, me, false, &mut v);
                        for (w, g) in v {
                            add(format!("{w}: {} became {}", self.show_f(f, &c.vars), self.show_f(&g, &c.vars)),
                                None, &|cs| cs[ci].premises[pi] = g.clone());
                        }
                    }
                    let mut v = vec![];
                    self.changes(&F::Atom(me, c.concl.clone()), &c.vars, &scope, 0, true, &mut v);
                    for (w, g) in v {
                        if w == "other variable" || w == "swapped columns" {
                            let F::Atom(_, a) = &g else { panic!() };
                            add(format!("conclusion, {w}: {}", self.show_f(&g, &c.vars)), None,
                                &|cs| cs[ci].concl = a.clone());
                        }
                    }
                },
            }
        }
        out
    }
}
