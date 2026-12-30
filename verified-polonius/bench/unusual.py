"""Makes the programs of unusual.sh, compiles them with two compilers and prints how much work each one is.

unusual.py RUSTC VP_RUSTC [PROGRAM...]
"""
import concurrent.futures
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

PROGRAMS = {}


def program(name, *parts):
    PROGRAMS[name] = "#![allow(warnings)]\n" + "".join(parts)


def repeat(count, line):
    return "".join(line(i) for i in range(count))


def commas(count, item):
    return ",".join(item(i) for i in range(count))


# ----- references that depend on others -----
program("chain", "pub fn f(s: &String) -> usize {\n let x0 = s;\n let x1 = &**x0;\n",
        repeat(1498, lambda i: f" let x{i + 2}: &str = &x{i + 1}[0..];\n"), " x1499.len()\n}\n")
program("list", "pub struct L { next: Option<Box<L>>, v: u32 }\n",
        "pub fn f(l: &mut L) -> u32 {\n let mut p = l; let mut t = 0;\n",
        repeat(700, lambda i: " p = match &mut p.next { Some(n) => n, None => return t }; "
                              f"p.v += {i}; t += p.v;\n"), " t\n}\n")
program("split", "pub fn f(mut s: &str) -> Option<Vec<&str>> {\n let mut o = vec![];\n",
        repeat(600, lambda i: " let (a, b) = s.split_once(',')?; o.push(a); s = b;\n"), " Some(o)\n}\n")
program("parents", "pub struct C<'a> { p: Option<&'a C<'a>>, n: &'a str }\n",
        "pub fn f(s: &str) -> usize {\n let c0 = C { p: None, n: s };\n",
        repeat(500, lambda i: f" let c{i + 1} = C {{ p: Some(&c{i}), n: &s[{i}..] }};\n"), " c500.n.len()\n}\n")
program("assign", "pub fn f(a: &[String]) -> usize {\n let mut r = &a[0]; let mut t = 0;\n",
        repeat(2000, lambda i: f" t += r.len(); r = &a[{i}];\n"), " t + r.len()\n}\n")
program("assign_mut", "pub fn f(a: &mut [String], c: &[bool]) -> usize {\n",
        " let mut x = String::new(); let mut r = &mut x; let mut t = 0;\n",
        repeat(900, lambda i: f" let mut y{i} = String::new(); if c[{i}] {{ r = &mut y{i}; }} "
                              "r.push('a'); t += r.len();\n"), " t\n}\n")
program("wrappers", "fn first<'a>(x: &'a [u32]) -> impl Iterator<Item = u32> + 'a { x.iter().copied() }\n",
        "fn more<'a, 'b, I: Iterator<Item = u32> + 'a>(x: I, y: &'b str) -> ",
        "impl Iterator<Item = u32> + use<'a, 'b, I> { let n = y.len(); x.map(move |x| x + n as u32) }\n",
        "pub fn f(all: &[u32], name: String) {\n let i0 = first(all);\n",
        repeat(1000, lambda i: f" let i{i + 1} = Box::new(more(i{i}, &name)) as "
                               "Box<dyn Iterator<Item = u32> + '_>;\n"), ' println!("{}", i1000.count());\n}\n')
program("displays", "use std::fmt::Display;\n",
        "fn text<'a, 'b>(x: &'a u32, y: &'b str) -> impl Display + 'a + use<'a, 'b> { let _ = y; x }\n",
        "pub fn f(all: &[u32], name: String) {\n",
        repeat(1000, lambda i: f' let a{i} = text(&all[{i}], &name);\n println!("{{a{i}}}");\n'), "}\n")

# ----- many borrows at the same time -----
program("alive", "pub fn f(a: &[String]) -> usize {\n", repeat(1500, lambda i: f" let r{i} = &a[{i}];\n"),
        " let mut t = 0;\n", repeat(1500, lambda i: f" t += r{i}.len();\n"), " t\n}\n")
program("locals", "pub fn f() -> usize {\n",
        repeat(1200, lambda i: f" let mut a{i} = {i}usize; let r{i} = &mut a{i};\n"),
        " let mut t = 0;\n", repeat(1200, lambda i: f" *r{i} += 1; t += *r{i};\n"), " t\n}\n")
program("refs", "pub fn f<'a>(a: &'a [String], out: &mut Vec<&'a str>) {\n",
        repeat(1500, lambda i: f" let r{i} = a[{i}].as_str(); out.push(r{i});\n"), "}\n")
program("vec_of_refs", "pub fn f() -> usize {\n let mut refs: Vec<&mut String> = vec![];\n",
        repeat(600, lambda i: f" let mut a{i} = String::new();\n"),
        repeat(600, lambda i: f" refs.push(&mut a{i});\n"), " refs.len()\n}\n")
program("destructors", "pub struct D<'a>(&'a str); impl<'a> Drop for D<'a> { fn drop(&mut self) {} }\n",
        "pub fn f(a: &[String]) {\n", repeat(500, lambda i: f" let d{i} = D(&a[{i}]);\n"), "}\n")
program("lifetimes", "pub struct S<", commas(60, lambda i: f"'a{i}"), ">(", commas(60, lambda i: f"&'a{i} u32"),
        ");\npub fn f<", commas(60, lambda i: f"'a{i}"), ">(s: &S<", commas(60, lambda i: f"'a{i}"),
        ">, c: bool) -> u32 {\n let mut t = 0;\n",
        repeat(120, lambda j: f" let r{j} = S(" + commas(60, lambda i: f"s.{i}")
                              + f"); if c {{ t += r{j}.{j % 60}; }}\n"), " t\n}\n")

# ----- a new borrow in each line -----
program("two_phase", "pub fn f(v: &mut Vec<usize>) {\n", repeat(3000, lambda i: f" v.push(v.len() + {i});\n"), "}\n")
program("self_calls", "pub struct S { v: Vec<u32>, n: u32 }\nimpl S { ",
        "fn a(&mut self, x: u32) -> u32 { self.v.push(x); self.n } fn b(&self) -> &[u32] { &self.v }\n",
        " pub fn f(&mut self) -> u32 { let mut t = 0;\n",
        repeat(1500, lambda i: f"  t += self.a({i}); t += self.b().len() as u32; self.n += t;\n"), "  t }\n}\n")
program("format", "pub fn f(s: &str, k: u32) -> String {\n let mut o = String::new();\n",
        repeat(1200, lambda i: f' o.push_str(&format!("{{}} {{:?}} {i}", s, k));\n'), " o\n}\n")
program("write", "use std::fmt::Write;\npub fn f(w: &mut dyn Write, x: &[u32]) -> std::fmt::Result {\n",
        repeat(700, lambda i: f' write!(w, "{i} {{}} {{}}", x[{i}], x.len())?;\n'), " Ok(())\n}\n")
program("hash_map", "use std::collections::HashMap;\npub fn f() -> HashMap<&'static str, u32> {\n",
        " let mut m = HashMap::new();\n", repeat(2500, lambda i: f' m.insert("k{i}", {i});\n'), " m\n}\n")
program("arithmetic", "pub fn f(a: &mut [u64; 64]) {\n",
        repeat(4000, lambda i: f" a[{i % 64}] = a[{i * 7 % 64}].wrapping_add(a[{(i * 13 + 5) % 64}]) ^ {i};\n"), "}\n")
program("const_fn", "pub const fn f(mut x: u64) -> u64 {\n",
        repeat(6000, lambda i: f" x = x.wrapping_mul({i + 3}) ^ (x >> {i % 60});\n"), " x\n}\n")
program("builder", "#[derive(Default)] pub struct B { v: Vec<String> }\n",
        "impl B { pub fn add(mut self, s: &str) -> B { self.v.push(s.to_string()); self } }\n",
        "pub fn f() -> B {\n B::default()\n", repeat(1500, lambda i: f'  .add("x{i}")\n'), "}\n")
program("builder_ref", "#[derive(Default)] pub struct B { v: Vec<String> }\n",
        "impl B { pub fn add(&mut self, s: &str) -> &mut B { self.v.push(s.to_string()); self } }\n",
        "pub fn f(b: &mut B) {\n b\n", repeat(1500, lambda i: f'  .add("x{i}")\n'), ";}\n")
program("vecs", "pub fn f() -> Vec<(String, Vec<u32>)> {\n vec![\n",
        repeat(1500, lambda i: f'  ("a{i}".to_string(), vec![{i}, {i + 1}]),\n'), " ]\n}\n")

# ----- many branches and early ends -----
program("match", "pub fn f(k: u32, v: &mut Vec<String>) -> &str {\n match k {\n",
        repeat(1500, lambda i: f"  {i} => {{ let s = &mut v[{i}]; s.push('a'); let t = &v[{i}]; t.as_str() }}\n"),
        "  _ => \"\"\n }\n}\n")
program("fields", "pub struct S {", commas(700, lambda i: f"f{i}: String"),
        "}\nimpl S {\n pub fn get(&mut self, k: u32) -> &mut String {\n  match k {\n",
        repeat(700, lambda i: f"   {i} => {{ self.f{i * 7 % 700}.push('a'); &mut self.f{i} }}\n"),
        "   _ => &mut self.f0\n  }\n }\n}\n")
program("texts", "pub fn f(k: u32) -> &'static str {\n match k {\n",
        repeat(5000, lambda i: f'  {i} => "s{i}",\n'), '  _ => ""\n }\n}\n')
program("states", "pub fn f(s: &mut Vec<u8>, mut k: u32) -> &mut u8 {\n loop {\n  match k {\n",
        repeat(700, lambda i: f"   {i} => {{ let n = s.len(); if let Some(b) = s.get_mut({i}) {{ "
                              f"if *b == 0 {{ *b = 1; k = {i * 3 % 700}; }} }} s.push(n as u8); k += 1; }}\n"),
        "   _ => { return s.last_mut().unwrap(); }\n  }\n }\n}\n")
program("early_return", "pub fn f(m: &mut std::collections::HashMap<u32, String>) -> &mut String {\n",
        repeat(300, lambda i: f" if m.contains_key(&{i}) {{ return m.get_mut(&{i}).unwrap(); }}\n"
                              f" m.insert({i}, String::new());\n"), " m.get_mut(&0).unwrap()\n}\n")
program("strings", "pub fn f(c: &[bool]) -> usize {\n",
        repeat(600, lambda i: f" let s{i} = String::new(); if c[{i}] {{ return {i}; }}\n"), " 0\n}\n")
program("results", "pub fn g(s: &str) -> Result<String, std::io::Error> { Ok(s.into()) }\n",
        "pub fn f(s: &str) -> Result<usize, std::io::Error> {\n let mut t = 0;\n",
        repeat(500, lambda i: f" let r{i} = g(s)?; t += r{i}.len();\n"), " Ok(t)\n}\n")
program("parser", "pub struct P<'a> { s: &'a [u8] }\n",
        "impl<'a> P<'a> { fn n(&mut self) -> Result<&'a [u8], ()> { Err(()) }\n",
        " pub fn f(&mut self) -> Result<Vec<&'a [u8]>, ()> { let mut v = Vec::new();\n",
        repeat(500, lambda i: "  v.push(self.n()?);\n"), "  Ok(v) }\n}\n")
program("moves", "pub fn g(_: String) {}\npub fn f(c: &[bool]) {\n",
        repeat(700, lambda i: f" let s{i} = String::new(); let r{i} = &s{i}; "
                              f"if c[{i}] {{ let _ = r{i}.len(); g(s{i}); }}\n"), "}\n")
program("boxes", "pub fn f(c: &[bool]) -> Vec<Box<dyn Fn() -> u32>> {\n let mut out = vec![];\n",
        repeat(600, lambda i: f" let b{i}: Box<dyn Fn() -> u32> = Box::new(move || {i}); "
                              f"if c[{i}] {{ out.push(b{i}); }}\n"), " out\n}\n")

# ----- loops -----
program("loops", "pub fn f(m: &mut Vec<Vec<u32>>) -> u32 {\n let mut best = &m[0][0]; let mut t = 0;\n",
        repeat(300, lambda i: " for r in m.iter() { for x in r { if x > best { best = x; } t += *best; } }\n"),
        " t\n}\n")
program("while_let", "pub fn f(v: &mut Vec<Vec<u32>>) {\n",
        repeat(400, lambda i: f" while let Some(x) = v.iter_mut().find(|x| x.len() == {i}) {{ x.push({i}); "
                              "if x.len() > 7 { continue; } v.pop(); }\n"), "}\n")
program("nested", "pub fn f(v: &mut Vec<u32>) -> u32 {\n",
        repeat(110, lambda i: " " * (i % 40) + f"if let Some(x{i}) = v.iter_mut().find(|x| **x == {i}) "
                              f"{{ *x{i} += 1;\n"), "}" * 110, "\n 0\n}\n")

# ----- closures and async -----
program("closures", "pub fn f(v: &mut Vec<u32>) -> u32 {\n let mut a = 1;\n",
        repeat(500, lambda i: f" let mut c{i} = |x: u32| {{ a += x; v.push(x); a }}; c{i}({i});\n"), " a\n}\n")
program("iterators", "pub fn f(v: &[Vec<u32>]) -> u32 {\n let mut t = 0;\n",
        repeat(250, lambda i: f" t += v.iter().map(|x| x.iter().filter(|y| **y > {i}).count() as u32 + t)"
                              ".sum::<u32>();\n"), " t\n}\n")
program("async", "async fn g(x: &mut u32) -> &mut u32 { x }\n",
        "pub async fn f(v: &mut Vec<u32>) -> u32 {\n let mut a = 1;\n",
        repeat(400, lambda i: f" let r{i} = g(&mut a).await; *r{i} += v[{i}];\n"), " a\n}\n")
program("async_self", "pub struct S { v: Vec<u32> }\nimpl S { ",
        "async fn g(&mut self, k: u32) -> Result<&mut u32, String> { ",
        "self.v.get_mut(k as usize).ok_or(String::new()) }\n",
        " pub async fn f(&mut self) -> Result<u32, String> { let mut t = 0;\n",
        repeat(300, lambda i: f"  let r = self.g({i}).await?; *r += 1; t += *r;\n"), "  Ok(t) }\n}\n")

# ----- many functions, large types and tables -----
program("functions", "pub struct P<'a> { a: &'a mut Vec<String>, b: &'a str }\n",
        repeat(3000, lambda i: f"pub fn f{i}<'a>(p: &'a mut P<'_>, k: usize) -> Option<&'a String> {{ "
                               "let v = &mut *p.a; if v.len() > k { v.push(p.b.to_string()); return v.get(k); } "
                               f"v.iter().find(|s| s.len() == k + {i}) }}\n"))
program("generic", repeat(1500, lambda i: f"pub fn f{i}<'a, T: Iterator<Item = &'a U> + 'a, "
                                          "U: Clone + PartialOrd + 'a>(mut t: T) -> Option<U> where T: Clone { "
                                          "let mut m = t.clone().next()?; for x in t { if x > m { m = x; } } "
                                          "Some(m.clone()) }\n"))
program("generic_refs", repeat(1200, lambda i: f"pub fn f{i}<'a, 'b, T: AsRef<str> + ?Sized>(a: &'a T, "
                                               "b: &'b mut Vec<&'a str>) -> &'b mut Vec<&'a str> { "
                                               f"b.push(a.as_ref()); if b.len() > {i} {{ b.clear(); }} b }}\n"))
program("impl_trait", repeat(1000, lambda i: f"pub fn f{i}<'a>(p: &'a [u32], q: &'a mut Vec<u32>) -> "
                                             f"impl Iterator<Item = u32> + use<'a> {{ q.push({i}); "
                                             f"p.iter().map(|x| x + {i}).filter(|x| x % 2 == 0) }}\n"
                                             f"pub fn g{i}(p: &[u32]) -> u32 {{ let mut q = vec![]; "
                                             f"let r = f{i}(p, &mut q).sum(); q.push(r); r }}\n"))
program("enum", "#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)] pub enum E {",
        commas(400, lambda i: f"V{i}(String, u32)"), "}\nimpl E { pub fn name(&self) -> &str { match self {",
        repeat(400, lambda i: f"E::V{i}(s, _) => s,"), "} } pub fn name_mut(&mut self) -> &mut String { match self {",
        repeat(400, lambda i: f"E::V{i}(s, _) => s,"), "} } }\n")
program("struct", "#[derive(Debug, Clone, PartialEq, Default)] pub struct S {",
        commas(500, lambda i: f"pub f{i}: Vec<String>"), "}\n")
program("table", "pub static T: &[(&str, &[u32], Option<&str>)] = &[\n",
        repeat(12000, lambda i: f' ("a{i}", &[{i}, {i + 1}, {i + 2}], Some("b{i}")),\n'), "];\n")

# The mistake: two mutable borrows at the same time, at the beginning of one function.
MISTAKE = " let mut zz = 1u32; let e1 = &mut zz; let e2 = &mut zz; *e1 += 1; "
WHERE = {"functions": "fn f1000<", "generic": "fn f0<", "generic_refs": "fn f1000<", "impl_trait": "fn g100(",
         "fields": "fn get(", "enum": "fn name_mut(", "refs": "fn f<", "lifetimes": "fn f<",
         "struct": None, "table": None}


def with_mistake(name):
    start = WHERE.get(name, "fn f(")
    if start is None:
        return None
    text = PROGRAMS[name]
    body = text.index(" {", text.index(start)) + 2
    return text[:body] + MISTAKE + text[body:]


def work(compiler, file, folder, perf):
    """Millions of instructions, or milliseconds of processor time. And: was the program accepted?"""
    command = [compiler, str(file), "--edition", "2021", "--crate-type", "lib", "--emit=metadata",
               "--out-dir", str(folder)]
    if perf:
        count = folder / (file.stem + ".count")
        done = subprocess.run([perf, "stat", "-x", ";", "-o", count, "-e", "instructions:u", *command],
                              capture_output=True, text=True, timeout=600)
        line = next(line for line in count.read_text().splitlines() if "instructions" in line)
        amount = int(line.split(";")[0]) / 1e6
    else:
        amounts = []
        for _ in range(5):  # the fastest of five
            with open(folder / (file.stem + ".log"), "w+") as log:
                done = subprocess.Popen(command, stdout=log, stderr=log)
                _, status, usage = os.wait4(done.pid, 0)
                done.returncode = os.waitstatus_to_exitcode(status)
                amounts.append((usage.ru_utime + usage.ru_stime) * 1000)
        amount = min(amounts)
    if done.returncode not in (0, 1):
        sys.exit(f"{compiler} crashed on {file.name}")
    return amount, done.returncode == 0


def main():
    compilers, names = sys.argv[1:3], sys.argv[3:] or list(PROGRAMS)
    perf = os.environ.get("PERF") or shutil.which("perf")
    unit = "million instructions" if perf else "milliseconds"
    print(f"{unit:22}{'as it is':>26}{'with one mistake':>38}")
    print(f"{'':16}{'rustc':>12}{'vp-rustc':>12}{'':>12}{'rustc':>14}{'vp-rustc':>12}")
    ratios = {True: [], False: []}
    with tempfile.TemporaryDirectory() as folder, \
            concurrent.futures.ThreadPoolExecutor(max(1, (os.cpu_count() or 4) // 4)) as pool:
        jobs = {}
        for name in names:
            for right, text in ((True, PROGRAMS[name]), (False, with_mistake(name))):
                for which, compiler in enumerate(compilers):
                    if text is not None:
                        place = pathlib.Path(folder, f"{name}-{right}-{which}")
                        place.mkdir()
                        (place / f"{name}.rs").write_text(text)
                        jobs[name, right, which] = pool.submit(work, compiler, place / f"{name}.rs", place, perf)
        for name in names:
            line = f"{name:16}"
            for right in (True, False):
                if (name, right, 0) not in jobs:
                    continue
                (first, ok_first), (second, ok_second) = (jobs[name, right, which].result() for which in (0, 1))
                if ok_first != right or ok_second != right:
                    sys.exit(f"{name}: {'rejected' if right else 'accepted'}, which is wrong")
                ratios[right].append(second / first)
                line += f"{first:12.0f}{second:12.0f}{second / first:8.3f}" + ("      " if right else "")
            print(line, flush=True)
    for right, title in ((True, "as they are"), (False, "with one mistake")):
        found = sorted(ratios[right])
        if found:
            print(f"{title}: {len(found)} programs, vp-rustc needs {found[0]:.3f} to {found[-1]:.3f} of the work of "
                  f"rustc, median {found[len(found) // 2]:.3f}, more than rustc for {sum(r > 1 for r in found)}")


if __name__ == "__main__":
    main()
