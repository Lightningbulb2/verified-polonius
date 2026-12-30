# How this came about

The question at the beginning was whether one can build a borrow checker for Rust that is mathematically verified *and* much
faster. "Faster" meant faster than the official engine of Polonius, which can take minutes for one function. The work was done
by Claude, an AI model, often in several sessions at the same time, from 25 to 29 December 2026.

## The ideas behind it

**Most questions have a cheap answer that is good enough.** The official engine computes everything that follows from the
rules, for each lifetime at each place. Hardly any of that is ever needed. The exact checker first asks coarser questions that
can only err on the safe side. These settle most loans, and only the rest is decided exactly. That alone made it about 200
times as fast as the engine.

**Verifying is easier than computing.** Then the checker was so fast that it hardly mattered any more. What took time was
writing down the facts for it. But rustc already knows an answer before Polonius starts: that of the default borrow checker,
which is nearly always enough. So rustc now writes down that answer, and the quick check verifies it. It settles nearly all
functions, and for the others most of their loans.

**Replace one step, keep the rest.** `vp-rustc` is the released compiler with one of its queries replaced. So it needs a minute
to build, its messages are those of rustc, and what it prints can be compared with the released compiler, line by line.

**Let the two checks share the work.** Even in a function with a mistake, nearly everything is fine. The quick check proves that,
and says where the mistake may be. The exact checker then only looks at a few statements around this place. So one mistake among
thousands of borrows costs nearly nothing.

**Look for the worst case.** A sum over many packages hides the few that take longer. So each package was measured by itself,
and so were programs made to be as bad as possible: functions with thousands of borrows, loops in loops, and long chains of
constraints, each with and without a mistake.

**A test has to be able to fail.** Every test was also tried on versions that were broken on purpose: 125 of the checker, 491
of the rules, 35 of the facts in the safety proof, and 11 of its model of the machine. A test that notices none of them is
worth nothing.
