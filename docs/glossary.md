# Glossary

The words that come up again and again, in the sense in which this project uses them.

## Borrow checking

| | |
|---|---|
| **loan** | What a `&x` or `&mut x` makes: `x` is lent out. As long as somebody can still use the loan, some accesses to `x` are forbidden |
| **lifetime**, **region**, **origin** | Three names for the same thing. Rust programmers say lifetime (`'a`), rustc says region, and Polonius says origin. For Polonius it is a set of loans: those that a reference with this lifetime may come from |
| **universal region** | A lifetime that belongs to the caller: `'static`, those in the signature, and in a closure those of the function around it. It matters everywhere in the function |
| **`'a: 'b`** | "`'a` outlives `'b`": every loan in `'a` is also in `'b`. In the facts and rules this is a *subset* |
| **point**, **location** | A place in the control flow graph of a function. Each statement has two points: just before it takes effect, and when it does |
| **live** | A variable is live at a point if its value may still be used afterwards. A lifetime *matters* (is live) there if a live variable has it in its type |
| **scope of a loan** | The points at which the loan can still be used |
| **kill** | An assignment to `p` ends the loans of `*p`, because `*p` is something else from then on: `p = next` |
| **invalidate** | An access that a loan forbids: writing to `x`, moving or dropping it while `&x` is in use |
| **loan error** | A loan is invalidated at a point where it can still be used |
| **subset error**, **undeclared relation** | The function needs `'a: 'b` for two lifetimes of its signature, but does not declare it |
| **move error** | A variable is used after its value was moved away. The rules of Polonius have this, too, but rustc uses a check of its own for it |
| **two-phase borrow** | In `v.push(v.len())`, `v` is first only reserved, and borrowed for real when `push` begins |
| **MIR** | rustc's form of a function after type checking: a graph of simple instructions. Borrow checking works on this |

## Polonius

| | |
|---|---|
| **NLL**, **the default borrow checker** | "Non-lexical lifetimes", the borrow checker that Rust uses since 2018. For it, a relation between lifetimes holds everywhere in a function or nowhere |
| **Polonius** | The more precise rules, which follow loans from point to point |
| **official rules**, **legacy** | The original rules of Polonius, as the crate `polonius-engine` computes them. rustc uses it with `-Zpolonius=legacy` |
| **next**, **alpha** | The rules of `-Zpolonius=next`, also called Polonius alpha: the version that the Rust project plans to finish |
| **facts** | What rustc writes down about a function for the engine: tables like `loan_issued_at` with numbers for lifetimes, loans and points |
| **`Naive`, `DatafrogOpt`, `Hybrid`** | Three algorithms of the official engine that should give the same answers. `Naive` is the plainest one and the measure for this project; rustc uses `Hybrid` |

## This project

| | |
|---|---|
| **`vp-rustc`** | Rust 1.101.0 with the verified checker inside |
| **outline** | A short description of a function, together with a proposed answer: where each lifetime matters, and where each loan can be used |
| **quick check** | The proved program `accept`. It verifies an outline. "Yes" means that there are no errors; "no" means that it does not know |
| **exact checker** | The proved programs `check` and `checkBoth`. They find exactly the errors that the rules define |
| **suspect** | What may be an error according to the quick check, for example an access that seems to be in conflict with a loan. The exact checker decides about it |
| **excerpt** | A few statements around a suspect. An error that the exact checker finds there is an error of the function |
| **compact facts** | Facts in which a relation that holds everywhere is one row and not one for each point |
| **condition** | A relation between lifetimes that a closure needs, and that the function around it has to prove |
| **both ways** | A test build, `vp-rustc-compare`, does everything twice: in the fast way and in the usual one of rustc. The results have to be the same |
| **core language** | The part of Rust that `safety-proof` is about, defined in `Lang.lean` |
| **go wrong** | What a program of the core language never does if the theorem applies: use freed memory, follow a dangling reference, use a variable without a value, look into the wrong variant of an enum, or do something that makes no sense |
| **black box** | A type that a function treats as unknown, such as a type parameter or a `Vec`. The theorem holds whatever is put in its place, if that is in the core language, too |
| **instance** | A function with real types and functions in place of its black boxes |
| **audit** | The script that checks a whole proof again from nothing. There is one for each of the two proofs |

## Lean

| | |
|---|---|
| **Lean 4** | A programming language and proof checker. A theorem is a statement that Lean has checked down to its basic rules |
| **kernel** | The small part of Lean that checks each proof. Mistakes elsewhere in Lean cannot make a false theorem true |
| **`sorry`** | A gap in a proof. The audit makes sure that there is none |
| **axiom** | Something that is assumed without a proof. The proofs here use only Lean's three standard axioms: `propext`, `Classical.choice` and `Quot.sound` |
| **`leanchecker`** | A program that comes with Lean and checks finished proofs once more, independently of how they were made |
