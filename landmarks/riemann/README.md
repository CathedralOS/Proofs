# Riemann and Dirichlet L-functions

**Status** — Omega checks an abstract strip reduction. Lean checks a concrete
interpretation conditional on the all-character strip theorem. Proofs of the
five endpoints in Omega remain open. These checks do not build the upstream proof.

[Luke Sernau and collaborators](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
give two editions of a proof based on Levent Alpöge's work. Their
[statements](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Statements.lean)
cover RH in two forms, Dirichlet nonvanishing to the right of the critical line
with the pole exception, and zeros on the line in the open strip for all
characters and for primitive characters. Keep all five targets when comparing
approaches. Start with the [reading guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md).

## One argument to share

A nontrivial zeta zero must belong to the open critical strip. The
L-function of the character of modulus one is ζ. So once the all-character
strip theorem is proved, specializing it there also proves RH. This avoids
a second functional-equation argument in the joint proof.

[The Omega term](from_strip.omg) works for arbitrary points, characters and
predicates. Its [caller](challenge.omg) fixes the implication separately.
[The Lean proof](FromStrip.lean) interprets the same argument in `Prop` and
then specializes it to complex numbers and characters paired with their
positive moduli. The following correspondence needs human review.

| Omega input | Lean interpretation |
| --- | --- |
| `F` | False |
| `left` | Nonpositive real part forces a zeta zero to be trivial |
| `right` | ζ has no zero with real part ≥ 1 |
| `specialize` | A zeta zero is a zero of the L-function at modulus one |
| `strip` | Any character's L-function zero with 0 < Re s < 1 has Re s = 1/2 |

All four laws are parameters in Omega. Mathlib supplies the first three
in Lean. The fourth is the outstanding GRH premise. There is no automated
translation, Psi replay or Omega proof of the analytic inputs here.

[The check](check.py) tests both conditional zeta conclusions against the
pinned upstream definitions. Lean's abstract proof uses no axioms. Its
specialization uses `propext`, `Classical.choice`, and `Quot.sound`. Lean
must reject a switch to 1/3. Omega must reject skipping specialization,
using the wrong boundary, and substituting a well-typed proof that only
repeats the zero premise.

The experiment uses **Proofs' Lean 4.36.0 and Mathlib pin**. Upstream uses
Lean 4.35.0 and Mathlib `56a00585`. The left boundary lemma is available in
the newer Mathlib. Count its dependencies in any future size comparison.

## Source baseline

| Edition | Modules | Bytes | Lines | Local import edges | Longest chain |
| --- | ---: | ---: | ---: | ---: | ---: |
| Readable | 803 | 30,050,271 | 477,124 | 1,733 | 54 |
| Compact | 794 | 7,420,187 | 112,827 | 1,398 | 55 |

[baseline.py](baseline.py) reads both pinned Git trees and checks that
`Statements.lean` agrees byte for byte. Every local module is reachable from
`Main` in each edition. The scanner uses the one-import-per-line convention
of these sources. Counts include comments and blank lines in `src/**/*.lean`.
Chain lengths count modules. [Section totals](baseline.json) separate
background library, new argument and endpoints.

The compact edition uses about a quarter of the source bytes, yet its
longest import chain grows by one. To claim a mathematical simplification,
compare reachable declaration bodies, axiom closure, exported proof bytes,
check time and peak memory for identical endpoints on one frozen toolchain.
Include transitive Mathlib costs. No such savings have been established here.

## Reproduce

From the Proofs root, fetch the external source once into an empty directory.
The source measurements require only Git and Python 3.9 or later.

```sh
repo=.out/upstream/grh-lean
git init "$repo"
git -C "$repo" fetch --depth=1 https://github.com/lsernau/grh-lean.git 72fead102f663d5c7a407964a13dc0cf9d977207
git -C "$repo" checkout --detach FETCH_HEAD
python -B -m unittest discover -s landmarks/riemann
python -B landmarks/riemann/baseline.py --check
```

With the repository's Rust, mbx and Lean prerequisites on PATH, run both
proof checks. The checker prepares the pinned compiler and required Mathlib
imports using the repository verifier.

```sh
python -B landmarks/riemann/check.py
```
