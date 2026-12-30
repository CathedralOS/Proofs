# Riemann and Dirichlet L-functions

**Conditional result.** Lean derives all five pinned statements from two
hypotheses on the same numerical data. For each modulus and prime in the
theorem, suitable data must exist at all sufficiently large scales. Every
admissible choice must satisfy the main inequality. Both remain open,
including the construction relating these data to number fields.

[The combined proof](criterion/Analytic.lean) now supplies both the
[weighted prime number theorem](tauberian/PNT.md) and the
[zero criterion](criterion/zeros/). The [compiled dependency report](criterion/analytic.json)
counts 443 local declarations. Proof bodies reach 29 translated Omega
definitions, including the [character algebra](criterion/characters/),
[residue argument](criterion/zeros/residue.omg) and [Euler factors](reflection/factors/).
Lean supplies the surrounding analysis, including proofs from the pinned
upstream source. The result does not establish RH or GRH unconditionally.

Run `python -B landmarks/riemann/criterion/check.py --analytic` after
[preparing the dependencies](criterion/#reproduce).

[Luke Sernau and collaborators](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
give two editions of a proof based on Levent Alpöge's work. Their
[statements](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Statements.lean)
cover RH in two forms, Dirichlet nonvanishing to the right of the critical line
with the pole exception, and zeros on the line in the open strip for all
characters and for primitive characters. Keep all five targets when comparing
approaches. Start with the [reading guide](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/GUIDE.md).

The [regularity proof](tauberian/) establishes two prerequisites for the
weighted prime number theorem without extra analytic assumptions. The
bounds improve from 13 to 6 on the original scale and from 26 to 12
after the exponential change of variables.

The [character argument](criterion/characters/) establishes the weighted
L-series and its integral transform. A right limit gives a shorter proof
that the regularized mean is real at 1. Counting the transform alongside
both proofs saves [601 local body nodes](criterion/characters/#counting-both-conclusions).

## A smaller target for the proof

The [reflection experiment](reflection/) derives the entire strip
statement from nonvanishing for **primitive** characters with
1/2 < Re s < 1. Descending to the conductor once lets us use the same
bound twice. This premise is equivalent to the pinned half-plane statement
and remains unproved here. The [one-sided reduction](criterion/) connects this target to the two remaining arithmetic obligations, using the weighted prime remainder from the pinned source.

## One strip hypothesis, five endpoints

Assume every Dirichlet L-function zero with 0 < Re s < 1 has Re s = 1/2,
for every character of positive modulus. [The Omega terms](from_strip.omg)
work for arbitrary points, characters and predicates. [Separate callers](challenge.omg)
fix their required conclusions.

| Upstream endpoint | How the proof uses the hypothesis |
| --- | --- |
| `RiemannHypothesis` | `from_strip` uses the zeta boundary lemmas to put a nontrivial zero in the strip. The L-function at modulus one is ζ. |
| `RiemannZetaZerosOnLine` | The same proof has this type by definition. |
| `DirichletLNonvanishingRightOfHalf` | `right_of_half` rules out a zero above 1/2 using the boundary at 1 and the strip hypothesis. |
| `DirichletLZerosOnLine` | This is the input itself. |
| `PrimitiveDirichletLZerosOnLine` | `primitive_strip` restricts the input to primitive characters. The primitivity witness is intentionally unused. |

For `right_of_half`, suppose L(χ, s) = 0 with Re s > 1/2 and **χ ≠ 1 or s ≠ 1**.
Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` rules out
Re s ≥ 1 using that pole exception. The zero now lies in the open strip.
The hypothesis gives Re s = 1/2, a contradiction.

[The checker](check.py) translates the Omega terms into Lean with the
[dependent application translator](../../tools/correspondence/). It replaces
the abstract proof in [FromStrip.lean](FromStrip.lean), keeping the zeta
specialization. [Endpoints.lean](Endpoints.lean) applies the other translated
terms and checks the conjunction against the upstream statement definitions.
The checker supplies those definitions and the translation before this file.

The interpretation sends strict predicates to `Prop`, the contradiction
result `F` to `False`, and the strip bounds to negations of closed inequalities.
Analytic boundary facts are parameters in Omega and Mathlib theorems in Lean.
The translated proofs use no axioms. The concrete conjunction reports
`propext`, `Classical.choice` and `Quot.sound`. The interpretation still needs
human review. The [combined replay](criterion/#replay-the-euler-and-reflection-arguments) covers the Euler factor and reflection steps. The strip specializations and analytic inputs still rely on Lean.

Omega must refuse four argument errors and three well-typed replacements
that only repeat a premise. Lean must reject a switch to 1/3 and the use of
`True` in place of the pole exception.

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
Include transitive Mathlib costs. The [reflection comparison](reflection/comparison.md) measures one conditional implication and the five endpoints together. The [best measured route](reflection/shared.md) treats ζ and Dirichlet characters with the same reflection lemma. These measurements predate the Euler product translation and exclude the earlier analytic inputs. Full-proof savings remain unknown.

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
python -B tools/correspondence/landmarks.py strip
```

The first command checks all five endpoints and the negative controls. The
second checks the Omega → Lean → Omega round trip and the zeta specialization.
