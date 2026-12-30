# Riemann and Dirichlet L-functions

[Replay the upstream argument](conditional/) from the main inequality
through the one-sided bound to the original statements for zeta and
Dirichlet L-functions. The restored Omega proofs supply steps in the
record construction and the reflection of a zeta zero. The analytic
main inequality remains an explicit input.

[See Omega inside the original number fields](construction/record/#use-both-arguments).
The [sphere](construction/record/sphere/) and [prime-pair](construction/record/splitting/)
proofs meet in the construction of admissible records. Lean rechecks
the original existence theorem with all eight saved definitions. The
main inequality is separate.

**Conditional result.** [Criterion.fromWitnesses](inequality/ramification/witnesses/)
reaches all five conclusions from one tower of evaluations. At each
place, a [single pivot](inequality/ramification/exchange/) suffices for
the local determinant bounds. [One pass through the columns](inequality/ramification/sweep/)
finds a maximizing pivot by scoring each candidate at each position.
At each twist and stage, compare the
[first $t$ power traces](inequality/places/metrics/traces/) in dimension
$t$. The lift and the estimates remain open. The
[compiled proof](criterion/reports/witnesses.json) reaches 79 saved
Omega declarations.

[Criterion.fromSelected](inequality/ramification/paired/)
reduces all five conclusions to tower estimates with finite local tests.
At each place, test the two twists chosen there and at the conjugate
place. The same pair handles both sides of the determinant argument.
The lift, auxiliary vectors, Hecke and Rallis identities, signed-column
bounds and weighted minor bounds remain open. The
[local proof](criterion/reports/two-twists.json) reaches 72 saved Omega
declarations among 3,429 declarations.

Starting instead from the [original tower hypotheses](inequality/ramification/tower/),
the [same-statement comparison](inequality/ramification/paired/#same-statement-comparison)
finds 368,379 fewer Lean expression nodes including imports (0.93%).

[Glued rows](inequality/places/comparison/rows/) give the operator bound
and finite integrality step from explicit frame data. For the ordered
product of determinant ratios the loss coefficient drops from 9 to
5.00000012 under these hypotheses. Constructing the frames remains open.

## A proof inside the upstream construction

[The class group replay](construction/record/supply/) supplies an Omega
proof to the original Lean 4.35 construction of admissible records. The
rechecked theorem gives eventual existence for every permitted parameter
choice. It does not prove the analytic estimate on those records.

## Earlier sufficient conditions

[Criterion.fromTower](inequality/ramification/tower/)
reduces all five conclusions to estimates for one family of twisted
evaluations. The evaluation at the base twist fixes the metric used for
both the signed-column bounds and the Hecke determinant comparison.
[Local gauges](inequality/places/metrics/Tower.md) give the probes.
[Finite selection](inequality/ramification/probes/) reduces an infinite
intersection to at most one row per target dimension when the absolute
determinants lie on discrete levels.

The [open inputs](inequality/ramification/tower/#how-the-inputs-fit-together)
include constructing the lift, local gauges, short auxiliary vectors,
operator identities and arithmetic estimates. The [local report](criterion/reports/tower.json)
reaches 73 saved Omega definitions among 3,895 declarations.
The [full graph](criterion/reports/tower-full.json) contains 99,358
declarations and 39,640,649 expression nodes.

[Criterion.fromMinors](inequality/ramification/minors/)
derives the five conclusions from arithmetic estimates for one lift.
For each supported place and a finite family of probes, the existence of
a simultaneous clearing matrix is equivalent to explicit weighted
determinant bounds. [Omega](inequality/ramification/minors/maximal.omg)
proves the cancellation steps in the inverse construction. Lean supplies
Cramer's rule, the valuation arguments and the analytic reduction.

The [local report](criterion/reports/minors.json) reaches 71 saved Omega
definitions among 3,677 declarations. The [full graph](criterion/reports/minors-full.json)
contains 98,639 declarations and 39,217,585 expression nodes.

[Criterion.fromPresentation](inequality/ramification/colength/)
reduces arbitrary finite families to **one matrix per place** on the
pullback basis. The [row operation](inequality/ramification/colength/eliminate.omg)
in its elimination proof is written in Omega.

[Criterion.fromIntegralFrames](inequality/ramification/arithmetic/)
constructs small spanning vectors satisfying the [finite-place gauge](inequality/ramification/gauges/).
For conductor $N$ and $x$ equal to the number of complex places times
the matrix width, [the basis construction](inequality/ramification/short/)
gives an entry bound $4Nx\sqrt{x}$ at every embedding, at most half
the budgeted radius. This measures the size of basis entries separately
from the size of the proof.

[Criterion.fromSource](inequality/ramification/symmetric/FromSource.lean)
derives all five pinned conclusions from one remaining premise. Some
fixed cutoff must work for every admissible record with $\log b ≥ 45$.
The [standard unitary group](inequality/ramification/unitary/) supplies
the rational and finite adelic matrices. [Counting integral vectors](inequality/ramification/grid/)
proves the class set finite, giving a finite-dimensional [space of forms](inequality/ramification/hilbert/).
[Symmetric powers](inequality/ramification/symmetric/) at the chosen complex embeddings
give the unitary action. The analytic and Hecke estimates for this action remain open.
The [conditional proof](criterion/reports/source.json) reaches 66 saved Omega
definitions among 2,724 local Lean declarations. Lean supplies the surrounding
number theory and analysis. Including imports, the [full graph](criterion/reports/source-full.json)
contains 97,526 declarations and 37,776,448 expression nodes.

[Criterion.fromColumns](inequality/ramification/columns/) gives a
second sufficient condition. It tests each projected map on a signed
basis, charging the restricted dimension. The lift, inclusion of the
Gaussian lattice, column inequalities and Hecke estimates remain open.
The [local report](criterion/reports/columns.json) reaches 67 saved
Omega definitions among 2,880 declarations. The [full graph](criterion/reports/columns-full.json)
has 97,687 declarations and 37,969,238 nodes. The two criteria assume
different inputs, so these numbers do not compare proof lengths for
the same theorem.

The [number-field construction](construction/quadratic/) supplies the
integer rings, conjugations, class group, prime splitting and discriminant
bounds. Three reductions narrow the remaining work on the systems.

1. [Two local projections](inequality/isometry/) yield near-isometry.
   Their product is idempotent and self-adjoint. Both [Omega laws](inequality/isometry/product.omg)
   have independent receiver targets.
2. [Local matrices](inequality/divisibility/) give the index bound from
   estimates on the source and the scalar used for normalization.
3. [Determinant heights](inequality/covolume/) give a lower bound for the
   covolume with two loss terms where the earlier proof used three.
   [Retaining the exact completion costs](inequality/remainder/) lowers
   the coefficient of the prime remainder bound from 20 to 18. This
   alternative derivation uses one additional saved Omega definition.
   [Counting at the full dimension](inequality/dimension/) yields 10
   if the dimension charged by the local matrices is at most the
   dimension used in selection.

[The p-adic specialization](inequality/places/) constructs normalized places
over every prime. Its integrality hypotheses concern every permitted twist.
[Factoring the determinants](inequality/places/ratios/) reduces both
height estimates to bounds for individual lifts and critical ratios.
[Comparison operators](inequality/places/comparison/) reduce the single-lift
height bound to estimates on vectors, a clearing cost and the height
of the inverse Hecke ratio. [Keeping the smaller lift cost](inequality/places/comparison/#nine-units-for-the-height)
gives coefficient 2.00001 on these operator inputs.
[Local test forms and three exchanges](inequality/places/hecke/) now
suffice to derive the inverse Hecke bound.
[Adaptive projection weights](inequality/adaptive/) improve the coefficient
to $2+10^{-50}$ on those same Hecke inputs.
[Orbit sums](inequality/ramification/) identify the restricted space
and bound its dimension loss given cyclic charts. [Free translations](inequality/ramification/points/)
construct these charts from a single evaluation basis.

[Short vectors](inequality/short/) span the restricted source given
small generators of the full lattice, stable translations and the lift
and projection estimates. [Stopping the selection earlier](inequality/threshold/)
lowers the conditional coefficient from 10 to 5.00001 with those same
inputs. [Testing two projections together](inequality/weighted/) lowers it
again to 3.00001. The [arithmetic source](inequality/ramification/arithmetic/) supplies
small generators and stable translations. The lift and the local and height estimates
[remain open](inequality/ramification/#remaining-estimates).
Start with the [covolume replay](inequality/covolume/#reproduce), then
[check the seven routes](inequality/short/#replay) and compare their
[local proof costs](inequality/short/#local-proof-costs). Continue with the
[seven operator and translation routes](inequality/ramification/points/#dependency-inventory).

```mermaid
flowchart TD
    F["Quadratic and cyclotomic fields"] --> A["Construct scales and preserve the sum over places"]
    B["Open · local estimates on systems of forms"] --> M["Main inequality on those scales"]
    A --> M
    A --> I["Integer estimate"]
    M --> I
    P["Weighted prime number theorem"] --> I
    I --> O["One-sided prime remainder bound"]
    O --> N["Nonvanishing for primitive characters"]
    Z["Zero criterion"] --> N
    N --> R["Reflect zeros and descend to the conductor"]
    R --> E["Two zeta statements and three Dirichlet statements"]
    classDef pending fill:#ffedce,stroke:#b95c00,color:#512600
    class B pending
```

## Earlier stages

Read [the projection](construction/record/) to see how the sum over places
and the population survive the passage to the [scale estimate](estimate/).
The projection check reaches 791 local declarations across five Lean modules.
Proof bodies reach 33 translated Omega definitions. Lean supplies the
surrounding analysis, including the [weighted prime number theorem](tauberian/PNT.md),
[zero criterion](criterion/zeros/) and arguments from the pinned source.

For a shorter run, start with the [system bounds on projected data](criterion/Systems.lean).
The [compiled report](criterion/reports/systems.json) for this stage covers
654 local declarations and 32 translated Omega definitions. These include
[character algebra](criterion/characters/), [residue cancellation](criterion/zeros/residue.omg)
and [finite Euler products](reflection/factors/).

After [preparing the dependencies](criterion/#reproduce), use the first
command for projected data or the second to include the full record.

```sh
python -B landmarks/riemann/criterion/check.py --systems
python -B landmarks/riemann/construction/check_projection.py --systems
```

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

The [moment argument](criterion/#from-moments-to-all-five-statements)
derives the selection bound from estimates on a finite group action.
It reaches 34 saved Omega definitions among 843 local Lean declarations
and improves the error coefficient from 45 to 20 under those assumptions.

## Replay from Psi

Follow the [number-field setup](construction/quadratic/#reproduce), then run
`python -B landmarks/riemann/criterion/saved.py --quadratic --check`.
The [replay guide](criterion/#replay-every-translated-definition)
explains how the receiver checks the saved definitions and how Lean
verifies their use. The [compression experiment](criterion/#how-much-does-inlining-save)
also measures the effect of expanding three private helpers.

## A smaller target for the proof

The [reflection experiment](reflection/) derives the entire strip
statement from nonvanishing for **primitive** characters with
1/2 < Re s < 1. Descending to the conductor once lets us use the same
bound twice. This premise is equivalent to the pinned half-plane statement
and remains unproved here. The [one-sided reduction](criterion/) connects this target to the arithmetic inputs, using the weighted prime remainder from the pinned source.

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

[Two proofs of the same Schur uniqueness statement](inequality/ramification/schur/reference/#same-statement-two-proofs)
illustrate the cost of carrying an explicit Gram calculation. The counts
cover one Lean challenge, with no inference about full-proof savings.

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
