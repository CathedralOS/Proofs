# Three-dimensional Poincaré

[Reductions.lean](Reductions.lean) checks the smooth-to-topological and
topological-to-MathDB implications with the [Proofs mathlib revision](../../mathlib-revision).
[The sphere check](sphere.py) supplies simple connectivity of the standard
three-sphere in Lean. Smoothing, smooth Poincaré and compactness of a
homotopy sphere remain inputs. Both reductions and the sphere proof report
`propext`, `Classical.choice` and `Quot.sound`.

## A transported step in the proof for S³

The [MathDB sphere argument](https://github.com/liao9yuan/differential-geometry-mathdb/blob/9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568/DifferentialGeometry/Topology/Sphere/SphereSimplyConnected.lean#L343)
deforms a loop into pieces contained in finitely many linear spans.
Choose a point outside every span. If the new loop reached this point,
equality would transport membership in one span to the excluded point.
The loop therefore lies in a punctured sphere, where it contracts.

[avoid.omg](avoid.omg) proves the membership step for arbitrary paths and
indexed families. The [runner](sphere.py) translates the proof to Lean,
translates it back with the same signature, checks both Omega forms and
requires Omega to refuse a version that drops equality transport. It then
replaces that step in a temporary copy of the pinned sphere proof and updates
one deprecated Mathlib name. Lean checks the combined argument and its
application to the MathDB reduction. The translated lemma reports no axioms.
The surrounding geometry still comes from the upstream Lean project.

Compactness needs a separate argument. The adapter's
[positive-dimension proof](https://github.com/liao9yuan/differential-geometry-mathdb/blob/9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568/DifferentialGeometry/Topology/Homology/Local/Noncompact.lean#L108)
compares vanishing top homology of noncompact manifolds with nonvanishing
top homology of the sphere. Its source imports reach 36 project modules,
including seven upstream Mathlib compatibility modules.

## Composition at the smooth endpoint

The [last map of the smooth proof](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Skeleton/PoincareEndgame.lean#L110)
composes a diffeomorphism with the inverse of a sphere lift. The topological
proof then takes the underlying homeomorphism.

[Omega](composition.omg) checks three laws for arbitrary maps between
types in independent universes. The [Lean interpretation](Composition.lean)
uses `Prop` for Omega's strict predicates.

- `compose_left` transports a predicate through two round trips. For
  `f : A → B`, `g : B → C` with inverse maps `p`, `q`, start at
  `p(q(g(f(x))))`. Test the inner round trip with the predicate pulled
  back along `p`, then apply the outer law to reach `x`.
- `compose_right` exchanges both pairs and their order. Lean takes the
  test function to be the identity and the predicate to be equality
  with the starting point. This recovers the two inverse equalities.
- `continuous_comp` composes stability under pullback. Interpreting tests as
  membership predicates and stability as preservation of openness proves
  continuity by the inverse-image criterion.

Lean builds a homeomorphism using these laws in both directions. Its
`finish` theorem checks definitional equality with
`(f.trans lift.symm).toHomeomorph`. The three Lean map laws report no
axioms, `assemble` reports `Quot.sound`, and `finish` reports the same
three axioms as the reductions. The [automatic correspondence check](../../tools/correspondence/landmarks.py)
also replaces the three hand-written Lean map proofs with their translated
Omega terms and repeats the assembly and equality checks. These checks
cover a restricted translation and source elaboration. Independent Psi
replay and existence of the input diffeomorphisms remain open.

## Three distinct targets

| Reference | Hypotheses and conclusion | Local modules reached |
| --- | --- | ---: |
| [Smooth](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Skeleton/PoincareEndgame.lean#L103) | Every compact, connected, simply connected Hausdorff smooth three-manifold is diffeomorphic to the standard three-sphere. | 11,349 |
| [Topological](https://github.com/qinz1yang/differential-geometry/blob/7a48598d35109aa99d1cc678e2724c213cdf4ff3/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean#L12) | Every compact, simply connected Hausdorff topological three-manifold is homeomorphic to the three-sphere. | 14,197 |
| [MathDB adapter](https://github.com/liao9yuan/differential-geometry-mathdb/blob/9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568/Submission.lean) | A Hausdorff topological three-manifold homotopy equivalent to the three-sphere is homeomorphic to it. | 14,235 |

All three use manifolds without boundary. The first two quantify over
`Type u`. The [frozen MathDB target](https://github.com/mathdb-lean/problems/blob/924bd70ab97fcf6f1eda41dac7ee1be7e0bc8bda/problems/formal-conjectures/316224/YPoincare_poincare_conjecture.lean)
uses `Type 0` and requires deriving compactness and simple connectivity.
The first reduction changes the atlas via smoothing, then forgets the
differentiable structure. The second uses homotopy invariance of simple
connectivity and a separate compactness argument.

The [Hamilton–Perelman formalization](https://arxiv.org/abs/2609.33842)
by Ziyang Qin, Yuan Liao, Ayush Khaitan and Bennett Chow and the
[MathDB submission](https://mathdb.com/p/316224/poincare-conjecture)
use Lean 4.33.1 and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
[Inventory pins](inventory.py) keep the two source trees separate.

## Reproduce

Run from the repository root using the [Proofs toolchain](../../lean-toolchain).

```sh
python -B landmarks/poincare/check.py
python -B tools/correspondence/landmarks.py poincare
python -B landmarks/poincare/sphere.py
python -B -m unittest landmarks.poincare.test_inventory
python -B landmarks/poincare/inventory.py --fetch
```

[The focused check](check.py) uses the compiler and mathlib setup from
[verify.py](../../verify.py). It requires Omega to reject a different
endpoint, swapped inverse evidence and a missing pullback step. Lean must
reject replacing the composite with an arbitrary homeomorphism of the same
type. The sphere check obtains the pinned MathDB checkout if missing and
uses a single source file. No full DifferentialGeometry build is required.

The first inventory scan downloads missing Git checkouts into `.out/upstream/`.
Omit `--fetch` for offline runs. Lean's `--deps-json` reads tracked source
headers. The report at `.out/poincare/imports.json` records the reachable
import graph, counting each local module once per root, including the root.
Imported modules overlap. External references including Mathlib and
`FtpEvalBench` are leaves. These counts measure import reachability only.
The proof terms may use a fraction of the available declarations.
