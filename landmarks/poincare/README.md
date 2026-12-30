# Three-dimensional Poincaré

[The combined check](Compactness.lean) derives the frozen MathDB problem
from **topological Poincaré alone**. It supplies compactness and simple
connectivity from the homotopy equivalence. [Reductions.lean](Reductions.lean)
also gives a route from two remaining hypotheses, smoothing of topological
three-manifolds and smooth Poincaré. [Smoothing.lean](Smoothing.lean) further
reduces smoothing to two piecewise-linear (PL) results.
[Classification.lean](Classification.lean) reduces smooth Poincaré to
three inputs about a labelled system of connected sums.
[Oriented.lean](sums/Oriented.lean) fixes the actual quotient, proves its
fundamental-group formula given smooth gluing data and supplies the
empty sum. [The atlas](atlas/README.md) supplies the smooth gluing data.
[Sphere transport and filling](transport/README.md) discharge both sphere
laws for this atlas. The full reduction still needs **three hypotheses**,
namely standard presentations of the smooth manifolds, PL approximation
and compact PL smoothing.

Omega supplies eleven lemmas and one helper function in seven files.
[The saved replay](transport/README.md#replay-the-saved-proofs) follows
compiled Lean proof bodies from `Poincare.from_presentation` to all twelve
recovered Omega definitions. The earlier theorem `from_atlas` still reaches
only eleven because it assumes the sphere unit. The translated terms are axiom-free.
The combined Lean reduction reports only `propext`, `Classical.choice`
and `Quot.sound`.

A [second route through extinction](isotopy/) proves smoothness of the
leaf gluings and uses reverse induction. It reaches 27 saved Omega
declarations. For arbitrary attachment, [smooth extension across a
Euclidean shell](shell/) suffices alongside controlled extinction and
the two PL results. [Compact planar isotopy](extension/) suffices for
the shell. The [secant proof](secants/) now establishes planar isotopy
without any further input. [SmoothConclusion](secants/SmoothConclusion.lean)
derives smooth Poincaré from controlled extinction alone.
[Compact overlaps](approximation/) reduce the remaining atlas problem to
straightening coordinates near a compact set in one Euclidean chart.
The [combined endpoint](approximation/AtlasEndpoints.lean) assumes this
local result, the compact PL smoothing model and either controlled
extinction or the [family construction](families/). The family route
reaches 37 saved Omega declarations.

[Direct smoothing](straighten/) uses one local hypothesis in place of
both PL inputs. It asks for a small change of coordinates with smooth
injective derivative in one chart at each point of a compact set. The
[conditional endpoint](straighten/StraightenEndpoints.lean) still needs
controlled extinction or the family construction.
[The one-ball reduction](balls/) makes the local task more explicit. Smooth
an open embedding on the innermost ball, keep the outer annulus fixed
and retain regularity on a prescribed compact set. The correction can
change the values on that set.
[Isolated radial singularities](singular/) can be repaired this way.
[Seven saved Omega declarations](singular/repair/) combine the local
repairs, including their displacement estimates.
This covers every odd power starting with the radial cubic.
[A single affine crease](crease/) allows a whole plane of singular points.
The replacement agrees with the original embedding near each protected
point. [The saved crossing argument](crease/crossing/) derives the
sign of the normal slope from injectivity. The general embedding
problem remains open.

The [topological argument](recognition/)
keeps a single regular point after each gluing. This suffices to prove
the ball exterior property at the next step. Its conditional proof
reaches 28 saved Omega declarations. The remaining assumptions on this
route are controlled extinction, PL approximation and compact PL smoothing.

[The width comparison](width/) derives controlled extinction from finite
observations with uniform estimates. [Omega](events/) carries the bound
through every event and the final interval. The [metric construction](metric/)
supplies a smooth initial metric and a uniform scalar bound at time zero.
[Propagation through surgery](barrier/) proves the later bounds from the
scalar equation and local cut data. Constructing histories with these
properties remains open. [Deformations of families](families/) suffice for
the local width estimates. The geometric deformations remain open.

## A transported step in the proof for S³

The [MathDB sphere argument](https://github.com/liao9yuan/differential-geometry-mathdb/blob/9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568/DifferentialGeometry/Topology/Sphere/SphereSimplyConnected.lean#L343)
deforms a loop into pieces contained in finitely many linear spans.
Choose a point outside every span. If the new loop reached this point,
equality would transport membership in one span to the excluded point.
The loop therefore lies in a punctured sphere, where it contracts.

[avoid.omg](avoid.omg) proves the membership step for arbitrary paths and
indexed families. The [runner](sphere.py) translates the proof to Lean,
translates it back with the same signature, checks both Omega forms and
requires Omega to refuse a version that drops equality transport.
The [Omega source reader](sphere/) inserts that step in the pinned proof,
updates one deprecated Mathlib name and supplies the same proof body to the
[compactness reduction](Compactness.lean). Lean checks the combined argument
and its [application at dimension three](sphere/Goal.lean).
The translated lemma reports no axioms.
The surrounding geometry still comes from the upstream Lean project.

## Compactness from top homology

For a connected noncompact three-manifold without boundary, top singular
homology vanishes. A homotopy equivalence with S³ gives an isomorphism
from the same homology object to the integer coefficients. Those coefficients
are nonzero, so the manifold must be compact.

[retract_unique.omg](retract_unique.omg) proves that a retract of a singleton
is a singleton. Given a retraction `f` with section `p`, transport a test
of `x` to `f(p(x))`, then use uniqueness at `p(x)` with the test pulled back
along `f`. [Lean](Compactness.lean) applies this twice to the sets of maps
into and out of an object isomorphic to zero. This gives `Poincare.zero_of_iso`
and supplies the contradiction in the homology proof. Omega must reject a
mutation omitting transport along the section law. A separate control restores
Mathlib's valid zero-object argument and requires the proof-body check to
detect that the transferred lemma is no longer used.

The [runner](compactness.py) checks that the [adapter's positive-dimensional proof](https://github.com/liao9yuan/differential-geometry-mathdb/blob/9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568/DifferentialGeometry/Topology/Homology/Local/Noncompact.lean#L108)
matches [upstream v1.0.0](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Homology/Local/Noncompact.lean#L108)
after namespace changes. It substitutes the new zero-object proof for
`IsZero.of_iso` and rebuilds the sphere argument with `Transported.avoid`.
The dependencies come from v1.0.0, which uses the [Proofs mathlib pin](../../mathlib-revision)
and Lean 4.36.0. Its import closure for this argument is 29 local modules.
The adapter's corresponding 36 modules include seven compatibility modules.

The runner verifies SHA-256 hashes of the frozen problem and its Euclidean
notation file. It replaces the umbrella import `MathDBUtil` with that notation
and relies on the existing Mathlib imports. Lean checks `Problem.Target =
Poincare.MathDB` by reflexivity and rejects a change to dimension two.

## Gluing charts and smoothing

The [gluing argument](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/PiecewiseLinear/ChartGluing.lean#L33)
modifies one PL atlas so that its charts are compatible with another.
When the overlap has nonempty complement, a homeomorphism of the overlap
moves each point by less than half its distance to that complement.
Extending by the identity requires continuity of both the map and its
inverse at the boundary.

[inverse_bound.omg](inverse_bound.omg) proves the needed estimates. Write
`y = f(x)` and let `z` lie outside the overlap. The displacement bound and
triangle inequality give

```
d(x,y) + d(x,y) < distance to complement ≤ d(x,z) ≤ d(x,y) + d(y,z).
```

Cancel the common summand to get `d(x,y) < d(y,z)`. Another application of
the triangle inequality gives `d(x,z) < d(y,z) + d(y,z)`. This controls the
inverse at the boundary. The forward direction uses the same short-leg
lemma. Omega rejects replacing the clearance bound with the triangle
inequality. Lean checks that the strict estimate fails with weak clearance
at `x = 0`, `y = 1`, `z = 2` on the real line.

[The runner](smoothing.py) checks the entire two-atlas gluing proof,
finite-subcover induction and pullback of a smooth atlas from a model.
[The Omega script](gluing/) assembles the definitions and proofs from the same v1.0.0
release and replaces the two boundary estimates with the translated
lemmas. [The open-set reduction](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/PiecewiseLinear/ApproximationManifold.lean#L118)
turns the source and target of a partial homeomorphism into charted spaces.
It applies approximation on these manifolds and checks compatibility in the
original charts. This supplies the `PLApproximation 3` input to
`Poincare.from_PL`. The theorem `Poincare.from_PLManifold` takes three inputs.

- [PLApproximationManifold 3](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/PiecewiseLinear/Manifold.lean#L164)
  approximates a homeomorphism between PL three-manifolds by a PL
  homeomorphism within a prescribed positive continuous error.
- [PLSmoothingModelCompact 3](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/PiecewiseLinear/PLSmoothingCompact.lean#L4634)
  gives a homeomorphism to a smooth model for each compact PL three-manifold.
- [Smooth](Reductions.lean) classifies compact simply connected smooth
  three-manifolds up to diffeomorphism.

## Classifying the smooth factors

The [smooth endgame](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionReconstruction.lean#L20)
reconstructs a finite connected sum after extinction and then
[classifies the summands](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/PoincareStandardClassification.lean#L17).
Our Lean proof works with an abstract `Sums` system. A label names a
connected Hausdorff space charted in ℝ³ and can retain extra information
such as orientation. The system gives an empty sum and a binary operation.
`Sums.smooth_of_binary` uses three hypotheses about that **same** system.

| Input | Inputs of the abstract classification theorem |
| --- | --- |
| `BinaryVanKampen` | The fundamental group of a binary sum is isomorphic to the free product of the two groups at arbitrary basepoints. |
| `SphereLaws` | The empty sum is diffeomorphic to S³. Gluing two copies of S³ up to diffeomorphism again gives S³. |
| `Reconstruction` | Each manifold under the smooth Poincaré hypotheses is diffeomorphic to a finite sum of factors, each admitting a local diffeomorphism from S³ or homeomorphic to S² × S¹. |

The [runner](classification.py) extracts the two
[free-product equivalences](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/FiniteFundamentalGroup.lean#L20)
and supporting lemmas from v1.0.0. Lean proves the indexed free-product
formula by induction, including the empty sum and change of basepoint
for a single factor. Each factor group embeds into the fundamental group
of the sum, which is trivial by simple connectivity.

- A circle retract of S² × S¹ would inject its fundamental group into
  that trivial group. The winding-number isomorphism with ℤ rules this out.
- A local diffeomorphism from S³ is a covering by compactness. Its image
  is open and closed, hence all of the connected target. Join two points of
  one fiber by a path. The projected loop moves the first point to the
  second by monodromy. Its image in the group of the sum is the identity,
  so it acts as the constant loop. The points coincide. The bijective
  local diffeomorphism is a diffeomorphism.

[action_descends.omg](action_descends.omg) proves the group-action step.
If `φ(g) = φ(h)`, then `g / h` lies in the kernel. If the kernel acts
trivially, applying `g / h` to `h • x` gives both `g • x` and `h • x`.
Omega must reject reversing this quotient. Lean also checks that the
kernel condition is essential using the regular action of the group of
order two.

The [pinned factors](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/StandardFactors.lean#L561)
carry orientation and quotient data. We use just the indicated local
diffeomorphism or homeomorphism.

## The oriented quotient and its fundamental group

[The construction](sums/Oriented.lean) uses the release's connected closed
oriented three-manifolds as labels, the lifted standard S³ for the empty
sum, and its actual quotient of two punctured manifolds for the binary
sum. The [runner](sums/check.py) replays the upstream construction of
[oriented ball charts](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Construction.lean#L94)
and the proof that the antipodal map on S² reverses orientation. It then
proves `Gluing.binary` for **any** smooth gluing data on those quotients.

1. [Removing the ball](sums/Annulus.lean) leaves the fundamental group
   unchanged. Cover the manifold by the exterior of the closed unit ball
   and the chart image of the open ball of radius two. Polar coordinates
   identify their overlap with S² × (1, 2), which is simply connected.
   Connectedness of that overlap also rules out a disconnected exterior.
2. [The collar](sums/Collar.lean) is S² × (−½, ½). Its intersections with
   the two exteriors correspond exactly to the positive and negative
   halves. All three bands are simply connected. The seam at zero
   belongs to neither exterior.
3. [The quotient proof](sums/Quotient.lean) first adjoins the collar
   to the left exterior, leaving its fundamental group unchanged. The
   intersection with the right exterior is precisely the negative band.
   [The open-cover argument](sums/OpenCover.lean) proves the whole
   quotient is path connected and applies the pinned [two-set van Kampen
   theorem](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/VanKampen/FreeProduct.lean#L186).
   The resulting free product works at any requested basepoints.

[radial_unique.omg](sums/radial_unique.omg) supplies injectivity in collar
coordinates. Taking norms of two equal radial vectors identifies the
radii. One can then cancel the common positive scale to identify the
directions. Omega rejects applying norm congruence backwards to the same
equality. Lean verifies that cancellation fails at zero using opposite
unit vectors and that the seam is missed if the collar is omitted.

## Smooth atlas on the quotient

[The atlas runner](atlas/check.py) supplies `Gluing.atlas` by checking the
release's smooth structure, orientation and local diffeomorphisms on
the quotient. [Omega](atlas/seam_sign.omg) proves the determinant sign
used to match the orientation of the right exterior to the collar.
[The full calculation](atlas/README.md) also explains why the boundary
attachment must reverse orientation. [Lean](atlas/Canonical.lean)
identifies our finite sums with the release's `finiteConnectedSum`.

## Sphere transport and filling

[The next step](transport/SphereLaws.lean) discharges `SphereTransport`
and `SphereUnit` in `from_atlas`. A reflection on S³ repairs any reversed
orientation before the chart transport theorem is applied. To show
S³ # S³ is diffeomorphic to S³, the release fills a punctured sphere
with a ball. [Omega](transport/rank_one.omg) proves the injectivity
argument for the rank-one perturbation in the radial derivative.
[Lean](transport/RankOne.lean) checks both required nonzero multipliers
by giving counterexamples when either vanishes.

[The presentation bridge](transport/Presentation.lean) uses the release's
`isPoincareStandard` predicate for reconstruction. The full endpoint
`Poincare.from_presentation` still needs these presentations for smooth
compact simply connected three-manifolds and the two PL inputs above.
Controlled extinction and reconstruction from the surgery history remain
open here. [Details and proof boundaries](transport/README.md).

## Backwards induction from extinction

[The trace proof](extinction/README.md) gives another conditional route
to the same target. It proves that at every stage each component with
trivial fundamental group is diffeomorphic to S³. The argument runs
backwards through the release's finite cut-cap trace and needs a
standard presentation only for components discarded by the flow.

`Poincare.from_extinction` replaces global standard presentations with
a controlled extinct trace starting at the given manifold and a
connected-sum decomposition for each cut. Both geometric inputs and the
two PL hypotheses remain open. [The trace replay](extinction/README.md#saved-body-replay)
checks the new theorem against the earlier saved modules and verifies
all twelve paths from the new endpoint.

[Components untouched by surgery](cuts/) are diffeomorphic to single
capped components. This discharges every step with an empty tube index.
For other steps, it suffices to decompose the components containing tube
midpoints. The new conditional theorem `Poincare.from_cuts` reaches
[13 saved Omega definitions](cuts/saved.json).

[The bridge theorem](separation/) rules out loops, parallel tubes and
longer cycles in a simply connected component. A circle map winding
once along the selected tube lifts to a real height, and every walk
using other tubes preserves that height. `Poincare.from_forest` needs a
split only for cut components where every tube is a bridge. Its compiled
proof reaches [15 saved Omega definitions](separation/dependencies.txt).

For a simply connected component with [exactly one tube](one-tube/),
Lean identifies both capped components. Gluing them after removing a
small open ball from each gives a space homeomorphic to the original
component. Applying this to the smooth decomposition still needs a
diffeomorphism compatible with the oriented connected sum.

For [any number of tubes](leaf/), a source component with trivial
fundamental group and k tubes gives exactly k + 1 capped components.
For k ≥ 1 the graph has a leaf on each side of every tube. Lean proves
that gluing the punctured leaf to a connected remainder along the
attaching sphere recovers the source up to homeomorphism. [Recapping
the remainder](recap/) removes one tube topologically and preserves
the surviving caps. [Iterating the topological step](prune/) yields
exactly k replacements ending at one original capped component.
[Every stage](stages/) preserves simple connectivity, including discarded
components, given trivial fundamental groups at the start.
[Intermediate atlases](patches/) let us [embed every replacement ball](embedding/)
smoothly with its original parametrization, including at the boundary.
[Open pieces](interiors/) on both sides are diffeomorphic after every legal
cut prefix. The punctured cap charts meet exactly as prescribed in the quotient.
[Cylinder reconstruction](cylinder/) gives a homeomorphism from the connected
sum quotient onto each stage and a local diffeomorphism on the entire central
collar. [The two flanks](flanks/) extend smoothness to the open annuli
and both complements. For this affine map, smooth gluing is equivalent
to matching at the two original ports. A [derivative test](flanks/Speed.lean)
constrains the speeds of a transverse crossing if one exists with the
specified coordinates. [Radial reparametrization](radial/) allows
independent speeds in $(0,4/3]$, including unit speed, and gives a
global diffeomorphism when both ports admit the matching charts.
[The seam criterion](germ/) proves this chart condition is equivalent
to smoothness of an explicit cap and core map at height zero. At most
one constant speed works at each end. [Changing cap coordinates](reparametrize/)
preserves the transition and cap orientation. [Two collars](collars/)
supply the independent charts on the core and cap at every end.
[Sphere isotopy](isotopy/) extends the germ and gives smooth seams at
unit speed. The remaining gluing law concerns two arbitrary ball charts
and their attaching map. The
[saved descent proof](descent/) traces both the count and gluing theorem
to seven Omega definitions. [Simple connectivity](remainder/) passes
to the punctured leaf and the closed remainder, even after retracting
the terminal cylinder to its opposite sphere.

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
python -B landmarks/poincare/compactness.py
python -B landmarks/poincare/smoothing.py
python -B landmarks/poincare/classification.py
python -B landmarks/poincare/classification.py --full
python -B landmarks/poincare/sums/check.py
python -B landmarks/poincare/sums/check.py --full
python -B landmarks/poincare/atlas/check.py
python -B landmarks/poincare/atlas/check.py --full
python -B landmarks/poincare/atlas/saved.py --check
python -B landmarks/poincare/transport/check.py --rank-only
python -B landmarks/poincare/transport/check.py
python -B landmarks/poincare/transport/check.py --full
python -B landmarks/poincare/transport/saved.py --check
python -B landmarks/poincare/extinction/check.py
python -B landmarks/poincare/extinction/saved.py --check
python -B landmarks/poincare/cuts/saved.py
python -B -m unittest landmarks.poincare.extinction.test_saved
python -B -m unittest landmarks.poincare.test_inventory
python -B landmarks/poincare/inventory.py --fetch
```

[The focused check](check.py) uses the compiler and mathlib setup from
[verify.py](../../verify.py). It requires Omega to reject a different
endpoint, swapped inverse evidence and a missing pullback step. Lean must
reject replacing the composite with an arbitrary homeomorphism of the same
type. The sphere check obtains the pinned MathDB checkout if missing and
uses a single source file.

The combined check also downloads the pinned v1.0.0 checkout and two frozen
MathDB files on first use. It builds only the 29 modules above, sequentially
with `lean -j1`. Allow several minutes on a cold cache. Inspect the assembled
proof at `.out/poincare/homology/Compactness.lean`. Cached local module
outputs are checked against build fingerprints on later runs. Use
`python -B landmarks/poincare/compactness.py --rebuild` to recompile them.

The smoothing check runs independently. It reuses those 29 modules,
adds five for PL charts and atlas transport, and writes the full argument
to `.out/poincare/homology/Smoothing.lean`. Use `--rebuild` to recompile all 34.

The classification check alone compiles two upstream modules plus the
selected source fragments. With `--full` it assembles the reduction from
all five hypotheses to the frozen target at
`.out/poincare/homology/Reconstruction.lean` using 35 upstream modules.
It rechecks the four Omega files on that path, their round trips and the
negative mutations.

The oriented quotient check builds 39 upstream modules for
`.out/poincare/homology/Oriented.lean`. Its `--full` mode assembles the
whole reduction in `.out/poincare/homology/OrientedTarget.lean` using
72 upstream modules and five Omega files. The atlas check uses a sixth
Omega file and generates the [atlas modules](atlas/README.md) under
`.out/poincare/atlas/`. Its `--full` mode writes `AtlasTarget.lean` there.

The full transport check uses 166 unmodified release modules and 49
locally generated modules, including the atlas. It checks all seven
Omega files, the round trips and their mutations. The final source is
`.out/poincare/transport/TransportTarget.lean`.

The first inventory scan downloads missing Git checkouts into `.out/upstream/`.
Omit `--fetch` for offline runs. Lean's `--deps-json` reads tracked source
headers. The report at `.out/poincare/imports.json` records the reachable
import graph, counting each local module once per root, including the root.
Imported modules overlap. External references including Mathlib and
`FtpEvalBench` are leaves. These counts measure import reachability only.
The proof terms may use a fraction of the available declarations.
