# From slab estimates to controlled extinction

`Poincare.Width.controlled_of_evolution` reduces the controlled extinction
hypothesis to `Evolution`. This is a conditional theorem. It supplies an
initial smooth metric, the two uniform constants, the global comparison
and the extinction time argument.

1. `initial_metric` constructs a positive definite smooth inner product on
   each tangent fiber by the pinned partition of unity argument.
2. `Measurements.initial_bound` takes a continuous directional observable
   and its trace identity on orthonormal bases. `pointwise_frame` supplies
   three orthonormal directions at each point. A lower bound L on the
   compact unit tangent bundle gives
   c = 1 / (2(1 + |L|)) and scalar ≥ −3 / (2c). A continuous frame is
   unnecessary. The initial width A is independent of the component by
   connectedness, and of the horizon by equality of the initial metric.
3. Every stage carries metrics and estimates on all components, including
   ones later discarded. Each outgoing component has some incoming
   component whose left limit inferior dominates it. `Run.track` chooses a
   chain backward from each surviving component by finite reverse induction.
4. `WidthEvolution.lean` pastes its widths. Each event belongs to the
   outgoing slab. The final slab includes the horizon even when it is a
   singleton. The proof also allows zero events. A pointwise scalar bound
   yields the needed bound for half the infimum on a component. Local
   difference quotients yield the upper right Dini estimate, and one-sided
   limit inferiors give the global jump inequality. This constructs the records
   consumed by `WidthObservation`.

[Scalar comparison](../minimum/) proves the lower bound on one slab
from an evolution inequality at negative spatial minima. The
[propagation proof](../barrier/) extends the comparison across all cuts.

[Width from families](../minmax/) derives continuity, the jump estimate
and the one-sided slope estimate from comparisons of individual families.

## Geometry still required

`Measurements` leaves the scalar, directional and width functions open.
The intended instantiation uses scalar curvature, Ricci curvature on a
direction and the component min-max width. One must prove their trace
and continuity conditions and supply the runs of surgery at each
positive integer horizon for each initial metric and admissible c.
`Run` adds propagation of the scalar barrier to `SlabData`, which supplies component nonnegativity,
continuity, surgery jumps and the local increment bound. It does not
enforce a Ricci flow PDE, identify ancestors canonically, or construct
the underlying cut and cap observations.

The [pinned release](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry)
constructs the metric in `Topology/ThreeManifold/Poincare.lean`, lines
17–28. Its `Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionExistenceReduction.lean`
uses continuity of scalar curvature on the compact base. The argument
here uses the directional estimate instead. For that instantiation see
`Geometry/Curvature/CurvatureRicciContraction.lean`, line 327, for the
trace identity in an orthonormal basis. The frame proof follows
`Geometry/Metric/TensorInner/Tensor0S/Coordinates/MetricComparison.lean`
line 767 and uses Mathlib’s scoped `RiemannianBundle` instances.
The component half-infimum and slab estimates correspond to
`Geometry/Flow/RicciFlow/Extinction/Families/Width/Defs.lean`
line 16 and `Geometry/Flow/RicciFlow/Surgery/Extinction/Families/ObservedWidthDini.lean`
line 227. These references are guides for the remaining geometry.

## Replay

Start with [width](../width/#replay) and retain its Lean search path.
The pinned Apache 2.0 sources supply the original metric constructor
with just the inner product definition and simp lemma from `GramBounds`.
The second generated module combines `Geometry/Metric/Basic.lean` with
`UnitTangentBundle.lean`, omitting the separate tensor-field evaluation
lemma and its two imports. The check includes a counterexample to
omitting the scalar bound, a forbidden upward jump, proof dependencies
and an axiom audit.

```bash
set -euo pipefail
S=landmarks/poincare/metric
W=$(mktemp -d .out/poincare/metric.XXXXXXXX)
DG=.out/upstream/differential-geometry-4.36
units=(MetricConstruction MetricSeed OrthonormalFrame WidthEvolution MetricInput)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
lean -j1 -DwarningAsError=true --run "$S/Extract.lean" "$DG" "$W"
(cd "$W" && sha256sum --check --strict -) < "$S/output.sha256"
cp "$S"/{WidthEvolution,OrthonormalFrame,MetricInput}.lean "$W/"
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
for unit in "${units[@]}"; do
  lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 \
    -DsynthInstance.maxHeartbeats=180000 -DmaxHeartbeats=1000000 \
    -R "$W" -o "$W/$unit.olean" "$W/$unit.lean"
done
```
