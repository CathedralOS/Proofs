# A regular patch survives every gluing

The extra invariant in [ConePlacement](ConePlacement.lean) is small.
`Patched X` means there is a homeomorphism from X to S³ which is a
smooth local diffeomorphism at **one point**. No global differentiability,
density or compatibility of the surviving points between stages is required.

## Placing a ball

1. Given a marked smooth ball chart d on Y, move its center to the
   regular point by a diffeomorphism. The pinned
   [point transitivity theorem](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Manifold/BallChartPalaisTransport.lean#L228)
   applies since Y is homeomorphic to S³ and therefore connected.
2. If the regular patch contains the image of the radius r open ball,
   [contract d](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Manifold/BallChartScale.lean#L179)
   by the factor min(r/4, 1). The entire closed ball of radius two lands
   in the patch. Composing with its local diffeomorphism gives a smooth
   ball chart c on S³. `Patched.place` produces a new global
   homeomorphism agreeing with c on that entire marked region.
3. `Binary.normalize` takes c to the stereographic chart.
   `standard_exterior` uses the pinned
   [cap filling](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapFilling.lean#L211)
   in the identity chart on ℝ³. Pulling this back gives the exterior
   ball for d, with its boundary as a set. The cone takes care of the
   actual boundary parametrization.

## Keeping a point

[ConePatch](ConePatch.lean) fills the far summand by the preceding
argument. The map to the near summand fixes each point on that side.
In particular, the marked point at radius 3/2 belongs to the open
interior of the near piece. At this point the inclusion into the
quotient and the inclusion into the near manifold are both smooth
local diffeomorphisms. Cancelling the first proves local regularity of
the filling. A new spherical witness on the near manifold can be
chosen regular at its image. Composition gives `patched_sum`.

[ConeRecognition](ConeRecognition.lean) carries this invariant through
the original leaf pruning and backwards through a controlled extinction
trace. `Poincare.PatchRecognition.target` still assumes the controlled
trace theorem, PL approximation and compact PL smoothing. The induction
does not use a general Schoenflies theorem or a sphere diffeomorphism
on a glued stage. Its conclusion is topological.

## Replay

Complete both [chart normalization](../binary/#replay) and
[cone refill](../cone/#replay) with the same `LEAN_PATH`. They share
the [isotopy](../isotopy/) prerequisites. Run at the Proofs root.

```bash
set -eu
src=landmarks/poincare/recognition
recognition=$(mktemp -d .out/poincare/recognition.XXXXXXXX)
units=(ConePlacement ConePatch ConeRecognition)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$recognition:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$recognition/"
  lean -j1 -DwarningAsError=true -R "$recognition" -o "$recognition/$unit.olean" \
    "$recognition/$unit.lean" > "$recognition/$unit.log" 2>&1 ||
    { head -35 "$recognition/$unit.log"; exit 1; }
done
awk '/^Omega path Poincare.PatchRecognition.target / {print $NF}' \
  "$recognition/ConeRecognition.log" | LC_ALL=C sort > "$recognition/dependencies.txt"
cmp "$src/dependencies.txt" "$recognition/dependencies.txt"
```

The files guard the axiom sets and track direct proof dependencies
from the endpoint to pruning, gluing, regularity, ball placement,
normalization and the inverse ray law. The [resulting paths](dependencies.txt)
reach 28 saved Omega definitions. The geometry and induction are in Lean.
