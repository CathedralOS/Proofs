# Reconstructing the cylinder

[`Cylinder.along`](Trace.lean) assumes a spherical cut and cap transition,
a tube and trivial fundamental group of the source component it meets.
It preserves the run length and the smooth, simply connected stages
of [Interiors.along](../interiors/). After any legal prefix, every
active leaf now admits a **homeomorphism from the connected sum
quotient onto the current stage**. The map is a local diffeomorphism
throughout the quotient's central collar.

## The map

[Level](Level.lean) and [Half](Half.lean) send each punctured cap
annulus to its half of the original cylinder. A point of radius
`r ∈ [1/4, 1]` moves to height `±(4r − 1)/3` with direction given by the
attaching diffeomorphism. The signs select the two original ports.
The halves cover the full closed strip and meet exactly at height zero.

[Replace](Replace.lean) and [Piece](Piece.lean) keep the closed bases
fixed, proving continuity and injectivity even at the outer ends.
[Overlap](Overlap.lean) identifies equality between opposite images
with equality in the pinned quotient glued by
[`Interiors.turn`](../interiors/Pair.lean).
[Quotient](Quotient.lean) and [Assembly](Assembly.lean) descend the maps
and prove the induced bijection is a homeomorphism by compactness.

## Smoothness across the middle sphere

[Normalize](Normalize.lean) chooses ball charts with the radial
equation on an entire collar. In the pinned
[`collarMap`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Collar.lean#L130)
coordinates `(z, t)`, the two branches give the same smooth
[formula](Seam.lean). The angle is the near attachment applied to
`z`. The height is `t/3` for a positive near end and `−t/3` otherwise,
for all `−1/2 < t < 1/2`.

[Axis](Axis.lean) and [Regular](Regular.lean) undo this scaling and
angular map to prove derivative injectivity. [Stage](Stage.lean)
transfers the calculation through the original manifold patches.
[Atlas](Atlas.lean) uses the local inverse of the collar chart to
establish local diffeomorphism on its image in `csChartedSpace`.

This leaves the rest of the annuli and the comparison with the open
pieces outside the collar. At the two outer ports the formulas agree
pointwise. A smooth extension there may require changing the radial
map. Global smoothness, orientation compatibility and identification
with the canonical smooth connected sum remain open.

## Replay

Run from the repository root after [interiors](../interiors/), keeping
its output variables. The four axiom guards check `assemble`, `regular`,
`seam` and `along`. The dependency comparison checks that the new result
still uses the same twelve saved Omega declarations through the earlier
proofs. The new geometry is in Lean.

```bash
set -euo pipefail
src=landmarks/poincare/cylinder
sep=${out:?Keep the separation output directory}
base=${recap:?Keep the recap output directory}
tree=${prune:?Keep the prune output directory}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$base/dependencies.txt"
cmp landmarks/poincare/prune/dependencies.txt "$tree/dependencies.txt"
previous=${stages:?Keep the stages output directory}
cmp landmarks/poincare/prune/dependencies.txt "$previous/all.txt"
prior=${patches:?Keep the patches output directory}
cmp landmarks/poincare/prune/dependencies.txt "$prior/dependencies.txt"
embedded=${embedding:?Keep the embedding output directory}
cmp landmarks/poincare/prune/dependencies.txt "$embedded/dependencies.txt"
priorInt=${interiors:?Keep the interiors output directory}
cmp landmarks/poincare/interiors/dependencies.txt "$priorInt/dependencies.txt"
cylinder=$(mktemp -d .out/poincare/cylinder.XXXXXXXX)
echo "$cylinder"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$cylinder:$PWD/$priorInt:$PWD/$embedded:$PWD/$prior:$PWD/$previous:$PWD/$tree:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import Interiors'
  for file in Level Half Replace Piece Quotient Overlap Assembly Axis Regular Stage Normalize Seam Atlas Trace; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$cylinder/Cylinder.lean"
nice -n 8 lean -j1 -DwarningAsError=true -R "$cylinder" -o "$cylinder/Cylinder.olean" \
    "$cylinder/Cylinder.lean" > "$cylinder/proof.log"
awk '/^Omega path Poincare.Cylinder.along / {print $NF}' "$cylinder/proof.log" | LC_ALL=C sort > "$cylinder/dependencies.txt"
cmp landmarks/poincare/interiors/dependencies.txt "$cylinder/dependencies.txt"
cat "$cylinder/proof.log"
```

The controls give the right piece the near intersection equation and
use the near sign on the far branch. Check both independent errors.

```bash
sed -e 's/level (!s) (scale _ ht) = signed s t/level s (scale _ ht) = signed s t/' \
    -e 's/piece E _ _ right cut.rest_compact cut.far/piece E _ _ right cut.rest_compact cut.near/' \
    "$cylinder/Cylinder.lean" > "$cylinder/Wrong.lean"
if nice -n 8 lean -j1 -DwarningAsError=true "$cylinder/Wrong.lean" > "$cylinder/wrong.log" 2>&1; then exit 1; fi
grep -F 'piece E e.1 (!e.2) right cut.rest_compact cut.near' "$cylinder/wrong.log"
grep -F '⊢ t = -t' "$cylinder/wrong.log"
grep -F '⊢ -t = t' "$cylinder/wrong.log"
```
