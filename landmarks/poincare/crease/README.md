# Smoothing a single affine crease

`Poincare.Crease.Pieces.one_ball` proves the conclusion of
[relative approximation](../balls/) for charts on the ball of radius
2r given by two invertible affine pieces agreeing on a plane. It also
keeps the original map on a neighborhood of each point of the
protected compact set C. The plane can cross the ball, miss it or
separate two identical pieces.

The input is an open embedding p with a `Pieces.Fits` description.
The plane has equation L(x) = d and a transverse vector u with L(u) = 1.
No orientation inequality or bound on the image of p is needed.
The result does not cover arbitrary open embeddings or the junctions
of multiple creases.

[Omega proves the obstruction to folding](crossing/). It constructs
a collision from a nonpositive normal slope. Lean uses the saved
argument to rebuild the orientation choice and the final repair.

## How the smoothing works

* `Pieces.rank_one` subtracts the two affine expressions at the projection
  of x onto the plane along u. Removing the first affine map gives
  x ↦ x + max(L(x) − d, 0) v. If the plane crosses the chart, a
  nonpositive normal slope 1 + L(v) would identify two nearby points.
  Swapping sides takes the reciprocal slope. We can therefore choose
  the representation with L(v) ≥ 0, including pure shears.
* `LineRounding.lean` replaces the positive part of s by
  s Θ(s/η), with Θ Mathlib's smooth transition. The two agree outside
  0 < s < η. A spatial cutoff applies the full correction up to radius
  3r/4 and none from radius r. The cutoff only needs to be Lipschitz.
* `Data.admissible` proves the correction stays strictly increasing
  along every line parallel to v when η ‖v‖ < r/4. This gives injectivity.
  The intermediate value theorem on each line gives surjectivity, and
  properness supplies continuity of the inverse.
* `FoldCoordinates.lean` uses the monotone smooth profile in the inner
  ball to prove injectivity of the derivative. The original crease is
  nondifferentiable at each point of the plane. Compactness thus gives
  positive clearance of C from the plane. Taking η small preserves
  the old map near C and bounds the displacement throughout the ball.

## Control

`example_repaired` supplies a chart into the open unit ball doubling
the positive normal coordinate. It proves failure of differentiability
at the center and at other points arbitrarily close to it, then gives
a replacement for every positive tolerance.

## Replay

Keep `LEAN_PATH` from [balls](../balls/#replay). The checks verify
fresh module names, axioms and proof references. They inspect the
homeomorphism's private auxiliary proofs when Lean extracts structure
fields.

```bash
set -euo pipefail
S=landmarks/poincare/crease
W=$(mktemp -d .out/poincare/crease.XXXXXXXX)
units=(LineRounding FoldCoordinates AffineCrease)
nice -n 12 lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$S/$unit.lean" "$W/"
  nice -n 12 lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 -DmaxHeartbeats=400000 \
    -R "$W" -o "$W/$unit.olean" "$W/$unit.lean" > "$W/$unit.log" 2>&1 ||
    { grep 'error' "$W/$unit.log" | head -25; exit 1; }
done
```
