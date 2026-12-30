# Relative approximation on one ball

`Poincare.Balls.smoothing` reduces smoothing a compact topological
three-manifold to `Relative` below. The two Poincaré endpoints also use
[controlled extinction](../isotopy/) or the [family supply](../families/).
Both are conditional Lean proofs.

## The remaining problem

Let p be an open embedding of the ball of radius 2r about c in Euclidean
three-space into the open unit ball, with r positive. Call a map regular
at a point if it is smooth there and its derivative is injective.
Suppose p is regular on a compact set C inside the closed ball of radius r.
For each positive ε find an open embedding t on the same domain such that

* t agrees with p at distances at least r from c.
* On the closed ball of radius r, the distance between t and p is less
  than ε.
* t is regular on C and on the closed ball of radius r/2.

[A first case](../singular/) allows finitely many exceptional points
in the inner half-ball. Near each point the embedding has a radial
form in regular coordinates. The proof gives an arbitrarily small
correction even though the original inverse fails to be differentiable.

[A second case](../crease/) allows two invertible affine maps joined
along a plane. Here the singularities need not be isolated. The
replacement agrees with the old map on a neighborhood of each point
of C.

There is no prescribed image for t. C may meet the sphere of radius r.
Only regularity has to survive on C. The proof does not assume preservation
of the original values or derivatives throughout C. `frozen`
is a one-dimensional control. Asking to fix every regular point of the
cube would force the derivative at zero to stay zero.

## What changed

* `improve` keeps the displacement
  below half the minimum clearance of the middle ball's image from the
  complement of the outer image. The earlier continuous extension theorem
  makes t ∘ p⁻¹ into an ambient homeomorphism supported in that compact image.
* `Patch.add` inserts a ball from one chart. It uses the positive minimum of
  the displacement still available on the closed middle ball. The protected
  C consists of the previously covered points in that ball expressed in the
  new chart. Outside the closed middle ball the old correction is unchanged locally.
* `straighten` takes a finite subcover of any compact subset by the inner
  balls and iterates the insertion. This yields the [smooth chart
  hypothesis](../straighten/) even for an infinite atlas. The one-ball
  statement itself remains open here.

## Replay

Keep `W` and `LEAN_PATH` from [straighten](../straighten/#replay).
The checks verify fresh module names, axioms, direct proof references,
the cubic control and both sets of reachable Omega declarations.

```bash
set -euo pipefail
straighten=$W
S=landmarks/poincare/balls
W=$(mktemp -d .out/poincare/balls.XXXXXXXX)
units=(SingleBall BallPatch BallEndpoints)
nice -n 12 lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$S/$unit.lean" "$W/"
  nice -n 12 lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 -DmaxHeartbeats=400000 \
    -R "$W" -o "$W/$unit.olean" "$W/$unit.lean" > "$W/$unit.log" 2>&1 ||
    { grep 'error' "$W/$unit.log" | head -25; exit 1; }
done
for root in target_of_extinction target; do
  awk -v root="Poincare.Balls.$root" '$1=="Omega" && $2=="path" && $3==root {print $NF}' \
    "$W/BallEndpoints.log" | LC_ALL=C sort > "$W/$root.txt"
  cmp "$straighten/$root.txt" "$W/$root.txt"
done
```
