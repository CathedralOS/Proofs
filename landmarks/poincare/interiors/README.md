# Open sides of a smooth cut

[`Interiors.along`](Trace.lean) starts with a source component of trivial
fundamental group containing a chosen tube. It retains the exact run
length and simple connectivity from [embedding](../embedding/). After
every legal prefix, each possible next leaf comes with two explicit
smooth identifications off the closed surgery region and a description
of the associated connected sum quotient.

## The open pieces

* [Far](Far.lean) removes the punctured leaf and closed cylinder before
  cutting. The resulting open subset is diffeomorphic to the next stage
  minus the entire closed far cap.
* [Near](Near.lean) removes the closed remainder and cylinder instead.
  Its image is the detached stage minus the entire closed near cap.
* [Component](Component.lean) and [Initial](Initial.lean) identify the
  singleton and starting stages with their original smooth components.

Both open diffeomorphisms preserve each ambient point. The key observation
in [Active](Active.lean) is that a retained point in an active block
lies on an active cylinder. An apparent cap point there must lie on its
attaching sphere. The same cylinders remain on the open piece, so the
patch comparison applies in [both directions](Delete.lean).

## The quotient seam

On each side [Quarter](Quarter.lean) uses the pinned
[closed ball chart theorem](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Manifold/ClosedBall/BallChart.lean#L207).
The chart has source of radius four. Its unit sphere corresponds to
radius one quarter in the given ball. Puncturing leaves precisely the
old closed base and an embedded annulus of radii **[1/4, 1]**. They
intersect exactly at the original port. [Ray](Ray.lean) uses the saved
[Omega radius cancellation proof](../sums/radial_unique.omg) at these
radii, including the outer boundary. [Annulus](Annulus.lean) and
[Marked](Marked.lean) verify the images and boundary formulas.

[Pair](Pair.lean) composes the near attaching diffeomorphism with the
inverse of the far attaching diffeomorphism. [Join](Join.lean) proves
an exact criterion in the pinned `ConnectedSumQuotient`. A left and
a right point have equal images exactly when both are on the inner
rings and their original spherical directions agree.

The open diffeomorphisms exclude the attaching spheres. Extending
smoothly across the cylinder, checking orientation, and identifying
the resulting manifold with the canonical connected sum remain open.

## Replay

From the repository root after [embedding](../embedding/), keep the
Bash variables `out`, `recap`, `prune`, `stages`, `patches` and
`embedding`. The four release modules below use local import names
and the already checked inverse function theorem. Their proof bodies
are unchanged. The combined replay checks [Omega reachability](dependencies.txt)
and guards the principal axiom lists against changes from `propext`,
`Classical.choice` and `Quot.sound`.

```bash
set -euo pipefail
src=landmarks/poincare/interiors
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
interiors=$(mktemp -d .out/poincare/interiors.XXXXXXXX)
echo "$interiors"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$interiors:$PWD/$embedded:$PWD/$prior:$PWD/$previous:$PWD/$tree:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
up=.out/upstream/differential-geometry-4.36
pin=260d78bde1734eea2c25ed8b015c254d680f481f
test "$(git -C "$up" rev-parse HEAD)" = "$pin"
for unit in ClosedBall ClosedBall/Coordinates InjectiveLocalDiffeomorph ClosedBall/BallChart; do
  dst="$interiors/InteriorsSource/$unit"
  mkdir -p "$(dirname "$dst")"
  git -C "$up" show "$pin:DifferentialGeometry/Topology/Manifold/$unit.lean" |
    sed -e 's/^public import DifferentialGeometry.Topology.Manifold.ClosedBall/public import InteriorsSource.ClosedBall/' \
        -e 's/^public import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph/public import InteriorsSource.InjectiveLocalDiffeomorph/' \
        -e 's/^public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ContDiffOn/public import PoincareTransport.InverseFunctionTheorem.ContDiffOn/' > "$dst.lean"
  nice -n 8 lean -j1 -R "$interiors" -o "$dst.olean" "$dst.lean"
done
{
  echo 'import Embedding'
  echo 'import InteriorsSource.ClosedBall.BallChart'
  for file in Active Delete Far Near Component Initial Ray Quarter Annulus Marked Pair Join Trace; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$interiors/Interiors.lean"
nice -n 8 lean -j1 -DwarningAsError=true -R "$interiors" -o "$interiors/Interiors.olean" \
    "$interiors/Interiors.lean" > "$interiors/proof.log"
awk '/^Omega path Poincare.Interiors.along / {print $NF}' "$interiors/proof.log" | LC_ALL=C sort > "$interiors/dependencies.txt"
cmp "$src/dependencies.txt" "$interiors/dependencies.txt"
cat "$interiors/proof.log"
```

Exchange the near and far seam calculation, and move the chart's unit
boundary to the outer end of the annulus. Verify both failures.

```bash
sed -e 's/q.far.trans q.fill.symm/q.near.trans q.fill.symm/' \
    -e 's/g (ray (p, inner))/g (ray (p, outer))/' \
    "$interiors/Interiors.lean" > "$interiors/Wrong.lean"
if nice -n 8 lean -j1 -DwarningAsError=true "$interiors/Wrong.lean" > "$interiors/wrong.log" 2>&1; then exit 1; fi
grep -F 'Eq.trans q.near (Eq.symm q.fill)' "$interiors/wrong.log"
grep -F '↑(c.boundaryMap p) = g (ray (p, outer))' "$interiors/wrong.log"
```
