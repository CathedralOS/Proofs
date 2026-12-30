# Smoothness away from the two original ports

[`Flanks.along`](Trace.lean) keeps the run length and the smooth,
simply connected stages from [Cylinder](../cylinder/). Under the same
assumption of a tube in a source component with trivial fundamental
group, every legal next leaf has a connected sum homeomorphism that
is a **local diffeomorphism away from the two original attaching
spheres**. This includes both open annuli, both open complements and
the whole central seam.

## Checking the open sets

* [Radius](Radius.lean) and [Cap](Cap.lean) use the Euclidean annulus
  `1/4 < ‖p‖ < 1`. The punctured cap chart sends `4p` to the retained
  embedding evaluated at `p`.
* [Band](Band.lean) inverts the angular map and recovers the radius
  from the signed height. The inverse calculation proves injectivity
  of the derivative. [Strip](Strip.lean) passes through the original
  tube immersion into the smooth stage atlas.
* [Enter](Enter.lean) and [Route](Route.lean) put these points in the
  pinned punctured interior charts. [Side](Side.lean) uses the same
  argument for both summands, preserving the earlier diffeomorphisms
  on the open complements. [Exterior](Exterior.lean) joins them to the
  central collar in `csChartedSpace`.

## At the ports

[`Compatible`](Port.lean) is a condition on the original
[pinned capping](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean#L99)
and source manifolds. Around each point of the specified port, one partial
diffeomorphism must send the core inclusion back to the original core
and the cap annulus to the half-cylinder with the prescribed signed
height. [Match](Match.lean) restricts the local coordinate changes so
both formulas are checked in their actual domains.
[Attach](Attach.lean) and [Converse](Converse.lean) prove both
directions at a port. [Global](Global.lean) proves that the two
compatibility conditions together are **equivalent** to a global
diffeomorphism with the given homeomorphism as its underlying map.

[Speed](Speed.lean) gives a necessary first derivative test. Suppose a
smooth curve crosses from cap to core, with cap radius `1 + v t` for
negative time. In a smooth coordinate reading outward signed height
relative to the port, suppose the core side reads `u t` for positive
time. Then `u = (4/3) v`. In particular, the exact linear laws with
`u = v = 1` obstruct this affine identification.

Existence of such a crossing is unproved. Compatibility at the ports,
orientation and the canonical smooth connected sum remain open. A
different choice of collar coordinates could avoid the speed mismatch.

## Replay

Run from the repository root after [cylinder](../cylinder/), retaining
its output variables. The four guards check the axioms of `exterior`,
`upgrade`, `speed` and `along`. The comparison checks all twelve
saved Omega dependencies reached through the earlier proofs. The new
geometric arguments are in Lean.

```bash
set -euo pipefail
src=landmarks/poincare/flanks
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
previousSum=${cylinder:?Keep the cylinder output directory}
cmp landmarks/poincare/interiors/dependencies.txt "$previousSum/dependencies.txt"
flanks=$(mktemp -d .out/poincare/flanks.XXXXXXXX)
echo "$flanks"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$flanks:$PWD/$previousSum:$PWD/$priorInt:$PWD/$embedded:$PWD/$prior:$PWD/$previous:$PWD/$tree:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import Cylinder'
  for file in Chart Radius Cap Band Strip Enter Route Side Exterior Port Match Converse Attach Global Speed Trace; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$flanks/Flanks.lean"
nice -n 8 lean -j1 -DwarningAsError=true -R "$flanks" -o "$flanks/Flanks.olean" \
    "$flanks/Flanks.lean" > "$flanks/proof.log"
awk '/^Omega path Poincare.Flanks.along / {print $NF}' "$flanks/proof.log" | LC_ALL=C sort > "$flanks/dependencies.txt"
cmp landmarks/poincare/interiors/dependencies.txt "$flanks/dependencies.txt"
cat "$flanks/proof.log"
```

The two controls change the inverse radial scale and use the near
compatibility proof at the far end.

```bash
{
  echo 'import Flanks'
  sed -n '/^namespace /,/^variable (x /p' "$src/Global.lean"
  sed -n '/^theorem inverse_level/,/^$/p' "$src/Band.lean" |
    sed 's/inverse_level /wrong_level (s : Bool) /; s/+ 1) \/ 4/+ 1) \/ 3/'
  sed -n '/^theorem upgrade /,/^$/p' "$src/Global.lean" |
    sed 's/^theorem upgrade /theorem wrong_port /; s/second.mp far v/second.mp near v/'
  echo 'end Poincare.Flanks'
} > "$flanks/Wrong.lean"
if nice -n 8 lean -j1 -DwarningAsError=true "$flanks/Wrong.lean" > "$flanks/wrong.log" 2>&1; then exit 1; fi
grep -Fq "error: unsolved goals" "$flanks/wrong.log"
grep -Fq "error: Application type mismatch" "$flanks/wrong.log"
grep -Fq "second.mp near" "$flanks/wrong.log"
grep -F '⊢ ↑r * (4 / 3) = ↑r' "$flanks/wrong.log"
grep -F 'Compatible E e.1 !e.2' "$flanks/wrong.log"
grep -F 'second.mp near' "$flanks/wrong.log"
```
