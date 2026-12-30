# Matching radial speeds at a cut

[Radial.along](Trace.lean) extends the [cylinder](../cylinder/) and
[flank](../flanks/) constructions at every legal leaf. Given a tube
in a source component of trivial fundamental group, choose independent
outer speeds `0 < v, w ≤ 4/3` for its two ends. The new connected sum
homeomorphism preserves both closed bases and agrees with the earlier
map throughout the central quotient collar. It is locally
diffeomorphic away from the two original ports.

## The correction

Set `χ(r) = Real.smoothTransition (4r − 2)`. On the cap annulus with
radius `1/4 ≤ r ≤ 1`, replace `r` by

```text
ρᵥ(r) = r + (1 − r)(1 − 3v/4)χ(r).
```

[Speed](Speed.lean) and [Line](Line.lean) prove positive derivative,
surjectivity and a smooth inverse on the real line. The adjustment
fixes radii through `1/2`. From `3/4` onward the unsigned tube height
is exactly `(4ρᵥ(r) − 1)/3 = 1 + v(r − 1)`. In particular, unit speed
gives height `r` and removes the fixed speed mismatch detected by
[Flanks.speed](../flanks/Speed.lean).

[Annulus](Annulus.lean) transports the change through polar coordinates
as a diffeomorphism of the open annulus. [Piece](Piece.lean) and
[Sew](Sew.lean) glue the adjusted closed annuli to the bases and check
all cross-piece identifications. [Center](Center.lean) proves agreement
on the original collar. [Off](Off.lean) checks the rest of the open
sets in the pinned `csChartedSpace` atlas.

## What still needs proof

[Radial.glue](Global.lean) gives a global diffeomorphism if both ends
satisfy [FitsAtSpeed](Fit.lean). The inputs can be supplied independently.

* At speed `4/3`, the previous [Compatible](../flanks/Port.lean)
  condition suffices and the radial map stays unchanged.
* At any speed in the stated range, [Bicollar](Bicollar.lean) suffices.
  Around each spherical direction, require a local diffeomorphism
  into the capped manifold that uses cap radius `1+t` for small negative
  `t` and the surviving core at signed tube height `±(1+vt)` for small
  positive `t`. Angles use the given attaching diffeomorphism.
  [Tube](Tube.lean) proves regularity on the original manifold.
  [Chart](Chart.lean) and [Join](Join.lean) carry this local comparison
  back to the quotient.

The two-sided chart is an additional smoothness hypothesis. Matching
one transverse derivative alone does not supply it. Deriving suitable
charts from the pinned capping data, handling orientation and obtaining
the canonical smooth connected sum remain open.

## Replay

From the repository root after [flanks](../flanks/), retain its output
variables. The five axiom guards cover `off`, `glue`, `along`,
`fits_of_bicollar` and `speed_at_port`. The new analysis and geometry
are in Lean. The path comparison checks the same twelve saved Omega
declarations from the earlier proof.

```bash
set -euo pipefail
src=landmarks/poincare/radial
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
before=${flanks:?Keep the flanks output directory}
cmp landmarks/poincare/interiors/dependencies.txt "$before/dependencies.txt"
radial=$(mktemp -d .out/poincare/radial.XXXXXXXX)
echo "$radial"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$radial:$PWD/$before:$PWD/$previousSum:$PWD/$priorInt:$PWD/$embedded:$PWD/$prior:$PWD/$previous:$PWD/$tree:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import Flanks'
  for file in Speed Line Shell Annulus Piece Sew Support Outer Center Off Bicollar Tube Graph Chart Fit Join Global Trace; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$radial/Radial.lean"
nice -n 8 lean -j1 -DwarningAsError=true -R "$radial" -o "$radial/Radial.olean" \
    "$radial/Radial.lean" > "$radial/proof.log"
awk '/^Omega path Poincare.Radial.along / {print $NF}' "$radial/proof.log" | LC_ALL=C sort > "$radial/dependencies.txt"
cmp landmarks/poincare/interiors/dependencies.txt "$radial/dependencies.txt"
cat "$radial/proof.log"
```

The controls substitute the affine profile where unit speed is required
and use the near port hypothesis at the far end.

```bash
{
  echo 'import Radial'
  sed -n '/^namespace /,/^variable (x /p' "$src/Global.lean"
  sed -n '/^theorem unit_height /,/^$/p' "$src/Fit.lean" |
    sed 's/unit_height /wrong_height /; s/slide unit/slide affine/; s/simp \[unit\]/simp [affine]/'
  sed -n '/^theorem glue /,/^$/p' "$src/Global.lean" |
    sed 's/^theorem glue /theorem wrong_port /; s/rfl) far d right/rfl) near d right/'
  echo 'end Poincare.Radial'
} > "$radial/Wrong.lean"
if nice -n 8 lean -j1 -DwarningAsError=true "$radial/Wrong.lean" > "$radial/wrong.log" 2>&1; then exit 1; fi
grep -F '⊢ (if s = true then 1 + 4 / 3 * (↑z.2 - 1)' "$radial/wrong.log"
grep -F 'FitsAtSpeed E e.1 e.2 v' "$radial/wrong.log"
grep -F 'FitsAtSpeed E e.1 (!e.2) w' "$radial/wrong.log"
```
