# The cap and core across one seam

[Matching](Matching.lean) characterizes the two inputs to
[Radial.glue](../radial/Global.lean). Fix an end of a tube in the pinned
`SphericalCutCapTransition` and a speed `0 < v ≤ 4/3`. In the
two-sided cylinder with angular variable `p ∈ S²` and `|t| < 1/2`,
[paste](Map.lean) uses the given capping maps.

* For `t ≤ 0` it takes the cap point of radius `1+t` in direction `p`.
* For `t ≥ 0` it takes the surviving core point at signed tube height
  `±(1+vt)`. The sign comes from the end and the angle from the
  attaching diffeomorphism.

The [positive side](Core.lean) avoids every removed band by tube
disjointness and injectivity. The formulas agree by `boundary_eq`.
The map is continuous everywhere and [smooth](Smooth.lean) away from
height zero. Write `SmoothSeam` for smoothness at all `(p,0)`.

## Exact criterion

For this fixed end and speed the following conditions are equivalent.

1. The explicit paste satisfies `SmoothSeam`.
2. [Bicollar](../radial/Bicollar.lean) holds. A local diffeomorphism
   with those formulas exists around every point of the join.
3. [FitsAtSpeed](../radial/Fit.lean) holds. A local diffeomorphism
   into the old manifold respects the paired core and annulus points.

[Half](Half.lean) includes the closed positive half-cylinder with
`0 ≤ t ≤ 1/4`. Its derivative is onto even at zero. [Rank](Rank.lean)
proves that the paste restricted to this half has injective derivative
by the two smooth embeddings of the core and the old tube coordinates.
Whenever the paste is smooth at the seam, the chain rule transfers
injectivity to its full derivative. The inverse function theorem then
gives [the chart](Bicollar.lean). Conversely, the inverse of a matching
chart, composed with the original tube, agrees with the paste near
zero by continuity and the two formulas.

[Unique](Unique.lean) proves that once one speed works, every other
speed fails smoothness at **every** point of that seam. In the
inverse chart for speed `w`, a [probe](Probe.lean) through the paste
for speed `v` has transverse coordinate `wt` on the cap and `vt` on
the core. Differentiability forces `v = w`. Thus the old affine
compatibility at speed `4/3` excludes a unit-speed fit.

[Trace](Trace.lean) uses this reduction at every legal leaf of a
source component with trivial fundamental group. Given seam smoothness
at both ends, with independent speeds, it returns marked ball charts
and a diffeomorphism from their connected sum quotient onto the stage.
It retains the exact cylinder formula and the adjusted annulus maps.

This leaves the existence of smooth seams open. The pinned
`SphericalCapping` fields give smooth embeddings on each side and
agreement of values on the attaching sphere. The proof uses no
assumption of a matching normal derivative to construct the continuous
paste. To obtain the diffeomorphism one still needs two-sided
smoothness. Uniqueness gives no existence result and rules out no
more general angular or nonlinear collar adjustment. Orientation and
identification with the canonical oriented sum remain open.

## Replay

From the repository root after [radial](../radial/), retain the output
variables. The two proofs in [transfer.omg](transfer.omg) handle
cancellation along a split surjection. [Transfer](Transfer.lean)
compares their saved Psi types and proof bodies with independent Lean
terms. [Rank](Rank.lean) applies the recovered proofs to tangent maps.
The path check follows the final proof through both new declarations
and [twelve earlier ones](dependencies.txt). The geometry is in Lean.
Axiom guards allow only `propext`, `Classical.choice` and `Quot.sound`.

```bash
set -euo pipefail
src=landmarks/poincare/germ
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
prevRadial=${radial:?Keep the radial output directory}
cmp landmarks/poincare/interiors/dependencies.txt "$prevRadial/dependencies.txt"
germ=$(mktemp -d .out/poincare/germ.XXXXXXXX)
echo "$germ"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$germ:$PWD/$prevRadial:$PWD/$before:$PWD/$previousSum:$PWD/$priorInt:$PWD/$embedded:$PWD/$prior:$PWD/$previous:$PWD/$tree:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
receiver=receiver/target/debug/examples/definitions
cat "$src/transfer.omg" receiver/envelope.omg > "$germ/Input.omg"
nice -n 8 "$omega" --emit-psi "$germ/Input.psi" "$germ/Input.omg"
"$receiver" module "$germ/Input.psi" > "$germ/transfer.json"
{
  echo 'import Radial'
  cat "$src/Transfer.lean"
  for file in Core Map Smooth Half Rank Bicollar Probe Unique Trace; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$germ/Germ.lean"
nice -n 8 lean -j1 -DwarningAsError=true -R "$germ" -o "$germ/Germ.olean" \
    "$germ/Germ.lean" > "$germ/proof.log"
awk '/^Omega path Poincare.Germ.along / {print $NF}' "$germ/proof.log" | LC_ALL=C sort > "$germ/dependencies.txt"
cmp "$src/dependencies.txt" "$germ/dependencies.txt"
cat "$germ/proof.log"
cp "$src/Matching.lean" "$germ/Matching.lean"
nice -n 8 lean -j1 -DwarningAsError=true -R "$germ" -o "$germ/Matching.olean" \
    "$germ/Matching.lean"
```

The controls duplicate a lift in Omega, introduce a valid redundant
double reversal in the compiled proof, and use the negative half of
the tube as though it were retained core.

```bash
sed 's/cancel(lift(x), lift(y),/cancel(lift(y), lift(y),/' "$germ/Input.omg" > "$germ/Duplicate.omg"
if nice -n 8 "$omega" --check "$germ/Duplicate.omg" > "$germ/duplicate.log" 2>&1; then exit 1; fi
grep ArgumentTypeMismatch "$germ/duplicate.log"

sed 's/half(lift(y)), h,/half(lift(y)), flip(full(y), full(x), flip(full(x), full(y), h)),/' \
    "$germ/Input.omg" > "$germ/Detour.omg"
nice -n 8 "$omega" --emit-psi "$germ/Detour.psi" "$germ/Detour.omg"
"$receiver" module "$germ/Detour.psi" > "$germ/detour.json"
sed 's@transfer.json@detour.json@' "$src/Transfer.lean" > "$germ/Detour.lean"
if nice -n 8 lean -j1 "$germ/Detour.lean" > "$germ/reject.log" 2>&1; then exit 1; fi
grep 'different compiled proof body for Poincare.Germ.Reference.transfer_rank' "$germ/reject.log"

{
  echo 'import Germ'
  sed -n '/^namespace /,/^variable (a /p' "$src/Core.lean"
  sed -n '/^theorem core_side /,/^$/p' "$src/Core.lean" |
    sed 's/^theorem core_side /theorem wrong_side /; s/(h : 0 ≤ q.2.val)/(h : q.2.val ≤ 0)/'
  echo 'end Poincare.Germ'
} > "$germ/Wrong.lean"
if nice -n 8 lean -j1 -DwarningAsError=true "$germ/Wrong.lean" > "$germ/wrong.log" 2>&1; then exit 1; fi
grep -F '↑q.2 ≤ 0' "$germ/wrong.log"
grep -F 'mul_nonneg (LT.lt.le v.property.left) h' "$germ/wrong.log"
```
