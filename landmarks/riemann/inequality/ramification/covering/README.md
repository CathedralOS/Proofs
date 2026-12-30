# A smaller covering radius by orthogonal rounding

Let $L$ be any additive subgroup of a real Euclidean space of finite
dimension $m$. Suppose every nonzero vector pairing integrally with $L$
has norm at least $\rho>0$. [ProjectionSteps](ProjectionSteps.lean)
proves that every point is within the following distance of $L$.

$$R_m=\frac{\sqrt{1^2+\dots+m^2}}{\rho}\le\frac{m^{3/2}}{\rho}.$$

This improves the [pinned covering estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean#L155-L189)
$m^2/\rho$ strictly for $m>1$. The comparison concerns radii only.

## Argument

1. Use the pinned Minkowski argument to get a vector $b$ of length
   less than $2m/\rho$ in positive dimension. The dual of the orthogonal
   projection of $L$ into $b^\perp$ embeds in the dual of $L$.
2. Apply induction to that projection. [AxisRounding](AxisRounding.lean)
   rounds the coefficient along $b$ to a nearest integer. The projection
   error is perpendicular to this rounding error. Pythagoras bounds the
   **extra squared error** by $m^2/\rho^2$.
3. [ShortSpan](ShortSpan.lean) proves that vectors up to any cutoff
   greater than $2R_m$ span over the reals. [CoverChecks](CoverChecks.lean)
   verifies that a smaller universal factor would fail for general covering
   sets, using $\{0\}\cup\{x\in\mathbb R: |x|\ge2\}$ with radius one.

Applying this to [arithmetic frames](../frames/) still requires the
dual minimum and a comparison between real and number-field spans.

## Source and replay

The [Omega reader](sources/main.omg) consumes the complete pinned
957-line file. It emits lines 63–154, adds Mathlib imports, qualifies
`Matrix.mul_apply` and `Matrix.one_apply` at lines 142 and 144 for
Lean 4.36, and closes the namespace and section. The first-vector
argument is rechecked Lean from the upstream Apache-2.0 source.
The reader checks line lengths at the edits and the total line count.
The two digest checks cover both complete streams. Discard partial output
on failure.

Run from the root in Bash with the pinned compiler and Mathlib cache.

```bash
set -eu
src=landmarks/riemann/inequality/ramification/covering
out=$(mktemp -d "$PWD/.out/covering.XXXXXXXX")
echo "$out"
pin=72fead102f663d5c7a407964a13dc0cf9d977207
file=grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean
git -C .out/upstream/grh-lean show "$pin:$file" > "$out/pinned.lean"
echo "102aa8e022f206f0e9c2ab43b89140b906c71c20517fc52f1a8e3aec284345ec  $out/pinned.lean" | sha256sum -c -
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
(
  cd "$src/sources"
  "$omega" run build.omg < "$out/pinned.lean" > "$out/FirstVector.lean"
  if "$omega" run build.omg < /dev/null > "$out/short.lean" 2> "$out/refusal.log"; then exit 1; fi
  grep -Fq 'Psi exit 65' "$out/refusal.log"
)
echo "$(cat "$src/sources/output.sha256")  $out/FirstVector.lean" | sha256sum -c -
(cd .out/upstream/mathlib4 && lake build Mathlib.Topology.Separation.Connected)
export LEAN_PATH="$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)"
units=(FirstVector AxisRounding ProjectionSteps ShortSpan CoverChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  if test "$unit" != FirstVector; then cp "$src/$unit.lean" "$out/"; fi
  lean -j1 -DwarningAsError=true -R "$out" -o "$out/$unit.olean" "$out/$unit.lean"
done
```
