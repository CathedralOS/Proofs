# PL coordinates over compact overlaps

`Approximation.smoothing_compact` replaces the global manifold
approximation premise of [Smoothing.lean](../Smoothing.lean) by
`CompactStraightening`. It still uses the compact PL smoothing model.

The remaining local problem concerns a single open subset O of the unit
ball in Euclidean three-space, a finite PL atlas on O whose chart targets
lie in the same ball, and a nonempty compact subset K of O. Find an open
embedding q of O moving every x by less than half its distance to the
complement. For each chart a, the map q ∘ a⁻¹ must be piecewise affine
locally at the chart coordinates of points in K. There is no condition
on its PL behavior elsewhere, no prescribed image, and no separate
piecewise-affine condition on the inverse.

* `of_manifold` specializes the old premise to the identity between two
  atlases on O. `compact_of_full` restricts its conclusion to K. These
  comparisons are separate from the proof using the weaker input.
* `fills` proves q maps O onto itself. Extension by the identity gives a
  continuous map. The image of the closed unit ball is compact. Inside
  O that image equals the open image of q. Each x lies in a connected
  ball in O containing q(x), hence belongs to the image.
* `extend` proves the inverse is continuous at the boundary, reusing
  the two Omega distance estimates. `uniform_fails` shows that replacing
  the boundary estimate by arbitrarily small uniform error can lose
  surjectivity and prevent extension by the identity.
* `compact_atlas` takes a finite cover by smaller open sets whose closures
  fit in the original charts. At each insertion `join` shrinks the old
  and new domains around their protected compact sets. The two closures
  intersect in a compact subset of the original overlap. The replacement
  changes only the new chart and needs PL control only on that subset.

`target_of_extinction` also needs controlled extinction. `target` uses
the [family supply](../families/) in its place. Both still assume the
local straightening statement and the compact PL smoothing model. The
new proofs are Lean.

## Replay

Run [secants](../secants/#replay) first and keep its `LEAN_PATH` and
output directory `W`. The checks guard axioms, proof references, the
uniform-error counterexample and paths to the earlier Omega declarations.

```bash
set -euo pipefail
secants=$W
S=landmarks/poincare/approximation
W=$(mktemp -d .out/poincare/approximation.XXXXXXXX)
units=(AtlasStraightening AtlasEndpoints)
nice -n 12 lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$S/$unit.lean" "$W/"
  nice -n 12 lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 -DmaxHeartbeats=400000 \
    -R "$W" -o "$W/$unit.olean" "$W/$unit.lean" > "$W/$unit.log" 2>&1 ||
    { grep 'error' "$W/$unit.log" | head -25; exit 1; }
done
for root in target_of_extinction target; do
  awk -v root="Poincare.Approximation.$root" '$1=="Omega" && $2=="path" && $3==root {print $NF}' \
    "$W/AtlasEndpoints.log" | LC_ALL=C sort > "$W/$root.txt"
done
cmp "$secants/from_secants.txt" "$W/target_of_extinction.txt"
cat "$secants/from_secants.txt" "$secants/smooth_of_families.txt" |
  LC_ALL=C sort -u | cmp - "$W/target.txt"
```

## Check the full proof paths

The [family endpoint](target.json) uses 74,753 declarations and
29,300,071 expression nodes including imported mathematics. The
[walker](../../../tools/dependencies/#check-a-list-of-proof-dependencies)
found all 37 expected Omega declarations in proof bodies. No additional
`Transported` declaration occurs through types or structural references.
Retain `W` and `LEAN_PATH` and use the compiled walker in `build`.

```sh
set -eu
atlas=$W
"$build/closure" "$PWD/$atlas" AtlasEndpoints --audit Poincare.Approximation.target \
  Transported "$atlas/target.txt" > "$atlas/target.json"
cmp landmarks/poincare/approximation/target.json "$atlas/target.json"
```
