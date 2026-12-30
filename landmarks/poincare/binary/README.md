# Normalize a marked sphere

[Normalize.lean](Normalize.lean) reduces arbitrary smooth binary gluing
to a change of angle at one fixed pole of the ordinary 3-sphere.
It works in three steps.

1. `move` transports the actual quotient across smooth coordinate
   changes. `of_fixed` pulls the two marked charts back to ordinary S³.
2. `normalize` carries any smooth marked chart on S³ to the
   stereographic chart at a given pole. Move the center, realize a
   positive local germ and shrink and restore the chart. If the
   determinant has negative sign, reflection through the polar axis
   negates the stereographic coordinates. In dimension three this
   reverses the sign.
3. `change_angle` uses a homeomorphism of the retained closed hemisphere
   with smooth inverse and smooth forward map in the interior. The map
   must change the angle on marked rays at unchanged radius for
   `1 ≤ r < 3/2`. The two interior maps and one full collar produce a
   smooth quotient equivalence. `canonical` supplies the result for the
   reference angle using the existing right unit on the lifted sphere.

Thus `from_filling` proves [Isotopy.Binary](../isotopy/) given
`Filling P`, existence of such a homeomorphism for every smooth
attaching map at a single pole P. This input remains explicit.
The [Euclidean shell](../shell/) suffices for the filling. Orthogonal
attaching maps satisfy it directly. The chart normalization itself uses
no filling premise.

## Replay

Keep the search path from [isotopy](../isotopy/#replay) and run at
the Proofs root. The final guards check the axiom sets of both results.

```bash
set -eu
binary=$(mktemp -d .out/poincare/binary.XXXXXXXX)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean Normalize
cp landmarks/poincare/binary/Normalize.lean "$binary/"
export LEAN_PATH="$PWD/$binary:$LEAN_PATH"
lean -j1 -DwarningAsError=true -R "$binary" -o "$binary/Normalize.olean" \
  "$binary/Normalize.lean"
```
