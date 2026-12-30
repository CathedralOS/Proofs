# Heights of the twist factors

[Criterion.fromRatios](FromRatios.lean) derives the five conditional conclusions
of [Criterion.fromAdicPlaces](../Endpoint.lean) with both aggregate height
estimates replaced by factorizations and bounds on their individual factors.
The same twist is used throughout at each place.

- [Products](Products.lean) squares the half-integer power of the level.
  Coprimality makes it a local unit even for a negative exponent. Products
  over at most `5r` critical ratios cost at most `5r x₁` per pair of lifts.
- [Charges](Charges.lean) proves `2m²(5r)x₁ ≤ b` from the scale record.
  The square of the auxiliary scalar uses all `m²` pairs twice. The strict
  triangle uses only `m(m−1)/2` pairs, by transposing the off-diagonal entries.
- [Bounds](Bounds.lean) therefore charges the determinant quotient at most
  `t(b/4 + loss − main)`, improving the previous `t(b + loss − main)`.
  Here `t` is the dimension of the target, called `targetDim` upstream.
  The endpoint weakens this estimate to reuse the existing covolume proof.

[SingleLift](SingleLift.lean) gives a separate constructor for the single-lift
input to that estimate. Write `Z` for the determinant of the lift, `δ` for
the determinant of the compression and `ρ` for the normalized Hecke ratio.
Given `Z δ = Z₀ δ₀ ρᵗ`, [Compression](Compression.lean) uses the saved
[Omega cancellation proof](../../../reflection/factors/product.omg) to obtain
`Z₀/Z = (δ/δ₀)(ρ⁻¹)ᵗ`. Taking `δ₀` as a common denominator bounds the
height of the first factor. [Allowance](Allowance.lean) verifies the combined
cost `t(loss − main)/m` for the actual scales, with `k = r + 1 − m` and
`main = mk · direction`.

The [pinned source](../../../baseline.py) uses this argument in
`New/Determinant/Chain/Moduli.lean` (218–255),
`New/Determinant/Twist/LongForms.lean` (54–201) and
`New/OneLift/LiftVolumeHeight.lean` (729–780).
The proof here still requires the arithmetic twists, factor identities,
individual inverse ratio heights, compression determinant estimates and
nonvanishing. It does not construct the forms, projections or Hecke values.
The other assumptions of the [adic model](../README.md) remain.

## Check

After the [finite places check](../README.md#check), keep `work` and
`evidence` set to the absolute module directories. From the repository root

```sh
cp landmarks/riemann/inequality/places/ratios/*.lean "$work/"
cd .out/upstream/mathlib4
for module in Products Charges Bounds FromRatios RatioChecks Compression Allowance SingleLift; do
  LEAN_PATH="$work:$evidence" nice -n 14 lake env lean -j1 -R "$work" \
    -o "$work/$module.olean" "$work/$module.lean" || exit 1
done
```

[RatioChecks](RatioChecks.lean) checks the endpoint type, both bounds and
axioms, and shows why the prime dividing a level must be excluded. SingleLift
also checks the path through `Transported.cancel` and exhibits failure of
the determinant ratio identity when the comparison constant vanishes.
