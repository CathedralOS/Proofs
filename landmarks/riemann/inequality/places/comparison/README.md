# From comparison operators to single-lift heights

[Criterion.fromComparison](FromComparison.lean) derives the five conditional
conclusions of [Criterion.fromThreshold](../../threshold/Tuned.lean) from
`∃ cutoff, Projection.ComparisonEstimates (Quadratic.fields cutoff)`.
`Projection.comparison` retains the estimate
`m · totalRemainder ≤ 5.00001 · f a log⁴ b`. The proof replaces the
single-lift height input to [the chain](../../short/FromChain.lean)
with estimates on vectors and a bound on the cost of clearing a projection.

## The calculation

For one lift write `L` for its injective map, `T` for the test map,
`P` for the projection in source coordinates and `U` for the comparison
operator. The source dimension is `t`, called `targetDim` upstream.
Set `Z = det(TL)` and `δ = det(PUL)`.

1. **Factorization.** Since `TLP = T`, the product `Zδ` is the determinant
   of `TUL`. This operator is assumed to be `ρ` times its untwisted value
   on every vector. [Taking determinants](ComparisonBounds.lean) gives
   `Zδ = Z₀δ₀ρᵗ`. Injectivity at the trivial twist proves `Z₀δ₀ ≠ 0`.
2. **Finite places.** For each nonzero lifted vector, divide by a
   coefficient of [largest local value](IntegralEigen.lean) in a finite
   separating family. Every coefficient is now integral and one is a unit.
   If `Λ` clears the projection on good integral vectors and `U` preserves
   integrality, every eigenvalue of `ΛPUL` has value at most one. Thus
   `|det Λ|ᵥ ≥ exp(−trβₚ)` gives `|δ|ᵥ ≤ exp(trβₚ)`.
3. **Infinite places.** At each complex embedding, the positive squared
   energy of a lifted eigenvector scales by the squared modulus of its
   eigenvalue. The [projection and comparison estimates](ComparisonMaps.lean)
   give `‖σ δ₀‖ ≤ exp(tA)`, with `A = 3fmb log² b`.

[The compression proof](../ratios/Compression.lean) uses the
[Omega cancellation lemma](../../../reflection/factors/product.omg)
to recover `Z₀/Z = (δ/δ₀)(ρ⁻¹)ᵗ`. The existing [single-lift cost](../ratios/SingleLift.lean)
then supplies the required height. This follows the
[pinned source](../../../baseline.py) in
`New/OneLift/LiftVolumeHeight.lean`, lines 46–86 and 633–780.

## Remaining inputs

[Operators and SystemData](ComparisonBounds.lean) still require arithmetic
realizations of the lift, test map and comparison operator, their pairing
identity, the energy and integral-vector estimates, clearing operators with
a summable local cost, and nonvanishing and inverse height of the normalized
Hecke ratio. The finite coordinate tests must be supplied for each place.
The proof does not construct these arithmetic objects. The chain
factorizations, individual critical ratios, auxiliary vectors and other
[short-span assumptions](../../short/) remain open.

## Check

Run the [chain replay](../../short/#replay) and retain `work` and
`evidence`. From the Proofs root with the pinned Lean toolchain

```sh
out=$(mktemp -d "$PWD/.out/comparison.XXXXXXXX")
cp landmarks/riemann/inequality/places/comparison/*.lean "$out/"
export LEAN_PATH="$out:$(realpath "$work/run"):$(realpath "$evidence")"
cd .out/upstream/mathlib4
for module in IntegralEigen ComparisonMaps ComparisonBounds FromComparison ComparisonChecks; do
  nice -n 14 lake env lean -DwarningAsError=true -j1 -R "$out" \
    -o "$out/$module.olean" "$out/$module.lean" || exit 1
done
```

[ComparisonChecks](ComparisonChecks.lean) checks the endpoint type and
axioms, follows compiled proof bodies to the two determinant estimates
and Omega cancellation, and tests dimension one. Division by the local
prime cannot have clearing cost zero. Doubling cannot have energy cost
zero, and it attains cost `log 2`.
