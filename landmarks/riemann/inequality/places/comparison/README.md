# From comparison operators to single-lift heights

[Criterion.fromComparison](FromComparison.lean) derives the five conditional
conclusions of [Criterion.fromThreshold](../../threshold/Tuned.lean) from
`∃ cutoff, Projection.ComparisonEstimates (Quadratic.fields cutoff)`.
`Projection.comparison` retains the estimate
`m · totalRemainder ≤ 5.00001 · f a log⁴ b`. The proof replaces the
single-lift height input to [the chain](../../short/FromChain.lean)
with estimates on vectors and a bound on the cost of clearing a projection.

[Keeping the smaller height cost](#nine-units-for-the-height) gives a
coefficient of **2.00001** under these same operator assumptions. The
[3.00001 route](../../weighted/) applies more generally when only the
coarser lift height is known.

[Glued rows](rows/) give a sharper height budget under explicit frame
hypotheses. The proof uses a recovered Omega orthogonality lemma and
keeps the coefficient through the ordered product.
[Tests on algebra generators](adjoints/) give the required symmetry and
range orthogonality. They allow noncommuting generators.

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

## Nine units for the height

Let $L=\log b$, $e=faL^3$ and $k=r+1-m$. Each comparison bounds the
single-lift height by $t$ times a sum of costs. Multiply this sum by $m$
and add back the main term $mk\,\mathrm{direction}$. The [cost proof](../ratios/Allowance.lean)
bounds the result by

$$12faL^2 + faL^2 + 2e + 6e \le 9e.$$

Here $r\le2k$ controls the projection cost and $13\le L$ pays for
both lower-order terms. The previous route relaxed $9e$ to $Le$ to
fit the general chain interface. [SystemData.tight](HeightCost.lean)
keeps $9e$. With the [weighted projection](../../weighted/) the budget
per target dimension, including a unit of reserve, becomes

$$\big(16 + 2\cdot1.000002(2H+2)\big)e\le2.00001 Le.$$

[Criterion.fromHeightCost](HeightCost.lean) and `Criterion.fromComparison`
take **identical operator inputs**. The following [costs](transitive.json)
include all compiled imports. Both routes use the same source for the
arithmetic estimates, including the explicit weakening on the older path.

| Conditional route | Declarations | Type nodes | Body nodes | Total nodes |
| --- | ---: | ---: | ---: | ---: |
| fromComparison | 87,126 | 8,357,493 | 23,393,163 | 31,750,656 |
| fromHeightCost | 87,106 | 8,351,801 | 23,384,232 | 31,736,033 |

The new proof saves 14,623 nodes across types and bodies. The two
closures share 87,070 declarations. The numerical improvement is much
larger than the reduction in Lean term size. Neither route supplies the
operators or establishes an unconditional bound.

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
cp landmarks/riemann/criterion/reports/chain.json "$out/"
export LEAN_PATH="$out:$(realpath "$work/run"):$(realpath "$evidence")"
(cd .out/upstream/mathlib4
for module in IntegralEigen ComparisonMaps ComparisonBounds FromComparison ComparisonChecks HeightCost HeightChecks; do
  nice -n 14 lake env lean -DwarningAsError=true -j1 -R "$out" \
    -o "$out/$module.olean" "$out/$module.lean" || exit 1
done) || exit 1
```

[ComparisonChecks](ComparisonChecks.lean) checks the endpoint type and
axioms, follows compiled proof bodies to the two determinant estimates
and Omega cancellation, and tests dimension one. Division by the local
prime cannot have clearing cost zero. Doubling cannot have energy cost
zero, and it attains cost `log 2`.

[HeightChecks](HeightChecks.lean) checks the common statement and its
distinction from the general chain input. It verifies the 47 saved Omega
dependencies, both determinant estimates and the weighted selection, and
rules out a call to the weaker estimate. To reproduce the total counts,
use the Lean walker compiled in the [threshold comparison](../../threshold/#full-dependency-cost)
and the `out` directory above.

```sh
export LEAN_PATH="$LEAN_PATH:$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)"
"$work/dependencies" "$out" HeightCost --compare \
  Criterion.fromComparison Criterion.fromHeightCost > "$out/cost.json"
cmp "$out/cost.json" landmarks/riemann/inequality/places/comparison/transitive.json
```
