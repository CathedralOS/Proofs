# Coefficients on the source unitary group

The [standard group](../unitary/) has rank $k=r+1-m$, matching $X_0$ in the
[pinned spanning argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/SeriesPeriod.lean#L696-L710).
At the source, the determinant exponent is zero. Only columns of height
one contribute. Their number is $a$ on the active places and zero elsewhere.
Each active place therefore contributes a symmetric power of degree $a$,
and every other place contributes one coordinate.

## Checked statements

* [SourceWeights](SourceWeights.lean) specializes the parameters to actual
  `New.Data`. The symmetric words and monomial exponents correspond by
  `symEquiv`. The product index has exactly
  $\binom{k+a-1}{a}^{\operatorname{towerDeg}(s)}$ elements.
* [WeightPlaces](WeightPlaces.lean) identifies the labels with the infinite
  places of the concrete cyclotomic field over $\mathbb{Q}(i\sqrt d)$.
  The chosen embeddings extend the inclusion of the quadratic field in
  $\mathbb C$. A label $u$ sends the chosen root of unity to the $u$-th
  power of its image under the fixed lift. Upstream
  [weightRep](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean#L101-L106)
  acts through the entrywise conjugates of these embeddings.
* [SingleRow](SingleRow.lean) reduces a product of column determinants to
  a monomial in first-column variables. [RowBasis](RowBasis.lean) selects
  one representative for each exponent vector and proves independence
  and spanning. In any such basis the expansion coefficient is one exactly
  when the two multiplicities agree. This identifies the polynomial basis.
  The unitary normalization and representation action are separate steps.
* [WeightBounds](WeightBounds.lean) cancels $(k-1)!$ against each binomial
  coefficient, leaving a descending product of length $k-1$. For $f$ places
  and dimension $d$, `factorial_log` proves
  $\log d + f\log((k-1)!)\le(1+2\cdot10^{-12})(k-1)f\log b$.
  Under the same $45\le\log b$ condition, `factorial_pinned` recovers
  the [upstream bound](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/FillingAdmissible.lean#L207-L220)
  with coefficient $5/4$ and rank $k$.
* [WeightChecks](WeightChecks.lean) audits the axioms and rules out the two
  terminal ranks. It also proves that the source has more coordinates
  than the faithful standard action on $k$ variables.

## Replay

Retain the Lean environment from [coefficients](../coefficients/#replay)
and include the pinned Mathlib cache target
`Mathlib.Algebra.Order.Antidiag.FinsuppEquiv`. From the repository root run

```sh
src=landmarks/riemann/inequality/ramification/weights
out=$(mktemp -d "$PWD/.out/weights.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
for m in SourceWeights WeightPlaces WeightBounds SingleRow RowBasis WeightChecks; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$m.olean" "$src/$m.lean" || exit 1
done
```

The adapted source fragments are identified in their file headers.
The pinned project uses the [Apache 2.0 license](LICENSE).
