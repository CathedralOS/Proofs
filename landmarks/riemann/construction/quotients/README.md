# Sizes of integral adelic quotients

For a number field K and nonzero algebraic integer t, the product of the integral completions modulo t is finite. Its cardinality is the absolute norm of the ideal (t).

* `FiniteQuotient.lean` provides `Quadratic.Level.Finite.finite_quotient K ht`. Approximation at a single place gives a surjection from the global quotient to that local factor. The product injects into the factors supported on the finitely many primes dividing t.
* `QuotientSize.lean` provides `residueEquiv K ht` and `card_quotient K ht` in the same namespace. At each place the kernel of local reduction on global integers is the prime raised to its multiplicity in (t). The Chinese remainder theorem then gives one global representative for the whole tuple. The diagonal divisibility criterion identifies the global kernel with (t).
* `QuotientChecks.lean` checks the axiom allowlist and three boundary cases. Level one has a single class, level zero has infinitely many classes, and level four has exactly four raised to the integral rank of K.

Run in the repository root with `FiniteReduction.olean` and its dependencies on `LEAN_PATH` and the pinned Lean toolchain on `PATH`.

```sh
src=landmarks/riemann/construction/quotients
out=$(mktemp -d "$PWD/.out/quotients.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
for m in FiniteQuotient QuotientSize QuotientChecks; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$m.olean" "$src/$m.lean" || exit 1
done
```

The approximation proof adapts the argument in [grh-lean, Basic.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/Basic.lean#L537-L562) under the [Apache 2.0 license](LICENSE). It uses the valuation of t directly as the approximation threshold.
