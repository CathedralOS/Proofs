# Constructing the number fields

[Realize.lean](Realize.lean) builds the [field data](../record/Fields.lean)
for every fixed choice of cutoff. It uses the actual rings of integers
of $K=ℚ(√{-d})$ and $E=K(ζ_q)$, with $q=q₁(s)$, the ideal class group of
$K$ and the root discriminant of $E$.

The theorem `Criterion.fromQuadratic` derives all five pinned Riemann and
Dirichlet statements under **one remaining premise**. There must be a
cutoff, depending only on the parameters, for which the
[local estimates](../../criterion/Stabilizers.lean) hold for every
admissible record with $\log b ≥ 45$. This premise includes constructing
a system of forms, estimates on the finite group action and the
short-form, index and long-form bounds. The record still models places
using finite unit coordinates. There is no proof here of the estimates
on a concrete system of lattices.

## Why the level primes split

Let $p$ be a prime congruent to 1 modulo $q₂(s)^2$. In particular,
$p ≡ 1$ modulo both $4$ and $d$. Quadratic reciprocity gives
$r^2 ≡ -d$ modulo $p$. Write $z = r + √{-d}$. Then $p$ divides
$z\bar z$.

If $p$ were prime in the ring of integers of $K$, it would divide one
of these factors. Since conjugation fixes $p$, it would divide both,
and hence their difference $2√{-d}$. [Omega proves this implication](conjugate.omg).
Its [Lean application](Split.lean) takes ideal norms. It would follow that
$p^2$ divides $4d$, impossible for this prime. Thus $(p)$ factors into
two proper ideals. Their norms multiply to $p^2$ and neither is 1, so
both are $p$.

This direct argument avoids calculating the residue degrees of all
finite places. It supplies the exact splitting property used by
[the class-group argument](../record/principal.omg). When a product
is principal, [the norm identity](Field.lean) converts an ideal generator
into the required element.

## The cyclotomic extension

[Tower.lean](Tower.lean) embeds $E$ into the cyclotomic field of order
$qd$ using a quadratic Gauss sum. Complex conjugation on the CM field
inverts roots of unity. A fourth root of unity of exact order four
supplies $i$ with $i^2=-1$ and $\bar i=-i$.

[Discriminant.lean](Discriminant.lean) proves $1 ≤ \mathrm{rd}(E) ≤ qd$.
For a polynomial vanishing at an integral field generator, the value of
its derivative belongs to the different. Apply this first to the quadratic
generator $(1+√{-d})/2$ and then to $X^q-1$ over $K$. This puts $d$ and
$q$ in the respective differents. Transitivity puts $qd$ in the absolute
different of $E$. Comparing ideal norms gives the upper bound.

## Reproduce

Prepare the [moment and stabilizer checks](../../criterion/#reproduce).
Cache the additional Mathlib dependencies, then run the joint check.

```sh
(cd .out/upstream/mathlib4 && lake exe cache get \
  Mathlib.NumberTheory.NumberField.CMField Mathlib.NumberTheory.NumberField.ClassNumber \
  Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity \
  Mathlib.NumberTheory.NumberField.Cyclotomic.Basic \
  Mathlib.NumberTheory.NumberField.Cyclotomic.Galois)
python -B landmarks/riemann/criterion/saved.py --quadratic --check
```

[The runner](check.py) expands the marked sections from the pinned
[imaginary quadratic field](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean)
and [admissible data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean)
of Luke Sernau and collaborators, under their
[Apache 2.0 license](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/LICENSE).
It checks the Omega round trip, rejects three changes to the divisibility
proof and substitutes the recovered Psi bodies into the Lean argument.
Lean also rejects removing the factor $d$ from the discriminant bound
and claiming that conjugation fixes $i$. See the generated modules in
the printed evidence directory.
