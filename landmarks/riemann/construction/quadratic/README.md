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

[The Omega source reader](sources/) expands the marked sections from the pinned
[imaginary quadratic field](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean)
and [admissible data](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean)
of Luke Sernau and collaborators, under their
[Apache 2.0 license](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/LICENSE).
[The runner](check.py) verifies both stream digests, checks the Omega round
trip, rejects three changes to the divisibility proof and substitutes
the recovered Psi bodies into the Lean argument.
Lean also rejects removing the factor $d$ from the discriminant bound
and claiming that conjugation fixes $i$. See the generated modules in
the printed evidence directory.

## Measuring the splitting proof

On the upstream Lean 4.35 toolchain, the [two callers](Comparison.lean)
have the same hypotheses and conclusion. For a prime $d ≡ 7$ modulo 8
and a prime $p$ congruent to 1 modulo 4 and modulo $d$, produce two ideals
of norm $p$ whose product is $(p)$. Both use the upstream `New.QuadField`
and the same norm and conjugation lemmas.

The [finite-place route](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L336-L346)
chooses a place over $p$, computes its norm by the quadratic character
and rules out inertia. That route needs only the congruence modulo $d$.
We keep the congruence modulo 4 in both signatures because the direct
argument uses it and the level primes satisfy it.

| Compiled type and body nodes | Via finite places | Direct divisibility |
| --- | ---: | ---: |
| Comparison module alone | 4,758 | 13,460 |
| Also count the imported imaginary quadratic field module | 58,670 | 26,882 |
| All transitive dependencies | 20,456,977 | 17,773,276 |

Counting just the comparison module favors the first proof because it
imports most of its argument. The direct proof saves **13.12%** across
the full dependency graph of this splitting lemma. Both graphs use
`propext`, `Classical.choice` and `Quot.sound`. A larger argument might
already need the same residue-degree lemmas elsewhere, so this figure
does not predict the saving across GRH.
[The record construction](../record/splitting/) uses this argument
inside the full existence proof.

[The comparison](compare.py) reuses the [compiled dependency visitor](../../../../tools/dependencies/).
It checks the Omega source and its round trip, then compiles both
callers in the same Lean module and counts each reached declaration once
per root. See the [recorded counts and input hashes](comparison.json).

With [the pinned grh-lean checkout](../../README.md#reproduce) and
the pinned Omega compiler built, use the upstream **Lean 4.35.0** toolchain
for this experiment. Its Mathlib pin is `56a00585`. From the Proofs root
with the matching `lean`, `leanc` and `lake` executables on PATH, run

```sh
(cd .out/upstream/grh-lean/grh && lake exe cache get && \
  lake build Lib.General.NumberTheory.ImaginaryQuadraticField)
python -B landmarks/riemann/construction/quadratic/compare.py --check
```

This only needs the indicated upstream module and its imports.
The joint conditional proof above continues to use Lean 4.36.0.
