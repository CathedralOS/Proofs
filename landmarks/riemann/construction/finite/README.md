# Principal congruences in the finite adeles

[FinitePrincipal](FinitePrincipal.lean) supplies four fields of the
[principal stabilizer argument](../../inequality/ramification/stabilizer/).
Use `A D`, `embed D`, `J D` and `integral D` in the namespace
`Quadratic.Level.Finite`. The ring is Mathlib's restricted product over
all finite places of the concrete field $E$. The additive subgroup is
$J=\pi_M\prod_v\mathcal O_v$. The generator is the conjugate of the
record's `piMBar`. The lemma `scale_eq_star` verifies that conjugating
before or after extending the quadratic base gives the same element,
matching [the pinned definition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean#L62-L81).

[FiniteLattice](FiniteLattice.lean) proves, for any number field and
nonzero scale $s$, that the diagonal image of $a$ lies in
$s\prod_v\mathcal O_v$ exactly when $a=sq$ for an algebraic integer $q$.
The key step applies `mem_integers_of_valuation_le_one` to $a/s$.
No size bound on $s$ is needed.

[FiniteReduction](FiniteReduction.lean) also identifies the quotient
of the integral adeles by an integral scale with the product of the
local quotients. The proof lifts any tuple of residues by assembling
integral representatives. [FiniteTests](FiniteTests.lean) specializes
the kernel to $J$ and proves three facts.

- An arbitrary finite adele belongs to $J$ iff every component satisfies
  $|x_v|_v\le |\pi_M|_v$.
- Once integrality everywhere is known, only finitely many local
  reductions remain. Their places lie over the two auxiliary primes.
- The integral adele $1$ lies outside $J$. This checks why the principal
  factor matters.

[FiniteResidue](FiniteResidue.lean) proves that **ordinary residue fields
suffice**. Both auxiliary primes split without ramification and the two
primes are distinct. Hence no prime ideal divides the generator twice.
For an integral adele, membership in $J$ is equivalent to vanishing in
the residue field of each prime dividing $π_M$.

These statements concern the ambient ring and the congruence subgroup
of its additive group. The definite matrix representation and its
conjugated diagonal congruences still need to be realized.

## Replay

Complete the [residue replay](../residues/#replay) and retain its
exported `LEAN_PATH`. From the Proofs root use the pinned tools.

```sh
set -e
(cd .out/upstream/mathlib4
 nice -n 10 lake exe cache get Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing \
   Mathlib.NumberTheory.NumberField.House)
src="$PWD/landmarks/riemann/construction/finite"
run=$(mktemp -d "$PWD/.out/finite.XXXXXXXX")
cp "$src"/*.lean landmarks/riemann/inequality/ramification/stabilizer/PrincipalSize.lean "$run/"
export LEAN_PATH="$run:$LEAN_PATH"
for name in PrincipalSize FiniteLattice FinitePrincipal FiniteReduction FiniteTests FiniteResidue; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$run" \
    -o "$run/$name.olean" "$run/$name.lean"
done
```
