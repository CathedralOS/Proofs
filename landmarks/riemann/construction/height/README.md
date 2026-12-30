# Bounded integral entries

`HouseBounds.lean` works over an arbitrary number field K. Here the house of x is the largest absolute value of a complex conjugate of x.

* `Quadratic.Level.Height.finite_elements K B` proves finiteness of the integral elements of house at most B. Reduction modulo any positive integer n larger than 2B separates them. If two residues agree, their difference is n times an algebraic integer. A nonzero quotient would have a conjugate of absolute value at least one, contradicting the diameter bound. The comparison uses the transported Omega proof [small_multiple](../../inequality/ramification/stabilizer/gap.omg).
* `Quadratic.Level.Height.clear K x` clears all denominators in a finite family with a single positive natural number. It uses the localization of the ring of integers at the nonzero rational integers.

`HouseChecks.lean` audits axioms and proves that dropping integrality allows infinitely many elements even inside the unit ball. The sequence of reciprocal positive integers witnesses this failure.

From the repository root, with the checked [`ReceiveGap.olean`](../../inequality/ramification/stabilizer/#replay), receiver and pinned Mathlib dependencies on `LEAN_PATH`, run

```sh
src=landmarks/riemann/construction/height
out=$(mktemp -d "$PWD/.out/house.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
for m in HouseBounds HouseChecks; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$m.olean" "$src/$m.lean" || exit 1
done
```
