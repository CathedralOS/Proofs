# Clearing denominators of a finite family

`Quadratic.Level.Finite.clear_family K v` produces one positive natural number r for the given finite family v of finite adeles. Multiplying every entry by the diagonal image of r makes every component integral. For a matrix use the product of the two finite index types.

For each adele only finitely many places are exceptional. At each such place Mathlib supplies a nonzero algebraic integer clearing that component. Multiply those denominators, then multiply across the finite family. The absolute norm of the resulting principal ideal is a positive rational integer in that ideal, so it still clears the family.

The order of quantifiers matters. `ClearingChecks.lean` proves that any fixed positive r fails on the diagonal element 1/(2r), then audits the axioms.

From the repository root with the pinned Lean toolchain and `FiniteLattice` plus Mathlib on `LEAN_PATH` run

```sh
src=landmarks/riemann/construction/clearing
out=$(mktemp -d "$PWD/.out/clearing.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
for m in ClearAdeles ClearingChecks; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$m.olean" "$src/$m.lean" || exit 1
done
```
