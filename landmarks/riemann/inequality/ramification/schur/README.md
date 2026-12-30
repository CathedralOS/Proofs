# The one-row Schur action

[SchurAction](SchurAction.lean) constructs the coefficient matrices in
the unnormalized polynomial basis. [SourceGram](SourceGram.lean) proves
that these are the unique matrices satisfying the filling equation
for the [source weights](../weights/).

Write $F$ for the filling matrix, $M(g)$ for products of minors and
$R(g)$ for the [normalized action](../symmetric/) before enumeration.
For a multiset tuple $s$ write $d_s$ for the square root of the number
of words having those multiplicities, multiplied across the places.

$$
 M(g) F=F B(g),\qquad B(g)_{st}=d_s^{-1} R(g)_{st} d_t,
 \qquad F^* F=\operatorname{diag}(d_s^2).
$$

1. [RowMinors](RowMinors.lean) identifies height-one tableaux with
   words. Every determinant reduces to a single matrix entry.
2. [RowCoordinates](RowCoordinates.lean) extracts the coefficient of
   each monomial from the product polynomial. The coefficient is one
   when the counts agree and zero otherwise. This also holds in any
   independent tableau family admitting the expansion.
3. [OrbitGram](OrbitGram.lean) computes the raw Gram matrix and solves
   the local filling equation. [SourceMinors](SourceMinors.lean) takes
   the [rectangular tensor product](TensorMaps.lean) over all labels.
4. Each Gram diagonal entry is nonzero, so $F$ cancels on the left.
   The [Omega product law](../symmetric/restrict.omg) and uniqueness
   give multiplicativity. $B(g)$ preserves the weighted Gram matrix.
   The binary mixed orbit rules out replacing that matrix by the identity.

[A separate replay against the pinned definitions](reference/) checks
the filling coefficients, Gram diagonal and uniqueness for the actual
upstream basis. It uses the upstream compiler.

The comparison follows the [pinned tensor model](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/TensorModel.lean#L235-L254)
at the source, where all determinant twists vanish. These proofs use
local definitions. They do not import the upstream library or identify
its particular basis order, lift operators or Hecke system.

## Replay

After the [source replay](../symmetric/#replay-with-the-source-action),
retain the weight and coefficient directories on `LEAN_PATH`. Set
`sourceDir` to the absolute directory printed by `--source`.

```sh
src=landmarks/riemann/inequality/ramification/schur
out=$(mktemp -d "$PWD/.out/schur.XXXXXXXX")
export LEAN_PATH="$out:${sourceDir:?source evidence directory}:$LEAN_PATH"
for unit in OrbitGram RowMinors RowCoordinates TensorMaps SourceMinors SourceGram SchurAction SchurChecks; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean" || exit 1
done
```

[SchurChecks](SchurChecks.lean) traces the constructed action through
the minor and coefficient formulas, uniqueness and the saved Omega
proof, and checks the axioms of the comparison and the control.
