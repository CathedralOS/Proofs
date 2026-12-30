# Coefficient actions and the dimension of forms

[CoefficientAction](CoefficientAction.lean) turns any homomorphism to a
complex unitary matrix group into a representation on the coordinate
space. The column action preserves the sum of squared coordinate norms.
If the homomorphism is injective, the representation is faithful.

For the [standard group](../unitary/) at each complex embedding, use
the inverse of the identification with the rational image, then map
the matrix entries along the embedding. This supplies a faithful action
on $k$ coordinates where $k$ is the matrix size.

## Dimension

[FormDimension](FormDimension.lean) proves that an arbitrary coefficient
representation of dimension $d$ gives a space of equivariant forms of
dimension $hd$, where $h$ is the [class number](../grid/).
[Evaluation](../classes/ClassForms.lean) gives the linear equivalence.
Finiteness of the class set follows from the integral grid argument.
There is at least one class, represented by the identity.

For $d>0$ the dimension is positive and at most the
[class bound](../denominators/) times $d$. The theorem `standard_forms`
instantiates positivity for the faithful action. The zero-dimensional
control shows why the positivity hypothesis matters.

## Scope

The [pinned vector kernel](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Norms/VectorKernel.lean#L1-L25)
uses a weight representation determined by column counts and determinant
exponents. [WeightChecks](../weights/WeightChecks.lean) proves the source
has strictly more coordinates than the standard action. [Symmetric powers](../symmetric/)
realize the corresponding degrees and [Schur matrices](../schur/) give the
change of basis. The [analytic and Hecke estimates](../#remaining-estimates)
remain open.

## Replay

After the [grid replay](../grid/#replay), retain the exported
`LEAN_PATH` and set `forms` to the absolute directory printed by
`--forms`. From the repository root run

```sh
src=landmarks/riemann/inequality/ramification/coefficients
out=$(mktemp -d "$PWD/.out/coefficients.XXXXXXXX")
export LEAN_PATH="$out:${forms:?forms evidence directory}:$LEAN_PATH"
for unit in CoefficientAction FormDimension CoefficientChecks; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean" || exit 1
done
```

[CoefficientChecks](CoefficientChecks.lean) verifies the axiom sets and
traces the proof through the class bound, the representation and both
saved Omega lemmas `norm_image` and `recover_image`.
