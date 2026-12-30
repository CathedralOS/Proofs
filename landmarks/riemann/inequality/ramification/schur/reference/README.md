# Checking the upstream Schur matrices

This challenge uses the [pinned project's own definitions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/TensorModel.lean#L183-L202)
in Lean 4.35.0. It is separate from the [local construction](../)
in Lean 4.36.0. Assume that each place has columns only at height one,
among heights below its rank.

| Checked result | Proof |
| --- | --- |
| [entry](BasisIndicator.lean) | Products of minors are monomials of coefficient one. Extracting a coefficient from the expansion in the chosen upstream basis gives the indicator of polynomial equality. |
| [gram](ReferenceGram.lean) | The upstream Weyl Gram matrix is diagonal. Each entry counts fillings giving that basis polynomial. |
| [schur_unique](ReferenceGram.lean) | The upstream Schur matrix is the unique solution of the filling equation. The positive definite Gram matrix cancels on the left. |
| [two_rows](HeightTwo.lean) | A two-row minor evaluates to zero at all ones. No monomial of coefficient one does. |

The imported claims are used only in this reference check. They provide
no evidence of a native Omega proof. The two builds do not exchange
compiled terms. A common serialized basis correspondence and the
comparison of lifted forms are still open. Nothing here requires or
checks the upstream RH or GRH endpoints.

## Replay

Follow the [source checkout instructions](../../../../#reproduce)
for the readable edition. With its pinned Lean and Lake on PATH and
the dependencies from its manifest installed, prepare just the kernel
module from the Proofs root.

```sh
(cd .out/upstream/grh-lean/grh && unset LEAN_PATH && lake build Lib.GLn.SchurModule.WeylKernel)
```

In the same toolchain, check the revisions and use a fresh output directory.

```bash
set -e
ref="$PWD/.out/upstream/grh-lean/grh"
test "$(git -C "$ref" rev-parse HEAD)" = 72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git -C "$ref/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
git -C "$ref" diff --exit-code HEAD -- src lake-manifest.json lakefile.toml lean-toolchain
src=landmarks/riemann/inequality/ramification/schur/reference
out=$(mktemp -d "$PWD/.out/reference.XXXXXXXX")
paths=$(cd "$ref" && unset LEAN_PATH && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$paths"
for unit in BasisIndicator HeightTwo ReferenceGram; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean" || exit 1
done
```

The check rejects axioms outside `propext`, `Classical.choice` and
`Quot.sound` on all four results.
