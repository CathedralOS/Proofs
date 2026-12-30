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

## Same statement, two proofs

[The original challenge](https://github.com/CathedralOS/Proofs/blob/abfbfa00b852ab85dc244b8ac1e41c4220143317/landmarks/riemann/inequality/ramification/schur/reference/ReferenceGram.lean)
cancels the filling matrix $F$ by multiplying by its transpose, computing
the Gram diagonal and using positive definiteness. For uniqueness alone,
there is a shorter argument. The pinned tensor model already constructs
an [integral left inverse](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/TensorModel.lean#L274-L295).
[Splitting](Splitting.lean) extends that inverse to the complex numbers.
Multiplying $F B=F S$ by it gives $B=S$ for every shape. The measured
wrapper retains the row hypothesis so the statements agree exactly.

| [Compiled proof](cost.json) | Reachable declarations | Type nodes | Body nodes | Total |
| --- | ---: | ---: | ---: | ---: |
| Gram diagonal | 34,266 | 2,567,853 | 6,350,650 | 8,918,503 |
| Left inverse | 20,766 | 1,278,387 | 3,293,511 | 4,571,898 |

The second proof reaches **48.7% fewer expression nodes**. The two
roots share 20,763 declarations and use the same three axioms.
The [walker](../../../../../../tools/dependencies/) checks statement
equality before following both dependency graphs, including imports.
One comparison took 89.0 seconds elapsed, 82.1 seconds of user CPU
and 4.5 seconds of system CPU on a shared four-CPU worker. This times the
graph walk and import, excluding builds and proof elaboration.

This experiment measures a single Lean challenge we added. It gives
no size reduction for an RH proof. The explicit Gram formula is still
useful for the normalized basis, and another consumer might already
pay for its dependencies.

After the preceding replay keep `src`, `out` and the same toolchain.

```sh
set -e
build=$(mktemp -d "$PWD/.out/splitting.XXXXXXXX")
export LEAN_PATH="$build:${out:?reference output directory}:$LEAN_PATH"
lean -j1 -DwarningAsError=true -R "$src" -o "$build/Splitting.olean" "$src/Splitting.lean"
tools=tools/dependencies
lean -j1 -DwarningAsError=true -R "$tools" -c "$build/Closure.c" "$tools/Closure.lean"
leanc -O2 -o "$build/closure" "$build/Closure.c"
time "$build/closure" "$build" Splitting --compare Reference.schur_unique Reference.same_shape \
  > "$build/cost.json"
cmp "$src/cost.json" "$build/cost.json"
```
