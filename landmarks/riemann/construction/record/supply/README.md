# An Omega step inside the upstream existence proof

[Supply.records](Supply.lean) states the readable edition's
[`New.eventually_exists_data`][existence] with the same binders and
conclusion. It constructs admissible number-field data for all sufficiently
large integers. This replay runs on the reference project's Lean 4.35
and Mathlib. It does not assume the analytic main inequality.

## What Omega proves

For a number field with class number h, take h + 1 pairs of finite
places. Suppose the two ideals of each pair multiply to a principal
ideal. Then an off-diagonal product is principal.

Lean puts the left ideals in the class group. Two, say I and J, have
the same class. Let K be the right ideal paired with J. Lean supplies
the group homomorphism from nonzero ideals to ideal classes, the equality
of the two classes and the trivial class of JK.
[Omega](../principal.omg) transports the equality through multiplication
and the homomorphism laws to show that IK has trivial class.
Lean converts this back to principality.

The [receiver](../../../../../receiver/) validates the saved proof and
exports its body. The Lean checker requires an empty axiom list for
`Transported.principal`. It rejects the original off-diagonal proof
as a substitute because it has no such dependency, even though the
statements agree. [Rebuild](../../../../../tools/correspondence/Rebuild.lean)
then checks three fresh theorems in order.

1. Find two distinct primes whose product is the norm of an element.
2. Use the prime pair to construct admissible data at the chosen scales.
3. Prove eventual existence of complete records.

Each caller uses the original compiled proof with its direct dependency
replaced. The surrounding mathematics, including the analytic prime
estimates and the number-field construction, comes from Lean.

## Replay

Prepare the [pinned Omega toolchain and definition receiver](../../../../../receiver/#run-the-checks)
and the [readable project](../../../#reproduce). Build the two upstream
dependencies with Lean **4.35.0** and its own Lake. From the Proofs root

```sh
(cd .out/upstream/grh-lean/grh && unset LEAN_PATH &&
  lake build New.Reduction.Data.Existence New.Reduction.Data.Sizes)
```

Keep that toolchain on PATH for the commands below. The first block
does not require the full project or the projected model.

```bash
set -eu
unset LEAN_PATH
root=$PWD
src="$root/landmarks/riemann/construction/record/supply"
ref="$root/.out/upstream/grh-lean/grh"
test "$(git -C "$ref" rev-parse HEAD)" = 72fead102f663d5c7a407964a13dc0cf9d977207
test "$(git -C "$ref/.lake/packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
git -C "$ref" diff --exit-code HEAD -- src lake-manifest.json lakefile.toml lean-toolchain
work=$(mktemp -d "$root/.out/supply.XXXXXXXX")
mkdir "$work/principal"
cat "$src/../principal.omg" receiver/envelope.omg > "$work/principal/main.omg"
export OMEGA_LIBRARY_ROOT="$root/.omega/source/library"
(cd "$work/principal" && "$root/.omega/target/debug/omega" --emit-psi proof.psi main.omg)
receiver/target/debug/examples/definitions module "$work/principal/proof.psi" > "$work/terms.json"
(cd "$work" && sha256sum -c "$src/artifacts.sha256")
cp tools/correspondence/{Rebuild,Receive}.lean "$src/Supply.lean" "$work/"
paths=$(cd "$ref" && lake env printenv LEAN_PATH)
export LEAN_PATH="$work:$paths"
compile_record() {
  lean --tstack=400000 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -DwarningAsError=true \
    -R "$work" -o "$work/$1.olean" "$work/$1.lean"
}
for module in Rebuild Receive Supply; do compile_record "$module"; done
```

[Direct splitting](../splitting/) replaces the finite-place argument
while preserving the same record statement.

## Project the actual records

[Prepare.lean](Prepare.lean) keeps the generated definitions and proofs
preceding `Projection.joint`. It imports the reconstructed supply and
the upstream prime-sum formulas. [Scaled.lean](Scaled.lean) proves
existence on the projected scales and checks both counting identities.
The remainder estimate still requires `Projection.Main`. In particular
this route does not prove RH.

Use the [generated adapter](../#native-adapter) at
`.out/NativeProjection.lean`. Keep the variables and function above.

```bash
adapter="$root/.out/NativeProjection.lean"
echo "fab366b3f4ec9071d9f4f732bb3cfa07e98542b491b416d57daeed539ca46abb  $adapter" | sha256sum -c -
cp "$ref/src/New/Reduction/PrimeSums.lean" "$src/Scaled.lean" "$work/"
lean -j1 -DwarningAsError=true --run "$src/Prepare.lean" "$adapter" "$work/Projected.lean"
for module in PrimeSums Projected Scaled; do compile_record "$module"; done
```

The readable edition is copyright 2026 Anthropic, PBC, under
[Apache 2.0](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/LICENSE).
See its [notice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE).

[existence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L898-L925
