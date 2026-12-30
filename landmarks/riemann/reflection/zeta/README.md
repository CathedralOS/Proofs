# Reflect a zeta zero

[Conditional.zeta](Zeta.lean) uses the readable edition's exact
`DirichletLNonvanishingRightOfHalf` and `RiemannZetaZerosOnLine`
statements. The first is an **open hypothesis** here.

For a nontrivial zero at s, first show s ≠ 0. Passing to completed
zeta preserves the zero because the gamma factor has no pole there.
The functional equation gives a zero at 1 − s. The first side condition
becomes 1 − s ≠ 1, so both zeros are away from the pole. Nonvanishing
to the right of the critical line bounds both real parts above by 1/2.
They sum to 1.

The [same saved Omega proof](../primitive.omg) that handles primitive
characters organizes these steps. It applies the two bounds and combines
them. Lean supplies the complex identities, side conditions and final
real arithmetic. The 1,977-byte Psi file contains the generic argument.

[The conditional reduction](../../conditional/) supplies the half-plane
argument from the main inequality.

## Replay

Use the [upstream replay](../../construction/record/supply/#replay)
through the first Bash block and build `Statements` with the same
Lean 4.35 toolchain. The proof itself imports only `Receive` and
`Statements`. From the Proofs root, keeping that environment

```bash
zeta="$root/landmarks/riemann/reflection/zeta"
mkdir "$work/reflection"
cat "$zeta/../primitive.omg" receiver/envelope.omg > "$work/reflection/main.omg"
(cd "$work/reflection" && "$root/.omega/target/debug/omega" --emit-psi proof.psi main.omg)
receiver/target/debug/examples/definitions module "$work/reflection/proof.psi" > "$work/reflection.json"
(cd "$work" && sha256sum -c "$zeta/artifacts.sha256")
cp "$zeta/Zeta.lean" "$work/"
compile_record Zeta
```

The check requires an axiom-free restored definition, a proof reference
to it and only the three standard Lean axioms in the specialization.

Adapted from [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Main.lean#L47-L65),
copyright 2026 Anthropic, PBC, [Apache 2.0](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/LICENSE).
See the upstream [notice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE).
