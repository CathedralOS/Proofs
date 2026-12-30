# Recover a Gram determinant from local bounds

Start with [the handwritten proof](Recovery.lean). It first cancels
a scale on a family of determinants, then changes the underlying form.
The result charges the inverse scale, the scaled determinant and the
change of volume exactly once each.

## Reproduce

Prepare the [covolume imports](../../../../landmarks/riemann/inequality/covolume/#reproduce)
and the pinned compiler. From the Proofs root run

```sh
lean --run tools/correspondence/Roundtrip.lean --height --check
```

The [Lean exporter](ExportHeight.lean) gets only the signature from
[height.omg](../../../../landmarks/riemann/inequality/covolume/height.omg).
[Lift.lean](../../Lift.lean) reconstructs applications from the compiled
proof. Renaming a binder and a local subtotal must leave the output unchanged.
The [runner](../../Roundtrip.lean) compiles both Omega sources, checks the
native source and Psi against the [covolume replay](../../../../landmarks/riemann/criterion/reports/covolume.json),
and requires the receiver to verify both modules. The [two Psi files](report.json)
each occupy 3,096 bytes including the carrier. Their hashes differ because
they record different source text. The exported kernel terms match exactly.

[ReceiveHeight.lean](ReceiveHeight.lean) reconstructs the saved terms directly
in Lean and compares their full types and bodies against the handwritten
proof. It rejects three well-typed replacements, one proving only the scaled
height, one taking the desired conclusion as a premise and one wrapping
the original proof in an extra identity application. This example has
no separately written Rust target. Inspect the printed evidence directory
for `native/` and `from_lean/`, each with the source, Psi and receiver terms.

## What the caller proves

For complex square matrices write `gram G C = det (Cᴴ G C)`.
[Determinant.lean](Determinant.lean) proves the volume change by
`det G / det H` for each nonsingular local form `H`. It also sums the
assumed local estimates over primes. The [caller](Challenge.lean)
derives the following height bound first with the handwritten lemma,
then with the theorem read back from Psi.

```text
height (gram G C) ≤ m b + 2 δ + t (b + loss − main)
```

Here `t` is the dimension, `m` the number of added vectors and `δ` the
index budget. Given nonsingular `G` and `C`, the stated bound at infinity,
and the size and cost inequalities in `bound`, both proofs give
`t (main − 2 loss) ≤ c + 2 δ`. [Compiled dependencies](Dependencies.lean)
must include the appropriate recovery proof, the product formula and the
completion cost. The formula uses the pinned [embedding argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Geometry/GaloisCovers.lean#L55-L99).
The two recovery lemmas use no axioms. The matrix arguments use
`propext`, `Classical.choice` and `Quot.sound`.

The finite places, local estimates, inverse scale and volume bounds
remain inputs. This focused run does not rebuild the full criterion.
Omega rejects two wrong equalities and a reversed height argument.
Lean rejects [dropping the denominator or halving the index charge](ChangedCosts.lean)
as applications of the recovered result. For the final scalar inference,
`single_loss_fails` proves that one loss is insufficient under those
inequalities alone. It makes no claim about optimality for actual matrices.
