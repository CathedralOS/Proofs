# From 20 to 18 in the prime remainder bound

[Projection.sharp18](Endpoint.lean) proves the following inequality on
every admissible record with `L = log b ≥ 45`, assuming the same
[systems with determinant estimates](../../criterion/Covolume.lean).

$$m\,\mathrm{totalRemainder}\le 18faL^4.$$

The old [route](../../criterion/Averaging.lean) through
`Projection.sharp20` gives coefficient 20 on the same systems. The
improvement is **10% in the coefficient**. It has no effect on the final
five statements. The systems and [arithmetic estimates](../covolume/#open-arithmetic-inputs)
remain open.

## Where the saving comes from

Write `e = faL³` and `E = Le`. The chosen parameters give `b ≤ e`.
The [rounded selection](../spread/rounding/) retains a fraction
`q = 1 − 4/b²` of the target dimension. Its doubled index charge per
dimension is at most `I = 8(2L − 1/2)e`. The earlier
[budget20](../spread/rounding/Comparison.lean) actually proves
`4E + I + 2e ≤ q · 20E`.

[Keep the completion costs explicit](Budget.lean). The loss from long
forms is at most `E + 2b`. Short forms add `E`, for a total error
`A = 2E + 2b + I`. Now

```text
A + 2E ≤ 4E + I + 2e ≤ q · (18E + 2E).
```

[Omega](saving.omg) uses `q · 2E ≤ 2E` to cancel that last charge,
giving `A ≤ q · 18E`. [Comparison.lean](Comparison.lean) selects a basis,
applies both estimates to that family and uses the existing
[Omega cancellation proof](../cancel.omg). The same error expression
cannot establish coefficient 17, as `budget17Fails` proves at `e = b`.
This says nothing about optimality for the actual remainder.

## What is checked

The [receiver](../../../../receiver/) verifies the Psi file and exports the
nameless terms. [Receive.lean](../../../../tools/correspondence/Receive.lean)
builds the type and body directly from those terms, then submits both to
Lean's kernel. This path supports one closed definition with one carrier
universe and one Strict universe. The recovered `deduct` needs no axioms.
The enclosing theorem uses `propext`, `Classical.choice` and `Quot.sound`.

[Controls](../../../../tools/correspondence/ReceiveChecks.lean) reject an
extra row, a constant, a loose variable, two wrong universes and a
well-scoped term of the wrong type. [Checks.lean](Checks.lean) compares
the exact five-conclusion type with `Criterion.fromCovolume`, checks
the coefficient and traces the compiled proof bodies. It requires the
43 earlier Omega definitions plus `deduct`. The proof must bypass the
old endpoint and comparison with coefficient 20.

## Replay from the saved systems

Use the [covolume replay](../covolume/#reproduce) first. Set `evidence`
to its absolute directory, with the generated modules and `covolume.json`.
From the Proofs root run the following in Bash. The first compilation
uses a fresh folder containing only `main.omg`. Extra inputs can change
Psi's package identity even if the proof terms stay identical.

```bash
set -e
root="$PWD"
src="$root/landmarks/riemann/inequality/remainder"
work=$(mktemp -d "$root/.out/price.XXXXXXXX")/deduct
mkdir "$work"
cmp "$evidence/covolume.json" "$root/landmarks/riemann/criterion/reports/covolume.json"
cat "$src/saving.omg" "$root/receiver/envelope.omg" > "$work/main.omg"
export OMEGA_LIBRARY_ROOT="$root/.omega/source/library"
(cd "$work" && "$root/.omega/target/debug/omega" --emit-psi proof.psi main.omg)
"$root/receiver/target/debug/examples/definitions" module "$work/proof.psi" > "$work/proof.json"
(cd "$work" && sha256sum -c "$src/artifacts.sha256")
cp "$evidence/covolume.json" "$work"
cp "$root"/tools/correspondence/Receive{,Checks}.lean "$work"
cat "$src"/{Replay,Budget,Comparison,Endpoint,Checks}.lean > "$work/Sharp.lean"
export LEAN_PATH="$work:$evidence"
lean -j1 -DwarningAsError=true -R "$work" -o "$work/Receive.olean" "$work/Receive.lean"
lean -j1 -DwarningAsError=true -R "$work" "$work/ReceiveChecks.lean"
(cd "$root/.out/upstream/mathlib4" && lake env lean -j1 -DwarningAsError=true -R "$work" -o "$work/Sharp.olean" "$work/Sharp.lean")
```

The [hashes](artifacts.sha256) cover the complete Omega source including
the [publication carrier](../../../../receiver/envelope.omg), the 3,147-byte
Psi file and the receiver's output. They identify the proof artifacts.
Rebuilding the parent replay is necessary to check the earlier modules.
