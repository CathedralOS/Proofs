# A dependent local proof for the unitary trace bound

[Gap.lean](Gap.lean) supplies a proof of the form
`conjugate fun i big => …`. The witness `big` proves a lower bound on
the quotient at the embedding `i`. Its type depends on that embedding.

[Callback.lean](../../Callback.lean) closes the function over the parameters
preceding the final consumer. Lean checks both the new helper and the
caller that partially applies it. [ExportGap.lean](ExportGap.lean) reads
these two bodies and only the signatures of [gap.omg](../../../../landmarks/riemann/inequality/ramification/stabilizer/gap.omg).
Here `u` and `v` are carrier levels and `p` is the level of propositions.

## Reproduce

Prepare the [compiler, Lean and Mathlib](../../../../mathematics/README.md#run-the-checks)
with the cached imports `Mathlib.Analysis.CStarAlgebra.Matrix`,
`Mathlib.LinearAlgebra.Matrix.PosDef` and `Mathlib.NumberTheory.NumberField.House`.
From the repository root run

```sh
lean --run tools/correspondence/Roundtrip.lean --gap --check
```

The [two Psi files](report.json) are 2,820 bytes each. They retain
different source identities. The receiver exports identical types and
bodies. [CheckGap.lean](CheckGap.lean) requires that expanding just the
saved helper recovers the original Lean expression. Re-exporting the
native terms must also reproduce the canonical translated source.
The two declarations are axiom-free. This is a whole-module check with
an [independent Lean reference](../../../../landmarks/riemann/inequality/ramification/stabilizer/ReceiveGap.lean).

## The caller and refusal cases

The [trace proof](../../../../landmarks/riemann/inequality/ramification/stabilizer/TraceTest.lean)
uses the recovered theorem. Suppose a matrix over a number field is
unitary at every complex embedding, every conjugate of the scale has
norm strictly greater than twice the dimension, and the trace defect
is the scale times an algebraic integer. A nonzero quotient would have
a conjugate of norm at least one, contradicting the trace bound.
The defect is therefore zero and the matrix is the identity.
[TraceChecks.lean](TraceChecks.lean) checks the statement, proof
dependencies and axioms. The matrix arguments use only `propext`,
`Classical.choice` and `Quot.sound`. The [sharpness examples](../../../../landmarks/riemann/inequality/ramification/stabilizer/Sharpness.lean)
show why strictness and unitarity matter.

Omega rejects replacing the quotient by the scale and swapping the two
last supplied proofs. The exporter accepts renaming the proposition level
but rejects using a carrier level in its place. An altered proof that
ignores the first witness and asks for a second one is a valid proof of
the same statement. The splitter detects the captured consumer and the
comparison detects the different body.

This lifting rule handles a direct application of the last parameter to
a lambda. It requires a closed helper after capturing the earlier
parameters. Arbitrary local functions and recursive definitions remain
outside the fragment. The run stops at the matrix theorem.
