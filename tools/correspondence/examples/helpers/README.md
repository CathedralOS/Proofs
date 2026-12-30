# Lifting repeated local proofs

[Local.lean](Local.lean) proves two identities. Each proof uses one local
function twice. [Callback.lean](../../Callback.lean) extracts that function
as a closed theorem and replaces both calls with applications of the new
helper. The original proof and each of the four resulting declarations
are checked in Lean without axioms.

| Local proof | Omega module | Concrete consumer |
| --- | --- | --- |
| Remove a summand killed by an additive map | [observe and recover_image](../../../../landmarks/riemann/inequality/ramification/images/cancel.omg) | [ImageBound.lean](../../../../landmarks/riemann/inequality/ramification/images/ImageBound.lean) |
| Move a right factor across a Gram product | [gram_right and replace_frame](../../../../landmarks/riemann/inequality/ramification/frames/frame.omg) | [Gram.lean](../../../../landmarks/riemann/inequality/ramification/frames/Gram.lean) through `compare` |

## Reproduce

Prepare the [pinned compiler, Lean and Mathlib](../../../../mathematics/README.md#run-the-checks)
with the four Mathlib imports listed in [Consumers.lean](Consumers.lean).
Run from the Proofs root.

```sh
lean -j1 --run tools/correspondence/Roundtrip.lean --helpers --check
```

[ExportLocal.lean](ExportLocal.lean) gets the native signatures from the
[Omega interface extractor](../../interfaces/). It derives the bodies from
the elaborated Lean terms. The extractor for local functions walks the
outer binders backwards, following dependencies in the types of captured
parameters. In the image proof, it skips the symmetry and congruence rules
used only by the caller while retaining later arguments. This rule handles
a leading, nonrecursive local proof function with an existing Omega
interface.

Each module goes through Omega twice, once from the original source and
once from Lean. The [recorded results](report.json) show 3,611 Psi bytes
per image module and 3,708 per Gram module. The files have different
source identities. Their verified definitions agree exactly in each pair.

[CheckLocal.lean](CheckLocal.lean) compares the four returned proofs with
their split Lean counterparts. Expanding the helper on each side must
also recover the original local proof. Re-exporting the native terms must
reproduce the generated Omega source byte for byte. The checks reject
an unused helper and a well-typed detour through symmetry twice. Omega
rejects four changes to the exported proofs, including using the wrong
kernel witness and reversing the factors inside an adjoint.

## What the consumers establish

The runner compiles the mathematical bodies directly from the landmark
files, supplying their Mathlib imports and the proofs recovered from the
Lean-first modules. It checks both statements and follows the proof
dependencies through all four reconstructed declarations.

- For square matrices over a finite commutative ring, if `F G = 0`
  and the two images have equal size, the square of that size is at
  most the number of vectors. Two identity maps on the group of order
  two demonstrate why the product bound needs the vanishing condition.
- If two invertible matrices over a field with a star operation have
  equal Gram matrices, multiplying the first by the inverse of the
  second gives a unitary matrix.

These applications use `propext`, `Classical.choice` and `Quot.sound`.
The check stops at the two matrix statements. It does not replay the
rest of the number field argument.
