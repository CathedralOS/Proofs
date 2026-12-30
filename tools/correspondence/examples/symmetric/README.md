# Intertwining products and symmetric powers

Suppose `a i = i x` and `b i = i y`. Then `(a b) i = i (x y)`.
The ambient operators, the restricted operators and the rectangular map
`i` belong to three different types in one universe. [Intertwine.lean](Intertwine.lean)
proves the law by moving the second factor across the inclusion, commuting
the left and right actions, then moving the first factor.

## Replay

Prepare the [pinned tools and Mathlib](../../../../mathematics/README.md#run-the-checks).
The [tensor](../../../../landmarks/riemann/inequality/ramification/symmetric/TensorAction.lean)
and [column](../../../../landmarks/riemann/inequality/ramification/symmetric/OrbitColumns.lean)
modules list the Mathlib imports. From the Proofs root run

```sh
lean -j1 --run tools/correspondence/Roundtrip.lean --symmetric --check
```

[ExportRestriction.lean](ExportRestriction.lean) receives the signature
of [restrict.omg](../../../../landmarks/riemann/inequality/ramification/symmetric/restrict.omg)
from the [Omega extractor](../../interfaces/). [Lift.lean](../../Lift.lean)
checks which carriers share a level against Lean’s elaborated type.
It rejects splitting the shared level or using the proposition level
for a carrier. In a separate forwarding test, calling the law requires
one carrier level, one proposition level and all three carrier arguments.

The [recorded run](report.json) compares two 3,281-byte Psi modules.
The native and translated files have different source identities and
identical recovered types and terms. [CheckRestriction.lean](CheckRestriction.lean)
checks the returned proof against the handwritten term after substituting
local steps. Re-exporting the native law must reproduce the translated
Omega source exactly. The 3,707-byte forwarding control is separate.
The abstract proofs use no axioms.

## What follows from the returned proof

The runner compiles the original tensor action, normalized orbit columns,
[word orbits](../../../../landmarks/riemann/inequality/ramification/symmetric/WordOrbits.lean),
[symmetric powers](../../../../landmarks/riemann/inequality/ramification/symmetric/SymmetricPower.lean)
and [pure powers](../../../../landmarks/riemann/inequality/ramification/symmetric/PurePowers.lean)
in order. It replaces their local imports with the preceding declarations
and the Lean reader for the translated proof.

[PowerChecks.lean](PowerChecks.lean) traces dependencies through the
multiplication law for the compressed action. The pure entries recover
the original matrix at degree one. It follows that reversing a product
of noncommuting matrices changes the result. The binary mixed monomial
also has a fiber of size two, which explains the normalization factor.

Omega rejects reversing either product and using the first restricted
factor in the mixed action step. A separate counterexample on Boolean
functions shows why the two associativity assumptions alone do not suffice.
The matrix proofs use only `propext`, `Classical.choice` and `Quot.sound`.
This check ends at the symmetric-power representation and its entry tests.
