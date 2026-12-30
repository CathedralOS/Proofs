# Strict descent in the cut graph

This replay replaces the proof of [`Leaf.smaller`](../leaf/Terminal.lean)
with a saved Omega proof specialized to the original tube indices.
Two [leaf results](../leaf/) use it. In `count_all`, descent makes the
assignment from tubes to non-root vertices injective. In `decompose`,
descent forces a minimum side to have just one attached end.

## Argument

Let distinct edges a and b meet at c, and let d be the other end of b.
Assume deleting b disconnects d from c. In [descent.omg](descent.omg),
`keepA` and `keepB` mean adjacency after deleting a and b respectively.
`side` means reachable from c without a, and `reach` means reachable
without b.

1. Any walk from d avoiding b stays away from both ends of a. Reaching
   either end would give a return to c, possibly using a itself.
2. Start at c and traverse b to d. By induction, every step of the walk
   from d can be followed without a. The only edge that would disappear
   is a, and its starting vertex would contradict the first step.
3. The inclusion is strict because c witnesses failure of the reverse
   inclusion.

[Projection.lean](Projection.lean) supplies edge classification, the
bridge condition, and the ordinary walk induction rule. Omega supplies
the invariant, the induction cases and the strictness argument. The
continuation `strict` packages both directions of the proper subset
test. [Descent.lean](Descent.lean) kernel-checks the five saved
definitions and compares their types and bodies to axiom-free Lean
references.

The rest of the geometry stays in Lean. The [two earlier Omega
definitions](../separation/) still enter via the bridge theorem.
The seven names in [dependencies.txt](dependencies.txt) must be reachable
from each conclusion. The proof remains topological. Smooth recapping
and identification with the oriented connected sum are open.

## Replay

Keep `out` from the [separation check](../separation/), with the pinned
tools and receiver available. From the Proofs root run

```sh
lean -j1 --run landmarks/poincare/descent/Replay.lean "$out"
```

[Replay.lean](Replay.lean) appends the shared [carrier](../../../receiver/envelope.omg)
in a fresh package, exports the terms and compares the
[three digests](artifacts.sha256). Only `main.omg` should be present when
compiling this package. Extra files, including logs, can change the package
identity and hence the bytes of the 4,430-byte Psi file.

The runner assembles the original leaf proof with the same `smaller`
statement and the new specialization in place of its body. It checks both
dependency lists and the original axiom guards. It uses the locally built
separation imports. Rebuild those imports before relying on the result.

Two controls exercise different checks. Omega rejects using d in place
of c as the strict witness. Inserting an extra use of the bridge
contradiction preserves the type and passes Omega. Lean rejects the
changed proof body when comparing it with the independent reference.
