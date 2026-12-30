# Saved proof replay

The receiver asks whether a proof from a saved Psi file establishes a
specific mathematical statement under the receiver's assumption policy.
It uses the pinned Omega kernel. A separate process repeats the check
against an independently written goal. The source compiler and the receiver
share the kernel implementation.

The [main receiver](src/main.rs) checks named theorem citations, including
the Boolean and integer examples registered in [verify.py](../verify.py).
Cantor uses transparent mathematical definitions, so its proof has a
different path through Psi.

## Cantor's diagonal argument

After [preparing the pinned tools](../mathematics/README.md#run-the-checks),
run these commands from the Proofs root.

```sh
python -B verify.py --port Function.cantor_surjective
python -B receiver/cantor.py
```

The second command uses the existing Omega binary and builds only the
receiver example with its pinned dependencies. It writes the inputs, Psi
files and `missing.certificate` under a fresh `receiver/target/cantor-*`
directory. To replay that certificate later, pass its path to the receiver.

```sh
mbx exec receiver/target/debug/examples/cantor verify PATH/TO/missing.certificate
```

### The independent target

[The receiver's statement](examples/support/cantor_statement.rs) fixes two
independent universe levels `u` and `v`. For every `A : Type u`,
`rows : A → A → Strict v`, `F : Strict v` and `a : A`, the conclusion is
`F` under these two hypotheses.

- For every `x : A`, `rows a x → rows x x → F`.
- For every `x : A`, `(rows x x → F) → rows a x`.

This is the full [Omega `missing` statement](../mathematics/logic/diagonal/cantor.omg).
The [Lean interpretation](../lean/Cantor.lean) separately uses this step to
derive non-surjectivity onto the power set. The saved Omega proof ends at
`missing`.

### What the compiler retains

At [the pinned revision](../omega-revision), emitting the bare Cantor
module yields no named citation or mathematical carrier. The
[runner](cantor.py) appends a recursive `Stamp`, a record
`CantorEnvelope` holding a stamp and a machine stating reflexivity on
the record. That machine makes the compiler publish a mathematical carrier
for the record. It contributes no proof of the diagonal argument.

The record's `types.mathematical_carriers[].carrier_key` in the saved
Psi file names its type and retains the earlier declarations of the
mathematical signature. Here those include the checked bodies of
`refute`, `diagonal` and `missing`. The carrier key itself is a type
identifier. The body of the matching signature declaration is the proof.

[The extractor](examples/cantor.rs) searches for a unique, transparent,
two-level declaration with the exact target type. It checks the containing
signature and saves the declaration's actual body, type and preceding
signature in the kernel's mathematical certificate format. The definition
itself is absent from that prefix. This prevents citing it as evidence for
itself. A fresh process decodes the certificate, requires an empty context,
reconstructs the target and kernel-checks the body against it. Both the
transitive assumption closure and the set of ordinary axioms in the entire
saved prefix must be empty.

At Omega `c891eae4` the bare file was 619 bytes. The augmented Psi file
was 2,255 bytes. Carrier 1 (`CantorEnvelope`) held the matching declaration
at index 6. The standalone certificate was 1,012 bytes with two universe
parameters, no free hypotheses and no axioms. The indices and sizes describe
the observed run. The receiver selects the proof by its full type.

### Limits and controls

This relies on the pinned compiler's signature order and retention of a
prefix. The extractor binds by type. It cannot authenticate a source name
or establish source-to-artifact fidelity. The pinned CLI lacks a direct
named export for a standalone mathematical `let`. The
[publication code](https://github.com/CathedralOS/Omega/blob/c891eae498eab8d6ab3ee430391c3a6ff5e4a381/source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/publication/mathematics.rs)
writes the carrier table. The [Psi specification](https://github.com/CathedralOS/Omega/blob/c891eae498eab8d6ab3ee430391c3a6ff5e4a381/wiki/spec/terminal-psi/product.md#publication-and-separate-consumption)
permits reuse of trusted producer judgments without mandatory replay.
A stable named export for this use would be an additional capability.

The runner checks these failures in separate source directories.

- The bare source, an omitted `missing` and a weaker `missing` each compile
  to valid Psi. Extraction must fail for all three.
- Replacing `forward(p, p)` with `p` must fail at `refute` before publication.

The receiver also exercises the kernel on the same proof with a changed
converse and on a certificate with an invalid body. An axiom stating the
exact target passes the kernel under its own signature and fails receiver
policy. Even adding an unused assumption to the saved prefix fails that
policy.
