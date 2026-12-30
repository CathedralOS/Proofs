# Saved proof replay

The receiver checks a saved proof against a separately written statement
and assumption policy. The source compiler and the receiver use the same
pinned Omega kernel in separate processes.

The [main receiver](src/main.rs) checks named theorem citations, including
the Boolean and integer examples registered in [verify.py](../verify.py).
The [definition receiver](examples/definitions.rs) checks transparent
mathematical definitions with polymorphic statements.

## Run the checks

After [preparing the pinned tools](../mathematics/README.md#run-the-checks),
run these commands from the Proofs root.

```sh
python -B verify.py --port Function.cantor_surjective
python -B receiver/definitions.py
```

The second command uses the existing Omega binary, builds the receiver
example and checks six proofs. It also tries each proof against the five
other targets. The receiver must reject all 30 standalone certificate
substitutions and 28 unrelated Psi substitutions. The two projector
proofs share a module. Extracting either one from the other run's Psi
must reproduce the requested certificate byte for byte.

To check a single target, use any of these commands. The original Cantor
runner selects `missing`.

```sh
python -B receiver/cantor.py
python -B receiver/definitions.py reflect_zero
python -B receiver/definitions.py impossible
python -B receiver/definitions.py product_idempotent
python -B receiver/definitions.py product_symmetric
python -B receiver/definitions.py avoid
```

The runner prints its fresh evidence directory under `receiver/target/`.
A full run has one subdirectory per target. A single-target run writes
directly into the printed directory. The standalone certificate can be
checked later with no compiler invocation. For example, from the Proofs
root use the following command with the path to the saved file.

```sh
mbx exec receiver/target/debug/examples/definitions missing verify PATH/TO/missing.certificate
```

## Independent targets

[The receiver statements](examples/support/targets.rs) use named binders.
[The type builder](examples/support/types.rs) converts references to
kernel indices and preserves each distinct universe parameter. Neither
file reads source or artifact metadata to construct the target.

### Cantor's diagonal argument

For every `A : Type u`, `rows : A → A → Strict v`, `F : Strict v` and
`a : A`, the conclusion is `F` under these two hypotheses.

- For every `x : A`, `rows a x → rows x x → F`.
- For every `x : A`, `(rows x x → F) → rows a x`.

This is the [Omega `missing` statement](../mathematics/logic/diagonal/cantor.omg).
The [Lean interpretation](../lean/Cantor.lean) separately uses this step
to derive non-surjectivity onto the power set.

### Reflection of a zero

[`reflect_zero`](../landmarks/riemann/reflection/primitive.omg) quantifies
over eight strict propositions at one level. Given an original zero,
descent to a primitive character yields the upper bound. Completion,
reflection and division yield the inverse zero and hence the lower bound.
A final premise combines both bounds to give the line. All seven steps
are explicit inputs. [The Lean application](../landmarks/riemann/reflection/Primitive.lean)
supplies them under a nonvanishing hypothesis. The certificate covers
only the composition of those steps.

### A single Euler factor

[`impossible`](../landmarks/riemann/reflection/factors/product.omg) proves
that a small $a$ and a large $b$ rule out $1 - a b^{-1} = 0$. It takes
the algebraic laws, a separation rule and smallness of zero as hypotheses.
The receiver checks this statement independently at two universe levels.
The saved body uses both `separate` and `cancel`. Later declarations,
including finite-product induction, are outside this certificate.

The [recursive traversal](../landmarks/riemann/reflection/factors/traversal/)
has a separate [receiver](examples/traversal.rs). It authenticates the list
family, both constructors and the dependent recursor before interpreting
any occurrence as Lean list recursion. The ordinary definition receiver
keeps its existing term language.

Run the [conditional check](../landmarks/riemann/criterion/) with
`--replay DIR` to substitute these three proof bodies and the saved
reflection proof into the chain to all five endpoints. Use the directory
printed by the full run.

### Commuting projectors

The [two receiver statements](examples/support/projectors.rs) check
independent facts about a [product](../landmarks/riemann/inequality/isometry/product.omg)
over an arbitrary carrier. A binary relation stands for equality. Each
statement takes transitivity, suitable congruence laws and $qp=pq$ as
hypotheses.

- `product_idempotent` derives $(pq)(pq)=pq$ from the two directions of
  associativity and $p^2=p$, $q^2=q$. Its negative control replaces the
  last premise by $q^2=q^2$. Ordinary multiplication with $p=1$, $q=2$
  refutes that version.
- `product_symmetric` derives $(pq)^*=pq$ given the reversal law
  $(ab)^*=b^*a^*$ and the fixed points $p^*=p$, $q^*=q$. Replacing the
  last premise by $q^*=q^*$ allows the identity matrix and any nonsymmetric
  matrix under transpose.

The [Lean application](../landmarks/riemann/inequality/isometry/Projection.lean)
instantiates both statements on endomorphisms. The second certificate
retains the first declaration in its signature. Its proof does not use
that declaration, so the reachable terms export contains symmetry alone.

### Avoidance along a path

[`avoid`](../landmarks/poincare/avoid.omg) quantifies over three types
with independent universe levels and a fourth level for strict propositions.
A path point belongs to one piece. Membership in any piece at `q` implies
`F`. If every predicate on points transports from the path point to `q`,
then `F` follows. The [Lean application](../landmarks/poincare/Compactness.lean)
uses this implication in a proof of simple connectivity. The certificate
covers the implication.

## What the compiler retains

At [the pinned revision](../omega-revision), emitting the bare modules
produced no matching declaration. The [runner](definitions.py) appends
a recursive `Stamp`, a record `ProofEnvelope` holding a stamp and a
machine stating reflexivity on the record. That machine makes the
compiler publish a mathematical carrier for the record. It contributes
no proof of the requested theorem.

The record's `types.mathematical_carriers[].carrier_key` in Psi names its
type and retains the earlier declarations of the mathematical signature.
For Cantor these include the bodies of `refute`, `diagonal` and `missing`.
The key itself is a type identifier. The body of the matching signature
declaration is the proof.

The extractor searches for a unique transparent declaration at the exact
target type and universe arity. It checks the containing signature and
saves the declaration's actual body, type and preceding signature in the
kernel's certificate format. Excluding the selected declaration from that
prefix prevents citing it as evidence for itself. A fresh process decodes
the certificate, requires an empty context, reconstructs the target and
kernel-checks the body against it. Both the transitive assumption closure
and the set of ordinary axioms in the entire saved prefix must be empty.

All six certificates verified without axioms at Omega `c891eae4`.
The matching declarations were in carrier 1, counting from zero.

| Target | Universe parameters | Declaration index | Bare Psi bytes | Augmented Psi bytes | Certificate bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| `missing` | 2 | 6 | 619 | 2,254 | 1,012 |
| `reflect_zero` | 1 | 4 | 619 | 1,977 | 735 |
| `impossible` | 2 | 6 | 619 | 8,059 | 3,946 |
| `product_idempotent` | 2 | 4 | 619 | 3,922 | 1,874 |
| `product_symmetric` | 2 | 5 | 619 | 3,922 | 2,680 |
| `avoid` | 4 | 4 | 619 | 1,977 | 735 |

The indices and sizes describe the observed run. The receiver selects
by type even when two certificates have the same length.

## Limits and controls

This relies on the pinned compiler's signature order and retention of a
prefix. The extractor binds by type. It cannot authenticate a source name
or establish source-to-artifact fidelity. The pinned CLI lacks a direct
named export for a standalone mathematical `let`. The
[publication code](https://github.com/CathedralOS/Omega/blob/c891eae498eab8d6ab3ee430391c3a6ff5e4a381/source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/publication/mathematics.rs)
writes the carrier table. The [Psi specification](https://github.com/CathedralOS/Omega/blob/c891eae498eab8d6ab3ee430391c3a6ff5e4a381/wiki/spec/terminal-psi/product.md#publication-and-separate-consumption)
permits reuse of trusted producer judgments without mandatory replay.
[Omega #30501](https://github.com/CathedralOS/Omega/issues/30501) proposes a
named export and gives a four-case reproduction. A rename changes no
extracted terms in that example. An unrelated earlier definition changes
the recovered prefix.

The runner exercises eight controls per target, in addition to the
substitutions. Each source specimen gets its own directory.

- The bare source, a source omitting the requested definition and a
  weaker proof each compile to valid Psi. Extraction must fail for all
  three. The weaker versions return a partial diagonal implication, only
  the upper bound, the original smallness bound, one factor's property or
  the original path membership. Each projector control leaves the other
  theorem intact.
- An invalid source body must fail with `TypeMismatch` before publication.
  For Cantor this changes the helper `refute`.
- The saved proof must fail against a changed premise. The projector
  changes are described above. The other controls remove the converse,
  the lower bound, the inverse in the Euler factor or transport to `q`.
  The kernel must also reject an invalid saved proof body.
- A direct axiom of the exact target type passes the kernel under its
  own signature and fails receiver policy. Even appending an unused
  assumption to the saved prefix fails that policy.

## Match a complete module

The definition receiver also accepts `module FILE.psi`. This mode requires
a single carrier whose signature prefix contains ordinary definitions.
It checks that signature with the pinned kernel, rejects axioms and exports
the type and body of every ordinary definition in order. References in the
export may only point to earlier exported definitions. A bare Psi file
without such a carrier fails.

The [module replay tool](../tools/correspondence/module_replay.py) translates this
export to Lean and compares it with a translation of the original Omega
file. [Compare.lean](../tools/correspondence/Compare.lean) checks both
types and bodies structurally after interpreting a separate `Strict`
universe as `Prop`. The tool then substitutes the recovered bodies into
the concrete proof. See the [conditional Riemann replay](../landmarks/riemann/criterion/#replay-every-translated-definition).

For each independently specified target in a file, the tool also requires
its exported terms to match the declarations reached through its type and
body in the saved module. Other terms have no handwritten target in the
receiver. Their check establishes agreement with the source translation
under this interpretation. It cannot recover the erased proposition level
from Lean or authenticate the original filenames.
