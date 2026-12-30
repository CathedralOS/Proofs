# Lean and Omega proof correspondence

Start with [Cantor's diagonal argument in Omega](../../mathematics/logic/diagonal/cantor.omg)
or [the handwritten Lean proof](../../lean/Cantor.lean). Both routes check the proof
in both languages. A separate Lean caller uses the resulting diagonal lemma
to prove that no function from a type to its power set can be surjective.

| Input | Tool | Output |
| --- | --- | --- |
| Native proof declarations | [Omega interface extractor](interfaces/) via `Roundtrip.lean --interfaces` | Signatures without bodies for ten proof modules |
| Cantor in either language | [Roundtrip.lean](Roundtrip.lean) | Two independently checked certificates and two axiom-free Lean proofs of non-surjectivity |
| Handwritten Euler product induction | [Roundtrip.lean](Roundtrip.lean) `--product` | The same finite-product bound before and after replay, used in the conditional Dirichlet strip theorem |
| Euler cancellation in Omega and Lean | [Roundtrip.lean](Roundtrip.lean) `--euler` | The full product check plus three verified certificates measuring the effect of inlining and regrouping equalities |
| Handwritten determinant height proof | [Roundtrip.lean](Roundtrip.lean) `--height` | Identical native and translated kernel terms, with the two-loss Gram determinant bound proved in Lean |
| Dependent conjugate argument | [Roundtrip.lean](Roundtrip.lean) `--gap` | A local Lean proof becomes an Omega helper, then returns to Lean to prove a unitary matrix is the identity |
| Repeated local proofs | [Roundtrip.lean](Roundtrip.lean) `--helpers` | Two handwritten Lean proofs return through Omega to bound finite matrix images and compare equal Gram matrices |
| Intertwining products | [Roundtrip.lean](Roundtrip.lean) `--symmetric` | Three carriers share one universe. The returned law supplies multiplication for unitary symmetric powers. |
| Frame cost bound | [Roundtrip.lean](Roundtrip.lean) `--prices` | Rebuild the exponent argument from Lean, compare both saved terms and check the real inequality. |
| Row elimination | [Roundtrip.lean](Roundtrip.lean) `--colength` | Recover the row operation from Lean and check its use in preserving determinant divisibility when discarding a vector. |
| Planar flow | [Secant arguments](examples/secants/) `--secants` | Recover the two proofs that rule out a zero mean on an interval with no returns. |
| Omega source | [landmarks.py](landmarks.py) `--emit lean` | Lean proof checked against a landmark |
| Handwritten Lean | [from_lean.py](from_lean.py) | Omega proof extracted after Lean elaborates the source |
| Lean emitted by the translator | [landmarks.py](landmarks.py) `--lean FILE --emit omega` | Omega proof using the selected landmark's signatures |
| List recursion in either language | [Euler traversal](../../landmarks/riemann/reflection/factors/traversal/) | Translate Lean list recursion to Omega, check both saved definitions and prove nonvanishing of the finite product |
| A checked Omega module | [Receive.lean](Receive.lean) with the [Euler example](examples/ReceiveEuler.lean) | Kernel-checked Lean declarations directly from receiver JSON |
| Saved Omega certificate | [certificate.py](certificate.py) | Lean proof reconstructed from the verified certificate |
| A small implication proof in either language | [translate.py](translate.py) `--claim FILE` | Proof in the other language checked against an independent claim |

## Try both directions

Follow the [toolchain setup](../../mathematics/README.md#run-the-checks) and
run these commands from the Proofs root. The first command prepares the
pinned compiler and Mathlib for Cantor.

```sh
python -B verify.py --port Function.cantor_surjective
python -B tools/correspondence/landmarks.py cantor --emit lean
python -B tools/correspondence/from_lean.py cantor
```

The first translation follows the Omega helper definitions. The reverse
translation reads Lean's `intro`, `have` and `exact` proof after elaboration.
It lifts the local function `refute` into an Omega helper and passes that
helper to `backward`. The two proofs reach the same claim with different
applications. To inspect the Lean interpretation of the extracted proof,
add `--emit lean` to the last command.

| Example | Handwritten Lean input | Independent check |
| --- | --- | --- |
| [cantor](../../mathematics/logic/diagonal/cantor.omg) | [missing](../../lean/Cantor.lean) | The translated proof inhabits `Missing rows` for `rows : A → Set A`. The caller derives non-surjectivity without axioms. |
| [strip](../../landmarks/riemann/from_strip.omg) | [excludeBoundary and fromStrip](../../landmarks/riemann/FromStrip.lean) | Specialization to zeta retains the all-character strip hypothesis. |
| [poincare](../../landmarks/poincare/composition.omg) | Canonical Lean input only | [Composition.lean](../../landmarks/poincare/Composition.lean) checks the inverse laws, continuity and the assembled homeomorphism. |

For the other examples, first prepare the [Riemann](../../landmarks/riemann/#reproduce)
or [Poincaré](../../landmarks/poincare/#reproduce) imports. To edit and check
a generated application tree, keep its signatures and canonical syntax.

```sh
work=$(mktemp -d)
python -B tools/correspondence/landmarks.py strip --emit lean > "$work/Transported.lean"
python -B tools/correspondence/landmarks.py strip --lean "$work/Transported.lean" --emit omega
```

For a trusted handwritten file defining the expected theorems, use
`from_lean.py cantor --source FILE` or `from_lean.py strip --source FILE`.
Lean files can execute code.

## Replay a complete module directly in Lean

With the [pinned Omega compiler and definition receiver](../../receiver/#run-the-checks)
already built, run this from the Proofs root. It uses Lean 4.36 and the
two local binaries. It needs no Python renderer or Mathlib checkout.

```sh
lean --run tools/correspondence/CheckReceiver.lean
```

[CheckReceiver.lean](CheckReceiver.lean) compiles the [Euler factors](../../landmarks/riemann/reflection/factors/product.omg)
and [remainder saving](../../landmarks/riemann/inequality/remainder/saving.omg)
to fresh Psi files. The receiver checks their signatures and rejects
assumptions before exporting nameless terms. A JSON file alone provides
no evidence of that check.

* `Receive.declareModule` takes an ordered list of expected indices and
  Lean names. It resolves only earlier helpers, including those in types.
  Carrier parameters remain distinct and a single optional `Strict` level
  becomes `Prop`. The kernel checks the whole block before installation.
* [ReceiveEuler.lean](examples/ReceiveEuler.lean) compares all six types and
  bodies to handwritten Lean, including the data-valued factor. It uses
  the separate [cancellation proof](../../landmarks/riemann/reflection/factors/Cancel.lean)
  at the step where the [Lean-first proof](../../landmarks/riemann/reflection/factors/Euler.lean)
  spells out the chain. Every declaration is axiom-free. This checks
  the abstract product argument with its induction rule as a premise.
* [Module controls](ReceiveModuleChecks.lean) exercise a permutation of the
  universe slots, malformed references, changed level roles and kernel
  rejection of a later body. The Euler comparison also rejects a well-typed
  identity application wrapped around the product proof.
* The [single-definition checks](ReceiveChecks.lean) retain the stricter
  `Receive.declare` interface used by the [remainder proof](../../landmarks/riemann/inequality/remainder/).

To compare against a previous run's native `Saved.lean`, set `evidence`
to the archived directory. This optional check uses `sha256sum` to require
the [recorded digest](CheckReceiver.lean) before compiling the file and
comparing its six types and bodies. The current runs read kernel terms directly.

```sh
lean --run tools/correspondence/CheckReceiver.lean \
  --saved "$evidence/native/product_nonzero/Saved.lean"
```

## Recheck a caller with a new proof

[Rebuild.lean](Rebuild.lean) takes the names of a compiled theorem, one
of its direct dependencies, a replacement theorem and a fresh name.
It checks the two dependency statements for equality up to renaming
universe parameters. It redirects every occurrence in the proof body
and asks the Lean kernel to check the new declaration at the original
type. To update a chain, start at the innermost use and repeat for each
caller. The old declarations stay in the environment.

This operation covers direct theorem references. To establish that
the replacement uses a specific Omega result, check the saved artifact,
the proof path and the axiom list separately. The
[checks](RebuildChecks.lean) replace two uses of a polymorphic theorem
and reject a different statement, a missing dependency and an unchanged
dependency. They work with Lean 4.35 and 4.36.

```sh
d=$(mktemp -d)
cp tools/correspondence/Rebuild.lean tools/correspondence/RebuildChecks.lean "$d/"
(cd "$d" && export LEAN_PATH="$d" && lean -j1 -o Rebuild.olean Rebuild.lean &&
  lean -j1 RebuildChecks.lean)
```

## Compare saved bodies with source

After [preparing the pinned compiler and Cantor imports](../../mathematics/README.md#run-the-checks),
run the Cantor comparison from the Proofs root. The Lean runner builds
the definition receiver with `mbx`. Both directions use direct Lean
expressions for the returning proof.

```sh
lean --run tools/correspondence/Roundtrip.lean --check
```

[ExportCantor.lean](examples/ExportCantor.lean) supplies the Omega interface
and checks its interpretation against [the handwritten proof](../../lean/Cantor.lean).
[Lift.lean](Lift.lean) lifts the local function `refute` into a helper,
capturing the telescope through the last binder used by its type or body.
An alternate Lean proof must change the generated Omega applications.
This path handles one carrier, one `Strict` parameter, local bindings,
applications and unary lambdas. It refuses nested lambdas and globals.

The receiver checks each saved proof against the same independently
written `missing` statement. [ReceiveCantor.lean](examples/ReceiveCantor.lean)
checks all five returned types and bodies against explicit Lean witnesses.
Swapping the two final witnesses preserves the type and fails the body
check. Each returned proof then supplies `Missing` to `fromMissing` to
derive non-surjectivity without axioms. The [recorded hashes](examples/cantor.json)
cover the two Omega sources with their carriers, Psi files, certificates
and exported terms. With `--check`, the runner also compares the two
resulting theorem statements and [full proof costs](../dependencies/#cantor-comparison)
against Mathlib’s `Function.cantor_surjective`.

The following checks use the [Omega interface
extractor](interfaces/) to remove the native proof bodies before lifting
the handwritten Lean terms. The first run checks all ten modules in one
batch. Later runs recheck the cached inputs, statuses, controls and header
hashes. Use `lean --run tools/correspondence/Roundtrip.lean --interfaces`
to force a fresh batch independently of Mathlib.

For the full checks, prepare the corresponding Mathlib imports first.
By default the driver builds the definitions receiver. For repeated checks
after a local build, add `--built` to use `receiver/target/debug/examples/definitions`.
Rebuild after changing the receiver or its dependencies.

```sh
lean --run tools/correspondence/Roundtrip.lean --euler --check
lean --run tools/correspondence/Roundtrip.lean --height --check
lean --run tools/correspondence/Roundtrip.lean --gap --check
lean --run tools/correspondence/Roundtrip.lean --helpers --check
lean --run tools/correspondence/Roundtrip.lean --symmetric --check
lean --run tools/correspondence/Roundtrip.lean --prices --check
lean --run tools/correspondence/Roundtrip.lean --colength --check
lean --run tools/correspondence/Roundtrip.lean --secants --check
```

The [Euler run](examples/euler.md) re-exports Omega's checked terms
through Lean before and after expanding the cancellation lemma.
It includes the [`--product` check](examples/euler.md#finite-products-from-lean), which starts from
handwritten Lean for the five factor definitions and the two
[induction laws](../../landmarks/riemann/reflection/factors/induction/).
Lean checks the returned types and bodies against the originals. Both
concrete finite-set proofs must use product induction derived from
the empty and insertion cases.
The strip caller also uses a separate saved reflection certificate.

The [determinant run](examples/height/) starts from a handwritten Lean
height calculation. Its translation matches the native Omega proof term
for term. Both callers derive the same bound on complex Gram determinants.

The [trace run](examples/gap/) lifts a local function whose proof argument
depends on its embedding argument. Re-expanding the saved helper must
recover the original Lean body.

The [local helper run](examples/helpers/) recovers a shared function
from each proof and keeps both uses. The returned proofs bound the image
of a matrix over a finite ring and show that two bases with the same Gram
matrix differ by a unitary matrix.

The [symmetric power run](examples/symmetric/) follows the restored
intertwining proof into the compressed unitary action. Its degree-one
entries recover the input matrix, so switching the product order fails
for noncommuting inputs. These are whole-module checks.

The [frame cost check](examples/prices/) recovers the proof
from the handwritten [Lean argument](../../landmarks/riemann/inequality/ramification/prices/ReceiveCharge.lean)
before the receiver installs any Omega declaration. Both exports must
produce the same saved term. The restored proof must typecheck inside
the [bound for real powers](../../landmarks/riemann/inequality/ramification/prices/CostPooling.lean).
Both Psi files occupy 3,237 bytes. Their digests differ and the two
receiver exports have identical bytes.

The [row elimination check](examples/colength/) follows the recovered
membership law through the induction that clears a matrix column and
the determinant expansion that removes it. Replacing the saved proof
with the handwritten one must fail the dependency check.

The [planar flow check](examples/secants/) follows both recovered proofs
into the interval argument for the [secant lift](../../landmarks/poincare/secants/).
It tests what fails when the duration can be zero.

The table below covers standalone certificates.

| Saved target | Native Omega | Native after inlining | Translated from Lean |
| --- | ---: | ---: | ---: |
| [Cantor diagonal lemma](examples/cantor.json) | 1,012 bytes | Unmeasured | 806 bytes |
| [Euler-factor contradiction](examples/euler.json) | 3,946 bytes | 2,896 bytes | 2,869 bytes |

These sizes cover the certificate for the target and its preceding
definitions. They exclude the carrier, compilers, kernel and Lean caller.
Each run prints an evidence directory. `--check` compares sizes and file
hashes with the recorded results.

The [receiver](../../receiver/) checks each saved proof against a separately
written target and rejects assumptions. [Compare.lean](Compare.lean) walks
the compiled types and bodies of the returned definitions, comparing
binders, applications, helpers and universes with the source translation.
Wrapping a proof in the identity function preserves its type and must fail
the body comparison.

To inspect an existing certificate, run `python -B receiver/definitions.py`
and replace `DIR` below with its printed directory. The six targets are
`missing`, `reflect_zero`, `impossible`, `avoid`, `product_idempotent` and
`product_symmetric`. The [two product proofs](../../landmarks/riemann/inequality/isometry/product.omg)
share a file. Neither uses the other. The receiver exports only reachable
terms, and the [module checker](module_replay.py) independently traces
references through the saved types and bodies to check that selection.

```sh
python -B tools/correspondence/certificate.py product_symmetric DIR/product_symmetric/product_symmetric.certificate
python -B tools/correspondence/certificate.py avoid DIR/avoid/avoid.certificate
python -B tools/correspondence/certificate.py impossible DIR/impossible/impossible.certificate
```

[Whole-module replay](module_replay.py) also exports definitions without
standalone targets. See the [receiver's module checks](../../receiver/#match-a-complete-module),
the [Riemann replay](../../landmarks/riemann/criterion/#replay-every-translated-definition)
and the [Poincaré replay](../../landmarks/poincare/atlas/#trace-the-saved-omega-proofs).

## Supported terms

[Recursive products](../../landmarks/riemann/reflection/factors/traversal/) use a separate
exporter for an explicit `List.rec` on the final parameter with a constant
motive. It derives signatures and branches from elaborated Lean and
uses the checked list declaration schema. The Euler argument uses the
returned artifact. Lean proves agreement with the unordered product.

* [telescope.py](telescope.py) reads dependent binders and universes.
  It interprets Omega `Type<u>` as Lean `Type u` and a separate
  `Strict<v>` universe as `Prop`. The inverse needs the Omega signatures
  to restore the erased proposition level and visibility.
* [dependent.py](dependent.py) reads explicit applications and partial
  helper calls. The canonical Lean parser requires parentheses around
  each application. The checks reparse both renderings.
* [Extract.lean](Extract.lean) reads axiom-free elaborated theorems and
  safe, transparent value definitions such as the [Euler factor](examples/FiniteProduct.lean).
  [Lift.lean](Lift.lean) reads earlier polymorphic helpers and their
  bound carrier arguments, including partial applications. Carrier
  levels may be shared. The exporter checks the pattern against Lean and
  supplies each formal level once. [Callback.lean](Callback.lean) handles
  a final consumer applied directly to a local function with dependent
  parameters. It also extracts one leading local proof function, keeping
  the parameters needed by its type and body, including indirect
  dependencies. Both cases use signatures for the helper and its caller.
  [lower.py](lower.py) substitutes local bindings, lifts unary lambdas and
  handles earlier helpers applied to bound carrier types. The supported
  projection unwraps Mathlib's `Set` for Cantor. Nested lambdas, arbitrary
  constants and computed carrier arguments are outside this fragment.

The checks establish the named interpretations. They do not establish
general equivalence of Lean and Omega.

## Small proofs and tests

These two examples only need the Lean prelude and Omega library. Their
claim files specify the order and types of the premises. The parser accepts
single-letter propositions, implications and fully applied premises.

```sh
d=tools/correspondence
python -B "$d/translate.py" "$d/examples/branch.lean" --claim "$d/examples/branch.claim"
python -B "$d/translate.py" "$d/examples/composition.omg" --claim "$d/examples/composition.claim"
python -B -m unittest discover -s "$d" -p test_translate.py
```

Run the full suite, including the Mathlib checks, with
`python -B -m unittest discover -s tools/correspondence`.
