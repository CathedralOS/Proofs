# Lean and Omega proof correspondence

These tools translate explicit proof applications and require the source
and destination to pass their respective compilers. They transport terms
within restricted fragments. Each landmark also has an independent Lean
statement or caller that checks what the transported proof establishes.

Run the commands from the Proofs root with the pinned Lean on `PATH` (or
set `LEAN`) and the compiler built by [verify.py](../../verify.py) in
`.omega/target/debug/`. The landmark checks use the pinned Mathlib checkout
in `.out/upstream/mathlib4` and the modules used by their reference files.

## Compare saved bodies with source

Run `python -B tools/correspondence/roundtrip.py --check` from the Proofs root.
The [Cantor experiment](roundtrip.py) builds two proofs of the same Omega
statement. One starts in [Omega](../../mathematics/logic/diagonal/cantor.omg).
The other starts with the elaborated proof of `OmegaProofs.Cantor.missing`
in [Lean](../../lean/Cantor.lean). It uses the Omega interface to recover
universe information and lifts a local function to a helper definition.

| Starting proof | Reachable definitions | Saved certificate bytes |
| --- | ---: | ---: |
| Native Omega | 3 | 1,012 |
| Translated from Lean | 2 | 806 |

Both routes emit Psi with the [receiver's extra carrier](../../receiver/README.md).
The receiver requires the exact polymorphic goal, rechecks the saved body
and rejects assumptions. Its [exporter](../../receiver/examples/support/terms.rs)
follows helper references from that body. [certificate.py](certificate.py)
builds a fresh Lean module using only this export. The independent Cantor
caller uses that module to prove non-surjectivity with no axioms.

The [Lean comparison](Compare.lean) walks both the compiled type and the
proof body of every reached definition, matching the saved module against
the separate source translation. It compares binder positions, applications,
sorts, helper references and universe arguments. Wrapping the root in the
identity function still gives a proof of the same type. The structural
comparison must detect the changed term.

The printed directory contains both source files, Psi files, certificates,
generated Lean modules and a report. The optional `--check` also compares
against the [recorded sizes and hashes](examples/cantor.json). Two fresh
directories reproduced all the hashes on the pinned Linux toolchain.
Certificate bytes exclude the compiler, kernel, carrier and Lean caller.

For existing artifacts from `python -B receiver/definitions.py`, substitute
the printed directory for `DIR` in the following command. The supported
targets are `missing`, `reflect_zero`, `impossible` and `avoid`.

```sh
python -B tools/correspondence/certificate.py avoid DIR/avoid/avoid.certificate
python -B tools/correspondence/certificate.py impossible DIR/impossible/impossible.certificate
```

This comparison covers explicit applications, dependent function types,
lambdas, variables, parameter universes and transparent earlier helpers.
It interprets a separate Omega `Strict` universe as Lean `Prop`. It checks
agreement after this interpretation and cannot recover the original names
or establish general compiler correctness.

## Start from a human-written Lean theorem

```sh
d=tools/correspondence
python -B "$d/from_lean.py" cantor
python -B "$d/from_lean.py" strip
python -B "$d/from_lean.py" cantor --source lean/Cantor.lean --emit lean
```

The first command takes the actual tactic proof of
[`missing`](../../lean/Cantor.lean). Its `intro`, `have` and `exact` steps
elaborate to lambdas, a local function and applications. The translator
lifts the local `refute` function to a private Omega helper. The generated
`missing` calls that helper directly and passes it to `backward`. This
differs from the hand-written Omega proof that factors out `diagonal`.
The independent Lean caller checks `Missing rows` and derives
non-surjectivity without axioms.

The second command extracts [`excludeBoundary` and `fromStrip`](../../landmarks/riemann/FromStrip.lean).
Their application trees match the first two definitions in
[`from_strip.omg`](../../landmarks/riemann/from_strip.omg). The Lean
application to zeta still takes the all-character strip hypothesis.

Each command prints the checked Omega module by default. Use `--emit lean`
for the re-rendered Lean proof, or `--source FILE` for a trusted replacement
file with the same named theorems. Lean files can execute code. The runner
compiles the file with `import Lean` and an appended inspection command.

1. [from_lean.py](from_lean.py) takes the ordered signatures, visibility and
   universe metadata from the selected Omega example. Lean must accept the
   source theorem at the full interpreted type. For Cantor this wraps the
   row predicate in `Set.ofPred`. The independent caller converts it back
   by membership.
2. [Extract.lean](Extract.lean) checks for axioms, opens the elaborated
   theorem and exports local variables by position. Renaming binders or
   using tactics is fine if the elaborated proof fits this fragment.
3. [lower.py](lower.py) translates applications, substitutes local bindings
   and lifts unary local lambdas. Their arguments and results must have
   types expressible as applications after head reduction. Captures include
   the outer parameters through the last one used. Earlier mapped helpers
   may take proposition parameters. Nested lambdas, arbitrary constants,
   other projections and calls requiring helper carrier arguments are
   unsupported.
4. The same checks used below reparse both renderings, run both compilers
   and apply the generated terms to the independent Lean challenge.

The selected proofs must be axiom-free. The checks cover these named
interfaces and the stated interpretation of sets. They do not translate
the surrounding Mathlib developments or prove a general equivalence between
Lean and Omega.

## Dependent proofs

```sh
d=tools/correspondence
python -B "$d/landmarks.py" cantor
python -B "$d/landmarks.py" strip
python -B "$d/landmarks.py" poincare
```

| Source | Independent Lean check |
| --- | --- |
| [Cantor](../../mathematics/logic/diagonal/cantor.omg) | The generated term inhabits [Missing](../../lean/Cantor.lean) for `rows : A → Set A`. The existing reduction then derives non-surjectivity without axioms. |
| [Strip reduction](../../landmarks/riemann/from_strip.omg) | The generated term replaces the proof of [fromStrip](../../landmarks/riemann/FromStrip.lean). The resulting Riemann conclusion still requires the all-character strip hypothesis. |
| [Map composition](../../landmarks/poincare/composition.omg) | The translated inverse laws and continuity replace their [Lean proofs](../../landmarks/poincare/Composition.lean). Lean checks the assembled homeomorphism and its equality to the map used in the finishing step. |

The last two checks cover reductions only. Neither establishes the full
landmark. Each translated definition must pass Lean's axiom check without
dependencies. The Mathlib adapters have their own expected axiom reports.

To inspect the generated Lean and translate it back, use a temporary directory.

```sh
work=$(mktemp -d)
python -B tools/correspondence/landmarks.py cantor --emit lean > "$work/Transported.lean"
python -B tools/correspondence/landmarks.py cantor --lean "$work/Transported.lean" --emit omega
```

- [telescope.py](telescope.py) reads ordered binders, dependent arrows,
  predicates and carrier instantiations. It maps Omega `Type<u>` to Lean
  `Type u` and interprets a separate `Strict<v>` universe at Lean `Prop`.
  This last operation forgets the proposition level.
- [dependent.py](dependent.py) transports the application tree, including
  partial applications of earlier helpers. Canonical Lean terms use
  parentheses around every application. The inverse takes a list of
  signatures from the selected Omega file to restore visibility, types
  and universe information. The Lean input chooses the actual proof terms.
  Both directions compare a re-parsed tree to the original.
- [landmarks.py](landmarks.py) runs the compilers and combines the
  transported module with the independent challenges. It discards the
  original Lean proofs of the transported steps. Tests include a weaker
  diagonal claim accepted in isolation by both compilers and refused
  when applied to `Missing rows`.

The `landmarks.py --lean` inverse accepts the emitted Lean grammar with replacement proof terms.
It cannot interpret arbitrary Lean tactics or recover the erased proposition
universe without the supplied signatures. The independent Lean checks
establish the stated specializations. General equivalence of the two
foundations and independent replay of Psi artifacts remain separate work.

## Start from a handwritten Euler-factor proof

Run `python -B tools/correspondence/euler.py --check` to [lower the Lean
cancellation argument](examples/euler.md) to Omega, recover its saved proof
and check both the original bodies and the Lean application to the strip.
The resulting certificate is 2,869 bytes. Inlining a helper in the native
proof already gets to 2,896 bytes, so the remaining saving is 27 bytes.

## Recover whole Omega modules

[The module receiver](../../receiver/#match-a-complete-module) also
exports definitions that have no standalone certificate. For every
module [module_replay.py](module_replay.py) compares all types and
bodies with the source translation. [The Riemann replay](../../landmarks/riemann/criterion/#replay-every-translated-definition)
replaces each translated module with its saved terms in the concrete Lean
argument. The final dependency check starts at the conditional theorem
and requires a path to every replaced body.

## Small implication examples

These examples only need the Lean prelude and Omega's bundled library.

```sh
d=tools/correspondence
python -B "$d/translate.py" "$d/examples/branch.lean" --claim "$d/examples/branch.claim"
python -B "$d/translate.py" "$d/examples/composition.omg" --claim "$d/examples/composition.claim"
```

The separate [composition claim](examples/composition.claim) says that
from `P → Q`, `Q → R` and a proof of `P`, we can derive `R`. This smaller
parser enforces the exact signature, including the order of premises.
It accepts single-letter proposition variables, implications between
them, and fully applied premises. It maps `Prop` to `Strict<0>` and checks
argument types before invoking either compiler.

## Tests

```sh
python -B -m unittest discover -s tools/correspondence
```

The tests include a Mathlib challenge. For the prelude-only tests, pass
`-p test_translate.py` to discovery. The runners check Lean's version and
the Omega checkout revision and rely on the caller to supply matching builds.
