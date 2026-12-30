# Lean and Omega proof correspondence

Both tools translate explicit proof applications and require the source
and destination to pass their respective compilers. They transport terms
within restricted fragments. Each landmark also has an independent Lean
statement or caller that checks what the transported proof establishes.

Run the commands from the Proofs root with the pinned Lean on `PATH` (or
set `LEAN`) and the compiler built by [verify.py](../../verify.py) in
`.omega/target/debug/`. The landmark checks use the pinned Mathlib checkout
in `.out/upstream/mathlib4` and the modules used by their reference files.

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

The inverse accepts the emitted Lean grammar with replacement proof terms.
It cannot interpret arbitrary Lean tactics or recover the erased proposition
universe without the supplied signatures. The independent Lean checks
establish the stated specializations. General equivalence of the two
foundations and independent replay of Psi artifacts remain separate work.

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
