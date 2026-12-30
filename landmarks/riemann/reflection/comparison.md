# Cost of reflecting zeros at the conductor

For the same implication, the primitive-character argument reduced the
**local compiled term count by 45.33%**, from 8,378 to 4,580 expression
nodes. Including all reachable Lean and Mathlib declarations, the reduction
was **0.119%**. Both roots use exactly `propext`, `Classical.choice` and `Quot.sound`.
The common hypothesis remains an input. The saving applies to one
conditional reduction. The upstream helpers establish a stronger symmetry
result than the endpoint needs. This experiment measures the benefit of
specializing to the endpoint, including the effect of different Lean tactics.

## Reproduce

From the Proofs root, use the pinned Lean and cached Mathlib and GRH
repositories described in [the Riemann overview](../README.md).

```sh
python -B landmarks/riemann/reflection/comparison.py
python -B landmarks/riemann/reflection/comparison.py --full
```

[comparison.py](comparison.py) extracts files from the pinned Git tree and
compiles both arguments together. It uses the definitions in
[Statements.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Statements.lean)
and checks each endpoint against
`DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine`.
The only shared mathematical import is
`Mathlib.NumberTheory.LSeries.Nonvanishing`. Lean's prelude is also
imported by the generated term. Both checks require the same exact axiom
report and reject reachable placeholders.

- **Upstream.** Include every lemma in [ZeroSymmetry.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/ZeroSymmetry.lean)
  and the `New.zeros_on_line` step of [New/Main.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Main.lean).
  Skip the separate zeta step and replace the original import chains
  with the common import.
- **Primitive.** Include the generated Lean translation of
  [primitive.omg](primitive.omg), [Primitive.lean](Primitive.lean) and both
  `fromHalfPlane` and `allCharacters` from [Equivalence.lean](Equivalence.lean).
  The endpoint composes these adapters. This includes the cost of restricting
  the common hypothesis to primitive characters and applying the result back
  to every character. The script requires this proof to use the translated
  Omega term and rejects any dependence on the upstream `New` proofs.

## Local costs

| Root | Declarations | Type nodes | Body nodes | Total | Direct imported names |
| --- | ---: | ---: | ---: | ---: | ---: |
| `New.zeros_on_line` | 9 | 606 | 7,772 | 8,378 | 493 |
| `Reflection.zeros_on_line` | 10 | 334 | 4,246 | 4,580 | 341 |

The [dependency walker](../../../tools/dependencies/) counts distinct Lean
subexpressions within each type, value and recursor rule, summed over the
reachable declaration graph. Both local totals include the shared statement
definitions and every reached compiler-generated helper. Each declaration
counts once per root. The last column counts distinct names at the boundary
of the local graph. The local totals exclude imported bodies, the argument
for the common hypothesis, source comments, Omega compilation, Psi artifacts
and verification time.

## Including imported dependencies

| Root | Declarations | Type nodes | Body nodes | Total |
| --- | ---: | ---: | ---: | ---: |
| `New.zeros_on_line` | 57,325 | 4,587,886 | 12,502,576 | 17,090,462 |
| `Reflection.zeros_on_line` | 57,231 | 4,580,165 | 12,489,951 | 17,070,116 |

The optional `--full` run follows the transitive dependencies of each
root through its imported declarations. It takes several minutes and
independently checks the reachable axioms against the Lean reports. Both
runs gave identical local counts. The full graph shrank by 94 declarations
and 20,346 nodes, including the 3,798 nodes saved locally. The large cost of
the underlying analysis puts the local saving in context.

Both sides were re-elaborated under Lean `611c117b` and Mathlib `fc4f59e5`.
The original upstream build has different pins. The JSON report includes
the pins for this common environment and the SHA-256 of the assembled source.
This measurement used
`83edc58a6b64d3ed10a686eb90f778896a826a159c9725e51571a82c8cae64aa`.
