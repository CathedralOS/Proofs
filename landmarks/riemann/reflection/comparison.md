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

From the Proofs root, use the pinned Omega, Lean and cached Mathlib and GRH
repositories described in [the Riemann overview](../README.md).

```sh
python -B landmarks/riemann/reflection/comparison.py
python -B landmarks/riemann/reflection/comparison.py --full
```

[comparison.py](comparison.py) extracts files from the pinned Git tree and
sends them to the [Omega formatter](sources/). Lean compiles both arguments
together using the definitions in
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

## Five endpoints together

A [second experiment](shared.md) uses the common nonvanishing premise to
avoid the extra cost of unconditional boundary theorems. It improves on
all four totals below.

The cheapest of the four routes **including imports** uses the primitive
character for the strip and keeps the upstream zeta argument. Sharing the
strip proof with zeta saves more local work but increases the total. The
following counts apply to the conditional final steps alone.

| Route | Local declarations | Local nodes | Full declarations | Full nodes | Full change |
| --- | ---: | ---: | ---: | ---: | ---: |
| Upstream | 16 | 12,001 | 57,350 | 17,098,077 | — |
| Share the strip with zeta | 16 | 9,606 | 60,453 | 18,846,814 | +10.228% |
| Reflect at the conductor | 17 | 8,203 | 57,256 | 17,077,731 | −0.119% |
| Both changes | 17 | 5,808 | 60,364 | 18,827,354 | +10.114% |

[The four-way check](joint.py) compiles all routes together. Each takes
`DirichletLNonvanishingRightOfHalf` and returns the same conjunction of the
five [pinned statements](../README.md). This includes returning the input
as one component and using the same proof for the two equivalent zeta
formulations. Each row counts shared dependencies once. The checker requires
the selected upstream or translated Omega lemmas to occur in that row's
graph, rejects the alternate lemmas, and checks the same three axioms as
above. See the [separate type and body counts](measurements/joint.json)
and [single-implication data](measurements/strip.json).

### Checking resources

| Route | Lean source bytes | .olean bytes | Wall seconds, runs 1 and 2 | Peak RSS, KiB |
| --- | ---: | ---: | ---: | ---: |
| Upstream | 8,826 | 335,488 | 17.892, 24.567 | 3,987,240 |
| Share the strip with zeta | 11,275 | 311,016 | 22.272, 15.165 | 3,985,476 |
| Reflect at the conductor | 7,232 | 229,752 | 11.003, 21.466 | 3,976,008 |
| Both changes | 8,946 | 192,888 | 13.801, 20.261 | 3,969,912 |

[resources.py](resources.py) builds each route in isolation with one Lean
worker and cached imports on Linux, reversing the order on the second pass.
The [Omega formatter](sources/) prepares the common theorem statements
and proofs before each process starts timing Lean.
Each run starts with a fresh module and checks the root's axiom report.
Source bytes include generated code and comments. Module bytes exclude all
imported files. Peak RSS is the larger of two readings. The [raw samples](measurements/resources.json)
include CPU times and source hashes. These are Lean elaboration and compilation
costs on a shared machine. The timing variation precludes a speed claim.

```sh
python -B landmarks/riemann/reflection/joint.py --full
python -B landmarks/riemann/reflection/resources.py
```
