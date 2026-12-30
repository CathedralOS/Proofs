# CathedralOS Proofs

We write mathematical proofs in [Omega](https://github.com/CathedralOS/Omega) and check their statements against pinned Lean references. Our first two long-term targets are the Riemann hypothesis and the three-dimensional Poincaré conjecture. **Both remain open in Omega.**

## Try Cantor’s diagonal argument

Imagine a table whose rows claim to list every subset of an arbitrary type. Form a subset by reversing each diagonal entry. At column `a`, this subset disagrees with row `a`. No row can list it.

Read the [Omega proof](mathematics/logic/diagonal/cantor.omg) alongside the [Lean interpretation](lean/Cantor.lean). Omega checks the two directions of membership at the diagonal. Lean uses this argument to rule out a surjection onto the power set. The verifier removes a necessary proof step and swaps an implication to check that Omega refuses both changes.

After [installing the pinned tools](mathematics/README.md#run-the-checks), run these from the repository root.

```sh
python -B verify.py --port Function.cantor_surjective
python -B verify.py --port Nat.sqrt_eq --port Bool.and_comm
```

To [replay the Cantor proof](receiver/README.md), run `python -B receiver/cantor.py`. The receiver extracts a 1,012-byte certificate for the Omega diagonal lemma from an augmented Psi file. A separate process checks its body against an independently written statement and refuses any axiom. This uses Omega's kernel. Lean separately connects the lemma to the power-set theorem.

The second `verify.py` command also exercises saved proof replay for Boolean commutativity. Use `python -B verify.py --list` to browse the [registered names](verification/ports/). For the entire registered corpus, including substitutions between saved artifacts, run `python -B verify.py --jobs 3`.

Each successful run writes `report.json` beside the compiler logs. The index distinguishes source checks, execution and independent replay. It records the revisions, refusals, hashes of declared inputs at the end of the run and hashes of saved artifacts. Keep the source tree fixed during verification.

## Check the translation

```sh
python -B tools/correspondence/landmarks.py cantor
python -B tools/correspondence/landmarks.py strip
python -B tools/correspondence/landmarks.py poincare
```

Each command translates an Omega proof to Lean, substitutes it into a separately written statement and translates the term back to Omega. The reverse direction needs the original signatures to recover universe information. The [translation guide](tools/correspondence/) includes a Lean-first example and the supported syntax.

Start with a handwritten Lean theorem using `python -B tools/correspondence/from_lean.py cantor` or `python -B tools/correspondence/from_lean.py strip`. The extractor reads the elaborated proof and uses the Omega interface to restore universe information.

## Research targets

| Project | Current work | Remaining proof |
| --- | --- | --- |
| [Riemann and Dirichlet L-functions](landmarks/riemann/) | [Derive all five statements](landmarks/riemann/criterion/) from the one-sided prime remainder estimate and the zero criterion, through the [primitive bound](landmarks/riemann/reflection/). | Prove both analytic premises and their dependencies in Omega. Measure any compression over the whole dependency graph. |
| [Three-dimensional Poincaré](landmarks/poincare/) | [Reduce the homotopy-sphere statement](landmarks/poincare/Smoothing.lean) to piecewise-linear approximation, a smoothing model and smooth Poincaré. Lean uses Omega lemmas in chart gluing, compactness and simple connectivity. | Construct the geometry, Ricci flow with surgery, extinction and topological conclusions in Omega. |

### How much shorter is the Riemann reduction?

Starting with the same half-plane nonvanishing hypothesis, both arguments put every Dirichlet L-function zero in the open strip on the critical line. Staying at the conductor removes two steps from the argument. [Reproduce the comparison](landmarks/riemann/reflection/comparison.md) or inspect the [recorded counts](landmarks/riemann/reflection/measurements/strip.json).

| Compiled Lean expression nodes | Upstream | Via the primitive character | Reduction |
| --- | ---: | ---: | ---: |
| Local to this implication | 8,378 | 4,580 | 45.33% |
| Including transitive dependencies | 17,090,462 | 17,070,116 | 0.119% |

Across [all five endpoints together](landmarks/riemann/reflection/comparison.md#five-endpoints-together), reflecting at the conductor saved 31.65% locally and 0.119% including dependencies. Sharing the strip argument with zeta as well saved **51.60% locally** but **increased the total by 10.11%**. These comparisons leave the common hypothesis open.

The [Cantor comparison](tools/dependencies/) shows why we measure dependencies too. In that case the shortest final term leads to a larger total proof.

## Reading the results

- [Mathematics](mathematics/README.md) contains the shared Omega library, negative controls described by family and the full verification procedure. [Lean](lean/) holds small reference files. [Declaration inventories](inventory/) identify upstream names.
- [Two-way translation](tools/correspondence/) preserves proof applications in a restricted common fragment. Paired source checks elsewhere still require review of the correspondence between definitions.
- [Dependency measurements](tools/dependencies/) compare compiled proofs, including assumptions reached through types and bodies.
- [The receiver](receiver/) checks selected saved Psi certificates against independently requested judgments. [Kernel soundness](soundness/) tracks what has been proved about the implementation.
- [Compiler qualification](tools/qualification/) compares a valid declaration with a false one. Keep the [Omega pin](omega-revision) until candidates pass the negative controls as well as the positive examples.

A source check, agreement on the intended mathematical statement, and replay of a certificate are separate claims. A conditional result must state its premises. Every landmark must account for the assumptions of its entire proof, including assumptions introduced through definitions.

See the [research and review plan](landmarks/README.md) for how to contribute and measure progress.
