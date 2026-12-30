# CathedralOS Proofs

Read a mathematical argument in [Omega](https://github.com/CathedralOS/Omega),
compare it with Lean, then check what survives in the saved proof.

| Start here | What has been checked | What remains |
| --- | --- | --- |
| [Cantor’s theorem](tools/correspondence/#compare-saved-bodies-with-source) | A diagonal argument written in either language survives translation and saved proof replay. Lean derives the power-set theorem without axioms. | Complete for this statement. |
| [Riemann and Dirichlet L-functions](landmarks/riemann/) | [Short bases](landmarks/riemann/inequality/ramification/frames/) give a [class number bound](landmarks/riemann/inequality/ramification/denominators/) for the [unitary group](landmarks/riemann/inequality/ramification/unitary/). The [conditional proof](landmarks/riemann/criterion/reports/frames.json) reaches 63 saved Omega definitions among 2,458 local declarations. | Prove [one box spans every lattice](landmarks/riemann/inequality/ramification/minimum/) and supply a coefficient representation with the [analytic and Hecke estimates](landmarks/riemann/inequality/ramification/classes/FromClasses.lean). |
| [Three-dimensional Poincaré](landmarks/poincare/) | [Induction from extinction](landmarks/poincare/extinction/) recovers the sphere given controlled traces. [Iterated recapping](landmarks/poincare/prune/) gives exactly k topological replacements for k tubes. [Simple connectivity](landmarks/poincare/stages/) propagates through a trace. [Replacement balls](landmarks/poincare/embedding/) embed smoothly at every step. | Construct controlled traces, iterate the smooth reduction, and prove PL approximation and compact PL smoothing. |

**Riemann and Poincaré remain open in Omega.** Lean supplies much of the
mathematics in both reductions. The [translation tools](tools/correspondence/#supported-terms)
cover a restricted fragment shared by the languages.

## Try Cantor’s diagonal argument

Suppose a table lists every subset of a type, one row per element.
Make a new subset by reversing each diagonal entry. At column `a` it
disagrees with row `a`, so no row can contain the new subset.

Compare [the Omega steps](mathematics/logic/diagonal/cantor.omg) with
[the Lean proof](lean/Cantor.lean). Find other proofs by subject, source
file, module or theorem name. These commands only need Python.

```sh
python -B verify.py --find diagonal
python -B verify.py --show Function.cantor_surjective
```

After [setting up the compilers](mathematics/README.md#run-the-checks),
check both sources and two deliberately damaged proofs. Then start from
each language, recover the proof from Omega’s Psi file and have Lean use
the recovered body to prove non-surjectivity.

```sh
python -B verify.py --port Function.cantor_surjective
lean --run tools/correspondence/Roundtrip.lean --check
```

The [proof costs](tools/dependencies/#cantor-comparison) compare each recovered
argument with Mathlib’s proof of the same statement.

For a proof with a mathematical application inside the Riemann argument,
try the [Euler factor](tools/correspondence/examples/euler.md).

## Reading the results

The [shared library](mathematics/) has 1,624 registrations. The
[verification report](verification/) separates 1,591 source checks, three
executions and 30 saved-proof replays by the strongest check completed.
Registrations can share a proof or specialize one statement at several
types. Omega refused 2,548 mutations of the sources.

- [Lean references](lean/) and [declaration inventories](inventory/) identify the statements and dependencies.
- [The receiver](receiver/) checks saved proofs against separate targets. [Soundness](soundness/) tracks proofs about the checker itself.
- [Tools](tools/) cover two-way translation, dependency measurements and compiler qualification.
- [Landmarks](landmarks/) explains how to freeze a statement, trace its open assumptions and compare proofs.

## How much shorter is the Riemann reduction?

For the [five pinned conclusions together](landmarks/riemann/reflection/shared.md), the shortest route we measured shares a single reflection argument. It handles ζ as the modulus-one character and treats the other characters at their conductors. Every route starts with the same half-plane nonvanishing assumption. Proving that assumption remains open in Omega.

| Compiled Lean expression nodes | Upstream | Shared reflection | Reduction |
| --- | ---: | ---: | ---: |
| Local to the conditional argument | 12,001 | 4,740 | 60.50% |
| Including transitive dependencies | 17,098,077 | 17,074,303 | 0.139% |

The [first attempt at sharing](landmarks/riemann/reflection/comparison.md#five-endpoints-together) saved 51.60% locally but **increased the total by 10.11%**. Moving the shared step earlier prevented that increase. The [Cantor comparison](tools/dependencies/) also shows why we count imported dependencies.

The [level-prime splitting proof](landmarks/riemann/construction/quadratic/#measuring-the-splitting-proof)
uses divisibility and conjugation to bypass a residue-degree calculation.
On the upstream Lean 4.35 toolchain this saves **13.12%** including
transitive dependencies for that one statement. Its local caller module
is larger. Counting the imported proof reverses the comparison.

### Prime remainder estimate

Keeping the actual completion costs lowers the [coefficient from 20 to 18](landmarks/riemann/inequality/remainder/) under the same arithmetic
hypotheses. The sharpened proof reaches 44 saved Omega definitions.
For the same conditional statement it uses [1.06% fewer local Lean expression nodes](landmarks/riemann/inequality/short/#local-proof-costs).
[Coefficient 10](landmarks/riemann/inequality/dimension/) needs one extra
assumption relating the source dimensions. With the [short-vector inputs](landmarks/riemann/inequality/short/),
[stopping earlier](landmarks/riemann/inequality/threshold/) lowers 10 to 5.00001. That proof uses
0.93% more local expression nodes. [Weighted projections](landmarks/riemann/inequality/weighted/)
lower 5.00001 to 3.00001 and save 3,603 nodes including imports, under the
same assumptions. With [explicit comparison operators](landmarks/riemann/inequality/places/comparison/#nine-units-for-the-height)
the bound drops to 2.00001. On the [Hecke inputs](landmarks/riemann/inequality/places/hecke/),
[adaptive weights](landmarks/riemann/inequality/adaptive/) improve 2.00001 to
$2+10^{-50}$ and add 7,221 expression nodes including imports. These coefficients measure
the numerical bound. The storage comparison below uses
the earlier 43-definition route.

### Saved Omega proofs

Across the 20 modules of the [determinant argument](landmarks/riemann/criterion/batch.md#the-determinant-argument-with-20-modules),
sharing one Psi file accounts for most of the saving. Inlining four helpers
saves another 1,777 bytes. Lean checks the recovered bodies against the
originals after expanding those helpers.

| Storage for the same argument | Bytes | Reduction |
| --- | ---: | ---: |
| Separate Psi files | 73,947 | — |
| Shared Psi file and module index | 38,871 | 47.43% |
| Shared file and index with four helpers inlined | 37,094 | 49.84% |

These sizes cover the Omega portion of a conditional derivation. They exclude
the surrounding Lean mathematics. Reproduce the comparison with
`python -B landmarks/riemann/criterion/batch.py --covolume --check`.
