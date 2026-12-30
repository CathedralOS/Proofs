# From the prime remainder to nonvanishing

**Conditional result.** The [number-field proof](../construction/quadratic/)
specializes the joint argument to the rings of integers of the pinned fields.
[The determinant argument](Covolume.lean) reduces the remaining hypothesis
to the construction of forms with explicit local and global estimates.
The [covolume replay](reports/covolume.json) reaches 43 saved Omega definitions.
The [arithmetic frame criterion](../inequality/ramification/arithmetic/) constructs
the short source and [reaches 68](reports/arithmetic-frames.json). Its remaining
hypothesis includes the lift, lattice inclusion, signed-column bounds and Hecke data.
[The basis criterion](../inequality/ramification/colength/) constructs the
lattice inclusion, derives the local chains from one matrix per place
and [reaches 69](reports/presentation.json). [Weighted minors](../inequality/ramification/minors/) give the
matrices under finite probe and denominator bounds and
[reach 71](reports/minors.json). [The tower criterion](../inequality/ramification/tower/) derives
the probes and comparison data for a common metric and
[reaches 73](reports/tower.json). [Two twists](../inequality/ramification/paired/) suffice for the
divisibility tests. This proof [reaches 72](reports/two-twists.json)
and avoids the all-twist selection step. [Single-column exchanges and power traces](../inequality/ramification/witnesses/)
supply two finite tests at fixed indices and [reach 79](reports/witnesses.json).
The estimates for the actual lift remain open.
[Systems.lean](Systems.lean) reaches all five pinned
statements under the [system bounds](../inequality/README.md). It includes
the [weighted prime number theorem](../tauberian/PNT.md), the
[zero criterion](zeros/) and the [scale construction](../construction/Construction.lean).
The proof uses pinned Lean arguments and 32 translated Omega definitions.

## What remains

Fix a [context](../construction/Context.lean) giving a bound and a positive
number of classes for each set of parameters. `Construction.available`
constructs data at every sufficiently large scale. They satisfy the integer
constraints and carry witnesses for the sparse set and prime windows.

For **each** supported projection, `Inequality.Bounds` asks for a system
of linear maps, integral vectors, Gram matrices and index witnesses with
[four properties](../inequality/Forms.lean).

1. Short integral vectors span the source.
2. A controlled number of translated images spans almost all the target.
3. The index contribution of each translate obeys the stated budget.
4. Independent families of sufficient size satisfy the lower bound relating
   their covolume and index to the main amount.

The number fields are constructed. Building the systems and their local
matrix witnesses remains open. The [comparison](../inequality/Comparison.lean) shows
how the four properties imply the required main inequality on the very
same data. Its error bound is $45fa(\log b)^4$ for $\log b≥45$.
The constructed projections have $\log b≥128$.

## From a one-sided estimate to the strip

[Primitive.lean](Primitive.lean) derives the
[primitive bound](../reflection/Primitive.lean) from the following statements.
It then applies the existing reflection and strip proofs to obtain all five
[pinned endpoints](../Endpoints.lean) under those same premises.

1. [The one-sided estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L200-L202)
   bounds the remainder from above by $y^{-1/2+ε}$ for all sufficiently large
   real $y$, for every $ε>0$, every positive modulus $Q$ divisible by 18480
   and each prime $d≡Q/2-1\pmod Q$.
2. [The zero criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L37-L42)
   takes any positive $Q$ divisible by 8, any $D≡7\pmod 8$ coprime to $Q$,
   and any $β>1/2$. An eventual bound by $x^{β-1}$ for each prime
   $d≡D\pmod Q$ implies nonvanishing for every character modulo $Q$ at
   $s≠1$ with $\operatorname{Re}s>β$. The threshold may depend on the prime.

[Omega](../estimate/sources/) keeps the complete binders of both theorems,
turns them into universal quantifiers and omits both proofs. In the same pass
it assembles the [remainder](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L32-L66)
and [character definitions](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean#L46-L69).
This keeps the von Mangoldt weight on the class 1, the Legendre twist, both
finite sums, the logarithmic term and the constant $\operatorname{Re}G_Q(1)$.
The checker takes the quadratic character, residue class and two character
instances from the [pinned Mathlib](../../../mathlib-revision) sources.
It compiles these excerpts against the local cache with Lean 4.36.0. This
replay does not require building the full upstream Lean 4.35.0 project.

The generated inputs draw on the [Apache-2.0 sources of Luke Sernau and collaborators](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/LICENSE)
and [Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE).
[inputs.py](inputs.py) reads the [line ranges](../estimate/sources/ranges)
at those revisions and checks both stream digests before using the output.

## Earlier inputs

The [integer-to-real estimate](../estimate/) supplies the first premise.
`Criterion.fromInteger` then derives all five endpoints assuming only the
integer bound and the [zero criterion](zeros/). The [floor
estimate](../estimate/Floor.lean) discharges the rounding error by proving
the stronger bound $6/y$ for $y≥1$. Lean checks that the proof uses the translated
Omega interpolation, the even-modulus lemma and the common-divisor proof.

One step further back, `Criterion.fromScales` derives the integer bound
from [data existence, the main inequality and a weighted prime number
theorem](../estimate/Integer.lean). That intermediate statement has four inputs,
including the zero criterion. The first two must use the same admissibility
predicate. Their statements concern [numerical projections](../estimate/)
of the upstream data. Producing those projections from number fields and
proving that they preserve the identities remains open.

## Proof

For a primitive character χ modulo $q$ and $1/2<\operatorname{Re}s<1$, choose
$1/2<β<\operatorname{Re}s$. Put $Q=18480q$, $D=Q/2-1$ and $ε=β-1/2$.
Then $D≡7\pmod 8$, and $D$ is coprime to $Q=2(D+1)$ since $D$ is odd.
An [Omega theorem](../../../mathematics/arithmetic/natural/multiplication/odd_square.omg)
supplies a concrete Bézout identity for the coprimality step. Take
$a=4620q-1$, so $D=2a+1$. Then $D²=Qa+1$. Every common divisor of $D$
and $Q$ divides one. The [general remainder lemma](../../../mathematics/arithmetic/divisibility/remainder.omg)
proves this step in Omega for any equation $db=ma+r$. Its translation
specializes to divisibility by $\gcd(D,Q)$ in Lean with $b=D$ and $r=1$.
The [Lean proof](../../../lean/OddSquare.lean) verifies
this identity independently and the checker requires it in the compiled
dependencies. The connection between the two recursive natural-number
implementations still requires review.

The two exponents agree. This is the modulus choice in the
[upstream half-plane argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L239-L268).

[The Omega proof](criterion.omg) applies the exponent equality to the
bound for each prime, retaining its class witness. Partial application
supplies this family to the criterion. A zero at level $q$ lifts to one
at level $Q$, contradicting the criterion. The upper strip bound provides
$s≠1$ for both induction and the criterion. The final half-plane endpoint
retains its original exception for the principal character at 1.

Lean supplies the arithmetic, ordered-field facts and Mathlib's
`LFunction_changeLevel` formula. The translated Omega terms are axiom-free.
The concrete implication reports `propext`, `Classical.choice` and
`Quot.sound`. Proving the system bounds and porting the concrete
analytic inputs to Omega remain outstanding. By default the checker reads
Omega source.

## Reproduce

Use the [pinned checkouts](../README.md#reproduce) and the compiler and
Mathlib cache prepared for the [strip check](../check.py). From the Proofs
root, inspect the exact inputs and run the challenge.

```sh
python -B verify.py --port OmegaProofs.oddSquare --port OmegaProofs.commonDividesRemainder
python -B landmarks/riemann/estimate/premises.py
python -B landmarks/riemann/estimate/check.py
python -B landmarks/riemann/estimate/floor.py
python -B landmarks/riemann/estimate/integer.py
python -B landmarks/riemann/criterion/check.py
```

For the larger checks, prepare the caches for the [character](characters/),
[weighted prime number theorem](../tauberian/PNT.md#reproduce) and
[zero criterion](zeros/) proofs. Run the checker with the desired depth.

| Arguments | Checked conclusion | Premises | Local declarations | Translated Omega definitions |
| --- | --- | --- | ---: | ---: |
| [Default](reports/dependencies.json) | `Criterion.fromScales` | Existence, main inequality, weighted PNT, zero criterion | 173 | 17 |
| [`--pnt`](reports/primes.json) | [`Criterion.fromData`](Primes.lean) | Existence, main inequality, zero criterion | 272 | 25 |
| [`--analytic`](reports/analytic.json) | [`Criterion.fromArithmetic`](Analytic.lean) | Existence, main inequality | 443 | 29 |
| [`--systems`](reports/systems.json) | [`Criterion.fromSystems`](Systems.lean) | System bounds for the chosen context | 654 | 32 |

```sh
python -B landmarks/riemann/criterion/check.py --analytic
# Include the additional caches listed in construction/ and inequality/ for this run.
python -B landmarks/riemann/criterion/check.py --systems
```

[The checker](check.py) runs Omega on each original and its Lean round trip.
It compiles the concrete proofs, inspects the premises in the endpoint type
and follows local declarations until it reaches imports from Mathlib.
Only references through proof bodies count toward the Omega column.
Mentioning a lemma in a type alone cannot satisfy this check. The reports
include source hashes and upstream revisions. They exclude the cost of the
outstanding inputs and imported libraries. Use `--record` to regenerate
a report after reviewing changes to the proof.

Omega must reject skipping exponent transport or induction. A proof that
only lifts a zero checks in both languages but must fail the nonvanishing
challenge. [Controls.lean](Controls.lean) proves why substituting a one-third
saving, using the class 1 for the prime or closing the upper strip at 1
cannot supply the respective proof steps.

## Replay the Euler and reflection arguments

Use the directory printed by the first command in place of `DIR`.

```sh
python -B receiver/definitions.py
python -B landmarks/riemann/criterion/check.py --analytic --replay DIR
```

The [receiver](../../../receiver/) checks two certificates against
independent targets. The [translator](../../../tools/correspondence/certificate.py)
reads the verified bodies of `separate`, `cancel`, `impossible` and
`reflect_zero`. It compares their compiled Lean terms with the corresponding
source translations, rejecting even an extra application of `id`. It then
uses the four saved bodies in the proof of all five statements. The checker
requires the same dependency report and records the changed module hash in
the run output. The other 25 translated definitions come from source in
the combined check. Both arithmetic inputs remain open.

## Replay every translated definition

After preparing the same dependencies as for the corresponding source
check, run one of these commands from the Proofs root. The last stage
also needs the [height imports](../inequality/covolume/#reproduce).

```sh
python -B landmarks/riemann/criterion/saved.py --check
python -B landmarks/riemann/criterion/saved.py --systems --check
python -B landmarks/riemann/criterion/saved.py --places --check
python -B landmarks/riemann/criterion/saved.py --moments --check
python -B landmarks/riemann/criterion/saved.py --stabilizers --check
# Also prepare the dependencies listed in construction/quadratic/.
python -B landmarks/riemann/criterion/saved.py --quadratic --check
python -B landmarks/riemann/criterion/saved.py --projectors --check
python -B landmarks/riemann/criterion/saved.py --divisibility --check
python -B landmarks/riemann/criterion/saved.py --covolume --check
```

| Endpoint | Omega modules | Definitions | Report |
| --- | ---: | ---: | --- |
| `Criterion.fromArithmetic` | 11 | 29 | [Analytic replay](reports/saved.json) |
| `Criterion.fromSystems` | 13 | 32 | [Systems replay](reports/systems-saved.json) |
| `Criterion.fromRealizedSystems` | 14 | 33 | [Projection extension](reports/places.json) |
| `Criterion.fromMoments` | 15 | 34 | [Moment argument](reports/moments.json) |
| `Criterion.fromStabilizers` | 16 | 35 | [Local estimates](reports/stabilizers.json) |
| `Criterion.fromQuadratic` | 17 | 38 | [Number fields](reports/quadratic.json) |
| `Criterion.fromProjectors` | 18 | 40 | [Local projectors](reports/projectors.json) |
| `Criterion.fromDivisibility` | 19 | 42 | [Local matrices](reports/divisibility.json) |
| `Criterion.fromCovolume` | 20 | 43 | [Determinant heights](reports/covolume.json) |

The `--places` command first verifies the systems report. It then substitutes the
[saved ideal-class proof](../construction/record/principal.omg) into the
[full record projection](../construction/record/). Lean reaches 791 local
declarations, including all 33 saved definitions, and refuses a changed
place count, a sign reversal and an unrelated predicate. The two remaining
inputs are `Construction.Fields` and `Projection.Systems`.

[The runner](saved.py) emits one Psi file per Omega module and uses the
[receiver](../../../receiver/#match-a-complete-module) to check its signature.
It matches every recovered type and body against the source translation.
An extra application of `id` at the end of each module must fail the comparison.
The receiver checks separate statements for `impossible` and `reflect_zero`.
The projector stage adds two more, `product_idempotent` and `product_symmetric`.

The runner replaces every translated definition with its saved counterpart
and recompiles the Lean argument. It requires every definition to be reached
through proof bodies from the endpoint and the dependency report to agree
with the source run, apart from the changed source hashes. The same open
hypotheses remain. Lean supplies the concrete arguments for the abstract
Omega lemmas and the intervening mathematics.

The printed directory contains the generated proofs and a report. The
`--check` flag compares this fresh report with the recorded hashes. Psi
sizes include the extra carrier used for publication. The Omega source
hash covers the original file before appending that carrier.

## From moments to all five statements

The `--moments` command needs the [spread prerequisites](../inequality/spread/#check)
as well as those for `--places`. It verifies the systems and projection
reports, then [replays](moments.py) a different proof of the main bound.
[The theorem](Averaging.lean) assumes `Construction.Fields` and
`Projection.Moments`. For each complete record at a sufficiently large
scale, the latter requires a system of forms with three of the original
properties (short forms, index, long forms) and a [witness](../inequality/spread/Witness.lean).
The witness supplies a finite unitary action, a commuting projection,
two moment estimates and the coordinates of the restricted maps.
Constructing these objects and proving the estimates remain open.

The proof now derives the translate selection bound. The saved
[contraction argument](../inequality/spread/contract.omg) gives the
exponential decrease used in the induction. The [sharper rounding argument](../inequality/spread/rounding/)
gives $m\,\mathrm{rem} ≤ 20fa(\log b)^4$ for $\log b≥45$.
The earlier route with selection supplied as an input proves this
estimate with coefficient 45. The new proof uses the actual sum over places
and reaches all 34 saved definitions among 843 local declarations.
Both routes use the same weighted prime number theorem and zero criterion.

### From local estimates to the second moment

[The stabilizer argument](../inequality/stabilizers/) derives the global
second-moment bound from estimates on sets of group elements. Its error
term is `5/b⁴`, down from `9/b⁴` in the pinned source.
[The joint proof](Stabilizers.lean) reaches 917 local declarations,
including the saved Omega proof of [absorption](../inequality/stabilizers/absorb.omg).
The remaining inputs are `Construction.Fields` and `Projection.LocalEstimates`.
These include construction of the actual systems, local mass bounds,
near-isometry, short forms, the index bound and the long-form estimate.

### Specialize to the number fields

[The construction](../construction/quadratic/) discharges
`Construction.Fields`. A [separate type check](../construction/quadratic/Challenge.lean)
fixes the remaining premise and the order of all five conclusions.
The dependency check reaches the saved [conjugation argument](../construction/quadratic/conjugate.omg)
through the splitting of level primes. It also requires every definition
reached at the stabilizer stage.

### Derive near-isometry from two local factors

[The next step](Projectors.lean) constructs the projection from
[two commuting factors](../inequality/isometry/). It bounds the
near-isometry error by `3/b⁴` for `b ≥ 2`. The [statement check](ProjectorChallenge.lean)
requires exactly the preceding theorem type with `Projection.LocalEstimates`
replaced by `Projection.ProjectorEstimates`. The compiled proof reaches
1,159 local declarations, including 40 translated Omega definitions.
The argument for the product of projections directly uses both
[saved operator laws](../inequality/isometry/product.omg).
The arithmetic action, local error bounds, stabilizer estimates and three
bounds on forms still have to be supplied.

### Supply matrices for the index bound

[The divisibility reduction](Divisibility.lean) replaces the index bound
for each translate by [source colength and gauge estimates](../inequality/divisibility/).
A single matrix over the local ring handles every row of the chosen family.
Two Omega proofs control its determinant and the sum over primes. The
[statement check](DivisibilityChallenge.lean) fixes the data, scales and
conclusions. The argument reaches 42 Omega definitions among 1,233 local
declarations.

### Pay for completion and index with determinant heights

The [long-form estimate](../inequality/covolume/) completes a large
independent family to a basis, bounds the enlarged Gram determinant
and changes the pairing. The [Omega argument](../inequality/covolume/height.omg)
combines the height estimates. With the original scales the two
completion charges fit into one loss term, reducing the coefficient
from three to two. The [statement check](CovolumeChallenge.lean) rejects
both a cutoff of 44 and a bound with only one loss term. The proof
retains all five conclusions and uses 1,346 local declarations.

The [alternative comparison](../inequality/remainder/) retains the exact
completion charges, reuses the slack from the rounded translate count and
reduces the coefficient of the prime remainder estimate from 20 to 18.
Its 44th Omega definition enters Lean directly from the receiver.

## How much does inlining save?

A helper applied to all of its arguments can sometimes be replaced by its
body. For instance, `order_zero` says that a nonnegative order bounded
above by a vanishing sum is zero. Expanding that argument at its only use
in `detect` saves 425 bytes in the saved Psi file.

| Module | Removed helper | Psi bytes before | Psi bytes after |
| --- | --- | ---: | ---: |
| [Euler factors](../reflection/factors/product.omg) | `cancel` | 8,059 | 7,018 |
| [Analytic orders](zeros/residue.omg) | `order_zero` | 5,803 | 5,378 |
| [Prime windows](../construction/windows.omg) | `advance` | 4,475 | 3,708 |
| **All 13 modules including ten unchanged** | | **52,207** | **49,974** |

The [experiment](compress.py) saves 2,233 bytes (4.28%) across the
13 augmented Psi artifacts. This measures the Omega part of the conditional
argument. It excludes Lean, imported libraries, the compiler and outstanding
proof obligations. The readable sources keep their lemmas.

Run `python -B landmarks/riemann/criterion/compress.py --check` after the
[systems replay](#replay-every-translated-definition).
[The transformation](../../../tools/correspondence/inline.py) preserves
public signatures, helpers used in types and the separately challenged
`impossible` theorem. It keeps helpers still needed as partially applied
functions. The receiver checks the shortened modules against their own
source translations. Lean then [expands](../../../tools/correspondence/Inline.lean)
only the deleted names in the original proof and structurally compares all
remaining types and bodies. Comparing without expansion must fail. The
[measurements](reports/compact.json) use recorded sizes for the ten unchanged
files and fresh compilations for the three changed files.

The [batch experiment](batch.md) covers the 15 files used by
`Criterion.fromMoments`, the 17 used by `Criterion.fromQuadratic`,
the 18 used by `Criterion.fromProjectors` and the 20 used by `Criterion.fromCovolume`. It reports the savings from
sharing a single Psi file and its index separately from those due to inlining.
