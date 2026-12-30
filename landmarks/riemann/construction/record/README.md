# Projecting the full record

The [quadratic and cyclotomic construction](../quadratic/) supplies the
field inputs to this projection. The checks below work for any instance.

With the [construction prerequisites](../#reproduce) run
`python -B landmarks/riemann/construction/check_projection.py`.
This includes the preceding check. [The Omega generator](sources/) retains
all fields of [the original record][record]. In the Lean 4.36 model,
the two rings of integers, constants and discriminant are parameters and
places use the finite unit coordinates in the [construction](../).

[Fields.lean](Fields.lean) lists the remaining number-field inputs. They
include the discriminant range, a conjugate imaginary unit, a multiplicative
ideal norm, a map to a finite group of classes, an element of the required
norm for each principal ideal and a splitting statement for each eligible
prime. From these, [Omega](principal.omg) transports principality from
$I_qJ_q$ to $I_pJ_q$ when $I_p$ and $I_q$ have the same class. The norm
is $pq$. [Realization.lean](Realization.lean) also builds an element of
norm $N$ from its verified two-square expression, constructs the full
record and proves `Projection.supplied` with the pinned scale choices.

[Projection.lean](Projection.lean) uses a single predicate
`Realized P d := ∃ D : New.Data P, project D = d`. The [prime-sum proof][sums]
is replayed in the finite model to show that projection preserves both the
population $f$ and the total remainder. This includes the sum over places,
the contribution of each residue class and the logarithmic weight average.
[Counts.lean](Counts.lean) computes the population by multiplying Euler
totients, and [Limits.lean](Limits.lean) derives the needed cutoffs directly
from divisibility. `Projection.joint` proves `Existence Realized ∧ Star Realized`
**assuming** the field inputs and [the original main inequality][main] for
the parameterized record. It leaves the concrete field interpretation and
the main inequality open.

The local dependency check for this second module reaches 126 declarations
from `Projection.joint`, including `New.Data.totalRemainder_eq` and
`Transported.principal`. The latter has no axioms. The application uses
only `propext`, `Classical.choice` and `Quot.sound`. Negative controls swap the
ideal factors, change the place count, reverse the remainder and substitute
an unrelated predicate.

## Integration

With the [system prerequisites](../../criterion/#reproduce), run

```sh
python -B landmarks/riemann/construction/check_projection.py --systems
```

[Endpoints.lean](Endpoints.lean) connects to the [systems reduction](../../criterion/Systems.lean).
Both routes retain the field inputs. `Criterion.fromRecord` takes the main
inequality on complete records. `Criterion.fromRealizedSystems` instead
requires the bounds on [systems of forms](../../inequality/) for each
complete record with $\log b≥45$. The bounds refer to $m$ times the sum
of the individual differences over the actual set of $a$-places.
The bridge constructs the record for each supported scale, then rewrites
by the proved population and remainder identities. Both conclusions remain
conditional on their stated inputs.

The compiled dependency audit from `Criterion.fromRealizedSystems` reached
791 local declarations across the five modules, following types, bodies
and structure metadata. It separately found all 33 Omega translations by
following proof bodies alone. The audit checks both endpoint signatures,
including their open premises, and excludes imported Mathlib declarations
from these counts.

## Recheck the original number fields

[The upstream replay](supply/) uses the actual class group and finite
places in the readable edition. It replaces the principality argument,
checks the three affected callers and recovers the original eventual
existence theorem. Its statement has no additional field assumptions.
The upstream main inequality is a separate obligation.
[Direct splitting](splitting/) reaches the same conclusion by working
with ideals throughout the prime-pair argument.

### Use both arguments

[The sphere proof](sphere/) rules out a nontrivial weighted mean
among three points on the same integer sphere. The upstream proof
uses that fact to produce a large set with no forbidden three-term
relation, then a sparse set of places.

[Combined.lean](Combined.lean) rechecks the callers along this chain.
It substitutes the new sparse-set proof into the admissibility theorem
that already uses direct splitting. Both arguments must occur in the
proof body. The result has the original type of
`New.eventually_exists_data`.

Run the [direct replay](splitting/#replay) followed by the first Bash
block in the [sphere replay](sphere/#replay) in the same work directory.
Then run

```bash
cp landmarks/riemann/construction/record/Combined.lean "$work/"
compile_record Combined
```

### Compare just the record construction

The roots below have the same type in the original Lean 4.35 project.
The [local count](local.json) includes the upstream existence module,
the rebuilt callers, the restored definitions and the Lean proofs
applying them. It stops at every reference outside these five files.

| Route | Declarations | Type nodes | Body nodes | Total | Saved Omega definitions reached |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original | 112 | 15,558 | 154,640 | 170,198 | 0 |
| [Class group](supply/) | 111 | 15,332 | 154,858 | 170,190 | 1 |
| [Direct splitting](splitting/) | 126 | 17,162 | 167,078 | 184,240 | 6 |
| [Also replace the sphere argument](sphere/) | 132 | 17,573 | 164,757 | 182,330 | 8 |

The sphere proof saves 1,910 nodes inside the direct construction.
Direct splitting adds local work because the finite-place argument
imports much of its number theory. Use [the full graph](../../../../tools/dependencies/)
to study the effect of imported proofs. The last column follows values
alone, so an occurrence confined to a theorem statement does not count.

After checking `Combined`, run from the Proofs root

```bash
cp "$ref/.lake/build/lib/lean/New/Reduction/Data/Existence.olean" "$work/"
lean -j1 -DwarningAsError=true --run tools/dependencies/Closure.lean "$work" Existence \
  --within Transported Supply Direct Sphere Combined -- \
  New.eventually_exists_data Supply.records Direct.records Combined.records > "$work/local.json"
cmp landmarks/riemann/construction/record/local.json "$work/local.json"
```

[Continue to the critical line](../../conditional/) using the combined
proof and the original analytic criterion. This route takes the main
inequality as a hypothesis.

## Native adapter

The generator also emits the same [projection](Projection.lean) against
the original Lean 4.35 modules, using their actual `New.Data`,
`New.eventually_exists_data` and `New.star_inequality`. This path requires
the native grh-lean build. The final joint theorem has not yet been
checked against those compiled modules.
After building the upstream modules with their own toolchain, run

```sh
python -B landmarks/riemann/construction/check_projection.py --native > .out/NativeProjection.lean
(cd .out/upstream/grh-lean/grh && lake env lean -j1 ../../../NativeProjection.lean)
```

The upstream Lean sources are from the [readable edition][grh],
copyright 2026 Anthropic, PBC, under [Apache 2.0][license].
See its [notice][notice] for attribution and provenance.

[record]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/AdmissibleData.lean#L77-L165
[sums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L28-L182
[main]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L88
[license]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/LICENSE
[notice]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE

[grh]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
