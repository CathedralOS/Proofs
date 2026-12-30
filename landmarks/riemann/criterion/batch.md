# Sharing a Psi carrier across Omega modules

## The moment argument with 15 modules

The [moment argument](Averaging.lean) uses 34 Omega declarations. Saving all
of them in one Psi file plus a module index takes **31,884 bytes**, down
from 57,578 bytes. That saves **44.62%** without changing any proof term.
[Inlining three helpers](README.md#how-much-does-inlining-save) then saves
a further 1,625 bytes, for a total reduction of **47.45%**.

| Same 15 modules | Declarations | Psi bytes | Index bytes | Total bytes |
| --- | ---: | ---: | ---: | ---: |
| Separate files | 34 | 57,578 | 0 | 57,578 |
| Separate files with inlining | 31 | 55,345 | 0 | 55,345 |
| One batch | 34 | 30,672 | 1,212 | 31,884 |
| One batch with inlining | 31 | 29,079 | 1,180 | 30,259 |

Most savings come from shared storage. Each separate file carries its own
[publication envelope](../../../receiver/definitions.py). A batch pays for one
envelope plus a UTF-8 JSON index of **all** original file paths and ordered
declaration names. The table charges the entire Psi and index. Separate files
get no charge for filenames or a catalog. No external compression is applied.

These sizes measure the saved Omega portion of a **conditional** proof.
[The full replay](README.md#from-moments-to-all-five-statements) still
requires `Construction.Fields` and `Projection.Moments`. The table excludes
the remaining Lean mathematics, libraries, tools, source files and generated
test evidence. It gives no size estimate for a complete proof of RH.

## The quadratic field argument with 17 modules

[The field construction](../construction/quadratic/) and
[local stabilizer estimates](Stabilizers.lean) add four Omega definitions.
[Criterion.fromQuadratic](../construction/quadratic/Realize.lean) has one
remaining premise. There must be a cutoff for which the local estimates
hold on every admissible record in the theorem. The
[compiled argument](reports/quadratic.json)
reaches all 38 Omega declarations among 1,047 local declarations.

[Batching](reports/quadratic-batch.json) saves **46.32%** with all 38
proof bodies unchanged. Expanding four private helpers brings the total
saving to **49.21%**. Both percentages use the same 63,093-byte baseline.

| Same 17 modules | Declarations | Psi bytes | Index bytes | Total bytes |
| --- | ---: | ---: | ---: | ---: |
| Separate files | 38 | 63,093 | 0 | 63,093 |
| Separate files with four helpers inlined | 34 | 60,643 | 0 | 60,643 |
| One batch | 38 | 32,484 | 1,386 | 33,870 |
| One batch with three helpers inlined | 35 | 30,900 | 1,354 | 32,254 |
| One batch with four helpers inlined | 34 | 30,710 | 1,338 | 32,048 |

The splitting proof uses
[`subtract_pair`](../construction/quadratic/conjugate.omg) to show that a
prime dividing an element and its conjugate also divides their difference.
Expanding it repeats one use of the prime divisor argument. The standalone
Psi still shrinks from 2,562 to 2,345 bytes.
The last two rows isolate its effect in the batch, a further **206 bytes**
including the index. The identity helper `keep` stays because the proof
passes it to `prime` as a function.

## The projector argument with 18 modules

[The projector proof](Projectors.lean) reaches two independent operator
laws in [one more module](../inequality/isometry/product.omg). In total
it reaches 40 saved Omega declarations among 1,159 local Lean declarations.
The arithmetic realization of the group action, local estimates and bounds
on forms remain open.

| Same 18 modules | Declarations | Psi bytes | Index bytes | Total bytes |
| --- | ---: | ---: | ---: | ---: |
| Separate files | 40 | 67,015 | 0 | 67,015 |
| Separate files with four helpers inlined | 36 | 64,565 | 0 | 64,565 |
| One batch | 40 | 34,294 | 1,483 | 35,777 |
| One batch with three helpers inlined | 37 | 32,746 | 1,451 | 34,197 |
| One batch with four helpers inlined | 36 | 32,556 | 1,435 | 33,991 |

[Sharing the carrier](reports/projectors-batch.json) saves **46.61%**.
Inlining four private helpers increases the saving to **49.28%**.
These totals include the index. Storing the four separately extracted
certificates as well would bring the compact batch to 54,022 bytes.

The certificate for symmetry retains the earlier idempotence declaration
in its signature. Its proof only uses the adjoint reversal, congruence,
transitivity, commutation and fixed-point hypotheses. The checker follows
references in both the saved types and bodies to distinguish a theorem
that happened to come earlier from one used in the argument.

## The determinant argument with 20 modules

[The local matrices](../inequality/divisibility/) add two declarations and
[height recovery](../inequality/covolume/) adds one. The
[compiled proof](reports/covolume.json) reaches all 43 across 1,346 local
declarations. It still assumes the arithmetic estimates.

| Same 20 modules | Declarations | Psi bytes | Index bytes | Total bytes |
| --- | ---: | ---: | ---: | ---: |
| Separate files | 43 | 73,947 | 0 | 73,947 |
| Separate files with four helpers inlined | 39 | 71,497 | 0 | 71,497 |
| One batch | 43 | 37,225 | 1,646 | 38,871 |
| One batch with three helpers inlined | 40 | 35,686 | 1,614 | 37,300 |
| One batch with four helpers inlined | 39 | 35,496 | 1,598 | 37,094 |

The [measurement](reports/covolume-batch.json) shows **47.43%** saved by
sharing storage and **49.84%** after inlining. Keeping all four extracted
certificates would add 20,031 bytes to the compact batch, bringing it to
57,125 bytes. The changed coefficient in the determinant inequality
is a separate mathematical improvement.

## Reproduce

Use Python 3.10 or newer and the
[pinned tools](../../../mathematics/README.md#run-the-checks) from the
Proofs root. A focused run of `python -B verify.py --port Function.cantor_surjective`
prepares the Omega checkout and compiler if needed.

```sh
python -B landmarks/riemann/criterion/batch.py --check
python -B landmarks/riemann/criterion/batch.py --quadratic --check
python -B landmarks/riemann/criterion/batch.py --projectors --check
python -B landmarks/riemann/criterion/batch.py --covolume --check
```

[The checker](batch.py) reproduces the [moment](reports/batch.json),
[quadratic](reports/quadratic-batch.json), [projector](reports/projectors-batch.json)
and [determinant](reports/covolume-batch.json) measurements.
In the printed directory, `original/` and `compact/` each contain the two
files to retain, `proof.psi` and `index.json`. The three larger runs
also save the intermediate batch in `three/`.

1. **Same inputs.** The checker follows the [systems](reports/systems-saved.json),
   [projection](reports/places.json) and [moment](reports/moments.json) reports
   and requires the exact set reached through the proof bodies of
   `Criterion.fromMoments`. It rebuilds the 15 standalone Psi files plus the
   [three shortened versions](reports/compact.json) and compares hashes of
   source text, Psi and the Lean rendering of the saved terms. The quadratic
   run also links the [stabilizer](reports/stabilizers.json) and
   [quadratic](reports/quadratic.json) reports by the hashes of their compiled
   input sources. It repeats the checks for the two additional modules and
   records the shortened conjugation proof separately. The projector run
   also checks each hash of the generated field modules against the
   [projector report](reports/projectors.json). The determinant run checks
   those hashes again and requires the exact projector and divisibility
   modules named by the height proof.
2. **Recover every module.** The [receiver](../../../receiver/) checks each
   complete signature and refuses assumptions. After splitting the batch by
   the index, the checker renumbers local declarations and references, then
   compares every exported type, body and universe parameter to the
   corresponding standalone record. References outside a slice fail. Controls
   reject a reordered index, a missing proof and an extra proof.
3. **Keep the statements.** Lean [compares](../../../tools/correspondence/Compare.lean)
   the saved terms directly with the original source translations. For the
   shorter batches it unfolds just the deleted helpers on the original
   side. It requires identical compiled types, matching bodies and empty
   axiom sets. Controls require failure with an extra `id` on the original
   batch and with unfolding disabled on the three-helper batch. The final
   batch for either field argument must fail at `conjugate_difference` when only
   `subtract_pair` is left unexpanded.
4. **Keep each independent challenge.** The receiver extracts and checks
   `reflect_zero` and `impossible` against [separately written targets](../../../receiver/examples/support/targets.rs).
   The largest run adds two [product judgments](../../../receiver/examples/support/projectors.rs).
   The receiver refuses changed premises, an invalid body and used or unused axioms.
   These certificates retain earlier declarations, so their modules come
   first. They can be regenerated from Psi. Keeping the first two copies
   adds 5,098 bytes to the original batch or 4,057 to the smaller one,
   bringing the compact moment batch to 34,316 bytes and the compact
   quadratic batch to 36,105 bytes.

All three commands check the saved Omega proofs and their Lean translations.
They use the recorded caller dependencies. To recompile the full conditional
caller with the original standalone definitions,
[prepare its dependencies](README.md#replay-every-translated-definition) and
run the corresponding command.

```sh
python -B landmarks/riemann/criterion/saved.py --moments --check
python -B landmarks/riemann/criterion/saved.py --quadratic --check
python -B landmarks/riemann/criterion/saved.py --projectors --check
python -B landmarks/riemann/criterion/saved.py --covolume --check
```
