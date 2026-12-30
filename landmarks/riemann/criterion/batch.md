# Sharing one Psi carrier across 15 modules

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

## Reproduce

Use Python 3.10 or newer and the
[pinned tools](../../../mathematics/README.md#run-the-checks) from the
Proofs root. A focused run of `python -B verify.py --port Function.cantor_surjective`
prepares the Omega checkout and compiler if needed.

```sh
python -B landmarks/riemann/criterion/batch.py --check
```

[The checker](batch.py) reproduces [these measurements](reports/batch.json).
In the printed directory, `original/` and `compact/` each contain the two
files to retain, `proof.psi` and `index.json`. Check the following evidence
to distinguish storage changes from proof changes.

1. **Same inputs.** The checker follows the [systems](reports/systems-saved.json),
   [projection](reports/places.json) and [moment](reports/moments.json) reports
   and requires the exact set reached through the proof bodies of
   `Criterion.fromMoments`. It rebuilds the 15 standalone Psi files plus the
   [three shortened versions](reports/compact.json) and compares hashes of
   source text, Psi and the Lean rendering of the saved terms.
2. **Recover every module.** The [receiver](../../../receiver/) checks each
   complete signature and refuses assumptions. After splitting the batch by
   the index, the checker renumbers local declarations and references, then
   compares every exported type, body and universe parameter to the
   corresponding standalone record. References outside a slice fail. Controls
   reject a reordered index, a missing proof and an extra proof.
3. **Keep the statements.** Lean [compares](../../../tools/correspondence/Compare.lean)
   the saved terms directly with the original source translations. For the
   smaller batch only, it unfolds `cancel`, `order_zero` and `advance` on
   the original side. It requires identical compiled types, matching bodies
   and empty axiom sets. Controls require failure with an extra `id` on the
   original batch and with expansion disabled on the smaller batch.
4. **Keep both independent challenges.** The receiver extracts and checks
   `reflect_zero` and `impossible` against [separately written targets](../../../receiver/examples/support/targets.rs).
   It refuses changed premises, an invalid body and used or unused axioms.
   These certificates retain earlier declarations, so their modules come
   first. They can be regenerated from Psi. Keeping the two extra copies
   adds 5,098 bytes to the original batch or 4,057 to the smaller one,
   bringing the latter to 34,316 bytes.

This command checks the Omega proofs and their Lean translations. It uses
the recorded caller dependencies. To recompile the full conditional caller
with the 34 standalone definitions, run
`python -B landmarks/riemann/criterion/saved.py --moments --check` after
[preparing its dependencies](README.md#replay-every-translated-definition).
