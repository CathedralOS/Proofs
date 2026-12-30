# Exponent pooling in both directions

For $1\le x,y$, $xy\le z$ and $i,j\le n$, padding the two exponents
gives $x^i y^j\le(xy)^n\le z^n$. In the [frame calculation](../../../../landmarks/riemann/inequality/ramification/prices/)
the factors account for residue differences and the size of a twisted
generator. The proof only needs the stated order and multiplication laws.

## Check the proofs

With the pinned compiler, receiver and Mathlib imports prepared as in
[the main guide](../../#compare-saved-bodies-with-source), run

```sh
lean -j1 --run tools/correspondence/Roundtrip.lean --prices --check
```

[The exporter](ExportCharge.lean) gets the [Omega interface](../../interfaces/)
and the [handwritten Lean proof](../../../../landmarks/riemann/inequality/ramification/prices/ReceiveCharge.lean).
The runner splits the proof from the receiver invocation before compiling
the challenge. Three changes must fail in Omega. They swap the count
witness, the lower bound witness or the factors in the distribution step.
Lean compares the restored type and proof body and checks the application
to nonnegative reals from [CostPooling](../../../../landmarks/riemann/inequality/ramification/prices/CostPooling.lean).

## What changed

| Bytes | Native Omega | Lean to Omega |
| --- | ---: | ---: |
| Source before adding the carrier | 1,412 | 1,286 |
| Complete compiler input | 1,591 | 1,465 |
| Saved Psi module | 3,237 | 3,237 |
| Exported terms | 5,997 | 5,997 |

The [digests](report.json) distinguish the sources and the saved modules.
The receiver produces byte-identical terms. The source comparison includes
comments and formatting. This experiment found no reduction in proof size.

## Receiver timing

[Ten paired samples](samples.tsv) include process startup, checking the
saved module and writing the exported terms. They exclude elaboration,
compilation and the subsequent Lean check. Each process reads a single
module. Both inputs have one warmup and alternate first position.

| Median per process | Native Omega | Lean to Omega |
| --- | ---: | ---: |
| Wall time | 79.5 ms | 70.5 ms |
| User plus system CPU time | 59 ms | 51.5 ms |

Wall times range from 31 to 155 ms across these runs. Background builds
shared the machine. The measurements do not establish a speed difference.
These observations cover one lemma and do not measure the complete
Riemann argument.

The run used the debug receiver on Linux x86-64, AMD EPYC 9V74, with
a quota of four CPUs. To repeat it, set `proof` to the evidence directory
printed above. Run the following in Bash from the repository root.
Timing varies. Every export must match the native reference.

```bash
set -euo pipefail
receiver=$PWD/receiver/target/debug/examples/definitions
cmp "$proof/native/terms.json" "$proof/from_lean/terms.json"
for version in native from_lean; do
  "$receiver" module "$proof/$version/proof.psi" | cmp - "$proof/native/terms.json"
done
raw=$(mktemp -d)
export LC_ALL=C
TIMEFORMAT=$'%3R\t%3U\t%3S'
printf 'pair\tversion\twall_s\tuser_s\tsystem_s\n'
for pair in {1..10}; do
  order=(native from_lean)
  if (( pair % 2 == 0 )); then order=(from_lean native); fi
  for version in "${order[@]}"; do
    { time "$receiver" module "$proof/$version/proof.psi" > "$raw/result"; } 2> "$raw/time"
    cmp "$proof/native/terms.json" "$raw/result"
    printf '%s\t%s\t' "$pair" "$version"
    cat "$raw/time"
  done
done
rm "$raw/time" "$raw/result"
rmdir "$raw"
```
