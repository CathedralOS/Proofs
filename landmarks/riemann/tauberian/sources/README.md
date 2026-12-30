# Extracting the weighted prime number theorem in Omega

[main.omg](main.omg) reads five Git blobs in one pass. It streams the
proofs and retains 25 lines for the theorem statements. Only stdin,
stdout and process exit are enabled. The [shared launcher](../../inequality/check.py)
checks the [digest](output.sha256) before [boundary.py](../boundary.py)
separates the three fragments and caches them for the current process.

| File in input order | Header lines | Proof lines |
| --- | --- | --- |
| PrimeNumberTheorem | 36, 116–117, 137–138, 178–181 | |
| PrimeError | 293–295, 335–336 | |
| Tauberian | 319–325 | 2–378 |
| LFunctionGrowth | | 2–388 |
| ZeroFreeRegion | 27, 196–198 | 2–205 |

The output starts with the three proofs in local sections. The extractor
drops their imports and opens `Classical` in the zero-free region section.
After `-- regularity` and `-- analytic` come the two local bounds and five
analytic targets. The extractor keeps the binder and conclusion bytes,
drops declaration names and proof markers, and qualifies both `rexp`
calls in the local goal. The Tauberian target explicitly binds `R`, `F`
and `L` from its surrounding section.

## Byte comparison and malformed input

From the repository root in Bash with the [pinned prerequisites](../../criterion/#reproduce)

```bash
set -e
work=$(mktemp -d)
src=landmarks/riemann/tauberian/sources
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
prefix=72fead102f663d5c7a407964a13dc0cf9d977207:grh/src
zeros="$prefix/New/Reduction/Zeros"
analytic="$prefix/Lib/Analytic/PrimeNumberTheorem"
git -C .out/upstream/grh-lean show "$zeros/PrimeNumberTheorem.lean" \
  "$zeros/PrimeError.lean" "$analytic/Tauberian.lean" \
  "$analytic/LFunctionGrowth.lean" "$analytic/ZeroFreeRegion.lean" > "$work/input"
(cd "$src" && "$omega" run build.omg < "$work/input" > "$work/output")
echo "$(cat "$src/output.sha256")  $work/output" | sha256sum -c -

head -n 32 "$work/input" > "$work/truncated"
sed '36s/variable/binder/' "$work/input" > "$work/resized"
for bad in truncated resized; do
  status=0
  (cd "$src" && "$omega" run build.omg < "$work/$bad" > "$work/$bad.out") || status=$?
  test "$status" -eq 65
done
```

The 61,898-byte reference was assembled from the former Python outputs
with the two section markers and one final LF. The proof bodies are
59,619 bytes, the regularity targets 514 and the analytic targets 1,736.
The scanner rejects a partial final line, a line longer than its 128-byte
buffer, a changed header width or a total other than 1,655 lines. It can
write partial output before failure. A same-width edit can survive the
shape checks. Use the pinned Git input and verify both exit status and
digest before using the result.

For a human-readable list of the seven targets, run
`python -B landmarks/riemann/tauberian/boundary.py`. The
[weighted PNT check](../PNT.md#reproduce) also compiles the proof bodies.
