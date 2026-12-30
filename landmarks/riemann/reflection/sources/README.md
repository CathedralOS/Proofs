# Assemble the reflection benchmarks

[main.omg](main.omg) selects the proofs and writes the Lean statements
for the [strip comparison](../comparison.md), all seven routes to the
[five conditional conclusions](../../#one-strip-hypothesis-five-endpoints)
and the [sharing comparison](../shared.md). The half-plane nonvanishing
assertion remains a hypothesis.

## Source boundaries

[The host](../comparison.py) reads three complete blobs at the pinned
GRH revision, translates the local Omega proof terms, and passes Omega
the following inputs in order. The [input digest](input.sha256) covers
all 25,244 bytes. The line numbers are one-based and inclusive.

| Input | Lines | Selection |
| --- | ---: | --- |
| `Statements` | 1–16 | Common definitions |
| `Lib/Analytic/ZeroSymmetry` | 17–98 | Upstream strip argument |
| `New/Main` | 99–163 | Common setup 100–122, strip proof 126–141, zeta proof 145–163 |
| Translated [reflection](../primitive.omg) | 164–187 | Imported before the definitions in the strip comparison |
| [Primitive](../Primitive.lean) | 188–253 | The direct proof stops before this adapter. Shared reflection uses only its factors lemma. |
| [Equivalence](../Equivalence.lean) | 254–275 | Only the two implication adapters, stopping before `equivalent` |
| Translated [strip specialization](../../from_strip.omg) | 276–355 | The shared strip proof stops before the specialization on line 312 |
| [Shared](../Shared.lean) | 356–450 | Common facts, the strip argument from 378 or the reflection argument from 402 |
| [Direct](../Direct.lean) | 451–523 | Complete direct adapter |

Omega checks the imports and declaration boundaries. It emits 33
NUL-separated sections in Lean source order. Each starts with one
line naming the routes that use it. The host verifies the entire
[30,844-byte output](output.sha256) before reading any labels. It joins
each required section once, appending the requested joint theorems in
order. A single formatter run supplies all the benchmarks in one
process. [Lean timings](../resources.py) exclude assembly.

## Replay

With the [pinned tools and GRH checkout](../../#reproduce), run from the
Proofs root. This checks all three combined source digests and all 20
recorded samples without building Lean.

```sh
python -B -m unittest discover -s landmarks/riemann -p test_reflection.py
```

For a separate check of the formatter and its controls, use Bash. The
sparse case preserves the boundary lines but empties every other line.
Its 7,011-byte output matches the same sections of the previous assembly.
This input deliberately fails the production digest.

```bash
set -euo pipefail
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
src=landmarks/riemann/reflection/sources
work=$(mktemp -d)
cases="$work/cases"
out="$work/results"
mkdir "$cases"
(cd "$src/.." && python -B -c 'import comparison,sys; sys.stdout.buffer.write(comparison.inputs())') > "$cases/exact.stdin"
echo "$(cat "$src/input.sha256")  $cases/exact.stdin" | sha256sum -c -
shape=$cases/shape.stdin
awk 'NR==1 || NR==17 || NR==99 || NR==123 || NR==126 || NR==142 ||
     NR==145 || NR==164 || NR==166 || NR==187 || NR==188 || NR==190 ||
     NR==205 || NR==253 || NR==255 || NR==264 || NR==275 || NR==276 ||
     NR==278 || NR==312 || NR==355 || NR==358 || NR==378 || NR==402 ||
     NR==450 || NR==453 || NR==523 {print;next} {print ""}' "$cases/exact.stdin" > "$shape"
for n in 1 17 99 123 126 142 145 164 188 190 205 264 276 312 378 402 453 523; do
  sed "${n}s/^/x/" "$shape" > "$cases/anchor$n.stdin"
done
{ head -n1 "$shape"; printf '\r\n'; tail -n+3 "$shape"; } > "$cases/cr.stdin"
{ head -n1 "$shape"; printf '\0\n'; tail -n+3 "$shape"; } > "$cases/nul.stdin"
{ head -n1 "$shape"; printf '%0192d\n' 0; tail -n+3 "$shape"; } > "$cases/long.stdin"
head -c -1 "$shape" > "$cases/partial.stdin"
{ cat "$shape"; echo; } > "$cases/tail.stdin"
(cd "$src" && nice -n 8 "$omega" run --inputs "$cases" --outputs "$out" build.omg)
{
  printf 'case\ttermination\tdetail\n'
  printf '%s\texit\t65\n' anchor1 anchor123 anchor126 anchor142 anchor145 anchor164 anchor17 \
    anchor188 anchor190 anchor205 anchor264 anchor276 anchor312 anchor378 anchor402 anchor453 anchor523 anchor99 cr
  printf 'exact\treturn\t\n'
  printf '%s\texit\t65\n' long nul partial
  printf 'shape\treturn\t\ntail\texit\t65\n'
} | cmp - "$out/results.tsv"
echo "$(cat "$src/output.sha256")  $out/exact.stdout" | sha256sum -c -
sparse=a15eada98625f73191f9b2161f3ba22c9bc3cd993d9ccce000e9c1f7522500df
echo "$sparse  $out/shape.stdout" | sha256sum -c -
```

[The shared line reader](../../../../tools/lines/lines.omg) requires complete LF-terminated lines of at most
192 bytes including LF. It rejects NUL and CR. Each altered import or
boundary, invalid byte, overlong or incomplete line and trailing byte must
exit with code 65. A read error exits with 74.
