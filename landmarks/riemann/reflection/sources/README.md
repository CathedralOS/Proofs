# Assemble the reflection benchmarks

[main.omg](main.omg) writes the Lean theorems for all seven routes to the
[five conditional conclusions](../../#one-strip-hypothesis-five-endpoints).
It also builds the three isolated [sharing experiments](../shared.md)
and a combined module with five independently stated implication checks.
The common half-plane nonvanishing assertion remains a hypothesis.

[The host](../joint.py) still loads the pinned upstream proofs, translates
the Omega proof terms and constructs the baseline preludes. It sends the
combined `primitive` and `both` prelude (249 lines), [Shared.lean](../Shared.lean)
(95 lines) and [Direct.lean](../Direct.lean) (73 lines), in that order.
The [input digest](input.sha256) covers all 18,633 bytes.

For isolated runs Omega omits lines 19–64 of the prelude, the upstream
zeta specialization. It then uses these one-based inclusive ranges.

| Route | Rest of prelude after line 18 | Adapter |
| --- | --- | --- |
| `sharedStrip` | 65–205 | Shared 1–46, close namespace |
| `sharedReflection` | 65–104, close namespace | Shared 1–22 and 47–95 |
| `direct` | 65–89 | Direct 1–73 |

The [output digest](output.sha256) covers 44,262 bytes in eight
NUL-separated parts. The first four are theorem fragments for
`upstream`, `sharedZeta`, `primitive` and `both`. The host appends the
requested fragments to their corresponding prelude in order. The next
three are complete modules in table order. The last combines both
baselines and all three candidates. Only the verified result is reused
within one process. [Lean timings](../resources.py) exclude assembly.

## Replay

With the [pinned tools and GRH checkout](../../#reproduce), run from
the Proofs root. This checks the combined and isolated source hashes
without building Lean.

```sh
python -B -m unittest discover -s landmarks/riemann -p test_reflection.py
```

For a fresh check of the formatter and its controls, use Bash. The sparse
case preserves the boundary lines but empties all other lines. Its
8,278-byte output was also assembled by the previous formatter. The
sparse input deliberately fails the production digest.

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
(cd "$src/.." && python -B -c 'import joint,sys; sys.stdout.buffer.write(joint.inputs())') > "$cases/exact.stdin"
echo "$(cat "$src/input.sha256")  $cases/exact.stdin" | sha256sum -c -
shape="$cases/shape.stdin"
awk 'NR==1 || NR==19 || NR==44 || NR==64 || NR==66 || NR==90 || NR==105 ||
     NR==206 || NR==249 || NR==252 || NR==272 || NR==296 || NR==344 ||
     NR==347 || NR==417 {print;next} {print ""}' "$cases/exact.stdin" > "$shape"
for n in 19 90 105 206 272 296 347 417; do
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
  printf '%s\texit\t65\n' anchor105 anchor19 anchor206 anchor272 anchor296 anchor347 anchor417 anchor90 cr
  printf 'exact\treturn\t\n'
  printf '%s\texit\t65\n' long nul partial
  printf 'shape\treturn\t\ntail\texit\t65\n'
} | cmp - "$out/results.tsv"
echo "$(cat "$src/output.sha256")  $out/exact.stdout" | sha256sum -c -
sparse=16b3a303d5f9d3a818f63265f5e9191a4fe7c3e7501dee9eb3f1c336f657846f
echo "$sparse  $out/shape.stdout" | sha256sum -c -
```

[lines.omg](lines.omg) requires complete LF-terminated lines of at most
192 bytes including LF. It rejects NUL and CR. Each altered prelude
or adapter boundary, invalid byte, overlong or incomplete line and
trailing byte must exit with code 65. An input error exits with 74.
