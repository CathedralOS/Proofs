# Character and transform sources

[main.omg](main.omg) reads these pinned Git blobs once. It keeps the
prefix of each file needed for both proofs, using one-based line numbers.
[build.omg](build.omg) grants only stdin, stdout and process exit.

| Source under `grh/src` in input order | Character identity | Laplace transform | Reference proof |
| --- | --- | --- | --- |
| `Lib/General/NumberTheory/ImaginaryQuadraticField.lean` | 46–69 | | |
| `Lib/Analytic/EntireLFunction.lean` | 39–52, 123–138, 140–160 | 89–119 | |
| `New/Reduction/Zeros/PrimeError.lean` | 32–66, 170–174, 260–271, 276–289 | 34–35, 39, 68–93, 123–145, 194, 225–258, 291–328 | 34–35, 335–354 |

The program qualifies the two occurrences of `Λ n` in the L-series
proof as `vonMangoldt n` and inserts the application of
`weighted_average` in place of `PrimeError` lines 272–275. It emits
the extra Mathlib imports, the character proof template, the transform,
the reference proof and a copy of its statement at lines 335–336.

[check.py](../check.py) verifies the [digest](output.sha256) via the
[shared launcher](../../../inequality/check.py). It fills the three
slots with the checked translation of [twist.omg](../twist.omg),
[Twist.lean](../Twist.lean) and [Real.lean](../Real.lean). It requires
the exact two-line statement once in the latter file. The [comparison](../comparison.py)
also checks equality of the two elaborated theorem types.

## Reproduce the byte checks and refusals

Run from the repository root in Bash with the [pinned setup](../../#reproduce).

```bash
set -eu
work=$(mktemp -d)
cases=$work/cases
results=$work/results
mkdir "$cases"
src=landmarks/riemann/criterion/characters/sources
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
pin=72fead102f663d5c7a407964a13dc0cf9d977207:grh/src
git -C .out/upstream/grh-lean show "$pin/Lib/General/NumberTheory/ImaginaryQuadraticField.lean" \
  "$pin/Lib/Analytic/EntireLFunction.lean" "$pin/New/Reduction/Zeros/PrimeError.lean" > "$cases/exact.stdin"

# Keep only the four checked lines in the smaller control.
LC_ALL=C awk 'NR==732 || NR==738 || NR==1132 || NR==1133 {print; next} {print ""}' "$cases/exact.stdin" > "$cases/shape.stdin"
sed '732s/Λ n/Λ m/' "$cases/shape.stdin" > "$cases/token.stdin"
sed '738s/^ //' "$cases/shape.stdin" > "$cases/width.stdin"
sed '1132s/_one /_two /' "$cases/shape.stdin" > "$cases/renamed.stdin"
sed '1133s/ := by$/ := yz/' "$cases/shape.stdin" > "$cases/marker.stdin"
head -n 20 "$cases/shape.stdin" > "$cases/short.stdin"
printf '%0128d\n' 0 > "$cases/long.stdin"
{ cat "$cases/shape.stdin"; printf x; } > "$cases/partial.stdin"
{ cat "$cases/shape.stdin"; printf '\n'; } > "$cases/extra.stdin"

(cd "$src" && "$omega" run --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\nexact\treturn\t\n'
  printf '%s\texit\t65\n' extra long marker partial renamed
  printf 'shape\treturn\t\n'
  printf '%s\texit\t65\n' short token width
} | cmp - "$results/results.tsv"
digest=$(cat "$src/output.sha256")
echo "$digest  $results/exact.stdout" | sha256sum -c -
shape=36994d2890ec4a59ca0d7a22fae1b066e3a03d449f8e5a6271816cb1d4f2bc9d
echo "$shape  $results/shape.stdout" | sha256sum -c -
test "$digest" != "$shape"
```

The two byte references were assembled from the former Python outputs
with section markers and three insertion slots. The pinned output has
20,470 bytes. The 1,830-byte control passes the layout checks but fails
the pinned digest. Check both process status and digest before using any
output. A batch can finish successfully with a refused case.

Input must have 588, 209 and 445 complete LF-terminated lines in order,
each at most 128 bytes including LF. The two token edits, theorem prefix
and proof marker have fixed widths and positions. The eight negative
cases must all exit with code 65. A truncated source previously let the
empty header pass a substring check.

The [character checker](../#check) verifies the instantiated direct proof.
The [comparison](../#compare) checks the integral and reference in the same
Lean module. Compare its JSON with [comparison.json](../comparison.json)
to check the source hash and dependency counts.
