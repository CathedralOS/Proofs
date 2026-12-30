# Extracting the zero criterion in Omega

[main.omg](main.omg) reads the eight [pinned sources](../#source-boundaries)
in table order. It emits the imports, analytic proofs, criterion proof and
proposition. The last three parts start with `-- proofs`, `-- criterion`
and `-- target` on separate lines. The [launcher](../../../inequality/check.py)
checks the exit status and [digest](output.sha256) before [replay.py](../replay.py)
splits and caches the parts. The caller inserts the translated residue proof
and [Orders.lean](../Orders.lean) before the criterion.

The extractor has access to stdin, stdout and process exit. It expects
2,657 LF-terminated lines of at most 128 bytes including LF. It retains
the six theorem header lines to reproduce the proposition. It checks the
six edited tokens, the header widths, theorem prefix, result separator and
proof marker. The digest checks the entire emitted text. Always discard
partial output on failure.

The pinned input uses 12,953,296 work units on schedule 1. This exceeds
the interpreter default of 10 million, so the caller requests 16 million
for this extractor.

## Reproduce the comparison and refusals

Run in Bash from the repository root after the [pinned setup](../../#reproduce).

```bash
set -eu
work=$(mktemp -d)
cases=$work/cases
results=$work/results
mkdir "$cases"
src=landmarks/riemann/criterion/zeros/sources
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
pin=72fead102f663d5c7a407964a13dc0cf9d977207:grh/src
a="$pin/Lib/Analytic"
z="$pin/New/Reduction/Zeros"
git -C .out/upstream/grh-lean show "$a"/{EntireLFunction,Landau}.lean \
  "$z/PrimeError.lean" "$a"/{ZeroSymmetry,PolyaVinogradov,DirichletTheta,QuadraticTwist}.lean \
  "$z/Criterion.lean" > "$cases/exact.stdin"

# Leave just the twelve checked lines in place for faster malformed cases.
LC_ALL=C awk 'NR==281 || NR==287 || NR==416 || NR==1138 || NR==1528 || NR==1685 ||
  (NR>=2603 && NR<=2608) {print; next} {print ""}' "$cases/exact.stdin" > "$cases/shape.stdin"
sed '2603s/^theorem /lemma   /' "$cases/shape.stdin" > "$cases/renamed.stdin"
sed '2607s/ :$/ ;/' "$cases/shape.stdin" > "$cases/colon.stdin"
sed '2608s/ := by$/ := yz/' "$cases/shape.stdin" > "$cases/marker.stdin"
sed '2604s/^ //' "$cases/shape.stdin" > "$cases/width.stdin"
sed '281s/enorm/eNorm/' "$cases/shape.stdin" > "$cases/token.stdin"
head -n 20 "$cases/shape.stdin" > "$cases/short.stdin"
printf '%0128d\n' 0 > "$cases/long.stdin"
{ cat "$cases/shape.stdin"; printf x; } > "$cases/partial.stdin"
{ cat "$cases/shape.stdin"; printf '\n'; } > "$cases/extra.stdin"

(cd "$src" && "$omega" run --psi-work-budget 16000000 --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\n'
  printf 'colon\texit\t65\nexact\treturn\t\n'
  printf '%s\texit\t65\n' extra long marker partial renamed
  printf 'shape\treturn\t\n'
  printf '%s\texit\t65\n' short token width
} | cmp - "$results/results.tsv"
digest=$(cat "$src/output.sha256")
echo "$digest  $results/exact.stdout" | sha256sum -c -
shape=80ebcefbe19b998b0c98c432cbcd762c4038c10b12791048b68a97d905c1e47f
echo "$shape  $results/shape.stdout" | sha256sum -c -
test "$digest" != "$shape"
```

The 131,592-byte reference joins the former Python outputs with the
three markers and a final LF. The 4,398-byte sparse control also matches
the former extractor but fails the pinned digest check. The other nine
cases must each exit with status 65. A successful batch command alone
does not establish those statuses.

The former header parser rejected the renamed theorem, missing colon,
altered proof marker and incomplete headers. Omega also rejects a
changed compatibility token, a resized header, an extra line and an
unterminated suffix.

The [Lean check](../#check) checks the assembled theorem and compiled
dependencies.
