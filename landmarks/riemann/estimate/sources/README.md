# Extracting the numerical estimates

[Omega](main.omg) converts eight pinned theorem headers into Lean propositions.
It also projects the numerical part of `New.Data` to `Estimate.Scales`,
using the two place counts in the remainder formula. Both existence statements
and both bounds use the same predicate `A P D`. This step prepares the
[integer challenge](../), without proving any of its input estimates.

[The launcher](../premises.py) requests 19 ranges from the pinned Git blobs
in output order. This keeps 105 lines (5,063 bytes) from seven files.
It checks the Omega checkout, [input digest](input.sha256), exit status
and [output digest](output.sha256) before exposing either result. One
invocation supplies both fragments for the process. The 5,739 bytes match
the former Python fragments exactly, with a single NUL between the
1,131-byte premises and 4,607-byte numerical projection.

From the repository root with the [pinned prerequisites](../../criterion/#reproduce),
run the following to inspect both projections with their Lean prerequisites.
Omit `--scales` to stop after the integer and floor bounds.

```sh
python -B landmarks/riemann/estimate/premises.py --scales
```

## Direct replay and controls

In Bash, run one batch against the real ranges. The scanner accepts at most
128 bytes per line including LF. It checks the declaration and projection
markers, the two witnesses, framing and EOF. It can write partial output
on failure. It deliberately copies unchanged text such as numerical constants.
The `changed` case demonstrates why the launcher also checks both digests.

```bash
set -e
src=landmarks/riemann/estimate/sources
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
work=$(mktemp -d)
cases="$work/cases"
results="$work/results"
mkdir "$cases"
input="$cases/positive.stdin"
PYTHONPATH=landmarks/riemann python -B -c \
  'import sys; from estimate.premises import request; sys.stdout.buffer.write(request())' > "$input"
echo "$(cat "$src/input.sha256")  $input" | sha256sum -c -

sed '22s/64/65/' "$input" > "$cases/changed.stdin"
sed '19s/eventually_primeRemainder_natCast_le/different_name/' "$input" > "$cases/integer.stdin"
sed '22s/by$/sorry/' "$input" > "$cases/proof.stdin"
sed '24s/ : primeRemainder/ = primeRemainder/' "$input" > "$cases/floor.stdin"
sed '81s/#D.aPlaces/ #D.aPlaces/' "$input" > "$cases/sum.stdin"
sed '83s/∃ D/∃ E/' "$input" > "$cases/existence.stdin"
sed '83s/$/ ∃ D : Data P,/' "$input" > "$cases/duplicate.stdin"
sed '91s/star_inequality/other_star_inequality/' "$input" > "$cases/star.stdin"
sed '91s/(D : Data P)/(D : Data Q)/' "$input" > "$cases/witness.stdin"
sed '94s/eventually_abs_primeRemainder_le/other_pnt/' "$input" > "$cases/pnt.stdin"
sed '101s/∃ D/∃ E/' "$input" > "$cases/data.stdin"
sed '1s/$/\r/' "$input" > "$cases/cr.stdin"
{ printf '\0'; cat "$input"; } > "$cases/nul.stdin"
{ printf '%0128d' 0 | tr 0 a; cat "$input"; } > "$cases/wide.stdin"
head -c -1 "$input" > "$cases/short.stdin"
{ cat "$input"; printf '\n'; } > "$cases/trailing.stdin"

(cd "$src" && "$omega" run --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\nchanged\treturn\t\n'
  printf '%s\texit\t65\n' cr data duplicate existence floor integer nul pnt
  printf 'positive\treturn\t\n'
  printf '%s\texit\t65\n' proof short star sum trailing wide witness
} | cmp - "$results/results.tsv"
echo "$(cat "$src/output.sha256")  $results/positive.stdout" | sha256sum -c -
changed=c22908ec2122a059f04fd2a5cd96c47f7ee5f4881f83632e23e4008813bd9081
echo "$changed  $results/changed.stdout" | sha256sum -c -
test "$changed" != "$(cat "$src/output.sha256")"
```

The previous projection refused the eight theorem-name, proof-marker,
separator and witness-count controls. Omega additionally refuses the
changed place-count expression and the wrong parameter in the star binder.
The other five refusals exercise stream framing.
