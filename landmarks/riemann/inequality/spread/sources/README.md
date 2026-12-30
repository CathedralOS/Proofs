# Extracting the second moment in Omega

[main.omg](main.omg) reads the two pinned Git blobs in order. It writes
the imports and the four excerpts for the [finite group proof](../).
It preserves UTF-8 and chooses complete lines. The [build](build.omg)
grants only standard input, standard output and exit.

| Blob | Source lines included | Total lines expected |
| --- | --- | ---: |
| PositiveType.lean | 32–46 | 211 |
| FewTranslates.lean | 26–89, 98–152, 255–400 | 551 |

## Run

Prepare the [pinned tools](../../../../../mathematics/README.md#run-the-checks)
and the [reference repository](../../../README.md). From the Proofs root

```sh
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
source_dir=landmarks/riemann/inequality/spread/sources
revision=72fead102f663d5c7a407964a13dc0cf9d977207
prefix="$revision:grh/src/New/Spanning/SecondMoment"
work=$(mktemp -d)
git -C .out/upstream/grh-lean show "$prefix/PositiveType.lean" "$prefix/FewTranslates.lean" > "$work/input"
(cd "$source_dir" && "$omega" run build.omg < "$work/input" > "$work/SecondMoment.lean")
echo "$(cat "$source_dir/output.sha256")  $work/SecondMoment.lean" | sha256sum -c -
```

The [caller](../check.py) supplies the Git inputs, checks exit status
and verifies [the digest](output.sha256) of all 17,334 output bytes before
using either the imports or the proof. One extraction serves both uses.
The digest catches changes that preserve the line count.

## Refusal cases

An incomplete stream, extra data, a NUL or a carriage return must give
guest status 65. Partial output must be discarded. The following runs all
cases with one compilation. Require a normal return for `exact` alone and compare its
output with the file above.

```sh
mkdir "$work/cases"
cp "$work/input" "$work/cases/exact.stdin"
head -n -1 "$work/input" > "$work/cases/short.stdin"
{ cat "$work/input"; printf 'z'; } > "$work/cases/extra.stdin"
printf '\0' > "$work/cases/nul.stdin"
printf '\r' > "$work/cases/cr.stdin"
(cd "$source_dir" && "$omega" run --inputs "$work/cases" --outputs "$work/results" build.omg)
cat "$work/results/results.tsv"
cmp "$work/SecondMoment.lean" "$work/results/exact.stdout"
```
