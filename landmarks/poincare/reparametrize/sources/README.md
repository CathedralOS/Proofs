# Extracting the cap derivatives

[main.omg](main.omg) assembles `Derivatives.lean` from six Git blobs at
[`260d78bd`](../#replay). It streams one line at a time. [build.omg](build.omg)
requests standard input, standard output and process exit only.

| File under `DifferentialGeometry` | Lines in file | Lines included |
| --- | ---: | --- |
| `Topology/Embedding/Diffeomorph.lean` | 145 | 17–71, 79–83 |
| `Analysis/LinearAlgebra/HyperplaneInterpolation.lean` | 56 | 9–56 |
| `Analysis/InnerProductSpace/SphereDerivative.lean` | 69 | 11–69 |
| `Analysis/Calculus/Inverse/CoordinateDerivativeEquiv.lean` | 41 | 9–25 |
| `Analysis/Calculus/Derivative/Coordinates/JacobianSign.lean` | 335 | 44–95 |
| `Topology/Diffeomorph/SphereGerm.lean` | 254 | 11–47, 111–160 |

The program checks the first line of each included or skipped interval,
inserts the imports and scope delimiters, and copies the selected lines
unchanged. It requires exactly 900 LF-terminated lines of at most 128 bytes
each, including LF. NUL and CR are forbidden. Malformed inputs exit with
code 65 and read errors with 74. Discard any partial output on failure.

## Replay

Use Bash from the Proofs root with the [pinned compilers](../../germ/#replay)
and the DifferentialGeometry checkout. The [input digest](input.sha256)
covers the entire 42,830-byte stream. The [output digest](output.sha256)
covers the 15,866 bytes of the former `sed` assembly.

```bash
set -euo pipefail
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
src=landmarks/poincare/reparametrize/sources
checkout=.out/upstream/differential-geometry-4.36
pin=260d78bde1734eea2c25ed8b015c254d680f481f:DifferentialGeometry
W=$(mktemp -d)
git -C "$checkout" show "$pin/Topology/Embedding/Diffeomorph.lean" \
  "$pin/Analysis/LinearAlgebra/HyperplaneInterpolation.lean" \
  "$pin/Analysis/InnerProductSpace/SphereDerivative.lean" \
  "$pin/Analysis/Calculus/Inverse/CoordinateDerivativeEquiv.lean" \
  "$pin/Analysis/Calculus/Derivative/Coordinates/JacobianSign.lean" \
  "$pin/Topology/Diffeomorph/SphereGerm.lean" > "$W/sources"
echo "$(cat "$src/input.sha256")  $W/sources" | sha256sum -c -
(cd "$src" && nice -n 8 "$omega" run build.omg) < "$W/sources" > "$W/output"
echo "$(cat "$src/output.sha256")  $W/output" | sha256sum -c -
mv "$W/output" "$W/Derivatives.lean"
echo "$W"
```

The [full replay](../#replay) uses the same program and pins. It also
compares the independent isotopy signature, compiles the Lean modules
and checks the proof dependencies. The extractor checks source framing only.

## Controls

Continue in the same shell. The sparse case retains the anchors and
empties every other line. It passes the framing checks and produces
705 bytes, matching the same assembly on the sparse inputs. It fails the
pinned input and output digests. Change each of the eight fragment starts
separately, damage a file boundary, insert CR or NUL, exceed the line
bound, drop the final LF or append a byte. All fourteen must fail.

```bash
cases="$W/cases"
results="$W/results"
mkdir "$cases"
cp "$W/sources" "$cases/exact.stdin"
shape="$cases/shape.stdin"
LC_ALL=C awk 'NR==1 || NR==146 || NR==202 || NR==271 || NR==312 || NR==647 ||
  NR==17 || NR==79 || NR==154 || NR==212 || NR==279 || NR==355 || NR==657 ||
  NR==694 || NR==757 || NR==807 {print;next} {print ""}' "$W/sources" > "$shape"
for n in 17 79 154 212 279 355 657 757; do
  sed "${n}s/^/x/" "$shape" > "$cases/anchor$n.stdin"
done
sed '146s/module/Module/' "$shape" > "$cases/module.stdin"
{ printf 'module\n\r\n'; tail -n+3 "$shape"; } > "$cases/cr.stdin"
{ printf 'module\n\0\n'; tail -n+3 "$shape"; } > "$cases/nul.stdin"
{ printf 'module\n%0128d\n' 0; tail -n+3 "$shape"; } > "$cases/length.stdin"
head -c -1 "$shape" > "$cases/partial.stdin"
{ cat "$shape"; printf x; } > "$cases/tail.stdin"
(cd "$src" && nice -n 8 "$omega" run --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\n'
  printf '%s\texit\t65\n' anchor154 anchor17 anchor212 anchor279 anchor355 anchor657 anchor757 anchor79 cr
  printf 'exact\treturn\t\n'
  printf '%s\texit\t65\n' length module nul partial
  printf 'shape\treturn\t\ntail\texit\t65\n'
} | cmp - "$results/results.tsv"
cmp "$W/Derivatives.lean" "$results/exact.stdout"
expected=99e117ddab13cbc606ecdd6ec30d534fa55a2976a7bb0e7ed8c833c58154f20a
echo "$expected  $results/shape.stdout" | sha256sum -c -
```
