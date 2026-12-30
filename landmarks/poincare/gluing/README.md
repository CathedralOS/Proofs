# Glue a finite atlas

[Omega](main.omg) assembles the chart induction used by
[the smoothing reduction](../Smoothing.lean). It replaces two distance
calculations near the chart boundary with calls to the forward and
inverse estimates from [inverse_bound.omg](../inverse_bound.omg).
The resulting theorem still requires an approximation hypothesis.

[The host](../smoothing.py) reads six [one-based inclusive spans](ranges)
from the [pinned PL sources](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/PiecewiseLinear).
It verifies the [26,617-byte input](input.sha256) and the [26,737-byte output](output.sha256)
before inserting the result in the larger Lean proof. Omega checks 14
boundary lines before writing any text. The [line reader](../../../tools/lines/)
requires 607 complete lines and immediate EOF here.

## Replay

Use `python -B landmarks/poincare/smoothing.py` from the repository root
to run the full proof. With its pinned checkout and compiler prepared,
the following batch isolates the formatter. A sparse input keeps only
the anchors. The production host rejects this input by digest. The
remaining cases break each anchor, change the line count, or inject CR
or NUL inside a line.

```bash
set -euo pipefail
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
dir=landmarks/poincare/gluing
release=.out/upstream/differential-geometry-4.36
test "$(git -C "$release" rev-parse HEAD)" = 260d78bde1734eea2c25ed8b015c254d680f481f
work=$(mktemp -d)
PYTHONPATH=landmarks/poincare python -B - "$release" > "$work/input" <<'PY'
from pathlib import Path
import sys
from smoothing import chart_input
sys.stdout.buffer.write(chart_input(Path(sys.argv[1])))
PY
echo "$(cat "$dir/input.sha256")  $work/input" | sha256sum -c -
mkdir -p "$work/cases"
cp "$work/input" "$work/cases/exact.stdin"
awk 'NR==1||NR==6||NR==101||NR==103||NR==113||NR==321||NR==322||NR==422||NR==423||
  NR==447||NR==448||NR==572||NR==574||NR==582 {print;next} {print ""}' "$work/input" > "$work/cases/shape.stdin"
for n in 1 6 101 103 113 321 322 422 423 447 448 572 574 582; do
  sed "${n}s/$/x/" "$work/cases/shape.stdin" > "$work/cases/row$n.stdin"
done
head -n 606 "$work/cases/shape.stdin" > "$work/cases/short.stdin"
{ cat "$work/cases/shape.stdin"; echo; } > "$work/cases/extra.stdin"
sed '22s/$/\r/' "$work/cases/shape.stdin" > "$work/cases/cr.stdin"
sed '22s/$/\x00/' "$work/cases/shape.stdin" > "$work/cases/nul.stdin"
out="$work/results"
(cd "$dir" && "$omega" run --inputs "$work/cases" --outputs "$out" build.omg)
{
  printf 'case\ttermination\tdetail\ncr\texit\t65\nexact\treturn\t\n'
  printf '%s\texit\t65\n' extra nul row1 row101 row103 row113 row321 row322 \
    row422 row423 row447 row448 row572 row574 row582 row6
  printf 'shape\treturn\t\nshort\texit\t65\n'
} | cmp - "$out/results.tsv"
echo "$(cat "$dir/output.sha256")  $out/exact.stdout" | sha256sum -c -
sparse=72b85260eeead4079c1840f9db50339ac635bac1615614f1446ffd6af3092db6
echo "$sparse  $out/shape.stdout" | sha256sum -c -
```
