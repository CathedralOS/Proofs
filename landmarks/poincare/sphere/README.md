# Specializing the sphere proof

[main.omg](main.omg) produces the loop contraction proof in two forms.
The standalone template includes the original geometric lemmas and
[Reductions.lean](../Reductions.lean). The second part, after
`-- compactness`, is the theorem `sphereViaOmega` for the
[homology reduction](../Compactness.lean). Both use the same proof body.

The first 369 lines come from the pinned
[SphereSimplyConnected.lean](https://github.com/liao9yuan/differential-geometry-mathdb/blob/9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568/DifferentialGeometry/Topology/Sphere/SphereSimplyConnected.lean)
under [Apache 2.0](https://github.com/liao9yuan/differential-geometry-mathdb/blob/9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568/LICENSE).
The reader updates `Submodule.closed_of_finiteDimensional` on line 298.
It preserves the hypothesis $2 \le k$ and the sphere in dimension $k+1$.
It replaces lines 360–362 with an application of [avoid.omg](../avoid.omg).
The final 53 lines of input are the local reductions. Their two imports
are already present in the original file, so the reader checks both
pairs and drops the repetitions.

[sphere.py](../sphere.py) checks the input and output digests. It inserts
the translated proof at `-- transported avoidance` and applies
[Goal.lean](Goal.lean) at $k=3$. [compactness.py](../compactness.py)
uses the inline theorem with the same translation. The Lean dependency
check requires an actual reference from that theorem to `Transported.avoid`.

## Byte comparison and refusals

Use Bash from the repository root with the [pinned tools](../#reproduce)
and the MathDB adapter checkout prepared by `inventory.py --fetch`.

```bash
set -eu
work=$(mktemp -d)
src=landmarks/poincare/sphere
cases=$work/cases
results=$work/results
mkdir "$cases"
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
pin=9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568
path=DifferentialGeometry/Topology/Sphere/SphereSimplyConnected.lean
git -C .out/upstream/differential-geometry-mathdb show "$pin:$path" > "$work/upstream"
cat "$work/upstream" "$src/../Reductions.lean" > "$cases/exact.stdin"
echo "$(cat "$src/input.sha256")  $cases/exact.stdin" | sha256sum -c -

# Keep the theorem and the checked lines in a smaller control.
LC_ALL=C awk 'NR==1 || NR==3 || NR==6 || NR==298 || (NR>=344 && NR<=365) ||
  (NR>=369 && NR<=371) {print; next} {print ""}' "$cases/exact.stdin" > "$cases/shape.stdin"
sed '6s/Topology/Topologx/' "$cases/shape.stdin" > "$cases/namespace.stdin"
sed '298s/closed_/closedX/' "$cases/shape.stdin" > "$cases/name.stdin"
sed '344s/two_le/two_lt/' "$cases/shape.stdin" > "$cases/header.stdin"
sed '345s/k + 1/k + 2/' "$cases/shape.stdin" > "$cases/target.stdin"
sed '360s/ at hs/ at hr/' "$cases/shape.stdin" > "$cases/membership.stdin"
sed '361s/\[hs\]/[hq]/' "$cases/shape.stdin" > "$cases/transport.stdin"
sed '362s/hmem/herr/' "$cases/shape.stdin" > "$cases/point.stdin"
sed '370s/Instances/InstanceX/' "$cases/shape.stdin" > "$cases/import.stdin"
head -n 369 "$cases/shape.stdin" > "$cases/short.stdin"
printf '%0128d\n' 0 > "$cases/long.stdin"
{ cat "$cases/shape.stdin"; printf x; } > "$cases/partial.stdin"
{ cat "$cases/shape.stdin"; printf 'namespace DifferentialGeometry.Topology\n'; } > "$cases/extra.stdin"

(cd "$src" && "$omega" run --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\nexact\treturn\t\n'
  printf '%s\texit\t65\n' extra header import long membership name namespace partial point
  printf 'shape\treturn\t\n'
  printf '%s\texit\t65\n' short target transport
} | cmp - "$results/results.tsv"
digest=$(cat "$src/output.sha256")
echo "$digest  $results/exact.stdout" | sha256sum -c -
shape=a8f66c0b8897141123f90a1abad4babc3401795257381c094da55da541af2904
echo "$shape  $results/shape.stdout" | sha256sum -c -
test "$digest" != "$shape"
```

The two reference outputs come from the former Python specialization,
with a slot for the translated term and a section separator. The pinned
output is 20,849 bytes. The sparse control is 3,358 bytes and fails the
pinned digest. Always check the digests as well as the process status.
The reader requires 422 complete lines up to 128 bytes each including
LF. Malformed cases must exit with status 65.

For the actual math checks run both commands from the repository root.

```sh
python -B landmarks/poincare/sphere.py
python -B landmarks/poincare/compactness.py
```
