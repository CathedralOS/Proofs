# Simple connectivity after a leaf split

Take a component with trivial fundamental group in the
[pinned cut and cap system](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean).
For any terminal tube end, [`simple_pieces`](Pieces.lean) proves simple
connectivity of three actual spaces.

* The leaf after removing its open cap ball.
* The closed remainder, including the full terminal cylinder.
* The same remainder with that cylinder collapsed to its opposite sphere.

`simple_split` combines this with the [leaf decomposition](../leaf/).
Either side of any selected tube yields such a split. No simple
connectivity of a capped component is assumed.

## Proof

[Bases.lean](Bases.lean) separates the two closed bases. Removing each
base in turn gives two open sets covering the source component. Their
overlap is exactly the removed band S² × (−1, 1).
[Open.lean](Open.lean) uses the [van Kampen calculation](../sums/OpenCover.lean)
to exhibit each open set's fundamental group as a free factor of the
trivial group.

[Slide.lean](Slide.lean) pushes the band coordinate linearly toward its
far end. [Collar.lean](Collar.lean) glues this homotopy to the identity
on the adjoining base. It gives homotopy equivalences between the
closed half, the open set and the base. Applying this at both ends
and using the actual core embedding gives the three conclusions.

These are topological results. Smooth recapping of the remainder,
a smaller surgery system and the oriented connected sum identification
are still needed for induction.

## Replay

After the [descent replay](../descent/), retain its `work` and
separation's `out` in the same Bash session at the repository root.
This re-extracts the saved Psi module, checks the combined Lean source
and verifies that `simple_split` reaches all seven saved Omega definitions
through [descent](../descent/) and [separation](../separation/). The
new geometry here is Lean. The axiom guards require only `propext`,
`Classical.choice` and `Quot.sound`.

```bash
set -eu
src=landmarks/poincare/remainder
sep=${out:?Use the relative output directory from separation}
base=${work:?Use the relative output directory from descent}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$base/decompose.txt"
result=$(mktemp -d .out/poincare/remainder.XXXXXXXX)
echo "$result"
receiver/target/debug/examples/definitions module "$base/descent.psi" > "$result/descent.json"
cmp "$base/descent.json" "$result/descent.json"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  cat "$base/Projected.lean"
  for file in Open Bases Slide Collar Pieces; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$result/Remainder.lean"
nice -n 10 lean -j1 -DwarningAsError=true "$result/Remainder.lean" > "$result/proof.log"
awk '/^Omega path Poincare.Remainder.simple_split / {print $NF}' "$result/proof.log" |
  LC_ALL=C sort > "$result/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$result/dependencies.txt"
cat "$result/dependencies.txt"
```

The negative controls change the destination of the collar homotopy
and use the opposite end for the remainder in the conclusion.
Both changes must fail.

```bash
sed -e 's/slide s z 1 = rim (!s)/slide s z 1 = rim s/' \
    -e 's/SimplyConnectedSpace (rest E b t)/SimplyConnectedSpace (rest E b (!t))/' \
    "$result/Remainder.lean" > "$result/Wrong.lean"
if nice -n 10 lean -j1 -DwarningAsError=true "$result/Wrong.lean" > "$result/wrong.log" 2>&1; then exit 1; fi
grep -F '↑(SphericalTubeSystem.boundaryLevel !s) = ↑(SphericalTubeSystem.boundaryLevel s)' "$result/wrong.log"
grep -F 'SimplyConnectedSpace ↑(rest E b !t)' "$result/wrong.log"
```
