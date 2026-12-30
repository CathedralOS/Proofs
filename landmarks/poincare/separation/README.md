# Each tube must be a bridge

A tube is an edge between the connected components containing its two
caps. Delete that **tube index** while keeping every other edge.
[Bridge.lean](Bridge.lean) proves that when the source component has
trivial fundamental group, the two endpoints are no longer connected
by any finite walk. A loop, two parallel edges or a longer cycle
therefore witness a nontrivial fundamental group.

## Geometry

1. [Winding.lean](Winding.lean) glues a circle map on the source using
   the [pinned tube and cap data](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean).
   On the selected tube its angle is `2π · max 0 (min 1 t)`. On the core
   and all other tubes the map is constant at 1. The values agree on
   overlaps. Compactness makes the continuous surjection from the pieces
   a quotient map.
2. Trivial π₁ lets the map lift through the real exponential covering
   on the selected component. The lift starts at zero, follows the
   displayed angle, and is constant on every other tube. Extend it by
   zero on the other source components.
3. [Height.lean](Height.lean) extends the lift from the core to each
   cap by the constant boundary value. Its exponential is identically
   1, so the height is constant on each capped component. The selected
   edge has heights 0 and 2π. Every other edge has equal endpoint heights.
4. [bridge.omg](bridge.omg) proves that a finite walk along such
   equal-height edges preserves its starting level. [Walk.lean](Walk.lean)
   kernel-checks both recovered Psi definitions and compares their
   types and proof bodies to independent Lean declarations. The geometric
   proof uses the recovered definitions.

[Forest.lean](Forest.lean) repeats the backwards induction from
[extinction](../extinction/) with a weaker decomposition requirement.
`ForestStep` asks for a split only when a component meets a band **and**
all tubes in it are bridges. Untouched components use the
[uncut diffeomorphism](../cuts/). In a cyclic component the premise of
the recognition implication is impossible. No decomposition on a cyclic
component is proved or needed.

`Poincare.from_forest` still requires a finite controlled extinct trace
starting at the smooth input, splits for the remaining cut components,
PL approximation and compact PL smoothing. The bridge theorem itself
uses none of these hypotheses.

## Reproduce

Start at the repository root after a successful [cuts replay](../cuts/).
Use the same pinned Lean, Omega and receiver. The commands reuse only
the hash-matched base script and compiled imports from the earlier run.

```sh
set -eu
src=landmarks/poincare/separation
out=$(mktemp -d .out/poincare/separation.XXXXXXXX)
cp "$src"/*.lean "$out/"
base=$(sha256sum .out/poincare/cuts/*/CutsTarget.lean |
  awk '$1 == "0e4780d05d6da1a8bae9a51c146b7df5dae6e66a277541650a0b3dd06b431461" {print $2; exit}')
cp "$base" "$out/CutsBase.lean"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
receiver=receiver/target/debug/examples/definitions
nice -n 10 "$omega" --emit-psi "$out/bridge.psi" "$src/bridge.omg"
"$receiver" module "$out/bridge.psi" > "$out/bridge.json"

deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$out:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
for file in Receive Compare; do
  nice -n 10 lean -j1 -R tools/correspondence -o "$out/$file.olean" "tools/correspondence/$file.lean"
done
nice -n 10 lean -j1 -DwarningAsError=true -R "$out" -o "$out/CutsBase.olean" "$out/CutsBase.lean" > "$out/base.log"
for file in Walk Winding Height Bridge Forest; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$out" -o "$out/$file.olean" "$out/$file.lean" > "$out/$file.log"
done
cat "$out/Walk.log"
awk '/^Omega path Poincare.from_forest / {print $NF}' "$out/Forest.log" | LC_ALL=C sort > "$out/dependencies.txt"
cmp "$src/dependencies.txt" "$out/dependencies.txt"
grep 'Transported.path_constant' "$out/Forest.log"
```

Two negative controls exercise different checks. Omega must reject
reversing an edge. A redundant transitivity step still proves the
statement, but the structural comparison must detect the change.

```sh
sed 's/keep(a, b, step)/keep(b, a, step)/' "$src/bridge.omg" > "$out/reversed.omg"
if "$omega" --check "$out/reversed.omg" > "$out/reversed.log" 2>&1; then exit 1; fi
grep ArgumentTypeMismatch "$out/reversed.log"

sed 's/walk(same(x), start,/walk(same(x), chain(x, x, x, start, start),/' "$src/bridge.omg" > "$out/detour.omg"
"$omega" --emit-psi "$out/detour.psi" "$out/detour.omg"
"$receiver" module "$out/detour.psi" > "$out/detour.json"
sed 's@bridge.json@detour.json@' "$src/Walk.lean" > "$out/Detour.lean"
if nice -n 10 lean -j1 "$out/Detour.lean" > "$out/reject.log" 2>&1; then exit 1; fi
grep 'different compiled proof body for Poincare.Separation.Reference.path_constant' "$out/reject.log"
```
