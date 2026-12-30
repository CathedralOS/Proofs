# Simple connectivity throughout surgery

[`Stages.forward`](Events.lean) takes a
[`FiniteCutCapTrace`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean#L228)
and trivial fundamental groups on all initial components. Every component
at every stage, including every discarded component, is simply connected
and locally path connected. The proof needs neither extinction nor a
classification of the discarded components.

## Inside one transition

For a source component containing a tube, [`Stages.all`](Trace.lean)
uses [prune](../prune/) to give a run of exactly one surgery per tube in
that component. Both connectivity properties hold after **every legal
prefix**, regardless of leaf choices, and on every associated capped
component.

* [Overlap](Overlap.lean) identifies the intersection of the two open
  sides with the embedded open cylinder. [Step](Step.lean) applies
  [van Kampen](../remainder/Open.lean) to these sides. The
  [collar retractions](Collar.lean) recover the punctured pieces.
* [Filling the balls](../recap/Fill.lean) at the two specified ends
  restores the detached component and gives the actual next stage.
  The quotient map from each punctured piece and its ball preserves
  local path connectivity, so the argument applies again.
* [Trace](Trace.lean) uses the recovered Omega proof
  `Transported.path_constant` with implication between the two stages'
  connectivity properties as the relation. [Components](Components.lean)
  handles untouched components by identifying their images in the
  common ambient space. This gives `Stages.capped` before any discards.
* [Events](Events.lean) restricts the retractions onto the surviving
  and discarded summands to their components, then inducts over events.

This is a topological consequence of a given trace. Constructing the
trace and the smooth connected sum identifications remains open here.

## Replay

From the repository root after [prune](../prune/), keep `out`, `recap`
and `prune` in the same Bash session. The replay checks the ten prior
[Omega definitions](../prune/dependencies.txt) reachable from each of
`all`, `capped` and `forward`. Lean guards the axiom lists of those three
and `step` against changes from `propext`, `Classical.choice` and
`Quot.sound`.

```bash
set -eu
src=landmarks/poincare/stages
sep=${out:?Keep the separation output directory}
base=${recap:?Keep the recap output directory}
tree=${prune:?Keep the prune output directory}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$base/dependencies.txt"
cmp landmarks/poincare/prune/dependencies.txt "$tree/dependencies.txt"
stages=$(mktemp -d .out/poincare/stages.XXXXXXXX)
echo "$stages"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$stages:$PWD/$tree:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import Prune'
  for file in Retract Collar Overlap Step Trace Components Events; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$stages/Stages.lean"
nice -n 10 lean -j1 -DwarningAsError=true -R "$stages" -o "$stages/Stages.olean" \
    "$stages/Stages.lean" > "$stages/proof.log"
for theorem in all capped forward; do
  awk -v root="Poincare.Stages.$theorem" '/^Omega path / && $3 == root {print $NF}' \
    "$stages/proof.log" | LC_ALL=C sort > "$stages/$theorem.txt"
  cmp landmarks/poincare/prune/dependencies.txt "$stages/$theorem.txt"
done
grep -F 'Poincare.Stages.follow -> Transported.path_constant' "$stages/proof.log"
```

Change the successor to drop the opposite end and reverse the walk in
the prefix theorem. Check both failures in a single Lean run.

```bash
sed -e 's/Simple (stage E (drop E x e))/Simple (stage E (drop E x (e.1, !e.2)))/' \
    -e 's/ReflTransGen (Move E) (start E a) y/ReflTransGen (Move E) y (start E a)/' \
    "$stages/Stages.lean" > "$stages/Wrong.lean"
if nice -n 10 lean -j1 -DwarningAsError=true "$stages/Wrong.lean" > "$stages/wrong.log" 2>&1; then exit 1; fi
grep -F 'Simple ↑(stage E (drop E x (e.1, !e.2)))' "$stages/wrong.log"
grep -F 'ReflTransGen (Move E) x✝ (start E a)' "$stages/wrong.log"
```
