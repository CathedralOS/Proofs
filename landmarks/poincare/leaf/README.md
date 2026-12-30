# Leaf decomposition after multiple cuts

Take a component of the source of a
[spherical cut and cap](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean)
with trivial fundamental group. If it contains **k tubes**, exactly
**k + 1 capped components** meet its core, before discarding any components.
For k ≥ 1, either side of any chosen tube contains a leaf with exactly
one attached tube end. The source component is homeomorphic to the
adjunction of that punctured leaf and a connected remainder along S².

## How the proof works

* [Incidence.lean](Incidence.lean) proves connectedness of the graph with
  capped components as vertices and the original tube indices as edges.
  A Boolean test for reachability extends from the core over the bands,
  so it is constant on the source component. This works even with
  nontrivial fundamental group.
* [Terminal.lean](Terminal.lean) uses [separation](../separation/) to prove
  that every edge in this component is a bridge. Moving out along another
  incident edge strictly decreases the number of reachable vertices on
  that side. A minimum gives a leaf. [Removal.lean](Removal.lean) proves
  that removing it leaves exactly the opposite side, still connected.
* [Count.lean](Count.lean) orients the edges away from an arbitrary root
  and constructs a bijection from tube indices to all other vertices.
  `count_all` includes k = 0.
* [Split.lean](Split.lean) removes the open unit cap on the leaf. The
  remainder retains the full closed tube, including the common sphere.
  The only identifications pair that sphere with the cap boundary via the
  prescribed attaching map. [Decomposition.lean](Decomposition.lean)
  proves both pieces connected and combines the results in `decompose`.

This is one **topological** step toward [smooth reconstruction](../extinction/Trace.lean).
It leaves open the smooth recapping of the remainder, induction on a
reduced surgery system and identification with the oriented connected
sum. The [one-tube proof](../one-tube/) gives a more symmetric description
when k = 1.

[Replay with Omega](../descent/) to replace the descent argument in
`Terminal.lean` with five checked definitions from a Psi file.

## Replay

From the repository root after the [separation replay](../separation/),
keep its relative `out` variable in the same Bash session. Concatenating
the sources loads the geometry once. All new proofs here are in Lean.
The dependency check traces `decompose` back to two saved Omega terms
through separation. The axiom checks require exactly `propext`,
`Classical.choice` and `Quot.sound` for the main theorems.

```bash
set -eu
src=landmarks/poincare/leaf
sep=${out:?Use the relative output directory from the separation replay}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
leaf=$(mktemp -d .out/poincare/leaf.XXXXXXXX)
echo "$leaf"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import Bridge'
  for file in ../one-tube/{Ends,Puncture,Joint} Incidence Terminal Removal Count Split Decomposition; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$leaf/Leaf.lean"
nice -n 10 lean -j1 -DwarningAsError=true "$leaf/Leaf.lean" > "$leaf/proof.log"
grep -- '-> Transported\.path_constant$' "$leaf/proof.log"
grep -- '-> Transported\.advance$' "$leaf/proof.log"
```

Change the count to k + 2 and flip only the leaf's attaching side.
The same proofs must fail at both points. Lean cancels one successor
in the count diagnostic.

```bash
sed -e 's/(localTubes E a).ncard + 1/(localTubes E a).ncard + 2/' \
    -e 's/(inner E b t) (outer E b t)/(inner E b (!t)) (outer E b t)/' \
    "$leaf/Leaf.lean" > "$leaf/Wrong.lean"
if nice -n 10 lean -j1 -DwarningAsError=true "$leaf/Wrong.lean" > "$leaf/wrong.log" 2>&1; then exit 1; fi
grep -F '.ncard = (localTubes E a).ncard + 1' "$leaf/wrong.log"
grep -F 'AdjunctionSpace (inner E b !t) (outer E b t)' "$leaf/wrong.log"
```
