# Recap after deleting a leaf

[`Recap.reduce`](Step.lean) takes a source component with trivial π₁
and a choice of side of one tube. It finds a terminal end on that side
and constructs a **compact Hausdorff simply connected space with one
fewer tube**. Cutting the surviving tubes and reinstating their original
caps gives exactly the old capped output on that component minus the
leaf, before discarding any components.

## Construction

1. Remove the punctured leaf and its cylinder. Keep the far boundary
   sphere. [Reduced.lean](Reduced.lean) glues a closed unit ball there
   using the original far-end parametrization and the
   [pinned adjunction space](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Attachment/Defs.lean#L40).
2. The [remainder proof](../remainder/) supplies simple connectivity
   of the base. [Radial.lean](Radial.lean) and [Fill.lean](Fill.lean)
   prove that filling preserves it. The exterior of the closed half-ball
   retracts by radial expansion to the base. The open ball overlaps
   this exterior in a simply connected annulus. Van Kampen finishes.
3. [Tubes.lean](Tubes.lean) keeps every other tube on this component
   over the full interval [−2, 2]. Their embeddings remain disjoint
   from each other and from the new ball. [Core.lean](Core.lean)
   cuts out the open bands (−1, 1) and identifies exactly what remains.
4. [Identify.lean](Identify.lean) embeds that new cut core as a closed
   subspace of the original capped space. The new ball maps to the
   original far cap. [Output.lean](Output.lean) and [Step.lean](Step.lean)
   verify exhaustion, the attaching maps and the exact boundary
   intersections for all surviving caps.

This is one topological reduction. The proof still needs compatible
smooth charts and orientation, a smaller smooth surgery system to
which the reduction can be applied again, and the diffeomorphism to
the canonical oriented connected sum.

## Replay

From the repository root after the [remainder check](../remainder/),
keep the relative `out` and `result` directories in the same Bash
session. The combined Lean check also replays the saved Omega descent
proof. The seven dependencies come from leaf selection and bridge
separation. All new geometry here is Lean. Axiom guards on the filling
lemma and both reduction theorems require exactly `propext`,
`Classical.choice` and `Quot.sound`.

```bash
set -eu
src=landmarks/poincare/recap
sep=${out:?Keep the relative separation output directory}
base=${result:?Keep the relative remainder output directory}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$base/dependencies.txt"
recap=$(mktemp -d .out/poincare/recap.XXXXXXXX)
echo "$recap"
cp "$base/descent.json" "$recap/"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$recap:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation'
  cat "$base/Remainder.lean"
  for file in Radial Fill Reduced Tubes Core Identify Output Step; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$recap/Recap.lean"
nice -n 10 lean -j1 -DwarningAsError=true -R "$recap" -o "$recap/Recap.olean" \
    "$recap/Recap.lean" > "$recap/proof.log"
awk '/^Omega path Poincare.Recap.reduce / {print $NF}' "$recap/proof.log" |
  LC_ALL=C sort > "$recap/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$recap/dependencies.txt"
cat "$recap/dependencies.txt"
```

Recheck the final statements with the new ball identified to the
discarded end and the count decreased by two. Both changes must fail.

```bash
{
  echo 'import Recap'
  sed -e '/^import /d' -e '/^\/-- info:/,$d' \
      -e 's/^namespace Poincare.Recap$/namespace Poincare.Recap.Control/' \
      -e 's/E.capping.cap (a, !s) z/E.capping.cap (a, s) z/' \
      -e 's/(remaining E b).ncard + 1/(remaining E b).ncard + 2/' "$src/Step.lean"
  echo 'end Poincare.Recap.Control'
} > "$recap/Wrong.lean"
if nice -n 10 lean -j1 -DwarningAsError=true "$recap/Wrong.lean" > "$recap/wrong.log" 2>&1; then exit 1; fi
grep -F 'f ((plug E a s term) z) = (E.capping.cap (a, s)) z' "$recap/wrong.log"
grep -F '(remaining E b).ncard + 2 = (localTubes E a).ncard' "$recap/wrong.log"
```
