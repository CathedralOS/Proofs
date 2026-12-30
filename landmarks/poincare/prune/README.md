# Prune a whole component

[`Prune.decompose`](Trace.lean) starts at a tube in a source component
with trivial fundamental group. If that component contains **k tubes**,
there is a sequence of **exactly k topological surgeries** ending at one
original capped component. Every step removes one active tube and one
vertex. New leaves can appear as earlier cuts remove incident edges.

## Geometry

[Ambient.lean](Ambient.lean) identifies the source and the capped space
only along their common embedded core, using the release's
[adjunction space](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Attachment/Defs.lean#L40).
Both embed in the resulting Hausdorff space. For a set of active tubes
and a set of remaining capped components, [Space.lean](Space.lean)
keeps their core points, restores the inactive caps on those components,
and inserts the active cylinders. These are compact subspaces. The first
is homeomorphic to the original source component.

[Replace.lean](Replace.lean) and [Seams.lean](Seams.lean) prove that
each step uses the same closed remainder before and after surgery.
Before the cut, the punctured leaf and remainder are disjoint and
meet the cylinder precisely at its two boundary spheres. After the
cut, the remainder meets the original far cap exactly at the far
sphere. The attaching map is the one in the given cut system.

## Induction

[Tree.lean](Tree.lean) uses the [strict descent proof](../descent/)
to find a leaf among the active ends. It minimizes the number of
reachable vertices on its side among those candidates. The surviving
edges still have both endpoints present, every edge remains a bridge
in the original component, and the vertex count stays one larger than
the edge count. With no edges left, one label remains.

[prune.omg](prune.omg) performs induction on the active edge count.
It uses the same equation twice, first to justify the recursive call
on the smaller state and then to prove the exact length of the full
sequence. Lean supplies the well-founded induction rule, the geometric
step, leaf choice and the invariant proofs. [Induction.lean](Induction.lean)
checks all three recovered Psi bodies against independent axiom-free
Lean terms. The final proof uses the recovered definitions.

This iterates the topological operation studied in [recap](../recap/).
[Simple connectivity of every intermediate space](../stages/) follows
from the initial fundamental-group condition.
The smooth structures, orientations and canonical connected sum
diffeomorphisms are still open.

## Replay

From the repository root after [recap](../recap/), keep `recap` and
separation's `out` in the same Bash session. The check verifies ten
[reachable Omega definitions](dependencies.txt) and guards the main
Lean proofs against axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

```bash
set -eu
src=landmarks/poincare/prune
sep=${out:?Keep the separation output directory}
base=${recap:?Keep the recap output directory}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$base/dependencies.txt"
prune=$(mktemp -d .out/poincare/prune.XXXXXXXX)
echo "$prune"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
nice -n 10 "$omega" --emit-psi "$prune/prune.psi" "$src/prune.omg"
receiver/target/debug/examples/definitions module "$prune/prune.psi" > "$prune/prune.json"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$prune:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import Recap'
  cat "$src/Induction.lean"
  for file in Ambient Space Tree Replace Seams Trace; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$prune/Prune.lean"
nice -n 10 lean -j1 -DwarningAsError=true -R "$prune" -o "$prune/Prune.olean" \
    "$prune/Prune.lean" > "$prune/proof.log"
awk '/^Omega path Poincare.Prune.decompose / {print $NF}' "$prune/proof.log" |
  LC_ALL=C sort > "$prune/dependencies.txt"
cmp "$src/dependencies.txt" "$prune/dependencies.txt"
cat "$prune/proof.log"
```

The controls try a recursive call on the unchanged state, insert a
type-correct detour in the independent Lean proof, recap at the wrong
end and overstate the number of surgeries by one.

```bash
sed 's/ih(next(x, a),/ih(x,/' "$src/prune.omg" > "$prune/Stuck.omg"
if nice -n 10 "$omega" --check "$prune/Stuck.omg" > "$prune/stuck.log" 2>&1; then exit 1; fi
grep ArgumentTypeMismatch "$prune/stuck.log"

sed 's/^  induction trace/  id <| induction trace/' "$src/Induction.lean" > "$prune/Detour.lean"
if nice -n 10 lean -j1 "$prune/Detour.lean" > "$prune/detour.log" 2>&1; then exit 1; fi
grep 'different compiled proof body for Poincare.Prune.Reference.prune' "$prune/detour.log"

sed -e '/^  target :/s/(!e.2)/e.2/' \
    -e 's/Run E (start E a) (localTubes E a).ncard/Run E (start E a) ((localTubes E a).ncard + 1)/' \
    "$prune/Prune.lean" > "$prune/Wrong.lean"
if nice -n 10 lean -j1 -DwarningAsError=true "$prune/Wrong.lean" > "$prune/wrong.log" 2>&1; then exit 1; fi
grep -F 'stage E (drop E x e) = rest E x e ∪ range ⇑(ball E e.1 e.2)' "$prune/wrong.log"
grep -F 'Run E (start E a) ((localTubes E a).ncard + 1)' "$prune/wrong.log"
```
