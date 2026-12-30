# Smooth embedding of the replacement ball

[`Embedding.along`](Run.lean) strengthens [the chart construction](../patches/)
for every legal pruning prefix in a component with trivial fundamental
group. For every next leaf, the original far ball is a smooth embedding
into the new stage. This includes the boundary sphere, with the exact
parametrization from the cut system.

## Local argument

[Local](Local.lean) and [Coordinates](Coordinates.lean) turn both patch
identifications into partial diffeomorphisms. Pulling back each preferred
chart gives a chart in the stage atlas. Composing with the inverse of
the preferred chart proves smoothness in both directions.

[Lift](Lift.lean) transfers an immersion through a locally defined
coordinate change. At each point, the composite with that change agrees
locally with the original immersion. Keep the domain chart, complement
and linear equivalence, and pull the target chart back through the
patch. This works at the boundary too. [Ball](Ball.lean) applies it to
every inactive ball on a retained component, using the pinned
[cap embedding](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean#L103).

[Compare](Compare.lean) also proves smoothness of the ambient identity
on open subspaces of any two stages wherever the patches match. Applying
it to the full open remainder still requires a proof that each point lies
in a matching pair of patches. The smooth identification across the
attaching sphere, orientation compatibility and the canonical connected
sum diffeomorphism remain open here.

## Replay

After [patches](../patches/) keep `out`, `recap`, `prune`, `stages` and
`patches` in Bash. Run from the repository root. Lean guards the axiom
reports for `replacement` and `along` against changes from `propext`,
`Classical.choice` and `Quot.sound`. The new geometry is in Lean. The
run and prefix results reuse the ten
[Omega definitions](../prune/dependencies.txt).

```bash
set -eu
src=landmarks/poincare/embedding
sep=${out:?Keep the separation output directory}
base=${recap:?Keep the recap output directory}
tree=${prune:?Keep the prune output directory}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$base/dependencies.txt"
cmp landmarks/poincare/prune/dependencies.txt "$tree/dependencies.txt"
previous=${stages:?Keep the stages output directory}
cmp landmarks/poincare/prune/dependencies.txt "$previous/all.txt"
prior=${patches:?Keep the patches output directory}
cmp landmarks/poincare/prune/dependencies.txt "$prior/dependencies.txt"
embedding=$(mktemp -d .out/poincare/embedding.XXXXXXXX)
echo "$embedding"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$embedding:$PWD/$prior:$PWD/$previous:$PWD/$tree:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import Patches'
  for file in Lift Local Coordinates Ball Compare Run; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$embedding/Embedding.lean"
nice -n 10 lean -j1 -DwarningAsError=true -R "$embedding" -o "$embedding/Embedding.olean" \
    "$embedding/Embedding.lean" > "$embedding/proof.log"
awk '/^Omega path Poincare.Embedding.along / {print $NF}' "$embedding/proof.log" | LC_ALL=C sort > "$embedding/dependencies.txt"
cmp landmarks/poincare/prune/dependencies.txt "$embedding/dependencies.txt"
cat "$embedding/proof.log"
```

Substitute the near cap and use the old immersion chart directly on the
new target. Check both failures in one Lean run.

```bash
sed -e 's/∀ z, (g z).val = ball E e.1 (!e.2)/∀ z, (g z).val = ball E e.1 e.2/' \
    -e 's/h.equiv h.domChart c.toOpenPartialHomeomorph/h.equiv h.domChart h.codChart/' \
    "$embedding/Embedding.lean" > "$embedding/Wrong.lean"
if nice -n 10 lean -j1 -DwarningAsError=true "$embedding/Wrong.lean" > "$embedding/wrong.log" 2>&1; then exit 1; fi
grep -F 'h.equiv h.domChart h.codChart' "$embedding/wrong.log"
grep -F 'vertex E e.1 e.2 ∈ (drop E x e).2' "$embedding/wrong.log"
```
