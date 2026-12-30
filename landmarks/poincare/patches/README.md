# Smooth charts on the intermediate spaces

[`Patches.prepared`](Run.lean) starts with one tube in a component with
trivial fundamental group. A run of one cut per local tube exists. After
**any legal prefix** the actual [pruning space](../prune/) is simply
connected and carries smooth three-manifold charts. For any next leaf,
the original far cap is smooth as a map into the next space, all the way
to the boundary. Its underlying map is a topological embedding.

## Why the charts agree

1. [Closed](Closed.lean) groups each embedded closed cylinder with its
   two closed balls in the common Hausdorff space. Groups for different
   tubes are disjoint. [Cover](Cover.lean) excludes discarded components
   on both sides. It removes inactive groups on the source side and
   active groups on the capped side. The resulting open pieces cover
   the stage, including each surviving seam.
2. [Patch](Patch.lean) identifies the pieces with open subsets of the
   two original manifolds. [Change](Change.lean) factors the transition
   map through the core. The smooth embeddings on both sides of the
   [pinned capping data](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean#L93)
   let us check smoothness after composing with an immersion. The same
   argument applies to the inverse.
3. [Transition](Transition.lean) checks the changes between patches.
   [Atlas](Atlas.lean) composes them with the original manifold charts
   and proves `IsManifold (𝓡 3) ∞`. The coordinate calculation adapts
   the [Apache-2.0 release](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/LICENSE)
   [quotient atlas argument](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Manifold/Involution/QuotientManifold.lean#L18).
4. [Cap](Cap.lean) puts the whole replacement ball inside the capped
   patch. In this patch the replacement is the original cap map.
   This supplies smoothness and pointwise agreement with that map.

[Transport of immersion charts](../embedding/) proves the recapped ball
is smoothly embedded. Orientation compatibility and the diffeomorphism
to the canonical connected sum remain open.
The new geometry is Lean. The exact run and connectivity results reuse
the ten [Omega definitions](../prune/dependencies.txt) through
[`Stages.all`](../stages/Trace.lean).

## Replay

From the repository root after [stages](../stages/), retain `out`,
`recap`, `prune` and `stages` in Bash. Lean guards the axiom reports for
`smooth`, `recap` and `prepared` against changes from `propext`,
`Classical.choice` and `Quot.sound`.

```bash
set -eu
src=landmarks/poincare/patches
sep=${out:?Keep the separation output directory}
base=${recap:?Keep the recap output directory}
tree=${prune:?Keep the prune output directory}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
cmp landmarks/poincare/descent/dependencies.txt "$base/dependencies.txt"
cmp landmarks/poincare/prune/dependencies.txt "$tree/dependencies.txt"
previous=${stages:?Keep the stages output directory}
cmp landmarks/poincare/prune/dependencies.txt "$previous/all.txt"
patches=$(mktemp -d .out/poincare/patches.XXXXXXXX)
echo "$patches"
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$patches:$PWD/$previous:$PWD/$tree:$PWD/$base:$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  echo 'import Stages'
  for file in Change Closed Cover Patch Transition Atlas Cap Run; do
    sed '/^import /d' "$src/$file.lean"
  done
} > "$patches/Patches.lean"
nice -n 10 lean -j1 -DwarningAsError=true -R "$patches" -o "$patches/Patches.olean" \
    "$patches/Patches.lean" > "$patches/proof.log"
awk '/^Omega path Poincare.Patches.prepared / {print $NF}' "$patches/proof.log" | LC_ALL=C sort > "$patches/dependencies.txt"
cmp landmarks/poincare/prune/dependencies.txt "$patches/dependencies.txt"
cat "$patches/proof.log"
```

Try using the near cap in the surviving stage and excluding active
blocks from both patches. Check both failures in one Lean run.

```bash
sed -e 's/∀ z, (g z).val = ball E e.1 (!e.2)/∀ z, (g z).val = ball E e.1 e.2/' \
    -e 's/stage E x ⊆ outside E x x.1ᶜ ∪ outside E x x.1/stage E x ⊆ outside E x x.1 ∪ outside E x x.1/' \
    "$patches/Patches.lean" > "$patches/Wrong.lean"
if nice -n 10 lean -j1 -DwarningAsError=true "$patches/Wrong.lean" > "$patches/wrong.log" 2>&1; then exit 1; fi
grep -F 'p ∈ blocks E x.1 → False' "$patches/wrong.log"
grep -F '= (ball E e.1 e.2)' "$patches/wrong.log"
```
