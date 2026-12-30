# Smooth coordinates over compact overlaps

`Poincare.Straighten.smoothing` obtains a smooth atlas on each compact
Hausdorff topological three-manifold from one local assumption.
`target` requires this assumption and the [family supply](../families/).
`target_of_extinction` uses controlled extinction in place of the supply.

## Remaining local problem

In [SmoothCharts](SmoothCharts.lean), `Local` concerns an open subset O of the Euclidean
unit ball. It has a finite atlas whose chart targets lie in that ball
and whose transitions are smooth diffeomorphisms. Given a nonempty compact
K inside O, find an open embedding q of O satisfying two conditions.

1. Every x in O moves by less than half its distance to the complement.
2. At each x in K, choose one chart a through x. The coordinate expression
   q ∘ a⁻¹ must be smooth with injective derivative at a(x).

The chart may depend on x. The image of q is unspecified. Regularity is
tested only in the given atlas over K. This is a separate sufficient
condition for smoothing. We have no proof of `Local` here and make no
equivalence claim with the [PL assumptions](../approximation/).

[One-ball approximation](../balls/) suffices for `Local`. The compact
set to protect at each step records the regularity gained in earlier balls.

## What the proofs supply

* [Differential](Differential.lean) uses the chain rule to transport the derivative
  test. Equal finite dimensions turn an injective derivative into a linear
  equivalence. The inverse function theorem then supplies smoothness
  of the inverse transition. The cubic homeomorphism of the real line
  shows why smoothness of a forward map alone is insufficient.
* [CompactCharts](CompactCharts.lean) gives the finite chart induction for any groupoid
  closed under restriction. Both chart domains shrink around compact sets
  before gluing. Their closed overlap lies in the original domains.
* [SmoothCharts](SmoothCharts.lean) transfers the test from the witness chart to every
  chart containing the point. It reuses `Approximation.extend` to extend
  q by the identity. The extended map is a homeomorphism. The proof needs
  smooth coordinate changes only over the protected overlap, including
  their inverses. It concludes with Mathlib's `IsManifold` instance.
* [StraightenEndpoints](StraightenEndpoints.lean) checks both conditional targets. These are
  Lean proofs. The checks recover the same earlier Omega declarations via
  the new route through the distance estimates.

## Replay

Keep `LEAN_PATH` and `W` from [approximation](../approximation/#replay).
The checks include fresh module names, standard axioms, direct proof
references, exclusions of old PL steps and comparison of both path lists.

```bash
set -euo pipefail
approximation=$W
S=landmarks/poincare/straighten
W=$(mktemp -d .out/poincare/straighten.XXXXXXXX)
units=(Differential CompactCharts SmoothCharts StraightenEndpoints)
nice -n 12 lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$S/$unit.lean" "$W/"
  nice -n 12 lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 -DmaxHeartbeats=400000 \
    -R "$W" -o "$W/$unit.olean" "$W/$unit.lean" > "$W/$unit.log" 2>&1 ||
    { grep 'error' "$W/$unit.log" | head -25; exit 1; }
done
for root in target_of_extinction target; do
  awk -v root="Poincare.Straighten.$root" '$1=="Omega" && $2=="path" && $3==root {print $NF}' \
    "$W/StraightenEndpoints.log" | LC_ALL=C sort > "$W/$root.txt"
  cmp "$approximation/$root.txt" "$W/$root.txt"
done
```
