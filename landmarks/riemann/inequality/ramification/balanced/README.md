# Balanced integral forms

[BalancedForms](BalancedForms.lean) intersects the
[integral source forms](../integral/) with the
[residue restriction](../contrast/). The intersection spans the
restricted complex space. [BalancedHilbert](BalancedHilbert.lean) sends
this identity back to the range of the original restriction map using
the Hilbert realization. The intersection is closed under the ring of integers
and finite free over $\mathbb Z$.

Let $M$ be the integral source, $W$ the restricted complex space,
$B=M\cap W$, $E$ the CM field and $f$ the number of residue fields
of size $N$. Then

$$
\operatorname{rank}_{\mathbb Z} B=[E:\mathbb Q]\dim_{\mathbb C} W,
\qquad
(N-1)^f\operatorname{rank}_{\mathbb Z} B
=(N-2)^f\operatorname{rank}_{\mathbb Z} M.
$$

## Proof

1. [IntegralDifference](IntegralDifference.lean) applies a product of
   differences $T=\prod_i(1-\rho(g_i))$ to a spanning integral group.
   [ResidueSpan](ResidueSpan.lean) chooses one primitive residue unit
   per place. The [joint preimage argument](../Differences.lean)
   identifies the complex image with $W$. Integrality of translations
   gives $T(M)\subseteq B$, so $B$ spans $W$.
2. [RankBound](RankBound.lean) takes complex independent vectors
   from the subgroup. Their combinations over the ring of integers
   give a rank lower bound. [ExactRank](ExactRank.lean) applies this
   bound to both $B$ and the image of $M$ in the quotient by $W$.
   Their lower bounds sum to the known rank of $M$. This gives equality,
   and the [dimension formula](../contrast/ContrastDimension.lean)
   yields the second identity.
3. For a balanced vector, summing the partial sums along one cycle
   gives an integral preimage of $(N-1)$ times the vector. Iterating
   proves $(N-1)^f B\subseteq T(M)$. [DifferenceIndex](DifferenceIndex.lean)
   deduces that the index $[B:T(M)]$ divides
   $((N-1)^f)^{\operatorname{rank}_{\mathbb Z}B}$.
   The order-two sign action on $\mathbb Z$ shows why a factor can
   be needed.

These results use the denominator tests of the source module.
They leave open compatibility with the upstream local gauges and
the sizes of integral generators after lifting.

## Replay

Retain the [integral](../integral/#replay) and
[contrast](../contrast/#replay) output directories and their dependencies
on `LEAN_PATH`. Include the pinned Mathlib cache module
`Mathlib.GroupTheory.IndexNSmul`. From the repository root run

```sh
src=landmarks/riemann/inequality/ramification/balanced
out=$(mktemp -d "$PWD/.out/balanced.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
for unit in RankBound ExactRank IntegralDifference ResidueSpan DifferenceIndex \
    BalancedForms BalancedHilbert BalancedChecks; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean" || exit 1
done
```

[BalancedChecks](BalancedChecks.lean) traces the rank and index proofs,
checks the axioms, and verifies the sign example.
