# One list for every threshold

Fix a finite family of probes in rank $n$ at one nonarchimedean
place. The [single sweep](../sweep/) finds a pivot for **one**
positive threshold. Here a nested sequence of pivots works for
**all** positive thresholds and all integral multipliers.

[The theorem](DeterminantProfile.lean) gives $d \le n$ and positive
numbers $D_0,\ldots,D_d$ with $D_0=1$. Each $D_k$ is the largest
absolute determinant among selections with exactly $k$ probe columns
and $n-k$ coordinate columns. For every positive real $r$ and every
integral $z$, the [clearing matrix](../minors/) exists exactly when

$$ |z|_v D_k \le r^k \quad (0 \le k \le d). $$

This includes rank zero, an empty probe family and $z=0$. A single
fixed pivot cannot generally work for every $r$. The control takes
one coordinate in rank one and a probe equal to it. At $r=2$ the
coordinate wins, and at $r=1/2$ the probe wins.

## Constructing the list

1. [Start with the coordinate basis](AllCaps.lean). For sufficiently
   high prices, every probe is too expensive to displace any column.
2. [Lower the price](CriticalRatio.lean). Only replacing a coordinate
   by a probe can violate a pivot inequality. The first tie occurs at
   the largest ratio of replacement to current absolute determinant
   over all such swaps. Stop when no positive ratio remains.
3. At the tie, accept the replacement. Its new row satisfies the
   required inequalities by equality at the pivot. The [saved
   row argument](../sweep/preserve.omg) preserves every other row.
   The next ratio cannot increase. Repeated ratios are allowed.
4. [Iterate](GreedyChain.lean). Each step removes one coordinate.
   After $k$ replacements the new basis has cost $r^k$ at price $r$.
   For competitors of the same [degree](Degrees.lean), the weights
   cancel at the tie, proving maximality of the selected determinant.

The profile also satisfies $D_i D_j \le D_k^2$ whenever $i+j=2k$.
At a price supporting the middle pivot, multiply its two optimality
inequalities. [Omega](balanced.omg) regroups the factors and cancels
the common positive weight. The [receiver](ReceiveBalanced.lean)
compares the closed proof to an independent Lean reference.

The list need only be built once for a fixed place and family. The
construction uses exact comparisons of absolute values. It gives no
bound on the cost of evaluating them. Establishing the inequalities
for the actual lifted family remains open.

## Replay

Keep the [sweep replay](../sweep/#replay) and its dependencies on
`LEAN_PATH`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification
units=(ReceiveBalanced CriticalRatio GreedyChain AllCaps Degrees DeterminantProfile)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
log=$(mktemp)
lean -j1 -DwarningAsError=true --run "$src/Replay.lean" --profile > "$log"
cat "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -s "$out/DeterminantProfile.olean"
export LEAN_PATH="$out:$LEAN_PATH"
```

Omega must reject exchanging the two input bounds. The comparison
must reject a redundant identity around the scaling step. The final
module checks the allowed axioms and direct proof dependencies.
