# One pass through the columns

The [exchange criterion](../exchange/) reduces every weighted minor
to a budget check on a pivot. [SweepBounds](SweepBounds.lean) finds
one without searching all tuples of columns.

Begin with the coordinate basis. At position $i$, keep the other
columns fixed and choose a candidate $a$ maximizing

$$\frac{|\det M[i\gets a]|_v}{w(a)}.$$

Include the original coordinate columns and the current column among
the candidates. The latter ensures the determinant stays nonzero.
The ratio compares columns on equal terms even when the threshold
does not belong to the value group.

## Why one pass works

Call row $j$ settled if every candidate $b$ satisfies

$$|(M^{-1}b)_j|_v\,w_j\le w(b).$$

Cramer's rule identifies this with all single replacements at $j$.
The newly chosen column settles row $i$. What happens to a previously
settled row $j\ne i$?

Write $N=M[i\gets a]$. The [change of coordinates](RowCorrection.lean)
is exact.

$$(N^{-1}b)_j=(M^{-1}b)_j-(N^{-1}b)_i (M^{-1}a)_j.$$

The old row bounds the first term after multiplication by $w_j$.
The second term costs at most $|(N^{-1}b)_i|_v\,w(a)\le w(b)$.
[Omega](preserve.omg) combines these two old bounds and the new
one using the ultrametric inequality. [FreezeRows](FreezeRows.lean)
applies the saved proof to the actual entries. The row stays settled.

Thus any traversal visiting every position suffices. In particular,
[SweepWitness](SweepWitness.lean) visits the $n$ positions in order.
With $m$ probe columns this examines $n(n+m)$ scores, followed by one
budget inequality. At rank zero the empty traversal works.
[Skipping a position](SweepChecks.lean) can incorrectly approve the
budget even for a single probe equal to a coordinate column.

## Scope

The equivalence with an integral clearing matrix holds at every positive
real threshold. For the [paired test](../paired/), `budget_iff` replaces
the pivot witness by the single inequality on the computed selection.
The formalization chooses any maximizer of a finite set. It assumes
exact comparisons of real scores. The count excludes the cost of
evaluating determinants or comparing these real numbers. The estimate
for the actual arithmetic lift remains open.

For all thresholds simultaneously, the [determinant profile](../profile/)
uses at most $n+1$ numbers computed from a nested sequence of pivots.

## Replay

Keep [the exchange replay](../exchange/#replay) and its dependencies
on `LEAN_PATH`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification
units=(ReceiveSweep RowCorrection FreezeRows SweepBounds SweepWitness SweepChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
log=$(mktemp)
lean -j1 -DwarningAsError=true --run "$src/Replay.lean" --sweep > "$log"
cat "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -s "$out/SweepChecks.olean"
export LEAN_PATH="$out:$LEAN_PATH"
```

The [Lean reference](ReceiveSweep.lean) checks the saved proof body.
Omega rejects using the wrong old bound. The receiver rejects an
extra identity in the reference. The replay also audits the
dependency paths and axioms.
