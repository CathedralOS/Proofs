# One pivot certifies all weighted minors

At each place the [minor bound](../minors/) asks about every ordered
choice of $n$ columns from the $n$ coordinate columns and $m$ probe
columns. [ExchangeBound](ExchangeBound.lean) proves an equivalent test
using **one nonsingular choice**, $n(n+m)$ single replacements and
one budget inequality. It works with real weights, including weights
outside the value group.

## Verification

Write $M$ for the proposed matrix and $d=|\det M|_v$. Its column
weights are $w_1,\ldots,w_n$. Coordinates have weight one and probes
have the positive threshold in the original criterion. Require $d>0$.
For each column $i$ and every candidate $a$ of weight $w(a)$ check

$$|\det M[i\gets a]|_v\,w_i \le d\,w(a).$$

Then check $|z|_v d\le\prod_i w_i$ for the prescribed budget element
$z$. The test includes replacements by coordinate columns.

1. [Cramer's rule](ExchangeBound.lean) and the
   [saved Omega cancellation](exchange.omg) show that entry $i$ of
   $M^{-1}a$ has absolute value at most $w(a)/w_i$.
2. For any other choice $N$, [expand the determinant](ScaledDet.lean)
   of $M^{-1}N$. Each term visits every row once. Its absolute value is
   at most the product of the column weights of $N$ divided by that
   of $M$. The ultrametric inequality gives the same bound for the sum.
3. Thus $M$ maximizes the absolute determinant divided by the weight
   product. [A second Omega proof](exchange.omg) transfers the budget
   to $N$. Conversely, the coordinate matrix gives a positive starting
   value, so a [maximizer](PivotChoice.lean) exists for a finite family.
   Every maximizer passes the replacement tests.

The [two-twist specialization](PairWitness.lean) bounds the number of
probe columns by the group size times the sum of the two evaluation
dimensions. This counts comparisons once the pivot is known. The
[one-pass construction](../sweep/) also finds a pivot with $n(n+m)$
score evaluations, assuming exact comparisons. The arithmetic budget for the actual lift remains open.

[Counterexamples](ExchangeChecks.lean) explain two essential checks.
A pair of zero columns cannot be improved by any single replacement
in dimension two, although the identity has determinant one. And two
identical one-dimensional columns of weights one and one half have
equal absolute determinants but different normalized values.

## Replay

Keep [selection](../selection/#replay) and its dependencies on
`LEAN_PATH`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean \
  ReceiveExchange ScaledDet PivotChoice ExchangeBound ExchangeChecks PairWitness
log=$(mktemp)
lean -j1 -DwarningAsError=true --run "$src/Replay.lean" --exchange > "$log"
cat "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -s "$out/PairWitness.olean"
export LEAN_PATH="$out:$LEAN_PATH"
```

Only `main.omg` is present at compilation time. Extra package files change
the package identity recorded in `proof.psi`. The replay compares both saved bodies with [Lean proofs](ReceiveExchange.lean),
rejects a misplaced weight inequality in Omega and a redundant identity
in Lean, then checks the proof paths, axioms and counterexamples.
