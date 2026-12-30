# Finite tests for divisibility and transfer

[Criterion.fromWitnesses](FromWitnesses.lean) proves the five conclusions
under one cutoff and a [common family of witnesses](TraceBridge.lean).
It calls [the two-twist theorem](../paired/) after discharging two
requirements for the very same evaluation tower.

| Where | What to check | What follows |
| --- | --- | --- |
| Each place | Choose a positive [pivot](../exchange/) among the coordinates and translates of the paired probes. Check the budget and all one-column replacements. | Every weighted minor satisfies its bound. |
| Each twist and stage | Compare [traces of powers](../../places/metrics/traces/) from 1 through the target dimension $t$. | The lifted and target series have equal generalized eigenspace dimensions. |

At pullback rank $n$ with $m$ probe columns, checking the given pivot
uses $n(n+m)$ replacement comparisons. The [column count](../exchange/PairWitness.lean)
bounds $m$ by the group order times the sum of the two selected
evaluation dimensions. [One pass](../sweep/) finds such a pivot
by maximizing the weighted determinant over all candidates for one
column at a time. The budget still has to hold on the result.
For repeated thresholds at one place, the [determinant profile](../profile/)
reduces all such budgets to at most $n+1$ scalar inequalities.
For spectral transfer, a [cyclic shift and its
double](../../places/metrics/traces/TraceSharpness.lean) show that the
first $t-1$ power traces can agree even for invertible operators with
different determinants.

**What remains open.** The checks are finite for fixed indices. The
quantification over admissible records, places and twists remains.
The lift and auxiliary data, operator identities and positivity,
trace equalities, pivot budgets, moments and signed-column estimates
still have to be established. The prime remainder coefficient stays
$2+10^{-50}$.

[WitnessChecks](WitnessChecks.lean) compares the conclusions and checks
the paths through determinant expansion, the two [Omega exchange proofs](../exchange/exchange.omg),
the [Omega trace induction](../../places/metrics/traces/triangular.omg)
and the original Rallis volume theorem.
The [local graph](../../../criterion/reports/witnesses.json) reaches
79 saved Omega declarations among 3,497 declarations.
The [full graph](../../../criterion/reports/witnesses-full.json) has
98,929 declarations and 38,913,687 expression nodes. Only
`propext`, `Classical.choice` and `Quot.sound` occur as axioms.

## What the induction costs

The [coefficient theorem alone](../../places/metrics/traces/#cost-of-the-induction)
uses 3,549 more nodes with the Omega induction. For the full conditional
argument the direction reverses. The [previous proof](https://github.com/CathedralOS/Proofs/blob/85ef187/landmarks/riemann/criterion/reports/witnesses-full.json)
has 38,915,207 nodes. The new proof saves 1,520 nodes, about 0.004%,
with the same declaration count. Its local types gained 205 nodes
and its local bodies lost 1,725. The rest of the graph has the same
total cost. Only the coefficient proof changed in the path to this
root, and dependencies shared elsewhere count once.

## Replay

Complete the [paired](../paired/#replay), [exchange](../exchange/#replay)
and [power trace](../../places/metrics/traces/#replay) replays.
Keep their modules and dependencies on `LEAN_PATH` and the compiled
dependency walker in `build`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification/witnesses
reports=landmarks/riemann/criterion/reports
out=$(mktemp -d "$PWD/.out/witnesses.XXXXXXXX")
units=(TraceBridge FromWitnesses WitnessChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
cp "$reports/two-twists.json" "$out/"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$out/"
  lean -j1 -DwarningAsError=true -R "$out" -o "$out/$unit.olean" "$out/$unit.lean"
done
cmp "$reports/witnesses.json" "$out/witnesses.json"
"$build/closure" "$out" FromWitnesses --summary Criterion.fromWitnesses > "$out/witnesses-full.json"
cmp "$reports/witnesses-full.json" "$out/witnesses-full.json"
```

## Paths through all imports

The [full audit](../../../criterion/reports/witnesses-paths.json) checks
the 79 names in the local list against every compiled import and records
one shortest proof path to each. All 79 occur through values alone.
There are no further `Transported` dependencies reached only through
statements or structural links. These checks supplement the saved term
comparisons and leave the estimates in the theorem statement open.

Use the [audit walker](../../../../../tools/dependencies/#check-a-list-of-proof-dependencies)
with the paths above. Here `jq` reads the names from the local report.

```sh
set -eu
jq -r '.saved_omega[]' "$reports/witnesses.json" > "$out/witnesses.txt"
"$build/closure" "$out" FromWitnesses --audit Criterion.fromWitnesses Transported \
  "$out/witnesses.txt" > "$out/witnesses-paths.json"
cmp "$reports/witnesses-paths.json" "$out/witnesses-paths.json"
```
