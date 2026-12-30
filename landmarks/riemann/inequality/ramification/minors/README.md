# Clearing matrices from weighted minors

[Criterion.fromMinors](FromMinors.lean) derives the five [conditional
conclusions](../../../) without taking a matrix at any place as input.
The [new hypothesis](MinorCriterion.lean) specifies divided columns
off the prime support and finite detecting tests with determinant
bounds on it. These are sufficient conditions for the previous
[basis criterion](../colength/).

## What is exact

Fix a place, a rank $n$, a positive real cap $b$, a local integer $z$
and finitely many probe columns $x_j$. Adjoin the $n$ identity columns.
Give identity columns weight 1 and probe columns weight $b$.
[The criterion](WeightedBound.lean) proves the following equivalent.

* Some integral matrix $A$ has $\det A\mid z$ and every entry of every
  $Ax_j$ has absolute value at most $b$.
* For each selection of $n$ columns with matrix $M$, the absolute
  value of $z\det M$ is at most the product of their weights.

[Forward](MinorCost.lean), expand $\det(AM)$ and apply the ultrametric
inequality. This direction works for infinite families as well.

[Backward at cap 1](MaximalMinor.lean), choose a maximum absolute
determinant. The identity guarantees a value at least one. Replacing a
column cannot increase the value, so Cramer's rule bounds every entry
of the transformed family. The identity columns make the inverse itself
integral. The [Omega proof](maximal.omg) cancels the determinant in
both the entry and cost bounds. Lean supplies the matrix identities,
the valuation argument and the finite maximum.

[For arbitrary caps](ProbeRadius.lean), a selection with $m>0$ probe
columns requires a radius at least the absolute value of an $m$-th root
of $z\det M$. Take the largest of these values and one positive
attainable value at most $b$. This stays within $b$ and handles zero
determinants and empty families. Divide the probes by an element of
that size and use the unit case.

[The two-column test](MinorChecks.lean) proves that $e_1/p,e_2/p$ at
cap 1 cannot share a single power of $p$ at any place over $p$. It
also exhibits a solution with budget $p^2$.

## What is still needed

For each supported place, [feasible](BoundCertificate.lean) uses the
floor of the allowed loss. This is equivalent to existence of any
affordable exponent for those fixed probes. Each probe is evaluated on
the pullback basis after each translate. A common finite family must
detect every admissible twist. Finiteness of the prime support does
not imply finiteness of places or twists.

Away from the support the [divided generator test](../clearance/)
allows the identity matrix. Requiring this stronger bound on the full
source may lose solutions on the restriction. The lift, detection and
inequalities, signed-column estimates and Hecke data remain open.

The [local inventory](../../../criterion/reports/minors.json) follows 71
saved Omega definitions among 3,677 local declarations. The [transitive
inventory](../../../criterion/reports/minors-full.json) contains 98,639
declarations and 39,217,585 expression nodes. The changed premise prevents
a same-statement compression comparison.

## Replay

Keep the modules from [clearance](../clearance/#replay) and all their
dependencies on `LEAN_PATH`, with the compiled dependency walker in
`build`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification
reports=landmarks/riemann/criterion/reports
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean \
  ReceiveBudget ProbeColumns ProbeRadius MaximalMinor MinorCost WeightedBound \
  MinorChecks BoundCertificate MinorCriterion FromMinors MinorInventory
log=$(mktemp)
lean -j1 -DwarningAsError=true --run "$src/Replay.lean" --minors > "$log"
cat "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -s "$out/minors.json"
export LEAN_PATH="$out:$LEAN_PATH"
"$build/closure" "$out" FromMinors --summary Criterion.fromMinors > "$out/minors-full.json"
cmp "$reports/minors-full.json" "$out/minors-full.json"
```

Replay rejects a repeated cost premise in Omega and an extra identity
application in the [independent Lean term](ReceiveBudget.lean).
[MinorInventory](MinorInventory.lean) checks both saved proof bodies,
their use by the final theorem and the axiom sets.
