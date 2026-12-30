# Testing projected sizes on a signed basis

[Criterion.fromColumns](FromColumns.lean) derives the five Riemann and
Dirichlet conclusions **conditionally**. For a fixed cutoff, every
admissible record with $\log B \ge 45$ must admit the [lift](ColumnModel.lean),
[Hecke system and column bounds](ColumnInputs.lean), and the [integral
inclusion](ColumnTest.lean). This is a sufficient condition. The converse
to [the source criterion](../symmetric/) is unproved.

## Where the dimension enters

For each translate $g$ and field automorphism $\sigma$, write $Q$ for
the squared size given by the positive semidefinite Gram matrix, $T$
for the raw projection and $b_p$ for a [signed column](../contrast/).
With $n$ columns the test asks for $n Q(Tb_p) \le M$ for every $p$.
The threshold $M$ includes the normalization $\exp(x^{99})$.

[SumBound](SumBound.lean) sums $Q(z_i-z_j)\ge0$ over all pairs and
expands in the basis, giving

$$Q(Tv) \le M \sum_p |\sigma(c_p)|^2, \qquad v=\sum_p c_p b_p.$$

The coefficients are a subset of the translated evaluations, so the
[full squared norm](ChartVectors.lean) dominates the sum. No division
by $n$ is needed. For two identical scalar columns the squared size
of their sum is four while the sum of squared sizes is two.
[ColumnChecks](ColumnChecks.lean) checks this obstruction.

The Gaussian integer lattice in these evaluations is translation
stable. Its full coordinate units span and have squared size one.
For the restriction, an additive subgroup of the system's integral
set must contain each signed column and its multiple by $i$. This is
an explicit hypothesis. Compatibility with arithmetic integrality
remains open. The column list is finite for each $g,\sigma$.
The quantifiers over systems, records and automorphisms remain.

## Replay

Keep the environment from [contrast](../contrast/#replay) and set
`contrastDir` to its absolute evidence directory. From the repository
root with the [compiled walker](../grid/#full-dependency-counts) in
`build`, run

```sh
src=landmarks/riemann/inequality/ramification/columns
reports=landmarks/riemann/criterion/reports
out=$(mktemp -d "$PWD/.out/columns.XXXXXXXX")
export LEAN_PATH="$out:${contrastDir:?contrast evidence directory}:$LEAN_PATH"
cp "$reports/source.json" "$out/"
for unit in SumBound ChartVectors ColumnTest ColumnModel ColumnInputs FromColumns ColumnChecks; do
  cp "$src/$unit.lean" "$out/"
  lean -j1 -DwarningAsError=true -R "$out" -o "$out/$unit.olean" "$out/$unit.lean" || exit 1
done
cmp "$reports/columns.json" "$out/columns.json"
"$build/closure" "$out" FromColumns --summary Criterion.fromColumns > "$out/columns-full.json"
cmp "$reports/columns-full.json" "$out/columns-full.json"
```

The [local report](../../../criterion/reports/columns.json) reaches 67
saved Omega definitions among 2,880 local Lean declarations, including
the [omitted entry argument](../contrast/pivot.omg). The [full
graph](../../../criterion/reports/columns-full.json) has 97,687
declarations and 37,969,238 expression nodes. These counts describe
a change of hypotheses. They do not measure proof compression.
