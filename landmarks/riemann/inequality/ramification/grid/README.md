# Finiteness of the standard unitary class set

[FiniteClassSet](FiniteClassSet.lean) proves four results for the
[standard unitary group](../unitary/) attached to an admissible record.

| Result in `Inequality.Ramification.Grid` | What it supplies |
| --- | --- |
| `full_growth` | At least $n^{dk}$ short vectors at radius $Cn$ for every translate and every positive integer $n$ |
| `short_bases` | One radius that contains a rational basis for every translate |
| `uniform` | A common denominator for representatives of the rational left cosets |
| `finite` and `class_number` | Finiteness of the double coset space and a bound using that denominator |

Here $d$ is the field degree and $k$ the matrix size. The last three
results use the usual threshold $\log b≥45$, in particular to ensure
positive dimension. No short basis or finiteness hypothesis is needed.
The denominator is chosen by existence. The bound does not give an
effective numerical value for it.

## How the denominator disappears from the count

Fix a translate $X$. Pick a [positive integer](../../../construction/clearing/)
$r$ that clears the entries of $X^{-1}$. This first choice can depend
on $X$.

1. Form an [integral grid](IntegralGrid.lean) with coefficients from
   $0$ through $rn-1$ in a fixed integral basis of the field. It has
   $(rn)^{dk}$ points. Every coordinate under every complex embedding
   has absolute value at most $crn$, with $c$ depending only on the basis.
2. Group points by the value of $rX^{-1}v$ modulo $r^2$. The
   [image bound](../images/) gives at most $r^{dk}$ groups.
3. Subtract one chosen point of each group from every point in that
   group and divide by $r$. The [resulting vector](../images/Collision.lean)
   belongs to the moved lattice and lies in the box of radius $2cn$.
   Its group and the vector together recover the starting point.

[LowerCount](LowerCount.lean) therefore gives

$$
(rn)^{dk} \le r^{dk}\,\#\mathrm{box}_X(2cn).
$$

Cancel the positive factor $r^{dk}$. [Counting by rank](../spanning/)
turns this lower bound into a basis. Finitely many [Gram matrices](../frames/)
then give the second denominator, now uniform over all translates.
The [residue count](../denominators/) bounds the class number.

The [pinned reference](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean#L64-L182)
uses adelic compactness. The argument here counts residues directly for
the standard definite group. The statements differ in generality.
These results establish no compression ratio.

## What remains conditional

[Criterion.fromForms](FromForms.lean) still requires a single cutoff
and, for every eligible record, a positive-dimensional unitary
coefficient representation and the [estimates](../classes/FromClasses.lean)
on the restricted space. The builder receives the class bound, the
isometries and the injective restriction. Lean supplies the surrounding
arithmetic and analysis. This does not prove RH or Dirichlet GRH.

## Replay

Complete the [frame replay](../frames/#replay) and set `frames` to
its absolute evidence directory. Keep the same environment when
running [adjoint](../../../construction/adjoint/#replay) and
[clearing](../../../construction/clearing/) so both output directories
stay on `LEAN_PATH`. From the repository root run

```sh
export LEAN_PATH="${frames:?frame evidence directory}:$LEAN_PATH"
lean --run landmarks/riemann/inequality/ramification/Replay.lean --forms
```

The driver includes the [Omega checks](../images/) and compiles Lean
with warnings as errors. [FormChecks](FormChecks.lean) verifies the
unchanged five conclusions, the new premise and the required proof paths.
The [inventory](../../../criterion/reports/forms.json) reaches 65 saved
Omega definitions among 2,608 local declarations, with 470,235 type
nodes and 1,953,684 body nodes. The conditional proof uses `propext`,
`Classical.choice` and `Quot.sound`.
