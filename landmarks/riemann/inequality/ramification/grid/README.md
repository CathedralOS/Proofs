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

[The standard coefficient action](../coefficients/) gives a faithful
example and a nonzero space of forms. [Criterion.fromSource](../symmetric/)
fixes a different action using the source weights. [Its estimates](../#remaining-estimates)
remain open.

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

## Full dependency counts

The [compiled dependency walker](../../../../../tools/dependencies/#measure-one-theorem)
includes imported declarations, types, opaque values and recursor rules.
It counts shared nodes once within each type, body or rule. Both roots
reach exactly `propext`, `Classical.choice` and `Quot.sound`.

| Root | Declarations | Type nodes | Body nodes | Total nodes |
| --- | ---: | ---: | ---: | ---: |
| [Grid.class_number](../../../criterion/reports/class-number-full.json) | 73,041 | 6,858,026 | 17,396,674 | 24,254,700 |
| [Criterion.fromForms](../../../criterion/reports/forms-full.json) | 97,165 | 9,911,346 | 27,712,753 | 37,624,099 |

The two statements differ and share dependencies. The rows should
be read independently. The first theorem bounds the class number.
The second proves the five conclusions under `Projection.FormEstimates`.

In a detached checkout at `5a4556e`, the `--forms` replay above took
291.6 seconds elapsed, 183.8 seconds of user CPU and 41.1 seconds of
system CPU. It started from previously checked prerequisites and included
the controls and report check. Separate walks of the compiled modules
took 64.5 seconds for the class bound and 87.4 seconds for the criterion.
These are single observations on a shared Linux worker with a four-CPU
quota. They exclude prerequisite builds and compilation of the walker.
Only the JSON reports are checked for equality.

Set `forms` to the absolute directory printed by `--forms`. Preserve
the preceding `LEAN_PATH` and run from the repository root with
the pinned Lean toolchain and `leanc`.

```sh
set -e
build=$(mktemp -d "$PWD/.out/full.XXXXXXXX")
reports=landmarks/riemann/criterion/reports
src=tools/dependencies
lean -j1 -DwarningAsError=true -R "$src" -c "$build/Closure.c" "$src/Closure.lean"
leanc -O2 -o "$build/closure" "$build/Closure.c"
time "$build/closure" "${forms:?forms evidence directory}" FromForms \
  --summary Criterion.fromForms > "$build/forms-full.json"
cmp "$reports/forms-full.json" "$build/forms-full.json"
time "$build/closure" "$forms" FiniteClassSet \
  --summary Inequality.Ramification.Grid.class_number > "$build/class-number-full.json"
cmp "$reports/class-number-full.json" "$build/class-number-full.json"
```
