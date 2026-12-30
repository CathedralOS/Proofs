# Counting short vectors by rank

[Spanning.of_growth](Growth.lean) gives a sufficient condition for the
[short bases](../frames/) used in the class number proof. Write $d$ for
the field degree and $k$ for the matrix size. Find a single $c$ for the
record such that the [box](../minimum/) of radius $cn$ contains at least
$n^{dk}$ vectors for every translate and every positive integer $n$.

## A proper subspace has fewer residues

Take the integer span $L$ of the vectors in the box of radius $B$.
It is free of finite rank since [the box is finite](../minimum/).
For any positive integer $m$ with $k(2B/m)^2<1$, the box injects into
$L/mL$. Otherwise two distinct vectors differ by $mz$ for some nonzero
$z$ in the lattice. Its energy is less than one at every embedding,
contradicting the [first minimum](../minimum/LatticeMinimum.lean).

[SpanRank](SpanRank.lean) counts the quotient using the rational dimension
of the span. If the vectors lie in a proper subspace over the number field,
this dimension is at most $d(k-1)$. So [RankCount](RankCount.lean) gives

$$
\#\mathrm{box}(B)\le m^{d(k-1)}.
$$

Equality does not imply spanning. [Two points on a line](GrowthChecks.lean)
attain the rank-one count in the rational plane for $m=2$.

## Choosing a single radius

Choose a positive integer $a$ with $k(2c/a)^2<1$. Set $n=a^{d(k-1)}+1$,
$m=an$ and $B=cn$. Since $d,k≥1$, the proposed lower count exceeds
the proper-subspace bound. [Basis extraction](../minimum/Spanning.lean)
now works uniformly. [An integral grid](../grid/) supplies the required lower count.

The [frame replay](../frames/#replay) checks the four Lean files,
the example and the allowed axioms. [Criterion.fromForms](../grid/FromForms.lean)
uses this implication in the [conditional proof](../../../criterion/reports/forms.json).
