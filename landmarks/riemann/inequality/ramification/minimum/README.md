# Short vectors in a moved lattice

For a finite adelic unitary matrix $X$, take the rational vectors $v$
for which $X^{-1}v$ is integral at every finite place. The field $E$
has degree $d$ and the vectors have $k$ coordinates. For an embedding
$σ$ write

$$
e_σ(v)=\sum_i |σ(v_i)|^2.
$$

[The first minimum](LatticeMinimum.lean) has a uniform lower bound.
If $v$ is nonzero, some embedding has $e_σ(v)≥1$. Indeed, $v^*v$ is
an algebraic integer because it agrees with the integral pairing of
$X^{-1}v$ with itself. It is nonzero by positivity at a complex
embedding. Some conjugate has absolute value at least one.
[Coordinate vectors](MinimumChecks.lean) at the identity attain
equality at every embedding.

## Counting by residues

Consider the box $|σ(v_i)|≤B$ at every coordinate and embedding.
Choose a positive integer $m$ with $k(2B/m)^2<1$.
[SeparateVectors](SeparateVectors.lean) records $X^{-1}v$ modulo $m$.
If two records agree, $(v-w)/m$ belongs to the moved lattice and
has energy less than one at every embedding. The minimum forces
$v=w$. The [quotient size](../../../construction/quotients/) gives
at most $m^{dk}$ points, uniformly in $X$.

## What would suffice

[Spanning](Spanning.lean) extracts an invertible rational matrix from
a spanning box. Thus [short bases](../frames/) follow if one radius
works for all $X$. One route is to show that failure to span forces
a nonzero vector of energy below one at every embedding. This
transference step is **open**. The count above is an upper bound
and permits a box containing only the zero vector.
[Counting by rank](../spanning/) reduces spanning to a lower bound of full degree.

The [pinned argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean#L64-L72)
uses a short basis theorem depending on the first minimum. Our
finite-place lattice and embedding bounds are defined locally.

The [frame replay](../frames/#replay) runs all four Lean files and
checks the axiom sets of these lemmas. They are separate from the
[conditional proof inventory](../../../criterion/reports/frames.json)
until the uniform spanning argument closes.
