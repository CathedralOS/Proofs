# Integral source coefficients and forms

The source has rank $k=r+1-m$, active labels $T$, and total degree
$e=a|T|$. The [source weights](../weights/) have no determinant twist.
For a rational unitary matrix $g$ and a natural number $n$ clearing its
entries at every finite place, **$n^e B(g)$ has entries in the integers
of the original CM field** under its fixed complex embedding. Here $B$
is the [Schur matrix](../schur/) in polynomial coordinates.

## From words to algebraic integers

[OrbitEntries](OrbitEntries.lean) reads the filling equation at a single
word $x$ with multiplicities $s$. At degree $d$ the resulting entry is

$$B(A)_{st}=\sum_{y\, :\, \operatorname{label}(y)=t}
\prod_{i=1}^{d} A_{x_i,y_i}.$$

The sum has no division by the number of words. It works over a
commutative semiring. [ArithmeticSchur](ArithmeticSchur.lean) applies
the conjugate of each cyclotomic automorphism and multiplies the
entries across the labels. The fixed CM lift recovers the complex
matrix exactly. [SchurDegree](SchurDegree.lean) computes the factor for
a common scalar $z$ as $\prod_\tau \overline{\tau(z)}^{d_\tau}$.
For $z$ in the quadratic base this is $\bar z^e$.

[IntegralSchur](IntegralSchur.lean) first clears the rational matrix
using [finite-place integrality](../../../construction/finite/), then
evaluates that same polynomial over the ring of integers. Theorems
`cleared_embedding` and `clear_natural` handle arbitrary algebraic
integer denominators and natural denominators respectively.
[SchurCoordinates](SchurCoordinates.lean) intertwines this basis
with the normalized, enumerated action. [IntegralVectors](IntegralVectors.lean)
proves the resulting integral vectors span and that integral rational
unitaries preserve them in both directions.

## The module of forms

[IntegralForms](IntegralForms.lean) tests every finite adelic argument
$X$ and every natural denominator $n$ clearing its entries. The test
requires $n^e f(X)$ to be an integral vector in the basis above.
If the values of $f$ at representatives with denominator $r$ are
integral, then $r^e f$ passes every test. Indeed, writing
$X=\gamma Y k$ with $Y$ one of these representatives gives
$\gamma=X k^{-1}Y^{-1}$, cleared by $nr$.

[IntegralSpan](IntegralSpan.lean) uses the [uniform denominator](../grid/)
to prove that the forms passing the tests span the full complex form
space. [IntegralModule](IntegralModule.lean) proves closure under the
ring of integers, stability under the actual residue scalar action,
and finite freeness over $\mathbb Z$ by recording the scaled values
at those representatives. [IntegralRank](IntegralRank.lean) gives a
reverse injection by scaling raw coordinate tuples. Thus the rank
over $\mathbb Z$ equals $[E:\mathbb Q]$ times the complex dimension
of the form space.

The polynomial comparison follows the pinned
[Schur matrix](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/SchurMatrix.lean#L5-L28).
Our denominator tests give an integral structure. Equivalence with the
[upstream local gauges](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean#L110-L154),
discreteness in a single complex embedding, and quantitative bounds on
generators or covolumes remain outside these results.

## Replay

Retain `LEAN_PATH` from the [Schur replay](../schur/#replay), including
its output directory. From the repository root run

```sh
src=landmarks/riemann/inequality/ramification/integral
out=$(mktemp -d "$PWD/.out/integral.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
for unit in OrbitEntries ArithmeticSchur SchurDegree IntegralSchur SchurCoordinates \
    IntegralVectors IntegralForms IntegralSpan IntegralModule IntegralRank IntegralChecks; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean" || exit 1
done
```

[IntegralChecks](IntegralChecks.lean) audits the dependency path from
the span proof to the orbit sum and checks the axioms. It rules out
degree one on the actual data and exhibits a mixed orbit contributing
two copies of an entry.
