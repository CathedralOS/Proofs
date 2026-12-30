# A finite description of the gauge lattice

[IntegralGenerators](IntegralGenerators.lean) reduces inclusion in any
additive subgroup of the form space to two finite families of tests.
[FrameIndex](FrameIndex.lean) identifies the quotient by the integral
combinations of the short frame columns. Both results use the
[actual frames](../short/) and the [finite-place gauge](../gauges/).

## A single point

Write $I$ for the coefficient indices, $S$ for the raw polynomial action
and $e$ for its degree. Let $X$ be an adelic point and $Y$ an invertible
rational matrix with $T=X^{-1}Y$ integral. Take any positive integer $r$
clearing the entries of $T^{-1}=Y^{-1}X$ and put $d=r^e$.
For raw frame coordinates $u$ the form takes the value $S(Y)u$ before
normalization. In these coordinates [FrameSandwich](FrameSandwich.lean)
proves

$$
\mathcal O_E^I \subseteq L_{X,Y}
= \{u : S_w(T)u \text{ is integral for all } w\}
\subseteq d^{-1}\mathcal O_E^I.
$$

The first inclusion uses integrality of $S_w(T)$. For the second, apply
$S_w(rT^{-1})$ to recover $d u$. A suitable $r$ exists by simultaneous
[clearing](../../../construction/clearing/).

[IntegralResidue](IntegralResidue.lean) assembles the local matrices in
the integral adeles and reduces their entries modulo $d$. The product
of [local quotients](../../../construction/quotients/) is finite,
with trivial factors off the primes dividing $d$. The exact
[frame test](FrameTest.lean) is

$$
u \in L_{X,Y} \quad\Longleftrightarrow\quad
a=d u \in \mathcal O_E^I \quad\text{and}\quad
\overline{S(T)}\,\bar a = 0.
$$

Every kernel element has a lift. Two residues agree precisely when the
frame coordinates differ by an integral tuple.

## Across all classes

[FiniteGauge](FiniteGauge.lean) transports the tests from one representative
per class using rational covariance and the integral level. Each class
may use its own denominator. [FrameNumerator](FrameNumerator.lean) reads
the unique numerator in the existing basis. [GaugeIndex](GaugeIndex.lean)
constructs a surjection to the product of finite kernels,
using simultaneous residue lifting and independent class values. The theorem
`profile_add` in [FrameIndex](FrameIndex.lean) proves pointwise additivity.

* `Localize.latticeQuotient D hl` identifies the quotient of
  `gaugeForms` by the image of `combinations` with this product via a
  type equivalence. The theorem `finite_index` proves the quotient finite.
* `Localize.inclusion_iff D hl H` tests the multiples of each frame
  generator by a fixed integral basis of $E$, then one correction for
  each element of the finite quotient.

The global results use the concrete field model and $45\le\log b$.
Supply `Fintype (standardLevel D hl).Points` for the sums over the
finite class set, using `Grid.finite D hl` and `Fintype.ofFinite`.
The constructions use choice. The finite test describes the mathematics
of the lattice and assumes exact arithmetic on inputs. It supplies no
algorithm for recognizing algebraic coordinates in arbitrary complex
values. Applying the inclusion result to another integral set requires
additive closure or a suitable additive subgroup.

The [pinned construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L367-L425)
uses a short matrix to produce integral spanning vectors. Here the
inverse matrix also controls the possible denominators, for one-row
weights with zero determinant twists.

## Replay

Keep the individual modules from [gauges](../gauges/#replay),
[short frames](../short/#replay) and [quotients](../../../construction/quotients/)
on `LEAN_PATH` with their prerequisites. From the repository root run

```bash
set -eu
src=landmarks/riemann/inequality/ramification/residuetest
out=$(mktemp -d "$PWD/.out/residuetest.XXXXXXXX")
units=(IntegralResidue FrameSandwich FrameTest FiniteGauge FrameNumerator
       GaugeIndex FrameIndex IntegralGenerators FiniteGaugeChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```

[FiniteGaugeChecks](FiniteGaugeChecks.lean) audits axioms and the proof
path, tests the case of an integral inverse and proves rejection when
the residue equation fails.
