# Twisted metrics and the ordered determinant product

[Tower.Inputs.realize](HeckeRealization.lean) constructs
`Adic.Hecke.SystemData D (u.system W) u.family` for a tower of twisted
evaluations. It proves positivity and invariance of the base matrix,
injectivity of the base lift, nonsingularity and local integrality of
the twisted forms, and the volume identity. It also expresses the size
test as a sum of squared absolute values of ordinary coefficients.
[Using the tower](Tower.md) fixes the target in a presentation and
constructs local linear probes for the resulting lattices.

## Which metric?

At each twist let $L$ be an injective evaluation matrix and $C$ a
rectangular integer coefficient matrix with independent columns.
One can stack a block of coefficient rows for each class with trivial
stabilizer. The [metric](WeylMetric.lean) is $G=C^t C$ and its pullback
is $F=L^*GL$. The [system](TwistedMetric.lean) uses the base evaluation
for its lift and $G$ for its ambient metric. The original maps, integral
source, places and main term are preserved. To apply the result to
a prior presentation, its lift and metric must be these ones.

At a place $v$ of [the chosen family](../), the [coordinate map](LocalPairing.lean)
$A_v$ acts after embedding in the completed field $\mathbb C_p$.
The local inputs are a left inverse $B_v$ and
$A_{\bar v}^t G = G B_v$. The local lattice consists of vectors
whose transformed coordinates $A_v Lx$ are integral after embedding.
Cancellation gives $A_{\bar v}^t G A_v=G$. Integrality of
$x^* F y$ follows from the integer entries of $G$ and the conjugate
and ordinary local tests on $x$ and $y$ respectively.

## Where the determinant formula comes from

[RallisProduct](RallisProduct.lean) takes the following operator identities
and arithmetic inputs for each twist $\xi$.

* The full form is $c_\xi q_\xi^m H R_{\xi,1}\dots R_{\xi,m}$ for a
  fixed source metric $H$. The factor $c_\xi$ satisfies
  $|c_\xi|=|c_0|\,\text{chain.scalar}(\xi)$ at base twist $0$.
* The single-lift Gram operator at stage $j$ is
  $S_{\xi,j}=a_j q_\xi T_{\xi,j}$, with $a_j\ne 0$ independent of
  the twist. The operator is positive in its own source metric.
* $T_{\xi,j}$ and $R_{\xi,j}$ have the same generalized eigenspace
  dimensions at every eigenvalue.

[Power traces](traces/) supply the last condition. Equality of the
first $t$ traces of powers suffices in dimension $t$, and the last
one is necessary in general.

Counting characteristic roots with multiplicities gives equal determinants
at each step. Taking determinants in the stated order and cancelling the
common level factors gives

$$
\det F_\xi=\det H\left(\frac{c_\xi}{\prod_j a_j}\right)^t
  \prod_j\det S_{\xi,j}.
$$

The two outer determinants of interest, $\det F_\xi$ and
$\det S_{\xi,j}$, are positive. Taking absolute values and dividing
the base identity by the twisted identity yields the volume formula.
No commutation of the operators is required.

The comparison maps must still be constructed with these Gram operators.
The level gauges, coefficient rows and evaluations, spanning vectors with
their scaled and size bounds, the two ratio chains, normalization, operator
identities, spectral transfer, exchanges and other single-lift estimates
remain inputs. This is a conditional construction of the Hecke record.

## Reference and replay

The arguments follow the pinned
[local gauge calculation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean#L713-L815),
[target lattice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean#L58-L110)
and [chain norm proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean#L352-L412).
The [transfer argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/TraceFormula/LineDeterminant.lean#L148-L165)
uses the same root multiplicities.

Use the pinned Lean with [Hecke](../hecke/#replay) and all its dependencies
on `LEAN_PATH`. From the repository root

```bash
set -eu
src=landmarks/riemann/inequality/places/metrics
out=$(mktemp -d "$PWD/.out/metrics.XXXXXXXX")
units=(WeylMetric LocalPairing TwistedMetric RallisProduct HeckeRealization MetricChecks)
nice -n 9 lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```

[MetricChecks](MetricChecks.lean) follows the proof dependencies and checks
the axioms. Its controls exhibit a hidden local denominator and equal
traces with unequal determinants.
