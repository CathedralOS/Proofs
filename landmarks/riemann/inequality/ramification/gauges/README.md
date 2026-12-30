# Reading the coefficients at every finite place

`Localize.gaugeSource D hl frames width_le small` supplies the same
`Short.Source` target as the [frame construction](../localize/). Its
additive group tests the inverse matrix of the *actual finite adelic
point* in each completion. The frame bound and the twisted measurements
are unchanged.

## The local test

Write $E$ for the coefficient field, $S$ for the polynomial action in
the unnormalized basis and $e$ for its degree. A form passes
[`GaugeIntegral`](LocalGauge.lean) if, at each point $X$, its value has raw
coordinates $v$ in $E$ and

$$S_w(X^{-1}) v \in \mathcal O_{E_w}^{I}$$

for every finite place $w$. Here $I$ indexes the raw basis. Each
weight label has its own conjugated automorphism of $E$. To evaluate
an adele at that label, pull $w$ back under the automorphism and use
[the induced map of completions](../../../construction/conjugation/PlaceMap.lean).
The resulting local action preserves products, agrees with the
arithmetic action on matrices over $E$ embedded diagonally and is integral
on integral adelic matrices.

* [Frame columns](GaugeGenerators.lean) pass at every point. At a
  representative $X$ take a frame $Y$ with $X^{-1}Y$ integral.
  At $\gamma X k$ the nonzero value is a column of $S(\gamma Y)$.
  The gauge reads a column of $S_w(k^{-1} X^{-1}Y)$, which is integral.
* [Denominator comparison](GaugeDenominator.lean) proves
  `GaugeIntegral → IntegralForm`. Whenever $nX$ is integral,
  multiplying the gauged vector by $S_w(nX)$ shows that $n^e v$ is
  integral at every $w$, hence integral over the number field.
* [Gauge forms](GaugeLattice.lean) form a finite free abelian group
  preserved by the chosen right translations. [Its rank](GaugeRank.lean)
  is $[E:\mathbb Q]$ times the complex dimension of the forms.
  For the lower bound use arbitrary integral coefficients on the
  frame generators. For the upper bound use the comparison above.
* [The source](GaugeSource.lean) takes residue differences inside this
  group and uses the comparison when passing to restricted coordinates.

## Scope

This specializes the inverse action from the pinned
[Weyl gauge](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean#L121-L128)
and its [translation laws](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean#L108-L151)
to $E$-valued raw coefficients, one-row weights and zero determinant
twists. We do not identify the subgroup with the upstream construction
on arbitrary complex values or prove the reverse implication from
natural denominator tests. Existence of some frame bound suffices for
the rank. The [short basis construction](../short/) meets the
[numerical budget](../prices/) used by the [arithmetic criterion](../arithmetic/).

## Replay

Keep the individual [frame modules](../localize/#replay) and their
prerequisites on `LEAN_PATH`. From the repository root run

```bash
set -eu
src=landmarks/riemann/inequality/ramification/gauges
out=$(mktemp -d "$PWD/.out/gauges.XXXXXXXX")
units=(LocalGauge GaugeGenerators GaugeDenominator GaugeLattice GaugeRank GaugeSource GaugeChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```

[GaugeChecks](GaugeChecks.lean) audits the axioms and proof path.
It characterizes the test at the identity and proves rejection of the
inverse of any nonzero integer belonging to the tested prime.
