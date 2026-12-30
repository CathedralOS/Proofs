# Weighted prime number theorem

For every odd prime $d$, positive modulus $q$ coprime to $d$ and natural
$B$, the goal is

$$|R_q(y)|≤1/(\log y)^B\quad\text{for all sufficiently large }y.$$

The [target](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeNumberTheorem.lean#L217-L218)
is the exact `Estimate.WeightedPNT` used for the [integer estimate](../estimate/).
The remainder uses the weighted class $1$ modulo $q$ and the quadratic
character modulo $d$.

## Proof

[Weighted.lean](Weighted.lean) first proves a conditional theorem
`Remainder.weighted`. It uses the [local regularity proof](README.md)
and four statements extracted by [analytic.py](analytic.py).
[Assemble.lean](Assemble.lean) supplies all four proofs to
`Remainder.primeNumber`.

* The [character argument](../criterion/characters/) supplies the Laplace
  transform and the reality of $G(1)$, where $G$ is the mean logarithmic
  derivative. Thus $F(s)=G(s)/s$ satisfies the transform identity for
  $R_q(e^v)$ in $\operatorname{Re}s>2$.
* Lean checks the pinned
  [growth](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean)
  and [zero-free region](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean)
  proofs. Over finitely many characters and their twists, the exponent 26
  absorbs the constants in the exponent-25 estimate for each character.
  This gives holomorphicity and $|F(s)|≤l^{26}$ for
  $\operatorname{Re}s≥1-l^{-26}$ and $|s|≤e^l$ for all large $l$.
* Lean checks the pinned
  [Tauberian argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/PrimeNumberTheorem/Tauberian.lean).
  Apply it to the measurable function $v↦R_q(e^v)$, then take $v=\log y$.

The three analytic source files are replayed as Lean proof bodies with
local dependencies in place of their imports. The Omega contributions
are the transported character algebra and the clipped-sum inequality.
The analysis remains in Lean. This result alone does not imply GRH.

## Reproduce

Use the [criterion prerequisites](../criterion/README.md#reproduce) and the
[pinned character imports](../criterion/characters/README.md). Then run

```sh
(cd .out/upstream/mathlib4 && lake exe cache get \
  Mathlib.Probability.Moments.ComplexMGF Mathlib.NumberTheory.LSeries.SumCoeff \
  Mathlib.Analysis.SpecialFunctions.Complex.Analytic Mathlib.MeasureTheory.Function.Floor \
  Mathlib.MeasureTheory.Integral.IntegralEqImproper Mathlib.Analysis.Complex.Hadamard \
  Mathlib.Analysis.Complex.Liouville Mathlib.Analysis.Complex.RemovableSingularity \
  Mathlib.Tactic.GRewrite.Elab)
python -B landmarks/riemann/tauberian/analytic.py
python -B landmarks/riemann/tauberian/pnt.py
```

The checker requires the concrete result to use only `propext`,
`Classical.choice` and `Quot.sound`. Two mutations omit division by $s$
in the transform and leave the exponent unchanged at 25 for the mean.
Both must fail at the altered statements.
