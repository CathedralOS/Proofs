# A quadratic twist isolates the pole

[PrimeError.lean, lines 260–289](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L260-L289)
identifies the Dirichlet series of the prime weight in the
[zero criterion](../). Let $q>0$ and let $d$ be an odd prime coprime to $q$.
Write $b(n)=(n/d)$ for the Legendre symbol and $G_q$ for
`New.logDerivMean d q`. For $\operatorname{Re}s>1$ the theorem is

$$
\sum_{\substack{n\ge 1 \\ n\equiv 1\pmod q}}
\frac{\Lambda(n)(1-b(n))}{n^s}
=\frac{s}{\varphi(q)(s-1)}+G_q(s).
$$

This gives a direct proof that $G_q(1)$ is real. A [separate check](#compare)
also proves the integral formula for the prime remainder. Both results feed
the [zero criterion](../zeros/), which assumes an upper bound on the remainder.

## Proof

[twist.omg](twist.omg) proves the following algebraic steps.
[Twist.lean](Twist.lean) supplies their interpretation over the complex numbers.

* With $a=χ(n)$, $t=χ^{(d)}(n)=a b(n)$ and $m=\Lambda(n)$, the difference
  $am-tm$ equals $am(1-b(n))$. Right linearity takes this identity through
  the average over all characters. Mathlib supplies the character
  orthogonality formula for the weight on the residue class $1$. The
  resulting identity holds at every natural number, including non-units.
* Pick a nonsquare modulo $d$. The Chinese remainder theorem supplies one
  $n$ congruent to that nonsquare modulo $d$ and to $1$ modulo $q$.
  At this same $n$, every twist has value $-1$. A principal character
  would have an idempotent value, contradicting $(-1)^2=1\ne-1$.

Only the untwisted principal character contributes a pole term. The checker
takes the definitions and the remaining analytic proof from the pinned
[upstream Git tree](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src),
including the formula for the logarithmic derivative and the finite sum
of convergent L-series. Lean checks each proof. The Omega terms are checked
separately in Omega and reconstructed under the
[correspondence fragment](../../../../tools/correspondence/).

[Real.lean](Real.lean) uses the series identity at real $x>1$. Each term
is real, and so is the pole term. Thus $G_q(x)$ is real for every $x>1$.
Continuity of $G_q$ at $1$ gives $G_q(1)\in\mathbb R$ by a right limit.
The [upstream proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L335-L354)
uses a Laplace integral for $x>2$ and analytic continuation to $1$.
Here the direct proof bypasses that integral and uses the pinned
analyticity theorem only to obtain continuity.

The witness construction adapts [EntireLFunction.lean, lines 54–68](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/EntireLFunction.lean#L54-L68)
by Luke Sernau and collaborators, under [Apache-2.0](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/LICENSE).
The [Omega source extractor](sources/) lists the other line ranges and
the checks for malformed input. A single digest-checked extraction supplies
the character identity, transform and reference proof in each process.

## Check

After preparing the [parent check](../), run from the repository root.

```sh
(cd .out/upstream/mathlib4 && lake exe cache get Mathlib.NumberTheory.LSeries.PrimesInAP Mathlib.NumberTheory.LegendreSymbol.Basic)
python -B landmarks/riemann/criterion/characters/check.py
```

The Lean module returned by `characters.check.challenge(transport)` takes
the translated `twist.omg` declarations as its argument and includes the
original definitions through `New.primeRemainder`.
The extra cached Mathlib imports replace the parent check’s inline excerpts.
Run this module independently to avoid defining those names twice.
[Controls.lean](Controls.lean) checks the compiled proof dependencies and
constructs principal twists for $d=2,q=1$ and $q=d$. The Python checker
round-trips the proof applications, checks both Omega programs, mutates five
proof steps and checks the Lean axiom reports.

## Compare

To compare both proofs at $s=1$, also check the
[upstream Laplace transform formula](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeError.lean#L291-L328)
for $\operatorname{Re}s>2$. This needs some more cached Mathlib modules.

```sh
(cd .out/upstream/mathlib4 && lake exe cache get Mathlib.Probability.Moments.ComplexMGF Mathlib.NumberTheory.LSeries.SumCoeff Mathlib.Analysis.SpecialFunctions.Complex.Analytic Mathlib.MeasureTheory.Integral.IntegralEqImproper Mathlib.MeasureTheory.Function.Floor)
report=$(mktemp)
LEAN_NUM_THREADS=1 python -B landmarks/riemann/criterion/characters/comparison.py > "$report"
cmp "$report" landmarks/riemann/criterion/characters/comparison.json
```

Both proofs compile in the same Lean file, with identical endpoint types
and the same proof of the weighted L-series identity. The reference uses
the pinned proof of `ofReal_re_logDerivMean_one` unchanged inside
`New.Reference`. Its transform and all local predecessors are also proved.
The direct proof uses `New.analyticAt_logDerivMean_of_one_le_re` for
continuity and takes a right limit. Each endpoint and the transform use
only `propext`, `Classical.choice` and `Quot.sound`.

The [compiled dependency walker](../../../../tools/dependencies/) follows
references from types and bodies within the file. It counts distinct
subexpressions separately in each declaration's type and body. The table
excludes imported Mathlib and Lean declarations, counts each shared local
declaration once per proof and includes the endpoint itself.

| Proof of reality at 1 | Endpoint body nodes | Local declarations | Local type nodes | Local body nodes |
| --- | ---: | ---: | ---: | ---: |
| Upstream via Laplace transform | 2,259 | 54 | 4,498 | 36,357 |
| Direct right limit | 1,679 | 32 | 2,525 | 15,862 |

The two endpoints have equal 61-node types. They share 31 declarations.
The only additional declaration in the direct proof is the endpoint itself.
Its compiled dependencies exclude `New.integral_primeRemainder`,
`New.LSeries_lambdaKResidueClass` (partial summation),
`New.abs_lambdaKSum_exp_le`, `New.integrableOn_laplace_of_abs_le` and
`New.laplace_pow`. Both proofs use the weighted L-series identity, including
the translated Omega algebra.

These counts measure the theorem that $G_q(1)$ is real. The wider
zero-criterion argument still uses the transform independently.
`characters.comparison.integral(transport)` provides the checked transform
and the direct proof together for that application. The comparison checks
the source hash, revisions, counts and exclusive dependencies against the
recorded JSON.


### Counting both conclusions

When the caller also needs the transform, take the union of the two
dependency sets for each version. The [recorded comparison](comparison.json)
counts the shared L-series identity once.

| Reality at 1 and the integral formula | Local declarations | Type nodes | Body nodes |
| --- | ---: | ---: | ---: |
| Reference | 54 | 4,498 | 36,357 |
| Direct | 53 | 4,480 | 35,756 |

This saves 601 body nodes (1.65%) for the pair. The larger saving for
the isolated theorem comes mainly from avoiding work that its caller
still needs. The combined comparison also excludes imports.
