# Cancelling the main amount

[The combined proof](short/) derives the short-vector span from
full-space generators and estimates for the lift and projection.
It uses [finite places](places/), [individual height estimates](places/ratios/)
and the [full source dimension](dimension/) to reach coefficient 10.
[A lower threshold](threshold/) gives 5.00001 under the same hypotheses.
[A weighted projection](weighted/) gives 3.00001 on those inputs.
The [replay](short/#replay) checks the intermediate comparisons as well.
With [Hecke data](places/hecke/), the [adaptive bound](adaptive/) reaches
$2+10^{-50}$. The [translation route](ramification/points/) derives the
coordinate and dimension hypotheses from a free scalar action.
[The source criterion](ramification/symmetric/) constructs that action
and the coefficient representation. See the [remaining estimates](ramification/#remaining-estimates).

[Comparison.lean](Comparison.lean) proves the projected
[main inequality][main] from the finite-dimensional hypotheses in
[Forms.lean](Forms.lean). For $L=\log b≥45$ it gives a stronger conclusion

$$m\,\mathrm{rem} ≤ 45faL^4 ≤ faL^5.$$

The new right side is $45/L$ times the pinned bound, or $45/128$ at
$L=128$. The calculation concerns the error bound. It does not measure
proof term size.

[A second route](spread/) derives the selection bound from a finite
unitary action with explicit moment estimates and restricted coordinates.
It replaces the factor 5 in the translate budget with 2. A [sharper choice of the
number of translates](spread/rounding/) gives
$m\,\mathrm{rem} ≤ 20faL^4$ for the same rank threshold. Both proofs
need the short, index and long-form bounds. Realizing the action and its
estimates for the number-field data remains open.

[Stabilizers](stabilizers/) reduce the second moment to local mass
estimates. [Near-isometry](isometry/) constructs the commuting projection
used there and derives its error bound from two local factors. The
[combined theorem](../criterion/Projectors.lean) applies both steps
to the same system of forms.

## Assumptions and interpretation

For the **same** projected data $D$ and admissibility predicate $A$ used
in the [integer estimate](../estimate/), `Inequality.Bounds A` requires
a system of maps from $\mathbb C^s$ to $\mathbb C^t$, an integral subset,
a lift with a positive semidefinite Gram matrix, local index witnesses
and a nonnegative main amount $M$. Write $E=faL^3$, $r=m\,\mathrm{rem}$.

| Input | Precise role |
| --- | --- |
| [Short forms][size] | The integral vectors whose translated lifts have squared norm at most $\exp(M-r+LE)$ under every automorphism span the source. |
| [Enough forms][enough] | $t>0$. Some finite set $U$ of translates satisfies $\lvert U\rvert s≤5t\log(1+2b^2)$ and its images span at least $(1-4/b^2)t$ dimensions. |
| [Index][index] | Any finite family from one translated integral subset has logarithmic index at most $2sE$. |
| [Long forms][long] | For an independent family of the required size with log squared covolume at most $c$ and index at most $δ$, one has $t(M-3LE)≤c+2δ$. |

Number-field realization remains open. The coordinates are ordinary
complex vector spaces in chosen bases. The comparison uses their actual
linear maps, dimensions, determinants and prime-indexed budgets.
The [local matrix condition][places] is represented by a predicate
`carries` with empty-family and block-sum rules. [Local matrices](divisibility/)
supply both rules and reduce the single-translate estimate to bounds on
the original source and a scalar normalization. Realizing these objects
for the specific number fields and lattices remains open.

[Determinant heights](covolume/) now supply the long-form inequality
from explicit local and archimedean conditions on this same system.
The stronger estimate saves one loss term before the comparison.

## Derivation

1. Select a basis from the union of the translated short sets.
   Its size $n$ satisfies $(1-4/b^2)t≤n≤t$.
2. [Gram.lean](Gram.lean) bounds the determinant from the **trace**.
   For each nonnegative eigenvalue $x$, use $x≤\exp(h+x/e^h-1)$.
   Multiply and use $\sum x≤ne^h$ with $h=M-r+LE$. This also covers
   singular matrices and avoids the [Fischer inequality step][fischer].
3. [Index.lean](Index.lean) partitions the family by translate and adds
   the local witnesses. Summing over every finite set of primes gives
   $δ≤2\lvert U\rvert sE≤10t\log(1+2b^2)E$.
4. Lean rearranges the long-form inequality with $B=M+LE$ and
   $C=4LE+20\log(1+2b^2)E$ to $tB+nr≤nB+tC$.
   [Omega](cancel.omg) uses $B≥0$ to replace $nB$ by $tB$, cancels
   $tB$, scales the error by the retained fraction, and cancels $n>0$.

Since $b=e^L≥46$, at least $499/500$ of the target dimension is retained.
Also $\log(1+2b^2)≤2L+2$, so
$C≤(44L+40)E≤(499/500)45LE$. Lean proves that 44 cannot replace 45
in this last budget for the same fraction. For a negative $B$ the
comparison can fail even with $n=499$ and $t=500$.

`Inequality.existsLarge` keeps all witnesses of the pinned eventual
existence statement after imposing $L≥45$, since $x^ε≤L$ and $ε>0$.
`Inequality.star` uses this strengthened predicate in `Estimate.Star`.

## Reproduce

With the [criterion prerequisites](../criterion/README.md#reproduce)
and the cached Mathlib module `Mathlib.Analysis.Matrix.PosDef`, run
`python -B landmarks/riemann/inequality/check.py`. The checker verifies
both translation directions. Four mutations change the available sign,
share and division evidence. A valid proof that $n≤t$ alone must fail
the Lean challenge. The transported cancellation lemma is axiom-free.
The two concrete implications use `propext`, `Classical.choice` and
`Quot.sound`.

[main]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L169
[size]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L254-L257
[enough]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L448-L453
[index]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L373-L379
[long]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L214-L217
[places]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L159-L165
[fischer]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/MinorProducts.lean#L244-L292

## Measuring the Gram argument

[compare.py](compare.py) checks two proofs of the same pinned
[`norm_det_formGram_le` statement][gram]. Both use the same form matrix and
proof of positive semidefiniteness. The common matrix expansion names
`Matrix.mul_apply` and unfolds `Function.swap` explicitly under these imports.

| Local dependency closure | Declarations | Type nodes | Body nodes |
| --- | ---: | ---: | ---: |
| Pinned Fischer and Hadamard argument | 13 | 1,384 | 8,792 |
| Uniform trace bound | 5 | 390 | 4,822 |

The trace argument uses **45.2% fewer local body nodes**. This includes
both proofs' shared declarations and stops at imported constants. The
count excludes the cost of Mathlib's spectral theorem. It does not show
a reduction in the full transitive proof or in the entire GRH argument.
[gram.json](gram.json) records the source hash and revisions.

To reproduce the comparison, cache `Mathlib.Analysis.CStarAlgebra.Matrix`,
`Mathlib.Analysis.Complex.Polynomial.Basic` and
`Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs` in the same pinned checkout.
From the Proofs root run

```sh
python -B landmarks/riemann/inequality/compare.py | cmp - landmarks/riemann/inequality/gram.json
```

[gram]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/GramDeterminant.lean#L113-L124
