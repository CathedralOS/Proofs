# Counting translates with a weighted projection

[Projection.weighted](Weighted.lean) improves the conditional estimate to

$$m\,\mathrm{totalRemainder}\le 3.00001\,fa(\log b)^4.$$

[Criterion.fromWeighted](Weighted.lean) has the same hypotheses and five
conclusions as [Criterion.fromThreshold](../threshold/Tuned.lean), which
used 5.00001. In particular the [arithmetic construction](../short/FromChain.lean)
is still required. The change is how many translates we pay for.

## Test two projections together

Write $s$ for the full source dimension, $V$ for the projected target
of dimension $t$ and $W\subseteq V$ for the part already covered.
Let $\alpha=\dim(W)/t$ and $\varepsilon=1/(8b^2)$. For the unitary action
$\rho$ of the finite group $G$ and the map $A$ of the
[second moment hypothesis](../spread/Witness.lean), put

$$X=\frac{1}{|G|s}\sum_{g\in G}(\rho_g A)(\rho_g A)^*.$$

Near-isometry gives $\langle P_V,X\rangle\ge 1-\varepsilon$. The
second moment gives $t\lVert X\rVert^2\le 1+\varepsilon$. Here the
inner product is the real part of the Hilbert–Schmidt inner product.

Applying Cauchy–Schwarz to $P_W$ alone bounds the mean energy on $W$
by $\sqrt{\alpha(1+\varepsilon)}$. Near full coverage this only recovers
about half the remaining dimension per unit of translation cost.
Instead test $P_W+kP_V$. The [cross term](Energy.lean) is exactly
$\dim W$ because $P_V P_W=P_W$. Hence

$$\big(\langle P_W,X\rangle+k\langle P_V,X\rangle\big)^2
  \le (k^2+(2k+1)\alpha)(1+\varepsilon).$$

Take the tangent bound $z\le(z^2+(k+1)^2)/(2(k+1))$ on the left
and subtract the lower bound for the full projection. With $k=499999$
the result is

$$\langle P_W,X\rangle\le
  \alpha+10^{-6}(1-\alpha)+749999\varepsilon.$$

The [preimage argument](Preimage.lean) selects one translate at or below
the mean. Near-isometry on its preimage costs one more $\varepsilon$.
The Lean proof works with unnormalized sums throughout.

## Spend the original accuracy only once

Keep the [earlier stopping point](../threshold/) $H=L/2+\log x_1+2$,
where $L=\log b$. Set $B=\exp H$. The moment estimate still uses $b$.
This matters because $10^6 B^2\le b^2$ absorbs both the weighted error
and the dimension lost in restricting the source.

The [adjusted deficit](Deficit.lean) $t-\dim W-t/B^2$ contracts by
a factor of at most $1-a$, where $a=0.999999s/t$. If the deficit is
already nonpositive, keep the current family. The
[Omega induction](reach.omg) carries the budget through each step,
using natural number induction supplied by [Lean](Reach.lean).
[Round up](Family.lean) to $\lceil 2H/a\rceil$ steps. Starting at the
zero subspace shows $a\le 2$, so the resulting family $U$ satisfies

$$|U|s\le 1.000002\,t(2H+2),\qquad
\dim\Big(\sum_{g\in U}\mathrm{im}\,A_g\Big)\ge(1-4/B^2)t.$$

The [remaining calculation](AllowanceWeighted.lean) keeps the previous
short-vector, height and completion costs. In units of $faL^3$ the
budget including a unit of reserve is $L+7+2\cdot1.000002(2H+2)$.
The scale inequalities put this below $3.00001 L$.

## Replay

Run the [combined check](../short/#replay). It reproduces the
[artifact hashes](artifacts.sha256) with the package directory named
`reach`. Omega rejects a step given positivity of the next budget instead
of the current one. The receiver exports two definitions from the
3,001-byte Psi file. [Reach.lean](Reach.lean) checks both types and
proof bodies against independent Lean terms.

[ChainChecks](../short/ChainChecks.lean) compares the endpoint types,
checks the allowed axioms, requires both new saved definitions on the
proof path and excludes the old unweighted projection estimate. The
final counterexample shows why the earlier Cauchy–Schwarz estimate alone
cannot imply the new bound.

## Proof costs

These [totals](transitive.json) include compiled imports. They count
each declaration once within each argument and include nodes in the
types. The [local inventory](../short/#local-proof-costs) counts the
part of each argument compiled in the replay.

| Same conditional theorem | Local nodes | All declarations | All nodes |
| --- | ---: | ---: | ---: |
| Coefficient 10 | 1,455,102 | 86,933 | 31,639,384 |
| Coefficient 5.00001 | 1,468,656 | 86,942 | 31,652,938 |
| Coefficient 3.00001 | 1,464,447 | 86,937 | 31,649,335 |

The last two share 86,905 declarations and use only `propext`,
`Classical.choice` and `Quot.sound`. The weighted argument saves 4,209
local nodes and 3,603 overall compared with the earlier stopping point.
It still uses 9,951 more nodes than the coefficient-10 argument. All
three exclude proofs of the remaining hypotheses.

A first version used the old unweighted selection theorem just to prove
that the target was nonzero. This kept the whole earlier estimate reachable
and cost 31,713,239 nodes. [Family.lean](Family.lean) now proves positivity
directly. If the target vanishes, the projection is zero, contradicting
near-isometry on the full source.

After the [previous comparison](../threshold/#full-dependency-cost),
reuse its compiled Lean walker, environment and replay directory.

```sh
"$work/dependencies" "$work/run" ChainChecks --compare \
  Criterion.fromThreshold Criterion.fromWeighted > "$work/weighted.json"
cmp "$work/weighted.json" landmarks/riemann/inequality/weighted/transitive.json
```
