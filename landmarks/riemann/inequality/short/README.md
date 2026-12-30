# Short vectors from the full source

[Criterion.fromChain](FromChain.lean) derives the five conditional Riemann
and Dirichlet conclusions with the [coefficient-10 bound](../dimension/).
It uses the same source inclusion for selection and short vectors, and
the same prime exponents for the index and archimedean estimates.

The [pinned short-vector proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean#L112-L286)
starts from generators of a larger space. The earlier [local argument](../places/ratios/)
took spanning of the normalized short vectors as a hypothesis. This
version derives that span, with explicit assumptions on the larger
space, the lift and the projection. It also identifies the dimension
charged by the local matrices with the dimension of the full space.
[Cyclic coordinates](../ramification/) suffice to derive the image
equality and the dimension bound for this restriction.

## Argument

Write $L=\log b\ge45$, $e=faL^3$ and $G=\sum_\ell g_\ell\log\ell$ on the
support of the normalizing scalar. Let $M$ be the main term and $R$ the
scaled remainder.

1. [Restrict the generators](Restriction.lean). Each difference $1-z$
   preserves the lattice and increases squared size by at most a factor
   of four. Apply the ordered product of $k$ differences to integral
   generators of squared size at most $\exp(e)/4^k$. Its image spans
   the restricted space. The actions need not commute.
2. [Bound the normalization](Scalar.lean). For the prime error $u_\ell$,
   use the integer exponent $-\lfloor g_\ell-u_\ell\rfloor$. The index
   budget pays $e$ for the errors. The floors cost at most one
   $\log\ell$ each. The resulting rational scalar $c$ satisfies
   $\|\sigma(c)\|\le\exp(-G+e+b)$ at every complex automorphism.
3. [Pay for rounding](Scale.lean). The support lies below $x_1$ except
   possibly for the level $N$. A congruence for the first principal
   prime bounds the discriminant and gives
   $\log N\le34mL+\sqrt L$. The scale hypotheses then give
   $\sum_\ell\log\ell\le b$ and $x^{99}+4e+2b\le Le$.
4. [Combine the estimates](Projection.lean). The chain and projection
   bounds give a raw squared size at most
   $\exp(x^{99}+M-R+2G+2e)$. [Omega](normalize.omg) pays the scalar
   twice. The gains cancel, leaving a bound of $\exp(M-R+Le)$.
   [Lean](Normalize.lean) matches the types and bodies of both recovered
   definitions against independently elaborated proofs.

## What remains open

[Inputs](FromChain.lean) still requires an action and its moment estimates,
a lattice with small generators, stable translations whose differences
have the specified range, and the local divisibility and prime support
data. The estimates for the composite lift and projection, the auxiliary
vectors, pairing and individual [twist factors](../places/ratios/) are
also inputs. No arithmetic realization of all this data is supplied.

## Replay

Run the [saved covolume check](../covolume/#reproduce) and set `evidence`
to its printed `receiver/target/analytic-…` directory. The
[replay driver](../Replay.lean) uses its compiled Lean imports. It checks
the 16 parent source digests and the covolume report. Those checks alone
cannot authenticate arbitrary compiled imports. Use the preceding replay
to generate them locally.

From the Proofs root, with the pinned tools and a fresh output path

```sh
(cd .out/upstream/mathlib4 && lake exe cache get Mathlib.NumberTheory.Padics.Complex)
work=$(mktemp -d .out/chain.XXXXXXXX)
lean -j1 --run landmarks/riemann/inequality/Replay.lean "$evidence" "$work/run"
```

The driver builds the coefficient comparisons, finite places, individual
ratio bounds and short-vector proof. It verifies all four additional
Psi modules and their exported terms, including the [3,422-byte
normalization module](artifacts.sha256). Omega rejects a proof using
positivity at the wrong exponent. [ChainChecks](ChainChecks.lean) also
checks a counterexample to paying the scalar only once, the exact
conditional statement, compiled dependencies and the allowed axiom set.

## Local proof costs

The [generated inventory](../../criterion/reports/chain.json) follows
compiled bodies to count saved Omega definitions. For local declarations
and node counts it also follows types, constructors and recursor rules.
A shared expression counts once per type, value or rule, as in the
[independent closure tool](../../../../tools/dependencies/Closure.lean).
The walk checks the earlier inventory of 1,346 local declarations and
43 saved terms before accepting the later routes.

| Conditional theorem | Saved Omega | Local declarations | Type nodes | Body nodes |
| --- | ---: | ---: | ---: | ---: |
| fromCovolume | 43 | 1,346 | 168,880 | 1,198,639 |
| fromSharpRemainder | 44 | 1,312 | 162,702 | 1,190,269 |
| fromMatchedDimension | 43 | 1,308 | 162,925 | 1,193,228 |
| fromRatios | 43 | 1,492 | 180,760 | 1,232,482 |
| fromChain | 45 | 1,488 | 181,816 | 1,273,286 |
| fromThreshold | 45 | 1,497 | 184,151 | 1,284,505 |
| fromWeighted | 47 | 1,487 | 181,411 | 1,283,036 |

The first two rows have identical hypotheses and conclusions. The second
uses 14,548 fewer local nodes across types and bodies, a reduction of
1.06%. The final three also have identical statements. The earlier stopping
point costs 13,554 extra local nodes, an increase of 0.93%. The weighted
projection then saves 4,209 local nodes relative to that stopping point.
These measurements exclude Mathlib, the open arithmetic inputs and other
external dependencies. A comparison with a complete proof would require
those costs too.

The [threshold](../threshold/#full-dependency-cost) and [weighted](../weighted/#proof-costs)
comparisons include all compiled imports.
