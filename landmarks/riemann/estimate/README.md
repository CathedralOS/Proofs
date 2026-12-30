# From integer to real arguments

[Estimate.lean](Estimate.lean) proves the [one-sided estimate](../criterion/)
from two open bounds on the same prime remainder. [premises.py](premises.py)
extracts both headers and the [parameter structure](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/FieldsAndPlaces.lean#L64-L80)
from the pinned upstream sources.

1. [Integer estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L125-L128).
   For each admissible modulus and prime, and $0<δ<1/100$, eventually
   $R(n)≤C n^t$ on the naturals, with $C=64φ(q)+3$ and $t=-1/2+6δ$.
2. [Floor error](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean#L159-L160).
   For every prime and positive modulus, $R(y)-R(⌊y⌋)≤26/y$ when $y≥2$.

For any $ε>0$, choose $0<δ<\min(1/100,ε/7)$. Lean checks the even-modulus
congruence, the floor inequality $⌊y⌋^t≤2y^t$ and the eventual absorption
$2C+26≤y^δ$. The [Omega term](estimate.omg) combines the scaled estimates
using monotonicity and transitivity. This yields, eventually,
$R(y)≤(2C+26)y^t≤y^{δ+t}≤y^{-1/2+ε}$.

With the [criterion prerequisites](../criterion/README.md#reproduce), run
`python -B landmarks/riemann/estimate/check.py` from the Proofs root.
The checker verifies both translation directions. Omega must refuse two
missing multiplications and the wrong bound. A proof of monotonicity alone
checks in both languages but fails the Lean challenge. The translated term
is axiom-free. The concrete implication reports `propext`, `Classical.choice`
and `Quot.sound`. Real analysis and arithmetic still run in Lean.
