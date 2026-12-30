# From integer to real arguments

[Estimate.lean](Estimate.lean) proves the [one-sided estimate](../criterion/)
from two bounds on the same prime remainder. The integer bound
depends on [three inputs](#deriving-the-integer-bound). The
[weighted prime number theorem](../tauberian/PNT.md) is proved. The
[scale construction](../construction/) supplies projected data. The
[main inequality](../inequality/) follows from four outstanding bounds on
one system of forms for those data.

The [Omega extractor](sources/) recovers the following two headers and the [parameter structure](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/FieldsAndPlaces.lean#L64-L80)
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

## Closing the floor bound

Run `python -B landmarks/riemann/estimate/floor.py` with the same prerequisites.
[Floor.lean](Floor.lean) proves a stronger one-sided bound $6/y$ for $y≥1$,
then derives the pinned $26/y$ result without additional hypotheses.

Let $n=⌊y⌋$ and $W=∑_{i=1}^n λ_K(i)$ for the specified residue class.
The constant and zeroth moment cancel. Lean checks

$$y(R(y)-R(n)) = (W/n)(y-n) - y(\log y - \log n)/φ(q).$$

To bound $W/n$, count multiples of each divisor in $\log(n!)$.
For $m=⌊n/2⌋$ and $k=n-m$, this gives
$ψ(n)-ψ(k)≤\log\binom{n}{m}≤n$ where $ψ(n)=∑_{i=1}^n Λ(i)$.
Induction gives $ψ(n)≤3n$. The character and residue restriction give
$λ_K(i)≤2Λ(i)$, hence $W/n≤6$.

[Omega](floor.omg) drops the nonnegative logarithmic cost and uses
$0≤y-n≤1$ to bound the product, first by $6(y-n)$ and then by $6$.
This order avoids a sign assumption on $W$. The checker swaps the floor
inequalities and substitutes the wrong proof for the logarithmic cost.
Omega rejects all three. Lean also rejects a valid proof of the average
bound alone at the scaled difference.

## Deriving the integer bound

Run `python -B landmarks/riemann/estimate/premises.py --scales` to inspect the premises
and `python -B landmarks/riemann/estimate/integer.py` to check the proof.
[Integer.lean](Integer.lean) derives `New.IntegerEstimate` from three inputs.

* [Weighted PNT](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeNumberTheorem.lean#L217-L218)
  bounds the absolute remainder by $1/(\log y)^B$ eventually for every
  natural $B$, odd prime $d$ and positive modulus coprime to $d$.
* [Existence](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean#L898-L906)
  supplies admissible numerical data for every sufficiently large integer $x$.
* [The main inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L88)
  bounds $m$ times the total remainder by $fa(\log b)^5$ on the same data.

The first statement is extracted verbatim up to binders. The other two are
numerical projections. [Omega](sources/main.omg) keeps the integer witnesses,
rank conditions and scale inequalities. It replaces the sets of places by
counts, uses $f=φ(q)\#Φ_a$ and defines the total remainder by
[its expanded formula](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean#L177-L180).
The proof works for any common admissibility predicate. Connecting that
predicate and the projected identities to the full number-field construction
still requires a proof.

Lean derives $d≠2$ and coprimality from the parameter conditions. Taking
$B≥24/ε$ gives both error bounds $|R_q(x₁)|,|R_1(x₁)|≤x^{-2}$ once
$\log x₁≥x^{ε/12}$. One [Omega proof](integer.omg) controls a weighted sum
twice. First replace the signed correction $-R_1(x₁)$ by its absolute value,
then increase its weight from $\#Φ_a/\#Φ_b$ to $\log b$. Next apply the
two error bounds and increase $\log b$ to $2x^ε$. Together with $m≥√x$,
this yields the coefficient $64φ(q)+3$ and exponent $-1/2+6ε$.

Omega rejects exchanging the errors or misusing either sign condition.
Lean rejects the unscaled bound and a main inequality on unrelated data.
