# Constructing the scales and level primes

[The level construction](residues/) counts the primes dividing the
chosen factor of the level prime and constructs their quotient fields.
[Norm-one reduction](units/) identifies the residue-unit product and
constructs integral representatives modulo the level prime.
[Global lifts](fractions/) realize each residue by a fraction of norm one
with a denominator invertible modulo the level.
[Finite adeles](finite/) identify the principal congruence with reduction
at the chosen auxiliary primes.
[Clearing denominators](clearing/) makes each finite family of adeles integral.
[Integral quotients](quotients/) compute the size for every nonzero
integral modulus, retaining prime powers.
[Conjugate transposes](adjoint/) preserve image sizes over these quotients.
[Bounds on conjugates](height/) give finite sets of integral entries
and a common denominator for any finite family.
[Supported scalars](scalars/) insert the global fractions at precisely
the places over the level prime.
[Conjugation](conjugation/) acts on places and coordinates and preserves
both the integral adeles and the supported norm-one scalars.

[Construction.lean](Construction.lean) proves
`Construction.available C : Estimate.Existence (Construction.Support C)`.
It supplies the [pinned numerical projection](../estimate/scales.py)
for every fixed bound $c$ and positive number $h$ of classes, both allowed
to depend on the parameters. There is no hypothesis of eventual availability.

For $0<ε<1/100$, set $W=x^{ε/6}$. For every sufficiently large integer $x$ the
same record supplies all of the following.

* $x₁=⌊e^W⌋$ and the least multiple $b$ of $q₁x₁$ greater than $e^{x^ε}$.
  The proof keeps $W-1≤\log x₁$ and $x^ε≤L=\log b≤x^ε+1$.
* The least power $m$ of 2 at least $√x$, the least power $r$ of 3 at least
  $x^5$, and $s$ with $2^s=m^{22}$.
* A set $T$ of units modulo $q₁$ mapping to $-1$ modulo $q₀$, with the
  pinned sparsity condition and $\mathrm{towerDeg}(s)≤|T|L$. Its cardinality
  is exactly `countB`. The same set determines every weight.
* For every $1≤R≤q₁d$ and every assignment of primes to $h$ classes, two
  distinct primes $p,q$ in one class in $[b^{10},b^{11}]$ and a prime $N$
  satisfying the prescribed log-level bounds with $R$ in the root discriminant
  position. All three are 1 modulo $q₂^2$. Lean also proves $N=a^2+b'^2$.

[Omega](windows.omg) proves the step identifying consecutive left endpoints
and the strict separation of two closed windows. [Levels.lean](Levels.lean)
applies the translated proofs to $[10L+2iW,10L+2iW+W]$. The pinned analytic
argument finds a prime in each of $h+1$ windows. Separation makes these
primes distinct, so two must have the same class. Width equal to step
would allow overlapping endpoints, as [Controls.lean](Controls.lean) checks.

## Reproduce

Use the [weighted PNT prerequisites](../tauberian/PNT.md#reproduce), then run
from the Proofs root

```sh
(cd .out/upstream/mathlib4 && lake exe cache get \
  Mathlib.Combinatorics.Additive.AP.Three.Behrend Mathlib.RingTheory.ZMod.UnitsCyclic \
  Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Tactic.Bound \
  Mathlib.NumberTheory.SumTwoSquares Mathlib.Data.Fintype.Pigeonhole \
  Mathlib.NumberTheory.Chebyshev Mathlib.NumberTheory.Multiplicity \
  Mathlib.Dynamics.Newton Mathlib.Analysis.Real.Pi.Bounds)
python -B landmarks/riemann/construction/check.py
```

The checker runs both directions of the restricted translation and tests
three substitutions of evidence. The 4.36 run reached 156 local declarations
through the proof bodies from `Construction.existence`, including both
translated proofs, the analytic prime windows, the rank choices and the
Behrend construction. This count excludes imported dependencies such as
Mathlib and the weighted PNT background. The transported terms are
axiom-free. The concrete results use only `propext`, `Classical.choice` and
`Quot.sound`.

## Source boundary

[replay.py](replay.py) reads Git blobs at the [pinned grh-lean revision][grh].
It uses `Lib/Analytic/Primes.lean` lines 30–453, the finite group definitions
from `FieldsAndPlaces.lean`, the order lemma from
`ImaginaryQuadraticField.lean`, and the sparsity and level definitions
from `AdmissibleData.lean`. The [availability proof][existence] supplies
lines 57–270, 287–304, 319–331, 368–506, 533–543, 621–727, 827–869 and 874.
The adaptations to Lean 4.36 make inference arguments explicit and update
lemma names. The place group is modeled by its finite unit coordinates.
The numerical construction leaves the field, its ideal classes and the
identification of places with these units open.

[grh]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
[existence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/Existence.lean

## From places to counts

[Projecting the full record](record/) preserves the exact prime sum,
weights and place counts. That check explicitly assumes the ring and ideal
data needed for the field interpretation. Use
`python -B landmarks/riemann/construction/check_projection.py` to run it,
or add `--systems` with the [criterion prerequisites](../criterion/#reproduce)
to check both conditional routes to the five endpoints.
