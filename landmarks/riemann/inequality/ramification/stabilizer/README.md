# Trivial stabilizers at principal level

[Criterion.fromPrincipal](FromPrincipal.lean) proves the five conditional
Riemann and Dirichlet statements with coefficient $2+10^{-50}$. It derives
two inputs of the [double-coset argument](../classes/) from congruences.
The rational stabilizer is trivial and the scalar reduction is surjective.

## Why the trace suffices

Put $d=r+1-m$, and let $π$ be the image of the chosen conjugate generator
for the two auxiliary primes, using the [chosen conjugate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/ChosenPlaces.lean#L62-L81). [PrincipalSize](PrincipalSize.lean) computes
$|σπ|^2$ as the product of those primes. For every complex embedding $σ$
and $\log b≥45$ this gives $|σπ|>2d$.

Suppose a rational matrix $M$ lies in a conjugate of the chosen level.

1. [TraceTest](TraceTest.lean) cycles the factors in the trace. Only the
   diagonal entries of the conjugate need to be congruent to one. If the
   ambient additive subgroup contracts into $(π)$, then
   $\operatorname{tr}(M)-d=πq$ for an algebraic integer $q$.
2. [Unitarity](UnitaryTrace.lean) gives $|σ(πq)|≤2d$. If $q≠0$, some
   conjugate has $|σq|≥1$. The [Omega argument](gap.omg) gives
   $|σπ|≤|σ(πq)|≤2d$, a contradiction.
3. Now the trace equals $d$. The squared Hilbert–Schmidt norm of $σM-I$
   is zero, so $M=I$. [Faithfulness](TrivialStabilizer.lean) gives the
   identity in the rational subgroup.

Compare the [pinned stabilizer proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/HeckeTower/HeckeData.lean#L944-L994).
[Sharpness](Sharpness.lean) checks the boundary case $M=-I$ in degree
one at scale two and a nonidentity shear of trace two in degree two.

## Remaining inputs

[ScalarLevel](ScalarLevel.lean) uses the [global fraction lifts](../../../construction/fractions/).
The scalar map into the ambient group must implement the local action at
$N$, land in the chosen level and commute with the smaller one. For
$z=a/b$ with good denominator it must land in the smaller level exactly
when $a-b∈(N)$. No lift or surjection is assumed.

[PrincipalInputs](FromPrincipal.lean) still requires that map, the
definite representation with contracting congruences, an identification
of the space of forms, and the [estimates](../classes/FromClasses.lean)
for the same restricted space. There is no unconditional RH or GRH result.

## Replay

Complete the [classes replay](../classes/#replay) and set `classes` to
its printed absolute evidence directory. Complete the
[fractions replay](../../../construction/fractions/#replay) in the same
environment, retaining the exported `LEAN_PATH`. From the Proofs root run

```sh
(cd .out/upstream/mathlib4 && lake build Mathlib.NumberTheory.NumberField.House \
  Mathlib.Analysis.CStarAlgebra.Matrix Mathlib.LinearAlgebra.Matrix.PosDef)
export LEAN_PATH="${classes:?classes evidence directory}:$LEAN_PATH"
lean --run landmarks/riemann/inequality/ramification/Replay.lean --stabilizer
```

The driver verifies [three hashes](artifacts.sha256), rejects a swap of
scale and quotient, compares [both types and bodies](ReceiveGap.lean)
and requires rejection of an extra application of `id`.
[PrincipalChecks](PrincipalChecks.lean) recomputes the prior inventory,
checks the body paths and axiom limits, and regenerates
[the report](../../../criterion/reports/principal.json). It counts 2,105
local declarations with 298,403 type nodes and 1,584,362 body nodes.
The 58 saved Omega definitions include four additions from the trace,
norm-one and fraction proofs. The surrounding Lean argument uses
`propext`, `Classical.choice` and `Quot.sound`.
