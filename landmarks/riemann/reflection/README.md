# Stay at the conductor

**Open premise.** For every primitive Dirichlet character of positive modulus,
its L-function has no zero with 1/2 < Re s < 1. Modulus one is included. This
is [PrimitiveBound](Primitive.lean). Proving it is the hard part.

The [upstream argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/ZeroSymmetry.lean)
establishes a stronger symmetry statement than we need. It reflects zeros
of an arbitrary character to zeros of its inverse, including characters
induced from smaller moduli. For our endpoint we only need the **real part**
of the zero. Changing the character while keeping the same point is enough.

For [zeta at modulus one](zeta/), the same saved Omega proof
uses the upstream statement on the full nontrivial zero set.

## Argument

Suppose χ has a zero at s with 0 < Re s < 1.

1. Pass once to the primitive character ψ inducing χ. The additional Euler
   factors are nonzero. Indeed, a vanishing factor forces ψ(p) = pˢ, which
   has absolute value greater than one, while |ψ(p)| ≤ 1.
2. Apply the premise to ψ at s. This gives Re s ≤ 1/2.
3. The gamma factor of ψ is nonzero in the strip. Complete its L-function,
   apply the primitive functional equation, and divide to get a zero of the
   L-function of ψ⁻¹ at 1 − s.
4. The inverse is also primitive. Apply the same premise to ψ⁻¹ at 1 − s.
   This gives 1 − Re s ≤ 1/2, forcing Re s = 1/2.

This skips the parity comparison between ψ and χ and the final return to
χ⁻¹. It also avoids a separate symmetry argument for ζ when combined with
the [modulus-one reduction](../FromStrip.lean). The stronger upstream
symmetry result may still be needed elsewhere.

See the [matched comparison](comparison.md) for the compiled proof sizes and measurement boundaries.

## What the check proves

[Omega](primitive.omg) composes the descent, completion, reflection,
division and two inequalities as explicit proof arguments.
[Lean](Primitive.lean) supplies their concrete mathematical proofs using
Mathlib, including nonvanishing of the extra factors. The analytic
lemmas still need native Omega proofs.

[Equivalence.lean](Equivalence.lean) checks both directions between the
primitive premise and the original half-plane statement, including its
pole exception. It also supplies the premise to the five-endpoint proof.
No direction can discharge the premise by circular reasoning.

With the [pinned upstream checkout](../README.md#reproduce), run from the root.

```sh
python -B landmarks/riemann/reflection/check.py
```

The runner translates both Omega files to Lean and back, checks the
originals and reconstructions with Omega and applies the translated terms
to the pinned statements. Omega must reject skipping descent or using the
original primitive zero in place of the reflected zero. Lean must reject
weakening the bound to 2/3. The translated reflection term uses no axioms.
The concrete proofs use `propext`, `Classical.choice` and `Quot.sound`.
