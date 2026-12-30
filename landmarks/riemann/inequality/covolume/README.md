# Lower bound for the covolume of a long family

[Long.lean](Long.lean) proves a conditional version of
[the pinned Theorem C](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L201-L248).
Take an independent family of size at least `(1 − 4/b²)t` in a target
of dimension `t`. Write `c` for its log Gram determinant bound, `δ` for
its index budget, `M` for the main term and `E = fa(log b)⁴` for the loss.
Under the [twist and height assumptions](Long.lean) it gives

$$t(M - 2E) \le c + 2\delta.$$

The pinned estimate has `3E` here. The [scale proof](Costs.lean) pays the
two charges of size `tb` together using `2b ≤ E`. The
[caller](../../criterion/Covolume.lean) weakens the result to the bound
required by the earlier stages. This improves the intermediate inequality.
That caller leaves the prime remainder bound unchanged. A [separate
route](../remainder/) retains the exact charges and improves the
coefficient from 20 to 18 on the same systems.

## Where to read the argument

1. Complete the family to a basis with auxiliary forms. If `m` more vectors
   are needed then `m ≤ 4t/b²`. [Completion.lean](Completion.lean) bounds
   the full Gram determinant at infinity. An automorphism of the complex
   numbers need not commute with complex conjugation. Use its conjugate on
   the left, and Cauchy–Schwarz for determinants to control the pairing.
2. For each finite place take the [two index matrices](../divisibility/)
   at that place and its conjugate. [Clearing.lean](Clearing.lean) extends
   them by a diagonal block for the auxiliary vectors. Integral entries
   imply an integral determinant. [Twists.lean](Twists.lean) uses both
   determinant lower bounds to charge at most twice the index.
3. Changing the form multiplies the Gram determinant by a volume ratio,
   independent of the basis by [Volume.lean](Volume.lean).
   [Omega](height.omg) combines the height of the scaled determinant,
   the inverse scale and that ratio. The [replay](../../criterion/covolume.py)
   requires a direct call to the saved proof in `Bounds.height`.
4. [Heights.lean](Heights.lean) proves that local costs plus the bound at
   infinity are nonnegative for a nonzero constant. Adding the completion
   cost and the ratio estimate now gives the claimed inequality.

## Why the product formula applies

The [finite norms](Formula.lean) are nonnegative multiplicative maps on
complex numbers. Each is normalized at its prime and is one on every
other prime. There is a place over each prime and the family is closed
under precomposition by complex field automorphisms.

[Orbit.lean](Orbit.lean) uses only the bound at infinity to deduce
algebraicity. A transcendental number can be sent to each of its integer
translates by extending an isomorphism of polynomial rings. Those
translates are unbounded. For an algebraic number, use its rational
field norm. It is a product of complex conjugates in the field-theoretic
sense. This same product works for every finite norm. Factoring the
numerator and denominator over all primes below a common cutoff proves
the rational inequality used in the [product formula](Heights.lean).

## Open arithmetic inputs

[The p-adic construction](../places/) supplies the family of normalized
places, conjugation and divisibility in their valuation rings. It specializes
the model by requiring integrality for every permitted twist. The arithmetic
bounds in that model remain open.

The argument uses the same local rings and source matrices as the
[divisibility stage](../../criterion/Divisibility.lean). It requires a
positive definite form fixed entrywise by the automorphisms, an injective
lift, normalized finite places including conjugate places, nonsingular
twisted forms and integral pairings. A spanning set of auxiliary vectors
must satisfy the shortness and scaled integrality conditions. The inverse
scale and determinant ratio still need the specified height estimates.
The arithmetic objects supplying these conditions remain to be constructed.

## Reproduce

Follow the [criterion prerequisites](../../criterion/#replay-every-translated-definition)
and prepare the extra Mathlib imports in the pinned Lean 4.36 checkout.

```sh
(cd .out/upstream/mathlib4 && lake build Mathlib.FieldTheory.IsAlgClosed.Classification \
  Mathlib.Analysis.Complex.Cardinality Mathlib.Data.Nat.Factorization.Basic \
  Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs \
  Mathlib.Analysis.CStarAlgebra.Matrix Mathlib.Analysis.Complex.Polynomial.Basic)
python -B landmarks/riemann/criterion/saved.py --covolume --check
```

[The Omega source builder](sources/) reads pinned excerpts for Fischer's
inequality, the determinant pairing, basis extension and extension of
embeddings. Their original authors and licenses are recorded in the
[criterion guide](../../criterion/). Lean recompiles these proofs with
the local arguments. The [statement check](../../criterion/CovolumeChallenge.lean)
fixes all five conclusions, the field cutoff, the arithmetic scales and
the improved intermediate coefficient.
