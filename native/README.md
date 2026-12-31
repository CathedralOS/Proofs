# Native Omega Mathematical Corpus (`native/`)

Lean-free formalizations in modern Omega tracking `CathedralOS/Omega` `main`
(pinned in [`omega-revision`](omega-revision)).

Legacy Lean-spliced proofs under `landmarks/`, `mathematics/`, and `receiver/`
remain untouched and keep their historical pin at the repository root so all
legacy correspondence tests stay green while new native formalizations develop
without legacy baggage.

## Layout

- `mathematics/foundation/logic.omg`: Constructive predicative logic (`Empty`,
  `Both`, `Either`, `True`, `False`, `Not`, `And`, `Or`, `identity_proof`,
  `compose_implication`, `contrapositive`, `double_negation_intro`), explicit
  classical hypothesis interfaces (`ExcludedMiddle`, `DoubleNegationElim`), and
  machine-level `Identity` reflexivity/symmetry/transitivity.
- `mathematics/algebra/structures.omg`: Algebraic trait hierarchy (`Monoid`,
  `Group`, `AbelianGroup`, `CommutativeRing`, `Field`) and 11 kernel-checked
  abstract algebraic theorems (`monoid_identity_unique`, `group_left_cancel`,
  `group_right_cancel`, `group_inverse_unique`, `group_inverse_involutive`,
  `group_inverse_combine`, `ring_add_left_cancel`, `ring_mul_zero_right`,
  `ring_mul_zero_left`, `ring_mul_neg_right`, `ring_neg_mul_neg`).
- `mathematics/algebra/ordered.omg`: Ordered algebraic lemmas (`order_trans`,
  `reflect_lt_half_to_gt_half`, `reflect_pos_to_lt_one`, `strict_order_squeeze`,
  `cancel_two_sided_main_amount`).
- `mathematics/combinatorics/finite_lists.omg`: Polymorphic `Items<Element>`,
  `fold`, `map`, `append`, `finite_product`, `finite_sum`, and 5 dependent
  structural induction proofs (`fold_invariant`, `finite_product_nonzero`,
  `finite_sum_nonneg`, `finite_sum_mono`, `fold_homomorphism`).
- `mathematics/numbers/real_embed.omg`: Exact real constants (`zero`, `one`,
  `two`) and natural-number embedding (`of_nat`) over
  `{omega}/language/core/math/real.omg`'s Cauchy set-quotient `Real`.
- `mathematics/numbers/complex.omg`: Exact `Complex { re: Real, im: Real }`
  arithmetic (`add`, `negate`, `subtract`, `multiply`, `conjugate`, `norm_sq`)
  and projection lemmas.
- `riemann/statements.omg`: Native Omega statements of RH and GRH
  (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`,
  `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`) and verified
  top-down reductions (`primitive_zeros_of_dirichlet_zeros`,
  `dirichlet_zeros_of_primitive_half_strip`,
  `riemann_zeta_zeros_of_dirichlet`).
- `riemann/reduction.omg`: Deeper GRH/RH reduction spine discharging
  `primitive_nonvanishing`, `descent_preserves_zero`, `reflect_gt_half`,
  `reflect_lt_one`, and `real_squeeze_half` into finite Euler-factor products,
  ordered reflection/squeeze, `StarInequality` (Theorems A/B/C),
  `OneSidedPrimeRemainderBound`, and `zero_criterion`.
- `poincare/statements.omg`: Native Omega statements of 3D Poincaré
  (`HomotopySpherePoincare3`, `TopologicalPoincare3`, `SmoothPoincare3`) and
  verified top-down reductions (`homotopy_sphere_of_topological_poincare`,
  `topological_poincare_of_smooth_and_smoothing`,
  `smooth_poincare_of_controlled_extinction`).
- `poincare/reduction.omg`: Deeper 3D Poincaré reduction spine discharging
  `ricci_flow_extinction` via finite surgery-event induction
  (`controlled_extinction_of_surgery_history`,
  `homotopy_poincare_of_surgery_and_smoothing`).
- `ledger.json`: Machine-audited open-assumption ledger for `riemann/` and
  `poincare/`.
- `check.py`: Runs `omega --check --verify` on every module, runs refusal
  (negative) controls across every layer, and audits `ledger.json`.

## Running Checks

```bash
python3 native/check.py --omega /path/to/omega
```
