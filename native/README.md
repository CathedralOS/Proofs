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
- `mathematics/analysis/filters.omg`: Predicative `Exists` (`Strict<1>`),
  `ForAllGe`, and `atTop` filter calculus (`EventuallyAtTop`,
  `eventually_of_all`, `eventually_mono`, `eventually_combine2`,
  `eventually_combine3`).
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
- `mathematics/numbers/complex_ring.omg`: Kernel-checked algebraic proofs over
  any `CommutativeRing<R>` (`ring_neg_zero`, `ring_neg_add`,
  `ring_sub_zero_right`, `ring_one_sub_half`, `complex_reflect_re_involutive`,
  `complex_mul_comm_re`, `complex_mul_comm_im`, `complex_mul_one_re`,
  `complex_mul_one_im`, `complex_conjugate_mul_re`, `complex_conjugate_mul_im`,
  `complex_norm_sq_conjugate`).
- `mathematics/number_theory/divisibility.omg`: Concrete `Nat` divisibility
  laws (`divides_self`, `one_divides`, `divides_zero`, `divides_trans`,
  `divides_add`, `divides_mul_right`) and Dirichlet character primitivity
  theorems (`IsPrimitive`, `trivial_mod_one_is_primitive`,
  `conjugate_preserves_primitivity`).
- `mathematics/number_theory/euclidean.omg`: Concrete kernel-checked `Nat`
  Euclidean division reconstruction, exact-division divisibility, and Euclid's
  GCD step (`euclidean_division_reconstructs`, `euclidean_division_commuted`,
  `exact_division_divides`, `exact_division_divides_commuted`,
  `euclid_gcd_step`) directly over `{omega}/language/core/math/nat.omg`
  (unlocked by `CathedralOS/Omega#30604`).
- `mathematics/topology/spaces.omg`: General topology and 3D Poincaré building
  blocks (`retract_unique`, `gluing_short_leg_bound`, `gluing_inverse_bound`,
  `homotopy_equiv_preserves_simply_connected`, `homeomorphic_via_smooth_model`,
  and finite connected-sum dependent induction `simply_connected_sum_is_s3` over
  `Items<PrimeSummand>`).
- `riemann/statements.omg`: Native Omega statements of RH and GRH
  (`RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`,
  `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`) and verified
  top-down reductions (`primitive_zeros_of_dirichlet_zeros`,
  `dirichlet_zeros_of_primitive_half_strip`,
  `riemann_zeta_zeros_of_dirichlet`).
- `riemann/heights.omg`: Native port of `grh-lean`'s `Lattices/Heights.lean`
  (`const_family`, `mul_family`, `prod_family`, finite-product height
  subadditivity `height_le_prod` by dependent structural induction, and
  product-formula inverse lower bound `height_lower_bound_of_inverse_family`).
- `riemann/twisted_lattice.omg`: Native port of `grh-lean`'s
  `Lattices/TwistedLattice.lean` and `LongForms.lean` (`index_le_mono`,
  `theorem_c_of_twisted_lattice`).
- `riemann/second_moment.omg`: Native port of `grh-lean`'s
  `New/Spanning/SecondMoment/FewTranslates.lean` (`is_spread_of_second_moment`
  via Cauchy–Schwarz + AM-GM + pigeonhole + preimage near-isometry, and
  `greedy_codim_after_steps` by dependent `Nat` structural induction).
- `riemann/short_and_enough.omg`: Native port of `grh-lean`'s
  `New/Reduction/ShortAndEnough.lean` (`theorem_a_short_bound`,
  `theorem_a_index_bound`, `theorem_b_translate_count_bound`,
  `theorem_b_span_dim_bound`).
- `riemann/prime_sums.omg`: Native port of `grh-lean`'s
  `New/Reduction/PrimeSums.lean` (`total_remainder_eq_prime_remainders`,
  `assemble_three_term_bound_of_total_remainder_eq`).
- `riemann/main_inequality.omg`: Native port of `grh-lean`'s
  `MainInequality.lean` (`star_inequality_full`, assembling Hadamard covolume,
  `index_le_mono`, Theorem C, main-amount cancellation, and density division).
- `riemann/one_sided_bound.omg`: Native port of `grh-lean`'s
  `OneSidedBound.lean` (`data_prime_remainder_le`,
  `eventually_prime_remainder_nat_le` via `filters::eventually_combine2`).
- `riemann/zero_criterion.omg`: Native port of `grh-lean`'s
  `Zeros/Criterion.lean` (`PrimeRemainderBound`,
  `l_function_ne_zero_of_prime_remainder_le` via twist-prime selection,
  exponential pullback, Landau's lemma, and vanishing-order sum = 0).
- `riemann/reduction.omg`: Deeper GRH/RH reduction spine composing
  `main_inequality.omg`, `twisted_lattice.omg`, `one_sided_bound.omg`, and
  `zero_criterion.omg` (`nonvanishing_of_main_inequality_and_zero_criterion`).
- `poincare/statements.omg`: Native Omega statements of 3D Poincaré
  (`HomotopySpherePoincare3`, `TopologicalPoincare3`, `SmoothPoincare3`) and
  verified top-down reductions (`homotopy_sphere_of_topological_poincare`,
  `topological_poincare_of_smooth_and_smoothing`,
  `smooth_poincare_of_controlled_extinction`).
- `poincare/compactness.omg`: Native port of `landmarks/poincare/Compactness.lean`
  (`homotopy_sphere_not_noncompact` via `retract_unique` + top homology
  vanishing, and `homotopy_sphere_is_compact` via explicit
  `|logic|::DoubleNegationElim`).
- `poincare/smoothing.omg`: Native port of `landmarks/poincare/Smoothing.lean`
  (`inverse_estimate_of_half_clearance`, `smooth_structure_of_pl_manifold`,
  `smooth_model_preserves_property`).
- `poincare/width_control.omg`: Native port of
  `landmarks/poincare/width/WidthControl.lean` (`propagate_envelope_along_slabs`
  and `extinction_horizon_le_threshold` bounding the Ricci-flow horizon by
  `extinctionThreshold`).
- `poincare/classification.omg`: Native port of
  `landmarks/poincare/Classification.lean` (`action_descends`,
  `injective_cover`, `not_product`, `sphere_of_local_diffeomorph`,
  `recognize_standard_piece`, `sphere_total`).
- `poincare/reduction.omg`: Deeper 3D Poincaré reduction spine discharging 7/8
  statement-level assumptions (`homotopy_sphere_is_closed`,
  `homotopy_sphere_is_simply_connected`, `smoothing_preserves_closed`,
  `smoothing_preserves_simply_connected`,
  `diffeomorphic_model_gives_homeomorphism`, `ricci_flow_extinction`, and
  `simply_connected_sphere_sum_is_s3`) via
  `homotopy_poincare_of_pl_smoothing_compactness_and_surgery`.
- `ledger.json`: Machine-audited open-assumption ledger for `riemann/` and
  `poincare/`.
- `check.py`: Runs `omega --check --verify` on every module, runs refusal
  (negative) controls across every layer, and audits `ledger.json`.

## Running Checks

```bash
python3 native/check.py --omega /path/to/omega
```
