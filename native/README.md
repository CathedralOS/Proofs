# Native Omega Mathematical Corpus (`native/`)

Lean-free formalizations in modern Omega tracking `CathedralOS/Omega` `main`
(pinned in [`omega-revision`](omega-revision)).

Legacy Lean-spliced proofs under `landmarks/`, `mathematics/`, and `receiver/`
remain untouched and keep their historical pin at the repository root so all
legacy correspondence tests stay green while new native formalizations develop
without legacy baggage.

## Layout

- `mathematics/foundation/logic.omg`: Constructive predicative logic over
  ratified kernel `|proof|::Empty`, `absurd`, `Box`/`box`/`unbox`/`open_box`,
  `Squash`/`squash`/`open_squash`, `reflexivity`, `eliminate_identity`,
  `maximum_level`, and `{omega}/language/core/proof/equality.omg` (`True`,
  `False`, `Not`, `And`, `Or`, `And2`, `Or2`, `Nonempty`, `ex_falso`,
  `ex_falso_type`, `and_intro`, `and_elim_left/right`, `and2_intro`,
  `and2_elim_left/right`, `or_intro_left/right`, `or_elim`,
  `or2_intro_left/right`, `or2_elim`, `nonempty_intro`, `nonempty_elim`,
  `excluded_middle_to_dne`, `eq_refl`, `eq_symm`, `eq_trans`, `eq_congr`,
  `eq_transport`, `eq_transport_strict`), explicit classical hypothesis
  interfaces (`ExcludedMiddle`, `DoubleNegationElim`), and machine-level
  `Identity` reflexivity/symmetry/transitivity.
- `mathematics/foundation/classical.omg`: Explicit classical axioms declared
  via Omega `boundary let` (`classical_choice`, `classical_excluded_middle`,
  `Omega #30676`/`#30762`) with kernel-tracked assumption closure, derived
  classical theorems (`classical_dne`, `classical_by_contradiction`,
  `classical_not_forall_to_exists`, `classical_choice_witness`,
  `classical_choice_value`), and constructive companion
  (`constructive_not_not_intro`).
- `mathematics/algebra/structures.omg`: Algebraic trait hierarchy (`Monoid`,
  `Group`, `AbelianGroup`, `CommutativeRing`, `Field`) and 11 kernel-checked
  abstract algebraic theorems (`monoid_identity_unique`, `group_left_cancel`,
  `group_right_cancel`, `group_inverse_unique`, `group_inverse_involutive`,
  `group_inverse_combine`, `ring_add_left_cancel`, `ring_mul_zero_right`,
  `ring_mul_zero_left`, `ring_mul_neg_right`, `ring_neg_mul_neg`).
- `mathematics/algebra/ordered.omg`: Ordered algebraic lemmas (`order_trans`,
  `reflect_lt_half_to_gt_half`, `reflect_pos_to_lt_one`, `strict_order_squeeze`,
  `cancel_two_sided_main_amount`).
- `mathematics/algebra/ordered_laws.omg`: Constructive ordered-field, reflection-
  transport, and integral-domain laws (`le_of_not_gt_from_total`, `sub_antitone`,
  `re_reflect_transport_gt`, `re_reflect_transport_lt`, `cancel_main_sub`,
  `rearrange_lower_bound`, `integral_domain_mul_nonzero`).
- `mathematics/algebra/ordered_ring_laws.omg`: Ordered-ring cone and complex-unit
  laws (`le_trans_of_nonneg_diff`, `le_antisymm_of_nonneg_diff`,
  `le_abs_self_of_total`, `abs_nonneg_of_total`, `mul_le_mul_of_nonneg_left`,
  `mul_le_mul_of_nonneg_right`, `le_of_mul_le_mul_left`, `one_sub_half_transport`,
  `one_sub_zero_transport`, `complex_one_nonzero`, and concrete zero-axiom
  `signed_complex_one_ne_zero`).
- `mathematics/algebra/polynomials.omg`: 14 concrete zero-axiom Cauchy `Real`
  polynomial ring and evaluation theorems (`eval_poly_const`, `eval_poly_linear`,
  `eval_poly_at_zero`, `eval_poly_shift_x`, `eval_poly_unfold`,
  `eval_poly_scale`, `eval_poly_neg`, `eval_poly_add`, `eval_poly_sub`,
  `eval_poly_mul`, Ruffini synthetic division `poly_remainder_theorem`,
  `poly_factor_theorem`, `poly_linear_factor_vanishes_at_root`, and
  root-peeling theorem `poly_distinct_root_in_quotient`).
- `mathematics/analysis/filters.omg`: Predicative `Exists` (`Strict<1>`),
  `ForAllGe`, and `atTop` filter calculus (`EventuallyAtTop`,
  `eventually_of_all`, `eventually_mono`, `eventually_combine2`,
  `eventually_combine3`).
- `mathematics/analysis/real_sums.omg`: 17 concrete zero-axiom Cauchy `Real`
  finite-sum, power, and inner-product theorems over recursive `RealList` and
  `RealPairs` carriers (`sum_append`, `sum_scale`, `sum_negate`,
  `sum_pair_add_eq`, `sum_pair_sub_eq`, `pow_real_add`, `pow_real_nonneg`,
  `pow_real_abs`, `sum_abs_nonneg`, `sum_squares_nonneg`, finite triangle
  inequality `abs_sum_le_sum_abs`, `norm_sq_add_expansion`, Euclidean
  `parallelogram_law`, Lagrange sum-of-squares identity `cross_sq_identity`,
  concrete `cauchy_schwarz`, and 2x2 Gram determinant nonnegativity
  `gram2_det_nonneg`, unlocked by `Omega #31196`).
- `mathematics/analysis/real_sequences.omg`: 17 concrete zero-axiom Cauchy `Real`
  metric space, sequence limit algebra, telescoping sum, and geometric series
  theorems (`dist_self`, `dist_nonneg`, `dist_symm`, `eq_of_dist_le_zero`,
  `dist_triangle`, reverse triangle inequality `abs_sub_abs_le_dist`,
  `dist_add_le`, `dist_scale`, `dist_neg`, bilinear product continuity bound
  `dist_mul_le`, `seq_sum_limit_step`, `seq_scale_limit_step`,
  `seq_cauchy_of_convergent`, `seq_limit_separation`, `telescoping_sum`,
  `geom_sum_telescoping`, and `geom_sum_closed_form`).
- `mathematics/analysis/real_exponential_bounds.omg`: 15 concrete zero-axiom
  Cauchy `Real` natural-embedding, power-monotonicity, Bernoulli, exponential
  decay, and Taylor partial-sum theorems (`of_nat_add`, `of_nat_mul`,
  `of_nat_nonneg`, `one_le_of_nat_succ`, `of_nat_succ_mul_inv`,
  `pow_real_mono`, `pow_real_mul_base`, `pow_real_one`, Bernoulli's inequality
  `bernoulli_inequality`, `two_pow_ge_succ`, `two_pow_mul_half_pow`,
  `half_pow_le_inv_succ`, `one_le_fact_real`, `taylor_exp_sum_mono_step`,
  `taylor_exp_sum_nonneg`, and `taylor_exp_sum_two`).
- `mathematics/analysis/real_calculus.omg`: 13 concrete zero-axiom Cauchy
  `Real` and `Complex` differential calculus theorems over `RealFn` and
  `ComplexFn` (`real_deriv_const`, `real_deriv_id`, quadratic derivative
  `real_deriv_sq`, sum rule `real_deriv_add_rem`, scaling rule
  `real_deriv_scale_rem`, Leibniz product rule `real_deriv_mul_rem`, chain rule
  `real_deriv_comp_rem`, derivative uniqueness separation
  `real_deriv_unique_sep`, complex holomorphic sum/scaling/chain rules
  `complex_deriv_add_rem` / `complex_deriv_scale_rem` / `complex_deriv_comp_rem`,
  and Cauchy-Riemann equations `cauchy_riemann_diag` / `cauchy_riemann_offdiag`).
- `mathematics/analysis/complex_sums.omg`: 12 concrete zero-axiom Cauchy
  `Complex` finite-sum, power, and Hermitian inner-product theorems over
  recursive `ComplexList` and `ComplexPairs` carriers (`complex_sum_scale_re/im`,
  `complex_sum_conj_re/im`, `complex_pow_norm_sq_succ`,
  `complex_pow_unit_norm_sq`, `hermitian_norm_sq_nonneg`,
  `complex_parallelogram_law`, `complex_cross_sq_nonneg`, complex Lagrange
  identity `complex_cross_sq_identity`, full Hermitian Cauchy-Schwarz
  `hermitian_cauchy_schwarz`, and 2x2 Hermitian Gram determinant nonnegativity
  `hermitian_gram2_det_nonneg`, unlocked by `Omega #31196`).
- `mathematics/analysis/complex_dirichlet.omg`: 11 concrete zero-axiom Cauchy
  `Complex` sequence, Abel summation, geometric series, and Dirichlet character
  theorems over `ComplexSeq = machine(index: Nat) -> Complex reaches none`
  (`complex_telescoping_sum`, `complex_sum_scale_left`, `complex_sum_conj`,
  `complex_prod_prefix_norm_sq`, Abel summation by parts
  `abel_summation_by_parts`, `complex_geom_sum_telescoping`,
  `complex_geom_sum_closed_form`, unit-circle inversion
  `complex_unit_char_mul_conj` / `complex_unit_char_conj_mul`, and concrete
  character orthogonality vanishing `complex_char_orthogonality_zero`).
- `mathematics/analysis/euler_products.omg`: 11 concrete zero-axiom Cauchy
  `Complex` finite-product and Euler-factor nonvanishing/invertibility theorems
  (`complex_eq_of_parts`, `complex_product_append`, `complex_product_norm_sq`
  (`|∏ z_k|^2 == ∏ |z_k|^2`), `complex_product_conj`,
  `euler_factor_norm_sq_ge_one_sub_re_sq`, `euler_factor_norm_sq_lower_bound`,
  `euler_factor_invertible_re/im`, `euler_factor_zero_cancel_re/im`,
  `complex_product_bound_step`, and `finite_product_invertible_re/im`).
- `mathematics/linear_algebra/matrices.omg`: 16 concrete zero-axiom 2x2 real
  and complex matrix and Gram-matrix theorems (`det2_real_id`,
  `det2_real_transpose`, trace cyclicity `trace2_real_mul_comm`, determinant
  multiplicativity `det2_real_mul`, adjugate identities
  `mul2_real_adj_m00..m11`, concrete matrix right-inverse
  `mul2_real_inv_m00..m11`, real Gram matrix positivity and Hadamard bound
  `gram2_real_det_nonneg` / `gram2_real_hadamard_bound`, and Hermitian 2x2 Gram
  matrix reality, positivity, and Hadamard bound
  `gram2_hermitian_det_im_zero` / `gram2_hermitian_det_nonneg` /
  `gram2_hermitian_hadamard_bound`).
- `mathematics/linear_algebra/gram_schmidt.omg`: 16 concrete zero-axiom 3D
  Euclidean geometry, Gram-Schmidt, and 3x3 Hadamard theorems (`vec3_dot_comm`,
  `vec3_norm_sq_nonneg`, `vec3_dot_scale_right`, `vec3_dot_sub_right`,
  `vec3_dot_add_right/left`, `vec3_pythagoras`, `vec3_gram_schmidt_orth`,
  `vec3_gram_schmidt_pythagoras`, Bessel's inequality `vec3_bessel_inequality`,
  `vec3_cross_anticomm`, `vec3_dot_cross_left/right`, 3D Lagrange identity
  `vec3_lagrange_identity`, 3D Cauchy-Schwarz `vec3_cauchy_schwarz`,
  `vec3_cross_norm_sq_le`, and concrete 3x3 Hadamard inequality
  `det3_hadamard_bound`).
- `mathematics/combinatorics/finite_lists.omg`: Polymorphic `Items<Element>`,
  `fold`, `map`, `append`, `finite_product`, `finite_sum`, and 5 dependent
  structural induction proofs (`fold_invariant`, `finite_product_nonzero`,
  `finite_sum_nonneg`, `finite_sum_mono`, `fold_homomorphism`).
- `mathematics/numbers/real_embed.omg`: Exact real constants (`zero`, `one`,
  `two`) via `{omega}/language/core/math/real.omg`'s `|real|::zero()` and
  `|real|::one()` plus natural-number embedding (`of_nat`) over the Cauchy
  set-quotient `Real`.
- `mathematics/numbers/quotient_reals.omg`: Concrete zero-axiom set-quotient
  algebra over `{omega}/language/core/math/real.omg` and
  `{omega}/language/core/proof/quotient.omg`: 20 zero-axiom Cauchy `Real` ring
  and identity laws (`real_add_comm`, `real_add_assoc`, `real_add_zero_right`,
  `real_add_zero_left`, `real_add_neg_right`, `real_add_neg_left`,
  `real_sub_self`, `real_sub_zero_right`, `real_zero_sub`,
  `real_negate_involutive`, `real_negate_zero`, `real_negate_add`,
  `real_mul_comm`, `real_mul_one_right`, `real_mul_one_left`,
  `real_mul_zero_right`, `real_mul_zero_left`, `real_negate_mul_left`,
  `real_negate_mul_right`, `real_negate_mul_negate`); the Grothendieck integer
  set-quotient `QuotientInt = SignedInt % SameDiff` with checked
  `MereEquivalence`, lifted `Quotient::define` operations (`qint_neg`,
  `qint_add`, `qint_mul`), and full commutative-ring laws on
  `Identity<QuotientInt>` via nested `Quotient::induct` (`qint_neg_involutive`,
  `qint_add_comm`, `qint_add_assoc`, `qint_add_zero_right`,
  `qint_add_neg_right`, `qint_mul_comm`, `qint_mul_one_right`,
  `qint_mul_zero_right`, `qint_mul_add_left`, `qint_mul_assoc`); and
  `ZMod2 = ParityPair % SameParity` exercising checked
  `Quotient::{set_proof, sound, effective}`, derived `coverage`, and
  `zmod2_zero_ne_one` (`0 != 1` in `ZMod2`).
- `mathematics/numbers/real_ring.omg`: 13 zero-axiom Cauchy `Real`
  commutative-ring completion and rearrangement laws (`real_mul_assoc`,
  `real_mul_add_left`, `real_mul_add_right`, `real_mul_sub_left`,
  `real_mul_sub_right`, `real_add_four_swap`, `real_mul_four_swap`,
  `real_sub_add_sub`, `real_sub_sub_right`, `real_sub_sub_cancel_left`,
  `real_sub_add_cancel_middle`, `real_square_sub`, `real_square_add`, unlocked
  by `Omega #31026`).
- `mathematics/numbers/real_order.omg`: 29 zero-axiom Cauchy `Real` absolute
  value, half, and constructive `OrderedRing` laws (`real_half_add_half`,
  `real_one_sub_half`, `real_abs_zero/one/neg/idem/mul/sub_comm`,
  `real_nonneg_zero/one/abs/sq/add/mul/antisymm/sum_of_sq`,
  `real_zero_le_of_nonneg/one/sq`, `real_le_refl/trans/antisymm`,
  `real_add_le_add_left/right`, `real_le_add_nonneg_left/right`,
  `real_mul_le_mul_of_nonneg_left/right`, `real_le_abs_self`,
  `real_neg_le_abs_self`, `real_abs_add_le`, unlocked by `Omega #31117`).
- `mathematics/numbers/real_field.omg`: 16 concrete zero-axiom Cauchy `Real`
  multiplicative inverse, division, cancellation, zero-divisor freedom,
  order-reversing reciprocal, and positive order-cancellation laws
  (`divide_clamped`, `divide_nonzero`, `real_inv_one`, `real_inv_half`,
  `real_mul_cancel_left/right`, `real_eq_zero_of_mul_eq_zero_left/right`,
  `real_div_mul_cancel_clamped/nonzero`,
  `real_le_of_mul_le_mul_pos_left/right`, `real_inv_clamped_antitone`,
  `real_inv_nonzero_neg`, `real_inv_nonzero_mul`, `real_abs_inv_nonzero_mul`,
  unlocked by `Omega #31164` and `Omega #31173`).
- `mathematics/numbers/quotient_rationals.omg`: Concrete zero-axiom set-quotient
  rational field `QuotientRat = PosRat % SameRat` where `PosRat` stores
  `(pos, neg, den_prev)` encoding `(pos - neg) / Succ(den_prev)` (strictly
  positive denominator by construction): checked `MereEquivalence` via Peano
  multiplication cancellation (`nat_mul_cancel_right`), lifted
  `Quotient::define` operations (`qrat_neg`, `qrat_add`, `qrat_mul`), full
  commutative-ring laws on `Identity<QuotientRat>` via nested `Quotient::induct`
  (`qrat_neg_involutive`, `qrat_add_comm`, `qrat_add_zero_right`,
  `qrat_add_neg_right`, `qrat_add_assoc`, `qrat_mul_comm`, `qrat_mul_one_right`,
  `qrat_mul_zero_right`, `qrat_mul_assoc`, `qrat_mul_add_left`), midpoint
  identities (`qrat_half_add_half_eq_one`, `qrat_one_sub_half_eq_half`), and
  concrete nonzero multiplicative inverses (`qrat_mul_inv_pos`,
  `qrat_mul_inv_neg`).
- `mathematics/numbers/integers.omg`: Concrete zero-axiom signed integer ring
  (`SignedInt`) over `{omega}/language/core/math/nat.omg::Nat` with Peano
  cancellation (`nat_succ_inj`, `nat_add_cancel_left`, `nat_add_cancel_right`),
  equivalence/ring laws (`int_eq_trans`, `int_add_comm`, `int_add_assoc`,
  `int_add_zero_right`, `int_neg_involutive`, `int_add_neg_equiv_zero`,
  `int_add_congr`, `int_mul_comm`, `int_mul_one_right`), and Peano's fourth
  axiom (`nat_zero_ne_succ`, `int_zero_ne_one`) via large elimination into
  `|proof|::Strict<0>`.
- `mathematics/numbers/nat_int_order.omg`: Concrete zero-axiom Peano `Nat` and
  `SignedInt` order theory (`nat_zero_sub`, `nat_succ_sub_succ`,
  `nat_sub_add_cancel_right`, `nat_le_refl`, `nat_le_antisymm`, `nat_le_trans`,
  `nat_add_le_add_right/left`, `nat_add_le_add`, `nat_add_le_cancel_right`,
  `nat_mul_le_mul_left/right`, `int_le_refl`, `int_le_antisymm`, `int_le_trans`,
  `int_neg_le_neg`, `int_nonpos_to_neg_nonneg`).
- `mathematics/numbers/rationals.omg`: Concrete zero-axiom signed rational
  arithmetic (`SignedRat`) over `{omega}/language/core/math/nat.omg::Nat`
  with cross-multiplication equivalence and 13 zero-axiom ring identities
  (`rat_eq_refl`, `rat_eq_symm`, `rat_eq_neg_compat`, `rat_neg_involutive`,
  `rat_neg_add`, `rat_neg_mul_left`, `rat_add_comm`, `rat_add_zero_right`,
  `rat_add_zero_left`, `rat_mul_comm`, `rat_mul_one_right`, `rat_mul_one_left`,
  `rat_mul_zero_right`).
- `mathematics/numbers/rat_field_order.omg`: Concrete zero-axiom ordered rational
  and critical-strip identities (`rat_half`, `rat_half_add_half_eq_one`,
  `rat_one_sub_half_eq_half`, `rat_one_sub_zero_eq_one`, `rat_le_refl`,
  `rat_le_antisymm`, `rat_neg_le_neg`, `rat_zero_ne_one`).
- `mathematics/numbers/complex.omg`: Exact `Complex { re: Real, im: Real }`
  arithmetic (`zero`, `one`, `imaginary_unit`, `of_real`, `add`, `negate`,
  `subtract`, `multiply`, `conjugate`, `reflect`, `norm_sq`) with 33 concrete
  zero-axiom Cauchy `Complex` laws (`add_comm`, `add_assoc`,
  `add_zero_right/left`, `add_neg_right/left`, `sub_self`, `sub_zero_right`,
  `zero_sub`, `negate_involutive`, `negate_zero`, `negate_add`,
  `conjugate_involutive`, `conjugate_zero/one/of_real/i/add/negate`, `mul_comm`,
  `mul_zero_right/left`, `mul_one_right/left`, `mul_i_i`, `norm_sq_conjugate`,
  `norm_sq_of_real`, `norm_sq_zero/one/i`, `reflect_zero/one`).
- `mathematics/numbers/complex_norm.omg`: 17 concrete zero-axiom Cauchy
  `Complex` multiplicative ring, conjugation, norm-square multiplicativity, and
  reflection involution laws (`mul_assoc_re/im`, `mul_add_left_re/im`,
  `mul_add_right_re/im`, `negate_mul_left_re/im`, `negate_mul_right_re/im`,
  `conjugate_mul_re/im`, `mul_conjugate_re/im`, `norm_sq_mul`
  (`|z * w|^2 == |z|^2 * |w|^2`), and `reflect_involutive_re/im`
  (`1 - (1 - s) == s`)).
- `mathematics/numbers/complex_order.omg`: 6 concrete zero-axiom Cauchy
  `Complex` norm-square order and critical-line reflection symmetry theorems
  (`norm_sq_nonneg`, `zero_le_norm_sq` (`0 <= |z|^2`), `re_sq_le_norm_sq`
  (`re(z)^2 <= |z|^2`), `im_sq_le_norm_sq` (`im(z)^2 <= |z|^2`),
  `critical_line_reflect_re`, and `critical_line_reflect_eq_conj_re/im`
  (`1 - (1/2 + it) == conjugate(1/2 + it)`)).
- `mathematics/numbers/complex_field.omg`: 15 concrete zero-axiom Cauchy
  `Complex` field theorems (`scale`, `inv`, `divide`, `mul_inv_right_re/im`,
  `mul_inv_left_re/im`, `norm_sq_inv_mul`, `inv_one_re/im`, `inv_i_re/im`,
  `eq_zero_of_mul_eq_zero_left_re/im`, `mul_cancel_left_re/im`,
  `inv_unique_re/im`, unlocked by `Omega #31164` and `Omega #31173`).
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
- `mathematics/number_theory/congruences.omg`: Concrete kernel-checked `Nat`
  distributivity and `odd_square_identity` (`(2a + 1)^2 == (4a + 4) * a + 1`,
  zero axioms), plus polymorphic `common_divides_remainder`,
  `coprime_of_square_mod_one`, and `even_class_residue_dichotomy`.
- `mathematics/number_theory/zmod_and_characters.omg`: Concrete zero-axiom `Nat`
  multiplication associativity (`nat_mul_assoc`) and modular congruence laws
  (`nat_mod_eq_refl`, `nat_mod_eq_symm`, `nat_mod_eq_add_congr`,
  `nat_mod_eq_mul_right`), plus native `|proof|::Identity` Dirichlet character
  orthogonality (`char_map_one_of_nonzero`, `char_eval_unit_nonzero`,
  `char_orthogonality_nonprincipal`).
- `mathematics/number_theory/concrete_primes.omg`: 9 concrete zero-axiom prime
  arithmetic, Bezout/Euclid's Lemma, and prime Euler-factor theorems
  (`nat_prod_append`, `divides_mul_left`, `divides_linear_comb`,
  `euclid_lemma_bezout`, `two_le_of_nat_prime`, `inv_prime_le_half`,
  `inv_prime_pow_le_half`, `prime_euler_factor_norm_sq_ge_quarter`, and
  concrete prime Euler-factor invertibility `prime_euler_factor_invertible`).
- `mathematics/topology/spaces.omg`: General topology and 3D Poincaré building
  blocks (`retract_unique`, `gluing_short_leg_bound`, `gluing_inverse_bound`,
  `homotopy_equiv_preserves_simply_connected`, `homeomorphic_via_smooth_model`,
  and finite connected-sum dependent induction `simply_connected_sum_is_s3` over
  `Items<PrimeSummand>`).
- `mathematics/topology/homotopy_and_homeo.omg`: Isomorphism retractions and
  congruence (`LeftInv`, `RightInv`, `IsIso`, `iso_retract_left`,
  `iso_retract_right`, `iso_cong`), homeomorphism reflexivity/transitivity
  (`homeomorphic_refl`, `homeomorphic_trans`), and topological invariance of
  compactness and simple connectivity (`homeo_preserves_compact`,
  `homeo_preserves_simply_connected`).
- `mathematics/topology/sphere3_geometry.omg`: 13 concrete zero-axiom 3-sphere
  `S^3` unit-quaternion Lie group and stereographic manifold atlas theorems
  (`quat_norm_sq_nonneg`, `north_pole_on_s3`, `south_pole_on_s3`,
  `quat_norm_sq_conj`, `quat_mul_one_left/right`, `quat_mul_conj_right`,
  Euler's four-square identity `quat_norm_sq_mul`, `S^3` group closure and
  inverses `sphere3_mul_closed` / `sphere3_conj_closed` / `sphere3_inv_right`,
  inverse stereographic chart landing on `S^3` `stereo_north_inv_on_s3`, and
  left-inverse bijection `stereo_north_left_inv`).
- `mathematics/topology/sphere3_atlas.omg`: 6 concrete zero-axiom theorems
  completing the two-chart smooth manifold atlas of `S^3`
  (`stereo_south_inv_on_s3`, `stereo_north_fwd_norm_sq`,
  `stereo_south_fwd_norm_sq`, exact right-inverse bijection
  `stereo_north_right_inv`, overlap radial reciprocal law
  `stereo_overlap_norm_sq_mul` (`||sigma_N(q)||^2 * ||sigma_S(q)||^2 == 1`),
  and exact sphere-inversion chart transition law
  `stereo_transition_inversion`).
- `mathematics/topology/simplicial_homology.omg`: 8 concrete zero-axiom
  simplicial chain complex and 3-manifold top-homology vanishing theorems
  (`boundary_1_of_boundary_2_zero` (`d_1 o d_2 == 0`),
  `boundary_2_of_boundary_3_zero` (`d_2 o d_3 == 0`), `euler_char_sphere2`
  (`chi(S^2) == 2`), `euler_char_sphere3` (`chi(S^3) == 0`),
  `gallery_boundary_l1_nonneg`, `gallery_diff_le_boundary_l1`,
  `top_cycle_const_along_gallery`, and concrete non-compact top-cycle vanishing
  `noncompact_top_cycle_vanishes` (`H_3(M) = 0`)).
- `mathematics/topology/concrete_pi1_sphere3.omg`: 17 concrete zero-axiom
  Cauchy `Real`/`Vec3`/`Quat` theorems for `S^3` path homotopy and chart
  contractibility (`linear_homotopy_at_zero/one/const`,
  `stereo_north_inv_zero_eq_south_pole`, `stereo_south_inv_zero_eq_north_pole`,
  `stereo_north_fwd_south_pole`, `stereo_south_fwd_north_pole`, explicit
  basepoint-preserving `S^3`-valued chart contractions
  `s3_north_contraction_on_s3/at_zero/at_one/fixes_south_pole`,
  `s3_south_contraction_on_s3/at_one/fixes_north_pole`, and concrete
  path-connectedness `s3_north_path_on_s3/at_zero/at_one`).
- `mathematics/topology/concrete_van_kampen.omg`: 8 concrete zero-axiom Cauchy
  `Real`/`Vec3`/`Quat` theorems proving explicit path-connectedness of
  `R^3 \ {0}` and `U_N \cap U_S = S^3 \ {N, S}` (`convex_sq_sum_ge_half`,
  `linear_homotopy_norm_sq_expand`, `r3_punctured_segment_norm_sq_lower_bound`,
  antipodal-safe orthogonal waypoint legs `r3_punctured_ortho_first_leg/second_leg`,
  exact pole gaps `s3_overlap_north_gap_eq/south_gap_eq`), plus concrete
  two-chart Seifert–van Kampen loop-word triviality `van_kampen_s3_word_trivial`
  (`pi_1(S^3) = 1`).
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
- `riemann/covolume.omg`: Native port of `Gram.lean`, `Index.lean`, and
  `covolume/{Heights,Completion,Costs,Long}.lean` (`gram_trace_bound`,
  `uniform_gram_bound`, `places_index_union` over `Items`,
  `valuation_height_power` over `Nat`, `recover_completed_gram_height`, and
  `covolume_long_lower_bound`).
- `riemann/covolume_clearing.omg`: Native port of
  `covolume/{Clearing,Twists,Formula}.lean` (`integral_det`, `extended_mem`
  over `|logic|::Either`, `twists_at_prime`, and `valuations_rational`).
- `riemann/isometry.omg`: Native port of `isometry/{Convolution,Residual,Trace,Projection}.lean`
  and `stabilizers/Frames.lean` (`product_idempotent`, `product_symmetric`,
  `convolution_contraction`, `coefficients_pair_bound`, `factor_prime_bound`,
  `near_isometry_of_two_factors`, `stabilizer_absorb`, and
  `stabilizer_downward_bound` over `Nat`).
- `riemann/second_moment.omg`: Native port of `grh-lean`'s
  `New/Spanning/SecondMoment/FewTranslates.lean` (`is_spread_of_second_moment`
  via Cauchy–Schwarz + AM-GM + pigeonhole + preimage near-isometry, and
  `greedy_codim_after_steps` by dependent `Nat` structural induction).
- `riemann/short_and_enough.omg`: Native port of `grh-lean`'s
  `New/Reduction/ShortAndEnough.lean` (`theorem_a_short_bound`,
  `theorem_a_index_bound`, `theorem_b_translate_count_bound`,
  `theorem_b_span_dim_bound`).
- `riemann/short_restriction.omg`: Native port of
  `inequality/short/Restriction.lean` (`differences`, `pow4_scale`,
  `stable_apply_integral` and `stable_apply_norm_sq` by dependent `Items`
  induction, and `source_span`).
- `riemann/threshold.omg`: Native port of
  `inequality/threshold/{Price,Selection}.lean` and `Comparison.lean`
  (`threshold_completion`, `threshold_budget`, `cancel_average`,
  `exists_large`, `star_of_sharp_45`, and sharpness witness `budget_44_fails`).
- `riemann/weighted_spread.omg`: Native port of `short/Normalize.lean`,
  `weighted/{Energy,Deficit}.lean`, and `remainder/Budget.lean`
  (`multiply_bound`, `normalize_square`, `energy_joint`, `energy_tangent`,
  `deficit_step`, `deduct_budget`, and sharpness witness `budget_17_fails`).
- `riemann/ramification_tower.omg`: Native port of
  `ramification/spanning/Growth.lean` (`beats_proper`,
  `short_bases_of_full_growth`) and `ramification/tower/FromTower.lean`
  (`criterion_from_tower` delivering all five RH/GRH targets).
- `riemann/projection_construction.omg`: Native port of
  `landmarks/riemann/construction/{Levels,Construction}.lean`
  (`separate_windows_disjoint`, `principal_pair_of_disjoint_windows`,
  `levels_of_prime_windows`, and `projection_available_and_existence` via
  `filters::eventually_combine2`).
- `riemann/prime_sums.omg`: Native port of `grh-lean`'s
  `New/Reduction/PrimeSums.lean` (`total_remainder_eq_prime_remainders`,
  `assemble_three_term_bound_of_total_remainder_eq`).
- `riemann/weighted_pnt.omg`: Native port of `tauberian/{Lipschitz,Weighted}.lean`
  and `estimate/{Floor,Integer,Estimate}.lean` (`clipped_shift_bound`,
  `weighted_sum_bound`, `floor_loss_bound`, `interpolate_one_sided_bound`,
  `mean_zero_free_region`, and `weighted_pnt_of_tauberian_and_region`).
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
- `riemann/reflection_direct.omg`: Native port of `reflection/{Direct,Shared}.lean`
  (`euler_factor_ne_zero`, `euler_product_ne_zero`, `reflect_zero_chain`,
  `completed_zero_of_l_zero`, `zeta_zero_ne_zero`, `rh_via_strip_reflection`).
- `riemann/tauberian_pnt.omg`: Native port of `tauberian/Weighted.lean`
  (`norm_mean_bound`, `mean_region_of_character_region`,
  `weighted_pnt_of_tauberian`).
- `riemann/criterion_primitive.omg`: Native port of `criterion/{Primitive,Analytic}.lean`
  (`common_divides_remainder`, `coprime_class_of_odd_square`,
  `exclude_zero_of_one_sided_and_criterion`, `l_nonzero_of_order_sum_and_entire`).
- `riemann/criterion_orders_and_twists.omg`: Native port of
  `criterion/{zeros/Orders,characters/Twist}.lean` (`nonzero_of_residue`,
  `quad_twist_negative_value`, `quad_twist_ne_one`, `weighted_character_average`).
- `riemann/character_conductor.omg`: Native port of
  `reflection/{Primitive,Shared}.lean` (`conductor_is_primitive`,
  `conjugate_involutive_pointwise`, `conjugate_preserves_induced`,
  `strict_divisor_conjugate_transport`, `zeta_eq_trivial_l_of_continuation`).
- `riemann/criterion_budgets_and_heights.omg`: Native port of
  `criterion/{Averaging,Divisibility,Covolume,Projectors,Stabilizers}.lean`
  (`nat_cast_nonneg`, `family_size_bounds`, `add_nonneg_of_nonneg`,
  `abs_two_reassoc_of_mul_abs`, `averaging_err_budget_of_log_ge_45`,
  `count_budget_le_mul_len`, `raw_index_le_target_of_items`,
  `index_le_mono_transfer`, `covolume_height_and_determinant_ratio`).
- `riemann/concrete_dirichlet_euler.omg`: 7 concrete zero-axiom Cauchy `Complex`
  theorems over finite prime lists (`NatList`, enabled by `Omega #31220`):
  `prime_euler_product_append`, `prime_euler_product_norm_sq`,
  `prime_euler_product_conj`, `char_re_excess_nonneg`, exponential lower bound
  `prime_euler_product_norm_sq_lower_bound`, exact `Identity<Complex>`
  invertibility `prime_euler_product_invertible`, and concrete conductor-descent
  zero cancellation `prime_euler_product_zero_cancel`.
- `riemann/concrete_second_moment.omg`: 9 concrete zero-axiom Cauchy `Real`
  finite-sum theorems over arbitrary `RealSeq`: AM-GM (`real_am_gm_two`),
  exact `n`-dimensional Lagrange identity (`lagrange_row_expansion`,
  `lagrange_identity_prefix`), unconditional `n`-dimensional Cauchy–Schwarz
  (`real_cauchy_schwarz_prefix`), exact variance identity
  (`real_variance_identity`), unconditional Second-Moment / Mean-Square
  inequality  (`real_second_moment_identity`, `real_second_moment_inequality`:
  `(sum_{k<n} a_k)^2 <= n * sum_{k<n} a_k^2`), and concrete Markov/Chebyshev
  tail bound (`real_markov_tail_bound`).
- `riemann/concrete_landau_and_pnt.omg`: 9 concrete zero-axiom Cauchy
  `Real`/`Complex` theorems: non-negative partial sum nonnegativity and
  monotonicity (`real_sum_nonneg_of_defect_zero`, `real_sum_mono_prefix`),
  Landau non-negative Dirichlet series comparison (`landau_nonneg_series_mono`),
  complex prefix-sum component and norm-squared splitting (`complex_sum_re_eq`,
  `complex_sum_im_eq`, `complex_norm_sq_sum_split`), `n`-term triangle
  inequality (`real_abs_sum_le_sum_abs`), weighted PNT sum bound
  (`weighted_pnt_abs_bound`), and concrete Cauchy `Real` budget/star
  cancellations (`concrete_budget_half_cancel`, `concrete_star_inequality_step`).
- `riemann/concrete_seesaw_and_isometry.omg`: 6 concrete zero-axiom Cauchy
  `Real` Hilbert-space and product-formula theorems: `n`-dimensional inner-product
  symmetry (`real_dot_comm`), orthogonal projection orthogonality
  (`real_proj_residual_orth`), `n`-dimensional orthogonal decomposition
  (`real_proj_pythagoras_prefix`), orthogonal projection Bessel contraction
  (`real_proj_contraction_prefix`: `||P v||_n^2 <= ||v||_n^2`), near-isometry
  composition (`real_near_isometry_compose`), and finite-place product-formula
  reciprocal law over `RealPairs` (`real_product_formula_recip`).
- `riemann/concrete_functional_eq_and_strip.omg`: 11 concrete zero-axiom Cauchy
  `Complex`/`Real` critical-strip and functional-equation theorems: exact
  reflection involution (`complex_reflect_involutive`), critical-line fixpoint
  (`complex_reflect_fixes_half_re`), half-strip swap
  (`complex_reflect_re_ge_half_of_le_half`, `complex_reflect_re_le_half_of_ge_half`),
  quantitative constructive gap transfer (`complex_reflect_re_gap_transfer`),
  critical-strip preservation (`complex_reflect_re_nonneg_of_le_one`,
  `complex_reflect_re_le_one_of_nonneg`), critical-line squeeze
  (`concrete_critical_line_squeeze`: `Re(s) == 1/2`), bidirectional unit-root-number
  functional-equation zero reflection (`concrete_functional_eq_zero_forward/backward`),
  nonvanishing Gamma-factor zero cancellation (`concrete_completed_factor_zero_cancel`),
  and end-to-end finite-prime conductor-descent + reflection chain
  (`concrete_conductor_and_reflection_zero_chain`).
- `riemann/concrete_complex_zeros_and_twists.omg`: 17 concrete zero-axiom Cauchy
  `Complex`/`Real` theorems: complex polynomial ring homomorphisms
  (`eval_cpoly_const`, `eval_cpoly_shift_z`, `eval_cpoly_scale`, `eval_cpoly_add`,
  `eval_cpoly_mul`), complex Ruffini synthetic division and Factor Theorem
  (`cpoly_remainder_theorem`, `cpoly_factor_theorem`), complex root peeling
  (`cpoly_distinct_root_in_quotient`), exact holomorphic vanishing-order
  additivity (`complex_pow_add`, `complex_pow_norm_sq`,
  `complex_vanishing_order_add`, `complex_vanishing_leading_nonzero`),
  Hadamard–de la Vallée Poussin 3-4-1 trigonometric inequality
  (`de_la_vallee_poussin_identity`, `de_la_vallee_poussin_nonneg`:
  `3 + 4 Re(z) + Re(z^2) == 2(1 + Re(z))^2 >= 0` for `|z|^2 == 1`), and
  quadratic-twist nonnegativity (`quad_twist_sq_eq`, `quad_twist_weight_nonneg`,
  `quad_twist_weighted_sum_nonneg`).
- `riemann/concrete_thresholds_and_heights.omg`: 10 concrete zero-axiom Cauchy
  `Real` threshold and Weil-height theorems: sharp `45` and `18` threshold
  separations (`of_nat_succ_eq_add_one`, `of_nat_le_succ`, `budget_45_exceeds_44`,
  `budget_18_exceeds_17`), averaging error budget cancellation
  (`averaging_err_budget_real`), `n`-step greedy codimension descent recurrence
  (`greedy_codim_descent_real`: `dim(n) + of_nat(n) * step <= dim(0)`),
  finite-place multiplicative product laws (`real_prod_append`, `real_prod_nonneg`,
  `real_prod_ge_one`), global Weil height submultiplicativity
  (`weil_height_submultiplicative`: `H(x*y) <= H(x) * H(y)`), and concrete
  Liouville/Northcott product-formula lower bound (`liouville_place_lower_bound`).
- `riemann/concrete_gauss_sums_and_characters.omg`: 8 concrete zero-axiom Cauchy
  `Complex`/`Real` character-sum, Parseval, and Gauss-sum theorems: root-of-unity
  orthogonality (`root_of_unity_geom_sum_zero`), unit-circle character power
  closure (`unit_char_pow_norm_sq_one`), conjugate multiplicativity
  (`conj_preserves_mul`), 2-point and 4-point complex DFT Parseval identities
  (`complex_parseval_two_point`, `complex_parseval_four_point`), explicit
  primitive mod-4 Dirichlet character Gauss sum (`chi4_gauss_sum_eq_two_i`,
  `chi4_gauss_sum_norm_sq_eq_four`: `|tau(chi_4)|^2 == 4`), and general
  unit root-number normalization (`gauss_sum_root_number_unit_norm`: `|epsilon|^2 == 1`).
- `riemann/concrete_mellin_and_theta.omg`: 7 concrete zero-axiom Cauchy
  `Real`/`Complex` Jacobi-theta and logarithmic-derivative theorems: Jacobi
  theta modular inversion involution (`jacobi_theta_modular_involution`),
  Riemann–Jacobi Mellin polar identity (`jacobi_psi_polar_identity`), positive
  Gaussian/theta partial-sum lower bound and monotonicity
  (`theta_partial_sum_ge_one`, `theta_partial_sum_mono`), complex inverse
  multiplicativity (`complex_inv_mul`), exact complex logarithmic-derivative
  product rule (`complex_log_deriv_product_rule`: `(f*g)'/(f*g) == f'/f + g'/g`),
  and Euler-factor negative logarithmic-derivative sign flip
  (`complex_log_deriv_euler_factor`).
- `riemann/concrete_hecke_and_selmer.omg`: 8 concrete zero-axiom Cauchy
  `Complex`/`Real` Hecke, Frobenius, and Selmer-rank theorems: local Hecke
  Euler polynomial Satake factorization (`hecke_satake_factorization`),
  Ramanujan–Petersson eigenvalue bound (`ramanujan_petersson_bound`:
  `|alpha + beta|^2 <= 4 p`), exact 2x2 Cayley–Hamilton theorem in all 4 matrix
  entries (`cayley_hamilton_2x2_m00/m01/m10/m11`), and Selmer/Galois
  exact-sequence rank monotonicity and Euler–Poincaré vanishing
  (`selmer_exact_seq_rank_bound`, `selmer_euler_poincare_sum`).
- `riemann/concrete_dirichlet_series_and_euler_bridge.omg`: 6 concrete zero-axiom
  Cauchy `Complex`/`Real` local Euler-factor Dirichlet series convergence
  theorems: exact algebraic remainder identity (`euler_factor_inv_sub_geom_sum`:
  `inv(1 - r, b) - sum_{k < N} r^k == divide(r^N, 1 - r, b)`), exact remainder
  norm-square formula (`euler_series_remainder_norm_sq`), constructive quadratic
  decay (`quarter_pow_eq_half_pow_sq`, `quarter_pow_le_inv_succ_sq`:
  `(1/4)^N <= (1/(N+1))^2`), constructive `epsilon-N` local Euler-factor
  Dirichlet series convergence bound (`euler_series_tail_bound_quarter`:
  `|inv(1 - r, 3) - sum_{k < N} r^k|^2 <= (1/(N+1))^2 * 4`), and exact
  two-prime truncated Euler-product remainder decomposition
  (`dirichlet_two_prime_truncation_eq`).
- `riemann/concrete_zero_free_region_and_mertens.omg`: 6 concrete zero-axiom
  Cauchy `Real`/`Complex` Hadamard–de la Vallée Poussin zero-free region and
  Mertens 3-4-1 theorems: unit-circle 3-4-1 nonnegativity
  (`mertens_unit_term_nonneg`), finite-sum Mertens prime-power 3-4-1 inequality
  (`mertens_finite_sum_341_nonneg`:
  `0 <= 3*sum(w) + 4*sum(w*Re(z)) + sum(w*Re(z^2))`), exact Hadamard–de la
  Vallée Poussin pole-vs-zero algebraic contradiction
  (`hadamard_no_zero_on_re_eq_one_bound`,
  `hadamard_no_zero_on_re_eq_one_lower_delta`:
  `inv_clamped(C_1^3 * C_2^4 * C_3, b) <= sigma - 1`), and quantitative
  de la Vallée Poussin zero-free region width
  (`vallee_poussin_zero_free_product_bound`, `vallee_poussin_zero_free_width`:
  `1 / (14 * A) <= 1 - beta`).
- `riemann/concrete_dirichlet_convolution_and_mobius.omg`: 8 concrete zero-axiom
  Cauchy `Real` Euler-product, Möbius-inversion, and sieve theorems: exact finite
  Euler-product expansion of `1 / zeta(s)` (`sqf_mobius_weighted_euler_product`:
  `sum_{S} (-1)^|S| init * prod_S w == init * prod (1 - w)`), exact Möbius
  inversion (`mobius_sum_one_eq_one`, `mobius_sum_sqf_nonempty_zero`,
  `mobius_weighted_vanishes_at_unit_weight`: `sum_{d | n} mu(d) == delta_{n,1}`),
  multiplicative squarefree divisor-sum factorization
  (`sqf_divisor_sum_euler_product`), Legendre/Eratosthenes inclusion-exclusion
  sieve bounds (`sieve_euler_product_nonneg`, `sieve_euler_product_le_one`,
  `sqf_sieve_inclusion_exclusion_bounds_nonneg`), and exact finite
  `zeta * (1/zeta) == 1` Euler cancellation (`mobius_euler_inverse_cancel`).
- `riemann/concrete_lattice_and_gram_determinant.omg`: 12 concrete zero-axiom
  Cauchy `Real`/`Vec3` 3D lattice covolume and sublattice theorems: trilinear
  column and uniform scaling (`det3_scale_0/1/2`, `det3_uniform_scale`:
  `det3(s*u, s*v, s*w) == s^3 * det3(u, v, w)`), unimodular `SL(3, Z)` shear
  invariance (`det3_shear_01/02/12`), column swap sign flip and squared covolume
  invariance (`det3_swap_12`, `det3_swap_12_sq_eq`), twisted diagonal-lattice
  covolume scaling (`det3_diag_twist`: `det3(D*u, D*v, D*w) == d0*d1*d2*det3`),
  exact 3D Hermite Normal Form sublattice index theorem (`det3_sublattice_hnf`:
  `det3(M*T) == t00*t11*t22 * det3(M)`), and 3D Hadamard–Minkowski short-basis
  covolume bounds (`minkowski_short_basis_covolume_bound`,
  `minkowski_short_basis_cube_bound`: `det3^2 <= L^3`).
- `riemann/concrete_chebyshev_and_explicit_formula.omg`: 7 concrete zero-axiom
  Cauchy `Real` Chebyshev prime-counting and explicit-formula theorems: exact
  real Abel partial summation (`abel_partial_sum_real`), Chebyshev prime-power
  decomposition and comparison (`chebyshev_psi_split_eq`, `partial_sum_nonneg`,
  `chebyshev_psi_ge_theta`: `theta(x) <= psi(x)`), Chebyshev two-sided sandwich
  (`chebyshev_two_sided_sandwich`: `(1/2)*main <= psi <= (3/2)*main`), dyadic
  Bertrand lower bound (`chebyshev_bertrand_dyadic_lower_bound`:
  `margin * x <= psi(2x) - psi(x)`), and explicit-formula dominant-zero
  oscillation lower bound (`explicit_formula_oscillation_lower_bound`:
  `(1/2) * |main_osc| <= |discrepancy|`).
- `riemann/concrete_phragmen_lindeloef_and_convexity.omg`: 9 concrete zero-axiom
  Cauchy `Real` Hadamard Three-Lines and Phragmén–Lindelöf strip-convexity
  theorems (`pow_real_mul`, `pow_real_sq_eq`, general dyadic Three-Lines
  bisection `hadamard_three_lines_bisect_step`, quarter and three-quarter bounds
  `hadamard_three_lines_quarter` / `hadamard_three_lines_three_quarters`,
  arbitrary-depth `1/2^k` dyadic chain induction `hadamard_dyadic_chain_induction`,
  envelope product closure `convexity_envelope_product_midpoint`, Dirichlet
  `L`-function critical-strip convexity bounds
  `l_function_critical_line_convexity_bound` /
  `l_function_three_quarter_convexity_bound`, and strip boundary maximum
  principle `phragmen_lindeloef_strip_maximum`).
- `riemann/concrete_large_sieve_and_orthogonality.omg`: 10 concrete zero-axiom
  Cauchy `Real` Bessel/Parseval, Montgomery–Vaughan Large Sieve, and
  Turán–Kubilius variance theorems (`sub_scale_norm_sq_expansion`,
  `bessel_single_unit_energy_split`, `bessel_single_unit_bound`,
  `res3_norm_sq_expansion`, 3-vector orthonormal Parseval/Bessel
  `bessel_three_orthonormal_energy_split` / `bessel_three_orthonormal_inequality`,
  Montgomery–Vaughan diagonal dominance `large_sieve_mean_square_lower` /
  `large_sieve_mean_square_upper`, exact shifted second-moment and
  Turán–Kubilius variance identity `shifted_sq_sum_expansion` /
  `turan_kubilius_variance_identity`, and Chebyshev exceptional-set bound
  `turan_kubilius_chebyshev_exceptional_bound`).
- `riemann/concrete_zero_density_and_jensen.omg`: 9 concrete zero-axiom Cauchy
  `Complex`/`Real` Blaschke-factor, Jensen zero-counting, and zero-density
  mollifier theorems: exact Schwarz–Pick disk automorphism identity
  (`blaschke_schwarz_pick_identity`), unit-circle unit modulus
  (`blaschke_unit_circle_norm_eq`, `blaschke_unit_circle_modulus_one`),
  closed-disk contraction (`blaschke_closed_disk_contraction`), origin modulus
  (`blaschke_at_zero_norm_sq`), constructive multiplicative Jensen zero-counting
  theorem (`jensen_zero_product_norm_sq_bound`,
  `jensen_exponential_zero_count_bound`: `|f0|^2 * (1/r^2)^N <= M^2`), and
  zero-density mollifier counting bound (`mollifier_error_eq_zero_count`,
  `zero_density_mollifier_count_bound`: `of_nat(N) <= E_moll`).
- `riemann/concrete_euler_maclaurin_and_zeta_continuation.omg`: 8 concrete
  zero-axiom Cauchy `Complex`/`Real` Dirichlet eta continuation and
  Euler–Maclaurin theorems (`eta_zeta_partial_sum_identity`,
  `even_sum_eq_two_pow_mul_zeta_sum`, exact critical-strip analytic continuation
  identity `eta_zeta_continuation_identity`, alternating Leibniz brackets
  `eta_real_sum_lower_first_pair` / `eta_real_sum_upper_bracket`, constructive
  strict negativity of `zeta(s) < 0` on the real critical segment `(0, 1)`
  (`zeta_negative_on_real_critical_segment`), and Euler–Maclaurin
  harmonic-integral sandwich `harmonic_shift_telescopes` /
  `euler_maclaurin_harmonic_bounds`).
- `riemann/concrete_hilbert_polya_and_weil_positivity.omg`: 11 concrete
  zero-axiom Cauchy `Complex`/`Real` Hilbert–Pólya spectral, Li Criterion, and
  Weil positivity theorems (`hermitian_inner_conj_symm`,
  `hermitian_inner_self_real`, `hermitian_inner_scale_right` /
  `hermitian_inner_scale_left`, self-adjoint spectral reality
  `hilbert_polya_self_adjoint_eigenvalue_real`, distinct-eigenvalue
  orthogonality `hilbert_polya_distinct_eigenvalues_orthogonal`, exact Li
  Cayley transform `li_cayley_transform_critical_line_identity` /
  `li_cayley_unit_circle_of_critical_line` / `li_power_unit_modulus`,
  critical-line Li positivity `li_criterion_unit_circle_positivity`, and Weil
  Gram positivity `weil_gram_quadratic_form_nonneg` /
  `weil_positivity_forbids_negative_mode`).
- `riemann/concrete_dedekind_zeta_factorization.omg`: 8 concrete zero-axiom
  Cauchy `Complex`/`Real` Dedekind zeta factorization theorems across
  `PrimeSplitType` (`Split`, `Inert`, `Ramified`): local Artin–Dedekind Euler
  factor identity (`dedekind_local_euler_factor_identity`:
  `(1 - z) * (1 - chi(kind) * z) == dedekind_local_denom(kind, z)`), local
  inverse Euler splitting (`dedekind_local_euler_inv_factorization`), global
  finite Euler-product factorization
  (`dedekind_finite_euler_product_factorization`), concatenation
  multiplicativity (`dedekind_euler_prod_append`), GRH nonvanishing transfer
  (`dedekind_nonvanishing_factor_transfer`), zero isolation
  (`dedekind_zero_isolates_dirichlet_zero`), split fourth-power modulus
  (`split_local_factor_norm_sq_eq_square`), and inert real-axis positivity
  (`inert_local_factor_real_nonneg`).
- `riemann/concrete_selberg_orthogonality_and_mertens.omg`: 7 concrete
  zero-axiom Cauchy `Complex`/`Real` Mertens and Hadamard–de la Vallée Poussin
  zero-free line theorems: exact Mertens (1898) trigonometric identity &
  nonnegativity (`mertens_trig_identity`, `mertens_trig_nonneg`:
  `3 + 4*c + (2*c^2 - 1) == 2*(1 + c)^2 >= 0`), complex unit-circle Mertens
  positivity for `zeta` and Dirichlet `L`-functions with zero trig axioms
  (`dirichlet_mertens_unit_circle_identity`,
  `dirichlet_mertens_unit_circle_nonneg`: `3 + 4*Re(u) + Re(u^2) == 2*(1 + Re(u))^2 >= 0`),
  prime-power Mertens sum positivity (`mertens_prime_power_sum_nonneg`), and
  Hadamard–de la Vallée Poussin `Re(s) == 1` pole-order obstruction
  (`hadamard_dlvp_mertens_product_bound`,
  `hadamard_dlvp_zero_free_line_obstruction`).
- `riemann/concrete_xi_functional_equation_and_symmetry.omg`: 12 concrete
  zero-axiom Cauchy `Complex`/`Real` completed Riemann xi and primitive
  Dirichlet `L`-function symmetry theorems: critical-strip involution and
  conjugate commutation (`xi_reflection_involutive`,
  `xi_reflect_conjugate_comm`), exact iff critical-line characterization
  (`xi_critical_line_reflection_eq_conj`,
  `xi_critical_line_of_reflection_eq_conj`: `2*Re(s) == 1 <==> 1 - s == conj(s)`),
  fourfold zero symmetry closure (`xi_fourfold_zero_symmetry_closure`,
  `xi_fourfold_zero_symmetry_norm_sum_zero`), critical-line real-valuedness
  (`xi_real_on_critical_line`: `xi(1/2 + it).im == 0`), primitive Dirichlet
  completed `L`-function modulus symmetry and root-number involution
  (`dirichlet_completed_l_modulus_symmetry`,
  `dirichlet_root_number_functional_product`: `eps(chi)*eps(conj(chi)) == 1`,
  `dirichlet_root_number_unit_modulus`: `|eps(chi)|^2 == 1`), and exact
  off-critical-line quadruple separation gap
  (`off_line_reflection_conjugate_gap_sq`,
  `off_line_zero_creates_symmetric_quadruple_gap`).
- `riemann/concrete_explicit_formula_and_von_mangoldt.omg`: 11 concrete
  zero-axiom Cauchy `Real` Von Mangoldt, Chebyshev, and Riemann–von Mangoldt
  explicit-formula theorems: exact Chebyshev decomposition
  (`chebyshev_psi_eq_theta_plus_higher_powers`, `chebyshev_theta_le_psi`,
  `chebyshev_psi_sub_theta_bound`: `psi_N - theta_N <= N * cap`), Von Mangoldt
  divisor-sum convolution (`von_mangoldt_factorial_log_identity`:
  `sum log(n) == sum sum_{d|n} Lambda(d)`, `stirling_chebyshev_lower_bridge`),
  explicit-formula triangle bound (`explicit_formula_triangle_bound`), inductive
  RH critical-line zero-sum bound (`explicit_formula_rh_zero_sum_bound`),
  end-to-end RH -> PNT error bound
  (`explicit_formula_rh_end_to_end_chebyshev_bound`:
  `|psi(x) - x| <= sqrt(x) * sum (1/|rho_k|) + C_0`), and off-line growth
  dominance (`off_line_zero_dominates_sqrt_x_growth`).
- `riemann/concrete_gauss_sums_and_polya_vinogradov.omg`: 7 concrete
  zero-axiom Cauchy `Complex`/`Real` primitive Dirichlet Gauss-sum and
  Pólya–Vinogradov theorems: separability norm-squared identity
  (`gauss_sum_separability_norm_sq`), inductive `Z/qZ` separable energy
  factorization (`gauss_sum_separable_energy_sum`), exact Parseval Gauss-sum
  modulus (`gauss_sum_parseval_modulus_sq`: `|tau(chi)|^2 == of_nat(q)`),
  Gauss conjugate product (`gauss_sum_conjugate_product_and_modulus`:
  `tau(chi)*tau(conj(chi)) == chi(-1)*q`), root-number unit modulus
  (`gauss_sum_root_number_unit_modulus`: `|eps(chi)|^2 == 1`), and
  Pólya–Vinogradov character-sum cancellation
  (`polya_vinogradov_character_sum_bound`: `S_abs <= sqrt(q) * C_log`,
  `polya_vinogradov_subtrivial_cancellation_ratio`).
- `riemann/concrete_hecke_operators_and_ramanujan_petersson.omg`: 6 concrete
  zero-axiom Cauchy `Complex`/`Real` automorphic `GL(2)` Satake,
  Ramanujan–Petersson, and Rankin–Selberg theorems: exact `GL(2)` Satake local
  Euler factor quadratic identity (`satake_local_euler_factor_quadratic`),
  unit-circle Satake trace reality (`ramanujan_petersson_unit_satake_trace_real`),
  exact Ramanujan–Petersson Hecke eigenvalue bound
  (`ramanujan_petersson_hecke_eigenvalue_bound`: `4 - a_p^2 == 4*Im(alpha)^2`
  and `a_p^2 <= 4`), constructive local `GL(2)` Euler nonvanishing
  (`satake_euler_factor_nonvanishing_for_re_lt_one`:
  `eps^4 <= |(1 - alpha*x)*(1 - beta*x)|^2`), inductive squarefree
  Ramanujan–Petersson divisor bound
  (`ramanujan_petersson_squarefree_divisor_bound`: `prod |a_k|^2 <= 4^N`), and
  Rankin–Selberg `GL(2) x GL(2)` local coefficient positivity
  (`rankin_selberg_local_dirichlet_coeff_positivity`).
- `riemann/concrete_quadratic_number_fields_and_galois.omg`: 13 concrete
  zero-axiom Cauchy `Real` quadratic algebraic number field `Q(sqrt(d))` and
  Galois automorphism theorems: commutative ring multiplication laws
  (`quad_mul_comm`, `quad_mul_assoc`), Galois automorphism involution and
  homomorphism (`quad_galois_involutive`, `quad_galois_add_hom`,
  `quad_galois_mul_hom`), exact Galois norm identity (`quad_mul_galois_eq_norm`),
  Brahmagupta–Fibonacci norm multiplicativity (`quad_norm_multiplicative`:
  `N_d(x * y) == N_d(x) * N_d(y)`), exact Cayley–Hamilton minimal polynomial
  (`quad_cayley_hamilton_minimal_poly`: `x^2 - Tr(x)*x + N_d(x) == 0`), Pell &
  negative-Pell unit group invertibility (`quad_pell_unit_inverse`,
  `quad_negative_pell_unit_inverse`), inductive norm multiplicativity
  (`quad_norm_product_chain`), and imaginary quadratic norm definiteness
  (`quad_imaginary_norm_nonneg`, `quad_imaginary_norm_zero_forces_sq_zero`).
- `riemann/concrete_cyclotomic_and_artin_reciprocity.omg`: 8 concrete
  zero-axiom Cauchy `Complex`/`Real` cyclotomic-polynomial and finite `Z/qZ`
  DFT orthogonality theorems: exact geometric-sum identity
  (`root_of_unity_geom_sum_identity`: `(1 - z) * sum z^k == 1 - z^n`),
  root-of-unity sum vanishing (`root_of_unity_sum_vanishes`), cyclotomic
  `Phi_3`, `Phi_4`, and `Phi_6` factorizations & roots
  (`cyclotomic_phi3_implies_cube_one`, `cyclotomic_phi4_factorization`,
  `cyclotomic_phi4_roots_pm_i`, `cyclotomic_phi6_factorization`), finite `Z/qZ`
  DFT character orthogonality (`dft_unit_root_orthogonality_sum_zero`), and
  diagonal unit-circle energy (`dft_diagonal_energy_eq_modulus`:
  `sum |z^k|^2 == of_nat(n)`).
- `riemann/concrete_quotient_zmod4_and_chi4.omg`: 7 concrete zero-axiom
  set-quotient modular ring `ZMod4 = Nat % SameMod4` and primitive Dirichlet
  character `chi_4: ZMod4 -> Complex` theorems via `Quotient::define` and
  `Quotient::induct`: commutative ring laws (`zmod4_add_comm`,
  `zmod4_add_assoc`, `zmod4_mul_comm`, `zmod4_mul_assoc`), complete
  multiplicativity lifted onto `Z/4Z` (`chi4_multiplicative`:
  `chi4(x * y) == chi4(x) * chi4(y)`), exact character orthogonality
  (`chi4_orthogonality_sum_zero`), and exact concrete Gauss sum
  (`chi4_gauss_sum_exact`: `tau(chi_4) == 2*i` and `|tau(chi_4)|^2 == 4`).
- `riemann/concrete_crt_and_dirichlet_conductor_mod6.omg`: 11 concrete
  zero-axiom Set-Quotient Chinese Remainder Theorem (`ZMod6 ~= ZMod2 x ZMod3`)
  and Dirichlet character conductor-descent (`chi_6 = chi_0^{(2)} * chi_3`)
  theorems via `Quotient::define` and `Quotient::induct`: CRT ring isomorphism
  (`crt_left_inverse`, `crt_right_inverse_mod2`, `crt_right_inverse_mod3`,
  `crt_proj2_mul_hom`, `crt_proj3_mul_hom`), complete multiplicativity of
  `chi2_triv`, primitive `chi_3`, and induced imprimitive `chi_6`
  (`chi6_multiplicative`), odd/even conductor descent
  (`chi6_conductor_descent_odd`, `chi6_conductor_descent_even_vanishes`), exact
  local Euler-factor conductor relation (`chi6_euler_factor_conductor_descent_odd`,
  `chi6_euler_factor_at_prime_2`), and exact orthogonality on `Z/3Z` & `Z/6Z`
  (`chi3_orthogonality_sum_zero`, `chi6_orthogonality_sum_zero`).
- `riemann/concrete_large_sieve_bilinear_and_bombieri_vinogradov.omg`: 8
  concrete zero-axiom Cauchy `Real` bilinear-form & analytic-number-theory
  theorems: constructive exact Lagrange cross-term identity and nonnegativity
  (`lagrange_cross_sq_nonneg`, `lagrange_cross_sq_expansion`), exact inductive
  constructive Cauchy–Schwarz inequality for arbitrary finite Cauchy-`Real`
  sequences (`cauchy_schwarz_real_seq`), Bessel / Large-Sieve dual bilinear
  bound (`bessel_large_sieve_bilinear_duality_bound`), Vaughan Type-I/Type-II
  triangle bound (`vaughan_identity_bilinear_triangle_bound`),
  Bombieri–Vinogradov level-of-distribution `1/2` saving envelope
  (`bombieri_vinogradov_level_of_distribution_half`), and
  Barban–Davenport–Halberstam inductive variance sum bound
  (`bdh_slack_eq_cap_sub_var`, `barban_davenport_halberstam_variance_bound`).
- `riemann/concrete_dirichlet_class_number_and_regulator.omg`: 7 concrete
  zero-axiom Cauchy `Real` algebraic-number-theory & analytic class-number
  theorems: imaginary quadratic class-number formula inversion and Dirichlet
  nonvanishing (`imaginary_quadratic_class_number_inversion`,
  `imaginary_quadratic_l1_nonvanishing_from_class_number`: `L(1, chi_D) >=
  2*pi / (w*sqrt(|D|))`), real quadratic class-number/regulator bridge
  (`real_quadratic_class_number_regulator_bridge`), Dedekind zeta residue
  factorization (`dedekind_residue_dirichlet_l1_bridge`), Siegel–Brauer
  class-number lower bridge (`siegel_brauer_class_number_lower_bound`), and
  twisted unit-group lattice Minkowski log-trace additivity and finite-index
  sublattice regulator scaling (`archimedean_log_norm_sum_append`,
  `unit_lattice_sublattice_regulator_lower_bound`).
- `riemann/concrete_quotient_zmod5_quartic_character.omg`: Concrete zero-axiom
  Set-Quotient prime field `F_5 = Z/5Z` (`ZMod5 = Nat % SameMod5`) with unit-enum
  multiplicative inverse (`rem5_inv_mul_unit`), commutative ring laws via
  `Quotient::induct` (`zmod5_add_comm`, `zmod5_mul_comm`, `zmod5_mul_assoc`),
  first genuinely non-real primitive quartic Dirichlet character
  `chi_5: ZMod5 -> Complex` (`1 -> 1, 2 -> i, 3 -> -i, 4 -> -1`), Legendre
  symbol `legendre_5 = chi_5^2`, complete multiplicativity
  (`chi5_completely_multiplicative`), square-is-Legendre
  (`chi5_square_is_legendre`), unit-modulus conjugate identity
  (`chi5_unit_modulus_conjugate`), and character orthogonality against `1` and
  `legendre_5` (`chi5_orthogonality_sum_zero`,
  `chi5_legendre_inner_product_zero`).
- `riemann/concrete_gauss_sums_mod5_quadratic_and_quartic.omg`: Concrete
  zero-axiom exact quadratic and non-real quartic Gauss sums mod 5 over native
  Cauchy `Complex` for any primitive 5th root of unity (`zeta^5 == 1`,
  `1 + (zeta + zeta^4) + (zeta^2 + zeta^3) == 0`): quadratic Gauss sum square
  (`legendre5_gauss_sum_square_five`: `tau(legendre_5, zeta)^2 == 5`) and odd
  quartic Gauss sum product (`chi5_quartic_gauss_sum_product_neg_five`:
  `tau(chi_5, zeta) * tau(bar(chi_5), zeta) == -5 == chi_5(-1) * 5`).
- `riemann/concrete_gl2_seesaw_and_second_moment_spanning.omg`: Concrete
  zero-axiom Cauchy `Real` formalization of `grh-lean` GL(2) seesaw bilinear
  orthogonal splitting (`seesaw_sum_sq_expand`, `seesaw_orthogonal_pythagoras`),
  2x2 second-moment Gram-matrix Schur-complement identity and coercivity /
  spanning lower bound (`second_moment_gram_schur_identity`,
  `second_moment_gram_coercivity_lower_bound`: `(det(G) / g11) * c2^2 <=
  Q_G(c1, c2)`), Hecke-eigenvalue exchange spectral-gap transfer
  (`hecke_exchange_eigenvalue_separation`), and inductive composite-lift
  multiplicative height product bound (`composite_lift_height_product_bound`).
- `riemann/concrete_galois_selmer_congruence_and_l_values.omg`: Concrete
  zero-axiom Cauchy `Real` formalization of `grh-lean` Galois-representation
  congruence ideals (`congruence_ideal_add`, `congruence_ideal_mul`), inductive
  weighted Frobenius-trace congruence transfer
  (`frobenius_trace_weighted_congruence_chain`), Greenberg–Wiles / Bloch–Kato
  Selmer-rank vanishing from algebraic `L`-value units
  (`selmer_rank_vanishing_from_l_value_unit`), Kato/Kolyvagin Euler-system
  divisibility chain (`euler_system_product_ge_one`,
  `euler_system_kato_divisibility_chain`), and Iwasawa `mu = 0` cyclotomic
  linear step law (`iwasawa_mu_zero_linear_step_law`).
- `riemann/concrete_theta_mellin_and_poisson_summation.omg`: Concrete
  zero-axiom Cauchy `Real` Jacobi theta modular transformation involution
  (`real_inv_sq_eq_inv_of_sq`, `theta_modular_inversion_involution`:
  `theta(1/t) == sqrt(t)*theta(t) ==> theta(t) == (1/sqrt(t))*theta(1/t)`),
  inductive Riemann–Mellin functional-equation reflection quadrature invariance
  (`mellin_quadrature_reflection_invariant`,
  `riemann_mellin_completed_symmetry`), positive Gaussian theta tail lower
  bound (`theta_tail_sum_nonneg`, `theta_tail_strictly_positive_from_lead`),
  and Poisson summation dual-lattice covolume balance
  (`poisson_dual_lattice_balance`).
- `riemann/concrete_eisenstein_and_cubic_jacobi_sum_mod7.omg`: Concrete
  zero-axiom Eisenstein integer ring `Z[omega]` over Cauchy `Real`
  (`eis_mul_comm`, `eis_mul_assoc`, `eis_conj_mul`, `eis_mul_conj_eq_norm`,
  `eis_norm_nonneg` via 4-square decomposition, `eis_norm_mul`), Set-Quotient
  prime field `F_7 = Z/7Z` (`ZMod7 = Nat % SameMod7`, `rem7_inv_mul_unit`,
  `zmod7_add_comm`, `zmod7_mul_comm`, `zmod7_mul_assoc`), primitive cubic
  Dirichlet character `chi_7: ZMod7 -> Z[omega]`
  (`chi7_completely_multiplicative`, `chi7_orthogonality_sum_zero`), and exact
  cubic Jacobi sum & Weil RH for the Fermat cubic curve `x^3 + y^3 = 1` over
  `F_7` (`jacobi_sum_chi7_exact_value`: `J(chi_7, chi_7) == -1 - 3*omega`,
  `jacobi_sum_chi7_exact_and_weil_norm_seven`: `|J(chi_7, chi_7)|^2 == 7`).
- `riemann/concrete_selberg_sieve_and_rankin_selberg_positivity.omg`: Concrete
  zero-axiom Cauchy `Real` Selberg sieve 2-level exact optimality
  (`selberg_two_level_identity`, `selberg_sieve_two_level_exact_optimality`),
  arbitrary `N`-dimensional Selberg sieve optimal quadratic-form lower bound
  via inductive Lagrange cross-defect (`selberg_lagrange_identity`,
  `selberg_sieve_n_dim_optimal_lower_bound`: `1 / S(z) <= Q(y)`), Rankin–Selberg
  `L(s, pi x bar(pi))` partial-sum positivity & Shahidi `3-4-2` nonvanishing
  barrier (`rankin_selberg_dirichlet_partial_sum_nonneg`,
  `rankin_selberg_nonvanishing_barrier`), and explicit zero-free region
  constant transfer (`explicit_zero_free_region_constant_transfer`).
- `riemann/concrete_modular_forms_hecke_eigenbasis_and_petersson.omg`: Concrete
  zero-axiom Cauchy `Real` modular forms Petersson inner-product residual
  expansion and unit-newform Bessel/Parseval inequality
  (`petersson_bessel_residual_identity`, `petersson_bessel_inequality`:
  `<f, e>^2 <= <f, f>`), self-adjoint Hecke operator distinct-eigenvalue
  orthogonality (`hecke_self_adjoint_distinct_eigenforms_orthogonal`:
  `<f, g> == 0`), Petersson trace formula spectral weight sum floor
  (`petersson_spectral_weight_sum_floor`), and Atkin–Lehner involution
  eigenvalue & even/odd sign-splitting orthogonality
  (`atkin_lehner_involution_eigenvalue_pm_one`,
  `atkin_lehner_sign_splitting_orthogonal`).
- `riemann/concrete_gaussian_integers_and_quadratic_reciprocity.omg`: Concrete
  zero-axiom Cauchy `Real` Gaussian integer ring `Z[i]` (`gauss_mul_comm`,
  `gauss_mul_assoc`, `gauss_conj_mul`, `gauss_mul_conj_eq_norm`,
  `gauss_norm_nonneg`, Brahmagupta–Fibonacci `gauss_norm_mul`:
  `N(x * y) == N(x) * N(y)`), inductive prime-ideal chain norm multiplicativity
  (`gaussian_ideal_chain_norm_multiplicative`), Fermat prime splitting in
  `Z[i]` (`fermat_prime_splitting_two_five_thirteen`: `2, 5, 13` and
  `sixty_five_two_distinct_sum_of_two_squares`: `4^2 + 7^2 == 5*13 == 8^2 + 1^2`),
  and concrete Gauss Quadratic Reciprocity Law for `(3, 5)`, `(3, 7)`, `(5, 7)`
  (`gauss_quadratic_reciprocity_pairs_3_5_7`).
- `riemann/concrete_hilbert_matrices_and_montgomery_pair_correlation.omg`:
  Concrete zero-axiom Cauchy `Real` 2x2 symmetric Cauchy/Hilbert kernel
  determinant identity & positive semidefiniteness
  (`am_gm_lagrange_diff_identity`, `hilbert_2x2_positive_semidefinite`),
  inductive Montgomery pair-correlation form-factor double-sum positivity
  (`montgomery_pair_correlation_form_factor_identity`,
  `montgomery_fejer_pair_correlation_nonneg`), Riemann–von Mangoldt
  short-interval zero-counting sandwich (`riemann_von_mangoldt_counting_sandwich`),
  and Weil explicit-formula quadratic positivity criterion
  (`weil_explicit_formula_rh_positivity_step`).
- `riemann/concrete_pell_regulator_and_zmod8_gauss_sums.omg`: Concrete
  zero-axiom Cauchy `Real` real quadratic ring `Z[sqrt(2)]` (`quad2_mul_comm`,
  `quad2_mul_assoc`, `quad2_conj_mul`, `quad2_mul_conj_eq_norm`, Brahmagupta–Pell
  norm multiplicativity `quad2_norm_mul`), fundamental Pell units
  `eps_2 = 1 + sqrt(2)` (`N = -1`) and `eta_2 = 3 + 2*sqrt(2)` (`N = 1`),
  inductive infinite Pell unit tower (`pell_unit_tower_all_norm_one`,
  `pell_coords_nonneg`, `pell_unit_tower_strictly_increasing`,
  `pell_eta2_sq_explicit`), inductive Dirichlet regulator additivity
  (`dirichlet_regulator_power_additivity`), Set-Quotient ring
  `ZMod8 = Nat % SameMod8` with primitive real characters `chi_8^+` / `chi_8^-`
  (`chi8_plus_completely_multiplicative`, `chi8_minus_completely_multiplicative`,
  `chi8_orthogonality_relations`), and exact 8th cyclotomic ring `Z[zeta_8]`
  quadratic Gauss sums (`gauss_sum_chi8_plus_square_and_norm_eight`:
  `tau(chi_8^+)^2 == +8`, `gauss_sum_chi8_minus_square_and_norm_eight`:
  `tau(chi_8^-)^2 == -8`, `|tau|^2 == 8`).
- `riemann/reduction.omg`: Complete 24-theorem GRH/RH reduction spine
  discharging all 6 statement-level and 62 reduction-spine assumptions (0 open
  spine assumptions; 6 deep upstream frontier pillars explicitly audited in
  `ledger.json`).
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
- `poincare/barrier.omg`: Native port of `width/{WidthBarrier,WidthObservation}.lean`
  and `barrier/ScalarPropagation.lean` (`width_slab_comparison`,
  `cut_preserve_of_points`, `scalar_propagation_starts` over `Nat`,
  `scalar_cut_excludes_drop`, and `observation_extinct_of_horizon_gt_threshold`).
- `poincare/classification.omg`: Native port of
  `landmarks/poincare/Classification.lean` (`action_descends`,
  `injective_cover`, `not_product`, `sphere_of_local_diffeomorph`,
  `recognize_standard_piece`, `sphere_total`).
- `poincare/atlas.omg`: Native port of `atlas/{Determinant,Canonical}.lean`
  (`seam_positive`, `same_orientation_fails`, `identity_fails`,
  `fold_connected_sum`, `canonical_total_eq` by dependent `Items` induction,
  and `rebuild_diffeo`).
- `poincare/alexander_cone.omg`: Native port of `cone/AlexanderCone.lean`
  (`retract_ray`, `cone_inverse_nonzero`) and `collars/Core.lean`
  (`collar_core_chart_agrees`).
- `poincare/cylinder_and_flanks.omg`: Native port of
  `cylinder/Assembly.lean` (`cylinder_assemble`) and `flanks/Attach.lean`
  (`flanks_attach_forward`, `flanks_attach_backward`).
- `poincare/binary_normalize.omg`: Native port of `binary/Normalize.lean`
  (`local_diffeo_cancel`, `connected_sum_move_at` over 3-case `CoverPiece`,
  `binary_of_fixed`, and `fixed_of_binary`).
- `poincare/event_times.omg`: Native port of `events/EventTimes.lean` and
  `extinction/Components.lean` (`event_times_propagate` over `core/math/nat.omg::Nat`,
  `retract_component_diffeo`, and `cap_component_dichotomy` over `|logic|::Either`).
- `poincare/isotopy_trace.omg`: Native port of `isotopy/{Leaf,Trace}.lean` and
  `secants/{Periodic,Evacuation}.lean` (`leaf_rejoin`, `leaf_reconstruct`,
  `trace_caps_good`, `trace_backward_component`, `trace_all_stages_good`,
  `smooth_poincare_of_controlled_trace`, `secants_aperiodic`, and
  `flow_no_recurrence`).
- `poincare/secants.omg`: Native port of `secants/Chord.lean`
  (`chord_between`, `chord_sep`, and `chord_hit_refute_avoid`).
- `poincare/metric_evolution.omg`: Native port of `metric/MetricInput.lean`
  (`initial_scalar_lower_bound`, `controlled_of_metric_evolution` via
  `nonempty_elim`/`open_squash`).
- `poincare/atlas_straightening.omg`: Native port of
  `approximation/{AtlasEndpoints,AtlasStraightening}.lean`
  (`smoothing_compact_of_straightening_and_model`,
  `target_of_extinction_and_straightening`).
- `poincare/neck_quotient.omg`: Native port of
  `{sums/Quotient,sphere/Goal,Reductions}.lean` (`missed_seam_not_in_union`,
  `quotient_free_product`, `sphere3_simply_connected_of_two_charts`,
  `topological_of_smooth_and_smoothing`, `mathdb_of_topological_and_compactness`).
- `poincare/descent_and_straighten.omg`: Native port of `descent/Descent.lean`
  and `straighten/StraightenEndpoints.lean` (`no_return`, `convert_step`,
  `convert_walk`, `not_reverse`, `strict_descent`,
  `straighten_target_of_extinction`, `straighten_target_of_minmax`).
- `poincare/minmax_and_radial.omg`: Native port of `minmax/Minmax.lean`
  (`minmax_presentation_nonneg`, `minmax_comparison`,
  `minmax_increment_of_variation`) and `radial/{Fit,Bicollar,Global,Trace}.lean`
  (`radial_fits_of_bicollar`, `radial_glue_of_two_ends`).
- `poincare/singular_and_shell.omg`: Native port of
  `singular/{RadialProfile,SingularChart}.lean`, `shell/Shell.lean`, and
  `one-tube/{Ends,Puncture,Joint,Annulus,Sides,Direct}.lean` using `#30677`
  dependent records (`SingularChartBundle`, `EuclideanShellBundle`,
  `OneTubeBundle`) with strict `requires` constraints.
- `poincare/noncompact_homology.omg`: Discharges `noncompact_top_homology_zero`
  in `poincare/reduction.omg` via simplicial gallery-chain top-cycle vanishing
  (`noncompact_top_homology_zero_of_gallery_chains`,
  `homotopy_sphere_compact_of_gallery_chains`), backed concretely by
  `mathematics/topology/simplicial_homology.omg::noncompact_top_cycle_vanishes`.
- `poincare/concrete_ricci_ode.omg`: 8 concrete zero-axiom Cauchy `Real`
  3D Ricci-flow theorems: exact 3D Ricci-scalar identity
  `three_ricci_norm_sq_eq`, trace-norm inequality
  `scalar_sq_le_three_ricci_norm_sq`, exact Ricci-flow differential inequality
  source `two_ricci_norm_sq_ge_two_thirds_scalar_sq` (`(2/3) R^2 <= 2 |Ric|^2`),
  hyperbolic Riccati reciprocal step drop `riccati_reciprocal_step_drop`,
  `n`-step Riccati telescoping `riccati_defect_telescoping`, concrete
  finite-time extinction horizon `riccati_extinction_horizon_bound`
  (`T <= (3/2) / R_min(0)`), exact continuous Perelman barrier difference
  quotient `perelman_barrier_diff_eq`, and convex neck-cap surgery scalar
  barrier preservation `surgery_convex_barrier_preserved`.
- `poincare/concrete_pl_smoothing.omg`: 10 concrete zero-axiom Cauchy
  `Real`/`Vec3` PL 3-manifold smoothing theorems: exact 3-simplex barycentric
  vertex interpolation (`simplex3_eval_v0/v1/v2/v3`) and affine translation
  equivariance (`simplex3_eval_translate`), 3x3 orientation determinant laws
  (`det3_scale_first`, `det3_add_first`, `det3_swap_second_third`,
  `det3_unit_basis_eq_one`, `det3_positive_scale_preserves_floor`), concrete
  bi-Lipschitz half-clearance perturbation estimate
  (`half_clearance_reverse_triangle`), and Alexander-cone closed 3-ball
  contraction (`vec3_norm_sq_scale`, `alexander_cone_ball_contraction`).
- `poincare/concrete_connected_sum_and_collar.omg`: 8 concrete zero-axiom Cauchy
  `Real`/`Vec3` connected-sum collar & width-slab theorems: sphere-inversion
  radial reciprocal law (`sphere_inversion_norm_sq_mul`), seam fixpoint
  (`sphere_inversion_fixes_seam`), exact collar diffeomorphism involution
  (`sphere_inversion_involutive`), inner-to-outer flank swap
  (`sphere_inversion_swaps_inner_to_outer`), 3-manifold connected-sum Euler
  characteristic additivity (`connected_sum_euler_char_step`,
  `connected_sum_sphere_chain_euler_zero`), and concrete width-slab finite
  extinction horizon (`width_slab_telescoping`, `width_slab_horizon_bound`).
- `poincare/concrete_ricci_and_surgery_end_to_end.omg`: 9 concrete zero-axiom
  Cauchy `Real` end-to-end 3D Ricci-flow + surgery theorems: `FlowEvent` /
  `FlowHistory` structural induction (`surgery_history_preserves_scalar_floor`)
  preserving `floor_r <= R_min` across arbitrary interleaved Ricci-flow intervals
  and surgical neck cuts, 3D curvature pinching lower bounds
  (`hamilton_ivey_scalar_lower_bound`, `hamilton_ivey_ricci_norm_lower_bound`),
  exact round `S^3` Einstein equality (`round_sphere3_gap_zero`,
  `round_sphere3_einstein_equality`: `3|Ric|^2 == R^2`), and exact canonical
  `S^2 x R` neck curvature ratio (`canonical_neck_norm_sq_eq`,
  `canonical_neck_scalar_eq`, `canonical_neck_ratio_eq`: `2|Ric|^2 == R^2`).
- `poincare/concrete_metric_tensor_and_volume.omg`: 12 concrete zero-axiom Cauchy
  `Real`/`Vec3` 3D Riemannian geometry and PL Pachner-move theorems: symmetric
  3x3 metric tensor inner-product symmetry (`metric_inner_symm`), quadratic-form
  scaling (`metric_quad_scale`), exact 3D polarization identity
  (`metric_polarization_identity`: `g(u+v, u+v) - g(u-v, u-v) == 4 g(u, v)`),
  principal-frame bi-Lipschitz equivalence (`diag_metric_quad_eq`,
  `diag_metric_bilipschitz_lower/upper`), exact 3D metric determinant and
  conformal volume-form scaling (`diag_metric_det_eq`, `sym3_scale_det_eq`:
  `det(c g) == c^3 det(g)`), `n`-step Ricci-flow bi-Lipschitz metric distortion
  bounds (`ricci_metric_distortion_lower/upper`), and 3D PL Pachner-move
  Euler characteristic invariance (`pachner_1_4_preserves_euler_char`,
  `pachner_2_3_preserves_euler_char`).
- `poincare/concrete_perelman_entropy_and_gluing.omg`: 9 concrete zero-axiom
  Cauchy `Real`/`Vec3` Perelman-entropy, shrinking-soliton, pinching, and
  collar-gluing theorems: Perelman `F`-functional / Bakry–Émery monotonicity
  core (`perelman_f_integrand_ge_scalar`, `perelman_bakry_emery_trace_sq_le`),
  exact shrinking round `S^3` soliton extinction time and volume collapse
  (`shrinking_s3_extinction_time_vanishes`, `shrinking_s3_scalar_product_eq`,
  `shrinking_s3_volume_sq_vanishes_at_extinction`), canonical `S^2 x R` neck
  curvature gap (`canonical_neck_ricci_gap_eq`), Hamilton 3D curvature-pinching
  gap bound (`pinched_eigenvalues_gap_bound`), and surgical collar bi-Lipschitz
  composition (`collar_bilipschitz_compose_lower/upper`).
- `poincare/concrete_diffeo_and_morse_surgery.omg`: 8 concrete zero-axiom Cauchy
  `Real`/`Complex`/`Quat`/`Vec3` Hopf-fibration, Reeb-height, and `S^3`-isometry
  theorems: exact Hopf norm identity (`hopf_norm_sq_eq`: `||hopf(q)||^2 == ||q||^4`),
  `S^3 -> S^2` Hopf projection (`hopf_lands_on_s2`), `U(1) = S^1` principal-bundle
  fiber invariance (`hopf_fiber_u1_invariance`), antipodal `RP^3` descent
  (`hopf_antipodal_invariance`), Reeb height-function level-set 2-sphere radius
  and pole tangent-square vanishing (`s3_height_level_radius_sq`,
  `s3_pole_tangent_sq_vanish_im/hi`), and exact `S^3` left-translation Riemannian
  isometry (`quat_mul_sub_left`, `s3_left_translation_isometry`).
- `poincare/concrete_geodesic_and_curvature_bounds.omg`: 8 concrete zero-axiom
  Cauchy `Real`/`Vec3` geodesic-energy and metric-curvature theorems: exact
  coordinate curve telescoping (`coord_displacement_telescopes`), 3D Dirichlet
  energy coordinate decomposition (`curve_energy_split_coords`), unconditional
  1D and 3D discrete geodesic Dirichlet-energy minimality
  (`coord_geodesic_minimality`, `geodesic_energy_minimality_3d`:
  `||chord||^2 <= of_nat(n) * E_3d`), 3D quadratic metric symmetry, triangle,
  and ball-doubling bounds (`vec3_dist_sq_symm`, `vec3_dist_sq_triangle_two`,
  `vec3_ball_doubling`), and Bonnet–Myers second-variation index-form negativity
  (`bonnet_myers_index_form_nonpos`).
- `poincare/concrete_so3_and_frame_bundles.omg`: 6 concrete zero-axiom Cauchy
  `Real`/`Complex`/`Quat`/`Vec3` `Spin(3) = S^3 -> SO(3)` double-cover frame
  bundle theorems: isometric embedding `R^3 -> Im(H)` (`pure_quat_norm_sq`,
  `pure_quat_conj_eq_neg`), exact 3D Euclidean isometry preservation
  (`spin_rotate_preserves_norm_sq`: `||q * v * conj(q)||^2 == ||v||^2`),
  identity action (`spin_rotate_identity`), exact 2-to-1 antipodal kernel
  `{+1, -1}` (`spin_rotate_antipodal_kernel`), and closure on pure imaginary
  `R^3` (`spin_rotate_real_part_zero`: `(q * v * conj(q)).lo.re == 0`).
- `poincare/concrete_heat_and_maximum_principle.omg`: 6 concrete zero-axiom
  Cauchy `Real` discrete parabolic maximum principle and 3D Ricci-flow PDE
  bridge theorems: discrete graph-Laplacian nonnegativity at spatial minima
  (`discrete_laplacian_nonneg_at_min`) and nonpositivity at spatial maxima
  (`discrete_laplacian_nonpos_at_max`), 3D Ricci-flow PDE-to-Riccati-ODE bridge
  at a spatial minimum (`ricci_pde_minimum_dominates_riccati_ode`:
  `R_min + dt * (2/3) * R_min^2 <= R_next`), CFL forward-Euler discrete
  heat-equation global floor preservation (`heat_step_excess_identity`,
  `heat_cfl_step_preserves_floor`), and Strong Discrete Maximum Principle
  (`discrete_harmonic_strong_max_step`).
- `poincare/concrete_ricci_pde_to_extinction.omg`: 7 concrete zero-axiom Cauchy
  `Real` end-to-end 3D parabolic Ricci-flow PDE-to-extinction and volume-decay
  theorems: exact rational inverse (`three_halves_mul_two_thirds_eq_one`),
  backward-Euler and explicit-Euler 3D Ricci-flow PDE reciprocal step drops
  (`ricci_pde_backward_step_drop`, `ricci_pde_explicit_step_drop`),
  variable-step PDE trace telescoping and exact Hamilton–Perelman finite-time
  extinction horizon (`trace_pde_defect_telescopes`,
  `ricci_pde_trace_extinction_horizon`: `T <= (3/2) * inv_clamped(R_init, b)`),
  post-surgery extinction horizon (`ricci_pde_post_surgery_extinction`), and 3D
  Ricci-flow volume contraction and `n`-step geometric decay
  (`ricci_volume_contraction_step`, `ricci_volume_geometric_decay`).
- `poincare/concrete_mayer_vietoris_and_obstruction.omg`: 9 concrete zero-axiom
  Cauchy `Real` & `Nat` algebraic-topology theorems: winding-number group
  homomorphism and free-group cancellation (`winding_real_concat`,
  `winding_real_inv`, `winding_real_cancel_pm`, `winding_real_cancel_mp`),
  constructive non-simply-connected obstruction `pi_1(S^2 x S^1) != 1`
  (`handle_generator_not_trivial` -> `False`), 3D Mayer–Vietoris Euler
  characteristic additivity (`mayer_vietoris_euler_additivity`), 3D surgical
  neck-cut/cap Euler invariance (`surgery_3d_euler_invariance`), 3D Poincaré
  duality Euler vanishing (`poincare_duality_3d_euler_zero`), and iterated
  3D prime connected-sum Euler vanishing (`prime_chain_connected_sum_euler_zero`).
- `poincare/concrete_sectional_curvature_and_bonnet.omg`: 8 concrete zero-axiom
  Cauchy `Real` 3D sectional-curvature and Ricci-reconstruction theorems: exact
  3D Riemann-from-Ricci inverse reconstruction (`ricci_reconstructs_sectional_12/23/31`:
  `K_ij == (1/2)*(Ric_i + Ric_j - Ric_k)`), 3D scalar-curvature formula
  (`scalar_3d_eq_twice_sectional_sum`: `R == 2*(K_12 + K_23 + K_31)`), 3D
  Einstein implies constant sectional curvature (`einstein_3d_constant_sectional`),
  sectional-to-Ricci/scalar floor transfer (`sectional_floor_implies_scalar_floor`),
  Hamilton 3D Ricci-pinching to positive sectional curvature
  (`hamilton_3d_ricci_pinch_implies_positive_sectional`), and round `S^3(r)`
  radius-curvature scaling (`round_s3_radius_curvature_scaling`: `R_r * r^2 == 6`).
- `poincare/concrete_perelman_no_local_collapsing.omg`: 8 concrete zero-axiom
  Cauchy `Real` Perelman non-collapsing and Bishop–Gromov 3D volume theorems:
  parabolic scale invariance of `R * r^2` and `Vol / r^3`
  (`parabolic_rescale_curv_radius_invariant`,
  `parabolic_rescale_volume_ratio_invariant`), scale invariance of 3D
  `kappa`-non-collapsing (`kappa_noncollapsing_scale_invariant`), thin-collapse
  refutation (`kappa_noncollapsing_prevents_collapse`), Bishop–Gromov 3D volume
  ratio transitivity and exact `2^3 = 8` doubling bound
  (`bishop_gromov_3d_ratio_trans`, `bishop_gromov_3d_doubling_eight`),
  Perelman `W`-entropy integrand scale invariance
  (`perelman_w_entropy_scale_invariance`), and canonical neighborhood extinction
  diameter shrinkage (`canonical_neighborhood_diameter_shrinks`).
- `poincare/concrete_hamilton_maximum_principle_tensors.omg`: 10 concrete
  zero-axiom Cauchy `Real` Hamilton (1982) 3D curvature-operator ODE
  (`dM/dt = M^2 + M^#`) and pinching-cone invariance theorems: positive
  curvature-operator cone invariance (`hamilton_3d_pos_curv_cone_preserved`),
  exact eigenvalue-difference reaction identity (`hamilton_3d_order_diff_identity`),
  3D nonnegative Ricci cone preservation (`hamilton_3d_ricci_sum_identity`,
  `hamilton_3d_nonneg_ricci_cone_preserved`: `Ric >= 0` preserved in dim 3),
  exact minimum-eigenvalue ratio monotonicity (`hamilton_3d_min_ratio_identity`,
  `hamilton_3d_min_ratio_nondecreasing`: `d(m1/S)/dt >= 0`), Hamilton `S^3`
  pinching improvement (`hamilton_3d_pinching_gap_identity`,
  `hamilton_3d_pinching_ratio_improves`: `d((m3 - m1)/S)/dt <= 0` under `Ric >= 0`),
  and exact tensor-to-scalar Riccati blowup bridge
  (`hamilton_3d_ricci_norm_sq_eq_twice_dot_trace`: `|Ric|^2 == 2*dot_S`, and
  `hamilton_3d_dot_trace_dominates_riccati`: `2*S^2 <= 3*dot_S`).
- `poincare/concrete_neck_pinch_and_standard_solution.omg`: 9 concrete
  zero-axiom Cauchy `Real` Perelman `epsilon`-neck and surgery-finiteness
  theorems: round `S^2(r) x R` cylinder scaling and Ricci ratio
  (`cylinder_s2xr_scalar_radius_scaling`, `cylinder_s2xr_ricci_norm_sq_eq`),
  exact traceless-Ricci gap (`cylinder_traceless_ricci_gap`) and strict
  `epsilon`-neck separation from round `S^3`
  (`epsilon_neck_separated_from_round_s3`: `5*R^2 <= 12*|Ric|^2` for `eps <= 1/12`),
  shrinking-cylinder semigroup and extinction time
  (`shrinking_cylinder_radius_composition`,
  `shrinking_cylinder_extinction_time`: `T = (1/2) * r_0^2`), cross-sectional
  area-curvature invariant (`cylinder_area_scalar_invariant`), and Perelman's
  surgery volume-drop quantum finite surgery count bound
  (`trace_volume_defect_telescopes`, `surgery_volume_trace_budget_bound`,
  `perelman_finite_surgery_count_bound`:
  `of_nat(N_surg) <= (V_init + t_max * rate) * inv_clamped(delta_v, b)`).
- `poincare/concrete_sphere_recognition_and_gluing.omg`: 10 concrete zero-axiom
  Cauchy `Real`/`Quat` 3D topological sphere-recognition and two-ball gluing
  theorems: closed 3-ball embeddings into northern and southern hemispheres
  (`ball3_to_north_hemisphere`, `ball3_to_south_hemisphere`), exact equator `S^2`
  two-ball gluing identity `B^3_+ U_{id_{S^2}} B^3_- == S^3`
  (`stereo_south_inv_on_equator`, `stereo_north_inv_on_equator`,
  `two_ball_equator_gluing_match`), global singularity-free hemisphere-to-ball
  homeomorphisms (`north_hemisphere_fwd_in_ball3`,
  `south_hemisphere_homeo_ball3`), and Reeb height-function level-sphere and
  unique-pole characterization (`reeb_height_level_sphere_radius_sq`,
  `reeb_unique_north_pole_dist_zero`, `reeb_unique_south_pole_dist_zero`).
- `poincare/concrete_kneser_milnor_prime_decomp.omg`: 9 concrete zero-axiom
  Kneser–Milnor 3-manifold prime-decomposition algebra theorems: connected-sum
  invariant homomorphisms (`sum_betti1_append`, `sum_aspherical_count_append`,
  `sum_nontrivial_count_append`, `sum_finite_pi1_order_append`), `S^3` identity
  stripping (`strip_spheres_preserves_nontrivial`,
  `strip_spheres_empty_of_zero_nontrivial`), Kneser strict prime-splitting
  descent (`kneser_prime_split_strict_descent`), nonvanishing finite `|pi_1|`
  order (`sum_finite_pi1_order_nonzero`), and end-to-end 3D Poincaré
  prime-decomposition-to-`S^3` assembly (`poincare_prime_decomposition_forces_s3`).
- `poincare/concrete_perelman_l_geometry_and_monotonicity.omg`: 9 concrete
  zero-axiom Cauchy `Real` Perelman `L`-length, reduced distance, reduced-volume
  monotonicity, and `kappa`-noncollapsing theorems
  (`perelman_l_integrand_parabolic_scaling`,
  `perelman_reduced_distance_scale_invariant`,
  `perelman_reduced_volume_density_scale_invariant`, exact Euclidean Gaussian
  reduced distance `euclidean_reduced_distance_quadratic`: `l = |q|^2 / (4*tau)`,
  `perelman_l_length_nonneg_of_nonneg_curv`, reduced-volume monotonicity chain
  `reduced_volume_monotone_chain` / `reduced_volume_le_euclidean_unit`, and
  constructive Perelman `kappa`-noncollapsing
  `perelman_kappa_noncollapsing_from_reduced_volume` /
  `perelman_monotone_noncollapsing_budget`).
- `poincare/concrete_spherical_space_forms_and_quaternions.omg`: 10 concrete
  zero-axiom Cauchy `Real`/`Quat` 3D spherical space form `S^3 / Gamma` and
  `SU(2)`/`SO(4)` theorems (`unit_quat_left_action_isometry`,
  `unit_quat_right_action_isometry`, `so4_double_cover_action_isometry`, exact
  free-action fixed-point-free theorem on `S^3`:
  `unit_quat_displacement_norm_sq` / `unit_quat_fixed_point_forces_identity`,
  antipodal `RP^3` separation `rp3_antipodal_involution_separation`, covering
  volume law `spherical_quotient_volume_identity` / `lens_space_volume_formula`,
  volume-gap `S^3` recognition `nontrivial_spherical_quotient_volume_le_half_s3`:
  `Vol(S^3 / Gamma) <= (1/2) * Vol(S^3)` for `|Gamma| >= 2`, and Yamabe scale
  invariance `spherical_space_form_yamabe_scale_invariance`).
- `poincare/concrete_perelman_pseudolocality_and_shi_estimates.omg`: 8 concrete
  zero-axiom Cauchy `Real` Shi local derivative, Perelman pseudolocality,
  Bonnet–Myers, and finite-time extinction diameter-collapse theorems
  (`shi_first_derivative_parabolic_scaling`,
  `shi_second_derivative_parabolic_scaling`, `shi_bernstein_gradient_bound`,
  `perelman_pseudolocality_terminal_ceiling`,
  `perelman_pseudolocality_scale_invariance`,
  `bonnet_myers_3d_pinched_diameter_bound`, finite-time extinction diameter
  collapse `perelman_extinction_diameter_collapse`:
  `diam^2 <= (2*pi^2 / c) * (T - t)`, and
  `hamilton_compactness_scale_normalized_bound`).
- `poincare/concrete_hamilton_harnack_and_ancient_solutions.omg`: 9 concrete
  zero-axiom Cauchy `Real` Hamilton differential Harnack and Perelman ancient
  `kappa`-solution theorems (`hamilton_harnack_trace_nonneg_curvature_rate`:
  `0 <= dR/dt + R/t ==> 0 <= t*dR/dt + R`, integrated Harnack ratio bounds
  `hamilton_harnack_upper_ratio` / `hamilton_harnack_lower_ratio`, inductive
  ancient-solution monotonicity chain
  `ancient_solution_harnack_scalar_nondecreasing`: `R(t_0) <= R(t_N)`, exact
  ancient shrinking 3-sphere profile `R(tau) = 3 / tau`
  (`ancient_shrinking_sphere_scale_product`,
  `ancient_shrinking_sphere_difference_identity`,
  `ancient_shrinking_sphere_monotone_in_backward_time`), inductive Perelman
  `kappa`-solution exponential curvature-ratio chain
  `perelman_kappa_solution_curvature_ratio_chain`: `R_N <= C^N * R_0`, and
  ancient volume-ratio noncollapsing obstruction
  `perelman_ancient_volume_ratio_noncollapsing_obstruction`: `kappa <= eps`).
- `poincare/concrete_van_kampen_and_fundamental_group.omg`: 11 concrete
  zero-axiom Seifert–van Kampen free-product loop-word and fundamental-group
  theorems over nested non-recursive + recursive ADTs (`LoopOrigin`,
  `LoopLetter`, `FreeWord`, exercising `Omega #31255`): free-product monoid and
  homomorphism laws (`word_concat_empty_right`, `word_concat_assoc`,
  `word_length_concat`, `nontrivial_count_concat`), trivial-word reduction
  (`reduce_trivial_empty_of_zero_nontrivial`), open-cover contraction
  (`collapse_left_eliminates_left_generators`,
  `collapse_left_eliminates_intersection`,
  `collapse_right_after_left_zero_nontrivial`), Seifert–van Kampen
  simple-connectivity gluing (`seifert_van_kampen_simple_connectivity_gluing`),
  two-ball hemisphere cover `pi_1(S^3) == 1` (`s3_two_ball_cover_simply_connected`),
  and connected-sum simple-connectivity descent
  (`connected_sum_trivial_pi1_descends_to_summands`:
  `pi_1(M_1 # M_2) == 1 ==> pi_1(M_1) == 1 AND pi_1(M_2) == 1`).
- `poincare/concrete_perelman_w_entropy_and_surgery.omg`: 7 concrete
  zero-axiom Cauchy `Real` Perelman `F`-functional, `W`-entropy, and surgery
  count theorems: `F`-functional and `W`-entropy gradient-flow monotonicity
  (`perelman_f_functional_monotone_rate`, `perelman_w_entropy_monotone_rate`),
  exact parabolic scale invariance of the `W`-entropy integrand
  (`perelman_w_entropy_scale_invariance`), inductive conjugate-heat probability
  conservation (`perelman_conjugate_heat_probability_conserved`:
  `sum u_k dV_k == 1`), inductive surgery-modified `W`-entropy monotonicity
  chain (`perelman_w_entropy_monotone_chain_with_surgery`:
  `W(t_0) - sum drop_k <= W(t_N)`), and Perelman's finite-surgery count theorem
  (`perelman_finite_surgery_volume_lower_bound`,
  `perelman_finite_surgery_count_bound`: `of_nat(N) <= Vol_0 / delta_min`).
- `poincare/concrete_cheeger_gromov_and_canonical_neighborhoods.omg`: 8 concrete
  zero-axiom Cauchy `Real` Hamilton–Ivey pinching, Perelman `epsilon`-neck, and
  canonical-neighborhood theorems: Hamilton–Ivey 3D pinching dominance
  (`hamilton_ivey_pinching_curvature_dominance`: `|nu| <= eps * R`), Perelman
  `epsilon`-neck two-sided curvature & radius-scale sandwiches
  (`epsilon_neck_scalar_curvature_pinching`, `epsilon_neck_radius_scale_ratio`),
  exact `epsilon`-neck collar volume identity & lower bound
  (`epsilon_neck_collar_volume_identity`,
  `epsilon_neck_collar_volume_lower_bound`), inductive bounded-curvature-at-
  bounded-distance upper & lower chains
  (`canonical_neighborhood_upper_curvature_chain`,
  `canonical_neighborhood_lower_curvature_chain`), and surgery-cap convex-blend
  positive scalar curvature floor preservation
  (`surgery_cap_gluing_positive_scalar_floor`).
- `poincare/concrete_3manifold_triangulations_and_pachner.omg`: 7 concrete
  zero-axiom Peano `Nat` closed 3-manifold triangulation and bistellar Pachner
  move theorems (exercising `Omega #31255` non-recursive `PachnerMove` inside
  recursive `PachnerSeq`): exact 3-manifold edge-vertex-tetrahedron balance
  (`closed_3manifold_edge_balance`: `F == 2*T` & `V + F == E + T` ==> `E == V + T`),
  minimal `S^3 = partial Delta^4` `(5, 10, 10, 5)` verification
  (`s3_boundary_4simplex_valid_closed_3manifold`), Pachner `1-4` and `2-3` move
  invariance (`pachner_1_4_preserves_invariants`,
  `pachner_2_3_preserves_invariants`, `pachner_step_preserves_invariants`),
  inductive arbitrary Pachner-sequence PL invariance
  (`pachner_sequence_preserves_closed_3manifold_invariants`), and arbitrary PL
  triangulation invariants of `S^3`
  (`s3_arbitrary_pachner_pl_triangulation_invariants`).
- `poincare/concrete_morse_theory_and_heegaard_splittings.omg`: 8 concrete
  zero-axiom Peano `Nat` 3-manifold Morse theory and Heegaard splitting theorems
  (exercising `Omega #31255` non-recursive `HandleBirth` inside recursive
  `HandleSeq`): exact Morse–Smale rank-nullity Euler–Poincaré identity
  (`morse_euler_poincare_identity`), 3D Poincaré-duality Euler vanishing
  (`morse_poincare_duality_forces_euler_zero`: `c0 + c2 == c1 + c3`), genus-`g`
  Heegaard Euler vanishing (`heegaard_splitting_euler_zero`), handle-pair birth
  and inductive sequence invariance (`morse_handle_birth_preserves_euler`,
  `morse_sequence_preserves_euler_zero`), Reeb sphere recognition
  (`reeb_sphere_handle_recognition`), and Haken connected-sum genus-0 summand
  descent (`heegaard_connected_sum_euler_zero`,
  `heegaard_genus_zero_summands_are_spheres`).
- `poincare/concrete_thurston_geometrization_and_hyperbolic_volume.omg`: 6
  concrete zero-axiom Cauchy `Real` Thurston 3D geometrization, Gromov
  simplicial volume, Mostow–Prasad rigidity, and 2D Gauss–Bonnet theorems:
  connected-sum simplicial volume additivity (`gromov_simplicial_volume_append`),
  Gromov–Thurston hyperbolic proportionality
  (`gromov_thurston_volume_proportionality`), hyperbolic JSJ obstruction to
  `S^3` homeomorphism (`hyperbolic_piece_forbids_s3_homeomorphism`),
  Mostow–Prasad no-nontrivial-self-covering theorem
  (`mostow_prasad_no_nontrivial_self_cover`), and 2D Gauss–Bonnet cross-sectional
  `S^2` neck area sandwich (`gauss_bonnet_2sphere_area_upper_bound`,
  `gauss_bonnet_2sphere_area_lower_bound`).
- `poincare/concrete_poincare_alexander_duality_and_betti.omg`: 9 concrete
  zero-axiom 3D algebraic-topology theorems over Peano `Nat` and Cauchy `Real`:
  Poincaré duality Euler vanishing (`poincare_duality_3manifold_euler_zero`),
  Hurewicz + Poincaré duality homology-3-sphere deduction
  (`hurewicz_simply_connected_forces_homology_sphere`), connected-sum first
  Betti additivity (`connected_sum_b1_additive_append`) and zero-descent to
  prime summands (`connected_sum_b1_zero_descends_to_head_and_tail`,
  `connected_sum_split_b1_zero`), exact Mayer–Vietoris `D^3 U_{S^2} D^3 = S^3`
  gluing (`mayer_vietoris_two_ball_gluing_s3_betti`), lens-space `L(p, q)`
  torsion separation from `S^3`
  (`lens_space_non_simply_connected_torsion_obstruction`), and closed orientable
  3-manifold total Betti rank characterization
  (`closed_3manifold_total_betti_rank`,
  `total_betti_two_forces_homology_sphere`).
- `poincare/concrete_perelman_extinction_width_minmax.omg`: 7 concrete
  zero-axiom Cauchy `Real` Perelman / Colding–Minicozzi finite-time extinction
  and homotopy-width min-max decay theorems: negative drift dominance
  (`colding_minicozzi_width_rate_dominance`), inductive uniform step decay
  identity (`width_uniform_step_decay_identity`), explicit finite extinction
  horizon (`perelman_finite_extinction_time_bound`: `T <= W_0 / c_drop`),
  non-extinction contradiction past the horizon
  (`non_extinction_contradiction_past_horizon`), inductive surgery-accelerated
  extinction chain over arbitrary `ExtinctionStepList`
  (`surgery_width_loss_decomposition`,
  `surgery_accelerated_extinction_time_bound`), and isoperimetric
  width-to-volume extinction bridge
  (`isoperimetric_width_volume_extinction_bridge`).
- `poincare/concrete_hamilton_3d_pinching_and_sphere_theorem.omg`: 5 concrete
  zero-axiom Cauchy `Real` Hamilton 1982 3D positive Ricci pinching & sphere
  theorems: exact 3D trace-free Ricci squared-norm identity
  (`trace_free_ricci_norm_exact_identity`: `sum (3*lam_i - R)^2 == 3 * sum
  (lam_i - lam_j)^2`), trace-free vanishing implies zero eigenvalue gaps
  (`trace_free_ricci_zero_forces_zero_eigenvalue_gaps`), Hamilton pinching
  ratio lower/upper bounds (`hamilton_pinching_preserves_positive_ricci_and_upper_bound`:
  `eps*R <= lam_i <= (1 - 2*eps)*R`), inductive pinching contraction chain
  (`hamilton_pinching_contraction_chain`), and Einstein positive-scalar
  constant-curvature `S^3` identification
  (`einstein_3manifold_positive_constant_curvature`).
- `poincare/concrete_perelman_surgery_collar_and_connected_sum.omg`: Concrete
  zero-axiom Perelman Ricci-flow surgery collar volume drop,
  `kappa`-noncollapsing uniform neck-volume floor, inductive finite surgery
  count bound, and connected-sum component multiset / `S^3` monoid-unit &
  extinction recognition theorems (`perelman_surgery_collar_volume_drop`,
  `perelman_kappa_noncollapsing_neck_floor`,
  `perelman_surgery_chain_volume_bound`, `perelman_finite_surgery_count_bound`,
  `separating_surgery_split_non_s3_add`, `separating_surgery_split_handles_add`,
  `connected_sum_s3_unit_invariance`, `nonseparating_surgery_cuts_one_handle`,
  `perelman_extinction_recognizes_s3_handles_zero`,
  `perelman_extinction_s3_list_is_monoid_unit`).
- `poincare/concrete_perelman_reduced_volume_and_diffeo_stability.omg`: Concrete
  zero-axiom Cauchy `Real` Perelman reduced-volume monotonicity chain
  (`perelman_reduced_volume_monotone_chain`: `\tilde{V}(\tau_final) <=
  \tilde{V}(\tau_0) <= 1`), reduced-volume to `kappa`-noncollapsing bridge
  (`perelman_reduced_volume_implies_kappa_noncollapsing`:
  `(v_tilde_min / c_gauss) * r^3 <= vol_ball`), bilipschitz diffeomorphism
  metric-perturbation composition and 3D volume cube distortion
  (`bilipschitz_factor_compose_identity`, `bilipschitz_metric_stability_compose`,
  `bilipschitz_volume_distortion_cube`), and inductive connected-sum gluing
  Euler characteristic vanishing (`connected_sum_euler_gluing_identity`,
  `connected_sum_euler_zero_chain`).
- `poincare/concrete_dehn_surgery_and_alexander_seifert.omg`: Concrete
  zero-axiom 3-manifold Dehn-surgery boundary-torus slope intersection algebra
  and `SL(2, Z)` Dehn-twist invariance (`dehn_slope_det_antisymm`,
  `dehn_slope_twist_invariant`, `dehn_surgery_one_over_n_homology_sphere`),
  2x2 Seifert matrix symmetrization (`seifert_symmetrized_bilinear_symmetry`),
  exact Alexander polynomial palindromic symmetry for every genus-1 knot
  (`alexander_poly_palindromic_symmetry`: `t^2 * \Delta_K(t^{-1}) ==
  \Delta_K(t)`), exact trefoil knot Alexander polynomial
  (`trefoil_alexander_polynomial_exact`: `\Delta_{3_1}(t) == t^2 - t + 1`,
  `trefoil_alexander_at_one`), and Lickorish–Wallace framed-link component and
  genus additivity (`framed_link_concat_genus_and_count_additive`).
- `poincare/concrete_ricci_flow_maximum_principle_and_scalar_blowup.omg`:
  Concrete zero-axiom Cauchy `Real` 3D Ricci-curvature Lagrange identity and
  Cauchy–Schwarz inequality (`ricci_3d_cauchy_schwarz_identity`,
  `ricci_3d_cauchy_schwarz_scalar_sq_le_three_ric_sq`: `R^2 <= 3 * |Ric|^2`),
  exact 3D finite-time curvature singularity horizon
  (`ricci_3d_finite_blowup_horizon`: `T <= (3/2) / R_0`), Hamilton's Riccati
  ODE lower barrier (`ricci_3d_scalar_ode_lower_bound`), and inductive weak
  maximum-principle scalar-minimum monotonicity chain
  (`ricci_scalar_min_monotone_chain`).
- `poincare/concrete_bochner_weitzenbock_and_ricci_solitons.omg`: Concrete
  zero-axiom Cauchy `Real` Bochner–Weitzenböck harmonic 1-form vanishing
  (`bochner_harmonic_one_form_vanishing`: `b_1(M) = 0`), 3D gradient Ricci
  soliton trace & trace-free balancing + steady Bryant soliton scalar cap
  (`gradient_ricci_soliton_trace_and_trace_free_balance`:
  `R + Delta(f) == 3*lambda` & `|Hess_0(f)|^2 == |Ric_0|^2`,
  `bryant_steady_soliton_scalar_cap`), Perelman `F`-functional gradient-flow
  monotonicity & soliton stationarity characterization
  (`perelman_f_functional_gradient_flow_chain`,
  `perelman_f_functional_stationary_forces_soliton`), and Bonnet–Myers
  positive-Ricci diameter / finite fundamental-group degree bounds
  (`bonnet_myers_diameter_and_sq_ceiling`,
  `bonnet_myers_finite_fundamental_group_bound`).
- `poincare/concrete_perelman_reduced_length_and_colding_minicozzi.omg`:
  Concrete zero-axiom Cauchy `Real` Perelman `L`-length kinetic-energy lower
  bound (`perelman_l_length_ge_kinetic_energy`) and exact parabolic scale
  invariance of reduced length (`perelman_reduced_length_scaling_invariant`:
  `(sqrt_lam * L) / (sqrt_lam * 2*sqrt_tau) == L / (2*sqrt_tau)`), Perelman's
  `l_min(tau) <= 3/2` barrier (`perelman_reduced_length_three_halves_barrier`),
  Colding–Minicozzi quadratic area-width extinction horizon
  (`colding_minicozzi_quadratic_extinction_horizon`), and 3D Bishop–Gromov
  relative volume comparison monotonicity chain
  (`bishop_gromov_relative_volume_monotone_chain`: `vol_ball <= vol_model`).
- `poincare/concrete_kleiner_lott_cutoff_and_bryant_uniqueness.omg`: Concrete
  zero-axiom Cauchy `Real` Kleiner–Lott surgery cutoff-scale hierarchy
  (`kleiner_lott_cutoff_scale_hierarchy`: `h_surg <= r_canon` and
  `r_canon^{-2} <= h_surg^{-2}`), Shi local curvature-derivative estimate
  parabolic scaling invariance (`shi_derivative_estimate_parabolic_scaling`),
  smooth convex-blend neck-to-cap metric sandwich
  (`surgery_neck_cap_metric_sandwich`), and Perelman's
  No-Accumulation-of-Surgery-Times theorem
  (`surgery_slab_time_decomposition`,
  `surgery_time_partition_sum_and_horizon`: `of_nat(N_surg) <= T_max / tau_min`).
- `poincare/concrete_3d_weyl_vanishing_and_yamabe_conformal.omg`: Concrete
  zero-axiom Cauchy `Real` 3D Weyl tensor vanishing & exact Schouten curvature
  inversion (`riemann_3d_schouten_inversion`,
  `riemann_3d_ricci_to_sectional_roundtrip`: `K_ij == (1/2)*(r_i + r_j - r_k)`),
  3D Einstein implies constant sectional curvature
  (`riemann_3d_einstein_implies_constant_sectional`), 3D Ricci half-pinching
  implies positive sectional curvature
  (`ricci_3d_half_pinching_implies_positive_sectional`), and 3D Yamabe
  conformal scalar positivity & inductive `u^6` volume homogeneity
  (`yamabe_3d_conformal_scalar_positivity`, `conformal_3d_volume_scale_chain`).
- `poincare/concrete_3d_hamilton_ivey_pinching_and_volume_collapsing.omg`:
  Concrete zero-axiom Cauchy `Real` 3D Hamilton–Ivey curvature pinching cone
  sandwiches (`hamilton_ivey_3d_pinching_cone_bound`: `R <= 6*mu` and
  `mu <= (1/2)*R + 2*eps*R`), Perelman `kappa`-noncollapsing to
  Cheeger–Gromov–Taylor injectivity-radius floor
  (`perelman_kappa_to_injectivity_radius_floor`), Cheeger–Gromov blowup-scale
  curvature normalization (`cheeger_gromov_normalized_curvature_bound`), and
  connected-sum prime-piece surgery volume conservation
  (`connected_sum_piece_volume_conservation`).
- `poincare/concrete_hamilton_3d_curvature_ode_and_perelman_w_entropy.omg`:
  Concrete zero-axiom Cauchy `Real` Hamilton 1982 3D curvature operator
  reaction ODE trace identity & lower bound (`hamilton_3d_trace_reaction_identity`:
  `6*S' == 4*S^2 + D >= 4*S^2`), exact eigenvalue-gap evolution
  (`hamilton_3d_gap_evolution_identity`), Hamilton 1982 pinching monotonicity
  theorem (`hamilton_3d_pinching_monotonicity`:
  `(l3 - l1)'*S - (l3 - l1)*S' == -(l3 - l1)*(l3*(l2 - l1) + l2*(l1 + 2*l2)) <= 0`),
  Perelman `W`-entropy parabolic scale invariance & inductive Fisher-information
  monotonicity chain (`perelman_w_entropy_scale_invariant`,
  `perelman_w_entropy_monotone_chain`), and Schoen–Yau 1979 3D minimal-surface
  stability positive-Euler-characteristic obstruction
  (`schoen_yau_stable_minimal_surface_positive_euler`).
- `poincare/reduction.omg`: Complete 20-theorem 3D Poincaré reduction spine
  discharging all 7 statement-level and 29 reduction-level assumptions
  (including `dne` via `boundary let classical_excluded_middle` and
  `noncompact_top_homology_zero` via gallery-chain vanishing; 0 open spine
  assumptions; 5 deep upstream frontier pillars explicitly audited in
  `ledger.json`).
- `ledger.json`: Machine-audited open-assumption ledger for `riemann/` and
  `poincare/`.
- `corpus.json`: Declarative list of all checked positive modules and negative
  (refusal) mutation controls.
- `check/`: Pure-Omega verifier (`build.omg`, `main.omg`, `shared/`) built
  solely on `{omega}` and `{system}`. Runs `omega --check --verify` on every
  module, runs all refusal controls, audits `ledger.json`, enforces the
  repository ban on Python and other scripting languages (`--ban-check`), and
  provides declaration discovery (`--find`, `--show`).

## Running Checks

```text
omega build --build-dir target/native-check native/check/build.omg
./target/native-check/native_check --omega /path/to/omega
```

Focused runs and discovery:

```text
./target/native-check/native_check --only quotient_rationals
./target/native-check/native_check --ledger-only
./target/native-check/native_check --ban-check
./target/native-check/native_check --find qrat_mul_comm
./target/native-check/native_check --show qrat_mul_comm
```
