#!/usr/bin/env python3
"""Verify the native, Lean-free Omega formalization corpus under `native/`.

Checks every module under `native/` with `omega --check --verify`, runs
positive and negative (refusal) controls for each layer so weakened checkers
or silently skipped definitions are caught immediately, and audits the
explicit open-assumption ledger (`native/ledger.json`).
"""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import subprocess
import sys
import tempfile

NATIVE_DIR = pathlib.Path(__file__).resolve().parent
PROOFS_DIR = NATIVE_DIR.parent
DEFAULT_OMEGA_CANDIDATES = [
    pathlib.Path("/home/antigravity/CathedralOS/Omega/.agents/worktree/worker-1/target/release/omega"),
    pathlib.Path("/home/antigravity/CathedralOS/Omega/target/release/omega"),
]

# Modules checked directly (either standalone or via a root import stub so
# package-root relative imports like `use mathematics/...` resolve uniformly).
MODULES = [
    ("mathematics/foundation/logic.omg", False),
    ("mathematics/foundation/classical.omg", True),
    ("mathematics/algebra/structures.omg", False),
    ("mathematics/algebra/ordered.omg", True),
    ("mathematics/algebra/ordered_laws.omg", True),
    ("mathematics/algebra/ordered_ring_laws.omg", True),
    ("mathematics/analysis/filters.omg", False),
    ("mathematics/combinatorics/finite_lists.omg", False),
    ("mathematics/numbers/real_embed.omg", False),
    ("mathematics/numbers/quotient_reals.omg", True),
    ("mathematics/numbers/quotient_rationals.omg", True),
    ("mathematics/numbers/integers.omg", True),
    ("mathematics/numbers/nat_int_order.omg", True),
    ("mathematics/numbers/rationals.omg", True),
    ("mathematics/numbers/rat_field_order.omg", True),
    ("mathematics/numbers/complex.omg", True),
    ("mathematics/numbers/complex_ring.omg", True),
    ("mathematics/number_theory/divisibility.omg", True),
    ("mathematics/number_theory/euclidean.omg", False),
    ("mathematics/number_theory/congruences.omg", True),
    ("mathematics/number_theory/zmod_and_characters.omg", True),
    ("mathematics/topology/spaces.omg", True),
    ("mathematics/topology/homotopy_and_homeo.omg", True),
    ("riemann/statements.omg", True),
    ("riemann/heights.omg", True),
    ("riemann/twisted_lattice.omg", True),
    ("riemann/covolume.omg", True),
    ("riemann/covolume_clearing.omg", True),
    ("riemann/isometry.omg", False),
    ("riemann/second_moment.omg", False),
    ("riemann/short_and_enough.omg", False),
    ("riemann/short_restriction.omg", True),
    ("riemann/threshold.omg", True),
    ("riemann/weighted_spread.omg", True),
    ("riemann/ramification_tower.omg", True),
    ("riemann/projection_construction.omg", True),
    ("riemann/prime_sums.omg", False),
    ("riemann/weighted_pnt.omg", True),
    ("riemann/main_inequality.omg", True),
    ("riemann/one_sided_bound.omg", True),
    ("riemann/zero_criterion.omg", True),
    ("riemann/reflection_direct.omg", True),
    ("riemann/tauberian_pnt.omg", True),
    ("riemann/criterion_primitive.omg", True),
    ("riemann/criterion_orders_and_twists.omg", True),
    ("riemann/character_conductor.omg", True),
    ("riemann/criterion_budgets_and_heights.omg", True),
    ("riemann/reduction.omg", True),
    ("poincare/statements.omg", True),
    ("poincare/compactness.omg", True),
    ("poincare/smoothing.omg", True),
    ("poincare/width_control.omg", True),
    ("poincare/barrier.omg", True),
    ("poincare/classification.omg", True),
    ("poincare/atlas.omg", True),
    ("poincare/alexander_cone.omg", True),
    ("poincare/cylinder_and_flanks.omg", True),
    ("poincare/binary_normalize.omg", True),
    ("poincare/event_times.omg", True),
    ("poincare/isotopy_trace.omg", True),
    ("poincare/secants.omg", True),
    ("poincare/metric_evolution.omg", True),
    ("poincare/atlas_straightening.omg", True),
    ("poincare/neck_quotient.omg", True),
    ("poincare/descent_and_straighten.omg", True),
    ("poincare/minmax_and_radial.omg", True),
    ("poincare/singular_and_shell.omg", True),
    ("poincare/reduction.omg", True),
    ("main.omg", False),
]

# Negative (refusal) controls: each entry mutates a checked module in a scratch
# file and asserts that `omega --check --verify` exits nonzero with the
# expected kernel/checker diagnostic fragment.
NEGATIVE_CONTROLS = [
    {
        "name": "logic_bad_witness",
        "source": "mathematics/foundation/logic.omg",
        "old": "): False() = refute(witness);",
        "new": "): False() = witness;",
        "expect": "TypeMismatch",
    },
    {
        "name": "algebra_missing_assoc_citation",
        "source": "mathematics/algebra/structures.omg",
        "old": "    Structure::combine_assoc(inverse_factor, factor, right);\n",
        "new": "",
        "expect": "no available equality proves the stated Identity",
    },
    {
        "name": "algebra_missing_helper_premise",
        "source": "mathematics/algebra/structures.omg",
        "old": "    Structure::right_inverse(value);\n",
        "new": "",
        "expect": "a cited law's premise is not established at its citation",
    },
    {
        "name": "ordered_swapped_squeeze_proofs",
        "source": "mathematics/algebra/ordered.omg",
        "old": (
            "        le_of_not_gt(value, target, not_gt),\n"
            "        le_of_not_gt(target, value, not_lt)"
        ),
        "new": (
            "        le_of_not_gt(target, value, not_lt),\n"
            "        le_of_not_gt(value, target, not_gt)"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "finite_lists_swapped_product_factors",
        "source": "mathematics/combinatorics/finite_lists.omg",
        "old": (
            "                each_factor_nonzero(head),\n"
            "                finite_product_nonzero::<u, w, v, Carrier, Element>(\n"
            "                    one, mul, factor, Nonzero, one_nonzero, mul_nonzero, each_factor_nonzero, tail\n"
            "                )"
        ),
        "new": (
            "                finite_product_nonzero::<u, w, v, Carrier, Element>(\n"
            "                    one, mul, factor, Nonzero, one_nonzero, mul_nonzero, each_factor_nonzero, tail\n"
            "                ),\n"
            "                each_factor_nonzero(head)"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "complex_ring_missing_neg_mul_neg",
        "source": "mathematics/numbers/complex_ring.omg",
        "old": "    |structures|::ring_neg_mul_neg::<R, Ring>(left_im, right_im);\n",
        "new": "",
        "expect": "no available equality proves the stated Identity",
    },
    {
        "name": "complex_ring_missing_half_premise",
        "source": "mathematics/numbers/complex_ring.omg",
        "old": "    requires |proof|::Identity::<R>(Ring::add(half, half), Ring::one())\n",
        "new": "",
        "expect": "no available equality proves the stated Identity",
    },
    {
        "name": "divisibility_dropped_conjugate_involution",
        "source": "mathematics/number_theory/divisibility.omg",
        "old": (
            "        conjugate_involutive_induced(\n"
            "            character,\n"
            "            divisor,\n"
            "            conjugate_preserves_induced(conjugate_char(character), divisor, induced_conj)\n"
            "        )"
        ),
        "new": "        induced_conj",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "topology_wrong_summand_case_in_van_kampen",
        "source": "mathematics/topology/spaces.omg",
        "old": (
            "                            van_kampen_tail_simply_connected(\n"
            "                                PrimeSummand::SphereForm,"
        ),
        "new": (
            "                            van_kampen_tail_simply_connected(\n"
            "                                PrimeSummand::HandleS2xS1,"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "riemann_swapped_strip_bounds",
        "source": "riemann/statements.omg",
        "old": (
            "        nontrivial_zeta_zero_pos_re(point, is_zero, not_trivial, not_one),\n"
            "        nontrivial_zeta_zero_re_lt_one(point, is_zero, not_trivial, not_one),"
        ),
        "new": (
            "        nontrivial_zeta_zero_re_lt_one(point, is_zero, not_trivial, not_one),\n"
            "        nontrivial_zeta_zero_pos_re(point, is_zero, not_trivial, not_one),"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "riemann_reduction_swapped_theorem_bounds",
        "source": "riemann/reduction.omg",
        "old": (
            "            theorem_c_lower_bound(datum),\n"
            "            theorems_ab_upper_bound(datum)"
        ),
        "new": (
            "            theorems_ab_upper_bound(datum),\n"
            "            theorem_c_lower_bound(datum)"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_swapped_closed_and_simply_connected",
        "source": "poincare/statements.omg",
        "old": (
            "        homotopy_sphere_is_closed(manifold, homotopy_eq),\n"
            "        homotopy_sphere_is_simply_connected(manifold, homotopy_eq)"
        ),
        "new": (
            "        homotopy_sphere_is_simply_connected(manifold, homotopy_eq),\n"
            "        homotopy_sphere_is_closed(manifold, homotopy_eq)"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "filters_swapped_max_bounds",
        "source": "mathematics/analysis/filters.omg",
        "old": (
            "        p_ge(point, le_trans(n1, max_fn(n1, n2), point, le_max_left(n1, n2), above)),\n"
            "        q_ge(point, le_trans(n2, max_fn(n1, n2), point, le_max_right(n1, n2), above))"
        ),
        "new": (
            "        p_ge(point, le_trans(n1, max_fn(n1, n2), point, le_max_right(n1, n2), above)),\n"
            "        q_ge(point, le_trans(n2, max_fn(n1, n2), point, le_max_left(n1, n2), above))"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "heights_swapped_prod_factors",
        "source": "riemann/heights.omg",
        "old": (
            "                each_bounded(head),\n"
            "                height_le_prod::<Index, PlaceIso, Real, Complex>(\n"
            "                    real_zero,\n"
            "                    real_add,\n"
            "                    complex_one,\n"
            "                    complex_mul,\n"
            "                    HeightLe,\n"
            "                    height_one,\n"
            "                    height_mul,\n"
            "                    bound_of,\n"
            "                    family,\n"
            "                    each_bounded,\n"
            "                    tail\n"
            "                )"
        ),
        "new": (
            "                height_le_prod::<Index, PlaceIso, Real, Complex>(\n"
            "                    real_zero,\n"
            "                    real_add,\n"
            "                    complex_one,\n"
            "                    complex_mul,\n"
            "                    HeightLe,\n"
            "                    height_one,\n"
            "                    height_mul,\n"
            "                    bound_of,\n"
            "                    family,\n"
            "                    each_bounded,\n"
            "                    tail\n"
            "                ),\n"
            "                each_bounded(head)"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "twisted_lattice_swapped_ratio_heights",
        "source": "riemann/twisted_lattice.omg",
        "old": (
            "            height_of_covolume_and_index(h_cov, h_idx),\n"
            "            height_of_chain_determinant_ratio"
        ),
        "new": (
            "            height_of_chain_determinant_ratio,\n"
            "            height_of_covolume_and_index(h_cov, h_idx)"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "one_sided_bound_swapped_eventual_filters",
        "source": "riemann/one_sided_bound.omg",
        "old": (
            "        ev_scales,\n"
            "        ev_pnt,"
        ),
        "new": (
            "        ev_pnt,\n"
            "        ev_scales,"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_compactness_swapped_retracts",
        "source": "poincare/compactness.omg",
        "old": (
            "            iso_retract_left(manifold, homotopy_eq),\n"
            "            iso_retract_right(manifold, homotopy_eq),"
        ),
        "new": (
            "            iso_retract_right(manifold, homotopy_eq),\n"
            "            iso_retract_left(manifold, homotopy_eq),"
        ),
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_reduction_swapped_closed_and_simply_connected",
        "source": "poincare/reduction.omg",
        "old": "            metric_initial_barrier(manifold, closed, simply_connected),",
        "new": "            metric_initial_barrier(manifold, simply_connected, closed),",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "logic_false_identity_symm_without_premise",
        "source": "mathematics/foundation/logic.omg",
        "old": "    requires |proof|::Identity::<Carrier>(left, right)\n    ensures |proof|::Identity::<Carrier>(right, left)",
        "new": "    ensures |proof|::Identity::<Carrier>(right, left)",
        "expect": "no available equality proves the stated Identity",
    },
    {
        "name": "euclidean_missing_div_mod_citation",
        "source": "mathematics/number_theory/euclidean.omg",
        "old": "    _ = |nat|::div_mod_reconstruction(dividend, divisor);\n    |nat|::add_zero_right(|nat|::mul(|nat|::div(dividend, divisor), divisor));",
        "new": "    |nat|::add_zero_right(|nat|::mul(|nat|::div(dividend, divisor), divisor));",
        "expect": "no available equality proves the stated Identity",
    },
    {
        "name": "main_inequality_swapped_short_and_integral",
        "source": "riemann/main_inequality.omg",
        "old": "                            raw_index_of_integral(h_integral),\n                            raw_index_le_target",
        "new": "                            raw_index_of_integral(h_short),\n                            raw_index_le_target",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "zero_criterion_swapped_landau_bounds",
        "source": "riemann/zero_criterion.omg",
        "old": "                    h_beta_gt_half,\n                    h_rho_re_gt_beta,",
        "new": "                    h_rho_re_gt_beta,\n                    h_beta_gt_half,",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_smoothing_swapped_approx_and_model",
        "source": "poincare/smoothing.omg",
        "old": "        pl_atlas_of_approx(pl_approx_of_manifold(approx_manifold), manifold),\n        pl_smoothing_of_model(smoothing_model)",
        "new": "        pl_smoothing_of_model(smoothing_model),\n        pl_atlas_of_approx(pl_approx_of_manifold(approx_manifold), manifold)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "second_moment_swapped_cauchy_and_moment",
        "source": "riemann/second_moment.omg",
        "old": "                    substitute_dim_and_moment,\n                    am_gm_sq_bound",
        "new": "                    am_gm_sq_bound,\n                    substitute_dim_and_moment",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "short_and_enough_swapped_span_and_loss",
        "source": "riemann/short_and_enough.omg",
        "old": "            h_sub_mono(h_full_span, h_codim_loss),",
        "new": "            h_sub_mono(h_codim_loss, h_full_span),",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "prime_sums_swapped_prime_and_main",
        "source": "riemann/prime_sums.omg",
        "old": "                h_sum_prime,\n                h_main_sum",
        "new": "                h_main_sum,\n                h_sum_prime",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "width_control_swapped_le_trans_bounds",
        "source": "poincare/width_control.omg",
        "old": "            width_at(final_time::<Real, Slab>(slab_end, start_time, slabs)),\n            envelope_at(final_time::<Real, Slab>(slab_end, start_time, slabs)),",
        "new": "            envelope_at(final_time::<Real, Slab>(slab_end, start_time, slabs)),\n            width_at(final_time::<Real, Slab>(slab_end, start_time, slabs)),",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "classification_swapped_div_cong_and_self",
        "source": "poincare/classification.omg",
        "old": "                    div_h_cong_left(phi(g), phi(h), phi(h), agree),\n                    div_h_self(phi(h))",
        "new": "                    div_h_self(phi(h)),\n                    div_h_cong_left(phi(g), phi(h), phi(h), agree)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "congruences_odd_square_missing_distributivity",
        "source": "mathematics/number_theory/congruences.omg",
        "old": "    nat_add_mul_right(even_succ, even_succ, a);\n",
        "new": "",
        "expect": "no available equality proves the stated Identity",
    },
    {
        "name": "covolume_swapped_denom_and_scaled_height",
        "source": "riemann/covolume.omg",
        "old": "                h_denom,\n                h_scaled",
        "new": "                h_scaled,\n                h_denom",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "isometry_swapped_reg_and_exc_bounds",
        "source": "riemann/isometry.omg",
        "old": "                    add_le_add(r_val, a_bound, e_val, b_bound, reg_bound, exc_bound)",
        "new": "                    add_le_add(r_val, a_bound, e_val, b_bound, exc_bound, reg_bound)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "weighted_pnt_swapped_w_and_u_bounds",
        "source": "riemann/weighted_pnt.omg",
        "old": "                mul_le_mul_of_nonneg_left(w_val, u_val, u_cap, w_nonneg, h_u),\n                mul_le_mul_of_nonneg_right(w_val, w_cap, u_cap, h_w, u_cap_nonneg)",
        "new": "                mul_le_mul_of_nonneg_right(w_val, w_cap, u_cap, h_w, u_cap_nonneg),\n                mul_le_mul_of_nonneg_left(w_val, u_val, u_cap, w_nonneg, h_u)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_barrier_swapped_k_and_cap_bounds",
        "source": "poincare/barrier.omg",
        "old": "    le_trans(k_val, real_zero, g_y, k_nonpos, cap_nonneg);",
        "new": "    le_trans(k_val, real_zero, g_y, cap_nonneg, k_nonpos);",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_isotopy_swapped_near_and_far_gluing",
        "source": "poincare/isotopy_trace.omg",
        "old": "        binary_glue(near_spherical, far_spherical)",
        "new": "        binary_glue(far_spherical, near_spherical)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "short_restriction_swapped_norm_step_args",
        "source": "riemann/short_restriction.omg",
        "old": "            pow4_scale::<Real, Action>(real_four, real_mul, norm_sq(sigma, v), actions),\n            exp_e,",
        "new": "            exp_e,\n            pow4_scale::<Real, Action>(real_four, real_mul, norm_sq(sigma, v), actions),",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "threshold_swapped_reserve_and_assoc",
        "source": "riemann/threshold.omg",
        "old": "            mul_le_mul_of_nonneg_right(coeff_minus_one, real_mul(retained_share, coeff_full), e_unit, reserve, he),\n            assoc_rhs",
        "new": "            assoc_rhs,\n            mul_le_mul_of_nonneg_right(coeff_minus_one, real_mul(retained_share, coeff_full), e_unit, reserve, he)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "covolume_clearing_swapped_arch_and_finite_sums",
        "source": "riemann/covolume_clearing.omg",
        "old": "            arch_log_le,\n            sum_prime_le_of_pointwise(pointwise_prime_le)",
        "new": "            sum_prime_le_of_pointwise(pointwise_prime_le),\n            arch_log_le",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_atlas_swapped_identity_refl_and_opposite",
        "source": "poincare/atlas.omg",
        "old": "            ray_symm(refl_pushforward(x0), orient_at(x0), preserves_refl_at),\n            h_opposite(x0)",
        "new": "            h_opposite(x0),\n            ray_symm(refl_pushforward(x0), orient_at(x0), preserves_refl_at)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_secants_swapped_div_nonneg_and_le_one",
        "source": "poincare/secants.omg",
        "old": "        div_nonneg_of_pos(a, real_add(a, b), ha, add_pos(a, b, ha, hb)),\n        div_le_one_of_pos_add(a, b, ha, hb),",
        "new": "        div_le_one_of_pos_add(a, b, ha, hb),\n        div_nonneg_of_pos(a, real_add(a, b), ha, add_pos(a, b, ha, hb)),",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "integers_missing_cancel_in_int_eq_trans",
        "source": "mathematics/numbers/integers.omg",
        "old": "    nat_add_cancel_right(\n        |nat|::add(a.pos, c.neg),\n        |nat|::add(c.pos, a.neg),\n        |nat|::add(b.pos, b.neg)\n    );\n",
        "new": "",
        "expect": "no available equality proves the stated Identity",
    },
    {
        "name": "weighted_spread_swapped_restricted_and_preimage",
        "source": "riemann/weighted_spread.omg",
        "old": "        le_trans(dim_comap_c, dim_source, preimage_rhs, restricted, preimage_bound),",
        "new": "        le_trans(dim_comap_c, dim_source, preimage_rhs, preimage_bound, restricted),",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_event_times_swapped_left_and_right_inv",
        "source": "poincare/event_times.omg",
        "old": "    diffeo_of_retract_pair(c, map_comp(c), rk_mem, ic_mem, left_inv, right_inv_on_c);",
        "new": "    diffeo_of_retract_pair(c, map_comp(c), rk_mem, ic_mem, right_inv_on_c, left_inv);",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_binary_normalize_swapped_source_and_agrees",
        "source": "poincare/binary_normalize.omg",
        "old": "        source_mem_compose(hk, hl, hf_agree),\n        agrees_compose(hf_agree, hgf_agree)",
        "new": "        agrees_compose(hf_agree, hgf_agree),\n        source_mem_compose(hk, hl, hf_agree)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "rationals_false_rat_mul_one_right_equals_neg",
        "source": "mathematics/numbers/rationals.omg",
        "old": "    ensures |proof|::Identity::<SignedRat>(rat_mul(p, rat_one()), p)\n",
        "new": "    ensures |proof|::Identity::<SignedRat>(rat_mul(p, rat_one()), rat_neg(p))\n",
        "expect": "no available equality proves the stated Identity",
    },
    {
        "name": "ramification_tower_swapped_h_lt_and_deg",
        "source": "riemann/ramification_tower.omg",
        "old": "        h_mul_pow_comm,",
        "new": "        h_pow_succ,",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_alexander_cone_swapped_origin_and_collar_eq",
        "source": "poincare/alexander_cone.omg",
        "old": "        origin_eq(q, h_src),",
        "new": "        collar_eq(q, h_pos),",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "projection_construction_swapped_left_and_right_bounds",
        "source": "riemann/projection_construction.omg",
        "old": "            left_upper,\n            window_gap_lt(base, width, left_idx, right_idx, width_lt_double, idx_step)",
        "new": "            right_lower,\n            window_gap_lt(base, width, left_idx, right_idx, width_lt_double, idx_step)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "cylinder_and_flanks_swapped_stage_eq_args",
        "source": "poincare/cylinder_and_flanks.omg",
        "old": "                hz_on_port,\n                stage_eq_symm(homeo_map(v_out), port(w_hit), hv_on_port)",
        "new": "                hv_on_port,\n                stage_eq_symm(homeo_map(v_out), port(w_hit), hv_on_port)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "logic_squash_cannot_extract_into_type",
        "source": "mathematics/foundation/logic.omg",
        "old": "public let nonempty_elim<\n    v: |proof|::Level,\n    w: |proof|::Level,\n    Carrier: |proof|::Type<v>,\n    Goal: |proof|::Strict<w>\n>(\n    present: Nonempty<v>(Carrier),\n    prove: Carrier -> Goal\n): Goal = |proof|::open_squash(present, prove);",
        "new": "public let nonempty_elim<\n    v: |proof|::Level,\n    w: |proof|::Level,\n    Carrier: |proof|::Type<v>,\n    Goal: |proof|::Type<w>\n>(\n    present: Nonempty<v>(Carrier),\n    prove: Carrier -> Goal\n): Goal = |proof|::open_squash(present, prove);",
        "expect": "SquashTargetNotStrict",
    },
    {
        "name": "logic_fieldless_record_cannot_inhabit_false",
        "source": "mathematics/foundation/logic.omg",
        "old": "public let False(): |proof|::Strict<0> = |proof|::Empty;",
        "new": "public data FakeEmpty {}\npublic let False(): |proof|::Strict<0> = FakeEmpty;",
        "expect": "TypeMismatch",
    },
    {
        "name": "logic_absurd_wrong_scrutinee_refused",
        "source": "mathematics/foundation/logic.omg",
        "old": "public let ex_falso<v: |proof|::Level, Goal: |proof|::Strict<v>>(\n    contradiction: False()\n): Goal = |proof|::absurd::<Goal>(contradiction);",
        "new": "public let ex_falso<v: |proof|::Level, Goal: |proof|::Strict<v>>(\n    contradiction: True()\n): Goal = |proof|::absurd::<Goal>(contradiction);",
        "expect": "TypeMismatch",
    },
    {
        "name": "riemann_reflection_direct_swapped_lower_and_upper",
        "source": "riemann/reflection_direct.omg",
        "old": "        upper_bound(descend(hz)),\n        lower_bound(uncomplete_reflected(reflect_completed(complete(descend(hz)))))",
        "new": "        lower_bound(uncomplete_reflected(reflect_completed(complete(descend(hz))))),\n        upper_bound(descend(hz))",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_metric_evolution_swapped_frame_bounds",
        "source": "poincare/metric_evolution.omg",
        "old": "            fiber_lower,\n            low_at_frame0(x, v)",
        "new": "            low_at_frame0(x, v),\n            fiber_lower",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_atlas_straightening_swapped_compact_and_sc",
        "source": "poincare/atlas_straightening.omg",
        "old": "            h_compact_s,\n            homeo_preserves_simply_connected(m, s, h_homeo, h_sc)",
        "new": "            homeo_preserves_simply_connected(m, s, h_homeo, h_sc),\n            h_compact_s",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "riemann_tauberian_pnt_swapped_plain_and_twist_ev",
        "source": "riemann/tauberian_pnt.omg",
        "old": "            ev_plain,\n            ev_twist",
        "new": "            ev_twist,\n            ev_plain",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "riemann_criterion_primitive_swapped_gcd_dvds",
        "source": "riemann/criterion_primitive.omg",
        "old": "            gcd_dvd_left(big_d, big_q),\n            gcd_dvd_right(big_d, big_q)",
        "new": "            gcd_dvd_right(big_d, big_q),\n            gcd_dvd_left(big_d, big_q)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_neck_quotient_swapped_left_and_right_refutation",
        "source": "poincare/neck_quotient.omg",
        "old": "        refute_left_side::<Real, Point>(RealLt, real_zero, InLeftInterior, lt_irrefl, left_implies_pos, seam_point),\n        refute_right_side::<Real, Point>(RealLt, real_zero, InRightInterior, lt_irrefl, right_implies_neg, seam_point)",
        "new": "        refute_right_side::<Real, Point>(RealLt, real_zero, InRightInterior, lt_irrefl, right_implies_neg, seam_point),\n        refute_left_side::<Real, Point>(RealLt, real_zero, InLeftInterior, lt_irrefl, left_implies_pos, seam_point)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "homotopy_and_homeo_swapped_iso_left_and_right",
        "source": "mathematics/topology/homotopy_and_homeo.omg",
        "old": "        compose_iso_left_inv::<X, Y, Z>(EqX, EqY, EqZ, f, f_inv, g, g_inv, eqx_trans, congr_f_inv, h_f, h_g),\n        compose_iso_right_inv::<X, Y, Z>(EqX, EqY, EqZ, f, f_inv, g, g_inv, eqz_trans, congr_g, h_f, h_g)",
        "new": "        compose_iso_right_inv::<X, Y, Z>(EqX, EqY, EqZ, f, f_inv, g, g_inv, eqz_trans, congr_g, h_f, h_g),\n        compose_iso_left_inv::<X, Y, Z>(EqX, EqY, EqZ, f, f_inv, g, g_inv, eqx_trans, congr_f_inv, h_f, h_g)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "ordered_laws_swapped_trichotomy_branches",
        "source": "mathematics/algebra/ordered_laws.omg",
        "old": "        absurd_from_gt::<Carrier>(Le, Lt, x, y, not_gt),\n        |logic|::identity_proof::<0, Le(x, y)>",
        "new": "        |logic|::identity_proof::<0, Le(x, y)>,\n        absurd_from_gt::<Carrier>(Le, Lt, x, y, not_gt)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "riemann_criterion_orders_swapped_mul_ne_zero_args",
        "source": "riemann/criterion_orders_and_twists.omg",
        "old": "                                        mul_ne_zero(s, complex_sub(complex_one, s), h_s_ne_zero, h_one_sub_s_ne_zero)",
        "new": "                                        mul_ne_zero(s, complex_sub(complex_one, s), h_one_sub_s_ne_zero, h_s_ne_zero)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "ordered_ring_laws_swapped_trans_diff_order",
        "source": "mathematics/algebra/ordered_ring_laws.omg",
        "old": "        nonneg_add(\n            real_sub(last, middle),\n            real_sub(middle, first),\n            h_mid_last,\n            h_first_mid\n        )",
        "new": "        nonneg_add(\n            real_sub(last, middle),\n            real_sub(middle, first),\n            h_first_mid,\n            h_mid_last\n        )",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "character_conductor_swapped_factors_trans_args",
        "source": "riemann/character_conductor.omg",
        "old": "            factors_through_conductor(chi),\n            h_psi_factors",
        "new": "            h_psi_factors,\n            factors_through_conductor(chi)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "criterion_budgets_swapped_averaging_bounds",
        "source": "riemann/criterion_budgets_and_heights.omg",
        "old": "            le_trans(real_twenty, real_forty_five, log_b, twenty_le_forty_five, h_log_ge_45),",
        "new": "            le_trans(real_twenty, real_forty_five, log_b, h_log_ge_45, twenty_le_forty_five),",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "nat_int_order_missing_cancel_in_int_le_trans",
        "source": "mathematics/numbers/nat_int_order.omg",
        "old": "    nat_add_le_cancel_right(|nat|::add(a, f), |nat|::add(e, b), |nat|::add(c, d));",
        "new": "    // intentionally omitted cancellation step",
        "expect": "cannot prove ensures",
    },
    {
        "name": "rat_field_order_false_one_sub_half_equals_zero",
        "source": "mathematics/numbers/rat_field_order.omg",
        "old": "        |rationals|::rat_cross_pos(\n            |rationals|::rat_add(|rationals|::rat_one(), |rationals|::rat_neg(rat_half())),\n            rat_half()\n        ),\n        |rationals|::rat_cross_neg(\n            |rationals|::rat_add(|rationals|::rat_one(), |rationals|::rat_neg(rat_half())),\n            rat_half()\n        )",
        "new": "        |rationals|::rat_cross_pos(\n            |rationals|::rat_add(|rationals|::rat_one(), |rationals|::rat_neg(rat_half())),\n            |rationals|::rat_zero()\n        ),\n        |rationals|::rat_cross_neg(\n            |rationals|::rat_add(|rationals|::rat_one(), |rationals|::rat_neg(rat_half())),\n            |rationals|::rat_zero()\n        )",
        "expect": "cannot prove ensures",
    },
    {
        "name": "poincare_descent_swapped_convert_and_not_reverse",
        "source": "poincare/descent_and_straighten.omg",
        "old": "        convert_walk::<Vertex>(KeepA, KeepB, Side, Reach, c, d, chain, bridge, classify, append, start, cross, walk),\n        not_reverse::<Vertex>(Side, Reach, c, d, bridge, start, Bottom)",
        "new": "        not_reverse::<Vertex>(Side, Reach, c, d, bridge, start, Bottom),\n        convert_walk::<Vertex>(KeepA, KeepB, Side, Reach, c, d, chain, bridge, classify, append, start, cross, walk)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "logic_eq_symm_wrong_direction",
        "source": "mathematics/foundation/logic.omg",
        "old": "    |eq_core|::symmetry::<level, Carrier>(start, end, equality);",
        "new": "    equality;",
        "expect": "TypeMismatch",
    },
    {
        "name": "integers_nat_zero_ne_succ_swapped_endpoints",
        "source": "mathematics/numbers/integers.omg",
        "old": "        |nat|::Nat::Zero,\n        |nat|::Nat::Succ { prev: n },",
        "new": "        |nat|::Nat::Succ { prev: n },\n        |nat|::Nat::Zero,",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "zmod_char_orthogonality_swapped_factors",
        "source": "mathematics/number_theory/zmod_and_characters.omg",
        "old": "        mul_sub_one_eq_zero_of_fixed(chi(u), total, h_shift_invariant),\n        sub_ne_zero_of_ne(chi(u), val_one, h_nonprincipal)",
        "new": "        sub_ne_zero_of_ne(chi(u), val_one, h_nonprincipal),\n        mul_sub_one_eq_zero_of_fixed(chi(u), total, h_shift_invariant)",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "poincare_radial_glue_swapped_near_far_ports",
        "source": "poincare/minmax_and_radial.omg",
        "old": "        h_near,\n        h_far",
        "new": "        h_far,\n        h_near",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "logic_subtype_missing_constraint",
        "source": "mathematics/foundation/logic.omg",
        "old": "    evidence: Predicate(value)\n): Subtype<carrier_level, predicate_level, Carrier, Predicate> =\n    Subtype { value: value };",
        "new": "    other: Carrier\n): Subtype<carrier_level, predicate_level, Carrier, Predicate> =\n    Subtype { value: value };",
        "expect": "could not establish required mathematical constraint",
    },
    {
        "name": "logic_exists_squash_projection_refused",
        "source": "mathematics/foundation/logic.omg",
        "old": "public let exists_elim<\n    carrier_level: |proof|::Level,\n    predicate_level: |proof|::Level,\n    goal_level: |proof|::Level,\n    Carrier: |proof|::Type<carrier_level>,\n    Predicate: Carrier -> |proof|::Strict<predicate_level>,\n    Goal: |proof|::Strict<goal_level>\n>(\n    present: Exists<carrier_level, predicate_level>(Carrier, Predicate),\n    use_witness: Subtype<carrier_level, predicate_level, Carrier, Predicate> -> Goal\n): Goal = |proof|::open_squash(present, use_witness);",
        "new": "public let bad_exists_project<\n    carrier_level: |proof|::Level,\n    predicate_level: |proof|::Level,\n    Carrier: |proof|::Type<carrier_level>,\n    Predicate: Carrier -> |proof|::Strict<predicate_level>\n>(\n    present: Exists<carrier_level, predicate_level>(Carrier, Predicate)\n): Carrier = present.value;",
        "expect": "UnknownField",
    },
    {
        "name": "nat_mul_le_cancel_missing_left_cancel",
        "source": "mathematics/numbers/nat_int_order.omg",
        "old": "        nat_sub_add_cancel_left(\n            factor,\n            |nat|::mul(lhs_prev, factor),\n            |nat|::mul(rhs_prev, factor)\n        );\n",
        "new": "",
        "expect": "a cited law's premise is not established at its citation",
    },
    {
        "name": "rat_le_trans_missing_mul_cancel",
        "source": "mathematics/numbers/rat_field_order.omg",
        "old": "    |nat_int_order|::nat_mul_le_cancel_right(\n        |rationals|::rat_cross_pos(first, last),\n        |rationals|::rat_cross_neg(first, last),\n        middle_den_prev\n    );\n",
        "new": "",
        "expect": "cannot prove ensures contract for `rat_le_trans`",
    },
    {
        "name": "poincare_one_tube_duplicate_mouth_refused",
        "source": "poincare/singular_and_shell.omg",
        "old": "        false_mouth: false_mouth,\n        true_mouth: true_mouth\n    };",
        "new": "        false_mouth: false_mouth,\n        true_mouth: false_mouth\n    };",
        "expect": "could not establish required mathematical constraint",
    },
    {
        "name": "complex_of_real_re_wrong_projection",
        "source": "mathematics/numbers/complex.omg",
        "old": "    ensures |proof|::Identity::<|real|::Real>(of_real(value).re, value)",
        "new": "    ensures |proof|::Identity::<|real|::Real>(of_real(value).re, |real_embed|::zero())",
        "expect": "cannot prove ensures contract for `of_real_re`",
    },
    {
        "name": "quotient_reals_dropped_qint_add_comm_induct",
        "source": "mathematics/numbers/quotient_reals.omg",
        "old": "    Quotient::induct::<qint_add_comm_rep>(x, y);\n",
        "new": "",
        "expect": "cannot prove ensures contract for `qint_add_comm`",
    },
    {
        "name": "quotient_reals_dropped_qint_add_assoc_induct",
        "source": "mathematics/numbers/quotient_reals.omg",
        "old": "    Quotient::induct::<qint_add_assoc_rep>(x, y, z);\n",
        "new": "",
        "expect": "cannot prove ensures contract for `qint_add_assoc`",
    },
    {
        "name": "quotient_reals_dropped_real_add_comm_induct",
        "source": "mathematics/numbers/quotient_reals.omg",
        "old": "    Quotient::induct::<|real|::sum_classes>(left, right);\n",
        "new": "",
        "expect": "cannot prove ensures contract for `real_add_comm`",
    },
    {
        "name": "quotient_reals_swapped_zmod2_effective_endpoints",
        "source": "mathematics/numbers/quotient_reals.omg",
        "old": "Quotient::effective::<ZMod2>(\n    left,\n    right,\n    eq\n);",
        "new": "Quotient::effective::<ZMod2>(\n    right,\n    left,\n    eq\n);",
        "expect": "TypeMismatch",
    },
    {
        "name": "classical_unsanctioned_squash_extract_without_choice",
        "source": "mathematics/foundation/classical.omg",
        "old": "public let classical_choice_witness<\n    u: |proof|::Level,\n    v: |proof|::Level,\n    Carrier: |proof|::Type<u>,\n    Predicate: Carrier -> |proof|::Strict<v>\n>(\n    present: |logic|::Exists<u, v>(Carrier, Predicate)\n): |logic|::Subtype<u, v, Carrier, Predicate> =\n    classical_choice::<|proof|::maximum_level(u, v), |logic|::Subtype<u, v, Carrier, Predicate>>(\n        present\n    );",
        "new": "public let classical_choice_witness<\n    u: |proof|::Level,\n    v: |proof|::Level,\n    Carrier: |proof|::Type<u>,\n    Predicate: Carrier -> |proof|::Strict<v>\n>(\n    present: |logic|::Exists<u, v>(Carrier, Predicate)\n): |logic|::Subtype<u, v, Carrier, Predicate> =\n    |proof|::open_squash(\n        present,\n        |logic|::identity_proof::<|proof|::maximum_level(u, v), |logic|::Subtype<u, v, Carrier, Predicate>>\n    );",
        "expect": "SquashTargetNotStrict",
    },
    {
        "name": "classical_swapped_dne_claim_refused",
        "source": "mathematics/foundation/classical.omg",
        "old": "public let classical_by_contradiction<\n    v: |proof|::Level,\n    Claim: |proof|::Strict<v>\n>(\n    refutes_not: (not_claim: |logic|::Not<v>(Claim)) -> |logic|::False()\n): Claim = classical_dne::<v>(Claim, refutes_not);",
        "new": "public let classical_by_contradiction<\n    v: |proof|::Level,\n    Claim: |proof|::Strict<v>\n>(\n    refutes_not: (not_claim: |logic|::Not<v>(Claim)) -> |logic|::False()\n): Claim = classical_dne::<v>(|logic|::Not::<v>(Claim), refutes_not);",
        "expect": "ArgumentTypeMismatch",
    },
    {
        "name": "quotient_reals_dropped_qint_mul_add_left_induct",
        "source": "mathematics/numbers/quotient_reals.omg",
        "old": "    Quotient::induct::<qint_mul_add_left_rep>(x, y, z);\n",
        "new": "",
        "expect": "cannot prove ensures contract for `qint_mul_add_left`",
    },
    {
        "name": "quotient_reals_dropped_qint_mul_assoc_induct",
        "source": "mathematics/numbers/quotient_reals.omg",
        "old": "    Quotient::induct::<qint_mul_assoc_rep>(x, y, z);\n",
        "new": "",
        "expect": "cannot prove ensures contract for `qint_mul_assoc`",
    },
    {
        "name": "quotient_rationals_dropped_cancel_in_transitive",
        "source": "mathematics/numbers/quotient_rationals.omg",
        "old": "        nat_mul_cancel_right(posrat_cross_pos(left, right), posrat_cross_neg(left, right), middle.den_prev);\n",
        "new": "",
        "expect": "cannot prove ensures contract for `transitive`",
    },
    {
        "name": "quotient_rationals_dropped_qrat_mul_add_left_induct",
        "source": "mathematics/numbers/quotient_rationals.omg",
        "old": "    Quotient::induct::<qrat_mul_add_left_rep>(x, y, z);\n",
        "new": "",
        "expect": "cannot prove ensures contract for `qrat_mul_add_left`",
    },
    {
        "name": "quotient_rationals_false_half_add_half_eq_zero",
        "source": "mathematics/numbers/quotient_rationals.omg",
        "old": "    ensures |proof|::Identity::<QuotientRat>(qrat_add(qrat_half(), qrat_half()), qrat_one())",
        "new": "    ensures |proof|::Identity::<QuotientRat>(qrat_add(qrat_half(), qrat_half()), qrat_zero())",
        "expect": "cannot prove ensures contract for `qrat_half_add_half_eq_one`",
    },
    {
        "name": "quotient_rationals_dropped_inv_pos_requires",
        "source": "mathematics/numbers/quotient_rationals.omg",
        "old": "    requires |proof|::Identity::<|nat|::Nat>(value.pos, |nat|::add(value.neg, |nat|::Nat::Succ { prev: gap }))\n    ensures |proof|::Identity::<QuotientRat>(qrat_mul(value as QuotientRat, posrat_inv_pos(value, gap) as QuotientRat), qrat_one())",
        "new": "    ensures |proof|::Identity::<QuotientRat>(qrat_mul(value as QuotientRat, posrat_inv_pos(value, gap) as QuotientRat), qrat_one())",
        "expect": "qrat_mul_inv_pos",
    },
    {
        "name": "quotient_rationals_dropped_rep_body_citation",
        "source": "mathematics/numbers/quotient_rationals.omg",
        "old": "    qrat_mul_add_left_cross_eq(core_pos, core_neg, lhs_den, da);\n",
        "new": "",
        "expect": "cannot prove ensures contract for `qrat_mul_add_left_rep`",
    },
]


def resolve_omega(explicit: str | None) -> pathlib.Path:
    if explicit:
        return pathlib.Path(explicit)
    env_bin = os.environ.get("OMEGA_BIN")
    if env_bin:
        return pathlib.Path(env_bin)
    for candidate in DEFAULT_OMEGA_CANDIDATES:
        if candidate.is_file():
            return candidate
    raise SystemExit("unable to locate release `omega` binary; pass --omega /path/to/omega")


def run_omega(omega: pathlib.Path, target: pathlib.Path, cwd: pathlib.Path) -> tuple[int, str]:
    proc = subprocess.run(
        [str(omega), "--check", "--verify", str(target)],
        cwd=str(cwd),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=120,
    )
    return proc.returncode, (proc.stdout + proc.stderr).strip()


def check_positive(omega: pathlib.Path) -> list[str]:
    failures: list[str] = []
    for rel_path, check_at_root in MODULES:
        src = NATIVE_DIR / rel_path
        if check_at_root:
            # Copy to a temporary file in NATIVE_DIR so package-root `use ...`
            # paths resolve identically to real root modules while ensuring the
            # module's own definitions are checked directly (not pruned as unused).
            with tempfile.NamedTemporaryFile(
                mode="w", suffix=".omg", prefix="_check_", dir=NATIVE_DIR, delete=False
            ) as tmp:
                tmp.write(src.read_text(encoding="utf-8"))
                tmp_path = pathlib.Path(tmp.name)
            try:
                rc, output = run_omega(omega, tmp_path, NATIVE_DIR)
            finally:
                tmp_path.unlink(missing_ok=True)
        else:
            rc, output = run_omega(omega, src, NATIVE_DIR)
        if rc == 0:
            print(f"[PASS] {rel_path}")
        else:
            print(f"[FAIL] {rel_path}\n{output}")
            failures.append(rel_path)
    return failures


def check_negative(omega: pathlib.Path) -> list[str]:
    failures: list[str] = []
    for control in NEGATIVE_CONTROLS:
        src = (NATIVE_DIR / control["source"]).read_text(encoding="utf-8")
        if control["old"] not in src:
            print(f"[FAIL] negative control {control['name']}: mutation target missing")
            failures.append(control["name"])
            continue
        mutated = src.replace(control["old"], control["new"], 1)
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".omg", prefix="_neg_", dir=NATIVE_DIR, delete=False
        ) as tmp:
            tmp.write(mutated)
            tmp_path = pathlib.Path(tmp.name)
        try:
            rc, output = run_omega(omega, tmp_path, NATIVE_DIR)
        finally:
            tmp_path.unlink(missing_ok=True)
        if rc != 0 and control["expect"] in output:
            print(f"[PASS] negative control {control['name']} (refused as expected)")
        else:
            print(
                f"[FAIL] negative control {control['name']}: rc={rc}, expected `{control['expect']}`\n{output}"
            )
            failures.append(control["name"])
    return failures


def check_ledger() -> list[str]:
    ledger_path = NATIVE_DIR / "ledger.json"
    if not ledger_path.is_file():
        return ["missing native/ledger.json"]
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    failures: list[str] = []
    for landmark, entry in ledger.get("landmarks", {}).items():
        source_file = NATIVE_DIR / entry["module"]
        if not source_file.is_file():
            failures.append(f"ledger landmark `{landmark}` references missing {entry['module']}")
            continue
        text = source_file.read_text(encoding="utf-8")
        open_set = set(entry.get("open_assumptions", []))
        for assumption in entry.get("open_assumptions", []):
            if assumption not in text:
                failures.append(
                    f"ledger assumption `{assumption}` not found in {entry['module']}"
                )
        for theorem in entry.get("proved_reductions", []):
            if f"public let {theorem}" not in text:
                failures.append(
                    f"ledger reduction `{theorem}` not declared in {entry['module']}"
                )
        for assumption, evidence in entry.get("discharged_in_reduction", {}).items():
            if assumption in open_set:
                failures.append(
                    f"ledger assumption `{assumption}` appears in both open and discharged for `{landmark}`"
                )
                continue
            mod_rel, thm = evidence
            mod_file = NATIVE_DIR / mod_rel
            if not mod_file.is_file():
                failures.append(
                    f"discharged assumption `{assumption}` references missing module {mod_rel}"
                )
                continue
            mod_text = mod_file.read_text(encoding="utf-8")
            if f"public let {thm}" not in mod_text and f"public machine {thm}" not in mod_text:
                failures.append(
                    f"discharged assumption `{assumption}` cites undeclared `{thm}` in {mod_rel}"
                )
        for pillar, evidence in entry.get("frontier_pillars", {}).items():
            mod_rel, thm = evidence
            mod_file = NATIVE_DIR / mod_rel
            if not mod_file.is_file():
                failures.append(
                    f"frontier pillar `{pillar}` references missing module {mod_rel}"
                )
                continue
            mod_text = mod_file.read_text(encoding="utf-8")
            if f"public let {thm}" not in mod_text and f"public machine {thm}" not in mod_text:
                failures.append(
                    f"frontier pillar `{pillar}` cites undeclared `{thm}` in {mod_rel}"
                )
    if not failures:
        riemann_n = len(ledger["landmarks"]["riemann"]["open_assumptions"])
        riemann_d = len(ledger["landmarks"]["riemann"].get("discharged_in_reduction", {}))
        riemann_f = len(ledger["landmarks"]["riemann"].get("frontier_pillars", {}))
        poincare_n = len(ledger["landmarks"]["poincare"]["open_assumptions"])
        poincare_d = len(ledger["landmarks"]["poincare"].get("discharged_in_reduction", {}))
        poincare_f = len(ledger["landmarks"]["poincare"].get("frontier_pillars", {}))
        print(
            f"[PASS] native/ledger.json "
            f"(spine open: riemann={riemann_n} [{riemann_d} discharged, {riemann_f} frontier pillars], "
            f"poincare={poincare_n} [{poincare_d} discharged, {poincare_f} frontier pillars])"
        )
    else:
        for failure in failures:
            print(f"[FAIL] {failure}")
    return failures


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omega", help="Path to release omega binary")
    args = parser.parse_args()
    omega = resolve_omega(args.omega)
    print(f"Checking native Omega corpus with {omega}")
    failures = []
    failures.extend(check_positive(omega))
    failures.extend(check_negative(omega))
    failures.extend(check_ledger())
    if failures:
        print(f"\nFAILED ({len(failures)}): {', '.join(failures)}")
        return 1
    print("\nALL NATIVE OMEGA CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
