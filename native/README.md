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
  `riemann_zeta_zeros_of_dirichlet`) with all remaining analytic premises
  tracked explicitly.
- `poincare/statements.omg`: Native Omega statements of 3D Poincaré
  (`HomotopySpherePoincare3`, `TopologicalPoincare3`, `SmoothPoincare3`) and
  verified top-down reductions (`homotopy_sphere_of_topological_poincare`,
  `topological_poincare_of_smooth_and_smoothing`,
  `smooth_poincare_of_controlled_extinction`) with all remaining geometric and
  topological premises tracked explicitly.
- `ledger.json`: Machine-audited open-assumption ledger for `riemann/` and
  `poincare/`.
- `check.py`: Runs `omega --check --verify` on every module, runs refusal
  (negative) controls across every layer, and audits `ledger.json`.

## Running Checks

```bash
python3 native/check.py --omega /path/to/omega
```
