import TwistedMetric
import Mathlib.LinearAlgebra.Eigenspace.Zero

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset
open scoped Matrix ComplexOrder

variable {s t k : ℕ}

open Module

abbrev Operator (t : ℕ) := End ℂ (Vec t)

/-- Keep the composition order even when the operators do not commute. -/
def ordered (A : ℕ → Operator t) : ℕ → Operator t
  | 0 => 1
  | n + 1 => ordered A n * A (n + 1)

theorem ordered_det (A : ℕ → Operator t) (m : ℕ) :
    (ordered A m).det = ∏ j ∈ Icc 1 m, (A j).det := by
  induction m with
  | zero => simp [ordered]
  | succ m ih => rw [ordered, map_mul, ih, prod_Icc_succ_top (by omega : 1 ≤ m + 1)]

/-- Transfer can be checked on each generalized eigenspace. We need
    neither an identification of bases nor a choice of eigenvectors. -/
theorem transfer {A B : Operator t}
    (h : ∀ μ, finrank ℂ (A.maxGenEigenspace μ) = finrank ℂ (B.maxGenEigenspace μ)) :
    A.det = B.det := by
  classical
  have roots : A.charpoly.roots = B.charpoly.roots := by
    ext μ
    rw [Polynomial.count_roots, Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq,
      ← LinearMap.finrank_maxGenEigenspace_eq, h]
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
    End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), roots]

/-- The one-lift form is positive in its own source metric. The matrix of
    the comparison operator need not be Hermitian in the chosen basis. -/
def Gram (A : Operator t) : Prop :=
  ∃ H : Matrix (Fin t) (Fin t) ℂ, H.PosDef ∧ (H * LinearMap.toMatrix' A).PosDef

theorem Gram.pos {A : Operator t} (h : Gram A) : 0 < A.det := by
  obtain ⟨H, hH, hHA⟩ := h
  have gt := hHA.det_pos
  rw [Matrix.det_mul, LinearMap.det_toMatrix'] at gt
  exact pos_of_mul_pos_right gt hH.det_pos.le

/-- The chain and individual adjoint formulas have one common level
    factor per step. Scalar magnitudes and spectra are the only links. -/
structure Rallis (u : Tower t) (m : ℕ) (single : ℕ → u.Twist → Operator t)
    (ratio : u.Twist → ℂ) where
  source : Matrix (Fin t) (Fin t) ℂ
  targetSeries : u.Twist → ℕ → Operator t
  liftSeries : u.Twist → ℕ → Operator t
  level : u.Twist → ℂ
  constant : ℕ → ℂ
  regular : ∀ j ∈ Icc 1 m, constant j ≠ 0
  phase : u.Twist → ℂ
  norm : ∀ ξ, (‖phase ξ‖ : ℂ) = (‖phase u.base‖ : ℂ) * ratio ξ
  matched : ∀ ξ j, j ∈ Icc 1 m → ∀ μ,
    finrank ℂ ((liftSeries ξ j).maxGenEigenspace μ) =
      finrank ℂ ((targetSeries ξ j).maxGenEigenspace μ)
  positive : ∀ ξ j, j ∈ Icc 1 m → Gram (single j ξ)
  step : ∀ ξ j, j ∈ Icc 1 m →
    single j ξ = (constant j * level ξ) • liftSeries ξ j
  chain : ∀ ξ, (u.eval ξ).form = (phase ξ * level ξ ^ m) •
    (source * LinearMap.toMatrix' (ordered (targetSeries ξ) m))

namespace Rallis
variable {u : Tower t} {m : ℕ} {single : ℕ → u.Twist → Operator t}
    {ratio : u.Twist → ℂ} (d : Rallis u m single ratio)

include d in
theorem step_product (ξ : u.Twist) :
    (∏ j ∈ Icc 1 m, (single j ξ).det) =
      ((∏ j ∈ Icc 1 m, d.constant j) * d.level ξ ^ m) ^ t *
        (ordered (d.targetSeries ξ) m).det := by
  rw [ordered_det]
  have loc (j : ℕ) (hj : j ∈ Icc 1 m) :
      (single j ξ).det = (d.constant j * d.level ξ) ^ t * (d.targetSeries ξ j).det := by
    rw [d.step ξ j hj, LinearMap.det_smul, transfer (d.matched ξ j hj)]
    simp [Vec]
  rw [prod_congr rfl loc, prod_mul_distrib, prod_pow, prod_mul_distrib, prod_const,
    Nat.card_Icc, Nat.add_sub_cancel]

theorem factor (ξ : u.Twist) :
    (u.eval ξ).form.det = d.source.det *
      (d.phase ξ / ∏ j ∈ Icc 1 m, d.constant j) ^ t * ∏ j ∈ Icc 1 m, (single j ξ).det := by
  have nz := prod_ne_zero_iff.mpr d.regular
  rw [d.chain, Matrix.det_smul, Matrix.det_mul, LinearMap.det_toMatrix', Fintype.card_fin,
    d.step_product, ← mul_assoc (d.source.det * _), mul_assoc d.source.det,
    ← mul_pow, ← mul_assoc (d.phase ξ / _),
    div_mul_cancel₀ _ nz]
  ring

def cost (z : ℂ) : ℂ :=
  (‖d.source.det‖ : ℂ) * (z / (‖∏ j ∈ Icc 1 m, d.constant j‖ : ℂ)) ^ t

theorem magnitude (ξ : u.Twist) :
    (u.eval ξ).form.det = d.cost ‖d.phase ξ‖ * ∏ j ∈ Icc 1 m, (single j ξ).det := by
  have eq := congrArg (fun z : ℂ => (‖z‖ : ℂ)) (d.factor ξ)
  have real (j) (hj : j ∈ Icc 1 m) : (‖(single j ξ).det‖ : ℂ) = (single j ξ).det :=
    Complex.norm_of_nonneg' (d.positive ξ j hj).pos.le
  simp only [Complex.norm_of_nonneg' (u.eval ξ).positive.det_pos.le, norm_mul, norm_pow, norm_div,
    norm_prod, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_prod] at eq
  unfold cost
  rw [norm_prod, Complex.ofReal_prod, ← prod_congr rfl real]
  exact eq

include d in
theorem volume (ξ : u.Twist) :
    (u.eval u.base).form.det / (u.eval ξ).form.det =
      (ratio ξ)⁻¹ ^ t * ∏ j ∈ Icc 1 m, (single j u.base).det / (single j ξ).det := by
  have nz : d.cost ‖d.phase u.base‖ ≠ 0 :=
    by
      have h := (u.eval u.base).positive.det_pos.ne'
      rw [d.magnitude] at h
      exact left_ne_zero_of_mul h
  have eq : d.cost ‖d.phase ξ‖ = d.cost ‖d.phase u.base‖ * ratio ξ ^ t := by
    unfold cost
    rw [d.norm, mul_div_right_comm, mul_pow, mul_assoc]
  rw [d.magnitude, d.magnitude, eq, mul_assoc, mul_div_mul_left _ _ nz,
    prod_div_distrib, div_mul_eq_div_div_swap, inv_pow, div_eq_inv_mul _ (ratio ξ ^ t)]

end Rallis

end Inequality.Adic.Metrics
end
