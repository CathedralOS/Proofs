noncomputable section
namespace Inequality.Isometry
open Finset Module LinearMap New
open scoped Classical InnerProductSpace

variable {G S T : Type} [Group G] [Fintype G]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

def residual (ρ : Representation ℂ G T) (B : S →ₗ[ℂ] T) (R : G → End ℂ S) (g : G) :=
  B.adjoint ∘ₗ ρ g ∘ₗ B - R g

-- R is the model translation and K is the image of the Bessel subgroup.
-- One energy estimate per prime pays for the identity and that projection.
structure Translates (ρ : Representation ℂ G T) (B : S →ₗ[ℂ] T) where
  K : Subgroup G
  R : G → End ℂ S
  one : R 1 = 1
  unitary : ∀ (g : G) (v w : T), ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ
  product : ∀ k ∈ K, ∀ g, R (k * g) = R k * R g
  adjoint : ∀ k ∈ K, (R k).adjoint = R k⁻¹
  gram : ∀ k ∈ K, B.adjoint ∘ₗ ρ k ∘ₗ B = (B.adjoint ∘ₗ B) ∘ₗ R k
  ψ : G → ℂ
  energy : ∑ g, ‖Coefficients.mean ψ g‖ ^ 2 ≤ 2

variable {ρ : Representation ℂ G T} {B : S →ₗ[ℂ] T} {b : ℝ}

namespace Translates
variable (A : Translates ρ B) {k : G}

theorem isometric (hk : k ∈ A.K) (D : End ℂ S) :
    hilbertSchmidtNorm (A.R k ∘ₗ D) = hilbertSchmidtNorm D := by
  have h : (A.R k).adjoint * A.R k = 1 := by
    rw [A.adjoint k hk, ← A.product _ (A.K.inv_mem hk), inv_mul_cancel, A.one]
  have norm (v : S) : ‖A.R k v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
      ← mul_apply_eq_comp, h, one_apply_eq_self, ← norm_eq_sqrt_re_inner]
  apply (sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _)).mp
  simp only [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S), LinearMap.comp_apply, norm]

-- Only the Gram formulas at k and its inverse are needed. Their
-- difference vector is orthogonal to both summands.
theorem intertwine (hk : k ∈ A.K) : ρ k ∘ₗ B = B ∘ₗ A.R k := by
  ext1 v
  let d := ρ k (B v) - B (A.R k v)
  have right : B.adjoint d = 0 := by
    have h : B.adjoint (ρ k (B v)) = B.adjoint (B (A.R k v)) :=
      LinearMap.congr_fun (A.gram k hk) v
    dsimp only [d]
    rw [map_sub, h, sub_self]
  have left : B.adjoint (ρ k⁻¹ d) = 0 := by
    have h : B.adjoint (ρ k⁻¹ (B (A.R k v))) = B.adjoint (B v) := by
      have h := LinearMap.congr_fun (A.gram _ (A.K.inv_mem hk)) (A.R k v)
      simpa only [LinearMap.comp_apply, ← mul_apply_eq_comp (A.R k⁻¹), ← A.product _
        (A.K.inv_mem hk), inv_mul_cancel, A.one, one_apply_eq_self] using h
    dsimp only [d]
    rw [map_sub, ρ.inv_self_apply, map_sub, h, sub_self]
  have h₁ : ⟪ρ k (B v), d⟫_ℂ = 0 := by
    rw [← A.unitary k⁻¹, ρ.inv_self_apply, ← LinearMap.adjoint_inner_right, left, inner_zero_right]
  have h₂ : ⟪B (A.R k v), d⟫_ℂ = 0 := by
    rw [← LinearMap.adjoint_inner_right, right, inner_zero_right]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (show ⟪d, d⟫_ℂ = 0 from (inner_sub_left ..).trans (by rw [h₁, h₂, sub_zero])))

theorem move (hk : k ∈ A.K) (g : G) :
    residual ρ B A.R (k * g) = A.R k ∘ₗ residual ρ B A.R g := by
  have h : B.adjoint ∘ₗ ρ k = A.R k ∘ₗ B.adjoint := by
    simpa [LinearMap.adjoint_comp, adjoint_rep_of_unitary A.unitary, A.adjoint _ (A.K.inv_mem hk)]
      using congrArg LinearMap.adjoint (A.intertwine (A.K.inv_mem hk))
  rw [residual, residual, map_mul, End.mul_eq_comp, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, h, A.product k hk, End.mul_eq_comp, LinearMap.comp_sub]
  simp only [LinearMap.comp_assoc]

end Translates

structure Factor (A : Translates ρ B) (b : ℝ) where
  bad : Coefficients G
  rare : (bad.c 1).re ≤ (b ^ 8)⁻¹ / 2
  trace : ∀ g, bad.c g ≠ 0 → LinearMap.trace ℂ S (A.R g) = finrank ℂ S * A.ψ g
  region : Finset G
  contains : ∀ k ∈ A.K, k ∈ region
  includes : ∀ k ∈ A.K, ∀ g, bad.c g ≠ 0 → k * g ∈ region
  aggregate : ∑ g ∈ region, hilbertSchmidtNorm (residual ρ B A.R g) ^ 2 ≤
    (Fintype.card A.K : ℝ) * ((finrank ℂ S : ℝ) / b ^ 12)

namespace Factor
variable {A : Translates ρ B} (a : Factor A b)

-- Clip the function before convolution. Values needed at K have all
-- their contributing terms in the specified region.
def signal (g : G) : PiLp 2 (fun _ : Fin (finrank ℂ S) => S) :=
  if g ∈ a.region then hilbertSchmidtVector (residual ρ B A.R g) else 0

def average : End ℂ S := ∑ g, a.bad.c g • residual ρ B A.R g

theorem average_norm {k : G} (hk : k ∈ A.K) :
    ‖a.bad.act a.signal k‖ = hilbertSchmidtNorm a.average := by
  have h : a.bad.act a.signal k = hilbertSchmidtVector (A.R k ∘ₗ a.average) := by
    simp only [Coefficients.act, average, ← End.mul_eq_comp, mul_sum, mul_smul_comm,
      map_sum, map_smul]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : a.bad.c g = 0
    · simp [hg]
    · simp only [signal, a.includes k hk g hg, ite_true, A.move hk, End.mul_eq_comp]
  rw [h, ← hilbertSchmidtNorm, A.isometric hk]

theorem signal_bound : ∑ g, ‖a.signal g‖ ^ 2 ≤
    (Fintype.card A.K : ℝ) * ((finrank ℂ S : ℝ) / b ^ 12) := by
  simpa [signal, sum_filter, apply_ite (‖·‖), ite_pow, hilbertSchmidtNorm] using a.aggregate

private theorem recover {V : Type} [NormedAddCommGroup V]
    (f : G → V) (D : End ℂ S)
    (fixed : ∀ k ∈ A.K, ‖f k‖ = hilbertSchmidtNorm D)
    (energy : ∑ g, ‖f g‖ ^ 2 ≤ (Fintype.card A.K : ℝ) * ((finrank ℂ S : ℝ) / b ^ 12)) :
    hilbertSchmidtNorm D ^ 2 ≤ (finrank ℂ S : ℝ) / b ^ 12 := by
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (Fintype.card A.K : ℝ))
  refine le_trans ?_ energy
  calc
    _ = ∑ g : G with g ∈ A.K, ‖f g‖ ^ 2 := by
      rw [show Fintype.card A.K = #{g : G | g ∈ A.K} from Fintype.card_subtype _, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun g hg => by rw [fixed g (mem_filter.mp hg).2]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem average_bound : hilbertSchmidtNorm a.average ^ 2 ≤ (finrank ℂ S : ℝ) / b ^ 12 :=
  recover (A := A) (a.bad.act a.signal) a.average (fun _ hk => a.average_norm hk)
    ((a.bad.contraction _).trans a.signal_bound)

include a in
theorem defect : hilbertSchmidtNorm (B.adjoint ∘ₗ B - 1) ^ 2 ≤ (finrank ℂ S : ℝ) / b ^ 12 := by
  refine recover (A := A) a.signal _ (fun k hk => ?_) a.signal_bound
  have h := A.move hk 1
  simp only [mul_one, residual, map_one, A.one, End.one_eq_id (M := T), LinearMap.id_comp] at h
  rw [signal, ite_eq_left (a.contains k hk), ← hilbertSchmidtNorm, residual, h, A.isometric hk]

end Factor
end Inequality.Isometry
end
