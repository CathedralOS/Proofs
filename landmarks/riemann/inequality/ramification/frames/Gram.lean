import ReceiveFrame
import NormImage
import HouseBounds

noncomputable section
namespace Inequality.Ramification.Frames
open NumberField Matrix
open scoped Matrix

variable {K : Type} [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev BasisMatrix (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] :=
  (Matrix ι ι K)ˣ

def gram (Y : BasisMatrix K ι) := Y.valᴴ * Y.val

omit [NumberField K] in
theorem compare (T Y : BasisMatrix K ι) (h : gram T = gram Y) :
    T.val * (Y⁻¹).val ∈ Matrix.unitaryGroup ι K := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have eq := Transported.replace_frame (Matrix ι ι K) (· * ·) Star.star Eq
    (fun _ _ _ => Eq.trans) (fun _ _ => Eq.symm)
    (fun t _ _ => congrArg (t * ·)) (fun _ _ t => congrArg (· * t))
    mul_assoc star_mul T.val Y.val (Y⁻¹).val h
  rw [eq, Units.mul_inv, star_one, one_mul]

def Small (B : ℝ) (Y : BasisMatrix K ι) : Prop :=
  ∀ (σ : K →+* ℂ) (i j : ι), ‖σ (Y.val i j)‖ ≤ B

theorem bound (conj : ∀ (σ : K →+* ℂ) x, σ (Star.star x) = Star.star (σ x))
    {B : ℝ} {Y : BasisMatrix K ι} (h : Small B Y) (i j : ι) (σ : K →+* ℂ) :
    ‖σ (gram Y i j)‖ ≤ Fintype.card ι * B ^ 2 := by
  rw [gram, Matrix.mul_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, B ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [map_mul, norm_mul, Matrix.conjTranspose_apply, conj, norm_star, sq]
      exact mul_le_mul (h σ k i) (h σ k j) (norm_nonneg _) ((norm_nonneg _).trans (h σ k i))
    _ = _ := by simp

/-- Store one rational basis per integral Gram matrix in the indicated
    box. Each index records only the Gram matrix. -/
def Patterns (K ι : Type) [Field K] [NumberField K] [StarRing K] [Fintype ι] [DecidableEq ι]
    (C : ℝ) :=
  {M : Matrix ι ι K // (∃ Y : BasisMatrix K ι, gram Y = M) ∧
    ∀ i j, (∃ a : 𝓞 K, M i j = a.val) ∧ ∀ σ : K →+* ℂ, ‖σ (M i j)‖ ≤ C}

instance (C : ℝ) : Finite (Patterns K ι C) := by
  let S := {x : K | (∃ a : 𝓞 K, x = a.val) ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ C}
  have : Finite S := (Quadratic.Level.Height.finite_elements K C).to_subtype
  let record : Patterns K ι C → ι → ι → S := fun M i j => ⟨M.val i j, M.property.2 i j⟩
  apply Finite.of_injective record
  intro M N eq
  exact Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun eq i) j))

def model {C : ℝ} (M : Patterns K ι C) : BasisMatrix K ι := M.property.1.choose

theorem clear_models (K ι : Type) [Field K] [NumberField K] [StarRing K] [Fintype ι]
    [DecidableEq ι] (C : ℝ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (M : Patterns K ι C) (i j : ι),
      ∃ a : 𝓞 K, (r : K) * ((model M)⁻¹).val i j = a.val := by
  obtain ⟨r, hr, h⟩ := Quadratic.Level.Height.clear K
    (fun p : Patterns K ι C × ι × ι => ((model p.1)⁻¹).val p.2.1 p.2.2)
  exact ⟨r, hr, fun M i j => h (M, i, j)⟩

end Inequality.Ramification.Frames
end
