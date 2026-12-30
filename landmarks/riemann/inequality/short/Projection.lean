import Scalar
import Restriction
import Scale
import Normalize
import FromRatios

noncomputable section
namespace Inequality.Short
open Real New

variable {s t : ℕ} {W : System s t} {f : Adic.Family t} {S E : Type}
  [AddCommGroup S] [Module ℂ S] [NormedAddCommGroup E]
  {cut : Vec s →ₗ[ℂ] S} {e r : ℝ}

-- Separate the bound on the unprojected chain from the loss when
-- projecting a translate. Both statements refer to the same evaluations.
structure Estimates (d : Adic.Source W f e) (a : Source W.integral cut E e) (r x : ℝ) where
  Index : Type
  value : Vec s → (ℂ ≃+* ℂ) → Index → ℝ
  chain : ∀ v σ, ‖a.measure σ (cut v)‖ ^ 2 ≤ exp e → ∀ i,
    value v σ i ≤ exp (e + (W.main - r + 2 * d.rates.totalGain + e))
  project : ∀ v σ g (bound : ℝ), (∀ i, value v σ i ≤ exp bound) →
    W.size (d.raw g v) σ ≤ exp (x ^ 99 + bound)

theorem Estimates.spanning {P : Parameters} {fields : Construction.Fields} (D : @Data P fields)
    (hl : 45 ≤ D.logB) (inj : Function.Injective cut)
    {d : Adic.Source W f (D.f * D.a * D.logB ^ 3)}
    (primes : ∀ l ∈ d.rates.support, (l : ℝ) < D.x₁ ∨ l = D.N)
    {a : Source W.integral cut E (D.f * D.a * D.logB ^ 3)}
    (h : Estimates d a r D.x) {limit : ℝ}
    (pay : D.x ^ 99 + 4 * (D.f * D.a * D.logB ^ 3) + 2 * D.b ≤ limit) :
    Submodule.span ℂ (W.short r limit) = ⊤ := by
  apply a.span inj
  intro v hv size
  refine ⟨hv, fun g σ => ?_⟩
  have raw := h.project v σ g _ (h.chain v σ (size σ))
  have scalar := d.rates.scalar_le σ (d.budget _ d.rates.primes) (support D hl _ primes)
  rw [d.normalized, LinearMap.smul_apply, System.size_smul, sq, mul_assoc]
  have total := Transported.normalize_square ℝ (· ≤ ·) (· * ·) (· + ·) exp 0
    (fun _ _ _ => le_trans) (fun _ _ _ ha hb => mul_le_mul_of_nonneg_left hb ha)
    (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun c => (exp_pos c).le)
    (fun c b => (exp_add c b).symm.le) _ _ _ _ (norm_nonneg _) scalar raw
  exact total.trans (exp_le_exp.mpr (by linarith only [pay]))

end Inequality.Short
end
