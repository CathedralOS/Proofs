noncomputable section
namespace Inequality.Divisibility
open Real Finset Matrix

variable {s t l : ℕ} {W : System s t} {r : Rates} {full : ℕ} {unit : ℝ}
  {p : Place t l} {raw : W.G → (Vec s →ₗ[ℂ] Vec t)}

-- Probes index the permitted twists and evaluation points. One source
-- matrix works simultaneously for every probe and every translate.
structure Chain (W : System s t) (p : Place t l) (r : Rates) (full : ℕ)
    (raw : W.G → (Vec s →ₗ[ℂ] Vec t)) where
  Probe : Type
  gauge : Probe → Vec s → ℝ
  scale : ∀ i c v, gauge i (c • v) = p.value c * gauge i v
  project : ∀ v, (∀ i, gauge i v ≤ 1) → ∀ g, raw g v ∈ p.integral
  j : ℕ
  small : (j : ℝ) ≤ r.error l * full
  source : Set (Vec s)
  colength : ∀ n (x : Fin n → Vec s), (∀ i, x i ∈ W.integral) →
    ∃ u : Matrix (Fin n) (Fin n) p.O, u.det ∣ (l : p.O) ^ j ∧
      ∀ i, (∑ k, (u i k : ℂ) • x k) ∈ source
  bound : ∀ v ∈ source, ∀ i, gauge i v ≤ (l : ℝ) ^ (r.error l - r.gain l)

namespace Chain
variable (a : Chain W p r full raw)

theorem integral (norm : ∀ g, W.maps g = r.scalar • raw g) (g : W.G)
    (v : Vec s) (hv : v ∈ a.source) : W.maps g v ∈ p.integral := by
  rw [norm g, LinearMap.smul_apply, ← map_smul]
  apply a.project
  intro i
  rw [a.scale]
  exact p.normalize r (a.bound v hv i)

include a in
theorem matrix (norm : ∀ g, W.maps g = r.scalar • raw g) (g : W.G)
    {I : Type} [Fintype I] [DecidableEq I] (y : I → Vec t)
    (hy : ∀ i, y i ∈ W.maps g '' W.integral) : p.Carries y (full * r.error l) := by
  let e := Fintype.equivFin I
  choose x hx hxy using hy
  obtain ⟨u, hd, hu⟩ := a.colength _ (x ∘ e.symm) fun i => hx _
  refine ⟨u.submatrix e e, ?_, fun i => ?_⟩
  · rw [det_submatrix_equiv_self]
    exact p.divisor (a.small.trans_eq (mul_comm _ _)) hd
  · have h := a.integral norm g _ (hu (e i))
    simpa only [map_sum, map_smul, Function.comp_apply, hxy,
      ← e.sum_comp, Equiv.symm_apply_apply, submatrix_apply] using h

end Chain

structure Data (W : System s t) (unit : ℝ) where
  rates : Rates
  budget : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, rates.error l * log l ≤ unit
  full : ℕ
  omitted : ℝ
  half : omitted ≤ 2⁻¹
  dimension : (1 - omitted) * full ≤ (s : ℝ)
  raw : W.G → (Vec s →ₗ[ℂ] Vec t)
  normalized : ∀ g, W.maps g = rates.scalar • raw g
  place : ∀ i, Place t (W.places.prime i)
  model : W.places = places W.places.prime place
  chain : ∀ i, Chain W (place i) rates full raw

theorem Data.total (a : Data W unit) (U : Finset ℕ) (primes : ∀ l ∈ U, l.Prime) :
    ∑ l ∈ U, a.full * a.rates.error l * log l ≤ s * (2 * unit) := by
  have hu : 0 ≤ unit := by simpa using a.budget ∅ (by simp)
  simp only [mul_assoc, ← Finset.mul_sum]
  exact Transported.index_budget ℝ (· ≤ ·) (· * ·) 0 (2⁻¹) 2 (fun _ _ _ => le_trans)
    (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha)
    (fun _ _ _ h hc => mul_le_mul_of_nonneg_right h hc)
    (fun _ _ h => by linarith) (fun _ _ _ => le_of_eq (by ring))
    a.full s (1 - a.omitted) _ unit a.dimension (by linarith [a.half]) (by positivity)
    (a.budget U primes) hu

theorem single (a : Data W unit) (g : W.G) {I : Type} [Fintype I] (y : I → Vec t)
    (hy : ∀ i, y i ∈ W.maps g '' W.integral) : W.places.Index y (s * (2 * unit)) := by
  rw [a.model]
  refine ⟨fun l => a.full * a.rates.error l, fun l => mul_nonneg (by positivity)
    (a.rates.nonnegative l), a.total, fun i => ?_⟩
  intro _ _
  exact (a.chain i).matrix a.normalized g y hy

end Inequality.Divisibility
end
