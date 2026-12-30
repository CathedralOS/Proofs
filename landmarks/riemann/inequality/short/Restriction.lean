import Covolume

noncomputable section
namespace Inequality.Short
open Module Submodule Real

variable {S E : Type} [AddCommGroup S] [Module ℂ S] [NormedAddCommGroup E]

-- Keep an ordered list. Neither commutation nor idempotence is needed.
def differences (actions : List (Module.End ℂ S)) : Module.End ℂ S :=
  (actions.map fun a => 1 - a).prod

structure Stable (lattice : AddSubgroup S) (measure : (ℂ ≃+* ℂ) → S →+ E)
    (actions : List (Module.End ℂ S)) : Prop where
  integral : ∀ a ∈ actions, ∀ v ∈ lattice, a v ∈ lattice
  isometry : ∀ a ∈ actions, ∀ σ v, ‖measure σ (a v)‖ = ‖measure σ v‖

theorem Stable.apply {lattice : AddSubgroup S} {measure : (ℂ ≃+* ℂ) → S →+ E}
    {actions : List (Module.End ℂ S)} (h : Stable lattice measure actions)
    {v : S} (hv : v ∈ lattice) :
    differences actions v ∈ lattice ∧
    ∀ σ, ‖measure σ (differences actions v)‖ ^ 2 ≤
      4 ^ actions.length * ‖measure σ v‖ ^ 2 := by
  induction actions with
  | nil => simp [differences, hv]
  | cons a rest ih =>
    obtain ⟨inside, bound⟩ := ih
      ⟨fun z hz => h.integral z (List.mem_cons_of_mem _ hz),
       fun z hz => h.isometry z (List.mem_cons_of_mem _ hz)⟩
    have step : differences (a :: rest) v = differences rest v - a (differences rest v) := by
      simp [differences]
    rw [step]
    refine ⟨lattice.sub_mem inside (h.integral a (by simp) _ inside), fun σ => ?_⟩
    rw [map_sub, List.length_cons, pow_succ (4 : ℝ)]
    have size := norm_sub_le (measure σ (differences rest v)) (measure σ (a (differences rest v)))
    rw [h.isometry a (by simp)] at size
    exact (pow_le_pow_left₀ (norm_nonneg _) size 2).trans (by linarith only [bound σ])

-- The short vectors before taking differences live in the full space.
-- The cut identifies the restricted coordinates with the image.
structure Source {s : ℕ} (integral : Set (Vec s)) (cut : Vec s →ₗ[ℂ] S)
    (E : Type) [NormedAddCommGroup E] (e : ℝ) where
  lattice : AddSubgroup S
  measure : (ℂ ≃+* ℂ) → S →+ E
  actions : List (Module.End ℂ S)
  stable : Stable lattice measure actions
  range : LinearMap.range (differences actions) = LinearMap.range cut
  inside : ∀ v, cut v ∈ lattice → v ∈ integral
  generators : Set S
  spans : span ℂ generators = ⊤
  small : ∀ v ∈ generators, v ∈ lattice ∧
    ∀ σ, 4 ^ actions.length * ‖measure σ v‖ ^ 2 ≤ exp e

theorem Source.span {s : ℕ} {integral : Set (Vec s)} {cut : Vec s →ₗ[ℂ] S} {e : ℝ}
    (a : Source integral cut E e) (inj : Function.Injective cut)
    (target : Set (Vec s))
    (includeSmall : ∀ v ∈ integral, (∀ σ, ‖a.measure σ (cut v)‖ ^ 2 ≤ exp e) → v ∈ target) :
    Submodule.span ℂ target = ⊤ := by
  apply Submodule.map_injective_of_injective inj
  rw [Submodule.map_top, ← span_image]
  refine le_antisymm (span_le.mpr (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)) ?_
  have all : Submodule.span ℂ (differences a.actions '' a.generators) = LinearMap.range cut := by
    rw [span_image, a.spans, Submodule.map_top, a.range]
  rw [← all]
  apply span_mono
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨member, size⟩ := a.small v hv
  obtain ⟨inside, bound⟩ := a.stable.apply member
  obtain ⟨x, hx⟩ : differences a.actions v ∈ LinearMap.range cut := a.range ▸
    LinearMap.mem_range_self (differences a.actions) v
  refine ⟨x, includeSmall x (a.inside x (hx.symm ▸ inside)) (fun σ => ?_), hx⟩
  rw [hx]
  exact (bound σ).trans (size σ)

end Inequality.Short
end
