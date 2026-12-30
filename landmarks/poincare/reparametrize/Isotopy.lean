import Glue

namespace Poincare.Reparametrize
open Set Metric
open scoped Manifold ContDiff Topology

-- Type of the sphere germ isotopy theorem at Space = ℝ³.
-- The replay checks the signature against the pin. Its proof is an input.
def SphereIsotopy : Prop := ∀
    (F : PartialDiffeomorph 𝓘(ℝ, Space) 𝓘(ℝ, Space) Space Space ∞)
    {c : Space} {r : ℝ} (_hr : 0 < r) (_hSF : Metric.sphere c r ⊆ F.source)
    (_hfixed : EqOn F id (Metric.sphere c r))
    (_hmap : MapsTo F ((ball c r)ᶜ ∩ F.source) (ball c r)ᶜ)
    {O : Set Space} (_hO : IsOpen O) (_hSO : Metric.sphere c r ⊆ O),
    ∃ V : Set Space, IsOpen V ∧ Metric.sphere c r ⊆ V ∧ V ⊆ F.source ∧
      ∃ Φ : ℝ → (Space ≃ₘ[ℝ] Space),
        ContDiff ℝ ∞ (fun z : ℝ × Space => Φ z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Space => (Φ z.1).symm z.2) ∧
        Φ 0 = Diffeomorph.refl 𝓘(ℝ, Space) Space ∞ ∧
        EqOn (Φ 1) F V ∧
        (∀ t, EqOn (Φ t) id (Metric.sphere c r) ∧ EqOn (Φ t).symm id (Metric.sphere c r)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, Φ t '' closedBall c r = closedBall c r) ∧
        ∃ L : Set Space, IsCompact L ∧ L ⊆ O ∧ ∀ t : ℝ,
          EqOn (Φ t) id Lᶜ ∧ EqOn (Φ t).symm id Lᶜ

theorem extension_of_isotopy (isotopy : SphereIsotopy) : Extension := by
  intro F src pointwise outside
  obtain ⟨V, hV, rim, _, Φ, _, _, _, eq, fixed, ball, _⟩ :=
    isotopy F zero_lt_one src pointwise outside isOpen_univ (subset_univ _)
  refine ⟨⟨Φ 1, (fixed 1).1, ball 1 ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
  intro p
  filter_upwards [hV.mem_nhds (rim p.property)] with x hx
  exact eq hx

/-- info: 'Poincare.Reparametrize.extension_of_isotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extension_of_isotopy

end Poincare.Reparametrize
