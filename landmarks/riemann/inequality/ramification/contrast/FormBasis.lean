import SignedBasis
import ContrastDimension
import SourceAction

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical
open New Residues Quadratic.Level Quadratic.Level.Finite Definite

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {H Z : Type} [Group H] [Group Z] {L : Levels H}
    (R : Reduction L Z (UnitsAt K)) {n : ℕ}
    (ρ : Representation ℂ L.rational (Vec n)) [Fintype L.Points]

theorem actual_norm (h : L.PreservesMass ρ) :
    let _ := R.action
    let a := R.coordinates ρ (L.realization ρ)
    ∀ p : Index K a,
      ‖restriction K a.translate (basis K a p)‖ ^ 2 = (2 : ℝ) ^ D.f := by
  let _ := R.action
  let a := R.coordinates ρ (L.realization ρ)
  intro _ _ p
  let v := restriction K a.translate (basis K a p)
  have eq : ∑ q, ‖full a v q‖ ^ 2 = ‖v‖ ^ 2 := full_norm R ρ h v
  change ‖v‖ ^ 2 = _
  rw [← eq]
  simp only [v, column_eq, norm_sq, Fintype.card_fin]

attribute [local instance] Quadratic.Level.residueClass adelicStar

theorem source {cutoff : Parameters → ℝ} (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    letI := Quadratic.fields cutoff
    let L := standardLevel D hl
    let K := residue D
    let R := ((standard D).scaling (supported D) hl).reduction hl
    let _ := R.action
    let _ := Grid.finite D hl
    let _ := Fintype.ofFinite L.Points
    let ρ := Symmetric.sourceAction D
    let a := R.coordinates ρ (L.realization ρ)
    (D.N - 1) ^ D.f * Rank K a = (D.N - 2) ^ D.f * finrank ℂ (L.Hilbert (Fintype.card (Weights.Index D))) ∧
    ∀ p : Index K a,
      ‖restriction K a.translate (basis K a p)‖ ^ 2 = (2 : ℝ) ^ D.f ∧
      restriction K a.translate (basis K a p) ∈ lattice a ∧
      ∀ σ, ‖measure a σ (restriction K a.translate (basis K a p))‖ ^ 2 = 2 ^ D.f := by
  let _ := Quadratic.fields cutoff
  let L := standardLevel D hl
  let R := ((standard D).scaling (supported D) hl).reduction hl
  let _ := Grid.finite D hl
  let _ := R.action
  let _ := Fintype.ofFinite L.Points
  let a := R.coordinates (Symmetric.sourceAction D) (L.realization (Symmetric.sourceAction D))
  exact ⟨fraction _ a (Quadratic.Level.card D), fun p =>
    ⟨actual_norm _ R _ (Symmetric.source_mass D hl) p, inside _ a p, size _ a p⟩⟩

end Inequality.Ramification.Contrast
end
