import GaugePresentation

namespace Projection
open Inequality.Ramification.Arithmetic
open New Inequality Inequality.Ramification Quadratic.Level Quadratic.Level.Finite
  Residues Definite Denominators Module
attribute [local instance] Quadratic.Level.residueClass adelicStar

/-- The pullback lattice and normalized maps are prescribed. At each
    place only the basis of the pullback needs a matrix witness. -/
def PresentationEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    let L := standardLevel D hl
    let r := (Grid.uniform D hl).choose
    let _ := Grid.finite D hl
    let R := ((standard D).scaling (supported D) hl).reduction hl
    let K := residue D
    let _ := R.action
    let _ := Fintype.ofFinite L.Points
    let ρ := Symmetric.sourceAction D
    let a := R.coordinates ρ (L.realization ρ)
    Nat.card L.Points ≤ capacity D (r : O D) →
    (∀ u v, ‖a.translate u v‖ = ‖v‖) →
    ∀ inj : Function.Injective (restriction K a.translate),
    (D.N - 1) ^ D.f * Contrast.Rank K a =
      (D.N - 2) ^ D.f * finrank ℂ (L.Hilbert (Fintype.card (Weights.Index D))) →
    (∀ p : Contrast.Index K a,
      ‖restriction K a.translate (Contrast.basis K a p)‖ ^ 2 = (2 : ℝ) ^ D.f) →
      letI := (Localize.source_free D hl).1
      letI := (Localize.source_free D hl).2
      let free := Localize.free_comap (restriction K a.translate).toAddMonoidHom inj
        (Localize.gauge D hl)
      letI : Module.Finite ℤ (pull K a (Localize.gauge D hl)) := free.1
      letI : Module.Free ℤ (pull K a (Localize.gauge D hl)) := free.2
      Presented K a (Localize.gauge D hl)

theorem arithmeticOfPresentation (cutoff : Parameters → ℝ) (h : PresentationEstimates cutoff) :
    ArithmeticEstimates cutoff := by
  intro P D hl L r grid R K action finitePoints ρ a bound iso inj dims columns
  let _ := Quadratic.fields cutoff
  let _ := (Localize.source_free D hl).1
  let _ := (Localize.source_free D hl).2
  let free := Localize.free_comap (restriction K a.translate).toAddMonoidHom inj
    (Localize.gauge D hl)
  let _ : Module.Finite ℤ (pull K a (Localize.gauge D hl)) := free.1
  let _ : Module.Free ℤ (pull K a (Localize.gauge D hl)) := free.2
  exact supply_lift K a (Localize.gauge D hl) (h D hl bound iso inj dims columns)

theorem presentationCost (cutoff : Parameters → ℝ) (h : PresentationEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  arithmeticCost cutoff (arithmeticOfPresentation cutoff h)

end Projection

theorem Criterion.fromPresentation (inputs : ∃ cutoff, Projection.PresentationEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromIntegralFrames ⟨cutoff, Projection.arithmeticOfPresentation cutoff estimates⟩
