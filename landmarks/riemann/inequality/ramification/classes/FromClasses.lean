import ClassCut

namespace Inequality.Ramification
open New Module Residues

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}

/-- The remaining analytic data for a particular inclusion. These are the
    lift, lattice, projection, comparison and local estimates from the
    residue argument. All use the *same* source and inclusion. -/
inductive Estimates (D : @Data P fields) (hl : 45 ≤ D.logB)
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (card : ∀ i, Nat.card (K i) = D.N)
    {S X : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [Fintype X] [MulAction (UnitsAt K) X] (a : Scalars (UnitsAt K) X S) {s : ℕ}
    (cut : Vec s →ₗ[ℂ] S) (eq : Equations K a.translate cut) : Prop where
  | intro {t : ℕ} (W : System s t) (f : Adic.Family t)
      [Group (f.system W).G] [Fintype (f.system W).G] {T I E : Type}
      [Fintype I] [Nonempty I] [NormedAddCommGroup E]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (m : Model D W f S T I E cut (a.restrict D cut (generators K card)
        (count K card).le (orders K card) (eq.cycles K card a.translate cut)))
      (estimates : Short.Estimates (m.source hl) m.vectors (D.m * D.totalRemainder) D.x)
      (system : Adic.Hecke.SystemData D W f)

/-- No choices of class representatives, evaluation basis, action on
    points, lifts of generators or coordinates of the cut are inputs. -/
inductive AtFields (D : @Data P fields) (hl : 45 ≤ D.logB)
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (card : ∀ i, Nat.card (K i) = D.N) : Prop where
  | intro {H Z S : Type} [Group H] [Group Z] [NormedAddCommGroup S]
      [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {n : ℕ} [NeZero n]
      (L : Levels H) (R : Reduction L Z (UnitsAt K))
      (ρ : Representation ℂ L.rational (Vec n)) (e : S ≃ₗ[ℂ] L.forms ρ)
      (build :
        let _ := R.action
        let _ := finitePoints ρ e
        let _ := Fintype.ofFinite L.Points
        let a := R.coordinates ρ e
        Function.Injective (restriction K a.translate) →
          Estimates D hl K card a (restriction K a.translate) (equations K a.translate))

def Realized (D : @Data P fields) (hl : 45 ≤ D.logB) : Prop :=
  ∃ (s t : ℕ) (W : System s t) (f : Adic.Family t), ResidueInputs D W f hl

theorem AtFields.residue {hl : 45 ≤ D.logB}
    {K : Fin D.f → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {card : ∀ i, Nat.card (K i) = D.N} (h : AtFields D hl K card) : Realized D hl := by
  cases h with
  | intro L R ρ e build =>
    let _ := R.action
    let _ := finitePoints ρ e
    let _ := Fintype.ofFinite L.Points
    let a := R.coordinates ρ e
    cases build (injective K a.translate) with
    | intro W f m estimates system =>
      exact ⟨_, _, W, f, .intro K card a _ (equations K a.translate) m estimates system⟩

inductive ClassInputs (D : @Data P fields) (hl : 45 ≤ D.logB) : Prop where
  | intro (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
      (card : ∀ i, Nat.card (K i) = D.N) (data : AtFields D hl K card)

end Inequality.Ramification

namespace Projection
open New Inequality

def ClassEstimates (fields : Construction.Fields) : Prop :=
  ∀ {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB), Ramification.ClassInputs D hl

theorem residuesOfClasses (fields : Construction.Fields) (h : ClassEstimates fields) :
    ResidueEstimates fields := by
  intro P D hl
  cases h D hl with
  | intro _ _ data => exact data.residue

theorem classCost (fields : Construction.Fields) (h : ClassEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  residueCost fields (residuesOfClasses fields h) D hl

end Projection

theorem Criterion.fromClasses
    (inputs : ∃ cutoff, Projection.ClassEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromResidues ⟨cutoff, Projection.residuesOfClasses _ estimates⟩
