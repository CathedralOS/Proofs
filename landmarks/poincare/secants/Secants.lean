import ReceiveMean
import Fields
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! An angle lift of short secants. The integrated velocity extends the
divided difference continuously to zero duration. The lift on this edge
is exactly the chosen logarithm of the ambient velocity, by uniqueness. -/

namespace Poincare.Secants

open Set

private theorem continuous_log {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {f : X → ℂ} (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) {x : X} {y : ℂ} (hxy : Complex.exp y = f x) :
    ∃ g : X → ℂ, Continuous g ∧ g x = y ∧ ∀ z, Complex.exp (g z) = f z := by
  let F : C(X, {z : ℂ // z ≠ 0}) := ⟨fun x ↦ ⟨f x, hn x⟩, hf.subtype_mk _⟩
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F x y (Subtype.ext hxy)
  exact ⟨g, g.continuous, hg₀, fun z ↦ congrArg Subtype.val (congrFun hg z)⟩

theorem agree {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (h0 : f 0 = g 0)
    (he : ∀ t, Complex.exp (f t) = Complex.exp (g t)) : ∀ t, f t = g t := by
  intro t
  exact Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_univ hf.continuousOn
    hg.continuousOn (fun x _ ↦ Subtype.ext (he x)) (mem_univ 0) h0 (mem_univ t)

private theorem averages {f γ : ℝ → ℂ}
    (hf : Continuous f) (hd : ∀ t, HasDerivAt γ (f t) t) :
    ∃ A : ℝ → ℝ → ℂ, Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) ∧
      (∀ t, A t 0 = f t) ∧ ∀ t u, u • A t u = γ (t + u) - γ t := by
  let A (t u : ℝ) := ∫ r in (0 : ℝ)..1, f (t + u * r)
  have hA : Continuous (fun p : ℝ × ℝ ↦ A p.1 p.2) := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) r ↦ f (p.1 + p.2 * r))
      (hf.comp (continuous_fst.fst.add (continuous_fst.snd.mul continuous_snd))) 0 1
  refine ⟨A, hA, ?_, ?_⟩
  · intro t
    simp only [A, zero_mul, add_zero, intervalIntegral.integral_const, sub_zero, one_smul]
  · intro t u
    unfold A
    rw [intervalIntegral.smul_integral_comp_add_mul f, mul_zero, mul_one, add_zero]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (hf.intervalIntegrable _ _)

private theorem nonzero (φ : _root_.Flow ℝ ℂ) {z : ℂ} {R : ℝ}
    (free : ∀ u ∈ Ioc 0 R, φ u z ≠ z)
    {A : ℝ → ℝ → ℂ} (initial : ∀ t, A t 0 ≠ 0)
    (chord : ∀ t u, u • A t u = φ (t + u) z - φ t z) :
    ∀ t u, u ∈ Icc 0 R → A t u ≠ 0 := by
  intro t u hu
  rcases hu.1.eq_or_lt with h|h
  · rw [← h]
    exact initial t
  exact Transported.average_nonzero ℝ ℂ (· + ·) φ Eq (fun _ _ => Eq.symm)
    (fun _ _ _ => Eq.trans) (fun s d x => φ.map_add s d x)
    (fun s _ _ h => (φ.toHomeomorph s).injective h) 0 (· • ·) (· - ·) False
    (fun d _ e => by rw [e, smul_zero]) (fun _ _ => sub_eq_zero.mp)
    z t u (A t u) (chord t u) (free u ⟨h, hu.2⟩)

theorem lift (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hn : ∀ z, v z ≠ 0) (hd : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {z : ℂ} {R : ℝ} (hR : 0 ≤ R) (free : ∀ u ∈ Ioc 0 R, φ u z ≠ z) :
    ∃ (V : ℂ → ℂ) (L : ℝ × ℝ → ℂ),
      Continuous V ∧ Continuous L ∧
      (∀ x, Complex.exp (V x) = v x) ∧ (∀ t, L (t, 0) = V (φ t z)) ∧
      ∀ t u, u ∈ Icc 0 R → u • Complex.exp (L (t, u)) = φ (t + u) z - φ t z := by
  obtain ⟨A, hA, base, chord⟩ := averages
    (f := fun t ↦ v (φ t z)) (γ := fun t ↦ φ t z)
    (hv.comp (φ.continuous continuous_id continuous_const)) (hd z)
  let clip (u : ℝ) := max 0 (min u R)
  have hc : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have keep (u : ℝ) (hu : u ∈ Icc 0 R) : clip u = u := by
    unfold clip
    rw [min_eq_left hu.2, max_eq_right hu.1]
  have zero : clip 0 = 0 := keep 0 ⟨le_rfl, hR⟩
  let F (p : ℝ × ℝ) := A p.1 (clip p.2)
  have hF : Continuous F := hA.comp (continuous_fst.prodMk (hc.comp continuous_snd))
  have nz (p : ℝ × ℝ) : F p ≠ 0 :=
    nonzero φ free (A := A) (fun t ↦ by rw [base]; exact hn _) chord
      p.1 (clip p.2) ⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩
  obtain ⟨V, hV, _, expV⟩ := continuous_log hv hn (Complex.exp_log (hn z))
  have hstart : Complex.exp (V z) = F (0, 0) := by
    change Complex.exp (V z) = A 0 (clip 0)
    rw [zero, base, φ.map_zero_apply, expV]
  obtain ⟨L, hL, hL0, expL⟩ := continuous_log hF nz hstart
  refine ⟨V, L, hV, hL, expV, ?_, ?_⟩
  · apply agree (f := fun t ↦ L (t, 0)) (g := fun t ↦ V (φ t z))
      (hL.comp (continuous_id.prodMk continuous_const))
      (hV.comp (φ.continuous continuous_id continuous_const))
    · rw [φ.map_zero_apply]
      exact hL0
    · intro t
      rw [expL, expV]
      change A t (clip 0) = v (φ t z)
      rw [zero, base]
  · intro t u hu
    rw [expL]
    change u • A t (clip u) = _
    rw [keep u hu, chord]

end Poincare.Secants
