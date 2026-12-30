import FrameTest
import GaugeGenerators
import StandardFrames

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Frames

def transport (g : (standard D).rational) (v : Raw D) : Raw D :=
  arithmeticSchur D ((standard D).matrices g) *ᵥ v

variable (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

include hl in
theorem transport_normalized (g : (standard D).rational) (v : Raw D) :
    normalized D (fixedLift D ∘ transport D g v) =
      sourceAction D g (normalized D (fixedLift D ∘ v)) := by
  rw [← normalized_action, ← arithmetic_embedding D hl g]
  exact congrArg (normalized D) (funext ((fixedLift D).toRingHom.map_mulVec _ _))

include hl in
theorem transport_at (g : (standard D).rational) (k : (standard D).level)
    {X : Ambient D} {v : Raw D} {w : Place D} (h : IntegralAt D X v w) :
    IntegralAt D (g.val * X * k.val) (transport D g v) w := by
  let e := algebraMap (E D) (Completion D w)
  have eq : e ∘ transport D g v =
      localMatrix D w (((standard D).matrices g).map (embed D)) *ᵥ (e ∘ v) := by
    rw [local_field]
    exact funext (e.map_mulVec _ _)
  have rational : g.val.val = ((standard D).matrices g).map (embed D) :=
    (standard D).rational_map g
  have cancel : ((g.val * X * k.val)⁻¹).val * g.val.val =
      (k.val⁻¹).val * (X⁻¹).val := congrArg Subtype.val
    (show (g.val * X * k.val)⁻¹ * g.val = k.val⁻¹ * X⁻¹ by simp [_root_.mul_inv_rev, mul_assoc])
  intro i
  rw [eq, ← rational, Matrix.mulVec_mulVec, ← local_mul, cancel, local_mul, ← Matrix.mulVec_mulVec]
  exact local_apply D w (chosen_integral D
    ((standard D).chosen.inv_mem ((standardLevel D hl).small k.property))) h i

theorem test_representatives (f : SourceForms D hl) :
    GaugeIntegral D hl f ↔ ∀ c : Point D hl, ∃ v : Raw D,
      f.val c.out = normalized D (fixedLift D ∘ v) ∧ ∀ w, IntegralAt D c.out v w := by
  refine ⟨fun h c => h c.out, ?_⟩
  intro test X
  let L := standardLevel D hl
  let c := L.point X
  let g : (standard D).rational := L.multiplier X
  obtain ⟨v, hv, ok⟩ := test c
  obtain ⟨k, eq⟩ := L.factor X
  refine ⟨transport D g v, ?_, fun w => ?_⟩
  · rw [L.recover (sourceAction D) _ X, hv, transport_normalized D hl]
    rfl
  · change X = g.val * c.out * k.val at eq
    have atPoint := transport_at D hl g k (ok w)
    rw [← eq] at atPoint
    exact atPoint

/-- The test data are independent of the value of the form. -/
structure Test (X : Ambient D) where
  Y : Frame D
  inside : Inside D X Y
  r : ℕ
  positive : 0 < r
  clear : ClearsInverse D X Y r

def passes {X : Ambient D} (T : Test D X) (z : Vec (Fintype.card (Index D))) :=
  ∃ a : Values D, residueVector D (denominator D T.r) a ∈ kernel D T.r T.inside ∧
    z = normalized D (fixedLift D ∘
      basisAction D T.Y ((denominator D T.r).val⁻¹ • liftValues D a))

theorem passes_iff {X : Ambient D} (T : Test D X) (z : Vec (Fintype.card (Index D))) :
    passes D T z ↔ ∃ v : Raw D, z = normalized D (fixedLift D ∘ v) ∧ ∀ w, IntegralAt D X v w := by
  let t := denominator D T.r
  have nz : t.val ≠ 0 := fun h => denominator_ne D T.positive (RingOfIntegers.ext h)
  constructor
  · rintro ⟨a, ok, value⟩
    refine ⟨basisAction D T.Y (t.val⁻¹ • liftValues D a), value, ?_⟩
    exact (numerator_test D T.inside T.positive (smul_inv_smul₀ nz (liftValues D a))).mpr ok
  · rintro ⟨v, value, localValues⟩
    obtain ⟨a, eq, ok⟩ := (at_point D T.inside T.positive T.clear v).mp localValues
    refine ⟨a, ok, ?_⟩
    rw [← eq, inv_smul_smul₀ nz, undo, value]

def testAt (c : Point D hl) : Test D c.out :=
  let frames := Pairing.improved_frames D hl
  let h := clear_inverse D c.out (frame D hl frames c)
  ⟨_, frame_inside D hl frames c, h.choose, h.choose_spec.1, h.choose_spec.2⟩

/-- One finite quotient per class and no quantifier over places. -/
theorem gauge_iff (f : SourceForms D hl) :
    GaugeIntegral D hl f ↔ ∀ c : Point D hl, passes D (testAt D hl c) (f.val c.out) := by
  rw [test_representatives]
  exact forall_congr' (fun c => (passes_iff D (testAt D hl c) (f.val c.out)).symm)

end Inequality.Ramification.Localize
end
