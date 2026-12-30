import FrameSandwich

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

/-- The possible residues of integral numerators in one frame. -/
def kernel (r : ℕ) {X : Ambient D} {Y : Frame D} (inside : Inside D X Y) :=
  {z : BasisIndex D → Residues (E D) (denominator D r) |
    residueMatrix D (denominator D r) inside *ᵥ z = 0}

variable {X : Ambient D} {Y : Frame D} {r : ℕ}
    (inside : Inside D X Y) (pos : 0 < r) (clear : ClearsInverse D X Y r)

include pos in
theorem finite_kernel : Finite (kernel D r inside) := by
  have := finite_quotient (E D) (denominator_ne D pos)
  infer_instance

include pos in
theorem numerator_test {u : Raw D} {a : Values D}
    (num : (denominator D r).val • u = liftValues D a) :
    u ∈ fiber D X Y ↔ residueVector D (denominator D r) a ∈ kernel D r inside := by
  have eq : u ∈ fiber D X Y ↔ _ := forall_congr' (frame_at D X Y u)
  exact eq.trans (residual_iff D (denominator_ne D pos) inside num)

include pos clear in
theorem fiber_test (u : Raw D) :
    u ∈ fiber D X Y ↔ ∃ a : Values D,
      (denominator D r).val • u = liftValues D a ∧
      residueVector D (denominator D r) a ∈ kernel D r inside := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := upper_inclusion D clear h
    exact ⟨a, ha.symm, (numerator_test D inside pos ha.symm).mp h⟩
  · rintro ⟨a, ha, ok⟩
    exact (numerator_test D inside pos ha).mpr ok

include pos clear in
theorem at_point (v : Raw D) :
    (∀ w, IntegralAt D X v w) ↔ ∃ a : Values D,
      (denominator D r).val • basisAction D Y⁻¹ v = liftValues D a ∧
      residueVector D (denominator D r) a ∈ kernel D r inside := by
  rw [← fiber_test D inside pos clear, fiber, Set.mem_ofPred_eq, undo]

include pos in
/-- The kernel has no spurious solutions. Every residue in it comes
    from an actual gauge-integral vector. -/
theorem realize_residue (z : kernel D r inside) :
    ∃ u ∈ fiber D X Y, ∃ a : Values D,
      (denominator D r).val • u = liftValues D a ∧
      residueVector D (denominator D r) a = z.val := by
  let t := denominator D r
  have nz : t.val ≠ 0 := fun h => denominator_ne D pos (RingOfIntegers.ext h)
  choose a ha using fun i => diagonal_surjective (E D) (denominator_ne D pos) (z.val i)
  have e : residueVector D t a = z.val := funext ha
  let u := t.val⁻¹ • liftValues D a
  have num : t.val • u = liftValues D a := smul_inv_smul₀ nz _
  exact ⟨u, (numerator_test D inside pos num).mpr (e.symm ▸ z.property), a, num, e⟩

/-- Two fractions with this denominator give the same residue vector
    precisely when the frame coordinates differ by an integral tuple. -/
theorem same_residue {t : O D} (ht : t ≠ 0) {u v : Raw D} {a b : Values D}
    (ha : t.val • u = liftValues D a) (hb : t.val • v = liftValues D b) :
    residueVector D t a = residueVector D t b ↔ u - v ∈ Set.range (liftValues D) := by
  have eq (i : BasisIndex D) : (a i - b i).val = t.val * (u - v) i := by
    change (a i).val - (b i).val = t.val * (u i - v i)
    rw [mul_sub]
    exact congrArg₂ (· - ·) (congrFun ha i).symm (congrFun hb i).symm
  have iff_div (i : BasisIndex D) :
      residueVector D t a i = residueVector D t b i ↔ t ∣ a i - b i := by
    change diagonalReduction (E D) t (a i) = diagonalReduction (E D) t (b i) ↔ _
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, diagonal_kernel (E D) ht,
      Ideal.mem_span_singleton]
  constructor
  · intro h
    choose c hc using fun i => (iff_div i).mp (congrFun h i)
    refine ⟨c, funext fun i => ?_⟩
    have nz : t.val ≠ 0 := fun hz => ht (RingOfIntegers.ext hz)
    apply mul_left_cancel₀ nz
    rw [← eq, hc]
    rfl
  · rintro ⟨c, hc⟩
    refine funext fun i => (iff_div i).mpr ⟨c i, RingOfIntegers.ext ?_⟩
    rw [eq, ← hc]
    rfl

end Inequality.Ramification.Localize
end
