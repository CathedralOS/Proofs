import ReceiveClear
import FiniteReduction
import MatrixLevel

noncomputable section
namespace Inequality.Ramification.Denominators
open NumberField Quadratic.Level.Finite

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (r s : 𝓞 K)

abbrev modulus := r * (s * r)

def Clears (X : Matrix ι ι (Adeles K)) : Prop :=
  ∀ i j, diagonal K r.val * X i j ∈ integers K

/-- Record the cleared entries modulo r²s. -/
def residues (X : Matrix ι ι (Adeles K)) (h : Clears r X) : ι → ι → Residues K (modulus r s) :=
  fun i j => reduce K (modulus r s) ⟨_, h i j⟩

theorem product (hr : r ≠ 0) {x y : Adeles K} (hx : diagonal K r.val * x ∈ integers K)
    (hy : diagonal K r.val * y ∈ scaled K (modulus r s).val) : x * y ∈ scaled K s.val := by
  have hn : r.val ≠ 0 := fun h => hr (RingOfIntegers.ext h)
  change ∃ q ∈ integers K, diagonal K (r.val * (s.val * r.val)) * q = diagonal K r.val * y at hy
  obtain ⟨q, hq, div⟩ := hy
  rw [map_mul, map_mul] at div
  have regular : IsUnit (diagonal K r.val) := (isUnit_iff_ne_zero.mpr hn).map (diagonal K)
  have eq := Transported.clear_product (Adeles K) (· * ·) Eq
    (fun _ _ _ => Eq.trans) (fun t _ _ => congrArg (t * ·))
    mul_assoc mul_left_comm (fun a b c => (mul_assoc a b c).symm)
    (diagonal K r.val) (diagonal K s.val) x y q (fun _ _ => regular.mul_left_cancel) div.symm
  exact ⟨_, (integers K).mul_mem hx hq, eq.symm⟩

theorem defect (hr : r ≠ 0) {X Y Z : Matrix ι ι (Adeles K)}
    (hx : Clears r X) (hy : Clears r Y) (hz : Clears r Z) (inv : Z * X = 1)
    (eq : residues r s X hx = residues r s Y hy) : Congruence.Holds s (Z * Y) := by
  intro i j
  rw [← inv, ← mul_sub, Matrix.mul_apply]
  apply (scaled K s.val).sum_mem
  intro k _
  apply product r s hr (hz i k)
  rw [Matrix.sub_apply, mul_sub]
  have match_entry := congrFun (congrFun eq k) j
  exact (reduce_zero_iff K (modulus r s)
    (⟨_, hy k j⟩ - ⟨_, hx k j⟩)).mp (by rw [map_sub]; exact sub_eq_zero.mpr match_entry.symm)

end Inequality.Ramification.Denominators
end
