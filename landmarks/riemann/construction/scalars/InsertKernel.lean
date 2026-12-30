import Supported
import FiniteLattice
import UnitValue

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum

variable {K : Type} [Field K] [NumberField K] {n a b : 𝓞 K} {z : K}

private theorem atPlace (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    diagonal K x v ∈ v.adicCompletionIntegers K ↔ v.valuation K x ≤ 1 := by
  rw [mem_adicCompletionIntegers, ← valuedAdicCompletion_eq_valuation' v x]
  rfl

private theorem cancel (v : HeightOneSpectrum (𝓞 K)) {x y b : K}
    (hb : v.valuation K b = 1) (h : x * b = y) : v.valuation K x = v.valuation K y :=
  Transported.unit_value K _ (· * ·) (· * ·) 1 (v.valuation K) Eq Eq
    (fun _ _ _ => Eq.trans) (fun t => (mul_one t).symm)
    (fun t _ _ => congrArg (t * ·)) (fun i j => (map_mul _ i j).symm)
    (fun _ _ => congrArg _) _ _ _ hb.symm h

theorem integral_insert (e : z * b.val = a.val)
    (hb : IsUnit (Ideal.Quotient.mk (Ideal.span {n}) b)) :
    insertAt n z ∈ integers K := by
  intro v
  by_cases h : n ∈ v.asIdeal
  · rw [atLevel n z h, atPlace, cancel v (regular n hb v h) e]
    exact v.valuation_le_one a
  · rw [away n z h]
    exact (v.adicCompletionIntegers K).one_mem

theorem insert_kernel (hn : n.val ≠ 0) (e : z * b.val = a.val)
    (hb : IsUnit (Ideal.Quotient.mk (Ideal.span {n}) b)) :
    insertAt n z - 1 ∈ scaled K n.val ↔ a - b ∈ Ideal.span {n} := by
  have diag : a - b ∈ Ideal.span {n} ↔ diagonal K (a.val - b.val) ∈ scaled K n.val := by
    rw [Ideal.mem_span_singleton, diagonal_scaled_iff K hn]
    exact exists_congr fun _ => RingOfIntegers.ext_iff
  rw [diag, scaled_iff K hn, scaled_iff K hn, ← map_mul]
  refine forall_congr' fun v => ?_
  rw [atPlace]
  by_cases h : n ∈ v.asIdeal
  · have eq : (diagonal K n.val⁻¹ * (insertAt n z - 1)) v =
        diagonal K (n.val⁻¹ * (z - 1)) v := by
      rw [map_mul, map_sub, map_one]
      change diagonal K n.val⁻¹ v * (insertAt n z v - 1) =
        diagonal K n.val⁻¹ v * (diagonal K z v - 1)
      rw [atLevel n z h]
    rw [eq, atPlace, cancel v (regular n hb v h) (show n.val⁻¹ * (z - 1) * b.val =
      n.val⁻¹ * (a.val - b.val) by rw [mul_assoc, sub_mul, e, one_mul])]
  · have hv : v.valuation K n.val = 1 := (valuation_eq_one_iff_notMem (K := K) v).mpr h
    have rhs : v.valuation K (n.val⁻¹ * (a.val - b.val)) ≤ 1 := by
      rw [map_mul, map_inv₀, hv, inv_one, one_mul]
      exact v.valuation_le_one (a - b)
    refine iff_of_true ?_ rhs
    change diagonal K n.val⁻¹ v * (insertAt n z v - 1) ∈ _
    rw [away n z h, sub_self, mul_zero]
    exact (v.adicCompletionIntegers K).zero_mem

end Quadratic.Level.Finite
end
