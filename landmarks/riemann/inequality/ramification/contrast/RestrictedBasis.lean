import FullCoordinates
import Columns
import ClassCut

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical
open New Residues
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S] (a : Scalars (UnitsAt K) X S)

abbrev Index := Selected (fun i => (K i)ˣ) (Fiber a)

theorem membership (v : S) :
    v ∈ space K a.translate ↔ ∀ b : Fiber a, Balanced (fun x => full a v (x, b)) := by
  simp only [space, Submodule.mem_iInf, LinearMap.mem_ker]
  have entry (i : Fin D.f) (g : UnitsAt K) (b : Fiber a) :
      full a ((∑ u : (K i)ˣ, a.translate (place K i u)) v) (g, b) =
      ∑ u : (K i)ˣ, full a v (g * Pi.mulSingle i u, b) := by
    rw [LinearMap.sum_apply, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun u _ => shift a (place K i u) g v b
  constructor
  · intro h b x i
    rw [← entry, h, map_zero]
    rfl
  · intro h i
    apply (full a).injective
    rw [map_zero]
    funext p
    exact (entry i p.1 p.2).trans (h p.2 p.1 i)

def coordinates : space K a.translate →ₗ[ℂ] (Index K a → ℂ) where
  toFun v p := full a v.val (keep p)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem unique : Function.Injective (coordinates K a) := by
  intro v w eq
  apply Subtype.ext
  apply (full a).injective
  funext p
  have same := determine _ _ ((membership K a v).mp v.property p.2)
    ((membership K a w).mp w.property p.2) (fun y => congrFun eq (y, p.2))
  exact congrFun same p.1

def vector (p : Index K a) : space K a.translate :=
  ⟨(full a).symm (column p), by
    rw [membership, LinearEquiv.apply_symm_apply]
    exact line p⟩

theorem entry (p q : Index K a) :
    coordinates K a (vector K a p) q = if q = p then 1 else 0 := by
  change full a ((full a).symm (column p)) (keep q) = _
  rw [LinearEquiv.apply_symm_apply, delta]
  by_cases same : q = p <;> simp [same]

def restricted : space K a.translate ≃ₗ[ℂ] (Index K a → ℂ) := by
  refine LinearEquiv.ofBijective (coordinates K a) ⟨unique K a, ?_⟩
  intro f
  refine ⟨∑ p, f p • vector K a p, ?_⟩
  ext q
  simp [Finset.sum_apply, entry]

end Inequality.Ramification.Contrast
end
