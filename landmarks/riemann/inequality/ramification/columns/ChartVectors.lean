import SignedBasis

noncomputable section
namespace Inequality.Ramification.ColumnBounds
open Module Finset
open scoped Classical
open Contrast

variable {G X : Type} [CommGroup G] [MulAction G X]
    {S : Type} [AddCommGroup S] [Module ℂ S] (a : Scalars G X S)
variable [Fintype G] [Fintype X] [FiniteDimensional ℂ S]

def units : Basis (G × Fiber a) ℂ S := Basis.ofEquivFun (full a)

theorem unit_values (p : G × Fiber a) :
    full a (units a p) = Pi.single p 1 := by
  simp [units]

theorem unit_integral (p : G × Fiber a) : units a p ∈ lattice a := by
  intro q
  refine ⟨if q = p then 1 else 0, 0, ?_⟩
  by_cases h : q = p <;> simp [unit_values, h]

theorem unit_size (p : G × Fiber a) (σ : ℂ ≃+* ℂ) :
    ‖measure a σ (units a p)‖ ^ 2 = 1 := by
  rw [measure_sq, unit_values, Finset.sum_eq_single_of_mem p (mem_univ _)]
  · simp
  · intro q _ ne
    simp [Pi.single_eq_of_ne ne]

section
open New Residues
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {Y V : Type} [Fintype Y] [MulAction (UnitsAt K) Y]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Scalars (UnitsAt K) Y V)

theorem read_coeff (v : Vec (Rank K b)) (p : Index K b) :
    (basis K b).repr v p = full b (restriction K b.translate v) (keep p) :=
  Basis.ofEquivFun_repr_apply _ _ _

theorem coeff_bound (v : Vec (Rank K b)) (σ : ℂ ≃+* ℂ) :
    ∑ p, ‖σ ((basis K b).repr v p)‖ ^ 2 ≤
      ‖measure b σ (restriction K b.translate v)‖ ^ 2 := by
  have inj : Function.Injective (keep (U := fun i => (K i)ˣ) (B := Fiber b)) := by
    intro x y h
    have hs := congrArg Prod.snd h
    exact Prod.ext (funext fun i => Subtype.ext (congrFun (congrArg Prod.fst h) i))
      hs
  rw [measure_sq]
  let f := fun q => ‖σ (full b (restriction K b.translate v) q)‖ ^ 2
  refine le_trans (b := ∑ q ∈ (univ : Finset (Index K b)).image keep, f q) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  rw [sum_image inj.injOn]
  simp only [read_coeff, f, le_refl]

end
end Inequality.Ramification.ColumnBounds
end
