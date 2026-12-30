import FromPoints

noncomputable section
namespace Inequality.Ramification.Residues
open New Module LinearMap

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
  (K : Fin D.f → Type) [∀ i, Field (K i)]

abbrev UnitsAt := (i : Fin D.f) → (K i)ˣ

/-- Scale at one place only. -/
def place (i : Fin D.f) : (K i)ˣ →* UnitsAt K where
  toFun x := Pi.mulSingle i x
  map_one' := by simp
  map_mul' x y := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.mulSingle_eq_of_ne h]

theorem place_injective (i : Fin D.f) : Function.Injective (place K i) := by
  intro x y h
  simpa [place] using congrFun h i

open scoped Classical
variable [∀ i, Fintype (K i)] (card : ∀ i, Nat.card (K i) = D.N)

include card in
theorem primitive (i : Fin D.f) : ∃ u : (K i)ˣ, orderOf u = D.N - 1 := by
  rw [← card i, ← Nat.card_units]
  exact IsCyclic.exists_ofOrder_eq_natCard

def unit (i : Fin D.f) := (primitive K card i).choose

theorem order (i : Fin D.f) : orderOf (unit K card i) = D.N - 1 :=
  (primitive K card i).choose_spec

def generators := List.ofFn fun i => place K i (unit K card i)

theorem count : (generators K card).length = D.f := List.length_ofFn

theorem orders : ∀ g ∈ generators K card, orderOf g = D.N - 1 := by
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact (orderOf_injective _ (place_injective K i) _).trans (order K card i)

def powersEquiv (i : Fin D.f) : Fin (D.N - 1) ≃ (K i)ˣ := by
  apply Equiv.ofBijective (fun j => unit K card i ^ j.val)
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    apply Fin.ext
    exact pow_injOn_Iio_orderOf
      (show x.val < orderOf (unit K card i) by rw [order]; exact x.isLt)
      (show y.val < orderOf (unit K card i) by rw [order]; exact y.isLt) h
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units, card]

variable {S : Type} [AddCommGroup S] [Module ℂ S]
  (ρ : Representation ℂ (UnitsAt K) S)

/-- The sum over *all* nonzero residues is the cycle sum for any
    chosen primitive element supported at that place. -/
theorem sum_eq (i : Fin D.f) :
    cycleSum (D.N - 1) (ρ (place K i (unit K card i))) =
      ∑ u : (K i)ˣ, ρ (place K i u) := by
  rw [cycleSum, ← Fin.sum_univ_eq_sum_range, ← (powersEquiv K card i).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_pow, ← map_pow]
  rfl

variable {s : ℕ} (cut : Vec s →ₗ[ℂ] S)

/-- The restriction can be specified without making any choices of generators. -/
def Equations : Prop :=
  ∀ v, v ∈ range cut ↔ ∀ i, (∑ u : (K i)ˣ, ρ (place K i u)) v = 0

include card in
theorem Equations.cycles (h : Equations K ρ cut) :
    ∀ v, v ∈ range cut ↔
      ∀ g ∈ generators K card, cycleSum (D.N - 1) (ρ g) v = 0 := by
  intro v
  rw [h v]
  constructor
  · intro zero g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    rw [sum_eq]
    exact zero i
  · intro zero i
    rw [← sum_eq K card ρ i]
    exact zero _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end Inequality.Ramification.Residues
end
