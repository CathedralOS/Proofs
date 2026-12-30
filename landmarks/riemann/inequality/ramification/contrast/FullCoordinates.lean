import Scalars

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical
open MulAction LinearMap

variable {G X : Type} [CommGroup G] [MulAction G X]
    {S : Type} [AddCommGroup S] [Module ℂ S] (a : Scalars G X S)

abbrev Orbits (G X : Type) [CommGroup G] [MulAction G X] := Quotient (orbitRel G X)
abbrev Fiber (a : Scalars G X S) := Orbits G X × Fin a.size

/-- One representative for each orbit of the entire residue group. -/
def visit (free : ∀ x : X, Function.Injective (fun g : G => g • x)) :
    G × Orbits G X ≃ X := by
  let f (p : G × Orbits G X) := p.1 • p.2.out
  have home (p) : Quotient.mk (orbitRel G X) (f p) = p.2 := by
    refine Eq.trans (Quotient.sound ?_) (Quotient.out_eq p.2)
    exact orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨p.1, rfl⟩)
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i, q⟩ ⟨j, t⟩ h
    have eq : q = t := (home (i, q)).symm.trans ((congrArg _ h).trans (home (j, t)))
    subst t
    exact Prod.ext (free q.out h) rfl
  · intro x
    let q := Quotient.mk (orbitRel G X) x
    have h : orbitRel G X x q.out := Quotient.exact (Quotient.out_eq q).symm
    obtain ⟨i, hi⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact ⟨(i, q), hi⟩

def read : S →ₗ[ℂ] (G × Fiber a → ℂ) where
  toFun v p := a.values (a.translate p.1 v) p.2.1.out p.2.2
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem detect : Function.Injective (read a) := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro v hv
  apply a.values.injective
  rw [map_zero]
  funext x
  obtain ⟨⟨u, q⟩, rfl⟩ := (visit a.free).surjective x
  exact a.reflect u v q.out (funext fun j => congrFun hv (u, q, j))

variable [Fintype G] [Fintype X] [FiniteDimensional ℂ S]

scoped instance orbitsFinite : Fintype (Orbits G X) := Fintype.ofFinite _

def full : S ≃ₗ[ℂ] (G × Fiber a → ℂ) := by
  refine LinearEquiv.ofBijective (read a) ⟨detect a, ?_⟩
  apply (injective_iff_surjective_of_finrank_eq_finrank ?_).mp (detect a)
  rw [a.values.finrank_eq]
  have count := Fintype.card_congr (visit a.free)
  rw [Fintype.card_prod] at count
  simp [Fiber, Vec, finrank_pi_fintype, ← count, mul_assoc]

theorem shift (u g : G) (v : S) (b : Fiber a) :
    full a (a.translate u v) (g, b) = full a v (g * u, b) := by
  change a.values (a.translate g (a.translate u v)) _ _ = a.values (a.translate (g * u) v) _ _
  rw [map_mul]
  rfl

end Inequality.Ramification.Contrast
end
