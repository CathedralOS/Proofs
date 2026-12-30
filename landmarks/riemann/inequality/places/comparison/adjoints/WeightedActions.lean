import GeneratedAdjoints

noncomputable section
namespace Inequality.Adic.Comparison
open Module
variable {n t : ℕ} {c : Coordinates n} {u : Lift t}

/-- A permutation of readout coordinates with finite-order multipliers.
    The inverse is required only on the ambient space of forms. -/
structure Action (c : Coordinates n) (A : End ℂ (Vec n)) where
  inverse : End ℂ (Vec n)
  restore : ∀ y, A (inverse y) = y
  perm : Equiv.Perm (Fin c.size)
  factor : Fin c.size → ℂ
  finite : ∀ i, ∃ k : ℕ, k ≠ 0 ∧ factor i ^ k = 1
  read : ∀ x i, c.read (A x) i = factor i * c.read x (perm i)

variable {A H : End ℂ (Vec n)} (a : Action c A) (σ : ℂ ≃+* ℂ)
include a

theorem Action.preserve (x y : Vec n) :
    inner ℂ (c.arch σ (A x)) (c.arch σ (A y)) =
      inner ℂ (c.arch σ x) (c.arch σ y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ← Equiv.sum_comp a.perm
    (fun i => inner ℂ (c.arch σ x i) (c.arch σ y i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨k, hk, eq⟩ := a.finite i
  have unit : ‖σ (a.factor i)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hk).mp
    rw [← norm_pow, ← map_pow, eq, map_one, norm_one, one_pow]
  have cancel : σ (a.factor i) * Star.star (σ (a.factor i)) = 1 := by
    exact (Complex.mul_conj' _).trans (by simp [unit])
  change σ (c.read (A y) i) * Star.star (σ (c.read (A x) i)) =
    σ (c.read y (a.perm i)) * Star.star (σ (c.read x (a.perm i)))
  rw [a.read, a.read, map_mul, map_mul, star_mul]
  linear_combination (σ (c.read y (a.perm i)) * Star.star (σ (c.read x (a.perm i)))) * cancel

theorem Action.dual (comm : Commute H a.inverse) : HasDual c σ H A := by
  refine ⟨a.inverse, comm, fun x y => ?_⟩
  simpa only [a.restore] using a.preserve σ x (a.inverse y)

omit a

/-- Test adjointness only on algebra generators. -/
structure Generated (c : Coordinates n) (H : End ℂ (Vec n)) where
  generators : Set (End ℂ (Vec n))
  contains : H ∈ Algebra.adjoin ℂ generators
  basic : ∀ σ, ∀ A ∈ generators, HasDual c σ H A

theorem Generated.dual (h : Generated c H) : HasDual c σ H H :=
  HasDual.generated (h.basic σ) h.contains

def Generated.ofActions (G : Set (End ℂ (Vec n))) (contains : H ∈ Algebra.adjoin ℂ G)
    (actions : ∀ A ∈ G, Action c A)
    (central : ∀ A, ∀ ha : A ∈ G, Commute H (actions A ha).inverse) : Generated c H where
  generators := G
  contains := contains
  basic σ A ha := (actions A ha).dual σ (central A ha)

variable {chart : Coordinates u.n}

def Split.ofGenerators (e H : End ℂ (Vec u.n))
    (projector : Generated chart e) (hecke : Generated chart H) (idem : ∀ x, e (e x) = e x)
    (fixed : ∀ z, e (u.lift z) = u.lift z) (killed : ∀ z, H (u.lift z) = 0)
    (tested : ∀ y ∈ u.good, ∀ r, IsFalseLift u chart e H r → chart.pair y r = 0)
    (test : ∀ x z, u.test x = 0 → chart.pair x (u.lift z) = 0) : Split u chart :=
  Split.ofTests e H idem fixed killed (fun σ => (projector.dual σ).projector idem)
    (fun σ => (hecke.dual σ).perpendicular) tested test

end Inequality.Adic.Comparison
end
