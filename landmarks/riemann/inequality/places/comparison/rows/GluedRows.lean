import ComparisonMaps
import ReceiveOrthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/- The ambient class norm is multiplied by the common stabilizer order.
   Thus each coefficient occurs order / stabilizer times in the readout.
   See New/OneLift/LiftVolumeHeight.lean:390–440 and TestedForms.lean:591–618. -/
noncomputable section
namespace Inequality.Adic.Comparison
open Module Real
variable {n t : ℕ}

namespace Coordinates
variable (c : Coordinates n) (σ : ℂ ≃+* ℂ)

def arch (x : Vec n) : EuclideanSpace ℂ (Fin c.size) :=
  WithLp.toLp 2 (σ ∘ c.read x)

theorem arch_add (x y : Vec n) : c.arch σ (x + y) = c.arch σ x + c.arch σ y := by
  ext i
  simp [arch]

theorem arch_smul (a : ℂ) (x : Vec n) : c.arch σ (a • x) = σ a • c.arch σ x := by
  ext i
  simp [arch]

theorem arch_zero : c.arch σ 0 = 0 := by
  ext i
  simp [arch]

theorem arch_inj : Function.Injective (c.arch σ) := by
  intro x y eq
  exact c.separate (funext fun i => σ.injective (congrArg (fun z => z i) eq))

def pair (x y : Vec n) := inner ℂ (c.arch 1 x) (c.arch 1 y)

def opposite (σ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut

/-- An arbitrary complex automorphism need not commute with conjugation. -/
theorem transport (x y : Vec n) :
    σ (c.pair x y) = inner ℂ (c.arch (opposite σ) x) (c.arch σ y) := by
  rw [pair, PiLp.inner_apply, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change σ (c.read y i * Star.star (c.read x i)) =
    σ (c.read y i) * Star.star (Star.star (σ (Star.star (c.read x i))))
  rw [map_mul, star_star]

end Coordinates

/-- A splitting projector and the Hecke polynomial isolate the lift.
    Orthogonality for the admissible part is needed only at the ordinary
    complex embedding, not separately at each conjugate. -/
structure Split (u : Lift t) (c : Coordinates u.n) where
  e : End ℂ (Vec u.n)
  H : End ℂ (Vec u.n)
  fixed : ∀ z, e (u.lift z) = u.lift z
  killed : ∀ z, H (u.lift z) = 0
  adjoint : ∀ σ x y, inner ℂ (c.arch σ (e x)) (c.arch σ y) =
    inner ℂ (c.arch σ x) (c.arch σ (e y))
  normal : ∀ σ x y, H y = 0 → inner ℂ (c.arch σ (H x)) (c.arch σ y) = 0
  split : ∀ y ∈ u.good, ∃ z k w, e k = 0 ∧ y = (k + H w) + u.lift z
  test : ∀ x z, u.test x = 0 → c.pair x (u.lift z) = 0

namespace Split
variable {u : Lift t} {c : Coordinates u.n} (S : Split u c)

theorem perpendicular (σ : ℂ ≃+* ℂ) (k w : Vec u.n) (hk : S.e k = 0) (z : Vec t) :
    inner ℂ (c.arch σ (k + S.H w)) (c.arch σ (u.lift z)) = 0 := by
  refine Transported.orthogonal_sum _ (· + ·) S.e S.H 0 Eq
    (fun x y => inner ℂ (c.arch σ x) (c.arch σ y) = 0) ?_ ?_ ?_ ?_
    (S.normal σ) k w _ hk (S.fixed z) (S.killed z)
  · intro x y z hx hy
    rw [Coordinates.arch_add, inner_add_left, hx, hy, add_zero]
  · intro x y h
    exact (S.adjoint σ x y).symm.trans h
  · intro x y z eq h
    exact eq ▸ h
  · intro x y h
    rw [h, Coordinates.arch_zero, inner_zero_left]

include S

theorem contract (σ : ℂ ≃+* ℂ) (y : Vec u.n) (hy : y ∈ u.good) :
    ‖c.arch σ (u.lift (u.project y))‖ ^ 2 ≤ ‖c.arch σ y‖ ^ 2 := by
  obtain ⟨z, k, w, hk, eq⟩ := S.split y hy
  have orth := S.test (y - u.lift (u.project y)) (z - u.project y)
    (by rw [map_sub, u.projected, sub_self])
  have diff : y - u.lift (u.project y) = k + S.H w + u.lift (z - u.project y) := by
    rw [map_sub, ← add_sub_assoc, ← eq]
  rw [Coordinates.pair, diff, Coordinates.arch_add, inner_add_left,
    S.perpendicular 1 k w hk, zero_add, inner_self_eq_zero] at orth
  have same : z = u.project y := sub_eq_zero.mp
    (u.injective (by rw [map_zero]; exact c.arch_inj 1 (orth.trans (c.arch_zero 1).symm)))
  rw [← same]
  conv_rhs => rw [eq, Coordinates.arch_add, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (S.perpendicular σ k w hk z)]
  rw [sq]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

end Split
end Inequality.Adic.Comparison
end
