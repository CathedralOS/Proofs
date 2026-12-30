import ReceiveUnique
import FromResidues
import Mathlib.GroupTheory.DoubleCoset

noncomputable section
namespace Inequality.Ramification
open Module

/-- The level for forms is contained in a second level at which
    rational stabilizers already vanish. -/
structure Levels (H : Type) [Group H] where
  rational : Subgroup H
  level : Subgroup H
  chosen : Subgroup H
  small : level ≤ chosen
  free : ∀ x g : H, g ∈ rational → x⁻¹ * g * x ∈ chosen → g = 1

namespace Levels
variable {H : Type} [Group H] (L : Levels H)

abbrev Points := DoubleCoset.Quotient (L.rational : Set H) L.level
abbrev point (g : H) : L.Points := DoubleCoset.mk L.rational L.level g

@[simp] theorem point_out (c : L.Points) : L.point c.out = c :=
  DoubleCoset.out_eq' _

theorem unique (x : H) (a b : L.rational) {s t : H}
    (hs : s ∈ L.chosen) (ht : t ∈ L.chosen)
    (h : a.val * x * s = b.val * x * t) : a = b := by
  apply Subtype.ext
  apply Transported.unique_left H Eq (· * ·) (·⁻¹) 1 (· ∈ L.rational) (· ∈ L.chosen)
    (fun _ _ _ => Eq.trans) mul_assoc
    (fun _ _ _ h => by rw [← h, mul_inv_cancel_right])
    (fun _ _ _ h => by rw [h, inv_mul_cancel_left])
    (fun _ _ h => (inv_mul_eq_one.mp h).symm)
    (fun _ _ ha hb => L.rational.mul_mem (L.rational.inv_mem hb) ha)
    (fun _ _ hs ht => L.chosen.mul_mem ht (L.chosen.inv_mem hs))
    x _ a b s t a.property b.property hs ht h
  intro g hg k hk move
  apply L.free x g hg
  rw [mul_assoc, move, inv_mul_cancel_left]
  exact hk

theorem decompose (g : H) :
    ∃ a : L.rational, ∃ k : L.level, g = a.val * (L.point g).out * k.val := by
  obtain ⟨a, ha, k, hk, eq⟩ := DoubleCoset.eq.mp (L.point_out (L.point g))
  exact ⟨⟨a, ha⟩, ⟨k, hk⟩, eq⟩

def multiplier (g : H) : L.rational := (L.decompose g).choose

theorem factor (g : H) :
    ∃ k : L.level, g = (L.multiplier g).val * (L.point g).out * k.val :=
  (L.decompose g).choose_spec

theorem multiplier_of (g : H) (c : L.Points) (a : L.rational) (k : L.level)
    (eq : g = a.val * c.out * k.val) : L.multiplier g = a := by
  have hc : L.point g = c := by
    rw [eq, point, DoubleCoset.mk_mul_mem, DoubleCoset.mk_mem_mul, DoubleCoset.out_eq']
  obtain ⟨t, ht⟩ := L.factor g
  rw [hc] at ht
  exact L.unique c.out _ _ (L.small t.property) (L.small k.property) (ht.symm.trans eq)

@[simp] theorem multiplier_out (c : L.Points) : L.multiplier c.out = 1 :=
  L.multiplier_of _ c 1 1 (by simp)

theorem multiplier_move (a : L.rational) (g : H) (k : L.level) :
    L.multiplier (a.val * g * k.val) = a * L.multiplier g := by
  obtain ⟨t, ht⟩ := L.factor g
  apply L.multiplier_of _ (L.point g) _ (t * k)
  calc
    _ = a.val * ((L.multiplier g).val * (L.point g).out * t.val) * k.val :=
      congrArg (fun x => a.val * x * k.val) ht
    _ = _ := by simp [mul_assoc]

end Levels
end Inequality.Ramification
end
