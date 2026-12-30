import GluedRows

noncomputable section
namespace Inequality.Adic.Comparison
open Module Submodule
variable {t n : ℕ} {u : Lift t} {c : Coordinates n}

namespace Coordinates
def ordinary (c : Coordinates n) : Vec n →ₗ[ℂ] EuclideanSpace ℂ (Fin c.size) where
  toFun := c.arch 1
  map_add' := c.arch_add 1
  map_smul' := c.arch_smul 1

theorem definite (x : Vec n) (h : c.pair x x = 0) : x = 0 := by
  rw [pair, inner_self_eq_zero] at h
  exact c.arch_inj 1 (h.trans (c.arch_zero 1).symm)

theorem subtract (x y z : Vec n) : c.pair (x - y) z = c.pair x z - c.pair y z := by
  change inner ℂ (c.ordinary (x - y)) (c.ordinary z) = _
  rw [map_sub, inner_sub_left]
  rfl

/-- Rank-nullity turns orthogonality of range and kernel into a characterization
    of the kernel. This does not require a choice of eigenbasis. -/
theorem killed (H : End ℂ (Vec n))
    (normal : ∀ x y, H y = 0 → c.pair (H x) y = 0)
    (r : Vec n) (orth : ∀ w, c.pair (H w) r = 0) : H r = 0 := by
  have disjoint : LinearMap.range H ⊓ LinearMap.ker H = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact (Submodule.mem_bot _).mpr (definite _ (normal x (H x) hx))
  have full : LinearMap.range H ⊔ LinearMap.ker H = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have dim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range H) (LinearMap.ker H)
    rwa [disjoint, finrank_bot, add_zero, H.finrank_range_add_finrank_ker] at dim
  obtain ⟨_, ⟨w, rfl⟩, k, hk, rfl⟩ := Submodule.mem_sup.mp
    (show r ∈ LinearMap.range H ⊔ LinearMap.ker H by rw [full]; trivial)
  have h := orth w
  rw [pair, arch_add, inner_add_right, show inner ℂ _ _ = 0 from normal w k hk, add_zero] at h
  rw [definite (c := c) _ h, zero_add]
  exact hk

/-- Orthogonally project in the coordinate image. The projected vector is
    again represented by an ambient form even if the readout is rectangular. -/
theorem decompose (c : Coordinates n) (W : Submodule ℂ (Vec n)) (y : Vec n) :
    ∃ x ∈ W, ∀ z ∈ W, c.pair z (y - x) = 0 := by
  let U := W.map c.ordinary
  obtain ⟨x, hx, eq⟩ := (Submodule.mem_map.mp (U.starProjection_apply_mem (c.ordinary y)))
  refine ⟨x, hx, fun z hz => ?_⟩
  change inner ℂ (c.ordinary z) (c.ordinary (y - x)) = 0
  rw [map_sub, eq]
  exact (U.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal _)
    _ (Submodule.mem_map.mpr ⟨z, hz, rfl⟩)

end Coordinates

/-- Here a false lift is fixed by the projector, annihilated by the Hecke
    polynomial, and perpendicular to the true lift. Only the ordinary
    complex pairing is used in this hypothesis. -/
def IsFalseLift (u : Lift t) (c : Coordinates u.n) (e H : End ℂ (Vec u.n)) (r : Vec u.n) : Prop :=
  e r = r ∧ H r = 0 ∧ ∀ z, c.pair (u.lift z) r = 0

variable {chart : Coordinates u.n}

theorem split_of_tests (e H : End ℂ (Vec u.n))
    (idem : ∀ x, e (e x) = e x) (symm : ∀ x y, chart.pair (e x) y = chart.pair x (e y))
    (normal : ∀ x y, H y = 0 → chart.pair (H x) y = 0)
    (y : Vec u.n) (tested : ∀ r, IsFalseLift u chart e H r → chart.pair y r = 0) :
    ∃ z k w, e k = 0 ∧ y = (k + H w) + u.lift z := by
  let W := LinearMap.ker e ⊔ LinearMap.range H ⊔ LinearMap.range u.lift
  obtain ⟨x, hx, orth⟩ := chart.decompose W y
  let r := y - x
  have kernel : r - e r ∈ LinearMap.ker e := by rw [LinearMap.mem_ker, map_sub, idem, sub_self]
  have fixed : e r = r := by
    have h : chart.pair (r - e r) r = 0 :=
      orth _ (Submodule.mem_sup_left (Submodule.mem_sup_left kernel))
    have eq : chart.pair (e (r - e r)) r = 0 := by
      rw [LinearMap.mem_ker.mp kernel, Coordinates.pair, Coordinates.arch_zero, inner_zero_left]
    rw [symm] at eq
    have h0 : chart.pair (r - e r) (r - e r) = 0 := by
      change inner ℂ (chart.ordinary (r - e r)) (chart.ordinary (r - e r)) = 0
      conv_lhs => rhs; rw [map_sub]
      rw [inner_sub_right]
      exact sub_eq_zero.mpr (h.trans eq.symm)
    exact (sub_eq_zero.mp (Coordinates.definite _ h0)).symm
  have killed : H r = 0 := Coordinates.killed H normal r fun w =>
    orth (H w) (Submodule.mem_sup_left (Submodule.mem_sup_right (show H w ∈ LinearMap.range H from ⟨w, rfl⟩)))
  have falseLift : IsFalseLift u chart e H r :=
    ⟨fixed, killed, fun z => orth _ (Submodule.mem_sup_right (show u.lift z ∈ LinearMap.range u.lift from ⟨z, rfl⟩))⟩
  have eq : y = x := by
    apply sub_eq_zero.mp
    apply Coordinates.definite (c := chart)
    rw [Coordinates.subtract, tested r falseLift, orth x hx, sub_zero]
  obtain ⟨p, hp, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨k, hk, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hp
  exact ⟨z, k, w, hk, eq⟩

def Split.ofTests (e H : End ℂ (Vec u.n)) (idem : ∀ x, e (e x) = e x)
    (fixed : ∀ z, e (u.lift z) = u.lift z) (killed : ∀ z, H (u.lift z) = 0)
    (adjoint : ∀ σ x y, inner ℂ (chart.arch σ (e x)) (chart.arch σ y) =
        inner ℂ (chart.arch σ x) (chart.arch σ (e y)))
    (normal : ∀ σ x y, H y = 0 → inner ℂ (chart.arch σ (H x)) (chart.arch σ y) = 0)
    (tested : ∀ y ∈ u.good, ∀ r, IsFalseLift u chart e H r → chart.pair y r = 0)
    (test : ∀ x z, u.test x = 0 → chart.pair x (u.lift z) = 0) : Split u chart where
  e := e
  H := H
  fixed := fixed
  killed := killed
  adjoint := adjoint
  normal := normal
  split y hy := split_of_tests e H idem (adjoint 1) (normal 1) y (tested y hy)
  test := test

open Lean in
run_cmd do
  let axioms ← collectAxioms ``Split.ofTests
  unless axioms.all #[``propext, ``Quot.sound, ``Classical.choice].contains do
    throwError "Unexpected axioms in false lift characterization {axioms}"
  logInfo "Verified false lift criterion via rank-nullity and the coordinate projection"

end Inequality.Adic.Comparison
end
