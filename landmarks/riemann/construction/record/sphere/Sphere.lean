import New.Reduction.Data.Existence
import Receive

open Lean

run_meta do
  let names := [(4, `Transported.sphere_contacts), (5, `Transported.strict_sphere)]
  liftM <| Receive.declareModule names (include_str "sphere.json")
  for (_, name) in names do
    unless (← collectAxioms name).isEmpty do throwError "unexpected axiom in {name}"

namespace New
open Finset

variable {ι : Type*} [Fintype ι]

private def embed (x : ι → ℕ) (i : ι) : ℤ := x i

private theorem radius {x y : ι → ℕ} (h : ∑ i, x i ^ 2 = ∑ i, y i ^ 2) :
    embed x ⬝ᵥ embed x = embed y ⬝ᵥ embed y := by
  simpa only [dotProduct, embed, sq, Nat.cast_sum, Nat.cast_mul] using
    congrArg (Nat.cast : ℕ → ℤ) h

private def defect (x y : ι → ℤ) := y ⬝ᵥ (y - x)

/-- On a sphere, twice the projection defect is the squared distance. -/
private theorem polarize {x y : ι → ℤ} (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    defect x y + defect x y = (y - x) ⬝ᵥ (y - x) := by
  rw [defect, sub_dotProduct, dotProduct_sub, dotProduct_sub, h,
    dotProduct_comm x y, ← neg_sub (y ⬝ᵥ y), sub_neg_eq_add]

/-- Project the given linear relation onto y. No radius assumption is needed. -/
private theorem project {a b : ℤ} {x y z : ι → ℤ}
    (h : ∀ i, (a + b) * y i = a * x i + b * z i) :
    a * defect x y + b * defect z y = 0 := by
  have e : (a + b) • y = a • x + b • z := funext h
  rw [defect, defect, ← smul_eq_mul, ← smul_eq_mul b,
    ← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add, smul_sub, smul_sub,
    sub_add_sub_comm, ← add_smul, e, sub_self, dotProduct_zero]

omit [Fintype ι] in
private theorem recover {x y : ι → ℕ} (h : embed x = embed y) : x = y :=
  funext fun i => Int.ofNat_injective (congrFun h i)

theorem sphereOmega {ι : Type*} [Fintype ι] {α α' : ℕ} {u v w : ι → ℕ}
    (hα : 0 < α) (hα' : 0 < α') (h_coord : ∀ l : ι, ((α : ℤ) + α') * v l = α * u l + α' * w l)
    (huv_sq : ∑ l : ι, u l ^ 2 = ∑ l : ι, v l ^ 2)
    (hvw_sq : ∑ l : ι, v l ^ 2 = ∑ l : ι, w l ^ 2) : u = v ∧ v = w :=
  Transported.strict_sphere (ι → ℤ) ℤ 0 (· + ·) (· * ·) (· = ·) (· = ·) (0 < ·) (0 ≤ ·)
    (fun x => x ⬝ᵥ x) defect (fun x y => (y - x) ⬝ᵥ (y - x))
    (fun a b x y z => ∀ i, (a + b) * y i = a * x i + b * z i)
    (fun _ _ => polarize)
    (fun x y => Finset.sum_nonneg fun i _ => mul_self_nonneg ((y - x) i))
    (fun _ _ eq h => le_of_not_gt fun neg => (add_neg neg neg).not_ge (eq.symm ▸ h))
    (fun _ _ ha => mul_nonneg ha.le)
    (fun _ _ _ _ _ => project)
    (fun _ _ hr hs eq _ use => (add_eq_zero_iff_of_nonneg hr hs).mp eq |>.elim use)
    (fun _ _ ha => (mul_eq_zero_iff_left ha.ne').mp)
    (fun _ _ eq hz => eq.symm.trans (add_self_eq_zero.mpr hz))
    (fun _ _ h => (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h)).symm)
    (embed u) (embed v) (embed w) α α' (Nat.cast_pos.mpr hα) (Nat.cast_pos.mpr hα')
    h_coord (radius huv_sq) (radius hvw_sq.symm) (u = v ∧ v = w)
    (fun left right => ⟨recover left, (recover right).symm⟩)

end New
private def linked (src dst : Name) : CoreM Bool := do
  let some body := (← getConstInfo src).value? (allowOpaque := true)
    | throwError "no body for {src}"
  return body.getUsedConstantsAsSet.contains dst

run_meta do
  let old := ``New.eq_of_add_mul_eq_of_sum_sq_eq
  let new := ``New.sphereOmega
  let a ← getConstInfo old
  let b ← getConstInfo new
  unless a.levelParams.length == b.levelParams.length &&
      a.type == b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param) do
    throwError "changed sphere theorem"
  let usesSphere := fun name => linked name ``Transported.strict_sphere
  unless (← usesSphere new) && (← linked ``Transported.strict_sphere ``Transported.sphere_contacts) do
    throwError "missing saved sphere proof"
  if (← linked new old) || (← usesSphere old) then throwError "accepted the original proof"
  let axioms ← collectAxioms new
  unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
    throwError "unexpected sphere axioms {axioms}"
  IO.println s!"Verified {new}, axioms {axioms}."
