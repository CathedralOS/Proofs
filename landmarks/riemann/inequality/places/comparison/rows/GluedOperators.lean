import GluedGrowth

noncomputable section
namespace Inequality.Adic.Comparison
open New Real Module Finset Ratios
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
  {t : ℕ} {u : Lift t} {v : Place} {cost : ℝ}

/-- Produce either rank-one expansion from a tight frame before gluing.
    Take pull to be the adjoint scaled by the common stabilizer order,
    and the frame constant to be the square of the hook number. -/
theorem expansion_of_tight {ι : Type} [Fintype ι] {n : ℕ} (glue : Vec n →ₗ[ℂ] Vec u.n)
    (pull : Vec u.n →ₗ[ℂ] Vec n) (f : ι → Vec n) (weight : ℂ)
    (coeff : ι → Vec n → ℂ) (pair : Vec u.n → Vec u.n → ℂ)
    (tight : ∀ x, ∑ i, coeff i x • f i = weight • x)
    (adjoint : ∀ i y, coeff i (pull y) = pair (glue (f i)) y)
    (comparison : ∀ y, u.compare y = weight • glue (pull y)) (y : Vec u.n) :
    u.compare y = ∑ i, pair (glue (f i)) y • glue (f i) := by
  rw [comparison, ← map_smul, ← tight, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, adjoint]

/-- The integral readouts at v and its conjugate can differ. The local frame
    can also differ from the one used in the archimedean estimate. -/
structure LocalFrame (u : Lift t) (v : Place) where
  coords : Coordinates u.n
  dual : Vec u.n →ₗ[ℂ] Vec coords.size
  count : ℕ
  row : Fin count → Vec u.n
  inside : ∀ i, coords.integral v (row i)
  opposite : ∀ i j, value (conjugate v) (dual (row i) j) ≤ 1
  expansion : ∀ y, u.compare y =
    ∑ i, (∑ j, Star.star (dual (row i) j) * coords.read y j) • row i

theorem LocalFrame.keep (d : LocalFrame u v) (y : Vec u.n) (hy : d.coords.integral v y) :
    d.coords.integral v (u.compare y) := by
  intro k
  let read := (LinearMap.proj (R := ℂ) (φ := fun _ : Fin d.coords.size => ℂ) k).comp d.coords.read
  change read (u.compare y) ∈ integers v
  rw [d.expansion, map_sum]
  apply (integers v).sum_mem
  intro i _
  rw [map_smul, smul_eq_mul]
  refine (integers v).mul_mem ?_ (d.inside i k)
  exact (integers v).sum_mem (fun j _ => (integers v).mul_mem (d.opposite i j) (hy j))

structure Projection (u : Lift t) (v : Place) (cost : ℝ) extends LocalFrame u v where
  clear : End ℂ (Vec t)
  lower : exp (-(t * cost)) ≤ value v clear.det
  preserve : ∀ y ∈ u.good, coords.integral v y →
    coords.integral v (u.lift (clear (u.project y)))

def Projection.clearing (d : Projection u v cost) : u.Clearing v cost where
  coords := d.coords
  keep := d.toLocalFrame.keep
  clear := d.clear
  lower := d.lower
  preserve := d.preserve

variable {f : Family t} {a : Pairing f} {base : f.Twist} {det : f.Twist → ℂ} {direction : ℝ}

structure GluedOperators (D : @Data P fields) (a : Pairing f) (base : f.Twist)
    (det : f.Twist → ℂ) (direction : ℝ) where
  atTwist : f.Twist → Lift t
  gram : ∀ ξ, det ξ = (atTwist ξ).gram.det
  ρ : f.Twist → ℂ
  regular : ∀ ξ, ρ ξ ≠ 0
  faithful : Function.Injective (atTwist base).pairing
  paired : ∀ ξ z, (atTwist ξ).pairing z = ρ ξ • (atTwist base).pairing z
  frame : Frame (atTwist base) D
  β : ℕ → ℝ
  total : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∑ p ∈ S, β p ≤ allowance D
  projection : ∀ v, Projection (atTwist (a.choose v)) v (D.r * β (prime v))
  exchanges : Hecke.Exchanges D a ρ direction

def GluedOperators.operators (d : GluedOperators D a base det direction) (hl : 45 ≤ D.logB) :
    Hecke.Operators D a base det direction where
  atTwist := d.atTwist
  gram := d.gram
  ρ := d.ρ
  regular := d.regular
  faithful := d.faithful
  paired := d.paired
  energy := d.frame.energy hl
  β := d.β
  total := d.total
  clearing v := (d.projection v).clearing
  exchanges := d.exchanges

/-- Even in dimension one, bounding one frame term cannot bound their sum
    without accounting for multiplicity. Two copies of the unit vector suffice. -/
theorem repeated_row :
    (∀ i : Fin 2, ‖(fun _ : Fin 2 => (1 : ℂ)) i‖ ^ 2 ≤ (1 : ℝ)) ∧
    ¬ ‖∑ _ : Fin 2, inner ℂ (1 : ℂ) 1 • (1 : ℂ)‖ ≤ (1 : ℝ) := by
  simp [nsmul_eq_mul]

open Lean in
run_cmd do
  let env ← getEnv
  let mut pending := #[``GluedOperators.operators]
  let mut used : NameSet := {}
  while let some n := pending.back? do
    pending := pending.pop
    if used.contains n then continue
    used := used.insert n
    if let some i := env.getModuleIdxFor? n then
      unless #[`GluedRows, `GluedGrowth, `ReceiveOrthogonal].contains env.header.moduleNames[i.toNat]! do continue
    let some body := (← getConstInfo n).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for n in #[``Transported.orthogonal_sum, ``Split.perpendicular, ``Split.contract,
      ``Coordinates.transport, ``Frame.short, ``Frame.cost, ``Frame.small, ``LocalFrame.keep] do
    unless used.contains n do throwError "Missing dependency {n}"
  unless (← collectAxioms ``Transported.orthogonal_sum).isEmpty do throwError "Unexpected Omega axiom"
  for n in #[``GluedOperators.operators, ``Frame.det, ``expansion_of_tight, ``repeated_row] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Quot.sound, ``Classical.choice].contains do
      throwError "Unexpected axioms for {n} in {axioms}"
  logInfo "Verified comparison map contraction, growth and local integrality via saved orthogonality"

end Inequality.Adic.Comparison
end
