namespace PowerChecks
open Lean Matrix Inequality.Ramification.Symmetric
open scoped Matrix

/-- At degree one the pure entries already recover the input matrix. -/
theorem faithful (k : ℕ) : Function.Injective (symPower k 1) := by
  intro g h eq
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have same := congrArg (fun x : unitaryGroup (Sym (Fin k) 1) ℂ =>
    x.val (label (constantWord 1 i)) (label (constantWord 1 j))) eq
  simpa only [pure_entry, pow_one] using same

theorem order {k : ℕ} (g h : unitaryGroup (Fin k) ℂ) (different : g * h ≠ h * g) :
    symPower k 1 (g * h) ≠ symPower k 1 h * symPower k 1 g := by
  rw [← map_mul]
  exact fun swap => different (faithful k swap)

/-- Left and right evaluation on Bool are separately associative for
ordinary and opposite composition. They need not commute. Even if the
two actions agree on each factor, they can disagree on the product. -/
theorem mixed_required :
    (∀ (a b : Bool → Bool) i, (a ∘ b) i = a (b i)) ∧
    (∀ (x y : Bool → Bool) i, y (x i) = (y ∘ x) i) ∧
    ¬ (∀ (i : Bool) (a b x y : Bool → Bool), a i = x i → b i = y i →
        (a ∘ b) i = (y ∘ x) i) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro law
  have bad := law false Bool.not (fun _ => false) Bool.not (fun _ => false) rfl rfl
  cases bad

-- Lean can place structure fields in auxiliary declarations. Follow
-- local dependencies, stopping at imported constants such as the law.
private partial def uses (env : Environment) (target : Name)
    (pending : List Name) (seen : NameSet := {}) : Bool :=
  match pending with
  | [] => false
  | name :: rest => Id.run do
    if name == target then return true
    if seen.contains name || (env.getModuleIdxFor? name).isSome then
      return uses env target rest seen
    let some info := env.find? name | return false
    let mut next := info.type.getUsedConstantsAsSet.toList ++ rest
    if let some proof := info.value? (allowOpaque := true) then
      next := proof.getUsedConstantsAsSet.toList ++ next
    return uses env target next (seen.insert name)

run_meta do
  for (caller, required) in [(``order, ``faithful), (``faithful, ``pure_entry),
      (``pure_entry, ``symPower), (``pure_entry, ``pure_column), (``symPower, ``compressed_mul),
      (``compressed_mul, ``Transported.intertwine), (``compressed_mul, ``invariant),
      (``compressed_mul, ``orthonormal), (``orthonormal, ``isometry), (``invariant, ``projects),
      (``invariant, ``orbit), (``invariant, ``repeated), (``repeated, ``productAction),
      (``productAction, ``tensor_mul)] do
    unless uses (← getEnv) required [caller] do throwError "{caller} bypassed {required}"
  for n in [``symPower, ``compressed_mul, ``pure_entry, ``mixed_size, ``order, ``mixed_required] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected axiom in {n}"
    IO.println s!"verified {n} with {axioms}"

end PowerChecks
