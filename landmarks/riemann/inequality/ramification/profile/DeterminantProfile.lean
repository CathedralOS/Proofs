import Degrees
import ReceiveBalanced

noncomputable section
namespace Inequality.Divisibility.Minors.Profile
open Matrix Adic Finset

variable {n : ℕ} {I : Type} {v : Adic.Place} {x : I → Vec n}
    {s : Fin n → Fin n ⊕ I} {cap : ℝ}

/-- Compare any two degrees symmetric about an attained degree.
    Their prices cancel exactly, including when several pivots tie. -/
theorem midpoint (picked : attained v x s) (left right : Fin n → Fin n ⊕ I)
    (balance : degree left + degree right = degree s + degree s) :
    magnitude v x left * magnitude v x right ≤ magnitude v x s * magnitude v x s := by
  obtain ⟨r, pos, pivot⟩ := picked
  have compare (t : Fin n → Fin n ⊕ I) :
      magnitude v x t * r ^ degree s ≤ magnitude v x s * r ^ degree t := by
    have h := pivot.maximum (fun a => by cases a <;> first | exact one_pos | exact pos) t
    rwa [cost, cost] at h
  exact Transported.balanced ℝ (· * ·) (· ≤ ·) (0 ≤ ·) (fun _ _ _ => le_trans)
    (fun a b c d => (mul_mul_mul_comm a b c d).le)
    (fun _ _ _ _ => mul_le_mul)
    _ _ _ (r ^ degree left) (r ^ degree right) (r ^ degree s)
    (fun _ _ h => le_of_mul_le_mul_right h (mul_pos (pow_pos pos _) (pow_pos pos _)))
    (fun _ _ h => mul_le_mul_of_nonneg_left h (mul_self_nonneg _))
    (compare left) (compare right)
    (mul_nonneg (nonneg v _) (pow_pos pos _).le)
    (mul_nonneg (nonneg v _) (pow_pos pos _).le)
    (by rw [← pow_add, ← pow_add, balance])

variable [Finite I]

/-- The kth selected determinant is maximal among all augmented
    determinants with k probe columns. Its magnitude is D(k).
    The same finite list tests every multiplier and every positive cap. -/
theorem profile (v : Adic.Place) (x : I → Vec n) :
    ∃ d ≤ n, ∃ D : Fin (d + 1) → ℝ, D 0 = 1 ∧
      (∀ k, 0 < D k ∧ IsGreatest
        (magnitude v x '' {s | degree s = k.val}) (D k)) ∧
      (∀ i j k : Fin (d + 1), i.val + j.val = k.val + k.val → D i * D j ≤ D k * D k) ∧
      ∀ z : integers v, ∀ r : ℝ, 0 < r →
        (Fits v z r x ↔ ∀ k, value v (z : ℂ) * D k ≤ r ^ k.val) := by
  obtain ⟨tail, size, chain, pay⟩ := budgets v x
  let path : List (Fin n → Fin n ⊕ I) := Sum.inl :: tail
  let pick (k : Fin (tail.length + 1)) := path.get k
  obtain ⟨r, pos, base⟩ := coordinate_top v x
  have optimal (k : Fin (tail.length + 1)) :
      degree (pick k) = k.val ∧ attained v x (pick k) := by
    obtain ⟨deg, ok⟩ := at_index _ tail chain ⟨r, pos, base r le_rfl⟩ k.val k.isLt
    exact ⟨deg.trans (by simp [degree, slots]), ok⟩
  refine ⟨tail.length, size, fun k => magnitude v x (pick k), ?_, ?_, ?_, ?_⟩
  · change value v (select (augment x) Sum.inl).det = 1
    rw [select_identity, det_one, map_one]
  · intro k
    obtain ⟨deg, ok⟩ := optimal k
    refine ⟨?_, ⟨pick k, deg, rfl⟩, ?_⟩
    · obtain ⟨_, _, p⟩ := ok
      exact p.positive
    rintro _ ⟨u, du, rfl⟩
    exact largest ok u (du.trans deg.symm)
  · intro i j k he
    apply midpoint (optimal k).2
    rwa [(optimal i).1, (optimal j).1, (optimal k).1]
  · intro z price hp
    rw [pay z price hp, List.forall_mem_iff_get]
    apply forall_congr'
    intro k
    change value v ((z : ℂ) * (select (augment x) (pick k)).det) ≤
      (∏ j, weight price (pick k j)) ↔ _
    rw [map_mul, cost, (optimal k).1]
    rfl

/-- Even one coordinate and its duplicate require different
    optimal choices on opposite sides of the breakpoint. -/
theorem no_constant_choice (v : Adic.Place) :
    let x : Unit → Vec 1 := fun _ _ => 1
    ¬∃ s, ∀ r : ℝ, 0 < r → Pivot v (augment x) (weight r) s := by
  intro x
  rintro ⟨s, h⟩
  have unit (t : Fin 1 → Fin 1 ⊕ Unit) : value v (select (augment x) t).det = 1 := by
    rw [det_fin_one]
    change value v (augment x (t 0) 0) = 1
    cases t 0 with
    | inl i =>
      have e : i = 0 := Subsingleton.elim _ _
      subst i
      change value v ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1
      simp
    | inr a => exact map_one _
  cases e : s 0 with
  | inl i =>
    have bad := (h (1/2) (by norm_num)).exchange 0 (.inr ())
    rw [replace, unit, unit, e] at bad
    norm_num [weight] at bad
  | inr a =>
    have bad := (h 2 (by norm_num)).exchange 0 (.inl 0)
    rw [replace, unit, unit, e] at bad
    norm_num [weight] at bad

open Lean in
run_cmd do
  for n in #[``profile, ``no_constant_choice] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms in {n}"
  for (src, dst) in [(``profile, ``midpoint), (``midpoint, ``Transported.balanced),
      (``profile, ``budgets), (``profile, ``largest), (``largest, ``Pivot.maximum),
      (``budgets, ``all_caps), (``all_caps, ``descend), (``descend, ``switch),
      (``switch, ``Settled.preserve), (``Settled.preserve, ``Transported.preserve_entry)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true) | throwError "No body for {src}"
    unless body.getUsedConstantsAsSet.contains dst do throwError "Missing edge from {src} to {dst}"

end Inequality.Divisibility.Minors.Profile
end
