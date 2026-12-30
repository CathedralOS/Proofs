import SymmetricPower

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {k : ℕ} (a : ℕ)

def constantWord (i : Fin k) : Word k a := fun _ => i

theorem pure_fiber (i : Fin k) (x : Word k a) :
    label x = label (constantWord a i) ↔ x = constantWord a i := by
  refine ⟨fun h => ?_, congrArg _⟩
  obtain ⟨_, rfl⟩ := orbit h.symm
  rfl

theorem pure_column (i : Fin k) (x : Word k a) :
    inclusion k a x (label (constantWord a i)) = if x = constantWord a i then 1 else 0 := by
  have single : (Finset.univ.filter fun z => label z = label (constantWord a i)) =
      {constantWord a i} := by ext z; simp [pure_fiber]
  have unit : scale label (label (constantWord a i)) = 1 := by simp [scale, single]
  simp only [inclusion, columns, Matrix.of_apply, unit, inv_one, pure_fiber]

theorem pure_entry (g : unitaryGroup (Fin k) ℂ) (i j : Fin k) :
    (symPower k a g).val (label (constantWord a i)) (label (constantWord a j)) =
      (g.val i j) ^ a := by
  change compressed a g _ _ = _
  simp only [compressed, Matrix.mul_apply, Matrix.conjTranspose_apply, pure_column,
    apply_ite star, star_zero, star_one, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (∏ _ : Fin a, g.val i j) = _
  simp

/-- Omitting the normalization at the mixed binary monomial changes
    its squared norm from one to two. -/
theorem mixed_size :
    (Finset.univ.filter fun x : Word 2 2 => label x = label id).card = 2 := by
  have pair : (Finset.univ.filter fun x : Word 2 2 => label x = label id) =
      {id, (Equiv.swap (0 : Fin 2) 1 : Word 2 2)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨e, rfl⟩ := orbit h.symm
      have cases : e = Equiv.refl _ ∨ e = Equiv.swap 0 1 := by
        have all : ∀ f : Equiv.Perm (Fin 2), f = Equiv.refl _ ∨ f = Equiv.swap 0 1 := by decide
        exact all e
      rcases cases with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · rfl
      · exact label_perm id (Equiv.swap 0 1)
  rw [pair, Finset.card_pair]
  intro h
  have bad := congrFun h 0
  simp at bad

end Inequality.Ramification.Symmetric
end
