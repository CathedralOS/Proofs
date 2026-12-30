import OrbitColumns
import WordOrbits
import ReceiveRestrict

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {k : ℕ} (a : ℕ)

def repeated : unitaryGroup (Fin k) ℂ →* unitaryGroup (Word k a) ℂ :=
  productAction (fun _ : Fin a => MonoidHom.id (unitaryGroup (Fin k) ℂ))

def inclusion (k a : ℕ) : Matrix (Word k a) (Sym (Fin k) a) ℂ := columns label

theorem orthonormal : (inclusion k a)ᴴ * inclusion k a = 1 := isometry _ onto

variable (g h : unitaryGroup (Fin k) ℂ)

def compressed : Matrix (Sym (Fin k) a) (Sym (Fin k) a) ℂ :=
  (inclusion k a)ᴴ * ((repeated a g).val * inclusion k a)

/-- Simultaneous permutation of the row and summation word preserves each term. -/
theorem invariant :
    (repeated a g).val * inclusion k a = inclusion k a * compressed a g := by
  symm
  apply projects label onto
  intro x y same s
  obtain ⟨e, rfl⟩ := orbit same
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin k)))
  intro z
  change (∏ i, g.val (x i) (z i)) * columns label z s =
    (∏ i, g.val (x (e i)) (z (e i))) * columns label (z ∘ e) s
  rw [Equiv.prod_comp e (fun i => g.val (x i) (z i))]
  simp only [columns, Matrix.of_apply, label_perm]

theorem compressed_mul : compressed a (g * h) = compressed a g * compressed a h := by
  have law := Transported.intertwine
    (Matrix (Word k a) (Word k a) ℂ) (Matrix (Sym (Fin k) a) (Sym (Fin k) a) ℂ)
    (Matrix (Word k a) (Sym (Fin k) a) ℂ) (· * ·) (· * ·) (· * ·) (· * ·) Eq
    (fun _ _ _ => Eq.trans) (fun b _ _ => congrArg (b * ·)) (fun b _ _ => congrArg (· * b))
    Matrix.mul_assoc (fun b l y => (Matrix.mul_assoc b l y).symm) Matrix.mul_assoc
    _ _ _ _ _ (invariant a g) (invariant a h)
  unfold compressed at *
  have mul : (repeated a g * repeated a h).val = (repeated a g).val * (repeated a h).val := rfl
  rw [map_mul, mul, law, ← Matrix.mul_assoc, orthonormal, Matrix.one_mul]

theorem compressed_one : compressed a (1 : unitaryGroup (Fin k) ℂ) = 1 := by
  have one : (1 : unitaryGroup (Word k a) ℂ).val = 1 := rfl
  rw [compressed, map_one, one, Matrix.one_mul, orthonormal]

theorem compressed_adjoint : (compressed a g)ᴴ = compressed a g⁻¹ := by
  rw [compressed, compressed, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, map_inv]
  rfl

def symPower (k a : ℕ) : unitaryGroup (Fin k) ℂ →* unitaryGroup (Sym (Fin k) a) ℂ where
  toFun g := ⟨compressed a g, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change (compressed a g)ᴴ * _ = _
    rw [compressed_adjoint, ← compressed_mul, inv_mul_cancel, compressed_one]⟩
  map_one' := Subtype.ext (compressed_one a)
  map_mul' x y := Subtype.ext (compressed_mul a x y)

end Inequality.Ramification.Symmetric
end
