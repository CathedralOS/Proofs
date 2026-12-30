import LatticeProbes

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Finset Adic

variable {n : ℕ} {I : Type} (v : Adic.Place)

/-- A probe lists its values on the lattice basis. The extra coordinate
    vectors force all entries of a clearing matrix to be integral. -/
def augment (x : I → Vec n) : Fin n ⊕ I → Vec n := Sum.elim (1 : Matrix (Fin n) (Fin n) ℂ) x

def select (x : I → Vec n) (s : Fin n → I) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => x (s j) i

theorem select_identity (x : I → Vec n) :
    select (augment x) Sum.inl = 1 := by
  ext i j
  change (1 : Matrix (Fin n) (Fin n) ℂ) j i = _
  simp [Matrix.one_apply, eq_comm]

theorem replace (x : I → Vec n) (s : Fin n → I) (j : Fin n) (a : I) :
    (select x s).updateCol j (x a) = select x (Function.update s j a) := by
  ext i k
  by_cases e : k = j
  · subst k
    simp [select]
  · simp [select, e]

def lift (A : Matrix (Fin n) (Fin n) (integers v)) : Matrix (Fin n) (Fin n) ℂ :=
  A.map (integers v).subtype

theorem lift_det (A : Matrix (Fin n) (Fin n) (integers v)) :
    (lift v A).det = (A.det : ℂ) := (RingHom.map_det (integers v).subtype A).symm

theorem coordinate (A : Matrix (Fin n) (Fin n) ℂ) (x : I → Vec n) (j i : Fin n) :
    (A *ᵥ augment x (.inl j)) i = A i j := by
  change (A *ᵥ (1 : Matrix (Fin n) (Fin n) ℂ) j) i = _
  simp [mulVec, dotProduct, Matrix.one_apply]

def Fits (z : integers v) (cap : ℝ) (x : I → Vec n) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) (integers v), A.det ∣ z ∧
    ∀ a i, value v ((lift v A *ᵥ x a) i) ≤ cap

def weight (cap : ℝ) : Fin n ⊕ I → ℝ := Sum.elim (fun _ => 1) (fun _ => cap)

def Bound (z : integers v) (cap : ℝ) (x : I → Vec n) : Prop :=
  ∀ s, value v ((z : ℂ) * (select (augment x) s).det) ≤ ∏ j, weight cap (s j)

end Inequality.Divisibility.Minors
end
