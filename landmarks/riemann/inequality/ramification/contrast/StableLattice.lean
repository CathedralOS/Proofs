import FullCoordinates
import ClassNorm

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical
variable {G X : Type} [CommGroup G] [MulAction G X]
    {S : Type} [AddCommGroup S] [Module ℂ S] (a : Scalars G X S)
variable [Fintype G] [Fintype X] [FiniteDimensional ℂ S]

/-- Gaussian integer coordinates in the translated evaluation basis. -/
def lattice : AddSubgroup S where
  carrier := {v | ∀ p, ∃ m n : ℤ, full a v p = (m : ℂ) + n * Complex.I}
  zero_mem' := fun p => ⟨0, 0, by simp⟩
  add_mem' := by
    intro x y hx hy p
    obtain ⟨m, n, e⟩ := hx p
    obtain ⟨r, s, f⟩ := hy p
    exact ⟨m + r, n + s, by simp [e, f, add_mul]; ring⟩
  neg_mem' := by
    intro x hx p
    obtain ⟨m, n, e⟩ := hx p
    exact ⟨-m, -n, by simp [e]; ring⟩

abbrev Measurements := EuclideanSpace ℂ (G × Fiber a)

def measure (σ : ℂ ≃+* ℂ) : S →+ Measurements a where
  toFun v := WithLp.toLp 2 (fun p => σ (full a v p))
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem measure_sq (σ : ℂ ≃+* ℂ) (v : S) :
    ‖measure a σ v‖ ^ 2 = ∑ p, ‖σ (full a v p)‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

theorem translate_lattice (u : G) {v : S} (hv : v ∈ lattice a) :
    a.translate u v ∈ lattice a := by
  rintro ⟨g, b⟩
  rw [shift]
  exact hv (g * u, b)

theorem translate_size (σ : ℂ ≃+* ℂ) (u : G) (v : S) :
    ‖measure a σ (a.translate u v)‖ = ‖measure a σ v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [measure_sq, measure_sq]
  apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.mulRight u) (Equiv.refl _))
  rintro ⟨g, b⟩
  rw [shift]
  rfl

theorem stable (us : List G) :
    Short.Stable (lattice a) (measure a) (us.map a.translate) := by
  constructor
  · intro t h v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
    exact translate_lattice a u hv
  · intro t h σ v
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
    exact translate_size a σ u v

end Inequality.Ramification.Contrast
end
