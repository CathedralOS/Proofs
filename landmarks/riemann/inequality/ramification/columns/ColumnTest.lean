import ChartVectors
import SumBound
import Projection

noncomputable section
namespace Inequality.Ramification.ColumnBounds
open Module Finset
open scoped Classical
open New Residues
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S] (a : Scalars (UnitsAt K) X S)
open Contrast Real
variable {t : ℕ} (W : System (Rank K a) t)

/-- Enough integrality to cover Gaussian combinations. The target
    set need not itself be an additive subgroup. -/
structure Integral where
  group : AddSubgroup (Vec (Rank K a))
  included : ∀ v ∈ group, v ∈ W.integral
  real : ∀ p, basis K a p ∈ group
  imag : ∀ p, Complex.I • basis K a p ∈ group

theorem Integral.inside (h : Integral K a W) (v : Vec (Rank K a))
    (member : restriction K a.translate v ∈ lattice a) : v ∈ W.integral := by
  apply h.included
  rw [← (basis K a).sum_repr v]
  apply h.group.sum_mem
  intro p _
  obtain ⟨m, n, eq⟩ := member (keep p)
  rw [read_coeff, eq, add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  exact h.group.add_mem (h.group.zsmul_mem (h.real p) m) (h.group.zsmul_mem (h.imag p) n)

variable {f : Adic.Family t} {e r x : ℝ}

def Test (d : Adic.Source W f e) (r x : ℝ) : Prop :=
  ∀ g σ p, Fintype.card (Index K a) * W.size (d.raw g (basis K a p)) σ ≤
    exp (x ^ 99 + (W.main - r + 2 * d.rates.totalGain + e))

/-- The incoming coordinates need only be tested on the signed basis.
    Charge the dimension in the column bound before extending by linearity. -/
def estimates (d : Adic.Source W f e)
    (v : Short.Source W.integral (restriction K a.translate) (Measurements a) e)
    (same : v.measure = measure a) (checks : Test K a W d r x) :
    Short.Estimates d v r x where
  Index := W.G
  value y σ g := W.size (d.raw g y) σ / exp (x ^ 99)
  chain y σ h g := by
    rw [same] at h
    have low := (coeff_bound K a y σ).trans h
    apply (div_le_iff₀ (exp_pos _)).mpr
    refine (expansion W (basis K a) (d.raw g) y σ (checks g σ)).trans ?_
    refine (mul_le_mul_of_nonneg_right low (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← exp_add]
    ring_nf
  project y σ g value h := by
    rw [exp_add, mul_comm]
    exact (div_le_iff₀ (exp_pos _)).mp (h g)

end Inequality.Ramification.ColumnBounds
end
