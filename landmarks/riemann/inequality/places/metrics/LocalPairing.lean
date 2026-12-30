import WeylMetric

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset
open scoped Matrix ComplexOrder

variable {s t k : ℕ}

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev pairedPlace (v : Place) : Place := ⟨v.below, starRingAut.trans v.iso⟩

def embed (v : Place) : ℂ →+* ℂ_[v.below] :=
  (algebraMap (PadicAlgCl v.below) ℂ_[v.below]).comp v.iso.toRingHom

def ball (v : Place) : Subring ℂ_[v.below] :=
  (NormedField.valuation (K := ℂ_[v.below])).integer

theorem mem_ball (v : Place) (x : ℂ) : embed v x ∈ ball v ↔ value v x ≤ 1 := by
  change ‖(↑(v.iso x) : ℂ_[v.below])‖ ≤ 1 ↔ ‖v.iso x‖ ≤ 1
  rw [PadicComplex.norm_extends]

/-- The local coordinate map and its inverse come from inverse group
    elements. The conjugate coordinate map is adjoint to the inverse. -/
structure Gauge (r : Rows k) where
  act : ∀ v : Place, Matrix (Fin k) (Fin k) ℂ_[v.below]
  undo : ∀ v : Place, Matrix (Fin k) (Fin k) ℂ_[v.below]
  cancel : ∀ v, undo v * act v = 1
  adjoint : ∀ v, (act (pairedPlace v))ᵀ * r.gram ℂ_[v.below] = r.gram ℂ_[v.below] * undo v

namespace Gauge
variable {r : Rows k} (g : Gauge r)

def localValue (v : Place) (x : Vec k) : Fin k → ℂ_[v.below] :=
  g.act v *ᵥ (embed v ∘ x)

def integral (v : Place) (x : Vec k) : Prop := ∀ i, g.localValue v x i ∈ ball v

theorem transport (v : Place) (x y : Vec k) :
    embed v (Star.star x ⬝ᵥ r.gram ℂ *ᵥ y) =
      g.localValue (pairedPlace v) x ⬝ᵥ r.gram ℂ_[v.below] *ᵥ g.localValue v y := by
  have eq : embed v ∘ (r.gram ℂ *ᵥ y) = r.gram ℂ_[v.below] *ᵥ (embed v ∘ y) := by
    rw [← r.map_gram (embed v)]
    exact funext ((embed v).map_mulVec _ y)
  rw [RingHom.map_dotProduct, eq, localValue, localValue, ← vecMul_transpose (g.act (pairedPlace v)),
    ← dotProduct_mulVec, mulVec_mulVec, g.adjoint, ← mulVec_mulVec _ (r.gram _) _,
    mulVec_mulVec _ (g.undo v) _, g.cancel,
    one_mulVec]
  rfl

theorem bound (v : Place) {x y : Vec k}
    (hx : g.integral (pairedPlace v) x) (hy : g.integral v y) :
    value v (Star.star x ⬝ᵥ r.gram ℂ *ᵥ y) ≤ 1 := by
  rw [← mem_ball, g.transport]
  refine (ball v).sum_mem fun i _ => (ball v).mul_mem (hx i) ?_
  change ∑ j, r.gram ℂ_[v.below] i j * g.localValue v y j ∈ ball v
  apply (ball v).sum_mem
  intro j _
  refine (ball v).mul_mem ?_ (hy j)
  exact intCast_mem (ball v) ((r.coeffᵀ * r.coeff) i j)

end Gauge

end Inequality.Adic.Metrics
end
