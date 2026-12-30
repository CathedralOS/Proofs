noncomputable section
namespace Inequality.Covolume
open Matrix New Real Finset

variable {s t : ℕ} {W : System s t} {unit : ℝ}

-- The same local rings, absolute values and integral vectors as for the
-- single-translate estimate. A twist is chosen for each embedding.
structure Twists (d : Divisibility.Data W unit) where
  above : ∀ p, Nat.Prime p → ∃ v, W.places.prime v = p
  stable : ∀ v (σ : ℂ ≃+* ℂ), ∃ w, W.places.prime w = W.places.prime v ∧
    ∀ x, (d.place v).value (σ x) = (d.place w).value x
  conjugate : W.places.Place → W.places.Place
  same : ∀ v, W.places.prime (conjugate v) = W.places.prime v
  star_value : ∀ v x, (d.place v).value (Star.star x) = (d.place (conjugate v)).value x
  form : W.places.Place → Matrix (Fin t) (Fin t) ℂ
  nonsingular : ∀ v, (form v).det ≠ 0
  left : W.places.Place → Set (Vec t)
  right : W.places.Place → Set (Vec t)
  liftLeft : ∀ v, (d.place (conjugate v)).integral ⊆ left v
  liftRight : ∀ v, (d.place v).integral ⊆ right v
  integral : ∀ v, ∀ x ∈ left v, ∀ y ∈ right v,
    Star.star x ⬝ᵥ form v *ᵥ y ∈ (d.place v).O
  γ : W.places.Place → ℂ
  nonzero : ∀ v, γ v ≠ 0
  auxiliary : Set (Vec t)
  span : Submodule.span ℂ auxiliary = ⊤
  scaled : ∀ v, ∀ z ∈ auxiliary, γ v • z ∈ left v ∩ right v

namespace Twists
variable {d : Divisibility.Data W unit} (a : Twists d)

def norms : Valuations W.places.Place W.places.prime where
  value v := (d.place v).value
  nonneg v := (d.place v).nonneg
  here v := (d.place v).here
  away v := (d.place v).away
  above := a.above
  stable := a.stable

def scale (v : W.places.Place) := Star.star (a.γ v) * a.γ v
def ratio (v : W.places.Place) := (metric W).det / (a.form v).det

variable {n m : ℕ} {y : Fin n → Vec t} {z : Fin m → Vec t}
def twisted (y : Fin n → Vec t) (z : Fin m → Vec t) (v : W.places.Place) :=
  (formGram (a.form v) (Sum.elim y z)).det

theorem at_prime (v : W.places.Place) (hz : ∀ i, z i ∈ a.auxiliary)
    {e : ℝ} (hr : (d.place v).Carries y e) (hl : (d.place (a.conjugate v)).Carries y e) :
    a.norms.value v (a.scale v ^ m * a.twisted y z v) ≤
      exp (2 * (e * log (W.places.prime v))) := by
  obtain ⟨A, hA, left⟩ := hl
  obtain ⟨B, hB, right⟩ := hr
  have h := integral_det (d.place v).O (a.form v) (Sum.elim y z)
    (extendRows A (a.γ v) m) (extendRows B (a.γ v) m) fun i j => a.integral v _
      (extended_mem A _ y z _ (fun k => a.liftLeft v (left k))
        (fun k => (a.scaled v _ (hz k)).1) i) _
      (extended_mem B _ y z _ (fun k => a.liftRight v (right k))
        (fun k => (a.scaled v _ (hz k)).2) j)
  have hval := (d.place v).integers ⟨_, h⟩
  let f := (d.place v).value
  let β := e * log (W.places.prime v)
  have he : exp (-β) = (W.places.prime v : ℝ) ^ (-e) := by
    have hp := W.places.isPrime v
    rw [rpow_def_of_pos (by exact_mod_cast hp.pos), mul_neg, mul_comm]
  conv_lhs at hA => rw [a.same]
  have key : ((d.place (a.conjugate v)).value A.det * f B.det) *
      f (a.scale v ^ m * a.twisted y z v) ≤ 1 := by
    change (d.place v).value (_ * _ * _) ≤ 1 at hval
    rw [extended_det, extended_det, star_mul, star_pow] at hval
    rw [← a.star_value]
    simp only [f, scale, twisted, mul_pow, map_mul]
    have coe (S : Subring ℂ) (x : S) : algebraMap S ℂ x = (x : ℂ) := rfl
    simpa only [coe, map_mul, mul_assoc, mul_left_comm, mul_comm] using hval
  change f _ ≤ exp (2 * β)
  have bound := (mul_le_mul_of_nonneg_right
    (mul_le_mul (he.trans_le hA) (he.trans_le hB) (exp_nonneg _) ((d.place _).nonneg _))
    ((d.place v).nonneg _)).trans key
  rw [two_mul, exp_add]
  rw [exp_neg, ← mul_inv, inv_mul_le_iff₀ (by positivity), mul_one] at bound
  exact bound

end Twists
end Inequality.Covolume
end
