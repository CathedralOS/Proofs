import Charges

noncomputable section
namespace Inequality.Adic.Ratios
open Finset Real
open scoped ComplexOrder

variable {s t m width : ℕ} {W : System s t} {f : Family t} {a : Pairing f}
  {b x loss : ℝ}

-- The same twist selected at v is used for every lift and every ratio.
structure Lifts (W : System s t) (a : Pairing f) (m width : ℕ) (x loss : ℝ) where
  base : f.Twist
  det : ℕ → f.Twist → ℂ
  chain : Chain a (quotients m) width x
  factor : ∀ ξ, (Covolume.metric W).det / (a.form ξ).det =
    (chain.scalar ξ)⁻¹ ^ t * ∏ j ∈ Icc 1 m, det j base / det j ξ
  single : ∀ j ∈ Icc 1 m,
    valuations.Height (fun v => det j base / det j (a.choose v)) (t * ((loss - W.main) / m))

theorem Lifts.volume (l : Lifts W a m width x loss) (hm : (m : ℝ) ≠ 0) (hx : 0 ≤ x)
    (room : 2 * ((m : ℝ) * m * (width * x)) ≤ b) :
    valuations.Height (fun v => (Covolume.metric W).det / (a.form (a.choose v)).det)
      (t * (b / 4 + loss - W.main)) := by
  have h := valuations.multiply _ _ _ _
    (valuations.power (quotientCharge l.chain hx room) t) (product _ _ l.single)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  convert h using 1
  · funext v
    rw [l.factor, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
  · field_simp
    ring

structure Bounds (W : System s t) (f : Family t) (m width : ℕ) (b x loss : ℝ)
    extends Pairing f where
  positive : W.matrix.PosDef
  injective : Function.Injective W.lift
  fixed : ∀ (σ : ℂ ≃+* ℂ) i j, σ (W.matrix i j) = W.matrix i j
  short : ∀ v ∈ auxiliary, ∀ σ, W.size v σ ≤ exp (2 * x ^ 2 * b ^ 2)
  turn : Chain toPairing (turns m) width x
  factor : ∀ ξ, (‖γ ξ‖ : ℂ) = turn.scalar ξ
  lifts : Lifts W toPairing m width x loss

def Bounds.estimates (d : Bounds W f m width b x loss) (hm : (m : ℝ) ≠ 0) (hx : 0 ≤ x)
    (room : 2 * ((m : ℝ) * m * (width * x)) ≤ b) : Estimates W f b x loss where
  toPairing := d.toPairing
  positive := d.positive
  injective := d.injective
  fixed := d.fixed
  short := d.short
  denominator := turnCharge d.turn hx room d.factor
  volume := increase (d.lifts.volume hm hx room) (by
    have hb : 0 ≤ b := le_trans (by positivity) room
    gcongr
    linarith)

end Inequality.Adic.Ratios
end
