import Realization
import ReceiveSelection

noncomputable section
namespace Inequality.Adic

variable {s t : ℕ} {W : System s t} {f : Family t} {unit b x loss : ℝ}

/-- Only two local lattices are used at v, potentially the same one.
    The single label of this auxiliary family names their intersection. -/
def Family.selected (f : Family t) (choose : Place → f.Twist) : Family t where
  Twist := Unit
  level _ := 1
  atTwist v _ := f.atTwist v (choose v) ∩ f.atTwist v (choose (conjugate v))

theorem Family.selected_iff (choose : Place → f.Twist) (v : Place) (y : Vec t) :
    y ∈ (f.selected choose).integral v ↔
      y ∈ f.atTwist v (choose v) ∧ y ∈ f.atTwist v (choose (conjugate v)) :=
  ⟨fun h => h () (Nat.coprime_one_right _), fun h _ _ => h⟩

theorem conjugate_twice (v : Place) : conjugate (conjugate v) = v := by
  cases v with
  | mk p e =>
    unfold conjugate along
    congr 1
    exact RingEquiv.ext fun x => congrArg e (star_star x)

/-- Select the same pairing as at the original place. The second test
    at the conjugate place is exactly the required left test. -/
def Pairing.selectedTwists (a : Pairing f)
    (d : Source W (f.selected a.choose) unit) : Covolume.Twists d.data where
  above := above
  stable := stable
  conjugate := conjugate
  same _ := rfl
  star_value := star_value
  form v := a.form (a.choose v)
  nonsingular v := a.nonsingular (a.choose v)
  left v := f.atTwist (conjugate v) (a.choose v)
  right v := f.atTwist v (a.choose v)
  liftLeft v y h :=
    Transported.opposite_test Place (Vec t) conjugate Eq
      (fun w x => x ∈ (f.selected a.choose).integral w)
      (fun w q x => x ∈ f.atTwist w (a.choose q))
      conjugate_twice (fun _ _ _ _ e hx => e ▸ hx)
      (fun w x hx => ((Family.selected_iff a.choose w x).mp hx).2) v y h
  liftRight v y h := ((Family.selected_iff a.choose v y).mp h).1
  integral v := a.integral v _ (a.allowed v)
  γ v := a.γ (a.choose v)
  nonzero v := a.nonzero (a.choose v)
  auxiliary := a.auxiliary
  span := a.span
  scaled v z hz := ⟨a.scaled (conjugate v) _ (a.allowed v) z hz, a.scaled v _ (a.allowed v) z hz⟩

def Estimates.selectedBounds (a : Estimates W f b x loss)
    (d : Source W (f.selected a.choose) unit) : Covolume.Bounds d.data b x loss where
  toTwists := a.toPairing.selectedTwists d
  positive := a.positive
  injective := a.injective
  fixed := a.fixed
  short := a.short
  denominator := a.denominator
  volume := a.volume

end Inequality.Adic
end
