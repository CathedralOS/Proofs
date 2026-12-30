import Models

noncomputable section
namespace Inequality.Adic
open Real
open scoped ComplexOrder

variable {s t : ℕ} {W : System s t} {f : Family t} {unit b x loss : ℝ}

-- The two height estimates are now about specified p-adic norms. The
-- volume uses the original lift and metric, which do not depend on places.
structure Estimates (W : System s t) (f : Family t) (b x loss : ℝ) extends Pairing f where
  positive : W.matrix.PosDef
  injective : Function.Injective W.lift
  fixed : ∀ (σ : ℂ ≃+* ℂ) i j, σ (W.matrix i j) = W.matrix i j
  short : ∀ v ∈ auxiliary, ∀ σ, W.size v σ ≤ exp (2 * x ^ 2 * b ^ 2)
  denominator : valuations.Height (fun v => (Star.star (γ (choose v)) * γ (choose v))⁻¹) b
  volume : valuations.Height (fun v => (Covolume.metric W).det / (form (choose v)).det)
    (t * (b + loss - W.main))

def Estimates.bounds (a : Estimates W f b x loss) (d : Source W f unit) :
    Covolume.Bounds d.data b x loss where
  toTwists := a.twists d
  positive := a.positive
  injective := a.injective
  fixed := a.fixed
  short := a.short
  denominator := a.denominator
  volume := a.volume

inductive Inputs (W : System s t) (f : Family t) (b x r loss unit : ℝ) : Prop where
  | intro [Group (f.system W).G] [Fintype (f.system W).G] {S T I : Type} [Fintype I] [Nonempty I]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (data : Isometry.Data (f.system W) b S T I)
      (short : Submodule.span ℂ (W.short r loss) = ⊤)
      (source : Source W f unit)
      (estimates : Estimates W f b x loss)

theorem Inputs.covolume {r : ℝ} (inputs : Inputs W f b x r loss unit) :
    Covolume.Inputs (f.system W) b x r loss unit := by
  cases inputs with
  | intro data short source estimates =>
    exact .intro data short source.data (estimates.bounds source)

end Inequality.Adic
end
