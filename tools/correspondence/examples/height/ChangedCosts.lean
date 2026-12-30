import Challenge

open Determinant Inequality.Covolume
variable {V : Type} {prime : V → ℕ} {t m : ℕ} {b loss main δ : ℝ}
  {L : Valuations V prime} {G C : Form t}

-- Losing the denominator term or paying the index only once changes the judgment.
example (a : Local L G C m b loss main δ) :
    L.Height (fun _ => gram G C) (2 * δ + t * (b + loss - main)) :=
  Restored.height a

example (a : Local L G C m b loss main δ) :
    L.Height (fun _ => gram G C) (m * b + δ + t * (b + loss - main)) :=
  Restored.height a
