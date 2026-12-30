import Challenge

open Determinant Inequality.Covolume
variable {V : Type} {prime : V → ℕ} {t m : ℕ} {b loss main δ : ℝ}
  {L : Valuations V prime} {G C : Form t}

-- Losing the denominator term or paying the index only once changes the judgment.
/--
error: Type mismatch
  Restored.height a
has type
  L.Height (fun x => gram G C) (↑m * b + 2 * δ + ↑t * (b + loss - main))
but is expected to have type
  L.Height (fun x => gram G C) (2 * δ + ↑t * (b + loss - main))
-/
#guard_msgs in
example (a : Local L G C m b loss main δ) :
    L.Height (fun _ => gram G C) (2 * δ + t * (b + loss - main)) :=
  Restored.height a

/--
error: Type mismatch
  Restored.height a
has type
  L.Height (fun x => gram G C) (↑m * b + 2 * δ + ↑t * (b + loss - main))
but is expected to have type
  L.Height (fun x => gram G C) (↑m * b + δ + ↑t * (b + loss - main))
-/
#guard_msgs in
example (a : Local L G C m b loss main δ) :
    L.Height (fun _ => gram G C) (m * b + δ + t * (b + loss - main)) :=
  Restored.height a
