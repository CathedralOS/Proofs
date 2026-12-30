import Init.Data.Nat.Lemmas

/-- A Bézout identity for d = 2a + 1 and m = 2(d + 1). -/
theorem OmegaProofs.oddSquare (a : Nat) :
    (a + a).succ * (a + a).succ =
      (((a + a).succ.succ + (a + a).succ.succ) * a).succ := by
  let d := (a + a).succ
  change d * (a + a).succ = ((d.succ + d.succ) * a).succ
  rw [Nat.mul_succ, Nat.mul_add, Nat.add_mul, Nat.succ_mul d a,
      Nat.add_add_add_comm (d * a) a (d * a) a]
  rfl

#print axioms OmegaProofs.oddSquare
