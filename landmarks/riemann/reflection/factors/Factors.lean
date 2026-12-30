-- check.py inserts this into Primitive.lean in place of the original factors proof.

/-- Separation across the unit ball excludes a zero of a finite product.
The two functions need not be characters or powers. -/
theorem finiteProduct {K : Type*} {I : Type*} [NormedField K] (S : Finset I) (a b : I → K)
    (bound : ∀ i ∈ S, ‖a i‖ ≤ 1) (growth : ∀ i ∈ S, 1 < ‖b i‖) :
    ∏ i ∈ S, (1 - a i * (b i)⁻¹) ≠ 0 :=
  Transported.product_nonzero K I 0 1 (· - ·) (· * ·) (·⁻¹)
    (· = ·) (· ≠ 0) (fun x => ‖x‖ ≤ 1) (fun x => 1 < ‖x‖) False
    (fun _ _ _ => Eq.trans)
    (fun _ _ z e => congrArg (· * z) e)
    (fun _ _ z e => congrArg (z * ·) e)
    mul_assoc (fun x => (one_mul x).symm) mul_one
    (fun _ => inv_mul_cancel₀) (fun _ _ => sub_eq_zero.mp)
    (fun _ h => h) (fun _ _ e h => e.symm ▸ h) (fun _ h => not_lt_of_ge h) (by simp)
    a b (· ∈ S) bound growth (fun f => ∏ i ∈ S, f i) one_ne_zero
    (fun _ _ => mul_ne_zero)
    (fun f P closed unit each => Finset.prod_induction f P closed unit each)

theorem factors {M N : ℕ} (ψ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  simp only [cpow_neg]
  refine finiteProduct N.primeFactors (fun p => ψ p) (fun p => (p : ℂ) ^ s)
    (fun p _ => ψ.norm_le_one p) ?_
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  rw [norm_natCast_cpow_of_pos prime.pos]
  exact Real.one_lt_rpow (by exact_mod_cast prime.one_lt) hs

#print axioms Reflection.finiteProduct
#print axioms Reflection.factors
