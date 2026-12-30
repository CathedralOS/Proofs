/-- One CRT witness works for every character of level q. -/
lemma common_witness (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ∃ n : ℕ, ∀ χ : DirichletCharacter ℂ q, quadTwist χ d n = -1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, (hn_q : n ≡ 1 [MOD q]), (hn_d : n ≡ a.val [MOD d])⟩ := chineseRemainder h_cop 1 a.val
  have hn_one : (n : ZMod q) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_q
  have hn_a : (n : ZMod d) = a := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_d
  refine ⟨n, fun χ => ?_⟩
  refine Transported.negative_value ℂ 1 (-1) (· * ·) Eq
    (fun _ _ _ => Eq.trans) (fun _ _ _ _ => congrArg₂ (· * ·)) one_mul
    (χ n) (legendreSym d n) (quadTwist χ d n) ?_ ?_ ?_
  · exact_mod_cast quadTwist_apply χ d n
  · simp [hn_one]
  · simp [legendreSym, hn_a, ha]

lemma quadTwist_ne_one (χ : DirichletCharacter ℂ q) (d : ℕ) [Fact d.Prime]
    (hd : d ≠ 2) (h_cop : q.Coprime d) : quadTwist χ d ≠ 1 := by
  obtain ⟨n, value⟩ := common_witness hd h_cop
  intro h_one
  refine Transported.exclude_fixed ℂ 1 (-1) (fun x => x * x) Eq False
    (fun _ _ _ => Eq.trans) (fun _ _ => Eq.symm) (fun _ _ => congrArg (fun x => x * x))
    (by norm_num) (by norm_num) (quadTwist χ d n) (value χ) ?_
  simp [← MulChar.mul_apply, h_one]

variable [NeZero q]

/-- Compute the character average also on non-units and at n = 0. -/
lemma weighted_average (n : ℕ) :
    (lambdaKResidueClass d q n : ℂ) =
    ((φ q : ℂ)⁻¹ • ∑ ψ : DirichletCharacter ℂ q,
      ((fun k : ℕ ↦ ψ k * vonMangoldt k) - fun k : ℕ ↦ quadTwist ψ d k * vonMangoldt k)) n := by
  let avg := fun f : DirichletCharacter ℂ q → ℂ => (φ q : ℂ)⁻¹ * ∑ χ, f χ
  have linear (f g : DirichletCharacter ℂ q → ℂ) (c : ℂ) (h : ∀ i, f i * c = g i) :
      avg f * c = avg g := by
    simp only [avg, mul_assoc, Finset.sum_mul, h]
  have twist (χ : DirichletCharacter ℂ q) : χ n * (legendreSym d n : ℂ) = quadTwist χ d n := by
    exact_mod_cast (quadTwist_apply χ d n).symm
  have orthogonal : (residueClass (1 : ZMod q) n : ℂ) =
      avg (fun χ => χ n * vonMangoldt n) := by
    simpa [avg] using residueClass_apply (isUnit_one (M := ZMod q)) n
  simp only [lambdaKResidueClass, chiK_eq_legendreSym, ofReal_mul, ofReal_sub, ofReal_one,
    ofReal_intCast, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply]
  exact Transported.weighted_contrast ℂ (DirichletCharacter ℂ q) 1 (· * ·) (· - ·) Eq
    (fun _ _ _ => Eq.trans) (fun _ _ z => congrArg (· * z)) (fun _ _ z => congrArg (z - ·))
    (fun x y => by rw [mul_sub, mul_one]) mul_right_comm avg linear
    (fun χ => χ n) (fun χ => quadTwist χ d n) (legendreSym d n) (vonMangoldt n)
    twist (residueClass (1 : ZMod q) n) orthogonal
