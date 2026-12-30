noncomputable section
open Real Filter New

namespace Construction

lemma disjoint {a w i j u v : ℝ} (hw : 0 < w) (hij : i + 1 ≤ j)
    (left : u ≤ a + 2 * i * w + w) (right : a + 2 * j * w ≤ v) : u < v := by
  refine Transported.separate_windows ℝ 1 (· + ·) (· * ·) Eq (· ≤ ·) (· < ·)
    (fun _ _ _ => Eq.trans) (fun _ _ z => congrArg (z + ·)) add_assoc
    (fun x y => by rw [mul_add, mul_one])
    (fun _ _ _ => lt_of_le_of_lt) (fun _ _ _ => lt_of_lt_of_le) (fun _ _ _ h e => h.trans_eq e)
    (fun _ _ z h => add_lt_add_right h z) a (2 * w) w (by linarith)
    (fun _ _ h => by gcongr) i j hij u v ?_ ?_
  · simpa only [mul_right_comm 2 w i] using left
  · simpa only [mul_right_comm 2 w j] using right

/-- Any assignment to h classes gives two distinct level primes in the same class. -/
lemma principalPair (P : Parameters) (s h : ℕ) {W L : ℝ} (hW : 0 < W)
    (h_classNumber_le : (2 * h + 2) * W ≤ L)
    (h_window : ∀ U ∈ Set.Icc (10 * L) (11 * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W))
    (color : ℕ → Fin h) :
    ∃ p q : ℕ, p ≠ q ∧ color p = color q ∧
      P.IsPrincipalLevelPrime s L p ∧ P.IsPrincipalLevelPrime s L q := by
  -- Insert the h + 1 disjoint windows.
  have hinj : p.Injective := .of_lt_imp_ne fun i j (hij : i.val + 1 ≤ j) h_eq => by
    rify at hij
    exact (disjoint hW hij (h_log i).2 (h_log j).1).ne (by rw [h_eq])
  obtain ⟨i, j, hij, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => color (p i)) (by simp)
  exact ⟨p i, p j, hinj.ne hij, same, h_level i, h_level j⟩

/-- The root discriminant and classification may be supplied after selecting the scales. -/
def Levels (C : Context) (P : Parameters) (s m : ℕ) (κ : P.Φ s → ℕ) (L : ℝ) : Prop :=
  ∀ R : ℝ, R ∈ Set.Icc (1 : ℝ) (P.q₁ s * P.d : ℕ) → ∀ color : ℕ → Fin (C.classes P),
    ∃ p q N : ℕ, p ≠ q ∧ color p = color q ∧
    P.IsPrincipalLevelPrime s L p ∧ P.IsPrincipalLevelPrime s L q ∧
    N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧
    log N ∈ Set.Icc (P.logLevelMin R s m κ (p * q) L)
      (P.logLevelMin R s m κ (p * q) L + √L) ∧
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = N

lemma levels (C : Context) (P : Parameters) {s m : ℕ} {κ : P.Φ s → ℕ} {L W : ℝ}
    (hm : 2 ≤ m) (hW : 0 < W) (hL : 7 ≤ L) (hW_sq : W ^ 2 ≤ L)
    (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Set.Icc 1 (exp L))
    (h_cond : (P.q₁ s * P.d : ℕ) ≤ exp L)
    (h_classNumber_le : (2 * C.classes P + 2) * W ≤ L)
    (h_window : ∀ U : ℝ, L ≤ U → U ≤ 24 * m * L → ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W)) :
    Levels C P s m κ L := by
  intro R hR color
  have hm_mul : L ≤ m * L := le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ m))
  obtain ⟨p, q, hpq, h_color, hp, hq⟩ := principalPair P s _ hW h_classNumber_le
    (fun U hU => h_window U (by linarith [hU.1]) (by linarith [hU.2])) color
  have h_range := P.logLevelMin_mem_Icc R hm hL hκ (hp.mul_mem_Icc hq) h_cond hR
  obtain ⟨N, hN, h_mod, h_lower, h_upper⟩ := h_window _ (hm_mul.trans h_range.1) h_range.2
  have h_four : 4 ∣ P.q₂ s ^ 2 :=
    calc 4 ∣ P.q₀ := .trans (by norm_num) P.dvd_q₀
      _ ∣ P.q₁ s * P.d := (dvd_mul_right P.q₀ (towerDeg s)).mul_right P.d
      _ ∣ P.q₂ s ^ 2 := P.q₁_mul_d_dvd_q₂.pow two_ne_zero
  have : Fact N.Prime := ⟨hN⟩
  exact ⟨p, q, N, hpq, h_color, hp, hq, hN, h_mod,
    ⟨h_lower, by grw [h_upper, le_sqrt_of_sq_le hW_sq]⟩,
    Nat.Prime.sq_add_sq ((h_mod.of_dvd h_four).trans_ne (by norm_num))⟩

end Construction
end
