noncomputable section
namespace Inequality.Stabilizers
open Finset
open scoped Classical

-- At the pinned application I is the set of places above p₀. Only
-- the residue fields, Gram matrices and vector stabilizers are used.
structure Frames (G I : Type) [Group G] where
  n : ℕ
  k : ℕ
  rank_pos : 0 < n
  exponent_pos : 0 < k
  Vector : I → Type
  start : ∀ w, Vector w
  stabilizer : (w : I) → Vector w → Subgroup G
  K : I → Type
  field : ∀ w, Field (K w)
  gram : (w : I) → G → Matrix (Fin n) (Fin n) (K w)

namespace Frames
variable {G I : Type} [Group G] [Fintype G] [Fintype I]
    (F : Frames G I)

def vanishes (w : I) (j : Fin F.n) (g : G) : Prop :=
  letI := F.field w
  let ix : Fin j.val → Fin F.n := Fin.castLE j.isLt.le
  ((F.gram w g).submatrix ix ix).det = 0

def regular (g : G) : Prop := ∃ w : I, ∀ j, ¬ F.vanishes w j g

def fixer (u : Finset I) (v : ∀ w, F.Vector w) : Finset G :=
  univ.filter fun g => ∀ w ∈ u, g ∈ F.stabilizer w (v w)

theorem fixer_insert {w : I} {u : Finset I} (hw : w ∉ u) (v : ∀ i, F.Vector i)
    (d : F.Vector w) :
    F.fixer (insert w u) (Function.update v w d) =
      (F.fixer u v).filter (fun g => g ∈ F.stabilizer w d) := by
  ext g
  simp only [fixer, mem_filter, mem_univ, true_and, forall_mem_insert, Function.update_self]
  have eq (i : I) (hi : i ∈ u) : Function.update v w d i = v i :=
    Function.update_of_ne (fun (h : i = w) => hw (h ▸ hi)) _ _
  simp +contextual only [eq, and_comm]

def scale (b C : ℝ) (u : Finset I) := (b ^ (6 * F.k))⁻¹ ^ u.card * C

-- These are the three estimates from MomentBounds, expressed using
-- finite sums of individual group-element weights.
structure Local (β : G → ℝ) (b C : ℝ) : Prop where
  size : (F.n : ℝ) ≤ b
  full : ∀ v, ∑ g ∈ F.fixer univ v, β g ≤ F.scale b C univ
  openPart : ∀ u v, ∑ g ∈ F.fixer u v with F.regular g, β g ≤
    (1 + 4 / b ^ 4) * F.scale b C u
  minor : ∀ u v w, w ∉ u →
    (∀ d : F.Vector w, ∑ g ∈ F.fixer u v with g ∈ F.stabilizer w d, β g ≤
      (∑ g ∈ F.fixer u v, β g) / b ^ (6 * F.k)) →
    ∀ j, ∑ g ∈ F.fixer u v with F.vanishes w j g, β g ≤
      3 * (∑ g ∈ F.fixer u v, β g) / b ^ 10

variable {F} {β : G → ℝ} {b C : ℝ}

private theorem absorb {M R E D : ℝ} (hb : 2 ≤ b) (hd : 0 ≤ D)
    (split : M = R + E) (reg : R ≤ (1 + 4 / b ^ 4) * D)
    (exc : E ≤ ((b ^ 4)⁻¹ / 2) * M) :
    M ≤ (1 + 5 / b ^ 4) * D := by
  let x := (b ^ 4)⁻¹
  have bp := two_pos.trans_le hb
  have tiny : x ≤ 1 / 5 := by
    unfold x
    field_simp
    nlinarith [show (2 : ℝ) ^ 4 ≤ b ^ 4 by gcongr]
  refine Transported.absorb ℝ (· ≤ ·) (0 < ·) (· + ·) (· * ·) (fun _ _ _ => le_trans)
    (fun _ _ _ _ => add_le_add) (fun _ _ _ => le_of_add_le_add_right)
    (fun _ _ _ h v => le_of_mul_le_mul_left v h)
    M R E _ _ (1 - x / 2) _ ?_ reg exc ?_ (by linarith only [tiny])
  · change (1 - x / 2) * M + x / 2 * M ≤ R + E
    linarith only [split]
  · have hx : 0 ≤ x * (1 - 5 * x) * D :=
      mul_nonneg (mul_nonneg (by unfold x; positivity) (by linarith only [tiny])) hd
    simp only [div_eq_mul_inv] at *
    unfold x at *
    linarith only [hx]

-- Outside the open part every place exhibits some vanishing leading
-- minor. Count that union at just one missing place.
private theorem exception (hb : 2 ≤ b) (hβ : ∀ g, 0 ≤ β g) (est : F.Local β b C)
    (u : Finset I) (v : ∀ i, F.Vector i) {w : I} (hw : w ∉ u)
    (small : ∀ d : F.Vector w, ∑ g ∈ F.fixer u v with g ∈ F.stabilizer w d, β g ≤
      (∑ g ∈ F.fixer u v, β g) / b ^ (6 * F.k)) :
    ∑ g ∈ F.fixer u v with ¬F.regular g, β g ≤
      ((b ^ 4)⁻¹ / 2) * ∑ g ∈ F.fixer u v, β g := by
  let M := ∑ g ∈ F.fixer u v, β g
  have pos : 0 ≤ M := sum_nonneg fun g _ => hβ g
  have bp := two_pos.trans_le hb
  calc
    _ ≤ ∑ j : Fin F.n, ∑ g ∈ F.fixer u v with F.vanishes w j g, β g := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun g _ => ?_
      by_cases hg : F.regular g
      · rw [ite_eq_right (not_not.mpr hg)]
        exact sum_nonneg fun _ _ => ite_nonneg (hβ g) le_rfl
      · obtain ⟨j, hj⟩ : ∃ j, F.vanishes w j g := by
          by_contra! none
          exact hg ⟨w, none⟩
        rw [ite_eq_left hg]
        exact (ite_eq_left hj (t := β g) (e := 0)).symm.le.trans
          (single_le_sum (f := fun j => if F.vanishes w j g then β g else 0)
            (fun _ _ => ite_nonneg (hβ g) le_rfl) (mem_univ j))
    _ ≤ (F.n : ℝ) * (3 * M / b ^ 10) := by
      simpa using sum_le_sum (s := univ) (fun j _ => est.minor u v w hw small j)
    _ ≤ ((b ^ 4)⁻¹ / 2) * M := by
      have count : 6 * F.n ≤ b ^ (6 : ℕ) := by
        have pow : (2 : ℝ) ^ 5 ≤ b ^ 5 := by gcongr
        nlinarith [est.size, mul_le_mul_of_nonneg_left pow bp.le]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right count pos]

-- Descend by the number of remaining places. A heavy stabilizer gives
-- the desired estimate from the larger set of places by induction.
theorem localBound (hb : 2 ≤ b) (hC : 0 ≤ C) (hβ : ∀ g, 0 ≤ β g)
    (est : F.Local β b C) (u : Finset I) (v : ∀ i, F.Vector i) :
    ∑ g ∈ F.fixer u v, β g ≤ (1 + 5 / b ^ 4) * F.scale b C u := by
  have bp := two_pos.trans_le hb
  revert v
  refine Finset.strongDownwardInductionOn (n := Fintype.card I) u ?_ u.card_le_univ
  intro u ih _ v
  have pos : 0 ≤ F.scale b C u := by unfold scale; positivity
  by_cases full : u = univ
  · subst u
    exact (est.full v).trans (le_mul_of_one_le_left pos (le_add_of_nonneg_right (by positivity)))
  obtain ⟨w, hw⟩ : ∃ w, w ∉ u := not_forall.mp (mt eq_univ_iff_forall.mpr full)
  by_cases small : ∀ d : F.Vector w, ∑ g ∈ F.fixer u v with g ∈ F.stabilizer w d, β g ≤
      (∑ g ∈ F.fixer u v, β g) / b ^ (6 * F.k)
  · exact absorb hb pos (sum_filter_add_sum_filter_not _ F.regular β).symm
      (est.openPart u v) (exception hb hβ est u v hw small)
  push Not at small
  obtain ⟨d, heavy⟩ := small
  have bound := ih (insert w u).card_le_univ (ssubset_insert hw) (Function.update v w d)
  rw [fixer_insert _ hw, scale, card_insert_of_notMem hw, pow_succ] at bound
  refine (div_le_div_iff_of_pos_right (by positivity : 0 < b ^ (6 * F.k))).mp
    ((heavy.le.trans bound).trans_eq ?_)
  unfold scale
  ring

theorem total (hb : 2 ≤ b) (hC : 0 ≤ C) (hβ : ∀ g, 0 ≤ β g)
    (est : F.Local β b C) :
    ∑ g, β g ≤ (1 + 5 / b ^ 4) * C := by
  simpa [fixer, scale] using localBound hb hC hβ est ∅ F.start

end Frames
end Inequality.Stabilizers
end
