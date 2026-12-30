import SelectedPlaces

namespace Inequality.Adic
variable {t : ℕ} (f : Family t) (choose : Place → f.Twist)

/-- The two demands on the local lattice used by the covolume estimate. -/
def Family.Admits (S : Place → Set (Vec t)) : Prop :=
  (∀ v x, x ∈ S (conjugate v) → x ∈ f.atTwist (conjugate v) (choose v)) ∧
    ∀ v x, x ∈ S v → x ∈ f.atTwist v (choose v)

theorem Family.largest (S : Place → Set (Vec t)) :
    f.Admits choose S ↔ ∀ v, S v ⊆ (f.selected choose).integral v := by
  let member := fun w q x => x ∈ f.atTwist w (choose q)
  constructor
  · rintro ⟨left, right⟩ v x hx
    exact Transported.largest_family Place (Vec t) conjugate Eq (fun w y => y ∈ S w)
      member (fun w y => y ∈ (f.selected choose).integral w)
      conjugate_twice (fun _ _ _ e h => e.symm ▸ h) (fun _ _ _ _ e h => e ▸ h)
      left right (fun w y a b => (Family.selected_iff choose w y).mpr ⟨a, b⟩) v x hx
  · intro h
    refine ⟨fun v x hx => ?_, fun v x hx => ((Family.selected_iff choose v x).mp (h v hx)).1⟩
    exact Transported.opposite_test Place (Vec t) conjugate Eq
      (fun w y => y ∈ (f.selected choose).integral w) member
      conjugate_twice (fun _ _ _ _ e hy => e ▸ hy)
      (fun w y hy => ((Family.selected_iff choose w y).mp hy).2) v x (h _ hx)

theorem distinct (v : Place) : conjugate v ≠ v := by
  obtain ⟨p, σ⟩ := v
  intro e
  have maps : (starRingAut : ℂ ≃+* ℂ).trans σ = σ := eq_of_heq (Place.mk.inj e).2
  have eq : σ (Star.star Complex.I) = σ Complex.I := DFunLike.congr_fun maps Complex.I
  have bad := congrArg Complex.im (σ.injective eq)
  norm_num [Complex.star_def] at bad

/-- Testing only the twist selected at each place can lose the other
    side. Both twists in this example are allowed at every prime. -/
theorem one_fails (v : Place) :
    ∃ (g : Family 1) (c : Place → g.Twist),
      (∀ w, (prime w).Coprime (g.level (c w))) ∧
      ¬ g.Admits c (fun w => g.atTwist w (c w)) := by
  classical
  let g : Family 1 := ⟨Bool, fun _ => 1, fun _ b => if b then Set.univ else {0}⟩
  let c := fun w : Place => decide (w = v)
  refine ⟨g, c, fun w => Nat.coprime_one_right _, fun h => ?_⟩
  have passes : (1 : Vec 1) ∈ g.atTwist v (c v) := by simp [g, c]
  have e := conjugate_twice v
  have both := h.1 (conjugate v) 1
  rw [e] at both
  have misses := both passes
  simp [g, c, distinct v] at misses

end Inequality.Adic
