import TranslateForms

noncomputable section
namespace Inequality.Ramification.Witnesses

-- Two independent signs. The first is rational and the second is
-- the scalar. The unreduced scalar group has an extra sign in its kernel.
abbrev Signs := ℤˣ × ℤˣ

def levels : Levels Signs where
  rational := (MonoidHom.snd ℤˣ ℤˣ).ker
  level := ⊥
  chosen := (MonoidHom.fst ℤˣ ℤˣ).ker
  small := bot_le
  free x g hg hx := by
    have fixed : x⁻¹ * g * x = g := by rw [mul_comm _ x, ← mul_assoc]; simp
    rw [fixed] at hx
    exact Prod.ext hx hg

def reduction : Reduction levels Signs ℤˣ where
  scalar := (1 : Signs →* ℤˣ).prod (MonoidHom.snd _ _)
  inside _ := rfl
  commute _ _ := Commute.all _ _
  reduce := MonoidHom.snd _ _
  onto u := ⟨(1, u), rfl⟩
  kernel z := by
    change z.2 = 1 ↔ ((1, z.2) : Signs) ∈ (⊥ : Subgroup Signs)
    simp [Prod.ext_iff]

example : reduction.shift (-1) (levels.point 1) ≠ reduction.shift 1 (levels.point 1) := by
  intro h
  have e : (-1 : ℤˣ) = 1 := reduction.free _ h
  exact absurd e (by decide)

example {n : ℕ} (ρ : Representation ℂ levels.rational (Vec n)) :
    reduction.byScalar ρ (-1, 1) = reduction.byScalar ρ (1, 1) :=
  reduction.congruent ρ rfl

-- If a nonidentity scalar is also rational, its class can be fixed.
-- This breaks freeness even for the trivial small level.
example : ¬Function.Injective (DoubleCoset.mk (⊤ : Subgroup ℤˣ) ⊥) := by
  intro inj
  have h : DoubleCoset.mk (⊤ : Subgroup ℤˣ) ⊥ 1 = DoubleCoset.mk ⊤ ⊥ (-1) :=
    DoubleCoset.eq.mpr ⟨-1, Subgroup.mem_top _, 1, Subgroup.one_mem _, by simp⟩
  exact absurd (inj h) (by decide)

end Inequality.Ramification.Witnesses
end
