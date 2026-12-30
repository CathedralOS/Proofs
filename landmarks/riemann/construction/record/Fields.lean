/-- Inputs from the number-field construction. The two rings represent the
integer rings of K and E, respectively. -/
class Construction.Fields where
  context : Construction.Context
  base : Parameters → Type
  extension : Parameters → ℕ → Type
  [baseRing (P : Parameters) : CommRing (base P)]
  [baseStar (P : Parameters) : StarRing (base P)]
  [extensionRing (P : Parameters) (s : ℕ) : CommRing (extension P s)]
  [extensionStar (P : Parameters) (s : ℕ) : StarRing (extension P s)]
  [baseDomain (P : Parameters) : IsDomain (base P)]
  [extensionDomain (P : Parameters) (s : ℕ) : IsDomain (extension P s)]
  [baseChar (P : Parameters) : CharZero (base P)]
  [extensionChar (P : Parameters) (s : ℕ) : CharZero (extension P s)]
  discr : Parameters → ℕ → ℝ
  range (P : Parameters) (s : ℕ) : discr P s ∈ Set.Icc (1 : ℝ) (P.q₁ s * P.d : ℕ)
  imaginary (P : Parameters) (s : ℕ) :
    ∃ i : extension P s, i * i = -1 ∧ star i = -i
  ideals : Parameters → Type
  labels : Parameters → Type
  [idealMonoid (P : Parameters) : CommMonoid (ideals P)]
  [labelGroup (P : Parameters) : CommGroup (labels P)]
  index (P : Parameters) : labels P ≃ Fin (context.classes P)
  label (P : Parameters) : ideals P →* labels P
  norm (P : Parameters) : ideals P →* ℕ
  principal (P : Parameters) (I : ideals P) :
    label P I = 1 → ∃ α : base P, α * star α = norm P I
  split (P : Parameters) (s p : ℕ) :
    p.Prime → p ≡ 1 [MOD P.q₂ s ^ 2] →
    ∃ I J : ideals P, norm P I = p ∧ norm P J = p ∧ label P (I * J) = 1

namespace Construction.Fields
attribute [instance_reducible] baseRing baseStar extensionRing extensionStar idealMonoid labelGroup
attribute [instance] baseRing baseStar extensionRing extensionStar idealMonoid labelGroup

/-- Two split primes assigned the same ideal class give a principal
cross-product. A generator has the required norm. -/
lemma classify [F : Fields] (P : Parameters) (s : ℕ) :
    ∃ c : ℕ → Fin (F.context.classes P), ∀ {p q : ℕ}, p.Prime → q.Prime →
      p ≡ 1 [MOD P.q₂ s ^ 2] → q ≡ 1 [MOD P.q₂ s ^ 2] →
      c p = c q → ∃ α : F.base P, α * star α = p * q := by
  classical
  have factors (p : ℕ) : ∃ I J : F.ideals P, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] →
      F.norm P I = p ∧ F.norm P J = p ∧ F.label P (I * J) = 1 := by
    by_cases h : p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2]
    · obtain ⟨I, J, fact⟩ := F.split P s p h.1 h.2
      exact ⟨I, J, fun _ => fact⟩
    · exact ⟨1, 1, fun he => (h he).elim⟩
  choose I J properties using factors
  refine ⟨fun p => F.index P (F.label P (I p)), ?_⟩
  intro p q hp hq hpm hqm same
  have equal := (F.index P).injective same
  obtain ⟨hi, -, -⟩ := properties p ⟨hp, hpm⟩
  obtain ⟨-, hj, known⟩ := properties q ⟨hq, hqm⟩
  have crossed := Transported.principal (F.ideals P) (F.labels P) (· * ·) (F.label P) (· * ·) 1 Eq
    (fun _ _ _ => Eq.trans) (fun _ _ => Eq.symm) (fun _ _ z => congrArg (· * z))
    (map_mul _) (I p) (I q) (J q) equal known
  obtain ⟨α, h⟩ := F.principal P _ crossed
  exact ⟨α, by rw [h, map_mul, hi, hj, Nat.cast_mul]⟩

end Construction.Fields
