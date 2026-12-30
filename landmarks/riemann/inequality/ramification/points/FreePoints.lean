import Orbit

noncomputable section
namespace Inequality.Ramification
open AddAction Module LinearMap

variable {r : ℕ} {X : Type} [AddAction (ZMod r) X]

abbrev Classes (r : ℕ) (X : Type) [AddAction (ZMod r) X] :=
  Quotient (orbitRel (ZMod r) X)

/-- Choose one point per orbit. A shift and a representative specify
    every point exactly once, including when the space is empty. -/
def enumerate (free : ∀ x : X, Function.Injective (fun i : ZMod r => i +ᵥ x)) :
    ZMod r × Classes r X ≃ X := by
  let visit (p : ZMod r × Classes r X) : X := p.1 +ᵥ p.2.out
  have home (p) : Quotient.mk (orbitRel (ZMod r) X) (visit p) = p.2 := by
    refine Eq.trans (Quotient.sound ?_) (Quotient.out_eq p.2)
    exact orbitRel_apply.mpr (mem_orbit_iff.mpr ⟨p.1, rfl⟩)
  apply Equiv.ofBijective visit
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have eq : a = b := (home (i, a)).symm.trans ((congrArg _ h).trans (home (j, b)))
    subst b
    exact Prod.ext (free a.out h) rfl
  · intro x
    let q := Quotient.mk (orbitRel (ZMod r) X) x
    have h : orbitRel (ZMod r) X x q.out := Quotient.exact (Quotient.out_eq q).symm
    obtain ⟨i, hi⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    exact ⟨(i, q), hi⟩

variable {S : Type} [AddCommGroup S] [Module ℂ S] {T : End ℂ S}

/-- A form has independent evaluations at the points. Translation may
    act nontrivially on the values. Only vanishing must be preserved. -/
structure Evaluations (r : ℕ) (X : Type) [AddAction (ZMod r) X] (T : End ℂ S) where
  size : ℕ
  values : S ≃ₗ[ℂ] (X → Vec size)
  free : ∀ x : X, Function.Injective (fun i : ZMod r => i +ᵥ x)
  period : T ^ r = 1
  reflect : ∀ v x, values (T v) x = 0 → values v ((1 : ZMod r) +ᵥ x) = 0

namespace Evaluations
variable (e : Evaluations r X T)

theorem reflectPower (n : ℕ) (v : S) (x : X) (h : e.values ((T ^ n) v) x = 0) :
    e.values v ((n : ZMod r) +ᵥ x) = 0 := by
  induction n generalizing x with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', End.mul_eq_comp, comp_apply] at h
    simpa only [vadd_vadd, Nat.cast_succ] using ih _ (e.reflect _ _ h)

def sample : S →ₗ[ℂ] (ZMod r → Classes r X → Vec e.size) where
  toFun v i q := e.values ((T ^ i.val) v) q.out
  map_add' v w := by ext; simp
  map_smul' a v := by ext; simp

theorem injective [NeZero r] : Function.Injective e.sample := by
  rw [← ker_eq_bot, ker_eq_bot']
  intro v hv
  apply e.values.injective
  rw [map_zero]
  funext x
  obtain ⟨⟨i, q⟩, rfl⟩ := (enumerate e.free).surjective x
  have zero : e.values ((T ^ i.val) v) q.out = 0 := congrFun (congrFun hv i) q
  change e.values v (i +ᵥ q.out) = 0
  simpa using e.reflectPower i.val v q.out zero

variable [NeZero r] [Fintype X] [FiniteDimensional ℂ S]

theorem bijective : Function.Bijective e.sample := by
  classical
  let _ := Fintype.ofFinite (Classes r X)
  refine ⟨e.injective, (injective_iff_surjective_of_finrank_eq_finrank ?_).mp e.injective⟩
  rw [e.values.finrank_eq]
  have count := Fintype.card_congr (enumerate e.free)
  rw [Fintype.card_prod] at count
  simp only [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← count, mul_assoc]

omit [Fintype X] [FiniteDimensional ℂ S] in
theorem rotate (v : S) (i : ZMod r) : e.sample (T v) i = e.sample v (i + 1) := by
  have wrap : T ^ (i.val + 1) = T ^ (i + 1).val := by
    have cast : ((i.val + 1 : ℕ) : ZMod r) = i + 1 := by simp
    rcases (Nat.succ_le_of_lt i.val_lt).eq_or_lt with h | h
    · rw [← cast, show i.val + 1 = r from h, e.period]
      simp
    · rw [← cast, ZMod.val_natCast_of_lt h]
  funext q
  change e.values ((T ^ i.val) (T v)) q.out = e.values ((T ^ (i + 1).val) v) q.out
  rw [← wrap, pow_succ, End.mul_eq_comp, comp_apply]

/-- Use translated evaluations at one point per orbit as coordinates.
    This also trivializes any invertible fibre twists along a cycle. -/
def chart : Orbit r T := by
  classical
  let _ := Fintype.ofFinite (Classes r X)
  let compress := (finBasis ℂ (Classes r X → Vec e.size)).equivFun
  let raw := LinearEquiv.ofBijective e.sample e.bijective
  exact {
    width := finrank ℂ (Classes r X → Vec e.size)
    chart := raw.trans (LinearEquiv.piCongrRight fun _ => compress)
    shift := fun v i => congrArg compress (e.rotate v i) }

end Evaluations
end Inequality.Ramification
end
