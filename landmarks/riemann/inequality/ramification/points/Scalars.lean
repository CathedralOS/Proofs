import FreePoints
import Cut

noncomputable section
namespace Inequality.Ramification
open Module LinearMap New

variable {G X : Type} [CommGroup G] [MulAction G X] {r : ℕ} [NeZero r]
  {S : Type} [AddCommGroup S] [Module ℂ S]

/-- Restrict translation to powers of a given scalar. -/
abbrev powers (X : Type) [MulAction G X] (g : G) (period : orderOf g = r) :
    AddAction (ZMod r) X where
  vadd i x := g ^ i.val • x
  zero_vadd x := by
    change g ^ (0 : ZMod r).val • x = x
    simp
  add_vadd i j x := by
    change g ^ (i + j).val • x = g ^ i.val • g ^ j.val • x
    have mod := pow_mod_orderOf g
    rw [period] at mod
    rw [ZMod.val_add, mod, pow_add, mul_smul]

/-- One basis and one scalar representation for all the level operators. -/
structure Scalars (G X : Type) [CommGroup G] [MulAction G X] (S : Type)
    [AddCommGroup S] [Module ℂ S] where
  size : ℕ
  values : S ≃ₗ[ℂ] (X → Vec size)
  free : ∀ x : X, Function.Injective (fun g : G => g • x)
  translate : Representation ℂ G S
  reflect : ∀ g v x, values (translate g v) x = 0 → values v (g • x) = 0

namespace Scalars
variable (a : Scalars G X S)

def evaluation (g : G) (order : orderOf g = r) :
    (let _ := powers X g order; Evaluations r X (a.translate g)) := by
  let _ := powers X g order
  refine ⟨a.size, a.values, ?_, ?_, ?_⟩
  · intro x i j h
    have eq : g ^ i.val = g ^ j.val := a.free x h
    apply ZMod.val_injective r
    exact pow_injOn_Iio_orderOf (show i.val < orderOf g by rw [order]; exact i.val_lt)
      (show j.val < orderOf g by rw [order]; exact j.val_lt) eq
  · rw [← map_pow, ← order, pow_orderOf_eq_one, map_one]
  · intro v x h
    change a.values v (g ^ (1 : ZMod r).val • x) = 0
    have one : (1 : ZMod r).val = 1 % r := by
      simpa using ZMod.val_natCast r 1
    have mod := pow_mod_orderOf g
    rw [order] at mod
    rw [one, mod, pow_one]
    exact a.reflect g v x h

variable [Fintype X] [FiniteDimensional ℂ S]

def orbit (g : G) (order : orderOf g = r) : Orbit r (a.translate g) :=
  let _ := powers X g order
  (a.evaluation g order).chart

variable {s : ℕ} {P : Parameters} {fields : Construction.Fields}

/-- Assemble the cut without supplying charts or commutation hypotheses. -/
def restrict (D : @Data P fields) (cut : Vec s →ₗ[ℂ] S) (generators : List G)
    (count : generators.length ≤ D.f)
    (orders : ∀ g ∈ generators, orderOf g = D.N - 1)
    (equations : ∀ v, v ∈ range cut ↔
      ∀ g ∈ generators, cycleSum (D.N - 1) (a.translate g) v = 0) : Cut D cut := by
  classical
  let _ : NeZero (D.N - 1) := ⟨Nat.sub_ne_zero_of_lt D.N_prime.one_lt⟩
  refine ⟨generators.map a.translate, by simpa using count, ?_, ?_, ?_⟩
  · intro A h
    have pre := List.mem_map.mp h
    let g := pre.choose
    have eq : a.translate g = A := pre.choose_spec.2
    exact eq ▸ a.orbit g (orders g pre.choose_spec.1)
  · intro A h B k
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp k
    exact (Commute.all g b).map a.translate
  · intro v
    rw [equations, List.forall_mem_map]

end Scalars
end Inequality.Ramification
end
