import RowSelection
import GaugeProbes

noncomputable section
namespace Inequality.Adic.Metrics.Tower
open Divisibility Divisibility.Minors Module

variable {s t : ℕ} (u : Tower t) (v : Place)

abbrev Index := Σ ξ : {ξ // (prime v).Coprime (u.level ξ)}, Fin (u.k ξ.val)

def joint (i : u.Index v) : Vec t →ₗ[ℂ] ℂ := u.probe v i.1.val i.2

theorem separates (a : u.Auxiliary) (y : Vec t) (h : ∀ i, u.joint v i y = 0) : y = 0 :=
  u.probe_separates v (a.choose v) y fun j => h ⟨⟨a.choose v, a.allowed v⟩, j⟩

/-- A finite set of actual probe rows detects exactly the intersection
    of the allowed lattices at this place, even for infinitely many twists. -/
theorem intersection (a : u.Auxiliary) (disc : Levels v (u.joint v)) :
    ∃ F : Finset (Vec t →ₗ[ℂ] ℂ), F.card ≤ t ∧
      (∀ f ∈ F, ∃ i, u.joint v i = f) ∧ ∀ y,
      ((∀ f ∈ F, value v (f y) ≤ 1) ↔
        ∀ ξ, (prime v).Coprime (u.level ξ) → y ∈ u.family.atTwist v ξ) := by
  obtain ⟨F, size, mem, exact_tests⟩ := finite_tests v _ (nonsingular _ (u.separates v a)) disc
  refine ⟨F, size, mem, fun y => ?_⟩
  rw [exact_tests y 1 zero_le_one]
  exact ⟨fun h ξ allowed => (u.probe_iff v ξ y).mp fun i => h ⟨⟨ξ, allowed⟩, i⟩,
    fun h i => (u.probe_iff v i.1.val y).mpr (h i.1.val i.1.property) i.2⟩

variable (L : AddSubgroup (Vec s)) [Module.Finite ℤ L] [Module.Free ℤ L]
    (W : System s t) (r : Rates) (full : ℕ) (raw : W.G → Vec s →ₗ[ℂ] Vec t)

def probes : W.G × u.Index v → Vec (finrank ℤ L) :=
  fun p j => u.joint v p.2 (raw p.1 (Colength.columns L j))

def Small : Prop :=
  Bound v ((prime v : integers v) ^ ⌊allowance v r full⌋₊) (threshold v r)
    (u.probes v L W raw)

def localTests (a : u.Auxiliary) (disc : Levels v (u.joint v))
    (small : u.Small v L W r full raw) : LocalTests v L W u.family r full raw := by
  let witness := u.intersection v a disc
  let F := witness.choose
  let h := witness.choose_spec
  refine ⟨F, fun ξ cop y hy => (h.2.2 y).mp hy ξ cop, ?_⟩
  have rep (f : ↥F) : ∃ i, u.joint v i = f.val := h.2.1 f.val f.property
  let pick (p : W.G × ↥F) := (p.1, (rep p.2).choose)
  have eq : evaluations L W raw F = u.probes v L W raw ∘ pick := by
    funext p j
    change p.2.val _ = u.joint v (rep p.2).choose _
    rw [(rep p.2).choose_spec]
  rw [eq]
  exact restrict_bound v small pick

end Inequality.Adic.Metrics.Tower
end
