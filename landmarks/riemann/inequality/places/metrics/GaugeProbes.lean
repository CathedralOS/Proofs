import TwistedMetric
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset
open scoped Matrix ComplexOrder

variable {s t k : ℕ}

open Filter Topology
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

namespace Gauge

private theorem sum_lt {K : Type} [NormedField K] [IsUltrametricDist K]
    (x : Fin k → K) {b : ℝ} (pos : 0 < b) (small : ∀ i, ‖x i‖ < b) :
    ‖∑ i, x i‖ < b := by
  suffices ∀ s : Finset (Fin k), ‖∑ i ∈ s, x i‖ < b from this univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using pos
  | @insert i s h ih =>
    rw [sum_insert h]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (small i) ih)

/-- A strict contraction perturbs the identity without changing any
    positive supremum bound. Works in dimension zero as well. -/
theorem perturb {K : Type} [NormedField K] [IsUltrametricDist K]
    (E : Matrix (Fin k) (Fin k) K) (small : ∀ i j, ‖E i j‖ < 1)
    (x : Fin k → K) {b : ℝ} (pos : 0 < b) :
    (∀ i, ‖(x + E *ᵥ x) i‖ ≤ b) ↔ ∀ i, ‖x i‖ ≤ b := by
  have contract (i) {r : ℝ} (hr : 0 < r) (bound : ∀ j, ‖x j‖ ≤ r) :
      ‖(E *ᵥ x) i‖ < r := by
    change ‖∑ j, E i j * x j‖ < r
    apply sum_lt (fun j => E i j * x j) hr
    intro j
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (bound j) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hr (small i j))
  constructor
  · intro h i
    by_contra! bad
    obtain ⟨m, _, best⟩ := exists_max_image univ (fun j => ‖x j‖) ⟨i, mem_univ _⟩
    have large := bad.trans_le (best i (mem_univ _))
    have lt := contract m (pos.trans large) fun j => best j (mem_univ _)
    have ne : ‖-((E *ᵥ x) m)‖ < ‖x m‖ := by rw [norm_neg]; exact lt
    have contradiction := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((h m).trans_lt large) ne)
    simp only [Pi.add_apply, add_neg_cancel_right, lt_self_iff_false] at contradiction
  · intro h i
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i) (contract i pos h).le)

/-- A perturbation of norm exactly one can kill a nonzero coordinate. -/
theorem bad_weak {K : Type} [NormedField K] :
    ‖(-1 : K)‖ ≤ 1 ∧ ‖(1 : K) + (-1) * 1‖ ≤ 1 / 2 ∧ ¬ ‖(1 : K)‖ ≤ 1 / 2 := by
  norm_num

private theorem near_entries {K L : Type} [NormedField K] {f : L → K}
    (dense : DenseRange f) (x : K) (w : Fin k → K) :
    ∃ c, ∀ j, ‖(f c - x) * w j‖ < 1 := by
  have h : ∀ᶠ z in 𝓝 x, ∀ j, ‖(z - x) * w j‖ < 1 := by
    apply eventually_all.mpr
    intro j
    have cont : Continuous (fun z => ‖(z - x) * w j‖) :=
      ((continuous_id.sub continuous_const).mul continuous_const).norm
    exact (isOpen_lt cont (continuous_const (y := (1 : ℝ)))).mem_nhds (by simp)
  exact dense.mem_nhds (s := {z | ∀ j, ‖(z - x) * w j‖ < 1}) h

variable {r : Rows k} (g : Gauge r) (v : Place)

/-- Approximate each coefficient tightly enough in the finitely many
    directions specified by the inverse matrix. -/
theorem approximate :
    ∃ M : Matrix (Fin k) (Fin k) ℂ,
      ∀ i j, ‖((M.map (embed v) - g.act v) * g.undo v) i j‖ < 1 := by
  have entry (i l : Fin k) : ∃ z : ℂ,
      ∀ j, ‖(embed v z - g.act v i l) * g.undo v l j‖ < 1 := by
    have dense : DenseRange ((↑) : PadicAlgCl v.below → ℂ_[v.below]) :=
      UniformSpace.Completion.denseRange_coe
    obtain ⟨z, hz⟩ := near_entries dense (g.act v i l) (fun j => g.undo v l j)
    refine ⟨v.iso.symm z, ?_⟩
    change ∀ j, ‖((↑(v.iso (v.iso.symm z)) : ℂ_[v.below]) - g.act v i l) * g.undo v l j‖ < 1
    rw [RingEquiv.apply_symm_apply]
    exact hz
  choose m hm using entry
  refine ⟨Matrix.of m, fun i j => ?_⟩
  rw [Matrix.mul_apply]
  apply sum_lt _ zero_lt_one
  exact fun l => hm i l j

def approximation : Matrix (Fin k) (Fin k) ℂ := (g.approximate v).choose

theorem approximation_iff (x : Vec k) {b : ℝ} (pos : 0 < b) :
    (∀ i, value v ((g.approximation v *ᵥ x) i) ≤ b) ↔
      ∀ i, ‖g.localValue v x i‖ ≤ b := by
  let M := (g.approximation v).map (embed v)
  let E := (M - g.act v) * g.undo v
  have h := perturb E (g.approximate v).choose_spec (g.localValue v x) pos
  have eq : g.localValue v x + E *ᵥ g.localValue v x = M *ᵥ (embed v ∘ x) := by
    unfold E localValue
    rw [mulVec_mulVec, Matrix.mul_assoc, g.cancel, Matrix.mul_one, Matrix.sub_mulVec]
    abel
  rw [eq] at h
  refine Iff.trans (forall_congr' fun i => ?_) h
  change value v _ ≤ b ↔ ‖((g.approximation v).map (embed v) *ᵥ _) i‖ ≤ b
  rw [← RingHom.map_mulVec]
  let z := (g.approximation v *ᵥ x) i
  change ‖v.iso z‖ ≤ b ↔ ‖(↑(v.iso z) : ℂ_[v.below])‖ ≤ b
  rw [PadicComplex.norm_extends]

end Gauge

namespace Tower
variable (u : Tower t) (v : Place) (ξ : u.Twist)

/-- One genuine complex linear functional per target coordinate, even
    though the original gauge can have completed p-adic coefficients. -/
def probe (i : Fin (u.k ξ)) : Vec t →ₗ[ℂ] ℂ :=
  (LinearMap.proj i).comp
    (((u.gauge ξ).approximation v).mulVecLin.comp (u.eval ξ).lift.mulVecLin)

theorem probe_bound (y : Vec t) {b : ℝ} (pos : 0 < b) :
    (∀ i, value v (u.probe v ξ i y) ≤ b) ↔
      ∀ i, ‖(u.gauge ξ).localValue v ((u.eval ξ).lift *ᵥ y) i‖ ≤ b :=
  (u.gauge ξ).approximation_iff v ((u.eval ξ).lift *ᵥ y) pos

theorem probe_iff (y : Vec t) :
    (∀ i, value v (u.probe v ξ i y) ≤ 1) ↔ y ∈ u.family.atTwist v ξ :=
  u.probe_bound v ξ y zero_lt_one

theorem probe_separates (y : Vec t) (h : ∀ i, u.probe v ξ i y = 0) : y = 0 := by
  let x := (u.eval ξ).lift *ᵥ y
  have zero : (u.gauge ξ).localValue v x = 0 := by
    funext i
    by_contra bad
    have pos : 0 < ‖(u.gauge ξ).localValue v x i‖ := norm_pos_iff.mpr bad
    exact (half_lt_self pos).not_ge ((u.probe_bound v ξ y (half_pos pos)).mp
      (fun j => by rw [h, map_zero]; exact (half_pos pos).le) i)
  have eq := congrArg (fun z => (u.gauge ξ).undo v *ᵥ z) zero
  change (u.gauge ξ).undo v *ᵥ (u.gauge ξ).act v *ᵥ (embed v ∘ x) =
    (u.gauge ξ).undo v *ᵥ 0 at eq
  rw [mulVec_mulVec, Gauge.cancel, one_mulVec, mulVec_zero] at eq
  apply (u.eval ξ).separate
  rw [mulVec_zero]
  exact funext fun i => (embed v).injective ((congrFun eq i).trans (map_zero (embed v)).symm)

end Tower

open Lean
run_cmd do
  for n in [``Tower.probe_iff, ``Tower.probe_separates, ``Gauge.bad_weak] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n} in {axioms}"
  logInfo "Verified exact sup bounds, integrality and separation by local probes"

end Inequality.Adic.Metrics
end
