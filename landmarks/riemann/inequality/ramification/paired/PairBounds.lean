import PairTests
import JointProbes
import SupportedMatrices

namespace Inequality.Adic.Metrics.Tower.Auxiliary
open Divisibility Divisibility.Minors Divisibility.Colength Module Finset

variable {s t : ℕ} {u : Tower t} (a : u.Auxiliary) (v : Place)
    (L : AddSubgroup (Vec s)) [Module.Finite ℤ L] [Module.Free ℤ L]
    (W : System s t) (r : Rates) (full : ℕ) (raw : W.G → Vec s →ₗ[ℂ] Vec t)

/-- Every selected row is one of the admissible joint rows. No
    discreteness condition on the omitted determinants is used. -/
theorem restrict (h : u.Small v L W r full raw) : a.pairBound v L W r full raw := by
  classical
  have rep (f : ↥(a.pairRows v)) : ∃ i, u.joint v i = f.val := by
    rcases mem_union.mp f.property with left | right
    · obtain ⟨i, _, e⟩ := mem_image.mp left
      exact ⟨⟨⟨_, a.allowed v⟩, i⟩, e⟩
    · obtain ⟨i, _, e⟩ := mem_image.mp right
      exact ⟨⟨⟨_, a.allowed (conjugate v)⟩, i⟩, e⟩
  let pick (p : W.G × ↥(a.pairRows v)) := (p.1, (rep p.2).choose)
  have eq : evaluations L W raw (a.pairRows v) = u.probes v L W raw ∘ pick := by
    funext p j
    change p.2.val _ = u.joint v (rep p.2).choose _
    rw [(rep p.2).choose_spec]
  unfold pairBound
  rw [eq]
  exact restrict_bound v h pick

/-- Outside the support, clearance puts the image of every basis
    vector in both lattices. Use exactly the same identity matrix. -/
theorem at_unit [Finite W.G] (h : Away L W u.family r raw)
    (hv : prime v ∉ r.support) : a.pairBound v L W r full raw := by
  let d := identityCertificate (full := full) h v hv
  have eq : (prime v : ℝ) ^ (r.error (prime v) - r.gain (prime v)) = 1 := by
    rw [sub_eq_zero.mp (r.outside (prime v) v.below.property hv), sub_self, Real.rpow_zero]
  refine (feasible v r full _).mp ⟨d.j, d.small, d.A, d.cost, fun p i => ?_⟩
  let y := raw p.1 (∑ k, (d.A i k : ℂ) • columns L k)
  have all (ξ) (cop : (prime v).Coprime (u.level ξ)) : y ∈ u.family.atTwist v ξ :=
    d.detect ξ cop y (fun φ hp => (d.rows i p.1 ξ cop φ hp).trans_eq eq)
  have good := (a.membership v y).mpr
    ⟨all _ (a.allowed v), all _ (a.allowed (conjugate v))⟩ p.2.val p.2.property
  unfold y at good
  simp only [map_sum, map_smul, smul_eq_mul] at good
  exact good.trans_eq eq.symm

end Inequality.Adic.Metrics.Tower.Auxiliary
