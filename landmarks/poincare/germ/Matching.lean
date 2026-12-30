import Germ

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

theorem paired_near (p : Neck.S2) :
    ∀ᶠ q in 𝓝 (p, Radial.zero), Paired E a s v (paste E a s v q) (Radial.original E a s v q) := by
  have ht : Continuous (fun q : CollarDomain => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  let z : CollarDomain := (p, Radial.zero)
  have high : ∀ᶠ q in 𝓝 z, -(1 / 4 : ℝ) < q.2.val :=
    ht.continuousAt (lt_mem_nhds (show -(1/4 : ℝ) < z.2.val by norm_num [z, Radial.zero]))
  filter_upwards [high] with q h
  rcases le_total 0 q.2.val with hq | hq
  · exact Or.inl ((sides E a s v q).1 hq)
  obtain ⟨r, e, hit⟩ := (sides E a s v q).2 hq
  exact Or.inr ⟨(q.1, r), hit, from_cap E a s v q r (by linarith) e⟩

-- A matching local inverse already prescribes the germ of the explicit paste.
theorem iff_fits : SmoothSeam E a s v ↔ FitsAtSpeed E a s v := by
  refine ⟨fits E a s v, ?_⟩
  intro compatible p
  obtain ⟨k, hk, graph⟩ := compatible (E.capping.attaching (a, s) p)
  have hit : paste E a s v (p, Radial.zero) ∈ k.source := by
    rw [at_core E a s v (p, Radial.zero) le_rfl]
    have same : liftCore E a s v (p, Radial.zero) =
        E.tubes.coreBoundarySphere (a, s) (E.capping.attaching (a, s) p) :=
      Subtype.ext ((on_core E a s v (p, Radial.zero) le_rfl).trans (at_zero E a s v p))
    rw [same]
    exact hk
  have inside : ∀ᶠ q in 𝓝 (p, Radial.zero), paste E a s v q ∈ k.source :=
    (continuous_paste E a s v).continuousAt (k.open_source.mem_nhds hit)
  have equal : ∀ᶠ q in 𝓝 (p, Radial.zero), k (paste E a s v q) = Radial.original E a s v q := by
    filter_upwards [inside, paired_near E a s v p] with q h pair
    exact graph _ h _ pair
  have back : Radial.original E a s v (p, Radial.zero) ∈ k.symm.source := by
    rw [← equal.self_of_nhds]
    exact k.toPartialEquiv.map_source hit
  have sm := k.symm.contMDiffOn_toFun.contMDiffAt (k.symm.open_source.mem_nhds back)
  apply (sm.comp _ ((Radial.regular E a s v).contMDiff _)).congr_of_eventuallyEq
  filter_upwards [inside, equal] with q h eq
  change paste E a s v q = k.symm (Radial.original E a s v q)
  rw [← eq]
  exact (k.toPartialEquiv.left_inv h).symm

theorem fits_unique (w : Speed) (left : FitsAtSpeed E a s v) (right : FitsAtSpeed E a s w) :
    v = w :=
  unique_at E a s v w (Classical.arbitrary Neck.S2) ((iff_fits E a s w).mpr right)
    ((iff_fits E a s v).mpr left _)

theorem incompatible (old : Compatible E a s) : ¬ FitsAtSpeed E a s Radial.unit := by
  intro corrected
  have h := fits_unique E a s Radial.affine Radial.unit (fits_of_compatible E a s old) corrected
  have eq := congrArg Subtype.val h
  norm_num [Radial.affine, Radial.unit] at eq

/-- info: 'Poincare.Germ.fits_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fits_unique

/-- info: 'Poincare.Germ.incompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms incompatible

end Poincare.Germ
