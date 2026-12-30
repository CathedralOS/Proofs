import Transition

namespace Poincare.Patches
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (x : State E)

-- Compose a patch transition with the given smooth manifold charts.
theorem in_coordinates {P R : Stage.{u}}
    {e : OpenPartialHomeomorph (stage E x) P.Carrier}
    {k : OpenPartialHomeomorph (stage E x) R.Carrier}
    (h : Compatible E x e k) (p : P.Carrier) (q : R.Carrier) :
    let a := (e.trans (chartAt Model p)).symm.trans (k.trans (chartAt Model q))
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ a a.source := by
  intro a z hz
  let b := (chartAt Model p).symm z
  have d₁ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt Model p).symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz.1.1
  have hb : b ∈ (e.symm.trans k).source := ⟨hz.1.2, hz.2.1⟩
  have d₂ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e.symm.trans k) b :=
    (h b hb).contMDiffAt ((e.symm.trans k).open_source.mem_nhds hb)
  have d₃ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (chartAt Model q) ((e.symm.trans k) b) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hz.2.2
  exact (d₃.comp z (d₂.comp z d₁)).contMDiffWithinAt

def charts {P : Stage.{u}} (i : C(P.Carrier, Ambient E)) :
    Set (OpenPartialHomeomorph (stage E x) Model) :=
  {c | ∃ e : OpenPartialHomeomorph (stage E x) P.Carrier,
    Fits E x i e ∧ ∃ p, e.trans (chartAt Model p) = c}

noncomputable def basic := charts E x (src E) ∪ charts E x (dst E)

theorem exists_chart (hx : Good E x) (p : stage E x) :
    ∃ c ∈ basic E x, p ∈ c.source := by
  rcases covers E x hx p.property with h | h
  · obtain ⟨e, hp, fit⟩ := patch E x _ (src_emb E) _ (open_outside E x _)
      (left_mem E x) (left_range E x) p h
    exact ⟨_, Or.inl ⟨e, fit, e p, rfl⟩, hp, mem_chart_source Model _⟩
  · obtain ⟨e, hp, fit⟩ := patch E x _ (dst_emb E) _ (open_outside E x _)
      (right_mem E x) (right_range E x) p h
    exact ⟨_, Or.inr ⟨e, fit, e p, rfl⟩, hp, mem_chart_source Model _⟩

@[instance_reducible] noncomputable def atlas (hx : Good E x) : ChartedSpace Model (stage E x) where
  atlas := basic E x
  chartAt p := (exists_chart E x hx p).choose
  chart_mem_atlas p := (exists_chart E x hx p).choose_spec.1
  mem_chart_source p := (exists_chart E x hx p).choose_spec.2

theorem coordinates {c d} (hc : c ∈ basic E x) (hd : d ∈ basic E x) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (c.symm.trans d) (c.symm.trans d).source := by
  rcases hc with ⟨e, he, p, rfl⟩ | ⟨e, he, p, rfl⟩ <;>
    rcases hd with ⟨k, hk, q, rfl⟩ | ⟨k, hk, q, rfl⟩
  · exact in_coordinates E x (same_side E x (src_emb E).injective he hk) p q
  · exact in_coordinates E x (across E x he hk).1 p q
  · exact in_coordinates E x (across E x hk he).2 p q
  · exact in_coordinates E x (same_side E x (dst_emb E).injective he hk) p q

theorem smooth (hx : Good E x) :
    let _ := atlas E x hx
    IsManifold (𝓡 3) ∞ (stage E x) := by
  let _ := atlas E x hx
  refine { compatible := ?_ }
  intro c d hc hd
  have m := (c.symm.trans d).mem_maximalAtlas_of_contMDiffOn
    (coordinates E x hc hd) (coordinates E x hd hc)
  have h := (contDiffGroupoid ∞ (𝓡 3)).compatible_of_mem_maximalAtlas
    (contDiffGroupoid ∞ (𝓡 3)).id_mem_maximalAtlas m
  simpa only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] using h

end Poincare.Patches
