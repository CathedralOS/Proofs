import Chart

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {U X Y L R : Type*} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace L] [TopologicalSpace R] [ChartedSpace Model U] [ChartedSpace Model X]
    [ChartedSpace Model Y] [ChartedSpace Model L] [ChartedSpace Model R]

-- Intersect the source chart with an open set where the image lands
-- in the chosen target patch.
noncomputable def narrow (k : PartialDiffeomorph (𝓡 3) (𝓡 3) U Y ∞)
    (V : Set U) (h : IsOpen V) : PartialDiffeomorph (𝓡 3) (𝓡 3) U Y ∞ where
  __ := k.toOpenPartialHomeomorph.restrOpen V h
  contMDiffOn_toFun := k.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := k.contMDiffOn_invFun.mono inter_subset_left

theorem agree {f : U → X} {g : U → Y} (p : U)
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f p) (hg : Continuous g)
    (l : PartialDiffeomorph (𝓡 3) (𝓡 3) X L ∞)
    (r : PartialDiffeomorph (𝓡 3) (𝓡 3) Y R ∞)
    (k : PartialDiffeomorph (𝓡 3) (𝓡 3) L R ∞)
    (hl : f p ∈ l.source) (hr : g p ∈ r.source) (hk : l (f p) ∈ k.source)
    (match_on : ∀ q, f q ∈ l.source → g q ∈ r.source → l (f q) ∈ k.source →
      k (l (f q)) = r (g q)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g p := by
  obtain ⟨e, hp, h⟩ := hf
  have hx : ∀ q ∈ e.source, e q = f q := fun _ hq => (h hq).symm
  have hit : p ∈ (e.trans l).source := ⟨hp, show e p ∈ l.source by rwa [hx p hp]⟩
  have hit' : p ∈ ((e.trans l).trans k).source :=
    ⟨hit, show l (e p) ∈ k.source by rwa [hx p hp]⟩
  let d := ((e.trans l).trans k).trans r.symm
  have start : p ∈ d.source := by
    refine ⟨hit', show k (l (e p)) ∈ r.target from ?_⟩
    rw [hx p hp, match_on p hl hr hk]
    exact r.toPartialEquiv.map_source hr
  refine ⟨narrow d _ (r.open_source.preimage hg), ⟨start, hr⟩, ?_⟩
  intro q hq
  have eq := hx q hq.1.1.1.1
  have a : f q ∈ l.source := eq ▸ (show e q ∈ l.source from hq.1.1.1.2)
  have b : l (f q) ∈ k.source := eq ▸ (show l (e q) ∈ k.source from hq.1.1.2)
  change g q = r.symm (k (l (e q)))
  rw [eq, match_on q a hq.2 b]
  exact (r.toPartialEquiv.left_inv hq.2).symm

end Poincare.Flanks
