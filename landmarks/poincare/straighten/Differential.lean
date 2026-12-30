import AtlasStraightening

namespace Poincare.Straighten
open Set Topology
open scoped ContDiff Manifold

noncomputable abbrev G : StructureGroupoid Model := contDiffGroupoid ∞ (𝓡 3)

def Regular (f : Model → Model) (x : Model) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ Function.Injective (fderiv ℝ f x)

theorem Regular.comp {f g : Model → Model} {x : Model} (hg : Regular g (f x))
    (hf : Regular f x) : Regular (g ∘ f) x := by
  refine ⟨hg.1.comp x hf.1, ?_⟩
  rw [fderiv_comp x (hg.1.differentiableAt (by simp)) (hf.1.differentiableAt (by simp))]
  exact hg.2.comp hf.2

theorem Regular.congr {f g : Model → Model} {x : Model} (hf : Regular f x)
    (h : g =ᶠ[𝓝 x] f) : Regular g x := by
  refine ⟨hf.1.congr_of_eventuallyEq h, ?_⟩
  rw [h.fderiv_eq]
  exact hf.2

private theorem mem_iff {f : OpenPartialHomeomorph Model Model} :
    f ∈ G ↔ ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target := by
  unfold G
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  have range_eq : range (𝓡 3) = univ := range_id
  change (ContDiffOn ℝ ∞ f (f.source ∩ range (𝓡 3)) ∧
      ContDiffOn ℝ ∞ f.symm (f.target ∩ range (𝓡 3))) ↔ _
  rw [range_eq, inter_univ, inter_univ]

/-- A transition and its inverse are smooth. The chain rule gives a
left inverse of its derivative in the original coordinates. -/
theorem regular_of_mem {f : OpenPartialHomeomorph Model Model}
    (hf : f ∈ G) {x : Model} (hx : x ∈ f.source) : Regular f x := by
  obtain ⟨forward, backward⟩ := mem_iff.mp hf
  have hd := forward.contDiffAt (f.open_source.mem_nhds hx)
  have hi := backward.contDiffAt (f.open_target.mem_nhds (f.map_source hx))
  have hiid : (f.symm ∘ f) =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (f.open_source.mem_nhds hx) (fun _ hy ↦ f.left_inv hy)
  have he := hiid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (hi.differentiableAt (by simp)) (hd.differentiableAt (by simp)),
    fderiv_id] at he
  refine ⟨hd, ?_⟩
  have left : Function.LeftInverse (fderiv ℝ f.symm (f x)) (fderiv ℝ f x) := by
    intro v
    exact DFunLike.congr_fun he v
  exact left.injective

/-- No smoothness of the inverse is supplied. Equal finite dimensions
turn the injective derivative into the equivalence needed for inversion. -/
theorem mem_of_regular {f : OpenPartialHomeomorph Model Model}
    (hf : ∀ x ∈ f.source, Regular f x) : f ∈ G := by
  refine mem_iff.mpr ⟨fun x hx ↦ (hf x hx).1.contDiffWithinAt, ?_⟩
  intro y hy
  obtain ⟨smooth, inj⟩ := hf _ (f.map_target hy)
  let D := fderiv ℝ f (f.symm y)
  have onto : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj
  let e : Model ≃L[ℝ] Model := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr onto)
  have h : HasFDerivAt f (e : Model →L[ℝ] Model) (f.symm y) := by
    unfold e
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (smooth.differentiableAt (by simp)).hasFDerivAt
  exact (f.contDiffAt_symm hy h smooth).contDiffWithinAt

/-- The cube map is a smooth homeomorphism. Its inverse cannot even be
differentiable at the origin, since the forward derivative is zero. -/
theorem cube :
    ∃ e : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ e ∧ HasDerivAt e 0 0 ∧ ¬DifferentiableAt ℝ e.symm 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3
  have mono : StrictMono f := Odd.strictMono_pow (by decide : Odd 3)
  have onto : Function.Surjective f := by
    intro y
    let a := |y| + 1
    obtain ⟨x, hx⟩ := intermediate_value_univ (-a) a (show Continuous f by unfold f; fun_prop)
      (show y ∈ Icc (f (-a)) (f a) by
        dsimp only [f, a]
        constructor <;> nlinarith [abs_nonneg y, le_abs_self y, neg_le_abs y, sq_nonneg |y|,
          mul_nonneg (abs_nonneg y) (sq_nonneg |y|)])
    exact ⟨x, hx⟩
  let e := (mono.orderIsoOfSurjective f onto).toHomeomorph
  have hz : e 0 = 0 := by change (0 : ℝ)^3 = 0; norm_num
  have hd : HasDerivAt e 0 0 := by
    change HasDerivAt (fun x : ℝ ↦ x ^ 3) 0 0
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  refine ⟨e, show ContDiff ℝ ∞ f by unfold f; fun_prop, hd, ?_⟩
  intro hi
  have hi' : DifferentiableAt ℝ e.symm (e 0) := hz.symm ▸ hi
  have hcomp : HasDerivAt (e.symm ∘ e) 0 0 := by
    simpa only [mul_zero] using hi'.hasDerivAt.comp 0 hd
  rw [show (e.symm ∘ e) = id from funext e.symm_apply_apply] at hcomp
  exact zero_ne_one (hcomp.unique (hasDerivAt_id (0 : ℝ)))

end Poincare.Straighten
