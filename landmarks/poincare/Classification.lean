-- classification.py supplies the transported action proof and pinned chart definitions.
-- INSERT ACTION

namespace DifferentialGeometry.Topology
open scoped ContinuousMap
open Metric
-- INSERT UPSTREAM
end DifferentialGeometry.Topology

namespace Poincare
open scoped Manifold ContDiff ContinuousMap
open DifferentialGeometry.Topology Metric
universe u

theorem same_action {G H X : Type*} [Group G] [Group H] [MulAction G X]
    (φ : G →* H) (fixed : ∀ a : G, ∀ y : X, φ a = 1 → a • y = y)
    (g h : G) (x : X) (agree : φ g = φ h) : g • x = h • x :=
  Transported.action_descends G H X φ (· / ·) (· / ·) 1 Eq
    (fun _ _ _ => Eq.trans) (map_div φ) (fun _ _ c => congrArg (· / c)) div_self'
    (· • ·) Eq (fun _ _ _ => Eq.trans)
    (fun a b y => by rw [div_eq_mul_inv, mul_smul, inv_smul_smul])
    fixed g h x agree

-- The kernel hypothesis is necessary, even for a two-point action.
example : ¬ ∀ (g h : Multiplicative (ZMod 2)) (x : Multiplicative (ZMod 2)),
    (1 : Multiplicative (ZMod 2) →* Unit) g =
      (1 : Multiplicative (ZMod 2) →* Unit) h → g • x = h • x := by
  intro h
  have bad := h 1 (Multiplicative.ofAdd 1) 1 rfl
  exact (by decide : (1 : Multiplicative (ZMod 2)) • (1 : Multiplicative (ZMod 2)) ≠
    Multiplicative.ofAdd (1 : ZMod 2) • (1 : Multiplicative (ZMod 2))) bad

def Detected (B H : Type*) [TopologicalSpace B] [Group H] : Prop :=
  ∀ b : B, ∃ φ : FundamentalGroup B b →* H, Function.Injective φ

variable {B H E : Type*} [TopologicalSpace B] [Group H] [Subsingleton H]

-- Join two points in the same fiber. Their path projects to a loop.
-- Its action on the fiber agrees with that of the constant loop.
theorem injective_cover [TopologicalSpace E] [PathConnectedSpace E]
    {p : E → B} (hp : IsCoveringMap p) (detect : Detected B H) : Function.Injective p := by
  intro x y hxy
  let γ : Path x y := PathConnectedSpace.somePath x y
  let δ : Path (p x) (p x) := (γ.map hp.continuous).cast rfl hxy
  let g := FundamentalGroup.fromPath (.mk δ)
  let := hp.fundamentalGroupMulAction (p x)
  let start : p ⁻¹' {p x} := ⟨x, rfl⟩
  have finish : (g • start).val = y :=
    (hp.monodromy_eq_apply_one (γ := δ) (Γ := γ.toContinuousMap) rfl γ.source).trans γ.target
  obtain ⟨φ, hφ⟩ := detect (p x)
  have fixed : ∀ a : FundamentalGroup B (p x), ∀ z : p ⁻¹' {p x}, φ a = 1 → a • z = z := by
    intro a z ha
    rw [hφ (ha.trans (map_one φ).symm), one_smul]
  have rigid := same_action φ fixed g 1 start (Subsingleton.elim _ _)
  rw [one_smul] at rigid
  exact (congrArg Subtype.val rigid.symm).trans finish

theorem not_product (detect : Detected B H) (e : B ≃ₜ SphereTwoTimesCircle) : False := by
  let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let circle := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).trans circleSphereOneHomeomorph
  let i : C(AddCircle (1 : ℝ), B) := ⟨fun x => e.symm (y, circle x), by fun_prop⟩
  let r : C(B, AddCircle (1 : ℝ)) := ⟨fun x => circle.symm (e x).2, by fun_prop⟩
  have left : Function.LeftInverse r i := by intro x; simp [i, r]
  obtain ⟨φ, hφ⟩ := detect (i 0)
  have inj := hφ.comp (fundamentalGroup_mapOfEq_leftInverse i r left 0).injective
  let k := AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))
  have hz : Multiplicative.ofAdd (0 : ℤ) = Multiplicative.ofAdd 1 :=
    k.symm.injective (inj (Subsingleton.elim _ _))
  exact Int.zero_ne_one (Multiplicative.ofAdd.injective hz)

theorem sphere_of_local_diffeomorph [T2Space B] [ConnectedSpace B] [ChartedSpace Model B]
    (detect : Detected B H) {p : Sphere → B} (hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) :
    Nonempty (B ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere) := by
  have : SimplyConnectedSpace Sphere :=
    simplyConnectedSpace_sphere_of_two_le (k := 3) (by decide)
  have hc : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.mp hd.isLocalHomeomorph
  have clopen : IsClopen (Set.range p) := ⟨(isCompact_range hc.continuous).isClosed, hd.isOpen_range⟩
  have surj := Set.range_eq_univ.mp (clopen.eq_univ (Set.range_nonempty p))
  exact ⟨(hd.diffeomorphOfBijective ⟨injective_cover hc detect, surj⟩).symm⟩

#print axioms Transported.quotient_one
#print axioms Transported.action_descends
#print axioms same_action
#print axioms injective_cover
#print axioms not_product
#print axioms sphere_of_local_diffeomorph

-- A label can carry extra data, including orientation. Only the underlying
-- connected Hausdorff charted space is needed in the classification argument.
structure Piece where
  Carrier : Type u
  [topology : TopologicalSpace Carrier]
  [charted : ChartedSpace Model Carrier]
  [hausdorff : T2Space Carrier]
  [connected : ConnectedSpace Carrier]

attribute [instance] Piece.topology Piece.charted Piece.hausdorff Piece.connected

def HasSphereDiffeomorph (F : Piece) : Prop := Nonempty (F.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere)

def Standard (F : Piece) : Prop :=
  (∃ p : Sphere → F.Carrier, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) ∨
    Nonempty (F.Carrier ≃ₜ SphereTwoTimesCircle)

theorem recognize {F : Piece} (model : Standard F) (detect : Detected F.Carrier H) : HasSphereDiffeomorph F := by
  unfold Standard at model
  rcases model with ⟨_, hd⟩ | hprod
  · exact sphere_of_local_diffeomorph detect hd
  · exact (not_product detect hprod.some).elim

structure Sums where
  Label : Type (u + 1)
  piece : Label → Piece.{u}
  empty : Label
  glue : Label → Label → Label

namespace Sums
variable (S : Sums.{u})

def total : List S.Label → S.Label
  | [] => S.empty
  | [a] => a
  | a :: b :: tail => S.glue a (total (b :: tail))

def VanKampen : Prop :=
  ∀ (L : List S.Label) (x : (i : Fin L.length) → (S.piece (L.get i)).Carrier)
    (y : (S.piece (S.total L)).Carrier),
    Nonempty (FundamentalGroup (S.piece (S.total L)).Carrier y ≃*
      Monoid.CoprodI (fun i : Fin L.length => FundamentalGroup (S.piece (L.get i)).Carrier (x i)))

def SphereLaws : Prop :=
  HasSphereDiffeomorph (S.piece S.empty) ∧
  ∀ a b, HasSphereDiffeomorph (S.piece a) → HasSphereDiffeomorph (S.piece b) → HasSphereDiffeomorph (S.piece (S.glue a b))

def BinaryVanKampen : Prop :=
  ∀ a b (x : (S.piece a).Carrier) (y : (S.piece b).Carrier)
    (z : (S.piece (S.glue a b)).Carrier),
    Nonempty (FundamentalGroup _ z ≃* Monoid.Coprod (FundamentalGroup _ x) (FundamentalGroup _ y))

theorem finite_of_binary (vk : S.BinaryVanKampen) (laws : S.SphereLaws) : S.VanKampen := by
  intro L
  induction L with
  | nil =>
    intro x y
    obtain ⟨d⟩ := laws.1
    have : SimplyConnectedSpace Sphere := simplyConnectedSpace_sphere_of_two_le (k := 3) (by decide)
    have : SimplyConnectedSpace (S.piece (S.total [])).Carrier :=
      d.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
    let G := fun i : Fin ([] : List S.Label).length =>
      FundamentalGroup (S.piece (([] : List S.Label).get i)).Carrier (x i)
    have : Subsingleton (Monoid.CoprodI G) :=
      (coprodI_subsingleton_iff G).mpr fun i => Fin.elim0 i
    let : Unique (Monoid.CoprodI G) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
    let : Unique (FundamentalGroup _ y) := ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
    exact ⟨MulEquiv.ofUnique⟩
  | cons a L ih =>
    cases L with
    | nil =>
      intro x y
      let : LocallyPathConnectedSpace (S.piece (S.total [a])).Carrier :=
        ChartedSpace.locallyPathConnectedSpace Model (S.piece (S.total [a])).Carrier
      let : PathConnectedSpace (S.piece (S.total [a])).Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
      let G := fun i : Fin [a].length =>
        FundamentalGroup (S.piece ([a].get i)).Carrier (x i)
      exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y (x 0)).trans
        (coprodIFinOneEquiv (H := G)).symm⟩
    | cons b L =>
      intro x y
      let q := Classical.arbitrary (S.piece (S.total (b :: L))).Carrier
      obtain ⟨head⟩ := vk a (S.total (b :: L)) (x 0) q y
      obtain ⟨tail⟩ := ih (fun i => x i.succ) q
      let G := fun i : Fin (a :: b :: L).length =>
        FundamentalGroup (S.piece ((a :: b :: L).get i)).Carrier (x i)
      exact ⟨head.trans (((MulEquiv.refl _).coprodCongr tail).trans
        (coprodIFinConsEquivCoprod (n := (b :: L).length) G).symm)⟩

def Reconstruction : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace Model M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M],
    ∃ L : List S.Label, (∀ a ∈ L, Standard (S.piece a)) ∧
      Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ (S.piece (S.total L)).Carrier)

-- A free-product summand embeds at any requested basepoint.
theorem summand (vk : S.VanKampen) (L : List S.Label)
    (y : (S.piece (S.total L)).Carrier) (i : Fin L.length) :
    Detected (S.piece (L.get i)).Carrier (FundamentalGroup (S.piece (S.total L)).Carrier y) := by
  classical
  intro b
  let base : (j : Fin L.length) → (S.piece (L.get j)).Carrier :=
    fun j => Classical.arbitrary _
  let x := Function.update base i b
  obtain ⟨e⟩ := vk L x y
  have hx : x i = b := Function.update_self i b base
  rw [← hx]
  let G := fun j : Fin L.length => FundamentalGroup (S.piece (L.get j)).Carrier (x j)
  exact ⟨e.symm.toMonoidHom.comp (Monoid.CoprodI.of (M := G) (i := i)),
    e.symm.injective.comp (Monoid.CoprodI.of_injective i)⟩

theorem sphere_total (laws : S.SphereLaws) (L : List S.Label)
    (h : ∀ a ∈ L, HasSphereDiffeomorph (S.piece a)) : HasSphereDiffeomorph (S.piece (S.total L)) := by
  induction L with
  | nil => exact laws.1
  | cons a L ih =>
    cases L with
    | nil => exact h a (by simp)
    | cons b L =>
      exact laws.2 a (S.total (b :: L)) (h a (by simp))
        (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

theorem classify (vk : S.VanKampen) (laws : S.SphereLaws) (rebuild : S.Reconstruction) :
    Smooth.{u} := by
  intro M _ _ _ _ _ _ _
  obtain ⟨L, standard, ⟨e⟩⟩ := rebuild M
  let y := e (Classical.arbitrary M)
  have : SimplyConnectedSpace (S.piece (S.total L)).Carrier :=
    e.symm.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have all : ∀ a ∈ L, HasSphereDiffeomorph (S.piece a) := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact recognize (standard _ ha) (S.summand vk L y i)
  obtain ⟨d⟩ := S.sphere_total laws L all
  exact ⟨e.trans d⟩

theorem smooth_of_binary (vk : S.BinaryVanKampen) (laws : S.SphereLaws) (rebuild : S.Reconstruction) :
    Smooth.{u} :=
  S.classify (S.finite_of_binary vk laws) laws rebuild

#print axioms smooth_of_binary
#print axioms summand
#print axioms classify
end Sums
end Poincare


open Lean Poincare in
run_cmd do
  for (src, dst) in [
      (``same_action, ``Transported.action_descends),
      (``Transported.action_descends, ``Transported.quotient_one),
      (``injective_cover, ``same_action),
      (``sphere_of_local_diffeomorph, ``injective_cover),
      (``recognize, ``sphere_of_local_diffeomorph), (``recognize, ``not_product),
      (``Sums.summand, ``Monoid.CoprodI.of_injective),
      (``Sums.classify, ``Sums.summand), (``Sums.classify, ``recognize),
      (``Sums.classify, ``Sums.sphere_total),
      (``Sums.smooth_of_binary, ``Sums.finite_of_binary),
      (``Sums.smooth_of_binary, ``Sums.classify)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"
-- FULL RECONSTRUCTION
namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_reconstruction (S : Sums.{0})
    (vk : S.BinaryVanKampen) (laws : S.SphereLaws) (rebuild : S.Reconstruction)
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_PLManifold approximation model (S.smooth_of_binary vk laws rebuild)

#print axioms from_reconstruction

open Lean in
run_cmd do
  let some body := (← getConstInfo ``from_reconstruction).value? (allowOpaque := true)
    | throwError "Missing reconstruction proof"
  for dst in [``from_PLManifold, ``Sums.smooth_of_binary] do
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Reconstruction no longer uses {dst}"
end Poincare
