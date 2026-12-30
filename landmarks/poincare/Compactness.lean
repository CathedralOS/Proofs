import Lean.Util.FoldConsts
import DifferentialGeometry.Topology.Homology.Local.Noncompact

-- compactness.py inserts the frozen problem, Reductions.lean and both
-- translated Omega terms here. The two upstream proofs follow below.
-- INSERT INPUTS

namespace Poincare
open CategoryTheory Limits

theorem unique_of_retract {A B : Type*} (f : A → B) (p : B → A)
    (sectionLaw : ∀ b, f (p b) = b) (singleton : Nonempty (Unique A)) :
    Nonempty (Unique B) := by
  obtain ⟨u⟩ := singleton
  refine ⟨⟨⟨f u.default⟩, fun b => ?_⟩⟩
  exact Transported.retract_unique A B B f p u.default (b = ·)
    (fun a test h => congrArg test (u.uniq a) ▸ h)
    (fun x test h => congrArg test (sectionLaw x).symm ▸ h)
    b id rfl

-- Precomposition and postcomposition exhibit both hom sets as retracts.
theorem zero_of_iso {C : Type*} [Category* C] {X Y : C}
    (h : IsZero Y) (e : X ≅ Y) : IsZero X := by
  constructor
  · intro Z
    exact unique_of_retract (fun f => e.hom ≫ f) (fun f => e.inv ≫ f)
      (fun f => by simp) (h.unique_to Z)
  · intro Z
    exact unique_of_retract (fun f => f ≫ e.inv) (fun f => f ≫ e.hom)
      (fun f => by simp) (h.unique_from Z)

#print axioms Transported.retract_unique
#print axioms unique_of_retract
#print axioms zero_of_iso
end Poincare

namespace DifferentialGeometry.Topology
open Metric Module Set unitInterval

-- INSERT SPHERE
end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.Homology.Local
open CategoryTheory Limits
open scoped ContinuousMap
universe u

-- INSERT COMPACTNESS
end DifferentialGeometry.Topology.Homology.Local

namespace Poincare
open scoped ContinuousMap
open DifferentialGeometry.Topology

-- A dimension change must break the correspondence with the frozen target.
theorem target : Problem.Target = MathDB := by
  fail_if_success change Problem.ConjectureFor 2 = MathDB
  rfl

theorem sphere : SimplyConnectedSpace Sphere :=
  sphereViaOmega (k := 3) (by decide)

theorem compact (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Model M]
    (e : M ≃ₕ Sphere) : CompactSpace M :=
  Homology.Local.compactViaOmega (n := 3) (by decide) e

theorem from_topological (topological : Topological.{0}) : Problem.Target :=
  mathDB_of_topological topological compact sphere

theorem from_smooth (smoothing : Smoothing.{0}) (smooth : Smooth.{0}) : Problem.Target :=
  from_topological (topological_of_smooth smoothing smooth)

#print axioms Transported.avoid
#print axioms target
#print axioms sphere
#print axioms compact
#print axioms from_topological
#print axioms from_smooth
end Poincare

-- Check actual proof-body references. Merely importing the translated
-- declarations or invoking the original proofs would lose these edges.
open Lean Poincare DifferentialGeometry.Topology in
run_cmd do
  for (src, dst) in [
      (``unique_of_retract, ``Transported.retract_unique),
      (``zero_of_iso, ``unique_of_retract),
      (``sphereViaOmega, ``Transported.avoid),
      (``Poincare.sphere, ``sphereViaOmega),
      (``Homology.Local.compactViaOmega, ``zero_of_iso),
      (``Poincare.compact, ``Homology.Local.compactViaOmega),
      (``from_topological, ``Poincare.sphere),
      (``from_topological, ``Poincare.compact),
      (``from_smooth, ``from_topological)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"
