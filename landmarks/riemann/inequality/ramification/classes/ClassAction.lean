import ClassReps

noncomputable section
namespace Inequality.Ramification

variable {H Z G : Type} [Group H] [Group Z] [CommGroup G] {L : Levels H}

/-- Scalars act at the larger level. Their reduction to G is
    surjective, with kernel exactly the scalars in the smaller level. -/
structure Reduction (L : Levels H) (Z G : Type) [Group Z] [CommGroup G] where
  scalar : Z →* H
  inside : ∀ z, scalar z ∈ L.chosen
  commute : ∀ z (k : L.level), Commute k.val (scalar z)
  reduce : Z →* G
  onto : Function.Surjective reduce
  kernel : ∀ z, reduce z = 1 ↔ scalar z ∈ L.level

namespace Reduction
variable (R : Reduction L Z G)

def lift (u : G) : Z := (R.onto u).choose

@[simp] theorem section_eq (u : G) : R.reduce (R.lift u) = u :=
  (R.onto u).choose_spec

theorem same_residue (a b : Z) :
    R.reduce a = R.reduce b ↔ ∃ k : L.level, R.scalar b = R.scalar a * k.val := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, R.kernel, map_mul, map_inv]
  constructor
  · intro h
    exact ⟨⟨_, h⟩, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨k, eq⟩
    rw [eq, inv_mul_cancel_left]
    exact k.property

/-- Translate any representative of a double coset. -/
def shift (u : G) (c : L.Points) : L.Points :=
  L.point (c.out * R.scalar (R.lift u))

theorem shift_point (u : G) (g : H) :
    R.shift u (L.point g) = L.point (g * R.scalar (R.lift u)) := by
  obtain ⟨k, eq⟩ := L.factor g
  apply DoubleCoset.eq.mpr
  refine ⟨_, (L.multiplier g).property, _, k.property, ?_⟩
  calc
    _ = ((L.multiplier g).val * (L.point g).out * k.val) * R.scalar (R.lift u) :=
      congrArg (· * R.scalar (R.lift u)) eq
    _ = _ := by simp only [mul_assoc, (R.commute (R.lift u) k).eq]

theorem shift_reduce (z : Z) (g : H) :
    R.shift (R.reduce z) (L.point g) = L.point (g * R.scalar z) := by
  obtain ⟨k, eq⟩ := (R.same_residue (R.lift (R.reduce z)) z).mp (R.section_eq _)
  rw [R.shift_point, eq, ← mul_assoc, Levels.point, Levels.point, DoubleCoset.mk_mul_mem]

abbrev action : MulAction G L.Points where
  smul := R.shift
  one_smul c := by
    change R.shift 1 c = c
    simpa using R.shift_reduce 1 c.out
  mul_smul u v c := by
    change R.shift (u * v) c = R.shift u (R.shift v c)
    have h := R.shift_reduce (R.lift v * R.lift u) c.out
    rw [map_mul, R.section_eq, R.section_eq, mul_comm, L.point_out, map_mul, ← mul_assoc] at h
    rw [h]
    exact (R.shift_point u (c.out * R.scalar (R.lift v))).symm

theorem free (c : L.Points) : Function.Injective (fun u => R.shift u c) := by
  intro u v eq
  obtain ⟨a, ha, k, hk, move⟩ := DoubleCoset.eq.mp eq
  have fixed : (⟨a, ha⟩ : L.rational) = 1 := by
    apply L.unique c.out _ _ (L.chosen.mul_mem (R.inside (R.lift u)) (L.small hk))
      (R.inside (R.lift v))
    simpa [mul_assoc] using move.symm
  have id : a = 1 := congrArg Subtype.val fixed
  rw [id, one_mul, mul_assoc] at move
  have same := (R.same_residue (R.lift u) (R.lift v)).mpr ⟨⟨k, hk⟩, mul_left_cancel move⟩
  simpa using same

end Reduction
end Inequality.Ramification
end
