import AdjointIndex
import AdeleStar

noncomputable section
namespace Quadratic.Level.Adjoint
open Quadratic.Level.Finite NumberField Matrix
attribute [local instance] adelicStar

variable {m n : Type} [Fintype n]

/-- Coefficient transport carries the entire image bijectively to the new one. -/
theorem card_map {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (A : Matrix m n R) :
    Nat.card (Set.range A.mulVec) = Nat.card (Set.range (A.map e).mulVec) := by
  let image : Set.range A.mulVec → Set.range (A.map e).mulVec := fun z =>
    ⟨e ∘ z.val, by
      obtain ⟨x, hx⟩ := z.property
      exact ⟨e ∘ x, by rw [← hx]; exact funext fun i =>
        (RingHom.map_mulVec e.toRingHom A x i).symm⟩⟩
  apply Nat.card_congr
  apply Equiv.ofBijective image
  constructor
  · intro x y h
    exact Subtype.ext (funext fun i => e.injective (congrArg (fun z => z.val i) h))
  · rintro ⟨_, x, rfl⟩
    let y := e.symm ∘ x
    refine ⟨⟨A *ᵥ y, y, rfl⟩, Subtype.ext ?_⟩
    have back : e ∘ y = x := funext fun i => e.apply_symm_apply (x i)
    exact (show e ∘ (A *ᵥ y) = (A.map e) *ᵥ (e ∘ y) from
      funext (RingHom.map_mulVec e.toRingHom A y)).trans (congrArg _ back)

variable (K : Type) [Field K] [NumberField K]

theorem card_conjugate_transpose [Fintype m] {t : 𝓞 K} (ht : t ≠ 0)
    (e : Residues K t ≃+* Residues K t) (A : Matrix m n (Residues K t)) :
    Nat.card (Set.range A.mulVec) = Nat.card (Set.range (A.transpose.map e).mulVec) :=
  (card_transpose K ht A).trans (card_map e A.transpose)

variable [StarRing K]

def integralConj : integers K →+* integers K where
  toFun x := ⟨star x.val, star_integral K x.property⟩
  map_zero' := Subtype.ext (star_zero (Adeles K))
  map_one' := Subtype.ext (star_one (Adeles K))
  map_mul' x y := Subtype.ext (map_mul (starRingEnd (Adeles K)) x.val y.val)
  map_add' x y := Subtype.ext (star_add x.val y.val)

theorem integralConj_twice : Function.Involutive (integralConj K) :=
  fun x => Subtype.ext (star_star x.val)

variable (N : ℕ)

/-- The principal level is preserved because its generator is rational. -/
theorem preserve_level : RingHom.ker (reduce K N) ≤
    RingHom.ker ((reduce K N).comp (integralConj K)) := by
  have fixed : integralConj K (integer K N) = integer K N := by
    apply Subtype.ext
    change star (diagonal K (N : K)) = diagonal K (N : K)
    rw [star_diagonal, star_natCast]
  intro x hx
  change integralConj K x ∈ RingHom.ker (reduce K N)
  rw [ker_reduce, Ideal.mem_span_singleton] at hx ⊢
  exact fixed ▸ map_dvd (integralConj K) hx

private def descend : Residues K N →+* Residues K N :=
  (reduce K N).liftOfSurjective (reduce_surjective K N)
    ⟨(reduce K N).comp (integralConj K), preserve_level K N⟩

private theorem descend_reduce (x : integers K) :
    descend K N (reduce K N x) = reduce K N (integralConj K x) :=
  RingHom.liftOfSurjective_comp_apply _ (reduce_surjective K N)
    ⟨_, preserve_level K N⟩ x

private theorem descend_twice : Function.Involutive (descend K N) := by
  intro y
  obtain ⟨x, rfl⟩ := reduce_surjective K N y
  rw [descend_reduce, descend_reduce, integralConj_twice K x]

/-- Conjugation descends even at level zero. -/
def starResidues : Residues K N ≃+* Residues K N :=
  RingEquiv.ofBijective (descend K N) (descend_twice K N).bijective

theorem starResidues_twice : Function.Involutive (starResidues K N) :=
  descend_twice K N

theorem starResidues_reduce (x : integers K) :
    starResidues K N (reduce K N x) =
      reduce K N ⟨star x.val, star_integral K x.property⟩ :=
  descend_reduce K N x

end Quadratic.Level.Adjoint
