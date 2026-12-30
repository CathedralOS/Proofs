import AdeleStar
import InsertLevel

noncomputable section
namespace Quadratic.Level.Finite
open New NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

theorem star_embed (x : E D) : star (embed D x) = embed D (star x) :=
  star_diagonal (E D) x

/-- Every rational integer cuts out a conjugation-stable set of places. -/
theorem reflect_nat {K : Type} [Field K] [StarRing K]
    (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    (m : 𝓞 K) ∈ (reflectPlace v).asIdeal ↔ (m : 𝓞 K) ∈ v.asIdeal := by
  rw [reflect_mem, map_natCast]

theorem star_insert (x : E D) : star (insertAt (n D) x) = insertAt (n D) (star x) := by
  apply FiniteAdeleRing.ext
  intro v
  change conjugate (E D) (insertAt (n D) x) v = _
  rw [conjugate_apply _ _ v _ rfl]
  by_cases h : n D ∈ v.asIdeal
  · rw [atLevel _ _ ((reflect_nat v (level D)).mpr h), atLevel _ _ h]
    exact atCompletion_field (starRingEnd (E D)) (w := v) rfl x
  · rw [away _ _ (mt (reflect_nat v (level D)).mp h), away _ _ h, map_one]

/-- The level-supported scalar has adelic norm one. -/
theorem scalar_unitary (z : fractions D) :
    (localScalar D z).val * star (localScalar D z).val = 1 := by
  change insertAt (n D) z.val.val * star (insertAt (n D) z.val.val) = 1
  rw [star_insert, ← map_mul, globalNorm z, map_one]

end Quadratic.Level.Finite
