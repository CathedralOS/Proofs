/-
Adapted from grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/Lib/Adelic/Adeles/Basic.lean, under Apache-2.0 (see LICENSE).
This version works directly with Mathlib's completions and proves preservation
of integral elements for the restricted product.
-/
import FiniteLattice
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum adicCompletion
open UniformSpace UniformSpace.Completion WithZeroTopology

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  (f : K →+* L) {u : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}

def pullPlace (v : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 K) :=
  let _ := f.toAlgebra
  v.under (𝓞 K)

variable (h : pullPlace f w = u)
include h

def atCompletion : u.adicCompletion K →+* w.adicCompletion L :=
  let _ := f.toAlgebra
  have : w.asIdeal.LiesOver u.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩
  (equiv L w).symm.toRingHom.comp
    ((mapRingHom _ (uniformContinuous_algebraMap_liesOver K L u w).continuous).comp
      (equiv K u).toRingHom)

theorem continuous_atCompletion : Continuous (atCompletion f h) :=
  continuous_induced_rng.mpr (continuous_map.comp (by fun_prop))

theorem atCompletion_field (x : K) :
    atCompletion f h (algebraMap K (u.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (f x) := by
  let _ := f.toAlgebra
  have : w.asIdeal.LiesOver u.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩
  let g := algebraMap (WithVal (u.valuation K)) (WithVal (w.valuation L))
  let y := algebraMap K (WithVal (u.valuation K)) x
  have hg : Continuous g := (uniformContinuous_algebraMap_liesOver K L u w).continuous
  change (equiv L w).symm (mapRingHom g hg y) = (equiv L w).symm (g y)
  rw [mapRingHom_coe]

attribute [irreducible] atCompletion

theorem atCompletion_integral {x : u.adicCompletion K} (hx : x ∈ u.adicCompletionIntegers K) :
    atCompletion f h x ∈ w.adicCompletionIntegers L := by
  let _ := f.toAlgebra
  have : w.asIdeal.LiesOver u.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩
  have eqn : Valued.v (atCompletion f h x) = Valued.v x ^ w.asIdeal.ramificationIdx (𝓞 K) := by
    have hu := Valued.continuous_valuation_of_surjective (u.valuedAdicCompletion_surjective K)
    have hw := Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective L)
    refine (denseRange_algebraMap K u).induction_on x
      (isClosed_eq (hw.comp (continuous_atCompletion f h)) (hu.pow _)) ?_
    intro y
    change Valued.v (atCompletion f h (algebraMap K (u.adicCompletion K) y)) =
      Valued.v (algebraMap K (u.adicCompletion K) y) ^ _
    have evalL : Valued.v (algebraMap L (w.adicCompletion L) (f y)) = w.valuation L (f y) :=
      valuedAdicCompletion_eq_valuation' w (f y)
    have evalK : Valued.v (algebraMap K (u.adicCompletion K) y) = u.valuation K y :=
      valuedAdicCompletion_eq_valuation' u y
    rw [atCompletion_field, evalL, evalK]
    exact (valuation_liesOver L u w y).symm
  rw [mem_adicCompletionIntegers, eqn]
  exact pow_le_one₀ zero_le ((mem_adicCompletionIntegers _ _ u).mp hx)

end Quadratic.Level.Finite
