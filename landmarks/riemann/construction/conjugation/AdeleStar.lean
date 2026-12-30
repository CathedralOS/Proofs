import PlaceMap

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum

variable {K : Type} [Field K] [StarRing K]

/-- Reflect the prime as well as the point in its completion. -/
abbrev reflectPlace := pullPlace (starRingEnd K)

theorem reflect_mem (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    x ∈ (reflectPlace v).asIdeal ↔ RingOfIntegers.mapRingHom (starRingEnd K) x ∈ v.asIdeal :=
  Iff.rfl

theorem reflect_twice : Function.Involutive (reflectPlace (K := K)) := by
  intro v
  apply HeightOneSpectrum.ext
  ext x
  rw [reflect_mem, reflect_mem]
  have twice : RingOfIntegers.mapRingHom (starRingEnd K)
      (RingOfIntegers.mapRingHom (starRingEnd K) x) = x :=
    RingOfIntegers.ext (star_star x.val)
  rw [twice]

variable [NumberField K]

theorem undo {u v : HeightOneSpectrum (𝓞 K)} (hu : reflectPlace v = u)
    (hv : reflectPlace u = v) (x : v.adicCompletion K) :
    atCompletion (starRingEnd K) hu (atCompletion (starRingEnd K) hv x) = x := by
  have c := (continuous_atCompletion (starRingEnd K) hu).comp
    (continuous_atCompletion (starRingEnd K) hv)
  refine (denseRange_algebraMap K v).induction_on x (isClosed_eq c continuous_id) ?_
  intro y
  simp only [atCompletion_field, starRingEnd_apply, star_star]

variable (K)

def conjugate : Adeles K →+* Adeles K where
  toFun x := ⟨fun v => atCompletion (starRingEnd K) (w := v) rfl (x (reflectPlace v)), by
    have tends := (reflect_twice (K := K)).injective.tendsto_cofinite
    filter_upwards [tends.eventually x.cofinite_mem_adicCompletionIntegers] with v hv
    exact atCompletion_integral (starRingEnd K) (w := v) rfl hv⟩
  map_one' := FiniteAdeleRing.ext K fun v => map_one (atCompletion (starRingEnd K) (w := v) rfl)
  map_zero' := FiniteAdeleRing.ext K fun v => map_zero (atCompletion (starRingEnd K) (w := v) rfl)
  map_add' x y := FiniteAdeleRing.ext K fun v =>
    map_add (atCompletion (starRingEnd K) (w := v) rfl) (x (reflectPlace v)) (y (reflectPlace v))
  map_mul' x y := FiniteAdeleRing.ext K fun v =>
    map_mul (atCompletion (starRingEnd K) (w := v) rfl) (x (reflectPlace v)) (y (reflectPlace v))

theorem conjugate_apply (x : Adeles K) (v u : HeightOneSpectrum (𝓞 K)) (h : reflectPlace v = u) :
    conjugate K x v = atCompletion (starRingEnd K) h (x u) := by
  subst u
  rfl

/-- Opt in locally so importing this module never installs a competing star. -/
@[instance_reducible] def adelicStar : StarRing (Adeles K) where
  star := conjugate K
  star_add := map_add (conjugate K)
  star_mul x y := (map_mul (conjugate K) x y).trans (mul_comm ..)
  star_involutive x := by
    apply FiniteAdeleRing.ext
    intro v
    change conjugate K (conjugate K x) v = x v
    rw [conjugate_apply K _ v _ rfl, conjugate_apply K x _ v (reflect_twice v)]
    exact undo rfl (reflect_twice v) (x v)

attribute [local instance] adelicStar

theorem star_diagonal (x : K) : star (diagonal K x) = diagonal K (star x) := by
  apply FiniteAdeleRing.ext
  intro v
  exact atCompletion_field (starRingEnd K) (w := v) rfl x

theorem star_integral {x : Adeles K} (h : x ∈ integers K) : star x ∈ integers K :=
  fun v => atCompletion_integral (starRingEnd K) (w := v) rfl (h (reflectPlace v))

end Quadratic.Level.Finite
