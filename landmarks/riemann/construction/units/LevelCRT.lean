import LevelChecks

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal UniqueFactorizationMonoid
open scoped Function Classical
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

abbrev O := 𝓞 (E D)
abbrev modulus : Ideal (O D) := span {(level D : O D)}
abbrev chosen : Ideal (O D) := span {generator D}
abbrev opposite : Ideal (O D) := span {star (generator D)}
abbrev LocalRingProduct := (i : Fin (size D)) → residue D i

theorem coprime_pair : IsCoprime (chosen D) (opposite D) := by
  apply Ideal.coprime_of_no_prime_ge
  intro I h h' hp
  have left : generator D ∈ I := h (Ideal.subset_span (Set.mem_singleton _))
  have right : star (generator D) ∈ I := h' (Ideal.subset_span (Set.mem_singleton _))
  have n : (level D : O D) ∈ I := by
    rw [← product]
    exact I.mul_mem_right _ left
  exact (conjugate_iff D I hp n).mp right left

theorem pairwise : Pairwise (IsCoprime on primeAt D) := by
  intro i j hij
  apply Ideal.isCoprime_of_isMaximal
  exact fun e => hij ((places D).injective (Subtype.ext e))

theorem intersect : chosen D = ⨅ i, primeAt D i := by
  have square := squarefree (@Data.N_prime P (fields cutoff) D) (product D)
    (fun I h m => (aboveLevel D I h m).1)
  have factors : ∏ I ∈ support (generator D), I = chosen D := by
    rw [Finset.prod_eq_multiset_prod, support, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr square, Multiset.map_id',
      prod_normalizedFactors_eq_self (span_singleton_eq_bot.ne.mpr (nonzero D))]
  have reindex : ∏ i, primeAt D i = chosen D := by
    refine ((places D).prod_comp (fun I => I.val)).trans ?_
    exact (Finset.prod_coe_sort (support (generator D)) id).trans factors
  rw [← reindex, Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun _ _ _ _ h => pairwise D h)]
  simp

def localCRT : O D ⧸ chosen D ≃+* LocalRingProduct D :=
  (Ideal.quotEquivOfEq (intersect D)).trans
    (Ideal.quotientInfRingEquivPiQuotient (primeAt D) (pairwise D))

def switchSide : O D ⧸ opposite D ≃+* O D ⧸ chosen D :=
  Ideal.quotientEquiv _ _ starRingAut (by
    rw [opposite, map_span, Set.image_singleton]
    change chosen D = span {star (star (generator D))}
    rw [star_star])

def conjugate : O D ⧸ modulus D ≃+* O D ⧸ modulus D :=
  Ideal.quotientEquiv _ _ starRingAut (by
    rw [modulus, map_span, Set.image_singleton, map_natCast])

def decompose : O D ⧸ modulus D ≃+* LocalRingProduct D × LocalRingProduct D :=
  (Ideal.quotEquivOfEq (show modulus D = chosen D * opposite D by
    rw [chosen, opposite, span_singleton_mul_span_singleton, product])).trans
    ((Ideal.quotientMulEquivQuotientProd _ _ (coprime_pair D)).trans
      (RingEquiv.prodCongr (localCRT D) ((switchSide D).trans (localCRT D))))

theorem coordinates (x : O D) :
    decompose D (Ideal.Quotient.mk (modulus D) x) =
      (fun i => Ideal.Quotient.mk (primeAt D i) x,
       fun i => Ideal.Quotient.mk (primeAt D i) (star x)) := rfl

theorem swap (x : O D ⧸ modulus D) :
    decompose D (conjugate D x) = Prod.swap (decompose D x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change decompose D (Ideal.Quotient.mk (modulus D) (star x)) = _
  rw [coordinates, coordinates, star_star]
  rfl

end Quadratic.Level
end
