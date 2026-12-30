import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Preorder.Finite

noncomputable section
namespace Quadratic.Level.Adjoint
open Ideal

/-- In a finite ring with totally ordered divisibility, a character detecting
one generator of a minimal nonzero ideal detects every nonzero ideal. -/
theorem primitive_of_chain (R : Type) [CommRing R] [Finite R]
    (chain : ∀ a b : R, a ∣ b ∨ b ∣ a) : ∃ ψ : AddChar R ℂ, ψ.IsPrimitive := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact ⟨1, fun a ha => (ha (h.elim a 0)).elim⟩
  | inr _ =>
    let S := {a : R | a ≠ 0}
    obtain ⟨u, hu, minimal⟩ := S.toFinite.exists_minimalFor (fun a => span {a}) S
      ⟨1, one_ne_zero⟩
    obtain ⟨ψ, detect⟩ := AddChar.exists_apply_ne_zero.mpr (show u ≠ 0 from hu)
    refine ⟨ψ, fun a ha eq => ?_⟩
    have dvd : a ∣ u := by
      rcases chain a u with h | h
      · exact h
      · have sub : span {a} ≤ span {u} :=
          (span_singleton_le_iff_mem _).mpr (mem_span_singleton.mpr h)
        exact mem_span_singleton.mp ((span_singleton_le_iff_mem _).mp (minimal ha sub))
    obtain ⟨b, rfl⟩ := dvd
    exact detect (DFunLike.congr_fun eq b)

/-- Multiplying characters over the finite support works even for a product
indexed by all primes, provided the other factors are zero rings. -/
theorem primitive_product {ι : Type} (R : ι → Type) [∀ i, CommRing (R i)] (s : Finset ι)
    (active : ∀ x : (i : ι) → R i, ∀ i, x i ≠ 0 → i ∈ s)
    (chars : ∀ i, ∃ ψ : AddChar (R i) ℂ, ψ.IsPrimitive) :
    ∃ ψ : AddChar ((i : ι) → R i) ℂ, ψ.IsPrimitive := by
  classical
  choose ψ prim using chars
  let χ : AddChar ((i : ι) → R i) ℂ :=
    { toFun x := ∏ i ∈ s, ψ i (x i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' x y := by simp only [Pi.add_apply, AddChar.map_add_eq_mul,
        Finset.prod_mul_distrib] }
  refine ⟨χ, fun x hx eq => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  apply prim i hi
  apply AddChar.ext
  intro b
  let y : (j : ι) → R j := Pi.single i b
  have e : (∏ j ∈ s, ψ j (x j * y j)) = 1 := DFunLike.congr_fun eq y
  rw [Finset.prod_eq_single_of_mem i (active x i hi)] at e
  · change ψ i (x i * b) = 1
    simpa only [y, Pi.single_eq_same] using e
  · intro j _ hji
    simp [y, Pi.single_eq_of_ne hji]

/-- Pull a primitive character back across a ring isomorphism. -/
theorem primitive_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {ψ : AddChar S ℂ} (h : ψ.IsPrimitive) :
    (ψ.compAddMonoidHom e.toAddMonoidHom).IsPrimitive := by
  intro x hx eq
  apply h (show e x ≠ 0 by simpa using hx)
  apply AddChar.ext
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  change ψ (e x * e z) = 1
  rw [← map_mul]
  exact DFunLike.congr_fun eq z

end Quadratic.Level.Adjoint
