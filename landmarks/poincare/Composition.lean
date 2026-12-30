import Mathlib.Geometry.Manifold.Diffeomorph

/-! Interpret composition.omg at Prop. Inverse laws transport predicates;
the open-set law specializes to continuity in both directions. -/
namespace Poincare
universe u v w r
variable {A : Type u} {B : Type v} {C : Type w} {Y : Type r}

theorem compose_left (f : A → B) (p : B → A) (g : B → C) (q : C → B) (holds : Y → Prop)
    (outer : ∀ a (test : A → Y), holds (test (p (f a))) → holds (test a))
    (inner : ∀ b (test : B → Y), holds (test (q (g b))) → holds (test b))
    (x : A) (test : A → Y) (initial : holds (test (p (q (g (f x)))))) : holds (test x) :=
  outer x test (inner (f x) (test ∘ p) initial)

theorem compose_right (f : A → B) (p : B → A) (g : B → C) (q : C → B) (holds : Y → Prop)
    (inner : ∀ b (test : B → Y), holds (test (f (p b))) → holds (test b))
    (outer : ∀ c (test : C → Y), holds (test (g (q c))) → holds (test c))
    (z : C) (test : C → Y) (initial : holds (test (g (f (p (q z)))))) : holds (test z) :=
  compose_left q g p f holds outer inner z test initial

theorem continuous_comp (f : A → B) (g : B → C)
    (oa : (A → Y) → Prop) (ob : (B → Y) → Prop) (oc : (C → Y) → Prop)
    (cf : ∀ t, ob t → oa (t ∘ f)) (cg : ∀ t, oc t → ob (t ∘ g))
    (t : C → Y) (opened : oc t) : oa (t ∘ (g ∘ f)) :=
  cf (t ∘ g) (cg t opened)

-- Instantiate the observer with equality to the composite's round trip.
theorem transport {x y : A} (h : x = y) (holds : Y → Prop)
    (test : A → Y) (initial : holds (test x)) : holds (test y) :=
  h ▸ initial

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

theorem continuous {f : A → B} {g : B → C} (cf : Continuous f) (cg : Continuous g) :
    Continuous (g ∘ f) :=
  continuous_def.mpr fun s hs =>
    continuous_comp (Y := Prop) f g (fun t => IsOpen {x | t x})
      (fun t => IsOpen {x | t x}) (fun t => IsOpen {x | t x})
      (fun t ht => continuous_def.mp cf {x | t x} ht)
      (fun t ht => continuous_def.mp cg {x | t x} ht)
      (fun x => x ∈ s) hs

def assemble (f : A ≃ₜ B) (g : B ≃ₜ C) : A ≃ₜ C where
  toFun := g ∘ f
  invFun := f.symm ∘ g.symm
  left_inv x :=
    compose_left f f.symm g g.symm (Eq (f.symm (g.symm (g (f x)))))
      (fun a => transport (f.left_inv a) _) (fun b => transport (g.left_inv b) _) x id rfl
  right_inv z :=
    compose_right f f.symm g g.symm (Eq (g (f (f.symm (g.symm z)))))
      (fun b => transport (f.right_inv b) _) (fun c => transport (g.right_inv c) _) z id rfl
  continuous_toFun := continuous f.continuous g.continuous
  continuous_invFun := continuous g.symm.continuous f.symm.continuous

-- The final map of the smooth endpoint has the form f.trans lift.symm.
-- Check its homeomorphism against the assembled one, including the inverse.
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E A] [ChartedSpace E B] [ChartedSpace E C]

theorem finish (f : A ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ B) (lift : C ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ B) :
    assemble f.toHomeomorph lift.toHomeomorph.symm = (f.trans lift.symm).toHomeomorph := rfl

#print axioms compose_left
#print axioms compose_right
#print axioms continuous_comp
#print axioms assemble
#print axioms finish
end Poincare
