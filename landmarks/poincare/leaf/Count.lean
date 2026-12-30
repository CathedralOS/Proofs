import Removal

namespace Poincare.Leaf
open DifferentialGeometry.Topology Extinction Separation OneTube Set Relation
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- A walk from R to a different vertex K first reaches K along an edge
-- that it has not yet traversed. This part uses no acyclicity.
theorem incoming {R K} (ne : R ≠ K) (walk : ReflTransGen (Adj E) R K) :
    ∃ b s, vertex E b s = K ∧ R ∈ Side E b (!s) := by
  by_contra absent
  have avoid (v) (path : ReflTransGen (Adj E) R v) :
      v ≠ K ∧ ∀ b s, vertex E b s = K → ReflTransGen (OtherEdge E b) R v := by
    induction path with
    | refl => exact ⟨ne, fun _ _ _ => .refl⟩
    | tail _ e ih =>
      obtain ⟨d, t, rfl, rfl⟩ := e
      have out : vertex E d (!t) ≠ K := by
        intro eq
        refine absent ⟨d, !t, eq, ?_⟩
        simpa only [Bool.not_not, Side, mem_ofPred_eq] using reverse E (ih.2 d (!t) eq)
      refine ⟨out, fun b s hb => (ih.2 b s hb).tail ⟨d, ?_, t, rfl, rfl⟩⟩
      rintro rfl
      cases s <;> cases t <;> first | exact ih.1 hb | exact out hb
  exact (avoid K walk).1 rfl

def localTubes (a : E.tubes.Index) : Set E.tubes.Index := {b | middle E b = middle E a}

-- Direct every edge away from a root. The far endpoint gives a bijection
-- between the original tube indices and all vertices except the root.
theorem rooted (a : E.tubes.Index) (forest : ∀ b, middle E b = middle E a → Bridge E b)
    (R) (root : R ∈ associated E (middle E a)) :
    Nonempty (↥(localTubes E a) ≃ ↥(associated E (middle E a) \ {R})) := by
  have orient (b : localTubes E a) : ∃ s, R ∈ Side E b.val (!s) := by
    have eq : middle E b.val = middle E a := b.property
    obtain ⟨s, hs⟩ := (after_cut E b.val R).mp (eq.symm ▸ root)
    exact ⟨!s, by simpa only [Bool.not_not]⟩
  choose dir towards using orient
  have away (b : localTubes E a) : R ∉ Side E b.val (dir b) := by
    intro inside
    have path := ReflTransGen.trans inside (reverse E (towards b))
    exact excludes E (forest b.val b.property) (dir b) path
  let child : ↥(localTubes E a) → ↥(associated E (middle E a) \ {R}) := fun b =>
    ⟨vertex E b.val (dir b), (endpoints E a _).mpr ⟨b.val, b.property, dir b, rfl⟩,
      fun eq => away b ((show vertex E b.val (dir b) = R from eq) ▸ ReflTransGen.refl)⟩
  refine ⟨Equiv.ofBijective child ⟨?_, ?_⟩⟩
  · intro b c eq
    apply Subtype.ext
    by_contra ne
    have ends : vertex E b.val (dir b) = vertex E c.val (dir c) := congrArg Subtype.val eq
    exact away c ((smaller E ne ends (forest b.val b.property)).subset (towards b))
  · intro k
    have ne : R ≠ k.val := fun eq => k.property.2 eq.symm
    obtain ⟨b, s, eq, hs⟩ := incoming E ne (connected E _ _ _ root k.property.1)
    obtain ⟨d, hd, t, ht⟩ := (endpoints E a _).mp k.property.1
    let u : localTubes E a := ⟨b, (same_source E (eq.trans ht.symm)).trans hd⟩
    have dir_eq : dir u = s := by
      by_contra neq
      have opp : dir u = !s := by
        revert neq
        cases dir u <;> cases s <;> simp
      exact away u (opp.symm ▸ hs)
    exact ⟨u, Subtype.ext ((congrArg (vertex E b) dir_eq).trans eq)⟩

theorem count (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    (associated E (middle E a)).ncard = (localTubes E a).ncard + 1 := by
  let : Finite (ConnectedComponents E.capped.Carrier) := E.capped.finite_components
  have forest (b) (hb : middle E b = middle E a) : Bridge E b := bridge E b (hb.symm ▸ h)
  obtain ⟨e⟩ := rooted E a forest _ (vertex_mem E a false)
  have equal := Nat.card_congr e
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at equal
  exact (Set.ncard_sdiff_singleton_add_one (vertex_mem E a false)).symm.trans
    (congrArg (· + 1) equal.symm)

-- Also include source components untouched by surgery.
theorem count_all (C : ConnectedComponents M.Carrier) (h : Trivial (M.component C).Carrier) :
    (associated E C).ncard = {b : E.tubes.Index | middle E b = C}.ncard + 1 := by
  by_cases cut : Hit E C
  · obtain ⟨a, rfl⟩ := (hit_iff E C).mp cut
    exact count E a h
  have none : ∀ b, middle E b ≠ C := fun b e => cut ((hit_iff E C).mpr ⟨b, e⟩)
  have empty : {b : E.tubes.Index | middle E b = C} = ∅ :=
    Set.eq_empty_of_forall_notMem fun b => none b
  let x := Classical.arbitrary (M.component C).Carrier
  have core : x.val ∈ E.tubes.core := by
    intro mem
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp mem
    exact cut ⟨b, x.val, hb, x.property⟩
  let y : E.tubes.core := ⟨x.val, core⟩
  let K := ConnectedComponents.mk (E.capping.coreInclusion y)
  have hk : K ∈ associated E C := ⟨y, x.property, rfl⟩
  have only : associated E C = {K} := by
    ext V
    constructor
    · intro hv
      change V = K
      rcases (connected E C K V hk hv).cases_head with eq | ⟨_, ⟨b, s, eq, _⟩, _⟩
      · exact eq.symm
      · obtain ⟨p, base, ends⟩ := source_map E
        exact (none b ((ends b s).symm.trans ((congrArg p eq.symm).trans
          ((base y).trans x.property)))).elim
    · rintro rfl
      exact hk
  rw [only, empty]
  simp

end Poincare.Leaf
