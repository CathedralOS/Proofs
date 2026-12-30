import Incidence

namespace Poincare.Leaf
open DifferentialGeometry.Topology Extinction Separation OneTube Set Relation
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- Vertices reachable from the chosen end without traversing the chosen tube.
def Side (a : E.tubes.Index) (s : Bool) : Set (ConnectedComponents E.capped.Carrier) :=
  {v | ReflTransGen (OtherEdge E a) (vertex E a s) v}

def Terminal (a : E.tubes.Index) (s : Bool) : Prop :=
  ∀ b t, vertex E b t = vertex E a s → (b, t) = (a, s)

theorem reverse {a : E.tubes.Index} {x y}
    (h : ReflTransGen (OtherEdge E a) x y) : ReflTransGen (OtherEdge E a) y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨b, ne, s, rfl, rfl⟩ := e
    exact ih.head ⟨b, ne, !s, rfl, by simp⟩

theorem excludes {a : E.tubes.Index} (cut : Bridge E a) (s : Bool) :
    vertex E a (!s) ∉ Side E a s := by
  cases s
  · exact cut
  · exact fun h => cut (reverse E h)

theorem separate {a : E.tubes.Index} (cut : Bridge E a) :
    Disjoint (Side E a false) (Side E a true) := by
  apply Set.disjoint_left.mpr
  exact fun _ left right => cut (ReflTransGen.trans left (reverse E right))

-- From a common endpoint, crossing a different bridge leads to a strictly
-- smaller side. An attempted route back to either end of a would bypass b.
theorem smaller {a b : E.tubes.Index} {s t : Bool}
    (ne : b ≠ a) (at_end : vertex E b t = vertex E a s) (cut : Bridge E b) :
    Side E b (!t) ⊂ Side E a s := by
  have back : vertex E a s ∉ Side E b (!t) := by
    rw [← at_end]
    simpa only [Bool.not_not] using excludes E cut (!t)
  have blocked (r : Bool) : vertex E a r ∉ Side E b (!t) := by
    intro h
    apply back
    by_cases eq : r = s
    · exact eq ▸ h
    · have opp : s = !r := by cases r <;> cases s <;> simp_all
      exact ReflTransGen.tail h ⟨a, ne.symm, r, rfl, congrArg _ opp⟩
  refine ⟨?_, fun sub => back (sub ReflTransGen.refl)⟩
  intro x path
  change ReflTransGen (OtherEdge E b) (vertex E b (!t)) x at path
  induction path with
  | refl => exact ReflTransGen.single ⟨b, ne, t, at_end.symm, rfl⟩
  | tail prev e ih =>
    obtain ⟨d, _, r, rfl, rfl⟩ := e
    by_cases eq : d = a
    · subst d
      exact (blocked r prev).elim
    · exact ReflTransGen.tail ih ⟨d, eq, r, rfl, rfl⟩

theorem singleton {a : E.tubes.Index} {s : Bool} (endpt : Terminal E a s) :
    Side E a s = {vertex E a s} := by
  ext x
  constructor
  · intro h
    change ReflTransGen (OtherEdge E a) (vertex E a s) x at h
    rcases h.cases_head with eq | ⟨_, ⟨b, ne, t, eq, _⟩, _⟩
    · exact eq.symm
    · exact (ne (congrArg Prod.fst (endpt b t eq.symm))).elim
  · rintro rfl
    exact ReflTransGen.refl

theorem terminal_on_side (a : E.tubes.Index) (s : Bool)
    (forest : ∀ b, middle E b = middle E a → Bridge E b) :
    ∃ b t, middle E b = middle E a ∧ Terminal E b t ∧ vertex E b t ∈ Side E a s := by
  let : Finite (ConnectedComponents E.capped.Carrier) := E.capped.finite_components
  let eligible : Set E.tubes.Boundary :=
    {u | middle E u.1 = middle E a ∧ Side E u.1 u.2 ⊆ Side E a s}
  have root : (a, s) ∈ eligible := ⟨rfl, Set.Subset.rfl⟩
  obtain ⟨⟨b, t⟩, ⟨hb, inside⟩, least⟩ :=
    Set.exists_min_image eligible (fun u => (Side E u.1 u.2).ncard)
      (Set.toFinite _) ⟨_, root⟩
  refine ⟨b, t, hb, ?_, inside ReflTransGen.refl⟩
  intro c r eq
  by_cases hcb : c = b
  · subst c
    have neq : vertex E b false ≠ vertex E b true := by
      intro same
      apply forest b hb
      rw [same]
    cases r <;> cases t <;> simp_all
  · have hc : middle E c = middle E a := (same_source E eq).trans hb
    have sub := smaller E hcb eq (forest c hc)
    exact (not_le.mpr (Set.ncard_lt_ncard sub)
      (least (c, !r) ⟨hc, sub.subset.trans inside⟩)).elim

theorem two_leaves (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    ∃ b s d t, middle E b = middle E a ∧ middle E d = middle E a ∧
      Terminal E b s ∧ Terminal E d t ∧ vertex E b s ≠ vertex E d t := by
  have forest (b) (hb : middle E b = middle E a) : Bridge E b := bridge E b (hb.symm ▸ h)
  obtain ⟨b, s, hb, bs, left⟩ := terminal_on_side E a false forest
  obtain ⟨d, t, hd, dt, right⟩ := terminal_on_side E a true forest
  exact ⟨b, s, d, t, hb, hd, bs, dt,
    fun eq => Set.disjoint_left.mp (separate E (forest a rfl)) left (eq.symm ▸ right)⟩

end Poincare.Leaf
