/-- Instantiate the saved rule with structural induction on subsets of s. -/
theorem productInduction {K : Type u} {I : Type w} [CommMonoid K] (s : Finset I)
    (f : I → K) (P : K → Prop) (closed : ∀ x y, P x → P y → P (x * y))
    (unit : P 1) (each : ∀ i ∈ s, P (f i)) :
    P (∏ i ∈ s, f i) := by
  classical
  exact Transported.product_induction K I (Finset I)
    1 (· * ·) (· = ·) ∅ insert s (· ∈ s) (fun i t => i ∉ t)
    (fun g t => ∏ i ∈ t, g i)
    (fun _ _ _ e h => e.symm ▸ h)
    (fun _ => Finset.prod_empty)
    (fun _ _ _ hi => Finset.prod_insert hi)
    (fun value Q base step => Finset.induction_on' (motive := fun t => Q (value t)) s base
      (fun i t hi _ fresh prior => step i t hi fresh prior))
    f P closed unit each
