/-! Independent terms for both ordinary definitions of the recursive product.
The recursor returns the carrier W, which packages a value with its proof. -/

namespace Reference

universe u w

-- Give this nested proof a stable name. Otherwise Lean extracts it as an
-- automatically named auxiliary theorem when elaborating the package.
theorem closedStep (X W : Type u) (I : Type w)
    (mul : X → X → X) (P : X → Prop) (value : W → X) (valid : ∀ t, P (value t))
    (f : I → X) (closed : ∀ x y, P x → P y → P (mul x y))
    (each : ∀ i, P (f i)) (j : I) (prior : W) : P (mul (f j) (value prior)) :=
  closed (f j) (value prior) (each j) (valid prior)

def extend (X W : Type u) (I : Type w)
    (mul : X → X → X) (P : X → Prop)
    (pack : ∀ x, P x → W) (value : W → X) (valid : ∀ t, P (value t))
    (f : I → X) (closed : ∀ x y, P x → P y → P (mul x y))
    (each : ∀ i, P (f i)) (j : I) (prior : W) : W :=
  pack (mul (f j) (value prior)) (closedStep X W I mul P value valid f closed each j prior)

noncomputable def checkedProduct (X W : Type u) (I : Type w)
    (one : X) (mul : X → X → X) (P : X → Prop)
    (pack : ∀ x, P x → W) (value : W → X) (valid : ∀ t, P (value t))
    (f : I → X) (closed : ∀ x y, P x → P y → P (mul x y))
    (unit : P one) (each : ∀ i, P (f i)) (xs : List I) : W :=
  @List.rec I (fun _ => W) (pack one unit)
    (fun j _ prior => extend X W I mul P pack value valid f closed each j prior) xs

end Reference
