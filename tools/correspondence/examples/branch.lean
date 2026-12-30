import Init.Prelude

theorem branch (P : Prop) (Q : Prop) (R : Prop)
    (pq : P -> Q) (combine : P -> Q -> R) (p : P) : R :=
  combine p (pq p)
