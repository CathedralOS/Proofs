import Receive
import Compare

namespace Inequality.Ramification.Reference

theorem trace_constant (N : Type u) (zero : N) (active : N → N → Prop)
    (power same : N → Prop) (equal : N → N → Prop)
    (trace : ∀ k, active zero k → power k)
    (base : ∀ k, same zero → power k → equal zero k)
    (unit : same zero) (k : N) (inside : active zero k) : equal zero k :=
  base k unit (trace k inside)

theorem trace_shifted (N : Type u) (zero : N) (succ : N → N) (active : N → N → Prop)
    (power same : N → Prop) (equal : N → N → Prop)
    (project : ∀ n k, active n k → active zero k)
    (shift : ∀ n k, active (succ n) k → active n (succ k))
    (trace : ∀ k, active zero k → power k)
    (recurrence : ∀ n k, same (succ n) → power k → equal n (succ k) → equal (succ n) k)
    (n : N) (previous : ∀ k, active n k → equal n k)
    (leading : same (succ n)) (k : N) (inside : active (succ n) k) : equal (succ n) k :=
  recurrence n k leading (trace k (project (succ n) k inside))
    (previous (succ k) (shift n k inside))

theorem trace_pack (N : Type u) (active : N → N → Prop)
    (same : N → Prop) (equal : N → N → Prop) (row : N → Prop)
    (pack : ∀ n, same n → (∀ k, active n k → equal n k) → row n)
    (n : N) (leading : same n) (columns : same n → ∀ k, active n k → equal n k) : row n :=
  pack n leading (columns leading)

theorem trace_advance (N : Type u) (one : N) (succ : N → N) (valid : N → Prop)
    (active : N → N → Prop) (same : N → Prop) (equal : N → N → Prop) (row : N → Prop)
    (pack : ∀ n, same n → (∀ k, active n k → equal n k) → row n)
    (extract : ∀ n, row n → ∀ k, active n k → equal n k)
    (column_one : ∀ n, valid (succ n) → active n one)
    (derivative : ∀ n, equal n one → same (succ n))
    (advance : ∀ n, (∀ k, active n k → equal n k) → same (succ n) →
      ∀ k, active (succ n) k → equal (succ n) k)
    (n : N) (ok : valid (succ n)) (prior : row n) : row (succ n) :=
  trace_pack N active same equal row pack (succ n)
    (derivative n (extract n prior one (column_one n ok))) (advance n (extract n prior))

theorem triangular (N : Type u) (zero one : N) (succ : N → N) (valid : N → Prop)
    (active : N → N → Prop) (power same : N → Prop) (equal : N → N → Prop)
    (row : N → Prop)
    (pack : ∀ n, same n → (∀ k, active n k → equal n k) → row n)
    (extract : ∀ n, row n → ∀ k, active n k → equal n k)
    (induct : ∀ P : N → Prop, P zero →
      (∀ n, valid (succ n) → P n → P (succ n)) → ∀ n, valid n → P n)
    (column_one : ∀ n, valid (succ n) → active n one)
    (project : ∀ n k, active n k → active zero k)
    (shift : ∀ n k, active (succ n) k → active n (succ k))
    (trace : ∀ k, active zero k → power k)
    (unit : same zero)
    (base : ∀ k, same zero → power k → equal zero k)
    (derivative : ∀ n, equal n one → same (succ n))
    (recurrence : ∀ n k, same (succ n) → power k → equal n (succ k) → equal (succ n) k)
    (degree : N) (within : valid degree) : row degree :=
  induct row
    (pack zero unit (trace_constant N zero active power same equal trace base unit))
    (trace_advance N one succ valid active same equal row pack extract column_one derivative
      (trace_shifted N zero succ active power same equal project shift trace recurrence))
    degree within

end Inequality.Ramification.Reference

open Lean Inequality.Ramification.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.trace_constant), (5, `Transported.trace_shifted),
     (6, `Transported.trace_pack), (7, `Transported.trace_advance),
     (8, `Transported.triangular)] (include_str "triangular.json")
  Compare.check [(`Transported.trace_constant, ``trace_constant),
    (`Transported.trace_shifted, ``trace_shifted), (`Transported.trace_pack, ``trace_pack),
    (`Transported.trace_advance, ``trace_advance), (`Transported.triangular, ``triangular)]
