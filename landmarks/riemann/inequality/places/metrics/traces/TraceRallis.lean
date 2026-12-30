import RallisProduct
import FiniteTraces
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset Module

variable {t : ℕ}

/-- The single-lift transfer tests t power traces at each stage and twist.
    All other inputs refer to the same operators and normalizations. -/
structure TraceData (u : Tower t) (m : ℕ) (single : ℕ → u.Twist → Operator t)
    (ratio : u.Twist → ℂ) where
  source : Matrix (Fin t) (Fin t) ℂ
  targetSeries : u.Twist → ℕ → Operator t
  liftSeries : u.Twist → ℕ → Operator t
  level : u.Twist → ℂ
  constant : ℕ → ℂ
  regular : ∀ j ∈ Icc 1 m, constant j ≠ 0
  phase : u.Twist → ℂ
  norm : ∀ ξ, (‖phase ξ‖ : ℂ) = (‖phase u.base‖ : ℂ) * ratio ξ
  traces : ∀ ξ j, j ∈ Icc 1 m → ∀ k ∈ Icc 1 t,
    LinearMap.trace ℂ (Vec t) (liftSeries ξ j ^ k) =
      LinearMap.trace ℂ (Vec t) (targetSeries ξ j ^ k)
  positive : ∀ ξ j, j ∈ Icc 1 m → Gram (single j ξ)
  step : ∀ ξ j, j ∈ Icc 1 m →
    single j ξ = (constant j * level ξ) • liftSeries ξ j
  chain : ∀ ξ, (u.eval ξ).form = (phase ξ * level ξ ^ m) •
    (source * LinearMap.toMatrix' (ordered (targetSeries ξ) m))

variable {u : Tower t} {m : ℕ} {single : ℕ → u.Twist → Operator t}
    {ratio : u.Twist → ℂ}

def TraceData.rallis (d : TraceData u m single ratio) : Rallis u m single ratio :=
  { d with
    matched := fun ξ j hj => Traces.matched (d.liftSeries ξ j) (d.targetSeries ξ j)
      (t := t) (by simp [Vec]) (by simp [Vec]) (d.traces ξ j hj) }

theorem TraceData.volume (d : TraceData u m single ratio) (ξ : u.Twist) :
    (u.eval u.base).form.det / (u.eval ξ).form.det =
      (ratio ξ)⁻¹ ^ t * ∏ j ∈ Icc 1 m, (single j u.base).det / (single j ξ).det :=
  d.rallis.volume ξ

open Lean

run_cmd do
  let env ← getEnv
  let mut pending := #[``TraceData.rallis]
  let mut used : NameSet := {}
  while let some n := pending.back? do
    pending := pending.pop
    if used.contains n then continue
    used := used.insert n
    if let some i := env.getModuleIdxFor? n then
      unless #[`TraceRecurrence, `FiniteTraces, `ReceiveTriangular].contains env.header.moduleNames[i.toNat]! do continue
    let some body := (← getConstInfo n).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for n in #[
    ``Transported.trace_constant, ``Transported.trace_shifted, ``Transported.trace_pack,
    ``Transported.trace_advance, ``Transported.triangular] do
    unless used.contains n do throwError "Missing saved argument {n}"
    unless (← collectAxioms n).isEmpty do throwError "Unexpected axiom for {n}"
  for n in #[``Traces.matched, ``Traces.charpoly, ``Traces.characteristic, ``Traces.coefficients,
      ``Traces.recurrence, ``Traces.first, ``Traces.jacobi,
      ``LinearMap.finrank_maxGenEigenspace_eq] do
    unless used.contains n do throwError "Missing dependency {n}"
  for n in #[``Traces.matched, ``TraceData.rallis, ``TraceData.volume] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Quot.sound, ``Classical.choice].contains do
      throwError "Unexpected axioms for {n} in {axioms}"
  logInfo "Verified power traces through the dimension suffice for the Rallis volume"

end Inequality.Adic.Metrics
end
