import Reduction
import Zeta

namespace Conditional

theorem riemann (bound : Projection.Main) : RiemannZetaZerosOnLine :=
  zeta (New.conditional_grh bound)

theorem dirichlet (bound : Projection.Main) : DirichletLZerosOnLine :=
  New.zeros_on_line (New.conditional_grh bound)

open Lean

private def requireCall (caller callee : Name) : CoreM Unit := do
  let .thmInfo info ← getConstInfo caller | throwError "expected a theorem at {caller}"
  unless info.value.getUsedConstantsAsSet.contains callee do
    throwError "missing proof dependency {caller} → {callee}"

run_meta do
  for (caller, callee) in [
      (``riemann, ``zeta),
      (``riemann, ``New.conditional_grh),
      (``dirichlet, ``New.zeros_on_line),
      (``dirichlet, ``New.conditional_grh),
      (``New.conditional_grh, ``New.LFunction_ne_zero_of_primeRemainder_le),
      (``New.conditional_grh, ``New.eventually_primeRemainder_le_rpow),
      (``New.eventually_primeRemainder_le_rpow, ``New.eventually_primeRemainder_natCast_le),
      (``New.eventually_primeRemainder_natCast_le, ``New.Data.primeRemainder_le),
      (``New.eventually_primeRemainder_natCast_le, ``New.eventually_exists_data_scales),
      (``New.eventually_exists_data_scales, ``Combined.records)] do
    requireCall caller callee
  for (name, goal) in [(``riemann, ``RiemannZetaZerosOnLine),
      (``dirichlet, ``DirichletLZerosOnLine)] do
    let info ← getConstInfo name
    unless info.type == (← mkArrow (mkConst ``Projection.Main) (mkConst goal)) do
      throwError "unexpected statement for {name}"
    let axioms ← collectAxioms name
    unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected axioms in {name}"
    IO.println s!"Checked {name} under Projection.Main, axioms {axioms}"

end Conditional
