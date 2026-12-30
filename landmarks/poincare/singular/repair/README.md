# Finite repair from a saved Omega proof

Given finitely many exceptional points with [radial charts](../), an open
repair region and a positive displacement budget ε, `finiteOmega` constructs
a map with the same source as the original. It agrees with the original
outside the region, moves every value by less than ε and is regular on D.
The original map must already be regular on D away from the exceptions.

[finite.omg](finite.omg) proves the induction step for an arbitrary set
of exceptions. Fix one center z with half the budget. The resulting map q
agrees with the original near every remaining exception. The proof carries
their locations and charts forward. At a point outside the smaller set,
it splits on equality with z. At z the repair supplies regularity. Elsewhere
the old regularity applies because the point was outside the larger set.
The induction hypothesis now runs on **q** with the other half of the
budget. A triangle inequality through q bounds the total displacement.

## What Lean supplies

[RestoreRepair.lean](RestoreRepair.lean) installs all seven declarations
from the checked Psi export using [Receive](../../../../tools/correspondence/Receive.lean).
None may depend on an axiom. [FiniteRepair.lean](FiniteRepair.lean)
specializes them to the original maps, germs, finite sets and real distances.
Lean supplies the bare finite-set induction rule, the empty case, the
one-point construction `Chart.repair`, transport along equal germs by
`Chart.congr`, elementary set and order laws, and assembly of the witnesses.
The one-point rule works for any continuation. The finite repair conclusion
is never passed in as a premise.

Lean checks the compiled statement against `Poincare.Singular.finite`.
[Rebuild](../../../../tools/correspondence/Rebuild.lean) then changes the
callee in the existing `one_ball` proof and checks it at its original type
as `oneBallOmega`. The same operation on `example_repaired` gives
`exampleOmega` for the radial maps x ↦ ‖x‖²⁽ⁿ⁺¹⁾ x. This covers the
specified isolated singularities. It does not reduce arbitrary embeddings
to this local form.

The checker follows proof bodies through the three local modules, including
private helpers. The example must reach the seven restored definitions.
A fallback through the original `finite`, `one_ball` or `example_repaired`
is refused. The three concrete results may use exactly `propext`,
`Classical.choice` and `Quot.sound`.

## Replay

From the Proofs root, finish the [singular chart replay](../#replay) first.
Keep its `LEAN_PATH`, including the `Receive` module built during
[separation](../../separation/). Use the same pinned compiler and prebuilt
`receiver/target/debug/examples/definitions` binary.

```sh
nice -n 10 lean -j1 -DwarningAsError=true --run landmarks/poincare/singular/repair/Replay.lean
```

The driver prints a fresh evidence directory under `.out/poincare/`.
[Three hashes](artifacts.sha256) cover the enveloped source, the
8,865-byte Psi and the decoded module. Omega must refuse spending the full
budget in the first step, applying the induction hypothesis to the old
map and omitting the exclusion of the repaired point. Lean must refuse
the unmodified caller even though it has the same statement.
