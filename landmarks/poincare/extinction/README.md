# Backwards induction from extinction

[Trace.lean](Trace.lean) gives a second conditional route to the frozen
MathDB target. It uses the pinned
[finite cut-cap trace](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean#L228)
and [control on discarded components](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/PoincareStandard.lean#L78).

For each component F, the inductive claim is that **if π₁(F) is trivial,
then F is diffeomorphic to S³**. The last stage is empty. For one step
backwards, take a component with trivial fundamental group and its
one-cut decomposition. Each factor's fundamental group embeds in the
free product, so it too is trivial. A handle S² × S¹ is impossible,
since projection to S¹ detects a nontrivial loop.

[Components.lean](Components.lean) uses the transition's diffeomorphism
from the capped manifold to the disjoint union of retained and discarded
manifolds. A connected component lies on one side because each side is
open and closed. The inclusions and retractions restrict to inverse
smooth maps of components. Retained components use the inductive claim.
Discarded components have standard presentations by the control condition,
so the same free-product argument and [factor classification](../Classification.lean)
apply. The [sphere laws](../transport/README.md) reassemble the component.
There is no need to flatten nested connected sums into a single presentation.

## Remaining inputs

`Poincare.from_extinction` takes the two PL hypotheses in the
[main reduction](../README.md) and `Extinction.Histories`. The latter
packages two substantial obligations for each smooth input manifold.

- Supply a finite controlled trace with a diffeomorphism to stage zero
  and an empty last stage. This is where the geometric
  [extinction construction](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/Poincare.lean#L17)
  would enter.
- Supply `Extinction.Step` at each transition. Each source component
  must be diffeomorphic to a finite connected sum of capped components
  and handles homeomorphic to S² × S¹. This is the componentwise geometry
  needed from the release's [one-cut connected sum result](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCapConnectedSumSmooth.lean#L22).
  The deduction of this input from the raw capping data remains open.

## Reproduce

```sh
python -B landmarks/poincare/extinction/check.py
```

The [runner](check.py) extends the source-based transport check with the
pinned component and trace definitions. It checks the two new Lean files,
the impossibility of trivial π₁ for S² × S¹ and direct proof-body references
through the induction. The assembled script is
`.out/poincare/extinction/Extinction.lean`. The new induction is in Lean
and uses the previous Omega contributions through the factor and gluing
proofs.

## Saved-body replay

Run the full replay and the lightweight unit tests from the repository root.

```sh
python -B landmarks/poincare/extinction/saved.py --check
python -B -m unittest landmarks.poincare.extinction.test_saved
```

[The replay](saved.py) first regenerates all seven Psi files via the
[transport replay](../transport/saved.py), checking the previous manifest.
To reuse an existing transport run, pass its printed evidence path instead.

```sh
python -B landmarks/poincare/extinction/saved.py --check --reuse "$TRANSPORT_DIR/TransportTarget.lean"
```

Reuse requires the matching generated sources under
`.out/poincare/atlas/replay/src/`. It verifies hashes of the local Omega
sources, the assembled transport script and all 49 generated Lean modules.
It skips extracting new Psi files. Both modes check the release imports and
build fingerprints and ask Lean to check the extended script.

[Replay.lean](Replay.lean) checks the exact type of `from_extinction`,
including the trace and the two PL inputs. The [record](saved.json) pins
the earlier transport manifest and the assembled script. It must recover
all twelve Omega definitions and preserve every path from the earlier
`from_presentation` theorem. The route to `rank_one` passes through the
backwards induction, `recognize_sum` and the right unit.

Paths follow constants in compiled bodies, including their binder domains.
For example the shortest path to the seam sign goes through the connected
sum in the definition of `Step`. These paths show reachability and do not
measure how many proof steps are indispensable.
