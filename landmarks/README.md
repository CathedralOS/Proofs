# Landmark proofs

Start at the [Riemann endpoints](riemann/) and [Poincaré endpoints](poincare/). Work backwards from each exact statement, choosing prerequisites that support several later steps. The local import inventories bound the search. They count files and cannot establish how many proof terms are needed.

## What goes where

| Material | Home |
| --- | --- |
| Reusable definitions and proofs | `mathematics/<subject>/<topic>/` with lowercase names and underscores |
| Small Lean references for the shared library | `lean/` with Lean module names |
| Assembly specific to one result, its independent challenge and frozen sources | `landmarks/<result>/` with external checkouts in `.out/upstream/` |
| Shared proof names, reference statements, expected axioms and negative controls | [verification/ports/](../verification/ports/) grouped by family |
| Translation and compiler qualification | `tools/`, divided by the operation performed |
| Evidence about the checker itself | `soundness/` and `receiver/` |

A theorem should have one owner. Move reusable laws into the shared library when a second application needs them. Keep generated graphs, logs and builds outside the source tree. Preserve upstream attribution, licenses and full revisions.

## From a statement to a checked result

1. Freeze the target before choosing a proof. Review domains, universes, definitions, quantitative bounds and permitted assumptions. Different formulations each need an explicit implication or equivalence.
2. Record the actual declarations reached from the term and its type, including bodies hidden by notation. Split work at independently checkable statements. Record any external premise as an open dependency.
3. Check an Omega derivation. Preserve whether it was written directly or translated. A reference compiler run alone cannot discharge an Omega obligation.
4. Check the interpretation in Lean. For translated material, test the reverse direction against the independent statement. Include a well-typed replacement proving a different conclusion and require rejection.
5. For independent replay, give the receiver the expected statement and permitted assumptions separately from the certificate. Keep the evidence tied to the compiler, library and exact inputs. Record any unavailable replay as such.
6. Reject passing results that also accept their negative controls. Minimize compiler defects, add a regression and validate the fix against the affected proofs. For a missing specification rule, record the smallest example, the alternatives and the upstream issue. Avoid silently changing the theorem.

## Measuring a shorter argument

Fix the same endpoints, dependency versions, definitions and assumption policy for both runs. First compare the arguments on a common set of hypotheses. Then include the proofs of those hypotheses. Count shared declarations once, follow dependencies of statements as well as bodies, and report work moved into imported libraries. Measure source size, distinct lemmas, proof term and certificate bytes, wall time and peak memory separately.

The [first comparison](riemann/reflection/comparison.md) stays at the conductor when reflecting zeros. Its local improvement is much larger than its saving across all transitive dependencies. The [joint experiment](riemann/reflection/joint.py) includes the zeta endpoint and counts shared lemmas once, including the lemmas used at the two boundaries of the strip. [Sharing the reflection step](riemann/reflection/shared.md) gives the smallest local and transitive totals measured so far.

## Next proof obligations

| Goal | What would count as progress |
| --- | --- |
| [Riemann and GRH](riemann/) | Discharge the [one-sided estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean) and the [zero criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean). Keep the exact remainder, exponent, congruence class and pole exclusion. The [conditional derivation](riemann/criterion/) already connects these premises to all five statements. |
| [Poincaré](poincare/) | Discharge one of the three premises of [the gluing argument](poincare/Smoothing.lean). These are approximation of piecewise-linear manifolds, a smooth model for compact piecewise-linear manifolds, and the smooth classification theorem. |
| [Correspondence](../tools/correspondence/) | Check more of the mathematical input on each side. The current translation transports applications. In the reflection proof, for example, the nonvanishing of the finite Euler product is still proved in Lean alone. |
| [Replay](../receiver/) | The [definition receiver](../receiver/README.md) covers Cantor, reflection and path avoidance. Extend replay to the arithmetic and gluing arguments and check how the concrete interpretation binds each abstract hypothesis. |
