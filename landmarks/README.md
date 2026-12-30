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
| [Riemann and GRH](riemann/) | Construct [systems of forms](riemann/inequality/) over the [concrete number fields](riemann/construction/quadratic/) and verify the [remaining estimates](riemann/criterion/Covolume.lean). |
| [Poincaré](poincare/) | Construct [finite surgery histories and uniform width estimates](poincare/width/) for the [regular patch induction](poincare/recognition/), then supply the [two PL hypotheses](poincare/Smoothing.lean). |
| [Correspondence](../tools/correspondence/) | Derive the finite product induction rule from the empty and insertion cases. The [Lean-first Euler product](../tools/correspondence/examples/euler.md) currently takes induction as a parameter and supplies Mathlib's `Finset.prod_induction` in the concrete application. |
| [Replay](../receiver/) | The [definition receiver](../receiver/README.md) covers Cantor, reflection, Euler factor nonvanishing, path avoidance and [two projection laws](riemann/inequality/isometry/). Add more independent targets for the [saved arithmetic proofs](riemann/criterion/#replay-every-translated-definition) and check how concrete arguments bind each hypothesis. |
