# The sphere laws for an oriented connected sum

[SphereLaws.lean](SphereLaws.lean) uses the [canonical atlas](../atlas/README.md)
for the release’s connected sum. There are two different geometric steps.

1. Given diffeomorphisms from M and N to S³, first
   [repair their orientations](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/OppositeInvarianceObstruction.lean#L55)
   by composing with a reflection on S³ when necessary. The release’s
   [chart transport theorem](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/BallChartTransportConnected.lean#L213)
   then gives a diffeomorphism from M # N to S³ # S³. This step handles
   the fact that the chosen charts need not agree under the initial maps.
2. The [right unit theorem](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SphereCapFillingIsometry.lean#L964)
   fills the punctured sphere with a ball whose radial profile agrees with
   the collar. Applying it with left factor S³ identifies S³ # S³ with S³.

## Where Omega enters the filling

For a radial map `v ↦ h(‖v‖) v`, take `x ≠ 0` and put `r = ‖x‖`. Its derivative
at x is a scaling plus a map of rank at most one.

```
D(v) = h(r) v + f(v) x         f(v) = (h′(r) / r) ⟨x,v⟩
f(D(v)) = (h(r) + r h′(r)) f(v)
```

[Omega](rank_one.omg) proves the injectivity argument. If two outputs
agree, projecting them by f and cancelling the radial multiplier recovers
equality of the two scalar values. The rank-one terms now agree and can
be cancelled. Injectivity of the original scaling recovers the input.
The argument needs only the displayed decomposition, a compatible scalar
readout, cancellation and two injective maps.

[Lean](RankOne.lean) specializes the argument to a linear functional
over any field and then to the real inner product above. The
[builder](geometry.py) substitutes this result for the pinned
[derivative injectivity proof](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Analysis/Calculus/RadialMapDerivative.lean#L61).
The surrounding Lean proof handles differentiability, the origin and
the inverse function theorem. Omega rejects reversing the equal outputs
in the projection step. Lean checks two counterexamples on ℝ² where
exactly one of the two multipliers vanishes.

## Reproduce

Run from the repository root with the [Poincaré setup](../README.md).

```sh
python -B landmarks/poincare/transport/check.py --rank-only
python -B landmarks/poincare/transport/check.py
python -B landmarks/poincare/transport/check.py --full
```

The first command checks the Omega round trip, mutation, Lean specialization
and counterexamples with Mathlib alone. The second also checks the sphere
laws and follows the proof of the right unit back to `Transported.rank_one`.
The last command adds smoothing and [the presentation bridge](Presentation.lean).
This converts each of the release’s oriented standard factors to the data
needed by our classification proof. A spherical quotient supplies a local
diffeomorphism from the sphere. A diffeomorphism to S² × S¹ supplies a
homeomorphism to that product.

The full endpoint `Poincare.from_presentation` still assumes
[standard presentations](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/PoincareStandard.lean#L17)
for the smooth manifolds under consideration and both PL hypotheses.
The release obtains presentations from
[controlled extinction](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ExtinctionReconstruction.lean#L17).
That construction remains outside this check.

The first geometry build is expensive. It checks compact flows and chart
straightening one module at a time with `lean -j1`. Sources and hashed
builds share the [atlas cache](../atlas/README.md). Generated transport
modules live under `.out/poincare/atlas/src/PoincareTransport/`. Inspect
the final scripts in `.out/poincare/transport/`. All redirected imports
are local. The upstream checkout stays unchanged.

## Replay the saved proofs

```sh
python -B landmarks/poincare/transport/saved.py --check
```

[The replay](saved.py) recovers all seven modules from freshly emitted
Psi files, including `rank_one`. The [receiver](../../../receiver/#match-a-complete-module)
checks each module’s kernel signature. [Lean](../../../tools/correspondence/Compare.lean)
compares compiled types and bodies with the source translation, interpreting
Omega’s strict predicates as `Prop`. Only `avoid` also has an independently
specified receiver target. The other modules use the original Omega source
as the reference for comparison.

The replay inserts the recovered terms into the full reduction, including
the seam determinant and cap derivative. It shares the atlas replay cache
under `.out/poincare/atlas/replay/`. The runner prints the evidence directory
under `receiver/target/transport-*/`, which contains the Psi files,
recovered modules, assembled script and report.
[Lean checks](Replay.lean) that
`Poincare.from_presentation` has exactly this type.

```lean
Presentations.{0} → PLApproximationManifold.{0} 3 →
  PLSmoothingModelCompact.{0} 3 → Problem.Target
```

[The traversal](../atlas/Paths.lean) follows constants in compiled bodies
in the assembled script and local atlas and transport modules. Each of
the twelve definitions must occur on a path from the joint theorem.
The earlier theorem `from_atlas` takes the unit as a hypothesis. It must
still reach the original eleven definitions and miss `rank_one`, even
when that declaration is present in the same environment.

| Recovered definitions | Edges from `from_presentation` |
| --- | --- |
| `radial_unique`, `match_radius` | 8, 9 |
| `avoid` | 10 |
| `action_descends`, `quotient_one` | 11, 12 |
| `retract_unique`, `precompose` | 12, 13 |
| `distance_lt_double`, `inverse_bound` | 13, 13 |
| `rank_one` | 13 |
| `seam_sign`, `frame_scale` | 16, 17 |

For each module, Omega must refuse a changed argument and the Lean
comparison must reject wrapping the saved root in `id` even though
the wrapped proof still has the same type. The [manifest](saved.json)
records shortest paths, revision pins and file hashes. On these pins
the Omega sources total 12,296 bytes, the seven Psi files including
their carriers total 22,099 bytes and the recovered Lean modules before
renaming total 24,419 bytes. The `rank_one` Psi file accounts for 3,289
bytes. These sizes exclude the surrounding geometry and build products.
The three geometric hypotheses above remain open.
