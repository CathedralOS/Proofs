# Smooth connected sum

[Canonical.lean](Canonical.lean) supplies `Poincare.Gluing.atlas` with
[the release's smooth connected sum](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Construction.lean#L450).
The binary operation agrees by reflexivity with `connectedSum`. List
induction identifies the operation on lists with
[`finiteConnectedSum`](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/Finite.lean#L14),
including empty and singleton lists.

## Orientation across the seam

Take a point of radius `0 < r < 2`. Crossing the seam replaces the radius
by `2 − r` and the unit direction by its image under an orientation-reversing
diffeomorphism of S². The derivative acts on the radial direction with
factor −1. Each of the two tangent directions acquires the factor
`λ = (2 − r) / r` relative to the transported tangent basis. Write `s`
and `t` for the outward frame determinants at the source and target.

```
det(Df) · s = −λ² · t        s > 0,   t < 0
```

[Omega](seam_sign.omg) proves that the frame scale is negative and
therefore `det(Df) > 0`. [Lean](Determinant.lean) instantiates the order
and arithmetic rules on ℝ. The [builder](modules.py) retains the pinned
[derivative and frame calculation](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Metric/Sphere/RadialReflection.lean#L605)
and replaces the final scalar argument with that instantiation.
Positive determinant is used in
[agreement of the two orientations](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/SeamOrientationAtlas.lean#L1565)
on the right overlap. The resulting orientation and smooth charts give the
requested atlas.

Omega rejects cancelling the target determinant with the source's sign.
Lean checks a negative determinant when both frames have positive sign
and proves the identity map of S² cannot serve as the reversing attachment.
The proof-body checks trace the sign calculation through the seam overlap
and construction of the atlas.

## Reproduce

Run from the repository root with the [Poincaré setup](../README.md).

```sh
python -B landmarks/poincare/atlas/check.py
python -B landmarks/poincare/atlas/check.py --full
```

The runner builds one module at a time. It writes generated sources to
`.out/poincare/atlas/src/PoincareAtlas/` and caches checked modules under
`.out/poincare/atlas/build/`. The cache key covers the generated source
and its generated predecessors, the pinned releases, compiler flags and
the output files. The original checkout remains unchanged.

The [source selection](modules.py) avoids importing the intrinsic
geodesic theory for the round sphere. It takes the sphere inclusion
derivative, its orthogonality lemma and the extended-chart construction
directly from the release. It redirects the imports of fourteen modules
under the local `PoincareAtlas` prefix. Together with the selected
declarations and the transported determinant proof this gives sixteen
generated modules. The full check also uses 94 unmodified release
modules, including the earlier reduction. These are build counts.

The default check produces `Atlas.lean`. With `--full`, `AtlasTarget.lean`
connects the atlas to the frozen MathDB statement. Both retain the sphere
transport, sphere unit and reconstruction hypotheses. The full check also
requires the two PL inputs listed in [the reduction](../README.md).

## Trace the saved Omega proofs

Run `python -B landmarks/poincare/atlas/saved.py --check` to replay
the six Omega modules contributing to `Poincare.from_atlas`. They
contain ten lemmas and one function, `precompose`. The
[receiver](../../../receiver/#match-a-complete-module) checks each
signature and compares the saved terms with the source translation.
The path-avoidance lemma also has a separately written receiver statement.
The checker substitutes all eleven recovered definitions, using the
original Lean declaration kinds and renaming bound variables. The generated
atlas uses its own cache under `.out/poincare/atlas/replay/`.

[Paths.lean](Paths.lean) starts at the joint conditional proof and follows
constants in declaration bodies in the generated file and the local atlas
modules. It records a shortest path to each recovered definition. It never
follows a declaration's type as a separate edge. A missing path fails the
run. The [recorded paths](saved.json) include input and generated file hashes.

| Where to look | Omega definitions | Edges from the conditional theorem |
| --- | --- | --- |
| Radial coordinates of the neck | `radial_unique`, `match_radius` | 6, 7 |
| Sphere simple connectivity | `avoid` | 8 |
| Covering action | `action_descends`, `quotient_one` | 9, 10 |
| Compactness | `retract_unique`, `precompose` | 10, 11 |
| Inverse continuity | `distance_lt_double`, `inverse_bound` | 11, 11 |
| Orientation of the seam | `seam_sign`, `frame_scale` | 14, 15 |

This replay has the same five geometric hypotheses as `--full`.
