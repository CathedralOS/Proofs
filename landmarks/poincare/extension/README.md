# Compact planar isotopy supplies the shell

The input `Poincare.Planar` says that every smooth diffeomorphism of the
complex plane with compactly supported displacement has a smooth isotopy
to the identity. Its inverse family must also be smooth. Both families
must fix every point outside one compact set, uniformly in time.

`shell_of_planar` uses this hypothesis to discharge the [Euclidean
shell](../shell/) premise. `from_planar` still requires planar isotopy,
controlled finite extinction, PL approximation and the compact PL smoothing
model. For the smooth conclusion alone, `smooth_of_planar` needs
only planar isotopy and the [finite histories](../width/) with uniform
width estimates. The additional geometry here is Lean. The two proofs
reach 27 and 26 saved Omega declarations respectively.

[Square isotopy](../square/) reduces the remaining planar hypothesis
to an excursion for a nonsingular plane flow.

## Proof route

1. Represent a sphere diffeomorphism equal to the identity near one
   point by a compactly supported planar map and return its isotopy
   through the chart.
2. Move a point and realize its positive chart germ. This reduces the
   general positive radial determinant case to the supported planar one.
3. Use the isotopy on a punctured sphere product with a radial cutoff.
   Extension by the identity gives a norm-preserving diffeomorphism of
   three-space with the prescribed action on the shell.
4. For negative determinant, compose with the antipodal map to obtain
   positive determinant and undo it after the extension. The independent
   theorem `excludes_antipodal` shows why a direct isotopy to the
   identity cannot cover this case.

## Source boundary

The [pinned release](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry)
supplies the 21 files in `modules.txt` and the statement from
`Topology/Manifold/CompactPlanarIsotopy.lean`, lines 15–21.
`Extract.lean` turns just that statement into a proposition. It threads
an explicit parameter through seven declarations in
`SphereOrientationIsotopy` and `SphereExtension`. Existing proof bodies
handle all geometric steps.

The adapter combines files in dependency order, replacing module headers
with imports and local sections. From `Radial` it needs only
`unitSphereProd` and its formulas. From `ComplexDeterminant` it needs only
the two-dimensional determinant formula. From `JacobianSign` it keeps the
coordinate-change sections and reuses the earlier `Derivatives` module.
For the exponential flow in `PositivePlanarGerm` it spells out the
continuity proof with composition, multiplication and complex exponential
because `fun_prop` exceeded the heartbeat limit in the combined imports.
It stops at the shell theorem in `SphereExtension`. The source files
and generated texts are pinned separately.

## Replay

Start with the [width replay](../width/#replay) and keep its `width` and `LEAN_PATH`.
The check verifies the seven modified bodies use their planar argument,
checks direct dependencies, guards the axiom set and compares Omega paths.

```bash
set -euo pipefail
S=landmarks/poincare/extension
DG=.out/upstream/differential-geometry-4.36/DifferentialGeometry
W=$(mktemp -d .out/poincare/extension.XXXXXXXX)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean Product Charts Extension
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
(cd "$DG" && sha256sum --check --strict -) < "$S/input.sha256"
lean -j1 -DwarningAsError=true --run "$S/Extract.lean" "$DG" "$S" "$W"
(cd "$W" && sha256sum --check --strict -) < "$S/output.sha256"
for unit in Product Charts Extension; do
  lean -j1 -DwarningAsError=true -R "$W" -o "$W/$unit.olean" "$W/$unit.lean" \
    > "$W/$unit.log" 2>&1 || { grep 'error' "$W/$unit.log" | head -25; exit 1; }
done
awk '/^Omega path Poincare.from_planar / {print $NF}' "$W/Extension.log" |
  LC_ALL=C sort > "$W/dependencies.txt"
cmp landmarks/poincare/isotopy/dependencies.txt "$W/dependencies.txt"
awk '/^Omega path Poincare.smooth_of_planar / {print $NF}' "$W/Extension.log" |
  LC_ALL=C sort | cmp "$width/smooth.txt" -
```
