# From a Euclidean shell to smooth attachment

The `Poincare.Binary.binary` proof reduces `Poincare.Isotopy.Binary` to this Euclidean
extension problem. For each smooth diffeomorphism `a : S² ≃ S²`, find
a smooth diffeomorphism `D : ℝ³ ≃ ℝ³` preserving norms, with
`D (r • z) = r • a(z)` for unit `z` and `1/2 ≤ r ≤ 3/2`.
`from_shell` remains conditional on this statement, controlled finite
extinction traces, PL approximation and the compact PL smoothing model.

* The [fixed-pole reduction](../binary/) gives `from_filling`. It needs an
  automorphism of the retained hemisphere, smooth in its interior, with
  a prescribed change of angle for collar radii `1 ≤ r < 3/2`.
* `shell_extends` obtains that homeomorphism by conjugating
  `x ↦ 2 • D (x / 2)` through `capPoint`. The collar becomes radius
  `1/r` after rescaling. Its range lies in the given shell.
* `orthogonal` handles all angles induced by a linear isometry directly,
  on arbitrary smooth spherical factors and arbitrary marked charts,
  without the shell premise.

## Source boundary

At the [pinned release](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Diffeomorph/SphereExtension.lean#L61-L67),
`DifferentialGeometry.Topology.Diffeomorph.exists_norm_preserving_diffeomorph_extension_sphere_collar`
has exactly the conclusion quantified in `Shell`. The replay checks the
source digest and keeps the theorem as an explicit input. The source
proof is outside this replay.

The [planar reduction](../extension/) proves this shell theorem from
`Topology/Manifold/CompactPlanarIsotopy.lean:14–21`, existence of a
uniformly compactly supported smooth isotopy of a compactly supported
plane diffeomorphism to the identity. It is used at
`Topology/Manifold/SphereOrientationIsotopy.lean:120` to obtain
`sphere_isotopy_iff_positive_radial_derivative` at line 334. The positive
case of `SphereExtension` uses this and the product collar from
`Topology/Diffeomorph/SphereIsotopy.lean:311`. Its negative case composes
with the antipodal map.

## Replay

Start with the completed [binary replay](../binary/). The signature
comparison unfolds the theorem binder and strips the start of its proof.
[Shell.lean](Shell.lean) rejects an uncorrected determinant sign and a missing inverse.
It exhibits a radius where omitting the half-scale takes the point outside
the shell. The endpoint audit checks direct proof-body dependencies and
recomputes saved Omega reachability through `from_leaf_gluing`.

```bash
set -euo pipefail
# Keep LEAN_PATH from the preceding binary replay, including Normalize.olean.
S=landmarks/poincare/shell
DG=.out/upstream/differential-geometry-4.36/DifferentialGeometry
W=$(mktemp -d .out/poincare/shell.XXXXXXXX)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean Shell
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
release="$DG/Topology/Diffeomorph/SphereExtension.lean"
echo "6c332c9e7d94b09503e3b0cc92d676b95e56fb781b569b8a086d8721d4b4ca97  $release" | sha256sum -c -
cmp <(sed -n '22,23p;62,65{62s/^    (\(.*\)) :$/  ∀ (\1),/;65s/ := by$//;p;}' "$release") \
    <(sed -n '/^local notation/p;/^  ∀ (f : S2/,/^        D (r •/p' "$S/Shell.lean")
cp "$S/Shell.lean" "$W/"
lean -j1 -DwarningAsError=true -R "$W" -o "$W/Shell.olean" "$W/Shell.lean" \
  > "$W/Shell.log" 2>&1 || { head -50 "$W/Shell.log";exit 1; }
awk '/^Omega path Poincare.from_shell / {print $NF}' "$W/Shell.log" |
  LC_ALL=C sort > "$W/dependencies.txt"
cmp landmarks/poincare/isotopy/dependencies.txt "$W/dependencies.txt"
```
