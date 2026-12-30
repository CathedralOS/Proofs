# Changing cap coordinates

[Transition](Transition.lean) constructs a replacement
`SphericalCutCapTransition` from one [change](Sign.lean) per end. A
change is a smooth ambient diffeomorphism of ℝ³ fixing the unit sphere
pointwise and carrying the closed ball onto itself. Neither a sign
certificate nor an isotopy is required.

The cap becomes `oldCap ∘ restrict change`. The source, output,
tubes, capped and discarded manifolds, presentation, core inclusion
and attaching maps stay unchanged. So do the cap images, hence the
retained complement. [Extinction.Step](../extinction/Trace.lean) for
the replacement is definitionally equivalent to the original goal.

## Why change coordinates?

The [previous result](../germ/) proves that at most one constant
speed works for fixed parametrizations. The capping fields
still allow shears. For example, let `Rθ` be rotations around a fixed
axis, with infinitesimal generator `A`. Consider

```text
Dλ(x) = R_{λ(1−‖x‖²)} x.
```

It preserves radius, has inverse `D−λ` and fixes the sphere. At a
unit vector `p` off the axis, the outward derivative is
`p − 2λ A p`. Distinct parameters give linearly independent radial
derivatives. The cap embedding preserves that independence, while the
core ray stays fixed. At most one member of this family could match
that ray by changing its speed. This is a mathematical illustration.
The Lean proof below handles any supplied change. It does not
formalize the rotation example or construct an initial surgery.

## Checked geometry

* [Sign](Sign.lean) proves positivity of the ambient derivative
  determinant. At a boundary point, interpolating linearly between
  the identity and the derivative stays nonsingular. The sign then
  propagates by connectedness.
* [Ball](Ball.lean) restricts the change to a diffeomorphism of the
  manifold with boundary. [Orientation](Orientation.lean) and
  [Cap](Cap.lean) apply the chain rule to both the inclusion in ℝ³
  and the cap. Their derivative comparison preserves the full
  `cap_positive` field for either end.
* [Charts](Charts.lean) takes independent extensions of the core and
  cap into the capped manifold. In polar coordinates the core chart
  `K` agrees with the old tube for `r ≥ 1` at unit speed, and the cap
  chart `B` agrees with the old cap for `r ≤ 1` on their respective
  domains. The transition `B⁻¹ ∘ K` fixes the sphere by `boundary_eq`.
  [Sides](Sides.lean) proves that it takes exterior points outside
  the open ball using `core_cap_intersection`.
* [Glue](Glue.lean) proves that extending this transition as a change
  makes the corrected paste equal to `K` near the sphere, on both
  sides. [Along](Along.lean) obtains the marked smooth quotient
  diffeomorphism at each legal leaf of the corrected run in each
  source component with trivial fundamental group.

## Remaining inputs

[Along](Along.lean) is conditional on two geometric results. Paths
below are relative to the pinned `DifferentialGeometry` source.

* Two independent partial charts per end. The cap side is the target
  of `Topology/Manifold/ClosedBall/Extension.lean:29`. For the core,
  a route is to extend the one-sided map with
  `Topology/Manifold/CompactProductBoundaryExtension.lean:27`, reuse
  the [one-sided rank proof](../germ/Rank.lean), and restrict around
  the compact sphere with
  `Topology/Manifold/LocalDiffeomorph/PartialDiffeomorph.lean:171`.
* Extension of the sphere germ to an ambient change.
  [Isotopy](Isotopy.lean) proves that the statement of
  `Topology/Diffeomorph/SphereGerm.lean:229–245` in dimension three
  suffices. The replay checks this signature. The proof of the full
  isotopy theorem is still an input.

[The collar construction](../collars/) now supplies both charts at
every end. The isotopy remains open. The result preserves cap orientation. Identifying the marked quotient with the
canonical oriented sum and establishing the full split remain open.

## Replay

From the repository root, retain `germ` and `LEAN_PATH` after the
[germ replay](../germ/). This check assembles the cited fragments from
the pinned checkout with [an Omega program](sources/) and checks them with Lean. The path check follows
the same fourteen saved Omega declarations through the previous
proof. All new geometry here is in Lean.

```bash
set -euo pipefail
S=landmarks/poincare/reparametrize
cmp landmarks/poincare/germ/dependencies.txt "${germ:?Keep the germ output directory}/dependencies.txt"
reparametrize=$(mktemp -d .out/poincare/reparametrize.XXXXXXXX)
echo "$reparametrize"
W="$reparametrize"
export LEAN_PATH="$PWD/$W:$PWD/$germ:${LEAN_PATH:?Keep the germ replay environment}"
pin=260d78bde1734eea2c25ed8b015c254d680f481f
checkout=.out/upstream/differential-geometry-4.36
DG="$checkout/DifferentialGeometry"
test "$(git -C "$checkout" rev-parse HEAD)" = "$pin"
git -C "$checkout" diff --exit-code "$pin" -- \
  DifferentialGeometry/Analysis/LinearAlgebra/HyperplaneInterpolation.lean \
  DifferentialGeometry/Analysis/InnerProductSpace/SphereDerivative.lean \
  DifferentialGeometry/Analysis/Calculus/Inverse/CoordinateDerivativeEquiv.lean \
  DifferentialGeometry/Analysis/Calculus/Derivative/Coordinates/JacobianSign.lean \
  DifferentialGeometry/Topology/Embedding/Diffeomorph.lean \
  DifferentialGeometry/Topology/Diffeomorph/SphereGerm.lean
sed -n '231,245p' "$DG/Topology/Diffeomorph/SphereGerm.lean" |
    sed 's/\bE\b/Space/g; s/\bsphere /Metric.sphere /g; s/(h\([a-zA-Z]*\) :/(_h\1 :/g; s/) :$/),/; s/ := by$//' > "$W/isotopy.txt"
sed -n '10,24p' "$S/Isotopy.lean" | cmp - "$W/isotopy.txt"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
src=landmarks/poincare/reparametrize/sources
checkout=.out/upstream/differential-geometry-4.36
blobs=$pin:DifferentialGeometry
git -C "$checkout" show "$blobs/Topology/Embedding/Diffeomorph.lean" \
  "$blobs/Analysis/LinearAlgebra/HyperplaneInterpolation.lean" \
  "$blobs/Analysis/InnerProductSpace/SphereDerivative.lean" \
  "$blobs/Analysis/Calculus/Inverse/CoordinateDerivativeEquiv.lean" \
  "$blobs/Analysis/Calculus/Derivative/Coordinates/JacobianSign.lean" \
  "$blobs/Topology/Diffeomorph/SphereGerm.lean" > "$W/sources"
echo "$(cat "$src/input.sha256")  $W/sources" | sha256sum -c -
(cd "$src" && nice -n 8 "$omega" run build.omg) < "$W/sources" > "$W/output"
echo "$(cat "$src/output.sha256")  $W/output" | sha256sum -c -
mv "$W/output" "$W/Derivatives.lean"
{
  echo 'import Derivatives'
  for file in Sign Ball Orientation Cap Transition; do
    sed '/^import /d' "$S/$file.lean"
  done
} > "$W/Transition.lean"
{
  echo 'import Transition'
  for file in Charts Sides Glue Isotopy Along; do
    sed '/^import /d' "$S/$file.lean"
  done
} > "$W/Reparametrize.lean"
for file in Derivatives Transition Reparametrize; do
  nice -n 8 lean -j1 -DwarningAsError=true -R "$W" -o "$W/$file.olean" \
      "$W/$file.lean" > "$W/$file.log"
done
awk '/^Omega path Poincare.Reparametrize.along / {print $NF}' "$W/Reparametrize.log" |
  LC_ALL=C sort > "$W/dependencies.txt"
cmp landmarks/poincare/germ/dependencies.txt "$W/dependencies.txt"
cat "$W/Reparametrize.log"
```

The negative controls use the inverse derivative in the inclusion
square and try to infer a core point from the interior side of the
ball. Both must be rejected.

```bash
{
  echo 'import Reparametrize'
  sed -n '/^namespace /,/^variable (d : Change)/p' "$S/Orientation.lean" |
    sed '/^theorem map_trans /,/^variable (d : Change)/{ /^variable (d : Change)/!d; }'
  sed -n '/^theorem square /,/^$/p' "$S/Orientation.lean" |
    sed 's/^theorem square /theorem wrong_inverse /;s/fderiv ℝ d.φ x.val/fderiv ℝ d.φ.symm x.val/'
  sed -n '/^variable {M Q /,/^$/p' "$S/Sides.lean"
  sed -n '/^theorem outer_core /,/^$/p' "$S/Sides.lean" |
    sed 's/^theorem outer_core /theorem wrong_side /;s/1 ≤ ‖x‖/‖x‖ ≤ 1/'
  echo 'end Poincare.Reparametrize'
} > "$W/Wrong.lean"
if nice -n 8 lean -j1 -DwarningAsError=true "$W/Wrong.lean" > "$W/wrong.log" 2>&1; then exit 1; fi
grep -F 'd.φ.symm' "$W/wrong.log"
grep -F 'linarith failed' "$W/wrong.log"
```
