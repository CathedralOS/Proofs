# Coning the attaching map

[AlexanderCone.lean](AlexanderCone.lean) proves `Poincare.Cone.extension`.
A homeomorphism between the unit spheres of two real normed spaces
extends to a norm-preserving homeomorphism of their ambient spaces.
For a unit vector z and any r ≥ 0 the image of r • z is r • f(z).
Off zero use polar coordinates. At zero the bound for continuity
is exact, since input and output have the same norm. Applying the
same construction to the inverse proves both inverse laws.
[Omega](rays.omg) proves cancellation along a fixed ray. The
[receiver](ReceiveRays.lean) checks the saved body against a separate
Lean proof. The application uses this argument at every nonzero point
and checks the center directly.

[ConeShell.lean](ConeShell.lean) specializes this to S² in Euclidean
3-space and the interval [1/2, 3/2] from the
[pinned smooth shell theorem](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Diffeomorph/SphereExtension.lean#L61).
The homeomorphism assertion makes no smoothness claim.

[ConeRigidity.lean](ConeRigidity.lean) checks the limitation at zero.
If the extension is differentiable at the origin then its derivative,
evaluated on each unit vector z, must equal f(z). The right derivative
on the ray proves this. Conversely, agreement with a continuous linear
map on the sphere gives agreement everywhere. In particular changing
even one chord length rules out differentiability of this extension.
A smooth extension agreeing only on a collar can behave differently
near zero.

[ConeControl.lean](ConeControl.lean) tests the direction of the
boundary correction with a cyclic permutation of the three coordinate
axes. Coning the inverse recovers the original point. Coning the
forward map again gives a different point.

## Refilling the quotient

[ConeTransition.lean](ConeTransition.lean) works with the actual
connected-sum quotient. Suppose the far summand with the open marked
ball removed is homeomorphic to a closed ball and the marked boundary
goes onto its sphere as a set.

* `marked` obtains a sphere homeomorphism from the boundary image
  equality and compactness. Coning the inverse of the composite
  attachment corrects the boundary parametrization.
* `refill` pastes that ball into the near factor and proves that
  the quotient is homeomorphic to the near factor by a map which
  fixes its entire punctured piece. The proof uses the quotient
  relations and compactness. The
  [pinned oriented unit law](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/ConnectedSum/UnitLaw.lean)
  treats a special case with an already parametrized filling.

[Recognition](../recognition/) proves the required exterior property
and preserves one regular patch of the resulting homeomorphism at
every step in the induction.

## Replay

Keep [the isotopy replay](../isotopy/#replay) and its dependencies on
`LEAN_PATH`. Run from the Proofs root with the pinned tools.

```bash
set -eu
src=landmarks/poincare/cone
cone=$(mktemp -d .out/poincare/cone.XXXXXXXX)
units=(ReceiveRays AlexanderCone ConeShell ConeRigidity ConeControl ConeTransition)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
receiver="$PWD/receiver/target/debug/examples/definitions"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
cat "$src/rays.omg" receiver/envelope.omg > "$cone/main.omg"
manifest="$PWD/$src/artifacts.sha256"
(
  cd "$cone"
  "$omega" --emit-psi proof.psi main.omg
  "$receiver" module proof.psi > rays.json
  sha256sum -c "$manifest"
)
export LEAN_PATH="$PWD/$cone:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$cone/"
  lean -j1 -DwarningAsError=true -R "$cone" -o "$cone/$unit.olean" \
    "$cone/$unit.lean" > "$cone/$unit.log" 2>&1 || { head -35 "$cone/$unit.log"; exit 1; }
done
sed 's/inward(turn(a))/outward(a)/' "$cone/main.omg" > "$cone/Wrong.omg"
if "$omega" --check "$cone/Wrong.omg" > "$cone/wrong.log" 2>&1; then exit 1; fi
grep -F 'retract_ray' "$cone/wrong.log"
grep -Fq 'ArgumentTypeMismatch' "$cone/wrong.log"
sed 's/(inward (turn a))/(id (inward (turn a)))/' "$src/ReceiveRays.lean" > "$cone/Detour.lean"
if lean -j1 -DwarningAsError=true "$cone/Detour.lean" > "$cone/detour.log" 2>&1; then exit 1; fi
grep -F 'different compiled proof body for Poincare.Cone.Reference.retract_ray' "$cone/detour.log"
```

Omega must reject the forward identity in place of the return identity.
The Lean comparison must detect an extra identity even though the
altered reference still has the right type.
