# Scalar comparison on a compact slab

Suppose a continuous scalar function $R$ on $[a,b]\times X$ starts
above $B(t)=-3/(2(t+c))$, where $c>0$ and $a\ge0$. At a negative
spatial minimum assume only that its left time derivative exists and
is at least $2R^2/3$. Then $R(b,x)\ge B(b)$ everywhere on the compact
space $X$.

[Minimum.lean](Minimum.lean) minimizes $R-B$ on the entire rectangle.
If the minimum is negative it occurs after the initial time. There $R$
is spatially minimal, and the left derivative of the gap is nonpositive,
even when the minimum occurs at $b$. But $R<B<0$ implies
$B^2<RB<R^2$. Since $B'=2B^2/3$, [Omega](minimum.omg) combines
the two sign reversals with the derivative inequalities to obtain a
contradiction. No time derivative at the initial endpoint is needed.

## From the scalar equation

[ScalarReaction.lean](ScalarReaction.lean) gives a sufficient local
condition. In three dimensions write the scalar as a trace, and its
time derivative as the sum of three second derivatives plus twice
the sum of squares of the nine matrix entries. At a spatial minimum
the three symmetric second differences are nonnegative. The squared
trace is at most three times the sum of squares. The identity matrix
shows that replacing three by two fails.

`EquationAt` lists these identities and limits explicitly. Its curves
can be instantiated by geodesics in the frame directions. The geometric
identification with the Ricci tensor and the proof of the evolution
equation are still required. A constant negative scalar shows that
continuity and the initial estimate alone do not suffice.

## Ordinary second derivatives

[ClassicalEquationAt.equation](ScalarDerivatives.lean) constructs the fixed-time symmetric limits in
`Poincare.Width.Scalar.EquationAt` from local C² scalar restrictions to three
curves through the point. It assumes the trace identity and the evolution law

    ∂ₜ R = ∑ᵢ (R ∘ γᵢ)″(0) + 2 ∑ᵢⱼ Ricᵢⱼ²

with a left derivative in time. The curves and the identification of this sum
with the geometric Laplacian remain inputs.

For a scalar restriction f, put g(h) = f(h) + f(−h) − 2f(0). Both g(0)
and g′(0) vanish. Cauchy’s mean value theorem gives g(h)/h² = g′(u)/(2u)
at some 0 < u < h. The right side tends to g″(0)/2 = f″(0).
`ClassicalEquationAt.minimum` then uses the existing trace bound.
`right_derivative_insufficient` checks the function max(−h,0), whose right
derivative is zero while its symmetric quotient is 1/h for h > 0.

## Replay

Use the pinned compiler, receiver, Mathlib and `LEAN_PATH` from the
[isotopy replay](../isotopy/#replay). Run from the Proofs root.

```bash
set -eu
src=landmarks/poincare/minimum
minimum=$(mktemp -d .out/poincare/minimum.XXXXXXXX)
units=(ReceiveMinimum Minimum ScalarReaction ScalarDerivatives)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
receiver="$PWD/receiver/target/debug/examples/definitions"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
cat "$src/minimum.omg" receiver/envelope.omg > "$minimum/main.omg"
manifest="$PWD/$src/artifacts.sha256"
(
  cd "$minimum"
  "$omega" --emit-psi proof.psi main.omg
  "$receiver" module proof.psi > minimum.json
  sha256sum -c "$manifest"
)
export LEAN_PATH="$PWD/$minimum:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$minimum/"
  lean -j1 -DwarningAsError=true -DmaxHeartbeats=600000 -R "$minimum" -o "$minimum/$unit.olean" \
    "$minimum/$unit.lean" > "$minimum/$unit.log" 2>&1 || { head -35 "$minimum/$unit.log"; exit 1; }
done
sed 's/reverse_right(x,b,b,below,negative)/reverse_right(x,b,x,below,negative)/' \
  "$minimum/main.omg" > "$minimum/Wrong.omg"
if "$omega" --check "$minimum/Wrong.omg" > "$minimum/wrong.log" 2>&1; then
  exit 1
else
  test "$?" = 1
fi
grep -F 'minimum_growth' "$minimum/wrong.log" | grep -F ArgumentTypeMismatch
sed 's/compose _ _ _ growth contact/id (compose _ _ _ growth contact)/' \
  "$src/ReceiveMinimum.lean" > "$minimum/Detour.lean"
if lean -j1 -DwarningAsError=true "$minimum/Detour.lean" > "$minimum/detour.log" 2>&1; then exit 1; fi
grep -F 'different compiled proof body for Poincare.Width.Scalar.Reference.minimum_growth' \
  "$minimum/detour.log"
```

The negative checks give Omega the wrong negative multiplier and
give the [Lean reference](ReceiveMinimum.lean) an extra identity.
The latter tests the actual proof body at the same type.
