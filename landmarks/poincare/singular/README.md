# Smoothing isolated radial singularities

`Poincare.Singular.one_ball` proves the conclusion of
[relative approximation](../balls/) for an embedding whose inner
half-ball has only finitely many exceptional points, each with the local
form below. There is no assumption on the other points beyond the original
regularity on C and regularity on the rest of the inner half-ball.
The proof uses Lean. It does not prove that a general embedding has
this form.

[The saved Omega induction](repair/) combines the individual repairs.
Lean checks the resulting approximation and all the odd-power examples
again, with the new induction in their compiled proofs.

## Local form

Near an exceptional point z, write p(x) = k(F(g(x))) where
F(v) = w(‖v‖²) v. The real weight w is smooth, nondecreasing on the
nonnegative axis, zero at zero and positive for positive arguments.
The input coordinate g is an ambient homeomorphism taking z to the
origin. The map g must be regular near z and k must be regular at the
corresponding image points. Regularity means smoothness and injectivity
of the derivative. The derivative of p at z is zero. Its inverse cannot
be differentiable at p(z).

## The construction

* [RadialProfile.lean](RadialProfile.lean) proves that F is a homeomorphism by comparing
  radii, using the intermediate value theorem on rays and proving properness.
  It replaces the squared radius s by
  η + (s − η) Θ(s/η − 1), where Θ is Mathlib's smooth transition.
  For η positive this is a positive constant up to η, nondecreasing
  everywhere and equal to s from 2η onward. The corrected radial derivative
  is positive definite, including at the center.
* [SingularChart.lean](SingularChart.lean) pulls the change back through g and F. The support
  fits inside an arbitrarily small neighborhood of z. Both values lie
  within ε/2 of p(z) wherever they can differ. Finite induction keeps a
  neighborhood of every remaining exceptional point unchanged.
* `example_repaired` and `example_fails` apply this to the maps
  x ↦ ‖x‖²⁽ⁿ⁺¹⁾ x on the ball of radius 1/2 for every natural n.
  The case n = 0 is the radial cubic. `example_source` and
  `example_target` check the doubled domain and the unit target bound.

## Replay

Keep `LEAN_PATH` from [balls](../balls/#replay). The checks guard fresh
module names, standard axioms, proof references and the singular
inverse control. For the homeomorphism definition the checks also inspect
its private auxiliary proofs of the structure fields.

```bash
set -euo pipefail
S=landmarks/poincare/singular
W=$(mktemp -d .out/poincare/singular.XXXXXXXX)
units=(RadialProfile SingularChart)
nice -n 12 lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$S/$unit.lean" "$W/"
  nice -n 12 lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 -DmaxHeartbeats=400000 \
    -R "$W" -o "$W/$unit.olean" "$W/$unit.lean" > "$W/$unit.log" 2>&1 ||
    { grep 'error' "$W/$unit.log" | head -25; exit 1; }
done
```
