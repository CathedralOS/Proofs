# From deformed families to extinction

[FamilyEndpoints](FamilyEndpoints.lean) reduces the two Poincaré statements
to `Minmax.Supply` and the [recognition inputs](../barrier/). Its Lean
proofs reach 30 saved Omega declarations for the smooth conclusion
and 36 for the MathDB target.

For each positive integer horizon and each initial metric, supply a
finite history, its metrics and a [min-max presentation](../minmax/)
of each component width. The local hypotheses are

1. Joint scalar continuity, the [ordinary frame equation](../minimum/#ordinary-second-derivatives)
   and [cut data](../barrier/).
2. Simultaneous comparisons of all slices in both directions at nearby
   times, and towards the outgoing component at each cut. The scale
   tends to one and the additive error to zero.
3. The [ramp deformation](Ramps.lean) below for sufficiently short
   forward time intervals.

These are open geometric inputs. The proof derives nonnegativity,
continuity, jump and local slope bounds for widths, then constructs the
records used by the [extinction argument](../width/). The abstract
presentation still needs an interpretation in terms of loops, area and
essential homotopy classes.

The [secant argument](../secants/) supplies planar isotopy in the smooth
case. Its combined proof reaches 32 saved Omega declarations.

## Short loops

After deformation, each loop is short or satisfies an affine area
estimate up to ε. At least one loop has length at least σ, and loops
shorter than ℓ have area at most Cℓ² when 0 < ℓ ≤ σ. Choose

    ℓ = min(σ, 1, ε/(C+1)).

The long loop shows the affine bound on the family, including ε,
is nonnegative. Each short loop costs at most ε, so allowing another
ε puts **all** loops under the same ceiling. Apply the Omega
[min-max argument](../minmax/minmax.omg) to the uniform bounds.
The control `long_needed` shows why the short-loop alternative alone
permits a negative target even for a constant zero-cost family.

This follows the [pinned deformation estimate](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/ClassWidthDeformation.lean#L68-L122).

## Affine width coefficients

For ρ continuous on [t,T], t < T, [Minmax.Affine.coefficients](AffineVariation.lean) checks the
four initial conditions in `Variation` directly on the affine coefficients
of the [pinned width formula](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/Width/Defs.lean#L21-L31).
Writing E(s) = exp(∫ₜˢ ρ) gives

    a(s) = 1 / E(s)       a′(s) = −ρ(s) a(s)
    b(s) = −2π a(s) ∫ₜˢ E   b′(s) = −2π − ρ(s) b(s)

Both derivative identities hold within the entire closed interval.
At t we obtain 1 and 0 with right derivatives −ρ(t) and −2π.
`apply_eq` identifies a(s)z + b(s) with the pinned expression.
`endpoint_control` changes the value of ρ at t alone, showing why
continuity only to the right of t, excluding t itself, is insufficient.

[HalfScalarContinuity](HalfScalarContinuity.lean) specializes to the actual component
half-scalar. Compactness of a connected component gives continuity
of the infimum from joint continuity of the scalar on a slab.
`Observation.halfScalar_window` supplies a closed time window to the
right of each point below the horizon, even when the slab is half-open.
Joint continuity and the simultaneous deformation of the slices remain
geometric inputs.

## Replay

Keep the search paths and `barrier` directory from [propagation](../barrier/#replay)
and [min-max](../minmax/#replay), including the ordinary derivative proofs
from [minimum](../minimum/#replay). Check from the Proofs root.

```bash
set -euo pipefail
src=landmarks/poincare/families
families=$(mktemp -d .out/poincare/families.XXXXXXXX)
units=(AffineVariation HalfScalarContinuity Ramps FamilyEndpoints)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$families:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$families/"
  lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 \
    -DsynthInstance.maxHeartbeats=180000 -DmaxHeartbeats=1000000 \
    -R "$families" -o "$families/$unit.olean" "$families/$unit.lean" \
    > "$families/$unit.log" 2>&1 || { head -30 "$families/$unit.log"; exit 1; }
done
for result in smooth target; do
  awk -v root="Poincare.Width.Minmax.$result" '$1=="Omega" && $2=="path" && $3==root {print $NF}' \
    "$families/FamilyEndpoints.log" | LC_ALL=C sort > "$families/$result.txt"
  { cat "$barrier/$result.txt"; printf 'Transported.%s\n' slice_bound family_bound minmax_bound; } |
    LC_ALL=C sort | diff -u - "$families/$result.txt"
done
```

## Paths through all imports

The [target audit](target.json) follows every compiled import. The graph
contains 74,162 declarations and 28,635,181 expression nodes. Each of the
36 saved Omega declarations is reachable through proof bodies, including
the three from the family comparison. No other declaration under
`Transported` occurs solely through a type or structural dependency.

After the replay above use the [audit walker](../../../tools/dependencies/#check-a-list-of-proof-dependencies)
in `build`. This checks the exact list and emits the paths.

```sh
set -eu
"$build/closure" "$PWD/$families" FamilyEndpoints --audit Poincare.Width.Minmax.target \
  Transported "$families/target.txt" > "$families/target.json"
cmp landmarks/poincare/families/target.json "$families/target.json"
```
