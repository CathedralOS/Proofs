# From a single excursion to compact planar isotopy

The [shell extension](../extension/) needs a compactly supported isotopy
for each compactly supported plane diffeomorphism. `Poincare.from_escape`
replaces that premise by one dynamical assertion. For a complete smooth
nonsingular plane field equal to +1 outside the open unit square, each
trajectory starting in `[0,1) × (0,1)` leaves the closed disk of radius
two at some nonnegative time. The exact Lean premise `Escape` only asks
for a continuous flow with the stated time derivative.

1. Push forward the unit field by a diffeomorphism rescaled into a square.
   A smooth logarithm deforms this field through nonvanishing fields equal
   to +1 near the boundary. Solve their ODEs with smooth parameter dependence.
2. A single excursion forces a right-edge crossing because the horizontal
   boundary lines are invariant and the trajectory cannot leave on the
   left. Reflection gives left-edge coordinates.
3. Use smooth hitting times, invert the flow coordinates and reparametrize
   the strips. Extension by the identity produces a relative square isotopy.
   Rescale to obtain `planar_of_square` and apply the shell proof.

`forward_exit` proves the excursion when the horizontal component stays
positive on the disk. Its positive minimum bounds the travel time by
three divided by that minimum. The intermediate value theorem then gives
`from_vertical`, requiring escape only for fields with a vertical vector
somewhere in the open square. The other inputs are controlled finite
extinction, PL approximation and a compact PL smoothing model.

The [secant argument](../secants/) proves escape for all of these fields.

## Source boundary

The [pinned release](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry)
provides 29 files, grouped in dependency order in `modules.txt`.
`Extract.lean` adapts module headers into imports and local sections.
`Core` abstracts the statement of `SquareFlowIsotopy` lines 18–35 as
`Poincare.SquareFlow`. `Square` supplies that statement. The parameterized
inverse file contributes only lines 1–61.
`Window.lean` proves the chain rule with an abstract primitive before
specializing to the smooth transition. This replaces lines 69–74 of
`IntervalReparametrization` to avoid unfolding the integral during conversion.
`SquareFlowExit` contributes
the right-edge crossing, lines 150–210, with the call on lines 186–187
replaced by the explicit escape hypothesis. The adapter threads this
hypothesis to the reconstruction and square isotopy theorems.
The two Mathlib units in `mathlib.sha256` are compiled unchanged under
the `SquareSource` prefix so the replay can reuse the earlier cache.

## Replay

Start with the [extension replay](../extension/) and retain its `LEAN_PATH`.
The checks guard the axiom sets, verify calls in the elaborated proofs
and compare the paths to the 27 earlier Omega declarations. The new
geometry in this folder is Lean.

```bash
set -euo pipefail
S=landmarks/poincare/square
DG=.out/upstream/differential-geometry-4.36/DifferentialGeometry
ML=.out/upstream/mathlib4/Mathlib
W=$(mktemp -d .out/poincare/square.XXXXXXXX)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean Fields Core Boxes Crossing Square
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
(cd "$DG" && sha256sum --check --strict -) < "$S/input.sha256"
(cd "$ML" && sha256sum --check --strict -) < "$S/mathlib.sha256"
for unit in Dynamics/Flow Analysis/Complex/CoveringMap; do
  mkdir -p "$W/SquareSource/$(dirname "$unit")"
  cp "$ML/$unit.lean" "$W/SquareSource/$unit.lean"
done
nice -n 8 lean -j1 -DwarningAsError=true --run "$S/Extract.lean" "$DG" "$S" "$W"
(cd "$W" && sha256sum --check --strict -) < "$S/output.sha256"
for unit in SquareSource/Dynamics/Flow SquareSource/Analysis/Complex/CoveringMap Fields Core Boxes Crossing Square; do
  options=()
  case "$unit" in Boxes|Crossing|Square) options=(-DmaxSynthPendingDepth=3 -DmaxHeartbeats=600000) ;; esac
  nice -n 8 lean -j1 -DwarningAsError=true "${options[@]}" -R "$W" -o "$W/$unit.olean" "$W/$unit.lean" \
    > "$W/$unit.log" 2>&1 || { grep 'error' "$W/$unit.log" | head -25; exit 1; }
done
awk '/^Omega path Poincare.from_vertical / {print $NF}' "$W/Square.log" |
  LC_ALL=C sort > "$W/dependencies.txt"
cmp landmarks/poincare/isotopy/dependencies.txt "$W/dependencies.txt"
```
