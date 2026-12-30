# Extinction from finite observations

[WidthObservation](WidthObservation.lean) proves
`Poincare.Width.controlled : Histories → Isotopy.Controlled`.
The input permits histories with zero events. It never requires the
last stage to be empty. A smooth compact simply connected input first
receives an orientation by the pinned manifold orientation theorem.

For each closed oriented simply connected stage, `Histories` asks for
two constants c and A. At each positive integer horizon H there must be

* an observation starting diffeomorphically at that stage, with strictly
  increasing times starting at zero and ending at or before H,
* a spherical cut and cap transition at each event whose discarded
  components have standard presentations, and
* for each component still present at H, a scalar comparison record
  with those same constants.

The histories may differ across horizons. Their time indexing follows
the [observed history](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/EventData/Defs.lean#L134)
and [observation tower](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ObservationTower/Defs.lean#L26).
The record fields match
[ObservedComparisonRecord](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Extinction/Families/ObservedComparison.lean#L39).

## The barrier

The nonnegative width W starts below A and obeys
$$
D^+W(t) \le -2\pi + \frac{3 W(t)}{4(t+c)}
$$
between events. Here c is positive. At an event the value is at most
the incoming lower limit. Right continuity holds even at events.

[WidthBarrier](WidthBarrier.lean) compares W directly to
$$
B_\varepsilon(t) = K(t+c)^{3/4}-(8\pi-\varepsilon)(t+c).
$$
At a contact point the derivative of this comparison function exceeds
the upper bound for W by ε/4. Right continuity gives an initial interval
of strict separation for each positive ε. Mathlib's one-sided comparison
theorem extends the estimate to the open interval. The incoming condition
takes it across the next event, and sending ε to zero gives `slab`.

[WidthControl](WidthControl.lean) chooses K so that B₀(0) = A. The
[Omega event proof](../events/) propagates the comparison through
all events and the final interval. The exact solution is nonnegative
precisely up to
$$
H_* = \left(c^{1/4} + \frac{A}{8\pi c^{3/4}}\right)^4 - c.
$$
The `sharp` control constructs a zero-event comparison record for
every positive horizon at or below this threshold when c > 0 and
A ≥ 0. This establishes sharpness for the scalar assumptions only.
Choosing an integer H strictly above $H_*$ rules out every surviving
component. Since the initial stage was nonempty, that observation
must have at least one event. Its stages and transitions give the
required finite extinct trace.

## Remaining geometric work

The current build has no flow metrics or Ricci flow construction.
It still requires the finite histories, completed surgeries, control
of discarded components and the geometric estimates producing the
comparison records with uniform parameters. In particular it does
not generate `Histories` or establish the full Poincaré theorem.

At pin 260d78bde1734eea2c25ed8b015c254d680f481f the source for
[controlled extinction](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Extinction/Existence.lean#L19)
calls the uniform debit surgery theorem and the canonical neighborhood
theorem. Its [trace projection](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ControlledExtinction.lean#L49)
produces a controlled extinct trace. This describes the source. The
local checks do not build those analytic dependencies.

[The metric reduction](../metric/) constructs the initial metric,
bounds and comparison records from slab and surgery estimates.

## Two conclusions

[WidthEndpoints](WidthEndpoints.lean) checks the two applications.

* `smooth` needs histories and the [shell extension](../shell/).
  No PL assumptions are needed when the input already has a smooth atlas.
* `topological` needs histories and smoothing. It uses the
  [one-point invariant](../recognition/) and makes no shell assumption.
  With PL approximation and compact PL smoothing in dimension three,
  `target` obtains the frozen MathDB statement.

The smooth proof reaches 26 saved Omega declarations. The topological
proof reaches 27, adding the inverse ray law. The MathDB statement
reaches 32. The five additional declarations enter through compactness,
simple connectivity of the sphere and PL smoothing. The barrier argument
and geometry are Lean proofs.

## Replay

Keep the search path from [recognition](../recognition/#replay),
[shell extension](../shell/#replay) and [events](../events/#replay)
in the same session. Run from the Proofs root. The first comparison
checks all scalar inputs against the pinned source. The only change
to their text is a shorter reference to `UpperRightDiniLE`.

```bash
set -euo pipefail
src=landmarks/poincare/width
release=.out/upstream/differential-geometry-4.36
revision=260d78bde1734eea2c25ed8b015c254d680f481f
width=$(mktemp -d .out/poincare/width.XXXXXXXX)
{
  git -C "$release" show "$revision:DifferentialGeometry/Analysis/Calculus/DiniComparison.lean" |
    sed -n '17,19p'
  git -C "$release" show "$revision:DifferentialGeometry/Analysis/ODE/ScalarComparison.lean" |
    sed -n '20,32p' | sed 's/DifferentialGeometry.Analysis.Calculus.UpperRightDiniLE/UpperRightDiniLE/'
  git -C "$release" show "$revision:DifferentialGeometry/Analysis/ODE/ScalarThreshold.lean" |
    sed -n '17,18p'
} > "$width/definitions"
sed -n '/^def UpperRightDiniLE/,/^  (c \^/p' "$src/WidthBarrier.lean" | cmp "$width/definitions" -
units=(WidthBarrier WidthControl WidthObservation WidthEndpoints)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$width:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$width/"
  lean -j1 -DwarningAsError=true -R "$width" -o "$width/$unit.olean" \
    "$width/$unit.lean" > "$width/$unit.log" 2>&1 ||
    { head -30 "$width/$unit.log"; exit 1; }
done
for result in smooth topological target; do
  awk -v root="Poincare.Width.$result" '$1=="Omega" && $2=="path" && $3==root {print $NF}' \
    "$width/WidthEndpoints.log" | LC_ALL=C sort > "$width/$result.txt"
done
{
  cat landmarks/poincare/recognition/dependencies.txt
  printf 'Transported.%s\n' event_bound event_step event_gap final_gap
} | LC_ALL=C sort | diff -u - "$width/target.txt"
{
  cat "$width/topological.txt"
  printf 'Transported.%s\n' avoid retract_unique precompose distance_lt_double inverse_bound
} | LC_ALL=C sort | diff -u - "$width/target.txt"
{ cat "$width/smooth.txt"; echo Transported.retract_ray; } |
  LC_ALL=C sort | diff -u - "$width/topological.txt"
```

The scalar definitions in WidthBarrier are adapted under Apache 2.0
from DifferentialGeometry, copyright 2026 The DifferentialGeometry
contributors. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

## Full dependency graphs

| Conditional theorem | Declarations | Expression nodes | Check |
| --- | ---: | ---: | --- |
| [Width.smooth](smooth.json) | 63,437 | 24,189,179 | Graph traversal |
| [Width.target](target.json) | 73,508 | 28,101,202 | Graph traversal and fresh kernel replay |

The target replay took 1,371.796 seconds in the kernel. The whole process
used 1,042.188 seconds of user CPU and 44.092 seconds of system CPU
in one run under concurrent load. Both graphs reach `propext`,
`Classical.choice` and `Quot.sound`. The history and recognition
hypotheses are arguments to the theorems and still need proofs.

Keep `width` and the search path above. Compile the
[dependency walker](../../../tools/dependencies/#recheck-the-dependency-graph)
in `build`, then run these commands from the Proofs root.

```sh
set -eu
for name in smooth target; do
  "$build/closure" "$PWD/$width" WidthEndpoints --summary "Poincare.Width.$name" > "$width/$name.json"
  cmp "landmarks/poincare/width/$name.json" "$width/$name.json"
done
time "$build/closure" "$PWD/$width" WidthEndpoints --replay Poincare.Width.target > "$width/replay.json"
cmp "$width/target.json" "$width/replay.json"
```
