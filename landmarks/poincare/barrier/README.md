# Propagation through surgery

`Poincare.Width.Scalar.Propagation.lower` proves the scalar estimate
−3 / (2(t+c)) ≤ R on every stage, including events and the final
horizon. It uses a positive c and the initial pointwise estimate.
The proof allows zero cuts, loss of components, and an event exactly
at the horizon.

* On a slab, continuity and the evolution inequality at negative spatial
  minima give the estimate before the horizon by `Scalar.slab`.
* At a cut, pass to the left scalar limit on retained points. Any
  nonpositive constant lower bound there must hold on the new stage.
  `Cut.of_points` suffices when every new point has nonnegative scalar
  or dominates one retained scalar. No global identification is needed.
* Finite induction supplies the starting bound on every slab. The final
  endpoint follows by continuity from the left or from the starting
  bound if that slab is a singleton.

The model follows the [pinned scalar barrier proof](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Extinction/Families/SlabScalarLowerBarrier.lean#L140-L158).
`Cut.of_derivatives` obtains the scalar limit by squeezing with an eventual
bound C times the sum of the three metric derivative errors of orders
zero through two, matching lines 327–354 of that argument. Each error
must converge to zero and the estimate is needed only when all three
are below 1/8. C and the neighborhood may depend on the retained point.
The geometric estimate, regular set, scalar evolution and preservation
under the cut remain inputs. Constructing the flow and the cut geometry
is separate work.

## What this gives for Poincaré

[ScalarEndpoints](ScalarEndpoints.lean) applies the comparison to the
metrics in [SlabData](../metric/MetricInput.lean). The new assumption
`Developments` requires the same measurements at all horizons, a finite
history with local width estimates, scalar continuity, the
[frame equation](../minimum/#from-the-scalar-equation) and the cut data
above. The construction of the history is independent of the comparison
constant. The proof derives that constant from the initial metric, then
propagates its bound along the history.

* `Scalar.smooth` also needs [compact planar isotopy](../extension/).
* `Scalar.target` also needs PL approximation and compact PL smoothing.

These are conditional Lean proofs. They reach 27 and 33 saved Omega
declarations respectively. Both use [minimum_growth](../minimum/minimum.omg)
in addition to the dependencies of the [width proof](../width/).

## Replay

Run [minimum](../minimum/#replay), [extension](../extension/#replay)
and [metric](../metric/#replay) in the same session, keeping the
accumulated `LEAN_PATH` and the `width` directory. The checks compare
both Omega dependency lists, guard the Lean axiom sets and verify the
uses of scalar comparison and both left limits. The control
`excludes_drop` rules out replacing an identically zero scalar by a
negative one, even if the regular set is empty.

```bash
set -euo pipefail
src=landmarks/poincare/barrier
barrier=$(mktemp -d .out/poincare/barrier.XXXXXXXX)
units=(ScalarPropagation ScalarEndpoints)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$PWD/$barrier:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$barrier/"
  lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 \
    -DsynthInstance.maxHeartbeats=180000 -DmaxHeartbeats=1000000 \
    -R "$barrier" -o "$barrier/$unit.olean" "$barrier/$unit.lean" \
    > "$barrier/$unit.log" 2>&1 || { head -30 "$barrier/$unit.log"; exit 1; }
done
for result in smooth target; do
  awk -v root="Poincare.Width.Scalar.$result" '$1=="Omega" && $2=="path" && $3==root {print $NF}' \
    "$barrier/ScalarEndpoints.log" | LC_ALL=C sort > "$barrier/$result.txt"
  { cat "$width/$result.txt"; echo Transported.minimum_growth; } |
    LC_ALL=C sort | diff -u - "$barrier/$result.txt"
done
```
