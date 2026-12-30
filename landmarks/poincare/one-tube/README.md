# One separating tube

Given a transition `E` and tube `a`, assume that π₁ is trivial on the
source component containing `a`, and that no other tube is in that
component. Other components may be cut or discarded.

[Ends.lean](Ends.lean) proves that exactly **two** capped components
arise from this component. [Direct.lean](Direct.lean) proves a
homeomorphism between the source component and the release's
[adjunction space](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/Attachment/Defs.lean#L40)
of those components punctured by their actual cap balls of radius ¼.
For each tube direction `z ∈ S²`, identify the boundary points

```text
cap (a,false) (¼ • (attaching (a,false))⁻¹ z)
cap (a,true)  (¼ • (attaching (a,true))⁻¹ z)
```

This is the topological two-piece reconstruction. No handle factor,
global connectedness or decomposition theorem is assumed. The
[extinction split](../extinction/Trace.lean) still requires a smooth
diffeomorphism to the canonical connected sum. In particular, we have
not proved that the piecewise radial maps are smooth across seams or
matched the oriented charts. The [leaf decomposition](../leaf/) handles a single split with any
positive number of tubes on the component.

## Argument

* The [bridge theorem](../separation/) distinguishes the endpoints. A
  continuous component label on the core extends over each cap. In the
  other direction a capped component missing all ends would give a
  locally constant detector on the source, true there and false at the
  tube midpoint. This proves exhaustiveness. The set `associated`
  follows [cappedCutComponents](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCapReconstruction.lean#L165).
* [Puncture.lean](Puncture.lean) identifies the two closed complements
  of the full open caps with the corresponding core. [Joint.lean](Joint.lean)
  attaches the closed cylinder to the punctures. Compactness makes the
  surjection a quotient map. Its only nontrivial fibres pair boundary
  points with their prescribed ends.
* [Annulus.lean](Annulus.lean) sends a half-cylinder coordinate
  `t ∈ [0,1]` to radius `(1 + 3t)/4`. [Sides.lean](Sides.lean) proves
  that this fills the annulus with exactly the same identifications
  as the collared presentation. Each side now has a smaller hole and
  the two sides meet only at their new inner spheres.

## Replay

After the [separation check](../separation/), keep its `out` variable and
run one Lean process. Concatenation avoids loading the same imports six
times. The proof uses the saved Omega walk argument through separation.
All new geometry here is Lean.

```sh
set -eu
src=landmarks/poincare/one-tube
sep=${out:?Set out to the separation replay directory relative to the repository}
cmp landmarks/poincare/separation/dependencies.txt "$sep/dependencies.txt"
tube=$(mktemp -d .out/poincare/one-tube.XXXXXXXX)
deps=$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/$sep:$PWD/.out/poincare/atlas/replay/build:$PWD/.out/poincare/homology/build:$deps"
{
  cat "$src/Ends.lean"
  for name in Puncture Joint Annulus Sides Direct; do
    sed '/^import /d' "$src/$name.lean"
  done
} > "$tube/OneTube.lean"
nice -n 10 lean -j1 -DwarningAsError=true "$tube/OneTube.lean" > "$tube/proof.log"
grep -- "-> Transported\.path_constant$" "$tube/proof.log"
grep -- "-> Transported\.advance$" "$tube/proof.log"
```

As a negative control, replace the second punctured component by a
second copy of the first. The same proof must fail.

```sh
sed 's/(mouth E a true) ≃ₜ/(mouth E a false) ≃ₜ/' "$tube/OneTube.lean" > "$tube/Wrong.lean"
if nice -n 10 lean -j1 -DwarningAsError=true "$tube/Wrong.lean" > "$tube/wrong.log" 2>&1; then exit 1; fi
grep -F "error: Type mismatch" "$tube/wrong.log"
grep -F "AdjunctionSpace (mouth E a false) (mouth E a false)" "$tube/wrong.log"
```
