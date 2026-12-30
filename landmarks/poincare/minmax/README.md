# Width from families of slices

A [presentation](Minmax.lean) of a width $w$ gives a cost for each slice
of each admissible family. The width is the greatest lower bound of the
uniform upper bounds on individual families. Neither extremum has to
be attained.

## The comparison

Suppose that for every $η>0$ we can replace each family by one whose
slice costs satisfy $y_k ≤ c x_k + d + η$ simultaneously for all $k$,
where $c≥0$. Then the new width is at most $cw+d$.

[Omega](minmax.omg) chooses a family near the infimum, bounds each slice
of its replacement, and passes from the family to the new width before
removing the tolerance. [Lean](ReceiveMinmax.lean) checks the three
saved bodies. To instantiate them on real costs, allow the original
family and the replacement the same error $η=ε/(1+c)$. The combined
error is exactly $ε$, even for $c=0$.

The order of the choices matters. For two families indexed by a Boolean,
charge one when the family index equals the slice index and zero otherwise.
The width is one even though every slice separately admits a zero-cost
choice. See `separate_choices_fail`.

## Time dependence

* Two-way comparisons with $c=L^2$ and additive error tending to zero
  give continuity as $L$ tends to one.
* At a cut, the forward comparison alone suffices. Divide the outgoing
  width minus the error by $L^2$ near the cut. This gives a convergent
  lower bound for the incoming width and hence the bound on its limit
  inferior in the extended reals. A fixed loss of one admits a jump
  from zero to one.
* Forward comparisons with coefficients starting at one and zero and
  right derivatives $-ρ$ and $-2π$ give the required upper right
  difference quotient bound. This step can use uniform bounds on
  whole families when individual slices are too small to decrease.

The geometric model is [the pinned class width](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/MinimalSurface/Width/ClassWidth.lean)
and its [Lipschitz comparison](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Geometry/MinimalSurface/Width/Comparison.lean#L125).
Constructing the families, their areas and the geometric replacements
remains open.

## Replay

Use [metric](../metric/#replay) with its Lean path, receiver and pinned
Omega compiler. Start with only `main.omg` in the build directory because
sibling sources affect the package identity. The two mutations reverse
the cost comparison in Omega
and change the Lean body without changing the type.

```bash
set -eu
src=landmarks/poincare/minmax
minmax=$(mktemp -d .out/poincare/minmax.XXXXXXXX)
units=(ReceiveMinmax Minmax)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
receiver="$PWD/receiver/target/debug/examples/definitions"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
cat "$src/minmax.omg" receiver/envelope.omg > "$minmax/main.omg"
manifest="$PWD/$src/artifacts.sha256"
(
  cd "$minmax"
  "$omega" --emit-psi proof.psi main.omg
  "$receiver" module proof.psi > minmax.json
  sha256sum -c "$manifest"
)
export LEAN_PATH="$PWD/$minmax:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$minmax/"
  lean -j1 -DwarningAsError=true -DmaxHeartbeats=600000 -R "$minmax" -o "$minmax/$unit.olean" \
    "$minmax/$unit.lean" > "$minmax/$unit.log" 2>&1 || { head -35 "$minmax/$unit.log"; exit 1; }
done
sed 's/mono(before(source,k),budget,near(k))/mono(budget,before(source,k),near(k))/' \
  "$minmax/main.omg" > "$minmax/Wrong.omg"
if "$omega" --check "$minmax/Wrong.omg" > "$minmax/wrong.log" 2>&1; then
  exit 1
else
  test "$?" = 1
fi
grep -F 'slice_bound' "$minmax/wrong.log" | grep -F ArgumentTypeMismatch
sed 's/mono _ _ (near k)/id (mono _ _ (near k))/' \
  "$src/ReceiveMinmax.lean" > "$minmax/Detour.lean"
if lean -j1 -DwarningAsError=true "$minmax/Detour.lean" > "$minmax/detour.log" 2>&1; then exit 1; fi
grep -F 'different compiled proof body for Poincare.Width.Minmax.Reference.slice_bound' \
  "$minmax/detour.log"
```
