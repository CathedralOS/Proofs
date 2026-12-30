# Two twists at a place

The [covolume estimate](../../covolume/) uses the right lattice at a
place $v$ and the left lattice at its conjugate $\bar v$. Both belong
to the twist $c(v)$ chosen **at $v$**. What is the largest local
domain on which both inclusions hold?

Write $L(v,ξ)$ for the integral target vectors at place $v$ and twist
$ξ$. Then the answer is

$$S(v) = L(v,c(v)) \cap L(v,c(\bar v)).$$

* At $v$ the first test gives the right inclusion. At $\bar v$ the
  second test gives the left inclusion because conjugation twice returns $v$.
* Conversely, the right inclusion at $v$ and the left inclusion at
  $\bar v$ force any eligible domain into $S(v)$.

[Omega](selected.omg) proves both implications for an involution.
[SelectedPlaces](SelectedPlaces.lean) uses the first in the covolume
construction. [LargestFamily](LargestFamily.lean) proves maximality and
exhibits a family in dimension one where both twists are allowed but
retaining only the right inclusion fails.

## The local test

[PairTests](PairTests.lean) collects the coordinate rows of the two
[completed gauges](../../places/metrics/Tower.md). **Both are evaluated
at $v$.** Their union has cardinality at most the sum of the two
evaluation dimensions. Passing those rows is equivalent to membership
in $S(v)$. The [weighted minor condition](../minors/) on this finite
set therefore supplies a matrix with the requested cost.

This changes the local domain used for target divisibility. It does
not identify $S(v)$ with the [intersection over all twists](../probes/).
The original family still supplies the auxiliary vectors, pairings
and height estimates, with all their original quantifiers.

## Replay

Keep the [minor modules](../minors/#replay), [tower probes](../../places/metrics/Tower.md)
and their dependencies on `LEAN_PATH`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean \
  ReceiveSelection SelectedPlaces LargestFamily PairTests PairTestsChecks
log=$(mktemp)
lean -j1 -DwarningAsError=true --run "$src/Replay.lean" --selection > "$log"
cat "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -s "$out/PairTestsChecks.olean"
export LEAN_PATH="$out:$LEAN_PATH"
```

The replay compares the two saved proofs against their
[Lean counterparts](ReceiveSelection.lean), rejects a missing conjugation
in Omega and an added identity in Lean, then [checks](PairTestsChecks.lean)
the proof paths and axioms.
