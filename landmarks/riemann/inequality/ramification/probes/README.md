# Testing infinitely many twists

A single family of at most $t$ actual probes on a target of dimension
$t$ can describe an infinite intersection of local lattices. This needs
a hypothesis about determinant sizes. The common family can depend on
the place.

## Two hypotheses

Write each functional as a column of coefficients. The family must
separate points, so some $t$ columns are independent. The nonzero
absolute determinants of all $t$-column selections must belong to a
nonincreasing sequence indexed by the natural numbers. A [common denominator](levels/)
over one ring of integers suffices for the size hypothesis. [RowSelection](RowSelection.lean)
chooses the first attained level. No enumeration of twists is required.

[MaximalTests](MaximalTests.lean) uses Cramer's rule to express every
omitted probe in the chosen basis with integral coefficients. The
[Omega argument](span.omg) transfers membership in any stable submodule
from the generators to every such combination. Use the submodule of
rows whose evaluation on a given vector has absolute value at most
$b$. This works simultaneously for **every** vector and every $b≥0$.

[InfiniteBound](InfiniteBound.lean) applies this fact to every row of
a proposed clearing matrix. For finitely many translates the
[weighted minor criterion](../minors/) now holds with infinitely many
probes. The same matrix, cap and exponent work before and after
selection. The existential proof makes no claim of efficient enumeration.

## Application to twists

[JointProbes](JointProbes.lean) takes all rows of the
[completed gauges](../../places/metrics/Tower.md) over twists allowed
at one place. Any one allowed twist separates points. The auxiliary
data provide one. Under the determinant hypothesis, `Tower.intersection`
gives exact membership in the intersection, and `Tower.localTests`
recovers the finite tests needed by the [arithmetic criterion](../minors/)
from bounds on the original rows. The determinant hypothesis and
weighted inequalities for the intended gauges are still needed.

## Replay

Keep the [minor replay](../minors/#replay) and [tower modules](../../places/metrics/Tower.md)
with their dependencies on `LEAN_PATH`. Run from the repository root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean \
  ReceiveSpan MaximalTests RowSelection InfiniteBound JointProbes CommonChecks
log=$(mktemp)
lean -j1 -DwarningAsError=true --run "$src/Replay.lean" --probes > "$log"
cat "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -s "$out/CommonChecks.olean"
export LEAN_PATH="$out:$LEAN_PATH"
```

The replay checks the [independent Lean terms](ReceiveSpan.lean),
rejects using coefficient integrality in place of a generator test
in Omega, and rejects a redundant identity in Lean.
[CommonChecks](CommonChecks.lean) follows the proof dependencies and
checks the axiom sets.
