# Discrete determinant sizes

[Infinite twist selection](../) needs the nonzero determinant sizes to
lie on a nonincreasing sequence. [DiscreteRows](DiscreteRows.lean)
proves this as soon as the rows have a common denominator in a ring
with finite quotients whose image is locally integral. The coefficient
ring may be the integers of one number field. The place, field, embedding
and denominator may differ from one application to the next.

* Multiply each entry by the same nonzero scalar $d$. In dimension $t$
  this multiplies every determinant by $d^t$. The determinant of the
  scaled matrix belongs to the coefficient ring.
* [ResidueSizes](ResidueSizes.lean) proves there are finitely many
  distinct sizes above each positive threshold. Choose a power of the
  underlying prime whose size is smaller than that threshold. Two
  entries equal modulo this power have the same size if both lie above
  the threshold, by the ultrametric inequality in both directions.
* Rank each nonzero size by counting the attained sizes at least as
  large. This finite count increases strictly when the size decreases.
  Taking the supremum of the sizes of rank at least $k$, with zero
  added, gives the required sequence.

[SizeChecks](SizeChecks.lean) specializes to rings of integers. It
also proves that the rows $p^{-n}$ in dimension one have no such
sequence. A different denominator for each row is insufficient.

An actual common denominator for the joint gauge probes has yet to
be established. This is just one sufficient condition. It could be
stronger than the size condition, especially for a family of twists
of unbounded conductor.

## Replay

Keep the [probe replay](../#replay) and its dependencies on
`LEAN_PATH`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification/probes/levels
out=$(mktemp -d "$PWD/.out/levels.XXXXXXXX")
units=(ResidueSizes DiscreteRows SizeChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```
