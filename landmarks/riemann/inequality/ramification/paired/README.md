# Two twists per place

[Criterion.fromSelected](FromSelected.lean) derives the five Riemann and
Dirichlet conclusions from a common cutoff and [tower data](ChosenTower.lean).
It still needs the lift, compatible local gauges, auxiliary vectors, Hecke
estimates, Rallis identities and signed-column bounds
[described here](../tower/#how-the-inputs-fit-together). All must work
for the same tower. These are **open assumptions**.

## Local test

For each place $v$, take the twist chosen there and the twist chosen at
its conjugate. Evaluate both at $v$. Collect their coordinate rows,
then evaluate each row on every group translate of the fixed basis
of the source lattice. The only local size hypothesis is the
[weighted minor bound](../selection/PairTests.lean) for this finite
matrix, at **every** place. Outside the prime support the allowed
factor is one. [A single pivot and its column replacements](../exchange/)
give an equivalent finite certificate for these minor bounds.

The [two-sided pairing](../selection/) makes this sufficient. The
[adaptive estimate](SelectedCost.lean) uses the larger target lattice
for divisibility and the original family for all auxiliary and Hecke
estimates. [SelectedTower](SelectedTower.lean) and
[SelectedSystem](SelectedSystem.lean) specialize the estimate to the
tower and the arithmetic source. The remainder coefficient stays
$2+10^{-50}$. No discreteness of joint determinant sizes or separate
generator clearance is assumed.

The [local graph](../../../criterion/reports/two-twists.json) reaches
72 saved Omega declarations among 3,429 declarations. The
[full graph](../../../criterion/reports/two-twists-full.json) has
98,852 declarations and 38,799,881 nodes. This theorem has a different
premise from the [tower theorem](../tower/).

## Same statement comparison

[PairBounds](PairBounds.lean) derives the pair condition from the old
inputs. At supported primes it restricts the joint matrix to the selected
rows. Elsewhere it uses the identity matrix supplied by clearance.
[SameTower](SameTower.lean) recovers the original source facts and
feeds the result to `Criterion.fromSelected`. Thus the old hypotheses
suffice. Both routes start from exactly `∃ cutoff, Projection.TowerBounds cutoff`.

| Lean proof | Local declarations | Local nodes | All declarations | All nodes |
| --- | ---: | ---: | ---: | ---: |
| [Original tower](../../../criterion/reports/tower.json) | 3,895 | 4,045,172 | 99,358 | 39,640,649 |
| [Via two twists](../../../criterion/reports/same-tower.json) | 3,684 | 3,706,439 | 99,110 | 39,272,270 |

Against [the frozen tower](https://github.com/CathedralOS/Proofs/tree/98d025d/landmarks/riemann/inequality/ramification/tower),
the new route removes 338,733 local expression nodes (8.37%) and
368,379 nodes including imports (0.93%). The [full comparison](../../../criterion/reports/same-tower-full.json)
finds 99,049 shared declarations. Both proofs use only `propext`,
`Classical.choice` and `Quot.sound`. The [path audit](SameChecks.lean)
confirms the new route uses the saved Omega argument for the conjugate
place and skips the old all-twist row selection. It reaches 72 saved
Omega declarations, down from 73. These are sizes of conditional Lean
proofs, with no claim about speed or the size of an unconditional proof.

## Replay

Run both [selection](../selection/#replay) and [tower](../tower/#replay)
first. Keep their output directories and dependencies on `LEAN_PATH`,
and keep the [compiled walker](../grid/#full-dependency-counts) in `build`.
Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification/paired
reports=landmarks/riemann/criterion/reports
out=$(mktemp -d "$PWD/.out/paired.XXXXXXXX")
units=(SelectedCost SelectedSystem SelectedTower ChosenTower FromSelected PairBounds SameTower SameChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
cp "$reports/tower.json" "$out/"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$out/"
  lean -j1 -DwarningAsError=true -R "$out" -o "$out/$unit.olean" "$out/$unit.lean"
done
for name in two-twists same-tower; do cmp "$reports/$name.json" "$out/$name.json"; done
if "$build/closure" "$out" SameTower --compare Criterion.fromTower Criterion.fromSelected \
    > "$out/different.log" 2>&1; then exit 1; fi
grep 'different theorem statements' "$out/different.log"
"$build/closure" "$out" FromSelected --summary Criterion.fromSelected > "$out/two-twists-full.json"
"$build/closure" "$out" SameTower --compare Criterion.fromTower Criterion.sameTower \
  > "$out/same-tower-full.json"
for name in two-twists same-tower; do cmp "$reports/$name-full.json" "$out/$name-full.json"; done
```
