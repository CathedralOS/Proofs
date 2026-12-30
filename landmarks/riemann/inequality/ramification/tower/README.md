# One tower for all estimates

[Criterion.fromTower](FromTower.lean) has the same five conditional
conclusions as [Criterion.fromMinors](../minors/). It constructs
the detecting probes, positive metric, local pairings and determinant
comparison from data about one tower of evaluations. The uniform
cutoff and prime remainder coefficient $2+10^{-50}$ are unchanged.

## How the inputs fit together

[Realized](TowerEstimates.lean) requires the following for each
admissible record. These are open mathematical obligations.

| Data | Use |
| --- | --- |
| [Projection factors and estimates](../../places/metrics/TowerPresentation.lean) | Fix the raw lift, moment bounds, prime gains and errors. |
| [Evaluation tower](../../places/metrics/TwistedMetric.lean) | Use injective evaluations, integer coefficient rows and adjoint-compatible local gauges to define the target and all its twists. |
| [Auxiliary family](../../places/metrics/HeckeRealization.lean) | Supply scaled spanning vectors, shortness, chain estimates, the main term and stage operators. |
| [Rallis data](../../places/metrics/RallisProduct.lean) | Prove the single-step and ordered-chain identities, normalization, positivity and equality of generalized eigenspace dimensions. |
| [Supported primes](../probes/) | Establish discrete determinant sizes of the joint rows and weighted minor inequalities on the pullback basis. |
| [Other primes](../clearance/) | Clear the divided generator values after applying the dual basis scaled by the individual twist factor. |
| [Archimedean size](../columns/) | Bound the base coefficient energy of each signed column after every translate and field automorphism. |

Each place over a supported prime uses the whole family of allowed
twists. [An Omega proof](../probes/span.omg) transfers the finite tests
to every row in their integral span. At other places the test set may
depend on the twist. [The auxiliary basis](../../places/metrics/CommonProbes.lean)
supplies it without any uniform lower bound on the twist multipliers.

The lift into the metric space is the base evaluation itself. Thus
the metric used in the [volume calculation](../../places/metrics/)
is definitionally the one used for the column bounds.
[TowerInventory](TowerInventory.lean) compares the conclusions to the
previous criterion, audits the axioms and follows both paths through
the proof bodies. The [local graph](../../../criterion/reports/tower.json)
reaches 73 saved Omega definitions among 3,895 local declarations.
The [full graph](../../../criterion/reports/tower-full.json) contains
99,358 declarations and 39,640,649 expression nodes. The premise differs
from the previous criterion, so this comparison measures coverage only.

## Replay

Keep the [probe replay](../probes/#replay) and its dependencies on
`LEAN_PATH` and the compiled dependency walker in `build`. Run from
the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification/tower
reports=landmarks/riemann/criterion/reports
out=$(mktemp -d "$PWD/.out/realized.XXXXXXXX")
units=(TowerEstimates FromTower TowerInventory)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
cp "$reports/minors.json" "$out/"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$out/"
  lean -j1 -DwarningAsError=true -R "$out" -o "$out/$unit.olean" "$out/$unit.lean"
done
cmp "$reports/tower.json" "$out/tower.json"
"$build/closure" "$out" FromTower --summary Criterion.fromTower > "$out/tower-full.json"
cmp "$reports/tower-full.json" "$out/tower-full.json"
```
