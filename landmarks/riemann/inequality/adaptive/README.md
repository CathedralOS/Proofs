# Adaptive projection weight

[Projection.adaptive](Adaptive.lean) improves the conditional coefficient
from $2.00001$ to $2+10^{-50}$ with exactly the same
[Hecke inputs](../places/hecke/#what-remains-conditional). For
$L=\log b$, $y=\log x_1$, $H=L/2+y+2$ and $e=faL^3$, the bound is

$$mR \le (4H+23)e = (2L+4y+31)e \le (2+10^{-50})Le.$$

Here $R$ is the total remainder. The excess over two drops by a factor
of $10^{45}$. Neither exact optimality nor existence of the Hecke inputs
is proved. `Criterion.fromAdaptive` retains the five conditional conclusions.

[Rounding down](floor/) reduces the translate price from $2H+4$ to $2H$.
It gives $(4H+15)e$ under the same Hecke assumptions. The extra cost of
the proof is measured separately.

## Where the gain comes from

1. [VariableWeight](VariableWeight.lean) uses the joint projection
   estimate with weight $H-1$. The tangent at $H$ times the full source
   size yields a contraction factor $(2H-1)/(2H)$ before scaling by the
   source-to-target dimension ratio. The preimage error is $3Hε/2$.
2. [AdaptiveFamily](AdaptiveFamily.lean) absorbs that error and the cut
   codimension using $H\exp(2H) \le b^2$.
   Rounding the iterate count costs at most two. Dividing
   by the contraction factor gives a translate budget of $2H+4$ with
   retained fraction $1-4/\exp(2H)$.
3. [AdaptiveCost](AdaptiveCost.lean) uses the five allowances from the
   three Hecke exchanges directly. This saves one unit in the old
   nine-unit estimate, leaving eight. The short vectors cost five,
   completion costs at most one, and the translates cost $4H+8$.
   The retained fraction costs at most one more.
4. [Adaptive](Adaptive.lean) iterates $y\ge10^8\log L$ and
   $\log L\ge6\log y$ twice, obtaining $y\ge 13{,}800{,}000{,}000$.
   Consequently $10^{50}(4y+31)\le y^6\le L$.

[AdaptiveChecks](AdaptiveChecks.lean) verifies the common endpoint type,
axioms and proof paths through 48 saved Omega terms, including the
[Hecke cancellation](../places/hecke/pairings.omg) and the
[iteration](../weighted/Reach.lean). It excludes the old fixed-weight
proof. It also shows why its overhead alone exceeds the new target and
why $2H+3$ cannot absorb the same rounding bound.

## Replay

Complete the [Hecke replay](../places/hecke/#replay) and keep its
`LEAN_PATH`. From the Proofs root with the same pinned Lean and the
[compiled walker](../threshold/#full-dependency-cost) in `$work`

```sh
set -e
src="$PWD/landmarks/riemann/inequality/adaptive"
run=$(mktemp -d "$PWD/.out/adaptive.XXXXXXXX")
cp "$src"/*.lean "$run/"
export LEAN_PATH="$run:$LEAN_PATH"
(cd .out/upstream/mathlib4
 for name in VariableWeight AdaptiveFamily AdaptiveCost Adaptive AdaptiveChecks; do
   nice -n 10 lake env lean -j1 -DwarningAsError=true -R "$run" \
     -o "$run/$name.olean" "$run/$name.lean"
 done)
export LEAN_PATH="$LEAN_PATH:$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)"
nice -n 10 "$work/dependencies" "$run" Adaptive --compare \
  Criterion.fromHecke Criterion.fromAdaptive > "$run/transitive.json"
cmp "$run/transitive.json" "$src/transitive.json"
```

## Measured cost

The [full dependency comparison](transitive.json) counts distinct
subexpressions per type, body or recursor rule, including Mathlib. Both endpoints
use only `propext`, `Quot.sound` and `Classical.choice`.

| Endpoint | Declarations | Type nodes | Body nodes | Total nodes |
| --- | ---: | ---: | ---: | ---: |
| `Criterion.fromHecke` | 87,225 | 8,366,228 | 23,435,146 | 31,801,374 |
| `Criterion.fromAdaptive` | 87,200 | 8,362,216 | 23,446,379 | 31,808,595 |

The two routes share 87,172 declarations. The stronger bound uses 25
fewer declarations and 7,221 more expression nodes (about 0.023%).
