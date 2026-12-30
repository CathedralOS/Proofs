# Rounding the number of translates down

[The family construction](FloorFamily.lean) gives the required rank at a
price of $2H$ per target dimension, down from $2H+4$. Here
$H=(\log b)/2+\log x_1+2$. The moment and codimension assumptions on
the action are unchanged. At a free choice of H, this argument needs
$32H\exp(2H)\le b^2$. [FloorCost](FloorCost.lean) derives that inequality
at the actual precision from the **same Hecke inputs** as the
[adaptive estimate](../AdaptiveCost.lean).

Write $s$ for the full source dimension, $t$ for the target dimension
and $U$ for the chosen translates. For $E=fa\log^3 b$ the result is

$$
  |U|s\le 2Ht,\qquad
  mR\le(4H+15)E.
$$

The second bound improves $(4H+23)E$. The existing uniform coefficient
$2+10^{-50}$ after dividing by $E\log b$ is unchanged. Constructing
[the Hecke inputs](../../places/hecke/#what-remains-conditional) remains open.

## The available error

Write $B=\exp H$. The iteration tracks the missing dimension **minus**
$t/B^2$. The required missing dimension is at most $4t/B^2$, leaving
$3t/B^2$ for the iteration. The earlier proof used only $t/B^2$.

1. Keep $B$ fixed and use weight $32H-1$ in the [preimage
   argument](../VariableWeight.lean). The contraction parameter becomes
   $a=(1-1/(64H))s/t$. The first step from zero gives
   $a(1-B^{-2})\le1$, hence $a\le1.01$.
2. Take $l=\lfloor 2Ht/s\rfloor$. Then $la\le 2H-1/32$, with
   $2H-la<1/32+a\le 1.05$. Since $\exp(1.05)<3$, the
   [saved iteration](../../weighted/Reach.lean) gives the required
   deficit even after losing a fraction of a step.
3. Each unit of translate price costs $2E$ in the determinant comparison.
   Removing four units saves $8E$. The selection changes neither the
   short-vector argument nor the local height charges.

Simply flooring the old count at the new price can fail the numerical
test. [FloorChecks](FloorChecks.lean) takes $H=45$ and $a=90/91$ with
the original weight. The largest affordable count is 89 and its
exponential bound exceeds $3/B^2$. This tests a numerical implication,
without claiming that any specific group action requires 90 translates.

## Cost at the same statement

`previous_price` weakens the new estimate to the old conclusion.
The [compiled comparison](comparison.json) checks that the two theorem
types agree and counts transitive dependencies once per route.

| Proof of the old estimate | Declarations | Type nodes | Body nodes | Total |
| --- | ---: | ---: | ---: | ---: |
| Rounded up | 68,942 | 6,228,930 | 16,498,966 | 22,727,896 |
| Rounded down, then weakened | 68,946 | 6,229,698 | 16,510,049 | 22,739,747 |

The tighter price costs 11,851 extra Lean expression nodes (0.052%).
Both routes use only `propext`, `Classical.choice` and `Quot.sound`.
[The checks](FloorChecks.lean) follow the new argument to the saved
Omega iteration and joint cost lemma. They exclude the earlier selection
and estimate. These counts cover the Hecke remainder estimate alone.

## Replay

Retain `LEAN_PATH` from the [adaptive replay](../#replay) and set
`walker` to the executable from the [dependency tools](../../../../../tools/dependencies/).
From the Proofs root run

```bash
set -eu
src=landmarks/riemann/inequality/adaptive/floor
d=$(mktemp -d "$PWD/.out/floor.XXXXXXXX")
units=(FloorFamily FloorCost FloorChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$d:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$d/"
  nice -n 8 lean -j1 -DwarningAsError=true -R "$d" -o "$d/$unit.olean" "$d/$unit.lean"
done
nice -n 8 "$walker" "$d" FloorCost --compare \
  Inequality.Adaptive.estimate Inequality.Adaptive.previous_price > "$d/comparison.json"
cmp "$src/comparison.json" "$d/comparison.json"
```
