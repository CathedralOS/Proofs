# Stopping the selection earlier

[Projection.tuned](Tuned.lean) proves the following conditional estimate
with $L=\log b\ge45$ and $e=faL^3$.

$$m\,\mathrm{totalRemainder}\le (5L+8\log x_1+21)e\le5.00001\,Le.$$

[Criterion.fromThreshold](Tuned.lean) has exactly the same type as
[Criterion.fromChain](../short/FromChain.lean). That earlier argument
used coefficient 10. Both require the same full-source generators,
arithmetic estimates and construction of the system. Both reach the
same 45 saved Omega definitions. The new estimate is proved in Lean.

## Why the earlier stopping point works

Use two separate parameters. The arithmetic scale remains $b$.
The [selection](Selection.lean) runs at

$$H=L/2+\log x_1+2,\qquad B=\exp H.$$

1. **Keep the same maps.** Since $B\le b$, the original near-isometry,
   second moment and codimension bounds imply the weaker ones at $B$.
   The selected images span at least $q=1-4/B^2$ of the target.
2. **Pay for the missing directions.** Each auxiliary vector costs
   $2x_1^2b^2+b$. Since $B^2=\exp(4)x_1^2b$, the [total cost](Price.lean)
   per target dimension is at most $4(2x_1^2b^2+b)/B^2\le b$.
   The earlier choice $B=b$ left much of that allowance unused.
3. **Use the actual short-vector bound.** The [scale calculation](../short/Scale.lean)
   gives $x^{99}+4e+2b\le5e$. This replaces the coarser $Le$.
   The [Omega index proof](../dimension/cost.omg) charges the smaller family
   at $4(2H-1/2)e$ per target dimension after doubling.

The total pressure is at most

$$5e+Le+2b+4(2H-1/2)e\le q(L+8H+5)e.$$

The loss from dividing by $q$ fits in the reserve because $2b\le e$
and $4(L+8H+5)\le B^2$. Finally $10^6\log x_1\le L$ and the
[scale constraints](Price.lean) imply $L\ge10^{12}$. These give the
displayed decimal bound.

## Verification

Run the [combined replay](../short/#replay). The
[checks](../short/ChainChecks.lean) compare the exact premise and
conclusions, require a dependency path through the new estimates, and
exclude the earlier coefficient-10 proof. They also prove that coefficient
5 cannot pay this particular error budget for any $H\ge L/2$. Further
improvement would need a better estimate for at least one of the costs.

## Full dependency cost

Counting through Mathlib and the other imports gives the following
[compiled totals](transitive.json) for the same conditional statement.

| Theorem | Declarations | Type nodes | Body nodes | Total |
| --- | ---: | ---: | ---: | ---: |
| `Criterion.fromChain` | 86,933 | 8,331,248 | 23,308,136 | 31,639,384 |
| `Criterion.fromThreshold` | 86,942 | 8,333,583 | 23,319,355 | 31,652,938 |

The two closures share 86,915 declarations. Both reach `Classical.choice`,
`Quot.sound` and `propext`. The stronger intermediate estimate adds
13,554 expression nodes, or 0.043% of the earlier total. This is the same
increase as in the [local count](../short/#local-proof-costs) with a larger
denominator. Neither total includes proofs of the outstanding hypotheses.
These figures cannot establish a size reduction against a full proof of RH.

After [replay](../short/#replay), keep `work` and `evidence` set as before.
Compile the [Lean walker](../../../../tools/dependencies/#compare-two-theorem-statements)
for speed and compare the regenerated report from the Proofs root.

```sh
lean -j1 -DwarningAsError=true -c "$work/Closure.c" tools/dependencies/Closure.lean
leanc -O2 -o "$work/dependencies" "$work/Closure.c"
export LEAN_PATH="$(realpath "$evidence"):$(cd .out/upstream/mathlib4 && lake env printenv LEAN_PATH)"
"$work/dependencies" "$work/run" Tuned --compare \
  Criterion.fromChain Criterion.fromThreshold > "$work/transitive.json"
cmp "$work/transitive.json" landmarks/riemann/inequality/threshold/transitive.json
```
