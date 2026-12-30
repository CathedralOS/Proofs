# Testing spectral transfer with finitely many traces

[FiniteTraces](FiniteTraces.lean) shows that for two operators $A,B$
on possibly different $t$-dimensional vector spaces over a characteristic
zero field, the $t$ equations
$$
\operatorname{tr}(A^k) = \operatorname{tr}(B^k),\qquad 1\le k\le t
$$
give equal characteristic polynomials and equal dimensions of all
generalized eigenspaces. The argument allows Jordan blocks, singular
operators and $t=0$.

## Proof

For a matrix $A$ write $P=\det(I-XA)$ and let
$Q_k=\operatorname{tr}(\operatorname{adj}(I-XA)A^k)$.
[TraceRecurrence](TraceRecurrence.lean) proves
$$
P'=-Q_1,\qquad Q_k=P\operatorname{tr}(A^k)+XQ_{k+1}.
$$
The first identity follows by differentiating the permutation expansion
of the determinant one column at a time. The second follows by multiplying
the adjugate identity by $A^k$ and taking traces. Both identities hold over
any commutative ring.

At degree $n$, compare $P$ and all $Q_k$ with $1\le k$ and $n+k\le t$.
The base uses $P(0)=1$. The derivative gives the next coefficient of
$P$ by division by $n+1$. The recurrence then gives all the required
coefficients of the $Q_k$ at degree $n+1$. Reversing the coefficients
recovers the characteristic polynomial. Root multiplicities give the
generalized eigenspace dimensions.

[TraceRallis](TraceRallis.lean) converts `TraceData` to the original
`Rallis` record by deriving its `matched` field. All other data and
hypotheses are unchanged. One still has to establish the trace equations
for each twist and stage. No finite bound on the number of twists follows.

[TraceSharpness](TraceSharpness.lean) tests the necessity of the last
trace for arbitrary complex operators. For $t>0$ a cyclic shift $U$
and $2U$ are invertible and have trace zero for each power from $1$ to
$t-1$. Their determinants differ by a factor $2^t$. This counterexample
makes no claim of sharpness for restricted classes of Hecke operators.

## Replay

Keep [the metric modules](../#reference-and-replay) and their dependencies on
`LEAN_PATH`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality/places/metrics/traces
out=$(mktemp -d "$PWD/.out/traces.XXXXXXXX")
units=(TraceRecurrence FiniteTraces TraceRallis TraceSharpness)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```
