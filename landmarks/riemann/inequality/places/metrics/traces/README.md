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

[Omega](triangular.omg) implements the induction.
[Lean](ReceiveTriangular.lean) checks the five saved proof bodies and
[applies them](FiniteTraces.lean) to the coefficient identities.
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

## Cost of the induction

[DirectTraces](DirectTraces.lean) retains the original Lean induction.
[The compiled comparison](induction.json) checks identical statements.
Both proofs use the same polynomial identities. They share 9,068
declarations and depend only on `propext`, `Classical.choice` and
`Quot.sound`.

| Proof of coefficient equality | Declarations | Type nodes | Body nodes | Total nodes |
| --- | ---: | ---: | ---: | ---: |
| Lean induction | 9,074 | 383,209 | 1,031,735 | 1,414,944 |
| Recovered Omega induction | 9,108 | 385,009 | 1,033,484 | 1,418,493 |

Using Omega adds 3,549 nodes (0.25%) including imports. This measures
the two Lean proof graphs. The saved Omega module occupies 5,652
bytes and its [receiver](ReceiveTriangular.lean) consumes a 15,306-byte
term export. Neither file is included in the expression counts.

Both graphs above replayed from an [empty Lean kernel](../../../../../../tools/dependencies/#recheck-the-dependency-graph).
The direct proof took 35.308 seconds for kernel replay and 63.953
seconds for the full command, including loading and graph traversal
(28.076 user, 8.644 system). The recovered proof took 31.381 seconds
for kernel replay and 52.588 for the full command (25.746 user, 6.673
system). These are single sequential observations in table order on
a shared Linux worker with a four-CPU quota and concurrent builds.
They exclude elaboration and Omega compilation. The sample cannot
establish a speed difference.

A separate [paired replay](../../../../../../tools/dependencies/#compare-two-theorem-statements)
checked the 9,068 common declarations once (40.664 seconds), then
checked the six remaining direct declarations (0.179 seconds) and the
40 remaining recovered declarations (0.172 seconds) separately on top
of the common environment. These kernel times are from a different
run under load. The paired and independent graph counts agree.

## Replay

Keep [the metric modules](../#reference-and-replay) and their dependencies on
`LEAN_PATH`. Run from the Proofs root.

```bash
set -eu
src=landmarks/riemann/inequality
units=(ReceiveTriangular TraceRecurrence FiniteTraces TraceRallis TraceSharpness)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
log=$(mktemp)
lean -j1 -DwarningAsError=true --run "$src/ramification/Replay.lean" --traces > "$log"
cat "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -s "$out/TraceSharpness.olean"
export LEAN_PATH="$out:$LEAN_PATH"
```

The replay checks both indexing errors. Omega rejects using column
$k$ in place of $k+1$ for the recurrence and column $n$ in place of
$1$ for the derivative. The Lean comparison also rejects a well-typed
extra identity in the shifted argument. The [volume audit](TraceRallis.lean)
checks that all five recovered proofs contribute and are axiom-free.


The direct induction is only a comparison target. To include it,
keep `out` from the replay and the native walker in `build` from
[the dependency checks](../../../../../../tools/dependencies/#recheck-the-dependency-graph).

```bash
set -eu
src=landmarks/riemann/inequality/places/metrics/traces
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean DirectTraces
lean -j1 -DwarningAsError=true -R "$src" -o "$out/DirectTraces.olean" "$src/DirectTraces.lean"
stage=Inequality.Adic.Metrics.Traces
"$build/closure" "$out" DirectTraces --compare "$stage.directCoefficients" "$stage.coefficients" \
  > "$out/induction.json"
cmp "$src/induction.json" "$out/induction.json"
"$build/closure" "$out" DirectTraces --replay-pair "$stage.directCoefficients" "$stage.coefficients" \
  > "$out/checked-pair.json"
cmp "$src/induction.json" "$out/checked-pair.json"
for name in directCoefficients coefficients; do
  "$build/closure" "$out" DirectTraces --replay "$stage.$name" > "$out/$name.json"
  "$build/closure" "$out" DirectTraces --summary "$stage.$name" | cmp "$out/$name.json" -
done
```
