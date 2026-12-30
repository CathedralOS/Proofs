# Paying for the last translate

[Comparison.lean](Comparison.lean) proves `Inequality.Spread.comparison20`
with the same hypotheses as [comparison21](../Sharp.lean). For `L ≥ 45`,
`b = exp L` and `e ≥ 0`, the new conclusion is `r ≤ 20 L e`. It still
assumes the [finite-group witness](../Witness.lean), short forms, the
single-translate index estimate and the long-form inequality.

## Why rounding down works

Let `a = p/(2t)` for full source dimension `p` and target dimension `t`.
The first step already gives `0 < a ≤ 4/3`. In [Selection.lean](Selection.lean)
write `v = a + a²/4`. Then

```text
1 − a ≤ (1 − v/2)² ≤ exp(−v).
```

The first inequality uses `v² ≥ a²`. The second squares a nonnegative
tangent bound. The [Omega contraction](../contract.omg) applies this sharper
factor while the dimension gap is positive.

Choose `n = floor((2L − 1/2)/a)`. Rounding down loses less than `a` in
the exponent. Since `na ≥ 4`, the correction `na²/4 ≥ a` recovers that
loss. Thus `nv ≥ 2L − 1/2` and the remaining gap is at most
`exp(1/2) t/b² ≤ 3t/b²`. Including the offset `t/b²` preserves the old
rank threshold, using a smaller budget `#u · s ≤ 2t(2L − 1/2)`.

## Why the earlier counterestimate still holds

| Estimate | Doubled index cost per target dimension | Retained share |
| --- | --- | --- |
| [budget20Fails](../Sharp.lean) | `8 log(1 + 2b²) e` | `499/500` |
| [budget20](Comparison.lean) | `8(2L − 1/2) e` | `1 − 4/b²` |

The earlier estimate rules out coefficient 20 for its own cost and share.
With the new values, `b² ≥ 40L` leaves at least `2e` of slack before
[Omega cancellation](../../cancel.omg). The new `budget19Fails` checks
that 19 is too small for this revised estimate at `e = 1`. It gives no
lower bound on the actual remainder.

## Check

With the [spread prerequisites](../README.md#check), run from the repo root

```sh
python -B landmarks/riemann/inequality/spread/rounding/check.py
```

The checker compares both theorem signatures, round-trips the two Omega
proofs and runs Lean on both estimates together. The existing replay
sources remain unchanged.
