# Selecting translates after restriction

[Witness.lean](Witness.lean) proves the `enough` field of
[`Inequality.System.Bounds`](../Forms.lean) from a finite unitary action,
a commuting orthogonal projection, two Hilbert–Schmidt estimates for a
full-source map, and coordinate data for its restriction. The full source
has positive dimension. Target positivity follows inside the proof.

For `b ≥ 2`, full dimension `p`, restricted dimension `s`, target
dimension `t` and `p − s ≤ p / b⁸`, the conclusion of
`Inequality.Spread.enough` is

```text
0 < t
#u · s ≤ 2 · t · log(1 + 2b²)
dim(sum of the ranges for g in u) ≥ (1 − 4/b²) · t
```

The coefficient in the pinned `New.Data.enough_forms` is 5. The rank
threshold is unchanged. `Inequality.Spread.bounds` weakens 2 to 5 and
uses the other three original inputs `span`, `single` and `long`. This
is an independent check. The existing system report still uses its
original hypotheses.

## Argument

1. [The Omega extractor](sources/) reads the pinned proofs of the group average
   and the Cauchy–Schwarz estimate from `New/Spanning/SecondMoment`.
   Lean rechecks the proof of `New.isSpread_of_second_moment`. For every
   subspace `F` some translate has preimage dimension at most
   `p · ((1 + dim F / t)/2 + 3/(16b²))`.
2. [Restriction.lean](Restriction.lean) applies this estimate *during*
   selection. The restricted preimage injects into the full preimage,
   so adding that range contracts `gap(F) = t − dim F − t/b²` by a factor
   at most `1 − p/(2t)`. The fixed offset covers both the moment error and
   the missing source dimensions at each step.
3. [Greedy.lean](Greedy.lean) stops adding maps once the gap is nonpositive.
   For positive gaps [contract.omg](contract.omg) replaces the raw factor
   by `exp(−p/(2t))` before applying the induction hypothesis. This order
   avoids a sign assumption on the raw factor. Applying the first step to
   zero gives `p/(2t) ≤ 4/3`, so rounding the step count
   `log(b²/3) / (p/(2t))` up fits within the stated budget.

The reference is the [pinned tree](../../baseline.py).
`New/Spanning/SecondMoment/SpanningTheorem.lean` lines 339–368 supplies
the model for the two estimates on `scaledPoincare`.
`New/Reduction/ShortAndEnough.lean` lines 386–453 gives the coordinate
range identity, codimension bounds, and original selection result.
The correspondence of these data to `Witness` is manual. Constructing
the number-field action, establishing its estimates, and realizing those
coordinates are still open here.

## Check

With the repository pins and Mathlib caches available, run from the root

```sh
python -B landmarks/riemann/inequality/spread/check.py
```

The extra cache target is `Mathlib.RepresentationTheory.Basic`. The checker
round-trips the Omega term, tests three substitutions of evidence, and
checks the Lean instance and axiom reports. A weaker proof returning
the original step must work on its own and fail in the same induction.

## Carrying the saving into the main inequality

```sh
python -B landmarks/riemann/inequality/spread/check.py --sharp
```

[Sharp.lean](Sharp.lean) applies the same
[Omega cancellation](../cancel.omg) to the smaller family. For
`L ≥ 45`, `b = exp L`, `e ≥ 0` and retained share `499/500`, both
calculations use the same three hypotheses `span`, `single` and `long`.

| Comparison | Further input | Doubled index cost per target dimension | Bound on `r` |
| --- | --- | --- | --- |
| [Original projection](../Comparison.lean) | `enough` with coefficient 5 | `20 log(1+2b²) e` | `45 L e` |
| `Inequality.Spread.comparison21` | The `Witness` above | `8 log(1+2b²) e` | `21 L e` |

The second result assumes the underlying finite-group and moment data.
It does not follow here from the old five-coefficient selection statement
alone. Both estimates apply with that data, because `Spread.bounds` also
recovers the old hypotheses. For positive `e` the new bound is 7/15 of
the old one. The theorem `budget20Fails` shows that coefficient 20 is
too small for **this error estimate** with this retained share.


[Paying for the last translate](rounding/) sharpens 21 to 20 with the
same hypotheses. The [combined replay](../../criterion/#from-moments-to-all-five-statements)
uses the stronger estimate.
