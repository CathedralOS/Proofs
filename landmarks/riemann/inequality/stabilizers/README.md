# A second moment from stabilizers

[Local.lean](Local.lean) constructs a [spread witness](../spread/Witness.lean)
without assuming its global second-moment bound. It takes three local
estimates for the same translate weights
`β(g) = ‖B* ρ(g) B‖²_HS`. Write `p` for the full source dimension, `d`
for the dimension of the projected target and `C = p²/(degree · volume)`.

For `b ≥ 2`, [Frames.total](Frames.lean) proves

```text
∑ β(g) ≤ (1 + 5/b⁴) C.
```

The corresponding coefficient in the pinned argument is 9. Multiplying
by `d ≤ |G| · degree · volume` cancels the denominator. For `b ≥ 7`,
`5/b⁴ ≤ 1/(8b²)`, supplying the exact moment field. The
[rounded selection](../spread/rounding/) and its coefficient-20 comparison
therefore apply for `b = exp L`, `L ≥ 45`.

## Local inputs

The [pinned source](../../baseline.py) is
`New/Spanning/Unfolding/MomentBounds.lean`. At each place above the first
level prime choose a frame vector. For a set of places `U`, let `H` be
the intersection of their vector stabilizers and put
`D = C · (b^(6k))^(−|U|)`. A group element is regular when some place
has no vanishing leading principal minor of order below `n`. The proof
uses actual subgroup membership and determinants.

| Input to `Frames.Local` | Pinned result |
| --- | --- |
| With every place constrained, the mass on `H` is at most `D`. | `secondMoment_fixer_univ_le`, line 202 |
| Regular elements in `H` carry at most `(1+4/b⁴)D`. | `secondMoment_fixer_isOpenElement_le`, line 264 |
| At an unused place where every extra vector stabilizer retains at most `1/b^(6k)` of the mass, each vanishing minor costs at most `3/b¹⁰` of it. | `sum_leadingMinor_eq_zero_le`, line 330 |

[Frames.localBound](Frames.lean) uses downward induction on sets of places.
A heavier stabilizer lets the larger set's bound pay for this set directly.
Otherwise the union of the exceptional sets costs at most `3n/b¹⁰` of
the total. Since `n ≤ b`, this is at most `1/(2b⁴)`. [Omega](absorb.omg)
adds the two estimates, cancels the exceptional charge and divides by
the positive share left over. This yields the coefficient 5.

The correspondence to the pinned arithmetic inputs is manual. The frame
realizations, the local estimates for the actual weights, the dimension
bound from `New/Spanning/SecondMoment/SpanningTheorem.lean` line 93, and
the other witness fields including near isometry remain assumptions.
The comparison also retains the short-form, single-translate index and
long-form inputs.

## Check

With the [spread prerequisites](../spread/README.md#check), run from the
repository root

```sh
python -B landmarks/riemann/inequality/stabilizers/check.py
```

This checks both translations of each Omega term, three deliberate
changes of evidence in `absorb`, and Lean's axiom reports through
`Inequality.Stabilizers.comparison20`.
