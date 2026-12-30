# Near isometry from two local errors

[Data.localData](Bridge.lean) constructs the projector, its symmetry and
commutation proofs, and the near-isometry bound required by
[the stabilizer argument](../stabilizers/Local.lean). This gives
`Inequality.Isometry.comparison20` for the same system of maps.
[Omega](product.omg) proves that the product of the two commuting
orthogonal projections is an orthogonal projection. Lean establishes
the hypotheses for the two factors and checks the resulting norm bounds.
The comparison also uses the Omega proofs of absorption, contraction and
cancellation.

Write `p = dim S` for the source dimension, `B` for the full source map,
and `ρ` for the unitary action of a finite group `G`. For the subgroup
`K` with model translations `R`, define

```text
D(g) = B* ρ(g) B − R(g).
```

1. [Translates.intertwine](Residual.lean) needs the Gram formula
   `B* ρ(k) B = (B* B) R(k)` only on `K`. At `k` and its inverse it makes
   `ρ(k) B v − B R(k) v` orthogonal to both terms. Thus this difference
   vanishes and `D(k g) = R(k) D(g)` for every `g`.
2. At each prime take the coefficient function `c` of the bad projector.
   Its convolution square, conjugate inversion and centrality give an
   [orthogonal projection](Convolution.lean) on vector-valued functions.
   Clip `D` to a region containing `K` and `K · support(c)` with squared
   Hilbert–Schmidt mass at most `|K| p / b¹²`. The mass on `K` bounds
   `‖B* B − 1‖²` by `p / b¹²`. After convolution the same argument bounds
   `‖∑ c(g) D(g)‖²` by `p / b¹²`.
3. [Factor.prime](Trace.lean) splits the trace into the model and the
   residual. Averaging the model character over conjugates and using
   Cauchy–Schwarz costs at most `p / b⁴`. The residual costs `p / b⁶`.
   [The two complementary projections](Projection.lean) therefore give
   near-isometry error `2/b⁴ + 3/b⁶ ≤ 3/b⁴` for `b ≥ 2`. The pinned
   bound is `5/b⁴`. The sharper bound fits `1/(8b²)` for `b ≥ 5`.

## The product proof

[`both_projection`](Projection.lean) applies two translated Omega proofs
to endomorphisms of the target space. The idempotence proof uses
associativity, equality under multiplication, and the identities
`QP = PQ`, `P² = P`, `Q² = Q`. The symmetry proof needs only the
product reversal law for adjoints, the two fixed points and commutation.

```text
(PQ)(PQ) = P(Q(PQ)) = P((QP)Q) = P((PQ)Q) = P(PQ) = PQ
(PQ)* = Q* P* = QP = PQ
```

## Where the assumptions enter

The correspondence to the [pinned source](../../baseline.py) is manual.
These are the inputs from `New/Spanning/Unfolding/Moments.lean`.

| Local assumption | Pinned formula |
| --- | --- |
| Translation at the identity, left multiplication and adjoint | Lines 197, 231, 242 |
| Gram formula on the subgroup | `adjoint_comp_rep_mul_right` at the identity |
| Squared error on each region | Line 446, with the other prime's coordinate equal to that of some element of `K` |
| Trace of the model on the coefficient support | Line 751, since the other prime's coordinate is the identity |
| Squared mass of the conjugacy mean at most two | Line 991 |

Use the bad coefficients extended by zero from each factor of the
product group. Their identities and `Re c(1) ≤ 1/(2b⁸)` are explicit
inputs. See line 682 and `bad_types_rare` in
`New/Spanning/SecondMoment/SpanningTheorem.lean`. Instantiating these
inputs for the number field and identifying the product with the
arithmetic projector remain open here. The stabilizer estimates,
dimension and coordinate conditions, and the short-form, index and
covolume bounds also remain hypotheses.

## Check

With the [spread prerequisites](../spread/README.md#check), run from the
repository root

```sh
python -B landmarks/riemann/inequality/isometry/check.py
```

The standalone check round-trips [product.omg](product.omg) through
Lean, checks both Omega sources and requires three native type errors.
The mutations replace commutation with a square, use the wrong square
and swap the fixed-point proofs. Both transported terms must be axiom-free.

The check adds the Hilbert–Schmidt lemmas from the pinned
`FewTranslates.lean`, updating the deprecated `End.mul_apply` name. It
checks the axiom reports through selection and comparison. To trace this
step to the five conclusions, follow the
[criterion replay](../../criterion/#derive-near-isometry-from-two-local-factors)
and select `--projectors --check`.
