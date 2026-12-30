# A Lean proof saved and replayed by Omega

The [handwritten Lean proof](../../../landmarks/riemann/reflection/factors/Euler.lean)
proves the abstract contradiction behind Euler-factor nonvanishing. If
$1-a b^{-1}=0$ with $a$ in the unit ball and $b$ outside, then $b≠0$,
so multiplying by $b$ gives $b=a$. The same separation argument
rules out both $b=0$ and $b=a$.

From the Proofs root, after [preparing the compiler and pinned Lean](../README.md)
and the [reflection imports](../../../landmarks/riemann/reflection/factors/), run

```sh
python -B -m unittest discover -s tools/correspondence -p test_euler.py
nice -n 10 python -B tools/correspondence/euler.py --check
nice -n 10 lean --run tools/correspondence/Roundtrip.lean --product --check
```

Both runners print their evidence directory. [euler.py](../euler.py) compares
three routes to [the recorded sizes and hashes](euler.json).
[Roundtrip.lean](../Roundtrip.lean) checks the [whole product proof](product.json)
with Lean and Omega. Each run keeps the Omega source, Psi and certificate.
The Lean runner also keeps the receiver's exported terms and concrete caller.

| Proof of `impossible` | Definitions | Canonical Omega bytes | Certificate bytes |
| --- | ---: | ---: | ---: |
| [Native](../../../landmarks/riemann/reflection/factors/product.omg) | 3 | 3,103 | 3,946 |
| Native with `cancel` [inlined](../inline.py) | 2 | 2,212 | 2,896 |
| Translated from Lean | 2 | 2,212 | 2,869 |

The measurements cover the target and earlier definitions, excluding the
later product induction, carrier envelope and Mathlib caller. The canonical
byte count uses one renderer for all three. Inlining accounts for 1,050 of
the 1,077 bytes saved. The remaining 27 bytes come from a different
association of the equality chain in `impossible`. The inlined and
Lean-derived modules have the same signatures and the other four bodies
match. This measures a single certificate with the pinned encoding.

## Finite products from Lean

For a finite set $S$ and functions $a,b$ into a normed field, both the
handwritten and recovered proofs establish the same theorem.

$$
  (\forall i\in S,\; \lVert a_i\rVert \le 1 < \lVert b_i\rVert)
  \quad\Longrightarrow\quad
  \prod_{i\in S}(1-a_i b_i^{-1})\ne 0.
$$

[`FiniteProduct.lean`](FiniteProduct.lean) defines the factor and applies
`impossible` at every selected index. It instantiates a general product
induction rule with the predicate “nonzero”, the nonzero unit and closure
under multiplication. The [concrete caller](../../../landmarks/riemann/reflection/factors/Factors.lean)
supplies this rule from Mathlib's `Finset.prod_induction`. It works for
the empty set as well.

With `--product`, [ExportProduct.lean](ExportProduct.lean) reads the two
handwritten Lean modules and a file containing only Omega signatures.
[Lift.lean](../Lift.lean) extracts five declarations in dependency order.
The factor itself is a transparent,
data-valued definition whose applications occur in the types and proofs
of later theorems. The translator retains both carrier types. Tests
reject an opaque factor, a missing helper, a change to a carrier universe
and a valid proof of just the nonzero unit.
Omega rejects substituting the coefficient bound for the denominator
growth estimate or using the smallness of zero as the induction base.

The resulting Omega source, Psi and single-factor certificate have the
same hashes as the previous product run. The source and certificate also
match the route that used native Omega for the final three declarations.
The complete [Psi module](product.json) takes **6,991 bytes** including
its publication envelope. The 2,869-byte certificate above covers the
independent receiver judgment for `impossible` only. The other declarations
are checked through the kernel's module signature and structural comparison
in Lean.

[ReceiveProduct.lean](ReceiveProduct.lean) checks all five returned definitions
against the handwritten ones, then checks both compiled finite-set theorem
types against an independent statement. Both proofs use `Finset.prod_induction`.
The conditional strip proof must use the recovered finite-product theorem
and the 735-byte `reflect_zero` certificate. [Counterexamples](../../../landmarks/riemann/reflection/factors/Controls.lean)
show why the real part must be positive and the denominator must be inverted.
The strip proof still assumes nonvanishing for primitive characters in the
right half of the strip.

## Checks shared by both runs

1. Lean typechecks the source. [Extract.lean](../Extract.lean) reads its
   elaborated, axiom-free proof applications. The tests erase every Omega
   proof body before extraction and reject a placeholder or a stronger
   premise.
2. [Lift.lean](../Lift.lean) and [lower.py](../lower.py) support earlier polymorphic
   helpers whose explicit type arguments are bound carriers. They handle
   both the partial call of `separate` passed to the nonzero rule and its
   final full application. The translation still uses interface metadata
   for Omega universe levels and interprets `Strict` as `Prop`.
3. Omega checks the full product proof. The [receiver](../../../receiver/)
   separately checks the exact `impossible` type, proof and assumption
   policy. It rejects the wrong premise, a damaged proof, a direct axiom
   and an unused axiom. The verifier compares the certificate export with
   the entire corresponding prefix of the saved product module.
4. [CompareAuthored.lean](../CompareAuthored.lean) compares the returned
   Lean expressions directly with the handwritten types and proof bodies.
   It substitutes local definitions, makes implicit binders explicit and
   aligns names and universes. Every application argument must match.
5. The concrete caller uses the returned product proof. The checker follows
   compiled proof bodies from `Reflection.strip` through `Reflection.factors`
   and `Reflection.finiteProduct` to the saved `impossible` and `separate`.
   The concrete theorems use `propext`, `Classical.choice` and `Quot.sound`.
   The strip result retains its primitive-character nonvanishing premise.
