# A Lean proof saved and replayed by Omega

The [handwritten Lean proof](../../../landmarks/riemann/reflection/factors/Euler.lean)
proves the abstract contradiction behind Euler-factor nonvanishing. If
$1-a b^{-1}=0$ with $a$ in the unit ball and $b$ outside, then $b≠0$,
so multiplying by $b$ gives $b=a$. The same separation argument
rules out both $b=0$ and $b=a$.

From the Proofs root, after [preparing the compiler and pinned Lean](../README.md)
and the [reflection imports](../../../landmarks/riemann/reflection/factors/), run

```sh
lean --run tools/correspondence/Roundtrip.lean --euler --check
```

[Roundtrip.lean](../Roundtrip.lean) checks the [whole product proof](product.json)
and compares three routes to [the recorded sizes and hashes](euler.json).
The printed evidence directory retains the Omega sources, Psi files,
certificates, exported terms and concrete caller. Use `--product` in place
of `--euler` to run only the handwritten product and strip checks.

| Proof of `impossible` | Definitions | Canonical Omega bytes | Certificate bytes |
| --- | ---: | ---: | ---: |
| [Native](../../../landmarks/riemann/reflection/factors/product.omg) | 3 | 3,103 | 3,946 |
| Native with `cancel` [inlined](ExportEuler.lean) | 2 | 2,212 | 2,896 |
| Translated from Lean | 2 | 2,212 | 2,869 |

The measurements cover the target and earlier definitions, excluding the
later product induction, carrier envelope and Mathlib caller. The canonical
byte count uses one renderer for all three. Inlining accounts for 1,050 of
the 1,077 bytes saved. The remaining 27 bytes come from a different
association of the equality chain in `impossible`. The inlined and
Lean-derived modules have the same signatures and the other four bodies
match. This measures a single certificate with the pinned encoding.

## From Omega through Lean and back

[ReceiveEuler.lean](ReceiveEuler.lean) checks all six native declarations
against Lean references, including the [cancellation lemma](../../../landmarks/riemann/reflection/factors/Cancel.lean).
[ExportEuler.lean](ExportEuler.lean) exports them to Omega in the same
format used for the handwritten proof. Compiling this canonical source
must recover exactly the original kernel terms. The second export unfolds
only `Native.cancel` in the checked Lean expression and redirects the product
proof to the shorter module. After Omega verifies it, [ReceiveReduced.lean](ReceiveReduced.lean)
checks all five remaining types and bodies against the expanded originals.
The checker rejects a placeholder, a proof granted its conclusion as a
premise and a proof of the nonzero unit alone.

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
under multiplication.

The [Omega induction proof](../../../landmarks/riemann/reflection/factors/induction/insert.omg)
derives that rule. It selects the product as the function tested by
structural induction and transports the unit case along the empty
product equation. To insert an index it uses membership in the target
to get the new factor's proof, applies closure to the current product
and uses freshness for the insertion equation. The [Lean adapter](../../../landmarks/riemann/reflection/factors/induction/Finset.lean)
supplies equality substitution, the two equations and `Finset.induction_on'`.
The driver replaces the induction argument in the [original caller](../../../landmarks/riemann/reflection/factors/Factors.lean),
keeping the recorded reflection benchmark separate.

With `--product`, [ExportProduct.lean](ExportProduct.lean) reads the two
factor modules, the [induction proof](../../../landmarks/riemann/reflection/factors/induction/ProductInduction.lean)
and the two sets of Omega signatures. [Lift.lean](../Lift.lean) extracts
the five factor declarations and two induction declarations in dependency order.
The factor is a transparent data-valued definition whose applications
occur in the types and proofs of later theorems. The translator retains
both carrier types. Tests reject an opaque factor, a missing helper
and a change to a carrier universe.
Omega rejects substituting the coefficient bound for the denominator
growth estimate or using the smallness of zero as the induction base.

The factor module's Omega source, Psi and single-factor certificate have the
same hashes as the previous product run. The source and certificate also
match the route that used native Omega for the final three declarations.
The complete [Psi module](product.json) takes **6,991 bytes** including
its publication envelope. The 2,869-byte certificate above covers the
independent receiver judgment for `impossible` only. The other declarations
are checked through the kernel's module signature and structural comparison
in Lean.

The separate native induction Psi takes **4,016 bytes** including its
envelope. Its two exported definitions must exactly match those reconstructed
from Lean. [ReceiveProduct.lean](ReceiveProduct.lean) compares all seven
returned definitions against the handwritten ones. It checks that both
finite-product proofs have the independent target type and actually use
their derived induction laws. A same-typed shortcut through
`Finset.prod_induction` must fail this dependency check. Omega rejects using
membership for freshness, swapping the factor proofs and giving the family
of individual proofs in place of the unit.

The conditional strip proof must use the recovered finite-product theorem
and the 735-byte `reflect_zero` certificate. [Counterexamples](../../../landmarks/riemann/reflection/factors/Controls.lean)
show why the real part must be positive and the denominator must be inverted.
The strip proof still assumes nonvanishing for primitive characters in the
right half of the strip.

## Checks in both modes

1. Lean typechecks the source. [Extract.lean](../Extract.lean) reads its
   elaborated, axiom-free proof applications. The driver erases every
   Omega proof body before extraction.
2. [Lift.lean](../Lift.lean) supports earlier polymorphic helpers whose
   explicit type arguments are bound carriers. It handles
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
