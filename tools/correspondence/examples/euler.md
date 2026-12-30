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
```

The runner writes the source, Psi, certificate, returned Lean and report
to the printed directory. `--check` compares all three runs to
[the recorded sizes and hashes](euler.json).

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

## Checks

1. [euler.py](../euler.py) uses Lean to typecheck the source against the
   two interpreted interfaces. [Extract.lean](../Extract.lean) reads its
   elaborated, axiom-free proof applications. The tests erase every Omega
   proof body before extraction and reject a placeholder or a stronger
   premise.
2. [carriers.py](../carriers.py) adds support for earlier polymorphic
   helpers whose explicit type arguments are bound carriers. It handles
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
