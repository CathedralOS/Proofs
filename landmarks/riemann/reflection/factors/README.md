# Nonvanishing of the extra Euler factors

At a zero of an imprimitive Dirichlet L-function, passage to the conductor
introduces a finite product. To show that the primitive L-function vanishes
at the same point, we need the extra factors to be nonzero.

[The Omega proof](product.omg) establishes the following general implication
under explicit algebraic and induction laws. The [Lean specialization](Factors.lean)
checks it for any normed field. Given a finite index set S and functions a
and b with ‖a(i)‖ ≤ 1 < ‖b(i)‖ for every i in S,

```text
∏ i ∈ S, (1 − a(i) · b(i)⁻¹) ≠ 0.
```

## Where the proof lives

Omega treats membership in the closed unit ball as `small`, and being
strictly outside as `large`. Its proof takes the separation of these
predicates and the smallness of zero as inputs.

1. `separate` rules out equality between large and small values. Applied to
   b and zero, this supplies the nonzero denominator required for inversion.
2. A vanishing factor would imply 1 = a · b⁻¹. The `cancel` proof multiplies
   on the right by b and derives
   b = 1 · b = (a · b⁻¹) · b = a · (b⁻¹ · b) = a · 1 = a.
3. `impossible` applies separation again, now to b and a. The helper
   `at_index` uses the two bounds at an arbitrary member of S.
4. `product_nonzero` instantiates product induction with nonvanishing.
   This includes the empty product through the nonzero unit.

The induction premise applies to **any function and predicate**. It
requires the unit case, closure under multiplication and the individual
cases. No premise grants nonvanishing of an Euler factor or of this product.

The [correspondence check](induction/) supplies the general rule with a
saved Omega proof from structural induction and the empty and insertion
equations. The original benchmark below retains Mathlib's
`Finset.prod_induction`. Both use Lean for equality, field laws and order facts.

[Native recursion](traversal/) constructs the product together with its
proof in Omega. Lean identifies the computed value with the product over
the finite set and supplies the field and order arguments.
For the actual `Reflection.factors` it takes S to be the prime divisors
of N, a(p) = ψ(p) and b(p) = pˢ. The character norm is at most one, and
‖pˢ‖ = p^(Re s) > 1 for a prime p and Re s > 0. Lean also rewrites
p⁻ˢ as (pˢ)⁻¹. These concrete analytic facts remain in Mathlib. The strip
argument still assumes [the primitive bound](../README.md).

## Reproduce

With the [pinned setup](../../README.md#reproduce) available, run from
the Proofs root.

```sh
python -B landmarks/riemann/reflection/factors/check.py
```

[The runner](check.py) checks the original and round-tripped Omega terms
for this product and the surrounding reflection. It also extracts the
independently written [Lean cancellation proof](Cancel.lean) and requires
the reconstructed Omega applications to match `cancel` exactly.

The runner checks that the `factors` signature agrees with
[Primitive.lean](../Primitive.lean). It inserts the replacement into a
temporary module and rechecks the existing `Reflection.strip` caller.
[The controls](Controls.lean) inspect the compiled bodies along that path,
including every translated helper. The translated terms use no axioms.
The concrete Lean proofs use `propext`, `Classical.choice` and `Quot.sound`.

Omega must reject exchanging left and right unit laws, using the bound
on a for zero, substituting the coefficient bound for denominator growth,
or supplying smallness of zero for nonvanishing of one. Lean proves that
allowing Re s = 0 fails for the modulus-one character at N = 2. It also
checks that dropping the inverse fails for a = 1/2 and b = 2.

This is a separate experiment. The recorded [comparison](../comparison.md)
continues to use its original sources. To include the new proof in a future
measurement, prepend the translated `product.omg` declarations to the
reflection module and apply `replace_factors` to the body of `Primitive.lean`
after removing its import. Measure the full dependency graph again with
both variants under the same pins.
