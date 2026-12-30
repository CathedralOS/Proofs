# Deriving product induction

[insert.omg](insert.omg) proves that a predicate $P$ holds for a product
over a finite set $s$ if it holds for the unit and each selected factor and
is closed under multiplication. Membership is relative to the target $s$.
Freshness is relative to the smaller set $t$ at an induction step.

1. At the empty set, transfer $P(1)$ along the empty product equation.
2. At insertion, membership gives $P(f(i))$ and the induction hypothesis
   gives $P(∏_{j∈t} f(j))$. Apply closure in this order. Freshness gives
   the equation that rewrites this product to the product over
   $\operatorname{insert}(i,t)$.

The structural induction parameter accepts **any** function from sets to
values and any predicate on values. It does not mention multiplication.
Omega chooses the function $t ↦ ∏_{j∈t} f(j)$ and constructs both cases.
The [Lean adapter](Finset.lean) supplies equality substitution,
`Finset.prod_empty`, `Finset.prod_insert` and `Finset.induction_on'` over
subsets of $s$ for any commutative monoid. The finite set representation
and these four laws remain in Lean.

## Replay

With the [correspondence prerequisites](../../../../../tools/correspondence/)
and [reflection imports](../) available, run from the repository root.

```sh
lean -j1 --run tools/correspondence/Roundtrip.lean --product --check
```

The driver compiles the native module and a second copy reconstructed
from [handwritten Lean](ProductInduction.lean) and body-free Omega headers.
The [receipts](artifacts.sha256) cover the native source with the publication
envelope, the saved Psi and the receiver's two exported declarations.
The driver starts each compilation with only `main.omg` in its input
directory. Even a log file there can change the Psi hash. Both routes
must produce identical types and bodies. Lean rechecks
the native terms against the handwritten ones, then supplies the derived
rule to the [Euler product proof](../../../../../tools/correspondence/examples/euler.md).
The standalone induction module has no separate named certificate.

Controls replace freshness by membership, transpose the factors' proofs and
supply the family of factor proofs in place of the unit. Omega must refuse
all three. Lean rejects a shortcut through `Finset.prod_induction` even
though its statement is identical. The [original reflection benchmark](../)
retains its earlier caller so the recorded measurements stay comparable.
