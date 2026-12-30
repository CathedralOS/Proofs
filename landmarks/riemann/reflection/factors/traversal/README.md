# A certified finite product by native recursion

[product.omg](product.omg) traverses a list. The empty case pairs the
unit with its proof. Each step extracts the value and proof computed on
the tail, applies multiplication closure to that proof and the head’s
evidence, and packages the new pair. The two ordinary mathematical
definitions are saved in Psi. The traversal takes no induction rule.

## Replay

From the Proofs root, use the pinned compiler, Lean and cached Mathlib
checkout described in the [correspondence guide](../../../../../tools/correspondence/README.md).

```sh
root=$PWD
(cd .omega && mbx build --locked --manifest-path "$root/receiver/Cargo.toml" --example traversal)
lean -j1 --run landmarks/riemann/reflection/factors/traversal/Replay.lean
```

[Replay.lean](Replay.lean) writes fresh sources, artifacts, decoded terms
and the checked Lean caller to the printed directory under `.out/`.
To repeat the saved-artifact step and check the recorded hashes, set
`work` to that directory. The pinned run produced a 3,157-byte artifact.

```sh
receiver/target/debug/examples/traversal "$work/native/proof.psi" | cmp - "$work/native/terms.json"
(cd "$work/native" && sha256sum -c "$root/landmarks/riemann/reflection/factors/traversal/artifacts.sha256")
```

## What is checked

* The [receiver](../../../../../receiver/examples/traversal.rs) checks the
  mathematical carrier signature and rejects assumptions. At slots 5–8
  it requires exactly a one-parameter list, empty and cons constructors
  in that order, and their dependent recursor. The kernel generates the
  expected declarations from this shape. Only the family and recursor
  become special terms. Ordinary replay keeps its previous restrictions.
* [Challenge.lean](Challenge.lean) checks the terms in Lean, including
  conversion of the recursor’s motive universe from `Type u` to
  `Sort (u+1)`. It compares the types and bodies at slots 4 and 9
  against [Reference.lean](Reference.lean), unfolding only its named
  `closedStep` helper and comparing every proof argument.
  Neither definition may depend on an axiom.
* The abstract result is a package in a carrier `W`. Lean chooses
  `W = {x // P x}`, supplies its constructor and projections, and enumerates
  the input finite set as `s.attach.toList`. Lean uses list induction for
  one equality, that projecting the package gives the ordinary list
  product. The evidence for `P` comes from the saved traversal.
  `Finset.prod_map_toList` and `Finset.prod_attach` identify this product
  with the requested finite product.
* The resulting induction law supplies the [Euler caller](../Factors.lean)
  through the handwritten Lean [single-factor argument](../Euler.lean)
  and [finite-product proof](../../../../../tools/correspondence/examples/FiniteProduct.lean).
  This checks nonvanishing over the prime factors of any modulus when
  the real part of the input is positive. The concrete Lean results allow
  exactly `propext`, `Classical.choice` and `Quot.sound`.

Omega must reject an ill-typed proof and a non-decreasing recursive call.
The receiver must reject well-typed changes to constructor order and field
order. It also refuses a valid extra machine contract whose statement is
saved in this carrier without a proof body. Lean must detect two
well-typed substitutions that drop the head or tail of the computation
and a shortcut through `Finset.prod_induction`.

This replay goes from Omega to Lean. The [two-way example](../induction/)
still uses an abstract structural induction rule. General inductive
families and Lean-to-Omega translation of recursors remain outside this
fragment.
