# A certified finite product from Lean and Omega

The [Euler proof](../product.omg) and the [recursive traversal](product.omg)
are separate Omega modules. This replay uses **both saved proofs** to show
that the Euler factors over the prime divisors of any modulus have nonzero
product when `0 < s.re`. The caller imports neither of the handwritten
Lean proofs of the single-factor and finite-product arguments.

[product.omg](product.omg) traverses a list. The empty case pairs the
unit with its proof. Each step extracts the value and proof computed on
the tail, applies multiplication closure to that proof and the head’s
evidence, and packages the new pair. The two ordinary mathematical
definitions are saved in Psi. The traversal takes no induction rule.

[Reference.lean](Reference.lean) writes the same fold with `List.rec`.
[Export.lean](Export.lean) reads its elaborated definitions and generates
the complete Omega module before the driver opens `product.omg`. This
includes the binders, universes, result types and both branches. The
only data schema supplied by the exporter is the list declaration.
The handwritten and generated modules have different source and artifact
hashes. Both produce a 3,157-byte Psi and byte-identical kernel exports.

## Replay

From the Proofs root, use the pinned compiler, Lean and cached Mathlib
checkout described in the [correspondence guide](../../../../../tools/correspondence/README.md).

```sh
root=$PWD
(cd .omega && mbx build --locked --manifest-path "$root/receiver/Cargo.toml" --example traversal --example definitions)
lean -j1 --run landmarks/riemann/reflection/factors/traversal/Replay.lean
```

[Replay.lean](Replay.lean) writes fresh sources, artifacts, decoded terms
and the checked Lean caller to the printed directory under `.out/`.
It checks [ten hashes](artifacts.sha256) for three complete sources
with their publication envelopes, the artifacts, the decoded terms
and the single-factor certificate.
To replay just the saved artifacts, set `work` to that directory.

```sh
for route in from-lean native; do
  receiver/target/debug/examples/traversal "$work/$route/proof.psi" | cmp - "$work/$route/terms.json"
done
receiver/target/debug/examples/definitions module "$work/product/proof.psi" | cmp - "$work/product/terms.json"
receiver/target/debug/examples/definitions impossible verify "$work/product/impossible.certificate"
(cd "$work" && sha256sum -c "$root/landmarks/riemann/reflection/factors/traversal/artifacts.sha256")
```

## What is checked

* The ordinary [receiver](../../../../../receiver/examples/definitions.rs)
  checks the complete Euler module (8,059 Psi bytes). It also extracts and
  independently verifies [the single-factor target](../../../../../receiver/)
  `impossible` (3,946 certificate bytes). The decoded certificate must
  coincide with slots 4–6 of the complete module, including `separate`
  and `cancel`. Lean checks all six declarations, including `factor`,
  `at_index` and `product_nonzero`, with no axioms.
* The Lean exporter accepts an explicit constant motive, an empty case
  and a three-binder step over the final list parameter. It lowers the
  recursive-result binder to a call on the tail with every other argument
  unchanged. It refuses a missing earlier helper, recursion on a different
  parameter and an opaque step supplied as an argument.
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
* The caller uses the terms restored from the Lean-first artifact.
  The abstract result is a package in a carrier `W`. Lean chooses
  `W = {x // P x}`, supplies its constructor and projections, and enumerates
  the input finite set as `s.attach.toList`. Lean uses list induction for
  one equality, that projecting the package gives the ordinary list
  product. The evidence for `P` comes from the saved traversal.
  Proving the projection equality by recursion would require the
  result type to depend on the list. The [Omega specification
  proposal](https://github.com/CathedralOS/Omega/issues/30526) describes
  this missing step.
  `Finset.prod_map_toList` and `Finset.prod_attach` identify this product
  with the requested finite product.
* In the [Euler caller](../Factors.lean) only the induction argument
  changes. Lean supplies the normed-field identities, the character bound
  and the strict growth of prime powers. The saved `product_nonzero`
  applies the traversal-derived rule using the saved single-factor proof.
  The challenge checks the compiled statements of the induction law,
  `Reflection.finiteProduct` and `Reflection.factors`, and requires direct
  dependency edges from the caller down both branches. The concrete
  results allow exactly `propext`, `Classical.choice` and `Quot.sound`.

Omega must reject an ill-typed proof and a non-decreasing recursive call.
The receiver must reject well-typed changes to constructor order and field
order. It also refuses a valid extra machine contract whose statement is
saved in this carrier without a proof body. Lean must detect two
well-typed substitutions that drop the head or tail of the computation
and a shortcut through `Finset.prod_induction`.

The single-factor receiver refuses a changed premise, an invalid proof
body and direct or unused axioms. A separate well-typed Omega variant
inlines the factor expression in the body of `at_index` while retaining
the reference to `factor` in its type. The dependency check must detect
the missing call in the **body**.

The reverse control changes the Lean step to ignore its recursive result
and use the unit again. Its exported proof must match the independently
changed Omega proof byte for byte and fail comparison with the original.

This fragment covers one list family, a constant result carrier and the
application terms used here. Dependent motives, general inductives and
arbitrary recursive Lean definitions remain outside it. The
[insertion proof](../induction/) follows a separate route using an
abstract structural induction rule.

## Compiler compatibility

The [qualification probes](../../../../../tools/qualification/#generic-list-matches)
isolate the type of a list field and structural recursion on its tail.
[Omega #30520](https://github.com/CathedralOS/Omega/issues/30520) records
the behavior on two later releases. Use the [Proofs pin](../../../../../omega-revision)
for this replay.
