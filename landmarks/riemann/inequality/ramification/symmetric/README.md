# Unitary symmetric powers

For a unitary matrix $g$ of size $k$, [symPower](SymmetricPower.lean)
constructs a unitary representation in every degree $a$. It works
also for degree zero and for an empty alphabet.

1. The [tensor action](TensorAction.lean) acts on words of length $a$.
   Two words have [the same multiset](WordOrbits.lean) precisely when
   a permutation of their positions takes one to the other.
2. The [inclusion](OrbitColumns.lean) $P$ has one column per multiset.
   A fiber of size $m$ contributes $1/\sqrt m$ in each matching row
   and zero elsewhere. Thus $P^*P=1$. The projection $PP^*$ fixes
   every matrix whose rows are constant on each fiber.
3. Simultaneously permuting row and column leaves the tensor entry
   unchanged. Hence $T(g)P=P R(g)$ for $R(g)=P^* T(g) P$.
   [Omega](restrict.omg) proves this relation composes in order.
   [Lean](ReceiveRestrict.lean) compares the transported proof with
   an independent term, then uses it for multiplicativity of $R$.
   Taking adjoints gives unitarity.
4. [Pure powers](PurePowers.lean) give the entries $g_{ij}^a$.
   The binary word with one of each symbol has two orderings.
   Its raw indicator has squared norm two, so normalization matters.

[Relabeling](ReindexAction.lean) changes the basis indices by any
equivalence, preserving products and unitarity.

## Replay

From the root, retain the environment of the [grid replay](../grid/#replay)
including the receiver and pinned mathlib. Run

```sh
(cd .out/upstream/mathlib4 && lake build Mathlib.Data.Sym.Card Mathlib.Data.Fin.Tuple.Sort)
lean --run landmarks/riemann/inequality/ramification/Replay.lean --symmetric
```

The runner checks the three [artifact digests](artifacts.sha256), changes
the ambient factor in the mixed associativity step to require an Omega
type error, and inserts a valid identity application in the independent
Lean term to require a proof-body mismatch.
