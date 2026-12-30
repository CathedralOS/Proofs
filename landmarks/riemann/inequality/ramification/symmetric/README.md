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

## Fixing the source action

The [source weights](../weights/) specify one degree per label. At each
label [SourceAction](SourceAction.lean) applies the symmetric power to
the entrywise conjugate of the embedded matrix. Take their tensor product
and relabel the basis using the explicit monomial equivalences. If
$h$ is the class number, $k$ the source rank and $f$ the number of active
places, the resulting space of forms has dimension

$$h\binom{k+a-1}{a}^{f}.$$

Lean proves positivity and an upper bound using a common denominator.
[Criterion.fromSource](FromSource.lean) now asks for a cutoff and
[estimates](../classes/FromClasses.lean) on this concrete space. Those
still include constructing the lift, comparison data and Hecke system.
Fixing the action narrows the search for the estimates. It does not
prove existence of the estimates, RH or Dirichlet GRH.

## Dependency counts

[SourceChecks](SourceChecks.lean) verifies the previous conclusions,
the new premise, proof dependencies and the allowed axiom set.
[The local report](../../../criterion/reports/source.json) counts
66 saved Omega definitions among 2,724 local declarations. The
[full graph](../../../criterion/reports/source-full.json) contains
97,526 declarations and 37,776,448 nodes. The additional definition
is `Transported.intertwine`. The full graph has 152,349 more nodes
relative to [the earlier conditional theorem](../grid/#full-dependency-counts),
which allowed the representation to be chosen along with the estimates.
The two theorems have different premises. This is no evidence of
compression against the pinned reference.

## Replay with the source action

Complete the [weight replay](../weights/#replay) and retain its exported
`LEAN_PATH`. The following also runs every symmetric power check above.

```sh
(cd .out/upstream/mathlib4 && lake build Mathlib.Data.Sym.Card Mathlib.Data.Fin.Tuple.Sort)
lean --run landmarks/riemann/inequality/ramification/Replay.lean --source
```

Set `sourceDir` to the absolute evidence directory printed by the runner.
With the [compiled walker](../grid/#full-dependency-counts) in `build`,
reproduce the full graph from the repository root.

```sh
"$build/closure" "${sourceDir:?source evidence directory}" FromSource \
  --summary Criterion.fromSource > "$build/source-full.json"
cmp landmarks/riemann/criterion/reports/source-full.json "$build/source-full.json"
```

[One-row Schur matrices](../schur/) recover the action in the polynomial
coordinates and compute their Gram matrix.
