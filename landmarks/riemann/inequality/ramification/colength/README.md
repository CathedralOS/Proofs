# One matrix per finite place

[Criterion.fromPresentation](FromPresentation.lean) reduces the five
[conditional conclusions](../../../) to estimates for a single lift
on each admissible record. The cutoff is uniform. The source is the
pullback of the [gauge lattice](../gauges/), and the normalized maps
are determined by the two factors and the scalar in the prime budget.

## Why testing a basis works

Fix a valuation ring $O$, an $O$-submodule $N$ of the source space
and a determinant budget $z\in O$. A family $x$ passes if some
square matrix $A$ over $O$ has $\det A\mid z$ and every row of
$Ax$ lies in $N$. This is a simultaneous test. For the even pairs in
$\mathbb Z^2$, each standard basis vector passes alone at 2. The pair
[needs 4](ColengthChecks.lean) because all four entries must be even.

1. Express an arbitrary family in the lattice as $x=Cb$ in its integral
   basis $b$. If $A$ works for $b$, [adjoin](FamilyExtension.lean) the
   rows of $x$ using the block matrix with rows $(1,-C)$ and $(0,A)$.
   The first block of the image vanishes. The determinant stays the same.
2. [Eliminate](RowRemoval.lean) the last column by choosing a pivot of
   largest local absolute value. It divides every entry. Row additions
   preserve the determinant. [Omega](eliminate.omg) proves that the
   changed row still maps into the submodule. Expansion along the cleared
   column shows the complementary minor's determinant divides the old one.
3. Repeat for all the appended basis columns. [BasisColength](BasisColength.lean)
   proves both directions, including empty families and zero pivots.

## What remains to construct

[PullbackFree](PullbackFree.lean) proves that the actual restricted
source is finite free over the integers. At every place, give
[linear probes](LatticeProbes.lean) detecting integrality for all
allowed twists. Supply **one** matrix on this basis whose determinant
divides $\ell^j$ with $j$ within the local error budget. All rows
must meet the same bound $\ell^{\mathrm{error}-\mathrm{gain}}$
for every probe and translate. The ultrametric inequality makes this
simultaneous bound an $O$-submodule, so the basis argument supplies the
[full chain](../../divisibility/Single.lean). The probe set and the set
of places can both be infinite.
[Outside the prime support](../away/), clearing the probe denominators
using supported primes gives the identity matrix at zero cost.

[GaugePresentation](GaugePresentation.lean) derives the required range,
normalization and integral inclusion for [the previous criterion](../arithmetic/).
The factorization with its moment estimates, prime budget, probe certificates,
[signed-column bounds](../columns/) and [Hecke data](../../places/hecke/)
are still hypotheses. There is no assertion here that every abstract
chain admits a description by linear probes.

Compare the pinned [local divisibility theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L407-L438).
It separates the conductor, exceptional small primes, ordinary small
nonsplit primes and the remaining places. That theorem concerns its own
source forms and lift. This proof does not import it.

The [local report](../../../criterion/reports/presentation.json) follows
69 saved Omega definitions among 3,410 local declarations. The
[full report](../../../criterion/reports/presentation-full.json) counts
98,365 declarations and 38,771,707 expression nodes. Lean supplies
the surrounding algebra and analysis. The changed hypothesis precludes
a same-statement compression claim against the previous criterion.

## Replay

Keep the modules from [arithmetic](../arithmetic/#replay) and their
dependencies on `LEAN_PATH`. Use the same compiled dependency walker
in `build` and run from the repository root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification
reports=landmarks/riemann/criterion/reports
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean \
  ReceiveElimination RowRemoval FamilyExtension ColengthChecks BasisColength \
  LatticeProbes PullbackFree GaugePresentation FromPresentation PresentationChecks
log=$(mktemp)
lean -j1 -DwarningAsError=true --run "$src/Replay.lean" --colength > "$log"
cat "$log"
out=$(sed -n 's/^Evidence in //p' "$log")
test -s "$out/presentation.json"
export LEAN_PATH="$out:$LEAN_PATH"
"$build/closure" "$out" FromPresentation --summary Criterion.fromPresentation > "$out/presentation-full.json"
cmp "$reports/presentation-full.json" "$out/presentation-full.json"
```

The replay compares the saved proof to an [independent Lean term](ReceiveElimination.lean),
rejects a swapped pivot and an inserted identity application, and checks
[body dependencies and axioms](PresentationChecks.lean).
