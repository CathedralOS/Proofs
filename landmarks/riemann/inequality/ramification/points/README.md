# Cyclic coordinates from evaluation points

[Criterion.fromPoints](FromPoints.lean) has the five conditional
conclusions of the [adaptive argument](../../adaptive/).
It proves the same $2+10^{-50}$ bound from a single basis of the full
space indexed by points, with an abelian group of scalars acting freely
on those points. The values may be vector-valued. No per-generator
charts or commutation proofs are required.

## Why sampling works

For a scalar of order $r=N-1$, its [powers](Scalars.lean) give a free
action of the additive group of residues modulo $r$. Choose a
representative in each orbit. Evaluate a form and its first $r-1$
translates at every representative.

[FreePoints](FreePoints.lean) proves injectivity by propagating zeros.
If the translate vanishes at a point, the original form vanishes at
the next point. This allows nontrivial twists on the values. Every
point occurs exactly once, so the sample space and the original space
have equal dimensions. The resulting equivalence intertwines translation
with cyclic shift, including the wrap at $r$. The [restriction](../)
then gives the image and codimension estimates.

The outstanding arithmetic inputs include the free action, evaluation
basis, scalar representation, vanishing law, orders of the generators
and zero-sum description of the cut. The remaining [lattice and
projection hypotheses](../RealizeCut.lean) and [Hecke data](../../places/hecke/)
are also required. This is a conditional reduction in Lean using the
saved Omega proof of the restriction.


## Residue-field input

[Criterion.fromResidues](FromResidues.lean) further specializes this
argument to a product of unit groups. Supply $f$ fields of cardinality
$N$ and a free action of the product on evaluation points. For each
place $i$ the cut equation sums over **every nonzero element** in the
field at $i$, acting trivially in the other coordinates.

[Residues.lean](Residues.lean) chooses a primitive unit at each place.
The one-place inclusion is injective, so the order remains $N-1$ in
the product. Its first $N-1$ powers enumerate the units without
repetition. Reindexing the sum gives the cycle equation used above.
[ResidueChecks](ResidueChecks.lean) verifies both cases in the field
of five elements. Powers of 2 visit every unit, while −1 has fourth
power one and misses 2.

The [upstream scaling argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L599-L650)
also passes to local integral units and norm-one ideles. Identifying
[the actual places](../../../construction/residues/) now follows from the degree and norm formulas.
[Principal levels](../stabilizer/) and the [standard unitary group](../unitary/)
descend the scalar action to the residue product. The resulting equations
appear in the [source criterion](../symmetric/FromSource.lean).

## Check the route

Complete the [adaptive replay](../../adaptive/#replay), keeping its
exported `LEAN_PATH`. From the Proofs root run

```sh
lean --run landmarks/riemann/inequality/ramification/Replay.lean --points
```

[PointChecks](PointChecks.lean) builds a chart for the signed swap on
two slots. It also shows why moving the point while leaving the form
unchanged violates the vanishing law. The checker verifies the modified
premise, all five conclusions, the axiom limits and proof-body paths
through the chart and adaptive estimates to 51 saved Omega definitions.

## Dependency inventory

[Routes.lean](Routes.lean) checks each statement against the Hecke
endpoint after substituting only its premise. The [generated inventory](../../../criterion/reports/routes.json)
records the three Lean axioms, every saved Omega name reached through
proof bodies and the size of the local declaration closure. The
[counter](../../short/LocalCost.lean) follows types, values and
inductive structure for the local totals. It counts shared expressions
once per type, value or recursor rule. The extended module list must
reproduce the weighted entry in the [earlier inventory](../../../criterion/reports/chain.json).

| Criterion | Premise under Projection | Local declarations | Type nodes | Body nodes | Saved Omega |
| --- | --- | ---: | ---: | ---: | ---: |
| fromComparison | ComparisonEstimates | 1,614 | 198,466 | 1,324,749 | 45 |
| fromHeightCost | ComparisonEstimates | 1,589 | 192,988 | 1,314,998 | 47 |
| fromHecke | HeckeEstimates | 1,692 | 204,646 | 1,357,197 | 48 |
| fromAdaptive | HeckeEstimates | 1,669 | 200,813 | 1,368,732 | 48 |
| fromOrbits | OrbitEstimates | 1,775 | 224,829 | 1,397,323 | 51 |
| fromPoints | PointEstimates | 1,808 | 233,717 | 1,431,911 | 51 |
| fromResidues | ResidueEstimates | 1,833 | 239,118 | 1,442,870 | 51 |

Only compare compression within a shared premise. Including imported
dependencies, the [comparison pair](../../places/comparison/#nine-units-for-the-height)
saves 14,623 nodes. The [Hecke pair](../../adaptive/#measured-cost)
adds 7,221 nodes while improving the coefficient. Neither comparison
measures an unconditional proof of RH or GRH.
