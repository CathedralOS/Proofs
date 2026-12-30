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
