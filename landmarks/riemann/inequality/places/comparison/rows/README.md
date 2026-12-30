# A comparison bound from glued rows

These files reduce two inputs at a single lift stage of the conditional Riemann
argument. In namespace `Inequality.Adic.Comparison`, `GluedOperators.operators`
constructs `Hecke.Operators` for any stage with `45 ≤ D.logB`. It derives the
entire `energy` field at the base twist and `clearing.keep` at each selected
finite twist. For a family of stages, [FrameTower](FrameTower.lean) supplies these operators in
`Metrics.Tower.Inputs.stages` with their existing determinants.

## What improves

Write $A=fmb(\log b)^2$. The reference bounds squared norms by $e^{6A}$
using a second estimate for gluing after summing the frame in tuple space.
Instead sum the glued rank-one maps in the target space. For $N$ packets,
$K$ column fillings, stabilizer multiple $a$ and hook number $h$, suppose
each glued vector has squared norm at every automorphism at most
$a e^{2A} h^2$. The pairing includes $a$, with each coefficient row repeated
$a/|\operatorname{Stab}|$ times. For arbitrary $\sigma$ the first factor of
a transported inner product uses $c \circ \sigma \circ c$ where $c$ is complex conjugation.
Two applications of the same row estimate and Cauchy–Schwarz bound the
operator norm by

$$
 NK a e^{2A} h^2 \le N e^b a e^{2A} \le e^{5A/2}.
$$

Here $K,h\le e^{x^{999}}$, $3x^{999}\le b$ by the actual scale fields,
and $(N e^b a)^2\le e^A$ retains one factor dropped in the reference.
[Frame.det](GluedGrowth.lean) therefore gives $|\sigma(\det U)|\le e^{5tA/2}$
for the compressed operator $U$ in dimension $t$. The original adapter weakens
$5/2$ to the existing $3$ to use the unchanged downstream interface.
No improvement to the final criterion coefficient follows automatically.

## Inputs and proof boundaries

* [GluedRows](GluedRows.lean) proves contraction at every complex automorphism.
  The saved [Omega proof](orthogonal.omg) moves the projector across the
  pairing and combines the two vanishing conditions. Lean specializes that
  argument to the kernel of the projector plus the range of the Hecke
  polynomial. The test map detects orthogonality to true lifts at the
  ordinary embedding. Uniqueness there identifies the projected component
  in the splitting at all embeddings.
* [FalseLiftSplit](FalseLiftSplit.lean) gives an optional constructor
  `Split.ofTests` that derives the decomposition from orthogonality to false
  lifts. Project onto the image of the sum of the two residual subspaces
  and the true lifts. The remaining vector is fixed by the projector.
  Rank-nullity puts it in the Hecke kernel, hence it is a false lift.
  The test at the ordinary embedding forces that vector to vanish.
* [GluedOperators](GluedOperators.lean) also proves the rank-one expansion
  from a tight frame identity, a scaled adjoint and the definition of the
  comparison map. Each finite place may use a different expansion. The
  row and dual coordinates must be integral at the place and its conjugate
  respectively. Closure of the valuation ring under addition and
  multiplication proves preservation of integrality.
* The arguments leave open construction of the actual automorphic spaces
  and maps, false-lift orthogonality, the symmetry and normality identities,
  frame and gluing estimates, class and hook counts, and local coordinates.
  They retain the projection clearing determinant and preservation hypotheses,
  pairing proportionality, exchanges and the remaining witness data.
  [Generator tests](../adjoints/) can supply the two operator identities.

## The full product of ratios

[FrameBudget](FrameBudget.lean) keeps the sharper rate at every lift.
Let $L=\log b$, $B=f a L^3$ and $k=r+1-m$. The original
[height estimate](../../ratios/Allowance.lean) allows $9B$ for the
single-stage charges after multiplying by $m$, before subtracting the
main term. For the explicit frame hypotheses above, three estimates give
a smaller allowance.

1. The gap between the two exponential scales gives $r/k\le 1+1/L$.
   The finite projection costs at most $(1+1/L)B$.
2. Since $m^2\le4x$ and $a=xb$, the archimedean charge $5mA/2$ is at
   most $10 B/L$.
3. Use the [exchange identity](../../hecke/Exchange.lean) before rounding
   its height up to five units. Its non-main charges cost at most
   $4B+B/L$.

Adding gives $(5+12/L)B$. The scale assumptions imply $L\ge10^8$
once $45\le L$. [FrameTower](FrameTower.lean) supplies both the usual
tower inputs and a direct bound for the entire ordered product.
`Frames.volume_height` bounds the height of the ratio of the base
determinant to the determinant at the chosen twist by

$$
 t\bigl(b/4+5.00000012\,B-\mathrm{main}\bigr).
$$

This still needs the auxiliary vectors, chains, [Rallis identity](../../metrics/RallisProduct.lean)
and glued operators at the relevant stages. The comparison concerns the
intermediate loss term with stronger input data. It gives no reduction
of the final criterion coefficient by itself.

## Source and replay

See the pinned upstream [test-space decomposition](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/TestedForms.lean#L570-L618)
and [one-lift bounds](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean#L350-L718).
The local argument uses its own coordinate interfaces and proofs.

Retain `LEAN_PATH` from the [metric replay](../../metrics/#reference-and-replay),
including the checked receiver, comparison and Hecke modules. From the
Proofs root, with the [pinned tools](../../../../../../mathematics/#run-the-checks),
run

```bash
set -eu
units=(ReceiveOrthogonal GluedRows FalseLiftSplit GluedGrowth GluedOperators FrameBudget FrameTower GluedChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
lean -j1 -DwarningAsError=true --run landmarks/riemann/inequality/ramification/Replay.lean --glued
```

The [driver](../../../ramification/Replay.lean) checks the [native receipt](artifacts.sha256).
Omega rejects [two mutations](controls.sha256), substituting a kernel witness for a fixed-point witness
and using the wrong vanishing condition. Lean rejects an extra identity
application in the reference proof. `repeated_row` tests why the estimate
must pay for the number of rows. [GluedChecks](GluedChecks.lean) follows
the proof dependencies through the ratio estimate to the recovered Omega
body. It permits only the three standard Lean axioms for the volume bound.
The recovered Omega lemma uses none.
