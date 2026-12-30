# Using the tower in a presentation

[The metric construction](README.md) takes `u : Adic.Metrics.Tower t`.
[TowerPresentation](TowerPresentation.lean) uses it in
`Inequality.Ramification.Arithmetic`. For
`d : TowerPresentation K a G T I u`, the following reductions are definitional.

* `d.presentation` has the fields of the [previous presentation](../../ramification/colength/GaugePresentation.lean).
  The base evaluation fixes its number of coordinates, lift, matrix and
  positive definiteness. There is no second choice of these fields.
* `d.system lattice` is `target K a lattice u.family d.presentation`.
  Replacing its metric data by the tower again leaves it unchanged.
* `d.hecke lattice inputs h` constructs `Hecke.SystemData` directly for
  this target. It uses the same tower inputs and Rallis formulas as
  `Tower.Inputs.realize`. The lemma `d.size lattice x σ` rewrites the
  size test as `u.energy x σ`.

## Two kinds of local tests

[CommonProbes](CommonProbes.lean) uses the auxiliary spanning vectors.
For `a : Tower.Auxiliary u`, choose a basis from `a.vectors`. At one
place $v$, assume a nonzero $δ$ with $|δ|_v\le |γ(ξ)|_v$ for **every**
allowed twist. The finite set `a.common δ` consists of the dual basis
maps divided by $δ$. Passing all these tests writes the vector in every
allowed twist as a locally integral combination of the scaled vectors.
This is sufficient for membership. The minor bounds for this particular
test set and the uniform bound on $δ$ remain inputs.
For a fixed twist instead, `a.detectAt` uses `a.common (a.γ ξ)` at every
allowed place and needs no extra uniform lower bound.

[GaugeProbes](GaugeProbes.lean) instead starts with a single twist.
The rows of the completed gauge matrix $A$ need not belong to the
algebraic closure of $\mathbb Q_p$. Approximate $A$ by a matrix $M$
in that dense subfield so that $(M-A)B$ has every entry of absolute
value strictly less than one, with $BA=1$. By the ultrametric inequality
the map $1+(M-A)B$ preserves all positive supremum bounds. Consequently
$M$ and $A$ impose **exactly the same** bounds on every input vector.
Pulling the coefficients back to $\mathbb C$ gives the linear probes.

* `u.probe_bound v ξ y` works at any positive bound.
* `u.probe_iff v ξ y` specializes to membership.
* `u.probe_separates v ξ y` shows that zero readings imply $y=0$.

The construction uses choice. A single finite test set for an infinite
family of twists with exact equivalence still needs a separate argument.

## Replay

Add both the [metric](README.md#reference-and-replay) and
[colength](../../ramification/colength/#replay) outputs, with their
dependencies, to `LEAN_PATH`. From the Proofs root

```bash
set -eu
src=landmarks/riemann/inequality/places/metrics
out=$(mktemp -d "$PWD/.out/tower.XXXXXXXX")
units=(TowerPresentation CommonProbes GaugeProbes)
nice -n 9 lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```

All three modules audit their axiom sets. The last includes a counterexample
to weakening the strict contraction to a nonexpansion.
