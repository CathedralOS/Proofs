# Testing a probe on the full lattice

[FrameClearance](FrameClearance.lean) connects the [finite residue quotient](../residuetest/)
to the [denominator test](../away/). Fix a complex linear functional
$F$ on the full source and the finite prime support $S$. Write $C_S$
for complex numbers that become algebraic integers after multiplication
by a product of powers of primes in $S$.

## Two tests

Let $b_{ci}$ be the short columns and $d_c$ the denominator of the
inverse frame action at class $c$.

* **Exact on the full lattice.** The image of the gauge lattice under
  $F$ lies in $C_S$ if and only if the values on every $b_{ci}$ and
  one [correction](../residuetest/IntegralGenerators.lean) per residue
  profile lie there. The [additive subgroup](ClearedSubgroup.lean)
  is stable under multiplication by algebraic integers. Linearity
  therefore removes the integral basis multiples from the tests.
* **Sufficient using just columns.** [DividedColumns](DividedColumns.lean)
  asks for $F(b_{ci})/d_c$ in $C_S$ for every column. The frame coordinates
  of a lattice vector have the form $a_{ci}/d_c$ with $a_{ci}$ integral.
  Its image is a sum of the tested values multiplied by those numerators.
  This route can impose stronger conditions since the possible numerators
  satisfy residue equations.

## Use with a restricted source

For each translate and probe, take $F$ to be their composition with
the inverse realization of the full source. Use `awayOfFrames` with
the restriction map and the part of the [raw lift](../colength/GaugePresentation.lean)
following restriction. It supplies the first argument to
[`certificates`](../away/SupportedMatrices.lean). The all-column test
on the full lattice is sufficient for its pullback. Necessity on the
pullback is not claimed.

The tests are finite **per functional**. The probes may be infinite.
Constructing the raw lift, choosing detecting probes, proving the
column and correction conditions or the stronger divided bounds, and
giving the local matrices over supported primes remain open.

## Replay

Keep both [residue](../residuetest/#replay) and [denominator](../away/#replay)
modules and their dependencies on `LEAN_PATH`. From the repository root run

```bash
set -eu
src=landmarks/riemann/inequality/ramification/clearance
out=$(mktemp -d "$PWD/.out/clearance.XXXXXXXX")
units=(ClearedSubgroup FrameClearance DividedColumns ClearanceChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```

[ClearanceChecks](ClearanceChecks.lean) checks axioms and direct
dependencies on the finite inclusion test, the numerator formula
and closure under algebraic integer scaling.
