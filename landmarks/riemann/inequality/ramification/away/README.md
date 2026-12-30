# Primes outside the support

[certificates](SupportedMatrices.lean) supplies the
matrix argument of [Presented.intro](../colength/GaugePresentation.lean).
It lets the caller reserve explicit matrix witnesses for places over
the finite set of primes in the rate support. There can still be
infinitely many such places.

Suppose a set of linear probes detects integrality of each allowed
twist at the other places. Evaluate each probe on each translate of
each basis column. For every resulting value $x$, require

$$
  x\prod_{p\in S}p^{e_p}\text{ is integral over }\mathbb Z,
  \qquad e_p\in\mathbb N.
$$

The exponents may depend on the value. [IntegralProbes](IntegralProbes.lean)
shows that each valuation ring contains every algebraic integer. At
a prime outside $S$ the whole product has absolute value one, so
$|x|_v\le1$. Since gain equals error there, this is exactly the
required bound. The identity matrix works on all columns with
determinant one and local cost zero.

[AwayChecks](AwayChecks.lean) tests the limit for **every** prime.
The reciprocal $1/p$ satisfies the displayed condition exactly when
$p\in S$. For necessity, take a place above the missing prime, where
the reciprocal has absolute value $p$.

[Testing the full gauge lattice](../clearance/) supplies the clearance
condition after restriction. It also gives a sufficient test using only
the divided short columns.

This is a sufficient condition. Verifying the probes and the stated
integrality for the actual lift remains open. The proof does not
assume that every probe value is algebraic without denominators.

## Replay

Keep the [colength modules](../colength/#replay) and their dependencies
on `LEAN_PATH`. Run from the repository root.

```bash
set -eu
src=landmarks/riemann/inequality/ramification/away
out=$(mktemp -d "$PWD/.out/away.XXXXXXXX")
units=(IntegralProbes SupportedMatrices AwayChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for name in "${units[@]}"; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$name.olean" "$src/$name.lean"
done
```
