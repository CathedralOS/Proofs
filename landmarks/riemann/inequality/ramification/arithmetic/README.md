# Integrality and size tests on the arithmetic lattice

[Criterion.fromIntegralFrames](FromIntegralFrames.lean) derives the five
[conditional conclusions](../../../) from one hypothesis on a uniform
cutoff. It constructs the short arithmetic basis for every allowed
record. No choice of a good frame, global denominator or covering
constant is part of the hypothesis.

[One matrix per place](../colength/) specializes this criterion to a
factorized map on the pullback lattice and derives the local chains
from simultaneous tests on a fixed integral basis.

## Construction

Write $x=fk$ for the product of the half-degree and the width and
$N=q_1d$ for the conductor used here. The [dual minimum](../pairing/)
is at least $1/N$. The [covering estimate](../covering/) in real
dimension at most $2x$ gives [short frames](../short/) with entries
bounded at all embeddings by $4Nx\sqrt{x}$. This fits inside the
[budget](../prices/) for $C=6Nx^2$.

[Frame columns](../localize/) span the forms. The [local action](../gauges/)
proves they belong to the lattice cut out by the inverse action at each
finite place. The squared sizes of their twists, including all the
residue differences, cost at most $4^f (C^5)^e$ for total degree $e$.
[Omega](../prices/charge.omg) combines the counts for the two factors.
The bound is at most $\exp(fa\log^3 b)$.

## Remaining hypothesis

[Arithmetic.Inputs](ArithmeticInputs.lean) requires the following data
for the **same** system and lift at each record with $\log b\ge45$.

* Construct the lift with its projection and local divisibility data.
  Show that the system accepts every restricted vector whose evaluation
  lies in the gauge lattice. There is no Gaussian integer requirement.
* Bound the squared size of each raw projected [signed column](../contrast/)
  multiplied by the number of columns, for every translate and twist.
  [Column estimates](../columns/) extend this to arbitrary vectors.
* Provide the [Hecke data](../../places/hecke/) for this system.

The conditional argument uses Lean for the number theory and analysis.
Of 3,279 local declarations, 68 are saved Omega definitions. The [local report](../../../criterion/reports/arithmetic-frames.json) names them.
The [full report](../../../criterion/reports/arithmetic-frames-full.json)
contains 98,209 declarations and 38,572,549 expression nodes including imports.
The hypotheses have changed since
[the source criterion](../symmetric/), so the sizes do not establish
compression of the same theorem.

## Replay

Keep both [gauge](../gauges/#replay) and [short frame](../short/#replay)
modules with their dependencies on `LEAN_PATH`. From the repository
root with the [compiled walker](../grid/#full-dependency-counts) in
`build`, run

```bash
set -eu
src=landmarks/riemann/inequality/ramification/arithmetic
reports=landmarks/riemann/criterion/reports
out=$(mktemp -d "$PWD/.out/arithmetic.XXXXXXXX")
units=(ArithmeticInputs FromIntegralFrames ArithmeticChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
cp "$reports/source.json" "$out/"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$out/"
  lean -j1 -DwarningAsError=true -R "$out" -o "$out/$unit.olean" "$out/$unit.lean"
done
cmp "$reports/arithmetic-frames.json" "$out/arithmetic-frames.json"
"$build/closure" "$out" FromIntegralFrames --summary Criterion.fromIntegralFrames > "$out/arithmetic-frames-full.json"
cmp "$reports/arithmetic-frames-full.json" "$out/arithmetic-frames-full.json"
```
