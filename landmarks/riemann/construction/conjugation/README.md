# Conjugation on finite adeles

`AdeleStar.lean` extends the involution of a number field to its restricted product of finite completions. It pulls primes back through conjugation, transports each completion from the reflected prime, and uses the ramification formula to preserve integrality. Density of the field proves that transport in the two directions composes to the identity.

```lean
import AdeleConjugation
open Quadratic.Level.Finite
attribute [local instance] adelicStar
```

For the concrete CM field, `star_embed D x` handles the diagonal and `star_insert D x` handles a scalar supported over the rational integer N. The support is stable under conjugation because every ring endomorphism fixes natural numbers. `scalar_unitary D z` gives the norm-one equation for a lifted scalar. No group realization is assumed or constructed here.

## Replay

Complete the [adelic replay](../../inequality/ramification/adelic/#replay).
Retain its exported `LEAN_PATH` and set `adelic` to the printed absolute
evidence directory. From the Proofs root run

```sh
set -e
(cd .out/upstream/mathlib4 && lake build Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification)
out=$(mktemp -d "$PWD/.out/conjugation.XXXXXXXX")
src=landmarks/riemann/construction/conjugation
export LEAN_PATH="$out:${adelic:?adelic evidence directory}:$LEAN_PATH"
for m in PlaceMap AdeleStar AdeleConjugation ConjugationChecks; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$m.olean" "$src/$m.lean" || exit 1
done
```

`ConjugationChecks` audits axioms and rules out the identity involution by detecting a nonfixed diagonal element. The completion construction in `PlaceMap.lean` adapts [grh-lean Basic.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/Basic.lean) under the [Apache 2.0 license](LICENSE).
