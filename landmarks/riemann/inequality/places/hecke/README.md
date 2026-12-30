# The inverse Hecke height

[Criterion.fromHecke](FromHecke.lean) has the five conclusions of
[Criterion.fromHeightCost](../comparison/HeightCost.lean) under the revised
`Projection.HeckeEstimates` premise. For each lift we now **derive** the
inverse height of the normalized Hecke value from three exchange products
and local test forms. Write $B=fa\log^3(b)/(mk)$, $k=r+1-m$ and let $D$
denote the direction amount. [Exchanges.five](Exchange.lean) gives

$$h(\rho^{-1})\le k(5B-D).$$

The [pinned proof](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean#L860-L1088)
charges $10mx_1+k(6B-D)$. [The adapter](HeckeSystem.lean) weakens the
new estimate to this cost, preserving the existing conditional remainder
coefficient of 2.00001.
[Adaptive projection weights](../../adaptive/) use the smaller bound
directly and lower the coefficient to $2+10^{-50}$.

## How the saving works

1. **One main ratio.** At a finite place $v$, take two test forms, one
   for $v$ and one for its conjugate **at the same twist**. Write $p$ for
   the product of their pairings with the lift $φ$, and $s$ for the
   square of a secondary ramified ratio. The [rank-one projection](TestPairs.lean)
   gives $p/\lVert φ\rVert^2$. [Omega](pairings.omg) cancels the product
   $p$ and the square $s$ in $(p n)(s^{-1}(s p^{-1}))=n$, where
   $n=1/\lVert φ\rVert^2$. This uses both nonzero hypotheses.
2. **Height of the four factors.** In [Tests.height](MainRatio.lean)
   the untwisted norm costs $B-J$, where $J$ is the sum of jet sizes.
   The projection costs $B$, the inverse secondary square costs $2x_1$,
   and $s/p$ costs $2B+J-D$. For the last factor the common multiplier
   is $c\overline c$, obtained by multiplying the local test inequalities.
   Level powers are free because the level is coprime to the prime.
   The total is $4B+2x_1-D$.
3. **All three exchanges.** The center has $7m/2$ ramified and $k/2$
   main factors. The two signs add $m$ and $m/2$ ramified factors.
   Squaring gives $10mx_1+k(4B+2x_1-D)$. The [scale record](Exchange.lean)
   implies $m\le k$ and $12x_1\le B$, so all ramified costs fit in $kB$.

## What remains conditional

[Tests](MainRatio.lean) requires the untwisted norm estimate, its relation
to the twisted ratio, the real nonzero secondary ratio and its inverse
height, small conjugates of the multiplier, local test witnesses and
summable bounds for the prime losses and projected pairings.
[Exchanges](Exchange.lean) requires the three-product identity and
the individual ramified bounds. The arithmetic characters, lifts,
projection clearings and remaining [system inputs](../comparison/#remaining-inputs)
still need realization. The results do not establish an unconditional RH.

## Replay

Complete the [operator replay](../comparison/#check), retaining its
`LEAN_PATH`. From the Proofs root with the same pinned tools

```bash
set -e
src="$PWD/landmarks/riemann/inequality/places/hecke"
run=$(mktemp -d "$PWD/.out/hecke.XXXXXXXX")
cat "$src/pairings.omg" receiver/envelope.omg > "$run/main.omg"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
receiver="$PWD/receiver/target/debug/examples/definitions"
(cd "$run"
 nice -n 10 "$omega" --emit-psi proof.psi main.omg
 nice -n 10 "$receiver" module proof.psi > proof.json
 sha256sum -c "$src/artifacts.sha256"
 sed 's/inverse(s, hs)/inverse(s, hp)/' "$src/pairings.omg" > Wrong.omg
 status=0
 nice -n 10 "$omega" --check Wrong.omg > Wrong.log 2>&1 || status=$?
 test "$status" -eq 1
 grep -q 'recover_norm' Wrong.log
 grep -q 'ArgumentTypeMismatch' Wrong.log)
cp "$src"/*.lean "$run/"
export LEAN_PATH="$run:$LEAN_PATH"
(cd .out/upstream/mathlib4
 for name in Recover TestPairs MainRatio Exchange HeckeSystem FromHecke HeckeChecks; do
   nice -n 10 lake env lean -j1 -DwarningAsError=true -R "$run" \
     -o "$run/$name.olean" "$run/$name.lean"
 done)
```

[Recover](Recover.lean) checks the exported definition against a separately
written Lean type and proof. [HeckeChecks](HeckeChecks.lean) follows proof
bodies from the endpoint through the Omega term, checks the axiom set and
shows that cancellation fails if either factor vanishes. The source
mutation substitutes proof of the wrong nonzero condition.
