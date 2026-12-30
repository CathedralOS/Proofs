# Residue fields at the level

For `D : @New.Data P (Quadratic.fields cutoff)`,
[ActualResidues](ActualResidues.lean) supplies
`Quadratic.Level.residue D : Fin D.f → Type` with field and finite
enumeration instances. `Quadratic.Level.card D` proves each field has
exactly `D.N` elements. These are the quotients of the ring of integers
of $E=\mathbf Q(\sqrt{-d},\zeta_{q_1})$ by the distinct prime ideals
dividing the record's $\pi_N$. The order of enumeration is arbitrary.

## Counting the primes

- [LevelDegree](LevelDegree.lean) proves $[E:\mathbf Q]=2f$.
  Irreducibility descends from the cyclotomic field of order $d$
  via the existing Gauss sum embedding. Coprimality of $q_1$ and $d$
  follows from the parameter congruence.
- [SplitPrime](SplitPrime.lean) lifts a prime ideal above $N$ into
  the cyclotomic field of order $q_1d$. Since $N\equiv1\pmod{q_1d}$,
  its inertia degree and ramification index are both one. Multiplicativity
  in towers gives the same conclusion in $E$.
- [PrimeSupport](PrimeSupport.lean) shows that an integral factor of $N$
  has squarefree principal ideal. Each prime factor contributes $N$ to
  the ideal norm. [LevelCount](LevelCount.lean) uses conjugation invariance
  of the norm and $\pi_N\overline{\pi_N}=N$. If $k$ primes divide $\pi_N$,
  then $N^{2k}=N^{2f}$, so $k=f$.

This replaces the place-by-place bijection argument in
[the pinned source](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Columns.lean#L592-L629).
The degree argument follows
[FieldsAndPlaces](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Data/FieldsAndPlaces.lean#L211-L232).
No new splitting assumption or large-scale bound is required. The
arithmetic here supplies the fields and their sizes for the
[residue equations](../../inequality/ramification/points/). It leaves the
action, equations on forms and other system estimates open.

## Replay

Complete the [points replay](../../inequality/ramification/points/#check-the-route)
and retain its parent `LEAN_PATH`. Set `orbit` to the absolute evidence
directory printed by that replay. From the Proofs root run

```sh
set -e
src="$PWD/landmarks/riemann/construction/residues"
run=$(mktemp -d "$PWD/.out/residue.XXXXXXXX")
export LEAN_PATH="$run:${orbit:?points evidence directory}:$LEAN_PATH"
cp "$src"/*.lean "$run/"
for name in LevelDegree SplitPrime PrimeSupport LevelCount ActualResidues LevelChecks; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$run" \
    -o "$run/$name.olean" "$run/$name.lean"
done
```

[LevelChecks](LevelChecks.lean) checks the declarations' axioms,
instantiates the actual fields in the residue generators and proves
that exactly one conjugate vanishes at every prime above $N$.
