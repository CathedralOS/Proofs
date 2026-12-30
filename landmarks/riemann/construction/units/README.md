# Norm-one units modulo the level

[Quadratic.Level.residueUnits](ResidueUnits.lean) gives a multiplicative
equivalence for the concrete number field $E$ and level $N$ of
`D : @New.Data P (Quadratic.fields cutoff)`.

$$
\{u\in (\mathcal O_E/(N))^\times : u\bar u=1\}
\simeq \prod_{\mathfrak p\mid (\pi_N)} (\mathcal O_E/\mathfrak p)^\times .
$$

The right side is exactly `Residues.UnitsAt (Quadratic.Level.residue D)`.
The map reduces a representative at each chosen prime. Both groups
therefore have order $(N-1)^f$.

1. [LevelCRT](LevelCRT.lean) uses the [disjointness of conjugate
   supports](../residues/LevelChecks.lean) and squarefreeness of
   $(\pi_N)$. Chinese remaindering first separates $(\pi_N)$ from
   $(\bar\pi_N)$ and then separates the primes on each side.
   Conjugation interchanges the two copies of the residue product.
2. [SplitUnits](SplitUnits.lean) lifts an arbitrary unit tuple $a$ by
   the pair $(a,a^{-1})$. The [Omega term](coordinate.omg) proves
   uniqueness by cancelling the common first coordinate in two products
   equal to one. [Coordinate](Coordinate.lean) checks the saved term
   against an independent Lean declaration and proof.
3. [Representatives](Representatives.lean) proves simultaneous lifting by
   an integer $x$ with $x\bar x\equiv1\pmod N$. Under that same condition
   $x\equiv1$ at every chosen prime iff $x\equiv1\pmod N$.
   [LevelScaling](LevelScaling.lean) realizes a generator at any chosen
   prime, trivial at the others. Its $n$th power reduces to one there
   precisely when $N-1$ divides $n$.

This is the finite congruence statement underlying
[the pinned scaling construction](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L602-L649).
The representative need only have norm one modulo $N$. The proof makes
no claim of a global norm-one integral lift or support at all adelic
places. The action on forms remains separate.

## Replay

Complete the [residue-field replay](../residues/#replay), retaining its
exported `LEAN_PATH`. From the Proofs root run

```sh
set -e
src="$PWD/landmarks/riemann/construction/units"
run=$(mktemp -d "$PWD/.out/units.XXXXXXXX")
cat "$src/coordinate.omg" receiver/envelope.omg > "$run/main.omg"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
receiver="$PWD/receiver/target/debug/examples/definitions"
(cd "$run"
 nice -n 10 "$omega" --emit-psi proof.psi main.omg
 nice -n 10 "$receiver" module proof.psi > proof.json
 sha256sum -c "$src/artifacts.sha256"
 sed 's/second(y), h), hy/second(y), h), hx/' "$src/coordinate.omg" > Wrong.omg
 status=0
 nice -n 10 "$omega" --check Wrong.omg > Wrong.log 2>&1 || status=$?
 test "$status" -eq 1
 grep -q 'norm_coordinate' Wrong.log
 grep -q 'ArgumentTypeMismatch' Wrong.log)
cp "$src"/*.lean "$run/"
export LEAN_PATH="$run:$LEAN_PATH"
for name in LevelCRT Coordinate SplitUnits ResidueUnits Representatives LevelScaling UnitChecks; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$run" \
    -o "$run/$name.olean" "$run/$name.lean"
done
```

The Omega mutation supplies the first element's norm proof twice.
[UnitChecks](UnitChecks.lean) follows the kernel proof through both CRTs
and the saved Omega cancellation, checks axiom limits and constructs a
nonidentity unit trivial on all chosen primes when the norm condition is
removed.
