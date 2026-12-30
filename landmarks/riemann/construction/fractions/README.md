# Global norm-one lifts

For the [concrete tower](../residues/) and its level $N$, write $q$ for
reduction $\mathcal O_E\to\mathcal O_E/(N)$. Let $G$ consist of the
elements $z$ of $E^\times$ with $z\bar z=1$ that admit a presentation
$z=a/b$ with $a,b\in\mathcal O_E$ and both $q(a)$ and $q(b)$ units.

[Quadratic.Level.reduce](FractionMap.lean) maps $G$ onto the
[norm-one units modulo the level](../units/). Its composite
`toResidues` maps onto the product of residue-unit groups over the
chosen primes dividing $\pi_N$. For any such presentation,

$$
z\in\ker(\mathrm{reduce})\quad\Longleftrightarrow\quad a-b\in(N).
$$

## Proof

- [Fractions](Fractions.lean) constructs the subgroup and shows
  $a\bar a=b\bar b$, so the ratio of the two reductions has norm one.
- The [Omega proof](cross.omg) shows this is well-defined. Given a
  chosen presentation $x/y$ with reduction $r$, the equations $ry=x$
  and $xb=ay$ give $rb=a$ after cancelling $y$. This identity even
  applies when $b$ is not a unit. [Cross](Cross.lean) compares the
  saved term with a separately stated Lean proof.
- [LiftFraction](LiftFraction.lean) writes a given norm-one residue $u$
  in split coordinates as $(c,c^{-1})$. The pair $(c,1)$ corresponds to
  a unit $y$ with $u\bar y=y$. Lift $y$ to any integer $x$. Then
  $x/\bar x$ has norm one in the field itself and maps to $u$.
- [FractionScaling](FractionScaling.lean) identifies the quotient
  $G/\ker(\mathrm{toResidues})$ with the residue-unit product. For each
  chosen prime it constructs $x/\bar x$ with residue of order $N-1$
  there and trivial residue at every other chosen prime.

The lift is a fraction. The construction imposes no control on valuations
away from $N$ and gives no adelic support bound. Realizing the action on
forms remains open.

## Replay

Complete the [norm-one unit replay](../units/#replay) and retain its
exported `LEAN_PATH`. From the Proofs root run

```sh
set -e
src="$PWD/landmarks/riemann/construction/fractions"
run=$(mktemp -d "$PWD/.out/fractions.XXXXXXXX")
cat "$src/cross.omg" receiver/envelope.omg > "$run/main.omg"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
receiver="$PWD/receiver/target/debug/examples/definitions"
(cd "$run"
 nice -n 10 "$omega" --emit-psi proof.psi main.omg
 nice -n 10 "$receiver" module proof.psi > proof.json
 sha256sum -c "$src/artifacts.sha256"
 sed 's/a, y, hy,/a, b, hy,/' "$src/cross.omg" > Wrong.omg
 status=0
 nice -n 10 "$omega" --check Wrong.omg > Wrong.log 2>&1 || status=$?
 test "$status" -eq 1
 grep -q 'cross_fraction' Wrong.log
 grep -q 'ArgumentTypeMismatch' Wrong.log)
cp "$src"/*.lean "$run/"
export LEAN_PATH="$run:$LEAN_PATH"
for name in Cross Fractions FractionMap LiftFraction FractionScaling FractionChecks; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$run" \
    -o "$run/$name.olean" "$run/$name.lean"
done
```

The mutation tries to cancel $b$ using regularity of $y$.
[FractionChecks](FractionChecks.lean) checks the saved proof dependencies
and axiom limits. It also disproves the kernel test without the denominator
condition by multiplying both entries of a nontrivial ratio by $N$.
