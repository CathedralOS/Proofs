# How large are the integral generators?

For representatives with a common positive denominator $r$, set
$w$ to the coefficient width and $e$ to the total polynomial degree.
The [integral forms](../integral/) have an explicit spanning set.
For a generator at a class $c$ and a monomial $s$, its squared size
after **every** field automorphism of $\mathbb C$ is

$$r^{2e}\prod_\tau \#\{x : \operatorname{label}(x)=s_\tau\}
\;\le\;(r^2 w)^e.$$

1. [RawForms](RawForms.lean) takes the delta basis in the unnormalized
   coordinates of a section of the class quotient. Scaling by $r^e$
   makes these forms integral and preserves their complex span.
2. [OrbitHeight](OrbitHeight.lean) computes the norm of each twisted
   scale factor from its square, a natural number. The raw entries
   come from a CM field. Its conjugation theorem and the scale
   calculation show that every twist commutes with complex conjugation
   on these particular entries.
3. [TwistedMass](TwistedMass.lean) transports the unitary matrix identity.
   [TwistedNorm](TwistedNorm.lean) then permits evaluation at any
   representative in each class. [GeneratorHeight](GeneratorHeight.lean)
   evaluates the resulting sum at the single nonzero coordinate.
4. [ChartMass](ChartMass.lean) identifies the translated evaluation norm
   with the sum over classes. [FormVectors](FormVectors.lean) transfers
   the arithmetic module and spanning set to the actual Hilbert space.

## Numerical condition

[ArithmeticSource](ArithmeticSource.lean) supplies the short vector data
for the pullback of the arithmetic module under restriction provided

$$4^f(r^2 w)^e \le \exp(fa(\log B)^3).$$

The factor $4^f$ pays for applying the residue differences. The
[denominator construction](../grid/) gives some $r$.
[GeneratorBudget](GeneratorBudget.lean) proves that larger valid choices can violate
the displayed inequality. Existence of a sufficiently small choice is
open for this route. [Using a separate frame at every point](../localize/)
avoids the common denominator. The [arithmetic criterion](../arithmetic/)
uses the resulting generators and lists the remaining lift estimates.

## Replay

Retain the [integral](../integral/#replay) and [column](../columns/#replay)
directories and their prerequisites on `LEAN_PATH`. From the repository root run this Bash block. It checks
for [shadowed imports](../../../../../tools/dependencies/#prevent-shadowed-lean-modules)
before compiling the nine proof files together. The dependency audit
imports the compiled proof so its declarations are visible to the walker.

```bash
set -eu
src=landmarks/riemann/inequality/ramification/generators
out=$(mktemp -d "$PWD/.out/generators.XXXXXXXX")
units=(OrbitHeight GeneratorBudget TwistedMass TwistedNorm RawForms
       GeneratorHeight ChartMass FormVectors ArithmeticSource)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean FormHeights GeneratorChecks "${units[@]}"
{
  printf '%s\n' 'import IntegralRank' 'import ColumnModel'
  for unit in "${units[@]}"; do
    sed '/^import /d' "$src/$unit.lean"
  done
} > "$out/FormHeights.lean"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/FormHeights.olean" "$out/FormHeights.lean"
sed 's/^import ArithmeticSource$/import FormHeights/' "$src/GeneratorChecks.lean" > "$out/GeneratorChecks.lean"
export LEAN_PATH="$out:$LEAN_PATH"
lean -j1 -DwarningAsError=true -R "$out" "$out/GeneratorChecks.lean"
```

[GeneratorChecks](GeneratorChecks.lean) audits axioms and checks that
the short source uses the arithmetic action, the twisted norm theorem,
the spanning argument and the saved difference proof.

### Separate modules for downstream proofs

The [frame budget](../prices/) and other consumers import individual
units. With the same prerequisites as above, start a fresh Bash shell
with those paths and compile the source files separately.

```bash
src=landmarks/riemann/inequality/ramification/generators
out=$(mktemp -d "$PWD/.out/frame-modules.XXXXXXXX")
units=(OrbitHeight GeneratorBudget TwistedMass TwistedNorm RawForms
       GeneratorHeight ChartMass FormVectors ArithmeticSource GeneratorChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}" || exit 1
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean" || exit 1
done
```
