# Scalars supported above N

[Global fractions](../fractions/) need only be units at the primes above
$N$. [Supported](Supported.lean) inserts $z$ into the finite adeles at
those primes and sets every other component to one. This is multiplicative.
[InsertLevel](InsertLevel.lean) shows that the result and its inverse
are integral and every norm-one residue lifts to such a scalar.

## The two levels

Take $z=a/b$ with $b$ invertible modulo $N$. At a place over $N$ the
denominator has value one. The [Omega proof](valuation.omg) of
$v(xb)=v(x)$ is used twice in [InsertKernel](InsertKernel.lean).

* With $x=z$, the scalar is integral since $v(z)=v(a)$.
* With $x=(z-1)/N$, the congruence to one is equivalent to integrality
  of $(a-b)/N$. Away from $N$ the latter is automatic. The
  [diagonal intersection](../finite/) therefore turns this into the
  exact global condition $a-b∈(N)$.

[Separate](Separate.lean) proves $p_i<N$ from the lower bound on $\log N$
and $p_i≤b^{11}$ for the two auxiliary primes. At each place dividing
$\pi_M$ the scalar is consequently one. At all other places $\pi_M$ is
a local unit. [ChosenLevel](ChosenLevel.lean) combines these facts to
prove the auxiliary congruence.

## Replay

Use the [matrix replay](../../inequality/ramification/adelic/#replay).
It checks [the hashes](artifacts.sha256), rejects a multiplication using
the numerator in place of the quotient, and compares the saved Omega
term with [the independent Lean term](UnitValue.lean).
[ScalarChecks](ScalarChecks.lean) also shows that an inadmissible
denominator can pass the divisibility test for a scalar outside the level.
