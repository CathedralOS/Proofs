# Local regularity of the prime remainder

[Lipschitz.lean](Lipschitz.lean) proves both
[pinned inequalities](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/PrimeNumberTheorem.lean#L116-L148)
without analytic hypotheses. This verifies the local Lipschitz condition
used by the upstream Tauberian argument. The [weighted prime number
theorem](PNT.md) combines this result with the Laplace transform.

| Domain | Proved here | Pinned bound |
| --- | --- | --- |
| $1≤y≤z$ | $\lvert R(z)-R(y)\rvert≤6(z-y)/y$ | $13(z-y)/y$ |
| $0≤u≤v≤u+1$ | $\lvert R(e^v)-R(e^u)\rvert≤12(v-u)$ | $26(v-u)$ |

## Proof

For $t=y,z$ sum $λ_K(i)\max(1/i-1/t,0)$ over $1≤i≤⌊z⌋$.
The extra terms at $t=y$ vanish. [Omega](clipped.omg) proves

$$\max(x-a,0)≤\max(x-b,0)+(b-a)\quad(a≤b).$$

Use $x=1/i$, $a=1/z$, $b=1/y$. Each clipped factor increases by at most
$1/y-1/z$. The weights lie between zero and $2Λ(i)$.
The [elementary Mangoldt bound](../estimate/Floor.lean) gives total weight
at most $6z$, so the sum increases by at most $6(z-y)/y$.

The constant cancels. The logarithmic term increases by at most $(z-y)/y$
before subtraction. This proves the absolute bound. For $y=e^u$ and $z=e^v$
use $e^{v-u}-1≤2(v-u)$ on the specified interval.

## Reproduce

Use the [criterion prerequisites](../criterion/README.md#reproduce).
From the Proofs root run

```sh
python -B landmarks/riemann/tauberian/boundary.py
python -B landmarks/riemann/tauberian/check.py
```

The first command prints both goals from the pinned headers.
The second checks the Omega term, its round trip and the concrete Lean
proof. Omega rejects three substitutions of evidence. A valid bound on
the raw difference must also fail the Lean challenge for clipped factors.
The translated lemma is axiom-free. Both concrete bounds use only
`propext`, `Classical.choice` and `Quot.sound`.
