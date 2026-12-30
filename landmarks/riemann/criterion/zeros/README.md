# From an upper bound to a zero-free half-plane

The [criterion](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Zeros/Criterion.lean#L37-L42)
takes a positive multiple $q$ of 8, a reduced class $a$ modulo $q$ with
$a≡7\pmod 8$, and $β>1/2$. For each prime $d≡a\pmod q$ assume that

$$R_{d,q}(x) \le x^{β-1}$$

for all sufficiently large real $x$. Each prime may have its own threshold.
Then $L(ρ,ψ)≠0$ for every character $ψ$ modulo $q$, every $ρ≠1$ with
$\operatorname{Re}ρ>β$.

`New.certifiedZeroCriterion : New.ZeroCriterion` checks that implication.
The [upper bound](../../estimate/) remains a hypothesis **inside** the
criterion. A separate argument must supply it to deduce nonvanishing.

## Argument

1. Choose a prime $d$ of the prescribed class such that all quadratic twists
   are zero-free on $\operatorname{Re}s≥β$, $|\operatorname{Im}s|≤|\operatorname{Im}ρ|$.
   The pinned density proof combines theta-series estimates, the three-lines
   theorem and Pólya–Vinogradov. Too few primes are bad to account for
   the divergence of the weighted series of primes in the class.
2. Start with the [Laplace transform](../characters/) of the remainder.
   Its meromorphic continuation has at most simple poles in the right
   half-plane. In the chosen box the twisted orders vanish. The residue at
   $ρ$ is the total $n$ of the untwisted analytic orders divided by
   $\varphi(q)$ and by $ρ(1-ρ)$. On real $x>β$ the residues are nonnegative.
   Landau's lemma applied to the hypothesized upper bound gives zero residue.
3. [residue.omg](residue.omg) first recovers a numerator by multiplying by
   a nonzero denominator. It applies this twice to recover $n=0$.
   Each order lies between zero and $n$, so every order vanishes.
   [Orders.lean](Orders.lean) specializes this proof to natural analytic
   orders and complex residues. It supplies the finite-sum inequality,
   the embedding into the complex numbers and the criterion for order zero.
   Away from $ρ=1$ this proves nonvanishing for the original L-functions.

The Omega proof uses the explicit application fragment of the
[correspondence tools](../../../../tools/correspondence/). The analytic
arguments are Lean proofs. The checker also requires the three translated
[character identities](../characters/) in the compiled dependencies.

## Source boundaries

The [Omega extractor](sources/) reads eight Git blobs at the
[pinned GRH revision](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
The line ranges below count from one. All paths are relative to `grh/src`.
The [character checker](../characters/check.py) and
[transform comparison](../characters/comparison.py) assemble the preceding
definitions and integral identity.

| Module | Included lines | Use |
| --- | --- | --- |
| `Lib/Analytic/EntireLFunction` | 34–39, 70–87, 162–209 | Polar transforms and analytic orders |
| `Lib/Analytic/Landau` | 33–261 | Landau's lemma with its proof |
| `New/Reduction/Zeros/PrimeError` | 32–39, 145, 176–194, 358–445 | Growth and residues |
| `Lib/Analytic/ZeroSymmetry` | 17–46 | Primitive induction and Euler factors |
| `Lib/Analytic/PolyaVinogradov` | 21–205 | Character-sum bounds |
| `Lib/Analytic/DirichletTheta` | 21–527 | Mellin transforms, Poisson summation and theta estimates |
| `Lib/Analytic/QuadraticTwist` | 48–837 | Zero density and selection of the prime |
| `New/Reduction/Zeros/Criterion` | 29–80, 85–91 | Final proof with lines 81–84 replaced by the transported residue argument |

These excerpts use the [Apache-2.0 sources of Luke Sernau and collaborators](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/LICENSE).
The extractor updates three deprecated names in Landau, qualifies
`ArithmeticFunction.one_apply`, removes an unused simplification rule,
and gives explicit positivity and monotonicity witnesses for inversion.

## Check

After the [character and transform setup](../characters/#compare), run these
commands from the repository root.

```bash
(cd .out/upstream/mathlib4 && lake exe cache get \
  Mathlib.Algebra.Order.Chebyshev Mathlib.Analysis.Real.Pi.Bounds \
  Mathlib.Analysis.Meromorphic.{LogDeriv,Complex,IsolatedZeros} \
  Mathlib.NumberTheory.Harmonic.Bounds Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol \
  Mathlib.NumberTheory.ArithmeticFunction.Moebius Mathlib.NumberTheory.DirichletCharacter.GaussSum \
  Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds \
  Mathlib.Analysis.Complex.{Hadamard,Liouville,RemovableSingularity} Mathlib.Tactic.GRewrite.Elab)
python -B landmarks/riemann/criterion/zeros/check.py
```

The checker round-trips both Omega files and tests four proof mutations.
[Controls.lean](Controls.lean) proves counterexamples for the two missing
denominator conditions and for allowing signed orders to cancel.

Lean checks that all four transported residue declarations are axiom-free.
The criterion, the two analytic inputs and all counterexamples must report
only `propext`, `Classical.choice` and `Quot.sound`. The checker loads the
compiled module, follows references from proof bodies, and requires the
density, theta, character-sum, Landau, integral, analytic-order and translated
Omega steps. It separately checks that the only declaration referenced by
the result type is `New.ZeroCriterion`.

For integration, [replay.py](replay.py) exposes `imports()`, `target()`
and `assembled(transport)` from one digest-checked run. Prefix the imports,
supply the checked `characters.comparison.integral` background and
`New.ZeroCriterion` from `target()`, then append `assembled` with the
translated `residue.omg`. This shares the
integral with the [weighted prime number theorem](../../tauberian/).
