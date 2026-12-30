# From the main inequality to the critical line

**Conditional.** For every admissible record D, assume

$$m\,\mathrm{totalRemainder}(D) \le f a (\log b)^5.$$

[Conditional.riemann](Conclusion.lean) concludes
`RiemannZetaZerosOnLine`. [Conditional.dirichlet](Conclusion.lean)
concludes `DirichletLZerosOnLine`. Both use the [original definitions][statements].
The single premise `Projection.Main` quantifies over the actual
number fields and records of the readable edition. The proof of
[the main inequality][main] is outside this replay.

## Trace a zero back to the records

1. A nontrivial zero at s gives another at 1 − s. The [Omega reflection
   proof](../reflection/zeta/) uses nonvanishing to the right of the
   critical line to bound both real parts. Their sum is one.
2. The [one-sided argument][bound] gets nonvanishing from an upper
   bound on the prime remainder. Its analytic criterion and the
   prime number theorem are the upstream Lean proofs.
3. The main inequality controls the remainder at the first cutoff.
   The prime number theorem makes the error at the second cutoff
   small enough. The scale choices are needed for every sufficiently
   large integer.
4. [Combined.records](../construction/record/#use-both-arguments)
   supplies those choices. [Strict convexity](../construction/record/sphere/)
   gives a sparse set of places. [Direct splitting](../construction/record/splitting/)
   gives the prime pair. Both replacements occur in the same proof of
   admissibility.

The [Omega generator](sources/main.omg) reads 334 lines from the
original bound and reflection modules. It keeps each file’s open
namespaces in scope only for that file, checks the twelve lines it
changes, threads the inequality as an argument and uses the reconstructed
records. It does not import the upstream main inequality. The Lean
check requires the two exact conditional statements, the intervening
proof references and only `propext`, `Classical.choice` and `Quot.sound`.
The saved Omega definitions are checked separately without axioms.

## Replay

Prepare the [Omega compiler and receiver](../../../receiver/#run-the-checks),
the [readable project](../#reproduce) and the [pinned Mathlib
sources](../estimate/sources/). There are two Mathlib revisions.
The source generator reads a few statements from the Proofs checkout.
All modules in this replay compile against the readable project's
Mathlib with its own **Lean 4.35.0** toolchain.

With that toolchain on PATH, from the Proofs root

```sh
unset LEAN_PATH
(cd .out/upstream/grh-lean/grh &&
  lake build Statements New.Reduction.Data.Existence New.Reduction.Data.Sizes \
    New.Reduction.Zeros.Criterion New.Reduction.Zeros.PrimeNumberTheorem)
lean -j1 -DwarningAsError=true --run landmarks/riemann/conditional/Replay.lean
```

[Replay.lean](Replay.lean) creates a fresh directory under `.out/`.
It invokes Omega on the original proof sources, checks the receiver
outputs against the recorded hashes, and runs four `omega run`
generators. The two controls for this reduction rename the upstream
record supply and the use of the inequality independently. Each must
exit with code 65. The valid reduction must match [both hashes](artifacts.sha256).
Use `--prepare` after the script name to inspect the assembled sources
without checking their Lean proofs.

The upstream arguments and excerpts are copyright 2026 Anthropic, PBC,
under [Apache 2.0][license]. See the upstream [notice][notice].

[statements]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Statements.lean
[bound]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean
[main]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean#L87-L88
[license]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/LICENSE
[notice]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE
