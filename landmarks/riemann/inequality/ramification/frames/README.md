# Short rational bases give a uniform denominator

[Criterion.fromFrames](FromFrames.lean) reduces the class number step to
a question about short vectors. Fix a record, its CM field $E$ and its
matrix size $k$. The [hypothesis](ShortFrames.lean) asks for one real
bound $B$ that works for every finite adelic unitary matrix $X$. For
each $X$, find an invertible rational matrix $Y$ such that

* $X^{-1}Y$ is integral at all finite places, and
* every entry of $Y$ has absolute value at most $B$ under every complex
  embedding of $E$.

The columns only have to span over $E$. They can generate a proper
sublattice. [At the identity](LowerBound.lean) every entry is an
algebraic integer. Some entry is nonzero and has a conjugate of
absolute value at least one, so $B<1$ is impossible.

## Why a single denominator suffices

1. [Unitarity](IntegralGram.lean) gives $Y^*Y=(X^{-1}Y)^*(X^{-1}Y)$
   after diagonal embedding. Its entries are algebraic integers.
   Under every embedding their absolute values are at most $kB^2$.
2. [Finiteness of bounded algebraic integers](../../../construction/height/)
   leaves only finitely many [Gram matrices](Gram.lean). Pick one
   rational basis $T$ for each realized matrix and clear the entries
   of all the inverses with one positive integer $r$.
3. [Omega](frame.omg) proves the change-of-basis identity for an
   operation that reverses products. Apply it on the right by $T^{-1}$.
   Since $Y^*Y=T^*T$, the matrix $g=YT^{-1}$ is rational unitary.
4. Now $rX^{-1}g=(X^{-1}Y)(rT^{-1})$ is integral. Taking adjoints
   clears $g^{-1}X$ with the same $r$. The [residue count](../denominators/)
   bounds the number of double cosets at both levels together.

The [pinned reference](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean#L64-L114)
uses Gram representatives in a compactness argument. Here the finite
box gives a denominator directly. The premises differ, so these
counts do not establish a compression ratio.

[The first minimum](../minimum/) shows that every bounded box is
finite and gives a uniform upper bound on its size.
[Counting by rank](../spanning/) gives a sufficient lower bound for spanning.
[The grid argument](../grid/) now supplies short bases. [Symmetric powers](../symmetric/)
give the coefficient representation. The [estimates](../#remaining-estimates)
for this representation remain open.

## Replay

Complete the [denominator replay](../denominators/#replay). Set
`denominators` to its absolute evidence directory. Keep the same
environment for the [bounded integer replay](../../../construction/height/),
then run from the repository root

```sh
(cd .out/upstream/mathlib4 && lake build Mathlib.LinearAlgebra.FreeModule.ModN Mathlib.LinearAlgebra.Span.TensorProduct)
export LEAN_PATH="${denominators:?denominator evidence directory}:$LEAN_PATH"
lean --run landmarks/riemann/inequality/ramification/Replay.lean --frames
```

The replay checks [three hashes](artifacts.sha256), compares both
[Lean terms](ReceiveFrame.lean) and requires rejection of reversed
factors and an extra identity application. [FrameChecks](FrameChecks.lean)
checks the conclusions, proof dependencies and axiom sets and
reproduces the [inventory](../../../criterion/reports/frames.json).
It covers 2,458 local declarations, 417,149 type nodes, 1,822,833 body
nodes and 63 saved Omega definitions. Both new terms are axiom-free.
The full conditional proof uses `propext`, `Classical.choice` and
`Quot.sound`.
