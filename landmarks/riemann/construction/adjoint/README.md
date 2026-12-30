# Transposition preserves image size

The theorems concern rectangular matrices, including singular matrices and levels with repeated prime factors. For a nonzero algebraic integer t, a matrix A on either of the following rings and its transpose have images of equal cardinality.

| Theorem in `Quadratic.Level.Adjoint` | Coefficient ring |
| --- | --- |
| `card_transpose K ht A` | Product of the local integral quotients `Residues K t` |
| `card_transpose_quotient K ht A` | Global quotient `𝓞 K ⧸ Ideal.span {t}` |
| `card_conjugate_transpose K ht e A` | Local product, with an automorphism e applied to the transpose |

For a natural level N, `starResidues K N` descends finite-adele conjugation to the quotient. The equations `starResidues_reduce` and `starResidues_twice` hold even for N = 0. The image-size results require a nonzero level.

## Argument

1. In [MatrixPairing.lean](MatrixPairing.lean), choose a representative y for each element of the image of Aᵀ. Each representative gives the character z ↦ ψ(y · z) on the image of A. Evaluating on a column times an arbitrary scalar recovers each coordinate of Aᵀy by primitivity of ψ. This injects the first image into the dual of the second. Finite abelian duality gives one inequality. Transposing gives the reverse inequality.
2. [LocalCharacters.lean](LocalCharacters.lean) produces ψ. In a finite ring with totally ordered divisibility, every nonzero ideal contains the smallest nonzero principal ideal. An additive character detecting its generator is primitive. Multiply these characters over the finitely many nontrivial factors.
3. [AdjointIndex.lean](AdjointIndex.lean) applies the valuation order on the local integer rings and the [global quotient equivalence](../quotients/QuotientSize.lean). [AdjointStar.lean](AdjointStar.lean) transports the image through a ring isomorphism and checks that rational levels are stable under [adelic conjugation](../conjugation/AdeleStar.lean).

Finiteness of the ring alone is insufficient. In [ChainControl.lean](ChainControl.lean), take the square-zero extension of the two-element field by a two-dimensional vector space. A matrix with first row the two generators and second row zero has a larger image than its transpose. [AdjointChecks.lean](AdjointChecks.lean) uses that strict inequality to exclude a primitive character and audits axioms.

## Replay

Use pinned Lean with `QuotientSize`, `AdeleStar`, their dependencies and Mathlib on `LEAN_PATH`. The extra Mathlib cache targets are `Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`, `Mathlib.NumberTheory.LegendreSymbol.AddCharacter`, `Mathlib.LinearAlgebra.Matrix.ToLin`, and, for the counterexample, `Mathlib.Algebra.TrivSqZeroExt.Basic`, `Mathlib.LinearAlgebra.Matrix.Notation` and `Mathlib.Tactic.FinCases`. From the repository root run

```sh
src=landmarks/riemann/construction/adjoint
out=$(mktemp -d "$PWD/.out/adjoint.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
for m in MatrixPairing LocalCharacters AdjointIndex AdjointStar ChainControl AdjointChecks; do
  nice -n 10 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$m.olean" "$src/$m.lean" || exit 1
done
```
