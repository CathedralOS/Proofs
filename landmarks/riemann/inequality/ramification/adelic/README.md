# Finite adelic matrices

[Criterion.fromAdeles](FromAdeles.lean) derives the five conditional
Riemann and Dirichlet conclusions using actual finite adeles. The cost
coefficient is still $2+10^{-50}$. The main remaining hypothesis is
`Projection.AdelicEstimates`.

## Which data are constructed?

Let $H$ act faithfully by invertible matrices over the finite adeles of
$E$. Assume the rational subgroup acts by the diagonal image of matrices
over $E$ that are unitary at every complex embedding. The ambient image
must contain each [supported scalar matrix](../../../construction/scalars/).

1. [MatrixLevel](MatrixLevel.lean) constructs a subgroup by requiring
   both the matrix and its inverse to be congruent to the identity
   entrywise. For multiplication, expand $BC-I$ as
   $(B-I)(C-I)+(B-I)+(C-I)$. The congruence lattice is closed under
   products.
2. [FiniteGroup](FiniteGroup.lean) takes the principal subgroup for
   $π_M$ and intersects it with the one for $N$ to obtain the smaller
   level. The [finite-adele intersection](../../../construction/finite/)
   and the diagonal entries of the conjugate supply the hypotheses for
   [trivial stabilizers](../stabilizer/).
3. [AdelicScaling](AdelicScaling.lean) lifts the supported scalar matrix
   into $H$. Faithfulness gives multiplicativity and centrality. The lift
   lies in the chosen subgroup, and it lies in the smaller one exactly
   when the fraction reduces to one. Here positive matrix size matters,
   since reading one diagonal entry recovers the scalar.

[AdelicInputs](FromAdeles.lean) still requires the ambient and rational
representations above, the identification of the Hilbert space with
equivariant forms, and the [analytic and Hecke data](../classes/FromClasses.lean)
for this precise restriction. Constructing the two levels does not
identify the entire system with the one in the upstream argument.

## Replay

Run the [principal replay](../stabilizer/#replay) and set `principal` to
its printed absolute evidence directory. Retain the exported `LEAN_PATH`,
including the classes and fractions directories, when running the
[finite-adele replay](../../../construction/finite/#replay). Then run
from the Proofs root

```sh
export LEAN_PATH="${principal:?principal evidence directory}:$LEAN_PATH"
lean --run landmarks/riemann/inequality/ramification/Replay.lean --adelic
```

The driver checks the scalar export, a wrong numerator, a proof-body
detour and a bad denominator. [AdelicChecks](AdelicChecks.lean) checks
the exact change of premise from the principal criterion, follows the
proof bodies, reproduces its predecessor's counts and compares
[the report](../../../criterion/reports/adelic.json) byte for byte.

| Criterion | Local declarations | Type nodes | Body nodes | Saved Omega |
| --- | ---: | ---: | ---: | ---: |
| fromPrincipal | 2,105 | 298,403 | 1,584,362 | 58 |
| fromAdeles | 2,211 | 324,605 | 1,650,998 | 59 |

These counts exclude the external Mathlib closure. The new Omega term
has no axioms. The combined Lean proof uses `propext`, `Classical.choice`
and `Quot.sound`.
