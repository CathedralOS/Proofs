# The standard definite unitary group

[Criterion.fromUnitary](FromUnitary.lean) proves the five conditional
Riemann and Dirichlet conclusions with the same $2+10^{-50}$ remainder
coefficient. The ambient group, its rational subgroup, the scalar
inclusion and the identification of forms with a Hilbert space are
constructed here.

## The remaining premise

[Criterion.fromForms](../grid/FromForms.lean) supplies the finiteness
assumption in this earlier criterion.

`Projection.UnitaryEstimates cutoff` requires the following for each
admissible record with $\log b≥45$.

* The concrete set of double cosets at the smaller level is finite.
* A representation of the rational subgroup on a positive-dimensional
  complex coordinate space preserves the sum of squared coordinate norms.
* For this representation, the restricted space satisfies the
  [estimates](../classes/FromClasses.lean). These still require a lift
  system, a lattice, projection and short-vector bounds, and compatible
  local Hecke data. The proof supplies the isometric scalar action and
  injectivity of the restriction.

The existence of a single cutoff satisfying this premise remains open.

## Construction

Write $k=r+1-m$ and $E$ for the [CM tower](../../../construction/residues/).
The ambient matrices are the full unitary group of degree $k$ over the
[finite adeles](../../../construction/finite/) with their
[conjugation](../../../construction/conjugation/).

1. [Omega](isometry.omg) proves that a map preserving multiplication,
   adjoints and identity carries $xx^*=1$ to the same equation. It does
   not require commutativity. [NormImage](NormImage.lean) applies it to
   matrices with conjugate transpose.
2. [RationalPoints](RationalPoints.lean) takes the image of the full
   rational unitary group under the diagonal embedding. The embedding
   is injective and every complex embedding gives unitary matrices.
3. [UnitaryScalar](UnitaryScalar.lean) uses the same Omega proof on
   [scalars supported above N](../../../construction/scalars/). Each
   is unitary, so the scalar matrix belongs to the ambient group.
   [Standard](Standard.lean) now instantiates both [levels](../adelic/).
4. [The class norm](../hilbert/) realizes forms in Euclidean coordinates
   and proves that translation preserves their norm.

The two levels satisfy $U<K<H$. [StrictLevels](StrictLevels.lean)
uses a nonidentity residue to separate $U$ from $K$.
[SeparateGroups](SeparateGroups.lean) exhibits the rational matrix
$-I$ outside $K$, using positive degree and the trivial stabilizer.

## Replay

Complete the [conjugation replay](../../../construction/conjugation/#replay)
and retain its exported `LEAN_PATH`. From the Proofs root run

```sh
lean --run landmarks/riemann/inequality/ramification/Replay.lean --unitary
```

The driver checks the [three hashes](artifacts.sha256), requires Omega
to reject $x$ in place of its adjoint, and checks the [independent
Lean proof](ReceiveIsometry.lean) against the saved type and body.
A same-type detour through `id` must fail the body comparison.

[UnitaryChecks](UnitaryChecks.lean) checks that only the premise changed
from the adelic criterion. It follows the bodies through the group, scalar
and norm proofs, verifies the prior counts, checks the three standard Lean
axioms and regenerates [the report](../../../criterion/reports/unitary.json).
The new Omega term is axiom-free.

| Criterion | Local declarations | Type nodes | Body nodes | Saved Omega |
| --- | ---: | ---: | ---: | ---: |
| fromAdeles | 2,211 | 324,605 | 1,650,998 | 59 |
| fromUnitary | 2,319 | 362,854 | 1,716,489 | 60 |

Both counts exclude the external Mathlib closure and use different premises.
