# A uniform denominator bounds the class number

[Criterion.fromBounded](FromBounded.lean) derives the five conditional
conclusions of the [unitary criterion](../unitary/) from a different
arithmetic input. It requires one positive integer $r$ for each record
such that every rational left coset contains a matrix $X$ with $rX$
integral at every finite place. This condition makes no reference to
the two levels. The [unitary group](UniformDenominator.lean) gives
$X^{-1}=X^*$, so the same integer also clears the inverse.

## Why two factors of the denominator?

Let $s=π_M N$ and let $k$ be the degree of the matrices.
Choose one cleared representative for each double coset.
[FiniteClasses](FiniteClasses.lean) proves that the map

$$
[X] \longmapsto rX\bmod r^2 s
$$

is injective for this choice. Indeed, matching residues mean that every
entry $y$ of $Y-X$ satisfies $ry=r(sr)q$ for an integral adele $q$.
For any entry $x$ of $X^{-1}$, [Omega](clear.omg) cancels one factor of
$r$ and proves $xy=s((rx)q)$. [Summing](ClearEntries.lean) gives
$X^{-1}Y-I=X^{-1}(Y-X)$ in the congruence lattice. The same calculation
applies to the inverse. Hence the ratio belongs to both levels.

The [exact size of integral quotients](../../../construction/quotients/)
gives the bound

$$
\#(Γ\backslash H/U)\leq \operatorname{Norm}((r^2 s))^{k^2}.
$$

[ClassCount](ClassCount.lean) checks why replacing $r^2s$ by $rs$ can
fail for general invertible matrices. With $r=2$, $s=3$, $X=2$ and
$Y=-1$, the cleared entries agree modulo six, but the relative defect
is $-3/2$. This example concerns the general matrix lemma.

The uniform denominator, the coefficient representation and the
[analytic and Hecke estimates](../classes/FromClasses.lean) on the
resulting space are still required. The builder receives the class
number bound and the isometry and injectivity proofs.

## Replay

Complete the [unitary replay](../unitary/#replay), then set `unitary`
to the printed absolute evidence directory. Keep the exported
`LEAN_PATH` while running the [quotient replay](../../../construction/quotients/).
From the Proofs root run

```sh
export LEAN_PATH="${unitary:?unitary evidence directory}:$LEAN_PATH"
lean --run landmarks/riemann/inequality/ramification/Replay.lean --bounded
```

The replay verifies [three hashes](artifacts.sha256) and the
[independent Lean term](ReceiveClear.lean). It requires rejection of
a mistaken cancellation and an extra identity application.
[BoundedChecks](BoundedChecks.lean) checks the exact conclusions and
proof paths through both the finiteness and the quantitative argument.
The [local inventory](../../../criterion/reports/bounded.json) contains
2,421 declarations, 398,729 type nodes, 1,783,702 body nodes and 61
saved Omega definitions. The new Omega term is axiom-free. The full
conditional argument uses `propext`, `Classical.choice` and `Quot.sound`.
