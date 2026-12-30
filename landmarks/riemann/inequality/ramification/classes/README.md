# Forms on double cosets

[Criterion.fromLevelClasses](FromLevelClasses.lean) checks the five
conditional Riemann and Dirichlet conclusions using the
[actual residue fields](../../../construction/residues/). Its premise
`Projection.LevelEstimates cutoff` specifies the remaining geometry and
estimates for every admissible record with $\log b\ge45$. The
coefficient $2+10^{-50}$ is unchanged.

## What is derived

Write $H$ for the ambient group, $Γ$ for the rational subgroup and
$U\le K$ for the small and chosen levels. A form satisfies
$f(γxu)=ρ(γ)f(x)$ for $γ\in Γ$ and $u\in U$.

1. **Uniqueness.** If $axs=bxt$ with $s,t\in K$, then
   $(b^{-1}a)x=x(ts^{-1})$. [Omega](unique.omg) isolates both
   multipliers and uses the trivial stabilizer condition to conclude
   $a=b$. [ClassReps](ClassReps.lean) applies this to the representative
   of each class in $Γ\backslash H/U$.
2. **Evaluation.** [ClassForms](ClassForms.lean) extends arbitrary
   vector values by the unique rational multiplier. This inverts
   evaluation at the representatives without a sum of delta forms.
   See the [pinned evaluation argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean#L235-L266).
3. **Translation.** [ClassAction](ClassAction.lean) derives a free action
   of the residue units on the classes. Two lifts of one unit differ by
   the small level. [TranslateForms](TranslateForms.lean) therefore
   descends translation to the forms, and the rational representation
   transports vanishing back to the representative.
4. **Restriction.** [ClassCut](ClassCut.lean) derives finiteness of the
   class set from finite dimension and nonzero fibre dimension. It
   builds the restricted source as the intersection of the kernels of
   all one-place sums and proves injectivity of its inclusion. The
   [residue proof](../points/) takes over from there.

## What is still needed

[AtFields](FromClasses.lean) requires the ambient group and levels with
$Γ\cap xKx^{-1}=1$, the rational representation, and an identification
of the full Hilbert space with these equivariant forms. A scalar group
must map into the chosen level, commute with the smaller one and
surject onto the residue units with exactly the prescribed kernel.
The [lattice and projection data](../RealizeCut.lean), short-vector
estimates and [Hecke inputs](../../places/hecke/) still need arithmetic
realizations for the constructed space.

## Replay

Finish the [residue-field replay](../../../construction/residues/#replay)
and retain its exported `LEAN_PATH`. From the Proofs root run

```sh
(cd .out/upstream/mathlib4 && lake build Mathlib.GroupTheory.DoubleCoset)
lean --run landmarks/riemann/inequality/ramification/Replay.lean --classes
```

The driver checks the [artifact hashes](artifacts.sha256). Omega must
reject swapped level witnesses. [ReceiveUnique](ReceiveUnique.lean)
matches all three saved types and bodies against independent terms and
must reject an extra application of `id`. [Witnesses](Witnesses.lean)
tests an action on two signs with a nontrivial kernel and a counterexample
where a nonidentity rational element fixes a class.

[ClassChecks](ClassChecks.lean) recomputes the previous residue inventory
and verifies the new [local counts](../../../criterion/reports/classes.json).
The two rows have different premises. Both require only the three
standard Lean axioms. The three new saved terms are axiom-free.

| Criterion | Local declarations | Type nodes | Body nodes | Saved Omega |
| --- | ---: | ---: | ---: | ---: |
| fromClasses | 1,938 | 264,237 | 1,490,472 | 54 |
| fromLevelClasses | 1,980 | 268,124 | 1,506,443 | 54 |
