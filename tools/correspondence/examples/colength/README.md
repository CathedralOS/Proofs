# Row elimination in both directions

Let a square matrix carry a family of vectors into a submodule, with
determinant dividing $z$. Suppose every column admits an entry dividing
all its entries. Then the family without its last vector also has such a
matrix, with determinant still dividing $z$.

The [Lean proof](../../../../landmarks/riemann/inequality/ramification/colength/RowRemoval.lean)
chooses a pivot in the last column. It adds multiples of the pivot row
to the other rows, preserving both the determinant and membership in the
submodule. Expanding the determinant along that column proves the claim
for the smaller matrix.

## Replay

Prepare the [pinned tools and Mathlib](../../#compare-saved-bodies-with-source).
From the Proofs root run

```sh
lean -j1 --run tools/correspondence/Roundtrip.lean --colength --check
```

[ExportElimination.lean](ExportElimination.lean) starts with the handwritten
[Lean membership proof](../../../../landmarks/riemann/inequality/ramification/colength/ReceiveElimination.lean)
in a module compiled before any saved proof is loaded. The [extractor](../../interfaces/)
supplies just the header from [eliminate.omg](../../../../landmarks/riemann/inequality/ramification/colength/eliminate.omg).
Omega separately saves the translated and native proofs. The receiver
checks both and compares their exported terms. Lean reconstructs the
translated term, checks its type and body against the original and
requires both proofs to be axiom-free.

The transported part is the law that adding a multiple of a good pivot
row to a good row preserves membership. Lean supplies the induction and
the determinant argument. [CheckRemoval.lean](CheckRemoval.lean)
checks the compiled edges from `discard` to `clear_rows` and from there to
`Transported.shear_row`. The concrete proof may use `propext`,
`Classical.choice` and `Quot.sound`.

Omega must reject swapping the rows in the addition law, scaling the
wrong row and supplying evidence for the row in place of the pivot.
A separate test replaces the restored law with the handwritten one.
The terms have the same type, but the dependency check must reject the
substitution.

## Saved proofs

| Bytes | Native Omega | Lean to Omega |
| --- | ---: | ---: |
| Source before adding the carrier | 1,307 | 1,159 |
| Complete compiler input | 1,486 | 1,338 |
| Saved Psi module | 2,745 | 2,745 |
| Exported terms | 4,141 | 4,141 |

The [digests](report.json) distinguish the saved modules. Their exports
are byte-identical. Source lengths include comments and layout. The
shorter translation saves no bytes in the proof.
