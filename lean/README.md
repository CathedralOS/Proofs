# Lean references

Each module here checks a statement for the [shared Omega library](../mathematics/).
Find the corresponding proofs from the repository root.

```sh
python -B verify.py --find Cantor.lean
python -B verify.py --show Function.cantor_surjective
```

[Cantor](Cantor.lean) names the diagonal lemma and connects it to
Mathlib. [Fixed-width equations](FixedWidthEquations.lean) reads many
compiled statements from Lean and reports their shapes for comparison
with Omega. [Odd squares](OddSquare.lean) supplies a local reference.

Keep these modules small. Pin upstream dependencies at the repository
root and record the Lean declaration, Omega source and negative controls
in the relevant [subject file](../verification/ports/). A pair of accepted
sources still needs review of how the definitions correspond.

For proofs that cross languages, see [translation](../tools/correspondence/).
Lean arguments used only in a [landmark](../landmarks/) live with that result.
