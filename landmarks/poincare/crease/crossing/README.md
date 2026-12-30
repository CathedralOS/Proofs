# Why a crease cannot fold

[The Omega argument](crossing.omg) applies to a map p defined by two
branches on either side of a level set. Write h for signed height. Suppose
the upper branch at x is the lower formula evaluated at y = x + h(x) v.
The source need only contain one such pair with h(x) > 0.

* `lower_image` uses h(x + s v) = h(x) + s a to compute
  h(y) = h(x)(1 + a). If 1 + a ≤ 0 then h(y) ≤ 0.
* `collision` applies the two formulas at x and y and derives p(x) = p(y).
* `no_fold` uses injectivity on the source to infer x = y. Transporting
  h(y) ≤ 0 to x contradicts h(x) > 0.

[CrossingSlope.lean](CrossingSlope.lean) takes h(x) = L(x) − d and
a = L(v) for the [two affine pieces](../). Lean supplies the ordered
real and vector identities, the branch hypotheses, `Pieces.rank_one`
and injectivity. At a seam point z in the open source, choose a small
t > 0 so both z + t u and z + t (u + v) are in the source.
Since L(u) = 1 these give the required pair. Thus 1 + L(v) > 0.

The three restored bodies use no axioms. Lean replaces `Pieces.slope`
inside the compiled normalization proof, then replaces that caller
inside `Pieces.one_ball`. The kernel checks the resulting
`Pieces.oneBallOmega` at the original type. This is still the single
affine crease case. The smooth rounding and the proof that the
replacement is a homeomorphism remain in Lean.

## Replay

Keep the `LEAN_PATH` from the [crease replay](../#replay), including
`Receive` from [separation](../../separation/). Use the pinned compilers
and the prebuilt `receiver/target/debug/examples/definitions` decoder.
From the Proofs root run

```sh
nice -n 12 lean -j1 -DwarningAsError=true --run landmarks/poincare/crease/crossing/Replay.lean
```

The fresh directory printed by the driver contains the enveloped source,
5,669-byte Psi and decoded bodies covered by [the hashes](artifacts.sha256).
Omega must reject a unit displacement, using the last equality backwards
and substituting source membership of x for membership of y. Lean rejects
both unmodified callers, checks that all three restored bodies are reached
from the new conclusion, and permits exactly `propext`, `Classical.choice`
and `Quot.sound` in each specialized result.
