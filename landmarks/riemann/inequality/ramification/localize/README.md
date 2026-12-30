# A short frame at each class

[FrameSource](FrameSource.lean) supplies the short-vector data using a
bound $B$ on the entries of rational frames. There is **no common
denominator in the cost**. Write $k$ for the coefficient width and $e$
for the total polynomial degree. With $k\le B$, each basis vector has
squared norm at most

$$ (k^3 B^2)^e \le (B^5)^e $$

after every automorphism of $\mathbb C$. The group of
[integral forms](../integral/) and the [twisted measurements](../generators/)
stay the same.

## Argument

1. For a double coset represented by $X$, choose an invertible rational
   matrix $Y$ with $X^{-1}Y$ integral at every finite place. Require
   every entry of $Y$ to have absolute value at most $B$ under every
   complex embedding. This is exactly [Frames.ShortBases](../frames/ShortFrames.lean).
2. [FrameAction](FrameAction.lean) proves that the unnormalized Schur
   matrix $S(Y)$ respects all products, including products of nonunitary
   matrices. [FrameForms](FrameForms.lean) uses its columns in the
   polynomial basis as delta values at $X$. Invertibility of $S(Y)$
   gives a basis of the entire form space.
3. Suppose $n$ clears the entries of $\gamma X u$ for $u$ in the level.
   Then $n\gamma Y=(n\gamma X u)u^{-1}(X^{-1}Y)$ is integral at every
   finite place. [FrameClearing](FrameClearing.lean) applies the
   polynomial matrix to $n\gamma Y$, proving all denominator tests
   simultaneously.
4. [EntryHeight](EntryHeight.lean) bounds each twisted matrix entry by
   $(kB)^e$. The sum of the squared normalization factors is exactly
   $k^e$, since it counts each word once. [FrameHeight](FrameHeight.lean)
   sums the weighted squares at the one nonzero class. This proves the
   displayed bound without any separate allowance for the dimension.

## Scope

`Localize.shortSource D hl frames width_le small` includes the factor
$4^f$ for the residue differences in its numerical condition
$4^f (B^5)^e\le\exp(fa(\log b)^3)$.
The [grid](../grid/) proves existence of some frame bound.
The pinned [standard-space estimate](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean#L888-L919)
gives $B=6(q_1d)(fk)^2$ in its setting. The [frame budget](../prices/) verifies
the numerical condition at this radius. [Short frames](../short/)
now supply a basis at no more than half this radius.

The [pinned argument](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ShortColumns.lean#L360-L427)
uses the bound $B^{6M}$ with $M\ge kf+e$ for general weights.
Our calculation specializes to one-row diagrams with zero determinant
twists. The integrality test here uses natural denominators at every
finite adelic argument. The [gauge argument](../gauges/) proves the
stronger local tests and the implication to these denominator tests.
The reverse implication remains open.

## Replay

Keep the [individual generator modules](../generators/#separate-modules-for-downstream-proofs)
and their prerequisites on `LEAN_PATH`. From the repository root run

```bash
set -eu
src=landmarks/riemann/inequality/ramification/localize
out=$(mktemp -d "$PWD/.out/localize.XXXXXXXX")
units=(FrameAction FrameClearing FrameForms EntryHeight FrameHeight FrameSource LocalizeChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```

[LocalizeChecks](LocalizeChecks.lean) audits axioms and dependencies, including
the absence of the old denominator argument, and tests scalar and
singular matrices.
