# From a dual norm bound to short frames

Set $N=q_1 d$ and $x=fk$, where $k$ is the matrix width and $f$ counts
complex places. [StandardFrames](StandardFrames.lean) combines the lower
bound $1/N$ for the length of every nonzero vector in each real dual
lattice with a covering estimate to construct frames whose entries at **every complex embedding**
are at most

$$4 N x \sqrt{x} \le 3 N x^2.$$

For the input data with $45 \le \log b$, `Pairing.improved_frames D hl`
gives the left side. `Pairing.frames D hl` supplies the
$6 N x^2$ radius used in the [frame budget](../prices/).

## Proof

* [Diameter](Diameter.lean) sums the orthogonal rounding errors from
  [covering](../covering/). The dimension $m$ is at most $2x$. For
  $x\ge 2$, the sum of squares $m(m+1)(2m+1)/6$ is less than $4x^3$.
  The stated cutoff therefore exceeds twice the covering radius.
* The resulting short vectors span the real archimedean space.
  [ArchSpan](ArchSpan.lean) shows that they also span over the number
  field. If an $E$-linear functional vanished on them, reading a single
  embedding block would give a real-linear functional vanishing
  everywhere. Injectivity of the embedding forces the original
  functional to be zero.
* [RealFrames](RealFrames.lean) applies the covering theorem and uses
  [basis extraction](../minimum/Spanning.lean) to select independent
  columns in the moved integral lattice. Each individual archimedean
  coordinate has absolute value bounded by the length of its vector.

This follows the [pinned passage from real to field span](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean#L809-L919)
in the definite standard space, with simultaneous archimedean coordinates.
The [dual bound](../pairing/DualBound.lean) discharges the last
hypothesis of [ShortRadius](ShortRadius.lean).

## Replay

Keep `DualBound` and `ArchDimension` from [pairing](../pairing/), `ShortSpan` from
[covering](../covering/), `FrameRadius` from [prices](../prices/) and
their prerequisite modules on `LEAN_PATH`. From the repository root run

```bash
set -eu
src=landmarks/riemann/inequality/ramification/short
out=$(mktemp -d "$PWD/.out/short-frames.XXXXXXXX")
units=(Diameter ArchSpan RealFrames ShortRadius StandardFrames ShortRadiusChecks)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
export LEAN_PATH="$out:$LEAN_PATH"
for unit in "${units[@]}"; do
  nice -n 9 lean -j1 -DwarningAsError=true -R "$src" -o "$out/$unit.olean" "$src/$unit.lean"
done
```

[ShortRadiusChecks](ShortRadiusChecks.lean) audits the proof path and
axioms. It also verifies that the half-radius diameter comparison would
fail at $x=1$ in two real dimensions.
