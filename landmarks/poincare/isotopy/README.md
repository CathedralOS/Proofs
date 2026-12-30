# Smooth gluing at every leaf

[Seam](Seam.lean) proves the [sphere isotopy statement](../reparametrize/Isotopy.lean)
in dimension three. For **every** pinned `SphericalCutCapTransition`
there are new cap coordinates fixing the boundary that make the
unit-speed paste smooth at every end. No extension or chart assumption
remains. On every source component with trivial fundamental group,
every legal leaf of the corrected run has its marked quotient
diffeomorphism. The reparametrization preserves the input and output
manifolds, cap images and the truth of `Extinction.Step`.

The [Omega extractor](sources/) routes the pinned imports and selects
the compact bump theorem plus five isotopy theorems. The first two
isotopy theorems globalize a straight-line interpolation
whose derivatives stay injective on the fixed compact set. The
remaining three specialize to a sphere. The positive normal derivative
comes from [the original one-sided germ](../reparametrize/). The
time-one map agrees with that germ near the sphere and preserves
the closed ball.

## From leaves to the target

[Leaf](Leaf.lean) proves a conditional recognition theorem by induction
on the [pruning trace](../prune/Trace.lean). At a deletion,
[Stages.step](../stages/Step.lean) gives simple connectivity of the
recapped remainder and the component removed at the leaf. A terminal
stage is diffeomorphic to its unique capped component. At each reverse
step the marked quotient diffeomorphism transports a sphere structure
back to the preceding stage if the binary gluing law holds.

[Trace](Trace.lean) applies this induction to components hit by a tube
and the [uncut result](../cuts/) to every other component. Reverse
induction from extinction gives the smooth conclusion. The proof uses
neither a finite connected-sum presentation of the cut nor a handle
decomposition.

The root `Poincare.from_leaf_gluing` remains **conditional** on four
inputs, all explicit in the statement.

1. `Isotopy.Binary` says the smooth quotient of two smooth 3-spheres
   by any two ball charts and any smooth diffeomorphism of their
   boundary 2-spheres is diffeomorphic to a 3-sphere. The
   [canonical sphere laws](../transport/) alone do not establish this
   version with arbitrary attaching maps. The [fixed-pole proof](../binary/)
   reduces this to changing the angle on one hemisphere.
2. `Isotopy.Controlled` provides a finite controlled extinct trace
   starting at each compact connected simply connected smooth input.
   Its definition requires no splitting law.
3. PL approximation in dimension three.
4. Compact PL smoothing in dimension three.

For a homeomorphism conclusion, [recognition](../recognition/) proves
the induction with the last three inputs alone. It preserves one smooth
patch and uses a [cone](../cone/) to correct the attaching map.

Here the smooth geometry and the induction are Lean proofs.
`Isotopy.along` reaches sixteen saved Omega declarations. The
conditional target reaches twenty-seven, including the rank transfer
and the earlier treatment of discarded components.

## Replay

Run from the Proofs root in Bash with GNU sed and GNU coreutils,
keeping `collars` and `LEAN_PATH` from [the two collars](../collars/).
The initial build compiles six more pinned modules and a cutoff lemma.
To reuse those from a trusted prior run with the same toolchain and pins,
set `ISOTOPY_CACHE="$isotopy"` before repeating the block. Both paths
regenerate and check all source bytes and recompile the five selected
isotopy theorems and local proofs.

```bash
set -euo pipefail
S=landmarks/poincare/isotopy
cmp landmarks/poincare/collars/dependencies.txt "${collars:?Keep the collar replay}/dependencies.txt"
isotopy=$(mktemp -d .out/poincare/isotopy.XXXXXXXX)
echo "$isotopy"
W="$isotopy"
export LEAN_PATH="$PWD/$W:$PWD/$collars:${LEAN_PATH:?Keep the collar replay environment}"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
pin=260d78bde1734eea2c25ed8b015c254d680f481f
checkout=.out/upstream/differential-geometry-4.36
: > "$W/upstream.lean"
while read -r unit; do
  if [[ "$unit" = Analysis.Calculus.Cutoff.Compact ]]; then continue; fi
  file="${unit//.//}"
  git -C "$checkout" show "$pin:DifferentialGeometry/$file.lean" > "$W/part"
  echo "$(wc -l < "$W/part") $file"
  cat "$W/part" >> "$W/upstream.lean"
done < "$S/modules.txt" > "$W/lengths"
git -C "$checkout" show \
  "$pin:DifferentialGeometry/Analysis/Calculus/Cutoff/Compact.lean" \
  "$pin:DifferentialGeometry/Topology/Manifold/RelativeCollarIsotopy.lean" \
  "$pin:DifferentialGeometry/Topology/Diffeomorph/SphereGerm.lean" > "$W/theorems"
cat "$W/upstream.lean" "$W/theorems" > "$W/original"
echo "$(cat "$S/sources/input.sha256")  $W/original" | sha256sum -c -
grep '^public import DifferentialGeometry\.' "$W/upstream.lean" > "$W/imports"
src="$S/sources"
cases="$PWD/$W/cases"
results="$PWD/$W/results"
mkdir "$cases"
cat "$W/imports" "$W/theorems" > "$cases/exact.stdin"
printf 'module\n' > "$cases/other.stdin"
printf 'module' > "$cases/partial.stdin"
printf '%0128d\n' 0 > "$cases/long.stdin"
head -n 1 "$cases/exact.stdin" > "$cases/short.stdin"
(cd "$src" && nice -n 10 "$omega" run --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\n'
  printf 'exact\treturn\t\n'
  printf '%s\texit\t65\n' long other partial short
} | cmp - "$results/results.tsv"
head -n 5 "$results/exact.stdout" > "$W/routed"
compact="$W/IsotopySource/Analysis/Calculus/Cutoff"
mkdir -p "$compact"
sed -n '6,55p' "$results/exact.stdout" > "$compact/Compact.lean"
tail -n +56 "$results/exact.stdout" > "$W/GermIsotopy.lean"
sed "/^public import DifferentialGeometry\\./{R $W/routed
d
}" "$W/upstream.lean" > "$W/compiled.lean"
cat "$W/compiled.lean" "$compact/Compact.lean" "$W/GermIsotopy.lean" > "$W/assembled"
echo "$(cat "$src/output.sha256")  $W/assembled" | sha256sum -c -
while read -r count file; do
  dst="$W/IsotopySource/$file"
  mkdir -p "$(dirname "$dst")"
  head -n "$count" <&3 > "$dst.lean"
done < "$W/lengths" 3< "$W/compiled.lean"
while read -r unit; do
  file="IsotopySource/${unit//.//}"
  dst="$W/$file"
  if [[ -n "${ISOTOPY_CACHE:-}" ]]; then
    cmp "$dst.lean" "$ISOTOPY_CACHE/$file.lean"
    cp "$ISOTOPY_CACHE/$file".{olean,olean.private,olean.server,ir,ir.sig} "$(dirname "$dst")"
  else
    echo "$unit"
    nice -n 8 lean -j1 -R "$W" -o "$dst.olean" "$dst.lean" > "$dst.log" 2>&1 ||
      { head -40 "$dst.log"; exit 1; }
  fi
done < "$S/modules.txt"
while read -r unit; do
  file="IsotopySource/${unit//.//}"
  (cd "$W" && sha256sum "$file".{lean,olean,olean.private,olean.server,ir,ir.sig})
done < "$S/modules.txt" > "$W/isotopy.sha256"
if [[ -n "${ISOTOPY_CACHE:-}" ]]; then cmp "$W/isotopy.sha256" "$ISOTOPY_CACHE/isotopy.sha256"; fi
for file in Seam Leaf Trace; do cp "$S/$file.lean" "$W/$file.lean"; done
for file in GermIsotopy Seam Leaf Trace; do
  nice -n 8 lean -j1 -DwarningAsError=true -R "$W" -o "$W/$file.olean" \
    "$W/$file.lean" > "$W/$file.log" 2>&1 || { head -32 "$W/$file.log";exit 1; }
done
awk '/^Omega path Poincare.Isotopy.along / {print $NF}' "$W/Seam.log" |
  LC_ALL=C sort > "$W/seam.txt"
cmp landmarks/poincare/collars/dependencies.txt "$W/seam.txt"
awk '/^Omega path Poincare.from_leaf_gluing / {print $NF}' "$W/Trace.log" |
  LC_ALL=C sort > "$W/dependencies.txt"
cmp "$S/dependencies.txt" "$W/dependencies.txt"
wc -l "$W/seam.txt" "$W/dependencies.txt"
```

The controls use time zero where time one is required and exchange
the near and far sphere witnesses. Lean must reject both.

```bash
{
  echo 'import Trace'
  grep '^open Set Metric Filter\|^open scoped ContDiff Manifold RealInnerProductSpace' "$W/GermIsotopy.lean"
  sed -n '/^namespace PartialDiffeomorph/,/^end PartialDiffeomorph/p' "$W/GermIsotopy.lean" |
    sed 's/^theorem exists_.*$/theorem wrong_time/;s/htrack 1 ⟨zero_le_one, le_rfl⟩/htrack 0 ⟨le_rfl, zero_le_one⟩/'
  sed -n '/^namespace Poincare.Isotopy/,/^universe u/p; /^variable {M Q /p' "$S/Leaf.lean"
  sed -n '/^theorem rejoin /,/^$/p' "$S/Leaf.lean" |
    sed 's/^theorem rejoin /theorem wrong_order /;s/) near far$/) far near/'
  echo 'end Poincare.Isotopy'
} > "$W/Wrong.lean"
if nice -n 8 lean -j1 "$W/Wrong.lean" > "$W/wrong.log" 2>&1; then exit 1; fi
grep -F 'Φ 0' "$W/wrong.log"
grep -F 'Φ 1' "$W/wrong.log"
grep -F 'Round E (drop E x e)' "$W/wrong.log"
```
