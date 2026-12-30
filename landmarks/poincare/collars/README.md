# Two collars at every cut sphere

[Collars.charts](Cap.lean) constructs both [partial charts](../reparametrize/Charts.lean)
at every end of any pinned `SphericalCutCapTransition`. Neither chart
requires an agreement of normal derivatives at the seam.

* [Half](Half.lean) and [Rank](Rank.lean) restrict the old core collar
  to S² × [0, 1/4). Its derivative stays bijective, including at zero.
  For the injectivity step [Omega](restrict.omg) proves that if
  `F = P ∘ j`, `G = Q ∘ j` and `P` and `G` are injective, then `F` is
  injective. Here `j` is the derivative of the inclusion into the closed
  strip, `P` is the [closed strip derivative](../germ/Rank.lean), and `Q`
  reads the sphere and real coordinate. The chain rule supplies both
  identities. [Restriction](Restriction.lean) compares both saved Omega
  declarations with independent Lean statements and proof bodies.
* [Core](Core.lean) extends this half collar using the pinned compact
  boundary theorem. Reversing its coordinate converts the polar
  parameter `1 − r` to `r − 1`. The resulting chart has source inside
  the old shell and agrees with the unit-speed core map for `r ≥ 1`.
* [Cap](Cap.lean) applies the closed ball collar theorem directly to
  the cap embedding. Here `1 − r` has the right sign. The chart agrees
  with the cap on the closed ball wherever it is defined.

[Trace](Trace.lean) removes the chart hypothesis from
[Reparametrize.along](../reparametrize/Along.lean). One geometric
input remains for this step, an [ambient extension](../reparametrize/Glue.lean)
of the sphere transition germ. The pinned [isotopy statement](../reparametrize/Isotopy.lean)
would suffice. Given that input, a change of cap coordinates at each
end preserves `Extinction.Step` and gives the marked gluing maps at
every legal leaf of the corrected run in a simply connected component.
The canonical oriented sum identification and the global split remain open.

## Replay

Keep `reparametrize` and `LEAN_PATH` from the [preceding replay](../reparametrize/).
Run in Bash from the repository root with GNU coreutils and GNU sed. [Omega](sources/) reroutes 30
imports in the [27 pinned modules](modules.txt). Hashes cover the entire
input and output in build order. The Lean files keep their original
proofs. The first build of this dependency set can take several minutes.
The last check traces sixteen saved Omega declarations to `Collars.along`.

For a full build leave `COLLAR_CACHE` unset. To reuse a trusted previous
build with the same Lean toolchain and dependency pins, set
`COLLAR_CACHE="$collars"` in the shell before replaying the block.
Both modes rebuild the Omega and Lean proofs here, regenerate upstream
sources and check their digests. Cache mode compares each of the 27
sources byte for byte and checks the copied build artifacts against the
previous manifest. Only those 27 upstream modules are reused.

```bash
set -euo pipefail
S=landmarks/poincare/collars
cmp landmarks/poincare/germ/dependencies.txt "${reparametrize:?Keep the reparametrize output directory}/dependencies.txt"
collars=$(mktemp -d .out/poincare/collars.XXXXXXXX)
echo "$collars"
W="$collars"
export LEAN_PATH="$PWD/$W:$PWD/$reparametrize:${LEAN_PATH:?Keep the preceding replay environment}"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
receiver=receiver/target/debug/examples/definitions
cat "$S/restrict.omg" receiver/envelope.omg > "$W/Input.omg"
nice -n 12 "$omega" --emit-psi "$W/Input.psi" "$W/Input.omg"
"$receiver" module "$W/Input.psi" > "$W/restrict.json"
pin=260d78bde1734eea2c25ed8b015c254d680f481f
checkout=.out/upstream/differential-geometry-4.36
: > "$W/upstream.lean"
while read -r unit; do
  file="${unit//.//}"
  git -C "$checkout" show "$pin:DifferentialGeometry/$file.lean" > "$W/part"
  echo "$(wc -l < "$W/part") $file"
  cat "$W/part" >> "$W/upstream.lean"
done < "$S/modules.txt" > "$W/lengths"
src="$S/sources"
echo "$(cat "$src/input.sha256")  $W/upstream.lean" | sha256sum -c -
cases="$PWD/$W/cases"
results="$PWD/$W/results"
mkdir "$cases"
grep '^public import DifferentialGeometry\.' "$W/upstream.lean" > "$cases/exact.stdin"
head -n 1 "$cases/exact.stdin" > "$cases/short.stdin"
printf '%0128d\n' 0 > "$cases/long.stdin"
printf 'module' > "$cases/partial.stdin"
printf 'module\n' > "$cases/other.stdin"
(cd "$src" && nice -n 12 "$omega" run --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\n'
  printf 'exact\treturn\t\n'
  printf '%s\texit\t65\n' long other partial short
} | cmp - "$results/results.tsv"
sed "/^public import DifferentialGeometry\\./{R $results/exact.stdout
d
}" "$W/upstream.lean" > "$W/compiled.lean"
echo "$(cat "$src/output.sha256")  $W/compiled.lean" | sha256sum -c -
while read -r count file; do
  dst="$W/CollarSource/$file"
  mkdir -p "$(dirname "$dst")"
  head -n "$count" <&3 > "$dst.lean"
done < "$W/lengths" 3< "$W/compiled.lean"
while read -r unit; do
  file="CollarSource/${unit//.//}"
  dst="$W/$file"
  if [[ -n "${COLLAR_CACHE:-}" ]]; then
    cmp "$dst.lean" "$COLLAR_CACHE/$file.lean"
    cp "$COLLAR_CACHE/$file".{olean,olean.private,olean.server,ir,ir.sig} "$(dirname "$dst")"
  else
    echo "$unit"
    nice -n 8 lean -j1 -R "$W" -o "$dst.olean" "$dst.lean" > "$dst.log" 2>&1 ||
      { head -40 "$dst.log"; exit 1; }
  fi
done < "$S/modules.txt"
while read -r unit; do
  file="CollarSource/${unit//.//}"
  (cd "$W" && sha256sum "$file".{lean,olean,olean.private,olean.server,ir,ir.sig})
done < "$S/modules.txt" > "$W/collar.sha256"
if [[ -n "${COLLAR_CACHE:-}" ]]; then cmp "$W/collar.sha256" "$COLLAR_CACHE/collar.sha256"; fi
{
  echo 'import Reparametrize'
  echo 'import CollarSource.Topology.Manifold.ClosedBall.Collar'
  echo 'import CollarSource.Topology.Manifold.SphereCollarCoordinates'
  cat "$S/Restriction.lean"
  for file in Half Rank Core Cap Trace; do sed '/^import /d' "$S/$file.lean"; done
} > "$W/Collars.lean"
nice -n 8 lean -j1 -DwarningAsError=true -R "$W" -o "$W/Collars.olean" \
    "$W/Collars.lean" > "$W/Collars.log"
awk '/^Omega path Poincare.Collars.along / {print $NF}' "$W/Collars.log" |
  LC_ALL=C sort > "$W/dependencies.txt"
cmp "$S/dependencies.txt" "$W/dependencies.txt"
cat "$W/Collars.log"
```

The controls repeat a cancellation argument in Omega, insert a valid
double reversal that changes the saved proof body, and omit the
normal reversal in the core chart in Lean. All three checks must
reject the mutations.

```bash
sed 's/cancel(j(x), j(y),/cancel(j(y), j(y),/' "$W/Input.omg" > "$W/Repeated.omg"
if nice -n 12 "$omega" --check "$W/Repeated.omg" > "$W/repeated.log" 2>&1; then exit 1; fi
grep ArgumentTypeMismatch "$W/repeated.log"

sed 's/first(x), first(y), h)/first(x), first(y), reverse(F(y), F(x), reverse(F(x), F(y), h)))/' \
    "$W/Input.omg" > "$W/Detour.omg"
nice -n 12 "$omega" --emit-psi "$W/Detour.psi" "$W/Detour.omg"
"$receiver" module "$W/Detour.psi" > "$W/detour.json"
sed 's@restrict.json@detour.json@' "$S/Restriction.lean" > "$W/Detour.lean"
if nice -n 8 lean -j1 "$W/Detour.lean" > "$W/reject.log" 2>&1; then exit 1; fi
grep 'different compiled proof body for Poincare.Collars.Reference.restricted_rank' "$W/reject.log"

{
  echo 'import Collars'
  sed -n '/^namespace /,/^variable (a /p' "$S/Core.lean"
  sed -n '/^theorem core_chart /,/^$/p' "$S/Core.lean" |
    sed 's/^theorem core_chart /theorem wrong_direction /; s/d.reverseInterval p.2/p.2/; s/change -(1 -/change (1 -/'
  echo 'end Poincare.Collars'
} > "$W/Wrong.lean"
if nice -n 8 lean -j1 -DwarningAsError=true "$W/Wrong.lean" > "$W/wrong.log" 2>&1; then exit 1; fi
grep -F 'unsolved goals' "$W/wrong.log"
```
