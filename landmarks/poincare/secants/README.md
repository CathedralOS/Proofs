# Why a nonsingular plane flow escapes

`Poincare.Secants.eventually_outside` proves that each orbit of a complete
smooth nonsingular plane field eventually leaves any compact set. This
discharges the [square reconstruction](../square/) excursion premise.
`Poincare.planar` obtains compact planar isotopy without further assumptions.
[SmoothConclusion](SmoothConclusion.lean) derives smooth Poincaré from
controlled extinction alone or from the [family construction](../families/)
alone. These proofs reach 24 and 32 saved Omega declarations respectively.
`Poincare.from_secants` still requires controlled extinction, PL approximation
and the compact PL smoothing model. Its proof reaches 29.

The [two-way replay](../../../tools/correspondence/examples/secants/) starts with the
Lean proofs of the two cancellation steps, translates them to Omega and
checks that the saved terms still prove nonvanishing in the flow argument.

## Proof

Fix a trajectory γ starting at z. Suppose it does not return to z at any
positive time up to R. [Omega](mean.omg) uses the flow law and cancellation to transfer a
return to the starting point. The averaged velocity

$$
A(t,u) = \int_0^1 v(γ(t+ru))\,dr
$$

is continuous, equals the velocity at duration zero and satisfies
$u A(t,u) = γ(t+u)-γ(t)$. For positive durations a zero average would force a return. At zero
the field itself is nonzero. [Lean](ReceiveMean.lean) checks both Omega
proof bodies before [the lift](Secants.lean) uses them. Extend A
to the whole time plane by clipping duration to that interval. Lift it
through the complex exponential to a continuous logarithm $L$. The field
also has a continuous logarithm $V$ on the whole plane. Uniqueness of
lifts lets us arrange $L(t,0) = V(γ(t))$.

* **Periodic case.** If T is a first positive return, take R = T/2.
  The lifted logarithm at times zero and T agrees by uniqueness in the
  duration variable. The arguments of the two half-period secants
  exchange places as t runs from zero to R. They must agree somewhere,
  yet the secants are nonzero and opposite.
* **Transverse chord.** Suppose the arc returns to a transverse straight
  segment at T with no earlier hit. The periodic case excludes coincident
  endpoints, so take R = T. Along the closing chord AB the imaginary part
  of the field logarithm stays strictly on one side of the argument of
  AB given by $L(0,T)$. Equality would make the field parallel to the
  chord. Thus the imaginary parts of $L(0,t)$ and $L(t,T-t)$ reverse order
  between zero and T. At an intermediate time the two secants point
  along the same ray. Then γ(t) lies on AB, contradicting first return.
* **Compact recurrence.** Frequent visits to a compact set give a cluster
  point. Shrink its flow box so the velocity stays transverse along
  the central straight section. Two section hits give a first positive
  return to a smaller closed subsegment, ruled out by the chord argument.

The secant and chord arguments only require a continuous everywhere
nonzero field and a real flow differentiating to it. Smoothness enters
in the flow box. Neither Jordan separation nor the Schoenflies or Brouwer
theorems enter this argument.

## Replay

Start with the [square replay](../square/) and retain its `LEAN_PATH`.
`Extract.lean` bundles four [pinned sources](https://github.com/qinz1yang/differential-geometry/tree/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry)
for the flow box, hits and first return. It stops at line 113 of
`OneSidedTransverseInverse` after the ordinary transverse inverse.
Retain the `families` directory and search paths from [the family replay](../families/#replay)
as well. The controls reverse the time parameters in the action law and
change the Lean proof of the same statement. Check the earlier Omega
lists with two additions for the return argument.

```bash
set -euo pipefail
S=landmarks/poincare/secants
DG=.out/upstream/differential-geometry-4.36/DifferentialGeometry
W=$(mktemp -d .out/poincare/secants.XXXXXXXX)
units=(ReceiveMean Secants Periodic Chord FlowBox Evacuation Resolved SmoothConclusion)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
receiver="$PWD/receiver/target/debug/examples/definitions"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
cat "$S/mean.omg" receiver/envelope.omg > "$W/main.omg"
manifest="$PWD/$S/artifacts.sha256"
(
  cd "$W"
  "$omega" --emit-psi proof.psi main.omg
  "$receiver" module proof.psi > mean.json
  sha256sum -c "$manifest"
)
export LEAN_PATH="$PWD/$W:$LEAN_PATH"
(cd "$DG" && sha256sum --check --strict -) < "$S/input.sha256"
nice -n 8 lean -j1 -DwarningAsError=true --run "$S/Extract.lean" "$DG" "$S" "$W"
(cd "$W" && sha256sum --check --strict -) < "$S/output.sha256"
for unit in "${units[@]}"; do
  if [ "$unit" != FlowBox ]; then cp "$S/$unit.lean" "$W/"; fi
  nice -n 8 lean -j1 -DwarningAsError=true -DmaxSynthPendingDepth=3 \
    -R "$W" -o "$W/$unit.olean" "$W/$unit.lean" > "$W/$unit.log" 2>&1 ||
    { grep 'error' "$W/$unit.log" | head -25; exit 1; }
done
for root in planar from_secants smooth_of_extinction smooth_of_families; do
  awk -v root="Poincare.$root" '$1=="Omega" && $2=="path" && $3==root {print $NF}' \
    "$W/Resolved.log" "$W/SmoothConclusion.log" | LC_ALL=C sort > "$W/$root.txt"
done
printf 'Transported.%s\n' average_nonzero return_from_secant | cmp - "$W/planar.txt"
cat landmarks/poincare/isotopy/dependencies.txt "$W/planar.txt" |
  LC_ALL=C sort | cmp - "$W/from_secants.txt"
cat "$families/smooth.txt" "$W/planar.txt" | LC_ALL=C sort | cmp - "$W/smooth_of_families.txt"
{ cat "$W/smooth_of_extinction.txt"; printf 'Transported.%s\n' event_bound event_gap event_step \
    final_gap minimum_growth slice_bound family_bound minmax_bound; } |
  LC_ALL=C sort | cmp - "$W/smooth_of_families.txt"

sed 's/action(s,t,z)/action(t,s,z)/' "$W/main.omg" > "$W/Wrong.omg"
if "$omega" --check "$W/Wrong.omg" > "$W/wrong.log" 2>&1; then exit 1; else test "$?" = 1; fi
grep -F 'return_from_secant' "$W/wrong.log" | grep -F ArgumentTypeMismatch
sed 's/(action s t z)/(id (action s t z))/' "$S/ReceiveMean.lean" > "$W/Detour.lean"
if lean -j1 -DwarningAsError=true "$W/Detour.lean" > "$W/detour.log" 2>&1; then exit 1; fi
grep -F 'different compiled proof body for Poincare.Secants.Reference.return_from_secant' "$W/detour.log"
```

## Check the full dependency graphs

| Lean result | Declarations | Expression nodes | Saved Omega proofs |
| --- | ---: | ---: | ---: |
| [Planar isotopy](planar.json) | 53,032 | 16,922,632 | 2 |
| [Smooth Poincaré from family supply](smooth.json) | 64,780 | 25,432,012 | 32 |

The full graphs include statement types and proof bodies across every
import. Each listed Omega declaration is reached through a proof body.
Both graphs use `propext`, `Classical.choice` and `Quot.sound`.
The family supply is an explicit hypothesis of the second theorem and
does not appear as an axiom.

Retain `W` and `LEAN_PATH` from the replay. Build the
[walker](../../../tools/dependencies/#recheck-the-dependency-graph) in
`build` and compare the graphs and shortest proof paths.

```sh
set -eu
S=landmarks/poincare/secants
"$build/closure" "$PWD/$W" Resolved --audit Poincare.planar \
  Transported "$W/planar.txt" > "$W/planar.json"
"$build/closure" "$PWD/$W" SmoothConclusion --audit Poincare.smooth_of_families \
  Transported "$W/smooth_of_families.txt" > "$W/smooth.json"
cmp "$S/planar.json" "$W/planar.json"
cmp "$S/smooth.json" "$W/smooth.json"
```

For an independent kernel check, replay each graph at trust level zero
and compare the resulting counts and axiom names. This step also needs
`jq`. Replay checks Lean's interpretation of the recovered terms.
The Omega receipt and the comparison to the handwritten references
are separate checks above.

```sh
set -eu
"$build/closure" "$PWD/$W" Resolved --replay Poincare.planar > "$W/planar-replay.json"
"$build/closure" "$PWD/$W" SmoothConclusion --replay Poincare.smooth_of_families > "$W/smooth-replay.json"
for result in planar smooth; do
  jq -e --slurpfile replay "$W/$result-replay.json" \
    '.graph == $replay[0] and .other_dependencies == []' "$W/$result.json"
done
```
