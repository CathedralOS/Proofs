# Propagate a bound across finitely many events

Start at time zero with a property P. Suppose P passes from a to b
whenever the **open** interval (a, b) has no events. P then holds at
any horizon H after or at the final event. This is the finite step in
a width comparison for [controlled extinction](../extinction/).

[Omega](events.omg) carries out the argument for abstract observations.
For each candidate event, `event_gap` rules out strict membership in
the interval between successive observations. `event_step` applies
the comparison on that interval. `event_bound` uses ordinary finite
induction supplied for every predicate, then applies the comparison
one more time. `final_gap` justifies that last interval.

[EventTimes.lean](EventTimes.lean) instantiates these four saved proofs
with real times indexed by `Fin (n + 1)`. Observation zero is the
starting point. The other n observations are events. If n is zero
the final interval is the entire comparison. If the final event is
at H, its remaining interval has length zero and the bound is unchanged.

The comparison must include any jump at the right endpoint. The
counterexample in the file takes P(t) to mean t < 1 with one event at
1. Testing only intervals whose right endpoint is also event free
would satisfy the local rule but lose the conclusion at H. The finite
argument supplies neither the interval estimate nor a geometric history.

## Replay

Use the pinned compiler, receiver, Mathlib and `LEAN_PATH` from the
[isotopy replay](../isotopy/#replay). Run from the Proofs root.

```bash
set -eu
src=landmarks/poincare/events
events=$(mktemp -d .out/poincare/events.XXXXXXXX)
units=(ReceiveEvents EventTimes)
lean -j1 -DwarningAsError=true --run tools/dependencies/Fresh.lean "${units[@]}"
test "$(git -C .omega rev-parse HEAD)" = "$(cat omega-revision)"
omega="$PWD/.omega/target/debug/omega"
receiver="$PWD/receiver/target/debug/examples/definitions"
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
cat "$src/events.omg" receiver/envelope.omg > "$events/main.omg"
manifest="$PWD/$src/artifacts.sha256"
(
  cd "$events"
  "$omega" --emit-psi proof.psi main.omg
  "$receiver" module proof.psi > events.json
  sha256sum -c "$manifest"
)
export LEAN_PATH="$PWD/$events:$LEAN_PATH"
for unit in "${units[@]}"; do
  cp "$src/$unit.lean" "$events/"
  lean -j1 -DwarningAsError=true -R "$events" -o "$events/$unit.olean" \
    "$events/$unit.lean" > "$events/$unit.log" 2>&1 || { head -35 "$events/$unit.log"; exit 1; }
done
sed 's/split(i,j,absurd/split(j,i,absurd/' "$events/main.omg" > "$events/Swapped.omg"
sed 's/last,horizon,left,right,refl/last,horizon,refl,right,left/' "$events/main.omg" > "$events/Tail.omg"
for case in Swapped:event_gap Tail:event_bound; do
  file=${case%:*}
  if "$omega" --check "$events/$file.omg" > "$events/$file.log" 2>&1; then exit 1; else test "$?" = 1; fi
  grep -F "${case#*:}" "$events/$file.log" | grep -F ArgumentTypeMismatch
done
sed 's/induct bound initial/induct bound (id initial)/' "$src/ReceiveEvents.lean" > "$events/Detour.lean"
if lean -j1 -DwarningAsError=true "$events/Detour.lean" > "$events/detour.log" 2>&1; then exit 1; fi
grep -F 'different compiled proof body for Poincare.Width.Reference.event_bound' "$events/detour.log"
```

Keep the directory empty apart from `main.omg` until compilation.
An empty log file inside the package changes the nominal owner recorded
in Psi and hence its digest.

[ReceiveEvents.lean](ReceiveEvents.lean) checks both the types and
the bodies against independent Lean proofs. The saved conclusion
has no axioms. Omega must reject swapped indices and reversed tail
bounds. The receiver comparison must reject an inserted identity
even though its type still matches.
