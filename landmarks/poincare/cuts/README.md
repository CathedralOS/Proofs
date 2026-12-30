# Components untouched by surgery

[Uncut.lean](Uncut.lean) proves `Extinction.step_iff` for every transition
in the [pinned cut-cap interface](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCap.lean).
To prove [Step](../extinction/Trace.lean), it suffices to split the
component containing one chosen midpoint of each tube. Multiple tubes
can give the same obligation. If the tube index is empty, `step_empty`
discharges the entire step, even if some components are discarded.

Each tube is connected and its midpoint lies in its removed band. A
component missing all those bands therefore lies in the core. We prove
it is diffeomorphic to a single capped component, supplying one factor
and zero handles. The argument uses the two smooth embeddings from the
capping data. Compare the release's stronger
[orientation-preserving result](https://github.com/qinz1yang/differential-geometry/blob/260d78bde1734eea2c25ed8b015c254d680f481f/DifferentialGeometry/Topology/ThreeManifold/CutCapUncutCappingRealization.lean#L337).

[diagram_injective.omg](diagram_injective.omg) proves that if
`w ∘ g = c ∘ i` and both `v ∘ i` and `c` are injective, then `g` is
injective. Here `i` includes the component in the core, `v` and `c`
embed the core before and after surgery, and `w` includes the target
component in the capped manifold. Lean uses the saved Omega proof for
points and again for tangent vectors. Equal dimensions give a local
diffeomorphism. Its compact, open image fills the connected target.

`Poincare.from_cuts` is conditional. We still need a controlled extinct
trace starting at the smooth input, the connected-sum decomposition on
components that meet a band, and both PL inputs from
[the extinction reduction](../extinction/README.md). The equivalence
isolates the cases needing a proof. It does not prove any split through
an actual cut.

## Reproduce

From the repository root, populate the pinned [replay cache](../extinction/README.md)
once, then run the extension.

```sh
python -B landmarks/poincare/extinction/saved.py --check
python -B landmarks/poincare/cuts/saved.py
```

The second command reuses the prior compiled imports and a hash-matched
extinction script. It checks the Omega round trip, rejects exchanged
commutation witnesses, recovers the definition from Psi and rechecks
the combined Lean script. Lean guards the axiom reports. The runner
checks the 12 previous paths at the extinction root, then all 13 from
`from_cuts`, including the new one through `uncut_component`. Both
orientation paths shorten because `histories` refers directly to
`Step`. The script, proof artifact and path report are written under
`.out/poincare/cuts/`.
