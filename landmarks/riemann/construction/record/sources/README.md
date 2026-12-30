# Projecting the admissible record

[Omega](main.omg) keeps every field of the original record, changes the
number-field inputs into explicit parameters, and assembles the
[proofs of the two counting identities](../). Run the checks from the
Proofs root with the [construction prerequisites](../../#reproduce).

```sh
python -B landmarks/riemann/construction/check_projection.py
python -B landmarks/riemann/construction/check_projection.py --systems
python -B landmarks/riemann/construction/check_projection.py --native > .out/NativeProjection.lean
```

The [host](../../check_projection.py) reads the [pinned ranges](ranges)
and six local Lean files, adds two [shared fragments](../../../estimate/sources/)
and runs `omega run build.omg`. [The launcher](../../../criterion/inputs.py)
requires the pinned compiler, the [input hash](input.sha256), successful
completion and the [output hash](output.sha256) before splitting the result.

## Input to Omega

The 34,401 bytes are 712 lines. All ranges include both endpoints.

| Rows | Input |
| --- | --- |
| 1–137 | AdmissibleData and Magnitudes |
| 138–175 | FieldsAndPlaces |
| 176–341 | PrimeError and PrimeSums |
| 342–429 | [Fields](../Fields.lean), [Limits](../Limits.lean), [Counts](../Counts.lean) |
| 430–574 | [Projection](../Projection.lean), [Realization](../Realization.lean), [Endpoints](../Endpoints.lean) |
| 575–700 | Projected numerical scales |
| 701–712 | Supply and main inequality with the original witnesses |

The [line reader](../../../../../tools/lines/) enforces the row count,
line lengths and end of input. The script checks the original line at
each of the fourteen replacements. For example, the estimates used
for the two cutoffs differ on consecutive rows 303–305. A changed
record header, truncated input or embedded NUL must exit with code 65.
Discard partial output on any failure.

## Output

The 37,940 bytes contain three sections separated by two NUL bytes.

| Bytes | Use |
| ---: | --- |
| 29,362 | Shared model after the translated principality proof |
| 1,438 | Additional conclusions for the systems replay |
| 7,138 | Standalone adapter for the upstream Lean project |

The first two checks run Lean on the model. The last command only
writes the [upstream adapter](../#native-adapter). Generating this file
requires no assumption about the truth of the upstream theorem.

The first 341 input lines come from the readable edition of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh),
copyright 2026 Anthropic, PBC, under
[Apache 2.0](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/LICENSE).
See its [notice](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/NOTICE).
