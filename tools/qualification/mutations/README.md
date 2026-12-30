# Generating proof mutations in Omega

[main.omg](main.omg) reads one proof module and its mutation rules. It
writes the original module, then one independently changed copy per rule.
Each copy ends with a NUL byte. The [build](build.omg) grants only standard
input, standard output and process exit.

## Inspect Cantor's three mutations

After [preparing the pinned compiler](../../../mathematics/README.md#run-the-checks),
run from the Proofs root.

```sh
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
work=$(mktemp -d)
mkdir "$work/inputs"
proof=mathematics/logic/diagonal/cantor.omg
{
  grep -F "$proof" tools/qualification/cases.tsv | cut -f2-
  printf '\n'
  cat "$proof"
} > "$work/inputs/cantor.stdin"
(cd tools/qualification/mutations && "$omega" run \
  --inputs "$work/inputs" --outputs "$work/outputs" build.omg)
cat "$work/outputs/results.tsv"
```

Require `return` for `cantor` before inspecting the four frames with
`tr '\0' '\n' < "$work/outputs/cantor.stdout"`. Discard the whole output
of any failed case. The [full qualification run](../#exercise-the-mathematical-library)
checks the compiler's response to every frame.

## Input and checks

Each [manifest](../cases.tsv) row gives a source path, declaration name,
original step and replacement, separated by tabs. Omit the path when
sending the rows for one module. Follow the last row with a blank line,
then the source. Preserve LF line endings and UTF-8 bytes. A complete
input may contain at most 16,384 bytes.

The input starts with the library's one-line foundation import.
[search.omg](search.omg) locates top-level `let` or `public let` definitions.
[rules.omg](rules.omg) requires a name followed by `<` or `(`. It
locates a proof body from the space and equals sign through the terminating
semicolon. This scanner assumes the layout of the listed modules. A match
in a comment also counts toward the uniqueness check.

The batch includes a small valid fixture and twelve inputs that must exit
with status 65. They cover a missing or repeated step, unchanged replacement,
partial name, wrong declaration, signature change, malformed row, omitted
or reordered rule, NUL, carriage return and excess length. Read errors
exit with status 74.

The [recorded SHA-256](output.sha256) covers the 200 source frames in
manifest order, including every NUL terminator, for 495,945 bytes.
The fixture and refusal cases are excluded. When a source or rule changes,
inspect the generated frame differences and compiler outcomes before
updating this digest.
