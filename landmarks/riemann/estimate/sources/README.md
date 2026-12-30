# Extracting the Riemann estimates and criterion

[Omega](main.omg) emits four Lean fragments in one pass, separated by NUL
bytes. Sizes include each fragment’s final LF.

| Fragment | Bytes | Use |
| --- | ---: | --- |
| Integer and floor bounds | 1,131 | [Real estimate](../) |
| Projected numerical scales | 4,607 | [Integer estimate](../#deriving-the-integer-bound) |
| Character definitions, remainder and two hypotheses | 8,269 | [Zero criterion](../../criterion/) |
| Original data existence and main inequality | 708 | [Construction adapter](../../construction/record/sources/) |

The [launcher](../../criterion/inputs.py) reads 30 [inclusive Git ranges](ranges)
in order. It fetches each of the 14 pinned blobs once and passes 13,633 bytes
to Omega. It resolves the `Mathlib/` prefix to `Mathlib/NumberTheory/`
at the [Mathlib pin](../../../../mathlib-revision) and all other paths under
`grh/src` at the [GRH pin](../../baseline.py).

The last two ranges repeat the
existence and main inequality headers. Omega first projects them to
`Estimate.Scales` with the common predicate `A P D`, then retains their
original `Data P` witnesses for the construction. No proof of the extracted
propositions is inferred from their headers.

The launcher checks the Omega checkout, [input digest](input.sha256), exit
status and [output digest](output.sha256) before caching the four fragments
in memory. With the [pinned prerequisites](../../criterion/#reproduce), inspect
the criterion alone or add both numerical projections from the repository root.

```sh
python -B landmarks/riemann/criterion/inputs.py
python -B landmarks/riemann/estimate/premises.py --scales
```

## Direct replay and controls

Run the following in Bash. The scanner requires LF-terminated lines of at
most 128 bytes, checks the declaration and witness markers and requires
EOF after the last header. Discard partial output on failure. The sparse
`shape` case and the changed numerical coefficient pass the structural
checks, which is why the launcher also requires the exact stream digests.

```bash
set -e
src=landmarks/riemann/estimate/sources
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
work=$(mktemp -d)
cases="$work/cases"
results="$work/results"
mkdir "$cases"
PYTHONPATH=landmarks/riemann/criterion python -B -c \
  'import sys; from inputs import request; sys.stdout.buffer.write(request())' > "$cases/positive.stdin"
input="$cases/positive.stdin"
shape="$cases/shape.stdin"
echo "$(cat "$src/input.sha256")  $input" | sha256sum -c -
sed '22s/64/65/' "$input" > "$cases/changed.stdin"
# Preserve all checked rows and replace verbatim copies by empty lines.
awk '(NR>=19&&NR<=24)||NR==72||(NR>=80&&NR<=83)||(NR>=90&&NR<=96)||
     (NR>=99&&NR<=106)||NR==198||NR==209||NR==214||NR==219||NR==240||
     (NR>=275&&NR<=278)||(NR>=282&&NR<=285)||NR>=292 {print;next} {print ""}' "$input" > "$shape"

sed '19s/eventually_primeRemainder_natCast_le/different_name/' "$shape" > "$cases/integer.stdin"
sed '22s/by$/sorry/' "$shape" > "$cases/proof.stdin"
sed '24s/ : primeRemainder/ = primeRemainder/' "$shape" > "$cases/floor.stdin"
sed '81s/#D.aPlaces/ #D.aPlaces/' "$shape" > "$cases/sum.stdin"
sed '83s/∃ D/∃ E/' "$shape" > "$cases/existence.stdin"
sed '83s/$/ ∃ D : Data P,/' "$shape" > "$cases/duplicate.stdin"
sed '91s/star_inequality/other_star_inequality/' "$shape" > "$cases/star.stdin"
sed '91s/(D : Data P)/(D : Data Q)/' "$shape" > "$cases/witness.stdin"
sed '94s/eventually_abs_primeRemainder_le/other_pnt/' "$shape" > "$cases/pnt.stdin"
sed '101s/∃ D/∃ E/' "$shape" > "$cases/data.stdin"

sed '209s/MulChar/Other/' "$shape" > "$cases/namespace.stdin"
for n in 275 278 284 293; do sed "${n}s/theorem /lemma /" "$shape" > "$cases/name$n.stdin"; done
for n in 276 282 284 293; do sed "${n}s/ :$/ ;/" "$shape" > "$cases/colon$n.stdin"; done
for n in 277 283 292 294; do sed "${n}s/by$/proof/" "$shape" > "$cases/end$n.stdin"; done

sed '1s/$/\r/' "$shape" > "$cases/cr.stdin"
{ printf '\0'; cat "$shape"; } > "$cases/nul.stdin"
{ printf '%0128d' 0; cat "$shape"; } > "$cases/wide.stdin"
head -c -1 "$shape" > "$cases/short.stdin"
{ cat "$shape"; printf '\n'; } > "$cases/trailing.stdin"

(cd "$src" && "$omega" run --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\nchanged\treturn\t\n'
  printf '%s\texit\t65\n' colon{276,282,284,293} cr data duplicate end{277,283,292,294} existence floor integer
  printf '%s\texit\t65\n' name{275,278,284,293} namespace nul pnt
  printf 'positive\treturn\t\nproof\texit\t65\nshape\treturn\t\n'
  printf '%s\texit\t65\n' short star sum trailing wide witness
} | cmp - "$results/results.tsv"
digest=$(cat "$src/output.sha256")
echo "$digest  $results/positive.stdout" | sha256sum -c -
changed=3889414a97d354ec4b966e0ccc22bca7544018c6fc9279797caf513a5f4b45ab
echo "$changed  $results/changed.stdout" | sha256sum -c -
test "$changed" != "$digest"
shape_digest=b59f76c8199632615f7765c70a72f46f8af24249777eac7e04974a2a3d2fb68f
echo "$shape_digest  $results/shape.stdout" | sha256sum -c -
test "$shape_digest" != "$digest"
```

The 14,718-byte reference matches the previous four outputs with three
NUL separators. The 12 `name`, `colon` and `end` mutations cover each
criterion and construction theorem. They must fail just as they did in
the previous Python header projection.
