# Specializing the quadratic field proofs

[main.omg](main.omg) reads two pinned upstream files, then four local
Lean templates. It checks each marker before replacing it. It refuses
extra markers in copied lines, including a duplicate on a different line.
[build.omg](build.omg) grants only standard input, standard output and exit.

| Input in order | Lines | Source of replacements |
| --- | ---: | --- |
| `Lib/General/NumberTheory/ImaginaryQuadraticField.lean` | 588 | Quadratic field, Gauss sum, conjugation and adjoin proofs |
| `New/Reduction/Data/AdmissibleData.lean` | 362 | Root discriminant bounds |
| [Field.lean](../Field.lean) | 44 | First input 96–114, 118–138 and 181–202 |
| [Split.lean](../Split.lean) | 102 | Slot for the recovered Omega proof |
| [Tower.lean](../Tower.lean) | 58 | First input 146–167 |
| [Discriminant.lean](../Discriminant.lean) | 76 | First input 206–235 and 243–249, second input 277–296 |

The reader updates the name of the irreducibility lemma on line 126 for
Lean 4.36. See the [pinned sources and license](../#reproduce).
The output begins with `Field`. Lines `-- split`, `-- tower` and
`-- discriminant` separate the other modules. [check.py](../check.py)
checks the complete input and output digests, inserts the proof recovered
from [conjugate.omg](../conjugate.omg) at `-- proof` and includes
[Realize.lean](../Realize.lean) unchanged.

## Reproduce the byte comparison and refusals

Use Bash from the repository root after [setting up the pins](../../../criterion/#reproduce).

```bash
set -eu
work=$(mktemp -d)
cases=$work/cases
results=$work/results
mkdir "$cases"
dir=landmarks/riemann/construction/quadratic
src=$dir/sources
export OMEGA_LIBRARY_ROOT="$PWD/.omega/source/library"
omega="$PWD/.omega/target/debug/omega"
pin=72fead102f663d5c7a407964a13dc0cf9d977207:grh/src
git -C .out/upstream/grh-lean show "$pin/Lib/General/NumberTheory/ImaginaryQuadraticField.lean" \
  "$pin/New/Reduction/Data/AdmissibleData.lean" > "$work/upstream"
cat "$work/upstream" "$dir"/{Field,Split,Tower,Discriminant}.lean > "$cases/exact.stdin"
echo "$(cat "$src/input.sha256")  $cases/exact.stdin" | sha256sum -c -

# Preserve the renamed line and every marker.
LC_ALL=C awk 'NR==126 || NR==959 || NR==990 || NR==997 || NR==1106 ||
  NR==1180 || NR==1183 || NR==1222 {print;next} {print ""}' "$cases/exact.stdin" > "$cases/shape.stdin"
sed '126s/irreducible/irreduciblX/' "$cases/shape.stdin" > "$cases/rename.stdin"
sed '959s/@base/@case/' "$cases/shape.stdin" > "$cases/base.stdin"
sed '990s/@norm/@form/' "$cases/shape.stdin" > "$cases/norm.stdin"
sed '997s/@omega/@proof/' "$cases/shape.stdin" > "$cases/proof.stdin"
sed '1106s/@gauss/@other/' "$cases/shape.stdin" > "$cases/gauss.stdin"
sed '1180s/@betaK/@betaX/' "$cases/shape.stdin" > "$cases/beta.stdin"
sed '1183s/^ //' "$cases/shape.stdin" > "$cases/indent.stdin"
sed '1222s/@rootDiscr/@rootDiscx/' "$cases/shape.stdin" > "$cases/discr.stdin"
sed '967s/^/  -- @base/' "$cases/shape.stdin" > "$cases/duplicate.stdin"
head -n 42 "$cases/shape.stdin" > "$cases/short.stdin"
printf '%0128d\n' 0 > "$cases/long.stdin"
{ cat "$cases/shape.stdin"; printf x; } > "$cases/extra.stdin"

(cd "$src" && "$omega" run --inputs "$cases" --outputs "$results" build.omg)
{
  printf 'case\ttermination\tdetail\n'
  printf '%s\texit\t65\n' base beta discr duplicate
  printf 'exact\treturn\t\n'
  printf '%s\texit\t65\n' extra gauss indent long norm proof rename
  printf 'shape\treturn\t\nshort\texit\t65\n'
} | cmp - "$results/results.tsv"
digest=$(cat "$src/output.sha256")
echo "$digest  $results/exact.stdout" | sha256sum -c -
shape=c0e15fdb9dab49395f534a635e2bae3aee106584604f90804f95c87baa23cd04
echo "$shape  $results/shape.stdout" | sha256sum -c -
test "$digest" != "$shape"
```

The 19,934-byte pinned template and 531-byte sparse control are the
former Python outputs with section separators and a proof slot. The sparse
control passes the structure checks but fails the pinned digest. Check
both stream digests and all termination statuses. The reader requires
complete LF-terminated lines of at most 128 bytes including LF. It rejects
truncated or extra input and an edited irreducibility call. The former
template substitution could silently skip that rename.

The [joint replay](../#reproduce) compiles the five instantiated modules,
checks the exact [conditional endpoint](../Challenge.lean) and compares
their hashes and proof dependencies with [quadratic.json](../../../criterion/reports/quadratic.json).
