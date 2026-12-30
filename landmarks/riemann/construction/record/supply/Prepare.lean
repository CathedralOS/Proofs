import Lean

/-! Prepare the record adapter before the upstream main inequality has been built.
The generator's full output is pinned and checked by the replay. -/
open System

def main (args : List String) : IO Unit := do
  let [source, target] := args
    | throw <| IO.userError "expected the native adapter and a fresh output path"
  let input ← IO.FS.readFile source
  let some input := input.dropPrefix? "import New.Reduction.Data.Existence\nimport New.Reduction.MainInequality\n"
    | throw <| IO.userError "unexpected native imports"
  let [body, _] := input.toString.splitOn "theorem Projection.joint "
    | throw <| IO.userError "expected one joint theorem"
  let path := FilePath.mk target
  if ← path.pathExists then throw <| IO.userError s!"refusing to overwrite {path}"
  IO.FS.writeFile path ("import Supply\nimport PrimeSums\n" ++ body)
