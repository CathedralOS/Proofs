import Lean

open System

def main (args : List String) : IO Unit := do
  let [root, src, out] := args | throw <| IO.userError "Expected DifferentialGeometry source output"
  let modules := (← IO.FS.readFile (FilePath.mk src / "modules.txt")).trimAscii.toString.splitOn "\n"
  unless modules.length == 4 do throw <| IO.userError "Wrong number of modules"
  let mut imports := ["import Fields", "import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse"]
  let mut proofs := ""
  for moduleName in modules, i in [0:4] do
    let lines := (← IO.FS.readFile (FilePath.mk root / (moduleName ++ ".lean"))).splitOn "\n"
    let lines := if i == 0 then lines.take 113 else lines
    proofs := proofs ++ "section\n"
    for line in lines do
      if line.startsWith "public import " then
        if line.startsWith "public import Mathlib." && line != "public import Mathlib.Dynamics.Flow" then
          imports := imports ++ [line.replace "public import " "import "]
      else if line != "module" && line != "public section" then
        proofs := proofs ++ line ++ "\n"
    if i == 1 then proofs := proofs ++ "end\n"
    proofs := proofs ++ "end\n"
  IO.FS.writeFile (FilePath.mk out / "FlowBox.lean")
    (String.intercalate "\n" imports.eraseDups ++ "\n" ++ proofs)
