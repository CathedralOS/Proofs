import Lean

open System

def rows (src : String) (first last : Nat) : String :=
  String.intercalate "\n" (((src.splitOn "\n").drop (first - 1)).take (last - first + 1)) ++ "\n"

def replaceOnce (text old new : String) : IO String := do
  unless (text.splitOn old).length = 2 do
    throw <| IO.userError s!"Expected one occurrence of {old}"
  return text.replace old new

def body (src : String) : String :=
  String.intercalate "\n" <| (src.splitOn "\n").filter fun s =>
    !["module", "public section", "@[expose] public section"].contains s &&
      !s.startsWith "import " && !s.startsWith "public import "

-- Build the reusable dependency bundles. The first parameterized inverse
-- lemma is enough, so the proof for manifolds with boundary is unnecessary.
def headers (src : String) : List String :=
  (src.splitOn "\n").filterMap fun line => do
    let some name := (line.replace "public import " "import ").dropPrefix? "import " | none
    let name := name.toString
    guard (name.startsWith "Mathlib." ||
      ["DifferentialGeometry.Analysis.Calculus.Cutoff.Basic",
       "DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness",
       "DifferentialGeometry.Analysis.ODE.Flow.Planar.SmoothGlobalFlow"].contains name)
    let mapped := (name.replace "Mathlib.Dynamics.Flow" "SquareSource.Dynamics.Flow").replace
      "Mathlib.Analysis.Complex.CoveringMap" "SquareSource.Analysis.Complex.CoveringMap"
    return "import " ++ mapped

def bundle (src : Array String) (first last : Nat) (collect : Bool := false) : String := Id.run do
  let mut imports := []
  let mut proofs := ""
  for index in [first:last+1] do
    let s := src[index]!
    if collect then imports := imports ++ headers s
    let part := match index with
      | 15 => rows s 1 61
      | 24 => rows s 150 210
      | _ => s
    let closing := if [1, 5, 6, 14, 24, 25, 26, 27].contains index then "" else "\nend\n"
    proofs := proofs ++ "section\n" ++ body part ++ closing ++ "\nend\n"
  return (if collect then String.intercalate "\n" imports.eraseDups.mergeSort ++ "\n" else "") ++ proofs

def squareFlow (src : Array String) : IO String := do
  let statement := rows src[29]! 18 35
  let statement ← replaceOnce statement "    (f : Diffeomorph" "  ∀ (f : Diffeomorph"
  let statement ← replaceOnce statement "• (1 : ℂ)) :\n" "• (1 : ℂ)),\n"
  let statement ← replaceOnce statement " := by\n" "\n"
  let header := "import Fields\nimport Extension\nimport Mathlib.Topology.MetricSpace.Bounded\n" ++
    "section\nopen Set\nopen scoped ContDiff Manifold\ndef Poincare.SquareFlow : Prop :=\n" ++
    statement.replace "(h" "(_h" ++ "end\n"
  let mut proof := (bundle src 11 12).replace "\nend\n\nend\n" "\nend\nend\n"
  for name in ["exists_relative_square_isotopy", "exists_compactly_supported_planar_isotopy"] do
    proof ← replaceOnce proof ("theorem " ++ name ++ "\n")
      ("theorem " ++ name ++ "\n    (restore : Poincare.SquareFlow)\n")
  proof ← replaceOnce proof "apply exists_relative_isotopy_of_square_flow f" "apply restore f"
  proof ← replaceOnce proof "exists_relative_square_isotopy g" "exists_relative_square_isotopy restore g"
  return header ++ proof

-- Add the escape argument only to declarations depending on it. All uses
-- of the right-edge crossing and its reflected left-edge version inherit it.
def route (src : String) : IO String := do
  let mut text := src
  for name in ["exists_pos_rightEdge_crossing", "exists_neg_leftEdge_crossing",
      "exists_leftEdge_flow_coordinates", "exists_smooth_leftEdge_coordinates",
      "exists_smooth_square_exitTime", "mem_square_iff_time_mem_Icc", "bijOn_leftEdge_flow_strip",
      "exists_smooth_inverse_leftEdgeSquareMap", "exists_smooth_inverse_rightEdgeExitMap",
      "exists_boundary_fixed_square_reconstruction", "exists_relative_isotopy_of_square_flow"] do
    text := text.replace name (name ++ " escape")
    if text.contains ("theorem " ++ name) then
      text ← replaceOnce text ("theorem " ++ name ++ " escape\n")
        ("theorem " ++ name ++ "\n    (escape : Poincare.Escape)\n")
  return text

def main (args : List String) : IO Unit := do
  let [dir, source, out] := args | throw <| IO.userError "Expected DifferentialGeometry sources output"
  let source := FilePath.mk source
  let out := FilePath.mk out
  let units := (← IO.FS.readFile (source / "modules.txt")).trimAscii.toString.splitOn "\n"
  unless units.length == 29 do throw <| IO.userError "Wrong source count"
  let mut src := #[""]
  for unit in units do src := src.push (← IO.FS.readFile (FilePath.mk dir / (unit ++ ".lean")))
  IO.FS.createDirAll out
  -- Keep the chain rule abstract until the last step. Unfolding the
  -- transition primitive while comparing derivatives is prohibitively costly.
  let window ← IO.FS.readFile (source / "Window.lean")
  let interpolation ← replaceOnce src[17]! (rows src[17]! 62 74)
    (window ++ "\n" ++ rows src[17]! 62 68 ++
      "  exact two_windows transitionPrimitive Real.smoothTransition hprim ε (1 - 2 * ε) ε x hε\n")
  src := src.set! 17 interpolation
  IO.FS.writeFile (out / "Fields.lean") (bundle src 1 10 true)
  IO.FS.writeFile (out / "Core.lean") ((← squareFlow src) ++ (← IO.FS.readFile (source / "Core.lean")))
  IO.FS.writeFile (out / "Boxes.lean")
    ("import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse\n" ++
     "import CollarSource.Topology.Manifold.CompactModel\n" ++ bundle src 13 20 true)
  let cross ← replaceOnce (bundle src 21 27) (rows src[24]! 186 187)
    "    obtain ⟨t, ht, hout⟩ := escape φ hv hnz hderiv hfixed z hzre ⟨hzero, hone⟩\n"
  IO.FS.writeFile (out / "Crossing.lean")
    ((← IO.FS.readFile (source / "Escape.lean")) ++ (← route cross))
  IO.FS.writeFile (out / "Square.lean")
    ("import Core\nimport Crossing\n" ++ (← route (bundle src 28 29)) ++
      (← IO.FS.readFile (source / "Endpoint.lean")))
