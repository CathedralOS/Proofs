import Lean

/- Assemble three local modules with explicit continuity and
   threading the planar isotopy argument through its seven callers. -/
open System

def rows (src : String) (start stop : Nat) : String :=
  String.intercalate "\n" (((src.splitOn "\n").drop (start - 1)).take (stop - start + 1)) ++ "\n"

def replaceOnce (text old new : String) : IO String := do
  unless (text.splitOn old).length = 2 do
    throw <| IO.userError s!"Expected one occurrence of {old}"
  return text.replace old new

def body (src : String) : String :=
  String.intercalate "\n" <| (src.splitOn "\n").filter fun s =>
    !["module", "public section", "@[expose] public section"].contains s &&
      !s.startsWith "import " && !s.startsWith "public import "

def externalModules (src : String) : List String :=
  (src.splitOn "\n").filterMap fun line => do
    let some name := (line.replace "public import " "import ").dropPrefix? "import " | none
    let name := name.toString
    guard (name.startsWith "Mathlib." || ["GlobalSliceSmoothness", "ConstantOutsideCompactFlow",
      "IdentityTangentGerm", "CompactFlowGerm", "ChartSupportedExtension",
      "Diffeomorph.Restriction"].any fun suffix => name.endsWith ("." ++ suffix))
    guard (name != "Mathlib.LinearAlgebra.Complex.Determinant")
    return "import " ++ name

def batch (root : FilePath) (units : List String) (product : Bool) : IO String := do
  let mut imports := []
  let mut proofs := ""
  for unit in units do
    let src ← IO.FS.readFile (root / (unit ++ ".lean"))
    -- Avoid elaboration timeout in the exponential flow by spelling out continuity.
    let src ← if unit.endsWith "/PositivePlanarGerm" then
        replaceOnce src (rows src 28 29) (rows src 28 28 ++
          "  have hΓ : Continuous Γ := by\n" ++
          "    have h : Continuous (fun q : ℂ × ℝ => (q.2 : ℂ) * Complex.log a) :=\n" ++
          "      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_const\n" ++
          "    exact h.cexp.mul continuous_fst\n")
      else pure src
    imports := imports ++ externalModules src
    -- Only the two-dimensional determinant formula is used. The first part
    -- of JacobianSign has already been checked in Derivatives.
    let part := if unit.endsWith "/ComplexDeterminant" then
        rows src 45 52 ++ rows src 78 78
      else if unit.endsWith "/JacobianSign" then rows src 122 275
      else if unit.endsWith "/Radial" then body (rows src 1 87)
      else body src ++ (if product then "" else "\nend\n")
    proofs := proofs ++ "section\n" ++ part ++ "\nend\n"
  let header := if product then "" else
    "import Derivatives\nimport CollarSource.Topology.Manifold.SphereDirection\n"
  return header ++ String.intercalate "\n" imports.eraseDups.mergeSort ++ "\n" ++ proofs

def planar (src : String) : IO String := do
  let sig := rows src 15 21
  let sig ← replaceOnce sig "(f : Diffeomorph" "∀ (f : Diffeomorph"
  let sig ← replaceOnce sig "(hf : HasCompactSupport (fun z ↦ f z - z)) :"
    "(_hf : HasCompactSupport (fun z ↦ f z - z)),"
  let sig ← replaceOnce sig " := by\n" "\n"
  return "section\nopen Set\nopen scoped ContDiff Manifold\ndef Poincare.Planar : Prop :=\n" ++
    sig ++ "end\n"

def route (src : String) (names : List String) : IO String := do
  let mut result := src
  for name in names do
    result ← replaceOnce result ("theorem " ++ name ++ "\n")
      ("theorem " ++ name ++ "\n    (plane : Poincare.Planar)\n")
    -- A call has a trailing space, whereas a declaration ends at the newline.
    let count := (result.splitOn (name ++ " ")).length - 1
    let expected := if name == "exists_norm_preserving_extension_of_positive_radial_derivative" then 2
      else if name == "exists_norm_preserving_diffeomorph_extension_sphere_collar" then 0 else 1
    unless count == expected do
      throw <| IO.userError s!"Unexpected call count {count} for {name}"
    result := result.replace (name ++ " ") (name ++ " plane ")
  return result

def main (args : List String) : IO Unit := do
  let [dir, source, out] := args | throw <| IO.userError "Expected DifferentialGeometry sources output"
  let root := FilePath.mk dir
  let source := FilePath.mk source
  let out := FilePath.mk out
  let units := (← IO.FS.readFile (source / "modules.txt")).trimAscii.toString.splitOn "\n"
  unless units.length == 21 do throw <| IO.userError "Wrong source count"
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "Product.lean") (← batch root (units.take 3) true)
  IO.FS.writeFile (out / "Charts.lean") (← batch root ((units.drop 3).take 16) false)
  let statement ← planar (← IO.FS.readFile (root / "Topology/Manifold/CompactPlanarIsotopy.lean"))
  let orientation := body (← IO.FS.readFile (root / (units[19]! ++ ".lean")))
  let extension ← IO.FS.readFile (root / (units[20]! ++ ".lean"))
  -- Stop at the collar theorem. The final boundary-only corollary is unnecessary.
  let src := "section\n" ++ orientation ++ "\nend\nend\nsection\n" ++
    body (rows extension 1 102 ++ rows extension 111 115) ++ "\nend\n"
  let src ← replaceOnce src "exists_compactly_supported_planar_isotopy g hgsupport" "plane g hgsupport"
  let src ← route src ["exists_isotopy_of_support_in_planar_chart",
    "exists_sphere_isotopy_of_identity_near_point",
    "exists_sphere_isotopy_of_positive_fixed_point_chart",
    "exists_sphere_isotopy_of_positive_chart_derivative",
    "sphere_isotopy_iff_positive_radial_derivative",
    "exists_norm_preserving_extension_of_positive_radial_derivative",
    "exists_norm_preserving_diffeomorph_extension_sphere_collar"]
  let checks ← IO.FS.readFile (source / "Endpoint.lean")
  IO.FS.writeFile (out / "Extension.lean")
    ("import Product\nimport Charts\nimport WidthEndpoints\n\n" ++ statement ++ src ++ checks)
