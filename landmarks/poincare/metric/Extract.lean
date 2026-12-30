import Lean

/- Materialize only the two pinned fragments used to initialize the flow. -/
open System

def pin := "260d78bde1734eea2c25ed8b015c254d680f481f"

def source (repo : String) (path : String) : IO String :=
  IO.Process.run {cmd := "git", args := #["-C", repo, "show", pin ++ ":DifferentialGeometry/" ++ path ++ ".lean"]}

def lines (src : String) (a b : Nat) : String :=
  String.intercalate "\n" (((src.splitOn "\n").drop (a - 1)).take (b + 1 - a)) ++ "\n"

def main (args : List String) : IO Unit := do
  let [repo, out] := args | throw <| IO.userError "Expected repository and output directory"
  let out : FilePath := out
  let gram ← source repo "Analysis/Calculus/IteratedDerivative/GramBounds"
  let existence ← source repo "Geometry/Metric/Construction/Existence"
  let basic ← source repo "Geometry/Metric/Basic"
  let tangent ← source repo "Geometry/Metric/UnitTangentBundle"
  -- Inline the real inner product from GramBounds.
  let inner := "variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]\n" ++
    lines gram 29 32
  let constructor := (existence.replace
    "public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.GramBounds"
    "public import Mathlib.Analysis.InnerProductSpace.LinearMap").replace
    "namespace DifferentialGeometry\n" ("namespace DifferentialGeometry\n" ++ inner)
  -- Drop the unrelated tensor field lemma and its two dependent imports.
  let seed := lines basic 1 5 ++ lines tangent 3 4 ++ lines basic 6 47 ++
    (lines tangent 10 59).replace " DifferentialGeometry.Geometry.TensorField Set" " Set" ++
    lines tangent 88 369
  IO.FS.writeFile (out / "MetricConstruction.lean") constructor
  IO.FS.writeFile (out / "MetricSeed.lean") seed
