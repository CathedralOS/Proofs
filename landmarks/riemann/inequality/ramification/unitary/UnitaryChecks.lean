import FromUnitary
import PrincipalChecks

namespace Inequality.Ramification
open Lean Quadratic.Level.Finite

run_cmd do
  let steps := #[``UnitaryInputs.adelic, ``Criterion.fromAdeles, ``Definite.standard, ``Definite.group,
    ``Definite.includePoints, ``Definite.identify, ``Definite.injective, ``Definite.embed_injective,
    ``Definite.supported, ``Definite.scalar_mem, ``Definite.definite, ``Definite.changeRing,
    ``Definite.unitaryMap, ``Definite.norm_map, ``star_embed, ``star_insert, ``adelicStar,
    ``Levels.realization, ``Levels.values, ``Levels.norm_formula, ``Levels.mass_of_class,
    ``Reduction.mass_shift, ``Reduction.norm_preserved]
  let baseline ← IO.ofExcept <| Json.parse (include_str "adelic.json")
  PrincipalChecks.check ``Criterion.fromAdeles ``Projection.AdelicEstimates
    ``Criterion.fromUnitary ``Projection.UnitaryEstimates ``Projection.unitaryCost
    steps #[``Transported.norm_image] baseline "unitary.json"
  for name in [``Definite.strict, ``Levels.norm_independent] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"

end Inequality.Ramification
