import Allowance
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Adic.Ratios
open New Finset

-- Supply the single-lift estimates for the actual scales used in RatioEstimates.
def Lifts.ofCompression {P : Parameters} {fields : Construction.Fields}
    (D : @Data P fields) (large : 45 ≤ D.logB) {s t : ℕ} {W : System s t}
    {f : Family t} {a : Pairing f} (base : f.Twist) (det : ℕ → f.Twist → ℂ)
    (chain : Chain a (quotients D.m) (5 * D.r) D.x₁)
    (factor : ∀ ξ, (Covolume.metric W).det / (a.form ξ).det =
      (chain.scalar ξ)⁻¹ ^ t * ∏ j ∈ Icc 1 D.m, det j base / det j ξ)
    (direction : ℝ) (main : W.main = D.m * remaining D * direction)
    (compression : ∀ j ∈ Icc 1 D.m, Compression a base (det j) (growth D) D.r
      (allowance D) (10 * D.m * D.x₁ + remaining D * (6 * allowance D - direction))) :
    Lifts W a D.m (5 * D.r) D.x₁ (D.f * D.a * D.logB ^ 4) where
  base := base
  det := det
  chain := chain
  factor := factor
  single j hj := by
    apply increase ((compression j hj).height (Nat.cast_nonneg _))
    rw [main]
    exact mul_le_mul_of_nonneg_left (costs D large direction) (Nat.cast_nonneg _)

-- With a zero comparison constant the determinant identity alone is insufficient.
example : ∃ z₀ z δ₀ δ ρ : ℂ, ρ ≠ 0 ∧ z * δ = z₀ * δ₀ * ρ ^ 1 ∧
    z₀ / z ≠ δ / δ₀ * ρ⁻¹ ^ 1 := by
  exact ⟨1, 1, 0, 0, 1, by norm_num⟩

open Lean in
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Transported.cancel, ``cancelCompression, ``Compression.height,
      ``costs, ``Lifts.ofCompression] do
    let used ← collectAxioms name
    unless used.all permitted.contains do
      throwError "Unexpected axioms for {name} in {used}"
    logInfo m!"{name} uses {used}"
  for (name, required) in [(``cancelCompression, ``Transported.cancel),
      (``Compression.height, ``cancelCompression), (``Lifts.ofCompression, ``Compression.height),
      (``Lifts.ofCompression, ``costs)] do
    let some proof := (← getConstInfo name).value? (allowOpaque := true) | throwError "No proof for {name}"
    let mut refs := proof.getUsedConstants
    -- Lean may extract a proof-valued structure field as a private theorem.
    for helper in refs do
      if name.isPrefixOf helper then
        if let some body := (← getConstInfo helper).value? (allowOpaque := true) then
          refs := refs ++ body.getUsedConstants
    unless refs.contains required do
      throwError "Missing reference to {required} from {name} in {refs}"

end Inequality.Adic.Ratios
end
