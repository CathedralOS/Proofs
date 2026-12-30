import TensorAction

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def relabel (e : Y ≃ X) : Matrix.unitaryGroup X ℂ →* Matrix.unitaryGroup Y ℂ where
  toFun g := ⟨g.val.submatrix e e, by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    have inv : g.valᴴ * g.val = 1 := g.property.1
    change (g.val.submatrix e e)ᴴ * _ = _
    rw [conjTranspose_submatrix, submatrix_mul_equiv, inv, submatrix_one_equiv]⟩
  map_one' := Subtype.ext (submatrix_one_equiv e)
  map_mul' g h := Subtype.ext (submatrix_mul_equiv g.val h.val e e e).symm

end Inequality.Ramification.Symmetric
end
