import Init.Prelude

namespace Example

axiom witness : True
def Tagged (_proof : True) : Prop := True

-- The proof term has no reference to witness. The target does.
theorem typeOnly : Tagged witness := True.intro

opaque evidence : True := witness
theorem viaOpaque : True := evidence
theorem clean : True := True.intro

end Example
