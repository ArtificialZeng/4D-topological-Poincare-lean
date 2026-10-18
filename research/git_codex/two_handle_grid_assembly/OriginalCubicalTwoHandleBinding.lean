import OriginalCubicalTwoHandleRestoration
import TwoHandleFiniteGridAssembly

/-! Complete actual p2 cubical handle lifting. The model-family producer is
constructed by the finite parameter-grid argument; it is not a premise here.
This closes the precise D² × D² contract, not all indices or full B/S2. -/
noncomputable section
set_option autoImplicit false

namespace LashofOriginalCubicalTwoHandleBinding

/-- Full original-front/common-germ cubical extension on the actual two-handle. -/
theorem cubicalIndexTwoHandle :
    LashofOriginalCubicalTwoHandleRestoration.CubicalIndexTwoHandleInput :=
  LashofOriginalCubicalTwoHandleRestoration.cubicalIndexTwoHandle_of_modelFamilyExtension
    LashofTwoHandleGridAssembly.exists_model_family_extension

end LashofOriginalCubicalTwoHandleBinding
