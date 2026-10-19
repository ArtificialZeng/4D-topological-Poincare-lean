import OriginalCubicalThreeHandleRestoration
import ThreeHandleFiniteGridAssembly

/-! Complete actual p3 cubical handle lifting. The model-family producer is
constructed by the finite parameter-grid argument; it is not a premise here.
This closes the precise D³ × D¹ contract, not all indices or full B/S2. -/
noncomputable section
set_option autoImplicit false

namespace LashofOriginalCubicalThreeHandleBinding

/-- Full original-front/common-germ cubical extension on the actual three-handle. -/
theorem cubicalIndexThreeHandle :
    LashofOriginalCubicalThreeHandleRestoration.CubicalIndexThreeHandleInput :=
  LashofOriginalCubicalThreeHandleRestoration.cubicalIndexThreeHandle_of_modelFamilyExtension
    LashofThreeHandleGridAssembly.exists_model_family_extension

end LashofOriginalCubicalThreeHandleBinding
