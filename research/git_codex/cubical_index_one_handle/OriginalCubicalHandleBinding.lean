import OriginalCubicalHandleRestoration
import FiniteGridHandleAssembly

/-!
# Actual original-source cubical index-one handle binding

The real finite-grid model-family producer discharges the explicit premise of
original-source restoration. The conclusion is the unchanged flat contract.
Author-level closure does not constitute reciprocal/root acceptance, full
arbitrary-manifold Lashof B, smoothing, or Poincare completion.
-/

namespace LashofOriginalCubicalHandleBinding

theorem cubicalIndexOneHandle : LashofHandleContract.CubicalIndexOneHandleInput :=
  LashofOriginalCubicalHandleRestoration.cubicalIndexOneHandle_of_modelFamilyExtension
    LashofFiniteGridAssembly.exists_model_family_extension

end LashofOriginalCubicalHandleBinding
