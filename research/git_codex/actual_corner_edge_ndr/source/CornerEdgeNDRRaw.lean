import CornerEdgeNDRMain
import CornerEdgeNDRRawType

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCornerEdgeNDR

theorem actualCornerEdgeNDRRaw_holds : ∀ n (sign : Fin n → Bool),
    Nonempty (RelativeMappingCylinderCollapse.NDRData
      (ActualReembeddingContract.PositiveBoundary sign) (ActualReembeddingContract.edge sign)) :=
  actualCornerEdgeNDRTarget_holds

example : actualCornerEdgeNDRRaw = actualCornerEdgeNDRTarget := rfl
example : actualCornerEdgeNDRRaw := actualCornerEdgeNDRRaw_holds
#print axioms actualCornerEdgeNDRRaw_holds
end Poincare4D.ActualCornerEdgeNDR
