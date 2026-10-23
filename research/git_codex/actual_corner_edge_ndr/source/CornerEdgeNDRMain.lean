import ClosedCollarNDR

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCornerEdgeNDR
open ActualReembeddingContract RelativeMappingCylinderCollapse

/-- NDR data constructed from the original finite signed block's whole outer corner collar. -/
def actualEdgeNDR (n : ℕ) (sign : Fin n → Bool) :
    NDRData (PositiveBoundary sign) (edge sign) :=
  (edgeCollar_zero_range sign) ▸ ndrOfClosedCollar (edgeCollar sign)
    (isClosedEmbedding_edgeCollar sign) (isOpen_edgeCollar_initial sign)

theorem actualCornerEdgeNDRTarget_holds : actualCornerEdgeNDRTarget :=
  fun n sign=>⟨actualEdgeNDR n sign⟩

#print axioms actualCornerEdgeNDRTarget_holds
end Poincare4D.ActualCornerEdgeNDR
