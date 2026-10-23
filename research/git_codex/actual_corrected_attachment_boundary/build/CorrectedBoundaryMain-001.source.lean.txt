import CorrectedBoundaryCore
import CorrectedBoundaryRawType

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedAttachmentBoundary
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge

/-- The boundary rim is kept on BOTH actual pieces, and precisely the strict
normal interiors are removed before the original quotient is formed. -/
theorem correctedAttachmentBoundaryTarget_holds : correctedAttachmentBoundaryTarget := by
  intro n sign count childSign
  have hi := injective_correctedChildMark childSign
  have hf := injective_parentMark sign count
  have hC := childMark_mem_kept_iff count childSign
  have hP := parentMark_mem_kept_iff sign count
  exact ⟨MarkedAdjunctionBoundary.isClosed_quotientSet _ _ hi hf _ _ _ hC hP
      (isClosed_keptChildren sign count childSign) (isClosed_keptParent sign count),
    MarkedAdjunctionBoundary.preimage_quotientSet _ _ hi hf _ _ _ hC hP,
    fun a => MarkedAdjunctionBoundary.seam_cell_mem_iff _ _ hi hf _ _ _ hC hP a⟩

theorem correctedAttachmentBoundary_raw : rawTarget := correctedAttachmentBoundaryTarget_holds

#print axioms correctedAttachmentBoundaryTarget_holds
#print axioms correctedAttachmentBoundary_raw
end Poincare4D.ActualCorrectedAttachmentBoundary
