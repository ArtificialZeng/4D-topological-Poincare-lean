import SeamParentImmersion
import SeamChildImmersion
import CorrectedSeamSmoothPieces

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedSeamImmersion
open ActualCorrectedSeamSmoothPiecesNext

/-- Every actual parent piece and the actual child corrected mark have rank3.
No radius, map, target cell or boundary parameter is changed. -/
theorem correctedSeamImmersionTarget_holds : correctedSeamImmersionTarget := by
  intro n parentSign count childSign k
  exact ⟨parent_physical_immersion parentSign k, child_physical_immersion (childSign k)⟩

/-- The independently supplied original quotient representatives and the rank
proof apply to exactly the same frozen physical maps and closed pieces.
This does not assert a smooth atlas across the corners or a Kirby framing. -/
theorem original_corrected_seam_geometry_and_rank :
    correctedSeamSmoothPiecesTarget ∧ correctedSeamImmersionTarget :=
  ⟨ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds,
    correctedSeamImmersionTarget_holds⟩

end Poincare4D.ActualCorrectedSeamImmersion
