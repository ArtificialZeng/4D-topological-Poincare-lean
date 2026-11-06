import TypeIISpatialExit
import TypeIISpatialExitFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-SAME-LIMIT-SPATIAL-EXIT: the complete full literal

The frozen `originalSameLimitSpatialTraceFullLiteralTarget` is `spatialExit_holds`: every predecessor field,
`StageInv`, transition clause and `let` abbreviation unfolds definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISameLimitSpatialExit

/-- **The complete literal** of the same-limit spatial trace and Cantor EXIT. -/
theorem spatialExitFullLiteral_holds : originalSameLimitSpatialTraceFullLiteralTarget := by
  intro T D w e η hη
  exact spatialExit_holds T D w e η hη

end Poincare4D.ActualTypeIISameLimitSpatialExit
