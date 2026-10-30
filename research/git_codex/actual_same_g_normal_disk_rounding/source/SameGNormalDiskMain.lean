import SameGNormalDiskCore
import NormalDiskRoundMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGNormalDiskRounding
open ActualContinuousNormalDiskRounding

/-- Successful generic rounding is actually supplied; continuity/invertibility
and whole physical embedding follow from the SAME actual overlap/G/tube. -/
theorem sameGNormalDiskRoundingTarget_holds : sameGNormalDiskRoundingTarget :=
  sameGNormalDiskRounding_of_rounding continuousNormalDiskRoundingTarget_holds

end Poincare4D.ActualSameGNormalDiskRounding
#print axioms Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRoundingTarget_holds
