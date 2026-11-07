import TypeIIRefinedDepthOneRelevelCore
import TypeIIRefinedDepthOneRelevelFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: the complete full literal

The frozen full literal is the proof: `StageInv`, every owned helper and every `let` unfold definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedRelevel

/-- **The complete literal** of the refined depth-one relevel. -/
theorem refinedRelevelFullLiteral_holds : originalRefinedDepthOneRelevelFullLiteralTarget := refinedRelevel_holds

end Poincare4D.ActualTypeIIRefinedRelevel
