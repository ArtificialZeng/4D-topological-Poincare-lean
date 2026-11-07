import TypeIIRefinedAllDepthCore
import TypeIIRefinedAllDepthFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-REFINED-ALL-DEPTH-CONTINUATION: the complete full literal

The frozen full literal is the proof: `StageInv`, every owned helper, the explicit `Nat.rec` and every `let` unfold
definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedAllDepth

/-- **The complete literal** of the refined all-depth continuation. -/
theorem refinedAllDepthFullLiteral_holds : originalRefinedAllDepthContinuationFullLiteralTarget :=
  refinedAllDepth_holds

end Poincare4D.ActualTypeIIRefinedAllDepth
