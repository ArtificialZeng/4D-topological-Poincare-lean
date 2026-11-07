import TypeIIRefinedSameLimitCore
import TypeIIRefinedSameLimitFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-REFINED-SAME-UNIFORM-LIMIT: the complete full literal

The frozen full literal is the proof: every owned helper, the explicit `Nat.rec` of the accepted first ancestor and
every `let` unfold definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRefinedSameLimit

/-- **The complete literal** of the refined same uniform limit. -/
theorem refinedSameLimitFullLiteral_holds : originalRefinedSameUniformLimitFullLiteralTarget :=
  refinedSameLimit_holds

end Poincare4D.ActualTypeIIRefinedSameLimit
