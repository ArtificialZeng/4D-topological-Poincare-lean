import TypeIIHatchComponent
import TypeIIHatchMeridianFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-HATCH-MERIDIAN: the complete full literals

Both frozen full literals are the two proofs: every owned helper and `let` unfolds definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIHatchMeridian

/-- **The complete literal** of the hatch meridian trace, one-step equations and guarded inverse. -/
theorem hatchMeridianFullLiteral_holds : originalHatchMeridianFullLiteralTarget := hatchMeridian_holds

/-- **The complete literal** of the unary two-component theorem. -/
theorem unaryHatchComponentFullLiteral_holds : originalUnaryHatchComponentFullLiteralTarget :=
  unaryHatchComponent_holds

end Poincare4D.ActualTypeIIHatchMeridian
