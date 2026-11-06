import TypeIIRamifiedChild
import TypeIIRamifiedHatchFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS: the complete full literals

All three frozen full literals are the three proofs: every owned helper and `let` unfolds definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedHatch

/-- **The complete literal** of the full actual phase. -/
theorem ramifiedPhaseFullLiteral_holds : originalRamifiedPhaseFullLiteralTarget := ramifiedPhase_holds

/-- **The complete literal** of the two complete source components. -/
theorem ramifiedHatchComponentFullLiteral_holds : originalRamifiedHatchComponentFullLiteralTarget :=
  ramifiedComponent_holds

/-- **The complete literal** of the unique native child parameter. -/
theorem ramifiedChildParameterFullLiteral_holds : originalRamifiedChildParameterFullLiteralTarget :=
  ramifiedChild_holds

end Poincare4D.ActualTypeIIRamifiedHatch
