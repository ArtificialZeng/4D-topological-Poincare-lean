import TypeIIRamifiedFirstNormalCore
import TypeIIRamifiedFirstNormalFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: the complete full literal

The frozen full literal is the raw target's proof: every owned helper and every `let` unfold definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedFirstNormal

/-- **The complete full literal.** -/
theorem ramifiedFirstNormalFullLiteral_holds : originalRamifiedFirstNormalInverseFullLiteralTarget :=
  ramifiedFirstNormal_holds

end Poincare4D.ActualTypeIIRamifiedFirstNormal
