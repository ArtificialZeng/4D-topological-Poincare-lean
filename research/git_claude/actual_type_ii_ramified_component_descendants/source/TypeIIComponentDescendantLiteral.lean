import TypeIIComponentDescendantCore
import TypeIIComponentDescendantFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS: the complete full literal

The frozen full literal is the proof: every owned helper and `let` unfolds definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIComponentDescendant

/-- **The complete literal** of the fixed-first-component descendant trace and native next inverse. -/
theorem componentDescendantFullLiteral_holds : originalRamifiedComponentDescendantTraceFullLiteralTarget :=
  componentDescendant_holds

end Poincare4D.ActualTypeIIComponentDescendant
