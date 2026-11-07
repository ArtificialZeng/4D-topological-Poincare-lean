import TypeIISecondPortCore
import TypeIISecondPortFullLiteralTarget

/-!
# CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS: the two complete full literals

Each frozen full literal is its entry's proof: every owned helper and every `let` unfold definitionally.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISecondPort

/-- **The complete literal of Entry A.** -/
theorem secondPortBudgetFullLiteral_holds : originalSecondPortComponentsBudgetFullLiteralTarget :=
  secondPortBudget_holds

/-- **The complete literal of Entry B.** -/
theorem secondPortFullLiteral_holds : originalSecondPortComponentsFullLiteralTarget :=
  secondPort_holds

end Poincare4D.ActualTypeIISecondPort
