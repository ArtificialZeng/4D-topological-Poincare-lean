import ActualEnlargedTailRelativeCollapse

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeCollapseTerminal
/-- Acceptance alias of the literal time-one retraction, not a new theorem. -/
abbrev actualRetraction := @Poincare4D.ActualHalfhandleAdjunction.relativeRetraction
/-- Acceptance alias of the actual jointly continuous map, not a model replacement. -/
abbrev actualHomotopy := @Poincare4D.ActualHalfhandleAdjunction.actualCollapse
end Poincare4D.ActualRelativeCollapseTerminal
#print axioms Poincare4D.ActualHalfhandleAdjunction.actualCollapse_core_fixed
#print axioms Poincare4D.ActualHalfhandleAdjunction.actualCollapse_finish
#print axioms Poincare4D.ActualHalfhandleAdjunction.relativeRetraction_core
