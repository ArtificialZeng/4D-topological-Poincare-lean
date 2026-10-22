import GlobalPlumbingTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGlobalPlumbingPasting
/-- EXACT prior frozen raw proposition, including nonempty P. No weakening. -/
def actualGlobalPlumbingPastingTarget : Prop :=
  ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget
end Poincare4D.ActualGlobalPlumbingPasting
