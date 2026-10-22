import PlumbingPastingTarget

namespace Poincare4D.ActualGlobalPlumbingPasting
/-- Continuation freezes the identical OLD FULL raw target, without extra inputs. -/
def actualAssembledPlumbingTarget : Prop :=
  ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget
end Poincare4D.ActualGlobalPlumbingPasting
