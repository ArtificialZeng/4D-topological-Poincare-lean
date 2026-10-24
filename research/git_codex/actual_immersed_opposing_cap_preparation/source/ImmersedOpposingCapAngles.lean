import ImmersedOpposingCapTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualImmersedOpposingCapPreparation
open ActualTruncatedThirdCoreIncidence ActualThirdCoreTrack
/-- Exact original angle equality, including its Circle parameter. -/
theorem betaPt_eq_neg_crossing (s : Bool) : betaPt s = -(crossingAngles s).2 := by
  apply Subtype.ext
  change ((betaPt s : Circle) : ℂ) = -(((crossingAngles s).2 : Circle) : ℂ)
  have h : -((betaPt s : Circle) : ℂ) = (((crossingAngles s).2 : Circle) : ℂ) := neg_betaPt s
  exact (neg_eq_iff_eq_neg.mp h)
end Poincare4D.ActualImmersedOpposingCapPreparation
#print axioms Poincare4D.ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing
