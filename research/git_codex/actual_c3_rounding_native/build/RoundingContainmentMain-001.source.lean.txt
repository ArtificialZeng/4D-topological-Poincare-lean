import RoundingBounds
import SmoothCrease
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingNative
open Set Metric Topology
open GlobalSelfPlumbing (normalRadius)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SmoothCrease (creaseMap smoothCrease)

theorem roundingContainmentTarget_holds : roundingContainmentTarget := by
  intro T w hk eps _ x hx
  have h := crease_norm_bounds (smoothCrease eps) hx (ActualC3SmoothCrease.abs_smoothCrease_le eps _)
  refine ⟨h.1,h.2,?_⟩
  exact leftPortOffSpineTarget_holds T (T.children 1 w).1 (T.children 1 w).2 _
    (norm_pos_iff.mp h.1.1) (norm_pos_iff.mp h.2.1) h.1.2 h.2.2

end Poincare4D.ActualC3RoundingNative
#print axioms Poincare4D.ActualC3RoundingNative.roundingContainmentTarget_holds
