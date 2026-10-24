import RoundingNativeCore
import SmoothCreaseTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingNative
open Set Metric Topology
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SmoothCrease (smoothCrease creaseMap)
open ThreeStageSmoothAtlas.Incoming (fSrc)

/-- Actual replacement points remain in the SAME previously chosen native chart. -/
def roundingContainmentTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (eps : ℝ), 0 < eps → ∀ x ∈ readoutRect,
    (0 < ‖(creaseMap (smoothCrease eps) x).1‖ ∧
      ‖(creaseMap (smoothCrease eps) x).1‖ < normalRadius) ∧
    (0 < ‖(creaseMap (smoothCrease eps) x).2‖ ∧
      ‖(creaseMap (smoothCrease eps) x).2‖ < normalRadius) ∧
    creaseMap (smoothCrease eps) x + readoutShift T w ∈
      fSrc T (T.children 1 w).1 (readoutIndex T w hk)

end Poincare4D.ActualC3RoundingNative
#print Poincare4D.ActualC3RoundingNative.roundingContainmentTarget
