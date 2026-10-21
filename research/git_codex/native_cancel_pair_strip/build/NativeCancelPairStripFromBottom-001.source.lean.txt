import NativeCancelPairStripCore
import NativeCancelFromBottom

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripFromBottom
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeCancelModificationTargets NativeCancelPairStripTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

/-- Current best conditional endpoint. LEAD-005 really derives modification
from the named raw bottom-reach Prop; that remaining Prop is still explicit. -/
theorem nativeCancelPairStripTarget_of_bottom
    (HB : nativeReachBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCancelPairStripTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeCancelPairStripCore.nativeCancelPairStripTarget_of_modification
    (NativeCancelFromBottom.nativeCancelModificationTarget_of_bottom HB)

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripFromBottom
