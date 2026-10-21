import NativeCancelPairStripCore
import NativeBottomFinal

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripFinal
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeCancelPairStripTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

/-- The exact frozen LEAD-013 raw Target, now using the real same-W
modification theorem. No reach or modification Prop remains an input. -/
theorem nativeCancelPairStripTarget_holds :
    nativeCancelPairStripTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeCancelPairStripCore.nativeCancelPairStripTarget_of_modification
    NativeBottomFinal.nativeCancelModificationTarget_holds

end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPairStripFinal
