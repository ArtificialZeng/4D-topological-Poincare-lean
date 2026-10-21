import NativeReachBottomLeaves

/-! Frozen LEAD-015 consumer: this is definitionally the existing raw leaf,
not a weakened or newly conditioned target. CancelFlow:2127–2160. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PBallEndpoint
open ProperCobordism NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

def nativePBallAxialMiddleEndpointTarget : Prop :=
  NativeReachBottomLeaves.nativePClosedBallAxialMiddle
    (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)

#print nativePBallAxialMiddleEndpointTarget
#print NativeReachBottomLeaves.nativePClosedBallAxialMiddle
end Poincare4D.NativeRelativeCriticalSwap.PBallEndpoint
