import NativePBallEndpoint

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

/-- A direct consumer of the original frozen raw leaf, without an alias. -/
theorem exact_frozen_raw_consumer :
    NativeReachBottomLeaves.nativePClosedBallAxialMiddle
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePClosedBallAxialMiddle_holds

/-- The first frozen target has exactly the existing raw proposition. -/
theorem frozen_target_eq_original_raw :
    nativePBallAxialMiddleEndpointTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) =
    NativeReachBottomLeaves.nativePClosedBallAxialMiddle
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := rfl

#print exact_frozen_raw_consumer
#print axioms exact_frozen_raw_consumer
#print nativePClosedBallAxialMiddle_with_stay
end Poincare4D.NativeRelativeCriticalSwap.PBallEndpoint
