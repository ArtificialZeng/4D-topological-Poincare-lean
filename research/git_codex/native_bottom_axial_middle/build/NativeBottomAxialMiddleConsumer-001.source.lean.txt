import NativeBottomAxialMiddleCore

/-! Frozen LEAD-015 consumer: this is definitionally the existing raw leaf,
not a weakened or newly conditioned target. CancelFlow:2127–2160. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomAxialMiddle
open ProperCobordism NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

theorem exact_frozen_raw_consumer
    (Hhit : NativeCrossingRegionTargets.nativeCrossingRegionHitTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    (Hanti : NativeCrossingRegionTargets.nativeCrossingLyapunovAntitoneTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    NativeReachBottomLeaves.nativeAxialMiddleBottom
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativeAxialMiddleBottom_of_crossing Hhit Hanti

/-- The local target is exactly the existing original raw leaf. -/
theorem frozen_target_eq_original_raw :
    nativeAxialMiddleBottomTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) =
    NativeReachBottomLeaves.nativeAxialMiddleBottom
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := rfl

#print exact_frozen_raw_consumer
#print axioms exact_frozen_raw_consumer
end Poincare4D.NativeRelativeCriticalSwap.NativeBottomAxialMiddle
