import NativeReachBottomAssembly
import NativeBottomCrossingAdapters
import NativeCrossingRegionCore
import NativeCrossingRegionHitCore
import NativeTubeHighQPositiveRecovery
import NativeBottomAxialMiddleCore
import NativePBallEndpoint
import NativeBottomCarrierCoverFinal
import NativeBottomSupportHit
import NativeQRegionBottomAssembly
import NativeBottomLargeProductReturn
import NativeCancelFromBottom
import NativeReachBottomLeaves
import NativeCancelTopTools
import NativeQSideBottomFinal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomFinal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeReachBottomLeaves NativeCancelModificationTargets

/-- The original bottom-reach Prop with ALL geometric/dynamical leaves
actually discharged, on the original W and supplied same-field flow. -/
theorem nativeReachBottomTarget_holds [T2Space P] :
    nativeReachBottomTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  have Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := NativeTubeHighQPositiveRecovery.nativeTubeHighQPositiveTarget_holds
    (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
  have Hhit : NativeCrossingRegionTargets.nativeCrossingRegionHitTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := NativeCrossingRegionCore.nativeCrossingRegionHitTarget_of_high Hhigh
  have Hanti : NativeCrossingRegionTargets.nativeCrossingLyapunovAntitoneTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := NativeCrossingRegionCore.nativeCrossingLyapunovAntitoneTarget_of_high Hhigh
  have HA : nativeAxialMiddleBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := NativeBottomAxialMiddle.nativeAxialMiddleBottom_of_crossing Hhit Hanti
  have HP : nativePClosedBallBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := NativeReachBottomAssembly.pClosedBallBottom_of_axial_entry
    PBallEndpoint.nativePClosedBallAxialMiddle_holds HA
  have HX : nativeCrossingBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := NativeBottomCrossingAdapters.nativeCrossingBottom_of_firstExit_pBall
    (NativeBottomCrossingAdapters.nativeCrossingFirstExit_of_hit Hhit) HP
  have HQ : nativeQRegionBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := NativeQRegionBottomAssembly.nativeQRegionBottom_of_pball_crossing_large HP HX
    NativeBottomLargeProductReturn.nativeHiFaceLargeProductReturn_holds
  have HK : nativeCarrierBottom (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := NativeReachBottomAssembly.carrierBottom_of_regions
    NativeBottomCarrierCoverFinal.nativeCarrierCover_holds HP HX HQ
  intro p q
  exact NativeReachBottomAssembly.reachBottom_of_carrier
    NativeBottomSupportHit.nativeHitCarrierOrBottom_holds HK (p:=p) (q:=q)

/-- The original upper endpoint follows from the proved original bottom. -/
theorem nativeReachTopTarget_holds [T2Space P] :
    nativeReachTopTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeCancelReachTop.nativeReachTopTarget_of_bottom nativeReachBottomTarget_holds

/-- Unconditional native cancellation-function modification on the SAME
original capped W. No named reach/high-tube/exit hypothesis remains. -/
theorem nativeCancelModificationTarget_holds [T2Space P] :
    nativeCancelModificationTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeCancelFromBottom.nativeCancelModificationTarget_of_bottom nativeReachBottomTarget_holds

#print axioms nativeReachBottomTarget_holds
#print axioms nativeReachTopTarget_holds
#print axioms nativeCancelModificationTarget_holds
#print nativeCancelModificationTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeBottomFinal
