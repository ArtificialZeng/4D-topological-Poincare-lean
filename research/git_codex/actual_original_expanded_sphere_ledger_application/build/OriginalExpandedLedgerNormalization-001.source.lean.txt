import OriginalExpandedLedgerTarget
import OriginalExpandedLedgerFamily

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalExpandedSphereLedgerApplication
open ActualOriginalCanonicalBoundaryJet ActualMarkedComparisonPhysicalRoom
open ActualOriginalBoundaryNonlinearAssembly ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualOriginalMarkedBoundarySolidTorus ActualOriginalMarkedBoundaryIsolation
open ActualOriginalBoundaryIsolationAssembly ActualOriginalMarkedBoundaryPlacement
open ActualOriginalBoundaryPlacementAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalSameCapBoundaryFrame
open ActualOriginalSupportedWholeImageSDR ActualSupportedTwoStageSDR
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility ActualRealizedPlumbingCut ActualPlumbingCutPresentation
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualSupportedInnerEndpointCollars
open ActualOriginalFiniteSupportedKIsotopy ActualSupportedEndpointMatchingWindows
open ActualFootProductIsotopy ActualOriginalSupportedEndpointCollars
open ActualOriginalInteriorSelfPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour ICoord)


open ManifoldRelativeImmersion (RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)

open ActualNativeCellCollapse
open ActualNativeNormalLinearization
open ActualCanonicalPatchRebuild
open ActualCanonicalResidualTubes
open ActualOriginalSourceGraph
open ActualOriginalPatchGluing
open ActualOriginalOpenNeighborhood
open ActualOriginalTubeWindows
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)


open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

open ActualOriginalBoundarySelfCleaning
open ActualOriginalFiniteSelfPlumbing
open ActualOriginalOpposingCleanRadius
open ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalCutMixedSource
open ActualOriginalJointPlumbing
open ActualOriginalJointWholeSource
open ActualOriginalJointResidual
open ActualOriginalResidualBoundary
open ActualOriginalResidualNormalTubes
open ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition
open ActualOriginalPlumbingNormalLoop
open ActualOriginalFootProduct ActualOriginalFootCell ActualOriginalAttachingCollar ActualOriginalFiniteCollars ActualOriginalOpenWindows

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualOriginalSameCapCanonicalRealization
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar
open ActualOriginalProtectedAmbientCollar ActualProtectedMarkedWholeCut
open ActualOriginalProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge

open ActualSameGProtectedNormalField ActualSameGProtectedAmbientCollar
open ActualSameGGlobalPushOff ActualRoundMarkerPullback ActualOriginalProtectedRoundMarkedWholeCut

open ActualFrameFromThickening ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ActualTriangularPlumbingIsotopy ActualDoublePointPlumbing

open ActualOriginalProtectedFieldEuler ActualSameGMixedHitContinuation

open ActualOriginalMixedHitApplication ActualMaskedTwoCapSphere ActualTwoCapCompressionSphere
open ActualIncomingJointCollar ActualRoundedCompressionProfiles

open ActualOriginalMaskedSphereApplication ActualExpandedSphereResidualLedger
open ActualCompressionCapPairing (lowerCore upperCore)
open ActualFixedSheetTransverseStep (SphereModel)
/-- Preserve the ENTIRE original normalization epsilon/N/Z/Gprime tuple;
only its last selected family is strengthened on that SAME Gprime/chi/e. -/
theorem normalizedRealizedWithExpandedLedger_of_original_inputs
    (cap g : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (hrank : ∀ z∈disk,Injective (mfderiv IPlane JFour cap z))
    (hg : ContMDiff IPlane JFour ∞ g)
    {r R : ℝ} (hr : 0<r) (hrR : r<R)
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (u β : Circle) (a ao : ℝ) (hao : 0<ao) (hao1 : ao<1)
    (y0 : closedBall (0:ℂ) R)
    (hi : OriginalSingleTorusIncidence c u β
      (fun y : closedBall (0:ℂ) R=>g (y:ℂ)) y0)
    (hcol : ∀ z : ℂ,|‖z‖-1|<ao/2 → cap z=c (z,(β:ℂ)))
    (hsrc : NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2)⊆c.source)
    (hstrict : ∀ z∈sourceDisk,∀ y∈closedBall (0:ℂ) R,cap z=g y → ‖y‖<r)
    (Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r))
    (hNorm : NormalizedRealizedWithProtectedSpheres cap g (closedBall (0:ℂ) r)
      P G U c (β:ℂ) a ao Q) :
    NormalizedRealizedWithExpandedLedger cap g r R P G U c (β:ℂ) a ao Q y0 := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,hE,hFamily⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,hE,?_⟩
  exact protectedExpandedSphereFamily_of_original_inputs cap g hc hrank hg hr hrR Q
    ao hao hao1 c u β y0 hi hcol hsrc hstrict hFamily

/-- Exact structural forget; no old normalization, field, frame, source,
cut, marked chart, mask or mixed-label choice is reselected. -/
theorem normalizedRealizedWithExpandedLedger_forget
    (cap g : ℂ → X) {r R : ℝ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {β : ℂ} {a ao : ℝ}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {y0 : closedBall (0:ℂ) R} :
    NormalizedRealizedWithExpandedLedger cap g r R P G U c β a ao Q y0 →
      NormalizedRealizedWithProtectedSpheres cap g (closedBall (0:ℂ) r)
        P G U c β a ao Q := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,hE,hFamily⟩
  exact ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,hE,
    protectedExpandedSphereFamily_forget cap g hFamily⟩

end Poincare4D.ActualOriginalExpandedSphereLedgerApplication
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.normalizedRealizedWithExpandedLedger_of_original_inputs
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.normalizedRealizedWithExpandedLedger_forget
