import OriginalMixedHitApplicationNormalization

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalMixedHitApplication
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


/-- Every analytic feed at the SAME actual original cut. No favorable K,
cap, normal family or input success is chosen here. -/
theorem normalizedMixedHits_for_original_cut
    (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g cap : ℂ → ieSet T (T.children 1 w).1) :
    let := lChartedSpace (ieFamily T (T.children 1 w).1)
    let := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ (_hg : ContMDiff IPlane JFour ∞ g) (_hc : ContMDiff IPlane JFour ∞ cap)
      (aOriginal : ℝ), 0<aOriginal → aOriginal<1 →
    ∀ (r : ℝ), r<(1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) →
    (∀ z : ℂ, 1-aOriginal≤‖z‖ → ‖z‖≤1 →
      ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) →
    ∀ {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
      {U : Set (ieSet T (T.children 1 w).1)}
      (Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)),
    (∀ p : MixedPairs cap g disk (closedBall (0:ℂ) r),
      closedBall p.val.2 (Q.localData p).plumbing.radius⊆interior (closedBall (0:ℂ) r)) →
    (∀ z : ℂ, JFour.IsInteriorPoint (cap z)) → IsOpen U →
    ∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) (ieSet T (T.children 1 w).1) ∞)
      (β : ℂ) (aMark : ℝ),
    NormalizedRealizedWithProtectedFieldEuler cap g (closedBall (0:ℂ) r) P G U c β aMark →
    NormalizedRealizedWithProtectedMixedHits cap g (closedBall (0:ℂ) r) P G U
      c β aMark aOriginal Q := by
  dsimp only
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro hg hc aOriginal ha _ha1 r hr hband P G U Q hfeet hint hU c β aMark hNorm
  have hCK : closedBall (0:ℂ) r ⊆ (OriginalExpandedDisk T w : Set ℂ) :=
    closedBall_subset_closedBall hr.le
  have hband' : ∀ z : ℂ, 1-aOriginal≤‖z‖ → ‖z‖≤1 →
      ∀ y ∈ (OriginalExpandedDisk T w : Set ℂ), cap z≠g y := by
    intro z hz hz1 y hy
    exact hband z hz hz1 ⟨y,hy⟩
  exact normalizedRealizedWithProtectedMixedHits_of_original_inputs cap g hc hg
    (isCompact_closedBall (0:ℂ) r) hU c β aMark aOriginal Q
    (fun z _ => hint z)
    (fun p => ⟨mixed_left_interior_of_band aOriginal ha hCK hband' p,
      mixed_right_interior_of_closed_feet Q hfeet p⟩)
    (protectedSource_clear_of_band aOriginal hCK hband') hNorm

/-- Entire original witness/Ready upgrade on the SAME chosen d0/cap/a and
ALL old normalized choices. No global callbacks are assigned to changed caps. -/
theorem originalMixedHitFromWitnessTarget_holds : originalMixedHitFromWitnessTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hWitness hReady
  have hg : ContMDiff IPlane JFour ∞ g := by
    rcases hWitness with ⟨_,_,_,hg,_⟩
    exact hg
  unfold OriginalProtectedFieldEulerReady at hReady
  unfold OriginalMixedHitReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp
      intro x
    | apply andMapKeepingLeft
      intro hKeep
  intro hTail
  refine ⟨?_,hTail.2⟩
  apply normalizedMixedHits_for_original_cut T hT w g cap hg hcap a ha ha1
  · assumption
  · assumption
  · assumption
  · exact hcapInt
  · exact ActualSupportedTwoStageSDR.SupportedTwoStageSDR.domain_open _
  · exact hTail.1

/-- Original-only completion: the actual prior original producer and actual
Root full continuation are consumed internally, retaining the SAME F and g. -/
theorem originalMixedHitPairTarget_holds : originalMixedHitPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    originalProtectedFieldEulerPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalMixedHitFromWitnessTarget_holds T hT w F g hFull hReady⟩

/-- Strong forget by structural traversal, without reselecting any old witness. -/
theorem originalMixedHitForgetTarget_holds : originalMixedHitForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalMixedHitReady OriginalProtectedFieldEulerReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨normalizedRealizedWithProtectedMixedHits_forget _ _ h.1,h.2⟩

theorem originalMixedHitPairForgetTarget_holds : originalMixedHitPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalMixedHitForgetTarget_holds T hT w g hReady⟩

end Poincare4D.ActualOriginalMixedHitApplication
#print axioms Poincare4D.ActualOriginalMixedHitApplication.normalizedMixedHits_for_original_cut
#print axioms Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitFromWitnessTarget_holds
#print axioms Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairTarget_holds
#print axioms Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitForgetTarget_holds
#print axioms Poincare4D.ActualOriginalMixedHitApplication.originalMixedHitPairForgetTarget_holds
