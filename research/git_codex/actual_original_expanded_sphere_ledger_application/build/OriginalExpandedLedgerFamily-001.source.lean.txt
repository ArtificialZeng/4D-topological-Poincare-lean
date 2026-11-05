import OriginalExpandedLedgerFamilyTarget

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
/-- The old mask/V/eta/e and complete sphere family are retained verbatim.
The real expanded-source producer supplies sigma BEFORE all caller profiles,
and the SAME old a/b then supplies both the fixed sphere and entire ledger. -/
theorem protectedExpandedSphereFamily_of_original_inputs
    (cap g : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (hrank : ∀ z∈disk,Injective (mfderiv IPlane JFour cap z))
    (hg : ContMDiff IPlane JFour ∞ g)
    {r R : ℝ} (hr : 0<r) (hrR : r<R)
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    (Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r))
    (ao : ℝ) (hao : 0<ao) (hao1 : ao<1) {U : Set X}
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (u β : Circle) (y0 : closedBall (0:ℂ) R)
    (hi : OriginalSingleTorusIncidence c u β
      (fun y : closedBall (0:ℂ) R=>g (y:ℂ)) y0)
    (hcol : ∀ z : ℂ,|‖z‖-1|<ao/2 → cap z=c (z,(β:ℂ)))
    (hsrc : NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2)⊆c.source)
    (hstrict : ∀ z∈sourceDisk,∀ y∈closedBall (0:ℂ) R,cap z=g y → ‖y‖<r)
    (hOld : protectedMixedHitSphereFamilyProperty cap g (closedBall (0:ℂ) r)
      P G Q ao U c (β:ℂ)) :
    protectedExpandedSphereFamilyProperty cap g r R P G Q ao U y0 c (β:ℂ) := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    eta0,heta0,hetabound,hjoint,e,hold,hSphere⟩ := hOld caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    eta0,heta0,hetabound,hjoint,e,hold,hSphere,?_⟩
  intro βCircle hβ
  have hβCircle : βCircle=β := Subtype.ext hβ
  subst βCircle
  have hfinite : (univ : Set (cutIndex cap g r)).Finite := by
    let : Fintype (cutIndex cap g r) := Q.finite_pairs.fintype
    exact Set.finite_univ
  have hsupp : tsupport χ⊆G.Omega \ protectedSource ao :=
    fun _ hz=>⟨(hsupport hz).1.2,(hsupport hz).2⟩
  have hRchart : 0<TorusNeighborhood.collarWidth/2 := by
    norm_num [TorusNeighborhood.collarWidth]
  obtain ⟨sigma,hsigma,hLedger⟩ :=
    actual_expanded_sphere_residual_ledger X cap g hc hrank hg.continuous P G
      r R hr hrR Q hfinite χ hχ hrange ao eta0 hao hao1 heta0
      (lt_min_iff.mp hetabound).2 hsupp e hold.2.1
      (fun v j=>(hold.2.2.1 v j).1) hold.2.2.2.1 hstrict
      c (TorusNeighborhood.collarWidth/2) hRchart hsrc u β y0 hi hcol
  refine ⟨sigma,hsigma,?_⟩
  intro κ hκ hκsigma hκbounds hsmall δ hδ hδquarter
  have hδpi : δ<Real.pi := by linarith [Real.pi_pos]
  obtain ⟨a,b,hprofiles,hleft,hright,hcont,hzeroS,hall⟩ :=
    hSphere β rfl κ hκ hκbounds hsmall δ hδ hδpi
  refine ⟨a,b,⟨hprofiles,hleft,hright,hcont,hzeroS,hall⟩,?_⟩
  exact hLedger κ δ a b hκ hκsigma (lt_min_iff.mp hκbounds).2
    (lt_min_iff.mp hκbounds).1 hsmall hδ hδquarter hprofiles hleft hright

/-- Exact forget: remove only the expanded-ledger right conjunction, keeping
all existing choices, the original e ledger and its whole old sphere family. -/
theorem protectedExpandedSphereFamily_forget
    (cap g : ℂ → X) {r R : ℝ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk (closedBall (0:ℂ) r)}
    {ao : ℝ} {U : Set X} {y0 : closedBall (0:ℂ) R}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {βMark : ℂ} :
    protectedExpandedSphereFamilyProperty cap g r R P G Q ao U y0 c βMark →
      protectedMixedHitSphereFamilyProperty cap g (closedBall (0:ℂ) r)
        P G Q ao U c βMark := by
  intro h caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    eta0,heta0,hetabound,hjoint,e,hold,hSphere,_hLedger⟩ := h caller hcaller
  exact ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    eta0,heta0,hetabound,hjoint,e,hold,hSphere⟩

end Poincare4D.ActualOriginalExpandedSphereLedgerApplication
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.protectedExpandedSphereFamily_of_original_inputs
#print axioms Poincare4D.ActualOriginalExpandedSphereLedgerApplication.protectedExpandedSphereFamily_forget
