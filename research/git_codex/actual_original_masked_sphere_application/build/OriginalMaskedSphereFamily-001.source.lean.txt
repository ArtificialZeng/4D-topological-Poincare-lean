import OriginalMaskedSphereTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalMaskedSphereApplication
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

/-- Upgrade the SAME chosen chi/eta/e; profiles are chosen once on its whole eta-ball. -/
theorem protectedMixedHitSphereFamily_of_original_inputs
    (cap g : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (hrank : ∀ z∈disk, Injective (mfderiv IPlane JFour cap z))
    {C : Set ℂ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    (Q : FiniteMixedPlumbingFamily cap g disk C) (ao : ℝ)
    (hao : 0<ao) (hao1 : ao<1) {U : Set X}
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (βMark : ℂ)
    (hcol : ∀ z : ℂ, |‖z‖-1|<ao/2 → cap z=c (z,βMark))
    (hsrc : NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2)⊆c.source)
    (hOld : protectedMixedHitFamilyProperty cap g C P G Q ao U) :
    protectedMixedHitSphereFamilyProperty cap g C P G Q ao U c βMark := by
  intro caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    η,hη,hηbound,hjoint,e,hzeroe,hconte,hbounds,hphysical,hslices⟩ := hOld caller hcaller
  refine ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    η,hη,hηbound,hjoint,e,⟨hzeroe,hconte,hbounds,hphysical,hslices⟩,?_⟩
  intro βCircle hβ κ hκ hκbound hκsmall δ hδ hδπ
  have hsupp : tsupport χ⊆G.Omega \ protectedSource ao :=
    fun _ hz => ⟨(hsupport hz).1.2,(hsupport hz).2⟩
  have hcolκ : ∀ z : ℂ, |‖z‖-1|<κ → cap z=c (z,(βCircle:ℂ)) := by
    intro z hz
    rw [hβ]
    exact hcol z (hz.trans (lt_min_iff.mp hκbound).1)
  have hR : 0<TorusNeighborhood.collarWidth/2 := by
    norm_num [TorusNeighborhood.collarWidth]
  obtain ⟨a,b,hfacts,hleft,hright,hcont,hzeroS,hall⟩ :=
    actual_masked_two_cap_sphere X cap hc hrank P G χ hχ hrange ao hao hao1 hsupp
      c (TorusNeighborhood.collarWidth/2) κ hR hκ (lt_min_iff.mp hκbound).2
      hκsmall (lt_min_iff.mp hκbound).1 hsrc βCircle hcolκ δ hδ hδπ
  have hηG : η<G.rho := (lt_min_iff.mp hηbound).2
  let inc : ball (0:ℂ) η → ball (0:ℂ) G.rho :=
    fun v => ⟨v.val,ball_subset_ball hηG.le v.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  refine ⟨a,b,hfacts,hleft,hright,?_,hzeroS,?_⟩
  · exact hcont.comp ((hinc.comp continuous_fst).prodMk continuous_snd)
  · intro v hv
    exact hall v (ball_subset_ball hηG.le hv)

/-- Forget only the appended sphere tail; every old chi/V/eta/e is retained. -/
theorem protectedMixedHitSphereFamily_forget
    (cap g : ℂ → X) {C : Set ℂ} {P : IsolatedDoublePointPacket cap disk}
    {G : CompatiblePlumbingData cap disk P}
    {Q : FiniteMixedPlumbingFamily cap g disk C} {ao : ℝ} {U : Set X}
    {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} :
    protectedMixedHitSphereFamilyProperty cap g C P G Q ao U c β →
      protectedMixedHitFamilyProperty cap g C P G Q ao U := by
  intro h caller hcaller
  obtain ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    η,hη,hηbound,hjoint,e,hold,_⟩ := h caller hcaller
  exact ⟨χ,hχ,hrange,hcompact,hsupport,hone,V,hV,hKV,hzero,
    η,hη,hηbound,hjoint,e,hold⟩

end Poincare4D.ActualOriginalMaskedSphereApplication
#print axioms Poincare4D.ActualOriginalMaskedSphereApplication.protectedMixedHitSphereFamily_of_original_inputs
#print axioms Poincare4D.ActualOriginalMaskedSphereApplication.protectedMixedHitSphereFamily_forget
