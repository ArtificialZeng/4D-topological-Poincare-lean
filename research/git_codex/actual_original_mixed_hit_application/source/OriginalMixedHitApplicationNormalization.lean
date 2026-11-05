import OriginalMixedHitApplicationGeometry
import SameGMixedHitMain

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


/-- Actual Root continuation on the SAME selected normalized final G'.
All geometric premises are supplied by the original caller from its old tuple. -/
theorem normalizedRealizedWithProtectedMixedHits_of_original_inputs
    (cap g : ℂ → X) (hc : ContMDiff IPlane JFour ∞ cap)
    (hg : ContMDiff IPlane JFour ∞ g) {C : Set ℂ} (hC : IsCompact C)
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (hU : IsOpen U)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a aOriginal : ℝ)
    (Q : FiniteMixedPlumbingFamily cap g disk C)
    (hint : ∀ z∈disk, JFour.IsInteriorPoint (cap z))
    (hinside : ∀ p : MixedPairs cap g disk C,
      p.val.1∈interior disk ∧ p.val.2∈interior C)
    (hclear : Disjoint (protectedSource aOriginal) {z | z∈disk ∧ cap z∈g '' C})
    (hNorm : NormalizedRealizedWithProtectedFieldEuler cap g C P G U c β a) :
    NormalizedRealizedWithProtectedMixedHits cap g C P G U c β a aOriginal Q := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,E,hImage,hField⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,⟨E,hImage,hField⟩,?_⟩
  have hcapU : cap '' disk ⊆ U := by
    rintro x ⟨z,hz,rfl⟩
    have hh := hImage 0 (mem_ball_self E.epsilon_pos) z hz
    rw [G'.zero z (G'.source_sub hz)] at hh
    exact hh
  intro caller hcaller
  exact ActualSameGMixedHitContinuation.actual_same_g_mixed_hit_continuation
    cap g hc hg C hC P G' Q hint hinside (protectedSource aOriginal)
    (protectedSource_compact aOriginal) hclear U hU hcapU caller hcaller

/-- Forget ONLY the actual parameter family, retaining literally the same old
normalization ε/N/Z/G' and the full E/image/field/mark/cut callbacks. -/
theorem normalizedRealizedWithProtectedMixedHits_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
    {β : ℂ} {a aOriginal : ℝ}
    {Q : FiniteMixedPlumbingFamily cap g disk C} :
    NormalizedRealizedWithProtectedMixedHits cap g C P G U c β a aOriginal Q →
      NormalizedRealizedWithProtectedFieldEuler cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,hE,_hFamily⟩
  exact ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,hE⟩

end Poincare4D.ActualOriginalMixedHitApplication
#print axioms Poincare4D.ActualOriginalMixedHitApplication.normalizedRealizedWithProtectedMixedHits_of_original_inputs
#print axioms Poincare4D.ActualOriginalMixedHitApplication.normalizedRealizedWithProtectedMixedHits_forget
