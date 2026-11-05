import OriginalMixedHitApplicationMain
import MaskedTwoCapSphereMain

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

/-- SAME chosen mask and SAME retained normal eta-ball; no new mask exists here. -/
def selectedMaskedSphereProperty (cap : ℂ → X)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (χ : ℂ → ℝ) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (κ : ℝ) (β : Circle) (δ η : ℝ) : Prop :=
  ∃ a b : ℝ,fixedProfileFacts κ δ a b ∧
      phaseClock δ b (-a)<2*δ ∧ 2*Real.pi-2*δ<phaseClock δ b a ∧
      Continuous (fun q : ball (0:ℂ) η × CellBoundary 3=>
        maskedTwoCapSphere c G χ κ β δ a b q.1.val q.2) ∧
      maskedTwoCapSphere c G χ κ β δ a b 0=
        twoLiftCompressionMap c cap κ β (phaseClock δ b) (radialProfile a b) ∧
      ∀ (v : ℂ),v∈ball (0:ℂ) η →
        ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour ∞
          (maskedTwoCapSphere c G χ κ β δ a b v) ∧
        (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
          (maskedTwoCapSphere c G χ κ β δ a b v) p)) ∧
        (∀ p : CellBoundary 3,CompressionSphere.sh p≤-b →
          maskedTwoCapSphere c G χ κ β δ a b v p=
            jointCap c (maskedParallel G χ v) κ β (δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,b≤CompressionSphere.sh p →
          maskedTwoCapSphere c G χ κ β δ a b v p=
            jointCap c (maskedParallel G χ (-v)) κ β (-δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤a →
          maskedTwoCapSphere c G χ κ β δ a b v p=
            c ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)))) ∧
        ∃ H : C(unitInterval × CellBoundary 3,X),
          (∀ p : CellBoundary 3,
            H (0,p)=twoLiftCompressionMap c cap κ β (phaseClock δ b) (radialProfile a b) p ∧
            H (1,p)=maskedTwoCapSphere c G χ κ β δ a b v p) ∧
          (∀ (t : unitInterval) (p : CellBoundary 3),
            H (t,p)=maskedTwoCapSphere c G χ κ β δ a b ((t:ℝ) • v) p) ∧
          ∀ (t : unitInterval) (p : CellBoundary 3),|CompressionSphere.sh p|≤a →
            H (t,p)=c ((CompressionSphere.cylDir p:ℂ),
              (β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)))

def protectedMixedHitSphereFamilyProperty (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (Q : FiniteMixedPlumbingFamily cap g disk C)
    (aOriginal : ℝ) (U : Set X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (βMark : ℂ) : Prop :=
  ∀ caller : ℝ, 0<caller →
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ (interior sourceDisk ∩ G.Omega) \ (protectedSource aOriginal) ∧
      (∀ p : MixedPairs cap g sourceDisk C, χ =ᶠ[𝓝 p.val.1] fun _ => 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ (protectedSource aOriginal) ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      ∃ ε : ℝ, ∃ hε : 0 < ε, ε < min caller G.rho ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
        (univ ×ˢ ball (0 : ℂ) ε) ∧
      ∃ e : ∀ v : ball (0 : ℂ) ε,
        MixedPairs cap g sourceDisk C ≃
          MixedPairs (maskedParallel G χ v.val) g sourceDisk C,
        ((let v0 : ball (0 : ℂ) ε := ⟨0, mem_ball_self hε⟩
         ∀ p, (e v0 p).val = p.val) ∧
        Continuous (fun p : ball (0 : ℂ) ε × MixedPairs cap g sourceDisk C =>
          (e p.1 p.2).val) ∧
        (∀ (v : ball (0 : ℂ) ε) (p : MixedPairs cap g sourceDisk C),
          χ (e v p).val.1 = 1 ∧
          (e v p).val.1 ∈ interior sourceDisk ∧
          (e v p).val.2 ∈ interior C ∧
          dist (e v p).val.1 p.val.1 < (Q.localData p).plumbing.radius / 2 ∧
          dist (e v p).val.2 p.val.2 < (Q.localData p).plumbing.radius / 2 ∧
          maskedParallel G χ v.val (e v p).val.1 ∈ (Q.localData p).neighborhood) ∧
        (∀ (v w : ball (0 : ℂ) ε) (p q : MixedPairs cap g sourceDisk C),
          maskedParallel G χ v.val (e v p).val.1 =
            maskedParallel G χ w.val (e w q).val.1 → p = q ∧ v = w) ∧
        (∀ v : ball (0 : ℂ) ε,
          ContMDiff IPlane JFour ∞ (maskedParallel G χ v.val) ∧
          (∀ z ∈ sourceDisk, Injective
            (mfderiv IPlane JFour (maskedParallel G χ v.val) z)) ∧
          PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g (sourceDisk ×ˢ C) ∧
          maskedParallel G χ v.val '' sourceDisk ⊆ U ∧
          (∀ z ∈ V, maskedParallel G χ v.val =ᶠ[𝓝 z] cap) ∧
          ∃ H : C(unitInterval × ℂ, X),
            (∀ z, H (0,z) = cap z ∧ H (1,z) = maskedParallel G χ v.val z) ∧
            (∀ t z, H (t,z) = maskedParallel G χ ((t : ℝ) • v.val) z) ∧
            ∀ t z, z ∈ V → H (t,z) = cap z)) ∧
        ∀ (βCircle : Circle), (βCircle:ℂ)=βMark →
          ∀ (κ : ℝ), 0<κ → κ<min (aOriginal/2) (TorusNeighborhood.collarWidth/2) →
            κ<1/4 → ∀ (δ : ℝ), 0<δ → δ<Real.pi →
              selectedMaskedSphereProperty cap P G χ c κ βCircle δ ε

end Poincare4D.ActualOriginalMaskedSphereApplication
#print axioms Poincare4D.ActualOriginalMaskedSphereApplication.selectedMaskedSphereProperty
#print axioms Poincare4D.ActualOriginalMaskedSphereApplication.protectedMixedHitSphereFamilyProperty
