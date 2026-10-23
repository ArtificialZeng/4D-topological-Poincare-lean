import OriginalLowerAdjunctionTarget
import SameLowerAdjunction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D Poincare4D.ProperCobordism Poincare4D.NativeComparisonTransport Poincare4D.CountableMorseSupplier
open Poincare4D.ProperJointHandles Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCAllStrataCriticalValueContract Poincare4D.ActualCommonLevelPair Poincare4D.RegularLevelSmoothTransport
open Poincare4D.FiniteCommonCriticalAttachments DifferentialGeometry.Topology Poincare4D.ActualTubeCorrection
open Poincare4D.ProperMorseHandleAttachment Poincare4D.ActualRegularMiddleLevelBoundary
open Poincare4D.ActualIndexThreeIncomingMarking Poincare4D.ActualMeridianLocalNormalForm
open Poincare4D.NormalTubeParallelTransversality Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualSupportedMeridianStraightening
open Poincare4D.ActualMarkedTubeRadiusTransport Poincare4D.ActualRegularCollarIsotopyExtension
open Poincare4D.RelativeMarkedTrace Poincare4D.ActualRelativeMarkedNormalCorrection
open Poincare4D.ActualMarkedAnnularComparison Poincare4D.ActualAttachingHandleReparam
open Poincare4D.ActualMarkedAttachingHandleReparam DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSignedBeltDisk Poincare4D.ActualSignedReferencePairNextSpec
open Poincare4D.ActualSignedReferencePairRaw Poincare4D.ActualSignedReferenceCapProof
open Poincare4D.Geometric23Cancellation
open Poincare4D.ActualMarkedTubeGerm (normalBlock)
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3
  beltTubeOpen actualIndexTwoBeltTubeDiffeomorph)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace


namespace Poincare4D.ActualOriginalLowerAdjunctionProof
open Poincare4D.ActualOriginalFiveDPullbackProof (originalFiveDPullbackTarget_holds)
open Poincare4D.ActualSameLowerAdjunctionProof (sameLowerAdjunctionTarget_holds)

set_option maxHeartbeats 8000000 in
/-- **`originalLowerAdjunctionTarget`, PROVED.** -/
theorem originalLowerAdjunctionTarget_holds :
    Poincare4D.ActualOriginalLowerAdjunction.originalLowerAdjunctionTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hrest⟩ :=
    originalFiveDPullbackTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ hT hN5
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃,
    hsd, hF2, hE2, hEκ, hRt, hcap, hwh, hH0, hHg, hHe,
    ⟨a₂, a₃, ha₂, ha₃, hsq, Q, hQ₂, hQ₃, Nb, ⟨pb⟩⟩, hfin⟩ := hrest y₀ m₀ h₀ hT hN5
  -- the helper's `a₃ = inFace` law, read off the literal original formula (proof-irrelevant witnesses)
  have hin : ∀ q, a₃ q = Poincare4D.ActualReferenceFaceUnionProof.inFace C₂ C₃ H₂ L p₃ Θ₃ Fh
      (Hc 1).toHomeomorph q := by
    rintro ⟨m, w⟩
    obtain ⟨hw, h, he⟩ := ha₃ m w
    rw [he]
    rfl
  have hlow := sameLowerAdjunctionTarget_holds C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph Ec₃ negative pb
    (fun x => hHg 1 x) hF2 hin hQ₃
  exact ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃,
    hsd, hF2, hE2, hEκ, hRt, hcap, hwh, hH0, hHg, hHe,
    ⟨a₂, a₃, ha₂, ha₃, hsq, Q, hQ₂, hQ₃, Nb, pb, hlow⟩, hfin⟩

end Poincare4D.ActualOriginalLowerAdjunctionProof

#print axioms Poincare4D.ActualOriginalLowerAdjunctionProof.originalLowerAdjunctionTarget_holds
