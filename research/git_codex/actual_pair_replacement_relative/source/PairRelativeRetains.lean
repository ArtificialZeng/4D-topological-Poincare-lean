import PairRelativeMain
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


namespace Poincare4D.ActualPairReplacementRelativeRetains
open Poincare4D.ActualPairReplacementRelative
open Set Geometric23Cancellation StandardPair ActualBoxCP3Transfer

theorem forget_relative {W L : Type} [TopologicalSpace W] [TopologicalSpace L]
    (S : Set W) (g : W → ℝ) (E : Set W) {Z : Set W}
    (ΨZ : Z ≃ₜ Body) (Ψlow : L ≃ₜ Box) (jl : L → W)
    (h : relativeReplacementConclusion S g E ΨZ Ψlow jl) :
    ActualPairExteriorReplacement.exteriorReplacementConclusion S ΨZ Ψlow jl := by
  obtain ⟨-,r,hb,hrb,hro,J,hJ,hJb,hJo,hJw,K,hKZ,hKoff,-⟩ := h
  exact ⟨r,hb,hrb,hro,J,hJ,hJb,hJo,hJw,K,hKZ,hKoff⟩

theorem retains_original_X2 :
    ActualPairExteriorReplacementNext.pairReplacementTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  -- ONE call of the proved original X2 consumer, retaining all original witnesses.
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, hmeet⟩ := ActualPairReplacementRelativeProof.pairRelativeTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, ?_⟩
  intro y₀ m₀ h₀ ht ψ hK hE hO hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, hmoved⟩, hinc⟩ := hmeet y₀ m₀ h₀ ht ψ hK hE hO hU
  refine ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, fun Ψ hΨ0 hΨ1 hΨc hΨc' hΨK => ?_⟩, hinc⟩
  -- Keep the original given-isotopy branch and its exact placed maps.
  obtain ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, hbox⟩ := hmoved Ψ hΨ0 hΨ1 hΨc hΨc' hΨK
  refine ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, fun hone hgap => ?_⟩
  obtain ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hcptZ, hendsZ,
    hlevZ, hfront, hI2, hI3, hI23, hcpt, ΨZ, hZl, hZ2, hZ3, hJ, hX1⟩ := hbox hone hgap
  refine ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hcptZ, hendsZ,
    hlevZ, hfront, hI2, hI3, hI23, hcpt, ΨZ, hZl, hZ2, hZ3, hJ, fun hsingle3 => ?_⟩
  obtain ⟨hEZ,hcov,hopen,hK⟩ := hX1 hsingle3
  refine ⟨hEZ,hcov,hopen,?_⟩
  exact forget_relative _ _ _ _ _ _ hK

end Poincare4D.ActualPairReplacementRelativeRetains
