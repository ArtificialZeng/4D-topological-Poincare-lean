import BoxCP3OriginalTarget
import BoxCP3OriginalRawType

/-! CL-ACTUAL-PAIR-BOX-CHART: the SAME-witness consumer, in its own module. It is audited as an OWNED module
by `GatePairBoxChart`. -/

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


namespace Poincare4D.ActualBoxCP3OriginalConsumer
open Poincare4D.ActualMovedWholeThreeHandleNext (OriginalThreeHandleData)
open Poincare4D.ActualReferenceRelativeAdjunction
open Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualSameFlowLowerAdjunctionSpec
open Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualTwoHandleClosedGluingNext (closedWholeCellFaceConclusion)
open Poincare4D.ActualTwoCriticalComposition Poincare4D.ActualFreeFaceLevelIsotopy


open DifferentialGeometry.Topology.Manifold.Attachment (adjunctionLower_injective)

/-- Original SAME-witness target with the product onto the SAME placed lower block.
All old premises and conclusions are retained. No exterior extension is asserted. -/
theorem originalBoxCP3Target_holds : originalBoxCP3Target := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, hmeet⟩ := ActualPairBoxChartConsumer.boxChartSameWitness_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, ?_⟩
  intro y₀ m₀ h₀ ht ψ hK hE hO hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, hmoved⟩, hinc⟩ := hmeet y₀ m₀ h₀ ht ψ hK hE hO hU
  refine ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, fun Ψ hΨ0 hΨ1 hΨc hΨc' hΨK => ?_⟩, hinc⟩
  obtain ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, hbox⟩ := hmoved Ψ hΨ0 hΨ1 hΨc hΨc' hΨK
  refine ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, fun hone hgap => ?_⟩
  obtain ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hI2, hI3, hI23,
    hcpt, ΨZ, hZl, hZ2, hZ3⟩ := hbox hone hgap
  refine ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hI2, hI3, hI23,
    hcpt, ΨZ, hZl, hZ2, hZ3, ?_⟩
  let jl : Zlow → CappedCylinder (U:Set P) := fun x =>
    (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion)
      ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching))
      (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val
  have hjl : Continuous jl := continuous_subtype_val.comp (Φψ.continuous.comp
    ((continuous_adjunctionLower _ _).comp ((continuous_adjunctionLower _ _).comp
      (continuous_subtype_val.subtype_mk _))))
  have iL₃ : Function.Injective (adjunctionLower (i := C₃.scales.cut.inclusion)
      ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching))) :=
    adjunctionLower_injective C₃.scales.cut.inclusion _ Subtype.val_injective
  have iL₂ : Function.Injective C₂.scales.cut.lowerCopy :=
    adjunctionLower_injective C₂.scales.cut.inclusion C₂.scales.cut.attaching Subtype.val_injective
  have ijl : Function.Injective jl := fun x x' h => by
    have e := Subtype.ext_iff.mp (iL₂ (iL₃ (Φψ.injective (Subtype.ext h))))
    exact Subtype.ext e
  exact ActualBoxCP3Transfer.exists_placedCP3 ΨZ Ψlow jl hjl ijl
    (fun x => Or.inl (Or.inl ⟨x, rfl⟩)) hZl

/-- Independent full literal consumer type, checked without adding hypotheses. -/
theorem originalBoxCP3_raw : rawOriginalBoxCP3Target := originalBoxCP3Target_holds

#print axioms originalBoxCP3Target_holds
#print axioms originalBoxCP3_raw
end Poincare4D.ActualBoxCP3OriginalConsumer
