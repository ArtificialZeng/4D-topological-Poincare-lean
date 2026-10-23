import PairRelativeTools
import PairRelativeTarget
import PairRelativeRawType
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


namespace Poincare4D.ActualPairReplacementRelativeProof
open Poincare4D.ActualReferenceRelativeAdjunction Poincare4D.ActualSameFlowFiveDPullback
open Poincare4D.ActualSameFlowLowerAdjunctionSpec Poincare4D.ActualLowerAdjunctionNext
open Poincare4D.ActualTwoHandleClosedGluingNext (closedWholeCellFaceConclusion)
open Poincare4D.ActualMovedWholeThreeHandleNext (OriginalThreeHandleData)
open Poincare4D.ActualReferenceFaceUnionProof (signedClosedParameter_invol smul_mem_closedBall kappa₃_pos)
open DifferentialGeometry.Topology.Manifold.Attachment (adjunctionLower_injective adjunctionCell_eq_lower_iff
  adjunction_inclusions_cover)
open Poincare4D.ActualPairExteriorReplacementProof (pairReplacementTarget_holds)
open Poincare4D.ActualPairReplacementRelative

/-- X4a for the actual replacement K: end fixing and deep fixing in both directions. -/
theorem pairRelativeTarget_holds :
    ActualPairReplacementRelativeNext.pairRelativeTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  -- ONE call of the proved original X2 consumer, retaining all original witnesses.
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, hmeet⟩ := pairReplacementTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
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
  -- The transported lower points keep physical-end membership. This is not
  -- a claim that all boundary points are pointwise fixed by the lower placement.
  let E : Set (CappedCylinder (U:Set P)) := range (bottom (U:Set P)) ∪ range (top (U:Set P))
  have hgc : Continuous g := A₀.smooth.continuous
  have hL (z : C₂.scales.cut.adjunction) : (L z).val ∈ E ↔ (H₂ z).val ∈ E := by
    have hf := r6 (L z)
    simp only [Homeomorph.symm_apply_apply] at hf
    rw [hf]
    exact ((B₃.dynamics.ends _ _).1.or (B₃.dynamics.ends _ _).2).symm
  have hMi (w) : (Mres.symm w).val = M.symm w.val := by
    apply M.injective
    rw [← hM3, Mres.apply_symm_apply, M.apply_symm_apply]
  have hS (z : C₂.scales.cut.adjunction) :
      (H₂ ((H₂.trans (Mres.trans H₂.symm)).symm z)).val = M.symm (H₂ z).val := by
    change (H₂ (H₂.symm (Mres.symm (H₂ z)))).val = _
    rw [H₂.apply_symm_apply]
    exact hMi (H₂ z)
  have hSe (z : C₂.scales.cut.adjunction) :
      (H₂ ((H₂.trans (Mres.trans H₂.symm)).symm z)).val ∈ E ↔ (H₂ z).val ∈ E := by
    rw [hS]
    exact symm_mem_iff_of_fixes M E hM2 _
  have hp (z : C₂.scales.cut.adjunction) :
      (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion)
        ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) z)).val ∈ E ↔
      (C₂.homeo z).val ∈ E := by
    rw [hΦ2, r10]
    exact (crossing_lower_ends C₃ hgc _).trans ((hL _).trans
      ((hSe z).trans ((r7 z).1.or (r7 z).2)))
  apply relative_of_avoid _ g E ΨZ Ψlow _ hgc hcpt ?_ hK
  intro x hx
  rcases hx with (⟨z,rfl⟩ | ⟨q,rfl⟩) | ⟨q,rfl⟩
  · intro he
    have hz := (crossing_lower_ends C₂ hgc _).mp ((hp _).mp he)
    exact hz.elim (hendsZ z.val z.property).1 (hendsZ z.val z.property).2
  · intro he
    exact crossing_interior_avoids_ends C₂ hgc p₂ q ((hp _).mp he)
  · intro he
    have heq := congrArg (fun x : DifferentialGeometry.Topology.Morse.SublevelSpace g (c₃+C₃.scales.b/4) => x.val)
      ((hΦ1 ⟨.inl p₃,q⟩).trans (r9 ⟨.inl p₃,q⟩))
    exact crossing_interior_avoids_ends C₃ hgc p₃ q (heq ▸ he)

theorem pairRelative_raw : ActualPairReplacementRelativeNext.pairRelativeRawTarget :=
  pairRelativeTarget_holds
#print axioms pairRelativeTarget_holds
end Poincare4D.ActualPairReplacementRelativeProof
