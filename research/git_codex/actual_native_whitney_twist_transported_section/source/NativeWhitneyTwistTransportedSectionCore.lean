import NativeWhitneyTwistTransportedSectionLiteral
import NativeWhitneyTwistBottomQuotientCore
import NativeWhitneyLensSeamCoordinatesCore
import BoundaryEdgeCurves

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyTwistTransportedSection
open WholeWhitneyCollar (Plane lens diam)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOpenEdgeWhitney (VFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ClosedBoundaryTwistPatch (straightBaseline)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalPureLeftEnd)
open ActualNativeWhitneySignedEdgePaste
  (signedEdgeCorner signedEdgePaste signedEdgePasteStart signedEdgePasteFinish signedEdgePasteWeight signedEdgeConvex)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualSupport)
open ActualNativeWhitneyTwistBottomQuotient (nativeWhitneyTwistBottomQuotientTarget_holds)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier native_cast_continuous native_frontier_quotient_continuous)
open ActualImmersionNormalFrame (DiskNormalQuotient)

private theorem exact_middle_of_signed_paste (η t : ℝ) (hη : 0 < η)
    (ht : t ∈ Icc (signedEdgePasteFinish η) (1-signedEdgePasteFinish η))
    (c₀ mid c₁ : ℝ → VFour) : signedEdgePaste η c₀ mid c₁ t = mid t := by
  have hCuts : signedEdgePasteStart η < signedEdgePasteFinish η := by
    unfold signedEdgePasteStart signedEdgePasteFinish originalJetLower originalPureLeftEnd
    linarith
  unfold signedEdgePaste
  dsimp only
  rw [ite_eq_right (not_le_of_gt (hCuts.trans_le ht.1))]
  by_cases hLeft : t ≤ signedEdgePasteFinish η
  · have hEq : t = signedEdgePasteFinish η := le_antisymm hLeft ht.1
    rw [ite_eq_left hLeft,hEq]
    have hWeight : signedEdgePasteWeight (signedEdgePasteStart η) (signedEdgePasteFinish η)
        (signedEdgePasteFinish η) = 1 := by
      unfold signedEdgePasteWeight
      exact div_self (sub_ne_zero.mpr hCuts.ne')
    rw [hWeight,signedEdgeConvex]
    simp
  · rw [ite_eq_right hLeft,ite_eq_left ht.2]

theorem nativeWhitneyTwistTransportedSectionTarget_holds : nativeWhitneyTwistTransportedSectionTarget := by
  intro X ι _ _ _ _ S g R E i j D Ψ ε r δ V m hrε hr hBox hSheet h β' v Q
  let fit := h.fit
  have hFront (p : Frontier) : (frontierBase p).val ∈ planeCoordinates ⁻¹' frontier lens := by
    change planeCoordinates (planeCoordinates.symm p.val) ∈ frontier lens
    rw [planeCoordinates.apply_symm_apply]
    exact p.property
  have hFixed (p : Frontier) : β' (frontierBase p) = D.β (frontierBase p) :=
    h.whole_frontier_fixed 1 (hFront p)
  have hBundle (p : Frontier) : (⟨β' (frontierBase p),v p⟩ : TangentBundle JFour X) =
      ⟨D.β (frontierBase p),D.lift p⟩ := by
    apply Bundle.TotalSpace.ext (hFixed p)
    exact HEq.rfl
  have hNative : Continuous (fun p : Frontier => (⟨β' (frontierBase p),v p⟩ : TangentBundle JFour X)) :=
    native_cast_continuous _ _ (fun p => (hFixed p).symm) D.lift D.nativeContinuous
  have hQuot : Continuous Q := native_frontier_quotient_continuous β' v hNative
  have hScale : δ * 3 ≤ r := by
    have hp : ((1/2,3) : Plane) ∈ lowerTwistFitClosed := by
      norm_num [lowerTwistFitClosed]
    have hMem : δ * 3 ∈ closedBall (0 : ℝ) r := (fit.fit_baseline hp).2.1
    rwa [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg fit.pos.le (by norm_num))] at hMem
  have hEdit (p : Frontier) (hp : (frontierBase p).val ∈ lowerTwistActualSupport δ) :
      ∃ u : ℝ, (u,0) ∈ lowerTwistFitSupport ∧
        (frontierBase p).val = lowerTwistFitSource δ (u,0) ∧
        v p = mfderiv LowerTwistModel JFour Ψ
          (lowerTwistBaseline (1/2+δ*(u-1/2)) 0) lowerTwistSheetVector := by
    obtain ⟨⟨u,w⟩,hq,hqRead⟩ := hp
    have hqDom := fit.support_in_domain hq
    have hqFront : lowerTwistFitSource δ (u,w) ∈ planeCoordinates ⁻¹' frontier lens :=
      hqRead.symm ▸ hFront p
    have hw : w = 0 := (fit.source_side (u,w) hqDom).2.1.mp hqFront
    subst w
    let t : ℝ := 1/2+δ*(u-1/2)
    have hu : u ∈ Icc (1/4 : ℝ) (3/4) := hq.1
    have hLower := mul_le_mul_of_nonneg_left (show -(1/4 : ℝ) ≤ u-1/2 by linarith [hu.1]) fit.pos.le
    have hUpper := mul_le_mul_of_nonneg_left (show u-1/2 ≤ (1/4 : ℝ) by linarith [hu.2]) fit.pos.le
    have htBounds : 47/96 ≤ t ∧ t ≤ 49/96 := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
    have hCut : signedEdgePasteFinish D.η ≤ 47/96 := by
      unfold signedEdgePasteFinish originalJetLower originalPureLeftEnd
      linarith [D.etaSmall]
    have htMiddle : t ∈ Icc (signedEdgePasteFinish D.η) (1-signedEdgePasteFinish D.η) :=
      ⟨hCut.trans htBounds.1,by linarith [htBounds.2]⟩
    let a : unitInterval := ⟨t,by exact ⟨by linarith [htBounds.1],by linarith [htBounds.2]⟩⟩
    have hLowerRead : seamEdgeChart false (t,0) = diam t :=
      (nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).2.2 t
    have hFitRead : lowerTwistFitSource δ (u,0) = planeCoordinates.symm (diam t) := by
      change planeCoordinates.symm (seamEdgeChart false (t,δ*0)) = _
      simpa only [mul_zero] using congrArg (fun q : Plane => planeCoordinates.symm q) hLowerRead
    have hSourceRead : planeCoordinates.symm (diam t) = planeCoordinates.symm p.val :=
      hFitRead.symm.trans hqRead
    have hpRead : p = lowerFrontier a := Subtype.ext (planeCoordinates.symm.injective hSourceRead.symm)
    have htClosed : t ∈ closedBall (1/2 : ℝ) r :=
      (fit.fit_baseline (lowerTwistFitDomain_subset_closed hqDom)).1.1
    have htε : t ∈ ball (1/2 : ℝ) ε := (closedBall_subset_ball hrε) htClosed
    let γ := D.eS ∘ D.Γ
    let mid : ℝ → VFour := fun t =>
      mfderiv TubeModel JFour D.ΦS (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0)
    let c₀ : ℝ → VFour := fun t => D.s₀ • signedEdgeCorner D.G₀ false t
    let c₁ : ℝ → VFour := fun t => D.s₁ • signedEdgeCorner D.G₁ false t
    have hOld : (D.lift (lowerFrontier a) : VFour) =
        signedEdgePaste D.η c₀ (fun t => (1 : ℝ) • mid t) c₁ t := (D.literalEdges a).1
    have hMiddle := exact_middle_of_signed_paste D.η t D.etaPos htMiddle c₀
      (fun t => (1 : ℝ) • mid t) c₁
    have hLift : (D.lift p : VFour) = mid t :=
      (congrArg (fun p : Frontier => (D.lift p : VFour)) hpRead).trans
        (hOld.trans (hMiddle.trans (one_smul ℝ _)))
    exact ⟨u,hq,hqRead.symm,hLift.trans (hSheet t htε).symm⟩
  refine ⟨hFixed,hBundle,hNative,hQuot,?_,hEdit⟩
  intro p
  by_cases hp : (frontierBase p).val ∈ lowerTwistActualSupport δ
  · obtain ⟨u,hu,hz,hv⟩ := hEdit p hp
    obtain ⟨_,_,_,_,_,_,hn⟩ := nativeWhitneyTwistBottomQuotientTarget_holds
      X D.β Ψ r V _ _ δ m hBox h u (fit.support_in_domain hu)
    intro hZero
    let rng (z : ℂ) : Submodule ℝ VFour := (mfderiv IPlane JFour β' z).range
    have hMem : (v p : VFour) ∈ rng (frontierBase p).val :=
      (Submodule.Quotient.mk_eq_zero _).mp hZero
    have hMem' : (v p : VFour) ∈ rng (lowerTwistFitSource δ (u,0)) :=
      (congrArg (fun z : ℂ => (v p : VFour) ∈ rng z) hz).mp hMem
    have hVec := congrArg (fun w : VFour => w ∈ rng (lowerTwistFitSource δ (u,0))) hv
    exact hn ((Submodule.Quotient.mk_eq_zero _).mpr (hVec.mp hMem'))
  · intro hZero
    let z : ℂ := (frontierBase p).val
    let F' : ℂ →L[ℝ] VFour := mfderiv IPlane JFour β' z
    let F : ℂ →L[ℝ] VFour := mfderiv IPlane JFour D.β z
    have hExt := h.exterior_germ z hp
    have hDEq : F' = (tangentSpaceCast JFour (D.β z) (β' z)).toContinuousLinearMap.comp F :=
      hExt.mfderiv_eq
    have hDeriv : F' = F := by
      apply ContinuousLinearMap.ext
      intro w
      exact DFunLike.congr_fun hDEq w
    have hMem : (v p : VFour) ∈ F'.range := (Submodule.Quotient.mk_eq_zero _).mp hZero
    have hMem' : (v p : VFour) ∈ F.range :=
      (congrArg (fun A : ℂ →L[ℝ] VFour => (v p : VFour) ∈ A.range) hDeriv).mp hMem
    exact D.quotientNonzero p ((Submodule.Quotient.mk_eq_zero _).mpr hMem')

#print axioms nativeWhitneyTwistTransportedSectionTarget_holds
end Poincare4D.ActualNativeWhitneyTwistTransportedSection
