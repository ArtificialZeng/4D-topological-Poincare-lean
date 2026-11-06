import NativeWhitneyTwistWholeBottomLiteral
import NativeWhitneyTwistTransportedSectionCore
import NativeWhitneyGlobalIntegerTwistMain

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyTwistWholeBottom
open WholeWhitneyCollar (Plane lens diam)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOpenEdgeWhitney (VFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ClosedBoundaryTwistPatch (straightBaseline)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLowerTwistChart (LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistClosedBox lowerTwistOriginalSource)
open ActualNativeWhitneyLowerTwistFit
open ActualNativeWhitneyGlobalIntegerTwist (nativeWhitneyGlobalIntegerTwistAtRoom lowerTwistActualDisk)
open ActualNativeWhitneyTwistBottomQuotient (nativeWhitneyTwistBottomQuotientTarget_holds)
open ActualNativeWhitneyTwistTransportedSection (nativeWhitneyTwistTransportedSectionTarget_holds)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalPureLeftEnd)
open ActualNativeWhitneySignedEdgePaste
  (signedEdgeCorner signedEdgePaste signedEdgePasteStart signedEdgePasteFinish signedEdgePasteWeight signedEdgeConvex)
open ActualWholeWhitneyBoundarySection (Frontier frontierBase lowerFrontier)

private theorem closed_middle_of_signed_paste (η t : ℝ) (hη : 0 < η)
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

theorem nativeWhitneyTwistWholeBottomTarget_holds : nativeWhitneyTwistWholeBottomTarget := by
  intro X ι _ _ _ _ S g R E i j D Ψ ε r₀ V m hr₀ hr₀ε hr₀Small forbidden hBox₀ hRoom₀ hAvoid
    hSphere hBaseline₀ hOldDisk₀ hSheet r
  have hLe : r ≤ r₀ := min_le_left _ _
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hrε : r < ε := hLe.trans_lt hr₀ε
  have hr16 : r ≤ 1/16 := min_le_right _ _
  have hr8 : r ≤ 1/8 := hLe.trans hr₀Small
  have hSub : lowerTwistClosedBox r ⊆ lowerTwistClosedBox r₀ :=
    Set.prod_mono (Set.prod_mono (closedBall_subset_closedBall hLe) (closedBall_subset_closedBall hLe))
      (Set.prod_mono (closedBall_subset_closedBall hLe) (closedBall_subset_closedBall hLe))
  have hBox : lowerTwistClosedBox r ⊆ Ψ.source := hSub.trans hBox₀
  have hRoom : Ψ '' lowerTwistClosedBox r ⊆ V := (Set.image_mono hSub).trans hRoom₀
  have hCompact : IsCompact (Ψ '' lowerTwistClosedBox r) :=
    (((isCompact_closedBall (1/2 : ℝ) r).prod (isCompact_closedBall (0 : ℝ) r)).prod
      ((isCompact_closedBall (0 : ℝ) r).prod (isCompact_closedBall (0 : ℝ) r))).image_of_continuousOn
      (Ψ.contMDiffOn.continuousOn.mono hBox)
  have hBaseline (t : ℝ) (ht : t ∈ closedBall (1/2 : ℝ) r) (s : ℝ) (hs : s ∈ closedBall (0 : ℝ) r) :
      (lowerTwistOriginalSource (t,s) ∈ planeCoordinates ⁻¹' lens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = D.β (lowerTwistOriginalSource (t,s)) ∧
      Ψ.symm (D.β (lowerTwistOriginalSource (t,s))) = lowerTwistBaseline t s :=
    hBaseline₀ t (closedBall_subset_closedBall hLe ht) s (closedBall_subset_closedBall hLe hs)
  have hOldDisk (q) (hq : q ∈ lowerTwistClosedBox r) :
      Ψ q ∈ D.β '' (planeCoordinates ⁻¹' lens) ↔ q.1.2 = 0 ∧ q.2.2 = 0 ∧ 0 ≤ q.2.1 :=
    hOldDisk₀ q (hSub hq)
  obtain ⟨δ,h⟩ := nativeWhitneyGlobalIntegerTwistAtRoom X D.β Ψ r V (range S) forbidden m
    D.smooth (fun z hz => ⟨D.rank z hz,D.interiorImage z⟩) D.cleanFrontier
    hr hr8 hBox hRoom hAvoid hSphere hBaseline hOldDisk
  let fit := h.fit
  have hScale : 3*δ ≤ r := by
    have hp : ((1/2,3) : Plane) ∈ lowerTwistFitClosed := by norm_num [lowerTwistFitClosed]
    have hMem : δ*3 ∈ closedBall (0 : ℝ) r := (fit.fit_baseline hp).2.1
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg fit.pos.le (by norm_num))] at hMem
    linarith
  obtain ⟨hFixed,_,hNative,hQuot,hNonzero,_⟩ := nativeWhitneyTwistTransportedSectionTarget_holds
    X ι S g R E i j D Ψ ε r δ V m hrε hr8 hBox hSheet h
  refine ⟨hr,hrε,hr16,hBox,hCompact,hRoom,hBaseline,hOldDisk,δ,h,fit.pos,hScale,
    hFixed,hNative,hQuot,hNonzero,?_⟩
  intro u hu t z p
  have hq : (u,0) ∈ lowerTwistFitDomain := by
    change u ∈ Ioo (-1 : ℝ) 2 ∧ (0 : ℝ) ∈ Ioo (-1) 3
    exact ⟨⟨by linarith [hu.1],by linarith [hu.2]⟩,by norm_num [Set.mem_Ioo]⟩
  have hTimeClosed : t ∈ closedBall (1/2 : ℝ) r :=
    (fit.fit_baseline (lowerTwistFitDomain_subset_closed hq)).1.1
  have hTimeBall : t ∈ ball (1/2 : ℝ) ε := closedBall_subset_ball hrε hTimeClosed
  have hLower := mul_le_mul_of_nonneg_left (show -(1/2 : ℝ) ≤ u-1/2 by linarith [hu.1]) fit.pos.le
  have hUpper := mul_le_mul_of_nonneg_left (show u-1/2 ≤ (1/2 : ℝ) by linarith [hu.2]) fit.pos.le
  have htBounds : 47/96 ≤ t ∧ t ≤ 49/96 := ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
  have hCut : signedEdgePasteFinish D.η ≤ 47/96 := by
    unfold signedEdgePasteFinish originalJetLower originalPureLeftEnd
    linarith [D.etaSmall]
  have htMiddle : t ∈ Icc (signedEdgePasteFinish D.η) (1-signedEdgePasteFinish D.η) :=
    ⟨hCut.trans htBounds.1,by linarith [htBounds.2]⟩
  let a : unitInterval := ⟨t,⟨by linarith [htBounds.1],by linarith [htBounds.2]⟩⟩
  have hLowerRead : seamEdgeChart false (t,0) = diam t :=
    (nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).2.2 t
  have hz : z = planeCoordinates.symm (diam t) := by
    change planeCoordinates.symm (seamEdgeChart false (t,δ*0)) = _
    simpa only [mul_zero] using congrArg (fun q : Plane => planeCoordinates.symm q) hLowerRead
  let γ := D.eS ∘ D.Γ
  let mid : ℝ → VFour := fun t =>
    mfderiv TubeModel JFour D.ΦS (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0)
  let c₀ : ℝ → VFour := fun t => D.s₀ • signedEdgeCorner D.G₀ false t
  let c₁ : ℝ → VFour := fun t => D.s₁ • signedEdgeCorner D.G₁ false t
  have hOld : (D.lift (lowerFrontier a) : VFour) =
      signedEdgePaste D.η c₀ (fun t => (1 : ℝ) • mid t) c₁ t := (D.literalEdges a).1
  have hPure := closed_middle_of_signed_paste D.η t D.etaPos htMiddle c₀
    (fun t => (1 : ℝ) • mid t) c₁
  have hLift : D.lift (lowerFrontier a) = mfderiv LowerTwistModel JFour Ψ p lowerTwistSheetVector :=
    hOld.trans (hPure.trans ((one_smul ℝ _).trans (hSheet t hTimeBall).symm))
  obtain ⟨_,hNewBase,hOldBase,hChart,_⟩ := nativeWhitneyTwistBottomQuotientTarget_holds
    X D.β Ψ r V (range S) forbidden δ m hBox h u hq
  exact ⟨hq,hChart,hNewBase.trans hOldBase.symm,hOldBase.symm,a,rfl,hz.symm,hLift,hLift⟩

#print axioms nativeWhitneyTwistWholeBottomTarget_holds
end Poincare4D.ActualNativeWhitneyTwistWholeBottom
