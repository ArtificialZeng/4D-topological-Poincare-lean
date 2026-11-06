import NativeWhitneyTerminalTubeAfterReplacementTarget
import NativeWhitneyTerminalTubeProtectedCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyTerminalTubeAfterReplacement
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOpenEdgeWhitney (VFour)
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySmoothSpliceTransport (correctedSpliceDisk correctedSpliceLift)
open ActualNativeWhitneyTerminalTubeProtected
  (terminalTubeFirstRead nativeWhitneyCorrectedFrameTubeAvoidCompactTarget_holds)

theorem nativeWhitneyTerminalTubeAfterReplacementTarget_holds :
    nativeWhitneyTerminalTubeAfterReplacementTarget := by
  intro X ι _ _ _ _ S g R E i j D C v w F P β O Q hFirst hQ hQFrontier hOCompact hOInterior hβ hEq hClean
  unfold terminalTubeAfterReplacementProperty
  intro d K
  have hJFrontier : (planeCoordinates ⁻¹' frontier lens) = frontier complexLens :=
    planeCoordinates.toHomeomorph.preimage_frontier lens
  have hFrontierOff (z : ℂ) (hz : z ∈ frontier complexLens) : z ∉ closure O :=
    fun hzo => hz.2 (hOInterior hzo)
  have hSupportOld : Disjoint (d '' closure O) (d '' frontier complexLens) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
    have hzJ : z ∈ planeCoordinates ⁻¹' frontier lens := hJFrontier.symm ▸ hz
    have hzEq := C.twist.whole_boundary_clean z hzJ x (interior_subset (hOInterior hx)) he
    exact hFrontierOff z hz (hzEq.symm ▸ hx)
  have hSupportNew : Disjoint (β '' closure O) (d '' frontier complexLens) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz,he⟩
    have hzEq := hClean z hz x (interior_subset (hOInterior hx))
      ((hEq (hFrontierOff z hz)).trans he)
    exact hFrontierOff z hz (hzEq.symm ▸ hx)
  have hKCompact : IsCompact K :=
    hQ.union ((hOCompact.image C.twist.smooth.continuous).union (hOCompact.image hβ.continuous))
  have hKFrontier : Disjoint K (d '' frontier complexLens) :=
    disjoint_union_left.mpr ⟨hQFrontier,disjoint_union_left.mpr ⟨hSupportOld,hSupportNew⟩⟩
  obtain ⟨P',hRestriction⟩ := nativeWhitneyCorrectedFrameTubeAvoidCompactTarget_holds
    X ι S g R E i j D C w F P K hKCompact hKFrontier
  let B := closure P'.W ×ˢ closedBall (0 : ℂ) P'.radius
  let f := P'.T.map ∘ P'.H
  have hAvoid : Disjoint (f '' B) K := hRestriction.2.2.2.2.2.2
  have hBaseOff : Disjoint (closure P'.W) (closure O) := by
    refine disjoint_left.mpr ?_
    intro z hz hzo
    have hf : d z ∈ f '' B :=
      ⟨(z,0),⟨hz,mem_closedBall_self P'.radius_pos.le⟩,P'.zero_exact z hz⟩
    exact disjoint_left.mp hAvoid hf (Or.inr (Or.inl ⟨z,hzo,rfl⟩))
  have hGerm (z : ℂ) (hz : z ∈ closure P'.W) : β =ᶠ[𝓝 z] d := by
    have hzo : z ∈ (closure O)ᶜ := fun hzO => disjoint_left.mp hBaseOff hz hzO
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzo] with y hy
    exact hEq hy
  have hZero (z : ℂ) (hz : z ∈ closure P'.W) : P'.T.map (P'.H (z,0)) = β z :=
    (P'.zero_exact z hz).trans ((hGerm z hz).eq_of_nhds).symm
  have hExterior : Disjoint (f '' B) (β '' (complexLens \ P'.U)) := by
    refine disjoint_left.mpr ?_
    rintro _ hIn ⟨z,hz,rfl⟩
    by_cases hzO : z ∈ closure O
    · exact disjoint_left.mp hAvoid hIn (Or.inr (Or.inr ⟨z,hzO,rfl⟩))
    · exact disjoint_left.mp P'.exterior_disjoint hIn ⟨z,hz,(hEq hzO).symm⟩
  have hRange (z : ℂ) (hz : z ∈ closure P'.W) :
      (mfderiv IPlane JFour d z).range = (mfderiv IPlane JFour β z).range := by
    have hd : (mfderiv IPlane JFour β z : ℂ →L[ℝ] VFour) = mfderiv IPlane JFour d z := by
      apply ContinuousLinearMap.ext
      intro a
      exact DFunLike.congr_fun (hGerm z hz).mfderiv_eq a
    exact congrArg (fun A : ℂ →L[ℝ] VFour => A.range) hd.symm
  have hQuotMk (z : ℂ) (hz : z ∈ closure P'.W) (a : VFour) :
      Submodule.quotEquivOfEq _ _ (hRange z hz) (Submodule.Quotient.mk a : DiskNormalQuotient d z) =
        (Submodule.Quotient.mk a : DiskNormalQuotient β z) :=
    Submodule.quotEquivOfEq_mk _ _ (hRange z hz) a
  refine ⟨P',hRestriction,hBaseOff,hGerm,hZero,hExterior,?_,?_⟩
  · intro z hz
    refine ⟨hRange z hz,fun a => ?_⟩
    have hv := congrArg (fun q : DiskNormalQuotient d z =>
      Submodule.quotEquivOfEq _ _ (hRange z hz) q) (P'.vertical_exact z a)
    exact (hQuotMk z hz
      (mfderiv IPlane JFour (fun u : ℂ => P'.T.map (P'.H ((z : ℂ),u))) 0 a)).symm.trans hv
  · intro p
    let z := frontierBase p
    have hzJ : (z : ℂ) ∈ planeCoordinates ⁻¹' frontier lens := by
      change planeCoordinates (planeCoordinates.symm p.val) ∈ frontier lens
      rw [planeCoordinates.apply_symm_apply]
      exact p.property
    have hz : (z : ℂ) ∈ closure P'.W := subset_closure (P'.frontier_in_base hzJ)
    have hFirst' : terminalTubeFirstRead v P' := by
      intro q
      change (⟨frontierBase q,Submodule.Quotient.mk
        (mfderiv IPlane JFour (fun a : ℂ => P'.T.map (P'.H (↑(frontierBase q),a))) 0 (1 : ℂ))⟩ :
          NormalTotal d complexLens) =
        ⟨frontierBase q,Submodule.Quotient.mk (correctedSpliceLift C v 1 q)⟩
      rw [hRestriction.1,hRestriction.2.1]
      exact hFirst q
    have hFiber := (Bundle.TotalSpace.mk_injective z) (hFirst' p)
    have hv := congrArg (fun q : DiskNormalQuotient d z =>
      Submodule.quotEquivOfEq _ _ (hRange z hz) q) hFiber
    have hFinal : (Submodule.Quotient.mk
        (mfderiv IPlane JFour (fun a : ℂ => P'.T.map (P'.H ((z : ℂ),a))) 0 (1 : ℂ)) :
          DiskNormalQuotient β z) = Submodule.Quotient.mk (correctedSpliceLift C v 1 p) := by
      exact ((hQuotMk z hz
        (mfderiv IPlane JFour (fun a : ℂ => P'.T.map (P'.H ((z : ℂ),a))) 0 (1 : ℂ))).symm.trans
        hv).trans (hQuotMk z hz (correctedSpliceLift C v 1 p))
    exact congrArg (fun q : DiskNormalQuotient β z =>
      (⟨z,q⟩ : NormalTotal β complexLens)) hFinal

theorem nativeWhitneyTerminalTubeAfterReplacementFromTubeTarget_holds :
    nativeWhitneyTerminalTubeAfterReplacementFromTubeTarget := by
  intro X ι _ _ _ _ S g R E i j D C v β O Q hTube hQ hQFrontier hOCompact hOInterior hβ hEq hClean d
  obtain ⟨w,F,P,hw,hNonzero,hFrontier,hFirst⟩ := hTube
  exact ⟨w,F,P,hw,hNonzero,hFrontier,hFirst,
    nativeWhitneyTerminalTubeAfterReplacementTarget_holds
      X ι S g R E i j D C v w F P β O Q hFirst hQ hQFrontier hOCompact hOInterior hβ hEq hClean⟩

end Poincare4D.ActualNativeWhitneyTerminalTubeAfterReplacement
#print axioms Poincare4D.ActualNativeWhitneyTerminalTubeAfterReplacement.nativeWhitneyTerminalTubeAfterReplacementTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyTerminalTubeAfterReplacement.nativeWhitneyTerminalTubeAfterReplacementFromTubeTarget_holds
