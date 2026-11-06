import NativeWhitneyOriginalCornerColumnLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyOriginalCornerColumn
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open MixedCornerFrame (quarterTurn frameMap frameInvMap frameInvMap_frameMap)

private theorem real_line_apply (D : ℝ →L[ℝ] E2) (v : ℝ) : D v = v • D 1 := by
  simpa only [smul_eq_mul,mul_one] using D.map_smul v (1 : ℝ)

theorem nativeWhitneyOriginalCornerColumnTarget_holds :
    nativeWhitneyOriginalCornerColumnTarget := by
  intro X _ _ _ _ S g R Γ Δ rev C α β H B
  let q : Plane → E2 × E2 := fun p => (β p.2,α p.1)
  let v : Plane → E2 × E2 := fun p => (0,quarterTurn (fderiv ℝ α p.1 (1 : ℝ)))
  have hB : IsOpen B := isOpen_ball.prod isOpen_ball
  have hQTarget (p : Plane) (hp : p ∈ B) : q p ∈ C.chart.target := by
    have hRead : C.chart (H p) = q p := (C.read p hp).2
    rw [←hRead]
    exact C.chart.map_source (C.read p hp).1
  have hQ : ContinuousOn q B :=
    (C.beta_smooth.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp.2)).prodMk
      (C.alpha_smooth.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  have hEval : Continuous (fun D : ℝ →L[ℝ] E2 => D (1 : ℝ)) := by fun_prop
  have hVel : ContinuousOn (fun t : ℝ => fderiv ℝ α t (1 : ℝ)) (ball (0 : ℝ) C.radius) :=
    hEval.comp_continuousOn (C.alpha_smooth.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
  have hV : ContinuousOn v B :=
    continuousOn_const.prodMk ((quarterTurn.continuous.comp_continuousOn hVel).comp
      continuous_fst.continuousOn (fun _ hp => hp.1))
  let sec : Plane → TangentBundle CornerModel (E2 × E2) := fun p => ⟨q p,v p⟩
  have hSec : ContinuousOn sec B :=
    (tangentBundleModelSpaceHomeomorph CornerModel).symm.continuous.comp_continuousOn
      (hQ.prodMk hV)
  constructor
  · intro p hp
    have hTan : ContinuousAt (tangentMap CornerModel JFour C.chart.symm) (sec p) :=
      (C.chart.symm.contMDiffOn.contMDiffAt
        (C.chart.open_target.mem_nhds (hQTarget p hp))).continuousAt_tangentMap (by simp)
    exact (hTan.comp (hSec.continuousAt (hB.mem_nhds hp))).continuousWithinAt
  · intro p hp D A
    have ht := hQTarget p hp
    have hs : H p ∈ C.chart.source := (C.read p hp).1
    have hInv : C.chart ∘ C.chart.symm =ᶠ[𝓝 (q p)] id := by
      filter_upwards [C.chart.open_target.mem_nhds ht] with x hx
      exact C.chart.right_inv hx
    have hCol : A (originalNativeCornerColumn C p) = v p := by
      have hComp := mfderiv_comp_apply (q p)
        (C.chart.mdifferentiableAt (by simp) hs)
        (C.chart.symm.mdifferentiableAt (by simp) ht) (v p)
      change mfderiv CornerModel CornerModel (C.chart ∘ C.chart.symm) (q p) (v p) =
        A (originalNativeCornerColumn C p) at hComp
      rw [hInv.mfderiv_eq,mfderiv_id] at hComp
      exact hComp.symm
    have hDisk (w : Plane) :
        A (D w) = (w.2 • fderiv ℝ β p.2 (1 : ℝ),w.1 • fderiv ℝ α p.1 (1 : ℝ)) := by
      let L := ((fderiv ℝ β p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        ((fderiv ℝ α p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      have hα := (C.alpha_smooth.contDiffAt (isOpen_ball.mem_nhds hp.1)).differentiableAt (by simp)
      have hβ := (C.beta_smooth.contDiffAt (isOpen_ball.mem_nhds hp.2)).differentiableAt (by simp)
      have hF : HasFDerivAt q L p :=
        (hβ.hasFDerivAt.comp p hasFDerivAt_snd).prodMk (hα.hasFDerivAt.comp p hasFDerivAt_fst)
      have hMF : HasMFDerivAt planeModel CornerModel q p L := hF.hasMFDerivAt
      have hEq : C.chart ∘ H =ᶠ[𝓝 p] q := by
        filter_upwards [hB.mem_nhds hp] with y hy
        exact (C.read y hy).2
      have hComp := mfderiv_comp_apply p (C.chart.mdifferentiableAt (by simp) hs)
        ((C.smooth.contMDiffAt (hB.mem_nhds hp)).mdifferentiableAt (by simp)) w
      rw [hEq.mfderiv_eq,hMF.mfderiv] at hComp
      exact hComp.symm.trans (Prod.ext (real_line_apply _ _) (real_line_apply _ _))
    refine ⟨hCol,hDisk,?_⟩
    intro hz
    obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero D.range).mp hz
    let u := fderiv ℝ α p.1 (1 : ℝ)
    have hu : u ≠ 0 := (C.axis_rank _ hp.1).1
    have he : quarterTurn u = w.1 • u :=
      congrArg Prod.snd (hCol.symm.trans ((congrArg A hw).symm.trans (hDisk w)))
    have hf : frameMap u (0,1) = frameMap u (w.1,0) := by
      simpa [frameMap] using he
    have hin := congrArg (frameInvMap u) hf
    rw [frameInvMap_frameMap u hu,frameInvMap_frameMap u hu] at hin
    exact one_ne_zero (congrArg Prod.snd hin)

end Poincare4D.ActualNativeWhitneyOriginalCornerColumn
#print axioms Poincare4D.ActualNativeWhitneyOriginalCornerColumn.nativeWhitneyOriginalCornerColumnTarget_holds
