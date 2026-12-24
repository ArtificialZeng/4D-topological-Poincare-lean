import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_35_SeamBudget4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_38_NativeSeamTransition4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A0_SeamTransition4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_02B_LogCollarStraighten4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The quantitative parameters of the seam model from the actual
disc-wide torus-to-base transition and a genuine smooth cutoff bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-- Choose the orientation correction without changing the prescribed
torus frame. The input-side normal reflection is handled separately
by the flipped-cap assembly. -/
theorem cdx25B2_seam_flip_orientation
    (A L : Euc 2 →L[ℝ] Euc 2) (hA : Bijective A) (hL : Bijective L) :
    ∃ flipW : Bool, 0 < LinearMap.det (A.comp (L.comp (tgReflY2D flipW))).toLinearMap := by
  let M := A.comp L
  have hM : Bijective M := hA.comp hL
  have hn : LinearMap.det M.toLinearMap ≠ 0 := by
    intro h0
    let E := LinearEquiv.ofBijective M.toLinearMap hM
    have he : E.symm.toLinearMap.comp M.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => E.symm_apply_apply v
    have hdet := congrArg LinearMap.det he
    rw [LinearMap.det_comp,h0,mul_zero,LinearMap.det_id] at hdet
    norm_num at hdet
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨false,?_⟩
    have hdet : LinearMap.det (tgReflY2D false).toLinearMap = -1 := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      simp [b,tgReflY2D,LinearMap.toMatrix_apply,EuclideanSpace.basisFun_apply]
    change 0 < LinearMap.det (M.comp (tgReflY2D false)).toLinearMap
    rw [show (M.comp (tgReflY2D false)).toLinearMap =
      M.toLinearMap.comp (tgReflY2D false).toLinearMap from rfl,LinearMap.det_comp,hdet]
    linarith
  · refine ⟨true,?_⟩
    have hId : tgReflY2D true = ContinuousLinearMap.id ℝ (Euc 2) := by
      ext v i
      fin_cases i <;> simp [tgReflY2D]
    change 0 < LinearMap.det (M.comp (tgReflY2D true)).toLinearMap
    rw [hId,ContinuousLinearMap.comp_id]
    exact hpos

structure Cdx25B2SeamEstimateData (T : Euc4 → Euc4) (W : Set Euc4) (p₀ a : Euc 2) where
  δ₀ : ℝ
  ε₀ : ℝ
  c_A : ℝ
  M_T : ℝ
  M_st : ℝ
  hδ : 0 < δ₀
  hε : 0 < ε₀
  hεle : ε₀ ≤ 1/4
  hc : 0 < c_A
  hM : 1 ≤ M_T
  hS : 1 ≤ M_st
  hSbound : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st
  hBox : childBAnnProdBox p₀ (2*δ₀) (1+2*ε₀) ⊆ W
  hBlock : ∀ q ∈ childBAnnProdBox p₀ δ₀ (1+ε₀),
    (∀ h : Euc 2, c_A*‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
    Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
    ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T
  hTaylor : ∀ q ∈ Metric.closedBall p₀ δ₀, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1+ε₀),
    ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q,v))).comp childBAnnInr4)‖ ≤
      M_T*(‖q-p₀‖+max 0 (‖v‖-1)) ∧
    ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q,v))).comp childBAnnInr4) -
      ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T*(‖q-p₀‖+max 0 (‖v‖-1)) ∧
    ‖euc4FstCLM (T (euc2ProdToEuc4 (q,v))) - a‖ ≤
      2*M_T*(‖q-p₀‖+(max 0 (‖v‖-1))^2) ∧
    ‖euc4SndCLM (T (euc2ProdToEuc4 (q,v))) - v‖ ≤
      2*M_T*(‖q-p₀‖+(max 0 (‖v‖-1))^2)

theorem cdx25B2_seam_estimate_data
    (T : Euc4 → Euc4) {W : Set Euc4} (hW : IsOpen W) (p₀ a : Euc 2)
    (hDisc : euc2ProdToEuc4 '' ({p₀} ×ˢ ClosedD2) ⊆ W)
    (hcd : ContDiffOn ℝ ∞ T W)
    (hbij : ∀ q ∈ W, Bijective (fderiv ℝ T q))
    (hSeam : ∀ v ∈ ClosedD2, T (euc2ProdToEuc4 (p₀,v)) = euc2ProdToEuc4 (a,v)) :
    Nonempty (Cdx25B2SeamEstimateData T W p₀ a) := by
  obtain ⟨_,δ,ε,c,M,hδ,hε,hεle,hc,hM,hBox,hBlock,hTaylor⟩ :=
    childBAnn_seamTransition_estimates T hW p₀ a hDisc hcd hbij hSeam
  obtain ⟨C,_,hC⟩ := SwarmV5Close.v5c_deriv_smoothTransition_bound
  exact ⟨{
    δ₀ := δ, ε₀ := ε, c_A := c, M_T := M, M_st := max 1 C
    hδ := hδ, hε := hε, hεle := hεle, hc := hc, hM := hM, hS := le_max_left _ _
    hSbound := fun t => (hC t).trans (le_max_right _ _)
    hBox := hBox, hBlock := hBlock, hTaylor := hTaylor }⟩

#print axioms cdx25B2_seam_flip_orientation
#print axioms cdx25B2_seam_estimate_data
end Poincare4DModern.Core
