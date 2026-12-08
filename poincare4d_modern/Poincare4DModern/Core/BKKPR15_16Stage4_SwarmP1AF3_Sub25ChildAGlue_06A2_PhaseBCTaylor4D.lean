import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06A1B_PhaseBCContraction4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 06A2: Unified Phase-BC Taylor Blend
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06A2_PhaseBCTaylor4D`)

Constructs the unified Phase-BC regular 4D annulus map `Φ_BC` connecting Stage A's outer face
`(T₁(q_ex, r_mid • û) + δ_tor • A_T(q_ex, r_mid • û) (L w), r_mid • û)` at `‖u‖ = 1` smoothly,
regularly, and injectively to the exact torus-transition face
`T(q_ex + δ_tor • L w, r_end • û)` at `‖u‖ = 3/2`, via `sub25ChildAGlue_phaseBC_bij_and_inj`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section PhaseBCModel

private structure PhaseBCTaylorPack
    (T : Euc4 → Euc4) (q_ex : Euc 2) (χ_C : Euc 2 → ℝ) (c_A M_T δ_tor r_mid : ℝ) : Prop where
  hR1_dξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
    ∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun x =>
      euc4FstCLM (T (euc2ProdToEuc4 (q_ex + x, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 x))) L ξ ∧ ‖L‖ ≤ c_A / 4
  hR1_lip_ξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
    ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖(euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ₁, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
          euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 ξ₁))) -
        (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ₂, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
          euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 ξ₂)))‖ ≤ (c_A / 4) * ‖ξ₁ - ξ₂‖
  hR1_norm : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
    ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
      euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 ξ))‖ ≤ M_T * δ_tor ^ 2
  hR2_dξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
    ∃ L : Euc 2 →L[ℝ] Euc 2, HasFDerivAt (fun x =>
      euc4SndCLM (T (euc2ProdToEuc4 (q_ex + x, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) L ξ ∧ ‖L‖ ≤ M_T
  hR2_lip_ξ : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
    ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖(euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ₁, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) -
        (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ₂, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))‖ ≤ M_T * ‖ξ₁ - ξ₂‖
  hR2_norm : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
    ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤ M_T * δ_tor
  hF1_dv_bd : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
    DifferentiableAt ℝ (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) +
      euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ)) +
      χ_C w • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ)))) v ∧
    ‖fderiv ℝ (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) +
      euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ)) +
      χ_C w • (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ)))) v‖ ≤ c_A / (16 * M_T)
  hχR2_dv_bd : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
    DifferentiableAt ℝ (fun w => χ_C w • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) -
      euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w))))) v ∧
    ‖fderiv ℝ (fun w => χ_C w • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) -
      euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w))))) v‖ ≤ 1 / 4

private lemma sub25_phaseBC_taylor_pack
    {T : Euc4 → Euc4} {W_t : Set Euc4} {p₀ a : Euc 2}
    (hWt_open : IsOpen W_t) (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (Est : Cdx25B2SeamEstimateData T W_t p₀ a)
    {q_ex : Euc 2} (hqex : ‖q_ex - p₀‖ ≤ Est.δ₀ / 2)
    {e r_mid δ_tor : ℝ} (he0 : 0 < e) (hrmid1 : 1 < r_mid) (hrmid_le : r_mid ≤ 1 + Est.ε₀)
    (hδtor : 0 < δ_tor) (hδ_half : δ_tor ≤ Est.δ₀ / 2)
    (hδ_cA : δ_tor ≤ Est.c_A / (256 * Est.M_T ^ 2))
    (hδ_est : δ_tor ≤ e / (16 * Est.M_st * Est.M_T)) (hδ_MT : δ_tor ≤ 1 / (8 * Est.M_T))
    (hSmall1 : Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1)) ≤ min (1 / 8) (Est.c_A / (32 * Est.M_T)))
    {χ_C : Euc 2 → ℝ} (hχC_cd : ContDiff ℝ ∞ χ_C)
    (hχC_01 : ∀ v, 0 ≤ χ_C v ∧ χ_C v ≤ 1)
    (hχC_fd_bd : ∀ v, ‖fderiv ℝ χ_C v‖ ≤ 2 * Est.M_st / e) :
    PhaseBCTaylorPack T q_ex χ_C Est.c_A Est.M_T δ_tor r_mid := by
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hMst0 : 0 < Est.M_st := by linarith [Est.hS]
  have hqex_ball : q_ex ∈ Metric.closedBall p₀ Est.δ₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith [Est.hδ]
  have hMem_box : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      euc2ProdToEuc4 (q_ex + ξ, v) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := fun ξ hξ v hv => by
    refine ⟨(q_ex + ξ, v), ⟨Metric.mem_closedBall.mpr ?_, Metric.closedBall_subset_closedBall hrmid_le hv⟩, rfl⟩
    rw [dist_eq_norm, show q_ex + ξ - p₀ = (q_ex - p₀) + ξ by abel]
    exact (norm_add_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp hξ])
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (by simp)
  have hfdT_lip : ∀ z₁ ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀), ∀ z₂ ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀),
      ‖fderiv ℝ T z₁ - fderiv ℝ T z₂‖ ≤ Est.M_T * ‖z₁ - z₂‖ := by
    have hconv : Convex ℝ (childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀)) := by
      have hEq : childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) = s31cSeamBox p₀ Est.δ₀ (1 + Est.ε₀) := by
        ext z; constructor
        · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
          exact ⟨by simpa [childBAnn_euc4Fst_mk, dist_eq_norm] using Metric.mem_closedBall.mp hq,
            by simpa [childBAnn_euc4Snd_mk] using mem_closedBall_zero_iff.mp hv⟩
        · rintro ⟨h1, h2⟩
          exact ⟨euc4ToEuc2Prod z, ⟨Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using h1),
            mem_closedBall_zero_iff.mpr h2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      rw [hEq]; exact s31cSeamBox_convex p₀ Est.δ₀ (1 + Est.ε₀)
    intro z₁ hz₁ z₂ hz₂
    exact hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hfd_cd.contDiffAt (hWt_open.mem_nhds (Est.hBox (childBAnnProdBox_mono (by linarith [Est.hδ])
        (by linarith [Est.hε]) hz)))).differentiableAt (by simp))
      (fun z hz => (Est.hBlock z hz).2.2.2) hz₂ hz₁
  have hDiffT_box : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      DifferentiableAt ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) := fun ξ hξ v hv =>
    (hT_cd.contDiffAt (hWt_open.mem_nhds (Est.hBox (childBAnnProdBox_mono (by linarith [Est.hδ])
      (by linarith [Est.hε]) (hMem_box ξ hξ v hv))))).differentiableAt (by simp)
  -- Explicit derivatives w.r.t. `ξ` (no `Classical.choose`):
  have hR1_fd (v : Euc 2) (hv : v ∈ Metric.closedBall (0 : Euc 2) r_mid)
      (ξ : Euc 2) (hξ : ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor) :
      HasFDerivAt (fun x => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + x, v))) -
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 x)))
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
          fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)) ξ := by
    have h1 := ((euc4FstCLM.hasFDerivAt.comp _ ((hDiffT_box ξ hξ v hv).hasFDerivAt.comp ξ
      (childBAnn_hasFDerivAt_prod_inl q_ex v ξ))).sub_const _).sub
      (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)).hasFDerivAt
    exact h1.congr_fderiv (by ext h; simp)
  have hR1_fd_norm (v : Euc 2) (hv : v ∈ Metric.closedBall (0 : Euc 2) r_mid)
      (ξ : Euc 2) (hξ : ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor) :
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) -
        fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)‖ ≤ Est.M_T * δ_tor := by
    refine (childBAnn_opNorm_fst_inl _).trans
      ((hfdT_lip _ (hMem_box ξ hξ v hv) _ (by simpa using hMem_box 0 (mem_closedBall_self hδtor.le) v hv)).trans ?_)
    rw [childBAnn_euc4_dist_inl]; exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) hMT0.le
  have hMTδ_cA4 : Est.M_T * δ_tor ≤ Est.c_A / 4 := by
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * Est.M_T ^ 2)).mp hδ_cA
    nlinarith only [h2, Est.hM, Est.hc]
  have hR1_lip : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖(euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ₁, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
            euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 ξ₁))) -
          (euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ₂, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
            euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 ξ₂)))‖ ≤ (Est.c_A / 4) * ‖ξ₁ - ξ₂‖ :=
    fun v hv ξ₁ hξ₁ ξ₂ hξ₂ =>
      (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (hR1_fd v hv x hx).differentiableAt)
        (fun x hx => by rw [(hR1_fd v hv x hx).fderiv]; exact (hR1_fd_norm v hv x hx).trans hMTδ_cA4) hξ₂ hξ₁
  have hR1_norm : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 ξ))‖ ≤ Est.M_T * δ_tor ^ 2 := by
    intro v hv ξ hξ
    have hm := (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
      (f := fun x => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + x, v))) - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))) (childBAnnInl4 x))) (C := Est.M_T * δ_tor)
      (fun x hx => (hR1_fd v hv x hx).differentiableAt)
      (fun x hx => by rw [(hR1_fd v hv x hx).fderiv]; exact hR1_fd_norm v hv x hx)
      (mem_closedBall_self hδtor.le) hξ
    simp only [add_zero, map_zero, sub_self, sub_zero] at hm
    nlinarith only [hm, mem_closedBall_zero_iff.mp hξ, hMT0, hδtor]
  have hR2_fd (v : Euc 2) (hv : v ∈ Metric.closedBall (0 : Euc 2) r_mid)
      (ξ : Euc 2) (hξ : ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor) :
      HasFDerivAt (fun x => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + x, v))) -
        euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))
        (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInl4)) ξ :=
    (euc4SndCLM.hasFDerivAt.comp _ ((hDiffT_box ξ hξ v hv).hasFDerivAt.comp ξ
      (childBAnn_hasFDerivAt_prod_inl q_ex v ξ))).sub_const _
  have hR2_lip : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∀ ξ₁ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ ξ₂ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
        ‖(euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ₁, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))) -
          (euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ₂, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))))‖ ≤ Est.M_T * ‖ξ₁ - ξ₂‖ :=
    fun v hv ξ₁ hξ₁ ξ₂ hξ₂ =>
      (convex_closedBall (0 : Euc 2) δ_tor).norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => (hR2_fd v hv x hx).differentiableAt)
        (fun x hx => by
          rw [(hR2_fd v hv x hx).fderiv]
          exact (childBAnn_opNorm_snd_inl _).trans (Est.hBlock _ (hMem_box x hx v hv)).2.2.1) hξ₂ hξ₁
  have hR2_norm : ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid, ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor,
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))‖ ≤ Est.M_T * δ_tor := by
    intro v hv ξ hξ
    have h1 := hR2_lip v hv ξ hξ 0 (mem_closedBall_self hδtor.le)
    simp only [add_zero, sub_self, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) hMT0.le)
  have hAT_dv (ξ : Euc 2) (hξ : ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor) (v : Euc 2) (hv : v ∈ Metric.closedBall (0 : Euc 2) r_mid) :
      DifferentiableAt ℝ (fun w => euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ))) v ∧
      ‖fderiv ℝ (fun w => euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ))) v‖ ≤ Est.M_T * δ_tor := by
    have hq_mem := hMem_box 0 (mem_closedBall_self hδtor.le) v hv
    simp only [add_zero] at hq_mem
    have hfd_d := (hfd_cd.contDiffAt (hWt_open.mem_nhds (Est.hBox (childBAnnProdBox_mono (by linarith [Est.hδ])
      (by linarith [Est.hε]) hq_mem)))).differentiableAt (by simp)
    have hcomp_d : HasFDerivAt (fun w => euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ)))
        (euc4FstCLM.comp (((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).comp
          ((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)))) v :=
      euc4FstCLM.hasFDerivAt.comp _ ((ContinuousLinearMap.apply ℝ Euc4 (childBAnnInl4 ξ)).hasFDerivAt.comp _
        (hfd_d.hasFDerivAt.comp v (childBAnn_hasFDerivAt_prod_inr q_ex v)))
    refine ⟨hcomp_d.differentiableAt, ?_⟩
    rw [hcomp_d.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => (childBAnn_euc4Fst_norm_le _).trans ?_
    change ‖((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)) (childBAnnInl4 ξ)‖ ≤ _
    have h1 : ‖childBAnnInr4 h‖ ≤ ‖h‖ := (ContinuousLinearMap.le_opNorm childBAnnInr4 h).trans
      (by simpa using mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inr4 (norm_nonneg h))
    have h2 : ‖childBAnnInl4 ξ‖ ≤ δ_tor := (ContinuousLinearMap.le_opNorm childBAnnInl4 ξ).trans
      ((mul_le_mul_of_nonneg_right childBAnn_clm_opNorm_le_one_inl4 (norm_nonneg ξ)).trans
        (by simpa using mem_closedBall_zero_iff.mp hξ))
    calc ‖((fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)) (childBAnnInl4 ξ)‖
        ≤ ‖(fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))) (childBAnnInr4 h)‖ * ‖childBAnnInl4 ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ T) (euc2ProdToEuc4 (q_ex, v))‖ * ‖childBAnnInr4 h‖) * ‖childBAnnInl4 ξ‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (Est.M_T * ‖h‖) * δ_tor :=
          mul_le_mul (mul_le_mul (Est.hBlock _ hq_mem).2.2.2 h1 (norm_nonneg _) hMT0.le) h2 (norm_nonneg _) (by positivity)
      _ = Est.M_T * δ_tor * ‖h‖ := by ring
  refine ⟨fun v hv ξ hξ => ⟨_, hR1_fd v hv ξ hξ, (hR1_fd_norm v hv ξ hξ).trans hMTδ_cA4⟩,
    hR1_lip, hR1_norm,
    fun v hv ξ hξ => ⟨_, hR2_fd v hv ξ hξ, (childBAnn_opNorm_snd_inl _).trans (Est.hBlock _ (hMem_box ξ hξ v hv)).2.2.1⟩,
    hR2_lip, hR2_norm, ?_, ?_⟩
  · intro ξ hξ v hv
    have hT1_d : HasFDerivAt (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))))
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v :=
      euc4FstCLM.hasFDerivAt.comp _ ((by simpa using hDiffT_box 0 (mem_closedBall_self hδtor.le) v hv).hasFDerivAt.comp v
        (childBAnn_hasFDerivAt_prod_inr q_ex v))
    have hT1ξ_d : HasFDerivAt (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))))
        (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4)) v :=
      euc4FstCLM.hasFDerivAt.comp _ ((hDiffT_box ξ hξ v hv).hasFDerivAt.comp v
        (childBAnn_hasFDerivAt_prod_inr (q_ex + ξ) v))
    have hATd := hAT_dv ξ hξ v hv
    have hR1_dv_d := (hT1ξ_d.sub hT1_d).sub hATd.1.hasFDerivAt
    have hR1_dv_bd : ‖fderiv ℝ (fun w => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))) -
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex, w))) -
        euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, w))) (childBAnnInl4 ξ))) v‖ ≤ 2 * Est.M_T * δ_tor := by
      rw [hR1_dv_d.fderiv]
      have hsub : euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
          euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) =
          euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) - fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) := by
        ext h; simp
      have h1 : ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
          euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤ Est.M_T * δ_tor := by
        rw [hsub]
        refine (childBAnn_opNorm_fst_inr _).trans
          ((hfdT_lip _ (hMem_box ξ hξ v hv) _ (by simpa using hMem_box 0 (mem_closedBall_self hδtor.le) v hv)).trans ?_)
        rw [childBAnn_euc4_dist_inl]; exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) hMT0.le
      exact (norm_sub_le _ _).trans (by linarith [hATd.2])
    have htot_d := (hT1_d.add hATd.1.hasFDerivAt).add ((hχC_cd.differentiable (by simp) v).hasFDerivAt.smul hR1_dv_d)
    refine ⟨htot_d.differentiableAt, ?_⟩
    rw [htot_d.fderiv]
    have hv_eps : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) := Metric.closedBall_subset_closedBall hrmid_le hv
    have hT1_bd : ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤ Est.c_A / (32 * Est.M_T) := by
      have hmax : max 0 (‖v‖ - 1) ≤ r_mid - 1 := max_le (by linarith) (by linarith [mem_closedBall_zero_iff.mp hv])
      exact ((Est.hTaylor q_ex hqex_ball v hv_eps).1.trans
        (mul_le_mul_of_nonneg_left (by linarith) hMT0.le)).trans (hSmall1.trans (min_le_right _ _))
    have hχ1_bd : ‖(fderiv ℝ χ_C v).smulRight _‖ ≤ Est.M_T * δ_tor / 8 := by
      have h1 := (childBAnn_opNorm_smulRight_le _ _).trans
        (mul_le_mul (hχC_fd_bd v) (hR1_norm v hv ξ hξ) (norm_nonneg _) (by positivity))
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Est.M_st * Est.M_T)).mp hδ_est
      have h3 : (2 * Est.M_st / e) * (Est.M_T * δ_tor ^ 2) ≤ (Est.M_T * δ_tor) / 8 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ he0 (by norm_num : (0 : ℝ) < 8)]
        nlinarith only [h2, Est.hM, hδtor, hMst0]
      exact h1.trans h3
    have hχ2_bd : ‖χ_C v • _‖ ≤ 2 * Est.M_T * δ_tor := by
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans (by rw [← hR1_dv_d.fderiv]; exact hR1_dv_bd)
    have hMTδ : Est.M_T * δ_tor ≤ Est.c_A / (256 * Est.M_T) := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * Est.M_T ^ 2)).mp hδ_cA
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 256 * Est.M_T)]; nlinarith only [h1, hMT0]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
      (by linarith [hT1_bd, hATd.2, hχ2_bd, hχ1_bd, hMTδ])
  · intro ξ hξ v hv
    have hT2_d : HasFDerivAt (fun w => euc4SndCLM (T (euc2ProdToEuc4 (q_ex, w))))
        (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)) v :=
      euc4SndCLM.hasFDerivAt.comp _ ((by simpa using hDiffT_box 0 (mem_closedBall_self hδtor.le) v hv).hasFDerivAt.comp v
        (childBAnn_hasFDerivAt_prod_inr q_ex v))
    have hT2ξ_d : HasFDerivAt (fun w => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, w))))
        (euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4)) v :=
      euc4SndCLM.hasFDerivAt.comp _ ((hDiffT_box ξ hξ v hv).hasFDerivAt.comp v
        (childBAnn_hasFDerivAt_prod_inr (q_ex + ξ) v))
    have hR2_dv_d := hT2ξ_d.sub hT2_d
    have hR2_dv_bd : ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
        euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤ Est.M_T * δ_tor := by
      have hsub : euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v))).comp childBAnnInr4) -
          euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) =
          euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex + ξ, v)) - fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) := by
        ext h; simp
      rw [hsub]
      refine (childBAnn_opNorm_snd_inr _).trans
        ((hfdT_lip _ (hMem_box ξ hξ v hv) _ (by simpa using hMem_box 0 (mem_closedBall_self hδtor.le) v hv)).trans ?_)
      rw [childBAnn_euc4_dist_inl]; exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hξ) hMT0.le
    have hχR2_d := (hχC_cd.differentiable (by simp) v).hasFDerivAt.smul hR2_dv_d
    refine ⟨hχR2_d.differentiableAt, ?_⟩
    rw [hχR2_d.fderiv]
    have h1 : ‖χ_C v • _‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v).1]
      have hMT18 : Est.M_T * δ_tor ≤ 1 / 8 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Est.M_T)).mp hδ_MT; linarith
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v).2).trans hR2_dv_bd).trans hMT18
    have h2 : ‖(fderiv ℝ χ_C v).smulRight _‖ ≤ 1 / 8 := by
      have ha := (childBAnn_opNorm_smulRight_le _ _).trans
        (mul_le_mul (hχC_fd_bd v) (hR2_norm v hv ξ hξ) (norm_nonneg _) (by positivity))
      have hb := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Est.M_st * Est.M_T)).mp hδ_est
      have hc : (2 * Est.M_st / e) * (Est.M_T * δ_tor) ≤ 1 / 8 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ he0 (by norm_num : (0 : ℝ) < 8)]; linarith
      exact ha.trans hc
    exact (norm_add_le _ _).trans (by linarith)

/-- **Unified Phase-BC Seam Model (`sub25ChildAGlue_phaseBC_4D`)**:
Bridges Stage A's outer face `(T₁(q_ex, r_mid • û) + δ_tor • A_T(q_ex, r_mid • û) (L w), r_mid • û)`
at `‖u‖ = 1` smoothly, regularly, and injectively to exact `T(q_ex + δ_tor • L w, r_end • û)` at
`‖u‖ = 3/2`, with explicit normal-radius bounds and inner-band exact-`T` agreement. -/
theorem sub25ChildAGlue_phaseBC_4D
    {T : Euc4 → Euc4} {W_t : Set Euc4} {p₀ a : Euc 2}
    (hWt_open : IsOpen W_t) (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (Est : Cdx25B2SeamEstimateData T W_t p₀ a)
    {q_ex : Euc 2} (hqex : ‖q_ex - p₀‖ ≤ Est.δ₀ / 2)
    (sgnL : Bool) {e r_end : ℝ}
    (he0 : 0 < e) (hrend : 1 < r_end) (hrmid_le : r_end + 2 * e ≤ 1 + Est.ε₀)
    (hSmall1 : Est.M_T * (‖q_ex - p₀‖ + (r_end + 2 * e - 1)) ≤ min (1 / 8) (Est.c_A / (32 * Est.M_T)))
    (hSmall2 : (2 * Est.M_st / e) * (2 * Est.M_T * (‖q_ex - p₀‖ + (r_end + 2 * e - 1) ^ 2)) ≤ 1 / 8) :
    let r_mid := r_end + 2 * e
    ∃ δ_max : ℝ, 0 < δ_max ∧ ∀ {δ_tor : ℝ}, 0 < δ_tor → δ_tor ≤ δ_max →
      ∃ (U : Set Euc4) (Φ : Euc4 → Euc4),
        IsOpen U ∧ cdx25B_annulus ⊆ U ∧ ContDiffOn ℝ ∞ Φ U ∧
        (∀ z ∈ U, Function.Bijective (fderiv ℝ Φ z)) ∧
        Set.InjOn Φ cdx25B_annulus ∧
        (∀ q : attachingRegion,
          Φ (handleToEuc4 q.1) =
            euc2ProdToEuc4
              (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) +
                δ_tor • ((s31cSeamAT T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))).comp (s31cSeamL sgnL)) q.1.2.1,
               r_mid • q.1.1.1)) ∧
        (∀ q : attachingRegion,
          Φ (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            T (euc2ProdToEuc4 (q_ex + δ_tor • s31cSeamL sgnL q.1.2.1, r_end • q.1.1.1))) ∧
        (∀ z ∈ cdx25B_annulus,
          let v_z := sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)
          ‖(euc4ToEuc2Prod (Φ z)).1 - a‖ ≤
            2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) + 2 * Est.M_T * δ_tor ∧
          ‖(euc4ToEuc2Prod (Φ z)).2 - v_z‖ ≤
            2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) + Est.M_T * δ_tor ∧
          (r_mid - e / 4 ≤ ‖v_z‖ → (euc4ToEuc2Prod (Φ z)).2 = v_z) ∧
          (‖v_z‖ ≤ r_end + e / 4 →
            Φ z = T (euc2ProdToEuc4 (q_ex + δ_tor • s31cSeamL sgnL (euc4SndCLM z), v_z)))) := by
  intro r_mid
  let r_mid₁ := r_end + e
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hMst0 : 0 < Est.M_st := by linarith [Est.hS]
  let δ_max : ℝ := min (min (Est.δ₀ / 2) (Est.c_A / (256 * Est.M_T ^ 2)))
    (min (e / (16 * Est.M_st * Est.M_T)) (1 / (8 * Est.M_T)))
  have hδmax0 : 0 < δ_max :=
    lt_min (lt_min (half_pos Est.hδ) (div_pos Est.hc (by positivity)))
      (lt_min (div_pos he0 (by positivity)) (div_pos one_pos (by positivity)))
  refine ⟨δ_max, hδmax0, fun {δ_tor} hδtor hδ_le => ?_⟩
  have hδ_half : δ_tor ≤ Est.δ₀ / 2 := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_cA : δ_tor ≤ Est.c_A / (256 * Est.M_T ^ 2) := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_est : δ_tor ≤ e / (16 * Est.M_st * Est.M_T) := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_MT : δ_tor ≤ 1 / (8 * Est.M_T) := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hqex_ball : q_ex ∈ Metric.closedBall p₀ Est.δ₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith [Est.hδ]
  obtain ⟨hψ_cd, hψ_d, hψ_bilip, hψ_lo_eq, hψ_hi_eq, hψ_dist⟩ :=
    childBAnn_seamTransition_normalBlend_diffeo T hWt_open hT_cd Est.hBox
      Est.hδ Est.hε Est.hM Est.hS Est.hSbound hqex_ball (by dsimp only [r_mid₁]; linarith)
      (by dsimp only [r_mid, r_mid₁]; linarith) hrmid_le
      (fun v hv => (Est.hTaylor q_ex hqex_ball v hv).2.1)
      (fun v hv => (Est.hTaylor q_ex hqex_ball v hv).2.2.2)
      (hSmall1.trans (min_le_left _ _))
      (by convert hSmall2 using 2; dsimp only [r_mid, r_mid₁]; ring)
  let χ_B : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_mid₁ + (r_mid - r_mid₁) / 4)) / ((r_mid - r_mid₁) / 2))
  let ψ : Euc 2 → Euc 2 := fun v => v + χ_B v • (euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v)
  obtain ⟨hχC_cd, hχC_01, hχC_1, hχC_0, hχC_fd⟩ :=
    childBAnn_radialCutoff_props (r_a := r_end + e / 4) (r_b := r_end + 3 * e / 4) (M_st := Est.M_st)
      (by linarith) (by linarith) Est.hSbound hMst0.le
  let χ_C : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (r_end + e / 4)) / (r_end + 3 * e / 4 - (r_end + e / 4)))
  have hχC_fd_bd (v : Euc 2) : ‖fderiv ℝ χ_C v‖ ≤ 2 * Est.M_st / e := by
    have h1 := hχC_fd v
    have hsub : r_end + 3 * e / 4 - (r_end + e / 4) = e / 2 := by ring
    rw [hsub, div_div_eq_mul_div, mul_comm Est.M_st 2] at h1; exact h1
  have hPack := sub25_phaseBC_taylor_pack hWt_open hT_cd Est hqex he0 (by dsimp only [r_mid]; linarith) hrmid_le
    hδtor hδ_half hδ_cA hδ_est hδ_MT hSmall1 hχC_cd hχC_01 hχC_fd_bd
  let T₁ : Euc 2 → Euc 2 := fun v => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))
  let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
  let R₁ : Euc 2 → Euc 2 → Euc 2 := fun ξ v => euc4FstCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - T₁ v - A_T v ξ
  let R₂ : Euc 2 → Euc 2 → Euc 2 := fun ξ v => euc4SndCLM (T (euc2ProdToEuc4 (q_ex + ξ, v))) - euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v)))
  let Ψ_BC : Euc4 → Euc4 := fun p =>
    let ξ := euc4FstCLM p; let v := euc4SndCLM p
    euc2ProdToEuc4 (T₁ v + A_T v ξ + χ_C v • R₁ ξ v, ψ v + χ_C v • R₂ ξ v)
  let U_0 : Set Euc4 := (euc4FstCLM ⁻¹' Metric.ball (0 : Euc 2) (3 * Est.δ₀ / 2)) ∩
    (euc4SndCLM ⁻¹' Metric.ball (0 : Euc 2) (1 + 2 * Est.ε₀))
  have hU0_open : IsOpen U_0 :=
    (Metric.isOpen_ball.preimage euc4FstCLM.continuous).inter (Metric.isOpen_ball.preimage euc4SndCLM.continuous)
  have hBox_U0 : childBAnnProdBox 0 δ_tor r_mid ⊆ U_0 := by
    rintro _ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩
    exact ⟨by simp only [mem_preimage, childBAnn_euc4Fst_mk, mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hξ, hδ_half, Est.hδ],
      by simp only [mem_preimage, childBAnn_euc4Snd_mk, mem_ball_zero_iff]; linarith [mem_closedBall_zero_iff.mp hv, hrmid_le, Est.hε]⟩
  have hMem_W : ∀ ξ ∈ Metric.ball (0 : Euc 2) (3 * Est.δ₀ / 2), ∀ v ∈ Metric.ball (0 : Euc 2) (1 + 2 * Est.ε₀),
      euc2ProdToEuc4 (q_ex + ξ, v) ∈ W_t := fun ξ hξ v hv => by
    apply Est.hBox
    refine ⟨(q_ex + ξ, v), ⟨Metric.mem_closedBall.mpr ?_, Metric.ball_subset_closedBall hv⟩, rfl⟩
    rw [dist_eq_norm, show q_ex + ξ - p₀ = (q_ex - p₀) + ξ by abel]
    exact (norm_add_le _ _).trans (by linarith [mem_ball_zero_iff.mp hξ])
  have hMem_box : ∀ ξ ∈ Metric.closedBall (0 : Euc 2) δ_tor, ∀ v ∈ Metric.closedBall (0 : Euc 2) r_mid,
      euc2ProdToEuc4 (q_ex + ξ, v) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) := fun ξ hξ v hv => by
    refine ⟨(q_ex + ξ, v), ⟨Metric.mem_closedBall.mpr ?_, Metric.closedBall_subset_closedBall hrmid_le hv⟩, rfl⟩
    rw [dist_eq_norm, show q_ex + ξ - p₀ = (q_ex - p₀) + ξ by abel]
    exact (norm_add_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp hξ])
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ_BC U_0 := by
    have hfdT_cd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (by simp)
    have hq_cd : ContDiffOn ℝ ∞ (fun p : Euc4 => euc2ProdToEuc4 (q_ex, euc4SndCLM p)) U_0 :=
      euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (contDiffOn_const.prodMk euc4SndCLM.contDiff.contDiffOn)
    have hqξ_cd : ContDiffOn ℝ ∞ (fun p : Euc4 => euc2ProdToEuc4 (q_ex + euc4FstCLM p, euc4SndCLM p)) U_0 :=
      euc2ProdToEuc4CLM.contDiff.comp_contDiffOn ((contDiffOn_const.add euc4FstCLM.contDiff.contDiffOn).prodMk euc4SndCLM.contDiff.contDiffOn)
    have hTq_cd : ContDiffOn ℝ ∞ (fun p : Euc4 => T (euc2ProdToEuc4 (q_ex, euc4SndCLM p))) U_0 :=
      hT_cd.comp hq_cd fun p hp => hMem_W 0 (mem_ball_zero_iff.mpr (by linarith [Est.hδ])) _ hp.2
    have hTqξ_cd : ContDiffOn ℝ ∞ (fun p : Euc4 => T (euc2ProdToEuc4 (q_ex + euc4FstCLM p, euc4SndCLM p))) U_0 :=
      hT_cd.comp hqξ_cd fun p hp => hMem_W _ hp.1 _ hp.2
    have hATξ_cd : ContDiffOn ℝ ∞ (fun p : Euc4 => A_T (euc4SndCLM p) (euc4FstCLM p)) U_0 :=
      euc4FstCLM.contDiff.comp_contDiffOn
        ((hfdT_cd.comp hq_cd fun p hp => hMem_W 0 (mem_ball_zero_iff.mpr (by linarith [Est.hδ])) _ hp.2).clm_apply
          (childBAnnInl4.comp euc4FstCLM).contDiff.contDiffOn)
    have hT1_cd : ContDiffOn ℝ ∞ (fun p : Euc4 => T₁ (euc4SndCLM p)) U_0 := euc4FstCLM.contDiff.comp_contDiffOn hTq_cd
    have hR1_cd : ContDiffOn ℝ ∞ (fun p : Euc4 => R₁ (euc4FstCLM p) (euc4SndCLM p)) U_0 :=
      ((euc4FstCLM.contDiff.comp_contDiffOn hTqξ_cd).sub hT1_cd).sub hATξ_cd
    have hR2_cd : ContDiffOn ℝ ∞ (fun p : Euc4 => R₂ (euc4FstCLM p) (euc4SndCLM p)) U_0 :=
      (euc4SndCLM.contDiff.comp_contDiffOn hTqξ_cd).sub (euc4SndCLM.contDiff.comp_contDiffOn hTq_cd)
    have hχ_p : ContDiffOn ℝ ∞ (fun p : Euc4 => χ_C (euc4SndCLM p)) U_0 := hχC_cd.comp_contDiffOn euc4SndCLM.contDiff.contDiffOn
    have hψ_p : ContDiffOn ℝ ∞ (fun p : Euc4 => ψ (euc4SndCLM p)) U_0 := hψ_cd.comp euc4SndCLM.contDiff.contDiffOn fun p hp => hp.2
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((hT1_cd.add hATξ_cd).add (hχ_p.smul hR1_cd)).prodMk (hψ_p.add (hχ_p.smul hR2_cd)))
  have hBC := sub25ChildAGlue_phaseBC_bij_and_inj Est.hc Est.hM hU0_open hBox_U0 hΨ_cd hχC_01
    (fun v hv => (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
      (by linarith [mem_closedBall_zero_iff.mp hv, hrmid_le, Est.hε])))).differentiableAt (by simp))
    (fun v hv => (hψ_d v hv).2.1) hψ_bilip
    (fun v hv => (Est.hBlock _ (by simpa using hMem_box 0 (mem_closedBall_self hδtor.le) v hv)).1)
    (fun ξ v => by simp [Ψ_BC, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk])
    hPack.hR1_dξ hPack.hR1_lip_ξ hPack.hR2_dξ hPack.hR2_lip_ξ hPack.hF1_dv_bd hPack.hχR2_dv_bd
  obtain ⟨hUrev_open, hUrev_sub, hrev_cd, hrev_bij, hrev_inj⟩ :=
    sub25ChildAGlue_radialReverse2D_regular (by linarith : (0 : ℝ) < r_end) (by dsimp only [r_mid]; linarith)
  let rev := sub25ChildAGlue_radialRev2D r_end r_mid
  let U_rev : Set (Euc 2) := {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 1 + r_mid / (2 * (r_mid - r_end))}
  let P_in : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (δ_tor • s31cSeamL sgnL (euc4SndCLM z), rev (euc4FstCLM z))
  let U_in : Set Euc4 := (euc4FstCLM ⁻¹' U_rev) ∩ P_in ⁻¹' (U_0 ∩ {p | Function.Bijective (fderiv ℝ Ψ_BC p)})
  have hPin_cd : ContDiffOn ℝ ∞ P_in (euc4FstCLM ⁻¹' U_rev) :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      (((contDiff_const.smul ((s31cSeamL sgnL).comp euc4SndCLM).contDiff).contDiffOn).prodMk
        (hrev_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz))
  have hPin_bij : ∀ z ∈ euc4FstCLM ⁻¹' U_rev, Function.Bijective (fderiv ℝ P_in z) := by
    intro z hz
    have hrev_d := ((hrev_cd.contDiffAt (hUrev_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hP_d : HasFDerivAt P_in
        (euc2ProdToEuc4CLM.comp ((δ_tor • ((s31cSeamL sgnL).comp euc4SndCLM)).prod
          ((fderiv ℝ rev (euc4FstCLM z)).comp euc4FstCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z
        ((δ_tor • ((s31cSeamL sgnL).comp euc4SndCLM)).hasFDerivAt.prodMk (hrev_d.comp z euc4FstCLM.hasFDerivAt))
    suffices hinj : Function.Injective (fderiv ℝ P_in z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [hP_d.fderiv, injective_iff_map_eq_zero]; intro h hh
    have h1 : δ_tor • s31cSeamL sgnL (euc4SndCLM h) = 0 := by simpa [childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hh
    have h2 : fderiv ℝ rev (euc4FstCLM z) (euc4FstCLM h) = 0 := by simpa [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hh
    have hw0 : euc4SndCLM h = 0 := (injective_iff_map_eq_zero _).mp (s31cSeamL_bijective sgnL).1 _
      (smul_right_injective (Euc 2) hδtor.ne' (by simpa using h1))
    have hu0 : euc4FstCLM h = 0 := (injective_iff_map_eq_zero _).mp (hrev_bij _ hz).1 _ h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (euc4FstCLM h, euc4SndCLM h) = 0
    rw [hu0, hw0]; exact map_zero euc2ProdToEuc4CLM
  have hPin_box : ∀ z ∈ cdx25B_annulus, P_in z ∈ childBAnnProdBox 0 δ_tor r_mid := fun z hz => by
    have hu1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu_rev := hUrev_sub ⟨hz.1, hz.2.1⟩
    refine ⟨(δ_tor • s31cSeamL sgnL (euc4SndCLM z), rev (euc4FstCLM z)), ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    · rw [norm_smul, Real.norm_of_nonneg hδtor.le, s31cSeamL_norm]; exact mul_le_of_le_one_right hδtor.le hz.2.2
    · rw [sub25ChildAGlue_radialRev2D_norm (by linarith) (by dsimp only [r_mid]; linarith) hu_rev.1 hu_rev.2]
      nlinarith only [hu1, he0]
  have hUin_open : IsOpen U_in :=
    hPin_cd.continuousOn.isOpen_inter_preimage (hUrev_open.preimage euc4FstCLM.continuous)
      (childBAnn_isOpen_bij_fderiv4D hU0_open hΨ_cd)
  have hUin_sub : cdx25B_annulus ⊆ U_in := fun z hz =>
    ⟨hUrev_sub ⟨hz.1, hz.2.1⟩, hBox_U0 (hPin_box z hz), hBC.1 _ (hPin_box z hz)⟩
  let Φ : Euc4 → Euc4 := Ψ_BC ∘ P_in
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_in := hΨ_cd.comp (hPin_cd.mono inter_subset_left) fun z hz => hz.2.1
  have hΦ_bij : ∀ z ∈ U_in, Function.Bijective (fderiv ℝ Φ z) := fun z hz => by
    have h1 := ((hΨ_cd.contDiffAt (hU0_open.mem_nhds hz.2.1)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hPin_cd.contDiffAt ((hUrev_open.preimage euc4FstCLM.continuous).mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
    rw [(h1.comp z h2).fderiv]; exact hz.2.2.comp (hPin_bij z hz.1)
  have hΦ_inj : Set.InjOn Φ cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hp := hBC.2 (hPin_box z₁ hz₁) (hPin_box z₂ hz₂) hEq
    have hw : euc4SndCLM z₁ = euc4SndCLM z₂ :=
      (s31cSeamL_bijective sgnL).1 (smul_right_injective (Euc 2) hδtor.ne' (by simpa [P_in, childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hp))
    have hu : euc4FstCLM z₁ = euc4FstCLM z₂ :=
      hrev_inj (hUrev_sub ⟨hz₁.1, hz₁.2.1⟩) (hUrev_sub ⟨hz₂.1, hz₂.2.1⟩) (by simpa [P_in, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hp)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu hw)
  refine ⟨U_in, Φ, hUin_open, hUin_sub, hΦ_cd, hΦ_bij, hΦ_inj, ?_, ?_, ?_⟩
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hrev1 : rev q.1.1.1 = r_mid • q.1.1.1 := sub25ChildAGlue_radialRev2D_inner q.1.1.1 hu1
    have hvn : ‖r_mid • q.1.1.1‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid]; linarith), hu1, mul_one]
    have hχC0 : χ_C (r_mid • q.1.1.1) = 0 := hχC_0 _ (by rw [hvn]; dsimp only [r_mid]; linarith)
    have hψ_id : ψ (r_mid • q.1.1.1) = r_mid • q.1.1.1 := hψ_hi_eq _ (by rw [hvn]; dsimp only [r_mid, r_mid₁]; linarith)
    change Ψ_BC (P_in (handleToEuc4 q.1)) = _
    simp only [P_in, Ψ_BC, handleToEuc4, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hrev1, hχC0, zero_smul, add_zero, hψ_id]
    congr 1; apply Prod.ext
    · simp only [T₁, A_T, map_smul]; rfl
    · rfl
  · intro q
    have hu1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hrev2 : rev ((3 / 2 : ℝ) • q.1.1.1) = r_end • q.1.1.1 := sub25ChildAGlue_radialRev2D_outer q.1.1.1 hu1
    have hvn : ‖r_end • q.1.1.1‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hχC1 : χ_C (r_end • q.1.1.1) = 1 := hχC_1 _ (by rw [hvn]; linarith)
    have hψ_T : ψ (r_end • q.1.1.1) = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, r_end • q.1.1.1))) :=
      hψ_lo_eq _ (by rw [hvn]; dsimp only [r_mid, r_mid₁]; linarith)
    change Ψ_BC (P_in _) = _
    simp only [P_in, Ψ_BC, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hrev2, hχC1, one_smul, hψ_T, R₁, R₂]
    conv_rhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod (T _)]
    apply congrArg euc2ProdToEuc4; apply Prod.ext
    · rw [sub_sub, add_sub_cancel]
    · rw [add_sub_cancel]
  · intro z hz v_z
    have hu1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hξ : δ_tor • s31cSeamL sgnL (euc4SndCLM z) ∈ Metric.closedBall (0 : Euc 2) δ_tor := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδtor.le, s31cSeamL_norm]
      exact mul_le_of_le_one_right hδtor.le hz.2.2
    have hv_ball : v_z ∈ Metric.closedBall (0 : Euc 2) r_mid := by
      have hu_rev := hUrev_sub ⟨hz.1, hz.2.1⟩
      rw [mem_closedBall_zero_iff, sub25ChildAGlue_radialRev2D_norm (by linarith) (by dsimp only [r_mid]; linarith) hu_rev.1 hu_rev.2]
      nlinarith only [hu1, he0]
    have hv_eps : v_z ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) := Metric.closedBall_subset_closedBall hrmid_le hv_ball
    have hmax_sq : (max 0 (‖v_z‖ - 1)) ^ 2 ≤ (r_mid - 1) ^ 2 := by
      have hm : max 0 (‖v_z‖ - 1) ≤ r_mid - 1 := max_le (by dsimp only [r_mid]; linarith) (by linarith [mem_closedBall_zero_iff.mp hv_ball])
      nlinarith only [hm, le_max_left (0 : ℝ) (‖v_z‖ - 1)]
    have hT1_a : ‖T₁ v_z - a‖ ≤ 2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) :=
      (Est.hTaylor q_ex hqex_ball v_z hv_eps).2.2.1.trans
        (mul_le_mul_of_nonneg_left (by linarith [hmax_sq]) (by positivity))
    have hAT_le : ‖A_T v_z (δ_tor • s31cSeamL sgnL (euc4SndCLM z))‖ ≤ Est.M_T * δ_tor := by
      have hqbox := hMem_box 0 (mem_closedBall_self hδtor.le) v_z hv_ball; simp only [add_zero] at hqbox
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ hqbox).2.2.1)
          (mem_closedBall_zero_iff.mp hξ) (norm_nonneg _) hMT0.le)
    have hR1_le : ‖χ_C v_z • R₁ (δ_tor • s31cSeamL sgnL (euc4SndCLM z)) v_z‖ ≤ Est.M_T * δ_tor := by
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v_z).1]
      have hδ1 : δ_tor ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Est.M_T)).mp hδ_MT; nlinarith only [this, Est.hM]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v_z).2).trans
        ((hPack.hR1_norm v_z hv_ball _ hξ).trans (by nlinarith only [hδ1, hδtor, hMT0]))
    refine ⟨?_, ?_, fun hhi => ?_, fun hlo => ?_⟩
    · simp only [Φ, Function.comp_apply, P_in, Ψ_BC, euc4ToEuc2Prod_euc2ProdToEuc4, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      rw [show T₁ v_z + A_T v_z _ + χ_C v_z • R₁ _ v_z - a = (T₁ v_z - a) + (A_T v_z _ + χ_C v_z • R₁ _ v_z) by abel]
      exact (norm_add_le _ _).trans ((add_le_add hT1_a ((norm_add_le _ _).trans (add_le_add hAT_le hR1_le))).trans (by linarith))
    · simp only [Φ, Function.comp_apply, P_in, Ψ_BC, euc4ToEuc2Prod_euc2ProdToEuc4, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk]
      rw [show ψ v_z + χ_C v_z • R₂ _ v_z - v_z = (ψ v_z - v_z) + χ_C v_z • R₂ _ v_z by abel]
      refine (norm_add_le _ _).trans (add_le_add (hψ_dist v_z hv_ball) ?_)
      rw [norm_smul, Real.norm_of_nonneg (hχC_01 v_z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχC_01 v_z).2).trans (hPack.hR2_norm v_z hv_ball _ hξ)
    · have hχC0 : χ_C v_z = 0 := hχC_0 v_z (by dsimp only [r_mid] at hhi; linarith)
      have hψ_id : ψ v_z = v_z := hψ_hi_eq v_z (by dsimp only [r_mid, r_mid₁] at hhi ⊢; linarith)
      simp only [Φ, Function.comp_apply, P_in, Ψ_BC, euc4ToEuc2Prod_euc2ProdToEuc4, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk,
        hχC0, zero_smul, add_zero, hψ_id]
    · have hχC1 : χ_C v_z = 1 := hχC_1 v_z hlo
      have hψ_T : ψ v_z = euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v_z))) :=
        hψ_lo_eq v_z (by dsimp only [r_mid, r_mid₁]; linarith)
      change Ψ_BC (P_in z) = _
      simp only [P_in, Ψ_BC, childBAnn_euc4Fst_mk, childBAnn_euc4Snd_mk, hχC1, one_smul, hψ_T, R₁, R₂]
      conv_rhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod (T _)]
      apply congrArg euc2ProdToEuc4; apply Prod.ext
      · rw [sub_sub, add_sub_cancel]
      · rw [add_sub_cancel]

end PhaseBCModel

#print axioms Poincare4DModern.Core.sub25ChildAGlue_phaseBC_4D

end Poincare4DModern.Core
