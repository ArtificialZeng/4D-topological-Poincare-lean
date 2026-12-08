import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A6_SeamBridgeHelpers4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02A7: Euclidean Seam-Bridge Cone Instantiation
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A7_SeamBridgeModelInstantiate4D`)

Pure Euclidean instantiation of `childBAnn_seamBridge_model4D` (`02A3`) inside the pre-committed
forward-cone envelope `K_seam`, certifying:
- all 5 smallness inequalities (`hSmall_B1/B2/δ1/δ2/δ3`),
- `Φ_seam '' cdx25B_annulus ⊆ K_seam`,
- `∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod (Φ_seam z)).2‖ ≤ R_out`,
- `Disjoint (Φ_seam '' cdx25B_openAnnulus) (T '' childBAnnProdBox p_0 (2 * L_push) r_end)`.

Keeping this Euclidean calculation in its own `< 300`-line module keeps `ChildBAnn_02A` fast and concise.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamModelInstantiate

set_option maxHeartbeats 800000 in
/-- Instantiates `childBAnn_seamBridge_model4D` inside the forward-cone compact box `K_seam`
and proves Euclidean open-annulus disjointness from `T '' childBAnnProdBox p_0 (2 * L_push) r_end`. -/
theorem childBAnn_seamBridge_model4D_in_cone
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 u_seam a_seam a_exit : Euc 2} {z_seam : BoundaryS1}
    {δ_0 ε_0 c_A M_T M_st κ_sec r_lim ε_cap A_t δ_out R_out R_top α_exit r_end δ_tor : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hT_inj : Set.InjOn T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hT_seam : ∀ v ∈ ClosedD2, T (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (u_seam, v))
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T) (hMst1 : 1 ≤ M_st)
    (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st) (hκ0 : 0 < κ_sec) (hκ_le_MT : κ_sec ≤ M_T)
    (hrlim0 : 0 < r_lim) (hAt0 : 0 < A_t) (hAt_lim : A_t < r_lim / 4)
    (hδout0 : 0 < δ_out) (hRout1 : 1 < R_out) (hRout_le_top : R_out ≤ R_top)
    (hR_cap : R_out - 1 < ε_cap) (hεcap_ε0 : ε_cap ≤ ε_0) (hεcap_rlim : ε_cap ≤ r_lim / 4)
    (hεcap_δ0 : ε_cap ≤ δ_0 / 4) (hεcap_B2 : ε_cap ≤ 1 / (144 * M_st * M_T))
    (hεcap_B1 : ε_cap ≤ c_A / (64 * M_T ^ 2)) (hεcap_κ : ε_cap ≤ κ_sec / (8192 * M_st * M_T ^ 2))
    (ha_seam_eq : a_seam = u_seam + A_t • z_seam.1)
    (ha_exit_ball : a_exit ∈ Metric.ball a_seam (A_t / 4))
    (hExitBall_sub : Metric.closedBall a_exit δ_out ⊆ Metric.ball a_seam (A_t / 4))
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
      ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T)
    (hDeriv_bd : ∀ q_1 ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
        2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hκ_sec : ∀ v ∈ ClosedD2,
      κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_seam.1)
    (flipW : Bool) (L_end : Euc 2 →L[ℝ] Euc 2)
    (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (hFlip_det : ∀ q_ex ∈ Metric.closedBall p_0 δ_0,
      0 < LinearMap.det ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4)).comp
        (L_end.comp (tgReflY2D flipW))).toLinearMap)
    (hp0_eq : p_0 = WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0])
    (hα_lo : s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * ((R_out - 1) / (512 * M_st * M_T)) ≤ α_exit)
    (hα_hi : α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * ((R_out - 1) / (512 * M_st * M_T)))
    (hrend_lo : 1 + (3 / 2 : ℝ) * ((R_out - 1) / 8) ≤ r_end)
    (hrend_hi : r_end ≤ 1 + 2 * ((R_out - 1) / 8))
    (hδtor0 : 0 < δ_tor)
    (hδtor_le : δ_tor ≤ min (min (δ_0 / 4) ((min (r_lim / 4) (((κ_sec / (8 * M_T)) / 2) *
        min ((3 / 4 : ℝ) * A_t) ((9 / 16 : ℝ) * κ_sec * ((R_out - 1) / (512 * M_st * M_T))))) / (2 * M_T)))
      (min (min (c_A / (4 * M_T)) (min (1 / (16 * M_T)) ((R_out - 1) / (64 * M_T))))
        (min ((R_out - 1) / (64 * M_st * M_T)) (min (c_A / (192 * M_T ^ 2)) ((R_out - 1) / (16 * M_st)))))) :
    let h := R_out - 1
    let L_push := h / (512 * M_st * M_T)
    let θ_sec := κ_sec / (8 * M_T)
    let r_min := min ((3 / 4 : ℝ) * A_t) ((9 / 16 : ℝ) * κ_sec * L_push)
    ∃ (U_4 : Set Euc4) (Φ_seam : Euc4 → Euc4),
      IsOpen U_4 ∧ cdx25B_annulus ⊆ U_4 ∧
      ContDiffOn ℝ ∞ Φ_seam U_4 ∧
      (∀ z ∈ U_4, Function.Bijective (fderiv ℝ Φ_seam z)) ∧
      Set.InjOn Φ_seam cdx25B_annulus ∧
      (∀ q : attachingRegion,
        Φ_seam (handleToEuc4 q.1) =
          euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
      (∀ q : attachingRegion,
        Φ_seam (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          T (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus,
        let p := euc4ToEuc2Prod (Φ_seam z)
        r_min / 2 < ‖p.1 - u_seam‖ ∧ ‖p.1 - u_seam‖ < r_lim ∧
        θ_sec * ‖p.1 - u_seam‖ < inner ℝ z_seam.1 (p.1 - u_seam) ∧
        1 + h / 16 < ‖p.2‖ ∧ ‖p.2‖ ≤ R_out) ∧
      Disjoint (Φ_seam '' cdx25B_openAnnulus) (T '' childBAnnProdBox p_0 (2 * L_push) r_end) := by
  intro h L_push θ_sec r_min
  have hh0 : 0 < h := by dsimp only [h]; linarith only [hRout1]
  have hh_ε : h ≤ ε_0 := by linarith only [hR_cap, hεcap_ε0]
  have hRout_le : R_out ≤ 1 + ε_0 := by dsimp only [h] at hh_ε; linarith only [hh_ε]
  have hLpush0 : 0 < L_push := by dsimp only [L_push]; positivity
  have hLpush_le_h : L_push ≤ h / 512 := by
    dsimp only [L_push]; exact div_le_div_of_nonneg_left hh0.le (by norm_num) (by nlinarith only [hMst1, hMT1])
  have hθ0 : 0 < θ_sec := by dsimp only [θ_sec]; positivity
  have hθ_le : θ_sec ≤ 1 / 8 := by
    dsimp only [θ_sec]; rw [div_le_div_iff₀ (by linarith only [hMT1]) (by norm_num : (0 : ℝ) < 8)]; linarith only [hκ_le_MT]
  have hrmin0 : 0 < r_min := lt_min (by linarith only [hAt0]) (by positivity)
  let η_δ : ℝ := min (r_lim / 4) ((θ_sec / 2) * r_min)
  let e_0 : Euc 2 := WithLp.toLp 2 ![1, 0]
  let L : ℝ := α_exit - s31cMerTubeSeamAlpha
  let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
  have hqex_eq : q_ex = p_0 + L • e_0 := by rw [hp0_eq]; ext i; fin_cases i <;> simp [q_ex, e_0, L]
  have hL_lo : (3 / 4 : ℝ) * L_push ≤ L := by dsimp only [L, L_push, h]; linarith only [hα_lo]
  have hL_hi : L ≤ (5 / 4 : ℝ) * L_push := by dsimp only [L, L_push, h]; linarith only [hα_hi]
  have hL0 : 0 < L := by linarith only [hL_lo, hLpush0]
  have he0_norm : ‖e_0‖ = 1 := by
    have hsq : ‖e_0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e_0]
    nlinarith only [hsq, norm_nonneg e_0]
  have hqex_dist : ‖q_ex - p_0‖ = L := by
    rw [hqex_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hL0.le, he0_norm, mul_one]
  have hqex_mem : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hqex_dist]; linarith only [hL_hi, hLpush_le_h, hR_cap, hεcap_δ0, hh0, hδ0]
  let r_mid_1 : ℝ := 1 + h / 2
  let r_mid : ℝ := 1 + (3 / 4 : ℝ) * h
  have hrend1 : 1 < r_end := by dsimp only [h] at hh0; linarith only [hrend_lo, hh0]
  have hrm1 : r_end < r_mid_1 := by dsimp only [r_mid_1, h]; linarith only [hrend_hi, hh0]
  have hrm : r_mid_1 < r_mid := by dsimp only [r_mid_1, r_mid]; linarith only [hh0]
  have hRout_gt : r_mid < R_out := by dsimp only [r_mid, h]; linarith only [hh0]
  have hΔC_ge : h / 4 ≤ r_mid_1 - r_end := by dsimp only [r_mid_1, h]; linarith only [hrend_hi]
  have hΔB_eq : r_mid - r_mid_1 = h / 4 := by dsimp only [r_mid, r_mid_1]; ring
  have hδ_δ0 : δ_tor ≤ δ_0 / 4 := hδtor_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_η : δ_tor ≤ η_δ / (2 * M_T) := hδtor_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_cA : δ_tor ≤ c_A / (4 * M_T) := hδtor_le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hδ_16 : δ_tor ≤ 1 / (16 * M_T) := hδtor_le.trans ((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_h64 : δ_tor ≤ h / (64 * M_T) := hδtor_le.trans ((((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hδ_B2 : δ_tor ≤ h / (64 * M_st * M_T) := hδtor_le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_cA2 : δ_tor ≤ c_A / (192 * M_T ^ 2) := hδtor_le.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hδ_st : δ_tor ≤ h / (16 * M_st) := hδtor_le.trans ((((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _))
  have h2MT_h : 2 * M_T * h ≤ 1 / 72 := by
    have ha := mul_le_mul_of_nonneg_left (hR_cap.le.trans hεcap_B2) (by positivity : (0 : ℝ) ≤ 2 * M_T)
    have hb : 2 * M_T * (1 / (144 * M_st * M_T)) = 1 / (72 * M_st) := by
      field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
    exact (ha.trans_eq hb).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [hMst1]))
  have h2MT_L : 2 * M_T * L ≤ h / 128 := by
    have ha := mul_le_mul_of_nonneg_left hL_hi (by positivity : (0 : ℝ) ≤ 2 * M_T)
    have hb : 2 * M_T * ((5 / 4 : ℝ) * L_push) = (5 / 1024 : ℝ) * h / M_st := by
      dsimp only [L_push]; field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
    exact (ha.trans_eq hb).trans ((div_le_self (by positivity) hMst1).trans (by linarith only [hh0]))
  have hMT_δh : M_T * δ_tor ≤ h / 64 :=
    (mul_le_mul_of_nonneg_left hδ_h64 (by linarith only [hMT1])).trans_eq (by field_simp [show M_T ≠ 0 by linarith only [hMT1]])
  have hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)) := by
    rw [hqex_dist]
    have hsum : L + (r_mid - 1) ≤ h := by dsimp only [r_mid]; linarith only [hL_hi, hLpush_le_h, hh0]
    refine le_min (by nlinarith only [hsum, h2MT_h, hMT1]) ?_
    have ha := mul_le_mul_of_nonneg_left (hsum.trans (hR_cap.le.trans hεcap_B1)) (by linarith only [hMT1] : (0 : ℝ) ≤ M_T)
    have hb : M_T * (c_A / (64 * M_T ^ 2)) = c_A / (64 * M_T) := by field_simp [show M_T ≠ 0 by linarith only [hMT1]]
    have hc : c_A / (64 * M_T) ≤ c_A / (32 * M_T) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hcA, hMT1]
    linarith only [ha, hb, hc]
  have hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := by
    rw [hqex_dist, hΔB_eq]
    have hrew : (2 * M_st / (h / 4)) * (2 * M_T * (L + (r_mid - 1) ^ 2)) =
        16 * M_st * M_T * (L / h) + 9 * M_st * M_T * h := by dsimp only [r_mid]; field_simp [hh0.ne']; ring
    rw [hrew]
    have h1 : 16 * M_st * M_T * (L / h) ≤ 1 / 16 := by
      have ha : L / h ≤ (5 / 4 : ℝ) * (1 / (512 * M_st * M_T)) := by
        rw [div_le_iff₀ hh0]; dsimp only [L_push] at hL_hi
        linarith only [hL_hi, show (5 / 4 : ℝ) * (1 / (512 * M_st * M_T)) * h = (5 / 4 : ℝ) * (h / (512 * M_st * M_T)) by ring]
      have hb := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 16 * M_st * M_T)
      have hc : 16 * M_st * M_T * ((5 / 4 : ℝ) * (1 / (512 * M_st * M_T))) = 5 / 128 := by
        field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
      linarith only [hb, hc]
    have h2 : 9 * M_st * M_T * h ≤ 1 / 16 := by
      have ha := mul_le_mul_of_nonneg_left (hR_cap.le.trans hεcap_B2) (by positivity : (0 : ℝ) ≤ 9 * M_st * M_T)
      have hb : 9 * M_st * M_T * (1 / (144 * M_st * M_T)) = 1 / 16 := by
        field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
      linarith only [ha, hb]
    linarith only [h1, h2]
  have hSmall_δ1 : M_T * δ_tor ≤ min (c_A / 4) (min (1 / 16) ((r_mid - r_mid_1) / 4)) := by
    rw [hΔB_eq]
    exact le_min ((mul_le_mul_of_nonneg_left hδ_cA (by linarith only [hMT1])).trans_eq (by field_simp [show M_T ≠ 0 by linarith only [hMT1]]))
      (le_min ((mul_le_mul_of_nonneg_left hδ_16 (by linarith only [hMT1])).trans_eq (by field_simp [show M_T ≠ 0 by linarith only [hMT1]]))
        (by linarith only [hMT_δh]))
  have hSmall_δ2 : (2 * M_st / (r_mid_1 - r_end)) * (M_T * δ_tor) ≤ 1 / 8 := by
    have h1 : 2 * M_st / (r_mid_1 - r_end) ≤ 8 * M_st / h :=
      (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * M_st) (by positivity : (0 : ℝ) < h / 4) hΔC_ge).trans_eq (by ring)
    have h2 : (8 * M_st / h) * (M_T * δ_tor) ≤ 1 / 8 := by
      have ha := mul_le_mul_of_nonneg_left hδ_B2 (by positivity : (0 : ℝ) ≤ (8 * M_st / h) * M_T)
      have hb : (8 * M_st / h) * M_T * (h / (64 * M_st * M_T)) = 1 / 8 := by
        field_simp [hh0.ne', show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
      linarith only [ha, hb, show (8 * M_st / h) * (M_T * δ_tor) = (8 * M_st / h) * M_T * δ_tor by ring]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
  have hSmall_δ3 : (3 + 2 * M_st / (r_mid_1 - r_end) * δ_tor) * (M_T * δ_tor) ≤ c_A / (32 * M_T) := by
    have h1 : 2 * M_st / (r_mid_1 - r_end) * δ_tor ≤ 1 := by
      have ha : 2 * M_st / (r_mid_1 - r_end) ≤ 8 * M_st / h :=
        (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * M_st) (by positivity : (0 : ℝ) < h / 4) hΔC_ge).trans_eq (by ring)
      have hb := mul_le_mul ha hδ_st hδtor0.le (by positivity)
      have hc : (8 * M_st / h) * (h / (16 * M_st)) = 1 / 2 := by field_simp [hh0.ne', show M_st ≠ 0 by linarith only [hMst1]]; ring
      linarith only [hb, hc]
    have h2 : M_T * δ_tor ≤ c_A / (192 * M_T) :=
      (mul_le_mul_of_nonneg_left hδ_cA2 (by linarith only [hMT1])).trans_eq (by field_simp [show M_T ≠ 0 by linarith only [hMT1]])
    have h3 : 6 * (c_A / (192 * M_T)) = c_A / (32 * M_T) := by field_simp [show M_T ≠ 0 by linarith only [hMT1]]; ring
    nlinarith only [h1, h2, h3, hcA, hMT1, hδtor0]
  obtain ⟨U_4, Φ_seam, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, hΦ_bdy1, hΦ_bdy32, hΦ_est⟩ :=
    childBAnn_seamBridge_model4D T hWt_open hT_cd hBox_sub hδ0 hε0 hcA hMT1 hMst1 hMst
      hqex_mem hδout0 hδtor0 hδ_δ0 hrend1 hrm1 hrm hRout_gt hRout_le hBox_est
      (hDeriv_bd q_ex (Metric.closedBall_subset_closedBall (by linarith only [hδ0]) hqex_mem))
      hSmall_B1 hSmall_B2 hSmall_δ1 hSmall_δ2 hSmall_δ3 flipW L_end hLend_bij hLend_norm
      (hFlip_det q_ex (Metric.closedBall_subset_closedBall (by linarith only [hδ0]) hqex_mem))
  have hBall_cone : ∀ u ∈ Metric.ball a_seam (A_t / 4),
      (3 / 4 : ℝ) * A_t ≤ inner ℝ z_seam.1 (u - u_seam) ∧ ‖u - u_seam‖ ≤ (5 / 4 : ℝ) * A_t ∧
      (3 / 4 : ℝ) * A_t ≤ ‖u - u_seam‖ ∧ 3 * θ_sec * ‖u - u_seam‖ ≤ inner ℝ z_seam.1 (u - u_seam) := fun u hu => by
    have hd : ‖u - a_seam‖ < A_t / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hsub : u - u_seam = A_t • z_seam.1 + (u - a_seam) := by rw [ha_seam_eq]; abel
    have hcs := abs_real_inner_le_norm z_seam.1 (u - a_seam); rw [norm_eq_one_of_boundaryS1 z_seam, one_mul] at hcs
    have hinner : (3 / 4 : ℝ) * A_t ≤ inner ℝ z_seam.1 (u - u_seam) := by
      rw [hsub, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_one_of_boundaryS1 z_seam]
      linarith only [(abs_le.mp hcs).1, hd, hAt0]
    have hhi : ‖u - u_seam‖ ≤ (5 / 4 : ℝ) * A_t := by
      rw [hsub]; have htri := norm_add_le (A_t • z_seam.1) (u - a_seam)
      rw [norm_smul, Real.norm_of_nonneg hAt0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one] at htri; linarith only [htri, hd]
    have hlo : (3 / 4 : ℝ) * A_t ≤ ‖u - u_seam‖ := by
      have hcs2 := real_inner_le_norm z_seam.1 (u - u_seam); rw [norm_eq_one_of_boundaryS1 z_seam, one_mul] at hcs2; linarith only [hinner, hcs2]
    exact ⟨hinner, hhi, hlo, by nlinarith only [hinner, hhi, hθ_le, hAt0, hθ0]⟩
  have hDrift32 : 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ≤ h / 32 := by
    rw [hqex_dist]; dsimp only [r_mid]; nlinarith only [h2MT_L, h2MT_h, hMT_δh, hh0]
  refine ⟨U_4, Φ_seam, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, hΦ_bdy1, hΦ_bdy32, ?_, ?_⟩
  · intro z hz
    obtain ⟨hp2_le, hR1, hR2, hR3, _⟩ := hΦ_est z hz
    let r_z := R_out - 2 * (R_out - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
    let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
    have hrz_lo : r_end ≤ r_z := by dsimp only [r_z]; nlinarith only [hz.1, hz.2.1, hRout_gt, hrm, hrm1]
    have hrz_hi : r_z ≤ R_out := by dsimp only [r_z]; nlinarith only [hz.1, hz.2.1, hRout_gt, hrm, hrm1]
    have hvz_norm : ‖v_z‖ = r_z := by
      have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hz.1]
      dsimp only [v_z]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith only [hrz_lo, hrend1]) hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
    have h2MTδ : 2 * M_T * δ_tor ≤ η_δ :=
      (mul_le_mul_of_nonneg_left hδ_η (by positivity : (0 : ℝ) ≤ 2 * M_T)).trans_eq (by field_simp [show M_T ≠ 0 by linarith only [hMT1]])
    have hp_cone :
        (r_min / 2 < ‖(euc4ToEuc2Prod (Φ_seam z)).1 - u_seam‖ ∧ ‖(euc4ToEuc2Prod (Φ_seam z)).1 - u_seam‖ < r_lim ∧
          θ_sec * ‖(euc4ToEuc2Prod (Φ_seam z)).1 - u_seam‖ < inner ℝ z_seam.1 ((euc4ToEuc2Prod (Φ_seam z)).1 - u_seam)) ∧
        1 + h / 16 < ‖(euc4ToEuc2Prod (Φ_seam z)).2‖ := by
      by_cases h1 : r_mid + (R_out - r_mid) / 3 ≤ r_z
      · obtain ⟨hu_ball, hv_eq⟩ := hR1 h1
        obtain ⟨_, hhi, hlo, hcone⟩ := hBall_cone _ (hExitBall_sub hu_ball)
        refine ⟨⟨by linarith only [hlo, min_le_left ((3 / 4 : ℝ) * A_t) ((9 / 16 : ℝ) * κ_sec * L_push), hrmin0],
          by linarith only [hhi, hAt_lim, hAt0], by nlinarith only [hcone, hθ0, hlo, hAt0]⟩, ?_⟩
        rw [hv_eq, hvz_norm]; dsimp only [r_mid] at h1; linarith only [h1, hRout_gt, hh0]
      · have hT_cone := childBAnn_seam_forwardCone_of_T T hWt_open hT_cd hBox_sub hT_seam
          hδ0 hε0 hMT1 hMst1 hκ0 (fun q hq => ⟨(hBox_est q hq).2.2.1, (hBox_est q hq).2.2.2⟩)
          (fun q1 hq1 v hv => (hDeriv_bd q1 hq1 v hv).1) hκ_sec
          hh0 hh_ε (hR_cap.le.trans hεcap_δ0) (hR_cap.le.trans hεcap_κ) hL_lo hL_hi v_z
          (by rw [hvz_norm]; linarith only [hrz_lo, hrend1]) (by rw [hvz_norm]; dsimp only [h]; linarith only [hrz_hi])
        rw [← hqex_eq] at hT_cone
        obtain ⟨ha_inner, ha_hi, _, ha_cone⟩ := hBall_cone a_exit ha_exit_ball
        have ha_r : ‖a_exit - u_seam‖ ≤ r_lim / 2 := by linarith only [ha_hi, hAt_lim, hAt0]
        have ha_m : r_min ≤ inner ℝ z_seam.1 (a_exit - u_seam) := (min_le_left _ _).trans ha_inner
        have hb_r : ‖euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - u_seam‖ ≤ r_lim / 2 := by
          linarith only [hT_cone.2.1, h2MT_L, hR_cap, hεcap_rlim, hh0]
        have hb_m : r_min ≤ inner ℝ z_seam.1 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z))) - u_seam) :=
          ((min_le_right _ _).trans (by nlinarith only [hL_lo, hκ0])).trans hT_cone.1
        by_cases h2 : r_mid ≤ r_z
        · obtain ⟨⟨c, hc, hpc⟩, hv_eq⟩ := hR2 h2 (le_of_not_ge h1)
          exact ⟨childBAnn_cone_segment_pert hθ0 hθ_le hrlim0 hrmin0 (min_le_left _ _) (min_le_right _ _)
            ha_r ha_m ha_cone hb_r hb_m hT_cone.2.2 hc (by linarith only [hpc, h2MTδ, hMT1, hδtor0]),
            by rw [hv_eq, hvz_norm]; dsimp only [r_mid] at h2; linarith only [h2, hh0]⟩
        · obtain ⟨hp1_e, hp2_e⟩ := hR3 (le_of_not_ge h2)
          have htri := norm_add_le (euc4ToEuc2Prod (Φ_seam z)).2 (v_z - (euc4ToEuc2Prod (Φ_seam z)).2)
          rw [add_sub_cancel, norm_sub_rev, hvz_norm] at htri
          exact ⟨childBAnn_cone_segment_pert hθ0 hθ_le hrlim0 hrmin0 (min_le_left _ _) (min_le_right _ _)
            ha_r ha_m ha_cone hb_r hb_m hT_cone.2.2 (right_mem_segment ℝ a_exit _) (hp1_e.trans h2MTδ),
            by dsimp only [h] at htri hDrift32 ⊢; linarith only [htri, hp2_e, hDrift32, hrz_lo, hrend_lo, hh0]⟩
    exact ⟨hp_cone.1.1, hp_cone.1.2.1, hp_cone.1.2.2, hp_cone.2, hp2_le⟩
  · rw [Set.disjoint_left]; rintro _ ⟨z_s, hz_s, rfl⟩ ⟨_, ⟨⟨q_1, v_1⟩, ⟨hq1, hv1⟩, rfl⟩, hEq⟩
    have hz_sA : z_s ∈ cdx25B_annulus := ⟨hz_s.1, hz_s.2.1.le, hz_s.2.2⟩
    have hq1_dist : ‖q_1 - p_0‖ ≤ 2 * L_push := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq1
    have hq1_δ0 : q_1 ∈ Metric.closedBall p_0 δ_0 := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hq1_dist, hLpush_le_h, hR_cap, hεcap_δ0, hh0, hδ0]
    have hv1_ε0 : v_1 ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) :=
      Metric.closedBall_subset_closedBall (by linarith only [hrm1, hrm, hRout_gt, hRout_le]) hv1
    have hq_Wtr : euc2ProdToEuc4 (q_1, v_1) ∈ W_t :=
      hBox_sub ⟨(q_1, v_1), ⟨Metric.closedBall_subset_closedBall (by linarith only [hδ0]) hq1_δ0,
        Metric.closedBall_subset_closedBall (by linarith only [hε0]) hv1_ε0⟩, rfl⟩
    obtain ⟨_, hR1, hR2, hR3, hR4⟩ := hΦ_est z_s hz_sA
    let r_z := R_out - 2 * (R_out - r_end) * (‖(euc4ToEuc2Prod z_s).1‖ - 1)
    let v_z := (r_z / ‖(euc4ToEuc2Prod z_s).1‖) • (euc4ToEuc2Prod z_s).1
    have hrz_gt : r_end < r_z := by dsimp only [r_z]; nlinarith only [hz_s.1, hz_s.2.1, hRout_gt, hrm, hrm1]
    have hvz_norm : ‖v_z‖ = r_z := by
      have hu_pos : 0 < ‖(euc4ToEuc2Prod z_s).1‖ := by linarith only [hz_s.1]
      dsimp only [v_z]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith only [hrz_gt, hrend1]) hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
    by_cases hlo : r_z ≤ r_end + (r_mid_1 - r_end) / 4
    · rw [hR4 hlo] at hEq
      have hqs_Wtr : euc2ProdToEuc4 (q_ex + δ_tor • L_end (euc4ToEuc2Prod z_s).2, v_z) ∈ W_t := by
        refine hBox_sub ⟨(q_ex + δ_tor • L_end (euc4ToEuc2Prod z_s).2, v_z), ⟨?_, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
        · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
          have h1 : ‖δ_tor • L_end (euc4ToEuc2Prod z_s).2‖ ≤ δ_tor := by
            rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]; exact mul_le_of_le_one_right hδtor0.le hz_s.2.2
          have h2 : ‖q_ex - p_0‖ ≤ δ_0 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex_mem
          exact (norm_add_le _ _).trans (by linarith only [h1, h2, hδ_δ0, hδ0])
        · rw [hvz_norm]; linarith only [hlo, hrm1, hrm, hRout_gt, hRout_le, hε0]
      have hEq_dom := hT_inj hq_Wtr hqs_Wtr hEq
      have hv_eq : v_1 = v_z := by simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq_dom
      have := mem_closedBall_zero_iff.mp hv1; rw [hv_eq, hvz_norm] at this; linarith only [hrz_gt, this]
    · have hrz_big : r_end + h / 16 < r_z := by linarith only [not_le.mp hlo, hΔC_ge]
      have hEst := (hDeriv_bd q_1 hq1_δ0 v_1 hv1_ε0).2.2
      have hmax_le : max 0 (‖v_1‖ - 1) ≤ h / 4 := max_le (by positivity) (by dsimp only [h]; linarith only [mem_closedBall_zero_iff.mp hv1, hrend_hi])
      have h2MT_q1 : 2 * M_T * ‖q_1 - p_0‖ ≤ h / 128 := by
        have ha := mul_le_mul_of_nonneg_left hq1_dist (by positivity : (0 : ℝ) ≤ 2 * M_T)
        have hb : 2 * M_T * (2 * L_push) = h / (128 * M_st) := by
          dsimp only [L_push]; field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
        exact (ha.trans_eq hb).trans (div_le_div_of_nonneg_left hh0.le (by norm_num) (by nlinarith only [hMst1]))
      have hv'_le : ‖euc4SndCLM (T (euc2ProdToEuc4 (q_1, v_1)))‖ ≤ r_end + h / 64 := by
        have htri := norm_add_le (euc4SndCLM (T (euc2ProdToEuc4 (q_1, v_1))) - v_1) v_1
        rw [sub_add_cancel] at htri
        have hsq : (max 0 (‖v_1‖ - 1)) ^ 2 ≤ h ^ 2 / 16 := by nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v_1‖ - 1), hh0]
        nlinarith only [htri, mem_closedBall_zero_iff.mp hv1, hEst, h2MT_q1, h2MT_h, hsq, hh0]
      have hp2_ge : r_end + h / 32 < ‖euc4SndCLM (Φ_seam z_s)‖ := by
        change r_end + h / 32 < ‖(euc4ToEuc2Prod (Φ_seam z_s)).2‖
        by_cases hgt : r_mid < r_z
        · have hv_eq : (euc4ToEuc2Prod (Φ_seam z_s)).2 = v_z := by
            by_cases hhi : r_mid + (R_out - r_mid) / 3 ≤ r_z
            · exact (hR1 hhi).2
            · exact (hR2 hgt.le (le_of_not_ge hhi)).2
          rw [hv_eq, hvz_norm]; dsimp only [r_mid, h] at hgt ⊢; linarith only [hgt, hrend_hi, hh0]
        · obtain ⟨_, hp2_e⟩ := hR3 (not_lt.mp hgt)
          have htri := norm_add_le (euc4ToEuc2Prod (Φ_seam z_s)).2 (v_z - (euc4ToEuc2Prod (Φ_seam z_s)).2)
          rw [add_sub_cancel, norm_sub_rev, hvz_norm] at htri; linarith only [htri, hp2_e, hDrift32, hrz_big]
      rw [← hEq] at hp2_ge; linarith only [hp2_ge, hv'_le, hh0]

end SeamModelInstantiate

#print axioms childBAnn_seamBridge_model4D_in_cone

end Poincare4DModern.Core
