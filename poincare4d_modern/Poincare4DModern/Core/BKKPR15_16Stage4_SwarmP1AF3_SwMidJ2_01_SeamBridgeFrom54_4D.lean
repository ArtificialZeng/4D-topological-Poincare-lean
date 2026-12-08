import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_54_SeamBridgeModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 01: Complete Euclidean Seam Bridge from `Cdx25P1_54`
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_01_SeamBridgeFrom54_4D`)

Joins the already-compiled Phase-A (`cdx25p1_seamPhaseA_regular`) and Phase-BC
(`cdx25p1_seamPhaseBC_regular`) Euclidean seam-bridge models from `Cdx25P1_54_SeamBridgeModel4D`
along `{‖v‖ = r_mid}` via `cdx25B2_join_annuli` into a single `Cdx25B2RegularAnnulus Euc4`
for ANY target seam point `q_ex ∈ closedBall p_0 (δ_0 / 2)` (covering both `L_push > 0`
for `ChildBWire_04T` / `SwMidJ_02B` and `q_ex = p_0`).

Exports:
1. `swMidJ2_seamBridge_regularAnnulus4D`: single `Cdx25B2RegularAnnulus Euc4` bridging
   `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1` to exact
   `T (q_ex + δ_tor • L_end w, r_end • u)` at `‖u‖ = 3/2`, with full closed-annulus zone
   classification and strict open-annulus separation near `‖v‖ = r_end`.
2. `swMidJ2_seamBridge_autoFlip_regularAnnulus4D`: orientation-automatic variant picking
   `flipW : Bool` via `cdx25B2_seam_flip_orientation` (no determinant sign hypothesis needed).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamBridgeFrom54

private lemma swMidJ2_euc4_contMDiffOn_of_contDiffOn {U : Set Euc4} {F : Euc4 → Euc4}
    (hF : ContDiffOn ℝ ∞ F U) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U :=
  contMDiffOn_iff_contDiffOn.mpr hF

private lemma swMidJ2_euc4_chart_bij {U : Set Euc4} {F : Euc4 → Euc4}
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z)) :
    ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := fun z hz => by
  simpa [chartAt, Function.comp_def] using hbij z hz

private lemma swMidJ2_radial_rev_norm {r_end r_mid : ℝ} (hrend : 0 < r_end) (hlt : r_end < r_mid)
    {u : Euc 2} (hu1 : 1 ≤ ‖u‖) (hu2 : ‖u‖ ≤ 3 / 2) :
    let r_z := r_mid - 2 * (r_mid - r_end) * (‖u‖ - 1)
    let v_z := (r_z / ‖u‖) • u
    ‖v_z‖ = r_z ∧ r_end ≤ r_z ∧ r_z ≤ r_mid ∧ (‖u‖ < 3 / 2 → r_end < r_z) := by
  intro r_z v_z
  have hlo : r_end ≤ r_z := by dsimp only [r_z]; nlinarith
  have hhi : r_z ≤ r_mid := by dsimp only [r_z]; nlinarith
  have hrz_pos : 0 < r_z := lt_of_lt_of_le hrend hlo
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu1
  have hnv : ‖v_z‖ = r_z := by
    dsimp only [v_z]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrz_pos.le hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne']
  exact ⟨hnv, hlo, hhi, fun hlt32 => by dsimp only [r_z]; nlinarith⟩

/-- **Complete Euclidean 4D Seam-Crossing Bridge (`swMidJ2_seamBridge_regularAnnulus4D`)**:
Joins `Cdx25P1_54.cdx25p1_seamPhaseA_regular` and `Cdx25P1_54.cdx25p1_seamPhaseBC_regular`
into ONE `Cdx25B2RegularAnnulus Euc4` for any `q_ex ∈ closedBall p_0 (δ_0 / 2)` and any
sufficiently small `δ_tor ∈ (0, δ_bridge]`, with full zone classification on `cdx25B_annulus`
and strict `r_end`-exit separation on `cdx25B_openAnnulus`. -/
theorem swMidJ2_seamBridge_regularAnnulus4D
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex a_exit : Euc 2} {δ_0 ε_0 c_A M_T M_st r_end r_mid_1 r_mid R_out δ_out : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδout0 : 0 < δ_out) (hrend : 1 < r_end) (hrm1 : r_end < r_mid_1) (hrm : r_mid_1 < r_mid)
    (hRout : r_mid < R_out) (hRout_le : R_out ≤ 1 + ε_0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
      ‖fderiv ℝ T q‖ ≤ M_T)
    (hDeriv_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)))
    (hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8)
    (flipW : Bool) (L_end : Euc 2 →L[ℝ] Euc 2)
    (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (hDet_pos : 0 < LinearMap.det
      ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4)).comp
        (L_end.comp (tgReflY2D flipW))).toLinearMap) :
    ∃ δ_bridge : ℝ, 0 < δ_bridge ∧
      ∀ {δ_tor : ℝ}, 0 < δ_tor → δ_tor ≤ δ_bridge →
        ∃ C : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            C.F (handleToEuc4 q.1) =
              euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
          (∀ y ∈ C.F '' cdx25B_annulus,
            let p := euc4ToEuc2Prod y
            ‖p.2‖ ≤ R_out ∧
            r_end - (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor) ≤ ‖p.2‖ ∧
            ((r_mid ≤ ‖p.2‖ ∧ p.1 ∈ Metric.closedBall a_exit δ_out) ∨
             (r_mid_1 < ‖p.2‖ ∧
               ∃ v_m : Euc 2, ‖v_m‖ = r_mid ∧
                 ∃ c ∈ segment ℝ a_exit (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m)))),
                   ‖p.1 - c‖ ≤ 2 * M_T * δ_tor) ∨
             (∃ v_z : Euc 2, r_end ≤ ‖v_z‖ ∧ ‖v_z‖ ≤ r_mid ∧
               ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
               ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ∧
               ‖p.2‖ ≤ r_mid))) ∧
          (∀ y ∈ C.F '' cdx25B_openAnnulus,
            let p := euc4ToEuc2Prod y
            r_mid_1 < ‖p.2‖ ∨
            (∃ v_z : Euc 2, r_end + (r_mid_1 - r_end) / 4 < ‖v_z‖ ∧ ‖v_z‖ ≤ r_mid ∧
              ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
              ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor) ∨
            (∃ v_z w : Euc 2, r_end < ‖v_z‖ ∧ ‖v_z‖ ≤ r_end + (r_mid_1 - r_end) / 4 ∧ ‖w‖ ≤ 1 ∧
              y = T (euc2ProdToEuc4 (q_ex + δ_tor • L_end w, v_z)))) := by
  have hrm1_gt1 : 1 < r_mid_1 := hrend.trans hrm1
  have hrm_gt1 : 1 < r_mid := hrm1_gt1.trans hrm
  have hrm_le : r_mid ≤ 1 + ε_0 := hRout.le.trans hRout_le
  have hMT0 : 0 < M_T := lt_of_lt_of_le zero_lt_one hMT1
  obtain ⟨δ_A, hδA0, hPhaseA⟩ :=
    cdx25p1_seamPhaseA_regular (a_exit := a_exit) T hWt_open hT_cd hBox_sub hδ0 hε0 hMT1 hqex hδout0
      hrm_gt1 hRout hRout_le (fun q hq => ⟨(hBox_est q hq).2.1, (hBox_est q hq).2.2⟩)
      flipW L_end hLend_bij hLend_norm hDet_pos
  obtain ⟨δ_BC, hδBC0, hPhaseBC⟩ :=
    cdx25p1_seamPhaseBC_regular T hWt_open hT_cd hBox_sub hδ0 hε0 hcA hMT1 hMst1 hMst hqex
      hrend hrm1 hrm hrm_le (fun q hq => ⟨(hBox_est q hq).1, (hBox_est q hq).2.2⟩)
      hDeriv_bd hSmall_B1 hSmall_B2 L_end hLend_bij hLend_norm
  refine ⟨min δ_A δ_BC, lt_min hδA0 hδBC0, ?_⟩
  intro δ_tor hδtor0 hδtor_le
  obtain ⟨U_A, Φ_AF, hUA_open, hUA_sub, hΦA_cd, hΦA_bij, hΦA_inj, hΦA_in, hΦA_out, hΦA_est⟩ :=
    hPhaseA hδtor0 (hδtor_le.trans (min_le_left _ _))
  obtain ⟨U_BC, Φ_BCF, hUBC_open, hUBC_sub, hΦBC_cd, hΦBC_bij, hΦBC_inj, hΦBC_in, hΦBC_out, hΦBC_est⟩ :=
    hPhaseBC hδtor0 (hδtor_le.trans (min_le_right _ _))
  let Φ_A : Cdx25B2RegularAnnulus Euc4 := {
    U := U_A, F := Φ_AF, hU := hUA_open, hSub := hUA_sub
    hcd := swMidJ2_euc4_contMDiffOn_of_contDiffOn hΦA_cd
    hbij := swMidJ2_euc4_chart_bij hΦA_bij
    hinj := hΦA_inj }
  let Φ_BC : Cdx25B2RegularAnnulus Euc4 := {
    U := U_BC, F := Φ_BCF, hU := hUBC_open, hSub := hUBC_sub
    hcd := swMidJ2_euc4_contMDiffOn_of_contDiffOn hΦBC_cd
    hbij := swMidJ2_euc4_chart_bij hΦBC_bij
    hinj := hΦBC_inj }
  let η_V : ℝ := min ((R_out - r_mid) / 2) ((r_mid - r_mid_1) / 2)
  have hηV0 : 0 < η_V := lt_min (by linarith) (by linarith)
  have hηV_hi : r_mid + η_V ≤ R_out := by linarith [min_le_left ((R_out - r_mid) / 2) ((r_mid - r_mid_1) / 2)]
  have hηV_lo : r_mid_1 < r_mid - η_V := by linarith [min_le_right ((R_out - r_mid) / 2) ((r_mid - r_mid_1) / 2)]
  let V_fst : Set (Euc 2) :=
    ⋃ v_m ∈ Metric.sphere (0 : Euc 2) r_mid,
      Metric.ball (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m)))) (2 * M_T * δ_tor)
  let V : Set Euc4 :=
    {p : Euc4 | euc4FstCLM p ∈ V_fst ∧ r_mid - η_V < ‖euc4SndCLM p‖ ∧ ‖euc4SndCLM p‖ < r_mid + η_V}
  have hV_open : IsOpen V :=
    ((isOpen_biUnion fun _ _ => Metric.isOpen_ball).preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hSeam : ∀ q : attachingRegion,
      Φ_A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_BC.F (handleToEuc4 q.1) := fun q =>
    (hΦA_out q).trans (hΦBC_in q).symm
  have hSep : Disjoint (Φ_A.F '' cdx25B_openAnnulus) (Φ_BC.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hΦA_est z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1 hz₁.2.1
    have h2 := (hΦBC_est z₂ hz₂).2.2.1
    change r_mid < ‖(euc4ToEuc2Prod (Φ_AF z₁)).2‖ at h1
    have hEq' : Φ_BCF z₂ = Φ_AF z₁ := hEq
    rw [hEq'] at h2
    linarith
  have hRoom : ∀ q : attachingRegion, Φ_BC.F (handleToEuc4 q.1) ∈ V := fun q => by
    change Φ_BCF (handleToEuc4 q.1) ∈ V
    rw [hΦBC_in q]
    let v_m : Euc 2 := r_mid • q.1.1.1
    have hvm : ‖v_m‖ = r_mid := by
      dsimp only [v_m]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hBox_vm : euc2ProdToEuc4 (q_ex, v_m) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
      ⟨(q_ex, v_m), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
        mem_closedBall_zero_iff.mpr (by rw [hvm]; exact hrm_le)⟩, rfl⟩
    have hAT_le : ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v_m))).comp childBAnnInl4)‖ ≤ M_T :=
      (childBAnn_opNorm_fst_inl _).trans (hBox_est _ hBox_vm).2.2
    have hLw : ‖L_end q.1.2.1‖ ≤ 1 := by
      rw [hLend_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2
    have hdist : ‖δ_tor • (euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v_m))).comp childBAnnInl4))
        (L_end q.1.2.1)‖ < 2 * M_T * δ_tor := by
      rw [norm_smul, Real.norm_of_nonneg hδtor0.le]
      have h1 : ‖(euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v_m))).comp childBAnnInl4))
          (L_end q.1.2.1)‖ ≤ M_T :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by simpa only [mul_one] using mul_le_mul hAT_le hLw (norm_nonneg _) hMT0.le)
      have h2 : δ_tor * ‖(euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v_m))).comp childBAnnInl4))
          (L_end q.1.2.1)‖ ≤ δ_tor * M_T := mul_le_mul_of_nonneg_left h1 hδtor0.le
      nlinarith [mul_pos hMT0 hδtor0]
    refine ⟨mem_iUnion₂.mpr ⟨v_m, mem_sphere_zero_iff_norm.mpr hvm, ?_⟩, ?_, ?_⟩
    · rw [childBAnn_euc4Fst_mk, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hdist
    · rw [childBAnn_euc4Snd_mk]; change r_mid - η_V < ‖v_m‖; rw [hvm]; linarith
    · rw [childBAnn_euc4Snd_mk]; change ‖v_m‖ < r_mid + η_V; rw [hvm]; linarith
  obtain ⟨C, hCin, hCout, hCsub, hCopen⟩ := cdx25B2_join_annuli Φ_A Φ_BC hV_open hSeam hSep hRoom
  have hErr_nn : 0 ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor := by positivity
  refine ⟨C, fun q => (hCin q).trans (hΦA_in q), fun q => (hCout q).trans (hΦBC_out q), ?_, ?_⟩
  · -- Closed-annulus zone classification:
    intro y hy
    let p := euc4ToEuc2Prod y
    have hp1 : p.1 = euc4FstCLM y := rfl
    have hp2 : p.2 = euc4SndCLM y := rfl
    rcases hCsub hy with (⟨z, hz, rfl⟩ | hyV) | ⟨z, hz, rfl⟩
    · obtain ⟨hr_lo, hr_hi, _, hloc⟩ := hΦA_est z hz
      refine ⟨hr_hi, by linarith, ?_⟩
      rcases hloc with hball | ⟨v_m, hvm, c, hc, hpc⟩
      · exact Or.inl ⟨hr_lo, hball⟩
      · exact Or.inr (Or.inl ⟨hrm.trans_le hr_lo, v_m, hvm, c, hc, by linarith [mul_pos hMT0 hδtor0]⟩)
    · rcases mem_iUnion₂.mp hyV.1 with ⟨v_m, hvm, hball⟩
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have hyV_lo : r_mid - η_V < ‖(euc4ToEuc2Prod y).2‖ := hyV.2.1
      refine ⟨hyV.2.2.le.trans hηV_hi, by linarith [hyV_lo, hηV_lo, hrm1, hErr_nn], ?_⟩
      exact Or.inr (Or.inl ⟨hηV_lo.trans hyV.2.1, v_m, mem_sphere_zero_iff_norm.mp hvm,
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))), right_mem_segment ℝ _ _, by rw [hp1]; exact hball.le⟩)
    · obtain ⟨h1, h2, h3, _⟩ := hΦBC_est z hz
      obtain ⟨hnv, hlo, hhi, _⟩ := swMidJ2_radial_rev_norm (by linarith) (hrm1.trans hrm) hz.1 hz.2.1
      have hsub_tr : ‖((r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)) /
          ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1‖ - ‖p.2‖ ≤
          ‖p.2 - ((r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)) /
          ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1‖ := by
        simpa only [norm_sub_rev] using norm_sub_norm_le
          (((r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)) /
            ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1) p.2
      refine ⟨h3.trans hRout.le, by linarith [hnv, hlo, h2, hsub_tr], ?_⟩
      exact Or.inr (Or.inr ⟨_, by rw [hnv]; exact hlo, by rw [hnv]; exact hhi, h1, h2, h3⟩)
  · -- Open-annulus strict separation near `r_end`:
    intro y hy
    rcases hCopen hy with (⟨z, hz, rfl⟩ | hyV) | ⟨z, hz, rfl⟩
    · exact Or.inl (hrm.trans_le (hΦA_est z hz).1)
    · exact Or.inl (hηV_lo.trans hyV.2.1)
    · have hz_ann : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
      obtain ⟨h1, h2, _, hExact⟩ := hΦBC_est z hz_ann
      obtain ⟨hnv, _, hhi, hgt⟩ := swMidJ2_radial_rev_norm (by linarith) (hrm1.trans hrm) hz.1 hz.2.1.le
      let r_z := r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
      let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
      by_cases hlow : r_z ≤ r_end + (r_mid_1 - r_end) / 4
      · exact Or.inr (Or.inr ⟨v_z, (euc4ToEuc2Prod z).2,
          by rw [hnv]; exact hgt hz.2.1, by rw [hnv]; exact hlow, hz.2.2, hExact hlow⟩)
      · push Not at hlow
        exact Or.inr (Or.inl ⟨v_z, by rw [hnv]; exact hlow, by rw [hnv]; exact hhi, h1, h2⟩)

/-- Orientation-automatic wrapper selecting `flipW : Bool` so `det (A_T(q_ex, 0) ∘ L_end ∘ tgReflY2D flipW) > 0`. -/
theorem swMidJ2_seamBridge_autoFlip_regularAnnulus4D
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p_0 q_ex a_exit : Euc 2} {δ_0 ε_0 c_A M_T M_st r_end r_mid_1 r_mid R_out δ_out : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_t)
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T)
    (hMst1 : 1 ≤ M_st) (hMst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st)
    (hqex : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2))
    (hδout0 : 0 < δ_out) (hrend : 1 < r_end) (hrm1 : r_end < r_mid_1) (hrm : r_mid_1 < r_mid)
    (hRout : r_mid < R_out) (hRout_le : R_out ≤ 1 + ε_0)
    (hBox_est : ∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
      (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
      ‖fderiv ℝ T q‖ ≤ M_T)
    (hDeriv_bd : ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
      ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4)‖ ≤
        M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInr4) -
        ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_ex - p_0‖ + max 0 (‖v‖ - 1)) ∧
      ‖euc4SndCLM (T (euc2ProdToEuc4 (q_ex, v))) - v‖ ≤
        2 * M_T * (‖q_ex - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8) (c_A / (32 * M_T)))
    (hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8)
    (L_end : Euc 2 →L[ℝ] Euc 2)
    (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖) :
    ∃ (flipW : Bool) (δ_bridge : ℝ), 0 < δ_bridge ∧
      ∀ {δ_tor : ℝ}, 0 < δ_tor → δ_tor ≤ δ_bridge →
        ∃ C : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            C.F (handleToEuc4 q.1) =
              euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
          (∀ q : attachingRegion,
            C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
          (∀ y ∈ C.F '' cdx25B_annulus,
            let p := euc4ToEuc2Prod y
            ‖p.2‖ ≤ R_out ∧
            r_end - (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor) ≤ ‖p.2‖ ∧
            ((r_mid ≤ ‖p.2‖ ∧ p.1 ∈ Metric.closedBall a_exit δ_out) ∨
             (r_mid_1 < ‖p.2‖ ∧
               ∃ v_m : Euc 2, ‖v_m‖ = r_mid ∧
                 ∃ c ∈ segment ℝ a_exit (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m)))),
                   ‖p.1 - c‖ ≤ 2 * M_T * δ_tor) ∨
             (∃ v_z : Euc 2, r_end ≤ ‖v_z‖ ∧ ‖v_z‖ ≤ r_mid ∧
               ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
               ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ∧
               ‖p.2‖ ≤ r_mid))) ∧
          (∀ y ∈ C.F '' cdx25B_openAnnulus,
            let p := euc4ToEuc2Prod y
            r_mid_1 < ‖p.2‖ ∨
            (∃ v_z : Euc 2, r_end + (r_mid_1 - r_end) / 4 < ‖v_z‖ ∧ ‖v_z‖ ≤ r_mid ∧
              ‖p.1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
              ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor) ∨
            (∃ v_z w : Euc 2, r_end < ‖v_z‖ ∧ ‖v_z‖ ≤ r_end + (r_mid_1 - r_end) / 4 ∧ ‖w‖ ≤ 1 ∧
              y = T (euc2ProdToEuc4 (q_ex + δ_tor • L_end w, v_z)))) := by
  have hq0_box : euc2ProdToEuc4 (q_ex, 0) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
    ⟨(q_ex, 0), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith)⟩, rfl⟩
  let A0 : Euc 2 →L[ℝ] Euc 2 := euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4)
  obtain ⟨flipW, hdet_pos⟩ := cdx25B2_seam_flip_orientation A0 L_end (hBox_est _ hq0_box).2.1 hLend_bij
  exact ⟨flipW, swMidJ2_seamBridge_regularAnnulus4D T hWt_open hT_cd hBox_sub hδ0 hε0 hcA hMT1 hMst1 hMst
    hqex hδout0 hrend hrm1 hrm hRout hRout_le hBox_est hDeriv_bd hSmall_B1 hSmall_B2
    flipW L_end hLend_bij hLend_norm hdet_pos⟩

end SeamBridgeFrom54

#print axioms Poincare4DModern.Core.swMidJ2_seamBridge_regularAnnulus4D
#print axioms Poincare4DModern.Core.swMidJ2_seamBridge_autoFlip_regularAnnulus4D

end Poincare4DModern.Core
