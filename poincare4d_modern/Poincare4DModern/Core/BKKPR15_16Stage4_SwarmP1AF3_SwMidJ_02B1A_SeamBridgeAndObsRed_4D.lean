import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_54_SeamBridgeModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A0_Torus3DHelpers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_31_ClosedLocalShellGuard4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_39_SeamObstacleReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_02B1A: Euclidean Seam Bridge & Obstacle Reductions
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B1A_SeamBridgeAndObsRed_4D`)

Zero dependency on `SwMidJ_01`/`02A*`: joins compiled `Cdx25P1_54` into `swMidJ_seamBridge_euc4`
and proves `swMidJ_clear_carrier_and_exact_of_{fixedShellObs,seamFixedObs}`.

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

/-! ## Section 1: Seam Frame & Euclidean 4D Seam-Crossing Bridge (`Cdx25P1_54`) -/

section SeamBridgeEuc4

/-- Explicit isometric seam frame map `w ↦ ![childBWireSgnVal sgn * w 1, w 0]` matching
`ChildBWire_04T.childBWireSeamFrameCLM` definitionally. -/
def swMidJSeamFrameCLM (sgn : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![childBWireSgnVal sgn * w 1, w 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma swMidJSeamFrameCLM_apply (sgn : Bool) (w : Euc 2) :
    swMidJSeamFrameCLM sgn w = WithLp.toLp 2 ![childBWireSgnVal sgn * w 1, w 0] := rfl

lemma swMidJSeamFrameCLM_norm (sgn : Bool) (w : Euc 2) :
    ‖swMidJSeamFrameCLM sgn w‖ = ‖w‖ := by
  have hsq : ‖swMidJSeamFrameCLM sgn w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [swMidJSeamFrameCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hs := childBWireSgnVal_sq sgn
    linear_combination (w 1 ^ 2) * hs
  nlinarith only [hsq, norm_nonneg (swMidJSeamFrameCLM sgn w), norm_nonneg w]

lemma swMidJSeamFrameCLM_bijective (sgn : Bool) :
    Function.Bijective (swMidJSeamFrameCLM sgn) := by
  refine ⟨fun x y h => ?_, fun y => ⟨WithLp.toLp 2 ![y 1, childBWireSgnVal sgn * y 0], ?_⟩⟩
  · have h0 := congrArg (fun v : Euc 2 => v 0) h
    have h1 := congrArg (fun v : Euc 2 => v 1) h
    simp only [swMidJSeamFrameCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i; fin_cases i
    · exact h1
    · exact mul_left_cancel₀ (childBWireSgnVal_ne_zero sgn) h0
  · ext i; fin_cases i
    · change childBWireSgnVal sgn * (childBWireSgnVal sgn * y 0) = y 0
      rw [← mul_assoc, ← sq, childBWireSgnVal_sq sgn, one_mul]
    · rfl

/-- **Complete Euclidean 4D Seam-Crossing Bridge (`swMidJ_seamBridge_euc4`)**:
Joins compiled `Cdx25P1_54.cdx25p1_seamPhaseA_regular` and `cdx25p1_seamPhaseBC_regular`
with automatic normal flip (`cdx25B2_seam_flip_orientation`) into one `Cdx25B2RegularAnnulus Euc4`. -/
theorem swMidJ_seamBridge_euc4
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
  let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
  obtain ⟨flipW, hDet_pos⟩ := cdx25B2_seam_flip_orientation (A_T 0) L_end (hBox_est _ hq0_box).2.1 hLend_bij
  obtain ⟨δ_A, hδA0, hPhaseA⟩ := cdx25p1_seamPhaseA_regular T hWt_open hT_cd hBox_sub hδ0 hε0 hMT1
    hqex hδout0 (by linarith) hRout hRout_le (fun q hq => ⟨(hBox_est q hq).2.1, (hBox_est q hq).2.2⟩)
    flipW L_end hLend_bij hLend_norm hDet_pos
  obtain ⟨δ_BC, hδBC0, hPhaseBC⟩ := cdx25p1_seamPhaseBC_regular T hWt_open hT_cd hBox_sub hδ0 hε0 hcA hMT1
    hMst1 hMst hqex hrend hrm1 hrm (by linarith) (fun q hq => ⟨(hBox_est q hq).1, (hBox_est q hq).2.2⟩)
    hDeriv_bd hSmall_B1 hSmall_B2 L_end hLend_bij hLend_norm
  refine ⟨flipW, min δ_A δ_BC, lt_min hδA0 hδBC0, ?_⟩
  intro δ_tor hδtor0 hδtor_le
  obtain ⟨U_A, Φ_A, hUA_open, hUA_sub, hΦA_cd, hΦA_bij, hΦA_inj, hΦA_in, hΦA_out, hΦA_est⟩ :=
    hPhaseA hδtor0 (hδtor_le.trans (min_le_left _ _))
  obtain ⟨U_BC, Φ_BC, hUBC_open, hUBC_sub, hΦBC_cd, hΦBC_bij, hΦBC_inj, hΦBC_in, hΦBC_out, hΦBC_est⟩ :=
    hPhaseBC hδtor0 (hδtor_le.trans (min_le_right _ _))
  let AnnA : Cdx25B2RegularAnnulus Euc4 := {
    U := U_A, F := Φ_A, hU := hUA_open, hSub := hUA_sub
    hcd := contMDiffOn_iff_contDiffOn.mpr hΦA_cd
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hΦA_bij z hz
    hinj := hΦA_inj }
  let AnnBC : Cdx25B2RegularAnnulus Euc4 := {
    U := U_BC, F := Φ_BC, hU := hUBC_open, hSub := hUBC_sub
    hcd := contMDiffOn_iff_contDiffOn.mpr hΦBC_cd
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hΦBC_bij z hz
    hinj := hΦBC_inj }
  have hSep : Disjoint (AnnA.F '' cdx25B_openAnnulus) (AnnBC.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hΦA_est z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1 hz₁.2.1
    have h2 := (hΦBC_est z₂ hz₂).2.2.1
    change Φ_BC z₂ = Φ_A z₁ at hEq
    rw [hEq] at h2; linarith
  let V_join : Set Euc4 :=
    {y : Euc4 | r_mid_1 < ‖(euc4ToEuc2Prod y).2‖} ∩
    {y : Euc4 | ‖(euc4ToEuc2Prod y).2‖ < R_out} ∩
    ⋃ v_m ∈ Metric.sphere (0 : Euc 2) r_mid,
      {y : Euc4 | ‖(euc4ToEuc2Prod y).1 - euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m)))‖ < 2 * M_T * δ_tor}
  have hV_open : IsOpen V_join :=
    ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)).inter
      (isOpen_biUnion fun v_m _ =>
        isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const)
  have hSeamV : ∀ q : attachingRegion, AnnBC.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    change Φ_BC (handleToEuc4 q.1) ∈ V_join
    rw [hΦBC_in q]
    have hu1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hvm_norm : ‖r_mid • q.1.1.1‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu1, mul_one]
    have hp2 : (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) +
        δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1), r_mid • q.1.1.1))).2 = r_mid • q.1.1.1 :=
      congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    have hp1 : (euc4ToEuc2Prod (euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) +
        δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1), r_mid • q.1.1.1))).1 =
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) + δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1) :=
      congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    refine ⟨⟨by change r_mid_1 < ‖_‖; rw [hp2, hvm_norm]; exact hrm,
      by change ‖_‖ < R_out; rw [hp2, hvm_norm]; exact hRout⟩, ?_⟩
    refine mem_iUnion₂.mpr ⟨r_mid • q.1.1.1, mem_sphere_zero_iff_norm.mpr hvm_norm, ?_⟩
    change ‖_ - _‖ < 2 * M_T * δ_tor
    rw [hp1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδtor0.le]
    have hbox_vm : euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
      ⟨(q_ex, r_mid • q.1.1.1), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
        mem_closedBall_zero_iff.mpr (by rw [hvm_norm]; linarith)⟩, rfl⟩
    have hAT_le : ‖A_T (r_mid • q.1.1.1)‖ ≤ M_T :=
      (childBAnn_opNorm_fst_inl _).trans (hBox_est _ hbox_vm).2.2
    have hLw_le : ‖L_end q.1.2.1‖ ≤ 1 := by rw [hLend_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2
    have hle : δ_tor * ‖A_T (r_mid • q.1.1.1) (L_end q.1.2.1)‖ ≤ M_T * δ_tor := by
      calc δ_tor * ‖A_T (r_mid • q.1.1.1) (L_end q.1.2.1)‖
          ≤ δ_tor * (‖A_T (r_mid • q.1.1.1)‖ * ‖L_end q.1.2.1‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hδtor0.le
        _ ≤ δ_tor * (M_T * 1) := by gcongr
        _ = M_T * δ_tor := by ring
    nlinarith only [hle, hMT1, hδtor0]
  obtain ⟨C, hCin, hCout, hCsub, hCopen⟩ :=
    cdx25B2_join_annuli AnnA AnnBC hV_open (fun q => (hΦA_out q).trans (hΦBC_in q).symm) hSep hSeamV
  have hErr_nn : 0 ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor := by positivity
  refine ⟨C, fun q => (hCin q).trans (hΦA_in q), fun q => (hCout q).trans (hΦBC_out q), ?_, ?_⟩
  · intro y hy
    rcases hCsub hy with (⟨z, hz, rfl⟩ | hyV) | ⟨z, hz, rfl⟩
    · obtain ⟨hlo, hhi, _, hzon⟩ := hΦA_est z hz
      refine ⟨hhi, by linarith, ?_⟩
      rcases hzon with hball | ⟨v_m, hvm, c, hc, hpc⟩
      · exact Or.inl ⟨hlo, hball⟩
      · exact Or.inr (Or.inl ⟨by linarith, v_m, hvm, c, hc, by nlinarith only [hpc, hMT1, hδtor0]⟩)
    · rcases hyV with ⟨⟨hlo, hhi⟩, hU⟩
      change r_mid_1 < ‖(euc4ToEuc2Prod y).2‖ at hlo
      change ‖(euc4ToEuc2Prod y).2‖ < R_out at hhi
      rcases mem_iUnion₂.mp hU with ⟨v_m, hvm, hdist⟩
      exact ⟨hhi.le, by linarith, Or.inr (Or.inl ⟨hlo, v_m, mem_sphere_zero_iff_norm.mp hvm,
        euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_m))), right_mem_segment ℝ _ _, hdist.le⟩)⟩
    · obtain ⟨h1, h2, h3, _⟩ := hΦBC_est z hz
      let r_z := r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
      let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
      have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := lt_of_lt_of_le zero_lt_one hz.1
      have hrz_lo : r_end ≤ r_z := by dsimp only [r_z]; nlinarith [hz.1, hz.2.1, hrm1, hrm]
      have hrz_hi : r_z ≤ r_mid := by dsimp only [r_z]; nlinarith [hz.1, hz.2.1, hrm1, hrm]
      have hvz_norm : ‖v_z‖ = r_z := by
        dsimp only [v_z]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
      have htri := norm_sub_norm_le v_z (euc4ToEuc2Prod (Φ_BC z)).2
      rw [norm_sub_rev] at htri
      refine ⟨h3.trans hRout.le, by linarith [h2, hvz_norm, hrz_lo], Or.inr (Or.inr ⟨v_z, by rw [hvz_norm]; exact hrz_lo,
        by rw [hvz_norm]; exact hrz_hi, h1, h2, h3⟩)⟩
  · intro y hy
    rcases hCopen hy with (⟨z, hz, rfl⟩ | hyV) | ⟨z, hz, rfl⟩
    · exact Or.inl (by linarith [(hΦA_est z hz).1])
    · exact Or.inl hyV.1.1
    · obtain ⟨h1, h2, _, hExact⟩ := hΦBC_est z ⟨hz.1, hz.2.1.le, hz.2.2⟩
      let r_z := r_mid - 2 * (r_mid - r_end) * (‖(euc4ToEuc2Prod z).1‖ - 1)
      let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
      have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := lt_of_lt_of_le zero_lt_one hz.1
      have hrz_gt : r_end < r_z := by dsimp only [r_z]; nlinarith [hz.1, hz.2.1, hrm1, hrm]
      have hrz_hi : r_z ≤ r_mid := by dsimp only [r_z]; nlinarith [hz.1, hz.2.1, hrm1, hrm]
      have hvz_norm : ‖v_z‖ = r_z := by
        dsimp only [v_z]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
      by_cases hlow : r_z ≤ r_end + (r_mid_1 - r_end) / 4
      · exact Or.inr (Or.inr ⟨v_z, (euc4ToEuc2Prod z).2, by rw [hvz_norm]; exact hrz_gt,
          by rw [hvz_norm]; exact hlow, hz.2.2, hExact hlow⟩)
      · push Not at hlow
        exact Or.inr (Or.inl ⟨v_z, by rw [hvz_norm]; exact hlow, by rw [hvz_norm]; exact hrz_hi, h1, h2⟩)

end SeamBridgeEuc4

/-! ## Section 2: Direct Carrier & Exact-Core Obstacle Reductions -/

section ObstacleReductions

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Reduces `cdxUltra25_directChildCarrierObs B x` and `Kobs ∪ ⋃ m, exactDualCore m` clearance
to `bodyEnv`, own Stage-1 torus `(t.1, t.2.1)`, and `cdxUltra25_fixedShellObs sep t.1 t.2.1`. -/
lemma swMidJ_clear_carrier_and_exact_of_fixedShellObs
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {S : Set M}
    (hBody : Disjoint S (⋃ y, (B.branch y).bodyEnv))
    (hOwnTor : Disjoint S ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D))
    (hFix : Disjoint S (cdxUltra25_fixedShellObs sep t.1 t.2.1)) :
    Disjoint S (cdxUltra25_directChildCarrierObs B x) ∧
    Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  have hV0 : Disjoint S (v0Stage4Obs_noCapBdy Qv) :=
    hFix.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
  have hKobs : Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F') :=
    hV0.mono_right (subset_union_left.trans subset_union_left)
  have hColHalf : ∀ m : Qv.Q.S.κ, Disjoint S ((Qv.Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) := fun m =>
    hV0.mono_right ((Set.subset_iUnion (fun l => (Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) m).trans
      (subset_union_right.trans subset_union_left))
  have hForStage : ∀ l : Qv.Q.S.κ, l ≠ t.1 → Disjoint S (S1.T l).stage.toThickened.thickening := fun l hl =>
    hFix.mono_right ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ t.1} =>
      (S1.T q.1).stage.toThickened.thickening) ⟨l, hl⟩).trans
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))))
  have hForCol : ∀ l : Qv.Q.S.κ, l ≠ t.1 → Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap) := fun l hl =>
    hFix.mono_right ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ t.1} =>
      Set.range (Qv.Q.S.outerCollar q.1).collarMap) ⟨l, hl⟩).trans
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
  have hOthTor : ∀ m : Fin (S1.C t.1).g, m ≠ t.2.1 →
      Disjoint S ((S1.t t.1).torusMap m '' modelPuncturedTorus4D) := fun m hm =>
    hFix.mono_right ((Set.subset_iUnion (fun q : {q : Fin (S1.C t.1).g // q ≠ t.2.1} =>
      (S1.t t.1).torusMap q.1 '' modelPuncturedTorus4D) ⟨m, hm⟩).trans
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans subset_union_left)))))
  have hRet : Disjoint S (S1.B.swarmRetainedBase S1.ρ t.1) :=
    hFix.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hLoc : Disjoint S (s2bLocalFillGropeUnion S1) :=
    hFix.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hExact : Disjoint S (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    disjoint_iUnion_right.mpr fun m =>
      hFix.mono_right ((subset_union_right.trans (Set.subset_iUnion
        (fun k => Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) m)).trans
        (subset_union_right.trans subset_union_left))
  have hStage : Disjoint S (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = t.1
    · subst l; rw [S1.stage1_thickening_eq t.1]
      refine Disjoint.union_right hRet (disjoint_iUnion_right.mpr fun m => ?_)
      by_cases hm : m = t.2.1
      · subst m; exact hOwnTor
      · exact hOthTor m hm
    · exact hForStage l hl
  have hAllCol : ∀ l : Qv.Q.S.κ, Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap) := fun l => by
    by_cases hl : l = t.1
    · subst l
      exact ((hColHalf t.1).union_right hRet).mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 t.1)
    · exact hForCol l hl
  refine ⟨?_, Disjoint.union_right hKobs hExact⟩
  unfold cdxUltra25_directChildCarrierObs
  exact (((hBody.union_right hStage).union_right hLoc).union_right (hColHalf x.1)).union_right
    (disjoint_iUnion_right.mpr fun l => hAllCol l.1)

/-- Reduces `cdxUltra25_directChildCarrierObs B x`, `Kobs ∪ ⋃ m, exactDualCore m`, and
`Set.range Sph.D_sph.disc.framing` clearance to `cdx25B2_seamFixedObs B t.1 Sph`,
other own tori, own retained base, and own Stage-1 torus `(t.1, t.2.1)`. -/
lemma swMidJ_clear_carrier_and_exact_of_seamFixedObs
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1)
    {S : Set M}
    (hSeamFix : Disjoint S (cdx25B2_seamFixedObs B t.1 Sph))
    (hOthTor : Disjoint S (⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1},
      (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D))
    (hRet : Disjoint S (S1.B.swarmRetainedBase S1.ρ t.1))
    (hOwnTor : Disjoint S ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D)) :
    Disjoint S (cdxUltra25_directChildCarrierObs B x) ∧
    Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    Disjoint S (Set.range Sph.D_sph.disc.framing) := by
  have hCarFix : Disjoint S (cdx25B_carrierFixedObs (sep := sep) (⋃ y, (B.branch y).bodyEnv) t.1) :=
    hSeamFix.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hOwnNS : Disjoint S (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv t.1) :=
    hSeamFix.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hLocCol : Disjoint S (cdx25B_carrierLocalAndCollar S1 t.1) :=
    hSeamFix.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hForStage : Disjoint S (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) :=
    hSeamFix.mono_right (subset_union_right.trans subset_union_left)
  have hSph : Disjoint S (Set.range Sph.D_sph.disc.framing) :=
    hSeamFix.mono_right subset_union_right
  have hKobs : Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F') :=
    hCarFix.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hBody : Disjoint S (⋃ y, (B.branch y).bodyEnv) :=
    hCarFix.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hMB1 : ∀ m : Qv.Q.S.κ, Disjoint S (Set.range (sep.M_B1 m).disc.core) := fun m =>
    hCarFix.mono_right ((subset_union_right.trans (Set.subset_iUnion
      (fun k => Set.range (sep.M_A1 k).disc.core ∪ Set.range (sep.M_B1 k).disc.core) m)).trans
      (subset_union_right.trans subset_union_left))
  have hNS : ∀ m : Qv.Q.S.κ, Disjoint S (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := fun m => by
    by_cases hm : m = t.1
    · subst m; exact hOwnNS
    · exact hCarFix.mono_right ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ t.1} =>
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv q.1) ⟨m, hm⟩).trans subset_union_right)
  have hExact : Disjoint S (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    refine disjoint_iUnion_right.mpr fun m => ?_
    rw [cdx25B2_exactDualCore_eq (sep := sep) m]
    exact (hNS m).union_right (hMB1 m)
  have hLoc : Disjoint S (s2bLocalFillGropeUnion S1) := hLocCol.mono_right subset_union_left
  have hOwnColHalf : Disjoint S ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf) :=
    hLocCol.mono_right (subset_union_left.trans subset_union_right)
  have hForCol : ∀ l : Qv.Q.S.κ, l ≠ t.1 → Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap) := fun l hl =>
    hLocCol.mono_right ((Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ t.1} =>
      Set.range (Qv.Q.S.outerCollar q.1).collarMap) ⟨l, hl⟩).trans
      (subset_union_right.trans subset_union_right))
  have hAllCol : ∀ l : Qv.Q.S.κ, Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap) := fun l => by
    by_cases hl : l = t.1
    · subst l
      exact (hOwnColHalf.union_right hRet).mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 t.1)
    · exact hForCol l hl
  have hStage : Disjoint S (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = t.1
    · subst l; rw [S1.stage1_thickening_eq t.1]
      refine Disjoint.union_right hRet (disjoint_iUnion_right.mpr fun m => ?_)
      by_cases hm : m = t.2.1
      · subst m; exact hOwnTor
      · exact hOthTor.mono_right (Set.subset_iUnion (fun q : {q : Fin (S1.C t.1).g // q ≠ t.2.1} =>
          (S1.t t.1).torusMap q.1 '' modelPuncturedTorus4D) ⟨m, hm⟩)
    · exact hForStage.mono_right (Set.subset_iUnion (fun q : {q : Qv.Q.S.κ // q ≠ t.1} =>
        (S1.T q.1).stage.toThickened.thickening) ⟨l, hl⟩)
  refine ⟨?_, hKobs.union_right hExact, hSph⟩
  unfold cdxUltra25_directChildCarrierObs
  exact (((hBody.union_right hStage).union_right hLoc).union_right
    ((hAllCol x.1).mono_right (Set.image_subset_range _ _))).union_right
    (disjoint_iUnion_right.mpr fun l => hAllCol l.1)

end ObstacleReductions


#print axioms Poincare4DModern.Core.swMidJSeamFrameCLM
#print axioms Poincare4DModern.Core.swMidJ_seamBridge_euc4
#print axioms Poincare4DModern.Core.swMidJ_clear_carrier_and_exact_of_fixedShellObs
#print axioms Poincare4DModern.Core.swMidJ_clear_carrier_and_exact_of_seamFixedObs

end Poincare4DModern.Core
