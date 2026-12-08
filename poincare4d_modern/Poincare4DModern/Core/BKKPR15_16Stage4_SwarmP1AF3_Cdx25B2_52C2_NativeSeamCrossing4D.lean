import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52B_SeamBridgePhaseBC4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_52C1_SeamConeAndSector4D

/-! Native 4D seam crossing (`Cdx25B2_52C2_NativeSeamCrossing4D`):
1. `cdx25B2_corner1_Lend`: orthogonal frame map `w ↦ (-sgn_u * w 1, w 0)` matching
   `cdx25B2_corner_tube4D .downToLeft` at `‖u‖ = 1`.
2. `cdx25B2_seamBridge_euc4_cone`: joins Phase A (`52A`) and Phase BC (`52B`) inside the open
   forward cone `V_cone ⊆ Euc4`, proving strict box containment, `1 < ‖p.2‖ ≤ R_out`,
   positive forward-cone containment, and separation of `Φ '' openAnnulus` from Region 1
   (`‖q' - p₀‖ ≤ 5 * ell * e`, `1 + e ≤ ‖v'‖ ≤ r_end`).
3. `cdx25B2_own_torus_away_from_seam_box`: compactness separation of `F_base '' Box` from
   the portion of `modelPuncturedTorus4D` outside `closedBall p₀ d_q × ClosedD2`. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Orthogonal 2D frame map matching `cdx25B2_corner_tube4D .downToLeft` at `‖u‖ = 1`:
`w ↦ (-sgn_u * w 1, w 0)`. -/
def cdx25B2_corner1_Lend (sgn_u : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![-sgn_u * w 1, w 0]
      map_add' := fun u v => by ext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun r v => by ext i; fin_cases i <;> (simp; try ring) }

lemma cdx25B2_corner1_Lend_apply (sgn_u : ℝ) (w : Euc 2) :
    cdx25B2_corner1_Lend sgn_u w = WithLp.toLp 2 ![-sgn_u * w 1, w 0] := rfl

lemma cdx25B2_corner1_Lend_norm {sgn_u : ℝ} (hsgn : |sgn_u| = 1) (w : Euc 2) :
    ‖cdx25B2_corner1_Lend sgn_u w‖ = ‖w‖ := by
  have hs2 : sgn_u ^ 2 = 1 := by have := sq_abs sgn_u; rw [hsgn] at this; linarith
  have hsq : ‖cdx25B2_corner1_Lend sgn_u w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [cdx25B2_corner1_Lend_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (w 1)]
  nlinarith [norm_nonneg (cdx25B2_corner1_Lend sgn_u w), norm_nonneg w]

lemma cdx25B2_corner1_Lend_bij {sgn_u : ℝ} (hsgn : |sgn_u| = 1) :
    Bijective (cdx25B2_corner1_Lend sgn_u) := by
  have hs2 : sgn_u ^ 2 = 1 := by have := sq_abs sgn_u; rw [hsgn] at this; linarith
  refine ⟨fun u v h => ?_, fun y => ⟨WithLp.toLp 2 ![y 1, -sgn_u * y 0], ?_⟩⟩
  · have h0 := congrArg (fun x : Euc 2 => x 0) h
    have h1 := congrArg (fun x : Euc 2 => x 1) h
    simp only [cdx25B2_corner1_Lend_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i; fin_cases i
    · exact h1
    · have : sgn_u * (-sgn_u * u 1) = sgn_u * (-sgn_u * v 1) := congrArg (sgn_u * ·) h0
      nlinarith
  · ext i; fin_cases i
    · change -sgn_u * (-sgn_u * y 0) = y 0; nlinarith
    · rfl

/-- **Euclidean 4D Forward-Cone Seam Bridge (`cdx25B2_seamBridge_euc4_cone`)**:
combines `cdx25B2_seamBridge_phaseA` (`52A`) and `cdx25B2_seamBridge_phaseBC` (`52B`) inside
an open forward cone `V_cone ⊆ Euc4`, delivering:
- exact inner/outer attaching faces matching `A_base_flip` and `T ∘ Corner 1`,
- strict box containment `‖p.1 - a‖ < d_box`, `1 < ‖p.2‖ ≤ R_out`, `‖p.2‖ < 1 + d_box`,
- positive forward-cone containment `0 < inner (p.1 - a) z_s` and `c_cone * ‖p.1 - a‖ ≤ inner (p.1 - a) z_s`,
- separation of `Φ '' cdx25B_openAnnulus` from Region 1 (`‖q' - p₀‖ ≤ 5 * ell * e`, `1 + e ≤ ‖v'‖ ≤ r_end`). -/
theorem cdx25B2_seamBridge_euc4_cone
    (T : Euc4 → Euc4) {W : Set Euc4} (hW : IsOpen W)
    (a z_s : Euc 2) (hzs : ‖z_s‖ = 1)
    (hT_cd : ContDiffOn ℝ ∞ T W) (hT_inj : InjOn T W)
    (Est : Cdx25B2SeamEstimateData T W (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) a)
    {κ_sec : ℝ} (hκ0 : 0 < κ_sec)
    (hκ_ge : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      κ_sec ≤ inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)], v))
        (WithLp.toLp 2 ![1, 0])) z_s)
    (hTay : ∀ q ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]) Est.δ₀,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀),
        let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
        let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
        let err := Est.M_T * (‖q - p₀‖ ^ 2 + ‖q - p₀‖ * max 0 (‖v‖ - 1) + 2 * (max 0 (‖v‖ - 1)) ^ 2)
        ‖v₀‖ ≤ 1 ∧
        |inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_s -
          (q - p₀) 0 * inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p₀, v₀))
            (WithLp.toLp 2 ![1, 0])) z_s| ≤ err)
    {d_box : ℝ} (hdbox0 : 0 < d_box)
    (L_end : Euc 2 →L[ℝ] Euc 2) (hLend_norm : ∀ w, ‖L_end w‖ = ‖w‖) (hLend_bij : Bijective L_end) :
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
    let c₀ : ℝ := min (1 / 2) (3 * κ_sec / (16 * Est.M_T))
    let c_cone : ℝ := c₀ / 2
    ∃ (ell e_cap : ℝ), 0 < ell ∧ ell ≤ 1 / 8 ∧ ell ≤ 1 / (128 * Est.M_T) ∧ 0 < e_cap ∧ 0 < c_cone ∧
      ∀ {t_src δ_out R_out e r_end qdist : ℝ} {a_exit : Euc 2},
        0 < t_src → t_src ≤ d_box / 4 →
        ‖a_exit - (a + t_src • z_s)‖ < (1 / 16 : ℝ) * t_src →
        0 < δ_out → δ_out ≤ t_src / 16 →
        0 < e → e ≤ e_cap → R_out = 1 + 10 * e →
        1 + 3 * e / 2 ≤ r_end → r_end ≤ 1 + 2 * e →
        (3 / 4 : ℝ) * ell * e ≤ qdist → qdist ≤ (5 / 4 : ℝ) * ell * e →
        ∃ δ_tor_cap : ℝ, 0 < δ_tor_cap ∧
          ∀ {δ_tor : ℝ}, 0 < δ_tor → δ_tor ≤ δ_tor_cap →
            let q_ex : Euc 2 := p₀ + qdist • WithLp.toLp 2 ![(1 : ℝ), 0]
            ∃ (flipW : Bool) (Φ : Cdx25B2RegularAnnulus Euc4),
              (∀ q : attachingRegion, Φ.F (handleToEuc4 q.1) =
                euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
              (∀ q : attachingRegion, Φ.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                T (euc2ProdToEuc4 (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
              (∀ z ∈ cdx25B_annulus,
                let p := euc4ToEuc2Prod (Φ.F z)
                ‖p.1 - a‖ < d_box ∧ 1 < ‖p.2‖ ∧ ‖p.2‖ ≤ R_out ∧ ‖p.2‖ < 1 + d_box ∧
                0 < inner ℝ (p.1 - a) z_s ∧ c_cone * ‖p.1 - a‖ ≤ inner ℝ (p.1 - a) z_s) ∧
              (∀ z ∈ cdx25B_openAnnulus,
                ∀ q' ∈ Metric.closedBall p₀ (5 * ell * e), ∀ v' : Euc 2,
                  1 + e ≤ ‖v'‖ → ‖v'‖ ≤ r_end → Φ.F z ≠ T (euc2ProdToEuc4 (q', v'))) := by
  intro p₀ c₀ c_cone
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hMst0 : 0 < Est.M_st := by linarith [Est.hS]
  have hc0_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc0_le : c₀ ≤ 1 / 2 := min_le_left _ _
  have hc0_le2 : c₀ ≤ 3 * κ_sec / (16 * Est.M_T) := min_le_right _ _
  have hcc_pos : 0 < c_cone := half_pos hc0_pos
  let C_sm : ℝ := min (1 / 8 : ℝ) (Est.c_A / (32 * Est.M_T))
  have hCsm0 : 0 < C_sm := lt_min (by norm_num) (div_pos Est.hc (by positivity))
  let ell : ℝ := min (1 / 8 : ℝ) (1 / (128 * Est.M_st * Est.M_T))
  have hell0 : 0 < ell := lt_min (by norm_num) (by positivity)
  have hell_8 : ell ≤ 1 / 8 := min_le_left _ _
  have hell_M : ell ≤ 1 / (128 * Est.M_st * Est.M_T) := min_le_right _ _
  let e_cap : ℝ := min (Est.ε₀ / 10) (min (d_box / 20) (min (d_box / (16 * Est.M_T))
    (min (Est.δ₀ / 2) (min (C_sm / (5 * Est.M_T)) (min (1 / (4096 * Est.M_st * Est.M_T))
      (min (3 * κ_sec * ell / (3376 * Est.M_T)) (3 * ell / 400)))))))
  have hecap0 : 0 < e_cap := lt_min (by linarith [Est.hε]) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (half_pos Est.hδ) (lt_min (div_pos hCsm0 (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))))
  have hell_MT : ell ≤ 1 / (128 * Est.M_T) :=
    hell_M.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith [Est.hS]))
  refine ⟨ell, e_cap, hell0, hell_8, hell_MT, hecap0, hcc_pos, ?_⟩
  intro t_src δ_out R_out e r_end qdist a_exit ht0 ht_box ha_dist hδout0 hδout_le he0 he_cap
    hRout_eq hrend_lo hrend_hi hq_lo hq_hi
  have he_ε : e ≤ Est.ε₀ / 10 := he_cap.trans (min_le_left _ _)
  have he_d20 : e ≤ d_box / 20 := he_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_d16 : e ≤ d_box / (16 * Est.M_T) :=
    he_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_δ0 : e ≤ Est.δ₀ / 2 :=
    he_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have he_C : e ≤ C_sm / (5 * Est.M_T) :=
    he_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have he_M : e ≤ 1 / (4096 * Est.M_st * Est.M_T) :=
    he_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have he_κ : e ≤ 3 * κ_sec * ell / (3376 * Est.M_T) :=
    he_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))))
  have he_400 : e ≤ 3 * ell / 400 :=
    he_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))))
  let r_mid₁ : ℝ := r_end + e
  let r_mid : ℝ := r_end + 2 * e
  let m_in : ℝ := min ((7 / 8 : ℝ) * t_src) ((9 / 16 : ℝ) * κ_sec * ell * e)
  have hm_in0 : 0 < m_in := lt_min (by positivity) (by positivity)
  let C_B1 : ℝ := min (min (Est.c_A / 4) (Est.c_A / (192 * Est.M_T))) (min (1 / 8) (e / 16))
  let C_B2 : ℝ := min (Est.c_A / (64 * Est.M_T)) (1 / 8)
  have hCB10 : 0 < C_B1 := lt_min (lt_min (by linarith [Est.hc]) (div_pos Est.hc (by positivity)))
    (lt_min (by norm_num) (by positivity))
  have hCB20 : 0 < C_B2 := lt_min (div_pos Est.hc (by positivity)) (by norm_num)
  let δ_tor_cap : ℝ := min (Est.δ₀ / 2) (min 1 (min (e / (32 * Est.M_T))
    (min (d_box / (8 * Est.M_T)) (min (c₀ * m_in / (8 * Est.M_T))
      (min (C_B1 / Est.M_T) (C_B2 * e / (2 * Est.M_st * Est.M_T)))))))
  have hδtcap0 : 0 < δ_tor_cap := lt_min (half_pos Est.hδ) (lt_min one_pos (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (div_pos hCB10 hMT0) (by positivity))))))
  refine ⟨δ_tor_cap, hδtcap0, fun {δ_tor} hδtor0 hδtor_cap => ?_⟩
  let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  let q_ex : Euc 2 := p₀ + qdist • e₀
  have hq0 : 0 < qdist := lt_of_lt_of_le (by positivity) hq_lo
  have hq_norm : ‖q_ex - p₀‖ = qdist := by
    dsimp [q_ex]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hq0.le, he0_norm, mul_one]
  have hqe : qdist ≤ e := by have := mul_le_mul_of_nonneg_right hell_8 he0.le; linarith
  have hqex_le : ‖q_ex - p₀‖ ≤ Est.δ₀ / 2 := by rw [hq_norm]; linarith
  have hqex_mem : q_ex ∈ Metric.closedBall p₀ Est.δ₀ := by
    rw [mem_closedBall, dist_eq_norm]; linarith [Est.hδ]
  have hRout_le : R_out ≤ 1 + Est.ε₀ := by linarith
  have hrmid_lt : r_mid < R_out := by dsimp [r_mid]; linarith
  have hrmid_le : r_mid ≤ 1 + Est.ε₀ := by linarith
  have hqex0_box : euc2ProdToEuc4 (q_ex, (0 : Euc 2)) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
    ⟨(q_ex, 0), ⟨hqex_mem, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith [Est.hε])⟩, rfl⟩
  let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
    euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
  let T₁ : Euc 2 → Euc 2 := fun v => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v)))
  obtain ⟨flipW, hDet_pos⟩ :=
    cdx25B2_seam_flip_orientation (A_T 0) L_end (Est.hBlock _ hqex0_box).2.1 hLend_bij
  -- Step 1: Phase A (`52A`) and Phase BC (`52B`)
  obtain ⟨Φ_A, hA_in, hA_out, hA_props⟩ :=
    cdx25B2_seamBridge_phaseA T hW hT_cd Est.hBox Est.hδ Est.hε Est.hM hqex_mem hδout0 hδtor0
      (by dsimp [r_mid]; linarith) hrmid_lt hRout_le
      (fun q hq => ⟨(Est.hBlock q hq).2.1, (Est.hBlock q hq).2.2.1⟩)
      flipW L_end hLend_bij hLend_norm hDet_pos
  have hδtor_δ0 : δ_tor ≤ Est.δ₀ / 2 := hδtor_cap.trans (min_le_left _ _)
  have hδtor_1 : δ_tor ≤ 1 := hδtor_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδtor_e32 : Est.M_T * δ_tor ≤ e / 32 := by
    have h := hδtor_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have := (le_div_iff₀ (show 0 < 32 * Est.M_T by positivity)).mp h; linarith
  have hδtor_d8 : Est.M_T * δ_tor ≤ d_box / 8 := by
    have h := hδtor_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have := (le_div_iff₀ (show 0 < 8 * Est.M_T by positivity)).mp h; linarith
  have hδtor_cone : 2 * Est.M_T * δ_tor ≤ (c₀ / 4) * m_in := by
    have h := hδtor_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have := (le_div_iff₀ (show 0 < 8 * Est.M_T by positivity)).mp h; linarith
  have hδtor_B1 : Est.M_T * δ_tor ≤ C_B1 := by
    have h := hδtor_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    exact (le_div_iff₀ hMT0).mp h |> fun h' => by linarith
  have hδtor_B2 : (2 * Est.M_st / (r_mid₁ - r_end)) * (Est.M_T * δ_tor) ≤ C_B2 := by
    have hgap : r_mid₁ - r_end = e := by dsimp [r_mid₁]; ring
    rw [hgap]
    have h := hδtor_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    have h' := (le_div_iff₀ (show 0 < 2 * Est.M_st * Est.M_T by positivity)).mp h
    rw [div_mul_eq_mul_div, div_le_iff₀ he0]; linarith
  have hSmall1 : Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1)) ≤ C_sm := by
    rw [hq_norm]
    have hsum : qdist + (r_mid - 1) ≤ 5 * e := by dsimp [r_mid]; linarith
    have hC := (le_div_iff₀ (show 0 < 5 * Est.M_T by positivity)).mp he_C
    nlinarith
  have hell_prod : 128 * Est.M_st * Est.M_T * ell ≤ 1 := by
    have := (le_div_iff₀ (show 0 < 128 * Est.M_st * Est.M_T by positivity)).mp hell_M; linarith
  have he_prod : 4096 * Est.M_st * Est.M_T * e ≤ 1 := by
    have := (le_div_iff₀ (show 0 < 4096 * Est.M_st * Est.M_T by positivity)).mp he_M; linarith
  have hTailBC : 2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) ≤ e / 32 := by
    rw [hq_norm]
    have hsq : (r_mid - 1) ^ 2 ≤ 16 * e ^ 2 := by dsimp [r_mid]; nlinarith
    have h1 : 2 * Est.M_T * qdist ≤ (5 / 256 : ℝ) * e := by
      have : Est.M_T * ell ≤ 1 / 128 := by nlinarith [Est.hS, hell0]
      nlinarith
    have h2 : 2 * Est.M_T * (r_mid - 1) ^ 2 ≤ (32 / 4096 : ℝ) * e := by
      have : Est.M_T * e ≤ 1 / 4096 := by nlinarith [Est.hS, he0]
      nlinarith
    linarith
  have hSmall2 : (2 * Est.M_st / (r_mid - r_mid₁)) *
      (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := by
    have hgap : r_mid - r_mid₁ = e := by dsimp [r_mid, r_mid₁]; ring
    rw [hgap, hq_norm]
    have hsq : (r_mid - 1) ^ 2 ≤ 16 * e ^ 2 := by dsimp [r_mid]; nlinarith
    have h1 : 2 * Est.M_T * (qdist + (r_mid - 1) ^ 2) ≤ 2 * Est.M_T * ((5 / 4 : ℝ) * ell * e + 16 * e ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (2 * Est.M_st / e) * (2 * Est.M_T * (qdist + (r_mid - 1) ^ 2))
        ≤ (2 * Est.M_st / e) * (2 * Est.M_T * ((5 / 4 : ℝ) * ell * e + 16 * e ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 5 * Est.M_st * Est.M_T * ell + 64 * Est.M_st * Est.M_T * e := by field_simp [he0.ne']; ring
      _ ≤ 1 / 8 := by linarith
  have hgapB : r_mid - r_mid₁ = e := by dsimp [r_mid, r_mid₁]; ring
  obtain ⟨Φ_BC, hBC_in, hBC_out, hBC_props⟩ :=
    cdx25B2_seamBridge_phaseBC T hW p₀ a q_ex hT_cd Est L_end hLend_norm hLend_bij
      (by linarith) (by dsimp [r_mid₁]; linarith) (by dsimp [r_mid, r_mid₁]; linarith)
      hrmid_le hqex_le hδtor0 (le_min hδtor_δ0 hδtor_1) hSmall1 hSmall2
      (by rwa [hgapB]) hδtor_B2
  -- Step 2: Forward-cone estimates for endpoints `a_exit` and `T₁ v` (`1 ≤ ‖v‖ ≤ R_out`)
  have ha_ball (p₁ : Euc 2) (hp₁ : p₁ ∈ Metric.closedBall a_exit δ_out) :
      ‖p₁ - a‖ < d_box / 2 ∧ (7 / 8 : ℝ) * t_src ≤ inner ℝ (p₁ - a) z_s ∧
      c₀ * ‖p₁ - a‖ ≤ inner ℝ (p₁ - a) z_s := by
    have hd : ‖p₁ - (a + t_src • z_s)‖ < t_src / 8 := by
      have h1 : ‖p₁ - a_exit‖ ≤ δ_out := by simpa [mem_closedBall, dist_eq_norm] using hp₁
      have htri := norm_add_le (p₁ - a_exit) (a_exit - (a + t_src • z_s))
      rw [sub_add_sub_cancel] at htri; linarith
    have hInn : (7 / 8 : ℝ) * t_src ≤ inner ℝ (p₁ - a) z_s := by
      have hEq : p₁ - a = t_src • z_s + (p₁ - (a + t_src • z_s)) := by abel
      rw [hEq, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hzs]
      have habs := abs_real_inner_le_norm (p₁ - (a + t_src • z_s)) z_s
      rw [hzs, mul_one] at habs; simp only [conj_trivial, one_pow, mul_one]
      linarith [(abs_le.mp habs).1]
    have hNorm : ‖p₁ - a‖ ≤ (9 / 8 : ℝ) * t_src := by
      have hEq : p₁ - a = t_src • z_s + (p₁ - (a + t_src • z_s)) := by abel
      rw [hEq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht0.le, hzs, mul_one]; linarith
    refine ⟨by linarith, hInn, ?_⟩
    have : c₀ * ‖p₁ - a‖ ≤ (1 / 2 : ℝ) * ((9 / 8 : ℝ) * t_src) :=
      mul_le_mul hc0_le hNorm (norm_nonneg _) (by norm_num)
    linarith
  have hT1_cone (v : Euc 2) (hv1 : 1 ≤ ‖v‖) (hvR : ‖v‖ ≤ R_out) :
      ‖T₁ v - a‖ ≤ d_box / 4 ∧ (9 / 16 : ℝ) * κ_sec * ell * e ≤ inner ℝ (T₁ v - a) z_s ∧
      c₀ * ‖T₁ v - a‖ ≤ inner ℝ (T₁ v - a) z_s := by
    have hv_mem : v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
      mem_closedBall_zero_iff.mpr (by linarith)
    have hT := hTay q_ex hqex_mem v hv_mem
    have hmax : max (0 : ℝ) (‖v‖ - 1) = ‖v‖ - 1 := max_eq_right (by linarith)
    have hv10 : ‖v‖ - 1 ≤ 10 * e := by linarith
    have hq0_eq : (q_ex - p₀) 0 = qdist := by simp [q_ex, e₀]
    have h100e : 100 * e ^ 2 ≤ qdist := by
      have : 400 * e ≤ 3 * ell := by linarith [he_400]
      nlinarith
    have h211 : 211 * Est.M_T * e ^ 2 ≤ (κ_sec / 4) * qdist := by
      have h1 : 3376 * Est.M_T * e ≤ 3 * κ_sec * ell := by
        have := (le_div_iff₀ (show 0 < 3376 * Est.M_T by positivity)).mp he_κ; linarith
      nlinarith
    have herr_le : Est.M_T * (‖q_ex - p₀‖ ^ 2 + ‖q_ex - p₀‖ * max 0 (‖v‖ - 1) +
        2 * (max 0 (‖v‖ - 1)) ^ 2) ≤ (κ_sec / 4) * qdist := by
      rw [hq_norm, hmax]
      have hq2 : qdist ^ 2 ≤ e ^ 2 := by nlinarith
      have hqv : qdist * (‖v‖ - 1) ≤ 10 * e ^ 2 := by nlinarith
      have hv2 : (‖v‖ - 1) ^ 2 ≤ 100 * e ^ 2 := by nlinarith
      nlinarith
    have hInn : (3 / 4 : ℝ) * κ_sec * qdist ≤ inner ℝ (T₁ v - a) z_s := by
      have h1 := (abs_le.mp hT.2).1
      rw [hq0_eq] at h1
      have hκv := hκ_ge _ hT.1
      nlinarith
    have hNorm : ‖T₁ v - a‖ ≤ 4 * Est.M_T * qdist := by
      have h1 := (Est.hTaylor q_ex hqex_mem v hv_mem).2.2.1
      rw [hq_norm, hmax] at h1
      have hv2 : (‖v‖ - 1) ^ 2 ≤ 100 * e ^ 2 := by nlinarith
      nlinarith
    have hNorm_box : ‖T₁ v - a‖ ≤ d_box / 4 := by
      have h1 : 16 * Est.M_T * e ≤ d_box := by
        have := (le_div_iff₀ (show 0 < 16 * Est.M_T by positivity)).mp he_d16; linarith
      nlinarith
    refine ⟨hNorm_box, by nlinarith, ?_⟩
    have hc_prod : c₀ * (4 * Est.M_T) ≤ (3 / 4 : ℝ) * κ_sec := by
      have := (le_div_iff₀ (show 0 < 16 * Est.M_T by positivity)).mp hc0_le2; linarith
    have : c₀ * ‖T₁ v - a‖ ≤ c₀ * (4 * Est.M_T * qdist) :=
      mul_le_mul_of_nonneg_left hNorm hc0_pos.le
    nlinarith
  have hPert (c p₁ : Euc 2) (hc_box : ‖c - a‖ ≤ d_box / 2) (hc_in : m_in ≤ inner ℝ (c - a) z_s)
      (hc_cone : c₀ * ‖c - a‖ ≤ inner ℝ (c - a) z_s) (hdist : ‖p₁ - c‖ ≤ 2 * Est.M_T * δ_tor) :
      ‖p₁ - a‖ < d_box ∧ (3 / 4 : ℝ) * m_in ≤ inner ℝ (p₁ - a) z_s ∧
      c_cone * ‖p₁ - a‖ ≤ inner ℝ (p₁ - a) z_s ∧ (5 / 8 : ℝ) * c₀ * ‖p₁ - a‖ ≤ inner ℝ (p₁ - a) z_s := by
    have hnorm : ‖p₁ - a‖ ≤ ‖c - a‖ + 2 * Est.M_T * δ_tor := by
      have := norm_add_le (p₁ - c) (c - a); rw [sub_add_sub_cancel] at this; linarith
    have hInn : inner ℝ (c - a) z_s - 2 * Est.M_T * δ_tor ≤ inner ℝ (p₁ - a) z_s := by
      have hEq : p₁ - a = (c - a) + (p₁ - c) := by abel
      rw [hEq, inner_add_left]
      have habs := abs_real_inner_le_norm (p₁ - c) z_s
      rw [hzs, mul_one] at habs; linarith [(abs_le.mp habs).1]
    have hInn_pos : (3 / 4 : ℝ) * m_in ≤ inner ℝ (p₁ - a) z_s := by nlinarith [hc0_le, hm_in0]
    have hConeStrong : (5 / 8 : ℝ) * c₀ * ‖p₁ - a‖ ≤ inner ℝ (p₁ - a) z_s := by
      have h1 : (5 / 8 : ℝ) * c₀ * ‖p₁ - a‖ ≤ (5 / 8 : ℝ) * inner ℝ (c - a) z_s +
          (5 / 8 : ℝ) * c₀ * (2 * Est.M_T * δ_tor) := by nlinarith [hc_cone, hnorm, hc0_pos]
      have h2 : (5 / 8 : ℝ) * c₀ * (2 * Est.M_T * δ_tor) ≤ (1 / 8 : ℝ) * inner ℝ (c - a) z_s := by
        nlinarith [hc0_le, hc_in, hδtor_cone]
      have h3 : 2 * Est.M_T * δ_tor ≤ (1 / 8 : ℝ) * inner ℝ (c - a) z_s := by
        nlinarith [hc0_le, hc_in, hδtor_cone]
      linarith
    refine ⟨by linarith, hInn_pos, ?_, hConeStrong⟩
    have : c_cone * ‖p₁ - a‖ ≤ (5 / 8 : ℝ) * c₀ * ‖p₁ - a‖ := by
      dsimp [c_cone]; nlinarith [hc0_pos, norm_nonneg (p₁ - a)]
    linarith
  -- Step 3: Open forward-cone smoothing room `V_cone` between Phase A and Phase BC
  let V_cone : Set Euc4 :=
    {q : Euc4 | ‖euc4FstCLM q - a‖ < d_box ∧ r_end + e / 8 < ‖euc4SndCLM q‖ ∧
      ‖euc4SndCLM q‖ < R_out ∧ ‖euc4SndCLM q‖ < 1 + d_box ∧
      0 < inner ℝ (euc4FstCLM q - a) z_s ∧ c_cone * ‖euc4FstCLM q - a‖ < inner ℝ (euc4FstCLM q - a) z_s}
  have hV_open : IsOpen V_cone := by
    have hc1 : Continuous (fun q : Euc4 => ‖euc4FstCLM q - a‖) :=
      (euc4FstCLM.continuous.sub continuous_const).norm
    have hc2 : Continuous (fun q : Euc4 => ‖euc4SndCLM q‖) := euc4SndCLM.continuous.norm
    have hc3 : Continuous (fun q : Euc4 => inner ℝ (euc4FstCLM q - a) z_s) :=
      (euc4FstCLM.continuous.sub continuous_const).inner continuous_const
    exact (isOpen_lt hc1 continuous_const).inter ((isOpen_lt continuous_const hc2).inter
      ((isOpen_lt hc2 continuous_const).inter ((isOpen_lt hc2 continuous_const).inter
        ((isOpen_lt continuous_const hc3).inter (isOpen_lt (continuous_const.mul hc1) hc3)))))
  have hSeamAB : ∀ q : attachingRegion,
      Φ_A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_BC.F (handleToEuc4 q.1) :=
    fun q => (hA_out q).trans (hBC_in q).symm
  have hSepAB : Disjoint (Φ_A.F '' cdx25B_openAnnulus) (Φ_BC.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 := (hA_props z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.2.1 hz₁
    have h2 := (hBC_props z₂ hz₂).1
    have hEq2 : ‖(euc4ToEuc2Prod (Φ_A.F z₁)).2‖ = ‖euc4SndCLM (Φ_BC.F z₂)‖ := congrArg (‖euc4SndCLM ·‖) hEq.symm
    linarith
  have hRoomAB : ∀ q : attachingRegion, Φ_BC.F (handleToEuc4 q.1) ∈ V_cone := fun q => by
    rw [hBC_in q]
    have hv_n : ‖r_mid • q.1.1.1‖ = r_mid := by
      rw [norm_smul, Real.norm_of_nonneg (by dsimp [r_mid]; linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hTc := hT1_cone (r_mid • q.1.1.1) (by rw [hv_n]; dsimp [r_mid]; linarith) (by rw [hv_n]; linarith)
    have hMem_rm : euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
      ⟨(q_ex, r_mid • q.1.1.1), ⟨hqex_mem, mem_closedBall_zero_iff.mpr (by rw [hv_n]; linarith)⟩, rfl⟩
    have hAT_le : ‖A_T (r_mid • q.1.1.1) (L_end q.1.2.1)‖ ≤ Est.M_T := by
      have h1 : ‖A_T (r_mid • q.1.1.1)‖ ≤ Est.M_T :=
        (childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ hMem_rm).2.2.1
      have h2 : ‖L_end q.1.2.1‖ ≤ 1 := by rw [hLend_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by nlinarith [norm_nonneg (L_end q.1.2.1)])
    have hdist : ‖(T₁ (r_mid • q.1.1.1) + δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1)) -
        T₁ (r_mid • q.1.1.1)‖ ≤ 2 * Est.M_T * δ_tor := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδtor0.le]; nlinarith
    have hP := hPert _ _ (by linarith [hTc.1]) ((min_le_right _ _).trans hTc.2.1) hTc.2.2 hdist
    have hFst : euc4FstCLM (euc2ProdToEuc4 (T₁ (r_mid • q.1.1.1) + δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1),
        r_mid • q.1.1.1)) = T₁ (r_mid • q.1.1.1) + δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hSnd : euc4SndCLM (euc2ProdToEuc4 (T₁ (r_mid • q.1.1.1) + δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1),
        r_mid • q.1.1.1)) = r_mid • q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hFst]; exact hP.1
    · rw [hSnd, hv_n]; dsimp [r_mid]; linarith
    · rw [hSnd, hv_n]; exact hrmid_lt
    · rw [hSnd, hv_n]; linarith
    · rw [hFst]; linarith [hP.2.1]
    · rw [hFst]
      have hpos : 0 < ‖T₁ (r_mid • q.1.1.1) + δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1) - a‖ := by
        by_contra hle; push Not at hle
        have h0 : T₁ (r_mid • q.1.1.1) + δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1) - a = 0 :=
          norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
        have := hP.2.1; rw [h0, inner_zero_left] at this; linarith
      dsimp [c_cone]; nlinarith [hP.2.2.2, hc0_pos]
  obtain ⟨Φ, hΦ_in, hΦ_out, hΦ_sub, hΦ_open⟩ := cdx25B2_join_annuli Φ_A Φ_BC hV_open hSeamAB hSepAB hRoomAB
  refine ⟨flipW, Φ, fun q => (hΦ_in q).trans (hA_in q), fun q => (hΦ_out q).trans (hBC_out q), ?_, ?_⟩
  · -- Clause 3: box + radial + forward-cone bounds on ALL of `Φ '' cdx25B_annulus`
    intro z hz
    rcases hΦ_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]
      have hA := hA_props z₁ hz₁
      have hR_box : ‖(euc4ToEuc2Prod (Φ_A.F z₁)).2‖ < 1 + d_box := by linarith [hA.2.2.1]
      have hR_gt1 : 1 < ‖(euc4ToEuc2Prod (Φ_A.F z₁)).2‖ := by dsimp [r_mid] at hA; linarith [hA.2.1]
      by_cases hu : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 7 / 6
      · have hB := ha_ball _ (hA.2.2.2.2.1 hu)
        refine ⟨by linarith [hB.1], hR_gt1, hA.2.2.1, hR_box, by linarith [hB.2.1], ?_⟩
        dsimp [c_cone]; nlinarith [hB.2.2, hc0_pos, norm_nonneg ((euc4ToEuc2Prod (Φ_A.F z₁)).1 - a)]
      · push Not at hu
        obtain ⟨c, hc_seg, hc_dist⟩ := hA.2.2.2.2.2 hu.le
        obtain ⟨s₁, s₂, hs₁, hs₂, hs12, rfl⟩ := hc_seg
        have hv_bd : 1 ≤ ‖(euc4ToEuc2Prod (Φ_A.F z₁)).2‖ ∧ ‖(euc4ToEuc2Prod (Φ_A.F z₁)).2‖ ≤ R_out :=
          ⟨hR_gt1.le, hA.2.2.1⟩
        have h1 := ha_ball a_exit (mem_closedBall_self hδout0.le)
        have h2 := hT1_cone _ (by rw [← hA.1]; exact hv_bd.1) (by rw [← hA.1]; exact hv_bd.2)
        have hc_sub : (s₁ • a_exit + s₂ • T₁ _) - a = s₁ • (a_exit - a) + s₂ • (T₁ _ - a) := by
          have : a = (s₁ + s₂) • a := by rw [hs12, one_smul]
          conv_lhs => rw [this, add_smul]
          rw [smul_sub, smul_sub]; abel
        have hc_box : ‖(s₁ • a_exit + s₂ • T₁ _) - a‖ ≤ d_box / 2 := by
          rw [hc_sub]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₁, Real.norm_of_nonneg hs₂]
          nlinarith [h1.1, h2.1]
        have hc_in : m_in ≤ inner ℝ ((s₁ • a_exit + s₂ • T₁ _) - a) z_s := by
          rw [hc_sub, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [conj_trivial]
          have hm1 : m_in ≤ inner ℝ (a_exit - a) z_s := (min_le_left _ _).trans h1.2.1
          have hm2 : m_in ≤ inner ℝ (T₁ _ - a) z_s := (min_le_right _ _).trans h2.2.1
          nlinarith
        have hc_co : c₀ * ‖(s₁ • a_exit + s₂ • T₁ _) - a‖ ≤ inner ℝ ((s₁ • a_exit + s₂ • T₁ _) - a) z_s := by
          rw [hc_sub, inner_add_left, inner_smul_left, inner_smul_left]
          simp only [conj_trivial]
          have htri := norm_add_le (s₁ • (a_exit - a)) (s₂ • (T₁ _ - a))
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₁, Real.norm_of_nonneg hs₂] at htri
          nlinarith [h1.2.2, h2.2.2, hc0_pos]
        have hP := hPert _ _ hc_box hc_in hc_co (by linarith [hc_dist, hMT0, hδtor0])
        exact ⟨hP.1, hR_gt1, hA.2.2.1, hR_box, by linarith [hP.2.1], hP.2.2.1⟩
    · exact ⟨hV.1, by linarith [hV.2.1], hV.2.2.1.le, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.le⟩
    · rw [← hEq]
      have hBC := hBC_props z₂ hz₂
      let u₂ := (euc4ToEuc2Prod z₂).1
      let r_z := r_mid - 2 * (r_mid - r_end) * (‖u₂‖ - 1)
      let v_z := r_z • (‖u₂‖⁻¹ • u₂)
      have hrz_lo : r_end ≤ r_z := by dsimp [r_z, r_mid]; nlinarith [hz₂.2.1]
      have hrz_hi : r_z ≤ r_mid := by dsimp [r_z, r_mid]; nlinarith [hz₂.1]
      have hvz_norm : ‖v_z‖ = r_z := by
        dsimp [v_z]
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz₂.1])),
          inv_mul_cancel₀ (by linarith [hz₂.1]), mul_one]
      have hTc := hT1_cone v_z (by rw [hvz_norm]; linarith) (by rw [hvz_norm]; linarith)
      have hP := hPert _ _ (by linarith [hTc.1]) ((min_le_right _ _).trans hTc.2.1) hTc.2.2 hBC.2.1
      have hSnd_gt1 : 1 < ‖(euc4ToEuc2Prod (Φ_BC.F z₂)).2‖ := by
        have htri := norm_add_le (euc4SndCLM (Φ_BC.F z₂)) (v_z - euc4SndCLM (Φ_BC.F z₂))
        rw [add_sub_cancel, norm_sub_rev] at htri
        have hdiff : ‖euc4SndCLM (Φ_BC.F z₂) - v_z‖ ≤ e / 16 := by linarith [hBC.2.2.1, hTailBC, hδtor_e32]
        change 1 < ‖euc4SndCLM (Φ_BC.F z₂)‖; linarith
      exact ⟨hP.1, hSnd_gt1, by linarith [hBC.1], by linarith [hBC.1], by linarith [hP.2.1], hP.2.2.1⟩
  · -- Clause 4: Region-1 separation on `Φ '' cdx25B_openAnnulus`
    intro z hz q' hq' v' hv'lo hv'hi hEq
    have hq'_norm : ‖q' - p₀‖ ≤ 5 * ell * e := by simpa [mem_closedBall, dist_eq_norm] using hq'
    have hq'_δ0 : q' ∈ Metric.closedBall p₀ Est.δ₀ := by
      rw [mem_closedBall, dist_eq_norm]; have : 5 * ell ≤ 1 := by linarith
      nlinarith
    have hv'_eps : v' ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀) :=
      mem_closedBall_zero_iff.mpr (by linarith)
    have hT2_bd : ‖euc4SndCLM (T (euc2ProdToEuc4 (q', v')))‖ ≤ r_end + e / 8 := by
      have hT := (Est.hTaylor q' hq'_δ0 v' hv'_eps).2.2.2
      have hmax : max (0 : ℝ) (‖v'‖ - 1) = ‖v'‖ - 1 := max_eq_right (by linarith)
      rw [hmax] at hT
      have hsq : (‖v'‖ - 1) ^ 2 ≤ 4 * e ^ 2 := by nlinarith
      have h1 : 2 * Est.M_T * (5 * ell * e) ≤ (10 / 128 : ℝ) * e := by
        have : Est.M_T * ell ≤ 1 / 128 := by nlinarith [Est.hS, hell0]
        nlinarith
      have h2 : 2 * Est.M_T * (4 * e ^ 2) ≤ (8 / 4096 : ℝ) * e := by
        have : Est.M_T * e ≤ 1 / 4096 := by nlinarith [Est.hS, he0]
        nlinarith
      have htri := norm_add_le (euc4SndCLM (T (euc2ProdToEuc4 (q', v'))) - v') v'
      rw [sub_add_cancel] at htri; linarith
    rcases hΦ_open ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq₁⟩ | hV) | ⟨z₂, hz₂, hEq₂⟩
    · have hA := (hA_props z₁ hz₁).2.1
      have h2 : ‖euc4SndCLM (T (euc2ProdToEuc4 (q', v')))‖ = ‖(euc4ToEuc2Prod (Φ_A.F z₁)).2‖ :=
        congrArg (‖euc4SndCLM ·‖) (hEq.symm.trans hEq₁.symm)
      dsimp [r_mid] at hA; linarith
    · rw [hEq] at hV; linarith [hV.2.1]
    · have hBC := hBC_props z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩
      let u₂ := (euc4ToEuc2Prod z₂).1; let w₂ := (euc4ToEuc2Prod z₂).2
      let r_z := r_mid - 2 * (r_mid - r_end) * (‖u₂‖ - 1)
      let v_z := r_z • (‖u₂‖⁻¹ • u₂)
      have hrz_gt : r_end < r_z := by dsimp [r_z, r_mid]; nlinarith [hz₂.2.1]
      have hrz_hi : r_z ≤ r_mid := by dsimp [r_z, r_mid]; nlinarith [hz₂.1]
      have hvz_norm : ‖v_z‖ = r_z := by
        dsimp [v_z]
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hz₂.1])),
          inv_mul_cancel₀ (by linarith [hz₂.1]), mul_one]
      by_cases hcase : r_z ≤ r_end + (r_mid₁ - r_end) / 4
      · have hExact := hBC.2.2.2 hcase
        have hMem1 : euc2ProdToEuc4 (q_ex + δ_tor • L_end w₂, v_z) ∈ W := by
          refine Est.hBox ⟨(q_ex + δ_tor • L_end w₂, v_z), ⟨?_, mem_closedBall_zero_iff.mpr (by rw [hvz_norm]; linarith [Est.hε])⟩, rfl⟩
          rw [mem_closedBall, dist_eq_norm, show q_ex + δ_tor • L_end w₂ - p₀ = (q_ex - p₀) + δ_tor • L_end w₂ by abel]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
          have hw : ‖w₂‖ ≤ 1 := hz₂.2.2
          nlinarith [Est.hδ]
        have hMem2 : euc2ProdToEuc4 (q', v') ∈ W :=
          Est.hBox ⟨(q', v'), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hq'_δ0,
            Metric.closedBall_subset_closedBall (by linarith [Est.hε]) hv'_eps⟩, rfl⟩
        have hT_eq : T (euc2ProdToEuc4 (q_ex + δ_tor • L_end w₂, v_z)) = T (euc2ProdToEuc4 (q', v')) :=
          hExact.symm.trans (hEq₂.trans hEq)
        have hArg := hT_inj hMem1 hMem2 hT_eq
        have hv_eq : v_z = v' := by
          have := congrArg (fun x => (euc4ToEuc2Prod x).2) hArg
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at this; exact this
        rw [hv_eq] at hvz_norm; linarith
      · push Not at hcase
        have htri := norm_add_le (euc4SndCLM (Φ_BC.F z₂)) (v_z - euc4SndCLM (Φ_BC.F z₂))
        rw [add_sub_cancel, norm_sub_rev] at htri
        have hdiff : ‖euc4SndCLM (Φ_BC.F z₂) - v_z‖ ≤ e / 16 := by linarith [hBC.2.2.1, hTailBC, hδtor_e32]
        have hEqSnd : ‖euc4SndCLM (T (euc2ProdToEuc4 (q', v')))‖ = ‖euc4SndCLM (Φ_BC.F z₂)‖ :=
          congrArg (‖euc4SndCLM ·‖) (hEq.symm.trans hEq₂.symm)
        dsimp [r_mid₁] at hcase; linarith

#print axioms cdx25B2_corner1_Lend_norm
#print axioms cdx25B2_corner1_Lend_bij
#print axioms cdx25B2_seamBridge_euc4_cone

end Poincare4DModern.Core
