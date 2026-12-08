import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06B1_SeamConeAndClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06A2_PhaseBCTaylor4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_80_NativeBridgeLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_90_LinearSeamBudget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 06B: Seam Bridge Assembly & Clearances
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06B_SeamBridgeModelAndLift4D`)

Assembles the lifted 3-stage seam bridge `E_seam` (`Φ_A` + `Φ_untwist` + `Φ_BC`) connecting the
flipped budgeted base annulus `A_base_flip` smoothly and regularly to the exact torus-chart exit
face `(S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (q_ex + δ_tor • L_out w, r_end • û))`,
where `L_out := s31cSeamL (!(J.D.GN.glued p).sgnV1)` matches the `-180°` turn parity of `T1..T7`
into `T8..T9` and `E_exit`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

section SeamBridge

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}

/-- Bundled seam-bridge output (`A_base_flip` + `E_seam`) on one puncture `(x, j)` of `J`. -/
structure Sub25ChildAGlueSeamBridgeData
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    (e r_end qdist δ_tor η_cut : ℝ) where
  flipW : Bool
  A_base_flip : Cdx25B2RegularAnnulus M
  E_seam : Cdx25B2RegularAnnulus M
  hAflip_in : ∀ q : attachingRegion, A_base_flip.F (handleToEuc4 q.1) =
    (s31cFramedDiskBoundaryFlip EP.Sph.b_punc flipW).map q
  hAflip_img : A_base_flip.F '' cdx25B_annulus = EP.A_base.F '' cdx25B_annulus
  hAflip_open : A_base_flip.F '' cdx25B_openAnnulus = EP.A_base.F '' cdx25B_openAnnulus
  hSeam_in : ∀ q : attachingRegion,
    A_base_flip.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E_seam.F (handleToEuc4 q.1)
  hSeam_out : ∀ q : attachingRegion,
    E_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      (S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1
        (s31cMerTubeChart4D false (euc2ProdToEuc4
          (s31cSeamP0 + WithLp.toLp 2 ![-qdist, 0] +
            δ_tor • s31cSeamL (!(J.D.GN.glued (sub25EP_p J x j)).sgnV1) q.1.2.1,
           r_end • q.1.1.1)))
  hSep_A_E : Disjoint (A_base_flip.F '' cdx25B_openAnnulus) (E_seam.F '' cdx25B_annulus)
  hE_in_box : E_seam.F '' cdx25B_annulus ⊆
    (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
      childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box)
  hE_in_room : E_seam.F '' cdx25B_annulus ⊆ J.Room (sub25EP_t J x j)
  hE_car : Disjoint (E_seam.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x)
  hE_exact : Disjoint (E_seam.F '' cdx25B_annulus)
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hE_sph : Disjoint (E_seam.F '' cdx25B_annulus) (Set.range EP.Sph.D_sph.disc.framing)
  hE_exit : Disjoint (E_seam.F '' cdx25B_annulus) (EP.E_exit.F '' cdx25B_annulus)
  hE_torCor : Disjoint (E_seam.F '' cdx25B_annulus) (sub25EP_torCor J x j)
  hE_Moff : Disjoint (E_seam.F '' cdx25B_annulus)
    ((S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 ''
      cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - EP.δ_near) (1 / 8) 1 1)
  hE_open_sep : E_seam.F '' cdx25B_openAnnulus ⊆
    (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
      {z : Euc4 | z ∈ childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box) ∧
        (euc4ToEuc2Prod z).1 ∈ sub25SeamConeSlice (sub25EP_a J x j) (sub25EP_z J x j) EP.d_box η_cut ∧
        (r_end + 3 * e / 16 < ‖(euc4ToEuc2Prod z).2‖ ∨
          ∃ (w v_z : Euc 2), ‖w‖ ≤ 1 ∧ r_end < ‖v_z‖ ∧ ‖v_z‖ ≤ r_end + e / 4 ∧
            z = EP.Ttr (euc2ProdToEuc4
              (s31cSeamP0 + WithLp.toLp 2 ![-qdist, 0] +
                δ_tor • s31cSeamL (!(J.D.GN.glued (sub25EP_p J x j)).sgnV1) w, v_z)))}

/-- For any `(J, x, j, EP)`, supplies `(c_η, ell, e_cap)` such that for every valid `(e, r_end, qdist)`
there exists `δ_max > 0` yielding `Sub25ChildAGlueSeamBridgeData` for all `0 < δ_tor ≤ δ_max`. -/
theorem sub25ChildAGlue_exists_seam_bridge
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j) :
    let c_η : ℝ := min (min (EP.c_out / (64 * EP.M_Tu)) (EP.c_Au / (16 * EP.M_Tu))) (1 / 8)
    ∃ (ell e_cap : ℝ), 0 < ell ∧ ell ≤ 1 / 8 ∧ 0 < e_cap ∧
      e_cap ≤ EP.δ_near / 4 ∧ e_cap ≤ EP.ε_near / 6 ∧
      ∀ (e r_end qdist : ℝ), 0 < e → e ≤ e_cap →
        1 + 3 * e / 2 ≤ r_end → r_end ≤ 1 + 2 * e →
        (3 / 4 : ℝ) * ell * e ≤ qdist → qdist ≤ (5 / 4 : ℝ) * ell * e →
        ∃ δ_max : ℝ, 0 < δ_max ∧
          ∀ (δ_tor : ℝ), 0 < δ_tor → δ_tor ≤ δ_max →
            Nonempty (Sub25ChildAGlueSeamBridgeData J x j EP e r_end qdist δ_tor (c_η * e)) := by
  intro c_η
  let p := sub25EP_p J x j
  let t := sub25EP_t J x j
  let z_s := sub25EP_z J x j
  let a_s := sub25EP_a J x j
  let F_base := (S1.B.base t.1).F (S1.ρ t.1)
  let Est := EP.Est
  let sgnL : Bool := !(J.D.GN.glued p).sgnV1
  have hMT0 : 0 < Est.M_T := by linarith [Est.hM]
  have hMst0 : 0 < Est.M_st := by linarith [Est.hS]
  have hMTu0 : 0 < EP.M_Tu := by linarith [EP.hMTu1]
  have hcη0 : 0 < c_η :=
    lt_min (lt_min (div_pos EP.hcout0 (by positivity)) (div_pos EP.hcAu0 (by positivity))) (by norm_num)
  have hcη_Au : c_η ≤ EP.c_Au / (16 * EP.M_Tu) := (min_le_left _ _).trans (min_le_right _ _)
  have hcη_eighth : c_η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨ell_0, e_cap_0, hell0, hell0_le, hecap0, hBud0⟩ :=
    cdx25B_linear_seam_budget EP.hRout1 Est.hδ Est.hc Est.hM Est.hS
  let ell : ℝ := min ell_0 (c_η / (24 * Est.M_T))
  have hell0' : 0 < ell := lt_min hell0 (div_pos hcη0 (by positivity))
  have hell_le0 : ell ≤ ell_0 := min_le_left _ _
  have hell_le : ell ≤ 1 / 8 := hell_le0.trans hell0_le
  have hell_cη : 24 * Est.M_T * ell ≤ c_η := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 24 * Est.M_T)).mp (min_le_right ell_0 (c_η / (24 * Est.M_T)))
    linarith
  let e_cap : ℝ := min (min e_cap_0 ((EP.R_out - 1) / 10))
    (min (min (EP.δ_near / 4) (EP.ε_near / 6)) (min (c_η / (160 * Est.M_T)) (min (EP.d_box / 2) (Est.ε₀ / 6))))
  have hecap_pos : 0 < e_cap :=
    lt_min (lt_min hecap0 (by linarith [EP.hRout1]))
      (lt_min (lt_min (by linarith [EP.hδnear0]) (by linarith [EP.hεnear0]))
        (lt_min (div_pos hcη0 (by positivity)) (lt_min (by linarith [EP.hdbox0]) (by linarith [Est.hε]))))
  have hecap_δn : e_cap ≤ EP.δ_near / 4 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hecap_εn : e_cap ≤ EP.ε_near / 6 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨ell, e_cap, hell0', hell_le, hecap_pos, hecap_δn, hecap_εn, ?_⟩
  intro e r_end qdist he0 he_le hr_lo hr_hi hq_lo hq_hi
  have he_cap0 : e ≤ e_cap_0 := he_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he_Rout : e ≤ (EP.R_out - 1) / 10 := he_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he_cη : e ≤ c_η / (160 * Est.M_T) :=
    he_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_dbox : e ≤ EP.d_box / 2 :=
    he_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he_eps0 : e ≤ Est.ε₀ / 6 :=
    he_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let η_cut : ℝ := c_η * e
  have hη0 : 0 < η_cut := mul_pos hcη0 he0
  have hη_e8 : η_cut ≤ e / 8 := by dsimp only [η_cut]; nlinarith [hcη_eighth, he0]
  have hη_box : η_cut < EP.d_box := by linarith [hη_e8, he_dbox, EP.hdbox0]
  let r_mid : ℝ := r_end + 2 * e
  let r_mid₂ : ℝ := r_end + 5 * e / 2
  have hrmid_lt2 : r_mid < r_mid₂ := by dsimp only [r_mid, r_mid₂]; linarith
  have hrmid2_ltR : r_mid₂ < EP.R_out := by dsimp only [r_mid₂]; linarith
  have hrmid2_eps : r_mid₂ ≤ 1 + Est.ε₀ := by dsimp only [r_mid₂]; linarith
  have hrmid_eps : r_mid ≤ 1 + Est.ε₀ := by linarith
  have hq0 : 0 < qdist := lt_of_lt_of_le (by positivity) hq_lo
  let qdist_0 : ℝ := (5 / 4 : ℝ) * ell_0 * e
  have hq_le0 : qdist ≤ qdist_0 := hq_hi.trans (by dsimp only [qdist_0]; nlinarith [hell_le0, he0])
  have hB := hBud0 e r_end qdist_0 he0 he_cap0 hr_lo hr_hi (by dsimp only [qdist_0]; nlinarith [hell0, he0]) le_rfl
  let q_ex : Euc 2 := s31cSeamP0 + WithLp.toLp 2 ![-qdist, 0]
  have hqex_norm : ‖q_ex - s31cSeamP0‖ = qdist := by
    have hsub : q_ex - s31cSeamP0 = WithLp.toLp 2 ![-qdist, 0] := by dsimp only [q_ex]; abel
    rw [hsub, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, abs_of_pos hq0]
  have hqex_half : ‖q_ex - s31cSeamP0‖ ≤ Est.δ₀ / 2 := by rw [hqex_norm]; exact hq_le0.trans hB.2.2.2.2.2.1
  have hqex_ball : q_ex ∈ Metric.closedBall s31cSeamP0 Est.δ₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith [Est.hδ]
  have hSmall1 : Est.M_T * (‖q_ex - s31cSeamP0‖ + (r_mid - 1)) ≤ min (1 / 8) (Est.c_A / (32 * Est.M_T)) := by
    rw [hqex_norm]; exact (mul_le_mul_of_nonneg_left (by linarith) hMT0.le).trans hB.2.2.2.2.2.2.2.1
  have hSmall2 : (2 * Est.M_st / e) * (2 * Est.M_T * (‖q_ex - s31cSeamP0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := by
    rw [hqex_norm]
    have hgap : (r_end + 2 * e) - (r_end + e) = e := by ring
    have h1 := hB.2.2.2.2.2.2.2.2; dsimp only at h1; rw [hgap] at h1
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)).trans h1
  obtain ⟨δ_max_BC, hδBC0, hBC_build⟩ :=
    sub25ChildAGlue_phaseBC_4D EP.hWtr_open EP.hTtr_cd Est hqex_half sgnL he0 (by linarith) hrmid_eps hSmall1 hSmall2
  let δ_max : ℝ := min δ_max_BC (min (ell * e / 4) (EP.δ_near / 4))
  have hδmax0 : 0 < δ_max := lt_min hδBC0 (lt_min (by positivity) (by linarith [EP.hδnear0]))
  refine ⟨δ_max, hδmax0, fun δ_tor hδtor0 hδtor_le => ?_⟩
  have hδ_BC : δ_tor ≤ δ_max_BC := hδtor_le.trans (min_le_left _ _)
  have hδ_ell : δ_tor ≤ ell * e / 4 := hδtor_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_near : δ_tor ≤ EP.δ_near / 4 := hδtor_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hDisp_lt : 2 * Est.M_T * (qdist + (r_mid₂ - 1) ^ 2) + 2 * Est.M_T * δ_tor < η_cut / 2 := by
    have ht1 : 2 * Est.M_T * qdist ≤ (5 / 48 : ℝ) * η_cut := by
      have h1 : Est.M_T * ell * e ≤ (1 / 24 : ℝ) * η_cut := by dsimp only [η_cut]; nlinarith [hell_cη, he0]
      nlinarith [hq_hi, hMT0, h1]
    have ht2 : 2 * Est.M_T * (r_mid₂ - 1) ^ 2 ≤ (81 / 320 : ℝ) * η_cut := by
      have hrm : r_mid₂ - 1 ≤ (9 / 2 : ℝ) * e := by dsimp only [r_mid₂]; linarith
      have hrm_pos : 0 ≤ r_mid₂ - 1 := by dsimp only [r_mid₂]; linarith
      have hsq : (r_mid₂ - 1) ^ 2 ≤ (81 / 4 : ℝ) * e ^ 2 := by nlinarith
      have he_m : 160 * Est.M_T * e ≤ c_η := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 160 * Est.M_T)).mp he_cη; linarith
      dsimp only [η_cut]; nlinarith [hsq, he_m, hMT0, he0]
    have ht3 : 2 * Est.M_T * δ_tor ≤ (1 / 48 : ℝ) * η_cut := by
      have h1 : Est.M_T * ell * e ≤ (1 / 24 : ℝ) * η_cut := by dsimp only [η_cut]; nlinarith [hell_cη, he0]
      nlinarith [hδ_ell, hMT0, h1]
    linarith
  let H_out := sub25SeamConeSlice a_s z_s EP.d_box η_cut
  have hH_open := sub25SeamConeSlice_isOpen a_s z_s EP.d_box η_cut
  have hH_conv := sub25SeamConeSlice_convex a_s z_s EP.d_box η_cut
  have hH_exit := sub25SeamConeSlice_exitBall_sub hη0 EP.hsrc0 EP.hsrc_box EP.hExitBall
  -- 1. Orientation flip `flipW` & flipped base annulus `A_base_flip`:
  let q0_euc : Euc4 := euc2ProdToEuc4 (q_ex, 0)
  have hq0_box : q0_euc ∈ childBAnnProdBox s31cSeamP0 Est.δ₀ (1 + Est.ε₀) :=
    ⟨(q_ex, 0), ⟨hqex_ball, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith [Est.hε])⟩, rfl⟩
  let A_q0 : Euc 2 →L[ℝ] Euc 2 := s31cSeamAT EP.Ttr q0_euc
  have hAq0_bij : Function.Bijective A_q0 := (Est.hBlock q0_euc hq0_box).2.1
  obtain ⟨flipW, hdet⟩ := cdx25B2_seam_flip_orientation A_q0 (s31cSeamL sgnL) hAq0_bij (s31cSeamL_bijective sgnL)
  obtain ⟨A_base_flip, hAflip_img, hAflip_open, hAflip_in, hAflip_out⟩ :=
    cdx25B2_regular_annulus_flip EP.A_base flipW
  -- 2. Euclidean stages `Φ_A`, `Φ_un`, `Φ_BC`:
  let a_tgt : Euc 2 := euc4FstCLM (EP.Ttr q0_euc)
  let M_tgt : Euc 2 →L[ℝ] Euc 2 := A_q0.comp (s31cSeamL sgnL)
  have hH_tgt : ∀ w : Euc 2, ‖w‖ ≤ 1 → a_tgt + δ_tor • M_tgt w ∈ H_out := by
    intro w hw
    have ha_bd := (Est.hTaylor q_ex hqex_ball 0 (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith [Est.hε]))).2.2.1
    simp only [norm_zero, zero_sub, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), zero_pow two_ne_zero, add_zero] at ha_bd
    have hAq_op : ‖A_q0‖ ≤ Est.M_T := (s31cSeam_block_norm_le (Est.hBlock q0_euc hq0_box).2.2.1).1
    have hMw : ‖δ_tor • M_tgt w‖ ≤ Est.M_T * δ_tor := by
      rw [norm_smul, Real.norm_of_nonneg hδtor0.le]
      calc δ_tor * ‖A_q0 (s31cSeamL sgnL w)‖ ≤ δ_tor * (‖A_q0‖ * ‖s31cSeamL sgnL w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm A_q0 _) hδtor0.le
        _ ≤ δ_tor * (Est.M_T * 1) := by
          rw [s31cSeamL_norm]; exact mul_le_mul_of_nonneg_left (mul_le_mul hAq_op hw (norm_nonneg _) hMT0.le) hδtor0.le
        _ = Est.M_T * δ_tor := by ring
    have hdist : ‖(a_tgt + δ_tor • M_tgt w) - a_s‖ < η_cut / 2 := by
      have htri : ‖(a_tgt + δ_tor • M_tgt w) - a_s‖ ≤ ‖a_tgt - a_s‖ + ‖δ_tor • M_tgt w‖ := by
        simpa [add_sub_right_comm] using norm_add_le (a_tgt - a_s) (δ_tor • M_tgt w)
      rw [hqex_norm] at ha_bd
      nlinarith [htri, ha_bd, hMw, hDisp_lt, sq_nonneg (r_mid₂ - 1), hMT0, hδtor0]
    exact sub25SeamConeSlice_mem_of_norm hη_box hdist
  obtain ⟨U_A, Φ_A, hUA_open, hUA_sub, hΦA_cd, hΦA_bij, hΦA_inj, hΦA_in, hΦA_out, hΦA_img⟩ :=
    s31c_seam_stageA_adapter4D EP.hδout0 hδtor0 (by dsimp only [r_mid₂]; linarith) hrmid2_ltR
      hH_open hH_conv hH_exit hH_tgt flipW hdet
  obtain ⟨U_un, Φ_un, hUun_open, hUun_sub, hΦun_cd, hΦun_bij, hΦun_inj, hΦun_in, hΦun_out, hΦun_img⟩ :=
    sub25ChildAGlue_fiberUntwist4D EP.hWtr_open EP.hTtr_cd Est hqex_ball sgnL hδtor0
      (by dsimp only [r_mid]; linarith) hrmid_lt2 hrmid2_eps
  obtain ⟨U_BC, Φ_BC, hUBC_open, hUBC_sub, hΦBC_cd, hΦBC_bij, hΦBC_inj, hΦBC_in, hΦBC_out, hΦBC_img⟩ :=
    hBC_build hδtor0 hδ_BC
  have hMemBox : ∀ {z : Euc4}, (euc4ToEuc2Prod z).1 ∈ H_out → ‖(euc4ToEuc2Prod z).2‖ ≤ EP.R_out →
      z ∈ childBAnnProdBox a_s EP.d_box (1 + EP.d_box) := fun {z} h1 h2 =>
    ⟨euc4ToEuc2Prod z, ⟨Metric.ball_subset_closedBall h1.1,
      mem_closedBall_zero_iff.mpr (by linarith [EP.hRout_box, EP.hdbox0])⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  -- 3. Lift `Φ_A`, `Φ_un`, `Φ_BC` & join inside exact open slices `W₁`, `W₂`:
  have hΦA_sub : Φ_A '' cdx25B_annulus ⊆ EP.U_nat ∩ {z | ‖(euc4ToEuc2Prod z).2‖ ≤ EP.R_out} := by
    rintro _ ⟨z, hz, rfl⟩; have h := hΦA_img z hz; exact ⟨EP.hBox_U (hMemBox h.1 h.2.2.1), h.2.2.1⟩
  obtain ⟨E_A, hEA_eq, _, _⟩ := cdx25B_lift_native_radial_bridge EP.hU_open EP.hU_cd EP.hU_bij EP.hU_inj
    A_base_flip (by rw [hAflip_open]; exact EP.hAbase_open_above) hUA_open hUA_sub hΦA_cd hΦA_bij hΦA_inj hΦA_sub
  have hEA_open_ab : E_A.F '' cdx25B_openAnnulus ⊆ F_base '' (EP.U_nat ∩ {z | r_mid₂ < ‖(euc4ToEuc2Prod z).2‖}) := by
    rintro _ ⟨z, hz, rfl⟩; have h := hΦA_img z ⟨hz.1, hz.2.1.le, hz.2.2⟩
    exact ⟨Φ_A z, ⟨EP.hBox_U (hMemBox h.1 h.2.2.1), h.2.2.2.2 hz.2.1⟩, congrFun hEA_eq z⟩
  have hΦun_H (z : Euc4) (hz : z ∈ cdx25B_annulus) : (euc4ToEuc2Prod (Φ_un z)).1 ∈ H_out := by
    have h := (hΦun_img z hz).1; rw [hqex_norm] at h
    exact sub25SeamConeSlice_mem_of_norm hη_box (by nlinarith [h, hDisp_lt, hMT0, hδtor0])
  have hΦun_sub : Φ_un '' cdx25B_annulus ⊆ EP.U_nat ∩ {z | ‖(euc4ToEuc2Prod z).2‖ ≤ r_mid₂} := by
    rintro _ ⟨z, hz, rfl⟩; have h := hΦun_img z hz
    exact ⟨EP.hBox_U (hMemBox (hΦun_H z hz) (h.2.2.1.trans hrmid2_ltR.le)), h.2.2.1⟩
  obtain ⟨E_un, hEun_eq, hSep_EA_Eun, _⟩ := cdx25B_lift_native_radial_bridge EP.hU_open EP.hU_cd EP.hU_bij EP.hU_inj
    E_A hEA_open_ab hUun_open hUun_sub hΦun_cd hΦun_bij hΦun_inj hΦun_sub
  let W₁ : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ H_out ∧ r_mid < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < EP.R_out}
  have hW₁_open : IsOpen W₁ :=
    (hH_open.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hW₁_U : W₁ ⊆ EP.U_nat := fun z hz => EP.hBox_U (hMemBox hz.1 hz.2.2.le)
  have hV₁_open : IsOpen (F_base '' W₁) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv EP.hU_open EP.hU_cd EP.hU_bij hW₁_open hW₁_U
  have hSeam1 (q : attachingRegion) : E_A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E_un.F (handleToEuc4 q.1) := by
    rw [hEA_eq, hEun_eq]; change F_base (Φ_A _) = F_base (Φ_un _); rw [hΦA_out q, hΦun_in q]
  have hRoom1 (q : attachingRegion) : E_un.F (handleToEuc4 q.1) ∈ F_base '' W₁ := by
    rw [hEun_eq]; refine ⟨Φ_un (handleToEuc4 q.1), ?_, rfl⟩
    rw [hΦun_in q]
    have hq_ann : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q
    refine ⟨by rw [← hΦun_in q]; exact hΦun_H _ hq_ann, ?_, ?_⟩
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid₂]; linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hrmid_lt2
    · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid₂]; linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; exact hrmid2_ltR
  obtain ⟨E_Aun, hEAun_in, hEAun_out, hEAun_cl, hEAun_op⟩ :=
    cdx25B2_join_annuli E_A E_un hV₁_open hSeam1 hSep_EA_Eun hRoom1
  have hEAun_open_ab : E_Aun.F '' cdx25B_openAnnulus ⊆ F_base '' (EP.U_nat ∩ {z | r_mid < ‖(euc4ToEuc2Prod z).2‖}) := by
    refine hEAun_op.trans (union_subset (union_subset ?_ (Set.image_mono fun z hz => ⟨hW₁_U hz, hz.2.1⟩)) ?_)
    · rintro _ ⟨z, hz, rfl⟩; have h := hΦA_img z hz
      exact ⟨Φ_A z, ⟨EP.hBox_U (hMemBox h.1 h.2.2.1), lt_of_lt_of_le hrmid_lt2 h.2.1⟩, congrFun hEA_eq z⟩
    · rintro _ ⟨z, hz, rfl⟩; have h := hΦun_img z ⟨hz.1, hz.2.1.le, hz.2.2⟩
      exact ⟨Φ_un z, ⟨EP.hBox_U (hMemBox (hΦun_H z ⟨hz.1, hz.2.1.le, hz.2.2⟩) (h.2.2.1.trans hrmid2_ltR.le)),
        h.2.2.2.2 hz.2.1⟩, congrFun hEun_eq z⟩
  have hΦBC_props (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      (euc4ToEuc2Prod (Φ_BC z)).1 ∈ H_out ∧ 1 + e < ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ ∧
      ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ ≤ r_mid := by
    have h := hΦBC_img z hz; rw [hqex_norm] at h
    have hsq_le : (r_mid - 1) ^ 2 ≤ (r_mid₂ - 1) ^ 2 := by
      have h1 : 0 ≤ r_mid - 1 := by dsimp only [r_mid]; linarith
      nlinarith [hrmid_lt2]
    have hdu : ‖(euc4ToEuc2Prod (Φ_BC z)).1 - a_s‖ < η_cut / 2 := by nlinarith [h.1, hsq_le, hDisp_lt, hMT0]
    have hdv : ‖(euc4ToEuc2Prod (Φ_BC z)).2 - sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)‖ < e / 16 := by
      nlinarith [h.2.1, hsq_le, hDisp_lt, hη_e8, hMT0, hδtor0]
    have hrev_reg := sub25ChildAGlue_radialReverse2D_regular (by linarith : (0 : ℝ) < r_end) (by dsimp only [r_mid]; linarith)
    have hu_in := hrev_reg.2.1 ⟨hz.1, hz.2.1⟩
    have hvz_norm : ‖sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)‖ =
        r_mid - 2 * (r_mid - r_end) * (‖euc4FstCLM z‖ - 1) :=
      sub25ChildAGlue_radialRev2D_norm (by linarith) (by dsimp only [r_mid]; linarith) hu_in.1 hu_in.2
    have hvz_lo : r_end ≤ ‖sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)‖ := by
      rw [hvz_norm]; dsimp only [r_mid]; nlinarith [hz.2.1, he0]
    have hvz_hi : ‖sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)‖ ≤ r_mid := by
      rw [hvz_norm]; dsimp only [r_mid]; nlinarith [hz.1, he0]
    have htri_lo : ‖sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)‖ -
        ‖(euc4ToEuc2Prod (Φ_BC z)).2 - sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)‖ ≤
        ‖(euc4ToEuc2Prod (Φ_BC z)).2‖ := by
      have := norm_add_le (euc4ToEuc2Prod (Φ_BC z)).2
        (sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z) - (euc4ToEuc2Prod (Φ_BC z)).2)
      rw [add_sub_cancel, norm_sub_rev] at this; linarith
    refine ⟨sub25SeamConeSlice_mem_of_norm hη_box hdu, by linarith, ?_⟩
    by_cases hhi : r_mid - e / 4 ≤ ‖sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)‖
    · rw [h.2.2.1 hhi]; exact hvz_hi
    · push Not at hhi
      have htri_hi := norm_add_le ((euc4ToEuc2Prod (Φ_BC z)).2 - sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z))
        (sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z))
      rw [sub_add_cancel] at htri_hi; linarith
  have hΦBC_sub : Φ_BC '' cdx25B_annulus ⊆ EP.U_nat ∩ {z | ‖(euc4ToEuc2Prod z).2‖ ≤ r_mid} := by
    rintro _ ⟨z, hz, rfl⟩; have h := hΦBC_props z hz
    exact ⟨EP.hBox_U (hMemBox h.1 (h.2.2.trans (hrmid_lt2.trans hrmid2_ltR).le)), h.2.2⟩
  obtain ⟨E_BC, hEBC_eq, hSep_EAun_EBC, _⟩ := cdx25B_lift_native_radial_bridge EP.hU_open EP.hU_cd EP.hU_bij EP.hU_inj
    E_Aun hEAun_open_ab hUBC_open hUBC_sub hΦBC_cd hΦBC_bij hΦBC_inj hΦBC_sub
  let W₂ : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ H_out ∧ r_end + e / 4 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < EP.R_out}
  have hW₂_open : IsOpen W₂ :=
    (hH_open.preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hW₂_U : W₂ ⊆ EP.U_nat := fun z hz => EP.hBox_U (hMemBox hz.1 hz.2.2.le)
  have hV₂_open : IsOpen (F_base '' W₂) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv EP.hU_open EP.hU_cd EP.hU_bij hW₂_open hW₂_U
  have hSeam2 (q : attachingRegion) : E_Aun.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E_BC.F (handleToEuc4 q.1) := by
    rw [hEAun_out q, hEun_eq, hEBC_eq]; change F_base (Φ_un _) = F_base (Φ_BC _); rw [hΦun_out q, hΦBC_in q]
  have hRoom2 (q : attachingRegion) : E_BC.F (handleToEuc4 q.1) ∈ F_base '' W₂ := by
    rw [hEBC_eq]; refine ⟨Φ_BC (handleToEuc4 q.1), ?_, rfl⟩
    have hq_ann : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q
    refine ⟨(hΦBC_props _ hq_ann).1, ?_, ?_⟩
    · rw [hΦBC_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid]; linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; dsimp only [r_mid]; linarith
    · rw [hΦBC_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by dsimp only [r_mid]; linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith
  obtain ⟨E_seam, hEseam_in, hEseam_out, hEseam_cl, hEseam_op⟩ :=
    cdx25B2_join_annuli E_Aun E_BC hV₂_open hSeam2 hSep_EAun_EBC hRoom2
  -- 4. Master closed-image containment + clearances via `06B1`:
  let W_all : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ H_out ∧ 1 + e < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ EP.R_out}
  have hEseam_Wall : E_seam.F '' cdx25B_annulus ⊆ F_base '' W_all := by
    refine hEseam_cl.trans (union_subset (union_subset (hEAun_cl.trans (union_subset (union_subset ?_ ?_) ?_)) ?_) ?_)
    · rintro _ ⟨z, hz, rfl⟩; have h := hΦA_img z hz
      exact ⟨Φ_A z, ⟨h.1, by dsimp only [r_mid₂] at h; linarith [h.2.1], h.2.2.1⟩, congrFun hEA_eq z⟩
    · exact Set.image_mono fun z hz => ⟨hz.1, by dsimp only [r_mid] at hz; linarith [hz.2.1], hz.2.2.le⟩
    · rintro _ ⟨z, hz, rfl⟩; have h := hΦun_img z hz
      exact ⟨Φ_un z, ⟨hΦun_H z hz, by dsimp only [r_mid] at h; linarith [h.2.1], h.2.2.1.trans hrmid2_ltR.le⟩, congrFun hEun_eq z⟩
    · exact Set.image_mono fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2.le⟩
    · rintro _ ⟨z, hz, rfl⟩; have h := hΦBC_props z hz
      exact ⟨Φ_BC z, ⟨h.1, h.2.1, h.2.2.trans (hrmid_lt2.trans hrmid2_ltR).le⟩, congrFun hEBC_eq z⟩
  have hWall_box : W_all ⊆ childBAnnProdBox a_s EP.d_box (1 + EP.d_box) := fun z hz => hMemBox hz.1 hz.2.2
  have hE_in_box : E_seam.F '' cdx25B_annulus ⊆ F_base '' childBAnnProdBox a_s EP.d_box (1 + EP.d_box) :=
    hEseam_Wall.trans (Set.image_mono hWall_box)
  have hE_ret := (sub25ChildAGlue_coneSlice_clear_ret J x j EP hWall_box (fun z hz => by linarith [hz.2.1])).mono_left hEseam_Wall
  have hE_ownTor := (sub25ChildAGlue_coneSlice_clear_ownTor J x j EP he0 hη0
    (mul_le_mul_of_nonneg_right hcη_Au he0.le) hWall_box (fun _ hz => hz.1) (fun _ hz => hz.2.1)).mono_left hEseam_Wall
  have hE_car := sub25ChildAGlue_seamBox_clear_carrier J x j EP hE_in_box hE_ret hE_ownTor
  have hE_exact := sub25ChildAGlue_seamBox_clear_exact J x j EP hE_in_box
  -- 5. Open-annulus separation for `T1..T9` clearance in `07B1`/`07B2`:
  have hE_open_sep : E_seam.F '' cdx25B_openAnnulus ⊆ F_base ''
      {z : Euc4 | z ∈ childBAnnProdBox a_s EP.d_box (1 + EP.d_box) ∧ (euc4ToEuc2Prod z).1 ∈ H_out ∧
        (r_end + 3 * e / 16 < ‖(euc4ToEuc2Prod z).2‖ ∨
          ∃ (w v_z : Euc 2), ‖w‖ ≤ 1 ∧ r_end < ‖v_z‖ ∧ ‖v_z‖ ≤ r_end + e / 4 ∧
            z = EP.Ttr (euc2ProdToEuc4 (q_ex + δ_tor • s31cSeamL sgnL w, v_z)))} := by
    refine hEseam_op.trans (union_subset (union_subset (hEAun_cl.trans (union_subset (union_subset ?_ ?_) ?_)) ?_) ?_)
    · rintro _ ⟨z, hz, rfl⟩; have h := hΦA_img z hz
      exact ⟨Φ_A z, ⟨hMemBox h.1 h.2.2.1, h.1, Or.inl (by dsimp only [r_mid₂] at h; linarith [h.2.1])⟩, congrFun hEA_eq z⟩
    · exact Set.image_mono fun z hz => ⟨hMemBox hz.1 hz.2.2.le, hz.1, Or.inl (by dsimp only [r_mid] at hz; linarith [hz.2.1])⟩
    · rintro _ ⟨z, hz, rfl⟩; have h := hΦun_img z hz
      exact ⟨Φ_un z, ⟨hMemBox (hΦun_H z hz) (h.2.2.1.trans hrmid2_ltR.le), hΦun_H z hz,
        Or.inl (by dsimp only [r_mid] at h; linarith [h.2.1])⟩, congrFun hEun_eq z⟩
    · exact Set.image_mono fun z hz => ⟨hMemBox hz.1 hz.2.2.le, hz.1, Or.inl (by linarith [hz.2.1])⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hza : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
      have hp := hΦBC_props z hza; have hbc := hΦBC_img z hza; rw [hqex_norm] at hbc
      refine ⟨Φ_BC z, ⟨hMemBox hp.1 (hp.2.2.trans (hrmid_lt2.trans hrmid2_ltR).le), hp.1, ?_⟩, congrFun hEBC_eq z⟩
      set v_z := sub25ChildAGlue_radialRev2D r_end r_mid (euc4FstCLM z)
      have hrev_reg := sub25ChildAGlue_radialReverse2D_regular (by linarith : (0 : ℝ) < r_end) (by dsimp only [r_mid]; linarith)
      have hu_in := hrev_reg.2.1 ⟨hza.1, hza.2.1⟩
      have hvz_norm : ‖v_z‖ = r_mid - 2 * (r_mid - r_end) * (‖euc4FstCLM z‖ - 1) :=
        sub25ChildAGlue_radialRev2D_norm (by linarith) (by dsimp only [r_mid]; linarith) hu_in.1 hu_in.2
      have hvz_gt : r_end < ‖v_z‖ := by rw [hvz_norm]; dsimp only [r_mid]; nlinarith [hz.2.1, he0]
      by_cases hle : ‖v_z‖ ≤ r_end + e / 4
      · exact Or.inr ⟨euc4SndCLM z, v_z, hz.2.2, hvz_gt, hle, hbc.2.2.2 hle⟩
      · push Not at hle
        have hsq_le : (r_mid - 1) ^ 2 ≤ (r_mid₂ - 1) ^ 2 := by
          have h1 : 0 ≤ r_mid - 1 := by dsimp only [r_mid]; linarith
          nlinarith [hrmid_lt2]
        have hdv : ‖(euc4ToEuc2Prod (Φ_BC z)).2 - v_z‖ < e / 16 := by
          nlinarith [hbc.2.1, hsq_le, hDisp_lt, hη_e8, hMT0, hδtor0]
        have htri := norm_add_le (euc4ToEuc2Prod (Φ_BC z)).2 (v_z - (euc4ToEuc2Prod (Φ_BC z)).2)
        rw [add_sub_cancel, norm_sub_rev] at htri; exact Or.inl (by linarith)
  have hSep_A_E : Disjoint (A_base_flip.F '' cdx25B_openAnnulus) (E_seam.F '' cdx25B_annulus) :=
    cdx25B_native_radial_separation EP.hU_inj (by rw [hAflip_open]; exact EP.hAbase_open_above)
      (hEseam_Wall.trans (Set.image_mono fun z hz => ⟨EP.hBox_U (hWall_box hz), hz.2.2⟩))
  exact ⟨{
    flipW := flipW, A_base_flip := A_base_flip, E_seam := E_seam
    hAflip_in := fun q => (hAflip_in q).trans (EP.hAbase_in (s31cFlipAtt flipW q))
    hAflip_img := hAflip_img, hAflip_open := hAflip_open
    hSeam_in := fun q => by
      rw [hEseam_in q, hEAun_in q, hEA_eq, hAflip_out q]
      change EP.A_base.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, tgReflY2D flipW q.1.2.1)) = F_base (Φ_A (handleToEuc4 q.1))
      rw [hΦA_in q]; let q' : attachingRegion := s31cFlipAtt flipW q
      simpa [q', s31cFlipAtt] using EP.hAbase_out q'
    hSeam_out := fun q => by
      rw [hEseam_out q, hEBC_eq]; change F_base (Φ_BC _) = _; rw [hΦBC_out q]
      have hq_mem : euc2ProdToEuc4 (q_ex + δ_tor • s31cSeamL sgnL q.1.2.1, r_end • q.1.1.1) ∈ EP.Wtr := by
        apply EP.hBox_u_Wtr; refine ⟨?_, ?_⟩
        · rw [s31c_euc4Fst_euc2Prod]
          have htri := norm_add_le (q_ex - s31cSeamP0) (δ_tor • s31cSeamL sgnL q.1.2.1)
          rw [show (q_ex - s31cSeamP0) + δ_tor • s31cSeamL sgnL q.1.2.1 =
            (q_ex + δ_tor • s31cSeamL sgnL q.1.2.1) - s31cSeamP0 by abel] at htri
          have hLw : ‖δ_tor • s31cSeamL sgnL q.1.2.1‖ ≤ δ_tor := by
            rw [norm_smul, Real.norm_of_nonneg hδtor0.le, s31cSeamL_norm]
            exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp q.1.2.2)
          have hq_n : qdist ≤ EP.δ_near / 4 := by
            have := hq_hi; have := he_le.trans hecap_δn; nlinarith [hell_le, he0]
          rw [hqex_norm] at htri; linarith [EP.hδnear_le_u]
        · rw [s31c_euc4Snd_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith),
            mem_sphere_zero_iff_norm.mp q.2, mul_one]
          have := he_le.trans hecap_εn; linarith [EP.hεnear_le_u]
      exact (EP.hTtr_compat _ hq_mem).2
    hSep_A_E := hSep_A_E, hE_in_box := hE_in_box
    hE_in_room := hE_in_box.trans EP.hBox_Room
    hE_car := hE_car, hE_exact := hE_exact
    hE_sph := (EP.hBox_fixed.mono_left hE_in_box).mono_right subset_union_right
    hE_exit := EP.hEexit_box.symm.mono_left hE_in_box
    hE_torCor := EP.hBox_torCor.mono_left hE_in_box
    hE_Moff := EP.hBox_Moff.mono_left hE_in_box
    hE_open_sep := hE_open_sep }⟩

end SeamBridge

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_seam_bridge

end Poincare4DModern.Core
