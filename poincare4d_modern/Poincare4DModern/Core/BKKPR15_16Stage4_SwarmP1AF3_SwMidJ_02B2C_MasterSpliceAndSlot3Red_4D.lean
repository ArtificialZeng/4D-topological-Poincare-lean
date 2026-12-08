import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B2B_TorusConnectorLift_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_01_EndgameRootAdapters4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_02B2C: Master 4-Annulus Splice & Slot 3 Reduction
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B2C_MasterSpliceAndSlot3Red_4D`)

Exports `swMidJ_coreEntry_and_midJ_of_torusConnector` (Milestone 1 + Milestone 2) and
`swMidJ_v15_slot3_joint_of_torusConnector : SwMidJTorusConnectorProp → V0D04JointCaseAR2BV3AndChildB`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 4: Master 4-Annulus Splice (Milestone 1 + Milestone 2) & Slot 3 Root Reduction -/

section MasterSpliceAndSlot3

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

set_option maxHeartbeats 3500000 in
/-- **Master Same-`D` Middle-Connector & Core-Entry Splice (`swMidJ_coreEntry_and_midJ_of_torusConnector`)**:
On ONE fixed `SwMidJJointBodyData` `J` and puncture `(x, j)`, consumes `SwMidJTorusConnectorProp`
and constructs:
- Milestone 1: disjoint-ends `(Sph, flipW, A_flip, E')` and ONE joined regular middle connector
  `J_mid : Cdx25B2RegularAnnulus M` matching BOTH `A_flip(3/2)` and `E'(1)` on the SAME `(J.D, Sph, A_flip, E')`,
- Milestone 2: literal `CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j)` via
  `SwRootWire_01.swRootWire_wide_coreEntry_of_four_annuli`! -/
theorem swMidJ_coreEntry_and_midJ_of_torusConnector
    (hTor : SwMidJTorusConnectorProp)
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    (∃ (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (J.D.B.branch y).bodyEnv) t.1)
       (flipW : Bool) (A_flip J_mid E' : Cdx25B2RegularAnnulus M),
       Disjoint (A_flip.F '' cdx25B_annulus) (E'.F '' cdx25B_annulus) ∧
       (∀ q : attachingRegion, A_flip.F (handleToEuc4 q.1) = (s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map q) ∧
       (∀ q : attachingRegion, J_mid.F (handleToEuc4 q.1) =
         A_flip.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
       (∀ q : attachingRegion, J_mid.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
         E'.F (handleToEuc4 q.1)) ∧
       (∀ q : attachingRegion, E'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
         ((J.D.B.branch x).bB j).map q)) ∧
    CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j) := by
  intro p t
  let sgn := (J.D.GN.glued p).sgnV1
  let τ := J.D.W.old.τ_star p
  let φ := J.D.W.old.φ_star p
  let s := J.D.W.old.s_star p
  let ε_s := J.D.W.old.ε_s p
  let ε_t0 := J.D.W.old.ε_t0 p
  let ε_t1 := J.D.W.old.ε_t1 p
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
  let μ := J.D.W.old.ε_min_tor t
  let δ_desc : ℝ := τ_m / 64
  let z_s : BoundaryS1 := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a : Euc 2 := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
  let F_base : Euc4 → M := (S1.B.base t.1).F (S1.ρ t.1)
  have hτm_b := sub25ChildAGlue_tauMin_bounds Sel (Sel.partner p.1 p.2).1
  have hδdesc0 : 0 < δ_desc := by dsimp only [δ_desc]; linarith [hτm_b.1]
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  -- 1. Build reserve-avoiding `(Sph, A, U_nat, W_tr, Φ_tr, d_box, U_far4)`:
  obtain ⟨Sph, U_nat, W_tr, Φ_tr, δ_0, ε_0, c_A, M_T, M_st, κ_sec, r_half, ε_sec, δ_in,
      U_far4, d_box, src, a_exit, δ_out, R_out, A,
      hSph_extra, hUnat_open, hUnat_sub, hUnat_cd, hUnat_bij, hUnat_inj,
      hWtr_open, _, hΦ_cd, _, hΦ_inj, hΦ_compat, hΦ_seam,
      hδ0, hε0, _, hcA, hMT1, hMst1, hMst_bd, hκ0, hBox_Wtr, hBox_est, hDeriv_est, hκ_bd,
      hrh0, hεsec0, _, _, hForward,
      hδin0, hδin8, hδin_δ0, hδin_κ, hδin_inw, hUfar4_open, hFar4_sub,
      hdbox0, hdbox_rh, hdbox_εs, hdbox_ε0, hDbox_Unat, hDbox_Room, hDbox_fixed, hDbox_oth, hDbox_extra, hDbox_far4,
      hsrc0, hsrc_lt, hδout0, hRout1, hRout_dbox, hRout_ε0, _, hFaceBall,
      hA_in, hA_out, hA_open, _, hA_extra, hA_car, hA_exact, hA_sph, hA_small⟩ :=
    swMidJ_budgeted_seamReady_avoid_reserve J hFull probe hClear x j one_pos
  -- 2. Compute `e_box4 > 0` and `d_vinj > 0`:
  obtain ⟨e_box4, he4_pos, he4_8, hKenv_Vinj, hKenv_cpt, hKenv_Room, hKenv_seamFix, hKenv_oth, hKenv_A, hFar4_box⟩ :=
    swMidJ_box4_margin J hFull hClear x j Sph A hA_car hδin0 hδin8 hUfar4_open hFar4_sub
  obtain ⟨d_vinj, hdvinj0, _, hWide_Vinj⟩ := swMidJ_wideExit_Vinj_margin J p sgn
  -- 3. Narrow shell departure `E'` avoiding `Z_avoid` (disjoint from `⋃ y, bodyEnv ⊇ range bB j`):
  let K_env : Set Euc4 := cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4)
  let D_box : Set Euc4 := childBAnnProdBox a d_box (1 + d_box)
  have hDbox_cpt : IsCompact (F_base '' D_box) :=
    ((isCompact_closedBall a d_box).prod (isCompact_closedBall (0 : Euc 2) (1 + d_box)) |>.image
      euc2ProdToEuc4CLM.continuous).image_of_continuousOn (hUnat_cd.continuousOn.mono hDbox_Unat)
  let Z_avoid : Set M :=
    ((Set.range Sph.D_sph.disc.framing ∪ A.F '' cdx25B_annulus) ∪ F_base '' D_box) ∪
    ((cdx25B2_horizReserve S1 t τ_m μ ∪ cdx25B2_farReserve S1 t μ) ∪ (S1.t t.1).torusMap t.2.1 '' K_env)
  have hZavoid_cl : IsClosed Z_avoid :=
    ((((isCompact_range Sph.D_sph.disc.framing.continuous).isClosed.union
        (cdx25B_regular_annulus_compact A).isClosed).union hDbox_cpt.isClosed).union
      (((J.hHoriz_cpt p).isClosed.union (J.hFar_cpt p).isClosed).union hKenv_cpt.isClosed))
  have hbB_body : Set.range ((J.D.B.branch x).bB j).map ⊆ ⋃ y, (J.D.B.branch y).bodyEnv := by
    rintro _ ⟨q, rfl⟩
    refine mem_iUnion.mpr ⟨x, ?_⟩
    rw [(J.D.B.branch x).hBody_eq]
    exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisBMap q, s2bCollarOutPt_mem_model true q,
      ((J.D.B.branch x).hbB_eq j q).symm⟩)
  have hZavoid_disj_body : Disjoint (⋃ y, (J.D.B.branch y).bodyEnv) Z_avoid := by
    have hD_body : Disjoint (F_base '' D_box) (⋃ y, (J.D.B.branch y).bodyEnv) :=
      hDbox_fixed.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
    have hK_body : Disjoint ((S1.t t.1).torusMap t.2.1 '' K_env) (⋃ y, (J.D.B.branch y).bodyEnv) :=
      hKenv_seamFix.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
    exact Disjoint.union_right
      (Disjoint.union_right
        (Disjoint.union_right Sph.hFraming_disj_body.symm
          (hA_car.symm.mono_left (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
        hD_body.symm)
      (Disjoint.union_right (Disjoint.union_right (J.hHoriz_body p).symm (J.hFar_body p).symm) hK_body.symm)
  obtain ⟨d, σ, E', hd0, hd16, hd_vinj, hσ0, hσ1, hAng, hPhi, hCos, hE_out, hE_in, hE_param,
      hE_openCar, hE_exact, hE_avoid, hE_small⟩ :=
    swMidJ_narrowed_exit_clear_all J.D.B x j hZavoid_cl (hZavoid_disj_body.mono_left hbB_body) hδdesc0 hdvinj0
  -- 4. Choose `(ell, e_seam, L_push)` satisfying all seam-bridge and `Box4` bounds:
  let ell : ℝ := min (1 / 4 : ℝ) (min (1 / (128 * M_T)) (1 / (80 * M_st * M_T)))
  have hell0 : 0 < ell := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hell4 : ell ≤ 1 / 4 := min_le_left _ _
  have hell_MT : ell ≤ 1 / (128 * M_T) := (min_le_right _ _).trans (min_le_left _ _)
  have hell_MstMT : ell ≤ 1 / (80 * M_st * M_T) := (min_le_right _ _).trans (min_le_right _ _)
  let e_b1 : ℝ := min (μ / 64) (min ((R_out - 1) / 8) (min (e_box4 / 2) (min (ε_0 / 2) (s31cMerTubeSeamAngle / 4))))
  let e_b2 : ℝ := min (δ_0 / 4) (min (ell / 64) (min (κ_sec * ell / (88 * M_T)) (min (κ_sec / (512 * M_T ^ 2)) κ_sec)))
  let e_b3 : ℝ := min (min (1 / 8 : ℝ) (c_A / (32 * M_T)) / (6 * M_T))
    (min (1 / (1024 * M_st * M_T)) (min (src / (6 * M_T * ell)) (min (d_box / (12 * M_T * ell)) (src / (κ_sec * ell)))))
  let e_seam : ℝ := min e_b1 (min e_b2 e_b3)
  have heb1_pos : 0 < e_b1 := lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity)
    (lt_min (by positivity) (by linarith [s31cMerTubeSeamAngle_bounds.1]))))
  have heb2_pos : 0 < e_b2 := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) hκ0)))
  have heb3_pos : 0 < e_b3 := lt_min (div_pos (lt_min (by norm_num) (by positivity)) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have he0 : 0 < e_seam := lt_min heb1_pos (lt_min heb2_pos heb3_pos)
  have he_b1 : e_seam ≤ e_b1 := min_le_left _ _
  have he_b2 : e_seam ≤ e_b2 := (min_le_right _ _).trans (min_le_left _ _)
  have he_b3 : e_seam ≤ e_b3 := (min_le_right _ _).trans (min_le_right _ _)
  let L_push : ℝ := ell * e_seam
  have hLp0 : 0 < L_push := mul_pos hell0 he0
  have h4e_μ : 4 * e_seam < μ / 8 := by linarith [he_b1.trans (min_le_left _ _), hμ0]
  have h4e_Rout : 1 + 4 * e_seam < R_out := by
    linarith [he_b1.trans ((min_le_right _ _).trans (min_le_left _ _)), hRout1]
  have h2e_e4 : 2 * e_seam ≤ e_box4 := by
    linarith [he_b1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have h2e_ε0 : 2 * e_seam ≤ ε_0 := by
    linarith [he_b1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))]
  have hLp_ang : L_push ≤ s31cMerTubeSeamAngle / 8 := by
    have h1 := he_b1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    dsimp only [L_push]; nlinarith only [h1, hell4, he0]
  have hLp_e : L_push ≤ e_seam / 2 := by dsimp only [L_push]; nlinarith only [hell4, he0]
  have hLp_δ0 : (5 / 4 : ℝ) * L_push ≤ δ_0 / 2 := by
    have h1 := he_b2.trans (min_le_left _ _)
    dsimp only [L_push]; nlinarith only [h1, hell4, he0]
  have he_ell : e_seam ≤ ell / 64 := he_b2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_κell : e_seam ≤ κ_sec * ell / (88 * M_T) :=
    he_b2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_κsq : e_seam ≤ κ_sec / (512 * M_T ^ 2) :=
    he_b2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he_κ1 : e_seam ≤ κ_sec :=
    he_b2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have he_κMT : e_seam ≤ κ_sec / (8 * M_T) := by
    have h1 : 512 * M_T ^ 2 * e_seam ≤ κ_sec := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * M_T ^ 2)).mp he_κsq
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_T)).mpr (by nlinarith only [h1, hMT1, he0])
  have he_B1 : e_seam ≤ min (1 / 8 : ℝ) (c_A / (32 * M_T)) / (6 * M_T) := he_b3.trans (min_le_left _ _)
  have he_MstMT : e_seam ≤ 1 / (1024 * M_st * M_T) := he_b3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_MT128 : e_seam ≤ 1 / (128 * M_T) := by
    have h1 : 1024 * M_st * M_T * e_seam ≤ 1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * M_st * M_T)).mp he_MstMT
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * M_T)).mpr (by nlinarith only [h1, hMst1, hMT1, he0, mul_pos (by linarith : (0 : ℝ) < M_T) he0])
  have h3MT_src : 3 * M_T * ell * e_seam ≤ src / 2 := by
    have h1 := he_b3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : 6 * M_T * ell * e_seam ≤ src := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * M_T * ell)).mp h1; linarith
    linarith
  have h3MT_dbox : 3 * M_T * ell * e_seam ≤ d_box / 4 := by
    have h1 := he_b3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have h2 : 12 * M_T * ell * e_seam ≤ d_box := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * M_T * ell)).mp h1; linarith
    linarith
  have hκell_src : (1 / 2 : ℝ) * κ_sec * ell * e_seam ≤ (3 / 4 : ℝ) * src := by
    have h1 := he_b3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    have h2 : κ_sec * ell * e_seam ≤ src := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < κ_sec * ell)).mp h1; linarith
    linarith [hsrc0]
  -- 5. Invoke torus connector `hTor` with `δ_w_max` small enough for `Box4` (with `ψ_lim = 2 * δ_w`):
  let δ_w_max : ℝ := min (e_seam / (64 * M_T)) (min (δ_0 / 4) (e_box4 / 4))
  have hδwmax0 : 0 < δ_w_max := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨α_exit, r_end, δ_w, T_tor, hα_lo, hα_hi, hrend_lo, hrend_hi, hδw0, hδw_max, _, hδw_e, hδw_Lp,
      hT_in, hT_out, hT_ann, hT_open⟩ :=
    hTor (J.D.W.old.hp_params p) sgn hμ0 (by linarith [J.D.W.old.hεmin_le p, (J.D.W.old.hp_params p).hεt0_pos]) hτm_b.1 hτm_b.2
      (J.hSlab.hτ_lower p).le (J.hSlab.hτ_tight p) (J.hSlab.hφ_tight p)
      hd0 hd16 hσ0 hσ1 hδdesc0 le_rfl hAng hPhi hCos he0 h4e_μ hLp0 hLp_ang hLp_e hδwmax0
  -- 6. Build Euclidean seam bridge `C_seam` at `(q_ex, r_end)` and thin `T_tor` to `δ_tor ≤ δ_bridge`:
  let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
  let r_mid_1 : ℝ := 1 + 3 * e_seam
  let r_mid : ℝ := 1 + 4 * e_seam
  have hqex_dist : ‖q_ex - p_0‖ = α_exit - s31cMerTubeSeamAlpha := by
    have hsq : ‖q_ex - p_0‖ ^ 2 = (α_exit - s31cMerTubeSeamAlpha) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_ex, p_0, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, norm_nonneg (q_ex - p_0), hα_lo, hLp0]
  have hqex_ball2 : q_ex ∈ Metric.closedBall p_0 (δ_0 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hqex_dist]; linarith
  have hSmall_B1 : M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8 : ℝ) (c_A / (32 * M_T)) := by
    have h1 : ‖q_ex - p_0‖ + (r_mid - 1) ≤ 6 * e_seam := by
      rw [hqex_dist]; dsimp only [r_mid, L_push] at *; nlinarith only [hα_hi, hell4, he0]
    have h2 : 6 * M_T * e_seam ≤ min (1 / 8 : ℝ) (c_A / (32 * M_T)) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * M_T)).mp he_B1; linarith
    nlinarith only [h1, h2, hMT1]
  have hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := by
    have hdiff : r_mid - r_mid_1 = e_seam := by dsimp only [r_mid, r_mid_1]; ring
    have hr1 : r_mid - 1 = 4 * e_seam := by dsimp only [r_mid]; ring
    rw [hdiff, hr1, hqex_dist]
    have hLHS : 2 * M_st / e_seam * (2 * M_T * (α_exit - s31cMerTubeSeamAlpha + (4 * e_seam) ^ 2)) =
        4 * M_st * M_T * ((α_exit - s31cMerTubeSeamAlpha) / e_seam + 16 * e_seam) := by
      field_simp [he0.ne']; ring
    rw [hLHS]
    have h1 : (α_exit - s31cMerTubeSeamAlpha) / e_seam ≤ (5 / 4 : ℝ) * ell := by
      rw [div_le_iff₀ he0]; dsimp only [L_push] at hα_hi; linarith
    have h2 : 5 * M_st * M_T * ell ≤ 1 / 16 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 80 * M_st * M_T)).mp hell_MstMT; linarith
    have h3 : 64 * M_st * M_T * e_seam ≤ 1 / 16 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * M_st * M_T)).mp he_MstMT; linarith
    have hMM : 0 < M_st * M_T := by nlinarith only [hMst1, hMT1]
    nlinarith only [h1, h2, h3, hMM]
  obtain ⟨flipW, δ_bridge, hδbr0, hBridge⟩ :=
    swMidJ_seamBridge_euc4 Φ_tr hWtr_open hΦ_cd hBox_Wtr hδ0 hε0 hcA hMT1 hMst1 hMst_bd
      hqex_ball2 hδout0 (by linarith) (by dsimp only [r_mid_1]; linarith) (by dsimp only [r_mid_1, r_mid]; linarith)
      h4e_Rout (by linarith [hRout_ε0, hε0])
      (fun q hq => ⟨(hBox_est q hq).1, (hBox_est q hq).2.1, (hBox_est q hq).2.2.1⟩)
      (fun v hv => let d := hDeriv_est q_ex (Metric.closedBall_subset_closedBall (by linarith) hqex_ball2) v hv
        ⟨d.1, d.2.1, d.2.2.2⟩)
      hSmall_B1 hSmall_B2 (swMidJSeamFrameCLM sgn) (swMidJSeamFrameCLM_bijective sgn) (swMidJSeamFrameCLM_norm sgn)
  let δ_tor_cap : ℝ := min δ_bridge (min (κ_sec * ell * e_seam / (32 * M_T)) (min (e_seam / (32 * M_T)) (d_box / (16 * M_T))))
  have hδtcap0 : 0 < δ_tor_cap := lt_min hδbr0 (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let σ_seam : ℝ := min 1 (δ_tor_cap / δ_w)
  have hσs0 : 0 < σ_seam := lt_min zero_lt_one (div_pos hδtcap0 hδw0)
  have hσs1 : σ_seam ≤ 1 := min_le_left _ _
  let δ_tor : ℝ := σ_seam * δ_w
  have hδtor0 : 0 < δ_tor := mul_pos hσs0 hδw0
  have hδtor_le_w : δ_tor ≤ δ_w := mul_le_of_le_one_left hδw0.le hσs1
  have hδtor_le_cap : δ_tor ≤ δ_tor_cap := by
    have h1 : σ_seam ≤ δ_tor_cap / δ_w := min_le_right _ _
    exact (le_div_iff₀ hδw0).mp h1
  obtain ⟨C_seam, hC_in, hC_out, hC_ann, hC_open⟩ := hBridge hδtor0 (hδtor_le_cap.trans (min_le_left _ _))
  -- 7. Flip `A` by `flipW` (`cdx25B2_regular_annulus_flip`):
  obtain ⟨A_flip, hAf_ann, hAf_open, hAf_in, hAf_out⟩ := cdx25B2_regular_annulus_flip A flipW
  -- 8. Lift `C_seam` → `B_seam`:
  obtain ⟨B_seam, hB_in, hB_out, hB_Dbox, hB_Room, hSep_AB_raw, hB_car, hB_exact, hB_sph, hSep_BBox4⟩ :=
    swMidJ_lift_seamBridge_and_sep J x j Sph A (swMidJSeamFrameCLM sgn) (swMidJSeamFrameCLM_norm sgn) C_seam
      hUnat_open hUnat_cd hUnat_bij hUnat_inj hWtr_open hΦ_cd hΦ_inj hΦ_compat hΦ_seam
      hδ0 hε0 hcA hMT1 hMst1 hκ0 hBox_Wtr (fun q hq => (hBox_est q hq).2.2.2)
      (fun q₁ hq₁ v hv => let d := hDeriv_est q₁ hq₁ v hv; ⟨d.1, d.2.2.1, d.2.2.2⟩)
      hκ_bd (fun u hu1 hu2 hu3 v hv1 hv2 => (hForward u hu1 hu2 hu3).2 v hv1 hv2)
      hδin0 hδin_δ0 hδin_κ hdbox0 hdbox_rh hdbox_εs hdbox_ε0 hDbox_Unat hDbox_Room hDbox_fixed hDbox_oth hDbox_far4
      hsrc0 hsrc_lt hδout0 hRout1 hRout_dbox hFaceBall hA_open
      (fun α ψ v h1 h2 h3 h4 h5 => (hFar4_box α ψ v h1 h2 h3 h4 h5).1)
      he4_pos hell0 hell4 hell_MT he0 rfl h4e_Rout h2e_e4 h2e_ε0 hLp_δ0 he_ell he_κell he_κMT he_MstMT
      h3MT_src h3MT_dbox hκell_src hα_lo hα_hi hrend_lo hrend_hi hδw0 hδw_Lp hδw_e
      hδtor0 hδtor_le_w
      (hδtor_le_cap.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hδtor_le_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (by
        have h1 : δ_tor ≤ d_box / (16 * M_T) :=
          hδtor_le_cap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have h2 : 16 * M_T * δ_tor ≤ d_box := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * M_T)).mp h1; linarith
        linarith)
      hC_in hC_out hC_ann hC_open
  -- 9. Verify `Box4 ⊆ K_env` and `Box4` clears `S1.B.swarmRetainedBase S1.ρ t.1`:
  let Box4 : Set Euc4 :=
    cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end
  have hPush_e4 : (5 / 4 : ℝ) * L_push + δ_w ≤ e_box4 / 2 := by
    have h1 : (5 / 4 : ℝ) * L_push + δ_w ≤ (11 / 8 : ℝ) * L_push := by linarith [hδw_Lp]
    dsimp only [L_push] at h1; nlinarith only [h1, hell4, h2e_e4, he0]
  have h2δw_e4 : 2 * δ_w ≤ e_box4 / 2 := by
    have h1 : δ_w ≤ e_box4 / 4 := hδw_max.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have h2δw_eMT : 2 * δ_w ≤ e_seam / (32 * M_T) := by
    have h1 : δ_w ≤ e_seam / (64 * M_T) := hδw_max.trans (min_le_left _ _)
    have hMT_pos : 0 < M_T := by linarith
    have h2 : 2 * (e_seam / (64 * M_T)) = e_seam / (32 * M_T) := by field_simp [hMT_pos.ne']; ring
    linarith
  have h2δw_δ0 : 2 * δ_w ≤ δ_0 / 2 := by
    have h1 : δ_w ≤ δ_0 / 4 := hδw_max.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hBox4_sub_Kenv : Box4 ⊆ K_env := fun z hz => by
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, by linarith [h2, hPush_e4],
      by linarith [h3, h2δw_e4],
      by linarith, by linarith [h5, hrend_hi, h2e_e4], rfl⟩
  have hBox4_ret : Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4) (S1.B.swarmRetainedBase S1.ρ t.1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hRet
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hchart : torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v =
        s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by rw [s31cMerTubeChart4D_apply]; rfl
    rw [hchart] at hRet
    by_cases hfar : α ≤ s31cMerTubeSeamAlpha - δ_in
    · exact (hFar4_box α ψ v h1 hfar (by linarith [h3, h2δw_e4])
        (by linarith) (by linarith [h5, hrend_hi, h2e_e4])).2 hRet
    · push Not at hfar
      have hPush_e : (5 / 4 : ℝ) * L_push + (2 * δ_w) ≤ e_seam / (16 * M_T) := by
        have h1' : (5 / 4 : ℝ) * L_push ≤ (5 / 4 : ℝ) * (1 / (128 * M_T)) * e_seam := by
          dsimp only [L_push]; nlinarith only [hell_MT, he0]
        have h3' : (5 / 4 : ℝ) * (1 / (128 * M_T)) * e_seam + e_seam / (32 * M_T) ≤ e_seam / (16 * M_T) := by
          have : 0 < M_T := by linarith
          field_simp [this.ne']; nlinarith only [he0]
        linarith
      have hPush_δ0 : (5 / 4 : ℝ) * L_push + (2 * δ_w) ≤ δ_0 / 2 := by
        have h1' : (5 / 4 : ℝ) * L_push + (2 * δ_w) ≤ (3 / 2 : ℝ) * L_push := by linarith [hδw_Lp]
        have h2' : e_seam ≤ δ_0 / 4 := he_b2.trans (min_le_left _ _)
        dsimp only [L_push] at h1'; nlinarith only [h1', hell4, h2', he0]
      have hRet_Unat : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat :=
        (Set.image_mono (Set.prod_mono Subset.rfl
          (Metric.closedBall_subset_closedBall (by linarith [Sph.hε_pos])))).trans hUnat_sub
      exact swMidJ_box4_clear_retainedBase_near_seam t hRet_Unat hUnat_inj hWtr_open hΦ_cd hΦ_compat hΦ_seam
        hδ0 hε0 hMT1 hκ0 hBox_Wtr (fun q hq => (hBox_est q hq).2.2.2)
        (fun q₁ hq₁ v₁ hv₁ => let d := hDeriv_est q₁ hq₁ v₁ hv₁; ⟨d.1, d.2.2.1, d.2.2.2⟩)
        hκ_bd hδin0 hδin_δ0 hδin_κ hδin_inw he0 hLp0 (by linarith : 0 < 2 * δ_w) h2e_ε0 hPush_e hPush_δ0
        h2δw_eMT h2δw_δ0 he_MT128 he_κsq he_κ1 hfar.le (by linarith [h2, hδw0]) h3 h4 (h5.trans hrend_hi) hRet
  -- 10. Lift `T_tor` → `T_tor_M`:
  obtain ⟨T_tor_M, hTM_in, hTM_out, hTM_res, hTM_Room, hSep_AT_raw, hTM_car, hTM_exact, hTM_sph, hSep_TE⟩ :=
    swMidJ_lift_torusConnector_and_sep J x j Sph A E' hSph_extra hA_extra T_tor
      hd0 hd16 hd_vinj hσ0 hσ1 hCos he0 h4e_μ hLp0 hrend_lo hrend_hi hδw0 hδw_Lp hδw_e hσs0 hσs1
      hBox4_sub_Kenv hKenv_Vinj hKenv_Room hKenv_seamFix hKenv_oth hKenv_A hBox4_ret hWide_Vinj
      hE_in hE_param hE_openCar (hE_avoid.mono_right subset_union_right) hT_in hT_out hT_ann hT_open
  -- 11. Assemble all 4-annulus hypotheses for `swRootWire_wide_coreEntry_of_four_annuli` + Milestone 1 `J_mid`:
  have hAf_in_eq : ∀ q : attachingRegion, A_flip.F (handleToEuc4 q.1) =
      (s31cFramedDiskBoundaryFlip Sph.b_punc flipW).map q := fun q => (hAf_in q).trans (hA_in (s31cFlipAtt flipW q))
  have hAf_B : ∀ q : attachingRegion, A_flip.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      B_seam.F (handleToEuc4 q.1) := fun q => by
    rw [hAf_out q, hB_in q]
    let q' : attachingRegion := ⟨(q.1.1, ⟨tgReflY2D flipW q.1.2.1,
      mem_closedBall_zero_iff.mpr (by rw [tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    exact hA_out q'
  have hB_T : ∀ q : attachingRegion, B_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      T_tor_M.F (handleToEuc4 q.1) := fun q => (hB_out q).trans (hTM_in q).symm
  have hSep_AfB : Disjoint (A_flip.F '' cdx25B_openAnnulus) (B_seam.F '' cdx25B_annulus) := by
    rwa [hAf_open]
  have hSep_AfT : Disjoint (A_flip.F '' cdx25B_annulus) (T_tor_M.F '' cdx25B_annulus) := by
    rwa [hAf_ann]
  have hSep_AfE : Disjoint (A_flip.F '' cdx25B_annulus) (E'.F '' cdx25B_annulus) := by
    rw [hAf_ann]
    exact (hE_avoid.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))).symm
  have hSep_BT : Disjoint (B_seam.F '' cdx25B_openAnnulus) (T_tor_M.F '' cdx25B_annulus) :=
    ((hDbox_extra.mono_left ((Set.image_mono (fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩)).trans hB_Dbox)).union_right
      hSep_BBox4).mono_right hTM_res
  have hSep_BE : Disjoint (B_seam.F '' cdx25B_annulus) (E'.F '' cdx25B_annulus) :=
    (hE_avoid.mono_right (subset_union_right.trans subset_union_left)).symm.mono_left hB_Dbox
  have hAf_car : Disjoint (A_flip.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x) := by rwa [hAf_ann]
  have hAf_exact : Disjoint (A_flip.F '' cdx25B_annulus)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by rwa [hAf_ann]
  have hAf_sph : Disjoint (A_flip.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) := by rwa [hAf_ann]
  have hAf_small : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A_flip.F '' cdx25B_annulus) := by
    rwa [hAf_ann]
  have hE_sph : Disjoint (E'.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) :=
    hE_avoid.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hCoreEntry : CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j) :=
    swRootWire_wide_coreEntry_of_four_annuli J.D.B x j Sph flipW A_flip B_seam T_tor_M E'
      hAf_in_eq hAf_B hB_T hTM_out hE_out
      hSep_AfB hSep_AfT hSep_AfE hSep_BT hSep_BE hSep_TE
      hAf_car hB_car hTM_car hE_openCar
      hAf_exact hB_exact hTM_exact hE_exact
      hAf_sph hB_sph hTM_sph hE_sph
      hAf_small ((J.hRoom_small t).mono hB_Room) ((J.hRoom_small t).mono hTM_Room) hE_small
  -- Milestone 1: single joined regular middle connector `J_mid` on the SAME `(J.D, Sph, A_flip, E')`:
  obtain ⟨J_mid, hJmid_in, hJmid_out, _, _⟩ := cdx25B2_join_annuli B_seam T_tor_M (J.hRoom_open t) hB_T hSep_BT
    (fun q => hTM_Room ⟨handleToEuc4 q.1,
      by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q, rfl⟩)
  exact ⟨⟨Sph, flipW, A_flip, J_mid, E', hSep_AfE, hAf_in_eq,
    fun q => (hJmid_in q).trans (hAf_B q).symm,
    fun q => (hJmid_out q).trans (hTM_out q), hE_out⟩, hCoreEntry⟩

/-- **Complete Slot 3 Root Reduction (`swMidJ_v15_slot3_joint_of_torusConnector`)**:
Fixes ONE `(D, SpecV3)` OUTSIDE `∀ x j` on the original `(G, Sel)` via
`swMidJ_exists_joint_reserved_wideBody`, and directly exports literal root Slot 3
`V0D04JointCaseAR2BV3AndChildB` from `SwMidJTorusConnectorProp`! -/
theorem swMidJ_v15_slot3_joint_of_torusConnector
    (hTor : SwMidJTorusConnectorProp) :
    V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _ _ S1 hClear sep G Sel hCaseA
  obtain ⟨J⟩ := swMidJ_exists_joint_reserved_wideBody Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  refine ⟨G, Sel, J.D, J.hSpec, fun x j => ?_⟩
  exact (swMidJ_coreEntry_and_midJ_of_torusConnector hTor J hFull probe hClear.1 x j).2

end MasterSpliceAndSlot3


#print axioms Poincare4DModern.Core.swMidJ_coreEntry_and_midJ_of_torusConnector
#print axioms Poincare4DModern.Core.swMidJ_v15_slot3_joint_of_torusConnector

end Poincare4DModern.Core
