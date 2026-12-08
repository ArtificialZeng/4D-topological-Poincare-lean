import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04C1_SeamLiftAndCone4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D

/-!
# ChildB Wire — Module 04C2: Unconditional Joint Case-A `SpecV3` & Same-Body `ChildB` Closure
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04C2_CloseJointChildB4D`)

Closes **V15 Slot 3 (`V0D04JointCaseAR2BV3AndChildB`)** unconditionally (`k = 0`, strictly
`[propext, Classical.choice, Quot.sound]`) on ONE single fixed wide Case-A body `D` constructed
ONCE outside `∀ x j` on the original `(G, Sel)` via `Cdx25B2_49B2.cdx25B2_exists_joint_childA_and_childB_body`:
- For every branch `x` and puncture `j : Fin (D.B.branch x).g`:
  1. Builds corridor-avoiding budgeted base exit `(Sph', A_base)` + native seam data via `04M`,
  2. Builds thinned wide exit `E_thinned` avoiding `Sph'`, `A_base`, and the seam box via `04M`,
  3. Builds Euclidean torus connector `T_euc` (`04T`) and lifted `T_tor` (`04C1`),
  4. Chooses `flipW` (`Cdx25B2_43`), flips `A_base` → `A_base'` (`Cdx25B2_46`), builds Euclidean
     seam bridge `C_euc` (`04S2`) and lifted `C_seam` (`04C1`),
  5. Splices `(A_base', C_seam, T_tor, E_thinned)` directly via compiled
     `SwRootWire_01.swRootWire_wide_coreEntry_of_four_annuli` into
     `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section JointChildBClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- For ANY single jointly reserved wide Case-A body `(D, Room)` satisfying
`Cdx25B2JointCorridorProp D Room`, constructs `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`
at every branch `x` and puncture `j` by splicing the 4 regular annuli `(A_base', C_seam, T_tor, E_thinned)`. -/
theorem childBWire_wideCoreEntry_at_joint_reserved_body
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (D : CdxUltra25SelectedWideBodyData Sel)
    {Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M}
    (hCor : Cdx25B2JointCorridorProp D Room)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τm := sub25ChildAGlue_tauMin Sel y
  let μ := D.W.old.ε_min_tor t
  let sgn := (D.GN.glued p).sgnV1
  let z := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z.1
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let F := (S1.B.base t.1).F (S1.ρ t.1)
  let L_vert := cdxUltra25_selectedDescentReserve D.W p τm
  let L_horiz := cdx25B2_horizReserve S1 t τm μ
  let L_far := cdx25B2_farReserve S1 t μ
  let Z_cor : Set M := L_vert ∪ L_horiz ∪ L_far
  have hp := D.W.old.hp_params p
  have hμ0 : 0 < μ := D.W.old.hεmin_pos t
  have hμ_le : μ ≤ D.W.old.ε_s p - D.W.old.ε_t0 p := D.W.old.hεmin_le p
  obtain ⟨hRopen, hRsub, hRsmall, hRP⟩ := hCor
  obtain ⟨hτm0, hτm64, hτ_lo, _, hLv_cpt, hLh_cpt, hLf_cpt, _, _, _,
    _, _, _, _, _, _, _, _, _, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex, hWideV_full⟩ := hRP p
  have hZcor_cl : IsClosed Z_cor := (hLv_cpt.union hLh_cpt).isClosed.union hLf_cpt.isClosed
  have hZcor_dual (m : Qv.Q.S.κ) : Disjoint Z_cor (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    ((hLv_ex m).union_left (hLh_ex m)).union_left (hLf_ex m)
  have hZcor_ret (l : Qv.Q.S.κ) : Disjoint Z_cor (S1.B.swarmRetainedBase S1.ρ l) := by
    have hRetSub : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact subset_union_left
    have hRetAll : S1.B.swarmRetainedBase S1.ρ l ⊆ ⋃ l', (S1.T l').stage.toThickened.thickening :=
      hRetSub.trans (subset_iUnion _ l)
    exact ((hLv_st.mono_right hRetAll).union_left (hLh_st.mono_right hRetAll)).union_left (hLf_ret l)
  -- Step 1: Corridor-avoiding budgeted base exit + native seam data (`04M`):
  obtain ⟨Sph', A_base, U, d_box, Wtr, Ttr, Est, κ_min, η₀, src, a_exit, δ_out, R_out,
    hU, hUsub, hUcd, hUbij, hUinj, hdbox, hBoxSub, hBoxRoom, hBoxClearFix, hBoxClearCor, hBoxClearFar0,
    hBoxClearForTor, hBoxAway,
    hW, hWsub, hTcd, hTbij, hTinj, hCompat, hTseam, hTjac,
    hκ0, hKappa, hη0, hη_ang, hη_δ, hη_κ1, hη_κ2,
    hsrc0, hsrc_box, hδout0, hRout1, hRout_box, hRout_ε, _, hFace, _,
    hAin, hAout, hAopen, hAclosed, hSph_cor, hA_cor, hA_car, hA_exact, hA_sph, hA_small⟩ :=
    childBWire_budgeted_seam_ready_avoiding D.B hFull probe hClear x j one_pos
      (hRopen t) (hRsub t) (hRsmall t) hZcor_cl hZcor_dual hZcor_ret
  have hMT1 : 1 ≤ Est.M_T := Est.hM
  have hMT0 : 0 < Est.M_T := by linarith only [hMT1]
  let θ_sec : ℝ := min (3 / 5 : ℝ) (κ_min / (12 * Est.M_T)) / 2
  have hθsec0 : 0 < θ_sec := half_pos (lt_min (by norm_num) (div_pos hκ0 (by positivity)))
  have hConeClearOwnTor : ∀ (u v : Euc 2),
      euc2ProdToEuc4 (u, v) ∈ childBAnnProdBox a d_box (1 + d_box) →
      0 < ‖u - a‖ → θ_sec * ‖u - a‖ ≤ inner ℝ (u - a) z.1 →
      F (euc2ProdToEuc4 (u, v)) ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := fun u v huv hu_pos hcone =>
    childBWire_forwardCone_clear_modelTorus D.V t hUinj hW hTcd hCompat Est hTseam hTjac
      hθsec0 (hBoxSub huv) hu_pos hcone (hBoxAway _ huv)
  -- Step 2: Thinned wide exit `E_thinned` avoiding `Sph'`, `A_base`, AND `F '' childBAnnProdBox` (`04M`):
  let Z_extra_E : Set M := A_base.F '' cdx25B_annulus ∪ F '' childBAnnProdBox a d_box (1 + d_box)
  have hBox_cpt : IsCompact (childBAnnProdBox a d_box (1 + d_box)) :=
    ((isCompact_closedBall a d_box).prod (isCompact_closedBall (0 : Euc 2) (1 + d_box))).image
      euc2ProdToEuc4CLM.continuous
  have hZextra_cl : IsClosed Z_extra_E :=
    (cdx25B_regular_annulus_compact A_base).isClosed.union
      (hBox_cpt.image_of_continuousOn (hUcd.continuousOn.mono hBoxSub)).isClosed
  have hZextra_disj : Disjoint (Set.range ((D.B.branch x).bB j).map) Z_extra_E := by
    have hSeam_body : Set.range ((D.B.branch x).bB j).map ⊆ ⋃ y', (D.B.branch y').bodyEnv := by
      rintro _ ⟨q, rfl⟩; exact mem_iUnion.mpr ⟨x, cdx25B_wide_seam_in_body D.B x j ⟨q, rfl⟩⟩
    have hSeam_car : Set.range ((D.B.branch x).bB j).map ⊆ cdxUltra25_directChildCarrierObs D.B x :=
      hSeam_body.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h))))
    refine Disjoint.union_right (hA_car.symm.mono_left hSeam_car) ?_
    exact (hBoxClearFix.symm.mono_left
      (hSeam_body.trans (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
  obtain ⟨d, σ, E_thinned, hd0, hd16, hσ0, hσ1, hAng, hPhi, hCos,
    hE_out, hE_in, hE_sub, hModV, hE_open, hE_exact, hE_sph, hE_extra, hE_small⟩ :=
    childBWire_actual_thinned_exit_for_connector D.B x j (show 0 < τm / 64 by positivity)
      Sph' hZextra_cl hZextra_disj (hWideV_full sgn)
  -- Step 3: `Box4` clearance margin `e_box4` (`04M`) and far-foot margin `e_far` (`04C1`):
  obtain ⟨e_box4, he_box4, hBox4_spec⟩ :=
    childBWire_box4_clear_all_obs D.B hFull probe hClear x j Sph' A_base Est
      hUsub hUinj (hRopen t) (hRsub t) hdbox hBoxRoom hBoxClearFix hCompat hκ0
      (fun q v hq hv hle => (hKappa q v hq hv).1 hle)
      hη0 hη_ang hη_δ hη_κ1 hη_κ2 hRout1 hAclosed hA_car
  obtain ⟨e_far, he_far, hFar_spec⟩ :=
    childBWire_farBox4_clear_seamBox t.1 t.2.1 hUcd hdbox hBoxSub hη0 hη_ang hBoxClearFar0
  -- Step 4: Quantitative linear seam budget `(ell, e_seam, L_push, δ_w_max)`:
  obtain ⟨M_st0, hMst0, hMst_bd0⟩ := SwarmV5Close.v5c_deriv_smoothTransition_bound
  let M_st : ℝ := max 1 M_st0
  have hMst1 : 1 ≤ M_st := le_max_left _ _
  have hMst0' : 0 < M_st := by linarith only [hMst1]
  have hMst_bd : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M_st := fun s => (hMst_bd0 s).trans (le_max_right _ _)
  let C_b : ℝ := min (1 / 8 : ℝ) (Est.c_A / (32 * Est.M_T))
  have hCb0 : 0 < C_b := lt_min (by norm_num) (div_pos Est.hc (by positivity))
  let ell : ℝ := min (1 / 8 : ℝ) (1 / (128 * M_st * Est.M_T))
  have hell0 : 0 < ell := lt_min (by norm_num) (by positivity)
  have hell8 : ell ≤ 1 / 8 := min_le_left _ _
  have hell_M : ell ≤ 1 / (128 * M_st * Est.M_T) := min_le_right _ _
  have hell_128 : ell ≤ 1 / (128 * Est.M_T) :=
    hell_M.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hMst1, hMT0]))
  let e_cap1 : ℝ := min (min e_box4 e_far) (min ((R_out - 1) / 8) (min (μ / 32) (min (d_box / 8) (Est.δ₀ / 4))))
  let e_cap2 : ℝ := min (min (Est.ε₀ / 4) (C_b / (5 * Est.M_T)))
    (min (1 / (4096 * M_st * Est.M_T)) (min (κ_min / (64 * Est.M_T)) (s31cMerTubeSeamAngle / 8)))
  let e_cap3 : ℝ := min (min (κ_min * ell / (400 * Est.M_T)) (ell / 100))
    (min 1 (src / (24 * Est.M_T)))
  have hecap1 : 0 < e_cap1 :=
    lt_min (lt_min he_box4 he_far) (lt_min (by linarith only [hRout1])
      (lt_min (by positivity) (lt_min (by positivity) (by linarith [Est.hδ]))))
  have hecap2 : 0 < e_cap2 :=
    lt_min (lt_min (by linarith [Est.hε]) (div_pos hCb0 (by positivity)))
      (lt_min (by positivity) (lt_min (div_pos hκ0 (by positivity)) (by linarith [s31cMerTubeSeamAngle_bounds.1])))
  have hecap3 : 0 < e_cap3 :=
    lt_min (lt_min (div_pos (mul_pos hκ0 hell0) (by positivity)) (by positivity))
      (lt_min one_pos (div_pos hsrc0 (by positivity)))
  let e_seam : ℝ := min e_cap1 (min e_cap2 e_cap3) / 2
  have he0 : 0 < e_seam := half_pos (lt_min hecap1 (lt_min hecap2 hecap3))
  have he_lt1 : e_seam < e_cap1 := by linarith only [he0, min_le_left e_cap1 (min e_cap2 e_cap3)]
  have he_lt2 : e_seam < e_cap2 := by
    linarith only [he0, (min_le_right e_cap1 (min e_cap2 e_cap3)).trans (min_le_left e_cap2 e_cap3)]
  have he_lt3 : e_seam < e_cap3 := by
    linarith only [he0, (min_le_right e_cap1 (min e_cap2 e_cap3)).trans (min_le_right e_cap2 e_cap3)]
  have he_box4' : e_seam < e_box4 := he_lt1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he_far' : e_seam < e_far := he_lt1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have he_Rout : e_seam < (R_out - 1) / 8 := he_lt1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have he_μ : 4 * e_seam < μ / 8 := by
    have h := he_lt1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h]
  have he_dbox : e_seam < d_box / 8 :=
    he_lt1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he_δ0 : e_seam < Est.δ₀ / 4 :=
    he_lt1.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have he_ε0 : e_seam < Est.ε₀ / 4 := he_lt2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he_Cb : e_seam ≤ C_b / (5 * Est.M_T) := he_lt2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he_4096 : e_seam ≤ 1 / (4096 * M_st * Est.M_T) :=
    he_lt2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_κ64 : e_seam ≤ κ_min / (64 * Est.M_T) :=
    he_lt2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_ang : e_seam ≤ s31cMerTubeSeamAngle / 8 :=
    he_lt2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he_κell : e_seam < κ_min * ell / (400 * Est.M_T) :=
    he_lt3.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have he_ell100 : e_seam ≤ ell / 100 :=
    he_lt3.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he_1 : e_seam ≤ 1 := he_lt3.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_src : e_seam < src / (24 * Est.M_T) := he_lt3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have he_MT1024 : e_seam ≤ 1 / (1024 * Est.M_T) :=
    he_4096.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hMst1, hMT0]))
  let L_push : ℝ := ell * e_seam
  have hLp0 : 0 < L_push := mul_pos hell0 he0
  have hLp_128 : L_push ≤ e_seam / (128 * Est.M_T) := by
    dsimp only [L_push]; rw [le_div_iff₀ (show 0 < 128 * Est.M_T by positivity)]
    have h' := (le_div_iff₀ (show 0 < 128 * Est.M_T by positivity)).mp hell_128
    nlinarith only [h', he0]
  have hLp_32 : L_push ≤ e_seam / (32 * Est.M_T) :=
    hLp_128.trans (div_le_div_of_nonneg_left he0.le (by positivity) (by linarith only [hMT0]))
  have hLp_ang : L_push ≤ s31cMerTubeSeamAngle / 8 := by
    have h1 : L_push ≤ e_seam := by dsimp only [L_push]; nlinarith only [hell8, he0]
    exact h1.trans he_ang
  have hLp_eps : L_push ≤ e_seam / 2 := by dsimp only [L_push]; nlinarith only [hell8, he0]
  let δ_w_max : ℝ := min (min (Est.δ₀ / 4) (e_seam / (32 * Est.M_T)))
    (min (min (Est.c_A / (4 * Est.M_T)) (1 / (16 * Est.M_T)))
      (min (min (e_seam / (16 * M_st * Est.M_T)) (Est.c_A / (128 * Est.M_T ^ 2)))
        (min (e_seam / (2 * M_st)) (min (κ_min * L_push / 8) (src / 8) / (2 * Est.M_T)))))
  have hδwmax0 : 0 < δ_w_max :=
    lt_min (lt_min (by linarith [Est.hδ]) (by positivity))
      (lt_min (lt_min (div_pos Est.hc (by positivity)) (by positivity))
        (lt_min (lt_min (by positivity) (div_pos Est.hc (by positivity)))
          (lt_min (by positivity) (div_pos (lt_min (by positivity) (by positivity)) (by positivity)))))
  -- Step 5: Euclidean torus descent-to-seam connector `T_euc` (`04T`):
  obtain ⟨α_exit, r_end, δ_w, T_euc, hαlo, hαhi, hrlo, hrhi, hδw0, hδw_max, _, _, hδw_Lp,
    hTeuc_in, hTeuc_out, hTeuc_ann, hTeuc_open⟩ :=
    childBWire_torus_descent_to_seam_connector4D hp sgn hμ0
      (hμ_le.trans (by linarith [hp.hεt0_pos])) hτm0 hτm64 hτ_lo.le hp.hτ_abs hp.hφ_abs
      hd0 hd16 hσ0 hσ1 (by positivity) le_rfl hAng hPhi hCos he0 he_μ hLp0 hLp_ang hLp_eps hδwmax0
  -- Extract all `δ_w` bounds from `hδw_max : δ_w ≤ δ_w_max`:
  have hδw_δ0 : δ_w ≤ Est.δ₀ / 4 := hδw_max.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδw_32 : δ_w ≤ e_seam / (32 * Est.M_T) := hδw_max.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδw_cA : δ_w ≤ Est.c_A / (4 * Est.M_T) :=
    hδw_max.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδw_16 : δ_w ≤ 1 / (16 * Est.M_T) :=
    hδw_max.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδw_Mst : δ_w ≤ e_seam / (16 * M_st * Est.M_T) :=
    hδw_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hδw_cA2 : δ_w ≤ Est.c_A / (128 * Est.M_T ^ 2) :=
    hδw_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hδw_2Mst : δ_w ≤ e_seam / (2 * M_st) :=
    hδw_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδw_cone0 : δ_w ≤ min (κ_min * L_push / 8) (src / 8) / (2 * Est.M_T) :=
    hδw_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hδw_MT : Est.M_T * δ_w ≤ e_seam / 16 := by
    have h' := (le_div_iff₀ (show 0 < 32 * Est.M_T by positivity)).mp hδw_32
    nlinarith only [h', he0]
  have hδw_cone : 2 * Est.M_T * δ_w ≤ min (κ_min * L_push / 8) (src / 8) := by
    have h' := (le_div_iff₀ (show 0 < 2 * Est.M_T by positivity)).mp hδw_cone0
    nlinarith only [h']
  -- Step 6: `Box4` clearance (`04M`) and orientation flip (`Cdx25B2_43` + `Cdx25B2_46`):
  obtain ⟨hBox4_dom, hBox4_rm, hBox4_car, hBox4_exact, hBox4_sph, hBox4_A⟩ :=
    hBox4_spec he0 he_box4' hLp0 hLp_32 hrlo hrhi hδw0 hδw_32 hδw_Lp
  let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
  have hqex_norm : ‖q_ex - p₀‖ = α_exit - s31cMerTubeSeamAlpha := by
    have hsq : ‖q_ex - p₀‖ ^ 2 = (α_exit - s31cMerTubeSeamAlpha) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [q_ex, p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        sub_self, Real.norm_eq_abs, sq_abs, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    nlinarith only [hsq, norm_nonneg (q_ex - p₀), hαlo, hLp0]
  have hqex_half : q_ex ∈ Metric.closedBall p₀ (Est.δ₀ / 2) := by
    refine mem_closedBall.mpr ?_; rw [dist_eq_norm, hqex_norm]
    have hL1 : L_push ≤ e_seam / 128 := hLp_128.trans (div_le_div_of_nonneg_left he0.le (by norm_num) (by linarith only [hMT1]))
    linarith only [hαhi, hL1, he_δ0]
  have hqex0_box : euc2ProdToEuc4 (q_ex, 0) ∈ childBAnnProdBox p₀ Est.δ₀ (1 + Est.ε₀) :=
    ⟨(q_ex, 0), ⟨Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hqex_half,
      mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith [Est.hε])⟩, rfl⟩
  let L_end := childBWireSeamFrameCLM sgn
  obtain ⟨flipW, hDet_pos⟩ := cdx25B2_seam_flip_orientation
    (euc4FstCLM.comp ((fderiv ℝ Ttr (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4))
    L_end (Est.hBlock _ hqex0_box).2.1 (childBWireSeamFrameCLM_bijective sgn)
  obtain ⟨A_base', hA'_ann, hA'_open, hA'_in, hA'_out⟩ := cdx25B2_regular_annulus_flip A_base flipW
  -- Step 7: Euclidean seam bridge `C_euc` (`04S2`):
  let r_mid_1 : ℝ := r_end + e_seam
  let r_mid : ℝ := r_end + 2 * e_seam
  have hrend1 : 1 < r_end := by linarith only [hrlo, he0]
  have hrm1_gt : r_end < r_mid_1 := by dsimp only [r_mid_1]; linarith only [he0]
  have hrm_gt : r_mid_1 < r_mid := by dsimp only [r_mid_1, r_mid]; linarith only [he0]
  have hrm_lt : r_mid < R_out := by dsimp only [r_mid]; linarith only [hrhi, he_Rout]
  have hSmall_B1 : Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1)) ≤ min (1 / 8 : ℝ) (Est.c_A / (32 * Est.M_T)) := by
    rw [hqex_norm]
    have hq_e : α_exit - s31cMerTubeSeamAlpha ≤ e_seam := by
      have : L_push ≤ e_seam / 8 := by dsimp only [L_push]; nlinarith only [hell8, he0]
      linarith only [hαhi, this]
    have hsum : (α_exit - s31cMerTubeSeamAlpha) + (r_mid - 1) ≤ 5 * e_seam := by
      dsimp only [r_mid]; linarith only [hq_e, hrhi]
    have h' := (le_div_iff₀ (show 0 < 5 * Est.M_T by positivity)).mp he_Cb
    nlinarith only [hsum, h', hMT0]
  have hSmall_B2 : (2 * M_st / (r_mid - r_mid_1)) * (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := by
    have hgap : r_mid - r_mid_1 = e_seam := by dsimp only [r_mid, r_mid_1]; ring
    rw [hgap, hqex_norm]
    have hrm_4e : r_mid - 1 ≤ 4 * e_seam := by dsimp only [r_mid]; linarith only [hrhi]
    have hsq : (r_mid - 1) ^ 2 ≤ 16 * e_seam ^ 2 := by nlinarith only [hrm_4e, hrm1_gt, hrm_gt, hrend1, he0]
    have h1 : α_exit - s31cMerTubeSeamAlpha + (r_mid - 1) ^ 2 ≤ (5 / 4 : ℝ) * ell * e_seam + 16 * e_seam ^ 2 := by
      dsimp only [L_push] at hαhi; linarith only [hαhi, hsq]
    have h2 : (2 * M_st / e_seam) * (2 * Est.M_T * ((5 / 4 : ℝ) * ell * e_seam + 16 * e_seam ^ 2)) =
        5 * M_st * Est.M_T * ell + 64 * M_st * Est.M_T * e_seam := by field_simp [he0.ne']; ring
    have h3 : (2 * M_st / e_seam) * (2 * Est.M_T * (α_exit - s31cMerTubeSeamAlpha + (r_mid - 1) ^ 2)) ≤
        5 * M_st * Est.M_T * ell + 64 * M_st * Est.M_T * e_seam := by
      rw [← h2]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
    have hell' := (le_div_iff₀ (show 0 < 128 * M_st * Est.M_T by positivity)).mp hell_M
    have he' := (le_div_iff₀ (show 0 < 4096 * M_st * Est.M_T by positivity)).mp he_4096
    nlinarith only [h3, hell', he']
  have hErr_B : 2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) ≤ e_seam / 16 := by
    have hgap : r_mid - r_mid_1 = e_seam := by dsimp only [r_mid, r_mid_1]; ring
    rw [hgap] at hSmall_B2
    have hnn : 0 ≤ 2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2) := by positivity
    have h1 : (2 / e_seam) * (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := by
      calc (2 / e_seam) * (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2))
          ≤ (2 * M_st / e_seam) * (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2)) := by
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hMst1]) he0.le) hnn
        _ ≤ 1 / 8 := hSmall_B2
    have h2 : (2 / e_seam) * (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2)) * e_seam =
        2 * (2 * Est.M_T * (‖q_ex - p₀‖ + (r_mid - 1) ^ 2)) := by field_simp [he0.ne']
    nlinarith only [mul_le_mul_of_nonneg_right h1 he0.le, h2]
  have hSmall_δ1 : Est.M_T * δ_w ≤ min (Est.c_A / 4) (min (1 / 16) (min ((r_mid - r_mid_1) / 8) ((r_mid_1 - r_end) / 8))) := by
    have hg1 : r_mid - r_mid_1 = e_seam := by dsimp only [r_mid, r_mid_1]; ring
    have hg2 : r_mid_1 - r_end = e_seam := by dsimp only [r_mid_1]; ring
    rw [hg1, hg2]
    refine le_min ?_ (le_min ?_ (le_min (by linarith only [hδw_MT, he0]) (by linarith only [hδw_MT, he0])))
    · have h' := (le_div_iff₀ (show 0 < 4 * Est.M_T by positivity)).mp hδw_cA; nlinarith only [h']
    · have h' := (le_div_iff₀ (show 0 < 16 * Est.M_T by positivity)).mp hδw_16; nlinarith only [h']
  have hSmall_δ2 : (2 * M_st / (r_mid_1 - r_end)) * (Est.M_T * δ_w) ≤ 1 / 8 := by
    have hg2 : r_mid_1 - r_end = e_seam := by dsimp only [r_mid_1]; ring
    rw [hg2]
    have h' := (le_div_iff₀ (show 0 < 16 * M_st * Est.M_T by positivity)).mp hδw_Mst
    rw [div_mul_eq_mul_div, div_le_iff₀ he0]; nlinarith only [h']
  have hSmall_δ3 : (3 + (2 * M_st / (r_mid_1 - r_end)) * δ_w) * (Est.M_T * δ_w) ≤ Est.c_A / (32 * Est.M_T) := by
    have hg2 : r_mid_1 - r_end = e_seam := by dsimp only [r_mid_1]; ring
    rw [hg2]
    have hfac : (2 * M_st / e_seam) * δ_w ≤ 1 := by
      have h' := (le_div_iff₀ (show 0 < 2 * M_st by positivity)).mp hδw_2Mst
      rw [div_mul_eq_mul_div, div_le_one he0]; nlinarith only [h']
    have hMTδ : 4 * (Est.M_T * δ_w) ≤ Est.c_A / (32 * Est.M_T) := by
      rw [le_div_iff₀ (show 0 < 32 * Est.M_T by positivity)]
      have h' := (le_div_iff₀ (show 0 < 128 * Est.M_T ^ 2 by positivity)).mp hδw_cA2
      nlinarith only [h']
    nlinarith only [hfac, hMTδ, hMT0, hδw0]
  obtain ⟨C_euc, hCeuc_in, hCeuc_out, hCeuc_zone⟩ :=
    childBWire_seamBridge_regularAnnulus4D Ttr hW hTcd Est.hBox Est.hδ Est.hε Est.hc hMT1
      hMst1 hMst_bd hqex_half hδout0 hδw0 hδw_δ0 hrend1 hrm1_gt hrm_gt hrm_lt
      (by linarith only [hRout_ε, Est.hε]) Est.hBlock
      (fun v hv => let h := Est.hTaylor q_ex (Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hqex_half) v hv
        ⟨h.1, h.2.1, h.2.2.2⟩)
      hSmall_B1 hSmall_B2 hSmall_δ1 hSmall_δ2 hSmall_δ3 flipW L_end
      (childBWireSeamFrameCLM_bijective sgn) (childBWireSeamFrameCLM_norm sgn) hDet_pos
  -- Step 8: Lift `T_euc` → `T_tor` (`04C1`):
  have hSeamWtr : ∀ q : attachingRegion, euc2ProdToEuc4 (q_ex + δ_w • L_end q.1.2.1, r_end • q.1.1.1) ∈ Wtr := fun q => by
    apply Est.hBox
    refine ⟨(q_ex + δ_w • L_end q.1.2.1, r_end • q.1.1.1), ⟨mem_closedBall.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    · rw [dist_eq_norm]
      have hrew : q_ex + δ_w • L_end q.1.2.1 - p₀ = (q_ex - p₀) + δ_w • L_end q.1.2.1 := by abel
      have htri := norm_add_le (q_ex - p₀) (δ_w • L_end q.1.2.1)
      rw [← hrew, norm_smul, Real.norm_of_nonneg hδw0.le, childBWireSeamFrameCLM_norm] at htri
      have hq1 := dist_eq_norm q_ex p₀ ▸ mem_closedBall.mp hqex_half
      have hw1 := mul_le_of_le_one_right hδw0.le (mem_closedBall_zero_iff.mp q.1.2.2)
      linarith only [htri, hq1, hw1, hδw_δ0, Est.hδ]
    · rw [norm_smul, Real.norm_of_nonneg (by linarith only [hrend1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
      linarith only [hrhi, he_ε0, Est.hε]
  obtain ⟨T_tor, hT_in, hT_out, hT_sub, hT_rm, hT_car, hT_exact, hT_sph, hA_T, hT_sep_E⟩ :=
    childBWire_lift_torusConnector_4D D hCor x j Sph' A_base E_thinned hCompat T_euc
      hd0 hd16 hσ0 hσ1 hCos he0 he_μ hrlo hrhi hδw0 hSeamWtr hTeuc_in hTeuc_out hTeuc_ann hTeuc_open
      hE_in hE_sub hE_open hBox4_dom hModV hBox4_rm hBox4_car hBox4_exact hBox4_sph hBox4_A hSph_cor hA_cor
  -- Step 9: Lift `C_euc` → `C_seam` (`04C1`):
  have hA'_out_fmt : ∀ q : attachingRegion,
      A_base'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        F (euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) := fun q => by
    rw [hA'_out q]
    let q' : attachingRegion := ⟨(q.1.1, ⟨tgReflY2D flipW q.1.2.1,
      mem_closedBall_zero_iff.mpr (by rw [tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩), q.2⟩
    exact hAout q'
  have hEsq_Lp : 50 * Est.M_T * e_seam ^ 2 ≤ κ_min * L_push / 8 := by
    have h' := (lt_div_iff₀ (show 0 < 400 * Est.M_T by positivity)).mp he_κell
    dsimp only [L_push]; nlinarith only [h', he0]
  have hEsq_src : 12 * Est.M_T * e_seam ^ 2 < min (κ_min * L_push / 4) (src / 2) := by
    refine lt_min ?_ ?_
    · have h' := (lt_div_iff₀ (show 0 < 400 * Est.M_T by positivity)).mp he_κell
      dsimp only [L_push]; nlinarith only [h', he0, hMT0, hκ0, hell0]
    · have h' := (lt_div_iff₀ (show 0 < 24 * Est.M_T by positivity)).mp he_src
      nlinarith only [h', he_1, he0, hMT0]
  have hEsq_L2 : 25 * e_seam ^ 2 ≤ L_push / 4 := by dsimp only [L_push]; nlinarith only [he_ell100, he0]
  have hL_κ : Est.M_T * ((5 / 4 : ℝ) * L_push + 5 * e_seam) * ((5 / 4 : ℝ) * L_push) ≤ κ_min * L_push / 8 := by
    have h1 : (5 / 4 : ℝ) * L_push + 5 * e_seam ≤ 6 * e_seam := by dsimp only [L_push]; nlinarith only [hell8, he0]
    have h2 := (le_div_iff₀ (show 0 < 64 * Est.M_T by positivity)).mp he_κ64
    nlinarith only [h1, h2, hLp0, hMT0]
  have he_κ2 : 2 * Est.M_T * e_seam ≤ κ_min / 8 := by
    have h2 := (le_div_iff₀ (show 0 < 64 * Est.M_T by positivity)).mp he_κ64
    nlinarith only [h2]
  obtain ⟨C_seam, hAC_seam, hCT_seam, hC_box, hC_rm, hSep_AC, hSep_CT, hC_car, hC_exact, hC_sph⟩ :=
    childBWire_lift_seamBridge_4D D.B x j Sph' A_base' T_tor flipW L_end C_euc Est
      hU hUsub hUcd hUbij hUinj hTinj hCompat (childBWireSeamFrameCLM_norm sgn)
      hdbox hκ0 hη0 hη_δ hη_κ1 hsrc0 hsrc_box hδout0 hRout1 hRout_box hRout_ε
      he0 he_dbox he_δ0 he_ε0 he_MT1024 he_κ2 hLp0 hLp_128 hαlo hαhi hrlo hrhi rfl rfl hrm_lt
      hδw0 hδw_Lp hδw_MT hδw_cone hErr_B hEsq_Lp hEsq_src hEsq_L2 hL_κ
      hFace hKappa hBoxSub hBoxRoom hBoxClearFix hBoxClearCor hBoxClearForTor
      (hFar_spec he0 he_far') hConeClearOwnTor hCeuc_in hCeuc_out hCeuc_zone
      (hA'_open.symm ▸ hAopen) hA'_out_fmt hT_in hT_sub
  -- Step 10: Splice `(A_base', C_seam, T_tor, E_thinned)` via `SwRootWire_01.swRootWire_wide_coreEntry_of_four_annuli`!
  have hA'_in_fmt : ∀ q : attachingRegion,
      A_base'.F (handleToEuc4 q.1) = (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map q := fun q =>
    (hA'_in q).trans (hAin (s31cFlipAtt flipW q))
  have hSep_AE : Disjoint (A_base'.F '' cdx25B_annulus) (E_thinned.F '' cdx25B_annulus) := by
    rw [hA'_ann]; exact (hE_extra.mono_right subset_union_left).symm
  have hSep_CE : Disjoint (C_seam.F '' cdx25B_annulus) (E_thinned.F '' cdx25B_annulus) :=
    ((hE_extra.mono_right subset_union_right).symm).mono_left hC_box
  exact swRootWire_wide_coreEntry_of_four_annuli D.B x j Sph' flipW A_base' C_seam T_tor E_thinned
    hA'_in_fmt hAC_seam hCT_seam hT_out hE_out
    hSep_AC (hA'_ann.symm ▸ hA_T) hSep_AE hSep_CT hSep_CE hT_sep_E
    (hA'_ann.symm ▸ hA_car) hC_car hT_car hE_open
    (hA'_ann.symm ▸ hA_exact) hC_exact hT_exact hE_exact
    (hA'_ann.symm ▸ hA_sph) hC_sph hT_sph hE_sph
    (hA'_ann.symm ▸ hA_small) ((hRsmall t).mono hC_rm) ((hRsmall t).mono hT_rm) hE_small

/-- **Unconditional V15 Slot 3 Closure (`childBWire_v15_joint_slot_uncond`)**:
Proves `V0D04JointCaseAR2BV3AndChildB` on ONE single fixed wide Case-A body `D` chosen ONCE outside
`∀ x j` on the original `(G, Sel)`, depending strictly on `[propext, Classical.choice, Quot.sound]`. -/
theorem childBWire_v15_joint_slot_uncond : V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _ _ S1 hClear sep G Sel hCaseA
  obtain ⟨D, Room, hSpec, hCor⟩ :=
    cdx25B2_exists_joint_childA_and_childB_body Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  exact ⟨G, Sel, D, hSpec, fun x j =>
    childBWire_wideCoreEntry_at_joint_reserved_body hFull probe hClear.1 D hCor x j⟩

end JointChildBClosure

#print axioms childBWire_wideCoreEntry_at_joint_reserved_body
#print axioms childBWire_v15_joint_slot_uncond

end Poincare4DModern.Core
