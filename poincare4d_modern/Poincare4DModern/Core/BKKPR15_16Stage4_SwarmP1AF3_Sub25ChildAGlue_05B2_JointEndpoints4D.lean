import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_05B2A_JointEndpointsDef4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 05B2: Joint Corridor-Clear Endpoint Builder
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_05B2_JointEndpoints4D`)

Constructs `Sub25ChildAGlueJointEndpointData J x j` for any puncture `(x, j)` of `J`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

section JointEndpoints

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

/-- Constructs `Sub25ChildAGlueJointEndpointData` for any `(x, j)` on `J`. -/
theorem sub25ChildAGlue_exists_joint_endpoint_data
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g) :
    Nonempty (Sub25ChildAGlueJointEndpointData J x j) := by
  classical
  let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
  let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
  let μ := J.D.W.old.ε_min_tor t
  let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a_s := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
  let F_base := (S1.B.base t.1).F (S1.ρ t.1)
  let Z_torCor : Set M := cdx25B2_horizReserve S1 t τ_m μ ∪ cdx25B2_farReserve S1 t μ ∪
    cdxUltra25_selectedDescentReserve J.D.W p τ_m
  have hZtorCor_cpt : IsCompact Z_torCor := ((J.hHoriz_cpt p).union (J.hFar_cpt p)).union (J.hVert_cpt p)
  have hZtorCor_cl : IsClosed Z_torCor := hZtorCor_cpt.isClosed
  have hZtorCor_ret (l : Qv.Q.S.κ) : Disjoint Z_torCor (S1.B.swarmRetainedBase S1.ρ l) := by
    have hSub : S1.B.swarmRetainedBase S1.ρ l ⊆ ⋃ m, (S1.T m).stage.toThickened.thickening :=
      (by rw [S1.stage1_thickening_eq]; exact subset_union_left).trans (Set.subset_iUnion _ l)
    exact Disjoint.union_left (Disjoint.union_left ((J.hHoriz_stage p).mono_right hSub) (J.hFar_ret p l))
      ((J.hVert_stage p).mono_right hSub)
  have hZtorCor_exact (m : Qv.Q.S.κ) : Disjoint Z_torCor (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    Disjoint.union_left (Disjoint.union_left (J.hHoriz_exact p m) (J.hFar_exact p m)) (J.hVert_exact p m)
  let Z_big : Set M := (⋃ y, (J.D.B.branch y).bodyEnv) ∪ Z_torCor
  have hZbig_cl : IsClosed Z_big := J.D.B.hBody_union_cl.union hZtorCor_cl
  have hZbig_ret (l : Qv.Q.S.κ) : Disjoint Z_big (S1.B.swarmRetainedBase S1.ρ l) :=
    (cdx25B_wide_body_clear_retained J.D.B l).union_left (hZtorCor_ret l)
  have hZbig_exact (m : Qv.Q.S.κ) : Disjoint Z_big (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    (disjoint_iUnion_left.mpr fun y => ((J.D.B.branch y).hBody_clear_MA1_exact m).mono_right subset_union_right).union_left
      (hZtorCor_exact m)
  obtain ⟨own, hOwn⟩ := hClear.2.2.2
  have hNS (m l : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m l hml
  -- 1. Build `Sph_big` avoiding `Z_big = bodyEnv ∪ Z_torCor`:
  obtain ⟨Sph_big⟩ := cdx25B2_dualSpherePieceV2 η_fill Qv hLift hFull outCaps own S1 hOwn hNS sep
    Z_big hZbig_cl hZbig_exact hZbig_ret t.1
  let Sph_0 := sub25ChildAGlue_sphereV2_mono_body subset_union_left Sph_big
  obtain ⟨U_nat, hU_open, hU_ret, hU_cd, hU_bij, hU_inj⟩ := cdx25B_native_chart_of_sphere Sph_0
  have hU_ret1 : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_0.hε_pos])))).trans hU_ret
  -- 2. Common native seam chart `(Wtr, Ttr)`, estimates `Est`, uniform bounds, and inward exclusion:
  obtain ⟨Wtr, Ttr, hWtr_open, hWtr_disc, hTtr_cd, hTtr_bij, hTtr_inj, hTtr_compat, hTtr_seam, hTtr_jac⟩ :=
    cdx25B_common_native_seam_chart t.1 t.2.1 false hU_open hU_ret1
  obtain ⟨Est⟩ := cdx25B2_seam_estimate_data Ttr hWtr_open s31cSeamP0 a_s hWtr_disc hTtr_cd hTtr_bij
    (fun v hv => hTtr_seam v (mem_closedBall_zero_iff.mp hv))
  obtain ⟨δ_u, ε_u, c_Au, c_out, M_Tu, hδu0, hδu_le, hεu0, hεu_le, hcAu0, hcout0, hMTu1,
    hBox_u_Wtr, hBd_u, hLip_u, hAT_low_u, hOut_u⟩ :=
    s31c_seamTrans_uniform_bounds hWtr_open hWtr_disc hTtr_cd hTtr_jac
  obtain ⟨δ_in, ε_in, hδin0, hδin_u, hεin0, hεin_u, hInward⟩ :=
    sub25ChildAGlue_seam_inward_clear_retBase ((S1.C t.1).size_pos (S1.δ t.1) t.2.1)
      hδu0 hεu0 hcout0 hMTu1 hWtr_open hBox_u_Wtr hTtr_cd hTtr_seam hBd_u hLip_u
      (fun v hv => (hTtr_jac v hv).1) (fun v hv => (hTtr_jac v hv).2.2.1) hOut_u
  have hV_pre : IsOpen ((s31cMerTubeChart4D false) ⁻¹' J.D.V.V_inj t) :=
    (J.D.V.hVinj_open t).preimage (s31cMerTubeChart4D_contDiff false).continuous
  have hV_disc : s31cSeamDisc4D ⊆ (s31cMerTubeChart4D false) ⁻¹' J.D.V.V_inj t := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    change q = s31cSeamP0 at hq; subst hq
    exact J.D.V.hMod_Vinj t (sub25EP_seamPt_mem_model (mem_closedBall_zero_iff.mp hv))
  obtain ⟨d_v, hdv0, hdv_sub⟩ := cdx25B2_prod_box_subset_open s31cSeamP0 hV_pre hV_disc
  have hα_gt2 : (0 : ℝ) < s31cMerTubeSeamAlpha - 2 := by
    have := s31cMerTubeSeamAngle_bounds; unfold s31cMerTubeSeamAlpha; linarith [Real.pi_gt_three]
  let δ_near : ℝ := min (min δ_in d_v) (min (min (Est.δ₀ / 2) (c_Au / (2 * M_Tu))) ((s31cMerTubeSeamAlpha - 2) / 2))
  let ε_near : ℝ := min (min ε_in d_v) (Est.ε₀ / 2)
  have hδnear0 : 0 < δ_near :=
    lt_min (lt_min hδin0 hdv0) (lt_min (lt_min (half_pos Est.hδ) (div_pos hcAu0 (by positivity))) (half_pos hα_gt2))
  have hεnear0 : 0 < ε_near := lt_min (lt_min hεin0 hdv0) (half_pos Est.hε)
  have hδnear_in : δ_near ≤ δ_in := (min_le_left _ _).trans (min_le_left _ _)
  have hδnear_dv : δ_near ≤ d_v := (min_le_left _ _).trans (min_le_right _ _)
  have hεnear_in : ε_near ≤ ε_in := (min_le_left _ _).trans (min_le_left _ _)
  have hεnear_dv : ε_near ≤ d_v := (min_le_left _ _).trans (min_le_right _ _)
  have hSeamBox_Vinj : s31cMerTubeChart4D false '' s31cSeamBox s31cSeamP0 δ_near (1 + ε_near) ⊆ J.D.V.V_inj t := by
    rintro _ ⟨q, hq, rfl⟩
    rw [sub25EP_seamBox_eq_prodBox] at hq
    exact hdv_sub (childBAnnProdBox_mono hδnear_dv (by linarith) hq)
  -- 3. Seam product box `d_box` clearing fixed obs, `Z_torCor`, foreign tori, own away torus, and `M_off`:
  obtain ⟨d_fix, hdfix0, hBoxFix_U, hBoxFix_Room, hBoxFix_clear⟩ :=
    cdx25B2_native_seam_clear_box J.D.B t.1 Sph_0 hFull probe hClear t.2.1 z_s
      hU_open hU_ret1 hU_cd (J.hRoom_open t) (J.hRoom_sub t)
  let W_sub : Set Euc4 := {q : Euc4 | ‖euc4FstCLM q - s31cSeamP0‖ < δ_near ∧ ‖euc4SndCLM q‖ < 1 + ε_near}
  have hWsub_open : IsOpen W_sub :=
    (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hWsub_img_open : IsOpen (s31cMerTubeChart4D false '' W_sub) := by
    have hSub2 : W_sub ⊆ {q : Euc4 | ‖euc4SndCLM q‖ < 2} := fun q hq => by
      linarith [hq.2, hεnear_in.trans hεin_u, hεu_le]
    exact isOpen_image_of_contDiffOn_bijective_fderiv hWsub_open (s31cMerTubeChart4D_contDiff false).contDiffOn
      (fun q hq => s31cMerTubeChart4D_bij_fderiv false (hSub2 hq))
  let K_ownAway : Set M := (S1.t t.1).torusMap t.2.1 '' (modelPuncturedTorus4D \ s31cMerTubeChart4D false '' W_sub)
  have hKownAway_cl : IsClosed K_ownAway :=
    ((v0_isCompact_modelPuncturedTorus4D.diff hWsub_img_open).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (diff_subset.trans ((S1.t t.1).htor_dom t.2.1)))).isClosed
  let K_otherTor : Set M := ⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1}, (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D
  have hKotherTor_cl : IsClosed K_otherTor :=
    isClosed_iUnion_of_finite fun m =>
      (v0_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        (((S1.t t.1).htor_cd m.1).continuousOn.mono ((S1.t t.1).htor_dom m.1))).isClosed
  let K_Moff : Set M := (S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_near) (1 / 8) 1 1
  have hKMoff_sub_mod : cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_near) (1 / 8) 1 1 ⊆ modelPuncturedTorus4D :=
    fun z hz => (sub25EP_torusBox_unit_mem_model (by linarith) hz).1
  have hKMoff_cl : IsClosed K_Moff :=
    ((cdx25B2_torusBox4D_compact _ _ _ _ _).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hKMoff_sub_mod.trans ((S1.t t.1).htor_dom t.2.1)))).isClosed
  let Z_extraBox : Set M := Z_torCor ∪ K_otherTor ∪ K_ownAway ∪ K_Moff
  have hZextraBox_cl : IsClosed Z_extraBox := ((hZtorCor_cl.union hKotherTor_cl).union hKownAway_cl).union hKMoff_cl
  have hDisc_clear_extra : euc2ProdToEuc4 '' ({a_s} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_nat ∩ F_base ⁻¹' Z_extraBoxᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    change u = a_s at hu; subst hu
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hMemRet : F_base (euc2ProdToEuc4 (a_s, v)) ∈ S1.B.swarmRetainedBase S1.ρ t.1 := by
      obtain ⟨⟨u', v'⟩, ⟨hu', hv'⟩, hEq⟩ := cdx25B_native_seam_retProduct (S1 := S1) t.1 t.2.1 z_s hv1
      have hEq' : (u', v') = (a_s, v) := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg euc4ToEuc2Prod hEq
      rcases Prod.mk.inj hEq' with ⟨rfl, rfl⟩
      exact ⟨handleToEuc4 (⟨a_s, mem_closedBall_zero_iff.mpr hu'.1⟩, ⟨v, hv'⟩), ⟨_, hu'.2, rfl⟩, rfl⟩
    have hAsTor : F_base (euc2ProdToEuc4 (a_s, v)) =
        (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (s31cSeamP0, v))) := by
      rw [← hTtr_seam v hv1]
      exact (hTtr_compat _ (hWtr_disc ⟨(s31cSeamP0, v), ⟨rfl, hv⟩, rfl⟩)).2
    refine ⟨hU_ret1 (cdx25B_native_seam_retProduct (S1 := S1) t.1 t.2.1 z_s hv1), ?_⟩
    rintro (((hTC | hOth) | hAway) | hOff)
    · exact Set.disjoint_left.mp (hZtorCor_ret t.1) hTC hMemRet
    · obtain ⟨⟨m, hm⟩, w, hw, hEq⟩ := mem_iUnion.mp hOth
      exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hm) ⟨w, hw, hEq⟩
        ⟨_, sub25EP_seamPt_mem_model hv1, hAsTor.symm⟩
    · rcases hAway with ⟨w, ⟨hwm, hwNot⟩, hEq⟩
      have hw_eq := (S1.t t.1).htor_inj t.2.1 hwm (sub25EP_seamPt_mem_model hv1) (hEq.trans hAsTor)
      exact hwNot ⟨euc2ProdToEuc4 (s31cSeamP0, v), ⟨by simp [s31c_euc4Fst_euc2Prod, hδnear0],
        by simp [s31c_euc4Snd_euc2Prod]; linarith⟩, hw_eq.symm⟩
    · rcases hOff with ⟨w, hw, hEq⟩
      have hw_eq := (S1.t t.1).htor_inj t.2.1 (hKMoff_sub_mod hw) (sub25EP_seamPt_mem_model hv1) (hEq.trans hAsTor)
      exact (sub25EP_torusBox_unit_mem_model (by linarith) hw).2 v hv1 hw_eq
  obtain ⟨d_exb, hdexb0, hBoxEx_sub⟩ := cdx25B2_prod_box_subset_open a_s
    (hU_cd.continuousOn.isOpen_inter_preimage hU_open hZextraBox_cl.isOpen_compl) hDisc_clear_extra
  let C_cone : ℝ := 20 * M_Tu / c_Au ^ 2
  have hCcone0 : 0 < C_cone := by positivity
  let d_box : ℝ := min (min d_fix d_exb) (1 / (32 * C_cone))
  have hdbox0 : 0 < d_box := lt_min (lt_min hdfix0 hdexb0) (by positivity)
  have hdbox_fix : d_box ≤ d_fix := (min_le_left _ _).trans (min_le_left _ _)
  have hdbox_exb : d_box ≤ d_exb := (min_le_left _ _).trans (min_le_right _ _)
  have hdbox_cone : d_box < 1 / (16 * C_cone) :=
    (min_le_right _ _).trans_lt (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hBox_sub_fix : childBAnnProdBox a_s d_box (1 + d_box) ⊆ childBAnnProdBox a_s d_fix (1 + d_fix) :=
    childBAnnProdBox_mono hdbox_fix (by linarith)
  have hBox_sub_exb : childBAnnProdBox a_s d_box (1 + d_box) ⊆ childBAnnProdBox a_s d_exb (1 + d_exb) :=
    childBAnnProdBox_mono hdbox_exb (by linarith)
  have hBox_extra : Disjoint (F_base '' childBAnnProdBox a_s d_box (1 + d_box)) Z_extraBox :=
    Set.disjoint_left.mpr fun _ ⟨q, hq, hEq⟩ hZ => (hBoxEx_sub (hBox_sub_exb hq)).2 (hEq ▸ hZ)
  -- 4. Build budgeted base annulus `A_base` on `Z_big = bodyEnv ∪ Z_torCor`:
  let bd (v : ℝ) : ℝ := min (d_box / 2) (Est.ε₀ / 2)
  have hbd : ∀ v > 0, 0 < bd v := fun _ _ => lt_min (half_pos hdbox0) (half_pos Est.hε)
  have hRet_Room : S1.B.swarmRetainedBase S1.ρ t.1 ⊆ J.Room t :=
    (by rw [S1.stage1_thickening_eq]; exact subset_union_left).trans (J.hRoom_sub t)
  have hSeg : Cdx25BCarrierBudgetedBaseSegment Z_big t.1 Sph_big t.2.1 z_s (d_box / 2) (J.Room t) bd :=
    cdx25B_carrier_base_annulus_radius_budget Z_big t.1 Sph_big hZbig_cl (hZbig_ret t.1).symm
      hFull own hOwn (fun m hm => hNS m t.1 hm) t.2.1 z_s (half_pos hdbox0) bd hbd
      (cdx25B_carrierLocalAndCollar_closed S1 t.1)
      (cdx25B_straight_carrier_patch_clear Sph_big.toS31CSub25PuncturedDualSphere)
      (J.hRoom_open t) hRet_Room (J.hRoom_small t)
  obtain ⟨Sph_big', _, _, hε_eq, hRange_sub, TChart, hTChart, hRbd, hHsnd, hHfix, hNative⟩ :=
    cdx25B_carrier_turn_ready_budgeted_native Z_big t.1 Sph_big t.2.1 z_s (d_box / 2) (J.Room t) bd hSeg
  let Sph := sub25ChildAGlue_sphereV2_mono_body subset_union_left Sph_big'
  have hU_small : cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + Sph_big'.ε_punc) ⊆ U_nat := by
    have hε' : Sph_big'.ε_punc = Sph_0.ε_punc := hε_eq
    rw [hε']
    exact (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_0.hε_pos])))).trans hU_ret
  have hsrc0 : 0 < TChart.t := hTChart.2.1
  obtain ⟨a_exit, δ_raw, R_out, C_p, E_p, hδraw0, hRout1, hRlt, hPos, hC_ab, hE_ab, hE_cl,
    hCin, hSeamCE, hEout, hSepCE, hCW, hEW, hMeet, hCSph, hESph, hObsCE, hExtCE⟩ :=
    cdx25B_carrier_radial_exit_pieces_of_model cdx25B_exit_turn_model4D
      TChart hTChart hHsnd hHfix hNative (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hsrc0)
  obtain ⟨A_raw, hAraw_in, hAraw_out, hAraw_open, hAraw_cl, hAraw_room, hAraw_car, hAraw_torCor,
    hAraw_exact, hAraw_sph, hAraw_small⟩ :=
    sub25ChildAGlue_join_radial_exit_avoid_extra J.D.B x Sph hZtorCor_cl
      (J.hRoom_open t) (J.hRoom_small t) hMeet C_p E_p hCin hSeamCE hSepCE hCW hEW
      hCSph hESph hObsCE hU_open hU_cd hU_bij
      (hC_ab.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl)))
      (hE_ab.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl)))
      (hE_cl.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl))) hExtCE
  let b_src := a_s + TChart.t • z_s.1
  have hb_src : b_src = (S1.C t.1).u t.2.1 + ((S1.δ t.1).1 t.2.1 + TChart.t) • z_s.1 := by
    dsimp only [b_src, a_s]; rw [add_smul]; abel
  have hPos' : dist a_exit b_src < (TChart.t / 4) / 2 := by rw [hb_src]; linarith
  obtain ⟨δ_out, A_base, hδout0, _, hδout_src, hAcl, hAop, hAin', hAout', _⟩ :=
    cdx25B_full_base_exit_face_in_ball A_raw F_base a_exit b_src hδraw0 (by positivity) hPos'
      (fun q => (hAraw_out q).trans (hEout q))
  have hExitBall : Metric.closedBall a_exit δ_out ⊆ Metric.ball b_src (TChart.t / 4) := fun u hu => by
    rw [Metric.mem_ball]; linarith [dist_triangle u a_exit b_src, Metric.mem_closedBall.mp hu, hδout_src, hPos']
  have hR_lt_bd : R_out < 1 + bd TChart.t := by linarith [hRlt, hRbd, hTChart.2.2.2.2.1]
  have hRout_box : R_out < 1 + d_box / 2 := hR_lt_bd.trans_le (by dsimp only [bd]; linarith [min_le_left (d_box / 2) (Est.ε₀ / 2)])
  have hRout_eps : R_out < 1 + Est.ε₀ / 2 := hR_lt_bd.trans_le (by dsimp only [bd]; linarith [min_le_right (d_box / 2) (Est.ε₀ / 2)])
  have hFixedSub : cdx25B2_seamFixedObs J.D.B t.1 Sph ⊆ cdx25B2_seamFixedObs J.D.B t.1 Sph_0 :=
    union_subset_union Subset.rfl hRange_sub
  -- 5. Build shell-side exit `E_exit` clearing `Sph`, `A_base`, and `F_base '' childBAnnProdBox a_s d_box (1 + d_box)`:
  let F_ex := cdxUltra25_widePlanTEnd J.D.W.old p (J.D.GN.glued p).sgnV1
  let Z_exAvoid : Set M := Set.range Sph.D_sph.disc.framing ∪ A_base.F '' cdx25B_annulus ∪
    F_base '' childBAnnProdBox a_s d_box (1 + d_box)
  have hZexAvoid_cl : IsClosed Z_exAvoid :=
    (((isCompact_range Sph.D_sph.disc.framing.continuous).isClosed).union
      (cdx25B_regular_annulus_compact A_base).isClosed).union
      (((isCompact_closedBall a_s d_box).prod (isCompact_closedBall (0 : Euc 2) (1 + d_box)) |>.image
        euc2ProdToEuc4CLM.continuous).image_of_continuousOn
          (hU_cd.continuousOn.mono (hBox_sub_fix.trans hBoxFix_U))).isClosed
  have hSeam_eq (q : attachingRegion) : F_ex (torusBasisBMap q) = ((J.D.B.branch x).bB j).map q := by
    rw [(J.D.B.branch x).hbB_eq j q]
    exact ((J.D.GN.glued p).hbasisB_eq (J.D.B.branch x).hρx0
      (((J.D.B.branch x).hρx_le j).trans (J.D.GN.hρcap_le_max p)) q).symm
  have hSeam_in_body : Set.range (F_ex ∘ torusBasisBMap) ⊆ ⋃ y, (J.D.B.branch y).bodyEnv := by
    rintro _ ⟨q, rfl⟩
    change F_ex (torusBasisBMap q) ∈ _
    rw [hSeam_eq]
    have h1 := cdx25B_wide_seam_in_body J.D.B x j ⟨q, rfl⟩
    exact h1.1
  have hSeam_clear_Zex : Disjoint (Set.range (F_ex ∘ torusBasisBMap)) Z_exAvoid := by
    have h1 : Disjoint (⋃ y, (J.D.B.branch y).bodyEnv) (Set.range Sph.D_sph.disc.framing) :=
      Sph.hFraming_disj_body.symm
    have h2 : Disjoint (⋃ y, (J.D.B.branch y).bodyEnv) (A_base.F '' cdx25B_annulus) :=
      ((hAraw_car.mono_left hAcl).mono_right (by
        unfold cdxUltra25_directChildCarrierObs
        exact subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))).symm
    have h3 : Disjoint (⋃ y, (J.D.B.branch y).bodyEnv) (F_base '' childBAnnProdBox a_s d_box (1 + d_box)) :=
      ((hBoxFix_clear.mono_left (Set.image_mono hBox_sub_fix)).mono_right (by
        unfold cdx25B2_seamFixedObs cdx25B_carrierFixedObs
        exact subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left)))))))).symm
    exact ((h1.union_right h2).union_right h3).mono_left hSeam_in_body
  obtain ⟨d0, hd0, hd0_le, _, _, _, _, _, _, _, hOpen0, hExact0, hSmall0⟩ := cdx25B_wide_regular_exit J.D.B x j
  obtain ⟨d1, hd1, _, hAvoid1⟩ := cdxUltra25_wide_framed_exit_shrink_closed F_ex
    (J.D.W.regular p (J.D.GN.glued p).sgnV1).1.continuousOn Z_exAvoid hZexAvoid_cl hSeam_clear_Zex
  have hp_par := J.D.W.old.hp_params p
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  have hτm0 : 0 < τ_m := (sub25ChildAGlue_tauMin_bounds Sel (Sel.partner p.1 p.2).1).1
  let d_ex : ℝ := min (min d0 d1) (μ / (4 * J.D.W.old.ε_t0 p))
  have hdex0 : 0 < d_ex := lt_min (lt_min hd0 hd1) (div_pos hμ0 (mul_pos (by norm_num) hp_par.hεt0_pos))
  have hdex_le0 : d_ex ≤ d0 := (min_le_left _ _).trans (min_le_left _ _)
  have hdex_le1 : d_ex ≤ d1 := (min_le_left _ _).trans (min_le_right _ _)
  have hdex_le : d_ex ≤ 1 / 16 := hdex_le0.trans hd0_le
  have hdex_mu : d_ex * J.D.W.old.ε_t0 p ≤ μ / 4 := by
    have h := min_le_right (min d0 d1) (μ / (4 * J.D.W.old.ε_t0 p))
    have hmul := mul_le_mul_of_nonneg_right h hp_par.hεt0_pos.le
    have hne : J.D.W.old.ε_t0 p ≠ 0 := hp_par.hεt0_pos.ne'
    have hcancel : μ / (4 * J.D.W.old.ε_t0 p) * J.D.W.old.ε_t0 p = μ / 4 := by field_simp [hne]
    linarith
  obtain ⟨hMono, hMonoOpen⟩ := cdx25B_exit_image_mono hd0 hd0_le hdex0 hdex_le0
  have hSub_ex : (F_ex ∘ cdxUltra25_meridianExitAnnulusModel d_ex) '' cdx25B_annulus ⊆
      (F_ex ∘ cdxUltra25_meridianExitAnnulusModel d0) '' cdx25B_annulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, hEq⟩ := hMono ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_ex hEq⟩
  have hSub_exOpen : (F_ex ∘ cdxUltra25_meridianExitAnnulusModel d_ex) '' cdx25B_openAnnulus ⊆
      (F_ex ∘ cdxUltra25_meridianExitAnnulusModel d0) '' cdx25B_openAnnulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, hEq⟩ := hMonoOpen ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_ex hEq⟩
  have hClear_Zex : Disjoint ((F_ex ∘ cdxUltra25_meridianExitAnnulusModel d_ex) '' cdx25B_annulus) Z_exAvoid := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hmem
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hdex0 hdex_le z hz
    obtain ⟨v, _, hv⟩ := cdxUltra25_direct_exit_rescale hd1 hdex0 hdex_le1 u
    exact hAvoid1 v (by change F_ex (cdxUltra25_meridianExitAnnulusModel d_ex z) ∈ Z_exAvoid at hmem; rwa [← hv, ← hu])
  obtain ⟨hUex, hSubEx, hcdEx, hbijEx, hinjEx, hOutEx, hInEx, _, _, _, _⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus J.D.GN J.D.B x j hdex0 hdex_le
  let E_raw : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom, F := F_ex ∘ cdxUltra25_meridianExitAnnulusModel d_ex
    hU := hUex, hSub := hSubEx, hcd := hcdEx, hbij := hbijEx, hinj := hinjEx.mono hSubEx }
  let σ_ex : ℝ := min 1 (min (τ_m / 16) (min (τ_m / (32 * J.D.W.old.ε_t1 p)) (Real.sqrt d_ex)))
  have hσex0 : 0 < σ_ex :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (div_pos hτm0 (mul_pos (by norm_num) hp_par.hεt1_pos))
      (Real.sqrt_pos.mpr hdex0)))
  have hσex_le : σ_ex ≤ 1 := min_le_left _ _
  have hσex_tau : σ_ex / 8 ≤ τ_m / 64 := by
    have := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hσex_et1 : J.D.W.old.ε_t1 p * (1 + d_ex) * (σ_ex / 8) ≤ τ_m / 64 := by
    have hle : σ_ex ≤ τ_m / (32 * J.D.W.old.ε_t1 p) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : J.D.W.old.ε_t1 p * σ_ex ≤ τ_m / 32 := by
      have hmul := mul_le_mul_of_nonneg_left hle hp_par.hεt1_pos.le
      have hne : J.D.W.old.ε_t1 p ≠ 0 := hp_par.hεt1_pos.ne'
      have hcancel : J.D.W.old.ε_t1 p * (τ_m / (32 * J.D.W.old.ε_t1 p)) = τ_m / 32 := by field_simp [hne]
      linarith
    have h2 : (1 + d_ex) ≤ 2 := by linarith
    nlinarith [hp_par.hεt1_pos, hσex0, h1, h2]
  have hσex_sq : σ_ex ^ 2 ≤ d_ex := by
    have hle : σ_ex ≤ Real.sqrt d_ex := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc σ_ex ^ 2 ≤ (Real.sqrt d_ex) ^ 2 := by nlinarith [hσex0, hle]
      _ = d_ex := Real.sq_sqrt hdex0.le
  obtain ⟨E_exit, hEfull, hEopen, hEout', hEin'⟩ := cdxUltra25_relative_regularMeridianThin E_raw hσex0 hσex_le
  have hEexit_in (q : attachingRegion) : E_exit.F (handleToEuc4 q.1) =
      F_ex (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ_ex • q.1.2.1) 0) torusAntiE0) q.1.1.1
        ((1 + d_ex) • rotAngle2D ((1 / 8 : ℝ) * (σ_ex • q.1.2.1) 1) torusAntiE0)) := by
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ_ex • q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hσex0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσex_le).trans (mem_closedBall_zero_iff.mp q.1.2.2))⟩), q.2⟩
    rw [hEin']; change (F_ex ∘ cdxUltra25_meridianExitAnnulusModel d_ex) (handleToEuc4 q'.1) = _
    rw [Function.comp_apply, hInEx q']; rfl
  exact ⟨{
    Sph := Sph
    hSph_torCor := (Sph_big'.hFraming_disj_body.mono_right subset_union_right)
    U_nat := U_nat, hU_open := hU_open
    hU_ret := by change cdx25B_nativeRetProduct t.1 (1 + 2 * Sph_big'.ε_punc) ⊆ U_nat; rw [hε_eq]; exact hU_ret
    hU_cd := hU_cd, hU_bij := hU_bij, hU_inj := hU_inj
    Wtr := Wtr, Ttr := Ttr, hWtr_open := hWtr_open, hWtr_disc := hWtr_disc, hTtr_cd := hTtr_cd
    hTtr_bij := hTtr_bij, hTtr_inj := hTtr_inj, hTtr_compat := hTtr_compat, hTtr_seam := hTtr_seam
    hTtr_jac := hTtr_jac, Est := Est
    δ_u := δ_u, ε_u := ε_u, c_Au := c_Au, c_out := c_out, M_Tu := M_Tu
    hδu0 := hδu0, hδu_le := hδu_le, hεu0 := hεu0, hεu_le := hεu_le, hcAu0 := hcAu0, hcout0 := hcout0
    hMTu1 := hMTu1, hBox_u_Wtr := hBox_u_Wtr, hBd_u := hBd_u, hLip_u := hLip_u, hAT_low_u := hAT_low_u
    hOut_u := hOut_u
    δ_near := δ_near, ε_near := ε_near, hδnear0 := hδnear0
    hδnear_le_u := hδnear_in.trans hδin_u
    hδnear_le_est := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    hδnear_le_cA := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    hδnear_lt_two := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hα_gt2))
    hεnear0 := hεnear0, hεnear_le_u := hεnear_in.trans hεin_u, hεnear_le_est := min_le_right _ _
    hInward_ret := fun q v hq hv1 hv2 => hInward q v (hq.trans hδnear_in) hv1 (hv2.trans (by linarith))
    hSeamBox_Vinj := hSeamBox_Vinj
    d_box := d_box, hdbox0 := hdbox0, hdbox_cone := hdbox_cone
    hBox_U := hBox_sub_fix.trans hBoxFix_U
    hBox_Room := (Set.image_mono hBox_sub_fix).trans hBoxFix_Room
    hBox_fixed := (hBoxFix_clear.mono_left (Set.image_mono hBox_sub_fix)).mono_right hFixedSub
    hBox_torCor := hBox_extra.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))
    hBox_otherTor := fun m hm => hBox_extra.mono_right
      ((Set.subset_iUnion (fun l : {l : Fin (S1.C t.1).g // l ≠ t.2.1} => (S1.t t.1).torusMap l.1 '' modelPuncturedTorus4D)
        ⟨m, hm⟩).trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
    hBox_ownAway := hBox_extra.mono_right (subset_union_right.trans subset_union_left)
    hBox_Moff := hBox_extra.mono_right subset_union_right
    src := TChart.t, a_exit := a_exit, δ_out := δ_out, R_out := R_out, A_base := A_base
    hsrc0 := hsrc0, hsrc_box := hTChart.2.2.1, hδout0 := hδout0, hRout1 := hRout1
    hRout_box := hRout_box, hRout_eps := hRout_eps, hExitBall := hExitBall
    hAbase_in := fun q => (hAin' q).trans (hAraw_in q), hAbase_out := hAout'
    hAbase_open_above := hAop.trans hAraw_open, hAbase_cl_above := hAcl.trans hAraw_cl
    hAbase_room := hAcl.trans hAraw_room, hAbase_car := hAraw_car.mono_left hAcl
    hAbase_torCor := hAraw_torCor.mono_left hAcl, hAbase_exact := hAraw_exact.mono_left hAcl
    hAbase_sph := hAraw_sph.mono_left hAcl, hAbase_small := hAraw_small.mono hAcl
    hRoom_meet_cball := hMeet
    d_ex := d_ex, σ_ex := σ_ex, E_exit := E_exit, hdex0 := hdex0, hdex_le := hdex_le, hdex_mu := hdex_mu
    hσex0 := hσex0, hσex_le := hσex_le, hσex_tau := hσex_tau, hσex_et1 := hσex_et1, hσex_sq := hσex_sq
    hEexit_out := fun q => (hEout' q).trans (hOutEx q), hEexit_in := hEexit_in
    hEexit_sub_model := hEfull
    hEexit_open_car := (hOpen0.mono_left hSub_exOpen).mono_left hEopen
    hEexit_exact := (hExact0.mono_left hSub_ex).mono_left hEfull
    hEexit_sph := (hClear_Zex.mono_right (subset_union_left.trans subset_union_left)).mono_left hEfull
    hEexit_Abase := (hClear_Zex.mono_right (subset_union_right.trans subset_union_left)).mono_left hEfull
    hEexit_box := (hClear_Zex.mono_right subset_union_right).mono_left hEfull
    hEexit_small := (hSmall0.mono hSub_ex).mono hEfull }⟩

end JointEndpoints

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_joint_endpoint_data

end Poincare4DModern.Core
