import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_46_FullFrameAnnulusFlip4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_53A_StrictBaseExitAvoiding4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_53B1_SeamPrepAndBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_53B2A_ClearanceHelpers4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_81_BaseOuterThinning4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_82_ThreePieceIncomingJoin4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_91_RegularExitCoreEntry4D

/-! Per-puncture ChildB closure on the SAME jointly reserved wide Case-A body `D`
(`Cdx25B2_53B2_SameBodyChildBPerPuncture4D`):
combines `53B1` (`Cdx25B2PerPuncturePrep`), `53A` (`A_base`, `E_exit'`), `51C` (`T_tor_euc`),
`52C2` (`Φ`), `Cdx25B_81` (base outer thinning), `46` (normal flip), `Cdx25B_82` (3-piece join),
and `Cdx25B_91` to prove `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)` for EVERY `(x, j)`! -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Pointwise

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- **Same-Body ChildB Per-Puncture Theorem (`cdx25B2_sameBody_childB_per_puncture`)**:
for EVERY `(x, j)` on the jointly reserved selected wide Case-A body `D`, constructs the full
meridian core-and-entry cap `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`. -/
theorem cdx25B2_sameBody_childB_per_puncture
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (hJ : Cdx25B2JointCorridorProp D Room)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  classical
  let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τm := sub25ChildAGlue_tauMin Sel y
  let μ := D.W.old.ε_min_tor t
  let sgn := (D.GN.glued p).sgnV1
  let c_sgn := cdx25B2_shellSgn sgn
  let hp := D.W.old.hp_params p
  let F_base := (S1.B.base t.1).F (S1.ρ t.1)
  let F_tor := (S1.t t.1).torusMap t.2.1
  let F_end := cdxUltra25_widePlanTEnd D.W.old p sgn
  let z_s := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
  let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
  have hδj0 : 0 < (S1.δ t.1).1 t.2.1 := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
  have hzs1 : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  have hμ0 : 0 < μ := D.W.old.hεmin_pos t
  have hμ_le_es : μ ≤ D.W.old.ε_s p - D.W.old.ε_t0 p := D.W.old.hεmin_le p
  have hτ_hi : D.W.old.τ_star p ≤ 1 / 16 := (le_abs_self _).trans hp.hτ_abs
  have hφ_le : |D.W.old.φ_star p| ≤ 1 / 16 := hp.hφ_abs
  obtain ⟨hτm0, hτm_le, hτ_lo, hεt1, _, _, _, hLv_Rm, hLh_Rm, hLf_Rm,
      hLv_Vinj, hLh_Vinj, hLf_Vinj, hLh_body, hLf_body, hLv_sub_body,
      hLv_fix, hLh_fix, hLf_fix, hLv_st, hLh_st, _, _, _, _, hWideV⟩ := hJ.2.2.2 p
  -- Step 1: Pre-bridge geometric preparation (`53B1`), `Q₂`, and seam-bridge constants (`52C2`)
  obtain ⟨prep⟩ := cdx25B2_build_perPuncture_prep hFull probe hClear D Room hJ x j
  let L_q₂ : ℝ := min (μ / 64) (1 / 64)
  have hLq2_0 : 0 < L_q₂ := lt_min (by positivity) (by norm_num)
  obtain ⟨Q₂⟩ := cdx25B2_exists_quarterTurnData hLq2_0
  obtain ⟨ell, e_cap, hell0, hell_8, hell_MT, hecap0, hcc0, hBridge⟩ :=
    cdx25B2_seamBridge_euc4_cone prep.T_seam prep.hW_open a z_s.1 hzs1 prep.hT_cd prep.hT_inj
      prep.Est prep.hκ0 prep.hκ_ge prep.hTay prep.hdbox0 (cdx25B2_corner1_Lend c_sgn)
      (cdx25B2_corner1_Lend_norm (cdx25B2_shellSgn_abs sgn))
      (cdx25B2_corner1_Lend_bij (cdx25B2_shellSgn_abs sgn))
  have hMT0 : 0 < prep.Est.M_T := by linarith [prep.Est.hM]
  let C_in1 : ℝ := 2 * prep.Est.M_T + 16 * prep.Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1
  let C_in2 : ℝ := 2 * prep.Est.M_T + 32 * prep.Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1
  have hCin1_0 : 0 < C_in1 := by positivity
  have hCin2_0 : 0 < C_in2 := by positivity
  let e_master : ℝ := min e_cap (min (min prep.e_foot prep.e_sph) (min (min (μ / 128) (1 / 128))
    (min (prep.Est.δ₀ / (5 * ell)) (min (prep.Est.ε₀ / 2) (min (1 / (32 * prep.Est.M_T))
      (min (prep.κ_sec / (8 * C_in1)) (min (prep.κ_sec * ell / (4 * C_in2)) (2 * prep.Est.δ₀ / ell))))))))
  have hem0 : 0 < e_master := lt_min hecap0 (lt_min (lt_min prep.hefoot0 prep.hesph0)
    (lt_min (lt_min (by positivity) (by norm_num)) (lt_min (div_pos prep.Est.hδ (by positivity))
      (lt_min (half_pos prep.Est.hε) (lt_min (by positivity)
        (lt_min (div_pos prep.hκ0 (by positivity))
          (lt_min (div_pos (mul_pos prep.hκ0 hell0) (by positivity))
            (div_pos (by linarith [prep.Est.hδ]) hell0))))))))
  -- Step 2: Strict-base radial exit `A_base` (`53A`) + outer thinning (`Cdx25B_81`)
  obtain ⟨Sph', t_src, a_exit, δ_out, R_out, A_base0, hSph'_sub, ht0, ht_box, hδout0, hRout1, hRout_bud,
      ha_dist, hAb0_in, hAb0_out, hAb0_open, hAb0_cl, hAb0_Rm, hRm_meet, hAb0_Zcor, hAb0_Car, hAb0_Ex,
      hAb0_Sph, hAb0_small⟩ :=
    cdx25B2_strict_radial_exit_base_annulus D.B hFull probe hClear.1 x j prep.hZcor_cl (prep.hZcor_ret t.1)
      prep.Sph_big z_s (T := prep.d_box / 4) (g_ratio := 1 / 16) (div_pos prep.hdbox0 (by norm_num))
      (by norm_num) (fun _ => 10 * e_master) (fun _ _ => by positivity) (hJ.1 t) (hJ.2.1 t) (hJ.2.2.1 t)
      prep.hUnat_open prep.hUnat_sub prep.hUnat_cd prep.hUnat_bij
  let e : ℝ := (R_out - 1) / 10
  have he0 : 0 < e := by dsimp [e]; linarith
  have he_m : e ≤ e_master := by dsimp [e]; linarith
  have hRout_eq : R_out = 1 + 10 * e := by dsimp [e]; ring
  have he_ecap : e ≤ e_cap := he_m.trans (min_le_left _ _)
  have he_fs : e ≤ min prep.e_foot prep.e_sph := he_m.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_μ128 : e ≤ min (μ / 128) (1 / 128) :=
    he_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_δ5 : 5 * ell * e ≤ prep.Est.δ₀ := by
    have h1 : e ≤ prep.Est.δ₀ / (5 * ell) :=
      he_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have := (le_div_iff₀ (show 0 < 5 * ell by positivity)).mp h1; linarith
  have he_ε2 : 2 * e ≤ prep.Est.ε₀ := by
    have h1 : e ≤ prep.Est.ε₀ / 2 :=
      he_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    linarith
  have he_32MT : e ≤ 1 / (32 * prep.Est.M_T) :=
    he_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have he_Cin1 : C_in1 * (2 * e) ≤ prep.κ_sec / 4 := by
    have h1 : e ≤ prep.κ_sec / (8 * C_in1) :=
      he_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
    have := (le_div_iff₀ (show 0 < 8 * C_in1 by positivity)).mp h1; linarith
  have he_Cin2 : C_in2 * (4 * e ^ 2) ≤ (prep.κ_sec / 4) * (4 * ell * e) := by
    have h1 : e ≤ prep.κ_sec * ell / (4 * C_in2) :=
      he_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))))))
    have h2 : C_in2 * e ≤ prep.κ_sec * ell / 4 := by
      have := (le_div_iff₀ (show 0 < 4 * C_in2 by positivity)).mp h1; linarith
    nlinarith [he0]
  have he_δ2 : ell * e / 4 ≤ prep.Est.δ₀ / 2 := by
    have h1 : e ≤ 2 * prep.Est.δ₀ / ell :=
      he_m.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))))))
    have := (le_div_iff₀ hell0).mp h1; linarith
  let s_thin : ℝ := min 1 ((t_src / 16) / δ_out)
  have hsthin0 : 0 < s_thin := lt_min one_pos (by positivity)
  have hsthin1 : s_thin ≤ 1 := min_le_left _ _
  obtain ⟨A_base, hAb_sub, hAb_open_sub, hAb_out_raw, hAb_in_raw⟩ :=
    cdx25B_relative_regularBaseOuterThin A_base0 hsthin0 hsthin1
  let δ_out' : ℝ := s_thin * δ_out
  have hδout'0 : 0 < δ_out' := mul_pos hsthin0 hδout0
  have hδout'_le : δ_out' ≤ t_src / 16 := by
    have h1 : s_thin ≤ (t_src / 16) / δ_out := min_le_right _ _
    have := (le_div_iff₀ hδout0).mp h1; dsimp [δ_out']; linarith
  have hAb_out (q : attachingRegion) :
      A_base.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        F_base (euc2ProdToEuc4 (a_exit + δ_out' • q.1.2.1, R_out • q.1.1.1)) := by
    have hq_norm : ‖s_thin • q.1.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hsthin0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hsthin1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    let q' : attachingRegion := ⟨(q.1.1, ⟨s_thin • q.1.2.1, mem_closedBall_zero_iff.mpr hq_norm⟩), q.2⟩
    have hEq := (hAb_out_raw q).trans (hAb0_out q')
    simpa [q', δ_out', smul_smul, mul_comm] using hEq
  -- Step 3: `d_vinj` (ensuring exit preimages land in `D.V.V_inj t`) and thinned exit factory (`53A`)
  obtain ⟨a_vi, havi0, havi_mem⟩ :=
    cdx25B2_widePinchedA_exit_Vinj_margin hp sgn (D.V.hVinj_open t) (hWideV sgn)
  let Box_nat : Set Euc4 := euc2ProdToEuc4 ''
    (Metric.closedBall a prep.d_box ×ˢ Metric.closedBall (0 : Euc 2) (1 + prep.d_box))
  have hBox_cpt : IsCompact (F_base '' Box_nat) :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (prep.hUnat_cd.continuousOn.mono prep.hBox_sub_Unat)
  let K_avoid : Set M := A_base.F '' cdx25B_annulus ∪ F_base '' Box_nat
  have hKavoid_cl : IsClosed K_avoid :=
    (cdx25B_regular_annulus_compact A_base).isClosed.union hBox_cpt.isClosed
  have hKavoid_disj : Disjoint (Set.range ((D.B.branch x).bB j).map) K_avoid := by
    have hbB_body : Set.range ((D.B.branch x).bB j).map ⊆ ⋃ u, (D.B.branch u).bodyEnv :=
      fun _ h => mem_iUnion.mpr ⟨x, cdx25B_wide_seam_in_body D.B x j h⟩
    have h1 : Disjoint (Set.range ((D.B.branch x).bB j).map) (A_base.F '' cdx25B_annulus) :=
      (hAb0_Car.mono_left hAb_sub).symm.mono_left
        (hbB_body.trans (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans subset_union_left))))
    have h2 : Disjoint (Set.range ((D.B.branch x).bB j).map) (F_base '' Box_nat) :=
      (prep.hBox_fixed.mono_right (subset_union_left.trans subset_union_left)).symm.mono_left
        (hbB_body.trans fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
    exact h1.union_right h2
  let d_cap : ℝ := min a_vi ((D.W.old.ε_s p - D.W.old.ε_t0 p - μ / 2) / (4 * D.W.old.ε_t0 p))
  have hdcap0 : 0 < d_cap := lt_min havi0 (div_pos (by linarith) (by linarith [hp.hεt0_pos]))
  obtain ⟨d', hd'0, hd'_le, hExitFac⟩ :=
    cdx25B2_thinned_sphereClear_exit D.B x j Sph' hKavoid_cl hKavoid_disj hdcap0
  have hd'_vi : d' ≤ a_vi := (hd'_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hd'_es : d' ≤ min (1 / 16) ((D.W.old.ε_s p - D.W.old.ε_t0 p - μ / 2) / (4 * D.W.old.ε_t0 p)) :=
    le_min (hd'_le.trans (min_le_left _ _)) ((hd'_le.trans (min_le_right _ _)).trans (min_le_right _ _))
  -- Step 4: Build `T_tor_euc` (`51C`), `Φ` (`52C2`), and `E_exit'` (`53A`)
  obtain ⟨δ_tor_cap, hδtc0, hBridge2⟩ :=
    hBridge ht0 ht_box.le ha_dist hδout'0 hδout'_le he0 he_ecap hRout_eq
      (r_end := 1 + 2 * e) (qdist := ell * e) (by linarith) le_rfl (by nlinarith) (by nlinarith)
  obtain ⟨δ_far, σ', T_tor_euc, hδf0, hδf_tc, hδf_elle, hσ'0, hσ'1, hTtor_in, hTtor_out, hTtor_reg, hTtor_disj⟩ :=
    cdx25B2_torus_full_corridor_euc4 hp sgn hτm0 hτm_le hτ_lo hτ_hi hφ_le hεt1 hμ0 hμ_le_es
      Q₂ le_rfl hell0 hell_8 he0 he_μ128 hδtc0 prep.hδsec0 prep.hδsec_le hd'0 hd'_es one_pos le_rfl
  obtain ⟨flipW, Φ, hΦ_in, hΦ_out, hΦ_box, hΦ_sepR1⟩ := hBridge2 hδf0 hδf_tc
  obtain ⟨E_exit', hE_in, hE_out, hE_dom, hE_Kavoid, hE_Car, hE_Ex, hE_Sph, hE_small⟩ :=
    hExitFac hσ'0 hσ'1
  -- Step 5: Push `Φ → C_seam` (on `U_nat`), `T_tor_euc → T_tor` (on `D.V.V_inj t`), flip `A_base → A_base_flip`
  have hΦ_sub_Box : Φ.F '' cdx25B_annulus ⊆ Box_nat := by
    rintro _ ⟨z, hz, rfl⟩
    have hB := hΦ_box z hz
    refine ⟨euc4ToEuc2Prod (Φ.F z), ⟨?_, ?_⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    · rw [mem_closedBall, dist_eq_norm]; exact hB.1.le
    · exact mem_closedBall_zero_iff.mpr hB.2.2.2.1.le
  let C_seam : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular Φ prep.hUnat_open prep.hUnat_cd prep.hUnat_bij prep.hUnat_inj
      (hΦ_sub_Box.trans prep.hBox_sub_Unat)
  let b' : ℝ := 1 + D.W.old.ε_s p - D.W.old.ε_t0 p * (1 + d' / 2)
  have hb'_lo : 1 + μ / 4 ≤ b' := by
    have h1 := (le_div_iff₀ (show 0 < 4 * D.W.old.ε_t0 p by linarith [hp.hεt0_pos])).mp
      (hd'_es.trans (min_le_right _ _))
    dsimp [b']; nlinarith [hp.hεt0_pos]
  have hb'_hi : b' < 1 + D.W.old.ε_s p - D.W.old.ε_t0 p := by dsimp [b']; nlinarith [hp.hεt0_pos]
  have hLfar_sub : cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e) (1 + μ / 4) ⊆
      cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) := by
    intro w hw
    obtain ⟨α, ψ, v, c1, c2, c3, c4, c5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hw
    exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, c1, c2, c3, by linarith, c5, rfl⟩
  have hTtor_Vinj : T_tor_euc.F '' cdx25B_annulus ⊆ D.V.V_inj t := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hTtor_reg z hz with ⟨α, ψ, v, _, hv2, hF, h1 | ⟨ha1, ha2, hp1⟩ | ⟨ha1, ha2, hp1⟩⟩ | hF | hH | hV
    · rw [hF]; exact (prep.hReg12_margin he0 he_fs hell0 hell_8 hv2 (Or.inl h1)).1
    · rw [hF]; exact (prep.hReg12_margin he0 he_fs hell0 hell_8 hv2
        (Or.inr ⟨by linarith [cdx25B2_sin_seamAlpha_gt_eighth.2.2.1, prep.hδsec_le],
          by linarith [mul_pos hell0 he0], hp1.trans (hδf_elle.trans (by nlinarith))⟩)).1
    · rw [hF]; exact prep.hR3_Vinj (cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ha1, ha2, hp1, by linarith,
        by linarith [he_fs.trans (min_le_left _ _)], by simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩)
    · exact hLf_Vinj (hLfar_sub hF)
    · exact hLh_Vinj hH
    · refine hLv_Vinj ?_
      rcases hV with ⟨w, ⟨α, ψ, v, c1, c2, c3, c4, rfl⟩, rfl⟩
      exact ⟨_, ⟨α, ψ, v, c1, c2, c3, c4.trans hb'_hi.le, rfl⟩, rfl⟩
  let T_tor : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular T_tor_euc (D.V.hVinj_open t)
      (((S1.t t.1).htor_cd t.2.1).mono (D.V.hVinj_dom t))
      (fun q hq => (S1.t t.1).htor_bij t.2.1 q (D.V.hVinj_dom t hq))
      (D.V.hVinj_inj t) hTtor_Vinj
  obtain ⟨A_flip, hAf_img, hAf_open, hAf_in, hAf_out⟩ := cdx25B2_regular_annulus_flip A_base flipW
  -- Step 6: Key point-level facts for Region 1 and Region 2 via `T_seam`
  have hReg1_T : ∀ {α ψ : ℝ} {v : Euc 2},
      WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) → 1 + e ≤ ‖v‖ → ‖v‖ ≤ 1 + 2 * e →
      let qv := euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)
      qv ∈ prep.W_seam ∧ prep.T_seam qv ∈ prep.U_nat ∧
      F_base (prep.T_seam qv) = F_tor (s31cMerTubeChart4D false qv) ∧
      1 < ‖(euc4ToEuc2Prod (prep.T_seam qv)).2‖ ∧ ‖(euc4ToEuc2Prod (prep.T_seam qv)).2‖ < R_out := by
    intro α ψ v hq hv1 hv2 qv
    have hq_δ : WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ prep.Est.δ₀ :=
      Metric.closedBall_subset_closedBall he_δ5 hq
    have hv_ε : v ∈ Metric.closedBall (0 : Euc 2) (1 + prep.Est.ε₀) :=
      mem_closedBall_zero_iff.mpr (by linarith)
    have hW : qv ∈ prep.W_seam := prep.Est.hBox ⟨(WithLp.toLp 2 ![α, ψ], v),
      ⟨Metric.closedBall_subset_closedBall (by linarith [prep.Est.hδ]) hq_δ,
       Metric.closedBall_subset_closedBall (by linarith [prep.Est.hε]) hv_ε⟩, rfl⟩
    have hTay2 := (prep.Est.hTaylor _ hq_δ v hv_ε).2.2.2
    have hqn : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ≤ 5 * ell * e := by simpa [mem_closedBall, dist_eq_norm] using hq
    have hmax : max (0 : ℝ) (‖v‖ - 1) ≤ 2 * e := max_le (by linarith) (by linarith)
    have hdiff : ‖euc4SndCLM (prep.T_seam qv) - v‖ < e / 2 := by
      have h1 : 2 * prep.Est.M_T * (5 * ell * e) ≤ (10 / 128 : ℝ) * e := by
        have := mul_le_mul_of_nonneg_left hell_MT (show 0 ≤ 10 * prep.Est.M_T * e by positivity)
        have hEq : 10 * prep.Est.M_T * e * (1 / (128 * prep.Est.M_T)) = (10 / 128 : ℝ) * e := by
          field_simp [hMT0.ne']
        nlinarith
      have h2 : 2 * prep.Est.M_T * (max (0 : ℝ) (‖v‖ - 1)) ^ 2 ≤ (8 / 32 : ℝ) * e := by
        have hsq : (max (0 : ℝ) (‖v‖ - 1)) ^ 2 ≤ 4 * e ^ 2 := by
          nlinarith [le_max_left (0 : ℝ) (‖v‖ - 1), hmax]
        have := mul_le_mul_of_nonneg_left he_32MT (show 0 ≤ 8 * prep.Est.M_T * e by positivity)
        have hEq : 8 * prep.Est.M_T * e * (1 / (32 * prep.Est.M_T)) = (8 / 32 : ℝ) * e := by
          field_simp [hMT0.ne']
        nlinarith
      have : ‖euc4SndCLM (prep.T_seam qv) - v‖ ≤ (10 / 128 : ℝ) * e + (8 / 32 : ℝ) * e := by nlinarith
      linarith
    have htri1 := norm_sub_norm_le v (euc4SndCLM (prep.T_seam qv))
    rw [norm_sub_rev] at htri1
    have htri2 := norm_sub_norm_le (euc4SndCLM (prep.T_seam qv)) v
    exact ⟨hW, (prep.hCompat qv hW).1, (prep.hCompat qv hW).2, by linarith, by linarith⟩
  have hReg2_T : ∀ {α ψ : ℝ} {v : Euc 2},
      s31cMerTubeSeamAlpha - prep.δ_sec ≤ α → α ≤ s31cMerTubeSeamAlpha - 4 * ell * e →
      |ψ| ≤ δ_far → ‖v‖ ≤ 1 + 2 * e →
      let qv := euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)
      qv ∈ prep.W_seam ∧ prep.T_seam qv ∈ prep.U_nat ∧
      F_base (prep.T_seam qv) = F_tor (s31cMerTubeChart4D false qv) ∧
      inner ℝ (euc4FstCLM (prep.T_seam qv) - a) z_s.1 < 0 ∧
      ‖euc4FstCLM (prep.T_seam qv) - (S1.C t.1).u t.2.1‖ < (S1.δ t.1).1 t.2.1 := by
    intro α ψ v ha1 ha2 hψ hv2 qv
    have hIn := cdx25B2_inward_sector_clear_retBase prep.T_seam ((S1.C t.1).u t.2.1) z_s.1 hδj0 hzs1
      prep.Est prep.hκ0 prep.hTay prep.hκ_ge (by positivity : 0 < 4 * ell * e) hδf0.le he0.le
      (by linarith [prep.hδsec_Est, hδf_elle]) he_ε2 (by linarith [hδf_elle]) prep.hδsec_small
      he_Cin1 he_Cin2 ha1 ha2 hψ hv2
    have hq_δ : WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ prep.Est.δ₀ := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [p₀, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
          Real.norm_eq_abs, sq_abs]
      have hα_abs : |α - s31cMerTubeSeamAlpha| ≤ prep.δ_sec := abs_le.mpr ⟨by linarith, by linarith [mul_pos hell0 he0]⟩
      have hle : ‖WithLp.toLp 2 ![α, ψ] - p₀‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
        nlinarith [hsq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ,
          norm_nonneg (WithLp.toLp 2 ![α, ψ] - p₀), abs_nonneg (α - s31cMerTubeSeamAlpha), abs_nonneg ψ]
      linarith [prep.hδsec_Est, hδf_elle]
    have hW : qv ∈ prep.W_seam := prep.Est.hBox ⟨(WithLp.toLp 2 ![α, ψ], v),
      ⟨Metric.closedBall_subset_closedBall (by linarith [prep.Est.hδ]) hq_δ,
       mem_closedBall_zero_iff.mpr (by linarith [prep.Est.hε])⟩, rfl⟩
    exact ⟨hW, (prep.hCompat qv hW).1, (prep.hCompat qv hW).2, hIn.1, hIn.2⟩
  -- Step 7: Verify obstacles, room containment, and all 3 pairwise separations for `Cdx25B_82`
  let Room_big : Set M := Room t ∪ (Qv.Q.cornerChart t.1).chart.imgBall
  have hRoomBig_open : IsOpen Room_big := (hJ.1 t).union (Qv.Q.cornerChart t.1).chart.open_imgBall
  have hRoomBig_small : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) Room_big :=
    cdx25B_two_native_segments_small η_fill (hJ.2.2.1 t) (s31c_sub25_cball_props Qv sep t.1).1 hRm_meet
  let Z_car := cdxUltra25_directChildCarrierObs D.B x
  let K_ex := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Z_all := Z_car ∪ K_ex
  have hZall_cl : IsClosed Z_all :=
    (cdxUltra25_directChildCarrierObs_isClosed D.B x).union (cdx25B2_Kex_isClosed sep)
  have hCseam_sub_Box : C_seam.F '' cdx25B_annulus ⊆ F_base '' Box_nat :=
    (Set.image_comp F_base Φ.F _).symm ▸ Set.image_mono hΦ_sub_Box
  -- `C_seam` clears `Z_all`, `Set.range Sph'`, and `E_exit'`:
  have hCseam_ret_disj : Disjoint (C_seam.F '' cdx25B_annulus) (S1.B.swarmRetainedBase S1.ρ t.1) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hRet
    obtain ⟨ph, hphU, hEq, hle, _⟩ := cdx25B2_retBase_elim_Unat (by linarith [prep.Sph_big.hε_pos]) prep.hUnat_sub hRet
    have h1 := prep.hUnat_inj (prep.hBox_sub_Unat (hΦ_sub_Box ⟨z, hz, rfl⟩)) hphU hEq.symm
    have hgt : 1 < ‖(euc4ToEuc2Prod (Φ.F z)).2‖ := (hΦ_box z hz).2.1
    rw [h1] at hgt; linarith
  have hCseam_stage1 : Disjoint (C_seam.F '' cdx25B_annulus) (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = t.1
    · subst l; rw [S1.stage1_thickening_eq t.1]
      refine Disjoint.union_right hCseam_ret_disj (disjoint_iUnion_right.mpr fun i => ?_)
      by_cases hi : i = t.2.1
      · subst i; rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hTor
        have hB := hΦ_box z hz
        exact prep.hBox_ownTor (Φ.F z) (hΦ_sub_Box ⟨z, hz, rfl⟩) hB.2.2.2.2.1 hB.2.2.2.2.2 hTor
      · exact (prep.hBox_fixed.mono_left hCseam_sub_Box).mono_right fun _ h =>
          Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩)
    · exact (prep.hBox_fixed.mono_left hCseam_sub_Box).mono_right fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, h⟩))))
  have hCseam_Z : Disjoint (C_seam.F '' cdx25B_annulus) Z_all :=
    cdx25B2_seamFixedObs_clear_direct_and_exact D.B t.1
      (cdx25B2_sphereV2_mono_body subset_union_left prep.Sph_big) x
      ((prep.hBox_fixed.mono_left hCseam_sub_Box).mono_right (subset_union_left.trans subset_union_left))
      hCseam_stage1
  have hCseam_Sph : Disjoint (C_seam.F '' cdx25B_annulus) (Set.range Sph'.D_sph.disc.framing) :=
    ((prep.hBox_fixed.mono_left hCseam_sub_Box).mono_right
      (subset_union_left.trans (subset_union_left.trans subset_union_right))).mono_right hSph'_sub
  -- `T_tor` clears `Z_all`, `Set.range Sph'`, stays in `Room_big`, and `T_tor '' openAnnulus` clears `E_exit'`:
  have hTtor_Rm : T_tor.F '' cdx25B_annulus ⊆ Room_big := by
    rintro _ ⟨z, hz, rfl⟩
    apply Or.inl
    rcases hTtor_reg z hz with ⟨α, ψ, v, _, hv2, hF, h1 | ⟨ha1, ha2, hp1⟩ | ⟨ha1, ha2, hp1⟩⟩ | hF | hH | hV
    · change F_tor (T_tor_euc.F z) ∈ Room t; rw [hF]
      exact (prep.hReg12_margin he0 he_fs hell0 hell_8 hv2 (Or.inl h1)).2.1
    · change F_tor (T_tor_euc.F z) ∈ Room t; rw [hF]
      exact (prep.hReg12_margin he0 he_fs hell0 hell_8 hv2
        (Or.inr ⟨by linarith [cdx25B2_sin_seamAlpha_gt_eighth.2.2.1, prep.hδsec_le],
          by linarith [mul_pos hell0 he0], hp1.trans (hδf_elle.trans (by nlinarith))⟩)).2.1
    · change F_tor (T_tor_euc.F z) ∈ Room t; rw [hF]
      exact prep.hR3_Rm ⟨_, cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ha1, ha2, hp1, by linarith,
        by linarith [he_fs.trans (min_le_left _ _)], by simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩, rfl⟩
    · exact hLf_Rm ⟨_, hLfar_sub hF, rfl⟩
    · exact hLh_Rm ⟨_, hH, rfl⟩
    · refine hLv_Rm ⟨_, ?_, rfl⟩
      rcases hV with ⟨w, ⟨α, ψ, v, c1, c2, c3, c4, rfl⟩, rfl⟩
      exact ⟨_, ⟨α, ψ, v, c1, c2, c3, c4.trans hb'_hi.le, rfl⟩, rfl⟩
  have hTtor_Sph : Disjoint (T_tor.F '' cdx25B_annulus) (Set.range Sph'.D_sph.disc.framing) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hS
    have hS0 := hSph'_sub hS
    have hZcor_sph : Disjoint (Set.range prep.Sph_big.D_sph.disc.framing) prep.Z_cor :=
      prep.Sph_big.hFraming_disj_body.mono_right subset_union_right
    rcases hTtor_reg z hz with ⟨α, ψ, v, _, hv2, hF, h1 | ⟨ha1, ha2, hp1⟩ | ⟨ha1, ha2, hp1⟩⟩ | hF | hH | hV
    · change F_tor (T_tor_euc.F z) ∈ _ at hS0; rw [hF] at hS0
      exact (prep.hReg12_margin he0 he_fs hell0 hell_8 hv2 (Or.inl h1)).2.2.2.2 hS0
    · change F_tor (T_tor_euc.F z) ∈ _ at hS0; rw [hF] at hS0
      exact (prep.hReg12_margin he0 he_fs hell0 hell_8 hv2
        (Or.inr ⟨by linarith [cdx25B2_sin_seamAlpha_gt_eighth.2.2.1, prep.hδsec_le],
          by linarith [mul_pos hell0 he0], hp1.trans (hδf_elle.trans (by nlinarith))⟩)).2.2.2.2 hS0
    · exact Set.disjoint_left.mp hZcor_sph hS0 (prep.hZcor_eq ▸ Or.inr
        ⟨_, cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ha1, ha2, hp1, by linarith,
          by linarith [he_fs.trans (min_le_left _ _)], by simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩, hF.symm⟩)
    · exact Set.disjoint_left.mp hZcor_sph hS0 (prep.hZcor_eq ▸ Or.inl (Or.inr ⟨_, hLfar_sub hF, rfl⟩))
    · exact Set.disjoint_left.mp hZcor_sph hS0 (prep.hZcor_eq ▸ Or.inl (Or.inl (Or.inr ⟨_, hH, rfl⟩)))
    · refine Set.disjoint_left.mp hZcor_sph hS0 (prep.hZcor_eq ▸ Or.inl (Or.inl (Or.inl ⟨_, ?_, rfl⟩)))
      rcases hV with ⟨w, ⟨α, ψ, v, c1, c2, c3, c4, rfl⟩, rfl⟩
      exact ⟨_, ⟨α, ψ, v, c1, c2, c3, c4.trans hb'_hi.le, rfl⟩, rfl⟩
  have hTtor_Z : Disjoint (T_tor.F '' cdx25B_annulus) Z_all := by
    have hPtClear (pt : M) (hBody : pt ∉ ⋃ u, (D.B.branch u).bodyEnv)
        (hStage : pt ∉ ⋃ l, (S1.T l).stage.toThickened.thickening)
        (hFixed : pt ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1) : pt ∉ Z_all := by
      have h := cdx25B2_fixedShellObs_clear_direct_and_exact D.B t (S := {pt})
        (Set.disjoint_singleton_left.mpr hBody) (Set.disjoint_singleton_left.mpr hStage)
        (Set.disjoint_singleton_left.mpr hFixed)
      rintro (h1 | h2)
      · exact Set.disjoint_singleton_left.mp (h.1 x) h1
      · exact Set.disjoint_singleton_left.mp h.2 h2
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hBad
    rcases hTtor_reg z hz with ⟨α, ψ, v, hv1, hv2, hF, h1 | ⟨ha1, ha2, hp1⟩ | ⟨ha1, ha2, hp1⟩⟩ | hF | hH | hV
    · have hM := prep.hReg12_margin he0 he_fs hell0 hell_8 hv2 (Or.inl h1)
      have hT1 := hReg1_T h1 hv1 hv2
      have hNotRet : F_tor (T_tor_euc.F z) ∉ S1.B.swarmRetainedBase S1.ρ t.1 := fun hRet => by
        obtain ⟨ph, hphU, hEq, hle, _⟩ := cdx25B2_retBase_elim_Unat (by linarith [prep.Sph_big.hε_pos]) prep.hUnat_sub hRet
        have hEq4 := prep.hUnat_inj hT1.2.1 hphU (hT1.2.2.1.trans ((congrArg F_tor hF.symm).trans hEq.symm))
        have hgt := hT1.2.2.2.1; rw [hEq4] at hgt; linarith
      have hNoFix : F_tor (T_tor_euc.F z) ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 := fun hf =>
        (cdx25B2_fixedShellObs_subset_noOwnBase_union_retBase t.1 t.2.1 hf).elim (by rw [hF]; exact hM.2.2.2.1) hNotRet
      exact hPtClear _ (by rw [hF]; exact hM.2.2.1)
        (cdx25B2_gt1_clear_stage1_of_fixed D.V t (hTtor_Vinj ⟨z, hz, rfl⟩)
          (hF ▸ cdx25B2_not_mem_modelPuncturedTorus_of_gt1 (by linarith) (by linarith [he_μ128.trans (min_le_right _ _)])) hNoFix)
        hNoFix hBad
    · have hM := prep.hReg12_margin he0 he_fs hell0 hell_8 hv2
        (Or.inr ⟨by linarith [cdx25B2_sin_seamAlpha_gt_eighth.2.2.1, prep.hδsec_le],
          by linarith [mul_pos hell0 he0], hp1.trans (hδf_elle.trans (by nlinarith))⟩)
      have hT2 := hReg2_T ha1 ha2 hp1 hv2
      have hNotRet : F_tor (T_tor_euc.F z) ∉ S1.B.swarmRetainedBase S1.ρ t.1 := fun hRet => by
        obtain ⟨ph, hphU, hEq, _, hge⟩ := cdx25B2_retBase_elim_Unat (by linarith [prep.Sph_big.hε_pos]) prep.hUnat_sub hRet
        have hEq4 := prep.hUnat_inj hT2.2.1 hphU (hT2.2.2.1.trans ((congrArg F_tor hF.symm).trans hEq.symm))
        have hlt := hT2.2.2.2.2; rw [hEq4] at hlt; linarith [hge t.2.1]
      have hNoFix : F_tor (T_tor_euc.F z) ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 := fun hf =>
        (cdx25B2_fixedShellObs_subset_noOwnBase_union_retBase t.1 t.2.1 hf).elim (by rw [hF]; exact hM.2.2.2.1) hNotRet
      exact hPtClear _ (by rw [hF]; exact hM.2.2.1)
        (cdx25B2_gt1_clear_stage1_of_fixed D.V t (hTtor_Vinj ⟨z, hz, rfl⟩)
          (hF ▸ cdx25B2_not_mem_modelPuncturedTorus_of_gt1 (by linarith) (by linarith [he_μ128.trans (min_le_right _ _)])) hNoFix)
        hNoFix hBad
    · have hInR3 : T_tor_euc.F z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - prep.δ_sec) (1 / 8) 1 (1 + 2 * prep.e_foot) :=
        hF ▸ cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ha1, ha2, hp1, by linarith,
          by linarith [he_fs.trans (min_le_left _ _)], by simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
      have hNoFix : F_tor (T_tor_euc.F z) ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 :=
        fun h => Set.disjoint_left.mp prep.hR3_fix ⟨_, hInR3, rfl⟩ h
      exact hPtClear _ (fun h => Set.disjoint_left.mp prep.hR3_body ⟨_, hInR3, rfl⟩ h)
        (cdx25B2_gt1_clear_stage1_of_fixed D.V t (hTtor_Vinj ⟨z, hz, rfl⟩)
          (hF ▸ cdx25B2_not_mem_modelPuncturedTorus_of_gt1 (by linarith) (by linarith [he_μ128.trans (min_le_right _ _)])) hNoFix)
        hNoFix hBad
    · obtain ⟨α, ψ, v, _, _, _, hv1, hv2, hEqB⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
      have hF0 := hLfar_sub hF
      have hNoFix : F_tor (T_tor_euc.F z) ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 :=
        fun h => Set.disjoint_left.mp hLf_fix ⟨_, hF0, rfl⟩ h
      have hμ16 : μ ≤ 1 / 16 := hμ_le_es.trans (by linarith [hp.hεs_le, hp.hεt0_pos])
      exact hPtClear _ (fun h => Set.disjoint_left.mp hLf_body ⟨_, hF0, rfl⟩ h)
        (cdx25B2_gt1_clear_stage1_of_fixed D.V t (hTtor_Vinj ⟨z, hz, rfl⟩)
          (by rw [show T_tor_euc.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) from by rw [hEqB, s31cMerTubeChart4D_apply]; rfl]; exact cdx25B2_not_mem_modelPuncturedTorus_of_gt1 (by linarith) (by linarith)) hNoFix) hNoFix hBad
    · exact hPtClear _ (fun h => Set.disjoint_left.mp hLh_body ⟨_, hH, rfl⟩ h)
        (fun h => Set.disjoint_left.mp hLh_st ⟨_, hH, rfl⟩ h)
        (fun h => Set.disjoint_left.mp hLh_fix ⟨_, hH, rfl⟩ h) hBad
    · have hInLv : F_tor (T_tor_euc.F z) ∈ cdxUltra25_selectedDescentReserve D.W p τm := by
        rcases hV with ⟨w, ⟨α, ψ, v, c1, c2, c3, c4, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨α, ψ, v, c1, c2, c3, c4.trans hb'_hi.le, rfl⟩, rfl⟩, rfl⟩
      exact hPtClear _ (fun h => Set.disjoint_left.mp (hLv_sub_body b' hb'_lo hb'_hi) ⟨_, hV, rfl⟩ h)
        (fun h => Set.disjoint_left.mp hLv_st hInLv h)
        (fun h => Set.disjoint_left.mp hLv_fix hInLv h) hBad
  -- Step 8: Boundary matchings, 3 pairwise separations, `T_tor '' openAnnulus` vs `E_exit'`, and final join
  have hSeamAE : ∀ q : attachingRegion,
      A_flip.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = C_seam.F (handleToEuc4 q.1) := fun q => by
    have hq_norm : ‖tgReflY2D flipW q.1.2.1‖ ≤ 1 := by
      rw [tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2
    let q_fl : attachingRegion := ⟨(q.1.1, ⟨tgReflY2D flipW q.1.2.1, mem_closedBall_zero_iff.mpr hq_norm⟩), q.2⟩
    have h1 := (hAf_out q).trans (hAb_out q_fl)
    change A_flip.F _ = F_base (Φ.F (handleToEuc4 q.1))
    rw [hΦ_in q]; exact h1
  have hSeamET : ∀ q : attachingRegion,
      C_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T_tor.F (handleToEuc4 q.1) := fun q => by
    change F_base (Φ.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = F_tor (T_tor_euc.F (handleToEuc4 q.1))
    rw [hΦ_out q, hTtor_in q]
    let q_ex : Euc 2 := p₀ + (ell * e) • WithLp.toLp 2 ![(1 : ℝ), 0]
    let q_arg : Euc 2 := q_ex + δ_far • cdx25B2_corner1_Lend c_sgn q.1.2.1
    have hq_eq : q_arg = WithLp.toLp 2
        ![s31cMerTubeSeamAlpha + ell * e - c_sgn * δ_far * q.1.2.1 1, δ_far * q.1.2.1 0] := by
      ext i; fin_cases i
      · simp [q_arg, q_ex, p₀, cdx25B2_corner1_Lend_apply]; ring
      · simp [q_arg, q_ex, p₀, cdx25B2_corner1_Lend_apply]
    have hq_norm : ‖q_arg - p₀‖ ≤ prep.Est.δ₀ := by
      rw [show q_arg - p₀ = (ell * e) • WithLp.toLp 2 ![(1 : ℝ), 0] + δ_far • cdx25B2_corner1_Lend c_sgn q.1.2.1 by
        dsimp [q_arg, q_ex]; abel]
      refine (norm_add_le _ _).trans ?_
      have he0n : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hell0.le he0.le), Real.norm_of_nonneg hδf0.le,
        he0n, mul_one, cdx25B2_corner1_Lend_norm (cdx25B2_shellSgn_abs sgn)]
      have hw1 : ‖q.1.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2.2
      nlinarith [hδf_elle, he_δ5]
    have hv_norm : ‖(1 + 2 * e) • q.1.1.1‖ ≤ 1 + prep.Est.ε₀ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith
    have hW : euc2ProdToEuc4 (q_arg, (1 + 2 * e) • q.1.1.1) ∈ prep.W_seam :=
      prep.Est.hBox ⟨(q_arg, (1 + 2 * e) • q.1.1.1),
        ⟨Metric.closedBall_subset_closedBall (by linarith [prep.Est.hδ]) (by rwa [mem_closedBall, dist_eq_norm]),
         mem_closedBall_zero_iff.mpr (by linarith [prep.Est.hε])⟩, rfl⟩
    rw [(prep.hCompat _ hW).2, hq_eq]
  have hSepAE : Disjoint (A_flip.F '' cdx25B_openAnnulus) (C_seam.F '' cdx25B_annulus) := by
    rw [hAf_open]
    refine cdx25B_native_radial_separation prep.hUnat_inj (a := R_out)
      ((hAb_open_sub.trans hAb0_open).trans (Set.image_mono fun q ⟨hqU, _, hqR⟩ => ⟨hqU, hqR⟩)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Φ.F z, ⟨prep.hBox_sub_Unat (hΦ_sub_Box ⟨z, hz, rfl⟩), (hΦ_box z hz).2.2.1⟩, rfl⟩
  have hTtor_reg_Zcor {z : Euc4} (hz : z ∈ cdx25B_annulus) :
      (∃ (α ψ : ℝ) (v : Euc 2), 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * e ∧
        T_tor_euc.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∧
        (WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) ∨
         (s31cMerTubeSeamAlpha - prep.δ_sec ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - 4 * ell * e ∧ |ψ| ≤ δ_far))) ∨
      T_tor.F z ∈ prep.Z_cor := by
    rcases hTtor_reg z hz with ⟨α, ψ, v, hv1, hv2, hF, h1 | h2 | ⟨ha1, ha2, hp1⟩⟩ | hF | hH | hV
    · exact Or.inl ⟨α, ψ, v, hv1, hv2, hF, Or.inl h1⟩
    · exact Or.inl ⟨α, ψ, v, hv1, hv2, hF, Or.inr h2⟩
    · refine Or.inr (prep.hZcor_eq ▸ Or.inr ⟨T_tor_euc.F z, ?_, rfl⟩)
      rw [hF]; exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ha1, ha2, hp1, by linarith,
        by linarith [he_fs.trans (min_le_left _ _)], by simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
    · exact Or.inr (prep.hZcor_eq ▸ Or.inl (Or.inr ⟨_, hLfar_sub hF, rfl⟩))
    · exact Or.inr (prep.hZcor_eq ▸ Or.inl (Or.inl (Or.inr ⟨_, hH, rfl⟩)))
    · refine Or.inr (prep.hZcor_eq ▸ Or.inl (Or.inl (Or.inl ⟨_, ?_, rfl⟩)))
      rcases hV with ⟨w, ⟨α, ψ, v, c1, c2, c3, c4, rfl⟩, rfl⟩
      exact ⟨_, ⟨α, ψ, v, c1, c2, c3, c4.trans hb'_hi.le, rfl⟩, rfl⟩
  have hSepAT : Disjoint (A_flip.F '' cdx25B_annulus) (T_tor.F '' cdx25B_annulus) := by
    rw [hAf_img, Set.disjoint_left]
    rintro pt hA ⟨z₂, hz₂, rfl⟩
    rcases hTtor_reg_Zcor hz₂ with ⟨α, ψ, v, hv1, hv2, hF, h1 | ⟨ha1, ha2, hp1⟩⟩ | hZc
    · obtain ⟨qA, ⟨hqAU, _, hqAR⟩, hqAEq⟩ := (hAb_sub.trans hAb0_cl) hA
      have hT1 := hReg1_T h1 hv1 hv2
      have hEqU := prep.hUnat_inj hqAU hT1.2.1 (hqAEq.trans (hT1.2.2.1.trans (congrArg F_tor hF.symm)).symm)
      rw [hEqU] at hqAR; linarith [hT1.2.2.2.2]
    · obtain ⟨qA, ⟨hqAU, hqAStr, _⟩, hqAEq⟩ := (hAb_sub.trans hAb0_cl) hA
      have hT2 := hReg2_T ha1 ha2 hp1 hv2
      have hEqU := prep.hUnat_inj hqAU hT2.2.1 (hqAEq.trans (hT2.2.2.1.trans (congrArg F_tor hF.symm)).symm)
      have hgt := hqAStr.2 t.2.1; rw [hEqU] at hgt; linarith [hT2.2.2.2.2]
    · exact Set.disjoint_left.mp (hAb0_Zcor.mono_left hAb_sub) hA hZc
  have hSepET : Disjoint (C_seam.F '' cdx25B_openAnnulus) (T_tor.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₁_cl : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    have hΦU : Φ.F z₁ ∈ prep.U_nat := prep.hBox_sub_Unat (hΦ_sub_Box ⟨z₁, hz₁_cl, rfl⟩)
    rcases hTtor_reg_Zcor hz₂ with ⟨α, ψ, v, hv1, hv2, hF, h1 | ⟨ha1, ha2, hp1⟩⟩ | hZc
    · have hT1 := hReg1_T h1 hv1 hv2
      have hEqU := prep.hUnat_inj hΦU hT1.2.1 (hEq.symm.trans (hT1.2.2.1.trans (congrArg F_tor hF.symm)).symm)
      exact hΦ_sepR1 z₁ hz₁ _ h1 v hv1 hv2 hEqU
    · have hT2 := hReg2_T ha1 ha2 hp1 hv2
      have hEqU := prep.hUnat_inj hΦU hT2.2.1 (hEq.symm.trans (hT2.2.2.1.trans (congrArg F_tor hF.symm)).symm)
      have hpos := (hΦ_box z₁ hz₁_cl).2.2.2.2.1; rw [hEqU] at hpos; linarith [hT2.2.2.2.1]
    · exact Set.disjoint_left.mp
        ((prep.hBox_fixed.mono_left hCseam_sub_Box).mono_right (subset_union_left.trans subset_union_right))
        ⟨z₁, hz₁_cl, rfl⟩ (hEq ▸ hZc)
  have hSepTN : Disjoint (T_tor.F '' cdx25B_openAnnulus) (E_exit'.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ hEx
    obtain ⟨w_ex, ⟨hw_dom, hw_v⟩, hEq⟩ := hE_dom hEx
    have hw_in_Vinj := havi_mem hd'0 hd'_vi w_ex hw_dom hw_v
    have hEq_euc := D.V.hVinj_inj t (hTtor_Vinj ⟨z₁, ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩, rfl⟩) hw_in_Vinj hEq.symm
    exact Set.disjoint_left.mp hTtor_disj ⟨z₁, hz₁, rfl⟩ ⟨_, ⟨w_ex, ⟨hw_dom, hw_v⟩, rfl⟩, hEq_euc.symm⟩
  -- Step 9: Three-piece join (`Cdx25B_82`) + final direct core-entry assembly (`Cdx25B_91`)!
  obtain ⟨A_inc, hInc_in, hInc_out, hInc_Rm, hInc_Z, hInc_Sph, hInc_sep⟩ :=
    cdx25B_join_three_clear_to_shell A_flip C_seam T_tor
      hRoomBig_open hZall_cl (isCompact_range Sph'.D_sph.disc.framing.continuous).isClosed
      (cdx25B_regular_annulus_compact E_exit').isClosed (Set.image_subset_range _ _)
      (hAf_img ▸ hAb_sub.trans hAb0_Rm) (hCseam_sub_Box.trans (prep.hBox_Rm.trans subset_union_left)) hTtor_Rm
      (hAf_img ▸ (hAb0_Car.mono_left hAb_sub).union_right (hAb0_Ex.mono_left hAb_sub)) hCseam_Z hTtor_Z
      (hAf_img ▸ hAb0_Sph.mono_left hAb_sub) hCseam_Sph hTtor_Sph
      (hAf_img ▸ (hE_Kavoid.mono_right subset_union_left).symm)
      ((hE_Kavoid.mono_right subset_union_right).symm.mono_left hCseam_sub_Box)
      hSepTN hSeamAE hSeamET hSepAE hSepAT hSepET
  exact cdx25B_wide_coreEntry_of_regular_exit D.B x j Sph' flipW A_inc E_exit'
    (fun q => (hInc_in q).trans ((hAf_in q).trans ((hAb_in_raw _).trans (hAb0_in _))))
    (fun q => (hInc_out q).trans (by
      change F_tor (T_tor_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
      rw [hTtor_out q, hE_in q]; rfl))
    hE_out hInc_sep (hInc_Z.mono_right subset_union_left) hE_Car
    (hInc_Z.mono_right subset_union_right) hE_Ex hInc_Sph hE_Sph
    (hRoomBig_small.mono hInc_Rm) hE_small

end Pointwise

#print axioms cdx25B2_sameBody_childB_per_puncture

end Poincare4DModern.Core
