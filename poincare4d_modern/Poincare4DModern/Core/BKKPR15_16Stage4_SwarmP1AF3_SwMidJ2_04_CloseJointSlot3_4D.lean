import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_03B2_SeamBridgeLift_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_53A_StrictBaseExitAvoiding4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_01_EndgameRootAdapters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 04: Unconditional Joint Slot 3 Closure (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_04_CloseJointSlot3_4D`)

Unconditionally closes **V15 Slot 3 (`V0D04JointCaseAR2BV3AndChildB`)** (`k = 0`, zero assumptions,
strictly `[propext, Classical.choice, Quot.sound]`) on ONE jointly reserved wide Case-A body `D`
chosen ONCE outside `∀ x j` on the **original `(G, Sel)`**:
1. `swMidJ2_wideCoreEntry_at_joint_reserved_body`: splices `(A_flip, B_seam, T_tor_M, E)` built from
   `SwSeamAlt_01C`, `Cdx25B2_53A`, `SwMidJ2_01`, `SwMidJ2_02`, `SwMidJ2_03B1`, `SwMidJ2_03B2` via
   `SwRootWire_01.swRootWire_wide_coreEntry_of_four_annuli` into
   `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`.
2. `swMidJ2_v15_slot3_joint_uncond : V0D04JointCaseAR2BV3AndChildB`: zero-assumption Slot-3 closure.
3. `swMidJ2_hP1A_v3_of_v15_caseA : V0D03StageAwareCaseAChoice_ClosedLoc → Poincare4DModern.Core.hP1A_v3`:
   direct wiring with unconditional Slot 1 (`Sub24Prot_03B`) into untouched frozen `hP1A_v3`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

section SwMidJ2Slot3Closure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma swMidJ2_seamAngle_gt_fifth : (1 / 5 : ℝ) < s31cMerTubeSeamAngle := by
  have hbd := s31cMerTubeSeamAngle_bounds
  have hcos_gt : Real.cos s31cMerTubeSeamAngle < Real.cos (1 / 5 : ℝ) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 5 : ℝ))
    have h2 : Real.cos s31cMerTubeSeamAngle = 31 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
    linarith
  by_contra hle
  push Not at hle
  have hanti := Real.strictAntiOn_cos.antitoneOn
    ⟨hbd.1.le, by linarith [hbd.2, Real.pi_gt_three]⟩
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ hle
  linarith

/-- For ONE jointly reserved wide Case-A body `(D, Room)` satisfying `SwMidJ2JointCorridorProp D Room`,
constructs `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)` at every `(x, j)`. -/
theorem swMidJ2_wideCoreEntry_at_joint_reserved_body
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
    (hCor : SwMidJ2JointCorridorProp D Room)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  let p : S2BPuncIdx Sel := ⟨x, (D.B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let τ_m := sub25ChildAGlue_tauMin Sel y
  let μ := D.W.old.ε_min_tor t
  let sgn := (D.GN.glued p).sgnV1
  let z_s : BoundaryS1 := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a : Euc 2 := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
  let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let F_base : Euc4 → M := (S1.B.base t.1).F (S1.ρ t.1)
  let L_vert := cdxUltra25_selectedDescentReserve D.W p τ_m
  let L_horiz := cdx25B2_horizReserve S1 t τ_m μ
  let L_far := cdx25B2_farReserve S1 t μ
  let Z_cor : Set M := L_vert ∪ L_horiz ∪ L_far
  have hp := D.W.old.hp_params p
  have hμ0 : 0 < μ := D.W.old.hεmin_pos t
  have hμ_le : μ ≤ D.W.old.ε_s p - D.W.old.ε_t0 p := D.W.old.hεmin_le p
  have hzs : ‖z_s.1‖ = 1 := norm_eq_one_of_boundaryS1 z_s
  have hδj0 : 0 < (S1.δ t.1).1 t.2.1 := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
  obtain ⟨hRopen, hRsub, hRsmall, hRP⟩ := hCor
  obtain ⟨hτm0, hτm64, hτ_lo, _, hLv_cpt, hLh_cpt, hLf_cpt, _, _, _,
    _, _, _, hLh_body, hLf_body, _, _, _, _, hLv_st, hLh_st, hLf_ret, hLv_ex, hLh_ex, hLf_ex, _⟩ := hRP p
  have hZcor_cl : IsClosed Z_cor := (hLv_cpt.union hLh_cpt).isClosed.union hLf_cpt.isClosed
  have hZcor_ex (m : Qv.Q.S.κ) : Disjoint Z_cor (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    ((hLv_ex m).union_left (hLh_ex m)).union_left (hLf_ex m)
  have hZcor_ret (l : Qv.Q.S.κ) : Disjoint Z_cor (S1.B.swarmRetainedBase S1.ρ l) := by
    have hRetAll : S1.B.swarmRetainedBase S1.ρ l ⊆ ⋃ l', (S1.T l').stage.toThickened.thickening :=
      (show S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening from
        S1.stage1_thickening_eq l ▸ subset_union_left).trans (subset_iUnion _ l)
    exact ((hLv_st.mono_right hRetAll).union_left (hLh_st.mono_right hRetAll)).union_left (hLf_ret l)
  -- Step 1: Sphere `Sph_plus`, injective native chart `U_nat`, and initial seam box `d_box0`:
  obtain ⟨Sph_plus, U_nat, d_box0, hU_open, hU_sub, hU_cd, hU_bij, hU_inj,
      hdbox0, hDbox0_U, hDbox0_Room, hDbox0_fix⟩ :=
    swSeamAlt_reserveClear_sphere_and_box D.B hFull probe hClear x j hZcor_cl hZcor_ret hZcor_ex
      (hRopen t) (hRsub t)
  let Sph0 := cdx25B2_sphereV2_mono_body subset_union_left Sph_plus
  have hRet_sub : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_plus.hε_pos])))).trans hU_sub
  -- Step 2: Native seam transition `(W_t, T)`, `Est`, `κ_sec`, Taylor expansion, and forward cone `d_own`:
  obtain ⟨W_t, T, d_tr, hW_open, hdtr0, hW_box, hT_cd, hT_bij, hT_inj, hCompat, hT_seam, hT_deriv⟩ :=
    cdx25B2_native_seam_transition t.1 t.2.1 false hU_open hRet_sub
  have hDisc_W : euc2ProdToEuc4 '' ({p_0} ×ˢ ClosedD2) ⊆ W_t := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu' : u = p_0 := hu; subst hu'
    exact hW_box ⟨(p_0, v), ⟨mem_closedBall_self hdtr0.le,
      Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩
  obtain ⟨Est⟩ := cdx25B2_seam_estimate_data T hW_open p_0 a hDisc_W hT_cd hT_bij
    (fun v hv => hT_seam v (mem_closedBall_zero_iff.mp hv))
  have hMT1 : 1 ≤ Est.M_T := Est.hM
  have hMT0 : 0 < Est.M_T := by linarith
  have hMst1 : 1 ≤ Est.M_st := Est.hS
  have hSeamDeriv : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p_0, v)) (WithLp.toLp 2 ![0, 1])) z_s.1 = 0 ∧
      0 < inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p_0, v)) (WithLp.toLp 2 ![1, 0])) z_s.1 :=
    fun v hv => ⟨(hT_deriv v hv).2.2.1, (hT_deriv v hv).2.2.2⟩
  obtain ⟨κ_sec, hκ0, hκ_ge, hTay_full⟩ :=
    cdx25B2_seam_kappa_and_taylor T hW_open p_0 a z_s.1 hzs hT_cd Est hSeamDeriv
  have hTay : ∀ q ∈ Metric.closedBall p_0 Est.δ₀, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + Est.ε₀),
      let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
      let err := Est.M_T * (‖q - p_0‖ ^ 2 + ‖q - p_0‖ * max 0 (‖v‖ - 1) + 2 * (max 0 (‖v‖ - 1)) ^ 2)
      ‖v₀‖ ≤ 1 ∧
      |inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_s.1 -
        (q - p_0) 0 * inner ℝ (s31cSeamBlockU T (euc2ProdToEuc4 (p_0, v₀))
          (WithLp.toLp 2 ![1, 0])) z_s.1| ≤ err :=
    fun q hq v hv => ⟨(hTay_full q hq v hv).1, (hTay_full q hq v hv).2.2⟩
  have hκ_le_MT : κ_sec ≤ Est.M_T := by
    have h0 := hκ_ge 0 (by simp)
    have hMem0 : euc2ProdToEuc4 (p_0, 0) ∈ childBAnnProdBox p_0 Est.δ₀ (1 + Est.ε₀) :=
      ⟨(p_0, 0), ⟨mem_closedBall_self Est.hδ.le, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith [Est.hε])⟩, rfl⟩
    have he0n : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have h1 := (le_abs_self _).trans ((abs_real_inner_le_norm _ z_s.1).trans (by
      rw [hzs, mul_one]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [he0n, mul_one]; exact (childBAnn_opNorm_fst_inl _).trans (Est.hBlock _ hMem0).2.2.1)))
    exact h0.trans h1
  let c_cone : ℝ := min (2 / 3 : ℝ) (κ_sec / (5 * Est.M_T)) / 2
  have hc_cone0 : 0 < c_cone := half_pos (lt_min (by norm_num) (by positivity))
  obtain ⟨d_own, hdown0, hConeOwn⟩ :=
    cdx25B2_forward_cone_box_clear_own_torus hU_open hU_cd.continuousOn hU_inj
      ((S1.t t.1).htor_cd t.2.1).continuousOn ((S1.t t.1).htor_dom t.2.1) ((S1.t t.1).htor_inj t.2.1)
      hW_open hT_cd hCompat a z_s.1 hzs Est hT_seam hSeamDeriv hc_cone0
  -- Step 3: Inward margin `δ_in`, open separation `U_seam ⊥ U_far4`, and tightened `d_box`:
  let δ_in : ℝ := min (1 / 8 : ℝ) (min (Est.δ₀ / 2)
    (κ_sec / (4 * (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1))))
  have hδin0 : 0 < δ_in := lt_min (by norm_num) (lt_min (half_pos Est.hδ) (by positivity))
  have hδin_δ0 : δ_in ≤ Est.δ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδin_inw : (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1) * δ_in ≤ κ_sec / 4 := by
    have h1 : δ_in ≤ κ_sec / (4 * (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (4 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1))).mp h1
    linarith
  let K_seam_euc : Set Euc4 := euc2ProdToEuc4 '' ({a} ×ˢ ClosedD2)
  have hKseam_sub_U : K_seam_euc ⊆ U_nat := by
    rintro _ ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
    exact hRet_sub (cdx25B_native_seam_retProduct (S1 := S1) t.1 t.2.1 z_s (mem_closedBall_zero_iff.mp hv))
  have hKseam_cl : IsClosed (F_base '' K_seam_euc) :=
    (((isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hU_cd.continuousOn.mono hKseam_sub_U)).isClosed
  let g_far4 : ℝ × Euc 2 → Euc4 := fun q => s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![q.1, 0], q.2))
  have hgfar4_cont : Continuous g_far4 :=
    (s31cMerTubeChart4D_contDiff false).continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp ((((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_const])).prodMk continuous_snd)))
  let K_far4_dom : Set (ℝ × Euc 2) := Set.Icc (2 : ℝ) (s31cMerTubeSeamAlpha - δ_in) ×ˢ ClosedD2
  have hKfar4_mod : g_far4 '' K_far4_dom ⊆ modelPuncturedTorus4D := by
    rintro _ ⟨⟨α, v⟩, ⟨hα, hv⟩, rfl⟩
    exact swMidJ2_merTube_mem_modelPuncturedTorus_of_le_seamAlpha hα.1 (by linarith [hα.2, hδin0])
      (mem_closedBall_zero_iff.mp hv)
  let K_far4 : Set M := (S1.t t.1).torusMap t.2.1 '' (g_far4 '' K_far4_dom)
  have hKfar4_cl : IsClosed K_far4 :=
    (((isCompact_Icc.prod (isCompact_closedBall (0 : Euc 2) 1)).image hgfar4_cont).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hKfar4_mod.trans ((S1.t t.1).htor_dom t.2.1)))).isClosed
  have hKseam_disj_far4 : Disjoint (F_base '' K_seam_euc) K_far4 := by
    rw [Set.disjoint_left]
    rintro pt ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨α, v'⟩, ⟨hα, hv'⟩, rfl⟩, hEq⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hp0_W : euc2ProdToEuc4 (p_0, v) ∈ W_t := hDisc_W ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩
    have hF_eq : F_base (euc2ProdToEuc4 (a, v)) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (p_0, v))) := by
      rw [← hT_seam v hv1]; exact (hCompat _ hp0_W).2
    have hm1 : s31cMerTubeChart4D false (euc2ProdToEuc4 (p_0, v)) ∈ modelPuncturedTorus4D :=
      swMidJ2_merTube_mem_modelPuncturedTorus_of_le_seamAlpha cdx25B2_sin_seamAlpha_gt_eighth.2.2.1.le le_rfl hv1
    have hModEq : s31cMerTubeChart4D false (euc2ProdToEuc4 (p_0, v)) = g_far4 (α, v') :=
      (S1.t t.1).htor_inj t.2.1 hm1 (hKfar4_mod ⟨(α, v'), ⟨hα, hv'⟩, rfl⟩) (hF_eq.symm.trans hEq.symm)
    have hθ_eq : rotAngle2D s31cMerTubeSeamAlpha torusAntiE0 = rotAngle2D α torusAntiE0 := by
      have h1 := torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv1
      have h2 := torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (mem_closedBall_zero_iff.mp hv')
      have hinv := congrArg torusThickInvTheta hModEq
      dsimp only [g_far4, p_0] at hinv
      rw [s31cMerTubeChart4D_apply, s31cMerTubeChart4D_apply] at hinv
      simpa only [s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte, h1.1, h2.1] using hinv
    have hcos_eq : Real.cos s31cMerTubeSeamAlpha = Real.cos α := by
      have h0 := congrArg (fun u : Euc 2 => u 0) hθ_eq
      simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_zero] at h0; linarith
    have hne_cos : Real.cos s31cMerTubeSeamAlpha < Real.cos α :=
      Real.strictAntiOn_cos ⟨by linarith [hα.1], by linarith [hα.2, hδin0, cdx25B2_sin_seamAlpha_gt_eighth.2.2.2]⟩
        ⟨by linarith [cdx25B2_sin_seamAlpha_gt_eighth.2.2.1], cdx25B2_sin_seamAlpha_gt_eighth.2.2.2.le⟩
        (by linarith [hα.2, hδin0])
    exact ne_of_lt hne_cos hcos_eq
  obtain ⟨U_seam, U_far4, hUseam_open, hUfar4_open, hKseam_Useam, hKfar4_Ufar4, hDisj_sf⟩ :=
    normal_separation hKseam_cl hKfar4_cl hKseam_disj_far4
  let Z_othTor : Set M := ⋃ m : {m : Fin (S1.C t.1).g // m ≠ t.2.1}, (S1.t t.1).torusMap m.1 '' modelPuncturedTorus4D
  have hZoth_cl : IsClosed Z_othTor := isClosed_iUnion_of_finite fun m =>
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t t.1).htor_cd m.1).continuousOn.mono ((S1.t t.1).htor_dom m.1))).isClosed
  have hKseam_tor : F_base '' K_seam_euc ⊆ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    rw [← hT_seam v hv1, (hCompat _ (hDisc_W ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩)).2]
    exact ⟨_, swMidJ2_merTube_mem_modelPuncturedTorus_of_le_seamAlpha cdx25B2_sin_seamAlpha_gt_eighth.2.2.1.le le_rfl hv1, rfl⟩
  have hKseam_oth : Disjoint (F_base '' K_seam_euc) Z_othTor :=
    disjoint_iUnion_right.mpr fun m => ((S1.t t.1).htor_pw m.2.symm).mono_left hKseam_tor
  obtain ⟨d_box1, hdbox1, hDbox1_sub⟩ := cdx25B2_prod_box_subset_open a
    (hU_cd.continuousOn.isOpen_inter_preimage hU_open (hUseam_open.inter hZoth_cl.isOpen_compl))
    (fun q hq => ⟨hKseam_sub_U hq, hKseam_Useam ⟨q, hq, rfl⟩, Set.disjoint_left.mp hKseam_oth ⟨q, hq, rfl⟩⟩)
  let d_box : ℝ := min d_box0 (min d_own d_box1)
  have hdbox : 0 < d_box := lt_min hdbox0 (lt_min hdown0 hdbox1)
  have hBox_mono : ∀ {d₁ d₂ : ℝ}, d₁ ≤ d₂ → childBAnnProdBox a d₁ (1 + d₁) ⊆ childBAnnProdBox a d₂ (1 + d₂) :=
    fun hle => Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall hle)
      (Metric.closedBall_subset_closedBall (by linarith)))
  have hDbox_U : childBAnnProdBox a d_box (1 + d_box) ⊆ U_nat :=
    (hBox_mono (min_le_left _ _)).trans hDbox0_U
  have hDbox_Room : F_base '' childBAnnProdBox a d_box (1 + d_box) ⊆ Room t :=
    (Set.image_mono (hBox_mono (min_le_left _ _))).trans hDbox0_Room
  have hDbox_fix0 : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box))
      (cdx25B2_seamFixedObs D.B t.1 Sph0 ∪ Z_cor) :=
    hDbox0_fix.mono_left (Set.image_mono (hBox_mono (min_le_left _ _)))
  have hDbox_oth : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) Z_othTor := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hmem
    exact (hDbox1_sub (hBox_mono ((min_le_right _ _).trans (min_le_right _ _)) hq)).2.2 hmem
  have hDbox_far4 : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) U_far4 :=
    hDisj_sf.mono_left (by rintro _ ⟨q, hq, rfl⟩; exact (hDbox1_sub (hBox_mono ((min_le_right _ _).trans (min_le_right _ _)) hq)).2.1)
  have hDbox_cone : ∀ q ∈ childBAnnProdBox a d_box (1 + d_box), q ∈ U_nat →
      0 < inner ℝ (euc4FstCLM q - a) z_s.1 → c_cone * ‖euc4FstCLM q - a‖ ≤ inner ℝ (euc4FstCLM q - a) z_s.1 →
      F_base q ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D :=
    fun q hq => hConeOwn q (hBox_mono ((min_le_right _ _).trans (min_le_left _ _)) hq)
  -- Step 4: Reserve-clear budgeted base exit `(Sph_plus', t_src, a_exit, δ_out, R_out, A)`:
  obtain ⟨Sph_plus', t_src, a_exit, δ_out, R_out, A, _, hSph_range, htsrc0, htsrc_lt, hδout0, hRout1, hRout_lt,
      hFaceBall, hA_in, hA_out, hA_open, _, hA_cor, hA_car, hA_exact, hA_sph, hA_small⟩ :=
    swSeamAlt_reserveClear_baseExit_of_sphere D.B hFull probe hClear x j hZcor_cl (hZcor_ret t.1) Sph_plus
      (hRopen t) (hRsub t) (hRsmall t) hU_open hU_sub hU_cd hU_bij
      (T_max := (5 / 12 : ℝ) * d_box) (by positivity)
      (budget := fun _ => min (d_box / 2) (Est.ε₀ / 2)) (fun _ _ => lt_min (by positivity) (half_pos Est.hε))
  let Sph' := cdx25B2_sphereV2_mono_body subset_union_left Sph_plus'
  have hDbox_fix' : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) (cdx25B2_seamFixedObs D.B t.1 Sph') :=
    (hDbox_fix0.mono_right subset_union_left).mono_right (union_subset_union_right _ hSph_range)
  have hSph'_cor : Disjoint (Set.range Sph'.D_sph.disc.framing) Z_cor :=
    Sph_plus'.hFraming_disj_body.mono_right subset_union_right
  -- Step 5: `Box4` margin `e_box4` and wide-exit `V_inj` margin `d_vinj`:
  obtain ⟨e_box4, he4_pos, _, hKenv_Vinj, hKenv_cpt, hKenv_Room, hKenv_seamFix, hKenv_oth, hKenv_A, hFar4_box⟩ :=
    swMidJ2_box4_margin D hCor hFull hClear x j Sph' A hA_car hδin0 hUfar4_open
      (fun α hα1 hα2 v hv => hKfar4_Ufar4 ⟨g_far4 (α, v), ⟨(α, v), ⟨⟨hα1, hα2⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩)
  obtain ⟨d_vinj, hdvinj0, _, hWide_Vinj⟩ := swMidJ2_wideExit_Vinj_margin D hCor p sgn
  -- Step 6: Thinned wide departure `E` avoiding `A`, `F_base '' D_box`, `L_horiz`, `L_far`, `torusMap '' K_env`:
  let K_env : Set Euc4 := cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4)
  let K_avoid : Set M := (A.F '' cdx25B_annulus ∪ F_base '' childBAnnProdBox a d_box (1 + d_box)) ∪
    ((L_horiz ∪ L_far) ∪ (S1.t t.1).torusMap t.2.1 '' K_env)
  have hDbox_cpt : IsCompact (F_base '' childBAnnProdBox a d_box (1 + d_box)) :=
    (((isCompact_closedBall a d_box).prod (isCompact_closedBall (0 : Euc 2) (1 + d_box))).image
      euc2ProdToEuc4CLM.continuous).image_of_continuousOn (hU_cd.continuousOn.mono hDbox_U)
  have hKavoid_cl : IsClosed K_avoid :=
    ((cdx25B_regular_annulus_compact A).isClosed.union hDbox_cpt.isClosed).union
      (((hLh_cpt.union hLf_cpt).isClosed).union hKenv_cpt.isClosed)
  have hbB_body : Set.range ((D.B.branch x).bB j).map ⊆ ⋃ y, (D.B.branch y).bodyEnv := by
    rintro _ ⟨q, rfl⟩
    refine mem_iUnion.mpr ⟨x, ?_⟩
    rw [(D.B.branch x).hBody_eq]
    exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisBMap q, s2bCollarOutPt_mem_model true q, ((D.B.branch x).hbB_eq j q).symm⟩)
  have hKavoid_disj : Disjoint (Set.range ((D.B.branch x).bB j).map) K_avoid := by
    refine Disjoint.mono_left hbB_body (Disjoint.union_right (Disjoint.union_right ?_ ?_)
      (Disjoint.union_right (Disjoint.union_right hLh_body.symm hLf_body.symm) ?_))
    · exact hA_car.symm.mono_left (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    · exact hDbox_fix'.symm.mono_left (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
    · exact hKenv_seamFix.symm.mono_left (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
  obtain ⟨d, hd0, hd_min, hExitBuild⟩ :=
    cdx25B2_thinned_sphereClear_exit D.B x j Sph' hKavoid_cl hKavoid_disj hdvinj0
  have hd16 : d ≤ 1 / 16 := hd_min.trans (min_le_left _ _)
  have hd_vinj : d ≤ d_vinj := hd_min.trans (min_le_right _ _)
  let δ_desc : ℝ := τ_m / 64
  have hδdesc0 : 0 < δ_desc := by dsimp only [δ_desc]; linarith
  let σ : ℝ := min 1 (min (4 * δ_desc) (d / 4))
  have hσ0 : 0 < σ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσ_desc : σ ≤ 4 * δ_desc := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_d : σ ≤ d / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨E, hE_in, hE_out, hE_dom, hE_avoid, hE_openCar, hE_exact, hE_sph, hE_small⟩ :=
    hExitBuild hσ0 hσ1
  have hAng : D.W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc := by
    have hεt1_le : D.W.old.ε_t1 p ≤ 1 / 4 := by linarith [hp.hεt1_le, hp.hεs_le]
    have h1 : D.W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) ≤ 1 := by nlinarith only [hεt1_le, hp.hεt1_pos, hd0, hd16]
    have h2 : D.W.old.ε_t1 p * (1 + (5 / 4 : ℝ) * d) * (σ / 8) ≤ 1 * (σ / 8) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hPhi : σ / 8 < δ_desc := by linarith
  have hCos : (σ / 8) ^ 2 / 2 < d / 16 := by
    have h1 : σ / 8 ≤ d / 32 := by linarith
    have h2 : (σ / 8) ^ 2 ≤ (d / 32) ^ 2 := by nlinarith
    nlinarith
  -- Step 7: Choose `(ell, e_seam)` satisfying ALL seam-bridge, torus-connector, and `Box4` bounds:
  let ell : ℝ := min (1 / (64 * Est.M_T)) (1 / (80 * Est.M_st * Est.M_T))
  have hell0 : 0 < ell := lt_min (by positivity) (by positivity)
  have hell_MT : ell ≤ 1 / (64 * Est.M_T) := min_le_left _ _
  have hell_MstMT : ell ≤ 1 / (80 * Est.M_st * Est.M_T) := min_le_right _ _
  have hell_64 : ell ≤ 1 / 64 := hell_MT.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  let C_inw1 : ℝ := 2 * Est.M_T + 16 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1
  let C_inw2 : ℝ := 2 * Est.M_T + 32 * Est.M_T ^ 2 / (S1.δ t.1).1 t.2.1
  let e_b1 : ℝ := min (μ / 64) (min ((R_out - 1) / 8) (min (e_box4 / 4) (min (Est.ε₀ / 4) (Est.δ₀ / 4))))
  let e_b2 : ℝ := min (ell / 64) (min (1 / (1024 * Est.M_T)) (min (1 / (1024 * Est.M_st * Est.M_T))
    (min (κ_sec * ell / (80 * Est.M_T)) (min (1 / 8 : ℝ) (Est.c_A / (32 * Est.M_T)) / (6 * Est.M_T)))))
  let e_b3 : ℝ := min (κ_sec / (8 * C_inw1)) (min (κ_sec / (1024 * Est.M_T * C_inw2))
    (min (d_box / (6 * Est.M_T * ell)) (1 / 8 : ℝ)))
  let e_seam : ℝ := min e_b1 (min e_b2 e_b3)
  have heb1_0 : 0 < e_b1 := lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity)
    (lt_min (by linarith [Est.hε]) (by linarith [Est.hδ]))))
  have heb2_0 : 0 < e_b2 := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (div_pos (lt_min (by norm_num) (div_pos Est.hc (by positivity))) (by positivity)))))
  have heb3_0 : 0 < e_b3 := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have he0 : 0 < e_seam := lt_min heb1_0 (lt_min heb2_0 heb3_0)
  have he_b1 : e_seam ≤ e_b1 := min_le_left _ _
  have he_b2 : e_seam ≤ e_b2 := (min_le_right _ _).trans (min_le_left _ _)
  have he_b3 : e_seam ≤ e_b3 := (min_le_right _ _).trans (min_le_right _ _)
  have h4e_μ : 4 * e_seam < μ / 8 := by linarith [he_b1.trans (min_le_left _ _), hμ0]
  have hRout_lo : 1 + 4 * e_seam < R_out := by
    linarith [he_b1.trans ((min_le_right _ _).trans (min_le_left _ _)), hRout1]
  have he_e4 : 2 * e_seam ≤ e_box4 := by
    linarith [he_b1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have he_e4_4 : e_seam ≤ e_box4 / 4 :=
    he_b1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_ε0 : 4 * e_seam ≤ Est.ε₀ := by
    linarith [he_b1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))]
  have he_δ0 : e_seam ≤ Est.δ₀ / 4 :=
    he_b1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have he_ell : e_seam ≤ ell / 64 := he_b2.trans (min_le_left _ _)
  have he_MT1024 : e_seam ≤ 1 / (1024 * Est.M_T) := he_b2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_MstMT : e_seam ≤ 1 / (1024 * Est.M_st * Est.M_T) :=
    he_b2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_κell : e_seam ≤ κ_sec * ell / (80 * Est.M_T) :=
    he_b2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he_B1 : e_seam ≤ min (1 / 8 : ℝ) (Est.c_A / (32 * Est.M_T)) / (6 * Est.M_T) :=
    he_b2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have he_inw1 : C_inw1 * (2 * e_seam) ≤ κ_sec / 4 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C_inw1)).mp (he_b3.trans (min_le_left _ _))
    linarith
  have he_inw2 : C_inw2 * (4 * e_seam ^ 2) ≤ (κ_sec / 4) * (e_seam / (64 * Est.M_T)) := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * Est.M_T * C_inw2)).mp
      (he_b3.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : 1024 * Est.M_T * (C_inw2 * e_seam ^ 2) ≤ κ_sec * e_seam := by nlinarith only [h1, he0]
    have h3 : (256 * Est.M_T) * (C_inw2 * (4 * e_seam ^ 2)) ≤ κ_sec * e_seam := by linarith
    have h4 := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * Est.M_T)).mpr h3
    have hEq : κ_sec * e_seam / (256 * Est.M_T) = (κ_sec / 4) * (e_seam / (64 * Est.M_T)) := by ring
    rwa [hEq] at h4
  have he_box : 3 * Est.M_T * ell * e_seam ≤ d_box / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * Est.M_T * ell)).mp
      (he_b3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith
  have he_8 : e_seam ≤ 1 / 8 := he_b3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Step 8: Build Euclidean `SwMidJ2_01` seam bridge & `SwMidJ2_02` torus connector at the SAME `δ_tor`:
  let α_exit : ℝ := s31cMerTubeSeamAlpha + ell * e_seam
  let r_end : ℝ := 1 + (7 / 4 : ℝ) * e_seam
  let r_mid_1 : ℝ := 1 + 3 * e_seam
  let r_mid : ℝ := 1 + 4 * e_seam
  let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
  have hLp0 : 0 < ell * e_seam := mul_pos hell0 he0
  have hqex_dist : ‖q_ex - p_0‖ = ell * e_seam := by
    have hsq : ‖q_ex - p_0‖ ^ 2 = (ell * e_seam) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_ex, p_0, α_exit, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, norm_nonneg (q_ex - p_0), hLp0]
  have hqex_ball2 : q_ex ∈ Metric.closedBall p_0 (Est.δ₀ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, hqex_dist]
    have : ell * e_seam ≤ e_seam := by nlinarith only [hell_64, he0]
    linarith
  have hSmall_B1 : Est.M_T * (‖q_ex - p_0‖ + (r_mid - 1)) ≤ min (1 / 8 : ℝ) (Est.c_A / (32 * Est.M_T)) := by
    rw [hqex_dist]
    have h1 : ell * e_seam + (r_mid - 1) ≤ 6 * e_seam := by dsimp only [r_mid]; nlinarith only [hell_64, he0]
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * Est.M_T)).mp he_B1
    nlinarith only [h1, h2, hMT1]
  have hSmall_B2 : (2 * Est.M_st / (r_mid - r_mid_1)) * (2 * Est.M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2)) ≤ 1 / 8 := by
    have hdiff : r_mid - r_mid_1 = e_seam := by dsimp only [r_mid, r_mid_1]; ring
    have hr1 : r_mid - 1 = 4 * e_seam := by dsimp only [r_mid]; ring
    rw [hdiff, hr1, hqex_dist]
    have hLHS : 2 * Est.M_st / e_seam * (2 * Est.M_T * (ell * e_seam + (4 * e_seam) ^ 2)) =
        4 * Est.M_st * Est.M_T * (ell + 16 * e_seam) := by field_simp [he0.ne']; ring
    rw [hLHS]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 80 * Est.M_st * Est.M_T)).mp hell_MstMT
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * Est.M_st * Est.M_T)).mp he_MstMT
    nlinarith only [h1, h2]
  obtain ⟨flipW, δ_bridge, hδbr0, hBridge⟩ :=
    swMidJ2_seamBridge_autoFlip_regularAnnulus4D T hW_open hT_cd Est.hBox Est.hδ Est.hε Est.hc hMT1 hMst1 Est.hSbound
      hqex_ball2 hδout0 (by dsimp only [r_end]; linarith) (by dsimp only [r_end, r_mid_1]; linarith)
      (by dsimp only [r_mid_1, r_mid]; linarith) hRout_lo
      (by linarith [hRout_lt, min_le_right (d_box / 2) (Est.ε₀ / 2), Est.hε])
      (fun q hq => ⟨(Est.hBlock q hq).1, (Est.hBlock q hq).2.1, (Est.hBlock q hq).2.2.1⟩)
      (fun v hv => let td := Est.hTaylor q_ex (Metric.closedBall_subset_closedBall (by linarith [Est.hδ]) hqex_ball2) v hv
        ⟨td.1, td.2.1, td.2.2.2⟩)
      hSmall_B1 hSmall_B2 (swMidJ2_seamFrameCLM sgn) (swMidJ2_seamFrameCLM_bijective sgn) (swMidJ2_seamFrameCLM_norm sgn)
  let δ_w_max : ℝ := min (e_seam / (128 * Est.M_T)) (min (e_box4 / 8)
    (min (t_src / (10 * Est.M_T)) (min (κ_sec * ell * e_seam / (16 * Est.M_T)) (d_box / (8 * Est.M_T)))))
  have hδwmax0 : 0 < δ_w_max := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hα_52 : (5 / 2 : ℝ) ≤ α_exit := by
    dsimp only [α_exit]; unfold s31cMerTubeSeamAlpha
    linarith [Real.pi_gt_three, s31cMerTubeSeamAngle_bounds.2, hLp0]
  have hα_pi : α_exit < Real.pi - 1 / 16 := by
    dsimp only [α_exit]; unfold s31cMerTubeSeamAlpha
    have : ell * e_seam ≤ 1 / 512 := by nlinarith only [hell_64, he_8, hell0, he0]
    linarith [swMidJ2_seamAngle_gt_fifth]
  obtain ⟨δ_w_lim, hδlim0, hδlim_max, _, _, hTorBuild⟩ :=
    swMidJ2_torus_connector4D hp sgn hμ0 (by linarith [hμ_le, hp.hεt0_pos]) hτm0 hτm64 hτ_lo.le
      (D.hTight p).2.1 (D.hTight p).2.2.1 hd0 hd16 hσ0 hσ1 hδdesc0 le_rfl hAng hPhi hCos he0 h4e_μ
      hα_52 hα_pi (by dsimp only [r_end]; linarith) (by dsimp only [r_end]; linarith) hδwmax0
  let δ_tor : ℝ := min δ_bridge δ_w_lim
  have hδtor0 : 0 < δ_tor := lt_min hδbr0 hδlim0
  have hδtor_max : δ_tor ≤ δ_w_max := (min_le_right _ _).trans hδlim_max
  obtain ⟨C_seam, hC_in, hC_out, hC_ann, hC_open⟩ := hBridge hδtor0 (min_le_left _ _)
  obtain ⟨T_tor, hT_in, hT_out, hT_ann, hT_open⟩ := hTorBuild hδtor0 (min_le_right _ _)
  -- Step 9: Flip `A` → `A_flip`, lift `C_seam` → `B_seam`, lift `T_tor` → `T_tor_M`:
  obtain ⟨A_flip, hAf_ann, hAf_open, hAf_in, hAf_out⟩ := cdx25B2_regular_annulus_flip A flipW
  obtain ⟨B_seam, hB_in, hB_out, hB_Dbox, hB_Room, hSep_AB, hB_car, hB_exact, hB_sph, hBox4_ret, hSep_BBox4⟩ :=
    swMidJ2_seamBridge_lift_and_box4_clear D (Room := Room) x j Sph' A A_flip flipW hAf_open
      hU_open hRet_sub hU_cd hU_bij hU_inj hT_inj hCompat Est hκ0 hκ_le_MT hκ_ge hTay
      hdbox hDbox_U hDbox_Room hDbox_fix' hDbox_oth hDbox_far4 hDbox_cone hA_open hFaceBall hFar4_box
      hδin0 hδin_δ0 hδin_inw htsrc0 (by linarith [htsrc_lt]) hδout0 hRout_lo
      (by linarith [hRout_lt, min_le_left (d_box / 2) (Est.ε₀ / 2), hdbox])
      hell0 hell_MT he0 he_ε0 he_e4 he_δ0 he_ell he_MT1024 he_κell he_inw1 he_inw2 he_box
      hδtor0
      (hδtor_max.trans (min_le_left _ _))
      (by linarith [hδtor_max.trans ((min_le_right _ _).trans (min_le_left _ _))])
      (by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 * Est.M_T)).mp
          (hδtor_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        linarith)
      (by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Est.M_T)).mp
          (hδtor_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        linarith)
      (by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Est.M_T)).mp
          (hδtor_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        linarith)
      C_seam hC_in hC_out hC_ann hC_open
  have hBox4_sub_Kenv : cdx25B2_torusBox4D 2 (α_exit + δ_tor) (2 * δ_tor) (1 + e_seam / 2) r_end ⊆ K_env := by
    intro z hz
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hδt_e4 : δ_tor ≤ e_box4 / 8 := hδtor_max.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hLp_e4 : ell * e_seam ≤ e_box4 / 4 := by nlinarith only [hell_64, he_e4_4, he0]
    exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, by dsimp only [α_exit] at h2; linarith,
      by linarith, by linarith, by dsimp only [r_end] at h5; linarith, rfl⟩
  obtain ⟨T_tor_M, hM_in, hM_out, hM_res, hM_Room, hM_A, hM_car, hM_exact, hM_sph, hSep_ME⟩ :=
    swMidJ2_lift_torusConnector_from02 D hCor x j Sph' A E T_tor
      hd0 hd16 hd_vinj hσ0 hσ1 hCos he0 h4e_μ
      (by dsimp only [r_end]; linarith) (by dsimp only [r_end]; linarith)
      hSph'_cor hA_cor hBox4_sub_Kenv hKenv_Vinj hKenv_Room hKenv_seamFix hKenv_oth hKenv_A hBox4_ret
      hWide_Vinj hE_in hE_dom hE_openCar (hE_avoid.mono_right subset_union_right)
      hT_in hT_out hT_ann hT_open
  -- Step 10: Splice `(A_flip, B_seam, T_tor_M, E)` directly via `SwRootWire_01.swRootWire_wide_coreEntry_of_four_annuli`:
  have hSep_B_cor : Disjoint (B_seam.F '' cdx25B_annulus) Z_cor :=
    (hDbox_fix0.mono_right subset_union_right).mono_left hB_Dbox
  have hSep_BM : Disjoint (B_seam.F '' cdx25B_openAnnulus) (T_tor_M.F '' cdx25B_annulus) :=
    (Disjoint.union_right (hSep_B_cor.mono_left (Set.image_mono fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩))
      hSep_BBox4).mono_right hM_res
  exact swRootWire_wide_coreEntry_of_four_annuli D.B x j Sph' flipW A_flip B_seam T_tor_M E
    (fun q => by
      rw [hAf_in q, hA_in]; rfl)
    (fun q => by
      rw [hAf_out q, hA_out, hB_in q]; rfl)
    (fun q => (hB_out q).trans (hM_in q).symm)
    hM_out
    hE_out
    hSep_AB
    (by rw [hAf_ann]; exact hM_A)
    (by rw [hAf_ann]; exact (hE_avoid.mono_right (subset_union_left.trans subset_union_left)).symm)
    hSep_BM
    ((hE_avoid.mono_right (subset_union_right.trans subset_union_left)).symm.mono_left hB_Dbox)
    hSep_ME
    (by rw [hAf_ann]; exact hA_car)
    hB_car
    hM_car
    hE_openCar
    (by rw [hAf_ann]; exact hA_exact)
    hB_exact
    hM_exact
    hE_exact
    (by rw [hAf_ann]; exact hA_sph)
    hB_sph
    hM_sph
    hE_sph
    (by rw [hAf_ann]; exact hA_small)
    ((hRsmall t).mono hB_Room)
    ((hRsmall t).mono hM_Room)
    hE_small

/-- **UNCONDITIONAL V15 SLOT-3 CLOSURE (`swMidJ2_v15_slot3_joint_uncond : V0D04JointCaseAR2BV3AndChildB`)**:
Zero assumptions (`k = 0`), strictly `[propext, Classical.choice, Quot.sound]`, preserving the
**original `(G, Sel)`** and constructing ONE jointly reserved body `D` outside `∀ x j`. -/
theorem swMidJ2_v15_slot3_joint_uncond : V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _ _ S1 hClearCL sep G Sel hCaseA
  obtain ⟨D, Room, hSpec, hCor⟩ :=
    swMidJ2_exists_joint_childA_and_childB_body Qv hLift hFull outCaps probe S1 hClearCL sep G Sel hCaseA
  exact ⟨G, Sel, D, hSpec, fun x j =>
    swMidJ2_wideCoreEntry_at_joint_reserved_body hFull probe hClearCL.1 D hCor x j⟩

/-- **Slot-1 + Slot-3 Unconditional Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Combines unconditional Slot-1 (`Sub24Prot_03B`) and our unconditional Slot-3 closure
(`swMidJ2_v15_slot3_joint_uncond`) to prove untouched frozen `Poincare4DModern.Core.hP1A_v3`
assuming ONLY Slot-2 (`V0D03StageAwareCaseAChoice_ClosedLoc`). -/
theorem swMidJ2_hP1A_v3_of_v15_caseA
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Prot_hP1A_v3_of_v15_caseA_and_joint hCaseA swMidJ2_v15_slot3_joint_uncond

end SwMidJ2Slot3Closure

#print axioms Poincare4DModern.Core.swMidJ2_wideCoreEntry_at_joint_reserved_body
#print axioms Poincare4DModern.Core.swMidJ2_v15_slot3_joint_uncond
#print axioms Poincare4DModern.Core.swMidJ2_hP1A_v3_of_v15_caseA

end Poincare4DModern.Core
