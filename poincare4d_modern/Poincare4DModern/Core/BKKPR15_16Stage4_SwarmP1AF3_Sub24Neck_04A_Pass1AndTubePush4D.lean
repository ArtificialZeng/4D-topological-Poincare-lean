import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03C_TrappedStage1Handoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04B1_Round1StepCPushDown4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 04A: Collar Shrink, Pass 1, & Normal Tube Pushout
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04A_Pass1AndTubePush4D`)

Provides the three geometric building blocks for the two-pass body-preserving repair:
1. `sub24Neck_collar_shrink_avoids_closed`: `B.Φ_col i '' parabLensBdry4D ⊆ outCaps.toF3S2.clean.carrierUnion`,
   so any closed envelope disjoint from `carrierUnion` is avoided on a shrunk collar `thickening ρ_c'`.
2. `sub24Neck_pass1_clear_dpBoxes`: Pass 1 clearing ALL `env.dp.dpBox p (2 * env.dp.r_p p)` inside
   `Shell(3/10)` while preserving `s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)` and `parabLensBdry2D`.
3. `sub24Neck_normal_radial_pushout_tube`: chart-generic closed-form normal radial pushout in
   `F_tube l` fixing the base coordinate `u` and fixing `parabLensBdry2D`, clearing
   `F '' (A_dom ×ˢ ClosedD2)` once `A_push ×ˢ {0}`, `frontier A_push ×ˢ ClosedD2`, and
   `(A_dom \ A_push) ×ˢ ClosedD2` are already avoided.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section CollarBoundaryClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma sub24Neck_baseCap0_sub_carrierUnion
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift) (α : Sub24BaseCapIdx Qv) :
    Set.range (sub24_baseCap0 outCaps α).disc.framing ⊆ outCaps.toF3S2.clean.carrierUnion := by
  rintro y hy; rcases α with ⟨k, isB⟩
  cases isB
  · exact Set.mem_iUnion.mpr ⟨k, Or.inl hy⟩
  · exact Set.mem_iUnion.mpr ⟨k, Or.inr hy⟩

lemma sub24Neck_parCap_sub_carrierUnion
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift} {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (c : Sub24ParCapIdx S1) :
    Set.range (C0.C_par c).disc.framing ⊆ outCaps.toF3S2.clean.carrierUnion := by
  let l := S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2
  let α := S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2
  have hho : |(if c.2 then -(8 * α) else 8 * α)| ≤ 1 / 2 := by
    cases c.2
    · exact extra05E_abs_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
    · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
  obtain ⟨e, _, hfr, _, _, _⟩ :=
    (sub24_baseCap0 outCaps (l, c.2)).swarmParSubCap_handle_control_v5
      (S1.parTorusSgn c.1.1 c.1.2.1 c.1.2.2) hho
      (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.1
      (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.2
  intro y hy
  rcases C0.hCpar_sub_orig c hy with ⟨p, rfl⟩
  rw [sub24_parCap0_framing_eq]
  exact sub24Neck_baseCap0_sub_carrierUnion outCaps (l, c.2) ⟨e p, (hfr p).symm⟩

/-- Every point on `B.Φ_col i '' parabLensBdry4D` lies on `outCaps.toF3S2.clean.carrierUnion`! -/
lemma sub24Neck_collar_bdry_sub_carrierUnion
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift} {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) (i : B.Idx) :
    B.Φ_col i '' parabLensBdry4D ⊆ outCaps.toF3S2.clean.carrierUnion := by
  rintro _ ⟨x, ⟨hx0, hx3, hx1, hx2⟩, rfl⟩
  rcases hx2 with hF | hG
  · have hxEq : x = parabSheetF (WithLp.toLp 2 ![x 1, (0 : ℝ)]) := by
      ext k; fin_cases k <;> simp [parabSheetF, hx0, hx3, hF]
    rw [hxEq, B.hΦ_sheetF i (x 1) 0 (by linarith [B.hδs0 i]) (by simp [(B.hδs0 i).le])]
    have hu_in : B.φ_F i (WithLp.toLp 2 ![x 1, (0 : ℝ)]) ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (B.hφF_ball i ⟨WithLp.toLp 2 ![x 1, (0 : ℝ)], ⟨by simp; linarith [B.hδs0 i], by simp [(B.hδs0 i).le]⟩, rfl⟩))
    rw [discCoreMap4D_eq_core _ ⟨_, hu_in⟩]
    exact sub24Neck_baseCap0_sub_carrierUnion outCaps (B.baseIdx i)
      ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.range_core_subset ⟨_, rfl⟩)
  · have hxEq : x = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), x 1]) := by
      ext k; fin_cases k <;> simp [parabSheetG, hx0, hx3, hG]
    rw [hxEq, B.hΦ_sheetG i 0 (x 1) (by linarith [B.hδs0 i]) (by simp [(B.hδs0 i).le])]
    have hu_in : B.φ_G i (WithLp.toLp 2 ![(0 : ℝ), x 1]) ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (B.hφG_ball i ⟨WithLp.toLp 2 ![(0 : ℝ), x 1], ⟨by simp [(B.hδs0 i).le], by simp; linarith [B.hδs0 i]⟩, rfl⟩))
    rw [discCoreMap4D_eq_core _ ⟨_, hu_in⟩]
    exact sub24Neck_parCap_sub_carrierUnion C0 (B.parIdx i)
      ((C0.C_par (B.parIdx i)).disc.range_core_subset ⟨_, rfl⟩)

/-- Shrinking `B.ρ_c i` to `0 < ρ_c' ≤ B.ρ_c i` makes `B.Φ_col i '' thickening ρ_c' parabLensBdry4D`
disjoint from ANY closed `K_env` disjoint from `outCaps.toF3S2.clean.carrierUnion`! -/
lemma sub24Neck_collar_shrink_avoids_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift} {Z_slab : Set M}
    {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) (i : B.Idx)
    {K_env : Set M} (hK_cl : IsClosed K_env)
    (hK_disj : Disjoint K_env outCaps.toF3S2.clean.carrierUnion) :
    ∃ ρ_c' : ℝ, 0 < ρ_c' ∧ ρ_c' ≤ B.ρ_c i ∧ ρ_c' < 1 / 4 ∧
      Disjoint (B.Φ_col i '' Metric.thickening ρ_c' parabLensBdry4D) K_env := by
  let U : Set Euc4 := Metric.thickening (B.ρ_c i) parabLensBdry4D ∩ B.Φ_col i ⁻¹' K_envᶜ
  have hU_open : IsOpen U :=
    ((B.hΦ_sm i).continuousOn.mono (Metric.thickening_mono (B.hρc_lt_hi i).le _)).isOpen_inter_preimage
      Metric.isOpen_thickening hK_cl.isOpen_compl
  have hBdry_sub_U : parabLensBdry4D ⊆ U := fun x hx =>
    ⟨Metric.self_subset_thickening (B.hρc0 i) _ hx,
     Set.disjoint_left.mp hK_disj.symm (sub24Neck_collar_bdry_sub_carrierUnion B i ⟨x, hx, rfl⟩)⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hU_open hBdry_sub_U
  refine ⟨min δ (B.ρ_c i), lt_min hδ0 (B.hρc0 i), min_le_right _ _,
    (min_le_right _ _).trans_lt ((B.hρc_lt_hi i).trans (B.hρhi_lt i)), ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
  exact (hδ_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2

end CollarBoundaryClear

section Pass1ClearDpBoxes

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **Pass 1 (`sub24Neck_pass1_clear_dpBoxes`)**: Given a raw collar fill `B.f_raw i` inside
`Shell(1/4)`, clears ALL `env.dp.dpBox p (2 * env.dp.r_p p)` (`∀ p : Sub24NeckDpSet Qv`),
staying strictly inside `Shell(3/10)` while fixing `parabLensBdry2D` and preserving
`s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)`. -/
theorem sub24Neck_pass1_clear_dpBoxes
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (T : Sub24NeckTrappedStage1 η_fill Qv hLift outCaps probe ownProbe ε)
    {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps T.S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps T.S1 Z_slab C0) (i : B.Idx) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D)
        (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪
          ⋃ p : Sub24NeckDpSet Qv, T.env.dp.dpBox p (2 * T.env.dp.r_p p)) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ p)) <
          (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  classical
  let env := T.env
  let dp := env.dp
  let p₀ := (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR0 : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let U_310 : Set M := {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * R}
  have hU310_open : IsOpen U_310 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let K_1140 : Set M := {y : M | dist (r p₀) (r y) ≤ (11 / 40 : ℝ) * R}
  have hK1140_cpt : IsCompact K_1140 := by
    have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall (r p₀) ((11 / 40 : ℝ) * R) =
        Set.Ici (0 : ℝ) ∩ Metric.closedBall ((r p₀) : ℝ) ((11 / 40 : ℝ) * R) := by
      ext z; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
      · rintro ⟨hz0, hzB⟩; exact ⟨⟨z, hz0⟩, hzB, rfl⟩
    have hBall_cpt : IsCompact (Metric.closedBall (r p₀) ((11 / 40 : ℝ) * R)) :=
      Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
        (hsub ▸ (isCompact_closedBall ((r p₀) : ℝ) ((11 / 40 : ℝ) * R)).inter_left isClosed_Ici)
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have hPre := (isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩).isCompact_preimage hBall_cpt
    exact hPre.of_isClosed_subset (isClosed_le (continuous_const.dist P.continuous_r) continuous_const)
      fun y hy => by rw [Set.mem_preimage, Metric.mem_closedBall, dist_comm]; exact hy
  let S_dp : Set (Sub24NeckDpSet Qv) := {p | (dp.dpBox p (3 * dp.r_p p) ∩ K_1140).Nonempty}
  have hSdp_fin : S_dp.Finite := dp.hBox_lf.finite_nonempty_inter_compact hK1140_cpt
  have hSdp_in_U310 : ∀ p ∈ S_dp, dp.dpBox p (3 * dp.r_p p) ⊆ U_310 := by
    intro p ⟨y₁, hy₁B, hy₁K⟩ y₂ hy₂B
    have h1 : dist (r p₀) (r y₁) < (28 / 100 : ℝ) * R := lt_of_le_of_lt hy₁K (by linarith)
    have hη₁ : extra05_r1SlabClearRadius η_fill (r y₁) < (1 + (28 / 100 : ℝ) / 12) * R :=
      s24c_r1SlabClear_le_of_shell h1
    have hd12 : dist (r y₁) (r y₂) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
      have h := (dp.hBox_small p y₁ hy₁B y₂ hy₂B).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
      rwa [s24c_r1PreSlab2_eq_div] at h
    have htri := dist_triangle (r p₀) (r y₁) (r y₂)
    change dist (r p₀) (r y₂) < (3 / 10 : ℝ) * R; linarith
  let K_far_dp : Set M := ⋃ p : Sub24NeckDpSet Qv, ⋃ (_ : p ∉ S_dp), dp.dpBox p (3 * dp.r_p p)
  have hKfar_cl : IsClosed K_far_dp :=
    (dp.hBox_lf.subset fun p => by rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact hy').isClosed_iUnion
      fun p => isClosed_iUnion_of_finite fun _ => (dp.isCompact_dpBox p le_rfl).isClosed
  have hBaseObs_cl : IsClosed (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)) :=
    s24cBaseObs_isClosed Qv hLift hFull (sub24Neck_narrowShellUnion_isClosed Qv hFull.cornerChart_lf)
  have hDpAll_cl : IsClosed (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (3 * dp.r_p p)) :=
    dp.hBox_lf.isClosed_iUnion fun p => (dp.isCompact_dpBox p le_rfl).isClosed
  have hDpAll_disj_car : Disjoint (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (3 * dp.r_p p))
      outCaps.toF3S2.clean.carrierUnion :=
    disjoint_iUnion_left.mpr fun p => (dp.hBox_disj_Z p).mono_right
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left))
  obtain ⟨ρ_c', hρc'0, hρc'_le, hρc'_14, hCol_disj_dp⟩ :=
    sub24Neck_collar_shrink_avoids_closed B i hDpAll_cl hDpAll_disj_car
  have hTh_sub : Metric.thickening ρ_c' parabLensBdry4D ⊆ Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
    Metric.thickening_mono (hρc'_le.trans (B.hρc_lt_hi i).le) _
  let K_full : Set M := s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪ K_far_dp
  have hKfull_cl : IsClosed K_full := hBaseObs_cl.union hKfar_cl
  have hNar_sub_par : sub24NeckNarrowShellUnion Qv ⊆ s24cParTorusShellUnion Qv :=
    Set.iUnion_mono fun k => Set.image_mono fun _ hz => hz.1
  have hBase_mono : s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ⊆ s24cBaseObs Qv (s24cParTorusShellUnion Qv) :=
    fun _ hy => by rcases hy with h1 | h2; exact Or.inl h1; exact Or.inr (hNar_sub_par h2)
  have hBase_sub_stage1 : s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ⊆
      s24cStage1Obs Qv hLift T.S1 (s24cParTorusShellUnion Qv) :=
    fun _ hy => Or.inl (Or.inl (hBase_mono hy))
  have hBase_sub_body : s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ⊆ extra05_bodyAndNeckSlabObs Qv :=
    s24cBaseObs_subset_bodyAndNeckSlab Qv hLift hNar_sub_par
  have hCol_disj_Kfull : Disjoint (B.Φ_col i '' Metric.thickening ρ_c' parabLensBdry4D) K_full :=
    Disjoint.union_right
      ((B.hCol_disj_stage1Obs i).mono (Set.image_mono hTh_sub) hBase_sub_stage1)
      (hCol_disj_dp.mono_right (Set.iUnion_mono fun p => Set.iUnion_subset fun _ => Subset.rfl))
  have hf_raw_disj_Kfar : Disjoint (B.f_raw i '' parabLens2D) K_far_dp := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hKf
    rcases Set.mem_iUnion.mp hKf with ⟨p, hp⟩; rcases Set.mem_iUnion.mp hp with ⟨hpNot, hyB⟩
    exact hpNot ⟨B.f_raw i q, hyB, le_of_lt ((B.hf_raw_shell i q hq).trans (by linarith))⟩
  let P_pts : Set M := Subtype.val '' S_dp
  have hCol_disj_P : Disjoint (B.Φ_col i '' Metric.thickening ρ_c' parabLensBdry4D) P_pts :=
    hCol_disj_dp.mono_right (by
      rintro _ ⟨p, _, rfl⟩
      exact Set.mem_iUnion.mpr ⟨p, 0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos p]),
        mem_closedBall_self (by linarith [dp.hrp_pos p])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 p⟩)
  obtain ⟨f₀, hf₀_cont, hf₀_bdry, hf₀_disj, hf₀_shell⟩ :=
    s24c_resmooth_miss_finite_pts P.continuous_r (c := 3 / 10) (L := 1 / 12)
      (by norm_num) (by norm_num) (by norm_num) (s24c_r1SlabClear_lipschitz η_fill)
      hKfull_cl (hSdp_fin.image Subtype.val) hρc'0 hρc'_14
      ((B.hΦ_sm i).mono hTh_sub) ((B.hΦ_inj i).mono hTh_sub) (fun z hz => B.hΦ_bij i z (hTh_sub hz))
      hCol_disj_Kfull hCol_disj_P
      (fun y hy => (B.hCol_shell i y (Set.image_mono hTh_sub hy)).trans (by linarith))
      (B.hf_raw_cont i) (B.hf_raw_bdry i)
      (Disjoint.union_right ((B.hf_raw_disj_bodyNeckSlab i).mono_right hBase_sub_body) hf_raw_disj_Kfar)
      (fun q hq => (B.hf_raw_shell i q hq).trans (by linarith))
  -- Induct over `done ⊆ hSdp_fin.toFinset`, clearing `dpBox p (2 * r_p p)` one at a time.
  let S_fin : Finset (Sub24NeckDpSet Qv) := hSdp_fin.toFinset
  have hInd : ∀ done : Finset (Sub24NeckDpSet Qv), done ⊆ S_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ q ∈ parabLensBdry2D, f q = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (K_full ∪ (⋃ p ∈ done, dp.dpBox p (2 * dp.r_p p)) ∪
            Subtype.val '' ((S_fin \ done : Finset (Sub24NeckDpSet Qv)) : Set (Sub24NeckDpSet Qv))) ∧
        (∀ q ∈ parabLens2D, dist (r p₀) (r (f q)) < (3 / 10 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _; refine ⟨f₀, hf₀_cont, hf₀_bdry, ?_, hf₀_shell⟩
      refine hf₀_disj.mono_right ?_
      rintro y ((hK | hE) | ⟨p, hp, rfl⟩)
      · exact Or.inl hK
      · simp at hE
      · exact Or.inr ⟨p, hSdp_fin.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1, rfl⟩
    | @insert p s hp_not ih =>
      intro hsub
      have hpS : p ∈ S_dp := hSdp_fin.mem_toFinset.mp (hsub (Finset.mem_insert_self p s))
      obtain ⟨f, hf_c, hf_b, hf_d, hf_s⟩ := ih (fun q hq => hsub (Finset.mem_insert_of_mem hq))
      let K_av : Set M := K_full ∪ (⋃ q ∈ s, dp.dpBox q (2 * dp.r_p q)) ∪
        Subtype.val '' ((S_fin \ insert p s : Finset (Sub24NeckDpSet Qv)) : Set (Sub24NeckDpSet Qv))
      have hKav_cl : IsClosed K_av :=
        (hKfull_cl.union (s.finite_toSet.isClosed_biUnion fun q _ => (dp.isCompact_dpBox q (by linarith [dp.hrp_pos q])).isClosed)).union
          (((S_fin \ insert p s).finite_toSet.image Subtype.val).isClosed)
      let scaleF : Euc4 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((2 * dp.r_p p) • euc4SndCLM))
      let F_p : Euc4 → M := fun z => dp.Ψ p (scaleF z)
      let UF : Set Euc4 := scaleF ⁻¹' (euc2ProdToEuc4 '' (Metric.ball (0 : Euc 2) (3 * dp.r_p p) ×ˢ
        Metric.ball (0 : Euc 2) (3 * dp.r_p p)))
      have hUF_open : IsOpen UF := by
        have hEq : UF = scaleF ⁻¹' (euc4ToEuc2Prod ⁻¹' (Metric.ball (0 : Euc 2) (3 * dp.r_p p) ×ˢ Metric.ball (0 : Euc 2) (3 * dp.r_p p))) := by
          ext z; simp only [UF, Set.mem_preimage, Set.mem_image]; constructor
          · rintro ⟨⟨u, v⟩, huv, hEq⟩; rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]; exact huv
          · intro hz; exact ⟨euc4ToEuc2Prod (scaleF z), hz, euc2ProdToEuc4_euc4ToEuc2Prod _⟩
        rw [hEq]
        exact ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
          (euc4FstCLM.continuous.prodMk euc4SndCLM.continuous)).preimage scaleF.continuous
      have hUF_sub_dom : scaleF '' UF ⊆ Metric.ball (0 : Euc4) (dp.R_dom p) := by
        rintro _ ⟨z, ⟨⟨u, v⟩, ⟨hu, hv⟩, hEq⟩, rfl⟩
        rw [← hEq, mem_ball_zero_iff]
        linarith [sub24Neck_euc2Prod_norm_le_add u v, mem_ball_zero_iff.mp hu, mem_ball_zero_iff.mp hv, dp.h6rp_lt p]
      have hScale_eval : ∀ z : Euc4,
          scaleF z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (2 * dp.r_p p) • (euc4ToEuc2Prod z).2) :=
        fun _ => rfl
      have hScale_uv : ∀ u v : Euc 2,
          scaleF (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, (2 * dp.r_p p) • v) := fun u v => by
        rw [hScale_eval, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hScale_bij : Function.Bijective scaleF := by
        have h2r : (2 * dp.r_p p) ≠ 0 := by linarith [dp.hrp_pos p]
        constructor
        · intro z₁ z₂ hEq
          rw [hScale_eval, hScale_eval] at hEq
          have h12 := congrArg euc4ToEuc2Prod hEq
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h12
          rcases Prod.mk.inj h12 with ⟨h1, h2⟩
          have h2' : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := smul_right_injective (Euc 2) h2r h2
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
          exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2')
        · intro w
          refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (2 * dp.r_p p)⁻¹ • (euc4ToEuc2Prod w).2), ?_⟩
          rw [hScale_uv, smul_smul, mul_inv_cancel₀ h2r, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hFp_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_p UF :=
        (dp.hΨ_cd p).comp scaleF.contDiff.contMDiff.contMDiffOn fun z hz => hUF_sub_dom ⟨z, hz, rfl⟩
      have hFp_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_p z) ∘ F_p) z) := by
        intro z hz
        let e := chartAt Euc4 (dp.Ψ p (scaleF z))
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ dp.Ψ p) (scaleF z) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := dp.Ψ p (scaleF z))).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (scaleF z)
            ((dp.hΨ_cd p).contMDiffAt (Metric.isOpen_ball.mem_nhds (hUF_sub_dom ⟨z, hz, rfl⟩)))
        have hΨ_diff : DifferentiableAt ℝ (e ∘ dp.Ψ p) (scaleF z) :=
          (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        change Function.Bijective (fderiv ℝ ((e ∘ dp.Ψ p) ∘ scaleF) z)
        rw [fderiv_comp z hΨ_diff scaleF.differentiableAt, scaleF.fderiv]
        exact (dp.hΨ_bij p (scaleF z) (hUF_sub_dom ⟨z, hz, rfl⟩)).comp hScale_bij
      have hBox_eq : F_p '' (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) (2 * dp.r_p p) ×ˢ
          Metric.closedBall (0 : Euc 2) 1)) = dp.dpBox p (2 * dp.r_p p) := by
        ext y; constructor
        · rintro ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          refine ⟨_, ⟨(u, (2 * dp.r_p p) • v), ⟨hu, ?_⟩, rfl⟩, by change dp.Ψ p _ = dp.Ψ p (scaleF _); rw [hScale_uv]⟩
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [dp.hrp_pos p])]
          nlinarith [mem_closedBall_zero_iff.mp hv, dp.hrp_pos p]
        · rintro ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
          have h2r : 0 < 2 * dp.r_p p := by linarith [dp.hrp_pos p]
          refine ⟨euc2ProdToEuc4 (u, (2 * dp.r_p p)⁻¹ • w), ⟨(u, (2 * dp.r_p p)⁻¹ • w), ⟨hu, ?_⟩, rfl⟩, ?_⟩
          · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2r.le), inv_mul_le_iff₀ h2r]
            simpa [mem_closedBall_zero_iff] using hw
          · change dp.Ψ p (scaleF _) = dp.Ψ p _
            rw [hScale_uv, smul_smul, mul_inv_cancel₀ h2r.ne', one_smul]
      have hB0_sub : euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) (2 * dp.r_p p) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF := by
        rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
        refine ⟨(u, (2 * dp.r_p p) • v), ⟨Metric.closedBall_subset_ball (by linarith [dp.hrp_pos p]) hu, ?_⟩,
          (hScale_uv u v).symm⟩
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [dp.hrp_pos p])]
        nlinarith [mem_closedBall_zero_iff.mp hv, dp.hrp_pos p]
      have hBox_disj_Kav : Disjoint (dp.dpBox p (2 * dp.r_p p)) K_av := by
        have h3_sub := dp.dpBox_mono p (by linarith [dp.hrp_pos p] : 2 * dp.r_p p ≤ 3 * dp.r_p p)
        refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
          ((dp.hBox_disj_baseObs p).mono h3_sub hBase_mono)
          (disjoint_iUnion_right.mpr fun q => disjoint_iUnion_right.mpr fun hqNot =>
            (dp.hBox_pw (show p ≠ q from fun hEq => hqNot (hEq ▸ hpS))).mono_left h3_sub))
          (disjoint_iUnion₂_right.mpr fun q hqs =>
            (dp.hBox_pw (show p ≠ q from fun hEq => hp_not (hEq ▸ hqs))).mono h3_sub
              (dp.dpBox_mono q (by linarith [dp.hrp_pos q])))) ?_
        rw [Set.disjoint_left]; rintro _ hyp ⟨q, hq, rfl⟩
        have hpq : p ≠ q := fun hEq => (Finset.mem_sdiff.mp hq).2 (hEq ▸ Finset.mem_insert_self p s)
        exact Set.disjoint_left.mp (dp.hBox_pw hpq) (h3_sub hyp)
          ⟨0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos q]), mem_closedBall_self (by linarith [dp.hrp_pos q])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 q⟩
      have hBdry_miss : Disjoint (f '' parabLensBdry2D) (dp.dpBox p (2 * dp.r_p p)) := by
        rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hyB
        rw [hf_b q hq] at hyB
        have hInCar : B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) ∈ outCaps.toF3S2.clean.carrierUnion :=
          sub24Neck_collar_bdry_sub_carrierUnion B i ⟨_, ⟨rfl, rfl, hq.1, hq.2⟩, rfl⟩
        exact Set.disjoint_left.mp hDpAll_disj_car
          (Set.mem_iUnion.mpr ⟨p, dp.dpBox_mono p (by linarith [dp.hrp_pos p]) hyB⟩) hInCar
      have hMiss_0 : F_p (euc2ProdToEuc4 (0, 0)) ∉ f '' parabLens2D := by
        have h0 : F_p (euc2ProdToEuc4 (0, 0)) = p.1 := by
          have : scaleF (euc2ProdToEuc4 (0, 0)) = 0 := by
            rw [show euc2ProdToEuc4 (0, 0) = 0 from euc2ProdToEuc4CLM.map_zero, scaleF.map_zero]
          change dp.Ψ p (scaleF _) = p.1; rw [this]; exact dp.hΨ_0 p
        rw [h0]; intro hmem
        exact Set.disjoint_left.mp hf_d hmem (Or.inr ⟨p, Finset.mem_sdiff.mpr ⟨hSdp_fin.mem_toFinset.mpr hpS, hp_not⟩, rfl⟩)
      obtain ⟨_, f', _, hf'_c, hf'_b, hf'_d, hf'_s, _⟩ :=
        s24c_clear_localFill_ball_one hUF_open hFp_cd hFp_bij (by linarith [dp.hrp_pos p]) hB0_sub
          (fun z₁ hz₁ z₂ hz₂ hEq => hScale_bij.1 (dp.hΨ_inj p (hUF_sub_dom ⟨z₁, hB0_sub hz₁, rfl⟩)
            (hUF_sub_dom ⟨z₂, hB0_sub hz₂, rfl⟩) hEq))
          hKav_cl hU310_open (hBox_eq.symm ▸ hBox_disj_Kav)
          (hBox_eq.symm ▸ (dp.dpBox_mono p (by linarith [dp.hrp_pos p])).trans (hSdp_in_U310 p hpS))
          hf_c (hf_d.mono_right fun y hy => by
            rcases hy with (h1 | h2) | ⟨q, hq, rfl⟩
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨q, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1,
                fun hqs => (Finset.mem_sdiff.mp hq).2 (Finset.mem_insert_of_mem hqs)⟩, rfl⟩)
          (by rintro _ ⟨q, hq, rfl⟩; exact hf_s q hq) (hBox_eq.symm ▸ hBdry_miss) hMiss_0
      refine ⟨f', hf'_c, fun q hq => (hf'_b q hq).trans (hf_b q hq), ?_, fun q hq => hf'_s ⟨q, hq, rfl⟩⟩
      refine hf'_d.mono_right ?_
      rw [hBox_eq]
      rintro y ((hK | hU) | hP)
      · exact Or.inl (Or.inl (Or.inl hK))
      · rcases Set.mem_iUnion₂.mp hU with ⟨q, hq, hyq⟩
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact Or.inr hyq
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨q, hqs, hyq⟩)))
      · exact Or.inl (Or.inr hP)
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ := hInd S_fin Finset.Subset.rfl
  refine ⟨f₁, hf₁_c, hf₁_b, ?_, hf₁_s⟩
  refine hf₁_d.mono_right ?_
  rintro y (hB | hDp)
  · exact Or.inl (Or.inl (Or.inl hB))
  · rcases Set.mem_iUnion.mp hDp with ⟨p, hyp⟩
    by_cases hp : p ∈ S_dp
    · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hSdp_fin.mem_toFinset.mpr hp, hyp⟩))
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp,
        dp.dpBox_mono p (by linarith [dp.hrp_pos p]) hyp⟩⟩)))

end Pass1ClearDpBoxes

#print axioms sub24Neck_collar_shrink_avoids_closed
#print axioms sub24Neck_pass1_clear_dpBoxes

end Poincare4DModern.Core
