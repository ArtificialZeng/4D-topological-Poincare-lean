import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02_CloseChildAPiece1_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_33_VerticalSlabObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperSpec4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 03A: Formal Obstruction 21 (Refutation of V1 Universal Outer-Gap Clause)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_03A_Obstruction21Audit4D`)

Honest Slot-#3 attacker audit (`CLAUDE_LEAD_MSG_28` §2.2): proves **Formal Obstruction 21**,
showing that the universal `∀ q` outer radial-gap clause `hEntry_and_corridor_clear_body.2.1`
inherited from `R2BSub25ChildAShellSpec` (`R2B_09A`) — and STILL retained by:
- `CdxAstra25TaperInputs` / `CdxAstra25TaperSpec` (`CdxAstra25_TaperSpec4D`),
- `ChildATapShellSpec` (`ChildATap_02`), and
- `ChildATapBumpedCaseASpec` (`ChildATap_02`)

is **uninhabitable for small `ε_s`** on **EVERY** positive-genus `Body : Extra05ESub25BodyData G`!

By contrast, `R2BSub25ChildAShellSpecV3`, `Cdx25p1ChildAPathSpec`, and our upgraded
`ChildATapPathSpecV3` (`ChildATap_03B`) drop `hEntry_and_corridor_clear_body.2.1` and survive.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Obstruction21

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Strengthens `cdx25p1_body_retains_outer_tail`: on ANY `Body : Extra05ESub25BodyData G` and ANY
branch `opp`, the retained outer tail `(C', a)` (`a < 1`) also avoids `(S1.T opp.1).thickening`
strictly inside `{a ≤ ‖p.1‖ < 1}`. -/
theorem childATap_03a_body_retains_outer_tail_clear_stage1
    (Body : Extra05ESub25BodyData G)
    (opp : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ∃ (C' : SmoothCap4D (extra05E_sub25_parBdry opp)) (a : ℝ), a < 1 ∧
      Set.range C'.disc.framing ⊆ Set.range (G.C opp).disc.framing ∧
      (∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p ∈ (Body.branch opp).bodyEnv) ∧
      (∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        C'.disc.framing p ∉ (S1.T opp.1).stage.toThickened.thickening) := by
  classical
  cases h : Body.branch opp with
  | embedded E =>
    refine ⟨E.C, 0, zero_lt_one, E.hSub_G, fun p _ => ⟨p, rfl⟩, fun p _ hp1 => ?_⟩
    exact Set.disjoint_left.mp E.hOpen_lower ⟨p, mem_ball_zero_iff.mpr hp1, rfl⟩
  | punctured Q =>
    let S : Set ℝ := insert 0 (Set.range fun j : Fin Q.g => ‖Q.u j‖ + Q.δ j)
    have hS : IsCompact S := (Set.finite_range _).isCompact.insert 0
    obtain ⟨a, ha, hmax⟩ := hS.exists_isMaxOn ⟨0, mem_insert _ _⟩ continuous_id.continuousOn
    have ha1 : a < 1 := by
      rcases ha with ha | ⟨j, rfl⟩
      · simpa using ha ▸ (zero_lt_one : (0 : ℝ) < 1)
      · exact Q.hu_in j
    have hge_all : ∀ (p : StandardHandle), a ≤ ‖(p.1 : Euc 2)‖ →
        ∀ j : Fin Q.g, Q.δ j ≤ ‖(p.1 : Euc 2) - Q.u j‖ := fun p hp j => by
      have hj : ‖Q.u j‖ + Q.δ j ≤ a :=
        hmax (show ‖Q.u j‖ + Q.δ j ∈ S from mem_insert_of_mem _ ⟨j, rfl⟩)
      linarith [norm_sub_norm_le (p.1 : Euc 2) (Q.u j)]
    refine ⟨Q.C, a, ha1, Q.hSub_G, fun p hp => Or.inl ⟨p, hge_all p hp, rfl⟩, fun p hp hp1 => ?_⟩
    exact Set.disjoint_left.mp Q.hC_punc_lower ⟨p, ⟨mem_ball_zero_iff.mpr hp1, hge_all p hp⟩, rfl⟩

/-- Every point of `s2bShellPinched ... '' swarmFullThickTorus4D` satisfies
`‖torusThickInvV z‖ ≤ 1 + (17 / 16) * ε_s < 1 + (5 / 4) * ε_s`. -/
theorem childATap_03a_shell_normV_le
    (isB : Bool) {τ φ s ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) :
    ‖torusThickInvV z‖ ≤ 1 + (17 / 16 : ℝ) * ε_s := by
  rcases hz with ⟨_, ⟨θ_w, φ_w, v_w, hθw, hφw, hvw_n, rfl⟩, rfl⟩
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hvw0 : |v_w 0| < 2 := ((childATap_abs_coord_le_norm v_w 0).trans hvw_n).trans_lt (by norm_num)
  have hvw1 : |v_w 1| < 2 := ((childATap_abs_coord_le_norm v_w 1).trans hvw_n).trans_lt (by norm_num)
  set wv := tgReflY2D (!sgn) v_w
  have hwv_n : ‖wv‖ ≤ 1 := by
    have hsq : ‖wv‖ ^ 2 = ‖v_w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : wv 0 = v_w 0 := rfl
      have h1 : wv 1 = if !sgn then v_w 1 else -v_w 1 := rfl
      rw [h0, h1]; split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg wv, norm_nonneg v_w]
  have hwv0_abs : |wv 0| ≤ 1 := (childATap_abs_coord_le_norm wv 0).trans hwv_n
  have hrad_sh := hp.rad_bounds (w0 := wv 0) (by linarith)
  have hnorm_eq :
      ‖torusThickInvV (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusThickMap θ_w φ_w v_w))‖ =
        1 + ε_s + ε_t0 * wv 0 := by
    unfold s2bShellPinched; rw [s2bPinchTorus_on_thick hvw1]
    have hφp : ‖s2bPinch2D φ_w‖ = 1 := by rw [norm_s2bPinch2D, hφw]
    have ha_n : ‖rotAngle2D (τ + ε_t1 * wv 1) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hb_n : ‖rotAngle2D φ (-θ_w)‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθw]
    have hc_n : ‖rotAngle2D s (s2bPinch2D φ_w)‖ = 1 := by rw [norm_rotAngle2D, hφp]
    cases isB
    · change ‖torusThickInvV (s2bShellMidA τ φ s ε_s ε_t0 ε_t1 sgn _)‖ = _
      rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθw hφp hvw0 hvw1]
      set vs := (1 + ε_s + ε_t0 * wv 0) • rotAngle2D s (s2bPinch2D φ_w)
      have hvn : ‖vs‖ = 1 + ε_s + ε_t0 * wv 0 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad_sh.1]), hc_n, mul_one]
      obtain ⟨_, _, hV', _⟩ := torusThickInv_leftInverse_open ha_n hb_n
        (((childATap_abs_coord_le_norm vs 0).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
        (((childATap_abs_coord_le_norm vs 1).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
      rw [hV', hvn]
    · change ‖torusThickInvV (s2bShellMidB τ φ s ε_s ε_t0 ε_t1 sgn _)‖ = _
      rw [s2bShellMidB_on_thick _ _ _ _ _ _ sgn hθw hφp hvw0 hvw1]
      set vs := (-(1 + ε_s + ε_t0 * wv 0)) • rotAngle2D s (s2bPinch2D φ_w)
      have hvn : ‖vs‖ = 1 + ε_s + ε_t0 * wv 0 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hrad_sh.1]), hc_n, mul_one]
      obtain ⟨_, _, hV', _⟩ := torusThickInv_leftInverse_open hb_n ha_n
        (((childATap_abs_coord_le_norm vs 0).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
        (((childATap_abs_coord_le_norm vs 1).trans_eq hvn).trans_lt (by linarith [hrad_sh.2.2]))
      rw [hV', hvn]
  rw [hnorm_eq]
  nlinarith [(abs_le.mp hwv0_abs).2, hp.hεt0_pos, hεt0_le]

private def childATap_03a_baseAtt : attachingRegion :=
  ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩),
   mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩

private lemma childATap_03a_basis_inv (isB : Bool) :
    let z₀ : Euc4 := if !isB then torusBasisBMap childATap_03a_baseAtt else torusBasisAMap childATap_03a_baseAtt
    z₀ ∈ torusThickOpenDom ∧
    ‖torusThickInvV z₀‖ = 1 ∧
    |torusThickInvV z₀ 1| < 1 / 4 ∧
    (1 / 16 : ℝ) < ‖torusThickInvTheta z₀ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z₀ - torusBaseE0‖ ^ 2 := by
  intro z₀
  have hanti_sub : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusAntiE0, torusBaseE0]; norm_num
  cases isB
  · have hz_eq : z₀ = torusThickMap torusAntiE0 torusBaseE0 torusAntiE0 := by
      dsimp only [z₀, torusBasisBMap, childATap_03a_baseAtt]; simp [rotAngle2D_zero]
    rw [hz_eq]
    obtain ⟨hTh, hPh, hV⟩ := torusThickInv_leftInverse norm_torusAntiE0 norm_torusBaseE0 norm_torusAntiE0.le
    refine ⟨torusThickMap_mem_openDom norm_torusAntiE0 norm_torusBaseE0 norm_torusAntiE0.le,
      by rw [hV, norm_torusAntiE0], by rw [hV]; simp [torusAntiE0], ?_⟩
    rw [hTh, hPh, hanti_sub, sub_self, norm_zero]; norm_num
  · have hz_eq : z₀ = torusThickMap torusBaseE0 torusAntiE0 torusBaseE0 := by
      dsimp only [z₀, torusBasisAMap, childATap_03a_baseAtt]; simp [rotAngle2D_zero]
    rw [hz_eq]
    obtain ⟨hTh, hPh, hV⟩ := torusThickInv_leftInverse norm_torusBaseE0 norm_torusAntiE0 norm_torusBaseE0.le
    refine ⟨torusThickMap_mem_openDom norm_torusBaseE0 norm_torusAntiE0 norm_torusBaseE0.le,
      by rw [hV, norm_torusBaseE0], by rw [hV]; simp [torusBaseE0], ?_⟩
    rw [hTh, hPh, hanti_sub, sub_self, norm_zero]; norm_num

/-- Core pullback curve lemma for Obstruction 21: for ANY `Body : Extra05ESub25BodyData G`, ANY
positive-genus puncture `(x, j)` (`y := (Body.branch x).target j`, `opp := s2bOppBranch y`), ANY
opposite collar transition `tr`, and ANY `r_near_max < 1`, constructs a continuous curve
`q : [r₁, 1] → tr.W_col` along `(Body.branch opp).bodyEnv` staying inside
`{r_near_max < ‖fst q‖, ‖snd q‖ < 15/16, |torusThickInvV (tr.H q) 1| < 1/4}` with
`‖torusThickInvV (tr.H (q 1))‖ = 1` and `1 < ‖torusThickInvV (tr.H (q r₁))‖`. -/
theorem childATap_03a_exists_body_pullback_curve
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    {V_inj : Set Euc4}
    (hVinj_inj : Set.InjOn ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
      (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1) V_inj)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
        (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1)
      V_inj (G.C (s2bOppBranch ((Body.branch x).target j)))
      (!((Body.branch x).target j).2.1.isRight))
    {r_near_max : ℝ} (hrn_lt1 : r_near_max < 1) :
    let y := (Body.branch x).target j
    let opp := s2bOppBranch y
    ∃ (r₁ : ℝ) (q : ℝ → Euc4), 0 ≤ r₁ ∧ r₁ < 1 ∧
      ContinuousOn q (Set.Icc r₁ 1) ∧
      (∀ r ∈ Set.Icc r₁ 1,
        q r ∈ tr.W_col ∧
        r_near_max < ‖euc4FstCLM (q r)‖ ∧
        ‖euc4SndCLM (q r)‖ < 15 / 16 ∧
        |torusThickInvV (tr.H (q r)) 1| < 1 / 4) ∧
      (∀ r ∈ Set.Ico r₁ 1,
        ‖euc4FstCLM (q r)‖ < 1 ∧
        (G.C opp).disc.extMap (q r) ∈ (Body.branch opp).bodyEnv) ∧
      ‖torusThickInvV (tr.H (q 1))‖ = 1 ∧
      1 < ‖torusThickInvV (tr.H (q r₁))‖ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let y := (Body.branch x).target j
  let opp := s2bOppBranch y
  let t := s2bParBranchTorusIdx y
  let T := (S1.t t.1).torusMap t.2.1
  let isB := y.2.1.isRight
  obtain ⟨C', a, ha1, hSub, hKeep, hNoS1⟩ := childATap_03a_body_retains_outer_tail_clear_stage1 Body opp
  let p₀ : StandardHandle := childATap_03a_baseAtt.1
  let z₀ : Euc4 := handleToEuc4 p₀
  have hz₀_coords : euc4FstCLM z₀ = torusBaseE0 ∧ euc4SndCLM z₀ = 0 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (torusBaseE0, 0))).1 = torusBaseE0 ∧
      (euc4ToEuc2Prod (euc2ProdToEuc4 (torusBaseE0, 0))).2 = 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨rfl, rfl⟩
  have hz₀_W : z₀ ∈ tr.W_col :=
    tr.hAtt_sub ⟨by rw [hz₀_coords.1, norm_torusBaseE0], by rw [hz₀_coords.2, norm_zero]; norm_num⟩
  have hz₀_H : tr.H z₀ =
      if !isB then torusBasisBMap childATap_03a_baseAtt else torusBasisAMap childATap_03a_baseAtt :=
    tr.hH_att childATap_03a_baseAtt
  obtain ⟨hH0_dom, hH0_vnorm, hH0_v1, hH0_punc⟩ := childATap_03a_basis_inv isB
  have hInv_cont := contDiffOn_torusThickInv.continuousOn
  have hTh_cont : ContinuousOn torusThickInvTheta torusThickOpenDom := continuous_fst.comp_continuousOn hInv_cont
  have hPh_cont : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hInv_cont
  have hV_cont : ContinuousOn torusThickInvV torusThickOpenDom :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hInv_cont
  let W_tor : Set Euc4 :=
    {z ∈ torusThickOpenDom |
      |torusThickInvV z 1| < 1 / 4 ∧
      (1 / 16 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
  have hWtor_open : IsOpen W_tor := by
    have h1 : IsOpen {z ∈ torusThickOpenDom | |torusThickInvV z 1| < 1 / 4} :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hV_cont).abs).isOpen_inter_preimage
        isOpen_torusThickOpenDom (isOpen_lt continuous_id continuous_const)
    have h2 : IsOpen {z ∈ torusThickOpenDom |
        (1 / 16 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2} :=
      ((((hTh_cont.sub continuousOn_const).norm.pow 2).add
        ((hPh_cont.sub continuousOn_const).norm.pow 2))).isOpen_inter_preimage
        isOpen_torusThickOpenDom (isOpen_lt continuous_const continuous_id)
    have hEq : W_tor = {z ∈ torusThickOpenDom | |torusThickInvV z 1| < 1 / 4} ∩
        {z ∈ torusThickOpenDom |
          (1 / 16 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2} := by
      ext z; simp only [W_tor, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hEq]; exact h1.inter h2
  let U : Set Euc4 :=
    (tr.W_col ∩ tr.H ⁻¹' W_tor) ∩
    ({q : Euc4 | r_near_max < ‖euc4FstCLM q‖} ∩ {q : Euc4 | ‖euc4SndCLM q‖ < 15 / 16})
  have hU_open : IsOpen U :=
    (tr.hH_cd.continuousOn.isOpen_inter_preimage tr.hW_open hWtor_open).inter
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hz₀_U : z₀ ∈ U := by
    refine ⟨⟨hz₀_W, ?_⟩, ?_, ?_⟩
    · show tr.H z₀ ∈ W_tor; rw [hz₀_H]; exact ⟨hH0_dom, hH0_v1, hH0_punc⟩
    · change r_near_max < ‖euc4FstCLM z₀‖; rw [hz₀_coords.1, norm_torusBaseE0]; exact hrn_lt1
    · change ‖euc4SndCLM z₀‖ < 15 / 16; rw [hz₀_coords.2, norm_zero]; norm_num
  obtain ⟨ρ_U, hρU0, hBall_U⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀_U
  let K_U : Set Euc4 := Metric.closedBall z₀ (ρ_U / 2)
  have hKU_cpt : IsCompact K_U := isCompact_closedBall _ _
  have hKU_sub_U : K_U ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hBall_U
  have hExt_inj : Set.InjOn (G.C opp).disc.extMap K_U := fun q₁ hq₁ q₂ hq₂ hEq => by
    have hW1 : q₁ ∈ tr.W_col := (hKU_sub_U hq₁).1.1
    have hW2 : q₂ ∈ tr.W_col := (hKU_sub_U hq₂).1.1
    have hT : T (tr.H q₁) = T (tr.H q₂) := (tr.hGH q₁ hW1).trans (hEq.trans (tr.hGH q₂ hW2).symm)
    have hHeq : tr.H q₁ = tr.H q₂ :=
      hVinj_inj (tr.hV_sub_inj (tr.hH_mapsTo hW1)) (tr.hV_sub_inj (tr.hH_mapsTo hW2)) hT
    calc q₁ = tr.H_inv (tr.H q₁) := (tr.hH_left q₁ hW1).symm
      _ = tr.H_inv (tr.H q₂) := congrArg tr.H_inv hHeq
      _ = q₂ := tr.hH_left q₂ hW2
  let Z_out : Set M := (G.C opp).disc.framing '' {q : StandardHandle | handleToEuc4 q ∉ Metric.ball z₀ (ρ_U / 2)}
  have hZout_cl : IsClosed Z_out :=
    (((Metric.isOpen_ball.isClosed_compl.preimage isEmbedding_handleToEuc4.continuous).isCompact).image
      (G.C opp).disc.framing.continuous).isClosed
  have hp0_not_Zout : C'.disc.framing p₀ ∉ Z_out := by
    rintro ⟨q, hq_out, hEq⟩
    have hG_bdy : (G.C opp).disc.framing q = (extra05E_sub25_parBdry opp).map childATap_03a_baseAtt :=
      hEq.trans (C'.disc.agrees_boundary childATap_03a_baseAtt)
    have hq1 : ‖(q.1 : Euc 2)‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (le_of_not_gt fun hlt => ?_)
      exact Set.disjoint_left.mp (G.C opp).open_disj_bdy ⟨q, mem_ball_zero_iff.mpr hlt, rfl⟩
        ⟨childATap_03a_baseAtt, hG_bdy.symm⟩
    let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
    have hqa : (extra05E_sub25_parBdry opp).map qa = (extra05E_sub25_parBdry opp).map childATap_03a_baseAtt :=
      ((G.C opp).disc.agrees_boundary qa).symm.trans hG_bdy
    have hq_eq : q = p₀ := congrArg Subtype.val ((extra05E_sub25_parBdry opp).isEmbedding.injective hqa)
    exact hq_out (by rw [hq_eq]; exact Metric.mem_ball_self (half_pos hρU0))
  let seg : ℝ → StandardHandle := fun s =>
    (⟨(max 0 (min 1 s)) • torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (le_max_left _ _), norm_torusBaseE0, mul_one]
      exact max_le zero_le_one (min_le_left _ _)⟩,
     ⟨0, mem_closedBall_self zero_le_one⟩)
  have hseg_cont : Continuous seg :=
    (Continuous.subtype_mk ((continuous_const.max (continuous_const.min continuous_id)).smul continuous_const) _).prodMk
      continuous_const
  have hseg1 : seg 1 = p₀ := by
    apply Prod.ext
    · apply Subtype.ext; change (max (0 : ℝ) (min 1 1)) • torusBaseE0 = torusBaseE0; simp
    · rfl
  have hOpen_pre : IsOpen ((C'.disc.framing ∘ seg) ⁻¹' Z_outᶜ) :=
    hZout_cl.isOpen_compl.preimage (C'.disc.framing.continuous.comp hseg_cont)
  obtain ⟨δ_r, hδr0, hδr_sub⟩ := Metric.isOpen_iff.mp hOpen_pre 1 (by
    change C'.disc.framing (seg 1) ∉ Z_out; rw [hseg1]; exact hp0_not_Zout)
  let r₁ : ℝ := max (max a 0) (1 - δ_r / 2)
  have hr₁_nn : 0 ≤ r₁ := (le_max_right a 0).trans (le_max_left _ _)
  have hr₁_ge_a : a ≤ r₁ := (le_max_left a 0).trans (le_max_left _ _)
  have hr₁_lt1 : r₁ < 1 := max_lt (max_lt ha1 zero_lt_one) (by linarith)
  have hseg_norm : ∀ s ∈ Set.Icc r₁ 1, ‖((seg s).1 : Euc 2)‖ = s := fun s hs => by
    have hs0 : 0 ≤ s := hr₁_nn.trans hs.1
    change ‖(max (0 : ℝ) (min 1 s)) • torusBaseE0‖ = s
    rw [min_eq_right hs.2, max_eq_right hs0, norm_smul, Real.norm_of_nonneg hs0, norm_torusBaseE0, mul_one]
  have hPull : ∀ s ∈ Set.Icc r₁ 1, ∃ qs : StandardHandle,
      handleToEuc4 qs ∈ K_U ∧ (G.C opp).disc.framing qs = C'.disc.framing (seg s) := fun s hs => by
    have hs_dist : dist s 1 < δ_r := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      have : 1 - δ_r / 2 ≤ s := (le_max_right _ _).trans hs.1
      linarith
    have hnot : C'.disc.framing (seg s) ∉ Z_out := hδr_sub hs_dist
    obtain ⟨qs, hqs⟩ := hSub (Set.mem_range_self (seg s))
    have hball : handleToEuc4 qs ∈ Metric.ball z₀ (ρ_U / 2) := by
      by_contra hnb
      exact hnot ⟨qs, hnb, hqs⟩
    exact ⟨qs, Metric.ball_subset_closedBall hball, hqs⟩
  let q : ℝ → Euc4 := fun s =>
    if hs : s ∈ Set.Icc r₁ 1 then handleToEuc4 (Classical.choose (hPull s hs)) else z₀
  have hq_spec : ∀ s (hs : s ∈ Set.Icc r₁ 1),
      q s ∈ K_U ∧ (G.C opp).disc.extMap (q s) = C'.disc.framing (seg s) := fun s hs => by
    dsimp only [q]; rw [dite_eq_left hs]
    obtain ⟨hmem, hEq⟩ := Classical.choose_spec (hPull s hs)
    exact ⟨hmem, ((G.C opp).disc.extMap_eq _).trans hEq⟩
  have hq_cont : ContinuousOn q (Set.Icc r₁ 1) := by
    rw [continuousOn_iff_isClosed]
    intro F hF
    let E : Set M := (G.C opp).disc.extMap '' (K_U ∩ F)
    have hE_cl : IsClosed E :=
      ((hKU_cpt.inter_right hF).image (G.C opp).disc.contMDiff_extMap.continuous).isClosed
    refine ⟨(C'.disc.framing ∘ seg) ⁻¹' E, hE_cl.preimage (C'.disc.framing.continuous.comp hseg_cont), ?_⟩
    ext s; simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hqsF, hs⟩
      exact ⟨⟨q s, ⟨(hq_spec s hs).1, hqsF⟩, (hq_spec s hs).2⟩, hs⟩
    · rintro ⟨⟨u, ⟨huK, huF⟩, hEq⟩, hs⟩
      have hEq' : (G.C opp).disc.extMap u = (G.C opp).disc.extMap (q s) := hEq.trans (hq_spec s hs).2.symm
      have huq : u = q s := hExt_inj huK (hq_spec s hs).1 hEq'
      exact ⟨huq ▸ huF, hs⟩
  have hq1_eq : q 1 = z₀ := by
    have h1 : (1 : ℝ) ∈ Set.Icc r₁ 1 := ⟨hr₁_lt1.le, le_rfl⟩
    refine hExt_inj (hq_spec 1 h1).1 (Metric.mem_closedBall_self (half_pos hρU0).le) ?_
    rw [(hq_spec 1 h1).2, hseg1, (G.C opp).disc.extMap_eq p₀,
      C'.disc.agrees_boundary childATap_03a_baseAtt, (G.C opp).disc.agrees_boundary childATap_03a_baseAtt]
  have hq_normV1 : ‖torusThickInvV (tr.H (q 1))‖ = 1 := by
    rw [hq1_eq, hz₀_H]; exact hH0_vnorm
  have hq_r1_gt : 1 < ‖torusThickInvV (tr.H (q r₁))‖ := by
    by_contra hle; push Not at hle
    have hr1_mem : r₁ ∈ Set.Icc r₁ 1 := ⟨le_rfl, hr₁_lt1.le⟩
    have hWtor : tr.H (q r₁) ∈ W_tor := (hKU_sub_U (hq_spec r₁ hr1_mem).1).1.2
    have hDom : tr.H (q r₁) ∈ torusThickOpenDom := hWtor.1
    have hTh_n : ‖torusThickInvTheta (tr.H (q r₁))‖ = 1 := by
      unfold torusThickInvTheta
      have hp : 0 < ‖(euc4ToEuc2Prod (tr.H (q r₁))).1‖ := by linarith [hDom.1]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hPh_n : ‖torusThickInvPhi (tr.H (q r₁))‖ = 1 := by
      unfold torusThickInvPhi
      have hp : 0 < ‖(euc4ToEuc2Prod (tr.H (q r₁))).2‖ := by linarith [hDom.2.2.1]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hMod : tr.H (q r₁) ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨torusThickInvTheta (tr.H (q r₁)), mem_sphere_zero_iff_norm.mpr hTh_n⟩,
                ⟨torusThickInvPhi (tr.H (q r₁)), mem_sphere_zero_iff_norm.mpr hPh_n⟩),
               ⟨torusThickInvV (tr.H (q r₁)), mem_closedBall_zero_iff.mpr hle⟩),
              ⟨hWtor.2.2.le, trivial⟩, torusThickMap_rightInverse hDom⟩
    have hInS1 : C'.disc.framing (seg r₁) ∈ (S1.T opp.1).stage.toThickened.thickening := by
      have hopp1 : opp.1 = t.1 := by
        change (s2bOppBranch y).1 = (s2bParBranchTorusIdx y).1
        rcases hy : y with ⟨k, ⟨j' | j', hp⟩⟩ <;> rfl
      rw [hopp1, S1.stage1_thickening_eq t.1]
      refine Or.inr (mem_iUnion.mpr ⟨t.2.1, tr.H (q r₁), hMod, ?_⟩)
      exact (tr.hGH (q r₁) (hKU_sub_U (hq_spec r₁ hr1_mem).1).1.1).trans (hq_spec r₁ hr1_mem).2
    exact hNoS1 (seg r₁) (by rw [hseg_norm r₁ hr1_mem]; exact hr₁_ge_a)
      (by rw [hseg_norm r₁ hr1_mem]; exact hr₁_lt1) hInS1
  refine ⟨r₁, q, hr₁_nn, hr₁_lt1, hq_cont, ?_, ?_, hq_normV1, hq_r1_gt⟩
  · intro s hs
    have hU_s := hKU_sub_U (hq_spec s hs).1
    exact ⟨hU_s.1.1, hU_s.2.1, hU_s.2.2, hU_s.1.2.2.1⟩
  · intro s hs
    have hs_cc : s ∈ Set.Icc r₁ 1 := ⟨hs.1, hs.2.le⟩
    have hkeep_s : (G.C opp).disc.extMap (q s) ∈ (Body.branch opp).bodyEnv := by
      rw [(hq_spec s hs_cc).2]
      exact hKeep (seg s) (by rw [hseg_norm s hs_cc]; exact hr₁_ge_a.trans hs.1)
    have hfst_lt : ‖euc4FstCLM (q s)‖ < 1 := by
      dsimp only [q]; rw [dite_eq_left hs_cc]
      set qs := Classical.choose (hPull s hs_cc)
      have hqs_eq : (G.C opp).disc.framing qs = C'.disc.framing (seg s) :=
        (Classical.choose_spec (hPull s hs_cc)).2
      have hcoord : euc4FstCLM (handleToEuc4 qs) = (qs.1 : Euc 2) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (qs.1.1, qs.2.1))).1 = qs.1.1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hcoord]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp qs.1.2) fun h1 => ?_
      let qa : attachingRegion := ⟨qs, mem_sphere_zero_iff_norm.mpr h1⟩
      exact Set.disjoint_left.mp C'.open_disj_bdy
        ⟨seg s, mem_ball_zero_iff.mpr (by rw [hseg_norm s hs_cc]; exact hs.2), rfl⟩
        ⟨qa, ((G.C opp).disc.agrees_boundary qa).symm.trans hqs_eq⟩
    exact ⟨hfst_lt, hkeep_s⟩

private lemma childATap_03a_exists_mid_pt
    (Body : Extra05ESub25BodyData G) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) {V_inj : Set Euc4}
    (hVinj_inj : Set.InjOn ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
      (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1) V_inj)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
        (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1)
      V_inj (G.C (s2bOppBranch ((Body.branch x).target j))) (!((Body.branch x).target j).2.1.isRight))
    {r_near_max : ℝ} (hrn_lt1 : r_near_max < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε_s : ℝ, 0 < ε_s → ε_s < ε₀ →
        ∃ q_pt ∈ tr.W_col,
          r_near_max < ‖euc4FstCLM q_pt‖ ∧ ‖euc4FstCLM q_pt‖ < 1 ∧ ‖euc4SndCLM q_pt‖ < 15 / 16 ∧
          |torusThickInvV (tr.H q_pt) 1| < 1 / 4 ∧
          ‖torusThickInvV (tr.H q_pt)‖ = 1 + (5 / 4 : ℝ) * ε_s ∧
          (G.C (s2bOppBranch ((Body.branch x).target j))).disc.extMap q_pt ∈
            (Body.branch (s2bOppBranch ((Body.branch x).target j))).bodyEnv := by
  obtain ⟨r₁, q, _, hr₁_lt1, hq_cont, hq_in, hq_body, hV1, hVr1⟩ :=
    childATap_03a_exists_body_pullback_curve Body x j hVinj_inj tr hrn_lt1
  let g : ℝ → ℝ := fun s => ‖torusThickInvV (tr.H (q s))‖
  have hg_cont : ContinuousOn g (Set.Icc r₁ 1) := by
    have hV_cont : ContinuousOn torusThickInvV torusThickOpenDom :=
      (continuous_snd.comp continuous_snd).comp_continuousOn contDiffOn_torusThickInv.continuousOn
    have hHq_cont : ContinuousOn (fun s => tr.H (q s)) (Set.Icc r₁ 1) :=
      tr.hH_cd.continuousOn.comp hq_cont fun s hs => (hq_in s hs).1
    exact (hV_cont.comp hHq_cont fun s hs => tr.hV_sub_dom (tr.hH_mapsTo (hq_in s hs).1)).norm
  refine ⟨(4 / 5 : ℝ) * (g r₁ - 1), by dsimp only [g]; linarith, fun ε_s hε0 hεs => ?_⟩
  have ht_gt : g 1 < 1 + (5 / 4 : ℝ) * ε_s := by dsimp only [g]; linarith
  have ht_lt : 1 + (5 / 4 : ℝ) * ε_s < g r₁ := by dsimp only [g]; linarith
  obtain ⟨r_star, hr_mem, hg_eq⟩ := intermediate_value_Icc' hr₁_lt1.le hg_cont ⟨ht_gt.le, ht_lt.le⟩
  have hr_ico : r_star ∈ Set.Ico r₁ 1 := ⟨hr_mem.1, lt_of_le_of_ne hr_mem.2 fun h => by rw [h] at hg_eq; linarith⟩
  exact ⟨q r_star, (hq_in r_star hr_mem).1, (hq_in r_star hr_mem).2.1, (hq_body r_star hr_ico).1,
    (hq_in r_star hr_mem).2.2.1, (hq_in r_star hr_mem).2.2.2, hg_eq, (hq_body r_star hr_ico).2⟩

/-- **Formal Obstruction 21 (`childATap_obstruction21_v1_smallEps_empty`)**:
On **EVERY** positive-genus `Body : Extra05ESub25BodyData G`, for ANY puncture `(x, j)`, ANY
opposite collar transition `tr`, and ANY ceiling `r_near_max < 1`, there exists `ε₀ > 0` such that
**NO** `Spec : R2BSub25ChildAShellSpec Body` matching `tr` with `Spec.r_near x j ≤ r_near_max`
and `Spec.ε_s x j < ε₀` can exist. -/
theorem childATap_obstruction21_v1_smallEps_empty
    (Body : Extra05ESub25BodyData G) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) {V_inj : Set Euc4}
    (hVinj_inj : Set.InjOn ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
      (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1) V_inj)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
        (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1)
      V_inj (G.C (s2bOppBranch ((Body.branch x).target j))) (!((Body.branch x).target j).2.1.isRight))
    {r_near_max : ℝ} (hrn_lt1 : r_near_max < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ Spec : R2BSub25ChildAShellSpec Body,
        tr.W_col ⊆ (Spec.tr_opp ((Body.branch x).target j)).W_col →
        (∀ q ∈ tr.W_col, (Spec.tr_opp ((Body.branch x).target j)).H q = tr.H q) →
        Spec.r_near x j ≤ r_near_max → Spec.ε_s x j < ε₀ → False := by
  obtain ⟨ε₀, hε₀, hMid⟩ := childATap_03a_exists_mid_pt Body x j hVinj_inj tr hrn_lt1
  refine ⟨ε₀, hε₀, fun Spec hW hH hrn hεs => ?_⟩
  have hε0 : 0 < Spec.ε_s x j := (Spec.hp_params x j).hεs0
  obtain ⟨q_pt, hqW, hfst_gt, hfst_lt, hsnd_lt, _, hnormV, hbody⟩ := hMid (Spec.ε_s x j) hε0 hεs
  have hHeq : (Spec.tr_opp ((Body.branch x).target j)).H q_pt = tr.H q_pt := hH _ hqW
  have hnot_sh : (Spec.tr_opp ((Body.branch x).target j)).H q_pt ∉
      s2bShellPinched ((Body.branch x).target j).2.1.isRight (Spec.τ_star x j) (Spec.φ_star x j)
        (Spec.s_star x j) (Spec.ε_s x j) (Spec.ε_t0 x j) (Spec.ε_t1 x j) (Spec.sgn x j) ''
        swarmFullThickTorus4D := by
    intro hmem
    have hle := childATap_03a_shell_normV_le _ (Spec.hp_params x j) (Spec.sgn x j) hmem
    rw [hHeq] at hle; linarith [hnormV, hε0]
  have hclear := (Spec.hEntry_and_corridor_clear_body x j).2.1 q_pt
    (hW hqW) (hrn.trans_lt hfst_gt) hfst_lt hsnd_lt hnot_sh
    (by rw [hHeq, hnormV]; linarith) (by rw [hHeq, hnormV]; linarith)
  exact hclear (mem_iUnion.mpr ⟨s2bOppBranch ((Body.branch x).target j), hbody⟩)

/-- **Obstruction 21 Corollary for `CdxAstra25TaperInputs`**: empty for small `ε_s` on every positive-genus `Body`. -/
theorem childATap_obstruction21_cdxAstra25_taperInputs_smallEps_empty
    (Body : Extra05ESub25BodyData G) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) {V_inj : Set Euc4}
    (hVinj_inj : Set.InjOn ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
      (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1) V_inj)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
        (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1)
      V_inj (G.C (s2bOppBranch ((Body.branch x).target j))) (!((Body.branch x).target j).2.1.isRight))
    {r_near_max : ℝ} (hrn_lt1 : r_near_max < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ X : CdxAstra25TaperInputs Body,
        tr.W_col ⊆ (X.toV1.tr_opp ((Body.branch x).target j)).W_col →
        (∀ q ∈ tr.W_col, (X.toV1.tr_opp ((Body.branch x).target j)).H q = tr.H q) →
        X.toV1.r_near x j ≤ r_near_max → X.toV1.ε_s x j < ε₀ → False := by
  obtain ⟨ε₀, hε₀, hNo⟩ := childATap_obstruction21_v1_smallEps_empty Body x j hVinj_inj tr hrn_lt1
  exact ⟨ε₀, hε₀, fun X hW hH hrn hε => hNo X.toV1 hW hH hrn hε⟩

/-- **Obstruction 21 Corollary for `CdxAstra25TaperSpec`**: refutes small-`ε_s` inhabitation of
`CdxAstra25TaperSpec` (including `cdxAstra25_taperSpec_of_transition_band`) on every positive-genus `Body`. -/
theorem childATap_obstruction21_cdxAstra25_taperSpec_smallEps_empty
    (Body : Extra05ESub25BodyData G) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) {V_inj : Set Euc4}
    (hVinj_inj : Set.InjOn ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
      (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1) V_inj)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
        (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1)
      V_inj (G.C (s2bOppBranch ((Body.branch x).target j))) (!((Body.branch x).target j).2.1.isRight))
    {r_near_max : ℝ} (hrn_lt1 : r_near_max < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ Spec : CdxAstra25TaperSpec Body,
        tr.W_col ⊆ (Spec.toV1.tr_opp ((Body.branch x).target j)).W_col →
        (∀ q ∈ tr.W_col, (Spec.toV1.tr_opp ((Body.branch x).target j)).H q = tr.H q) →
        Spec.toV1.r_near x j ≤ r_near_max → Spec.toV1.ε_s x j < ε₀ → False := by
  obtain ⟨ε₀, hε₀, hNo⟩ := childATap_obstruction21_v1_smallEps_empty Body x j hVinj_inj tr hrn_lt1
  exact ⟨ε₀, hε₀, fun Spec hW hH hrn hε => hNo Spec.toV1 hW hH hrn hε⟩

/-- **Honest Self-Audit Corollary for `ChildATapShellSpec` (`ChildATap_02`)**: superseded by `ChildATapPathSpecV3`. -/
theorem childATap_obstruction21_old_childATapShellSpec_smallEps_empty
    (Body : Extra05ESub25BodyData G) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) {V_inj : Set Euc4}
    (hVinj_inj : Set.InjOn ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
      (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1) V_inj)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
        (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1)
      V_inj (G.C (s2bOppBranch ((Body.branch x).target j))) (!((Body.branch x).target j).2.1.isRight))
    {r_near_max : ℝ} (hrn_lt1 : r_near_max < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ Spec : ChildATapShellSpec Body,
        tr.W_col ⊆ (Spec.toV1.tr_opp ((Body.branch x).target j)).W_col →
        (∀ q ∈ tr.W_col, (Spec.toV1.tr_opp ((Body.branch x).target j)).H q = tr.H q) →
        Spec.toV1.r_near x j ≤ r_near_max → Spec.toV1.ε_s x j < ε₀ → False := by
  obtain ⟨ε₀, hε₀, hNo⟩ := childATap_obstruction21_v1_smallEps_empty Body x j hVinj_inj tr hrn_lt1
  exact ⟨ε₀, hε₀, fun Spec hW hH hrn hε => hNo Spec.toV1 hW hH hrn hε⟩

/-- **Honest Self-Audit Corollary for `ChildATapBumpedCaseASpec` (`ChildATap_02`)**: superseded by
`ChildATapBumpedPathSpecV3` in `ChildATap_03B`. -/
theorem childATap_obstruction21_old_childATapBumpedSpec_smallEps_empty
    (Body : Extra05ESub25BodyData G) (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) {V_inj : Set Euc4}
    (hVinj_inj : Set.InjOn ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
      (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1) V_inj)
    (tr : S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx ((Body.branch x).target j)).1).torusMap
        (s2bParBranchTorusIdx ((Body.branch x).target j)).2.1)
      V_inj (G.C (s2bOppBranch ((Body.branch x).target j))) (!((Body.branch x).target j).2.1.isRight))
    {r_near_max : ℝ} (hrn_lt1 : r_near_max < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ B : ChildATapBumpedCaseASpec Body,
        tr.W_col ⊆ (B.tr_opp ((Body.branch x).target j)).W_col →
        (∀ q ∈ tr.W_col, (B.tr_opp ((Body.branch x).target j)).H q = tr.H q) →
        B.r_near x j ≤ r_near_max → B.ε_s x j < ε₀ → False := by
  obtain ⟨ε₀, hε₀, hMid⟩ := childATap_03a_exists_mid_pt Body x j hVinj_inj tr hrn_lt1
  refine ⟨ε₀, hε₀, fun B hW hH hrn hεs => ?_⟩
  have hε0 : 0 < B.ε_s x j := (B.hp_params x j).hεs0
  obtain ⟨q_pt, hqW, hfst_gt, hfst_lt, hsnd_lt, hband0, hnormV, hbody⟩ := hMid (B.ε_s x j) hε0 hεs
  have hHeq : (B.tr_opp ((Body.branch x).target j)).H q_pt = tr.H q_pt := hH _ hqW
  have hband : |torusThickInvV ((B.tr_opp ((Body.branch x).target j)).H q_pt) 1| < 1 / 4 := by
    rw [hHeq]; exact hband0
  have hnot_old : (B.tr_opp ((Body.branch x).target j)).H q_pt ∉
      s2bShellPinched false (B.τ_star x j) (B.φ_star x j) (B.s_star x j)
        (B.ε_s x j) (B.ε_t0 x j) (B.ε_t1 x j) (B.sgn x j) '' swarmFullThickTorus4D := by
    intro hmem
    have hle := childATap_03a_shell_normV_le false (B.hp_params x j) (B.sgn x j) hmem
    rw [hHeq] at hle; linarith [hnormV, hε0]
  have hnot_sh : (B.tr_opp ((Body.branch x).target j)).H q_pt ∉
      (if B.useWide x j then
        cdxUltra25_widePinchedA (B.τ_star x j) (B.φ_star x j) (B.s_star x j)
          (B.ε_s x j) (B.ε_t0 x j) (B.ε_t1 x j) (B.sgn x j)
       else
        cdxUltra25_bumpedPinchedA (B.τ_star x j) (B.φ_star x j) (B.s_star x j)
          (B.ε_s x j) (B.ε_t0 x j) (B.ε_t1 x j) (B.sgn x j)) '' swarmFullThickTorus4D := by
    intro hmem; apply hnot_old
    cases hw : B.useWide x j <;> simp only [hw, ↓reduceIte, Bool.false_eq_true] at hmem
    · exact (cdx25p1_bumped_image_iff_on_band _ _ _ _ _ _ _ _ hband.le).mp hmem
    · exact (cdx25p1_wide_image_iff_on_band _ _ _ _ _ _ _ _ (hband.le.trans (by norm_num))).mp hmem
  have hclear := (B.hEntry_bumped_clear_body x j).2 q_pt
    (hW hqW) hband (hrn.trans_lt hfst_gt) hfst_lt hsnd_lt hnot_sh
    (by rw [hHeq, hnormV]; linarith) (by rw [hHeq, hnormV]; linarith)
  exact hclear (mem_iUnion.mpr ⟨s2bOppBranch ((Body.branch x).target j), hbody⟩)

end Obstruction21

#print axioms Poincare4DModern.Core.childATap_03a_body_retains_outer_tail_clear_stage1
#print axioms Poincare4DModern.Core.childATap_03a_shell_normV_le
#print axioms Poincare4DModern.Core.childATap_03a_exists_body_pullback_curve
#print axioms Poincare4DModern.Core.childATap_obstruction21_v1_smallEps_empty
#print axioms Poincare4DModern.Core.childATap_obstruction21_cdxAstra25_taperInputs_smallEps_empty
#print axioms Poincare4DModern.Core.childATap_obstruction21_cdxAstra25_taperSpec_smallEps_empty
#print axioms Poincare4DModern.Core.childATap_obstruction21_old_childATapShellSpec_smallEps_empty
#print axioms Poincare4DModern.Core.childATap_obstruction21_old_childATapBumpedSpec_smallEps_empty

end Poincare4DModern.Core
