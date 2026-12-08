import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A_GlobalTaperBuilder4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04B1_MB1TubeAndCapHelpers4D

/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 04B: Case-A Wide `ChildA` Cap Builder
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04B_CaseAWideCapBuilder4D`)

Consumes the global Case-A model-taper map (`Sub25ChildAGlue_04A`) directly on any reserved wide
body `B : CdxUltra25WideBodyData R.GN` (WITHOUT requiring `cdxUltra25_selectedLimitClear`!) and
assembles the complete Case-A `ChildA` direct-cap package `Sub25ChildAGlueWideChildACaps sep B`:
- Smooth caps `CA x j : SmoothCap4D ((B.branch x).bA j)` inside `sep.M_B1 l_y`,
- Finite double points `hFinA`,
- Complete open-interior clearances: `hOpenA_body`, `hOpenA_stage1`, `hOpenA_ext`
  (plus derived `hOpenA_loc`, `hOpenA_ownCol`, `hOpenA_forCol`),
- Full `CdxUltra25TopCapGood (sep := sep) (CA x j)` (control diameter, inner `capBdy` clearance,
  global `exactNeckAndSlab` clearance, inner transverse hits, and filled pairings against `sep.M_B1 m`).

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

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 3000000 in
/-- **Master Case-A Wide `ChildA` Cap Builder (`sub25ChildAGlue_exists_caseA_wideChildACaps`)**:
Constructs the full `Sub25ChildAGlueWideChildACaps sep B` (including `CdxUltra25TopCapGood`,
finite double points, and all open-interior clearances) directly from `R` and `B`, with NO
`selectedLimitClear` guard required! -/
theorem sub25ChildAGlue_exists_caseA_wideChildACaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {outCaps : Sub24OutwardCaps Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    {b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ}
    (R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext)
    (B : CdxUltra25WideBodyData R.GN)
    (hBase_obs : ∀ z, Disjoint
      ((B.branch z).C'.disc.framing '' {q : StandardHandle | ∀ k : Fin (B.branch z).g,
        (R.GN.glued ⟨z, (B.branch z).puncEquiv k⟩).r ≤
          ‖(q.1 : Euc 2) - (((B.branch z).puncEquiv k).1 : Euc 2)‖})
      R.Z_obs) :
    Nonempty (Sub25ChildAGlueWideChildACaps sep B) := by
  classical
  obtain ⟨ε_tr, hεtr_b, hMB1_dp, _, hMB1_tr⟩ :=
    r2b_sep_simultaneous_childA_thresholds (fun _ => le_rfl) Qv hLift sep
  obtain ⟨ρ_tube, hρt_b, hMB1_glob, hMB1_bdy, hMB1_ns⟩ :=
    sub25ChildAGlue_exists_MB1_tube_radius Qv hLift hFull S1 sep B
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hPer (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (B.branch x).g) :
      ∃ CA : SmoothCap4D ((B.branch x).bA j),
        CA.disc.doublePoints.Finite ∧
        Set.range CA.disc.framing ⊆
          Set.range (sep.M_B1 (r2bChildATargetLabel sep (Sel.partner x ((B.branch x).puncEquiv j)).1)).disc.framing ∧
        (∀ y', Disjoint (CA.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (B.branch y').bodyEnv) ∧
        (∀ l, Disjoint (CA.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
          (S1.T l).stage.toThickened.thickening) ∧
        Disjoint (CA.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
          (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∧
        CdxUltra25TopCapGood (sep := sep) CA := by
    let p_idx : S2BPuncIdx Sel := ⟨x, (B.branch x).puncEquiv j⟩
    let y := (Sel.partner p_idx.1 p_idx.2).1
    have hyA : y.2.1.isRight = false := hCaseA p_idx
    let l_y := r2bChildATargetLabel sep y
    let TG := R.TG y hyA
    let M_opp := sep.M_B1 l_y
    have hrn_ge34 : (3 / 4 : ℝ) ≤ TG.r_near := (le_max_right _ _).trans TG.hrn_ge
    have hrn_lt1 : TG.r_near < 1 := TG.hrn_lt_cor.trans TG.hrcor_lt1
    let δ_t : ℝ := min (TG.δ_t_max / 2) (min (ε_tr l_y / 2) (min (ρ_tube l_y / 2) (TG.δ_in / 2)))
    have hδt0 : 0 < δ_t := lt_min (half_pos TG.hδtmax0)
      (lt_min (half_pos (hεtr_b l_y).1) (lt_min (half_pos (hρt_b l_y).1) (half_pos TG.hδin0)))
    have hδt_max : δ_t < TG.δ_t_max := (min_le_left _ _).trans_lt (half_lt_self TG.hδtmax0)
    have hδt_εtr : δ_t < ε_tr l_y := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (hεtr_b l_y).1)
    have hδt_ρ2 : δ_t ≤ ρ_tube l_y / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hδt_in2 : δ_t ≤ TG.δ_in / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    let δ_w : ℝ := min (1 / 8) (min (ρ_tube l_y / 2) (TG.δ_in / 2))
    have hδw0 : 0 < δ_w := lt_min (by norm_num) (lt_min (half_pos (hρt_b l_y).1) (half_pos TG.hδin0))
    have hδw_ρ2 : δ_w ≤ ρ_tube l_y / 2 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨T⟩ := sub25ChildAGlue_exists_caseA_modelTaper hS1_clear R B hBase_obs x j hδt0 hδt_max hδw0 (min_le_left _ _)
    let qOf (q : StandardHandle) : StandardHandle :=
      (⟨euc4FstCLM (T.F_cap (handleToEuc4 q)), mem_closedBall_zero_iff.mpr (T.hF_maps q).1⟩,
       ⟨euc4SndCLM (T.F_cap (handleToEuc4 q)), mem_closedBall_zero_iff.mpr (T.hF_maps q).2⟩)
    have hqOf_eq : ∀ q : StandardHandle, T.F_cap (handleToEuc4 q) = handleToEuc4 (qOf q) := fun q =>
      (euc2ProdToEuc4_euc4ToEuc2Prod (T.F_cap (handleToEuc4 q))).symm
    have hExt_eq : ∀ q : StandardHandle, M_opp.disc.extMap (T.F_cap (handleToEuc4 q)) = M_opp.disc.framing (qOf q) :=
      fun q => by rw [hqOf_eq q, M_opp.disc.extMap_eq]
    have hvcent_norm : ‖r2bChildACentralVec false δ_t‖ = δ_t := by
      rw [r2bChildACentralVec_norm false hδt0]; rfl
    let v_cent : ClosedD2 := ⟨r2bChildACentralVec false δ_t, mem_closedBall_zero_iff.mpr
      (by rw [hvcent_norm]; exact hδt_ρ2.trans (by linarith [(hρt_b l_y).2]))⟩
    have hOpen_all : ∀ q : StandardHandle, (q.1 : Euc 2) ∈ OpenD2 →
        (∀ l, M_opp.disc.extMap (T.F_cap (handleToEuc4 q)) ∉ (S1.T l).stage.toThickened.thickening) ∧
        (∀ y', M_opp.disc.extMap (T.F_cap (handleToEuc4 q)) ∉ (B.branch y').bodyEnv) ∧
        M_opp.disc.extMap (T.F_cap (handleToEuc4 q)) ∉ SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
      intro q hqOpen; rw [hExt_eq q]
      by_cases h19 : ‖(q.1 : Euc 2)‖ ≤ 19 / 32
      · have hw_ρ : ‖((qOf q).2 : Euc 2)‖ ≤ ρ_tube l_y := by
          have hfib := T.hF_inner_fiber q h19
          have htri := norm_le_norm_sub_add (euc4SndCLM (T.F_cap (handleToEuc4 q))) (r2bChildACentralVec false δ_t)
          change ‖euc4SndCLM (T.F_cap (handleToEuc4 q))‖ ≤ ρ_tube l_y; linarith
        have hNotGlob := Set.disjoint_left.mp (hMB1_glob l_y) ⟨qOf q, hw_ρ, rfl⟩
        exact ⟨fun l hm => hNotGlob (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hm⟩))),
          fun y' hm => hNotGlob (Or.inr (mem_iUnion.mpr ⟨y', hm⟩)),
          fun hm => hNotGlob (Or.inl (Or.inr (mem_iUnion.mpr ⟨x.1, hm⟩)))⟩
      · push Not at h19
        have htb := T.hF_taper_bounds q h19
        have hq_lo : (1 / 2 : ℝ) ≤ ‖((qOf q).1 : Euc 2)‖ := by
          change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 q))‖; linarith [htb.1, hrn_ge34]
        have hq_op : ((qOf q).1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (T.hF_open q hqOpen)
        have hS1Ext := r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hS1_clear sep l_y false (qOf q) hq_lo hq_op
        have hBody_cl := T.hF_taper_clear_body q h19 (mem_ball_zero_iff.mp hqOpen)
        rw [hExt_eq q] at hBody_cl
        exact ⟨hS1Ext.1, fun y' hm => hBody_cl (mem_iUnion.mpr ⟨y', hm⟩), hS1Ext.2 x.1⟩
    have hOpen_body_x : Disjoint ((fun q : StandardHandle => M_opp.disc.extMap (T.F_cap (handleToEuc4 q))) ''
        {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) (B.branch x).bodyEnv := by
      rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hm; exact (hOpen_all q hq).2.1 x hm
    let CA : SmoothCap4D ((B.branch x).bA j) := sub25ChildAGlue_buildCaseACap T hOpen_body_x
    have hCA_fr : ∀ q : StandardHandle, CA.disc.framing q = M_opp.disc.framing (qOf q) := hExt_eq
    have hSub_MB1 : Set.range CA.disc.framing ⊆ Set.range M_opp.disc.framing := by
      rintro _ ⟨q, rfl⟩; exact ⟨qOf q, (hCA_fr q).symm⟩
    have hCent : ∀ u : Euc 2, ‖u‖ < 9 / 16 →
        discCoreMap4D CA.disc u = discOffsetCore4D M_opp.disc v_cent.1 (rotAngle2D T.θ_rot u) := by
      intro u hu
      change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u, 0))) =
        M_opp.disc.extMap (euc2ProdToEuc4 (rotAngle2D T.θ_rot u, v_cent.1))
      rw [T.hF_inner_core u (by linarith)]
      refine congrArg M_opp.disc.extMap (congrArg euc2ProdToEuc4 (Prod.ext ?_ rfl))
      by_cases h0 : u = 0
      · subst h0; simp only [↓reduceIte]; ext i; fin_cases i <;> simp [rotAngle2D]
      · simp only [h0, ↓reduceIte]; rw [T.hρ_id ‖u‖ (norm_nonneg u) hu.le, div_self (norm_pos_iff.mpr h0).ne', one_smul]
    have hρ0 : T.ρ_rad 0 = 0 := T.hρ_id 0 le_rfl (by norm_num)
    have hρ_le1 : ∀ t : ℝ, 0 ≤ t → t ≤ 19 / 32 → T.ρ_rad t ≤ TG.r_near := fun t ht0 htle =>
      (T.hρ_strictMono.monotoneOn ⟨ht0, htle⟩ ⟨by norm_num, le_rfl⟩ htle).trans_eq T.hρ_end
    have hρ_nonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 19 / 32 → 0 ≤ T.ρ_rad t := fun t ht0 htle => by
      rw [← hρ0]; exact T.hρ_strictMono.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨ht0, htle⟩ ht0
    let ψ_vec (u : Euc 2) : Euc 2 := if u = 0 then 0 else (T.ρ_rad ‖u‖ / ‖u‖) • rotAngle2D T.θ_rot u
    have hψ_norm : ∀ u : Euc 2, ‖u‖ ≤ 19 / 32 → ‖ψ_vec u‖ = T.ρ_rad ‖u‖ := fun u hu => by
      dsimp only [ψ_vec]; by_cases h0 : u = 0
      · simp [h0, hρ0]
      · simp only [h0, ↓reduceIte]
        have hup : 0 < ‖u‖ := norm_pos_iff.mpr h0
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hρ_nonneg ‖u‖ hup.le hu) hup.le), norm_rotAngle2D,
          div_mul_cancel₀ _ hup.ne']
    have hCA_inner19 : ∀ (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 19 / 32 →
        ∃ u' : ClosedD2, (u' : Euc 2) = ψ_vec u.1 ∧ ‖(u' : Euc 2)‖ = T.ρ_rad ‖(u : Euc 2)‖ ∧
          CA.disc.core u = M_opp.disc.framing (u', v_cent) := by
      intro u hu
      have hn : ‖ψ_vec u.1‖ ≤ 1 := by rw [hψ_norm u.1 hu]; exact (hρ_le1 ‖u.1‖ (norm_nonneg _) hu).trans hrn_lt1.le
      refine ⟨⟨ψ_vec u.1, mem_closedBall_zero_iff.mpr hn⟩, rfl, hψ_norm u.1 hu, ?_⟩
      change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u.1, 0))) = _
      rw [T.hF_inner_core u.1 hu, ← M_opp.disc.extMap_eq]; rfl
    have hDP_le19 : ∀ u₁ u₂ : ClosedD2, u₁ ≠ u₂ → CA.disc.core u₁ = CA.disc.core u₂ →
        ‖(u₁ : Euc 2)‖ ≤ 19 / 32 ∧ ‖(u₂ : Euc 2)‖ ≤ 19 / 32 := by
      have hNotGt : ∀ a b : ClosedD2, a ≠ b → CA.disc.core a = CA.disc.core b → 19 / 32 < ‖(a : Euc 2)‖ → False := by
        intro a b hab hEq ha19
        let pa : StandardHandle := (a, ⟨0, mem_closedBall_self zero_le_one⟩)
        let pb : StandardHandle := (b, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hEq' : M_opp.disc.framing (qOf pa) = M_opp.disc.framing (qOf pb) :=
          (hCA_fr pa).symm.trans (hEq.trans (hCA_fr pb))
        have hta := T.hF_taper_bounds pa ha19
        by_cases hb19 : 19 / 32 < ‖(b : Euc 2)‖
        · have htb := T.hF_taper_bounds pb hb19
          have hqeq : qOf pa = qOf pb := r2b_10a_Mopp_outer_inj sep l_y false
            (by linarith [hta.1, hrn_ge34]) (by linarith [htb.1, hrn_ge34]) (by simp) (by simp) hEq'
          exact hab (T.hF_taper_core_inj ha19 hb19 ((hqOf_eq pa).trans ((congrArg handleToEuc4 hqeq).trans (hqOf_eq pb).symm)))
        · push Not at hb19
          obtain ⟨ub, _, hub_n, hub_eq⟩ := hCA_inner19 b hb19
          have hEq_ub : M_opp.disc.framing (qOf pa) = M_opp.disc.framing (ub, v_cent) := by
            rw [← hCA_fr pa]; exact hEq.trans hub_eq
          by_cases hb_half : ‖(b : Euc 2)‖ ≤ 1 / 2
          · have hub_le : ‖(ub : Euc 2)‖ ≤ 1 / 2 := by
              rw [hub_n, T.hρ_id ‖b.1‖ (norm_nonneg _) (by linarith)]; exact hb_half
            have hvc_in : ‖(v_cent : Euc 2)‖ ≤ TG.δ_in := by rw [show ‖(v_cent : Euc 2)‖ = δ_t from hvcent_norm]; linarith
            exact Set.disjoint_left.mp TG.hNear_self ⟨qOf pa, ⟨hta.1.le, hta.2.1⟩, rfl⟩
              ⟨(ub, v_cent), ⟨hub_le, hvc_in⟩, hEq_ub.symm⟩
          · push Not at hb_half
            have hub_gt_half : (1 / 2 : ℝ) < ‖(ub : Euc 2)‖ := by
              rw [hub_n, ← T.hρ_id (1 / 2) (by norm_num) (by norm_num)]
              exact T.hρ_strictMono ⟨by norm_num, by norm_num⟩ ⟨norm_nonneg _, hb19⟩ hb_half
            have hub_le_rn : ‖(ub : Euc 2)‖ ≤ TG.r_near := by rw [hub_n]; exact hρ_le1 ‖b.1‖ (norm_nonneg _) hb19
            have hqeq : qOf pa = (ub, v_cent) := r2b_10a_Mopp_outer_inj sep l_y false
              (by linarith [hta.1, hrn_ge34]) hub_gt_half.le (by simp) (by simp) hEq_ub
            have hfst : ((qOf pa).1 : Euc 2) = (ub : Euc 2) := congrArg (fun p => (p.1 : Euc 2)) hqeq
            have hqa_rn : TG.r_near < ‖((qOf pa).1 : Euc 2)‖ := hta.1
            rw [hfst] at hqa_rn; linarith
      intro u₁ u₂ hne hEq; exact ⟨not_lt.mp fun h => hNotGt u₁ u₂ hne hEq h, not_lt.mp fun h => hNotGt u₂ u₁ hne.symm hEq.symm h⟩
    have hFin : CA.disc.doublePoints.Finite := by
      have hSl_fin := (hMB1_dp l_y v_cent (by change ‖r2bChildACentralVec false δ_t‖ < ε_tr l_y; rw [hvcent_norm]; exact hδt_εtr)).1
      let ψ_cl (u : ClosedD2) : ClosedD2 :=
        if hu : ‖(u : Euc 2)‖ ≤ 19 / 32 then
          ⟨ψ_vec u.1, mem_closedBall_zero_iff.mpr (by rw [hψ_norm u.1 hu]; exact (hρ_le1 ‖u.1‖ (norm_nonneg _) hu).trans hrn_lt1.le)⟩
        else u
      let emb : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p => (ψ_cl p.1, ψ_cl p.2)
      have hemb_inj : Set.InjOn emb CA.disc.doublePoints := by
        rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hEq
        obtain ⟨ha1, ha2⟩ := hDP_le19 a₁ a₂ ha.1 ha.2; obtain ⟨hb1, hb2⟩ := hDP_le19 b₁ b₂ hb.1 hb.2
        have h1 : ψ_vec a₁.1 = ψ_vec b₁.1 := by simpa only [emb, ψ_cl, ha1, hb1, ↓reduceDIte] using congrArg (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) hEq
        have h2 : ψ_vec a₂.1 = ψ_vec b₂.1 := by simpa only [emb, ψ_cl, ha2, hb2, ↓reduceDIte] using congrArg (fun p : ClosedD2 × ClosedD2 => (p.2 : Euc 2)) hEq
        exact Prod.ext (Subtype.ext (sub25ChildAGlue_inner_radRot_inj T.hρ_id T.hρ_strictMono T.θ_rot ha1 hb1 h1))
          (Subtype.ext (sub25ChildAGlue_inner_radRot_inj T.hρ_id T.hρ_strictMono T.θ_rot ha2 hb2 h2))
      refine Set.Finite.of_finite_image (f := emb) (hSl_fin.subset ?_) hemb_inj
      rintro _ ⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, rfl⟩
      obtain ⟨hu1, hu2⟩ := hDP_le19 u₁ u₂ hne hEq
      obtain ⟨u₁', hu1'_v, _, hu1'_eq⟩ := hCA_inner19 u₁ hu1; obtain ⟨u₂', hu2'_v, _, hu2'_eq⟩ := hCA_inner19 u₂ hu2
      have hψ1 : ψ_cl u₁ = u₁' := Subtype.ext (by simp only [ψ_cl, hu1, ↓reduceDIte, hu1'_v])
      have hψ2 : ψ_cl u₂ = u₂' := Subtype.ext (by simp only [ψ_cl, hu2, ↓reduceDIte, hu2'_v])
      refine ⟨fun heq' => hne (Subtype.ext (sub25ChildAGlue_inner_radRot_inj T.hρ_id T.hρ_strictMono T.θ_rot hu1 hu2
          (by simpa only [emb, hψ1, hψ2, hu1'_v, hu2'_v] using congrArg Subtype.val heq'))), ?_⟩
      change discOffsetCore4D M_opp.disc v_cent.1 (ψ_cl u₁).1 = discOffsetCore4D M_opp.disc v_cent.1 (ψ_cl u₂).1
      rw [hψ1, hψ2]
      change M_opp.disc.extMap (handleToEuc4 (u₁', v_cent)) = M_opp.disc.extMap (handleToEuc4 (u₂', v_cent))
      rw [M_opp.disc.extMap_eq, M_opp.disc.extMap_eq, ← hu1'_eq, ← hu2'_eq]; exact hEq
    have hInner_capBdy : ∀ m, Disjoint (CA.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
      intro m; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hm
      have hu' : ‖(u : Euc 2)‖ < 1 / 2 := hu
      have hcore : CA.disc.core u = M_opp.disc.framing (r2bRotClosedD2 T.θ_rot u, v_cent) := by
        change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u.1, 0))) = _; rw [← M_opp.disc.extMap_eq]; exact hCent u.1 (by linarith)
      rw [hcore] at hm
      exact Set.disjoint_left.mp (hMB1_bdy l_y)
        ⟨(r2bRotClosedD2 T.θ_rot u, v_cent), ⟨by change ‖rotAngle2D T.θ_rot u.1‖ ≤ 5 / 8; rw [norm_rotAngle2D]; linarith,
          by change ‖r2bChildACentralVec false δ_t‖ ≤ ρ_tube l_y; rw [hvcent_norm]; linarith [(hρt_b l_y).1]⟩, rfl⟩
        (mem_iUnion.mpr ⟨m, hm⟩)
    have hClear_NS : ∀ m, Disjoint (Set.range CA.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      intro m; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hNS
      have hvc_ρ : ‖(v_cent : Euc 2)‖ ≤ ρ_tube l_y := by
        change ‖r2bChildACentralVec false δ_t‖ ≤ ρ_tube l_y; rw [hvcent_norm]; linarith [(hρt_b l_y).1]
      have hvc_nz : (v_cent : Euc 2) 1 ≠ 0 := by
        change (r2bChildACentralVec false δ_t) 1 ≠ 0; simp [r2bChildACentralVec, hδt0.ne']
      by_cases hu_half : ‖(u : Euc 2)‖ ≤ 1 / 2
      · have hcore : CA.disc.core u = M_opp.disc.framing (r2bRotClosedD2 T.θ_rot u, v_cent) := by
          change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u.1, 0))) = _; rw [← M_opp.disc.extMap_eq]; exact hCent u.1 (by linarith)
        rw [hcore] at hNS
        exact hMB1_ns l_y (r2bRotClosedD2 T.θ_rot u) v_cent
          (by change ‖rotAngle2D T.θ_rot u.1‖ ≤ 1 / 2; rw [norm_rotAngle2D]; exact hu_half)
          hvc_ρ hvc_nz (mem_iUnion.mpr ⟨m, hNS⟩)
      · push Not at hu_half
        by_cases hu19 : ‖(u : Euc 2)‖ ≤ 19 / 32
        · obtain ⟨u', _, hu'_n, hu'_eq⟩ := hCA_inner19 u hu19; rw [hu'_eq] at hNS
          have hu'_gt : (1 / 2 : ℝ) < ‖(u' : Euc 2)‖ := by
            rw [hu'_n, ← T.hρ_id (1 / 2) (by norm_num) (by norm_num)]
            exact T.hρ_strictMono ⟨by norm_num, by norm_num⟩ ⟨norm_nonneg _, hu19⟩ hu_half
          have hu'_lt1 : ‖(u' : Euc 2)‖ < 1 := by rw [hu'_n]; exact (hρ_le1 ‖u.1‖ (norm_nonneg _) hu19).trans_lt hrn_lt1
          exact r2b_10a_Mopp_outerOpen_clear_neckSlab Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
            sep l_y m false (u', v_cent) hu'_gt.le (mem_ball_zero_iff.mpr hu'_lt1) (fun _ => hvc_nz) hNS
        · push Not at hu19
          by_cases hu1 : ‖(u : Euc 2)‖ < 1
          · let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            have htb := T.hF_taper_bounds p0 hu19
            have hEq_p0 : CA.disc.core u = M_opp.disc.framing (qOf p0) := hCA_fr p0
            rw [hEq_p0] at hNS
            exact r2b_10a_Mopp_outerOpen_clear_neckSlab Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
              sep l_y m false (qOf p0) (by change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 p0))‖; linarith [htb.1, hrn_ge34])
              (mem_ball_zero_iff.mpr (T.hF_open p0 (mem_ball_zero_iff.mpr hu1))) (fun _ => htb.2.2.ne) hNS
          · have hu_eq1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
            let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu_eq1⟩
            have hbdy : CA.disc.core u = ((B.branch x).bA j).map p_att := CA.disc.agrees_boundary p_att
            rw [hbdy] at hNS
            have hSub_ns : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
                Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
              (extra05_neckSlab_sub_exactDualCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)).trans subset_union_right
            exact Set.disjoint_left.mp (((B.branch x).hBody_clear_MA1_exact m).mono
              (cdxUltra25_wideBody_basis_sub (B.branch x) j).1 hSub_ns) ⟨p_att, rfl⟩ hNS
    have hOut_MB1 : ∀ m : Qv.Q.S.κ,
        Disjoint (CA.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖}) (Set.range (sep.M_B1 m).disc.core) := by
      intro m; rw [Set.disjoint_left]; rintro _ ⟨u, hu_ge, rfl⟩ ⟨v, hvEq⟩
      by_cases hu19 : ‖(u : Euc 2)‖ ≤ 19 / 32
      · obtain ⟨u', _, hu'_n, hu'_eq⟩ := hCA_inner19 u hu19
        have hu'_ge : (1 / 2 : ℝ) ≤ ‖(u' : Euc 2)‖ := by
          rw [hu'_n, ← T.hρ_id (1 / 2) (by norm_num) (by norm_num)]
          exact T.hρ_strictMono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨norm_nonneg _, hu19⟩ hu_ge
        have hSl_hit : discOffsetCore4D M_opp.disc v_cent.1 u'.1 = (sep.M_B1 m).disc.core v := by
          change M_opp.disc.extMap (handleToEuc4 (u', v_cent)) = _
          rw [M_opp.disc.extMap_eq, ← hu'_eq]; exact hvEq.symm
        have hv_pos : 0 < ‖(v_cent : Euc 2)‖ := by change 0 < ‖r2bChildACentralVec false δ_t‖; rw [hvcent_norm]; exact hδt0
        have hv_lt : ‖(v_cent : Euc 2)‖ < ε_tr l_y := by change ‖r2bChildACentralVec false δ_t‖ < ε_tr l_y; rw [hvcent_norm]; exact hδt_εtr
        linarith [((hMB1_tr l_y m v_cent hv_pos hv_lt).1 u' v hSl_hit).1]
      · push Not at hu19
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have htb := T.hF_taper_bounds p0 hu19
        have hEq_p0 : M_opp.disc.framing (qOf p0) = (sep.M_B1 m).disc.core v := (hCA_fr p0).symm.trans hvEq.symm
        by_cases hv_half : ‖(v : Euc 2)‖ ≤ 1 / 2
        · exact Set.disjoint_left.mp (TG.hNear_MB1 m) ⟨qOf p0, ⟨htb.1.le, htb.2.1⟩, rfl⟩ ⟨v, hv_half, hEq_p0.symm⟩
        · push Not at hv_half
          have hq_lo : (1 / 2 : ℝ) ≤ ‖((qOf p0).1 : Euc 2)‖ := by
            change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 p0))‖; linarith [htb.1, hrn_ge34]
          change (sep.M_B1 l_y).disc.framing (qOf p0) = (sep.M_B1 m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) at hEq_p0
          rw [sep.validMB1.hCollar l_y (qOf p0) hq_lo, sep.validMB1.hCollar m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv_half.le] at hEq_p0
          by_cases hml : m = l_y
          · subst hml
            have hpeq := swarmMeridianB_handle_injective
              ((Qv.Q.cornerChart l_y).chart.scaledEmbed_injOn (Qv.Q.cornerChart l_y).scale_four.le
                (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨qOf p0, rfl⟩))
                (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)) hEq_p0)
            have hw0 : ((qOf p0).2 : Euc 2) 1 = 0 := by simpa using congrArg (fun p : StandardHandle => (p.2 : Euc 2) 1) hpeq
            linarith [htb.2.2]
          · have hInL := (Qv.Q.cornerChart l_y).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_y).scale_four.le
              ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨qOf p0, rfl⟩), rfl⟩
            have hInM := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
              ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩), rfl⟩
            exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint (Ne.symm hml)) hInL (hEq_p0 ▸ hInM)
    have hTransfer (m : Qv.Q.S.κ) :=
      let hv_pos : 0 < ‖(v_cent : Euc 2)‖ := by change 0 < ‖r2bChildACentralVec false δ_t‖; rw [hvcent_norm]; exact hδt0
      let hv_lt : ‖(v_cent : Euc 2)‖ < ε_tr l_y := by change ‖r2bChildACentralVec false δ_t‖ < ε_tr l_y; rw [hvcent_norm]; exact hδt_εtr
      let htr := hMB1_tr l_y m v_cent hv_pos hv_lt
      r2b_childA_cap_transfer_of_central_slice P.orient (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        CA (sep.M_B1 l_y) (sep.M_B1 m) v_cent T.θ_rot (9 / 16) (by norm_num) hCent (hOut_MB1 m)
        htr.1 (Classical.choice htr.2.2)
    have hGood : CdxUltra25TopCapGood (sep := sep) CA :=
      ⟨extra05E_sub25_childA_small η_fill (sep.validMB1.hSmall l_y) hSub_MB1,
       hInner_capBdy, hClear_NS, fun m => (hTransfer m).1, fun m => (hTransfer m).2.1, fun m => (hTransfer m).2.2⟩
    exact ⟨CA, hFin, hSub_MB1,
      fun y' => Set.disjoint_left.mpr (by rintro _ ⟨q, hq, rfl⟩ hm; exact (hOpen_all q hq).2.1 y' hm),
      fun l => Set.disjoint_left.mpr (by rintro _ ⟨q, hq, rfl⟩ hm; exact (hOpen_all q hq).1 l hm),
      Set.disjoint_left.mpr (by rintro _ ⟨q, hq, rfl⟩ hm; exact (hOpen_all q hq).2.2 hm),
      hGood⟩
  choose CA hFin hSub hBody hS1 hExt hGood using hPer
  exact ⟨{
    CA := CA, hFinA := hFin, hGoodA := hGood, hSub_MB1 := hSub
    hOpenA_body := hBody, hOpenA_stage1 := hS1, hOpenA_ext := hExt }⟩

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_caseA_wideChildACaps

end Poincare4DModern.Core
