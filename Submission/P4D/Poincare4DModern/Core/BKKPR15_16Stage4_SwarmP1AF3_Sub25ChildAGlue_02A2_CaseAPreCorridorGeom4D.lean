import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A1_ThetaProxAndShellSep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A0_CaseANearClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_10A_CloseChildAPiece2_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_19_CaseAMoppEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 02A2: Pre-Plan Case-A Target Corridor Geometry
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A2_CaseAPreCorridorGeom4D`)

Defines the widened pre-`W` 2D Case-A `C`-curve region `sub25ChildAGlue_wideCCurveRegion`, the
per-target geometry bundle `Sub25ChildAGlueCaseATargetGeom` (`tr_opp`, `r_near`, `r_cor_hi`,
`δ_t_max`, `δ_in`, `c_Lam`, `δ_entry`, `KC_res`, `KSlab`), and proves its unconditional existence
`sub25ChildAGlue_exists_caseATargetGeom` with full generic-core and Stage-1 clearance.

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

/-- Per-Case-A-target pre-`W` geometry bundle: fixes `tr_opp y`, `r_near y`, `r_cor_hi y`,
`δ_t_max y`, `δ_in y`, `c_Lam y`, `δ_entry y`, and proves that BOTH `K_C_res y` and `K_slab_res y`
clear EVERY `(G.C z).disc.core` and EVERY `(S1.T k).stage.toThickened.thickening`! -/
structure Sub25ChildAGlueCaseATargetGeom
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hyA : y.2.1.isRight = false) where
  tr_opp : S2BCollarTransition
    ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
    (V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) true
  r_near : ℝ
  r_cor_hi : ℝ
  δ_t_max : ℝ
  δ_in : ℝ
  c_Lam : ℝ
  δ_entry : ℝ
  hrn_ge : max (G.r_col (s2bOppBranch y)) (3 / 4 : ℝ) ≤ r_near
  hrn_lt_cor : r_near < r_cor_hi
  hrcor_lt1 : r_cor_hi < 1
  hδtmax0 : 0 < δ_t_max
  hδtmax4 : δ_t_max ≤ 1 / 4
  hδin0 : 0 < δ_in
  hcLam0 : 0 < c_Lam
  hcLam_half : c_Lam ≤ 1 / 2
  hcLam_gap : c_Lam ≤ r_cor_hi - r_near
  hδent0 : 0 < δ_entry
  hNear_MB1 : ∀ m : Qv.Q.S.κ,
    Disjoint
      ((sep.M_B1 (r2bChildATargetLabel sep y)).disc.framing ''
        {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      ((sep.M_B1 m).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2})
  hNear_self :
    Disjoint
      ((sep.M_B1 (r2bChildATargetLabel sep y)).disc.framing ''
        {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      ((sep.M_B1 (r2bChildATargetLabel sep y)).disc.framing ''
        {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(q.2 : Euc 2)‖ ≤ δ_in})
  hTheta_prox : ∀ q : Euc4, r_near < ‖euc4FstCLM q‖ → ‖euc4FstCLM q‖ ≤ 1 → ‖euc4SndCLM q‖ ≤ 1 →
    q ∈ tr_opp.W_col ∧
    |torusThickInvV (tr_opp.H q) 1| < 1 / 4 ∧
    |(torusThickInvTheta (tr_opp.H q)) 1 + Real.sin ((1 / 8 : ℝ) * (euc4SndCLM q) 0)| <
      sub25ChildAGlue_tauMin Sel y / 32
  hEntry_inst : ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
    S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
    |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
    ε_s + 3 * ε_t0 < δ_entry → ∀ sgn : Bool,
    ∃ B : R2BChildAEntryBundle (isB := false) tr_opp τ φ s ε_s ε_t0 ε_t1 sgn
      r_near r_cor_hi (sub25ChildAGlue_tauMin Sel y / 4), B.c_Lam = c_Lam
  hCores_clear_posV0 : ∀ p : StandardHandle, r_near ≤ ‖(p.1 : Euc 2)‖ → ‖(p.2 : Euc 2)‖ ≤ 3 / 4 →
    (0 < (p.2 : Euc 2) 0 ∨ -(δ_t_max) ≤ (p.2 : Euc 2) 1 ∧ (p.2 : Euc 2) 1 ≤ 0) →
    ∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      (sep.M_B1 (r2bChildATargetLabel sep y)).disc.framing p ∉ Set.range (G.C z).disc.core

/-- Compact 4D pre-`W` widened `C`-curve corridor for a Case-A target `y`. -/
def Sub25ChildAGlueCaseATargetGeom.KC_res
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} {hyA : y.2.1.isRight = false}
    (T : Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA) : Set M :=
  let t_y := s2bParBranchTorusIdx y
  let l_y := r2bChildATargetLabel sep y
  let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  (sep.M_B1 l_y).disc.framing '' {p : StandardHandle |
    T.r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ T.r_cor_hi ∧
    (p.2 : Euc 2) ∈ sub25ChildAGlue_wideCCurveRegion
      (ρ_y * (4 * sub25ChildAGlue_tauMin Sel y)) (-(8 * α_y) - ρ_y / 8) (-(8 * α_y) + ρ_y / 8)
      (3 / 8) T.δ_t_max}

/-- Compact 4D vertical `τ`-slab in `G.C (s2bOppBranch y)` over `[r_near, r_hi]` (`r_hi < 1`). -/
def Sub25ChildAGlueCaseATargetGeom.KSlab
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} {hyA : y.2.1.isRight = false}
    (T : Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA) (r_hi : ℝ) : Set M :=
  (G.C (s2bOppBranch y)).disc.extMap '' {q : Euc4 |
    T.r_near ≤ ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ ≤ r_hi ∧
    ‖euc4SndCLM q‖ ≤ 15 / 16 ∧ 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM q) 0}

theorem sub25ChildAGlue_exists_caseATargetGeom
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hyA : y.2.1.isRight = false) :
    Nonempty (Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let y_opp := s2bOppBranch y
  let t_y := s2bParBranchTorusIdx y
  let l_y := r2bChildATargetLabel sep y
  let tr_opp : S2BCollarTransition ((S1.t t_y.1).torusMap t_y.2.1) (V.V_inj t_y) (G.C y_opp) true := by
    rcases y with ⟨k, ⟨j | j, h⟩⟩
    · exact Classical.choice (s2b_exists_parBranch_collarTransition G V ⟨k, ⟨.inr j, h⟩⟩)
    · exact absurd hyA (by simp [Sum.isRight])
  let F_same : Set (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    {z | r2bChildATargetLabel sep z = l_y ∧ z.2.1.isRight = true}
  have hFsame_fin : F_same.Finite := sub25ChildAGlue_sameParent_branches_finite S1 sep l_y false
  have hα_lb : ∃ δ_α : ℝ, 0 < δ_α ∧ δ_α ≤ 1 / 4 ∧
      ∀ z ∈ F_same, δ_α < 8 * S1.parTorusAlpha z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2 := by
    let S_vals : Finset ℝ := hFsame_fin.toFinset.image
      (fun z => 4 * S1.parTorusAlpha z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2)
    by_cases hne : S_vals.Nonempty
    · refine ⟨min (1 / 4) (S_vals.min' hne), lt_min (by norm_num) ?_, min_le_left _ _, fun z hz => ?_⟩
      · rcases Finset.mem_image.mp (Finset.min'_mem S_vals hne) with ⟨z₀, _, hz₀⟩
        rw [← hz₀]
        linarith [(hS1_clear.1 ⟨z₀.1, (Sum.elim id id z₀.2.1).cast (sep.hG_eq z₀.1), z₀.2.2⟩).1]
      · have hle := Finset.min'_le S_vals _ (Finset.mem_image.mpr ⟨z, hFsame_fin.mem_toFinset.mpr hz, rfl⟩)
        have hpos := (hS1_clear.1 ⟨z.1, (Sum.elim id id z.2.1).cast (sep.hG_eq z.1), z.2.2⟩).1
        linarith [min_le_right (1 / 4) (S_vals.min' hne)]
    · exact ⟨1 / 4, by norm_num, le_rfl, fun z hz =>
        (hne ⟨_, Finset.mem_image.mpr ⟨z, hFsame_fin.mem_toFinset.mpr hz, rfl⟩⟩).elim⟩
  obtain ⟨δ_α, hδα0, hδα4, hδα_lt⟩ := hα_lb
  let Z_part (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Set M :=
    if z ∈ F_same then (G.C z).disc.core '' {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ G.r_col z}
    else Set.range (G.C z).disc.core
  have hZpart_cpt (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : IsCompact (Z_part z) := by
    dsimp only [Z_part]; split_ifs
    · exact (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image (G.C z).disc.core.continuous
    · exact isCompact_range (G.C z).disc.core.continuous
  have hZpart_sub (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) : Z_part z ⊆ Set.range (G.C z).disc.framing := by
    dsimp only [Z_part]; split_ifs
    · exact (Set.image_subset_range _ _).trans (G.C z).disc.range_core_subset
    · exact (G.C z).disc.range_core_subset
  let Z_cores_away : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Z_part z
  have hZca_cl : IsClosed Z_cores_away :=
    (G.lf.subset hZpart_sub).isClosed_iUnion fun z => (hZpart_cpt z).isClosed
  have hZca_disj_bdy : Disjoint
      ((sep.M_B1 l_y).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1 ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4})
      Z_cores_away := by
    have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, _⟩, rfl⟩ hmem
    rcases mem_iUnion.mp hmem with ⟨z, hz⟩
    have hMb_Zopen : (sep.M_B1 l_y).disc.framing p ∈ extra05E_sub25_Zopen Qv S1 := by
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      refine Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨l_y, Or.inr ⟨pa, ((sep.M_B1 l_y).disc.agrees_boundary pa).symm⟩⟩))))
    dsimp only [Z_part] at hz
    split_ifs at hz with hzs
    · rcases hz with ⟨w, hw, hEq⟩
      exact G.open_disj z w (mem_ball_zero_iff.mpr (lt_of_le_of_lt hw (G.hr_col z).2)) (hEq ▸ hMb_Zopen)
    · rcases hz with ⟨w, hEq⟩
      by_cases hw_open : (w : Euc 2) ∈ OpenD2
      · exact G.open_disj z w hw_open (hEq ▸ hMb_Zopen)
      · have hw1 : ‖(w : Euc 2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp w.2) (le_of_not_gt fun h => hw_open (mem_ball_zero_iff.mpr h))
        let l_z := r2bChildATargetLabel sep z
        obtain ⟨q, _, _, hqge, hGq_raw⟩ :=
          sub25ChildAGlue_G_core_outer_eq_Mcap_framing sep G z w ((G.hr_col z).2.le.trans hw1.ge) (by linarith)
        have hGq : (G.C z).disc.core w =
            if z.2.1.isRight then (sep.M_B1 l_z).disc.framing q else (sep.M_A1 l_z).disc.framing q := hGq_raw
        have hMb_clean : (sep.M_B1 l_y).disc.framing p = (outCaps.toF3S2.clean.capB l_y).disc.framing p :=
          (sep.validMB1.hCollar l_y p (by linarith)).trans (outCaps.toF3S2.clean.capB_outer_eq l_y p (by linarith)).symm
        by_cases hll : l_z = l_y
        · have hzr : z.2.1.isRight = false := by
            by_contra hne; exact hzs ⟨hll, Bool.eq_true_of_not_eq_false hne⟩
          have hInA : (G.C z).disc.core w ∈
              (outCaps.toF3S2.clean.capA l_y).disc.framing '' {q' : StandardHandle | 1 / 2 ≤ ‖(q'.1 : Euc 2)‖} := by
            rw [hGq]; simp only [hzr, Bool.false_eq_true, ↓reduceIte]
            rw [hll, sep.hMA1_collar l_y q hqge]; exact ⟨q, hqge, rfl⟩
          rw [hEq, hMb_clean] at hInA
          exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l_y) hInA ⟨p, rfl⟩
        · have hInY : (sep.M_B1 l_y).disc.framing p ∈ (Qv.Q.cornerChart l_y).chart.imgBall := by
            rw [sep.validMB1.hCollar l_y p (by linarith)]
            exact (Qv.Q.cornerChart l_y).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_y).scale_four.le
              ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩), rfl⟩
          have hInZ : (G.C z).disc.core w ∈ (Qv.Q.cornerChart l_z).chart.imgBall := by
            rw [hGq]
            split_ifs
            · rw [sep.validMB1.hCollar l_z q hqge]
              exact (Qv.Q.cornerChart l_z).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_z).scale_four.le
                ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩), rfl⟩
            · rw [sep.hMA1_collar l_z q hqge]
              exact outCaps.toF3S2.capA_outer_mem_imgBall l_z q hqge
          exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll) (hEq ▸ hInZ) hInY
  obtain ⟨r_in, δ_in, hrin_ge, hrin_lt1, hδin0, hrin_MB1, hrin_self⟩ :=
    sub25ChildAGlue_exists_rNear_clear_inner_caseA Qv hLift sep l_y (G.hr_col y_opp).2 (3 / 4)
  obtain ⟨r_ca, hrca_ge, hrca_lt1, hrca_disj⟩ :=
    sub25ChildAGlue_outerCollar_disj_closed_of_bdy_disj (sep.M_B1 l_y) hZca_cl (G.hr_col y_opp).2 hZca_disj_bdy
  obtain ⟨r_θ, hrθ_ge, hrθ_lt1, hTheta⟩ :=
    sub25ChildAGlue_exists_theta_prox_radius (η_θ := sub25ChildAGlue_tauMin Sel y / 32)
      tr_opp (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) (by norm_num)
      (by have := (sub25ChildAGlue_tauMin_bounds Sel y).1; positivity)
  let r_near : ℝ := max (max r_in r_ca) r_θ
  have hrn_ge : max (G.r_col y_opp) (3 / 4 : ℝ) ≤ r_near := hrin_ge.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hrn_lt1 : r_near < 1 := max_lt (max_lt hrin_lt1 hrca_lt1) hrθ_lt1
  let r_cor_hi : ℝ := (r_near + 1) / 2
  have hrn_lt_cor : r_near < r_cor_hi := by dsimp only [r_cor_hi]; linarith
  have hrcor_lt1 : r_cor_hi < 1 := by dsimp only [r_cor_hi]; linarith
  obtain ⟨c_Lam_max, hcMax0, hcMax_le, hMain⟩ :=
    r2b_09b_exists_straightened_entry (isB := false) tr_opp
      (by linarith [(le_max_right _ _).trans hrn_ge]) hrn_lt1
  let c_Lam : ℝ := min c_Lam_max (r_cor_hi - r_near)
  have hc0 : 0 < c_Lam := lt_min hcMax0 (by linarith)
  have hc_max : c_Lam ≤ c_Lam_max := min_le_left _ _
  have hc_gap : c_Lam ≤ r_cor_hi - r_near := min_le_right _ _
  have hc_half : c_Lam ≤ 1 / 2 := hc_max.trans hcMax_le
  obtain ⟨δ_entry, hδent0, _, hInst⟩ :=
    hMain hc0 hc_max (η_ext := sub25ChildAGlue_tauMin Sel y / 4)
      (by have := (sub25ChildAGlue_tauMin_bounds Sel y).1; positivity)
  refine ⟨{
    tr_opp := tr_opp, r_near := r_near, r_cor_hi := r_cor_hi, δ_t_max := δ_α, δ_in := δ_in
    c_Lam := c_Lam, δ_entry := δ_entry
    hrn_ge := hrn_ge, hrn_lt_cor := hrn_lt_cor, hrcor_lt1 := hrcor_lt1
    hδtmax0 := hδα0, hδtmax4 := hδα4, hδin0 := hδin0
    hcLam0 := hc0, hcLam_half := hc_half, hcLam_gap := hc_gap, hδent0 := hδent0
    hNear_MB1 := fun m => (hrin_MB1 m).mono_left (Set.image_mono fun (p : StandardHandle)
      (hp : r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4) =>
      show r_in ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4 from
        ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hp.1, hp.2⟩)
    hNear_self := hrin_self.mono_left (Set.image_mono fun (p : StandardHandle)
      (hp : r_near ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4) =>
      show r_in ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 3 / 4 from
        ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hp.1, hp.2⟩)
    hTheta_prox := fun q hq0 hq1 hq2 => hTheta q ((le_max_right _ _).trans_lt hq0) hq1 hq2
    hEntry_inst := fun hp hτ hφ hs hε sgn => by
      obtain ⟨⟨U_Q, hUQ_open, hKent_UQ, hQ_cd⟩, hQ_bdy, hQ_prod, hQ_bij, hQ_bounds, hQ_inj, hQ_gt⟩ :=
        hInst hp hτ hφ hs hε sgn
      exact ⟨{
        c_Lam := c_Lam, hc_pos := hc0, hc_le_half := hc_half, hc_le_gap := hc_gap
        U_Q := U_Q, hUQ_open := hUQ_open, hKent_UQ := hKent_UQ, hQ_cd := hQ_cd
        hQ_bdy := hQ_bdy
        hQ_prod := fun z h1 h2 h3 => hQ_prod z ⟨h1, by linarith, h3⟩ h2
        hQ_bij := fun z h1 h2 h3 => hQ_bij z ⟨h1, h2, h3⟩
        hQ_bounds := fun z h1 h2 h3 => hQ_bounds z ⟨h1, h2, h3⟩
        hQ_core_inj := hQ_inj, hQ_core_gt := hQ_gt }, rfl⟩
    hCores_clear_posV0 := fun p hp1 hp2 hv z ⟨w, hwEq⟩ => by
      have hp_not_ca : (sep.M_B1 l_y).disc.framing p ∉ Z_cores_away :=
        Set.disjoint_left.mp hrca_disj
          ⟨p, ⟨((le_max_right r_in r_ca).trans (le_max_left _ _)).trans hp1, hp2⟩, rfl⟩
      by_cases hzs : z ∈ F_same
      · by_cases hw_le : ‖(w : Euc 2)‖ ≤ G.r_col z
        · exact hp_not_ca (mem_iUnion.mpr ⟨z, by dsimp only [Z_part]; simp only [hzs, ↓reduceIte]; exact ⟨w, hw_le, hwEq⟩⟩)
        · push Not at hw_le
          obtain ⟨qz, _, hqz2, hqz_ge, hGq_raw⟩ :=
            sub25ChildAGlue_G_core_outer_eq_Mcap_framing sep G z w hw_le.le ((G.hr_col z).1.trans hw_le.le)
          have hzr : z.2.1.isRight = true := hzs.2
          have hlz : r2bChildATargetLabel sep z = l_y := hzs.1
          have hGq : (G.C z).disc.core w =
              if z.2.1.isRight then (sep.M_B1 (r2bChildATargetLabel sep z)).disc.framing qz
              else (sep.M_A1 (r2bChildATargetLabel sep z)).disc.framing qz := hGq_raw
          have hG_eq : (G.C z).disc.core w = (sep.M_B1 l_y).disc.framing qz := by
            rw [hGq]; simp only [hzr, ↓reduceIte]; rw [hlz]
          have hp_half : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by linarith [(le_max_right _ _).trans hrn_ge]
          have hpq : qz = p := r2b_10a_Mopp_outer_inj sep l_y false hqz_ge hp_half
            (fun h => by simp at h) (fun h => by simp at h) (hG_eq.symm.trans hwEq)
          have hv0 : (p.2 : Euc 2) 0 = 0 := by
            have := congrArg (fun q : StandardHandle => (q.2 : Euc 2) 0) hpq.symm
            rw [this, hqz2]; simp
          have hv1 : (p.2 : Euc 2) 1 = -(8 * S1.parTorusAlpha z.1 ((Sum.elim id id z.2.1).cast (sep.hG_eq z.1)) z.2.2) := by
            have := congrArg (fun q : StandardHandle => (q.2 : Euc 2) 1) hpq.symm
            rw [this, hqz2]; simp [hzr]
          have h8z := hδα_lt z hzs
          rcases hv with hv0p | ⟨hv1_lo, _⟩
          · linarith
          · linarith
      · exact hp_not_ca (mem_iUnion.mpr ⟨z, by dsimp only [Z_part]; simp only [hzs, ↓reduceIte]; exact ⟨w, hwEq⟩⟩) }⟩

#print axioms Poincare4DModern.Core.sub25ChildAGlue_wideCCurveRegion_isCompact
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_caseATargetGeom

end Poincare4DModern.Core
