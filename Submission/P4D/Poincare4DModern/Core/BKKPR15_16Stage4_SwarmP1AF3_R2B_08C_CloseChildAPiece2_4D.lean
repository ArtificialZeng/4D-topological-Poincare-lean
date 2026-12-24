import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09A_Sub25ChildAAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2_02_Stage1AndCapBExactClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_08C: Unconditional Closure of `ChildA` Piece 2 (`CapFromModelTaper`)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_08C_CloseChildAPiece2_4D`)

Unconditionally proves **`P₂ : R2BChildAPiece2_CapFromModelTaper`** from `R2B_09A_Sub25ChildAAssembly4D`,
combining compiled `R2B_08A_ChildAPairingTransfer4D` and `R2B_08B_ChildATubeClearAndEnv4D` with
`R2_02_Stage1AndCapBExactClear4D` to build literal `Extra05ESub25ChildAData Body` from any
`R2BChildAModelTaperData` provider on `Spec : R2BSub25ChildAShellSpec Body`:

1. **Section 1 — Elementary Geometry & Branch Helpers**:
   - `r2b_08c_torusBasisAMap_mem`, `r2b_08c_branch_bA_subset_bodyEnv`,
     `r2b_08c_branch_bodyEnv_clear_exact`, `r2b_08c_mopp_outer_injOn`,
     `r2b_08c_mopp_outer_clear_stage1_and_ext`, `r2b_08c_mopp_outer_clear_neckSlab`.
2. **Section 2 — Per-Puncture `SmoothCap4D` Construction & All 11 `ChildA` Properties**:
   - Builds `CA : SmoothCap4D ((Body.branch x).bA j)` via `M_opp.disc.extMap ∘ T.F_cap`
     (with `locally_injective_of_bij_fderiv_disc`),
   - Proves `hSub_Mcap`, `hOpen_disj_body`, `hOpen_disj_stage1`, `hOpen_disj_ext`,
     `hInner_clear_capBdy`, `hClear_neckSlab`, `hFin` (via exact 2-zone injectivity +
     `sep.hMA1_finDP` / `r2b_sep_simultaneous_childA_thresholds`), and `hHit_inner`,
     `hHit_transv`, `hPair` (via `r2b_childA_cap_transfer_of_central_slice`).
3. **Section 3 — Unconditional `P₂` Closure & `k = 1` Concrete `ChildA` Reduction**:
   - `r2b_08c_childA_piece2_uncond : R2BChildAPiece2_CapFromModelTaper`
   - `r2b_08c_sub25_childA_of_piece1`: reduces concrete `ChildA` closure on `R2BSub25ChildAShellSpec`
     to the single remaining piece `P₁ : R2BChildAPiece1_ModelTaperMap` (`k : 2 → 1`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Elementary Helpers & Outer-Collar Clearance / Injectivity -/

section ChildAPiece2Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2b_08c_fst_euc2Prod (a b : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma r2b_08c_snd_euc2Prod (a b : Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma r2b_08c_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  unfold torusBasisAMap
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ⟩),
    ⟨_, mem_closedBall_zero_iff.mpr hv.le⟩), ⟨?_, trivial⟩, rfl⟩
  have ht : |(1 / 8 : ℝ) * (p.1.2 : Euc 2) 0| ≤ 1 / 8 := by
    have h1 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi],
      by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
  have hsq : 1 ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)]
  change (1 / 16 : ℝ) ≤ _
  nlinarith [hsq, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma r2b_08c_branch_bA_subset_bodyEnv
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) :
    Set.range (B.bA j).map ⊆ B.bodyEnv := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q =>
    rintro _ ⟨q, rfl⟩
    refine Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
    exact ⟨torusBasisAMap q, r2b_08c_torusBasisAMap_mem q, (Q.hbA_eq j q).symm⟩

private lemma r2b_08c_branch_bodyEnv_clear_exact
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (B : Extra05ESub25BodyBranch G x) (m : Qv.Q.S.κ) :
    Disjoint B.bodyEnv (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  cases B with
  | embedded E => exact E.hRange_clear_exact m
  | punctured Q => exact Q.hBody_clear_exact m

/-- On the outer collar `{1/2 ≤ ‖p.1‖}`, `(r2bChildAMOppCap sep l isB).disc.framing p` agrees
identically with `outCaps.toF3S2.clean.capA l` (`isB = true`) or `capB l` (`isB = false`). -/
private lemma r2b_08c_mopp_outer_eq_clean
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (isB : Bool) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    (r2bChildAMOppCap sep l isB).disc.framing p =
      if isB then (outCaps.toF3S2.clean.capA l).disc.framing p
      else (outCaps.toF3S2.clean.capB l).disc.framing p := by
  cases isB
  · simp only [r2bChildAMOppCap, Bool.false_eq_true, ↓reduceIte]
    exact (sep.validMB1.hCollar l p hp).trans (outCaps.toF3S2.clean.capB_outer_eq l p hp).symm
  · simp only [r2bChildAMOppCap, ↓reduceIte]
    exact sep.hMA1_collar l p hp

/-- Injectivity of `(r2bChildAMOppCap sep l isB).disc.framing` on `{1/2 ≤ ‖p.1‖, ‖p.2‖ ≤ c_b}`
whenever `c_b ≤ deltaInjA l` (in Case B) or arbitrary `c_b` (in Case A). -/
private lemma r2b_08c_mopp_outer_injOn
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (isB : Bool) {c_b : ℝ}
    (hcb : c_b ≤ if isB then outCaps.toF3S2.deltaInjA l else 3 / 4) :
    Set.InjOn (r2bChildAMOppCap sep l isB).disc.framing
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ c_b} := by
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  intro p₁ hp₁ p₂ hp₂ hEq
  cases isB
  · change (sep.M_B1 l).disc.framing p₁ = (sep.M_B1 l).disc.framing p₂ at hEq
    rw [sep.validMB1.hCollar l p₁ hp₁.1, sep.validMB1.hCollar l p₂ hp₂.1] at hEq
    have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    have hmod := hInj4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p₁, rfl⟩))
      (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p₂, rfl⟩)) hEq
    exact swarmMeridianB_handle_injective hmod
  · simp only [↓reduceIte] at hcb
    change (sep.M_A1 l).disc.framing p₁ = (sep.M_A1 l).disc.framing p₂ at hEq
    rw [sep.hMA1_collar l p₁ hp₁.1, sep.hMA1_collar l p₂ hp₂.1] at hEq
    exact outCaps.toF3S2.capA_outer_injOn l ⟨hp₁.1, hp₁.2.trans hcb⟩ ⟨hp₂.1, hp₂.2.trans hcb⟩ hEq

/-- Every open outer-collar point `p` (`1/2 ≤ ‖p.1‖ < 1`) of `M_opp = r2bChildAMOppCap sep l isB`
avoids EVERY Stage-1 thickening `(S1.T k').stage.toThickened.thickening` AND EVERY
`v5cStage1ExtObstacle S1 k₀`! -/
private lemma r2b_08c_mopp_outer_open_clear_stage1_and_ext
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (isB : Bool) (p : StandardHandle)
    (hp_lo : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) (hp_hi : ‖(p.1 : Euc 2)‖ < 1) :
    (∀ k' : Qv.Q.S.κ, (r2bChildAMOppCap sep l isB).disc.framing p ∉
      (S1.T k').stage.toThickened.thickening) ∧
    (∀ k₀ : Qv.Q.S.κ, (r2bChildAMOppCap sep l isB).disc.framing p ∉
      SwarmV5Close.v5cStage1ExtObstacle S1 k₀) := by
  set y := (r2bChildAMOppCap sep l isB).disc.framing p
  have hy_clean : y = if isB then (outCaps.toF3S2.clean.capA l).disc.framing p
      else (outCaps.toF3S2.clean.capB l).disc.framing p :=
    r2b_08c_mopp_outer_eq_clean sep l isB p hp_lo
  have hy_car : y ∈ outCaps.toF3S2.clean.carrierUnion := by
    rw [hy_clean]
    refine mem_iUnion.mpr ⟨l, ?_⟩
    cases isB
    · exact Or.inr ⟨p, rfl⟩
    · exact Or.inl ⟨p, rfl⟩
  have hy_Z : y ∈ outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    Or.inl (Or.inl hy_car)
  have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr hp_hi
  have hStage1 : ∀ k' : Qv.Q.S.κ, y ∉ (S1.T k').stage.toThickened.thickening := by
    intro k' hmem
    rw [S1.stage1_thickening_eq k'] at hmem
    rcases hmem with hRet | hTor
    · exact Set.disjoint_left.mp (hS1_clear.2.2.2.2.1 k') hRet hy_Z
    · rcases mem_iUnion.mp hTor with ⟨j', hj'⟩
      have hEx := hS1_clear.2.2.2.1 k' j'
      cases hk : S1.kind k' j' with
      | localFill =>
        simp only [hk] at hEx
        exact Set.disjoint_left.mp hEx.2 hj' (Or.inl (Or.inl hy_Z))
      | parallelTorus l' sgn' α' ρ' hα' hρ'0 hρ' _ _ =>
        simp only [hk] at hEx
        obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
        rcases hsub hj' with hKn | hPar
        · exact Set.disjoint_left.mp hKn_disj hKn (Or.inl (Or.inl hy_Z))
        · by_cases hll' : l' = l
          · subst hll'
            rw [hy_clean] at hPar
            cases isB
            · exact Set.disjoint_left.mp
                (outCaps.toF3S2.clean.capB_open_disj_own_par l' sgn' hα' hρ'0 hρ')
                ⟨p, hp_open, rfl⟩ hPar
            · exact Set.disjoint_left.mp
                (outCaps.toF3S2.clean.capA_open_disj_own_par l' sgn' hα' hρ'0 hρ')
                ⟨p, hp_open, rfl⟩ hPar
          · have hSub_bp := (SwarmV5.swarmLiftParTorus Qv hLift l' sgn' hα' hρ'0 hρ').subset_body_union_puncture hPar
            rw [hy_clean] at hSub_bp
            rcases hSub_bp with hB | hP
            · cases isB
              · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body l l' (Ne.symm hll'))
                  ⟨p, rfl⟩ hB
              · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_foreign_body l l' (Ne.symm hll'))
                  ⟨p, rfl⟩ hB
            · cases isB
              · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l l') ⟨p, rfl⟩ hP
              · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l l') ⟨p, rfl⟩ hP
  refine ⟨hStage1, fun k₀ hExt => ?_⟩
  rcases hExt with ((hFor | hLoc) | (hOwnCol | hForCol))
  · rcases mem_iUnion.mp hFor with ⟨l', hl'⟩
    exact hStage1 l'.1 hl'
  · rcases mem_iUnion.mp hLoc with ⟨k₂, hk₂⟩
    rcases mem_iUnion.mp hk₂ with ⟨j₂, hj₂⟩
    have hEx := hS1_clear.2.2.2.1 k₂ j₂
    cases hk : S1.kind k₂ j₂ with
    | parallelTorus => simp [hk] at hj₂
    | localFill =>
      simp only [hk] at hEx hj₂
      exact Set.disjoint_left.mp hEx.1 hj₂ (Or.inl (Or.inl hy_Z))
  · have hcol : y ∈ Set.range (Qv.Q.S.outerCollar k₀).collarMap := Set.image_subset_range _ _ hOwnCol
    rw [hy_clean] at hcol
    cases isB
    · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar l k₀) ⟨p, rfl⟩ hcol
    · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_collar l k₀) ⟨p, rfl⟩ hcol
  · rcases mem_iUnion.mp hForCol with ⟨l', hcol⟩
    rw [hy_clean] at hcol
    cases isB
    · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar l l'.1) ⟨p, rfl⟩ hcol
    · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_collar l l'.1) ⟨p, rfl⟩ hcol

/-- Every open outer-collar point `p` (`1/2 ≤ ‖p.1‖ < 1`, and `(p.2 : Euc 2) 1 ≠ 0` when `isB = false`)
of `M_opp = r2bChildAMOppCap sep l isB` avoids EVERY `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`! -/
private lemma r2b_08c_mopp_outer_open_clear_neckSlab
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l m : Qv.Q.S.κ) (isB : Bool) (p : StandardHandle)
    (hp_lo : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) (hp_hi : ‖(p.1 : Euc 2)‖ < 1)
    (hw1 : isB = false → (p.2 : Euc 2) 1 ≠ 0) :
    (r2bChildAMOppCap sep l isB).disc.framing p ∉
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hp_open : (p.1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr hp_hi
  cases isB
  · intro hmem
    change (sep.M_B1 l).disc.framing p ∈ _ at hmem
    have hClean : (sep.M_B1 l).disc.framing p = (outCaps.toF3S2.clean.capB l).disc.framing p :=
      (sep.validMB1.hCollar l p hp_lo).trans (outCaps.toF3S2.clean.capB_outer_eq l p hp_lo).symm
    rcases hmem with hNeck | hSlab
    · have hNeck_sub := swarmP1AF3R2_exactContractionNeck_subset_body_union_punc Qv hLift m (1 / 16) hNeck
      rw [hClean] at hNeck_sub
      rcases hNeck_sub with hB | hP
      · by_cases hml : m = l
        · subst hml
          exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body m)
            ⟨p, hp_open, rfl⟩ hB
        · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body l m (Ne.symm hml))
            ⟨p, rfl⟩ hB
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l m) ⟨p, rfl⟩ hP
    · rcases hSlab with ⟨_, ⟨q, ⟨_, hq2⟩, rfl⟩, hEq⟩
      have hCol := sep.validMB1.hCollar l p hp_lo
      rw [hCol] at hEq
      by_cases hml : m = l
      · subst hml
        have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        have hmod := hInj4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩))
          (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)) hEq
        have hqp : q = p := swarmMeridianB_handle_injective hmod
        have hw0 : (p.2 : Euc 2) 1 = 0 := hqp ▸ hq2
        exact hw1 rfl hw0
      · have h1 : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q) ∈
            (Qv.Q.cornerChart m).chart.imgBall :=
          (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩), rfl⟩
        have h2 : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
            (Qv.Q.cornerChart l).chart.imgBall :=
          (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
            ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩), rfl⟩
        rw [hEq] at h1
        exact Set.disjoint_left.mp (hCorner_pw hml) h1 h2
  · change (sep.M_A1 l).disc.framing p ∉ _
    rw [sep.hMA1_collar l p hp_lo]
    exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_exactNeckAndSlab l m)
      ⟨p, hp_open, rfl⟩

end ChildAPiece2Helpers

/-! ## Section 2: Single-Puncture `SmoothCap4D` Builder from `R2BChildAModelTaperData` -/

section SingleChildABuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Maps `p : StandardHandle` through `T.F_cap` into `StandardHandle` (of `M_opp`). -/
private def r2b_08c_taperHandle
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    {Spec : R2BSub25ChildAShellSpec Body}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {j : Fin (Body.branch x).genus}
    {δ_t δ_w : ℝ}
    (T : R2BChildAModelTaperData Spec x j δ_t δ_w)
    (p : StandardHandle) : StandardHandle :=
  (⟨euc4FstCLM (T.F_cap (handleToEuc4 p)), mem_closedBall_zero_iff.mpr (T.hF_maps p).1⟩,
   ⟨euc4SndCLM (T.F_cap (handleToEuc4 p)), mem_closedBall_zero_iff.mpr (T.hF_maps p).2⟩)

private lemma r2b_08c_handleToEuc4_taperHandle
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    {Spec : R2BSub25ChildAShellSpec Body}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {j : Fin (Body.branch x).genus}
    {δ_t δ_w : ℝ}
    (T : R2BChildAModelTaperData Spec x j δ_t δ_w)
    (p : StandardHandle) :
    handleToEuc4 (r2b_08c_taperHandle T p) = T.F_cap (handleToEuc4 p) :=
  euc2ProdToEuc4_euc4ToEuc2Prod (T.F_cap (handleToEuc4 p))

/-- Builds `CA : SmoothCap4D ((Body.branch x).bA j)` from `T : R2BChildAModelTaperData`,
given open-interior body disjointness `hOpen_body` (used for `open_disj_bdy`). -/
private def r2b_08c_mkChildACap
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    {Spec : R2BSub25ChildAShellSpec Body}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {j : Fin (Body.branch x).genus}
    {δ_t δ_w : ℝ}
    (T : R2BChildAModelTaperData Spec x j δ_t δ_w)
    (hOpen_body :
      let y := (Body.branch x).target j
      let l_y := r2bChildATargetLabel sep y
      let M_opp := r2bChildAMOppCap sep l_y y.2.1.isRight
      Disjoint ((fun p : StandardHandle => M_opp.disc.extMap (T.F_cap (handleToEuc4 p))) ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Body.branch x).bodyEnv) :
    SmoothCap4D ((Body.branch x).bA j) := by
  let y := (Body.branch x).target j
  let l_y := r2bChildATargetLabel sep y
  let M_opp := r2bChildAMOppCap sep l_y y.2.1.isRight
  let extM : Euc4 → M := M_opp.disc.extMap ∘ T.F_cap
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM :=
    M_opp.disc.contMDiff_extMap.comp T.hF_cd.contMDiff
  have hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := by
    intro p
    let p' := r2b_08c_taperHandle T p
    have hp'_eq : handleToEuc4 p' = T.F_cap (handleToEuc4 p) := r2b_08c_handleToEuc4_taperHandle T p
    let e := chartAt Euc4 (M_opp.disc.extMap (T.F_cap (handleToEuc4 p)))
    have h1_cd : ContDiffAt ℝ ∞ (e ∘ M_opp.disc.extMap) (T.F_cap (handleToEuc4 p)) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ M_opp.disc.extMap) (T.F_cap (handleToEuc4 p)) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp
          (T.F_cap (handleToEuc4 p)) M_opp.disc.contMDiff_extMap.contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp hmd
    change Function.Bijective (fderiv ℝ ((e ∘ M_opp.disc.extMap) ∘ T.F_cap) (handleToEuc4 p))
    rw [fderiv_comp _ (h1_cd.differentiableAt (by simp)) (T.hF_cd.differentiable (by simp) _)]
    have hMb : Function.Bijective (fderiv ℝ (e ∘ M_opp.disc.extMap) (T.F_cap (handleToEuc4 p))) := by
      dsimp only [e]
      rw [← hp'_eq]; exact M_opp.bij_fderiv p'
    exact hMb.comp (T.hF_bij p)
  let frm : C(StandardHandle, M) :=
    ⟨fun p => extM (handleToEuc4 p), hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  let D : CInfFramedDisc ((Body.branch x).bA j) :=
    { framing := frm
      agrees_boundary := fun q => T.hF_bdy q
      disjoint_K := M_opp.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        refine ⟨r2b_08c_taperHandle T p, ?_⟩
        rw [← M_opp.disc.extMap_eq, r2b_08c_handleToEuc4_taperHandle]; rfl)
      locally_injective := locally_injective_of_bij_fderiv_disc hext_sm hbij
      extMap := extM
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl }
  exact
    { disc := D
      bij_fderiv := hbij
      open_disj_bdy := hOpen_body.mono_right (r2b_08c_branch_bA_subset_bodyEnv (Body.branch x) j) }

end SingleChildABuilder

/-! ## Section 3: Unconditional Proof of `R2BChildAPiece2_CapFromModelTaper` & `k = 1` Reduction -/

section CloseChildAPiece2

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2b_08c_mopp_framing_eq_false
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (hB : isB = false) (p : StandardHandle) :
    (r2bChildAMOppCap sep l isB).disc.framing p = (sep.M_B1 l).disc.framing p := by
  subst hB; rfl

private lemma r2b_08c_mopp_framing_eq_true
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (hB : isB = true) (p : StandardHandle) :
    (r2bChildAMOppCap sep l isB).disc.framing p = (sep.M_A1 l).disc.framing p := by
  subst hB; rfl

private lemma r2b_08c_mopp_offsetCore_eq_false
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (hB : isB = false) (v u : Euc 2) :
    discOffsetCore4D (r2bChildAMOppCap sep l isB).disc v u =
      discOffsetCore4D (sep.M_B1 l).disc v u := by
  subst hB; rfl

private lemma r2b_08c_mopp_offsetCore_eq_true
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (hB : isB = true) (v u : Euc 2) :
    discOffsetCore4D (r2bChildAMOppCap sep l isB).disc v u =
      discOffsetCore4D (sep.M_A1 l).disc v u := by
  subst hB; rfl

set_option maxHeartbeats 1200000 in
/-- **Unconditional Closure of `ChildA` Piece 2 (`r2b_08c_childA_piece2_uncond`)**:
Consumes ANY `R2BChildAModelTaperData` provider on `Spec : R2BSub25ChildAShellSpec Body` together
with `R2B_08A` (`r2b_sep_simultaneous_childA_thresholds`, `r2b_childA_cap_transfer_of_central_slice`)
and `R2B_08B` (`r2b_exists_childA_tube_radius_gen`) to construct literal `Extra05ESub25ChildAData Body`! -/
theorem r2b_08c_childA_piece2_uncond : R2BChildAPiece2_CapFromModelTaper := by
  classical
  intro η η_cap η_pre2 η_sep hη_le M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _hε _hεA S1 hS1_clear
    sep G Body Spec hTaper
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  -- Step 1: Simultaneous per-label pairing/double-point thresholds (`R2B_08A`) & tube clearance radii (`R2B_08B`).
  obtain ⟨ε_tr, hεtr_b, hDP_B, hPair_A, hPair_B⟩ :=
    r2b_sep_simultaneous_childA_thresholds hη_le Qv hLift sep
  obtain ⟨ρ_tube, hρtube_b, hMA_glob, hMB_glob, hMA_bn, hMB_b, hMB_ns⟩ :=
    r2b_exists_childA_tube_radius_gen Qv hLift hFull S1 sep Body Spec.hBody_union_cl
  -- Step 2: Per-puncture parameter choice `(δ_t, δ_w)` and `T : R2BChildAModelTaperData`.
  let perCap (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
      { CA : SmoothCap4D ((Body.branch x).bA j) //
        CA.disc.doublePoints.Finite ∧
        (∀ l, Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T l).stage.toThickened.thickening) ∧
        (∀ y, Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (Body.branch y).bodyEnv) ∧
        Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∧
        (∀ m, Disjoint (CA.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
        (∀ m, Disjoint (Set.range CA.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        (let y := (Body.branch x).target j
         let l_y := S1.parTorusLabel y.1 ((Sum.elim id id y.2.1).cast (sep.hG_eq y.1)) y.2.2
         Set.range CA.disc.framing ⊆
           if y.2.1.isRight then Set.range (sep.M_A1 l_y).disc.framing
           else Set.range (sep.M_B1 l_y).disc.framing) ∧
        (∀ m (u v : ClosedD2), CA.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ m (u v : ClosedD2), CA.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D CA.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
          CA.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | CA.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D CA.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) } := by
    let y := (Body.branch x).target j
    let isB : Bool := y.2.1.isRight
    let l : Qv.Q.S.κ := r2bChildATargetLabel sep y
    let M_opp := r2bChildAMOppCap sep l isB
    have hNear_mB := (Spec.hNear_clear_inner x j).1
    have hNear_self_ex := (Spec.hNear_clear_inner x j).2
    let δ_in : ℝ := Classical.choose hNear_self_ex
    have hδin_spec := Classical.choose_spec hNear_self_ex
    have hδin0 : 0 < δ_in := hδin_spec.1
    have hNear_self := hδin_spec.2
    have hcb := Spec.hc_bounds x j
    have hrn := Spec.hr_near_bounds x j
    have hrn_ge34 : (3 / 4 : ℝ) ≤ Spec.r_near x j := (le_max_right _ _).trans hrn.1
    have hrn_lt1 : Spec.r_near x j < 1 := hrn.2
    let δ_t : ℝ := min (min (Spec.δ_t_max x j / 2) (ε_tr l / 2))
      (min (ρ_tube l / 2) (min (δ_in / 2) (min (Spec.c₀ x j / 2) (1 / 8))))
    have hδt0 : 0 < δ_t :=
      lt_min (lt_min (half_pos hcb.2.2.2.1) (half_pos (hεtr_b l).1))
        (lt_min (half_pos (hρtube_b l).1) (lt_min (half_pos hδin0) (lt_min (half_pos hcb.1) (by norm_num))))
    have hδt_max : δ_t < Spec.δ_t_max x j :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hcb.2.2.2.1)
    have hδt_tr : δ_t < ε_tr l :=
      lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self (hεtr_b l).1)
    have hδt_tube : δ_t ≤ ρ_tube l / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδt_in : δ_t ≤ δ_in :=
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans (half_le_self hδin0.le)
    have hδt_c0 : δ_t ≤ Spec.c₀ x j :=
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).trans
        (half_le_self hcb.1.le)
    have hδt_cb : δ_t ≤ Spec.c_bound x j := hδt_c0.trans hcb.2.1.le
    have hδt_8 : δ_t ≤ 1 / 8 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    let δ_w : ℝ := min (δ_t / 2) (min (ρ_tube l / 2) (1 / 8))
    have hδw0 : 0 < δ_w := lt_min (half_pos hδt0) (lt_min (half_pos (hρtube_b l).1) (by norm_num))
    have hδw_le : δ_w ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hδw_tube : δ_w ≤ ρ_tube l / 2 := (min_le_right _ _).trans (min_le_left _ _)
    let T : R2BChildAModelTaperData Spec x j δ_t δ_w :=
      Classical.choice (hTaper x j δ_t δ_w hδt0 hδt_max hδw0 hδw_le)
    let v_cent_vec : Euc 2 := r2bChildACentralVec isB δ_t
    have hvcent_norm : ‖v_cent_vec‖ = if isB then 0 else δ_t := r2bChildACentralVec_norm isB hδt0
    have hvcent_le1 : ‖v_cent_vec‖ ≤ 1 := by
      rw [hvcent_norm]; split_ifs <;> linarith
    let v_cent : ClosedD2 := ⟨v_cent_vec, mem_closedBall_zero_iff.mpr hvcent_le1⟩
    have hvcent_lt_tr : ‖(v_cent : Euc 2)‖ < ε_tr l := by
      change ‖v_cent_vec‖ < ε_tr l; rw [hvcent_norm]; split_ifs
      · exact (hεtr_b l).1
      · exact hδt_tr
    have hvcent_le_tube : ‖(v_cent : Euc 2)‖ ≤ ρ_tube l / 2 := by
      change ‖v_cent_vec‖ ≤ ρ_tube l / 2; rw [hvcent_norm]; split_ifs
      · linarith [(hρtube_b l).1]
      · exact hδt_tube
    have hvcent_le_in : ‖(v_cent : Euc 2)‖ ≤ δ_in := by
      change ‖v_cent_vec‖ ≤ δ_in; rw [hvcent_norm]; split_ifs
      · exact hδin0.le
      · exact hδt_in
    have hvcent_le_cb : ‖(v_cent : Euc 2)‖ ≤ Spec.c_bound x j := by
      change ‖v_cent_vec‖ ≤ Spec.c_bound x j; rw [hvcent_norm]; split_ifs
      · linarith [hcb.1, hcb.2.1]
      · exact hδt_cb
    -- Helper: normal fiber bound `‖snd (T.F_cap (handleToEuc4 p))‖ ≤ ρ_tube l` on `{‖p.1‖ ≤ 19/32}`.
    have hInner_tube_norm : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 19 / 32 →
        ‖((r2b_08c_taperHandle T p).2 : Euc 2)‖ ≤ ρ_tube l := fun p hp => by
      have h1 := T.hF_inner_fiber p hp
      have htri := norm_sub_norm_le (euc4SndCLM (T.F_cap (handleToEuc4 p))) v_cent_vec
      change ‖euc4SndCLM (T.F_cap (handleToEuc4 p))‖ ≤ ρ_tube l
      have hv_le : ‖v_cent_vec‖ ≤ ρ_tube l / 2 := hvcent_le_tube
      linarith
    -- Helper: `M_opp '' {‖w‖ ≤ ρ_tube l}` avoids `r2bChildAGlobalClosedObs Qv S1 Body`.
    have hMopp_tube_glob : Disjoint
        (M_opp.disc.framing '' {p : StandardHandle | ‖(p.2 : Euc 2)‖ ≤ ρ_tube l})
        (r2bChildAGlobalClosedObs Qv S1 Body) := by
      dsimp only [M_opp, r2bChildAMOppCap]
      cases isB
      · exact hMB_glob l
      · exact hMA_glob l
    -- Open-interior disjointness from EVERY `(Body.branch y').bodyEnv` (used both for `mkChildACap` and `hOpen_disj_body`).
    have hOpen_body_all : ∀ y' : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Disjoint ((fun p : StandardHandle => M_opp.disc.extMap (T.F_cap (handleToEuc4 p))) ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Body.branch y').bodyEnv := by
      intro y'
      rw [Set.disjoint_left]
      rintro _ ⟨p, hpOpen, rfl⟩ hBy'
      by_cases h19 : ‖(p.1 : Euc 2)‖ ≤ 19 / 32
      · have hEq : M_opp.disc.extMap (T.F_cap (handleToEuc4 p)) =
            M_opp.disc.framing (r2b_08c_taperHandle T p) := by
          rw [← r2b_08c_handleToEuc4_taperHandle T p, M_opp.disc.extMap_eq]
        dsimp only at hBy'
        rw [hEq] at hBy'
        exact Set.disjoint_left.mp hMopp_tube_glob
          ⟨r2b_08c_taperHandle T p, hInner_tube_norm p h19, rfl⟩
          (r2b_body_subset_globalObs Body y' hBy')
      · push Not at h19
        exact T.hF_taper_clear_body p h19 (mem_ball_zero_iff.mp hpOpen)
          (mem_iUnion.mpr ⟨y', hBy'⟩)
    -- Construct the `SmoothCap4D ((Body.branch x).bA j)`!
    let CA : SmoothCap4D ((Body.branch x).bA j) := r2b_08c_mkChildACap T (hOpen_body_all x)
    have hCA_frm : ∀ p : StandardHandle,
        CA.disc.framing p = M_opp.disc.framing (r2b_08c_taperHandle T p) := fun p => by
      change M_opp.disc.extMap (T.F_cap (handleToEuc4 p)) = _
      rw [← r2b_08c_handleToEuc4_taperHandle T p, M_opp.disc.extMap_eq]
    -- Helper: inner radial map `ψ : {‖u‖ ≤ 19/32} → ClosedD2` and its exact properties.
    have hρ_zero : T.ρ_rad 0 = 0 := T.hρ_id 0 le_rfl (by norm_num)
    have hρ_half : T.ρ_rad (1 / 2) = 1 / 2 := T.hρ_id (1 / 2) (by norm_num) (by norm_num)
    have hρ_bounds : ∀ t : ℝ, 0 ≤ t → t ≤ 19 / 32 → 0 ≤ T.ρ_rad t ∧ T.ρ_rad t ≤ Spec.r_near x j :=
      fun t ht0 ht19 => by
        refine ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · rw [hρ_zero]
          · rw [← hρ_zero]; exact (T.hρ_strictMono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht19⟩ ht_pos).le
        · rcases eq_or_lt_of_le ht19 with rfl | ht_lt
          · rw [T.hρ_end]
          · rw [← T.hρ_end]; exact (T.hρ_strictMono ⟨ht0, ht19⟩ ⟨by norm_num, le_rfl⟩ ht_lt).le
    have hψ_norm : ∀ u : Euc 2, ‖u‖ ≤ 19 / 32 →
        ‖if u = 0 then (0 : Euc 2) else (T.ρ_rad ‖u‖ / ‖u‖) • rotAngle2D T.θ_rot u‖ = T.ρ_rad ‖u‖ :=
      fun u hu => by
        by_cases h0 : u = 0
        · subst h0; simp [hρ_zero]
        · rw [ite_eq_right h0]
          have hun : 0 < ‖u‖ := norm_pos_iff.mpr h0
          have hρnn : 0 ≤ T.ρ_rad ‖u‖ := (hρ_bounds ‖u‖ (norm_nonneg u) hu).1
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρnn hun.le), norm_rotAngle2D,
            div_mul_cancel₀ _ hun.ne']
    let ψ : ClosedD2 → ClosedD2 := fun u =>
      if hu : ‖(u : Euc 2)‖ ≤ 19 / 32 then
        ⟨if u.1 = 0 then 0 else (T.ρ_rad ‖u.1‖ / ‖u.1‖) • rotAngle2D T.θ_rot u.1,
          mem_closedBall_zero_iff.mpr (by rw [hψ_norm u.1 hu]; exact (hρ_bounds _ (norm_nonneg _) hu).2.trans hrn_lt1.le)⟩
      else u
    have hψ_val_norm : ∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 19 / 32),
        ‖(ψ u : Euc 2)‖ = T.ρ_rad ‖(u : Euc 2)‖ := by
      intro u hu; dsimp only [ψ]; rw [dite_eq_left hu]; exact hψ_norm u.1 hu
    have hCA_core_inner : ∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 19 / 32),
        CA.disc.core u = M_opp.disc.framing (ψ u, v_cent) := by
      intro u hu
      change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u.1, 0))) = M_opp.disc.framing (ψ u, v_cent)
      rw [T.hF_inner_core u.1 hu, ← M_opp.disc.extMap_eq (ψ u, v_cent)]
      congr 1; simp only [handleToEuc4, ψ, dite_eq_left hu]
      rfl
    have hCA_cent_eq : ∀ u : Euc 2, ‖u‖ < 9 / 16 →
        discCoreMap4D CA.disc u = discOffsetCore4D M_opp.disc v_cent.1 (rotAngle2D T.θ_rot u) := by
      intro u hu
      change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u, 0))) =
        M_opp.disc.extMap (euc2ProdToEuc4 (rotAngle2D T.θ_rot u, v_cent_vec))
      rw [T.hF_inner_core u (by linarith)]
      congr 1
      by_cases h0 : u = 0
      · subst h0
        have hrot0 : rotAngle2D T.θ_rot (0 : Euc 2) = 0 := by ext i; fin_cases i <;> simp [rotAngle2D]
        rw [ite_eq_left rfl, hrot0]
      · rw [ite_eq_right h0, T.hρ_id ‖u‖ (norm_nonneg u) hu.le, div_self (norm_ne_zero_iff.mpr h0), one_smul]
    -- Property 1: `hSub_Mcap`.
    have hSub_Mcap : Set.range CA.disc.framing ⊆
        if y.2.1.isRight then Set.range (sep.M_A1 l).disc.framing
        else Set.range (sep.M_B1 l).disc.framing := by
      rw [← r2bChildAMOppCap_range_eq sep l isB]
      rintro _ ⟨p, rfl⟩
      exact ⟨r2b_08c_taperHandle T p, (hCA_frm p).symm⟩
    -- Property 2 & 3: `hOpen_disj_stage1` and `hOpen_disj_ext`.
    have hOpen_stage1 : ∀ k' : Qv.Q.S.κ,
        Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T k').stage.toThickened.thickening := by
      intro k'
      rw [Set.disjoint_left]
      rintro _ ⟨p, hpOpen, rfl⟩ hmem
      rw [hCA_frm p] at hmem
      by_cases h19 : ‖(p.1 : Euc 2)‖ ≤ 19 / 32
      · exact Set.disjoint_left.mp hMopp_tube_glob
          ⟨r2b_08c_taperHandle T p, hInner_tube_norm p h19, rfl⟩
          (r2b_stage1_subset_globalObs Body k' hmem)
      · push Not at h19
        have ht_b := T.hF_taper_bounds p h19
        have hp'_lo : (1 / 2 : ℝ) ≤ ‖((r2b_08c_taperHandle T p).1 : Euc 2)‖ := by
          change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 p))‖; linarith [ht_b.1, hrn_ge34]
        have hp'_hi : ‖((r2b_08c_taperHandle T p).1 : Euc 2)‖ < 1 := T.hF_open p hpOpen
        exact (r2b_08c_mopp_outer_open_clear_stage1_and_ext hS1_clear sep l isB
          (r2b_08c_taperHandle T p) hp'_lo hp'_hi).1 k' hmem
    have hOpen_ext : Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hpOpen, rfl⟩ hmem
      rw [hCA_frm p] at hmem
      by_cases h19 : ‖(p.1 : Euc 2)‖ ≤ 19 / 32
      · exact Set.disjoint_left.mp hMopp_tube_glob
          ⟨r2b_08c_taperHandle T p, hInner_tube_norm p h19, rfl⟩
          (r2b_extObs_subset_globalObs Body x.1 hmem)
      · push Not at h19
        have ht_b := T.hF_taper_bounds p h19
        have hp'_lo : (1 / 2 : ℝ) ≤ ‖((r2b_08c_taperHandle T p).1 : Euc 2)‖ := by
          change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 p))‖; linarith [ht_b.1, hrn_ge34]
        have hp'_hi : ‖((r2b_08c_taperHandle T p).1 : Euc 2)‖ < 1 := T.hF_open p hpOpen
        exact (r2b_08c_mopp_outer_open_clear_stage1_and_ext hS1_clear sep l isB
          (r2b_08c_taperHandle T p) hp'_lo hp'_hi).2 x.1 hmem
    -- Property 4: `hInner_clear_capBdy`.
    have hInner_capBdy : ∀ m : Qv.Q.S.κ,
        Disjoint (CA.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
      intro m
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hBdy
      have hu' : ‖(u : Euc 2)‖ < 1 / 2 := hu
      have hu19 : ‖(u : Euc 2)‖ ≤ 19 / 32 := by linarith
      have hEq : CA.disc.core u = M_opp.disc.framing (ψ u, v_cent) := hCA_core_inner u hu19
      have hu'_58 : ‖(ψ u : Euc 2)‖ ≤ 5 / 8 := by
        rw [hψ_val_norm u hu19, T.hρ_id ‖(u : Euc 2)‖ (norm_nonneg _) (by linarith)]; linarith
      have hv_tube : ‖(v_cent : Euc 2)‖ ≤ ρ_tube l := by linarith [hvcent_le_tube, (hρtube_b l).1]
      rw [hEq] at hBdy
      have hvBdy : M_opp.disc.framing (ψ u, v_cent) ∈ v0AllCapBdy Qv := mem_iUnion.mpr ⟨m, hBdy⟩
      cases hB : isB
      · rw [r2b_08c_mopp_framing_eq_false sep l hB] at hvBdy
        exact Set.disjoint_left.mp (hMB_b l) ⟨(ψ u, v_cent), ⟨hu'_58, hv_tube⟩, rfl⟩ hvBdy
      · rw [r2b_08c_mopp_framing_eq_true sep l hB] at hvBdy
        exact Set.disjoint_left.mp (hMA_bn l) ⟨(ψ u, v_cent), ⟨hu'_58, hv_tube⟩, rfl⟩ (Or.inl hvBdy)
    -- Property 5: `hClear_neckSlab`.
    have hClear_neckSlab : ∀ m : Qv.Q.S.κ,
        Disjoint (Set.range CA.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      intro m
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ hNS
      by_cases hu1 : ‖(u : Euc 2)‖ = 1
      · let q_att : attachingRegion :=
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hbEq : CA.disc.core u = ((Body.branch x).bA j).map q_att := CA.disc.agrees_boundary q_att
        rw [hbEq] at hNS
        have hEx_cl := r2b_08c_branch_bodyEnv_clear_exact (Body.branch x) m
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hEx_cl
        exact Set.disjoint_left.mp hEx_cl
          (r2b_08c_branch_bA_subset_bodyEnv (Body.branch x) j ⟨q_att, rfl⟩)
          (Or.inl hNS)
      · have hu_lt1 : ‖(u : Euc 2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hu1
        by_cases h19 : ‖(u : Euc 2)‖ ≤ 19 / 32
        · have hEq : CA.disc.core u = M_opp.disc.framing (ψ u, v_cent) := hCA_core_inner u h19
          have hu'_norm : ‖(ψ u : Euc 2)‖ = T.ρ_rad ‖(u : Euc 2)‖ := hψ_val_norm u h19
          rw [hEq] at hNS
          by_cases hhalf : ‖(u : Euc 2)‖ ≤ 1 / 2
          · have hu'_half : ‖(ψ u : Euc 2)‖ ≤ 1 / 2 := by
              rw [hu'_norm, T.hρ_id ‖(u : Euc 2)‖ (norm_nonneg _) (by linarith)]; exact hhalf
            have hv_tube : ‖(v_cent : Euc 2)‖ ≤ ρ_tube l := by linarith [hvcent_le_tube, (hρtube_b l).1]
            cases hB : isB
            · have hv1_ne : (v_cent : Euc 2) 1 ≠ 0 := by
                change (r2bChildACentralVec isB δ_t) 1 ≠ 0
                rw [hB]; simp [r2bChildACentralVec]; linarith
              rw [r2b_08c_mopp_framing_eq_false sep l hB] at hNS
              exact hMB_ns l (ψ u) v_cent hu'_half hv_tube hv1_ne (mem_iUnion.mpr ⟨m, hNS⟩)
            · rw [r2b_08c_mopp_framing_eq_true sep l hB] at hNS
              exact Set.disjoint_left.mp (hMA_bn l) ⟨(ψ u, v_cent), ⟨by linarith, hv_tube⟩, rfl⟩
                (Or.inr (mem_iUnion.mpr ⟨m, hNS⟩))
          · push Not at hhalf
            have hu'_lo : (1 / 2 : ℝ) ≤ ‖(ψ u : Euc 2)‖ := by
              rw [hu'_norm, ← hρ_half]
              exact (T.hρ_strictMono ⟨by norm_num, by norm_num⟩ ⟨by linarith, h19⟩ hhalf).le
            have hu'_hi : ‖(ψ u : Euc 2)‖ < 1 := by
              rw [hu'_norm]; exact (hρ_bounds _ (norm_nonneg _) h19).2.trans_lt hrn_lt1
            exact r2b_08c_mopp_outer_open_clear_neckSlab hFull.cornerChart_imgBall_pairwise_disjoint
              sep l m isB (ψ u, v_cent) hu'_lo hu'_hi (fun hB => by
                change (r2bChildACentralVec isB δ_t) 1 ≠ 0
                rw [hB]; simp [r2bChildACentralVec]; linarith) hNS
        · push Not at h19
          let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have ht_b := T.hF_taper_bounds p0 h19
          have hp'_lo : (1 / 2 : ℝ) ≤ ‖((r2b_08c_taperHandle T p0).1 : Euc 2)‖ := by
            change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 p0))‖; linarith [ht_b.1, hrn_ge34]
          have hp'_hi : ‖((r2b_08c_taperHandle T p0).1 : Euc 2)‖ < 1 :=
            T.hF_open p0 (mem_ball_zero_iff.mpr hu_lt1)
          have hFrm : CA.disc.core u = M_opp.disc.framing (r2b_08c_taperHandle T p0) := hCA_frm p0
          rw [hFrm] at hNS
          exact r2b_08c_mopp_outer_open_clear_neckSlab hFull.cornerChart_imgBall_pairwise_disjoint
            sep l m isB (r2b_08c_taperHandle T p0) hp'_lo hp'_hi
            (fun hB => ne_of_lt (ht_b.2.2 hB)) hNS
    -- Property 6: `hFin` (`CA.disc.doublePoints.Finite`).
    have hInjM_outer : Set.InjOn M_opp.disc.framing
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ Spec.c_bound x j} :=
      r2b_08c_mopp_outer_injOn sep l isB hcb.2.2.1
    have hDP_in19 : ∀ u₁ u₂ : ClosedD2, u₁ ≠ u₂ → CA.disc.core u₁ = CA.disc.core u₂ →
        ‖(u₁ : Euc 2)‖ ≤ 19 / 32 ∧ ‖(u₂ : Euc 2)‖ ≤ 19 / 32 := by
      have hOne : ∀ a b : ClosedD2, a ≠ b → CA.disc.core a = CA.disc.core b →
          19 / 32 < ‖(b : Euc 2)‖ → False := by
        intro a b hab hEq hb19
        let pb : StandardHandle := (b, ⟨0, mem_closedBall_self zero_le_one⟩)
        let pb' := r2b_08c_taperHandle T pb
        have htb := T.hF_taper_bounds pb hb19
        have hpb'_rn : Spec.r_near x j < ‖(pb'.1 : Euc 2)‖ := htb.1
        have hpb'_cb : ‖(pb'.2 : Euc 2)‖ ≤ Spec.c_bound x j := htb.2.1
        have hpb'_half : (1 / 2 : ℝ) ≤ ‖(pb'.1 : Euc 2)‖ := by linarith [hpb'_rn, hrn_ge34]
        have hEq_b : CA.disc.core b = M_opp.disc.framing pb' := hCA_frm pb
        by_cases ha19 : 19 / 32 < ‖(a : Euc 2)‖
        · let pa : StandardHandle := (a, ⟨0, mem_closedBall_self zero_le_one⟩)
          let pa' := r2b_08c_taperHandle T pa
          have hta := T.hF_taper_bounds pa ha19
          have hpa'_rn : Spec.r_near x j < ‖(pa'.1 : Euc 2)‖ := hta.1
          have hpa'_cb : ‖(pa'.2 : Euc 2)‖ ≤ Spec.c_bound x j := hta.2.1
          have hpa'_half : (1 / 2 : ℝ) ≤ ‖(pa'.1 : Euc 2)‖ := by linarith [hpa'_rn, hrn_ge34]
          have hEq_a : CA.disc.core a = M_opp.disc.framing pa' := hCA_frm pa
          rw [hEq_a, hEq_b] at hEq
          have hp_eq : pa' = pb' :=
            hInjM_outer ⟨hpa'_half, hpa'_cb⟩ ⟨hpb'_half, hpb'_cb⟩ hEq
          have hF_eq : T.F_cap (euc2ProdToEuc4 (a.1, 0)) = T.F_cap (euc2ProdToEuc4 (b.1, 0)) := by
            change T.F_cap (handleToEuc4 pa) = T.F_cap (handleToEuc4 pb)
            rw [← r2b_08c_handleToEuc4_taperHandle T pa, ← r2b_08c_handleToEuc4_taperHandle T pb]
            exact congrArg handleToEuc4 hp_eq
          exact hab (T.hF_taper_core_inj ha19 hb19 hF_eq)
        · push Not at ha19
          have hEq_a : CA.disc.core a = M_opp.disc.framing (ψ a, v_cent) := hCA_core_inner a ha19
          have hua'_norm : ‖(ψ a : Euc 2)‖ = T.ρ_rad ‖(a : Euc 2)‖ := hψ_val_norm a ha19
          rw [hEq_a, hEq_b] at hEq
          by_cases ha_half : ‖(a : Euc 2)‖ ≤ 1 / 2
          · have hua'_half : ‖(ψ a : Euc 2)‖ ≤ 1 / 2 := by
              rw [hua'_norm, T.hρ_id ‖(a : Euc 2)‖ (norm_nonneg _) (by linarith)]; exact ha_half
            exact Set.disjoint_left.mp hNear_self
              ⟨pb', ⟨hpb'_rn.le, hpb'_cb⟩, rfl⟩
              ⟨(ψ a, v_cent), ⟨hua'_half, hvcent_le_in⟩, hEq⟩
          · push Not at ha_half
            have hua'_lo : (1 / 2 : ℝ) ≤ ‖(ψ a : Euc 2)‖ := by
              rw [hua'_norm, ← hρ_half]
              exact (T.hρ_strictMono ⟨by norm_num, by norm_num⟩ ⟨by linarith, ha19⟩ ha_half).le
            have hua'_hi : ‖(ψ a : Euc 2)‖ ≤ Spec.r_near x j := by
              rw [hua'_norm]; exact (hρ_bounds _ (norm_nonneg _) ha19).2
            have hp_eq : (ψ a, v_cent) = pb' :=
              hInjM_outer (x₁ := (ψ a, v_cent)) (x₂ := pb') ⟨hua'_lo, hvcent_le_cb⟩ ⟨hpb'_half, hpb'_cb⟩ hEq
            have hu_eq : ψ a = pb'.1 := congrArg Prod.fst hp_eq
            rw [hu_eq] at hua'_hi
            linarith
      intro u₁ u₂ hne hEq
      exact ⟨le_of_not_gt fun h => hOne u₂ u₁ hne.symm hEq.symm h,
             le_of_not_gt fun h => hOne u₁ u₂ hne hEq h⟩
    have hFin : CA.disc.doublePoints.Finite := by
      have hψ_inj : Set.InjOn ψ {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 19 / 32} := by
        intro u₁ hu₁ u₂ hu₂ hEq
        have hn1 : ‖(ψ u₁ : Euc 2)‖ = T.ρ_rad ‖(u₁ : Euc 2)‖ := hψ_val_norm u₁ hu₁
        have hn2 : ‖(ψ u₂ : Euc 2)‖ = T.ρ_rad ‖(u₂ : Euc 2)‖ := hψ_val_norm u₂ hu₂
        have hρ_eq : T.ρ_rad ‖(u₁ : Euc 2)‖ = T.ρ_rad ‖(u₂ : Euc 2)‖ := by
          rw [← hn1, ← hn2, hEq]
        have hnorm_eq : ‖(u₁ : Euc 2)‖ = ‖(u₂ : Euc 2)‖ :=
          T.hρ_strictMono.injOn ⟨norm_nonneg _, hu₁⟩ ⟨norm_nonneg _, hu₂⟩ hρ_eq
        by_cases h0 : (u₁ : Euc 2) = 0
        · have h02 : (u₂ : Euc 2) = 0 := norm_eq_zero.mp (by rw [← hnorm_eq, h0, norm_zero])
          exact Subtype.ext (h0.trans h02.symm)
        · have h02 : (u₂ : Euc 2) ≠ 0 := fun h => h0 (norm_eq_zero.mp (by rw [hnorm_eq, h, norm_zero]))
          have hvEq := congrArg Subtype.val hEq
          dsimp only [ψ] at hvEq
          have hu₁' : ‖(u₁ : Euc 2)‖ ≤ 19 / 32 := hu₁
          have hu₂' : ‖(u₂ : Euc 2)‖ ≤ 19 / 32 := hu₂
          rw [dite_eq_left hu₁', dite_eq_left hu₂'] at hvEq
          dsimp only at hvEq
          rw [ite_eq_right h0, ite_eq_right h02, ← hnorm_eq] at hvEq
          have hun : 0 < ‖(u₁ : Euc 2)‖ := norm_pos_iff.mpr h0
          have hρpos : 0 < T.ρ_rad ‖(u₁ : Euc 2)‖ := by
            rw [← hρ_zero]; exact T.hρ_strictMono ⟨le_rfl, by norm_num⟩ ⟨norm_nonneg _, hu₁⟩ hun
          have hc_ne : T.ρ_rad ‖(u₁ : Euc 2)‖ / ‖(u₁ : Euc 2)‖ ≠ 0 := div_ne_zero hρpos.ne' hun.ne'
          have hrot : rotAngle2D T.θ_rot u₁.1 = rotAngle2D T.θ_rot u₂.1 :=
            smul_right_injective (Euc 2) hc_ne hvEq
          have hu_eq := congrArg (rotAngle2D (-T.θ_rot)) hrot
          rw [r2b_rotAngle2D_comp_neg, r2b_rotAngle2D_comp_neg] at hu_eq
          exact Subtype.ext hu_eq
      have hSl_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          discOffsetCore4D M_opp.disc v_cent.1 p.1.1 = discOffsetCore4D M_opp.disc v_cent.1 p.2.1}.Finite := by
        rcases Bool.eq_false_or_eq_true isB with hB | hB
        · have hv0 : v_cent.1 = 0 := by change r2bChildACentralVec isB δ_t = 0; rw [hB]; rfl
          have hEqSet : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
              discOffsetCore4D M_opp.disc v_cent.1 p.1.1 = discOffsetCore4D M_opp.disc v_cent.1 p.2.1} =
              (sep.M_A1 l).disc.doublePoints := by
            ext p
            simp only [mem_ofPred_eq]
            dsimp only [M_opp]
            rw [r2b_08c_mopp_offsetCore_eq_true sep l hB, r2b_08c_mopp_offsetCore_eq_true sep l hB]
            change (p.1 ≠ p.2 ∧ (sep.M_A1 l).disc.extMap (euc2ProdToEuc4 (p.1.1, v_cent.1)) =
                (sep.M_A1 l).disc.extMap (euc2ProdToEuc4 (p.2.1, v_cent.1))) ↔
              p.1 ≠ p.2 ∧ (sep.M_A1 l).disc.core p.1 = (sep.M_A1 l).disc.core p.2
            rw [hv0]
            have h1 : (sep.M_A1 l).disc.extMap (euc2ProdToEuc4 (p.1.1, 0)) = (sep.M_A1 l).disc.core p.1 :=
              (sep.M_A1 l).disc.extMap_eq (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
            have h2 : (sep.M_A1 l).disc.extMap (euc2ProdToEuc4 (p.2.1, 0)) = (sep.M_A1 l).disc.core p.2 :=
              (sep.M_A1 l).disc.extMap_eq (p.2, ⟨0, mem_closedBall_self zero_le_one⟩)
            rw [h1, h2]
          rw [hEqSet]; exact sep.hMA1_finDP l
        · have hEqSet : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
              discOffsetCore4D M_opp.disc v_cent.1 p.1.1 = discOffsetCore4D M_opp.disc v_cent.1 p.2.1} =
              {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
                discOffsetCore4D (sep.M_B1 l).disc v_cent.1 p.1.1 =
                  discOffsetCore4D (sep.M_B1 l).disc v_cent.1 p.2.1} := by
            ext p
            simp only [mem_ofPred_eq]
            dsimp only [M_opp]
            rw [r2b_08c_mopp_offsetCore_eq_false sep l hB, r2b_08c_mopp_offsetCore_eq_false sep l hB]
          rw [hEqSet]; exact (hDP_B l v_cent hvcent_lt_tr).1
      let emb : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p => (ψ p.1, ψ p.2)
      refine Set.Finite.of_finite_image (f := emb) (hSl_fin.subset ?_) ?_
      · rintro _ ⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, rfl⟩
        obtain ⟨hu₁, hu₂⟩ := hDP_in19 u₁ u₂ hne hEq
        refine ⟨fun h => hne (hψ_inj hu₁ hu₂ h), ?_⟩
        have h1 : CA.disc.core u₁ = M_opp.disc.framing (ψ u₁, v_cent) := hCA_core_inner u₁ hu₁
        have h2 : CA.disc.core u₂ = M_opp.disc.framing (ψ u₂, v_cent) := hCA_core_inner u₂ hu₂
        change M_opp.disc.extMap (handleToEuc4 (ψ u₁, v_cent)) =
          M_opp.disc.extMap (handleToEuc4 (ψ u₂, v_cent))
        rw [M_opp.disc.extMap_eq, M_opp.disc.extMap_eq, ← h1, ← h2]
        exact hEq
      · intro p₁ hp₁ p₂ hp₂ hEq
        obtain ⟨hp1a, hp1b⟩ := hDP_in19 p₁.1 p₁.2 hp₁.1 hp₁.2
        obtain ⟨hp2a, hp2b⟩ := hDP_in19 p₂.1 p₂.2 hp₂.1 hp₂.2
        exact Prod.ext (hψ_inj hp1a hp2a (congrArg Prod.fst hEq))
          (hψ_inj hp1b hp2b (congrArg Prod.snd hEq))
    -- Property 7, 8, 9: `hHit_inner`, `hHit_transv`, `hPair` via `r2b_childA_cap_transfer_of_central_slice`!
    have hOuter_disj_MB1 : ∀ m : Qv.Q.S.κ,
        Disjoint (CA.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖})
          (Set.range (sep.M_B1 m).disc.core) := by
      intro m
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu_half, rfl⟩ ⟨w, hwEq⟩
      by_cases h19 : ‖(u : Euc 2)‖ ≤ 19 / 32
      · have hEq : CA.disc.core u = M_opp.disc.framing (ψ u, v_cent) := hCA_core_inner u h19
        have hu_half' : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := hu_half
        have hu'_ge : (1 / 2 : ℝ) ≤ ‖(ψ u : Euc 2)‖ := by
          rw [hψ_val_norm u h19, ← hρ_half]
          rcases eq_or_lt_of_le hu_half' with h | h
          · rw [← h]
          · exact (T.hρ_strictMono ⟨by norm_num, by norm_num⟩ ⟨by linarith, h19⟩ h).le
        have hSl_eq : discOffsetCore4D M_opp.disc v_cent.1 (ψ u).1 = (sep.M_B1 m).disc.core w := by
          change M_opp.disc.extMap (handleToEuc4 (ψ u, v_cent)) = _
          rw [M_opp.disc.extMap_eq, ← hEq, ← hwEq]
        have hu'_lt : ‖(ψ u : Euc 2)‖ < 1 / 2 := by
          cases hB : isB
          · have hv0 : 0 < ‖(v_cent : Euc 2)‖ := by
              change 0 < ‖v_cent_vec‖; rw [hvcent_norm, hB]; exact hδt0
            rw [r2b_08c_mopp_offsetCore_eq_false sep l hB] at hSl_eq
            exact ((hPair_B l m v_cent hv0 hvcent_lt_tr).1 (ψ u) w hSl_eq).1
          · rw [r2b_08c_mopp_offsetCore_eq_true sep l hB] at hSl_eq
            exact ((hPair_A l m v_cent hvcent_lt_tr).1 (ψ u) w hSl_eq).1
        linarith
      · push Not at h19
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        let p' := r2b_08c_taperHandle T p0
        have ht_b := T.hF_taper_bounds p0 h19
        have hp'_rn : Spec.r_near x j < ‖(p'.1 : Euc 2)‖ := ht_b.1
        have hp'_cb : ‖(p'.2 : Euc 2)‖ ≤ Spec.c_bound x j := ht_b.2.1
        have hp'_half : (1 / 2 : ℝ) ≤ ‖(p'.1 : Euc 2)‖ := by linarith [hp'_rn, hrn_ge34]
        have hFrm : CA.disc.core u = M_opp.disc.framing p' := hCA_frm p0
        rw [hFrm] at hwEq
        by_cases hw_half : ‖(w : Euc 2)‖ ≤ 1 / 2
        · exact Set.disjoint_left.mp (hNear_mB m) ⟨p', ⟨hp'_rn.le, hp'_cb⟩, rfl⟩ ⟨w, hw_half, hwEq⟩
        · push Not at hw_half
          have hB_col : (sep.M_B1 m).disc.core w =
              (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
            sep.validMB1.hCollar m (w, ⟨0, mem_closedBall_self zero_le_one⟩) hw_half.le
          cases hB : isB
          · rw [r2b_08c_mopp_framing_eq_false sep l hB] at hwEq
            have hL_col := sep.validMB1.hCollar l p' hp'_half
            rw [hB_col, hL_col] at hwEq
            by_cases hml : m = l
            · subst hml
              have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
              have hmod := hInj4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
                (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p', rfl⟩)) hwEq
              have hp_eq := swarmMeridianB_handle_injective hmod
              have hw0 : (p'.2 : Euc 2) 1 = 0 := by
                have := congrArg (fun q : StandardHandle => (q.2 : Euc 2) 1) hp_eq.symm
                simpa using this
              exact ne_of_lt (ht_b.2.2 hB) hw0
            · have h1 : (Qv.Q.cornerChart m).chart.scaledEmbed
                  (swarmModelMeridianB.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈
                  (Qv.Q.cornerChart m).chart.imgBall :=
                (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
                  ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩), rfl⟩
              have h2 : (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p') ∈
                  (Qv.Q.cornerChart l).chart.imgBall :=
                (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
                  ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p', rfl⟩), rfl⟩
              rw [hwEq] at h1
              exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hml) h1 h2
          · rw [r2b_08c_mopp_framing_eq_true sep l hB] at hwEq
            have hA_col := sep.hMA1_collar l p' hp'_half
            have hB_clean : (sep.M_B1 m).disc.core w =
                (outCaps.toF3S2.clean.capB m).disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) :=
              hB_col.trans (outCaps.toF3S2.clean.capB_outer_eq m (w, ⟨0, mem_closedBall_self zero_le_one⟩) hw_half.le).symm
            by_cases hml : m = l
            · subst hml
              rw [hB_clean, hA_col] at hwEq
              exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l)
                ⟨p', hp'_half, rfl⟩ ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), hwEq⟩
            · rw [hB_col, hA_col] at hwEq
              have h1 : (Qv.Q.cornerChart m).chart.scaledEmbed
                  (swarmModelMeridianB.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈
                  (Qv.Q.cornerChart m).chart.imgBall :=
                (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
                  ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩), rfl⟩
              have h2 : (outCaps.toF3S2.clean.capA l).disc.framing p' ∈ (Qv.Q.cornerChart l).chart.imgBall :=
                outCaps.toF3S2.capA_outer_mem_imgBall l p' hp'_half
              rw [hwEq] at h1
              exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hml) h1 h2
    have hTransfer : ∀ m : Qv.Q.S.κ,
        (∀ u w : ClosedD2, CA.disc.core u = (sep.M_B1 m).disc.core w →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(w : Euc 2)‖ < 1 / 2) ∧
        (∀ u w : ClosedD2, CA.disc.core u = (sep.M_B1 m).disc.core w →
          IsManifoldTransverseAt 4 (discCoreMap4D CA.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 w.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
          CA.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | CA.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D CA.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
      intro m
      cases hB : isB
      · have hv0 : 0 < ‖(v_cent : Euc 2)‖ := by
          change 0 < ‖v_cent_vec‖; rw [hvcent_norm, hB]; exact hδt0
        obtain ⟨hSl_in, _, ⟨A_sl⟩⟩ := hPair_B l m v_cent hv0 hvcent_lt_tr
        exact r2b_childA_cap_transfer_of_central_slice P.orient η_cap (v0Stage4Obs Qv)
          CA (sep.M_B1 l) (sep.M_B1 m) v_cent T.θ_rot (9 / 16) (by norm_num)
          (fun u hu => (hCA_cent_eq u hu).trans (r2b_08c_mopp_offsetCore_eq_false sep l hB _ _))
          (hOuter_disj_MB1 m) hSl_in A_sl
      · obtain ⟨hSl_in, _, ⟨A_sl⟩⟩ := hPair_A l m v_cent hvcent_lt_tr
        exact r2b_childA_cap_transfer_of_central_slice P.orient η_cap (v0Stage4Obs Qv)
          CA (sep.M_A1 l) (sep.M_B1 m) v_cent T.θ_rot (9 / 16) (by norm_num)
          (fun u hu => (hCA_cent_eq u hu).trans (r2b_08c_mopp_offsetCore_eq_true sep l hB _ _))
          (hOuter_disj_MB1 m) hSl_in A_sl
    exact ⟨CA, hFin, hOpen_stage1, hOpen_body_all, hOpen_ext, hInner_capBdy, hClear_neckSlab,
      hSub_Mcap, fun m => (hTransfer m).1, fun m => (hTransfer m).2.1, fun m => (hTransfer m).2.2⟩
  exact ⟨{
    CA := fun x j => (perCap x j).1
    hFin := fun x j => (perCap x j).2.1
    hOpen_disj_stage1 := fun x j => (perCap x j).2.2.1
    hOpen_disj_body := fun x j => (perCap x j).2.2.2.1
    hOpen_disj_ext := fun x j => (perCap x j).2.2.2.2.1
    hInner_clear_capBdy := fun x j => (perCap x j).2.2.2.2.2.1
    hClear_neckSlab := fun x j => (perCap x j).2.2.2.2.2.2.1
    hSub_Mcap := fun x j => (perCap x j).2.2.2.2.2.2.2.1
    hHit_inner := fun x j => (perCap x j).2.2.2.2.2.2.2.2.1
    hHit_transv := fun x j => (perCap x j).2.2.2.2.2.2.2.2.2.1
    hPair := fun x j => (perCap x j).2.2.2.2.2.2.2.2.2.2
  }⟩

/-- **Concrete `ChildA` `k = 1` Reduction (`r2b_08c_sub25_childA_of_piece1`)**:
With `P₂` unconditionally closed above, concrete `Extra05ESub25ChildAData Body` on ANY
`Spec : R2BSub25ChildAShellSpec Body` reduces to the single remaining piece
`P₁ : R2BChildAPiece1_ModelTaperMap`! -/
theorem r2b_08c_sub25_childA_of_piece1
    (hP1 : R2BChildAPiece1_ModelTaperMap)
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : R2BSub25ChildAShellSpec Body) :
    Nonempty (Extra05ESub25ChildAData Body) :=
  r2b_sub25_childA_of_pieces hP1 r2b_08c_childA_piece2_uncond Qv hLift hFull outCaps probe hε hεA
    S1 hS1_clear sep G Body Spec

end CloseChildAPiece2

#print axioms Poincare4DModern.Core.r2b_08c_childA_piece2_uncond
#print axioms Poincare4DModern.Core.r2b_08c_sub25_childA_of_piece1

end Poincare4DModern.Core
