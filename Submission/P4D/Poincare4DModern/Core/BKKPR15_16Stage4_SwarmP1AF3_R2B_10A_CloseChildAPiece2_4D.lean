import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_08B_ChildATubeClearAndEnv4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09A_Sub25ChildAAssembly4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_10A: Unconditional Closure of `P₂` (`R2BChildAPiece2_CapFromModelTaper`)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_10A_CloseChildAPiece2_4D`)

Unconditionally proves `R2BChildAPiece2_CapFromModelTaper` (`R2B_09A`), closing Piece `P₂` of the
concrete `ChildA` top-down assembly (`k: 2 → 1`) by combining:
- `R2B_08A_ChildAPairingTransfer4D` (`r2b_sep_simultaneous_childA_thresholds`,
  `r2b_childA_cap_transfer_of_central_slice`, `r2b_filledPairing_mono_radius`),
- `R2B_08B_ChildATubeClearAndEnv4D` (`r2b_exists_childA_tube_radius_gen`,
  `r2bChildAGlobalClosedObs`), and
- `R2B_09A_Sub25ChildAAssembly4D` (`R2BSub25ChildAShellSpec`, `R2BChildAModelTaperData`,
  `r2b_sub25_childA_of_pieces`).

Exports:
1. `r2b_10a_Mopp_outerOpen_clear_stage1_and_ext`: every outer open point (`1/2 ≤ ‖q.1‖ < 1`) of
   `sep.M_A1 l` or `sep.M_B1 l` avoids EVERY Stage-1 thickening `(S1.T k)` and EVERY
   `v5cStage1ExtObstacle S1 k₀` under `P1AStage4Stage1Clear`.
2. `r2b_10a_Mopp_outerOpen_clear_neckSlab`: every outer open point (`1/2 ≤ ‖q.1‖ < 1`) of
   `sep.M_A1 l` (arbitrary `q.2`), or of `sep.M_B1 l` with `q.2 1 ≠ 0`, avoids EVERY
   `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`.
3. `r2b_10a_childAPiece2_uncond : R2BChildAPiece2_CapFromModelTaper` — **UNCONDITIONAL CLOSURE OF `P₂`**!
4. `r2b_10a_sub25_childA_of_piece1`: reduces literal `Nonempty (Extra05ESub25ChildAData Body)` on any
   `Spec : R2BSub25ChildAShellSpec Body` to **`k = 1`** (`R2BChildAPiece1_ModelTaperMap`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Outer-Collar Open-Interior Clearances & Branch Helpers -/

section OuterCollarClearances10A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2b_10a_branch_bA_range_subset_bodyEnv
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
    change (Q.bA j).map q ∈ _
    rw [Q.hbA_eq j q]
    exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisAMap q, by simpa using s2bCollarOutPt_mem_model false q, rfl⟩)

private lemma r2b_10a_branch_bA_clear_exact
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
    (B : Extra05ESub25BodyBranch G x) (j : Fin B.genus) (m : Qv.Q.S.κ) :
    Disjoint (Set.range (B.bA j).map) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q =>
    have hSub : Set.range (Q.bA j).map ⊆
        Q.C.disc.framing '' {p : StandardHandle | ∀ j', Q.δ j' ≤ ‖(p.1 : Euc 2) - Q.u j'‖} ∪
          ⋃ j', Q.torusMap j' '' modelPuncturedTorus4D :=
      r2b_10a_branch_bA_range_subset_bodyEnv (.punctured Q) j
    have hNS_sub : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
      rintro z (hz | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr ⟨p, hp, sep.validMB1.hCollar m p hp.1⟩)
    exact (Q.hBody_clear_exact m).mono hSub hNS_sub

private lemma r2b_10a_Mopp_framing_of_true
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (his : isB = true) (q : StandardHandle) :
    (r2bChildAMOppCap sep l isB).disc.framing q = (sep.M_A1 l).disc.framing q := by
  subst his; rfl

private lemma r2b_10a_Mopp_framing_of_false
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (his : isB = false) (q : StandardHandle) :
    (r2bChildAMOppCap sep l isB).disc.framing q = (sep.M_B1 l).disc.framing q := by
  subst his; rfl

private lemma r2b_10a_Mopp_extMap_of_true
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (his : isB = true) (z : Euc4) :
    (r2bChildAMOppCap sep l isB).disc.extMap z = (sep.M_A1 l).disc.extMap z := by
  subst his; rfl

private lemma r2b_10a_Mopp_extMap_of_false
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {isB : Bool} (his : isB = false) (z : Euc4) :
    (r2bChildAMOppCap sep l isB).disc.extMap z = (sep.M_B1 l).disc.extMap z := by
  subst his; rfl

private lemma r2b_10a_Mopp_outer_eq_clean
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (isB : Bool) (q : StandardHandle) (hq : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖) :
    (r2bChildAMOppCap sep l isB).disc.framing q =
      if isB then (outCaps.toF3S2.clean.capA l).disc.framing q
      else (outCaps.toF3S2.clean.capB l).disc.framing q := by
  cases isB
  · exact (sep.validMB1.hCollar l q hq).trans (outCaps.toF3S2.clean.capB_outer_eq l q hq).symm
  · exact sep.hMA1_collar l q hq

/-- Every outer open point (`1/2 ≤ ‖q.1‖ < 1`) of `r2bChildAMOppCap sep l isB` avoids ALL
Stage-1 thickenings `(S1.T k)` AND ALL `v5cStage1ExtObstacle S1 k₀` under `P1AStage4Stage1Clear`. -/
theorem r2b_10a_Mopp_outerOpen_clear_stage1_and_ext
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
    (l : Qv.Q.S.κ) (isB : Bool) (q : StandardHandle)
    (hq_lo : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖) (hq_open : (q.1 : Euc 2) ∈ OpenD2) :
    (∀ k : Qv.Q.S.κ, (r2bChildAMOppCap sep l isB).disc.framing q ∉
      (S1.T k).stage.toThickened.thickening) ∧
    (∀ k₀ : Qv.Q.S.κ, (r2bChildAMOppCap sep l isB).disc.framing q ∉
      SwarmV5Close.v5cStage1ExtObstacle S1 k₀) := by
  let Z_ex : Set M := outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let pt : M := (r2bChildAMOppCap sep l isB).disc.framing q
  have hpt_clean : pt = if isB then (outCaps.toF3S2.clean.capA l).disc.framing q
      else (outCaps.toF3S2.clean.capB l).disc.framing q :=
    r2b_10a_Mopp_outer_eq_clean sep l isB q hq_lo
  have hpt_Zex : pt ∈ Z_ex := by
    refine Or.inl (Or.inl (mem_iUnion.mpr ⟨l, ?_⟩))
    rw [hpt_clean]
    cases isB
    · exact Or.inr ⟨q, rfl⟩
    · exact Or.inl ⟨q, rfl⟩
  have hpt_not_collar : ∀ k : Qv.Q.S.κ, pt ∉ Set.range (Qv.Q.S.outerCollar k).collarMap := by
    intro k hmem
    rw [hpt_clean] at hmem
    cases isB
    · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_collar l k) ⟨q, rfl⟩ hmem
    · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_collar l k) ⟨q, rfl⟩ hmem
  have hpt_not_ret : ∀ k : Qv.Q.S.κ, pt ∉ S1.B.swarmRetainedBase S1.ρ k := fun k hmem =>
    Set.disjoint_left.mp (hS1_clear.2.2.2.2.1 k) hmem hpt_Zex
  have hpt_not_loc : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
      pt ∉ match S1.kind k j with
        | .localFill .. =>
            (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
              ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j})
        | .parallelTorus .. => ∅ := by
    intro k j hmem
    have hEx := hS1_clear.2.2.2.1 k j
    cases hk : S1.kind k j with
    | parallelTorus => simp [hk] at hmem
    | localFill =>
      simp only [hk] at hEx hmem
      exact Set.disjoint_left.mp hEx.1 hmem (Or.inl (Or.inl hpt_Zex))
  have hpt_not_tor : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
      pt ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
    intro k j hmem
    have hEx := hS1_clear.2.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill =>
      simp only [hk] at hEx
      exact Set.disjoint_left.mp hEx.2 hmem (Or.inl (Or.inl hpt_Zex))
    | parallelTorus m sgn α ρ hα hρ0 hρ hA hB =>
      simp only [hk] at hEx
      obtain ⟨K_n, _, hSub, hKn_disj⟩ := hEx
      rcases hSub hmem with hKn | hPar
      · exact Set.disjoint_left.mp hKn_disj hKn (Or.inl (Or.inl hpt_Zex))
      · by_cases hml : m = l
        · subst hml
          rw [hpt_clean] at hPar
          cases isB
          · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_par m sgn hα hρ0 hρ)
              ⟨q, hq_open, rfl⟩ hPar
          · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_par m sgn hα hρ0 hρ)
              ⟨q, hq_open, rfl⟩ hPar
        · rcases (SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).subset_body_union_puncture hPar with hBody | hPunc
          · rw [hpt_clean] at hBody
            cases isB
            · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body l m (Ne.symm hml))
                ⟨q, rfl⟩ hBody
            · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_foreign_body l m (Ne.symm hml))
                ⟨q, rfl⟩ hBody
          · rw [hpt_clean] at hPunc
            cases isB
            · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc l m) ⟨q, rfl⟩ hPunc
            · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc l m) ⟨q, rfl⟩ hPunc
  have hpt_not_T : ∀ k : Qv.Q.S.κ, pt ∉ (S1.T k).stage.toThickened.thickening := by
    intro k hmem
    rw [S1.stage1_thickening_eq k] at hmem
    rcases hmem with hRet | hU
    · exact hpt_not_ret k hRet
    · rcases mem_iUnion.mp hU with ⟨j, hj⟩
      exact hpt_not_tor k j hj
  refine ⟨hpt_not_T, fun k₀ hExt => ?_⟩
  rcases hExt with (hFor | hLoc) | (hOwnCol | hForCol)
  · rcases mem_iUnion.mp hFor with ⟨k, hk⟩
    exact hpt_not_T k.1 hk
  · rcases mem_iUnion.mp hLoc with ⟨k₂, hk₂⟩
    rcases mem_iUnion.mp hk₂ with ⟨j₂, hj₂⟩
    exact hpt_not_loc k₂ j₂ hj₂
  · exact hpt_not_collar k₀ (Set.image_subset_range _ _ hOwnCol)
  · rcases mem_iUnion.mp hForCol with ⟨k, hk⟩
    exact hpt_not_collar k.1 hk

/-- Every outer open point (`1/2 ≤ ‖q.1‖ < 1`) of `sep.M_A1 l` (any `q.2`), or of `sep.M_B1 l`
with `q.2 1 ≠ 0`, clears EVERY `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`. -/
theorem r2b_10a_Mopp_outerOpen_clear_neckSlab
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l m : Qv.Q.S.κ) (isB : Bool) (q : StandardHandle)
    (hq_lo : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖) (hq_open : (q.1 : Euc 2) ∈ OpenD2)
    (hw1 : isB = false → (q.2 : Euc 2) 1 ≠ 0) :
    (r2bChildAMOppCap sep l isB).disc.framing q ∉
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  cases isB
  · intro hNS
    have hEq_mod := sep.validMB1.hCollar l q hq_lo
    have hEq_clean : (sep.M_B1 l).disc.framing q = (outCaps.toF3S2.clean.capB l).disc.framing q :=
      hEq_mod.trans (outCaps.toF3S2.clean.capB_outer_eq l q hq_lo).symm
    have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
    by_cases hml : m = l
    · subst hml
      rcases hNS with ⟨u, hu, hEq⟩ | ⟨_, ⟨p, ⟨_, hp2⟩, rfl⟩, hEq⟩
      · change (Qv.Q.cornerChart m).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) =
          (sep.M_B1 m).disc.framing q at hEq
        rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
        · have hmemB : (outCaps.toF3S2.clean.capB m).disc.framing q ∈
              (Qv.Q.transverseSurface m).body.thickening := by
            rw [← hEq_clean, ← hEq, hLift.body_thickening_eq m]
            exact ⟨_, hB, rfl⟩
          exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body m)
            ⟨q, hq_open, rfl⟩ hmemB
        · have hmemP : (outCaps.toF3S2.clean.capB m).disc.framing q ∈
              Set.range (Qv.Q.torusPuncture m).framing := by
            rw [← hEq_clean, ← hEq]
            exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩
          exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_punc m m) ⟨q, rfl⟩ hmemP
      · have hEq' : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) =
            (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing q) := by
          rw [← hEq_mod]; exact hEq
        have hInj4 := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        have hmod := hInj4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
          (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩)) hEq'
        have hpq : p = q := swarmMeridianB_handle_injective hmod
        have hw0 : (q.2 : Euc 2) 1 = 0 := by rw [← hpq]; exact hp2
        exact hw1 rfl hw0
    · have hInL : (sep.M_B1 l).disc.framing q ∈ (Qv.Q.cornerChart l).chart.imgBall := by
        rw [hEq_mod]
        exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
          ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩), rfl⟩
      have hInM : (sep.M_B1 l).disc.framing q ∈ (Qv.Q.cornerChart m).chart.imgBall := by
        rcases hNS with ⟨u, hu, hEq⟩ | ⟨_, ⟨p, _, rfl⟩, hEq⟩
        · change (Qv.Q.cornerChart m).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) =
            (sep.M_B1 l).disc.framing q at hEq
          rw [← hEq]
          exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨_, h24 (v0ModelExactNeck_fst_snd hu).2.2.2.2.2, rfl⟩
        · change (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) =
            (sep.M_B1 l).disc.framing q at hEq
          rw [← hEq]
          exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
            ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩), rfl⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hml)) hInL hInM
  · intro hNS
    have hEq := sep.hMA1_collar l q hq_lo
    change (sep.M_A1 l).disc.framing q ∈ _ at hNS
    rw [hEq] at hNS
    exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_exactNeckAndSlab l m)
      ⟨q, hq_open, rfl⟩ hNS

/-- Outer-collar injectivity of `r2bChildAMOppCap sep l isB`. -/
lemma r2b_10a_Mopp_outer_inj
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (isB : Bool) {q₁ q₂ : StandardHandle}
    (hq₁ : (1 / 2 : ℝ) ≤ ‖(q₁.1 : Euc 2)‖) (hq₂ : (1 / 2 : ℝ) ≤ ‖(q₂.1 : Euc 2)‖)
    (hw₁ : isB = true → ‖(q₁.2 : Euc 2)‖ ≤ outCaps.toF3S2.deltaInjA l)
    (hw₂ : isB = true → ‖(q₂.2 : Euc 2)‖ ≤ outCaps.toF3S2.deltaInjA l)
    (hEq : (r2bChildAMOppCap sep l isB).disc.framing q₁ =
      (r2bChildAMOppCap sep l isB).disc.framing q₂) :
    q₁ = q₂ := by
  cases isB
  · have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
    change (sep.M_B1 l).disc.framing q₁ = (sep.M_B1 l).disc.framing q₂ at hEq
    rw [sep.validMB1.hCollar l q₁ hq₁, sep.validMB1.hCollar l q₂ hq₂] at hEq
    have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    exact swarmMeridianB_handle_injective
      (hInj4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q₁, rfl⟩))
        (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q₂, rfl⟩)) hEq)
  · change (sep.M_A1 l).disc.framing q₁ = (sep.M_A1 l).disc.framing q₂ at hEq
    rw [sep.hMA1_collar l q₁ hq₁, sep.hMA1_collar l q₂ hq₂] at hEq
    exact outCaps.toF3S2.capA_outer_injOn l ⟨hq₁, hw₁ rfl⟩ ⟨hq₂, hw₂ rfl⟩ hEq

end OuterCollarClearances10A

/-! ## Section 2: Unconditional Closure of `P₂` (`R2BChildAPiece2_CapFromModelTaper`) -/

section ClosePiece2_10A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Build the `C^∞` `SmoothCap4D ((Body.branch x).bA j)` from `T : R2BChildAModelTaperData`. -/
private def r2b10aBuildChildACap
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
    (hOpen_body : Disjoint
      ((fun p : StandardHandle =>
          (r2bChildAMOppCap sep (r2bChildATargetLabel sep ((Body.branch x).target j))
            ((Body.branch x).target j).2.1.isRight).disc.extMap (T.F_cap (handleToEuc4 p))) ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Body.branch x).bodyEnv) :
    SmoothCap4D ((Body.branch x).bA j) := by
  let y := (Body.branch x).target j
  let l_y := r2bChildATargetLabel sep y
  let isB := y.2.1.isRight
  let M_opp := r2bChildAMOppCap sep l_y isB
  let extF : Euc4 → M := fun z => M_opp.disc.extMap (T.F_cap z)
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extF :=
    M_opp.disc.contMDiff_extMap.comp T.hF_cd.contMDiff
  have hF_std : ∀ p : StandardHandle, ∃ q : StandardHandle, T.F_cap (handleToEuc4 p) = handleToEuc4 q := by
    intro p
    obtain ⟨h1, h2⟩ := T.hF_maps p
    refine ⟨(⟨euc4FstCLM (T.F_cap (handleToEuc4 p)), mem_closedBall_zero_iff.mpr h1⟩,
      ⟨euc4SndCLM (T.F_cap (handleToEuc4 p)), mem_closedBall_zero_iff.mpr h2⟩), ?_⟩
    exact (euc2ProdToEuc4_euc4ToEuc2Prod (T.F_cap (handleToEuc4 p))).symm
  have hBij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extF (handleToEuc4 p)) ∘ extF) (handleToEuc4 p)) := by
    intro p
    obtain ⟨q, hq⟩ := hF_std p
    have hdiff_F : DifferentiableAt ℝ T.F_cap (handleToEuc4 p) :=
      T.hF_cd.contDiffAt.differentiableAt (by simp)
    have hdiff_M : DifferentiableAt ℝ
        (chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q)) ∘ M_opp.disc.extMap) (handleToEuc4 q) := by
      have hcdM : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ M_opp.disc.extMap (handleToEuc4 q) :=
        M_opp.disc.contMDiff_extMap.contMDiffAt
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q))) (M_opp.disc.extMap (handleToEuc4 q)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact ((hch.comp (handleToEuc4 q) hcdM).contDiffAt).differentiableAt (by simp)
    have heq_fn : chartAt Euc4 (extF (handleToEuc4 p)) ∘ extF =
        (chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q)) ∘ M_opp.disc.extMap) ∘ T.F_cap := by
      funext z
      change chartAt Euc4 (M_opp.disc.extMap (T.F_cap (handleToEuc4 p))) (M_opp.disc.extMap (T.F_cap z)) =
        chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q)) (M_opp.disc.extMap (T.F_cap z))
      rw [hq]
    rw [heq_fn, fderiv_comp (handleToEuc4 p) (hq.symm ▸ hdiff_M) hdiff_F]
    have hM_bij : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_opp.disc.extMap (handleToEuc4 q)) ∘ M_opp.disc.extMap)
          (T.F_cap (handleToEuc4 p))) := by
      rw [hq]; exact M_opp.bij_fderiv q
    exact hM_bij.comp (T.hF_bij p)
  have hDisjK : Disjoint (Set.range fun p : StandardHandle => extF (handleToEuc4 p))
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
    refine M_opp.disc.disjoint_K.mono_left ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hF_std p
    refine ⟨q, ?_⟩
    change M_opp.disc.framing q = M_opp.disc.extMap (T.F_cap (handleToEuc4 p))
    rw [hq, M_opp.disc.extMap_eq]
  exact {
    disc := {
      framing := ⟨fun p => extF (handleToEuc4 p),
        hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun q => T.hF_bdy q
      disjoint_K := hDisjK
      locally_injective := locally_injective_of_bij_fderiv_disc hext_sm hBij
      extMap := extF
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl
    }
    bij_fderiv := hBij
    open_disj_bdy := hOpen_body.mono_right (r2b_10a_branch_bA_range_subset_bodyEnv (Body.branch x) j)
  }

/-- Injectivity of the inner radial-profile + rotation map `u ↦ u_img` on `{‖u‖ ≤ 19/32}`. -/
private lemma r2b_10a_inner_radRot_inj
    {ρ_rad : ℝ → ℝ} (hρ_id : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 16 → ρ_rad t = t)
    (hρ_mono : StrictMonoOn ρ_rad (Set.Icc (0 : ℝ) (19 / 32)))
    (θ_rot : ℝ) {u₁ u₂ : Euc 2} (hu₁ : ‖u₁‖ ≤ 19 / 32) (hu₂ : ‖u₂‖ ≤ 19 / 32)
    (hEq : (if u₁ = 0 then (0 : Euc 2) else (ρ_rad ‖u₁‖ / ‖u₁‖) • rotAngle2D θ_rot u₁) =
      (if u₂ = 0 then (0 : Euc 2) else (ρ_rad ‖u₂‖ / ‖u₂‖) • rotAngle2D θ_rot u₂)) :
    u₁ = u₂ := by
  have hρ0 : ρ_rad 0 = 0 := hρ_id 0 le_rfl (by norm_num)
  have hρ_pos : ∀ {t : ℝ}, 0 < t → t ≤ 19 / 32 → 0 < ρ_rad t := fun ht0 htle => by
    rw [← hρ0]
    exact hρ_mono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, htle⟩ ht0
  have hnorm_img : ∀ {u : Euc 2}, ‖u‖ ≤ 19 / 32 →
      ‖if u = 0 then (0 : Euc 2) else (ρ_rad ‖u‖ / ‖u‖) • rotAngle2D θ_rot u‖ = ρ_rad ‖u‖ := by
    intro u hu
    by_cases h0 : u = 0
    · simp [h0, hρ0]
    · simp only [h0, ↓reduceIte]
      have hup : 0 < ‖u‖ := norm_pos_iff.mpr h0
      have hρp : 0 < ρ_rad ‖u‖ := hρ_pos hup hu
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρp.le hup.le), norm_rotAngle2D,
        div_mul_cancel₀ _ hup.ne']
  have hn_eq : ρ_rad ‖u₁‖ = ρ_rad ‖u₂‖ := by
    rw [← hnorm_img hu₁, ← hnorm_img hu₂, hEq]
  have hnorm_eq : ‖u₁‖ = ‖u₂‖ :=
    hρ_mono.injOn ⟨norm_nonneg u₁, hu₁⟩ ⟨norm_nonneg u₂, hu₂⟩ hn_eq
  by_cases h1 : u₁ = 0
  · subst h1; simp only [norm_zero] at hnorm_eq; exact (norm_eq_zero.mp hnorm_eq.symm).symm
  · have h2 : u₂ ≠ 0 := by intro h; subst h; rw [norm_zero] at hnorm_eq; exact h1 (norm_eq_zero.mp hnorm_eq)
    simp only [h1, h2, ↓reduceIte, hnorm_eq] at hEq
    have hup : 0 < ‖u₂‖ := norm_pos_iff.mpr h2
    have hsc_ne : ρ_rad ‖u₂‖ / ‖u₂‖ ≠ 0 := (div_pos (hρ_pos hup hu₂) hup).ne'
    have hrot_eq : rotAngle2D θ_rot u₁ = rotAngle2D θ_rot u₂ := smul_right_injective _ hsc_ne hEq
    have := congrArg (rotAngle2D (-θ_rot)) hrot_eq
    simpa only [r2b_rotAngle2D_comp_neg] using this

set_option maxHeartbeats 800000 in
/-- **UNCONDITIONAL CLOSURE OF `P₂` (`r2b_10a_childAPiece2_uncond : R2BChildAPiece2_CapFromModelTaper`)**:
Consumes any `P₁` model-taper map `R2BChildAModelTaperData` together with `R2B_08A` + `R2B_08B`
to construct literal `Extra05ESub25ChildAData Body` with ZERO `sorry` and ZERO extra hypotheses! -/
theorem r2b_10a_childAPiece2_uncond : R2BChildAPiece2_CapFromModelTaper := by
  intro η η_cap η_pre2 η_sep hη_le M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA
    S1 hS1_clear sep G Body Spec hTaper
  classical
  obtain ⟨ε_tr, hεtr_b, hMB1_dp, hMA1_tr, hMB1_tr⟩ :=
    r2b_sep_simultaneous_childA_thresholds hη_le Qv hLift sep
  obtain ⟨ρ_tube, hρt_b, hMA1_glob, hMB1_glob, hMA1_bdyNS, hMB1_bdy, hMB1_ns⟩ :=
    r2b_exists_childA_tube_radius_gen Qv hLift hFull S1 sep Body Spec.hBody_union_cl
  have hPer (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus) :
      ∃ CA : SmoothCap4D ((Body.branch x).bA j),
        CA.disc.doublePoints.Finite ∧
        (∀ l, Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (S1.T l).stage.toThickened.thickening) ∧
        (∀ y', Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (Body.branch y').bodyEnv) ∧
        Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) ∧
        (∀ m, Disjoint (CA.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
        (∀ m, Disjoint (Set.range CA.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        (let y := (Body.branch x).target j
         let l_y := r2bChildATargetLabel sep y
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
            (discCoreMap4D CA.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
    let y := (Body.branch x).target j
    let l_y := r2bChildATargetLabel sep y
    let isB := y.2.1.isRight
    let M_opp := r2bChildAMOppCap sep l_y isB
    obtain ⟨hNear_MB1, δ_in, hδin0, hNear_in⟩ := Spec.hNear_clear_inner x j
    obtain ⟨hrn_lo, hrn_lt1⟩ := Spec.hr_near_bounds x j
    obtain ⟨_, _, hcb_le_raw, hδtmax0, _⟩ := Spec.hc_bounds x j
    have hcb_le : Spec.c_bound x j ≤ if isB then outCaps.toF3S2.deltaInjA l_y else 3 / 4 := hcb_le_raw
    have hrn_ge34 : (3 / 4 : ℝ) ≤ Spec.r_near x j := (le_max_right _ _).trans hrn_lo
    let δ_t : ℝ := min (Spec.δ_t_max x j / 2) (min (ε_tr l_y / 2) (min (ρ_tube l_y / 2) (δ_in / 2)))
    have hδt0 : 0 < δ_t := lt_min (half_pos hδtmax0)
      (lt_min (half_pos (hεtr_b l_y).1) (lt_min (half_pos (hρt_b l_y).1) (half_pos hδin0)))
    have hδt_max : δ_t < Spec.δ_t_max x j :=
      (min_le_left _ _).trans_lt (half_lt_self hδtmax0)
    have hδt_εtr : δ_t < ε_tr l_y :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (hεtr_b l_y).1)
    have hδt_ρ2 : δ_t ≤ ρ_tube l_y / 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hδt_in2 : δ_t ≤ δ_in / 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    let δ_w : ℝ := min (1 / 8) (min (ρ_tube l_y / 2) (δ_in / 2))
    have hδw0 : 0 < δ_w := lt_min (by norm_num) (lt_min (half_pos (hρt_b l_y).1) (half_pos hδin0))
    have hδw_le8 : δ_w ≤ 1 / 8 := min_le_left _ _
    have hδw_ρ2 : δ_w ≤ ρ_tube l_y / 2 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨T⟩ := hTaper x j δ_t δ_w hδt0 hδt_max hδw0 hδw_le8
    let qOf (p : StandardHandle) : StandardHandle :=
      (⟨euc4FstCLM (T.F_cap (handleToEuc4 p)), mem_closedBall_zero_iff.mpr (T.hF_maps p).1⟩,
       ⟨euc4SndCLM (T.F_cap (handleToEuc4 p)), mem_closedBall_zero_iff.mpr (T.hF_maps p).2⟩)
    have hqOf_eq : ∀ p : StandardHandle, T.F_cap (handleToEuc4 p) = handleToEuc4 (qOf p) := fun p =>
      (euc2ProdToEuc4_euc4ToEuc2Prod (T.F_cap (handleToEuc4 p))).symm
    have hExt_eq : ∀ p : StandardHandle,
        M_opp.disc.extMap (T.F_cap (handleToEuc4 p)) = M_opp.disc.framing (qOf p) := fun p => by
      rw [hqOf_eq p, M_opp.disc.extMap_eq]
    have hvcent_norm : ‖r2bChildACentralVec isB δ_t‖ ≤ δ_t := by
      rw [r2bChildACentralVec_norm isB hδt0]; cases isB <;> simp [hδt0.le]
    let v_cent : ClosedD2 := ⟨r2bChildACentralVec isB δ_t, mem_closedBall_zero_iff.mpr
      (hvcent_norm.trans (hδt_ρ2.trans (by linarith [(hρt_b l_y).2])))⟩
    have hOpen_all : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ OpenD2 →
        (∀ l, M_opp.disc.extMap (T.F_cap (handleToEuc4 p)) ∉ (S1.T l).stage.toThickened.thickening) ∧
        (∀ y', M_opp.disc.extMap (T.F_cap (handleToEuc4 p)) ∉ (Body.branch y').bodyEnv) ∧
        M_opp.disc.extMap (T.F_cap (handleToEuc4 p)) ∉ SwarmV5Close.v5cStage1ExtObstacle S1 x.1 := by
      intro p hpOpen
      rw [hExt_eq p]
      by_cases h19 : ‖(p.1 : Euc 2)‖ ≤ 19 / 32
      · have hw_ρ : ‖((qOf p).2 : Euc 2)‖ ≤ ρ_tube l_y := by
          have hfib := T.hF_inner_fiber p h19
          have htri := norm_le_norm_sub_add (euc4SndCLM (T.F_cap (handleToEuc4 p)))
            (r2bChildACentralVec isB δ_t)
          change ‖euc4SndCLM (T.F_cap (handleToEuc4 p))‖ ≤ ρ_tube l_y
          linarith
        have hNotGlob : M_opp.disc.framing (qOf p) ∉ r2bChildAGlobalClosedObs Qv S1 Body := by
          rcases Bool.eq_false_or_eq_true isB with hisB | hisB
          · rw [r2b_10a_Mopp_framing_of_true sep l_y hisB]
            exact Set.disjoint_left.mp (hMA1_glob l_y) ⟨qOf p, hw_ρ, rfl⟩
          · rw [r2b_10a_Mopp_framing_of_false sep l_y hisB]
            exact Set.disjoint_left.mp (hMB1_glob l_y) ⟨qOf p, hw_ρ, rfl⟩
        exact ⟨fun l hm => hNotGlob (r2b_stage1_subset_globalObs Body l hm),
          fun y' hm => hNotGlob (r2b_body_subset_globalObs Body y' hm),
          fun hm => hNotGlob (r2b_extObs_subset_globalObs Body x.1 hm)⟩
      · push Not at h19
        have htb := T.hF_taper_bounds p h19
        have hq_lo : (1 / 2 : ℝ) ≤ ‖((qOf p).1 : Euc 2)‖ := by
          change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 p))‖; linarith [htb.1]
        have hq_op : ((qOf p).1 : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (T.hF_open p hpOpen)
        have hS1Ext := r2b_10a_Mopp_outerOpen_clear_stage1_and_ext hS1_clear sep l_y isB (qOf p) hq_lo hq_op
        have hBody_cl : M_opp.disc.extMap (T.F_cap (handleToEuc4 p)) ∉
            ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv :=
          T.hF_taper_clear_body p h19 (mem_ball_zero_iff.mp hpOpen)
        rw [hExt_eq p] at hBody_cl
        exact ⟨hS1Ext.1, fun y' hm => hBody_cl (mem_iUnion.mpr ⟨y', hm⟩), hS1Ext.2 x.1⟩
    have hOpen_body_x : Disjoint
        ((fun p : StandardHandle => M_opp.disc.extMap (T.F_cap (handleToEuc4 p))) ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Body.branch x).bodyEnv := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hm; exact (hOpen_all p hp).2.1 x hm
    let CA : SmoothCap4D ((Body.branch x).bA j) := r2b10aBuildChildACap T hOpen_body_x
    have hCA_fr : ∀ p : StandardHandle, CA.disc.framing p = M_opp.disc.framing (qOf p) :=
      fun p => hExt_eq p
    have hCent : ∀ u : Euc 2, ‖u‖ < 9 / 16 →
        discCoreMap4D CA.disc u = discOffsetCore4D M_opp.disc v_cent.1 (rotAngle2D T.θ_rot u) := by
      intro u hu
      change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u, 0))) =
        M_opp.disc.extMap (euc2ProdToEuc4 (rotAngle2D T.θ_rot u, v_cent.1))
      rw [T.hF_inner_core u (by linarith)]
      refine congrArg M_opp.disc.extMap (congrArg euc2ProdToEuc4 (Prod.ext ?_ rfl))
      by_cases h0 : u = 0
      · subst h0
        simp only [↓reduceIte]
        ext i; fin_cases i <;> simp [rotAngle2D]
      · simp only [h0, ↓reduceIte]
        rw [T.hρ_id ‖u‖ (norm_nonneg u) hu.le, div_self (norm_pos_iff.mpr h0).ne', one_smul]
    have hρ0 : T.ρ_rad 0 = 0 := T.hρ_id 0 le_rfl (by norm_num)
    have hρ_le1 : ∀ t : ℝ, 0 ≤ t → t ≤ 19 / 32 → T.ρ_rad t ≤ Spec.r_near x j := fun t ht0 htle => by
      rw [← T.hρ_end]
      exact T.hρ_strictMono.monotoneOn ⟨ht0, htle⟩ ⟨by norm_num, le_rfl⟩ htle
    have hρ_nonneg : ∀ t : ℝ, 0 ≤ t → t ≤ 19 / 32 → 0 ≤ T.ρ_rad t := fun t ht0 htle => by
      rw [← hρ0]
      exact T.hρ_strictMono.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨ht0, htle⟩ ht0
    let ψ_vec (u : Euc 2) : Euc 2 :=
      if u = 0 then 0 else (T.ρ_rad ‖u‖ / ‖u‖) • rotAngle2D T.θ_rot u
    have hψ_norm : ∀ u : Euc 2, ‖u‖ ≤ 19 / 32 → ‖ψ_vec u‖ = T.ρ_rad ‖u‖ := fun u hu => by
      dsimp only [ψ_vec]
      by_cases h0 : u = 0
      · simp [h0, hρ0]
      · simp only [h0, ↓reduceIte]
        have hup : 0 < ‖u‖ := norm_pos_iff.mpr h0
        have hρp : 0 ≤ T.ρ_rad ‖u‖ := hρ_nonneg ‖u‖ hup.le hu
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρp hup.le), norm_rotAngle2D,
          div_mul_cancel₀ _ hup.ne']
    have hCA_inner19 : ∀ (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 19 / 32 →
        ∃ u' : ClosedD2, (u' : Euc 2) = ψ_vec u.1 ∧ ‖(u' : Euc 2)‖ = T.ρ_rad ‖(u : Euc 2)‖ ∧
          CA.disc.core u = M_opp.disc.framing (u', v_cent) := by
      intro u hu
      have hn : ‖ψ_vec u.1‖ ≤ 1 := by
        rw [hψ_norm u.1 hu]; exact (hρ_le1 ‖u.1‖ (norm_nonneg _) hu).trans hrn_lt1.le
      refine ⟨⟨ψ_vec u.1, mem_closedBall_zero_iff.mpr hn⟩, rfl, hψ_norm u.1 hu, ?_⟩
      change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u.1, 0))) = _
      rw [T.hF_inner_core u.1 hu, ← M_opp.disc.extMap_eq]
      rfl
    have hDP_le19 : ∀ u₁ u₂ : ClosedD2, u₁ ≠ u₂ → CA.disc.core u₁ = CA.disc.core u₂ →
        ‖(u₁ : Euc 2)‖ ≤ 19 / 32 ∧ ‖(u₂ : Euc 2)‖ ≤ 19 / 32 := by
      have hNotGt : ∀ a b : ClosedD2, a ≠ b → CA.disc.core a = CA.disc.core b →
          19 / 32 < ‖(a : Euc 2)‖ → False := by
        intro a b hab hEq ha19
        let pa : StandardHandle := (a, ⟨0, mem_closedBall_self zero_le_one⟩)
        let pb : StandardHandle := (b, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hEq' : M_opp.disc.framing (qOf pa) = M_opp.disc.framing (qOf pb) :=
          (hCA_fr pa).symm.trans (hEq.trans (hCA_fr pb))
        have hta := T.hF_taper_bounds pa ha19
        have hqa_rn : Spec.r_near x j < ‖((qOf pa).1 : Euc 2)‖ := hta.1
        have hqa_cb : ‖((qOf pa).2 : Euc 2)‖ ≤ Spec.c_bound x j := hta.2.1
        by_cases hb19 : 19 / 32 < ‖(b : Euc 2)‖
        · have htb := T.hF_taper_bounds pb hb19
          have hqeq : qOf pa = qOf pb := r2b_10a_Mopp_outer_inj sep l_y isB
            (by linarith [hqa_rn, hrn_ge34]) (by linarith [htb.1, hrn_ge34])
            (fun his => hqa_cb.trans (by simpa only [his, ↓reduceIte] using hcb_le))
            (fun his => htb.2.1.trans (by simpa only [his, ↓reduceIte] using hcb_le)) hEq'
          have hFeq : T.F_cap (euc2ProdToEuc4 (a.1, 0)) = T.F_cap (euc2ProdToEuc4 (b.1, 0)) := by
            have h1 := hqOf_eq pa
            have h2 := hqOf_eq pb
            exact h1.trans ((congrArg handleToEuc4 hqeq).trans h2.symm)
          exact hab (T.hF_taper_core_inj ha19 hb19 hFeq)
        · push Not at hb19
          obtain ⟨ub, _, hub_n, hub_eq⟩ := hCA_inner19 b hb19
          have hEq_ub : M_opp.disc.framing (qOf pa) = M_opp.disc.framing (ub, v_cent) := by
            rw [← hCA_fr pa]; exact hEq.trans hub_eq
          by_cases hb_half : ‖(b : Euc 2)‖ ≤ 1 / 2
          · have hub_le : ‖(ub : Euc 2)‖ ≤ 1 / 2 := by
              rw [hub_n, T.hρ_id ‖b.1‖ (norm_nonneg _) (by linarith)]; exact hb_half
            have hvc_in : ‖(v_cent : Euc 2)‖ ≤ δ_in :=
              hvcent_norm.trans (hδt_in2.trans (by linarith))
            exact Set.disjoint_left.mp hNear_in
              ⟨qOf pa, ⟨hqa_rn.le, hqa_cb⟩, rfl⟩
              ⟨(ub, v_cent), ⟨hub_le, hvc_in⟩, hEq_ub.symm⟩
          · push Not at hb_half
            have hub_gt_half : (1 / 2 : ℝ) < ‖(ub : Euc 2)‖ := by
              rw [hub_n]
              have h12 : T.ρ_rad (1 / 2) = 1 / 2 := T.hρ_id (1 / 2) (by norm_num) (by norm_num)
              rw [← h12]
              exact T.hρ_strictMono ⟨by norm_num, by norm_num⟩ ⟨norm_nonneg _, hb19⟩ hb_half
            have hub_le_rn : ‖(ub : Euc 2)‖ ≤ Spec.r_near x j := by
              rw [hub_n]; exact hρ_le1 ‖b.1‖ (norm_nonneg _) hb19
            have hvc_inj : isB = true → ‖(v_cent : Euc 2)‖ ≤ outCaps.toF3S2.deltaInjA l_y := by
              intro his
              have : (v_cent : Euc 2) = 0 := by simp [v_cent, r2bChildACentralVec, his]
              rw [this, norm_zero]; exact (outCaps.toF3S2.deltaInjA_pos l_y).le
            have hqeq : qOf pa = (ub, v_cent) := r2b_10a_Mopp_outer_inj sep l_y isB
              (by linarith [hqa_rn, hrn_ge34]) hub_gt_half.le
              (fun his => hqa_cb.trans (by simpa only [his, ↓reduceIte] using hcb_le)) hvc_inj hEq_ub
            have hfst : ((qOf pa).1 : Euc 2) = (ub : Euc 2) := congrArg (fun p => (p.1 : Euc 2)) hqeq
            rw [hfst] at hqa_rn
            linarith
      intro u₁ u₂ hne hEq
      exact ⟨not_lt.mp fun h => hNotGt u₁ u₂ hne hEq h,
        not_lt.mp fun h => hNotGt u₂ u₁ hne.symm hEq.symm h⟩
    have hFin : CA.disc.doublePoints.Finite := by
      have hSl_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          discOffsetCore4D M_opp.disc v_cent.1 p.1.1 = discOffsetCore4D M_opp.disc v_cent.1 p.2.1}.Finite := by
        rcases Bool.eq_false_or_eq_true isB with hisB | hisB
        · have hv0 : (v_cent : Euc 2) = 0 := by simp [v_cent, r2bChildACentralVec, hisB]
          refine (sep.hMA1_finDP l_y).subset ?_
          rintro ⟨u₁, u₂⟩ ⟨hne, hEq⟩
          refine ⟨hne, ?_⟩
          change (sep.M_A1 l_y).disc.framing (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (sep.M_A1 l_y).disc.framing (u₂, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← (sep.M_A1 l_y).disc.extMap_eq, ← (sep.M_A1 l_y).disc.extMap_eq]
          change (sep.M_A1 l_y).disc.extMap (euc2ProdToEuc4 (u₁.1, 0)) =
            (sep.M_A1 l_y).disc.extMap (euc2ProdToEuc4 (u₂.1, 0))
          rw [← hv0, ← r2b_10a_Mopp_extMap_of_true sep l_y hisB, ← r2b_10a_Mopp_extMap_of_true sep l_y hisB]
          exact hEq
        · have hv_lt : ‖(v_cent : Euc 2)‖ < ε_tr l_y := hvcent_norm.trans_lt hδt_εtr
          refine (hMB1_dp l_y v_cent hv_lt).1.subset ?_
          rintro ⟨u₁, u₂⟩ ⟨hne, hEq⟩
          refine ⟨hne, ?_⟩
          change (sep.M_B1 l_y).disc.extMap _ = (sep.M_B1 l_y).disc.extMap _
          rw [← r2b_10a_Mopp_extMap_of_false sep l_y hisB, ← r2b_10a_Mopp_extMap_of_false sep l_y hisB]
          exact hEq
      let ψ_cl (u : ClosedD2) : ClosedD2 :=
        if hu : ‖(u : Euc 2)‖ ≤ 19 / 32 then
          ⟨ψ_vec u.1, mem_closedBall_zero_iff.mpr (by rw [hψ_norm u.1 hu]; exact (hρ_le1 ‖u.1‖ (norm_nonneg _) hu).trans hrn_lt1.le)⟩
        else u
      let emb : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p => (ψ_cl p.1, ψ_cl p.2)
      have hemb_inj : Set.InjOn emb CA.disc.doublePoints := by
        rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hEq
        obtain ⟨ha1, ha2⟩ := hDP_le19 a₁ a₂ ha.1 ha.2
        obtain ⟨hb1, hb2⟩ := hDP_le19 b₁ b₂ hb.1 hb.2
        have h1 : ψ_vec a₁.1 = ψ_vec b₁.1 := by
          have := congrArg (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) hEq
          simpa only [emb, ψ_cl, ha1, hb1, ↓reduceDIte] using this
        have h2 : ψ_vec a₂.1 = ψ_vec b₂.1 := by
          have := congrArg (fun p : ClosedD2 × ClosedD2 => (p.2 : Euc 2)) hEq
          simpa only [emb, ψ_cl, ha2, hb2, ↓reduceDIte] using this
        exact Prod.ext (Subtype.ext (r2b_10a_inner_radRot_inj T.hρ_id T.hρ_strictMono T.θ_rot ha1 hb1 h1))
          (Subtype.ext (r2b_10a_inner_radRot_inj T.hρ_id T.hρ_strictMono T.θ_rot ha2 hb2 h2))
      refine Set.Finite.of_finite_image (f := emb) (hSl_fin.subset ?_) hemb_inj
      rintro _ ⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, rfl⟩
      obtain ⟨hu1, hu2⟩ := hDP_le19 u₁ u₂ hne hEq
      obtain ⟨u₁', hu1'_v, _, hu1'_eq⟩ := hCA_inner19 u₁ hu1
      obtain ⟨u₂', hu2'_v, _, hu2'_eq⟩ := hCA_inner19 u₂ hu2
      have hψ1 : ψ_cl u₁ = u₁' := Subtype.ext (by simp only [ψ_cl, hu1, ↓reduceDIte, hu1'_v])
      have hψ2 : ψ_cl u₂ = u₂' := Subtype.ext (by simp only [ψ_cl, hu2, ↓reduceDIte, hu2'_v])
      refine ⟨fun heq' => hne (Subtype.ext (r2b_10a_inner_radRot_inj T.hρ_id T.hρ_strictMono T.θ_rot hu1 hu2
          (by have := congrArg Subtype.val heq'; simpa only [emb, hψ1, hψ2, hu1'_v, hu2'_v] using this))), ?_⟩
      change discOffsetCore4D M_opp.disc v_cent.1 (ψ_cl u₁).1 = discOffsetCore4D M_opp.disc v_cent.1 (ψ_cl u₂).1
      rw [hψ1, hψ2]
      change M_opp.disc.extMap (handleToEuc4 (u₁', v_cent)) = M_opp.disc.extMap (handleToEuc4 (u₂', v_cent))
      rw [M_opp.disc.extMap_eq, M_opp.disc.extMap_eq, ← hu1'_eq, ← hu2'_eq]
      exact hEq
    have hInner_capBdy : ∀ m, Disjoint (CA.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
      intro m
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hm
      have hu' : ‖(u : Euc 2)‖ < 1 / 2 := hu
      have hcore : CA.disc.core u = M_opp.disc.framing (r2bRotClosedD2 T.θ_rot u, v_cent) := by
        change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u.1, 0))) = _
        rw [← M_opp.disc.extMap_eq]
        exact hCent u.1 (by linarith)
      rw [hcore] at hm
      have hr58 : ‖((r2bRotClosedD2 T.θ_rot u : ClosedD2) : Euc 2)‖ ≤ 5 / 8 := by
        change ‖rotAngle2D T.θ_rot u.1‖ ≤ 5 / 8; rw [norm_rotAngle2D]; linarith
      have hvc_ρ : ‖(v_cent : Euc 2)‖ ≤ ρ_tube l_y :=
        hvcent_norm.trans (hδt_ρ2.trans (by linarith [(hρt_b l_y).1]))
      have hmU : M_opp.disc.framing (r2bRotClosedD2 T.θ_rot u, v_cent) ∈ v0AllCapBdy Qv :=
        mem_iUnion.mpr ⟨m, hm⟩
      rcases Bool.eq_false_or_eq_true isB with hisB | hisB
      · rw [r2b_10a_Mopp_framing_of_true sep l_y hisB] at hmU
        exact Set.disjoint_left.mp (hMA1_bdyNS l_y) ⟨(r2bRotClosedD2 T.θ_rot u, v_cent), ⟨hr58, hvc_ρ⟩, rfl⟩ (Or.inl hmU)
      · rw [r2b_10a_Mopp_framing_of_false sep l_y hisB] at hmU
        exact Set.disjoint_left.mp (hMB1_bdy l_y) ⟨(r2bRotClosedD2 T.θ_rot u, v_cent), ⟨hr58, hvc_ρ⟩, rfl⟩ hmU
    have hClear_NS : ∀ m, Disjoint (Set.range CA.disc.core)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
      intro m
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ hNS
      have hvc_ρ : ‖(v_cent : Euc 2)‖ ≤ ρ_tube l_y :=
        hvcent_norm.trans (hδt_ρ2.trans (by linarith [(hρt_b l_y).1]))
      have hvc_nz : isB = false → (v_cent : Euc 2) 1 ≠ 0 := by
        intro his
        change (r2bChildACentralVec isB δ_t) 1 ≠ 0
        simp [r2bChildACentralVec, his, hδt0.ne']
      by_cases hu_half : ‖(u : Euc 2)‖ ≤ 1 / 2
      · have hcore : CA.disc.core u = M_opp.disc.framing (r2bRotClosedD2 T.θ_rot u, v_cent) := by
          change M_opp.disc.extMap (T.F_cap (euc2ProdToEuc4 (u.1, 0))) = _
          rw [← M_opp.disc.extMap_eq]
          exact hCent u.1 (by linarith)
        rw [hcore] at hNS
        have hr_le : ‖((r2bRotClosedD2 T.θ_rot u : ClosedD2) : Euc 2)‖ ≤ 1 / 2 := by
          change ‖rotAngle2D T.θ_rot u.1‖ ≤ 1 / 2; rw [norm_rotAngle2D]; exact hu_half
        rcases Bool.eq_false_or_eq_true isB with hisB | hisB
        · rw [r2b_10a_Mopp_framing_of_true sep l_y hisB] at hNS
          exact Set.disjoint_left.mp (hMA1_bdyNS l_y)
            ⟨(r2bRotClosedD2 T.θ_rot u, v_cent), ⟨by linarith, hvc_ρ⟩, rfl⟩ (Or.inr (mem_iUnion.mpr ⟨m, hNS⟩))
        · rw [r2b_10a_Mopp_framing_of_false sep l_y hisB] at hNS
          exact hMB1_ns l_y (r2bRotClosedD2 T.θ_rot u) v_cent hr_le hvc_ρ (hvc_nz hisB) (mem_iUnion.mpr ⟨m, hNS⟩)
      · push Not at hu_half
        by_cases hu19 : ‖(u : Euc 2)‖ ≤ 19 / 32
        · obtain ⟨u', _, hu'_n, hu'_eq⟩ := hCA_inner19 u hu19
          rw [hu'_eq] at hNS
          have hu'_gt_half : (1 / 2 : ℝ) < ‖(u' : Euc 2)‖ := by
            rw [hu'_n]
            have h12 : T.ρ_rad (1 / 2) = 1 / 2 := T.hρ_id (1 / 2) (by norm_num) (by norm_num)
            rw [← h12]
            exact T.hρ_strictMono ⟨by norm_num, by norm_num⟩ ⟨norm_nonneg _, hu19⟩ hu_half
          have hu'_lt1 : ‖(u' : Euc 2)‖ < 1 := by
            rw [hu'_n]; exact (hρ_le1 ‖u.1‖ (norm_nonneg _) hu19).trans_lt hrn_lt1
          exact r2b_10a_Mopp_outerOpen_clear_neckSlab Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
            sep l_y m isB (u', v_cent) hu'_gt_half.le (mem_ball_zero_iff.mpr hu'_lt1) hvc_nz hNS
        · push Not at hu19
          by_cases hu1 : ‖(u : Euc 2)‖ < 1
          · let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
            have htb := T.hF_taper_bounds p0 hu19
            have hq_lo : (1 / 2 : ℝ) ≤ ‖((qOf p0).1 : Euc 2)‖ := by
              change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 p0))‖; linarith [htb.1]
            have hq_op : ((qOf p0).1 : Euc 2) ∈ OpenD2 :=
              mem_ball_zero_iff.mpr (T.hF_open p0 (mem_ball_zero_iff.mpr hu1))
            have hq_nz : isB = false → ((qOf p0).2 : Euc 2) 1 ≠ 0 := fun his => (htb.2.2 his).ne
            have hEq_p0 : CA.disc.core u = M_opp.disc.framing (qOf p0) := hCA_fr p0
            rw [hEq_p0] at hNS
            exact r2b_10a_Mopp_outerOpen_clear_neckSlab Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
              sep l_y m isB (qOf p0) hq_lo hq_op hq_nz hNS
          · have hu_eq1 : ‖(u : Euc 2)‖ = 1 :=
              le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
            let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
              mem_sphere_zero_iff_norm.mpr hu_eq1⟩
            have hbdy : CA.disc.core u = ((Body.branch x).bA j).map p_att :=
              CA.disc.agrees_boundary p_att
            rw [hbdy] at hNS
            exact Set.disjoint_left.mp (r2b_10a_branch_bA_clear_exact (Body.branch x) j m) ⟨p_att, rfl⟩ hNS
    have hOut_MB1 : ∀ m : Qv.Q.S.κ,
        Disjoint (CA.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖})
          (Set.range (sep.M_B1 m).disc.core) := by
      intro m
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu_ge, rfl⟩ ⟨v, hvEq⟩
      by_cases hu19 : ‖(u : Euc 2)‖ ≤ 19 / 32
      · obtain ⟨u', _, hu'_n, hu'_eq⟩ := hCA_inner19 u hu19
        have hu'_ge : (1 / 2 : ℝ) ≤ ‖(u' : Euc 2)‖ := by
          rw [hu'_n]
          have h12 : T.ρ_rad (1 / 2) = 1 / 2 := T.hρ_id (1 / 2) (by norm_num) (by norm_num)
          rw [← h12]
          exact T.hρ_strictMono.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨norm_nonneg _, hu19⟩ hu_ge
        have hSl_hit : discOffsetCore4D M_opp.disc v_cent.1 u'.1 = (sep.M_B1 m).disc.core v := by
          change M_opp.disc.extMap (handleToEuc4 (u', v_cent)) = _
          rw [M_opp.disc.extMap_eq, ← hu'_eq]
          exact hvEq.symm
        rcases Bool.eq_false_or_eq_true isB with hisB | hisB
        · have hv_lt : ‖(v_cent : Euc 2)‖ < ε_tr l_y := hvcent_norm.trans_lt hδt_εtr
          have hSl_A : discOffsetCore4D (sep.M_A1 l_y).disc v_cent.1 u'.1 = (sep.M_B1 m).disc.core v := by
            change (sep.M_A1 l_y).disc.extMap _ = _
            rw [← r2b_10a_Mopp_extMap_of_true sep l_y hisB]; exact hSl_hit
          have hlt := ((hMA1_tr l_y m v_cent hv_lt).1 u' v hSl_A).1
          linarith
        · have hv_pos : 0 < ‖(v_cent : Euc 2)‖ := by
            change 0 < ‖r2bChildACentralVec isB δ_t‖
            rw [r2bChildACentralVec_norm isB hδt0, hisB]; simpa using hδt0
          have hv_lt : ‖(v_cent : Euc 2)‖ < ε_tr l_y := hvcent_norm.trans_lt hδt_εtr
          have hSl_B : discOffsetCore4D (sep.M_B1 l_y).disc v_cent.1 u'.1 = (sep.M_B1 m).disc.core v := by
            change (sep.M_B1 l_y).disc.extMap _ = _
            rw [← r2b_10a_Mopp_extMap_of_false sep l_y hisB]; exact hSl_hit
          have hlt := ((hMB1_tr l_y m v_cent hv_pos hv_lt).1 u' v hSl_B).1
          linarith
      · push Not at hu19
        let p0 : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have htb := T.hF_taper_bounds p0 hu19
        have hEq_p0 : M_opp.disc.framing (qOf p0) = (sep.M_B1 m).disc.core v :=
          (hCA_fr p0).symm.trans hvEq.symm
        by_cases hv_half : ‖(v : Euc 2)‖ ≤ 1 / 2
        · exact Set.disjoint_left.mp (hNear_MB1 m)
            ⟨qOf p0, ⟨htb.1.le, htb.2.1⟩, rfl⟩ ⟨v, hv_half, hEq_p0.symm⟩
        · push Not at hv_half
          have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
            (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
          have hq_lo : (1 / 2 : ℝ) ≤ ‖((qOf p0).1 : Euc 2)‖ := by
            change (1 / 2 : ℝ) ≤ ‖euc4FstCLM (T.F_cap (handleToEuc4 p0))‖; linarith [htb.1]
          rcases Bool.eq_false_or_eq_true isB with hisB | hisB
          · rw [r2b_10a_Mopp_framing_of_true sep l_y hisB] at hEq_p0
            have hA_col : (sep.M_A1 l_y).disc.framing (qOf p0) =
                (outCaps.toF3S2.clean.capA l_y).disc.framing (qOf p0) :=
              sep.hMA1_collar l_y (qOf p0) hq_lo
            have hB_col : (sep.M_B1 m).disc.core v =
                (outCaps.toF3S2.clean.capB m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) :=
              (sep.validMB1.hCollar m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv_half.le).trans
                (outCaps.toF3S2.clean.capB_outer_eq m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv_half.le).symm
            rw [hA_col, hB_col] at hEq_p0
            by_cases hml : m = l_y
            · subst hml
              exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB l_y)
                ⟨qOf p0, hq_lo, rfl⟩ ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hEq_p0.symm⟩
            · have hInL : (outCaps.toF3S2.clean.capA l_y).disc.framing (qOf p0) ∈
                  (Qv.Q.cornerChart l_y).chart.imgBall :=
                outCaps.toF3S2.capA_outer_mem_imgBall l_y (qOf p0) hq_lo
              have hInM : (outCaps.toF3S2.clean.capB m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
                  (Qv.Q.cornerChart m).chart.imgBall := by
                rw [outCaps.toF3S2.clean.capB_outer_eq m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv_half.le]
                exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
                  ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩), rfl⟩
              exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint (Ne.symm hml))
                hInL (hEq_p0 ▸ hInM)
          · rw [r2b_10a_Mopp_framing_of_false sep l_y hisB] at hEq_p0
            change (sep.M_B1 l_y).disc.framing (qOf p0) = (sep.M_B1 m).disc.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) at hEq_p0
            rw [sep.validMB1.hCollar l_y (qOf p0) hq_lo,
              sep.validMB1.hCollar m (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv_half.le] at hEq_p0
            by_cases hml : m = l_y
            · subst hml
              have hInj4 := (Qv.Q.cornerChart l_y).chart.scaledEmbed_injOn (Qv.Q.cornerChart l_y).scale_four.le
              have hpeq := swarmMeridianB_handle_injective
                (hInj4 (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨qOf p0, rfl⟩))
                  (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)) hEq_p0)
              have hw0 : ((qOf p0).2 : Euc 2) 1 = 0 := by
                have := congrArg (fun p : StandardHandle => (p.2 : Euc 2) 1) hpeq
                simpa using this
              linarith [htb.2.2 hisB]
            · have hInL : (Qv.Q.cornerChart l_y).chart.scaledEmbed (swarmModelMeridianB.framing (qOf p0)) ∈
                  (Qv.Q.cornerChart l_y).chart.imgBall :=
                (Qv.Q.cornerChart l_y).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l_y).scale_four.le
                  ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨qOf p0, rfl⟩), rfl⟩
              have hInM : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing
                    (v, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ (Qv.Q.cornerChart m).chart.imgBall :=
                (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
                  ⟨_, h24 (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩), rfl⟩
              exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint (Ne.symm hml))
                hInL (hEq_p0 ▸ hInM)
    have hTransfer : ∀ m : Qv.Q.S.κ,
        (∀ u v : ClosedD2, CA.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, CA.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D CA.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
          CA.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | CA.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D CA.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
      intro m
      rcases Bool.eq_false_or_eq_true isB with hisB | hisB
      · have hv_lt : ‖(v_cent : Euc 2)‖ < ε_tr l_y := hvcent_norm.trans_lt hδt_εtr
        obtain ⟨hIn, _, ⟨A_cap⟩⟩ := hMA1_tr l_y m v_cent hv_lt
        have hCentA : ∀ u : Euc 2, ‖u‖ < 9 / 16 →
            discCoreMap4D CA.disc u = discOffsetCore4D (sep.M_A1 l_y).disc v_cent.1 (rotAngle2D T.θ_rot u) :=
          fun u hu => (hCent u hu).trans (r2b_10a_Mopp_extMap_of_true sep l_y hisB _)
        exact r2b_childA_cap_transfer_of_central_slice P.orient η_cap (v0Stage4Obs Qv)
          CA (sep.M_A1 l_y) (sep.M_B1 m) v_cent T.θ_rot (9 / 16) (by norm_num) hCentA (hOut_MB1 m) hIn A_cap
      · have hv_pos : 0 < ‖(v_cent : Euc 2)‖ := by
          change 0 < ‖r2bChildACentralVec isB δ_t‖
          rw [r2bChildACentralVec_norm isB hδt0, hisB]; simpa using hδt0
        have hv_lt : ‖(v_cent : Euc 2)‖ < ε_tr l_y := hvcent_norm.trans_lt hδt_εtr
        obtain ⟨hIn, _, ⟨A_cap⟩⟩ := hMB1_tr l_y m v_cent hv_pos hv_lt
        have hCentB : ∀ u : Euc 2, ‖u‖ < 9 / 16 →
            discCoreMap4D CA.disc u = discOffsetCore4D (sep.M_B1 l_y).disc v_cent.1 (rotAngle2D T.θ_rot u) :=
          fun u hu => (hCent u hu).trans (r2b_10a_Mopp_extMap_of_false sep l_y hisB _)
        exact r2b_childA_cap_transfer_of_central_slice P.orient η_cap (v0Stage4Obs Qv)
          CA (sep.M_B1 l_y) (sep.M_B1 m) v_cent T.θ_rot (9 / 16) (by norm_num) hCentB (hOut_MB1 m) hIn A_cap
    refine ⟨CA, hFin,
      fun l => Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ hm; exact (hOpen_all p hp).1 l hm),
      fun y' => Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ hm; exact (hOpen_all p hp).2.1 y' hm),
      Set.disjoint_left.mpr (by rintro _ ⟨p, hp, rfl⟩ hm; exact (hOpen_all p hp).2.2 hm),
      hInner_capBdy, hClear_NS, ?_,
      fun m => (hTransfer m).1, fun m => (hTransfer m).2.1, fun m => (hTransfer m).2.2⟩
    dsimp only
    rw [← r2bChildAMOppCap_range_eq sep l_y isB]
    rintro _ ⟨p, rfl⟩
    exact ⟨qOf p, (hCA_fr p).symm⟩
  choose CA hFin hS1 hBody hExt hBdy hNS hSub hIn hTr hPair using hPer
  exact ⟨{
    CA := CA
    hFin := hFin
    hOpen_disj_stage1 := hS1
    hOpen_disj_body := hBody
    hOpen_disj_ext := hExt
    hInner_clear_capBdy := hBdy
    hClear_neckSlab := hNS
    hSub_Mcap := hSub
    hHit_inner := hIn
    hHit_transv := hTr
    hPair := hPair
  }⟩

/-- **`k = 1` Reduction of Concrete `Sub2.5` `ChildA` (`r2b_10a_sub25_childA_of_piece1`)**:
Reduces literal `Nonempty (Extra05ESub25ChildAData Body)` for any concrete shell-body family
`Body` carrying `Spec : R2BSub25ChildAShellSpec Body` to the single remaining geometric piece
`R2BChildAPiece1_ModelTaperMap`! -/
theorem r2b_10a_sub25_childA_of_piece1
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
  r2b_sub25_childA_of_pieces hP1 r2b_10a_childAPiece2_uncond Qv hLift hFull outCaps probe
    hε hεA S1 hS1_clear sep G Body Spec

end ClosePiece2_10A

#print axioms Poincare4DModern.Core.r2b_10a_Mopp_outerOpen_clear_stage1_and_ext
#print axioms Poincare4DModern.Core.r2b_10a_Mopp_outerOpen_clear_neckSlab
#print axioms Poincare4DModern.Core.r2b_10a_Mopp_outer_inj
#print axioms Poincare4DModern.Core.r2b_10a_childAPiece2_uncond
#print axioms Poincare4DModern.Core.r2b_10a_sub25_childA_of_piece1

end Poincare4DModern.Core
