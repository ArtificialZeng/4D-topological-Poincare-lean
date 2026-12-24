import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_02_FullCleanExtra4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_03_Stage4Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Wiring: `ExtraFull` + Top-Down Stage-4 Reduction + Obstruction-8 Kill
(`BKKPR15_16Stage4_SwarmP1AExtra_04_Stage4FullWire4D`)

Thin integration module connecting:
1. Unconditional `swarmP1AExtra_exists_v5_and_extraFull` (`02_FullCleanExtra4D`, all 5 fields),
2. Parametric top-down Stage-4 reduction `swarmP1AExtra_hP1A_v3_of_extra_and_sub2_sub3`
   (`03_Stage4Reduction4D`, Sub1/4/5/6 already unconditionally discharged, zero `V5GeomWideShellSpec`,
   native `stage4TwoRoundEta_v4`), and
3. `@f3-attacker`'s gated `V6AttackFrontier2Extra` + Obstruction-8 kills (`54,031`/`54,035`) in
   `SwarmP1AV6Attack_01_AuditAndObstructions4D`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ExtraFullWire

/-- Coercion from `SwarmP1AStage3ExtraFull` into `@f3-attacker`'s `V6AttackFrontier2Extra`
(forgetting only `cap_inner_disj_own_body`). -/
lemma SwarmP1AStage3ExtraFull.toV6AttackExtra
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    V6AttackFrontier2Extra Qv where
  cornerChart_pw := hFull.cornerChart_imgBall_pairwise_disjoint
  cornerChart_lf := hFull.cornerChart_lf
  capA_matches_model_collar := hFull.capSmoothA_matches_model_collar
  cap_outer_meridian_disj := hFull.cap_outer_meridian_disj

/-- **Compiled Obstruction-8 Kill directly from `SwarmP1AStage3ExtraFull`** (`basisA` & `basisB`,
all `.parallelTorus` & `.localFill` punctures including diagonal `m = k₁/k₂`). -/
theorem swarmP1AExtra_extraFull_kills_obstruction8
    {η : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (k₁ k₂ k₃ : Qv.Q.S.κ) (j : Fin (S1.T k₃).stage.toThickened.genus)
    {L : M → ℂ} (hL_cont : Continuous L)
    (hL_zero : ∀ x : M, L x = 0 →
      x ∈ v6attack_capBOuterSlab Qv k₁ ∨ x ∈ v6attack_capBOuterSlab Qv k₂)
    {h : ℝ → BoundaryS1} :
    ¬ V6AttackTwoSlitLoop L ((S1.T k₃).stage.toThickened.basisA j) h ∧
    ¬ V6AttackTwoSlitLoop L ((S1.T k₃).stage.toThickened.basisB j) h :=
  ⟨v6attack_obstruction8_basisA_impossible hFull.toV6AttackExtra hKind k₁ k₂ k₃ j hL_cont hL_zero,
   v6attack_obstruction8_basisB_impossible hFull.toV6AttackExtra hKind k₁ k₂ k₃ j hL_cont hL_zero⟩

/-- **Flagship Frontier #3 Top-Down 2-Sublemma Reduction over `SwarmP1AStage3ExtraFull` → Frozen `hP1A_v3`**:
Both Frontier #2 (all 5 `ExtraFull` fields) AND Stage-4 Sublemmas 1, 4, 5, 6 are **unconditionally
discharged**; only `Sub2` (Round-1 Stage-2 branch handoff at native `stage4TwoRoundEta_v4`) and
`Sub3` (Round-2 exact core update existence) remain open! -/
theorem swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull
    {Inv2 : P1AStage4Round1InvPred}
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred Inv2)
    (hSub3 : P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra_and_sub2_sub3 swarmP1AExtra_exists_v5_and_extraFull hSub2 hSub3

/-- **Flagship 6-Sublemma Stage-4 Reduction over `SwarmP1AStage3ExtraFull` → Frozen `hP1A_v3`**. -/
theorem swarmP1AExtra_hP1A_v3_of_stage4Sublemmas_extraFull
    {Inv2 : P1AStage4Round1InvPred}
    (hSub : P1AStage4TorusExtraSublemmasOfInv SwarmP1AStage3ExtraFullPred Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_torusExtraFull (swarmP1AExtra_torus_of_sublemmas hSub)

end ExtraFullWire

#print axioms swarmP1AExtra_extraFull_kills_obstruction8
#print axioms swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull
#print axioms swarmP1AExtra_hP1A_v3_of_stage4Sublemmas_extraFull

end Poincare4DModern.Core
