import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_02_M3BridgeA14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_04_SymStabilityAndM2Close4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6C2a_FinalM1ExtraWitness4D

/-!
# AGY #70 — Unconditional `BASE + M1 + M2_A1` & Single-Hypothesis `M3_A1 → P1A` Closure (`SwarmV5FinalA1_05_UncondBaseM1M2AndM4Bridge4D`)

Combines:
- `#20 v5`'s compiled unconditional `Part6C2a.swarmW09C_exists_finalBase_m1_extra`
  (supplying `fb`, `pre`, and the 3 static `Part6A3` clearances `SwarmV5FinalM1ThreeClear fb pre`),
- `SwarmV5FinalA1_04.swarmV5FinalM2_A1_of_threeClear` (chaining unconditional
  `swarmV5FinalM2_A1_symStability_exists` — zero `NorthPoleClear`, exact `sphereLocalCoreMap4D` +
  `swarmW12FineFillRadius η_fill` — with `#69`'s compiled Step 0 + Stage 1 + Stage 2), and
- `SwarmV5FinalA1_02`'s exact 30-field and thinned 28+2 M3_A1 assemblies,

to prove **UNCONDITIONALLY** that `BASE`, `M1`, and **ALL 37 FIELDS OF `SwarmV5FinalM2_A1`** are
simultaneously inhabited for every `(η_fill, P, A)`, thereby reducing literal
`Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon` to **`SwarmV5FinalM3Hyp_A1` alone**!

## Flagship Theorems
1. `swarmV5Final_exists_m1ThreeClear : SwarmV5FinalExistsM1ThreeClearHyp` (**UNCONDITIONAL**)
2. `swarmV5Final_exists_base_m1_and_m2_A1` (**UNCONDITIONAL `BASE + M1 + M2_A1`!**)
3. `swarmV5Final_m4_A1_of_M3 : SwarmV5FinalM3Hyp_A1 → P1AWhitneyCompletionHyp_v5_canon`
4. `swarmV5Final_m4_A1_of_M3sublemmas : SwarmV5FinalM3SublemmasHyp_A1 → P1AWhitneyCompletionHyp_v5_canon`
5. `swarmV5Final_m4_A1_of_M3thinned : SwarmV5FinalM3ThinnedHyp_A1 → P1AWhitneyCompletionHyp_v5_canon`

*(Does NOT create `Accept/Swarm_P1A_Stage4_V5.lean` or `Final/Frontier_Swarm_V5.lean`, per
`CLAUDE_LEAD_MSG_07.md` §2.)*
All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section UncondBaseM1M2A1

private lemma a1_symRibBoxes_subset_univ :
    symRibBoxB ∪ symRibBoxA ⊆ swarmW09CSymRibUnivBox := by
  rintro z (⟨hn, h0, h2, _⟩ | ⟨hn, h2, h0, _⟩)
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inr ⟨by linarith, by linarith⟩⟩

/-- **UNCONDITIONAL (`swarmV5Final_exists_m1ThreeClear`)**:
Discharges `SwarmV5FinalExistsM1ThreeClearHyp` directly from `#20 v5`'s compiled
`swarmW09C_exists_finalBase_m1_extra` (zero extra hypotheses!). -/
theorem swarmV5Final_exists_m1ThreeClear : SwarmV5FinalExistsM1ThreeClearHyp := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, ⟨extra⟩⟩ := swarmW09C_exists_finalBase_m1_extra η_fill P A
  exact ⟨fb, pre, {
    M_int_avoid_neck0 := extra.M_int_avoid_neck0
    W_avoid_neck0 := extra.W_avoid_neck0
    M_par_avoid_foreign_ribBox := fun k l hkl =>
      (extra.M_par_avoid_foreign_ribBox k l hkl).mono_right
        (Set.image_mono a1_symRibBoxes_subset_univ)
  }⟩

/-- **UNCONDITIONAL `BASE + M1 + M2_A1` INHABITATION (`swarmV5Final_exists_base_m1_and_m2_A1`)**:
For EVERY `(η_fill, P, A)`, unconditionally constructs `(fb : SwarmV5FinalBase η_fill P A)`,
`(pre : SwarmV5FinalM1Pre fb)`, and literal `(m2 : SwarmV5FinalM2_A1 fb pre)` discharging all
37 fields of Amendment **A1** with ZERO remaining hypotheses! -/
theorem swarmV5Final_exists_base_m1_and_m2_A1
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
      Nonempty (SwarmV5FinalM2_A1 fb pre) := by
  obtain ⟨fb, pre, hC⟩ := swarmV5Final_exists_m1ThreeClear η_fill P A
  exact ⟨fb, pre, swarmV5FinalM2_A1_of_threeClear fb pre hC⟩

/-- **Flagship Single-Hypothesis M4 Master Closure (`swarmV5Final_m4_A1_of_M3`)**:
With `BASE`, `M1`, and ALL 37 fields of `M2_A1` discharged **UNCONDITIONALLY**, literal
`P1AWhitneyCompletionHyp_v5_canon` reduces strictly to **`SwarmV5FinalM3Hyp_A1` alone**! -/
theorem swarmV5Final_m4_A1_of_M3
    (hM3 : SwarmV5FinalM3Hyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmV5Final_m4_A1_of_threeClear_and_M3 swarmV5Final_exists_m1ThreeClear hM3

/-- Single-hypothesis reduction of `P1AWhitneyCompletionHyp_v5_canon` to exact 30-field M3_A1
sublemmas `SwarmV5FinalM3SublemmasHyp_A1` (`BASE + M1 + M2_A1` all discharged unconditionally!). -/
theorem swarmV5Final_m4_A1_of_M3sublemmas
    (hSub : SwarmV5FinalM3SublemmasHyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmV5Final_m4_A1_of_M3 (swarmV5FinalM3_A1_of_sublemmas hSub)

/-- Single-hypothesis reduction of `P1AWhitneyCompletionHyp_v5_canon` to thinned 28+2 M3_A1
sublemmas `SwarmV5FinalM3ThinnedHyp_A1` (`BASE + M1 + M2_A1` all discharged unconditionally!). -/
theorem swarmV5Final_m4_A1_of_M3thinned
    (hTh : SwarmV5FinalM3ThinnedHyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmV5Final_m4_A1_of_M3 (swarmV5FinalM3_A1_of_thinned hTh)

end UncondBaseM1M2A1

#print axioms swarmV5Final_exists_m1ThreeClear
#print axioms swarmV5Final_exists_base_m1_and_m2_A1
#print axioms swarmV5Final_m4_A1_of_M3
#print axioms swarmV5Final_m4_A1_of_M3sublemmas
#print axioms swarmV5Final_m4_A1_of_M3thinned

end Poincare4DModern.Core
