import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05_Assemble
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05J_FourLevelToLeveled
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #6 Final Seal — Unconditional Proof of Frozen `W2PreparedLeveledTrade5D` (`05J_FinalAssemble`)

Combines:
1. `w2_swarm_adapted_belt_birth_twist_5d` (`05_Assemble`): simultaneous adapted source, disjoint
   belt-circle families, centered regular middle strip, simultaneous `(2, 3)` births, and scheduled
   collar twists.
2. `w2_swarm_05j_four_level_cancel_5d` (`05J_PreCancelEqualize`): pre-cancellation invariant-tube
   equalization of surviving forward-born index-3 criticals to exact height `2.46` and surviving
   reverse-born index-2 criticals to exact height `2.54`, followed by both directed `04B`
   cancellations, producing `W2SwarmFourLevelSurvivors5D T`.
3. `w2_swarm_05j_level_four_level_5d` (`05J_FourLevelToLeveled`): 3-color codimension-2 separating
   perturbations (`SwarmEscape_Codim2Sep5D`) and simultaneous equi-height invariant-tube shifts
   (`SwarmTrade02B_HeightShift5D`) leveling all survivors to exact heights `2` and `3`.
4. `w2_swarm_finalize_leveled_survivors_5d` (`05I_SurvivorLeveling`): interior extension and
   vertical collar restoration (`05A_InteriorAssembly` + `05B_CollarFinalize`).

Proves frozen `Poincare4DModern.Outer.W2PreparedLeveledTrade5D` 100% unconditionally with only the
three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold

/-- **Unconditional Proof of Frozen `W2PreparedLeveledTrade5D` (Frontier #6 / Step 1B / Layer 3)**. -/
theorem w2_swarm_05j_prepared_leveled_trade_5d : W2PreparedLeveledTrade5D := by
  intro P _ _ _ _ _ _ U hU D eU δ S C hδ hNo05 _hCap hEnd hSame
  obtain ⟨T, C', hW, hr, hF, hIdx, hcharts, dataLo, dataHi, strip, hout⟩ :=
    w2_swarm_adapted_belt_birth_twist_5d S C hδ hNo05 hEnd hSame
  have hSame' : W2SameLevel T.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p at hp
    change T.F_self p.1 = ((T.critIdx p).1 : ℝ)
    rw [hF] at hp
    rw [hF, hIdx]
    exact hSame p hp
  have hNo05' : W2No05 T.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (T.F_self ∘ Subtype.val) p at hp
    change (T.critIdx p).1 ≠ 0 ∧ (T.critIdx p).1 ≠ 5
    rw [hF] at hp
    rw [hIdx]
    exact hNo05 p hp
  obtain ⟨hzero, hzeroR⟩ := w2_swarm_adapted_chart_zero_5d T hcharts
  obtain ⟨F4⟩ := w2_swarm_05j_four_level_cancel_5d T hSame' hNo05' hcharts hzero hzeroR strip
    dataLo dataHi hout
  obtain ⟨B, hExact⟩ := w2_swarm_05j_level_four_level_5d T F4
  obtain ⟨V, CV, hWV, hrV, hPureV, hSameV, hVertV⟩ :=
    w2_swarm_finalize_leveled_survivors_5d T C' B hExact
  exact ⟨V, CV, hWV.trans hW, hrV.trans hr, hPureV, hSameV, hVertV⟩

#print axioms w2_swarm_05j_prepared_leveled_trade_5d

end Poincare4DModern.Outer
