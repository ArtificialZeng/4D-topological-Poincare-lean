import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ObligationReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CapSeamObstruction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ExactFrozenReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedGeometryResidual5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- The selected prepared-input obligation still requires geometric cancellation:
the incompatible cap/neck seam forces every excess index to be empty. -/
theorem step3_prepared_iff_controlled_geometry_empty :
    BKKPR20Step3Obligation5D_preparedNecks ↔ Step3ControlledGeometryObligation5D IsEmpty := by
  classical
  constructor
  · intro hStep3
    intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
    let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    dsimp only
    intro orient A
    obtain ⟨A', hA'⟩ := hStep3 S pkg hδ L₀ htrack orient A
    refine ⟨A', ?_⟩
    intro θ_S θ_T p hpS hpT hdiag
    obtain ⟨χ, pairX, pairY, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
    obtain ⟨r₀, hr₀, hp₀, C₀, S_sys₀, S_big₀, hφ₀, hs₀, hc₀, hbs₀, hbc₀, hfill₀, hSpin₀, hBuilder₀⟩ :=
      hχ (ControlRadius.const 1 (by norm_num))
    obtain ⟨W⟩ := hBuilder₀
    have hEmpty : IsEmpty χ := W.isEmpty_excess
    refine ⟨χ, pairX, pairY, hEmpty, ?_⟩
    intro δ_det
    obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin, _⟩ := hχ δ_det
    exact ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩
  · intro hGeom
    intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
    let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    dsimp only
    intro orient A
    obtain ⟨A', hA'⟩ := hGeom S pkg hδ L₀ htrack orient A
    refine ⟨A', ?_⟩
    intro θ_S θ_T p hpS hpT hdiag
    obtain ⟨χ, pairX, pairY, hEmpty, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
    letI : IsEmpty χ := hEmpty
    refine ⟨χ, pairX, pairY, ?_⟩
    intro δ_det
    obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩ := hχ δ_det
    obtain ⟨I⟩ := exists_preparedNeckInput_4d hr orient C hφ S_sys hs hc
      S_big hbs hbc hfill hSpin
    exact ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin,
      ⟨⟨I, emptyDoubleTubedCliffordNeckFamily5D orient C I.discCInf I.L⟩⟩⟩

theorem step3_prepared_iff_frozen :
    BKKPR20Step3Obligation5D_preparedNecks ↔ BKKPR20Step3Obligation5D :=
  step3_prepared_iff_controlled_geometry_empty.trans
    step3_frozen_iff_controlled_geometry_empty.symm

#print axioms step3_prepared_iff_controlled_geometry_empty
#print axioms step3_prepared_iff_frozen

end Poincare4DModern.Outer
