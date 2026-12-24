import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ObligationReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FrozenNeckConsequence5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- The frozen obligation is exactly the controlled geometry obligation in the
geometrically cancelled (empty excess-pair) case. Its universal neck clause
cannot support any nonempty excess-pair family, by singular normal
reparametrization. This does not assert geometric cancellation itself. -/
theorem step3_frozen_iff_controlled_geometry_empty :
    BKKPR20Step3Obligation5D ↔ Step3ControlledGeometryObligation5D IsEmpty := by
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
    have hEmpty : IsEmpty χ := frozenNeckBuilder_forces_empty_4d hr₀ hp₀ orient
      (fun x => ⟨⟨θ_T x, hpT x⟩, ⟨θ_S x, hpS x⟩⟩)
      C₀ hφ₀ S_sys₀ hs₀ hc₀ S_big₀ hbs₀ hbc₀ hfill₀ hSpin₀ hBuilder₀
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
    refine ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin, ⟨?_⟩⟩
    intro discCInf L _ _ _ _ _ _ _
    exact emptyDoubleTubedCliffordNeckFamily5D orient C discCInf L

#print axioms step3_frozen_iff_controlled_geometry_empty

end Poincare4DModern.Outer
