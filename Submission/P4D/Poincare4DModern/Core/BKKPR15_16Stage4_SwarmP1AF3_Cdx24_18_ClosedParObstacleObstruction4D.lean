import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_17_NormalFaceExactBridge4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Deleting the Whitney core from a full parallel torus is not sufficient to produce
an admissible closed obstacle: the deleted puncture center is still a limit of the remainder.
This concerns genuine full-torus points at fixed allowed positive parameters. -/
theorem cdx24_closed_whitney_clear_Z_cannot_cover_parTorus_minus_whitney
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ)
    (Z : Set M) (hZcl : IsClosed Z) (hZ : Disjoint (Set.range (Qv.Q.S.whitney l).core) Z)
    (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    ¬ (((SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D) \ Set.range (Qv.Q.S.whitney l).core ⊆ Z) := by
  intro hsub
  let hα16 := extra05_abs_le_16_of_le hα0 hα
  let hρ32 := extra05_rho_le_32_of_le hα hρ
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn hα16 hρ0 hρ32
  let z : ℝ → Euc4 := fun t => torusThickMap (rotAngle2D t torusBaseE0) torusBaseE0 0
  have hzfull (t : ℝ) : z t ∈ swarmFullThickTorus4D :=
    ⟨rotAngle2D t torusBaseE0, torusBaseE0, 0,
      by rw [norm_rotAngle2D, norm_torusBaseE0], norm_torusBaseE0, by simp, rfl⟩
  have hrot : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    simp only [rotAngle2D_torusBaseE0]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hzc : Continuous z := by
    have heq : z = fun t : ℝ => euc2ProdToEuc4 (rotAngle2D t torusBaseE0, torusBaseE0) := by
      funext t
      simp [z, torusThickMap]
    rw [heq]
    exact euc2ProdToEuc4CLM.continuous.comp (hrot.prodMk continuous_const)
  have hTc : Continuous (T.torusMap ∘ z) := by
    rw [← continuousOn_univ]
    exact T.htor_cd.continuousOn.comp hzc.continuousOn fun t _ => T.htor_dom_full (hzfull t)
  have hzcW : T.torusMap (z 0) ∈ Set.range (Qv.Q.S.whitney l).core := by
    have hsh := s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ
      (show swarmParTorusMap sgn α ρ (z 0) ∈ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D from
        ⟨z 0, hzfull 0, rfl⟩)
    have hq : swarmParTorusMap sgn α ρ (z 0) ∈ DiffTop.ModelWhitneyQuarter := by
      simp only [z, rotAngle2D_zero]
      exact (swarmParTorusMap_mem_whitneyQuarter_iff sgn hα16 hρ0 hρ32 norm_torusBaseE0 norm_torusBaseE0
        (show ‖(0 : Euc 2)‖ ≤ 1 by simp)).2 ⟨rfl, rfl⟩
    rw [T.torusMap_eq]
    exact v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift l hsh.1 hq
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, T.torusMap (z t) ∈ Z := by
    intro t ht
    apply hsub
    refine ⟨⟨z t, hzfull t, rfl⟩, ?_⟩
    intro hW
    have hBP := T.subset_body_union_puncture ⟨z t, hzfull t, rfl⟩
    obtain ⟨w, ⟨hwQ, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model l ⟨hW, hBP⟩
    rw [T.torusMap_eq] at hwEq
    have hz4 : swarmParTorusMap sgn α ρ (z t) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmParTorusMap_mem_ball2 sgn hα16 hρ0 hρ32 (hzfull t)))
    have hww := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn
      (Qv.Q.cornerChart l).scale_four.le hw4 hz4 hwEq
    have hzt : z t = torusThickMap (rotAngle2D t torusBaseE0) torusBaseE0 0 := rfl
    rw [hww, hzt] at hwQ
    have hθ : ‖rotAngle2D t torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have heq := ((swarmParTorusMap_mem_whitneyQuarter_iff sgn hα16 hρ0 hρ32
      hθ norm_torusBaseE0 (show ‖(0 : Euc 2)‖ ≤ 1 by simp)).1 hwQ).1
    rw [rotAngle2D_torusBaseE0] at heq
    have hc := congrArg (fun a : Euc 2 => a 1) heq
    simp [torusBaseE0] at hc
    exact (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.two_le_pi])).ne' hc
  have hpre : IsClosed ((T.torusMap ∘ z) ⁻¹' Z) := hZcl.preimage hTc
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  have h0Z := closure_minimal (show Set.Ioo (0 : ℝ) 1 ⊆ (T.torusMap ∘ z) ⁻¹' Z from hpos) hpre h0
  exact Set.disjoint_left.mp hZ hzcW h0Z

end
#print axioms cdx24_closed_whitney_clear_Z_cannot_cover_parTorus_minus_whitney
end Poincare4DModern.Core
