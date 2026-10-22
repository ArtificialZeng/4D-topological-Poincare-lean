import RoundExitGermCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff Classical unitInterval
namespace Poincare4D.ActualRoundExitGerm
open WholeWhitneyCollar ActualCollarImmersionBridge ActualRoundLensSource
open CoreReembedding.CleanDiskExitArc

/-- Genuine zero-neighborhood for the stated explicit circle clock. -/
theorem lower_exit_interval_eventually : ∀ᶠ u : ℝ in 𝓝 0, |u| < Real.pi/4 := by
  have h : ball (0 : ℝ) (Real.pi/4) ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [h] with u hu
  simpa only [mem_ball, Real.dist_eq, sub_zero] using hu

/-- The original disk source formula and original lower-edge equality give
actual values for every clock parameter in the fixed explicit neighborhood. -/
theorem lower_exit_composition_value
    {X : Type*} (α : ℂ → Plane) (β : ℂ → X) (a : ℝ → X)
    (hα : EqOn α roundLensFormula (closedBall (0 : ℂ) 1))
    (hleft : ∀ t : unitInterval, β (planeCoordinates.symm (WholeWhitneyCollar.diam t)) = a t)
    {u : ℝ} (hu : |u| < Real.pi/4) :
    (β ∘ planeCoordinates.symm ∘ α) (boundaryCurve (-Complex.I) u) = a (lowerExitTime u) := by
  have hmem : boundaryCurve (-Complex.I) u ∈ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall (lower_boundary_sphere u)
  have ht := lower_exit_time_mem hu
  change β (planeCoordinates.symm (α (boundaryCurve (-Complex.I) u))) = _
  rw [hα hmem, round_formula_lower_boundary hu]
  exact hleft ⟨lowerExitTime u, ht.1.le, ht.2.le⟩

/-- Exact orientation of the boundary germ required by ExitData.boundary.
No ExitData, successful ambient chart or boundary-germ premise is supplied. -/
theorem lower_exit_composition_germ
    {X : Type*} (α : ℂ → Plane) (β : ℂ → X) (a : ℝ → X)
    (hα : EqOn α roundLensFormula (closedBall (0 : ℂ) 1))
    (hleft : ∀ t : unitInterval, β (planeCoordinates.symm (WholeWhitneyCollar.diam t)) = a t) :
    ∀ᶠ u : ℝ in 𝓝 0,
      (fun z : ℂ => a (lowerExitTime z.re)) (u : ℂ) =
        (β ∘ planeCoordinates.symm ∘ α) (boundaryCurve (-Complex.I) u) := by
  filter_upwards [lower_exit_interval_eventually] with u hu
  simpa only [Complex.ofReal_re] using (lower_exit_composition_value α β a hα hleft hu).symm

theorem roundExitCompositionTarget_holds : roundExitCompositionTarget := by
  intro X α β a hα hleft
  exact ⟨fun _ hu => lower_exit_composition_value α β a hα hleft hu,
    lower_exit_composition_germ α β a hα hleft⟩

end Poincare4D.ActualRoundExitGerm
#print axioms Poincare4D.ActualRoundExitGerm.roundExitCompositionTarget_holds
