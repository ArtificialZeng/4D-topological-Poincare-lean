import NativeChartMotionJet

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inactive-chart case is included: a zero coordinate motion is the
identity even outside that chart. This is needed for a subordinate finite
partition; it does not require every chart to contain every disk point. -/
theorem supported_chart_motion_first_jet
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞) (f : E → X)
    (hf : MDifferentiableAt 𝓘(ℝ,E) JFour f 0) (T : E →L[ℝ] Ambient)
    (hs : f 0 ∉ e.source → T = 0) :
    HasMFDerivAt 𝓘(ℝ,E) JFour
      (e.patchMap f (fun p => e (f p) + T p)) 0
      ((show E →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv 𝓘(ℝ,E) JFour f 0) +
        (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv ICoord JFour e.symm (e (f 0))).comp T) := by
  by_cases h : f 0 ∈ e.source
  · exact native_chart_motion_first_jet e f hf h T
  · have hT := hs h
    have heq : e.patchMap f (fun p => e (f p) + T p) = f := by
      funext p
      apply e.patchMap_eq_self
      simp only [hT, ContinuousLinearMap.zero_apply, add_zero]
    rw [heq, hT, ContinuousLinearMap.comp_zero, add_zero]
    exact hf.hasMFDerivAt

end Poincare4D.ActualImmersedNormalThickening
