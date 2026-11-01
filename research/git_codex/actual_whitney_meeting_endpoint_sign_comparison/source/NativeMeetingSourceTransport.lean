import NativeMeetingSignTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open TransverseSphereIntersections ManifoldRelativeImmersion
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- The genuine equal-set canonical atlas transport preserves the actual represented
source derivative in both directions. No arbitrary sphere homeomorphism is used. -/
theorem equalSet_chart_derivative_pair {Y H F : Type} [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (Imodel : ModelWithCorners ℝ F H) {U V : Set Y} (h : U=V)
    [ChartedSpace H V] [IsManifold Imodel ∞ V] :
    letI := equalSetChartedSpace (H:=H) h
    letI : IsManifold Imodel ∞ U := equalSet_isManifold Imodel h
    let D := equalSetDiffeomorph Imodel h
    ∀ u : U,
      (chartTangentEquiv Imodel (D u)).toContinuousLinearMap.comp
        ((mfderiv Imodel Imodel D u).comp (chartTangentEquiv Imodel u).symm.toContinuousLinearMap)=
          ContinuousLinearMap.id ℝ F ∧
      (chartTangentEquiv Imodel u).toContinuousLinearMap.comp
        ((mfderiv Imodel Imodel D.symm (D u)).comp
          (chartTangentEquiv Imodel (D u)).symm.toContinuousLinearMap)=
          ContinuousLinearMap.id ℝ F := by
  subst V
  dsimp only
  intro u
  change ((chartTangentEquiv Imodel u).toContinuousLinearMap.comp
      ((mfderiv Imodel Imodel (id : U → U) u).comp
        (chartTangentEquiv Imodel u).symm.toContinuousLinearMap)=ContinuousLinearMap.id ℝ F) ∧
    ((chartTangentEquiv Imodel u).toContinuousLinearMap.comp
      ((mfderiv Imodel Imodel (id : U → U) u).comp
        (chartTangentEquiv Imodel u).symm.toContinuousLinearMap)=ContinuousLinearMap.id ℝ F)
  rw [mfderiv_id]
  constructor <;> apply ContinuousLinearMap.ext <;> intro z
  all_goals change (chartTangentEquiv Imodel u) ((chartTangentEquiv Imodel u).symm z)=z
  all_goals exact (chartTangentEquiv Imodel u).apply_symm_apply z

theorem cell_source_chart_derivative (u : CellBoundary 3) :
    (chartTangentEquiv 𝓘(ℝ,E2) (sourceSphere u)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) cellSphereDiffeomorph u).comp
        (chartTangentEquiv 𝓘(ℝ,E2) u).symm.toContinuousLinearMap)=ContinuousLinearMap.id ℝ E2 :=
  (equalSet_chart_derivative_pair 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere u).1

theorem cell_source_chart_inverse_derivative (u : CellBoundary 3) :
    (chartTangentEquiv 𝓘(ℝ,E2) u).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) cellSphereDiffeomorph.symm (sourceSphere u)).comp
        (chartTangentEquiv 𝓘(ℝ,E2) (sourceSphere u)).symm.toContinuousLinearMap)=
          ContinuousLinearMap.id ℝ E2 :=
  (equalSet_chart_derivative_pair 𝓘(ℝ,E2) cellBoundary3_set_eq_sphere u).2

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.equalSet_chart_derivative_pair
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.cell_source_chart_inverse_derivative
