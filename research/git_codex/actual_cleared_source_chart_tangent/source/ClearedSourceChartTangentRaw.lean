import ClearedSourceChartSmoothRegion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualClearedSourceChartTangent
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality
open ManifoldRelativeImmersion ActualNativeStartData ActualNativeRoundPositionProducer
open ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Literal original source-chart germ telescope. -/
theorem actual_cleared_source_chart_tangent :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O) (a : NormalBall r)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (cleared : C(CellBoundary 3,X)) (z : ℂ),
    z ∈ c.target →
    cleared =ᶠ[𝓝 (c.symm z)] originalSphereMap O T a →
    ContMDiffAt IPlane JFour ∞ (cleared ∘ c.symm) z ∧
    Injective (mfderiv IPlane JFour (cleared ∘ c.symm) z) ∧
    (mfderiv IPlane JFour (cleared ∘ c.symm) z).range =
      originalSheetTangent O T a (c.symm z) :=
  clearedSourceChartTangentTarget_holds

#print axioms actual_cleared_source_chart_tangent
#print axioms exists_open_smooth_source_germ_region
end Poincare4D.ActualClearedSourceChartTangent
