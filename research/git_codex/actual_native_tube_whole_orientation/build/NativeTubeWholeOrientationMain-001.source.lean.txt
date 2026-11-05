import NativeTubeWholeOrientationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Module TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeWholeOrientation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ManifoldRelativeImmersion ActualSmoothMorseNormalProducts ActualWhitneyMeetingEndpointSignComparison
open ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
open TransverseSphereIntersections ActualNativeTubeRoleCoefficient
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Actual supplier of the PREVIOUS exact frozen whole-source correction
raw. This chooses ONE unit before every normal value and source point. -/
theorem actual_native_tube_whole_orientation : nativeTubeOutwardOrientationTarget :=
  nativeTubeOutwardOrientationTarget_holds

/-- Entire previous frozen raw with every geometric input/quantifier retained. -/
theorem actual_native_tube_whole_orientation_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (s : ℝ) (_hs : 0 < s) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q),
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      ∀ (b : NormalBall s) (v : CellBoundary 3), nativeTubeOutwardCorrection oX Q S b v = δ := actual_native_tube_whole_orientation

#print axioms actual_native_tube_whole_orientation
#print axioms actual_native_tube_whole_orientation_literal
end Poincare4D.ActualNativeTubeWholeOrientation
