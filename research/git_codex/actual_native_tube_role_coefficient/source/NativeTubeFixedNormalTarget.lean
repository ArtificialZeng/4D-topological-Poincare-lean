import NativeTubeOrientationTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualWhitneyMeetingEndpointSignComparison
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The smaller sufficient geometric leaf: for EACH actual fixed normal
value, the correction is constant over the complete source sphere. This is
not a successful sign premise of the full global raw, which remains unchanged. -/
def nativeTubeFixedNormalOrientationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (s : ℝ) (_hs : 0 < s) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s),
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      ∀ v : CellBoundary 3, nativeTubeOutwardCorrection oX Q S b v = δ

#print axioms nativeTubeFixedNormalOrientationTarget
end Poincare4D.ActualNativeTubeRoleCoefficient
