import NativeTubeRoleCoefficientCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualIntersectionSign
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- One actual unit before all normal values for the two complete native
oriented four-level sphere tubes. -/
theorem actual_native_tube_role_coefficient : nativeTubeRoleCoefficientTarget :=
  nativeTubeRoleCoefficientTarget_holds

/-- Complete literal expansion of the frozen full global raw. -/
theorem actual_native_tube_role_coefficient_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (_hr : 0<r) (_hs : 0<s)
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo)
    (eS : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo),
    ∃u : ℤ,(u=1 ∨ u= -1) ∧ ∀a : NormalBall r,∀b : NormalBall s,
      tubeIncidenceDegree Q S eS (sliceMap O T a)=
        u*tubeIncidenceDegree O T eT (sliceMap Q S b) := actual_native_tube_role_coefficient

/-- Exact original Root global target, with no additional successful input. -/
theorem actual_native_tube_role_symmetry :
    Poincare4D.ActualNativeTubeRoleSymmetry.nativeTubeRoleSymmetryTarget :=
  actual_native_tube_role_coefficient

/-- Actual supplier of the smaller geometric raw used internally. -/
theorem actual_native_tube_fixed_normal_orientation : nativeTubeFixedNormalOrientationTarget :=
  actual_native_fixed_normal_orientation

/-- Complete literal expansion of the discharged fixed-normal geometric raw. -/
theorem actual_native_tube_fixed_normal_orientation_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (s : ℝ) (_hs : 0 < s) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (b : NormalBall s),
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      ∀ v : CellBoundary 3, nativeTubeOutwardCorrection oX Q S b v = δ := actual_native_tube_fixed_normal_orientation

#print axioms actual_native_tube_role_coefficient
#print axioms actual_native_tube_role_coefficient_literal
#print axioms actual_native_tube_role_symmetry
#print axioms actual_native_tube_fixed_normal_orientation
#print axioms actual_native_tube_fixed_normal_orientation_literal
end Poincare4D.ActualNativeTubeRoleCoefficient
