import NativeTubeRoleReadZeroCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleReadZero
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ActualSphereHomologyOutwardComparison
open ActualNativeTubeIntegralDegree
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual internally chosen compactification and one role unit before
all normals, retaining arbitrary-target ordinary read-class zero equivalence. -/
theorem actual_native_tube_role_read_zero : nativeTubeRoleReadZeroTarget :=
  nativeTubeRoleReadZeroTarget_holds

/-- Entire frozen raw, with all geometry and quantifiers retained. -/
theorem actual_native_tube_role_read_zero_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (hr : 0<r) (_hs : 0<s)
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (eS : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo),
    ∃ eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo,
      eT = normalDiskOnePointSphere r hr ∧
      ∃ u : ℤ, (u=1 ∨ u= -1) ∧
        (∀ a : NormalBall r, ∀ b : NormalBall s,
          tubeIncidenceDegree Q S eS (sliceMap O T a)=
            u*tubeIncidenceDegree O T eT (sliceMap Q S b)) ∧
        ∀ (Y : Type) [TopologicalSpace Y]
          (eY : OnePoint (NormalBall r) ≃ₜ Y)
          (a : NormalBall r) (b : NormalBall s),
          (integralSingularHomologyMap 2
              (tubeReadToTarget O T eY (sliceMap Q S b)) integralCanonicalSphereClass=0 ↔
            tubeIncidenceDegree Q S eS (sliceMap O T a)=0) := actual_native_tube_role_read_zero

#print axioms actual_native_tube_role_read_zero
#print axioms actual_native_tube_role_read_zero_literal
end Poincare4D.ActualNativeTubeRoleReadZero
