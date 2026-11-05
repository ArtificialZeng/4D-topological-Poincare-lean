import NativeHitExchangeMain
import ActualIntersectionSignAlgebra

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

/-- Exact entire oriented GLOBAL terminal target, unchanged from the frozen Root
role raw. This is unproved until an actual supplier is constructed. -/
def nativeTubeRoleCoefficientTarget : Prop :=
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
        u*tubeIncidenceDegree O T eT (sliceMap Q S b)

#print axioms nativeTubeRoleCoefficientTarget
end Poincare4D.ActualNativeTubeRoleCoefficient
