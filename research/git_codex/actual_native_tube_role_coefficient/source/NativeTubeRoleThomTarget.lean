import NativeTubeRoleCoefficientTarget
import OriginalTubeLocalMain
import SphereOutwardConventionMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The missing geometric local Thom exchange, at the same physical meeting.
The finite sets are the complete source hit sets, and complementarity is the
actual native derivative predicate. One unit is selected before all normal
parameters, finite witnesses and hit points. No successful local-degree,
orientation-compatibility, role coefficient or global count is an input. -/
def nativeTubeRoleThomTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (_oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (_hr : 0 < r) (_hs : 0 < s)
    (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (eT : OnePoint (NormalBall r) ≃ₜ CleanSphereArcs.SphereTwo)
    (eS : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo),
    ∃ u : ℤ, (u = 1 ∨ u = -1) ∧
      ∀ (a : NormalBall r) (b : NormalBall s)
        (hf : (nativeHits O T Q S a b).Finite)
        (hg : (nativeHits Q S O T b a).Finite)
        (_htrans : ∀ z w (h : normalSlice O T a z = normalSlice Q S b w),
          MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) z w h)
        (p : nativeHits O T Q S a b) (q : nativeHits Q S O T b a)
        (_hphysical : sliceMap O T a p.val = sliceMap Q S b q.val),
        actualTubeSourceIndex Q S eS (sliceMap O T a) b hf p =
          u * actualTubeSourceIndex O T eT (sliceMap Q S b) a hg q

#print axioms nativeTubeRoleThomTarget
end Poincare4D.ActualNativeTubeRoleCoefficient
