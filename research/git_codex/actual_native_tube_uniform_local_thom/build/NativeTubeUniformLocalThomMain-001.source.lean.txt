import NativeTubeUniformLocalThomCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeTubeUniformLocalThom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
open ActualNativeTubeRoleCoefficient ActualSphereChartLocalIndex
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem actual_fixed_sphere_chart_generator : fixedSphereChartGeneratorTarget :=
  fixedSphereChartGeneratorTarget_holds

theorem actual_fixed_sphere_chart_generator_literal :
  ∀ (c : OpenPartialHomeomorph Sphere E),
    IsLocallyConstant (fun p : c.source => sphereChartFactor c p.val p.property) :=
  actual_fixed_sphere_chart_generator

theorem actual_native_tube_uniform_local_thom : nativeTubeRoleThomTarget :=
  nativeTubeRoleThomTarget_holds

theorem actual_native_tube_uniform_local_thom_literal :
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
          u * actualTubeSourceIndex O T eT (sliceMap Q S b) a hg q :=
  actual_native_tube_uniform_local_thom

#print axioms actual_fixed_sphere_chart_generator
#print axioms actual_fixed_sphere_chart_generator_literal
#print axioms actual_native_tube_uniform_local_thom
#print axioms actual_native_tube_uniform_local_thom_literal
end Poincare4D.ActualNativeTubeUniformLocalThom
