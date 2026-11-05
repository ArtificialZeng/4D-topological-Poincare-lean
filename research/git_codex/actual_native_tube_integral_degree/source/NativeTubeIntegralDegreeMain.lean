import NativeTubeIntegralDegreeCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeIntegralDegree
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart ActualWhitneyMeetingEndpointSignComparison
open ActualOriginalNormalTubeCollapse ActualOriginalHomologicalIncidence
open ActualSphereHomologyOutwardComparison
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Complete exact ordinary canonical class/genuine reduced degree dictionary. -/
theorem actual_canonical_integral_sphere_degree : canonicalIntegralSphereDegreeTarget :=
  canonicalIntegralSphereDegreeTarget_holds

/-- Actual whole native collapse after SAME f, with ANY genuine target homeo. -/
theorem actual_native_tube_integral_degree : nativeTubeIntegralDegreeTarget :=
  nativeTubeIntegralDegreeTarget_holds

/-- Literal physical formula, retaining the exact source and whole collapse. -/
theorem tubeReadToTarget_value
    {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    [TopologicalSpace Y] {s : ℝ}
    (Q : Opens X) (d : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (eY : OnePoint (NormalBall s)≃ₜY) (f : C(CleanSphereArcs.SphereTwo,X))
    (z : CleanSphereArcs.SphereTwo) :
    tubeReadToTarget Q d eY f z=eY (normalTubeCollapse Q d (f z)) := rfl

#print axioms actual_canonical_integral_sphere_degree
#print axioms actual_native_tube_integral_degree
#print axioms tubeReadToTarget_value

theorem actual_canonical_integral_sphere_degree_literal :
∀h : C(CleanSphereArcs.SphereTwo,CleanSphereArcs.SphereTwo),
    integralSingularHomologyMap 2 h integralCanonicalSphereClass=
      euclideanSphereDegree h • integralCanonicalSphereClass ∧
    (integralSingularHomologyMap 2 h integralCanonicalSphereClass=0 ↔
      euclideanSphereDegree h=0) := actual_canonical_integral_sphere_degree

#print axioms actual_canonical_integral_sphere_degree_literal

theorem actual_native_tube_integral_degree_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X)
    (d : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s)≃ₜCleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)),
    integralSingularHomologyMap 2 (collapsedSphereMap Q d e f) integralCanonicalSphereClass=
      tubeIncidenceDegree Q d e f • integralCanonicalSphereClass ∧
    ∀ (Y : Type) [TopologicalSpace Y] (eY : OnePoint (NormalBall s)≃ₜY),
      (integralSingularHomologyMap 2 (tubeReadToTarget Q d eY f) integralCanonicalSphereClass=0 ↔
        tubeIncidenceDegree Q d e f=0) := actual_native_tube_integral_degree

#print axioms actual_native_tube_integral_degree_literal

end Poincare4D.ActualNativeTubeIntegralDegree
