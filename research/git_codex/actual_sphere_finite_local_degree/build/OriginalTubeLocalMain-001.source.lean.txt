import OriginalTubeLocalCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualSphereFiniteLocalDegree
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualOriginalNormalTubeCollapse
open ActualOriginalHomologicalIncidence ActualWhitneyMeetingEndpointSignComparison

theorem actual_original_tube_finite_local_degree : originalTubeFiniteLocalDegreeTarget :=
  originalTubeFiniteLocalDegreeTarget_holds

theorem actual_original_tube_finite_local_degree_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ Sphere) (f : C(Sphere,X)) (b : NormalBall s)
    (hf : {z | f z∈range (sliceMap Q S b)}.Finite),
    (∀ p : {z | f z∈range (sliceMap Q S b)},
      ((tubeSphereFibreEquiv Q S e f b).symm p).val=p.val) ∧
    tubeIncidenceDegree Q S e f=
      ∑ᶠ p : {z | f z∈range (sliceMap Q S b)},actualTubeSourceIndex Q S e f b hf p
 := actual_original_tube_finite_local_degree

end Poincare4D.ActualSphereFiniteLocalDegree
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.actual_original_tube_finite_local_degree
