import HomologicalIncidenceCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalHomologicalIncidence
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualOriginalNormalTubeCollapse ActualOriginalParallelCollapseHomotopy
open ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.LocalDegree DifferentialGeometry.Homology

theorem actual_homological_incidence : homologicalIncidenceTarget := homologicalIncidenceTarget_holds

theorem actual_homological_incidence_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (s : ℝ) (Q : Opens X)
    (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo),
    (∀ f : C(CleanSphereArcs.SphereTwo,X),
      reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
          (TopCat.ofHom (collapsedSphereMap Q S e f)) 2 (euclideanSphereTopGenerator 2)=
        tubeIncidenceDegree Q S e f • euclideanSphereTopGenerator 2 ∧
      (∀ b : NormalBall s,Disjoint (range f) (range (sliceMap Q S b)) →
        tubeIncidenceDegree Q S e f=0) ∧
      (tubeIncidenceDegree Q S e f≠0 →
        ∀ b : NormalBall s,∃ z,f z∈range (sliceMap Q S b))) ∧
    (∀ e' : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo,
      ∃ u : ℤ,(u=1 ∨ u = -1) ∧
        (∀ f : C(CleanSphereArcs.SphereTwo,X),
          tubeIncidenceDegree Q S e' f=u*tubeIncidenceDegree Q S e f) ∧
        ∀ f : C(CleanSphereArcs.SphereTwo,X),
          tubeIncidenceDegree Q S e' f=0 ↔ tubeIncidenceDegree Q S e f=0) ∧
    ∀ (r : ℝ) (O : Opens X)
      (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
      (v₀ v₁ : NormalBall r),
      tubeIncidenceDegree Q S e (nativeTubeSphere O T v₀)=
        tubeIncidenceDegree Q S e (nativeTubeSphere O T v₁)
 := actual_homological_incidence

end Poincare4D.ActualOriginalHomologicalIncidence
#print axioms Poincare4D.ActualOriginalHomologicalIncidence.actual_homological_incidence
