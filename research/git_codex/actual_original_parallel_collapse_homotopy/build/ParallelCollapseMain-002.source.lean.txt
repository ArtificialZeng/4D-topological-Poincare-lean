import ParallelCollapseCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalParallelCollapseHomotopy
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualOriginalNormalTubeCollapse ActualWhitneyMeetingEndpointSignComparison

theorem actual_parallel_collapse_homotopy : parallelCollapseHomotopyTarget :=
  parallelCollapseHomotopyTarget_holds

theorem actual_parallel_collapse_homotopy_literal :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)
    (v₀ v₁ : NormalBall r),
    Continuous (nativeTubeFamily O T) ∧
    Continuous (fun p : unitInterval × CleanSphereArcs.SphereTwo =>
      nativeTubeFamily O T (normalInterpolate v₀ v₁ p.1,p.2)) ∧
    ∃ H : (nativeTubeSphere O T v₀).Homotopy (nativeTubeSphere O T v₁),
      (∀ p,H p=nativeTubeFamily O T (normalInterpolate v₀ v₁ p.1,p.2)) ∧
      ∃ K : (collapsedSphereMap Q S e (nativeTubeSphere O T v₀)).Homotopy
        (collapsedSphereMap Q S e (nativeTubeSphere O T v₁)),
        (∀ p,K p=e (normalTubeCollapse Q S (H p))) ∧
        ∀ (t : unitInterval) (b : NormalBall s),
          {z | K (t,z)=e (b : OnePoint (NormalBall s))}=
            {z | nativeTubeSphere O T (normalInterpolate v₀ v₁ t) z∈range (sliceMap Q S b)} ∧
          range (nativeTubeSphere O T (normalInterpolate v₀ v₁ t)) ∩ range (sliceMap Q S b)=
            nativeTubeSphere O T (normalInterpolate v₀ v₁ t) ''
              {z | K (t,z)=e (b : OnePoint (NormalBall s))}
 := actual_parallel_collapse_homotopy

end Poincare4D.ActualOriginalParallelCollapseHomotopy
#print axioms Poincare4D.ActualOriginalParallelCollapseHomotopy.actual_parallel_collapse_homotopy
