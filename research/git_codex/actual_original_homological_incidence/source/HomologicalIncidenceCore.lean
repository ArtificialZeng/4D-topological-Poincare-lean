import SphereIncidenceGeometry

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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] {s : ℝ}
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (e : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)

/-- The coefficient is the genuine action on the actual integral top homology generator. -/
theorem tube_incidence_generator (f : C(CleanSphereArcs.SphereTwo,X)) :
    reducedSingularHomologyMap (ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (collapsedSphereMap Q S e f)) 2 (euclideanSphereTopGenerator 2)=
      tubeIncidenceDegree Q S e f • euclideanSphereTopGenerator 2 :=
  euclideanSphereDegree_generator (collapsedSphereMap Q S e f)

/-- ACTUAL geometric disjointness makes the genuine sphere map omit the actual finite target value. -/
theorem tube_incidence_zero_of_disjoint (f : C(CleanSphereArcs.SphereTwo,X)) (b : NormalBall s)
    (hd : Disjoint (range f) (range (sliceMap Q S b))) : tubeIncidenceDegree Q S e f=0 := by
  apply sphere_degree_zero_of_avoids (collapsedSphereMap Q S e f) (e (b : OnePoint (NormalBall s)))
  intro z hz
  have hm : z∈collapsedSphereMap Q S e f ⁻¹' {e (b : OnePoint (NormalBall s))} := hz
  rw [collapsedSphereMap_fibre] at hm
  exact Set.disjoint_left.mp hd ⟨z,rfl⟩ hm

/-- Nonzero intrinsic coefficient forces a real original-sheet intersection for EVERY normal value. -/
theorem tube_incidence_ne_zero_meets (f : C(CleanSphereArcs.SphereTwo,X))
    (hf : tubeIncidenceDegree Q S e f≠0) (b : NormalBall s) :
    ∃ z,f z∈range (sliceMap Q S b) := by
  obtain ⟨z,hz⟩ := sphere_surjective_of_degree_ne_zero (collapsedSphereMap Q S e f) hf
    (e (b : OnePoint (NormalBall s)))
  refine ⟨z,?_⟩
  have hm : z∈collapsedSphereMap Q S e f ⁻¹' {e (b : OnePoint (NormalBall s))} := hz
  rwa [collapsedSphereMap_fibre] at hm

/-- Changing the target homeomorphism is an actual postcomposition of the SAME geometric map. -/
theorem collapsed_map_target_change
    (e' : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)) :
    collapsedSphereMap Q S e' f=
      (sphereTargetChange e e').toHomotopyEquiv.toFun.comp (collapsedSphereMap Q S e f) := by
  apply ContinuousMap.ext
  intro z
  change e' (normalTubeCollapse Q S (f z))=
    e' (e.symm (e (normalTubeCollapse Q S (f z))))
  rw [e.symm_apply_apply]

theorem tube_incidence_target_factor
    (e' : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo)
    (f : C(CleanSphereArcs.SphereTwo,X)) :
    tubeIncidenceDegree Q S e' f=
      euclideanSphereDegree (sphereTargetChange e e').toHomotopyEquiv.toFun*tubeIncidenceDegree Q S e f := by
  unfold tubeIncidenceDegree
  rw [collapsed_map_target_change Q S e e' f,euclideanSphereDegree_comp]

/-- One genuine unit BEFORE ALL original spheres, so no favorable sphere target can force zero. -/
theorem tube_incidence_coordinate_independence
    (e' : OnePoint (NormalBall s) ≃ₜ CleanSphereArcs.SphereTwo) :
    ∃ u : ℤ,(u=1 ∨ u = -1) ∧
      (∀ f : C(CleanSphereArcs.SphereTwo,X),
        tubeIncidenceDegree Q S e' f=u*tubeIncidenceDegree Q S e f) ∧
      ∀ f : C(CleanSphereArcs.SphereTwo,X),
        tubeIncidenceDegree Q S e' f=0 ↔ tubeIncidenceDegree Q S e f=0 := by
  let u := euclideanSphereDegree (sphereTargetChange e e').toHomotopyEquiv.toFun
  have hu : u=1 ∨ u = -1 := sphereTargetChange_degree_unit e e'
  refine ⟨u,hu,tube_incidence_target_factor Q S e e',?_⟩
  intro f
  rw [tube_incidence_target_factor Q S e e' f]
  change u*tubeIncidenceDegree Q S e f=0 ↔ tubeIncidenceDegree Q S e f=0
  rcases hu with h|h <;> rw [h] <;> simp

/-- Actual parallel replacement preserves the intrinsic homological integer. -/
theorem tube_incidence_parallel [IsManifold JFour ∞ X]
    {r : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (v₀ v₁ : NormalBall r) :
    tubeIncidenceDegree Q S e (nativeTubeSphere O T v₀)=
      tubeIncidenceDegree Q S e (nativeTubeSphere O T v₁) := by
  obtain ⟨_,_,_,_,K,_,_⟩ := parallelCollapseHomotopyTarget_holds X r s O T Q S e v₀ v₁
  exact euclideanSphereDegree_eq_of_homotopy K

theorem homologicalIncidenceTarget_holds : homologicalIncidenceTarget := by
  intro X _ _ _ _ s Q S e
  refine ⟨?_,tube_incidence_coordinate_independence Q S e,?_⟩
  · intro f
    exact ⟨tube_incidence_generator Q S e f,tube_incidence_zero_of_disjoint Q S e f,
      tube_incidence_ne_zero_meets Q S e f⟩
  · intro r O T v₀ v₁
    exact tube_incidence_parallel Q S e O T v₀ v₁

end Poincare4D.ActualOriginalHomologicalIncidence
#print axioms Poincare4D.ActualOriginalHomologicalIncidence.homologicalIncidenceTarget_holds
