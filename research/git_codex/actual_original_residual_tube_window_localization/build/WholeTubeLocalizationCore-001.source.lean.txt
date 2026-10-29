import WindowOwnershipCore
import ExistingTubeRefinementCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalOpenWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (W : FiniteAttachingWindows D B H)
  (Tc : ExistingTubeRefinement D.capTube (capCaller D H))
  (Tg : ExistingTubeRefinement D.opposingTube (opposingCaller D H))

include W in
lemma window_cell_index_eq {i : BranchIndex cap g S C} {j : JointIndex cap g S C} {z : X}
    (hi : z∈oldWindow H i) (hj : z∈jointCells J.mixed J.capSelf J.opposingSelf j) : i.1=j := by
  by_contra hne
  exact Set.disjoint_left.mp (J.neighborhoods_disjoint hne)
    (old_window_in_neighborhood D B H W i hi) (joint_cell_in_neighborhood J j hj)

include W in
lemma cap_tube_window_owner {i : BranchIndex cap g S C} {z : X}
    (hz : z∈actualTubeImage Tc.tube) (hi : z∈oldWindow H i) : branchIsCap i=true := by
  cases hb : branchIsCap i
  · have hOld := old_window_in_owner_tube D B H W i hi
    rw [ite_eq_right (by simp [hb])] at hOld
    exact False.elim (Set.disjoint_left.mp D.tube_images_disjoint (Tc.image_old hz) hOld)
  · rfl

include W in
lemma opposing_tube_window_owner {i : BranchIndex cap g S C} {z : X}
    (hz : z∈actualTubeImage Tg.tube) (hi : z∈oldWindow H i) : branchIsCap i=false := by
  cases hb : branchIsCap i
  · rfl
  · have hOld := old_window_in_owner_tube D B H W i hi
    rw [ite_eq_left hb] at hOld
    exact False.elim (Set.disjoint_left.mp D.tube_images_disjoint hOld (Tg.image_old hz))

include W in
lemma cap_whole_tube_localized (j : JointIndex cap g S C) :
    actualTubeImage Tc.tube ∩ jointCells J.mixed J.capSelf J.opposingSelf j⊆matchingWindows H j true := by
  intro z hz
  have hCaller := actual_tube_image_in Tc.tube hz.1
  rcases hCaller.2 with hOutside|hInside
  · exact False.elim (hOutside (mem_iUnion.mpr ⟨j,hz.2⟩))
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hInside
    have hIndex := window_cell_index_eq D B H W hi hz.2
    have hOwner := cap_tube_window_owner D B H W Tc hz.1 hi
    rcases i with ⟨k,b⟩
    change k=j at hIndex
    subst k
    exact window_mem_matching D B H hOwner hi

include W in
lemma opposing_whole_tube_localized (j : JointIndex cap g S C) :
    actualTubeImage Tg.tube ∩ jointCells J.mixed J.capSelf J.opposingSelf j⊆matchingWindows H j false := by
  intro z hz
  have hCaller := actual_tube_image_in Tg.tube hz.1
  rcases hCaller.2 with hOutside|hInside
  · exact False.elim (hOutside (mem_iUnion.mpr ⟨j,hz.2⟩))
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hInside
    have hIndex := window_cell_index_eq D B H W hi hz.2
    have hOwner := opposing_tube_window_owner D B H W Tg hz.1 hi
    rcases i with ⟨k,b⟩
    change k=j at hIndex
    subst k
    exact window_mem_matching D B H hOwner hi

lemma refined_tube_images_disjoint : Disjoint (actualTubeImage Tc.tube) (actualTubeImage Tg.tube) :=
  D.tube_images_disjoint.mono Tc.image_old Tg.image_old

end Poincare4D.ActualOriginalTubeWindows
