import SupportedOverlapRoomCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSupportedOverlap
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualSupportedTubeCallerRefinement
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube
    (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube
    (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i, OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (epsBound etaBound : BranchIndex cap g S C → ℝ)
  (M : SupportedEndpointMatchingWindows D B H Q P RC RO E epsBound etaBound)

/-- Reuse actual old neighborhood/source-family separation for the NEW physical
images, without falsely treating them as old unchanged-H SubcoreTubes. -/
lemma caller_old_image_matching (tag : Bool) (j : JointIndex cap g S C) {z : X}
    (hc : z ∈ (if tag = true then capCaller D M.separated else opposingCaller D M.separated))
    (hOld : z ∈ (if tag = true then actualTubeImage D.capTube else actualTubeImage D.opposingTube))
    (hj : z ∈ jointCells J.mixed J.capSelf J.opposingSelf j) :
    z ∈ matchingWindows M.separated j tag := by
  cases tag
  · change z ∈ opposingCaller D M.separated at hc
    change z ∈ actualTubeImage D.opposingTube at hOld
    rcases hc.2 with hOutside | hInside
    · exact False.elim (hOutside (mem_iUnion.mpr ⟨j,hj⟩))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hInside
      have hIndex := window_cell_index_eq D B M.separated M.windows hi hj
      have hOwner : branchIsCap i = false := by
        cases hb : branchIsCap i
        · rfl
        · have hWin := old_window_in_owner_tube D B M.separated M.windows i hi
          rw [ite_eq_left hb] at hWin
          exact False.elim (Set.disjoint_left.mp D.tube_images_disjoint hWin hOld)
      rcases i with ⟨k,b⟩
      change k = j at hIndex
      subst k
      exact window_mem_matching D B M.separated hOwner hi
  · change z ∈ capCaller D M.separated at hc
    change z ∈ actualTubeImage D.capTube at hOld
    rcases hc.2 with hOutside | hInside
    · exact False.elim (hOutside (mem_iUnion.mpr ⟨j,hj⟩))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hInside
      have hIndex := window_cell_index_eq D B M.separated M.windows hi hj
      have hOwner : branchIsCap i = true := by
        by_cases hb : branchIsCap i = true
        · exact hb
        · have hWin := old_window_in_owner_tube D B M.separated M.windows i hi
          rw [ite_eq_right hb] at hWin
          exact False.elim (Set.disjoint_left.mp D.tube_images_disjoint hOld hWin)
      rcases i with ⟨k,b⟩
      change k = j at hIndex
      subst k
      exact window_mem_matching D B M.separated hOwner hi

lemma overlap_endpoint_matching (L : SupportedOverlapRefinements D B H Q P RC RO E epsBound etaBound M)
    (tag : Bool) (j : JointIndex cap g S C) :
    (supportedFamilyEndpoint D B H Q P tag ''
      overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M L tag) ∩
        jointCells J.mixed J.capSelf J.opposingSelf j ⊆ matchingWindows M.separated j tag := by
  rintro z ⟨⟨p,hp,rfl⟩,hj⟩
  exact caller_old_image_matching D B H Q P RC RO E epsBound etaBound M tag j
    (overlap_family_caller D B H Q P RC RO E epsBound etaBound M L tag hp)
    (overlap_family_old_image D B H Q P RC RO E epsBound etaBound M L tag hp) hj

lemma matching_window_link (i : BranchIndex cap g S C) :
    EndpointWindowLink D B H Q P RC RO i (M.separated.shrink i).collar where
  domain := fun q => M.closed_source_domain i (strictToClosed q)
  endpoint := fun q => M.endpoint_agreement i (strictToClosed q)

theorem supportedOverlapLocalizationTarget_holds : supportedOverlapLocalizationTarget := by
  intro X _ _ _ _ cap g S C J D B H Q P RC RO E epsBound etaBound M hResidual hSource
  obtain ⟨L⟩ := produce_overlap_refinements D B H Q P RC RO E epsBound etaBound M hResidual hSource
  have hMatching := overlap_endpoint_matching D B H Q P RC RO E epsBound etaBound M L
  refine ⟨{
    refinements := L
    common_pos := overlap_common_pos D B H Q P RC RO E epsBound etaBound M L
    common_old := overlap_common_old D B H Q P RC RO E epsBound etaBound M L
    matching := hMatching
    recovered := ?_
  }⟩
  intro tag j p hp hj
  have hm := hMatching tag j ⟨⟨p,hp,rfl⟩,hj⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp hm
  by_cases ht : branchIsCap (j,b) = tag
  · have hWindow : supportedFamilyEndpoint D B H Q P tag p ∈ oldWindow M.separated (j,b) := by
      simpa only [ite_eq_left ht] using hb
    have hLarger := overlap_branch_larger_domain D B H Q P RC RO E epsBound etaBound M L (j,b)
      (by simpa only [ht] using hp)
    have hPhysical : endpointPhysical D B H Q P (j,b) p = supportedFamilyEndpoint D B H Q P tag p := by
      simpa only [ht] using branch_endpoint_family D B H Q P (j,b) p
    refine ⟨b,ht,hLarger,hPhysical,?_⟩
    exact supportedOverlapRecoveryTarget_holds X cap g S C J D B H Q P RC RO (j,b)
      (M.separated.shrink (j,b)).collar
      (matching_window_link D B H Q P RC RO E epsBound etaBound M (j,b)) p hLarger
      (by rw [hPhysical];exact hWindow)
  · simp only [ite_eq_right ht,mem_empty_iff_false] at hb

end Poincare4D.ActualOriginalSupportedOverlap
#print axioms Poincare4D.ActualOriginalSupportedOverlap.supportedOverlapLocalizationTarget_holds
