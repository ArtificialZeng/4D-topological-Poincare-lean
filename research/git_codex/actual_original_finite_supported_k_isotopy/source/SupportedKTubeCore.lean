import SupportedKTubeTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFiniteSupportedKIsotopy
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalTubeWindows
open ActualOriginalResidualPlumbingOverlap ActualFootProductIsotopy
open ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom

/-- Actual compact residuals supply both IFT rooms; the new physical maps are
confined in the OLD separated tube images at every common time. -/
theorem supportedKTubePairTarget_holds : supportedKTubePairTarget := by
  intro X _ _ _ _ cap g S C J D B H Q hResidual
  obtain ⟨P⟩ := originalFiniteSupportedKAggregateTarget_holds X cap g S C J D B H Q
  obtain ⟨RC⟩ := residualFamilyPhysicalRoomTarget_holds X cap S (capResidual J)
    D.capAmbient D.capFamily D.capTube hResidual.1
    (taggedKAggregate D B H Q P.rooms P.single true) P.radius P.radius_pos
    (P.joint_smooth true) (P.zero true) (P.zero_invertible true)
  obtain ⟨RO⟩ := residualFamilyPhysicalRoomTarget_holds X g C (opposingResidual J)
    D.opposingAmbient D.opposingFamily D.opposingTube hResidual.2.1
    (taggedKAggregate D B H Q P.rooms P.single false) P.radius P.radius_pos
    (P.joint_smooth false) (P.zero false) (P.zero_invertible false)
  refine ⟨{
    aggregate := P
    capRoom := RC
    opposingRoom := RO
    cap_start := fun p => congrArg D.capFamily.H (P.start true p)
    opposing_start := fun p => congrArg D.opposingFamily.H (P.start false p)
    physical_disjoint := ?_
  }⟩
  intro t ht
  apply D.tube_images_disjoint.mono
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_, RC.coordinate.image_in t ht.1 hp, rfl⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨_, RO.coordinate.image_in t ht.2 hp, rfl⟩

theorem commonSupportedKRoomTarget_holds :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
      (D : ResidualTubePair cap g S C J) (B : ∀ i, BranchPacket D i)
      (H : SeparatedOriginalCollars D B)
      (Q : ∀ i, OriginalKFootBranch (branchBundle D i (B i))),
      commonSupportedKRoomTarget D B H Q := by
  intro X _ _ _ _ cap g S C J D B H Q A
  refine ⟨A.capRoom.coordinate.time_open.inter A.opposingRoom.coordinate.time_open,
    fun t ht => ⟨A.capRoom.coordinate.time_contains ht, A.opposingRoom.coordinate.time_contains ht⟩,
    lt_min A.capRoom.coordinate.radius_pos A.opposingRoom.coordinate.radius_pos,
    lt_of_le_of_lt (min_le_left _ _) A.capRoom.coordinate.radius_lt, ?_⟩
  intro t ht
  apply (A.physical_disjoint t ht).mono
  · exact image_mono (prod_mono Subset.rfl (ball_subset_ball (min_le_left _ _)))
  · exact image_mono (prod_mono Subset.rfl (ball_subset_ball (min_le_right _ _)))

end Poincare4D.ActualOriginalFiniteSupportedKIsotopy
#print axioms Poincare4D.ActualOriginalFiniteSupportedKIsotopy.supportedKTubePairTarget_holds
#print axioms Poincare4D.ActualOriginalFiniteSupportedKIsotopy.commonSupportedKRoomTarget_holds
