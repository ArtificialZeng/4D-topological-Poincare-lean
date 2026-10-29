import OriginalSupportedEndpointCollarsTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSupportedEndpointCollars
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalSameFamilySourceRooms ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

/-- ALL SIX actual circles enter the correct residual by hSource's equalities,
including both feet of each self branch. No circle inclusion is an input. -/
lemma source_branch_residual_inclusion (D : ResidualTubePair cap g S C J)
    (B : ∀ i,BranchPacket D i) (hSource : ResidualSourceBoundary J)
    (i : BranchIndex cap g S C) : sourceBranchCircle D B i ⊆
      (if branchIsCap i = true then capResidual J else opposingResidual J) := by
  rcases i with ⟨p | q | q,b⟩ <;> cases b
  · exact cap_source_boundary_subset hSource (Sum.inl p)
  · exact opposing_source_boundary_subset hSource (Sum.inl p)
  · intro z hz
    exact cap_source_boundary_subset hSource (Sum.inr (Sum.inl q)) (Or.inl hz)
  · intro z hz
    exact cap_source_boundary_subset hSource (Sum.inr (Sum.inl q)) (Or.inr hz)
  · intro z hz
    exact opposing_source_boundary_subset hSource (Sum.inr (Sum.inr q)) (Or.inl hz)
  · intro z hz
    exact opposing_source_boundary_subset hSource (Sum.inr (Sum.inr q)) (Or.inr hz)

lemma branch_family_H (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (i : BranchIndex cap g S C) : (branchBundle D i (B i)).F.H =
      (if branchIsCap i = true then D.capFamily.H else D.opposingFamily.H) := by
  rcases i with ⟨p | q | q,b⟩ <;> cases b <;> rfl

variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
variable (RC : ResidualFamilyPhysicalRoom D.capTube
    (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube
    (taggedKAggregate D B H Q P.rooms P.single false) P.radius)

lemma branch_endpoint_base_open (i : BranchIndex cap g S C) :
    IsOpen (branchEndpointBase D B H Q P RC RO i) := by
  by_cases hi : branchIsCap i = true
  · simpa only [branchEndpointBase,ite_eq_left hi] using RC.coordinate.base_open
  · simpa only [branchEndpointBase,ite_eq_right hi] using RO.coordinate.base_open

lemma endpoint_common_radius_pos : 0 < endpointCommonRadius D B H Q P RC RO :=
  lt_min RC.coordinate.radius_pos RO.coordinate.radius_pos

lemma source_branch_circle_in_new_base (hSource : ResidualSourceBoundary J)
    (i : BranchIndex cap g S C) :
    sourceBranchCircle D B i ⊆ branchEndpointBase D B H Q P RC RO i := by
  intro z hz
  have hs := source_branch_residual_inclusion D B hSource i hz
  by_cases hi : branchIsCap i = true
  · have hzR : z ∈ capResidual J := by simpa only [ite_eq_left hi] using hs
    simpa only [branchEndpointBase,ite_eq_left hi] using RC.coordinate.source_contains hzR
  · have hzR : z ∈ opposingResidual J := by simpa only [ite_eq_right hi] using hs
    simpa only [branchEndpointBase,ite_eq_right hi] using RO.coordinate.source_contains hzR

/-- Actual endpoint physical injectivity on the larger selected branch chart
and ONE common normal strip, from the actual physical-room embedding at t=1. -/
lemma endpointPhysical_injOn_new_domain (i : BranchIndex cap g S C) :
    InjOn (endpointPhysical D B H Q P i) (branchEndpointDomain D B H Q P RC RO i) := by
  have hH := branch_family_H D B i
  cases hi : branchIsCap i with
  | true =>
    have hSub : branchEndpointDomain D B H Q P RC RO i ⊆
        RC.coordinate.base ×ˢ ball (0:ℂ) RC.coordinate.radius := by
      intro p hp
      have hp' : p ∈ RC.coordinate.base ×ˢ ball (0:ℂ) (endpointCommonRadius D B H Q P RC RO) := by
        simpa [branchEndpointDomain,branchEndpointBase,hi] using hp
      exact ⟨hp'.1,ball_subset_ball (min_le_left _ _) hp'.2⟩
    have hInjFull : InjOn (fun p : ℂ × ℂ => D.capFamily.H
        (taggedKAggregate D B H Q P.rooms P.single true (1,p)))
        (RC.coordinate.base ×ˢ ball (0:ℂ) RC.coordinate.radius) :=
      injOn_iff_injective.mpr
        (RC.physical_open_embedding 1 (RC.coordinate.time_contains ⟨zero_le_one,le_rfl⟩)).injective
    have hInj := hInjFull.mono hSub
    intro p hp q hq heq
    apply hInj hp hq
    change (branchBundle D i (B i)).F.H
      (taggedKAggregate D B H Q P.rooms P.single (branchIsCap i) (1,p)) =
      (branchBundle D i (B i)).F.H
        (taggedKAggregate D B H Q P.rooms P.single (branchIsCap i) (1,q)) at heq
    rw [hH,hi] at heq
    simpa using heq
  | false =>
    have hSub : branchEndpointDomain D B H Q P RC RO i ⊆
        RO.coordinate.base ×ˢ ball (0:ℂ) RO.coordinate.radius := by
      intro p hp
      have hp' : p ∈ RO.coordinate.base ×ˢ ball (0:ℂ) (endpointCommonRadius D B H Q P RC RO) := by
        simpa [branchEndpointDomain,branchEndpointBase,hi] using hp
      exact ⟨hp'.1,ball_subset_ball (min_le_right _ _) hp'.2⟩
    have hInjFull : InjOn (fun p : ℂ × ℂ => D.opposingFamily.H
        (taggedKAggregate D B H Q P.rooms P.single false (1,p)))
        (RO.coordinate.base ×ˢ ball (0:ℂ) RO.coordinate.radius) :=
      injOn_iff_injective.mpr
        (RO.physical_open_embedding 1 (RO.coordinate.time_contains ⟨zero_le_one,le_rfl⟩)).injective
    have hInj := hInjFull.mono hSub
    intro p hp q hq heq
    apply hInj hp hq
    change (branchBundle D i (B i)).F.H
      (taggedKAggregate D B H Q P.rooms P.single (branchIsCap i) (1,p)) =
      (branchBundle D i (B i)).F.H
        (taggedKAggregate D B H Q P.rooms P.single (branchIsCap i) (1,q)) at heq
    rw [hH,hi] at heq
    simpa using heq

end Poincare4D.ActualOriginalSupportedEndpointCollars
#print axioms Poincare4D.ActualOriginalSupportedEndpointCollars.source_branch_residual_inclusion
#print axioms Poincare4D.ActualOriginalSupportedEndpointCollars.endpointPhysical_injOn_new_domain
