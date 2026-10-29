import SupportedInnerEndpointTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedInnerEndpointCollars
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ActualOriginalFiniteMixedPlumbing
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition ActualOriginalFootCell
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSameFamilySourceRooms ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap

lemma closed_strict_parameter_eq {eps eta epsOuter etaOuter : ℝ}
    (he : eps < epsOuter) (hn : eta < etaOuter) (p : CollarParameters eps eta) :
    strictToClosed (closedInnerToStrictOuter he hn p) = parameterInclusion he.le hn.le p := rfl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (epsBound etaBound : BranchIndex cap g S C → ℝ)
  (M : SupportedEndpointMatchingWindows D B H Q P RC RO E epsBound etaBound)
  (Loc : SupportedOverlapLocalization D B H Q P RC RO E epsBound etaBound M)

/-- APPLY both actual producers to the NEW Loc rooms and old hSource. -/
theorem produce_inner_endpoint_choices (hSource : ResidualSourceBoundary J) :
    ∃ En : ∀ i,OriginalSupportedEndpointCollar D B H Q P
      Loc.refinements.cap.room Loc.refinements.opposing.room i,
    Nonempty (SupportedEndpointMatchingWindows D B H Q P
      Loc.refinements.cap.room Loc.refinements.opposing.room En
      (fun i => (M.separated.shrink i).collar.room.eps)
      (fun i => (M.separated.shrink i).collar.room.eta)) := by
  have hEnd := originalSupportedEndpointCollarsTarget_holds X cap g S C J D B H Q P
    Loc.refinements.cap.room Loc.refinements.opposing.room hSource
  let En := fun i => Classical.choice (hEnd i)
  obtain ⟨N⟩ := supportedEndpointMatchingWindowsTarget_holds X cap g S C J D B H Q P
    Loc.refinements.cap.room Loc.refinements.opposing.room En
    (fun i => (M.separated.shrink i).collar.room.eps)
    (fun i => (M.separated.shrink i).collar.room.eta)
    (fun i => (M.separated.shrink i).collar.room.eps_pos)
    (fun i => (M.separated.shrink i).collar.room.eta_pos)
  exact ⟨En,⟨N⟩⟩

lemma new_common_radius_eq :
    endpointCommonRadius D B H Q P Loc.refinements.cap.room Loc.refinements.opposing.room =
      overlapCommonRadius D B H Q P RC RO E epsBound etaBound M Loc.refinements := rfl

lemma new_endpoint_domain_eq_overlap (i : BranchIndex cap g S C) :
    branchEndpointDomain D B H Q P Loc.refinements.cap.room Loc.refinements.opposing.room i =
      overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M Loc.refinements (branchIsCap i) := rfl

lemma common_domain_in_restricted (tag : Bool) {p : ℂ × ℂ}
    (hp : p ∈ overlapFamilyDomain D B H Q P RC RO E epsBound etaBound M Loc.refinements tag) :
    p ∈ restrictedFamilyDomain D B H Q P RC RO E epsBound etaBound M Loc tag := by
  cases tag
  · exact overlap_opposing_domain D B H Q P RC RO E epsBound etaBound M Loc.refinements hp
  · exact overlap_cap_domain D B H Q P RC RO E epsBound etaBound M Loc.refinements hp

lemma new_domain_endpoint_in_restricted_tube (i : BranchIndex cap g S C) {p : ℂ × ℂ}
    (hp : p ∈ branchEndpointDomain D B H Q P Loc.refinements.cap.room Loc.refinements.opposing.room i) :
    endpointPhysical D B H Q P i p ∈ restrictedTubeImage D B H Q P RC RO E epsBound etaBound M Loc (branchIsCap i) := by
  rw [new_endpoint_domain_eq_overlap D B H Q P RC RO E epsBound etaBound M Loc i] at hp
  refine ⟨p,common_domain_in_restricted D B H Q P RC RO E epsBound etaBound M Loc _ hp,?_⟩
  exact (branch_endpoint_family D B H Q P i p).symm

variable (En : ∀ i,OriginalSupportedEndpointCollar D B H Q P
    Loc.refinements.cap.room Loc.refinements.opposing.room i)
  (N : SupportedEndpointMatchingWindows D B H Q P
    Loc.refinements.cap.room Loc.refinements.opposing.room En
    (fun i => (M.separated.shrink i).collar.room.eps)
    (fun i => (M.separated.shrink i).collar.room.eta))

lemma inner_source_parameter_inclusion (i : BranchIndex cap g S C)
    (p : CollarParameters (N.separated.shrink i).collar.room.eps (N.separated.shrink i).collar.room.eta) :
    matchingSource D B N.separated i p = matchingSource D B M.separated i
      (parameterInclusion (N.eps_bound_lt i).le (N.eta_bound_lt i).le p) := rfl

lemma inner_endpoint_as_outer_strict (i : BranchIndex cap g S C)
    (p : CollarParameters (N.separated.shrink i).collar.room.eps (N.separated.shrink i).collar.room.eta) :
    endpointPhysical D B H Q P i (matchingSource D B N.separated i p) =
      strictWindowMap (branchBundle D i (B i)) (M.separated.shrink i).collar
        (closedInnerToStrictOuter (N.eps_bound_lt i) (N.eta_bound_lt i) p) := by
  exact M.endpoint_agreement i
    (strictToClosed (closedInnerToStrictOuter (N.eps_bound_lt i) (N.eta_bound_lt i) p))

lemma inner_closed_in_outer_open (i : BranchIndex cap g S C) :
    range (fun p : CollarParameters (N.separated.shrink i).collar.room.eps (N.separated.shrink i).collar.room.eta =>
      endpointPhysical D B H Q P i (matchingSource D B N.separated i p)) ⊆ oldWindow M.separated i := by
  rintro y ⟨p,rfl⟩
  change endpointPhysical D B H Q P i (matchingSource D B N.separated i p) ∈ oldWindow M.separated i
  rw [inner_endpoint_as_outer_strict D B H Q P RC RO E epsBound etaBound M Loc En N i p]
  change strictWindowMap (branchBundle D i (B i)) (M.separated.shrink i).collar _ ∈
    openAttachingWindow (branchBundle D i (B i)) (M.separated.shrink i).collar
  rw [←(M.windows.recognition i).strict_range]
  exact ⟨closedInnerToStrictOuter (N.eps_bound_lt i) (N.eta_bound_lt i) p,rfl⟩

lemma inner_closed_in_restricted_tube (i : BranchIndex cap g S C) :
    range (fun p : CollarParameters (N.separated.shrink i).collar.room.eps (N.separated.shrink i).collar.room.eta =>
      endpointPhysical D B H Q P i (matchingSource D B N.separated i p)) ⊆
      restrictedTubeImage D B H Q P RC RO E epsBound etaBound M Loc (branchIsCap i) := by
  rintro y ⟨p,rfl⟩
  exact new_domain_endpoint_in_restricted_tube D B H Q P RC RO E epsBound etaBound M Loc i
    (N.closed_source_domain i p)

end Poincare4D.ActualSupportedInnerEndpointCollars
#print axioms Poincare4D.ActualSupportedInnerEndpointCollars.produce_inner_endpoint_choices
#print axioms Poincare4D.ActualSupportedInnerEndpointCollars.inner_closed_in_outer_open
#print axioms Poincare4D.ActualSupportedInnerEndpointCollars.inner_closed_in_restricted_tube
