import SupportedMatchingWindowsTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedEndpointMatchingWindows
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ActualOriginalFiniteMixedPlumbing
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition ActualOriginalFootCell
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSameFamilySourceRooms ActualOriginalSupportedEndpointCollars
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Existing true collar geometry, on the SAME original local P/F/K/source data. -/
def collarFromRestrictedRoom (b : CollarBundle X)
    (L : AttachingCollarRoom b.P b.selected.annular b.selected.foot b.selected.product
      b.selected.cell b.selected.overlap) : BundleCollar b := {
  room := L
  embedding := actual_collar_embedding b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  compact := actual_collar_compact b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  chart_identity := collar_chart_identity b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  zero_core := collar_zero_core b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  old_torus_mark := collar_old_torus_mark b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  cell_iff := collar_cell_iff b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  frontier_iff := collar_frontier_iff b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  frontier_range := collar_frontier_range b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  radial_recovery := collar_radial_recovery b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  circle_recovery := collar_circle_recovery b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  normal_recovery := collar_normal_recovery b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  parameter_left := collar_parameter_left b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
  parameter_right := collar_parameter_right b.P b.selected.annular b.selected.foot b.selected.product b.selected.cell b.selected.overlap L
}

variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (epsBound etaBound : BranchIndex cap g S C → ℝ)

structure MatchingBranchData (i : BranchIndex cap g S C) where
  shrink : ControlledCollarShrink (branchBundle D i (B i)) (H.V i)
  eps_endpoint_lt : shrink.collar.room.eps < (E i).eps
  eta_endpoint_lt : shrink.collar.room.eta < (E i).eta
  eps_old_separated_lt : shrink.collar.room.eps < (H.shrink i).collar.room.eps
  eta_old_separated_lt : shrink.collar.room.eta < (H.shrink i).collar.room.eta
  eps_bound_lt : shrink.collar.room.eps < epsBound i
  eta_bound_lt : shrink.collar.room.eta < etaBound i
  source_domain : ∀ p : CollarParameters shrink.collar.room.eps shrink.collar.room.eta,
    collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
      shrink.collar.room.eps shrink.collar.room.eta p ∈ branchEndpointDomain D B H Q P RC RO i
  endpoint_agreement : ∀ p : CollarParameters shrink.collar.room.eps shrink.collar.room.eta,
    endpointPhysical D B H Q P i
      (collarSource (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius
        shrink.collar.room.eps shrink.collar.room.eta p) =
      bundleMap (branchBundle D i (B i)) shrink.collar.room.eps shrink.collar.room.eta p

theorem produce_matching_branch_data (heps : ∀ i,0 < epsBound i) (heta : ∀ i,0 < etaBound i)
    (i : BranchIndex cap g S C) : Nonempty (MatchingBranchData D B H Q P RC RO E epsBound etaBound i) := by
  let b := branchBundle D i (B i)
  let L := b.selected.collar.room
  let A := E i
  let C0 := (H.shrink i).collar.room
  let eps := min (A.eps/2) (min (C0.eps/2) (epsBound i/2))
  have hEps : 0 < eps := lt_min (half_pos A.eps_pos) (lt_min (half_pos C0.eps_pos) (half_pos (heps i)))
  have hEpsA : eps < A.eps := (min_le_left _ _).trans_lt (half_lt_self A.eps_pos)
  have hEpsC : eps < C0.eps := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self C0.eps_pos))
  have hEpsB : eps < epsBound i := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self (heps i)))
  have hEpsOld : eps < L.eps := hEpsA.trans A.eps_old_lt
  let eta := min (A.eta/2) (min (C0.eta/2) (etaBound i/2))
  have hEta : 0 < eta := lt_min (half_pos A.eta_pos) (lt_min (half_pos C0.eta_pos) (half_pos (heta i)))
  have hEtaA : eta < A.eta := (min_le_left _ _).trans_lt (half_lt_self A.eta_pos)
  have hEtaC : eta < C0.eta := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self C0.eta_pos))
  have hEtaB : eta < etaBound i := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self (heta i)))
  have hEtaOld : eta < L.eta := hEtaA.trans A.eta_old_lt
  let incOld : CollarParameters eps eta → CollarParameters L.eps L.eta :=
    parameterInclusion hEpsOld.le hEtaOld.le
  let incA : CollarParameters eps eta → CollarParameters A.eps A.eta :=
    parameterInclusion hEpsA.le hEtaA.le
  let incC : CollarParameters eps eta → CollarParameters C0.eps C0.eta :=
    parameterInclusion hEpsC.le hEtaC.le
  have hEq : ∀ p : CollarParameters eps eta,
      collarSource b.center b.P.plumbing.radius eps eta p =
      collarSource b.center b.P.plumbing.radius L.eps L.eta (incOld p) := fun _ => rfl
  let room : AttachingCollarRoom b.P b.selected.annular b.selected.foot b.selected.product
      b.selected.cell b.selected.overlap := {
    eps := eps,eps_pos := hEps,eps_lt_r := hEpsOld.trans L.eps_lt_r
    eps_lt_width := hEpsOld.trans L.eps_lt_width
    eta := eta,eta_pos := hEta,eta_lt_cut := hEtaOld.trans L.eta_lt_cut
    eta_lt_overlap := hEtaOld.trans L.eta_lt_overlap
    radial_pos := fun t ht => L.radial_pos t ⟨by linarith [ht.1],ht.2.trans hEpsOld.le⟩
    source_overlap := fun p => by rw [hEq p];exact L.source_overlap (incOld p)
    source_cut := fun p => by rw [hEq p];exact L.source_cut (incOld p)
    source_domain := fun p => by rw [hEq p];exact L.source_domain (incOld p)
    old_domain := fun p => by rw [hEq p];exact L.old_domain (incOld p)
    strict_normal := fun w hw => L.strict_normal w (closedBall_subset_closedBall hEtaOld.le hw)
  }
  let c := collarFromRestrictedRoom b room
  let shrink : ControlledCollarShrink b (H.V i) := {
    collar := c,eps_lt := hEpsOld,eta_lt := hEtaOld
    agreement := fun _ => rfl
    image_in := fun p _ => (H.shrink i).image_in (mem_univ (incC p))
  }
  exact ⟨{
    shrink := shrink
    eps_endpoint_lt := hEpsA,eta_endpoint_lt := hEtaA
    eps_old_separated_lt := hEpsC,eta_old_separated_lt := hEtaC
    eps_bound_lt := hEpsB,eta_bound_lt := hEtaB
    source_domain := fun p => A.source_domain (incA p)
    endpoint_agreement := fun p => congrArg b.F.H (A.endpoint_coordinate (incA p))
  }⟩

end Poincare4D.ActualSupportedEndpointMatchingWindows
#print axioms Poincare4D.ActualSupportedEndpointMatchingWindows.produce_matching_branch_data
