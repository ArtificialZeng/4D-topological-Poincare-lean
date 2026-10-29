import EndpointSourceResidualCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSupportedEndpointCollars
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalSameFamilySourceRooms ActualOriginalAttachingCollar
open ActualOriginalFootProduct ActualOriginalAnnularNormalTransition ActualOriginalFootCell
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
variable (RC : ResidualFamilyPhysicalRoom D.capTube
    (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube
    (taggedKAggregate D B H Q P.rooms P.single false) P.radius)

/-- Compact actual circle inclusion supplies positive WHOLE closed collars in
new selected branch bases and the ONE common normal strip. Literal source,
K/H/chart/circle/cut/normal labels are all retained pointwise. -/
theorem produce_original_supported_endpoint_collar (hSource : ResidualSourceBoundary J)
    (i : BranchIndex cap g S C) : Nonempty (OriginalSupportedEndpointCollar D B H Q P RC RO i) := by
  let b := branchBundle D i (B i)
  let L := b.selected.collar.room
  have hCircle := P.rooms.circle_compact i
  have hCircleBase := source_branch_circle_in_new_base D B H Q P RC RO hSource i
  obtain ⟨delta,hDelta,hThick⟩ := hCircle.exists_thickening_subset_open
    (branch_endpoint_base_open D B H Q P RC RO i) hCircleBase
  let eps := min (delta/2) (min ((P.single i).cutoff.innerWidth/2) (L.eps/2))
  have hEps : 0 < eps := lt_min (half_pos hDelta)
    (lt_min (half_pos (P.single i).cutoff.innerWidth_pos) (half_pos L.eps_pos))
  have hEpsDelta : eps < delta := (min_le_left _ _).trans_lt (half_lt_self hDelta)
  have hEpsCut : eps < (P.single i).cutoff.innerWidth := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self (P.single i).cutoff.innerWidth_pos))
  have hEpsOld : eps < L.eps := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (half_lt_self L.eps_pos))
  let eta := min ((endpointCommonRadius D B H Q P RC RO)/2) (L.eta/2)
  have hEta : 0 < eta := lt_min (half_pos (endpoint_common_radius_pos D B H Q P RC RO))
    (half_pos L.eta_pos)
  have hEtaCommon : eta < endpointCommonRadius D B H Q P RC RO :=
    (min_le_left _ _).trans_lt (half_lt_self (endpoint_common_radius_pos D B H Q P RC RO))
  have hEtaOld : eta < L.eta := (min_le_right _ _).trans_lt (half_lt_self L.eta_pos)
  let inc : CollarParameters eps eta → CollarParameters L.eps L.eta :=
    parameterInclusion hEpsOld.le hEtaOld.le
  have hRadial : ∀ cut ∈ Icc (-eps) eps,0 < b.P.plumbing.radius+cut := by
    intro cut hcut
    exact L.radial_pos cut ⟨by linarith [hcut.1],hcut.2.trans hEpsOld.le⟩
  have hSrc : ∀ p : CollarParameters eps eta,
      collarSource b.center b.P.plumbing.radius eps eta p ∈
        branchEndpointDomain D B H Q P RC RO i := by
    intro p
    refine ⟨?_,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.2.2.property).trans_lt hEtaCommon)⟩
    apply hThick
    apply mem_thickening_iff.mpr
    refine ⟨b.center+b.P.plumbing.radius*(p.1:ℂ),footCircle_sphere b.center b.P.plumbing.radius_pos p.1,?_⟩
    change dist (b.center+(b.P.plumbing.radius+(p.2.1:ℝ))*(p.1:ℂ))
      (b.center+b.P.plumbing.radius*(p.1:ℂ)) < delta
    rw [collar_radial_distance]
    exact (abs_le.mpr p.2.1.property).trans_lt hEpsDelta
  have hEnd : ∀ p : CollarParameters eps eta,
      taggedKAggregate D B H Q P.rooms P.single (branchIsCap i)
        (1,collarSource b.center b.P.plumbing.radius eps eta p) =
      b.selected.product.K (collarSource b.center b.P.plumbing.radius eps eta p) := by
    intro p
    exact P.finish_radial i p.1 p.2.1.val
      ⟨by linarith [p.2.1.property.1],p.2.1.property.2.trans hEpsCut.le⟩ p.2.2.val
  have hPhys : ∀ p : CollarParameters eps eta,
      endpointPhysical D B H Q P i (collarSource b.center b.P.plumbing.radius eps eta p) =
        bundleMap b L.eps L.eta (inc p) := by
    intro p
    exact congrArg b.F.H (hEnd p)
  exact ⟨{
    circle_residual := source_branch_residual_inclusion D B hSource i
    circle_new_base := hCircleBase
    eps := eps,eps_pos := hEps,eps_cutoff_lt := hEpsCut,eps_old_lt := hEpsOld
    eta := eta,eta_pos := hEta,eta_common_lt := hEtaCommon,eta_old_lt := hEtaOld
    source_domain := hSrc
    old_source_domain := fun p => L.source_domain (inc p)
    parameter_agreement := fun _ => rfl
    endpoint_coordinate := hEnd
    endpoint_old_collar := hPhys
    native_chart := fun p => (congrArg b.P.plumbing.normalForm.chart (hPhys p)).trans
      (b.selected.collar.chart_identity (inc p))
    parameter_unique := fun p q heq => (collarSource_injective b.center b.P.plumbing.radius eps eta hRadial)
      (endpointPhysical_injOn_new_domain D B H Q P RC RO i (hSrc p) (hSrc q) heq)
  }⟩

theorem originalSupportedEndpointCollarsTarget_holds : originalSupportedEndpointCollarsTarget := by
  intro X _ _ _ _ cap g S C J D B H Q P RC RO hSource i
  exact produce_original_supported_endpoint_collar D B H Q P RC RO hSource i

end Poincare4D.ActualOriginalSupportedEndpointCollars
#print axioms Poincare4D.ActualOriginalSupportedEndpointCollars.originalSupportedEndpointCollarsTarget_holds
