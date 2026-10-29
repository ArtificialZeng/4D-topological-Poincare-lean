import SupportedNormalScalingCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedCrossOverlapScaling
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalAttachingCollar ActualOriginalOpenWindows
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualOriginalSupportedOverlap ActualNativeCellCollapse
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (M : SupportedEndpointMatchingWindows D B H Q P RC RO E
    (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx))

/-- Actual M bounds place literal parameters in SAME stored Cx collar.
currentCollarBundle changes no actual F/H/K/source map. -/
lemma bounded_matching_map_same (i : BranchIndex cap g S C)
    (q : CollarParameters (M.separated.shrink i).collar.room.eps (M.separated.shrink i).collar.room.eta) :
    bundleMap (currentCollarBundle D B H Lold i) (Cx.collars i).shrink.collar.room.eps
      (Cx.collars i).shrink.collar.room.eta
      (parameterInclusion (M.eps_bound_lt i).le (M.eta_bound_lt i).le q) =
    bundleMap (branchBundle D i (B i)) (M.separated.shrink i).collar.room.eps
      (M.separated.shrink i).collar.room.eta q := by
  rw [current_bundle_map_same D B H Lold i]
  rfl

variable (Loc : SupportedOverlapLocalization D B H Q P RC RO E
  (crossEpsBound D B H Lold Cx) (crossEtaBound D B H Lold Cx) M)

lemma supported_overlap_normal_scale_domain (tag : Bool) (t : I) :
    MapsTo (tubeNormalScale t)
      (overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
        (crossEtaBound D B H Lold Cx) M Loc.refinements tag)
      (overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
        (crossEtaBound D B H Lold Cx) M Loc.refinements tag) :=
  tube_normal_scale_product _ _ t

/-- EVERY genuine tube/cell intersection is recovered in original parameters,
included into the SAME stored cross collar, then uses Cx.cell_agreement.
No arbitrary newly chosen K collar agreement is assumed. -/
lemma actual_supported_overlap_cell_agreement (tag : Bool) (j : JointIndex cap g S C) (p : ℂ × ℂ)
    (hp : p ∈ overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) M Loc.refinements tag)
    (hx : supportedFamilyEndpoint D B H Q P tag p ∈ jointCells J.mixed J.capSelf J.opposingSelf j)
    (t : I) :
    (Cx.cells.homotopy j (t,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val =
      supportedFamilyEndpoint D B H Q P tag (tubeNormalScale t p) := by
  obtain ⟨b,hTag,_hLarger,hEndpoint,hRecovered⟩ := Loc.recovered tag j p hp hx
  let i : BranchIndex cap g S C := (j,b)
  obtain ⟨q,hpq,_hWindow,_hChart,_hCell,_hFrontier⟩ := hRecovered
  let q0 := strictToClosed q
  let inc : CollarParameters (M.separated.shrink i).collar.room.eps (M.separated.shrink i).collar.room.eta →
      CollarParameters (Cx.collars i).shrink.collar.room.eps (Cx.collars i).shrink.collar.room.eta :=
    parameterInclusion (M.eps_bound_lt i).le (M.eta_bound_lt i).le
  let qCx := inc q0
  have hpMatching : p = matchingSource D B M.separated i q0 := hpq
  have hBase : bundleMap (currentCollarBundle D B H Lold i) (Cx.collars i).shrink.collar.room.eps
      (Cx.collars i).shrink.collar.room.eta qCx = supportedFamilyEndpoint D B H Q P tag p := by
    calc
      _ = bundleMap (branchBundle D i (B i)) (M.separated.shrink i).collar.room.eps
          (M.separated.shrink i).collar.room.eta q0 := bounded_matching_map_same D B H Lold Cx Q P RC RO E M i q0
      _ = endpointPhysical D B H Q P i (matchingSource D B M.separated i q0) :=
        (M.endpoint_agreement i q0).symm
      _ = endpointPhysical D B H Q P i p := congrArg (endpointPhysical D B H Q P i) hpMatching.symm
      _ = supportedFamilyEndpoint D B H Q P tag p := hEndpoint
  have hc : bundleMap (currentCollarBundle D B H Lold i) (Cx.collars i).shrink.collar.room.eps
      (Cx.collars i).shrink.collar.room.eta qCx ∈ jointCells J.mixed J.capSelf J.opposingSelf j := by
    rw [hBase]
    exact hx
  have hCell := Cx.cell_agreement i t qCx hc
  have hSub : (⟨bundleMap (currentCollarBundle D B H Lold i) (Cx.collars i).shrink.collar.room.eps
      (Cx.collars i).shrink.collar.room.eta qCx,hc⟩ : jointCells J.mixed J.capSelf J.opposingSelf j) =
      ⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩ := Subtype.ext hBase
  have hHom := congrArg (fun a : jointCells J.mixed J.capSelf J.opposingSelf j =>
    (Cx.cells.homotopy j (t,a)).val) hSub
  have hScaledMap : bundleMap (currentCollarBundle D B H Lold i) (Cx.collars i).shrink.collar.room.eps
      (Cx.collars i).shrink.collar.room.eta (normalScale t qCx) =
      bundleMap (branchBundle D i (B i)) (M.separated.shrink i).collar.room.eps
        (M.separated.shrink i).collar.room.eta (normalScale t q0) := by
    change bundleMap (currentCollarBundle D B H Lold i) (Cx.collars i).shrink.collar.room.eps
      (Cx.collars i).shrink.collar.room.eta
      (normalScale t (parameterInclusion (M.eps_bound_lt i).le (M.eta_bound_lt i).le q0)) = _
    rw [normalScale_parameter_inclusion]
    exact bounded_matching_map_same D B H Lold Cx Q P RC RO E M i (normalScale t q0)
  have hScaledSource : matchingSource D B M.separated i (normalScale t q0) = tubeNormalScale t p := by
    calc
      _ = tubeNormalScale t (matchingSource D B M.separated i q0) :=
        collarSource_normal_scale _ _ _ _ t q0
      _ = tubeNormalScale t p := (congrArg (tubeNormalScale t) hpMatching).symm
  have hScaledEndpoint : bundleMap (branchBundle D i (B i)) (M.separated.shrink i).collar.room.eps
      (M.separated.shrink i).collar.room.eta (normalScale t q0) =
      supportedFamilyEndpoint D B H Q P tag (tubeNormalScale t p) := by
    calc
      _ = endpointPhysical D B H Q P i (matchingSource D B M.separated i (normalScale t q0)) :=
        (M.endpoint_agreement i (normalScale t q0)).symm
      _ = endpointPhysical D B H Q P i (tubeNormalScale t p) := congrArg (endpointPhysical D B H Q P i) hScaledSource
      _ = supportedFamilyEndpoint D B H Q P tag (tubeNormalScale t p) := by
        have hiTag : branchIsCap i = tag := hTag
        exact (branch_endpoint_family D B H Q P i (tubeNormalScale t p)).trans
          (congrArg (fun tag' => supportedFamilyEndpoint D B H Q P tag' (tubeNormalScale t p)) hiTag)
  exact hHom.symm.trans (hCell.trans (hScaledMap.trans hScaledEndpoint))

end Poincare4D.ActualSupportedCrossOverlapScaling
#print axioms Poincare4D.ActualSupportedCrossOverlapScaling.actual_supported_overlap_cell_agreement
