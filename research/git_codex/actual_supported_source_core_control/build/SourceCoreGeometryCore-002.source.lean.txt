import SupportedSourceCoreTarget
import CollarRadialParameterCore
import OriginalBranchGeometryCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedSourceCoreControl
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual
open ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalTubeWindows ActualOriginalOpenWindows ActualOriginalAttachingCollar
open ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate ActualResidualFamilyPhysicalRoom
open ActualOriginalSupportedEndpointCollars ActualSupportedEndpointMatchingWindows
open ActualOriginalSupportedOverlap ActualSupportedCrossOverlapScaling ActualNativeCellCollapse
open ActualOriginalOpenNeighborhood ActualOriginalFiniteMixedPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cap_image_residual_or_interior (A : JointCellInteriors J) :
    cap '' S ⊆ (cap '' capResidual J ∪ g '' opposingResidual J) ∪ cellInteriors J := by
  rintro x ⟨z,hz,rfl⟩
  by_cases hf : z ∈ capOpenFeet J
  · have hu : z ∈ ⋃ j,allCapOpenFoot J j := A.cap_feet_union.symm ▸ hf
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    have hi : z ∈ S ∩ cap ⁻¹' interior (jointCells J.mixed J.capSelf J.opposingSelf j) := by
      rw [A.cap_preimage j]
      exact hj
    exact Or.inr (mem_iUnion.mpr ⟨j,hi.2⟩)
  · exact Or.inl (Or.inl ⟨z,⟨hz,hf⟩,rfl⟩)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma opposing_image_residual_or_interior (A : JointCellInteriors J) :
    g '' C ⊆ (cap '' capResidual J ∪ g '' opposingResidual J) ∪ cellInteriors J := by
  rintro x ⟨z,hz,rfl⟩
  by_cases hf : z ∈ opposingOpenFeet J
  · have hu : z ∈ ⋃ j,allOpposingOpenFoot J j := A.opposing_feet_union.symm ▸ hf
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    have hi : z ∈ C ∩ g ⁻¹' interior (jointCells J.mixed J.capSelf J.opposingSelf j) := by
      rw [A.opposing_preimage j]
      exact hj
    exact Or.inr (mem_iUnion.mpr ⟨j,hi.2⟩)
  · exact Or.inl (Or.inr ⟨z,⟨hz,hf⟩,rfl⟩)

lemma original_core_residual_or_interior (hWhole : WholeSourceRecognition J) :
    originalCore cap g S C ⊆
      (cap '' capResidual J ∪ g '' opposingResidual J) ∪ cellInteriors J := by
  obtain ⟨A⟩ := jointCellInteriorTarget_holds X cap g S C J hWhole
  exact union_subset (cap_image_residual_or_interior A) (opposing_image_residual_or_interior A)

/-- Genuine original CLOSED feet lie in the interior of the correct original
source, for mixed left/right and BOTH branches of EACH self family. -/
lemma original_closed_branch_foot_interior (D : ResidualTubePair cap g S C J)
    (B : ∀ i,BranchPacket D i) : ∀ i z,
    z ∈ closedBall (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius →
    z ∈ interior (familySource S C (branchIsCap i)) := by
  rintro ⟨(p|q|q),b⟩ z hz <;> cases b
  · exact J.cap_feet_interior (Sum.inl p) hz
  · exact J.opposing_feet_interior (Sum.inl p) hz
  · exact J.cap_feet_interior (Sum.inr q) (Or.inl hz)
  · exact J.cap_feet_interior (Sum.inr q) (Or.inr hz)
  · exact J.opposing_feet_interior (Sum.inr q) (Or.inl hz)
  · exact J.opposing_feet_interior (Sum.inr q) (Or.inr hz)

/-- Genuine positive radial parameter and Circle norm give distance ≤ radius
from the actual nonpositive cell cut, even on the closed cut boundary. -/
lemma nonpositive_collar_source_closed_foot (B : CollarBundle X) (c : BundleCollar B)
    (q : CollarParameters c.room.eps c.room.eta) (hcut : (q.2.1:ℝ) ≤ 0) :
    (collarSource B.center B.P.plumbing.radius c.room.eps c.room.eta q).1 ∈
      closedBall B.center B.P.plumbing.radius := by
  change dist (B.center+(B.P.plumbing.radius+(q.2.1:ℝ))*(q.1:ℂ)) B.center ≤ B.P.plumbing.radius
  rw [dist_eq_norm,collar_radial_norm B.center B.P.plumbing.radius _
    (c.room.radial_pos _ q.2.1.property)]
  linarith

variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)

lemma actual_supported_zero (tag : Bool) (z : ℂ) (hz : z ∈ familySource S C tag) :
    supportedFamilyEndpoint D B H Q P tag (z,0) = familyMap cap g tag z := by
  cases tag
  · change z ∈ C at hz
    change D.opposingFamily.H (taggedKAggregate D B H Q P.rooms P.single false (1,(z,0))) = g z
    rw [P.zero]
    exact D.opposingFamily.zero z (D.opposingFamily.source_contains hz)
  · change z ∈ S at hz
    change D.capFamily.H (taggedKAggregate D B H Q P.rooms P.single true (1,(z,0))) = cap z
    rw [P.zero]
    exact D.capFamily.zero z (D.capFamily.source_contains hz)

lemma actual_residual_zero_domain (tag : Bool) (z : ℂ) (hz : z ∈ familyResidual J tag) :
    (z,0) ∈ overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag := by
  cases tag
  · change z ∈ opposingResidual J at hz
    exact ⟨Cs.localization.refinements.opposing.room.coordinate.source_contains hz,
      mem_ball_self Cs.localization.common_pos⟩
  · change z ∈ capResidual J at hz
    exact ⟨Cs.localization.refinements.cap.room.coordinate.source_contains hz,
      mem_ball_self Cs.localization.common_pos⟩

lemma actual_core_zero_or_interior (hWhole : WholeSourceRecognition J) :
    originalCore cap g S C ⊆
      (residualZeroImage D B H Q P true ∪ residualZeroImage D B H Q P false) ∪ cellInteriors J := by
  intro x hx
  rcases original_core_residual_or_interior hWhole hx with (hc|ho)|hi
  · obtain ⟨z,hz,he⟩ := hc
    exact Or.inl (Or.inl ⟨z,hz,(actual_supported_zero D B H Q P true z hz.1).trans he⟩)
  · obtain ⟨z,hz,he⟩ := ho
    exact Or.inl (Or.inr ⟨z,hz,(actual_supported_zero D B H Q P false z hz.1).trans he⟩)
  · exact Or.inr hi

/-- EVERY actual Cs tube/CLOSED-cell overlap recovers original parameters.
Actual branch-cell identity transports the cell iff; positive radial geometry
puts p.1 in its genuine original CLOSED foot, hence INTERIOR original S/C. -/
lemma actual_overlap_source_interior (tag : Bool) (j : JointIndex cap g S C) (p : ℂ × ℂ)
    (hp : p ∈ overlapFamilyDomain D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
      (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements tag)
    (hx : supportedFamilyEndpoint D B H Q P tag p ∈ jointCells J.mixed J.capSelf J.opposingSelf j) :
    p.1 ∈ interior (familySource S C tag) := by
  obtain ⟨b,hTag,_hLarger,hEndpoint,hRecovered⟩ := Cs.localization.recovered tag j p hp hx
  let i : BranchIndex cap g S C := (j,b)
  obtain ⟨q,hpq,_hWindow,_hChart,hCell,_hFrontier⟩ := hRecovered
  have hc : endpointPhysical D B H Q P i p ∈ mixedCell (branchBundle D i (B i)).P := by
    rw [branch_cell_eq D i (B i),hEndpoint]
    exact hx
  have hcut : (q.2.1:ℝ) ≤ 0 := hCell.mp hc
  have hf : p.1 ∈ closedBall (branchBundle D i (B i)).center
      (branchBundle D i (B i)).P.plumbing.radius := by
    rw [hpq]
    exact nonpositive_collar_source_closed_foot (branchBundle D i (B i))
      (Cs.matching.separated.shrink i).collar (strictToClosed q) hcut
  rw [←hTag]
  exact original_closed_branch_foot_interior D B i p.1 hf

end Poincare4D.ActualSupportedSourceCoreControl
#print axioms Poincare4D.ActualSupportedSourceCoreControl.actual_overlap_source_interior
#print axioms Poincare4D.ActualSupportedSourceCoreControl.actual_core_zero_or_interior
