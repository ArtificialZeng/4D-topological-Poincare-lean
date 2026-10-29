import EndpointMatchingCollarCore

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
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)

/-- Append smaller collar metadata; retain EXACT old H.V and the old original
bundle/core/physical maps. Original H in the supported family is untouched. -/
def appendSeparatedCollars (H : SeparatedOriginalCollars D B)
    (shrinks : ∀ i,ControlledCollarShrink (branchBundle D i (B i)) (H.V i)) :
    SeparatedOriginalCollars D B := by
  let : Finite (BranchIndex cap g S C) := H.index_finite
  have hImage : ∀ i,range (bundleMap (branchBundle D i (B i))
      (shrinks i).collar.room.eps (shrinks i).collar.room.eta) ⊆ H.V i := by
    intro i y hy
    obtain ⟨p,rfl⟩ := hy
    exact (shrinks i).image_in (mem_univ p)
  exact {
    index_finite := H.index_finite
    core_compact := H.core_compact
    core_disjoint := H.core_disjoint
    V := H.V
    V_open := H.V_open
    core_in := H.core_in
    V_disjoint := H.V_disjoint
    shrink := shrinks
    images_disjoint := fun i j hij => (H.V_disjoint hij).mono (hImage i) (hImage j)
    compact_support := isCompact_iUnion (fun i => (shrinks i).collar.compact)
  }

lemma append_separated_V (H : SeparatedOriginalCollars D B)
    (shrinks : ∀ i,ControlledCollarShrink (branchBundle D i (B i)) (H.V i)) :
    (appendSeparatedCollars D B H shrinks).V = H.V := rfl

variable (N : SeparatedOriginalCollars D B) (W : FiniteAttachingWindows D B N)

/-- The actual strict inverse of the proved ambient-open recognition. -/
lemma matching_parameter_value (i : BranchIndex cap g S C) (y : oldWindow N i) :
    strictWindowMap (branchBundle D i (B i)) (N.shrink i).collar
      (matchingParameter D B N W i y) = y.val := by
  have h := congrArg Subtype.val ((W.recognition i).homeomorph.apply_symm_apply y)
  exact ((W.recognition i).homeomorph_apply (matchingParameter D B N W i y)).symm.trans h

include W in
lemma matching_circle_image_in_window (i : BranchIndex cap g S C) :
    (branchBundle D i (B i)).d '' sourceBranchCircle D B i ⊆ oldWindow N i := by
  change (branchBundle D i (B i)).d ''
    sphere (branchBundle D i (B i)).center (branchBundle D i (B i)).P.plumbing.radius ⊆ _
  rw [←bundle_core_range]
  exact (W.recognition i).core_inside

lemma matching_inverse_native_chart (i : BranchIndex cap g S C) (y : oldWindow N i) :
    (branchBundle D i (B i)).P.plumbing.normalForm.chart y.val =
      (outputNormalization (branchBundle D i (B i)).side).symm
        ((((branchBundle D i (B i)).P.plumbing.radius+
          ((matchingParameter D B N W i y).2.1:ℝ)):ℂ)*((matchingParameter D B N W i y).1:ℂ),
          centerNormal (branchBundle D i (B i)).selected.foot
            (matchingParameter D B N W i y).2.2.val) := by
  have h := (W.recognition i).native_chart_mark (matchingParameter D B N W i y)
  rw [matching_parameter_value D B N W i y] at h
  exact h

lemma matching_inverse_cell (i : BranchIndex cap g S C) (y : oldWindow N i) :
    y.val ∈ mixedCell (branchBundle D i (B i)).P ↔ ((matchingParameter D B N W i y).2.1:ℝ) ≤ 0 := by
  have h := (W.recognition i).physical_side (matchingParameter D B N W i y)
  rw [matching_parameter_value D B N W i y] at h
  exact h

lemma matching_inverse_frontier (i : BranchIndex cap g S C) (y : oldWindow N i) :
    y.val ∈ frontier (mixedCell (branchBundle D i (B i)).P) ↔
      ((matchingParameter D B N W i y).2.1:ℝ) = 0 := by
  have h := (W.recognition i).physical_frontier (matchingParameter D B N W i y)
  rw [matching_parameter_value D B N W i y] at h
  exact h

end Poincare4D.ActualSupportedEndpointMatchingWindows
#print axioms Poincare4D.ActualSupportedEndpointMatchingWindows.matching_parameter_value
#print axioms Poincare4D.ActualSupportedEndpointMatchingWindows.matching_inverse_frontier
