import SupportedOpenUnionTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOpenUnionHomotopy
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalAttachingCollar
open ActualOriginalOpenWindows ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate
open ActualResidualFamilyPhysicalRoom ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap
open ActualSupportedCrossOverlapScaling ActualNativeCellCollapse ActualOriginalOpenNeighborhood
open ActualSupportedSourceCoreControl
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}


/-- The SAME stored closed-cell collapse preserves the actual ambient INTERIOR.
The open-polydisk preservation is the already compiled NativeCrossCollapse field. -/
lemma stored_cell_interior_maps (F : JointCellCollapse J) (A : JointCellInteriors J)
    (j : JointIndex cap g S C) (t : I) (x : X)
    (hx : x ∈ interior (jointCells J.mixed J.capSelf J.opposingSelf j)) :
    (F.homotopy j (t,⟨x,interior_subset hx⟩)).val ∈
      interior (jointCells J.mixed J.capSelf J.opposingSelf j) := by
  obtain ⟨N⟩ := nativeCrossCollapseTarget_holds
  have hxModel : cellChart J j x ∈ openPolydisk (cellRadius J j) := by
    rw [← A.toModel_apply j ⟨x,hx⟩]
    exact (A.toModel j ⟨x,hx⟩).property
  have hOpen : crossHomotopy ((t:ℝ),cellChart J j x) ∈ openPolydisk (cellRadius J j) :=
    N.open_maps (cellRadius J j) ⟨t.property,hxModel⟩
  let v : openPolydisk (cellRadius J j) := ⟨crossHomotopy ((t:ℝ),cellChart J j x),hOpen⟩
  let y := (A.toModel j).symm v
  have hy : cellChart J j y.val = v.val :=
    (A.toModel_apply j y).symm.trans (congrArg Subtype.val ((A.toModel j).apply_symm_apply v))
  have he : F.homotopy j (t,⟨x,interior_subset hx⟩) = ⟨y.val,interior_subset y.property⟩ := by
    apply (F.models.toModel j).injective
    apply Subtype.ext
    rw [F.models.value,F.models.value,F.chart_formula,hy]
  exact he ▸ y.property

/-- Joint continuous restriction of the SAME cell homotopy to its interior. -/
def storedInteriorHomotopy (F : JointCellCollapse J) (A : JointCellInteriors J)
    (j : JointIndex cap g S C) :
    I × interior (jointCells J.mixed J.capSelf J.opposingSelf j) →
      interior (jointCells J.mixed J.capSelf J.opposingSelf j) :=
  fun q => ⟨(F.homotopy j (q.1,⟨q.2.val,interior_subset q.2.property⟩)).val,
    stored_cell_interior_maps F A j q.1 q.2.val q.2.property⟩

lemma stored_interior_joint_continuous (F : JointCellCollapse J) (A : JointCellInteriors J)
    (j : JointIndex cap g S C) : Continuous (storedInteriorHomotopy F A j) := by
  have hi : Continuous (fun x : interior (jointCells J.mixed J.capSelf J.opposingSelf j) =>
      (⟨x.val,interior_subset x.property⟩ : jointCells J.mixed J.capSelf J.opposingSelf j)) :=
    continuous_subtype_val.subtype_mk _
  exact ((F.continuous j).comp (continuous_fst.prodMk (hi.comp continuous_snd))).subtype_val.subtype_mk _

end Poincare4D.ActualSupportedOpenUnionHomotopy
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.stored_cell_interior_maps
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.stored_interior_joint_continuous
