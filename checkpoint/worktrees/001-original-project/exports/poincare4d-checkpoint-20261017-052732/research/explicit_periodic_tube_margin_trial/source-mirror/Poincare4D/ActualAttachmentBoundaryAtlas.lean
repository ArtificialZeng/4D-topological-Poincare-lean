import Poincare4D.BoundaryChartTransport
import Poincare4D.InteriorBoundaryCoordinates
import Poincare4D.EdgeBoundaryCoordinates

/-! A complete half-space atlas on the actual two-block ordinary attachment
whose entire chart sources identify normal zero with the retained physical
boundary. No atlas coverage or boundary-compatibility premise is assumed. -/
noncomputable section
open scoped Manifold
set_option autoImplicit false
namespace Poincare4D.ActualAttachmentBoundary
open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open ActualAttachmentAtlas HalfSpaceBoundaryRestriction ActualAttachmentOffTrace

theorem child_away_compatible_covered (p c : Bool) (x : ChildAway c) :
    ∃e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      childAwayMap p c x∈e.source ∧ Compatible e (physicalBoundary p c) := by
  let : Nonempty (ChildAway c) := ⟨x⟩
  have hi : IsOpenEmbedding (Subtype.val : ChildAway c→Space c) :=
    (isClosedEmbedding_outerMark c).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨e,he,hcomp⟩ := BoundaryCompatibleAtlas.exists_chart c x.val
  refine ⟨transportChart _ hi _ (isOpenEmbedding_childAwayMap p c) e,
    transportChart_mem _ hi _ (isOpenEmbedding_childAwayMap p c) e x he,?_⟩
  apply transportChart_compatible
  intro y hy
  exact (hcomp y.val hy).trans (childAway_mem_iff p c y).symm

theorem parent_away_compatible_covered (p c : Bool) (x : ParentAway p) :
    ∃e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      parentAwayMap p c x∈e.source ∧ Compatible e (physicalBoundary p c) := by
  let : Nonempty (ParentAway p) := ⟨x⟩
  have hi : IsOpenEmbedding (Subtype.val : ParentAway p→Space p) :=
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap p).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨e,he,hcomp⟩ := BoundaryCompatibleAtlas.exists_chart p x.val
  refine ⟨transportChart _ hi _ (isOpenEmbedding_parentAwayMap p c) e,
    transportChart_mem _ hi _ (isOpenEmbedding_parentAwayMap p c) e x he,?_⟩
  apply transportChart_compatible
  intro y hy
  exact (hcomp y.val hy).trans (parentAway_mem_iff p c y).symm

theorem edge_compatible_covered (p c : Bool) (a : OuterTorus) (ha : ‖(a.2:Plane)‖=normalRadius) :
    ∃e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      ActualPlumbingAttachment.childInclusion p c (outerMark c a)∈e.source ∧
        Compatible e (physicalBoundary p c) := by
  obtain ⟨u,v,z,hz⟩ := ActualAttachmentEdge.exists_edgeChart_at_edge p c a ha
  let : Nonempty (ActualAttachmentEdge.modelDomain p u v) := ⟨z⟩
  let hi := (ActualAttachmentEdge.isOpen_modelDomain p u v).isOpenEmbedding_subtypeVal
  let hg := ActualAttachmentEdge.isOpenEmbedding_edgeChart p c u v
  let e := AttachmentEdgeAtlas.edgeModel.toOpenPartialHomeomorph
  refine ⟨transportChart _ hi _ hg e,?_,?_⟩
  · exact hz ▸ transportChart_mem _ hi _ hg e z (by trivial)
  · apply transportChart_compatible
    intro y _
    exact edgeChart_boundary_iff p c u v y

theorem interior_compatible_covered (p c : Bool) (a : OuterTorus) (ha : ‖(a.2:Plane)‖<normalRadius) :
    ∃e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      ActualPlumbingAttachment.childInclusion p c (outerMark c a)∈e.source ∧
        Compatible e (physicalBoundary p c) := by
  obtain ⟨u,z,hz⟩ := ActualAttachmentInterior.exists_interiorChart_at_mark p c a ha
  let : Nonempty ActualAttachmentInterior.euclideanDomain := ⟨z⟩
  let hi := ActualAttachmentInterior.isOpen_euclideanDomain.isOpenEmbedding_subtypeVal
  let hg := ActualAttachmentInterior.isOpenEmbedding_interiorChart p c u
  refine ⟨transportChart _ hi _ hg InteriorHalfSpace.modelChart,?_,?_⟩
  · exact hz ▸ transportChart_mem _ hi _ hg InteriorHalfSpace.modelChart z (by
      rw [InteriorHalfSpace.modelChart_source]
      exact mem_univ _)
  · apply transportChart_compatible
    intro y _
    have hp : 0<(InteriorHalfSpace.modelChart y.val).val 0 := Real.exp_pos _
    have hn := interiorChart_not_boundary p c u y
    exact iff_of_false (ne_of_gt hp) hn

/-- Both off-trace pieces, every disk-interior seam and every attaching edge
have actual charts with whole-source physical-boundary compatibility. -/
theorem exists_compatible_chart (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    ∃e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      q∈e.source ∧ Compatible e (physicalBoundary p c) := by
  rcases point_cases p c q with ⟨x,rfl⟩ | ⟨x,rfl⟩ | ⟨a,rfl⟩
  · exact child_away_compatible_covered p c x
  · exact parent_away_compatible_covered p c x
  · by_cases ha : ‖(a.2:Plane)‖<normalRadius
    · exact interior_compatible_covered p c a ha
    · exact edge_compatible_covered p c a
        (le_antisymm (mem_closedBall_zero_iff.mp a.2.2) (le_of_not_gt ha))

def boundaryChart (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model :=
  Classical.choose (exists_compatible_chart p c q)

theorem boundaryChart_mem_source (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    q∈(boundaryChart p c q).source := (Classical.choose_spec (exists_compatible_chart p c q)).1

theorem boundaryChart_compatible (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    Compatible (boundaryChart p c q) (physicalBoundary p c) :=
  (Classical.choose_spec (exists_compatible_chart p c q)).2

@[instance_reducible]
def boundaryChartedSpace (p c : Bool) : ChartedSpace Model (ActualPlumbingAttachment.Next p c) where
  atlas := range (boundaryChart p c)
  chartAt q := boundaryChart p c q
  mem_chart_source q := boundaryChart_mem_source p c q
  chart_mem_atlas q := mem_range_self q

theorem isBoundaryPoint_iff (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    letI := boundaryChartedSpace p c
    (𝓡∂ 4).IsBoundaryPoint q ↔ q∈physicalBoundary p c := by
  let : ChartedSpace Model (ActualPlumbingAttachment.Next p c) := boundaryChartedSpace p c
  change (boundaryChart p c q q).val∈frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0=(boundaryChart p c q q).val 0 ↔ _
  simpa only [eq_comm] using boundaryChart_compatible p c q q (boundaryChart_mem_source p c q)

theorem manifoldBoundary_eq (p c : Bool) :
    letI := boundaryChartedSpace p c
    (𝓡∂ 4).boundary (ActualPlumbingAttachment.Next p c)=physicalBoundary p c := by
  let : ChartedSpace Model (ActualPlumbingAttachment.Next p c) := boundaryChartedSpace p c
  ext q
  exact isBoundaryPoint_iff p c q

theorem isManifold_zero (p c : Bool) :
    letI := boundaryChartedSpace p c
    IsManifold (𝓡∂ 4) 0 (ActualPlumbingAttachment.Next p c) := by
  infer_instance
end Poincare4D.ActualAttachmentBoundary
