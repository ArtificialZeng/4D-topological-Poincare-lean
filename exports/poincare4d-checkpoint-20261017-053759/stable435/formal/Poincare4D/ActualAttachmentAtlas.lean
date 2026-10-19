import Poincare4D.ActualEdgeNeighborhood
import Poincare4D.ActualInteriorNeighborhood
import Poincare4D.ActualAttachmentOffTrace
import Poincare4D.AttachmentEdgeHalfSpace
import Poincare4D.CompactPlumbingManifold

/-! A complete topological four-dimensional half-space atlas on the actual
ordinary one-step plumbing attachment. All points are covered using actual
off-trace branches, Cartesian interior seams, and polar edge neighborhoods.
No atlas, coverage, or manifold structure on the attachment is an input. -/

noncomputable section
open scoped Manifold
set_option autoImplicit false

namespace Poincare4D.ActualAttachmentAtlas

open Set Metric Topology GlobalSelfPlumbing
open ActualAttachmentOffTrace

abbrev Model := EuclideanHalfSpace 4

/-- Pull an actual chart back along one open embedding and then transport
it through a second open embedding with the same genuine source. -/
def transportChart {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty Y]
    (f : Y → X) (hf : IsOpenEmbedding f) (g : Y → Z) (hg : IsOpenEmbedding g)
    (e : OpenPartialHomeomorph X Model) : OpenPartialHomeomorph Z Model :=
  ((hf.toOpenPartialHomeomorph f).trans e).lift_openEmbedding hg

theorem transportChart_mem {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty Y]
    (f : Y → X) (hf : IsOpenEmbedding f) (g : Y → Z) (hg : IsOpenEmbedding g)
    (e : OpenPartialHomeomorph X Model) (y : Y) (hy : f y ∈ e.source) :
    g y ∈ (transportChart f hf g hg e).source := by
  rw [transportChart,OpenPartialHomeomorph.lift_openEmbedding_source]
  refine ⟨y,?_,rfl⟩
  rw [OpenPartialHomeomorph.trans_source,IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact ⟨mem_univ _,hy⟩

theorem child_away_covered (p c : Bool) (x : ChildAway c) :
    ∃ e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      childAwayMap p c x ∈ e.source := by
  let : Nonempty (ChildAway c) := ⟨x⟩
  have hi : IsOpenEmbedding (Subtype.val : ChildAway c → Space c) :=
    (isClosedEmbedding_outerMark c).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨e,he⟩ := CompactPlumbingManifold.exists_chart c x.val
  exact ⟨transportChart _ hi _ (isOpenEmbedding_childAwayMap p c) e,
    transportChart_mem _ hi _ (isOpenEmbedding_childAwayMap p c) e x he⟩

theorem parent_away_covered (p c : Bool) (x : ParentAway p) :
    ∃ e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      parentAwayMap p c x ∈ e.source := by
  let : Nonempty (ParentAway p) := ⟨x⟩
  have hi : IsOpenEmbedding (Subtype.val : ParentAway p → Space p) :=
    (ActualPlumbingAttachment.isClosedEmbedding_attachingMap p).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  obtain ⟨e,he⟩ := CompactPlumbingManifold.exists_chart p x.val
  exact ⟨transportChart _ hi _ (isOpenEmbedding_parentAwayMap p c) e,
    transportChart_mem _ hi _ (isOpenEmbedding_parentAwayMap p c) e x he⟩

theorem edge_covered (p c : Bool) (a : OuterTorus) (ha : ‖(a.2:Plane)‖=normalRadius) :
    ∃ e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      ActualPlumbingAttachment.childInclusion p c (outerMark c a) ∈ e.source := by
  obtain ⟨u,v,z,hz⟩ := ActualAttachmentEdge.exists_edgeChart_at_edge p c a ha
  let : Nonempty (ActualAttachmentEdge.modelDomain p u v) := ⟨z⟩
  let hi := (ActualAttachmentEdge.isOpen_modelDomain p u v).isOpenEmbedding_subtypeVal
  let hg := ActualAttachmentEdge.isOpenEmbedding_edgeChart p c u v
  let e := AttachmentEdgeAtlas.edgeModel.toOpenPartialHomeomorph
  refine ⟨transportChart _ hi _ hg e,?_⟩
  have hmem := transportChart_mem _ hi _ hg e z (by trivial)
  exact hz ▸ hmem

theorem interior_seam_covered (p c : Bool) (a : OuterTorus) (ha : ‖(a.2:Plane)‖<normalRadius) :
    ∃ e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model,
      ActualPlumbingAttachment.childInclusion p c (outerMark c a) ∈ e.source := by
  obtain ⟨u,z,hz⟩ := ActualAttachmentInterior.exists_interiorChart_at_mark p c a ha
  let : Nonempty ActualAttachmentInterior.euclideanDomain := ⟨z⟩
  let hi := ActualAttachmentInterior.isOpen_euclideanDomain.isOpenEmbedding_subtypeVal
  let hg := ActualAttachmentInterior.isOpenEmbedding_interiorChart p c u
  refine ⟨transportChart _ hi _ hg InteriorHalfSpace.modelChart,?_⟩
  have hmem := transportChart_mem _ hi _ hg InteriorHalfSpace.modelChart z (by
    rw [InteriorHalfSpace.modelChart_source]
    exact mem_univ _)
  exact hz ▸ hmem

theorem trace_covered (p c : Bool) (q : ActualPlumbingAttachment.Next p c)
    (hq : q ∈ attachingTrace p c) :
    ∃ e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model, q ∈ e.source := by
  obtain ⟨a,rfl⟩ := hq
  by_cases ha : ‖(a.2:Plane)‖<normalRadius
  · exact interior_seam_covered p c a ha
  · have he : ‖(a.2:Plane)‖=normalRadius :=
      le_antisymm (mem_closedBall_zero_iff.mp a.2.2) (le_of_not_gt ha)
    exact edge_covered p c a he

/-- Complete coverage of the actual ordinary adjunction, including both
off-trace pieces, the disk-center seam, and every solid-torus edge point. -/
theorem exists_chart (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    ∃ e : OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model, q ∈ e.source := by
  rcases point_cases p c q with ⟨x,rfl⟩ | ⟨x,rfl⟩ | hq
  · exact child_away_covered p c x
  · exact parent_away_covered p c x
  · exact trace_covered p c q hq

def chosenChart (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    OpenPartialHomeomorph (ActualPlumbingAttachment.Next p c) Model :=
  Classical.choose (exists_chart p c q)

theorem chosenChart_mem_source (p c : Bool) (q : ActualPlumbingAttachment.Next p c) :
    q ∈ (chosenChart p c q).source := Classical.choose_spec (exists_chart p c q)

/-- The topology is the existing actual quotient topology. -/
@[instance_reducible]
def chartedSpace (p c : Bool) : ChartedSpace Model (ActualPlumbingAttachment.Next p c) where
  atlas := range (chosenChart p c)
  chartAt q := chosenChart p c q
  mem_chart_source q := chosenChart_mem_source p c q
  chart_mem_atlas q := mem_range_self q

theorem secondCountableSpace (p c : Bool) :
    SecondCountableTopology (ActualPlumbingAttachment.Next p c) := by
  let : ChartedSpace Model (ActualPlumbingAttachment.Next p c) := chartedSpace p c
  let : SecondCountableTopology Model := by
    change SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Model (ActualPlumbingAttachment.Next p c)

/-- This is a C⁰ topological manifold with boundary, without a claim of
positive differentiability or of the required handle framing. -/
theorem isManifold_zero (p c : Bool) :
    letI := chartedSpace p c
    IsManifold (𝓡∂ 4) 0 (ActualPlumbingAttachment.Next p c) := by
  infer_instance

end Poincare4D.ActualAttachmentAtlas
