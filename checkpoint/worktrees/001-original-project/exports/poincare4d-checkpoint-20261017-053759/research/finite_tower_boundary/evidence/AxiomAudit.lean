import CompatibleAdjunctionTransfer
import Poincare4D.FiniteTowerAtlas
import Poincare4D.ActualAttachmentBoundaryAtlas

/-! Literal finite-stage boundaries and compatible charts, constructed over
the existing actual signed plumbing recursion. The only recursively stored
new object is an explicit subset, with the two strict attaching interiors
deleted. Boundary identification and chart coverage are proved below. -/

noncomputable section
set_option autoImplicit false
open scoped Manifold

namespace Poincare4D.FiniteActualTower.Boundary

open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open DifferentialGeometry.Topology HalfSpaceBoundaryRestriction

abbrev Model := EuclideanHalfSpace 4

def physicalBoundary (sign : ℕ → Bool) : (n : ℕ) → Set (Linear.Stage sign n)
  | 0 => boundarySet (sign 0)
  | n + 1 => MarkedAdjunctionBoundary.quotientSet (outerMark (sign (n + 1)))
      (Linear.attachingMap sign n) (ActualAttachmentBoundary.keptChild (sign (n + 1)))
      (physicalBoundary sign n \ Linear.attachingMap sign n '' ActualAttachmentBoundary.markInterior)

def keptParent (sign : ℕ → Bool) (n : ℕ) : Set (Linear.Stage sign n) :=
  physicalBoundary sign n \ Linear.attachingMap sign n '' ActualAttachmentBoundary.markInterior

theorem physicalBoundary_zero (sign : ℕ → Bool) :
    physicalBoundary sign 0 = boundarySet (sign 0) := rfl

theorem physicalBoundary_succ (sign : ℕ → Bool) (n : ℕ) :
    physicalBoundary sign (n + 1) =
      MarkedAdjunctionBoundary.quotientSet (outerMark (sign (n + 1)))
        (Linear.attachingMap sign n) (ActualAttachmentBoundary.keptChild (sign (n + 1)))
        (keptParent sign n) := rfl

theorem openChild_mem_boundary_iff (sign : ℕ → Bool) (n : ℕ) :
    ∀ y : OpenChild.Away sign n,
      OpenChild.inclusion sign n y ∈ physicalBoundary sign n ↔ y.val ∈ boundarySet (sign n) := by
  induction n with
  | zero => intro y; rfl
  | succ n ih =>
    have hY (a : OuterTorus) : Linear.attachingMap sign n a ∈ keptParent sign n ↔
        ‖(a.2 : Plane)‖ = normalRadius := by
      have hb : Linear.attachingMap sign n a ∈ physicalBoundary sign n :=
        (ih (OpenChild.mark sign n a)).mpr (ActualAttachmentBoundary.attachMap_mem_boundary (sign n) a)
      have hr : Linear.attachingMap sign n a ∈
          Linear.attachingMap sign n '' ActualAttachmentBoundary.markInterior ↔
          a ∈ ActualAttachmentBoundary.markInterior :=
        (Linear.isClosedEmbedding_attachingMap sign n).injective.mem_set_image
      change (Linear.attachingMap sign n a ∈ physicalBoundary sign n ∧
        Linear.attachingMap sign n a ∉ _) ↔ _
      rw [hr, and_iff_right hb]
      change ¬ ‖(a.2 : Plane)‖ < normalRadius ↔ _
      exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.mp a.2.property) (le_of_not_gt h),
        fun h => h.not_lt⟩
    intro y
    have hm := MarkedAdjunctionBoundary.cell_mem_iff (outerMark (sign (n + 1)))
      (Linear.attachingMap sign n) (isClosedEmbedding_outerMark (sign (n + 1))).injective
      (Linear.isClosedEmbedding_attachingMap sign n).injective
      (ActualAttachmentBoundary.keptChild (sign (n + 1))) (keptParent sign n)
      {a : OuterTorus | ‖(a.2 : Plane)‖ = normalRadius}
      (ActualAttachmentBoundary.outerMark_mem_keptChild_iff (sign (n + 1))) hY y.val
    change OpenChild.inclusion sign (n + 1) y ∈ physicalBoundary sign (n + 1) ↔ _ at hm
    refine hm.trans ?_
    change (y.val ∈ boundarySet (sign (n + 1)) ∧
      y.val ∉ ActualAttachmentBoundary.removedChild (sign (n + 1))) ↔ _
    exact and_iff_left (fun ⟨a, _, ha⟩ => y.property ⟨a, ha⟩)

theorem attachingMap_mem_boundary (sign : ℕ → Bool) (n : ℕ) (a : OuterTorus) :
    Linear.attachingMap sign n a ∈ physicalBoundary sign n :=
  (openChild_mem_boundary_iff sign n (OpenChild.mark sign n a)).mpr
    (ActualAttachmentBoundary.attachMap_mem_boundary (sign n) a)

theorem keptParent_trace_iff (sign : ℕ → Bool) (n : ℕ) (a : OuterTorus) :
    Linear.attachingMap sign n a ∈ keptParent sign n ↔ ‖(a.2 : Plane)‖ = normalRadius := by
  have hr : Linear.attachingMap sign n a ∈
      Linear.attachingMap sign n '' ActualAttachmentBoundary.markInterior ↔
      a ∈ ActualAttachmentBoundary.markInterior :=
    (Linear.isClosedEmbedding_attachingMap sign n).injective.mem_set_image
  change (Linear.attachingMap sign n a ∈ physicalBoundary sign n ∧
    Linear.attachingMap sign n a ∉ _) ↔ _
  rw [hr, and_iff_right (attachingMap_mem_boundary sign n a)]
  change ¬ ‖(a.2 : Plane)‖ < normalRadius ↔ _
  exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.mp a.2.property) (le_of_not_gt h),
    fun h => h.not_lt⟩

theorem lastInclusion_succ_mem_boundary_iff (sign : ℕ → Bool) (n : ℕ)
    (b : Space (sign (n + 1))) :
    Linear.lastInclusion sign (n + 1) b ∈ physicalBoundary sign (n + 1) ↔
      b ∈ ActualAttachmentBoundary.keptChild (sign (n + 1)) :=
  MarkedAdjunctionBoundary.cell_mem_iff (outerMark (sign (n + 1)))
    (Linear.attachingMap sign n) (isClosedEmbedding_outerMark (sign (n + 1))).injective
    (Linear.isClosedEmbedding_attachingMap sign n).injective
    (ActualAttachmentBoundary.keptChild (sign (n + 1))) (keptParent sign n)
    {a : OuterTorus | ‖(a.2 : Plane)‖ = normalRadius}
    (ActualAttachmentBoundary.outerMark_mem_keptChild_iff (sign (n + 1)))
    (keptParent_trace_iff sign n) b

theorem step_mem_boundary_iff (sign : ℕ → Bool) (n : ℕ) (x : Linear.Stage sign n) :
    Linear.step sign n x ∈ physicalBoundary sign (n + 1) ↔ x ∈ keptParent sign n :=
  MarkedAdjunctionBoundary.lower_mem_iff (outerMark (sign (n + 1)))
    (Linear.attachingMap sign n) (isClosedEmbedding_outerMark (sign (n + 1))).injective
    (Linear.isClosedEmbedding_attachingMap sign n).injective
    (ActualAttachmentBoundary.keptChild (sign (n + 1))) (keptParent sign n)
    {a : OuterTorus | ‖(a.2 : Plane)‖ = normalRadius}
    (ActualAttachmentBoundary.outerMark_mem_keptChild_iff (sign (n + 1)))
    (keptParent_trace_iff sign n) x

theorem preimage_physicalBoundary (sign : ℕ → Bool) (n : ℕ) :
    adjunctionMk (outerMark (sign (n + 1))) (Linear.attachingMap sign n) ⁻¹'
      physicalBoundary sign (n + 1) =
      Sum.inl '' ActualAttachmentBoundary.keptChild (sign (n + 1)) ∪
        Sum.inr '' keptParent sign n :=
  MarkedAdjunctionBoundary.preimage_quotientSet (outerMark (sign (n + 1)))
    (Linear.attachingMap sign n) (isClosedEmbedding_outerMark (sign (n + 1))).injective
    (Linear.isClosedEmbedding_attachingMap sign n).injective
    (ActualAttachmentBoundary.keptChild (sign (n + 1))) (keptParent sign n)
    {a : OuterTorus | ‖(a.2 : Plane)‖ = normalRadius}
    (ActualAttachmentBoundary.outerMark_mem_keptChild_iff (sign (n + 1)))
    (keptParent_trace_iff sign n)

theorem common_parent_mem_iff (sign : ℕ → Bool) (n : ℕ) (y : OpenChild.Away sign n) :
    y.val ∈ ActualAttachmentBoundary.keptParent (sign n) ↔
      OpenChild.inclusion sign n y ∈ keptParent sign n := by
  have hremove : y.val ∈ ActualAttachmentBoundary.removedParent (sign n) ↔
      OpenChild.inclusion sign n y ∈
        Linear.attachingMap sign n '' ActualAttachmentBoundary.markInterior := by
    constructor
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha, congrArg (Linear.lastInclusion sign n) he⟩
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha, (Linear.isClosedEmbedding_lastInclusion sign n).injective he⟩
  change (y.val ∈ boundarySet (sign n) ∧ y.val ∉ _) ↔
    (OpenChild.inclusion sign n y ∈ physicalBoundary sign n ∧ _)
  rw [openChild_mem_boundary_iff, hremove]

theorem parent_away_mem_iff (sign : ℕ → Bool) (n : ℕ) (x : Linear.Stage sign n)
    (hx : x ∉ range (Linear.attachingMap sign n)) :
    x ∈ keptParent sign n ↔ x ∈ physicalBoundary sign n := by
  exact and_iff_left (fun ⟨a, _, ha⟩ => hx ⟨a, ha⟩)

theorem step_boundary_iff_of_not_mem_attachingMap (sign : ℕ → Bool) (n : ℕ)
    (x : Linear.Stage sign n) (hx : x ∉ range (Linear.attachingMap sign n)) :
    Linear.step sign n x ∈ physicalBoundary sign (n + 1) ↔ x ∈ physicalBoundary sign n :=
  (step_mem_boundary_iff sign n x).trans (parent_away_mem_iff sign n x hx)

theorem exists_compatible_chart (sign : ℕ → Bool) (n : ℕ) :
    ∀ x : Linear.Stage sign n,
      ∃ e : OpenPartialHomeomorph (Linear.Stage sign n) Model,
        x ∈ e.source ∧ Compatible e (physicalBoundary sign n) := by
  induction n with
  | zero => exact BoundaryCompatibleAtlas.exists_chart (sign 0)
  | succ n ih =>
    intro x
    have hp : IsOpenEmbedding (Subtype.val : OpenChild.Away sign n → Space (sign n)) :=
      (isClosedEmbedding_outerMark (sign n)).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
    exact CompatibleAdjunctionTransfer.exists_compatible_chart
      (outerMark (sign (n + 1))) (ActualPlumbingAttachment.attachingMap (sign n))
      (Linear.attachingMap sign n) (OpenChild.mark sign n)
      (Subtype.val : OpenChild.Away sign n → Space (sign n)) (OpenChild.inclusion sign n)
      (fun _ => rfl) (OpenChild.inclusion_mark sign n)
      hp (OpenChild.isOpenEmbedding_inclusion sign n)
      (isClosedEmbedding_outerMark (sign (n + 1))).injective
      (ActualPlumbingAttachment.isClosedEmbedding_attachingMap (sign n)).injective
      (Linear.isClosedEmbedding_attachingMap sign n).injective
      (Linear.isClosedEmbedding_attachingMap sign n).isClosed_range
      (ActualAttachmentBoundary.keptChild (sign (n + 1)))
      (ActualAttachmentBoundary.keptParent (sign n)) (keptParent sign n)
      (physicalBoundary sign n) {a : OuterTorus | ‖(a.2 : Plane)‖ = normalRadius}
      (ActualAttachmentBoundary.outerMark_mem_keptChild_iff (sign (n + 1)))
      (ActualAttachmentBoundary.attachMap_mem_keptParent_iff (sign n))
      (keptParent_trace_iff sign n) (common_parent_mem_iff sign n)
      (parent_away_mem_iff sign n) ih
      (ActualAttachmentBoundary.exists_compatible_chart (sign n) (sign (n + 1))) x

def boundaryChart (sign : ℕ → Bool) (n : ℕ) (x : Linear.Stage sign n) :
    OpenPartialHomeomorph (Linear.Stage sign n) Model :=
  Classical.choose (exists_compatible_chart sign n x)

theorem boundaryChart_mem_source (sign : ℕ → Bool) (n : ℕ) (x : Linear.Stage sign n) :
    x ∈ (boundaryChart sign n x).source := (Classical.choose_spec (exists_compatible_chart sign n x)).1

theorem boundaryChart_compatible (sign : ℕ → Bool) (n : ℕ) (x : Linear.Stage sign n) :
    Compatible (boundaryChart sign n x) (physicalBoundary sign n) :=
  (Classical.choose_spec (exists_compatible_chart sign n x)).2

@[instance_reducible]
def boundaryChartedSpace (sign : ℕ → Bool) (n : ℕ) : ChartedSpace Model (Linear.Stage sign n) where
  atlas := range (boundaryChart sign n)
  chartAt x := boundaryChart sign n x
  mem_chart_source x := boundaryChart_mem_source sign n x
  chart_mem_atlas x := mem_range_self x

theorem isBoundaryPoint_iff (sign : ℕ → Bool) (n : ℕ) (x : Linear.Stage sign n) :
    letI := boundaryChartedSpace sign n
    (𝓡∂ 4).IsBoundaryPoint x ↔ x ∈ physicalBoundary sign n := by
  let : ChartedSpace Model (Linear.Stage sign n) := boundaryChartedSpace sign n
  change (boundaryChart sign n x x).val ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (boundaryChart sign n x x).val 0 ↔ _
  simpa only [eq_comm] using
    boundaryChart_compatible sign n x x (boundaryChart_mem_source sign n x)

theorem manifoldBoundary_eq (sign : ℕ → Bool) (n : ℕ) :
    letI := boundaryChartedSpace sign n
    (𝓡∂ 4).boundary (Linear.Stage sign n) = physicalBoundary sign n := by
  let : ChartedSpace Model (Linear.Stage sign n) := boundaryChartedSpace sign n
  ext x
  exact isBoundaryPoint_iff sign n x

theorem isManifold_zero (sign : ℕ → Bool) (n : ℕ) :
    letI := boundaryChartedSpace sign n
    IsManifold (𝓡∂ 4) 0 (Linear.Stage sign n) := by
  infer_instance

/-- Closedness is derived from actual whole-source zero-normal charts,
without invoking a positive-regularity manifold theorem. -/
theorem isClosed_physicalBoundary (sign : ℕ → Bool) (n : ℕ) :
    IsClosed (physicalBoundary sign n) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨e, he, hcomp⟩ := exists_compatible_chart sign n x
  let Z : Set Model := {z | z.val 0 = 0}
  have hZ : IsClosed Z :=
    isClosed_eq (by fun_prop : Continuous (fun z : Model => z.val 0)) continuous_const
  refine ⟨e.source ∩ e ⁻¹' Zᶜ, ?_, e.continuousOn.isOpen_inter_preimage e.open_source
    hZ.isOpen_compl, ?_⟩
  · intro y hy
    exact fun hb => hy.2 ((hcomp y hy.1).mpr hb)
  · exact ⟨he, fun hz => hx ((hcomp x he).mp hz)⟩

end Poincare4D.FiniteActualTower.Boundary

#print axioms Poincare4D.CompatibleAdjunctionTransfer.mapped_mem_iff
#print axioms Poincare4D.CompatibleAdjunctionTransfer.exists_compatible_chart_cell
#print axioms Poincare4D.CompatibleAdjunctionTransfer.exists_compatible_chart
#print axioms Poincare4D.FiniteActualTower.Boundary.Model
#print axioms Poincare4D.FiniteActualTower.Boundary.physicalBoundary
#print axioms Poincare4D.FiniteActualTower.Boundary.keptParent
#print axioms Poincare4D.FiniteActualTower.Boundary.physicalBoundary_zero
#print axioms Poincare4D.FiniteActualTower.Boundary.physicalBoundary_succ
#print axioms Poincare4D.FiniteActualTower.Boundary.openChild_mem_boundary_iff
#print axioms Poincare4D.FiniteActualTower.Boundary.attachingMap_mem_boundary
#print axioms Poincare4D.FiniteActualTower.Boundary.keptParent_trace_iff
#print axioms Poincare4D.FiniteActualTower.Boundary.lastInclusion_succ_mem_boundary_iff
#print axioms Poincare4D.FiniteActualTower.Boundary.step_mem_boundary_iff
#print axioms Poincare4D.FiniteActualTower.Boundary.preimage_physicalBoundary
#print axioms Poincare4D.FiniteActualTower.Boundary.common_parent_mem_iff
#print axioms Poincare4D.FiniteActualTower.Boundary.parent_away_mem_iff
#print axioms Poincare4D.FiniteActualTower.Boundary.step_boundary_iff_of_not_mem_attachingMap
#print axioms Poincare4D.FiniteActualTower.Boundary.exists_compatible_chart
#print axioms Poincare4D.FiniteActualTower.Boundary.boundaryChart
#print axioms Poincare4D.FiniteActualTower.Boundary.boundaryChart_mem_source
#print axioms Poincare4D.FiniteActualTower.Boundary.boundaryChart_compatible
#print axioms Poincare4D.FiniteActualTower.Boundary.boundaryChartedSpace
#print axioms Poincare4D.FiniteActualTower.Boundary.isBoundaryPoint_iff
#print axioms Poincare4D.FiniteActualTower.Boundary.manifoldBoundary_eq
#print axioms Poincare4D.FiniteActualTower.Boundary.isManifold_zero
#print axioms Poincare4D.FiniteActualTower.Boundary.isClosed_physicalBoundary
