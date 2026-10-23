import CorrectedAtlasCommon
import CorrectedFiniteAtlasTarget

/-!
# CL-ACTUAL-CORRECTED-FINITE-ATLAS, checkpoint (c): full cover, the frozen target, consequences

Every point of `CorrectedNext sign count childSign` falls in one of three cases (`AdjunctionOffTrace.point_cases`):
- a child-away point gets the child block's own boundary atlas, transported through the actual open embedding off
  the corrected trace;
- a parent-away point gets the parent block's own atlas, transported off the explicit trace;
- a point on the whole trace, edges and rim included, gets the canonical single-generator chart, transported through
  the common coordinates of checkpoint (b).

Compatibility with root's literal `retainedBoundary` is proved on each WHOLE chart source. `n = 0` and zero-kink
children are not special cases. The chosen `ChartedSpace`, `IsManifold (𝓡∂ 4) 0` and manifold boundary =
`retainedBoundary` are derived from the frozen target's producer.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
namespace Poincare4D.ActualCorrectedFiniteAtlasProof
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction ActualAttachmentAtlas
open CoreFramedTubeBridge
open ActualCorrectedFiniteAtlasCommon (cell_mem_retained_iff lower_mem_retained_iff trace_compatible_covered)
variable {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool)

/-! ## Off the whole trace: the original finite blocks' own boundary atlases -/

section ChildOnly
variable {count}

theorem mem_range_correctedChildMark_iff (k : Fin n) (x : FiniteKinkPlumbing.Space (childSign k)) :
    (⟨k,x⟩ : FiniteKinkMarkedAttachment.Children childSign) ∈ range (correctedChildMark childSign) ↔
      x ∈ range (FiniteKinkPlumbing.outerMark (childSign k)) := by
  constructor
  · rintro ⟨⟨j,a⟩,h⟩
    have hjk : j = k := congrArg Sigma.fst h
    subst j
    exact ⟨FiniteCorrectedOuterMark.markingTwist (childSign k) a,eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨a,rfl⟩
    refine ⟨⟨k,(FiniteCorrectedOuterMark.markingTwist (childSign k)).symm a⟩,?_⟩
    change (⟨k,FiniteKinkPlumbing.outerMark (childSign k) (FiniteCorrectedOuterMark.markingTwist (childSign k)
      ((FiniteCorrectedOuterMark.markingTwist (childSign k)).symm a))⟩ : FiniteKinkMarkedAttachment.Children childSign) = _
    rw [Homeomorph.apply_symm_apply]

theorem isClosed_range_correctedChildMark : IsClosed (range (correctedChildMark childSign)) :=
  (isCompact_range (continuous_correctedChildMark childSign)).isClosed

abbrev ChildAway (k : Fin n) := (range (FiniteKinkPlumbing.outerMark (childSign k)))ᶜ

def childAwayInChildrenAway (k : Fin n) : ChildAway childSign k → AdjunctionOffTrace.CellAway (correctedChildMark childSign) :=
  fun x => ⟨⟨k,x.val⟩,fun h => x.2 ((mem_range_correctedChildMark_iff childSign k x.val).mp h)⟩

theorem isOpenEmbedding_childAwayInChildrenAway (k : Fin n) :
    IsOpenEmbedding (childAwayInChildrenAway childSign k) := by
  apply IsOpenEmbedding.of_comp _ (isClosed_range_correctedChildMark childSign).isOpen_compl.isOpenEmbedding_subtypeVal
  exact (@IsOpenEmbedding.sigmaMk (Fin n) (fun j => FiniteKinkPlumbing.Space (childSign j))
    (fun _ => inferInstance) k).comp
      (FiniteKinkPlumbing.isClosedEmbedding_outerMark (childSign k)).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal

end ChildOnly

theorem isClosed_range_explicitParentMark :
    IsClosed (range (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))) :=
  (isCompact_range (FiniteKinkMarkedAttachment.continuous_parentMark (explicitAttachMap sign count))).isClosed

abbrev ParentAway := AdjunctionOffTrace.ParentAway (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))

def childrenAwayMap : AdjunctionOffTrace.CellAway (correctedChildMark childSign) → CorrectedNext sign count childSign :=
  AdjunctionOffTrace.cellAwayMap (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))

def childAwayMap (k : Fin n) : ChildAway childSign k → CorrectedNext sign count childSign :=
  childrenAwayMap sign count childSign ∘ childAwayInChildrenAway childSign k

def parentAwayMap : ParentAway sign count → CorrectedNext sign count childSign :=
  AdjunctionOffTrace.parentAwayMap (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))

theorem isOpenEmbedding_childAwayMap (k : Fin n) : IsOpenEmbedding (childAwayMap sign count childSign k) :=
  (AdjunctionOffTrace.isOpenEmbedding_cellAwayMap _ _ (ActualCorrectedAttachmentBoundary.injective_parentMark sign count)
    (isClosed_range_correctedChildMark childSign)).comp (isOpenEmbedding_childAwayInChildrenAway childSign k)

theorem isOpenEmbedding_parentAwayMap : IsOpenEmbedding (parentAwayMap sign count childSign) :=
  AdjunctionOffTrace.isOpenEmbedding_parentAwayMap _ _ (injective_correctedChildMark childSign)
    (isClosed_range_explicitParentMark sign count)

theorem childAway_boundary_iff (k : Fin n) (x : ChildAway childSign k) :
    childAwayMap sign count childSign k x ∈ ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign ↔
      x.val ∈ FiniteKinkBoundary.boundarySet (childSign k) := by
  change adjunctionCell (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)) ⟨k,x.val⟩ ∈ _ ↔ _
  rw [cell_mem_retained_iff]
  have hn : (⟨k,x.val⟩ : FiniteKinkMarkedAttachment.Children childSign) ∉
      correctedChildMark childSign '' ActualCorrectedAttachmentBoundary.traceInterior count := by
    rintro ⟨a,_,h⟩
    exact x.2 ((mem_range_correctedChildMark_iff childSign k x.val).mp ⟨a,h⟩)
  exact and_iff_left hn

theorem parentAway_boundary_iff (x : ParentAway sign count) :
    parentAwayMap sign count childSign x ∈ ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign ↔
      x.val ∈ FiniteKinkBoundary.boundarySet sign := by
  change adjunctionLower (i := correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)) x.val ∈ _ ↔ _
  rw [lower_mem_retained_iff]
  have hn : x.val ∉ FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count) ''
      ActualCorrectedAttachmentBoundary.traceInterior count := by
    rintro ⟨a,_,h⟩
    exact x.2 ⟨a,h⟩
  exact and_iff_left hn

theorem childAway_compatible_covered (k : Fin n) (x : ChildAway childSign k) :
    ∃ e : OpenPartialHomeomorph (CorrectedNext sign count childSign) Model,
      childAwayMap sign count childSign k x ∈ e.source ∧
        Compatible e (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign) := by
  let : Nonempty (ChildAway childSign k) := ⟨x⟩
  let hs := (FiniteKinkPlumbing.isClosedEmbedding_outerMark (childSign k)).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  let ht := isOpenEmbedding_childAwayMap sign count childSign k
  obtain ⟨e,he,hcomp⟩ := FiniteKinkBoundary.exists_chart (childSign k) x.val
  refine ⟨transportChart Subtype.val hs _ ht e,transportChart_mem Subtype.val hs _ ht e x he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  exact fun y hy => (hcomp y.val hy).trans (childAway_boundary_iff sign count childSign k y).symm

theorem parentAway_compatible_covered (x : ParentAway sign count) :
    ∃ e : OpenPartialHomeomorph (CorrectedNext sign count childSign) Model,
      parentAwayMap sign count childSign x ∈ e.source ∧
        Compatible e (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign) := by
  let : Nonempty (ParentAway sign count) := ⟨x⟩
  let hs := (isClosed_range_explicitParentMark sign count).isOpen_compl.isOpenEmbedding_subtypeVal
  let ht := isOpenEmbedding_parentAwayMap sign count childSign
  obtain ⟨e,he,hcomp⟩ := FiniteKinkBoundary.exists_chart sign x.val
  refine ⟨transportChart Subtype.val hs _ ht e,transportChart_mem Subtype.val hs _ ht e x he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  exact fun y hy => (hcomp y.val hy).trans (parentAway_boundary_iff sign count childSign y).symm

/-- **Full cover.** Every quotient point (child-away, parent-away, or on the whole trace, edges included). -/
theorem exists_compatible_chart (q : CorrectedNext sign count childSign) :
    ∃ e : OpenPartialHomeomorph (CorrectedNext sign count childSign) Model,
      q ∈ e.source ∧ Compatible e (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign) := by
  rcases AdjunctionOffTrace.point_cases (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)) q with h|h|h
  · obtain ⟨⟨⟨k,x⟩,hx⟩,rfl⟩ := h
    exact childAway_compatible_covered sign count childSign k
      ⟨x,fun h' => hx ((mem_range_correctedChildMark_iff childSign k x).mpr h')⟩
  · obtain ⟨x,rfl⟩ := h
    exact parentAway_compatible_covered sign count childSign x
  · obtain ⟨a,rfl⟩ := h
    exact trace_compatible_covered sign count childSign a

end Poincare4D.ActualCorrectedFiniteAtlasProof

namespace Poincare4D.ActualCorrectedFiniteAtlasProof
open Poincare4D.ActualCorrectedFiniteAtlasNext

/-- **The frozen target.** -/
theorem correctedFiniteAtlasTarget_holds : correctedFiniteAtlasTarget :=
  fun _ sign count childSign x => exists_compatible_chart sign count childSign x

end Poincare4D.ActualCorrectedFiniteAtlasProof

/-! ## Consequences, derived from the frozen target's producer -/

namespace Poincare4D.ActualCorrectedFiniteAtlasProof
open Set Function HalfSpaceBoundaryRestriction ActualAttachmentAtlas CoreFramedTubeBridge
variable {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool)

def chosenChart (q : CorrectedNext sign count childSign) :
    OpenPartialHomeomorph (CorrectedNext sign count childSign) (EuclideanHalfSpace 4) :=
  Classical.choose (correctedFiniteAtlasTarget_holds n sign count childSign q)

theorem chosenChart_mem_source (q : CorrectedNext sign count childSign) :
    q ∈ (chosenChart sign count childSign q).source :=
  (Classical.choose_spec (correctedFiniteAtlasTarget_holds n sign count childSign q)).1

theorem chosenChart_compatible (q : CorrectedNext sign count childSign) :
    Compatible (chosenChart sign count childSign q) (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign) :=
  (Classical.choose_spec (correctedFiniteAtlasTarget_holds n sign count childSign q)).2

/-- The standard chosen charted space from the full compatible cover. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 4) (CorrectedNext sign count childSign) where
  atlas := range (chosenChart sign count childSign)
  chartAt := chosenChart sign count childSign
  mem_chart_source := chosenChart_mem_source sign count childSign
  chart_mem_atlas := fun q => mem_range_self q

theorem isBoundaryPoint_iff (q : CorrectedNext sign count childSign) :
    letI := chartedSpace sign count childSign
    (𝓡∂ 4).IsBoundaryPoint q ↔ q ∈ ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign := by
  let : ChartedSpace (EuclideanHalfSpace 4) (CorrectedNext sign count childSign) := chartedSpace sign count childSign
  change (chosenChart sign count childSign q q).val ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (chosenChart sign count childSign q q).val 0 ↔ _
  simpa only [eq_comm] using
    chosenChart_compatible sign count childSign q q (chosenChart_mem_source sign count childSign q)

/-- **Manifold boundary = the SAME root `retainedBoundary`.** -/
theorem manifoldBoundary_eq :
    letI := chartedSpace sign count childSign
    (𝓡∂ 4).boundary (CorrectedNext sign count childSign) =
      ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign := by
  let : ChartedSpace (EuclideanHalfSpace 4) (CorrectedNext sign count childSign) := chartedSpace sign count childSign
  ext q
  exact isBoundaryPoint_iff sign count childSign q

theorem manifoldInterior_eq :
    letI := chartedSpace sign count childSign
    (𝓡∂ 4).interior (CorrectedNext sign count childSign) =
      (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign)ᶜ := by
  let : ChartedSpace (EuclideanHalfSpace 4) (CorrectedNext sign count childSign) := chartedSpace sign count childSign
  ext q
  change (𝓡∂ 4).IsInteriorPoint q ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,isBoundaryPoint_iff]
  rfl

theorem isManifold_zero :
    letI := chartedSpace sign count childSign
    IsManifold (𝓡∂ 4) 0 (CorrectedNext sign count childSign) := by infer_instance

theorem secondCountableSpace : SecondCountableTopology (CorrectedNext sign count childSign) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (CorrectedNext sign count childSign) := chartedSpace sign count childSign
  let : SecondCountableTopology (EuclideanHalfSpace 4) := by
    change SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) _

/-- All four consequences together, for the gate. -/
theorem consequences :
    letI := chartedSpace sign count childSign
    (𝓡∂ 4).boundary (CorrectedNext sign count childSign) =
        ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign ∧
      (𝓡∂ 4).interior (CorrectedNext sign count childSign) =
        (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign)ᶜ ∧
      IsManifold (𝓡∂ 4) 0 (CorrectedNext sign count childSign) :=
  ⟨manifoldBoundary_eq sign count childSign,manifoldInterior_eq sign count childSign,isManifold_zero sign count childSign⟩

end Poincare4D.ActualCorrectedFiniteAtlasProof

#print axioms Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds
#print axioms Poincare4D.ActualCorrectedFiniteAtlasProof.consequences
#print axioms Poincare4D.ActualCorrectedFiniteAtlasProof.secondCountableSpace
