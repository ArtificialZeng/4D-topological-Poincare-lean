import CorrectedAtlasCommon
import CorrectedFiniteAtlasTarget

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

#print axioms Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds
