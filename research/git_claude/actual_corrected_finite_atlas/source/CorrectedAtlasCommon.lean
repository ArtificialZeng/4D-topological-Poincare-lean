import CorrectedAtlasParent
import CorrectedAtlasChild

/-!
# CL-ACTUAL-CORRECTED-FINITE-ATLAS, checkpoint (b): the actual common-coordinate comparison

`CommonAdjunction` glues the canonical child window to my common parent box (`CorrectedAtlasParent`) along the whole
trace. It has two actual open embeddings, both from `OpenAdjunctionCoordinates.isOpenEmbedding_map` and the full
mark equations:
- `commonOldMap` into the canonical OLD model (old chosen tubes, raw child marks), which carries the canonical
  single-generator atlas, edges included;
- `commonNewMap` into the literal `CorrectedNext` (explicit tubes, corrected child marks). The child twist is absorbed
  by `windowTwist` on the new side only.

`common_boundary_iff` is the whole-source boundary formula against root's literal `retainedBoundary`. It is used
for transport, not assumed. `trace_compatible_covered` gives a chart at every trace point, and
`rim_open_neighborhood` is the rim statement.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedFiniteAtlasCommon
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction ActualAttachmentAtlas
open CoreFramedTubeBridge
variable {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool)

/-! ## Common child window, with the corrected twist absorbed on the NEW side only -/

def childNewSigma : FiniteKinkAttachmentAtlas.ChildCommon count → FiniteKinkMarkedAttachment.Children childSign :=
  fun x => ⟨x.1,ActualCorrectedFiniteAtlasChild.childTwistedMap (childSign x.1) x.2⟩

theorem isOpenEmbedding_childNewSigma : IsOpenEmbedding (childNewSigma count childSign) := by
  change IsOpenEmbedding (@Sigma.map (Fin n) (Fin n)
    (fun k => FiniteKinkAtlas.OuterWindow (count k)) (fun k => FiniteKinkPlumbing.Space (childSign k)) id
    (fun k => ActualCorrectedFiniteAtlasChild.childTwistedMap (childSign k)))
  exact (Topology.isOpenEmbedding_sigmaMap injective_id).mpr
    (fun k => ActualCorrectedFiniteAtlasChild.isOpenEmbedding_childTwistedMap (childSign k))

theorem childNewSigma_mark (a : FiniteKinkMarkedAttachment.Trace count) :
    childNewSigma count childSign (FiniteKinkAttachmentAtlas.childCommonMark count a) = correctedChildMark childSign a :=
  congrArg (Sigma.mk a.1) (ActualCorrectedFiniteAtlasChild.childTwistedMap_mark (childSign a.1) a.2)

/-! ## The common adjunction and its two actual open maps -/

abbrev CommonAdjunction :=
  AdjunctionSpace (FiniteKinkAttachmentAtlas.childCommonMark count)
    (ActualCorrectedFiniteAtlasParent.parentCommonMark sign count)

/-- Into the canonical OLD model (old chosen tubes, raw child marks). -/
def commonOldMap : CommonAdjunction sign count → FiniteKinkAttachmentAtlas.OldAdjunction sign count :=
  OpenAdjunctionCoordinates.map (FiniteKinkAttachmentAtlas.oldChildMark count)
    (FiniteKinkAttachmentAtlas.oldParentMark sign count)
    (FiniteKinkAttachmentAtlas.childCommonMark count) (ActualCorrectedFiniteAtlasParent.parentCommonMark sign count)
    (FiniteKinkAttachmentAtlas.childOldSigma count) (ActualCorrectedFiniteAtlasParent.parentOldSigma sign)
    (FiniteKinkAttachmentAtlas.childOldSigma_mark count) (ActualCorrectedFiniteAtlasParent.parentOldSigma_mark sign count)

/-- Into the literal `CorrectedNext` (explicit tubes, corrected child marks). -/
def commonNewMap : CommonAdjunction sign count → CorrectedNext sign count childSign :=
  OpenAdjunctionCoordinates.map (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
    (FiniteKinkAttachmentAtlas.childCommonMark count) (ActualCorrectedFiniteAtlasParent.parentCommonMark sign count)
    (childNewSigma count childSign) (ActualCorrectedFiniteAtlasParent.parentNewMap sign)
    (childNewSigma_mark count childSign) (ActualCorrectedFiniteAtlasParent.parentNewMap_mark sign count)

theorem isOpenEmbedding_commonOldMap : IsOpenEmbedding (commonOldMap sign count) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _
    (FiniteKinkAttachmentAtlas.isOpenEmbedding_childOldSigma count)
    (ActualCorrectedFiniteAtlasParent.isOpenEmbedding_parentOldSigma sign)
    (FiniteKinkAttachmentAtlas.childOldSigma_mark count) (ActualCorrectedFiniteAtlasParent.parentOldSigma_mark sign count)
    (FiniteKinkAttachmentAtlas.injective_oldChildMark count) (FiniteKinkAttachmentAtlas.injective_oldParentMark sign count)

theorem isOpenEmbedding_commonNewMap : IsOpenEmbedding (commonNewMap sign count childSign) :=
  OpenAdjunctionCoordinates.isOpenEmbedding_map _ _ _ _ _ _
    (isOpenEmbedding_childNewSigma count childSign) (ActualCorrectedFiniteAtlasParent.isOpenEmbedding_parentNewMap sign)
    (childNewSigma_mark count childSign) (ActualCorrectedFiniteAtlasParent.parentNewMap_mark sign count)
    (injective_correctedChildMark childSign) (ActualCorrectedAttachmentBoundary.injective_parentMark sign count)

/-! ## Whole-source boundary formula against root's literal `retainedBoundary` -/

theorem child_kept_iff (x : FiniteKinkAttachmentAtlas.ChildCommon count) :
    FiniteKinkAttachmentAtlas.childOldSigma count x ∈ FiniteKinkAttachmentAtlas.oldKeptChildren count ↔
      childNewSigma count childSign x ∈ ActualCorrectedAttachmentBoundary.keptChildren count childSign :=
  and_congr ((FiniteKinkAttachmentAtlas.child_boundary_iff (childSign x.1) x.2).trans
      (ActualCorrectedFiniteAtlasChild.childTwisted_boundary_iff (childSign x.1) x.2).symm)
    (not_congr (FiniteKinkAttachmentAtlas.markedImage_iff _ _ _ _ _
      (FiniteKinkAttachmentAtlas.isOpenEmbedding_childOldSigma count).injective
      (isOpenEmbedding_childNewSigma count childSign).injective
      (FiniteKinkAttachmentAtlas.childOldSigma_mark count) (childNewSigma_mark count childSign)
      (FiniteKinkAttachmentAtlas.traceInterior count) x))

theorem parent_kept_iff (p : ActualCorrectedFiniteAtlasParent.ParentCommon sign) :
    ActualCorrectedFiniteAtlasParent.parentOldSigma sign p ∈ FiniteKinkAttachmentAtlas.oldKeptParent sign count ↔
      ActualCorrectedFiniteAtlasParent.parentNewMap sign p ∈ ActualCorrectedAttachmentBoundary.keptParent sign count :=
  and_congr (ActualCorrectedFiniteAtlasParent.parent_boundary_iff sign p)
    (not_congr (FiniteKinkAttachmentAtlas.markedImage_iff _ _ _ _ _
      (ActualCorrectedFiniteAtlasParent.isOpenEmbedding_parentOldSigma sign).injective
      (ActualCorrectedFiniteAtlasParent.isOpenEmbedding_parentNewMap sign).injective
      (ActualCorrectedFiniteAtlasParent.parentOldSigma_mark sign count)
      (ActualCorrectedFiniteAtlasParent.parentNewMap_mark sign count)
      (FiniteKinkAttachmentAtlas.traceInterior count) p))

theorem cell_mem_retained_iff (b : FiniteKinkMarkedAttachment.Children childSign) :
    adjunctionCell (correctedChildMark childSign) (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)) b ∈
      ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign ↔
      b ∈ ActualCorrectedAttachmentBoundary.keptChildren count childSign :=
  MarkedAdjunctionBoundary.cell_mem_iff _ _ (injective_correctedChildMark childSign)
    (ActualCorrectedAttachmentBoundary.injective_parentMark sign count) _ _
    (ActualCorrectedAttachmentBoundary.traceEdge count)
    (ActualCorrectedAttachmentBoundary.childMark_mem_kept_iff count childSign)
    (ActualCorrectedAttachmentBoundary.parentMark_mem_kept_iff sign count) b

theorem lower_mem_retained_iff (x : FiniteKinkPlumbing.Space sign) :
    adjunctionLower (i := correctedChildMark childSign) (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count)) x ∈
      ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign ↔
      x ∈ ActualCorrectedAttachmentBoundary.keptParent sign count :=
  MarkedAdjunctionBoundary.lower_mem_iff _ _ (injective_correctedChildMark childSign)
    (ActualCorrectedAttachmentBoundary.injective_parentMark sign count) _ _
    (ActualCorrectedAttachmentBoundary.traceEdge count)
    (ActualCorrectedAttachmentBoundary.childMark_mem_kept_iff count childSign)
    (ActualCorrectedAttachmentBoundary.parentMark_mem_kept_iff sign count) x

theorem common_boundary_iff (z : CommonAdjunction sign count) :
    commonOldMap sign count z ∈ FiniteKinkAttachmentAtlas.oldPhysicalBoundary sign count ↔
      commonNewMap sign count childSign z ∈ ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign := by
  induction z using Quot.ind with
  | mk z =>
    cases z with
    | inl x =>
      exact (MarkedAdjunctionBoundary.cell_mem_iff _ _ (FiniteKinkAttachmentAtlas.injective_oldChildMark count)
        (FiniteKinkAttachmentAtlas.injective_oldParentMark sign count) _ _ (FiniteKinkAttachmentAtlas.traceEdge count)
        (FiniteKinkAttachmentAtlas.oldChildMark_mem_kept_iff count)
        (FiniteKinkAttachmentAtlas.oldParentMark_mem_kept_iff sign count) _).trans
          ((child_kept_iff count childSign x).trans (cell_mem_retained_iff sign count childSign _).symm)
    | inr p =>
      exact (MarkedAdjunctionBoundary.lower_mem_iff _ _ (FiniteKinkAttachmentAtlas.injective_oldChildMark count)
        (FiniteKinkAttachmentAtlas.injective_oldParentMark sign count) _ _ (FiniteKinkAttachmentAtlas.traceEdge count)
        (FiniteKinkAttachmentAtlas.oldChildMark_mem_kept_iff count)
        (FiniteKinkAttachmentAtlas.oldParentMark_mem_kept_iff sign count) _).trans
          ((parent_kept_iff sign count p).trans (lower_mem_retained_iff sign count childSign _).symm)

/-! ## Charts at EVERY trace point, transported from the canonical single-generator atlas -/

def commonModelMap : CommonAdjunction sign count → Σ k : Fin n,ActualPlumbingAttachment.Next (sign k) false :=
  FiniteKinkAttachmentAtlas.oldModelHomeomorph sign count ∘ commonOldMap sign count

theorem isOpenEmbedding_commonModelMap : IsOpenEmbedding (commonModelMap sign count) :=
  (FiniteKinkAttachmentAtlas.oldModelHomeomorph sign count).isOpenEmbedding.comp (isOpenEmbedding_commonOldMap sign count)

theorem commonModel_boundary_iff (z : CommonAdjunction sign count) :
    commonModelMap sign count z ∈ FiniteKinkAttachmentAtlas.modelPhysicalBoundary sign ↔
      commonNewMap sign count childSign z ∈ ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign :=
  (FiniteKinkAttachmentAtlas.oldModelHomeomorph_boundary_iff sign count _).symm.trans
    (common_boundary_iff sign count childSign z)

theorem common_compatible_covered (z : CommonAdjunction sign count) :
    ∃ e : OpenPartialHomeomorph (CorrectedNext sign count childSign) Model,
      commonNewMap sign count childSign z ∈ e.source ∧
        Compatible e (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign) := by
  let : Nonempty (CommonAdjunction sign count) := ⟨z⟩
  obtain ⟨e,he,hcomp⟩ := FiniteKinkAttachmentAtlas.exists_model_chart sign (commonModelMap sign count z)
  refine ⟨transportChart _ (isOpenEmbedding_commonModelMap sign count)
    _ (isOpenEmbedding_commonNewMap sign count childSign) e,
    transportChart_mem _ (isOpenEmbedding_commonModelMap sign count)
      _ (isOpenEmbedding_commonNewMap sign count childSign) e z he,?_⟩
  apply ActualAttachmentBoundary.transportChart_compatible
  exact fun y hy => (hcomp _ hy).trans (commonModel_boundary_iff sign count childSign y)

theorem commonNewMap_trace (a : FiniteKinkMarkedAttachment.Trace count) :
    commonNewMap sign count childSign
      (adjunctionCell (FiniteKinkAttachmentAtlas.childCommonMark count)
        (ActualCorrectedFiniteAtlasParent.parentCommonMark sign count) (FiniteKinkAttachmentAtlas.childCommonMark count a)) =
    adjunctionCell (correctedChildMark childSign) (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
      (correctedChildMark childSign a) :=
  congrArg (adjunctionCell (correctedChildMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))) (childNewSigma_mark count childSign a)

theorem trace_compatible_covered (a : FiniteKinkMarkedAttachment.Trace count) :
    ∃ e : OpenPartialHomeomorph (CorrectedNext sign count childSign) Model,
      adjunctionCell (correctedChildMark childSign) (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
        (correctedChildMark childSign a) ∈ e.source ∧
      Compatible e (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign) := by
  have h := common_compatible_covered sign count childSign
    (adjunctionCell (FiniteKinkAttachmentAtlas.childCommonMark count)
      (ActualCorrectedFiniteAtlasParent.parentCommonMark sign count) (FiniteKinkAttachmentAtlas.childCommonMark count a))
  rw [commonNewMap_trace] at h
  exact h

/-- **Checkpoint (b), the RIM.** At a trace point on the normal-radius rim, the actual common coordinates give an
OPEN neighbourhood (the whole range of `commonNewMap`), and the point lies on root's retained boundary. -/
theorem rim_open_neighborhood (a : FiniteKinkMarkedAttachment.Trace count)
    (ha : ‖(a.2.2 : Plane)‖ = normalRadius) :
    IsOpen (range (commonNewMap sign count childSign)) ∧
      adjunctionCell (correctedChildMark childSign) (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
        (correctedChildMark childSign a) ∈ range (commonNewMap sign count childSign) ∧
      adjunctionCell (correctedChildMark childSign) (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign count))
        (correctedChildMark childSign a) ∈ ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign :=
  ⟨(isOpenEmbedding_commonNewMap sign count childSign).isOpen_range,
    ⟨_,commonNewMap_trace sign count childSign a⟩,
    (cell_mem_retained_iff sign count childSign _).mpr
      ((ActualCorrectedAttachmentBoundary.childMark_mem_kept_iff count childSign a).mpr ha)⟩

end Poincare4D.ActualCorrectedFiniteAtlasCommon

#print axioms Poincare4D.ActualCorrectedFiniteAtlasCommon.trace_compatible_covered
#print axioms Poincare4D.ActualCorrectedFiniteAtlasCommon.rim_open_neighborhood
