import Poincare4D.FiniteKinkChildrenAttachment
import Poincare4D.AdjunctionOffTrace

/-! Actual open branches off the entire trace of a finite-family attachment.
The dependent Sigma of independently sized children is retained throughout;
full quotient preimages and the exhaustive quotient-point cases are derived. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteAttachmentOffTrace
open Set Topology ContinuousMap Function
open DifferentialGeometry.Topology
open FiniteKinkActualChildren
variable {n : ℕ} {count : Fin n→ℕ}

abbrev ChildAway (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :=
  (range (FiniteKinkPlumbing.outerMark (childSign k)))ᶜ

abbrev ChildrenAway (childSign : ∀k,Fin (count k)→Bool) :=
  AdjunctionOffTrace.CellAway (FiniteKinkMarkedAttachment.childMark childSign)

abbrev ParentAway (parentSign : Fin n→Bool) (count : Fin n→ℕ) :=
  AdjunctionOffTrace.ParentAway (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count))

theorem mem_range_childMark_iff (childSign : ∀k,Fin (count k)→Bool) (k : Fin n)
    (x : FiniteKinkPlumbing.Space (childSign k)) :
    (⟨k,x⟩ : FiniteKinkMarkedAttachment.Children childSign)∈
      range (FiniteKinkMarkedAttachment.childMark childSign) ↔
      x∈range (FiniteKinkPlumbing.outerMark (childSign k)) := by
  constructor
  · rintro ⟨⟨j,a⟩,h⟩
    have hjk : j=k := congrArg Sigma.fst h
    subst j
    exact ⟨a,eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨a,rfl⟩
    exact ⟨⟨k,a⟩,rfl⟩

/-- Closedness follows from the actual compact dependent trace and continuity. -/
theorem isClosed_range_childMark (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) :
    IsClosed (range (FiniteKinkMarkedAttachment.childMark childSign)) :=
  (isCompact_range (FiniteKinkMarkedAttachment.continuous_childMark childSign)).isClosed

theorem isClosed_range_parentMark (parentSign : Fin n→Bool) (count : Fin n→ℕ) :
    IsClosed (range (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count))) :=
  (isCompact_range (FiniteKinkMarkedAttachment.continuous_parentMark (attachMap parentSign count))).isClosed

def childrenAwayMap (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) : ChildrenAway childSign→Next parentSign count childSign :=
  AdjunctionOffTrace.cellAwayMap (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count))

def parentAwayMap (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) : ParentAway parentSign count→Next parentSign count childSign :=
  AdjunctionOffTrace.parentAwayMap (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count))

def childAwayInChildrenAway (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    ChildAway childSign k→ChildrenAway childSign :=
  fun x=>⟨⟨k,x.val⟩,fun h=>x.2 ((mem_range_childMark_iff childSign k x.val).mp h)⟩

def childAwayMap (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    ChildAway childSign k→Next parentSign count childSign :=
  childrenAwayMap parentSign count childSign ∘ childAwayInChildrenAway childSign k

@[simp] theorem childAwayMap_apply (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) (x : ChildAway childSign k) :
    childAwayMap parentSign count childSign k x=childInclusion parentSign count childSign k x.val := rfl

@[simp] theorem parentAwayMap_apply (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) (x : ParentAway parentSign count) :
    parentAwayMap parentSign count childSign x=parentInclusion parentSign count childSign x.val := rfl

theorem isOpenEmbedding_childAwayInChildrenAway (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    IsOpenEmbedding (childAwayInChildrenAway childSign k) := by
  apply IsOpenEmbedding.of_comp _ (isClosed_range_childMark count childSign).isOpen_compl.isOpenEmbedding_subtypeVal
  exact (@IsOpenEmbedding.sigmaMk (Fin n) (fun j=>FiniteKinkPlumbing.Space (childSign j))
    (fun _=>inferInstance) k).comp
      (FiniteKinkPlumbing.isClosedEmbedding_outerMark (childSign k)).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal

theorem isOpenEmbedding_childrenAwayMap (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) : IsOpenEmbedding (childrenAwayMap parentSign count childSign) :=
  AdjunctionOffTrace.isOpenEmbedding_cellAwayMap (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count))
    (FiniteKinkMarkedAttachment.injective_parentMark _
      (fun k=>(isClosedEmbedding_attachMap parentSign count k).injective)
      (disjoint_attachMaps parentSign count)) (isClosed_range_childMark count childSign)

theorem isOpenEmbedding_childAwayMap (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    IsOpenEmbedding (childAwayMap parentSign count childSign k) :=
  (isOpenEmbedding_childrenAwayMap parentSign count childSign).comp
    (isOpenEmbedding_childAwayInChildrenAway childSign k)

theorem isOpenEmbedding_parentAwayMap (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) : IsOpenEmbedding (parentAwayMap parentSign count childSign) :=
  AdjunctionOffTrace.isOpenEmbedding_parentAwayMap (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count))
    (FiniteKinkMarkedAttachment.injective_childMark childSign) (isClosed_range_parentMark parentSign count)

/-- Full preimage for every subset, not only the whole open branch. -/
theorem preimage_image_childrenAwayMap (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) (S : Set (ChildrenAway childSign)) :
    adjunctionMk (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count)) ⁻¹'
        (childrenAwayMap parentSign count childSign '' S)=Sum.inl '' (Subtype.val '' S) :=
  AdjunctionOffTrace.preimage_image_cellAwayMap _ _
    (FiniteKinkMarkedAttachment.injective_parentMark _
      (fun k=>(isClosedEmbedding_attachMap parentSign count k).injective)
      (disjoint_attachMaps parentSign count)) S

theorem preimage_image_parentAwayMap (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) (S : Set (ParentAway parentSign count)) :
    adjunctionMk (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count)) ⁻¹'
        (parentAwayMap parentSign count childSign '' S)=Sum.inr '' (Subtype.val '' S) :=
  AdjunctionOffTrace.preimage_image_parentAwayMap _ _
    (FiniteKinkMarkedAttachment.injective_childMark childSign) S

def attachingTrace (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) : Set (Next parentSign count childSign) :=
  AdjunctionOffTrace.trace (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count))

theorem attachingTrace_eq_parent_trace (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) :
    attachingTrace parentSign count childSign=
      range (parentInclusion parentSign count childSign ∘
        FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count)) :=
  AdjunctionOffTrace.trace_eq_parent_trace _ _

/-- Every point is in an individual actual child-away branch, the actual
parent-away branch, or the complete trace, with no cover hypothesis. -/
theorem point_cases (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) (q : Next parentSign count childSign) :
    (∃k,q∈range (childAwayMap parentSign count childSign k)) ∨
      q∈range (parentAwayMap parentSign count childSign) ∨ q∈attachingTrace parentSign count childSign := by
  rcases AdjunctionOffTrace.point_cases (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count)) q with h|h|h
  · obtain ⟨⟨⟨k,x⟩,hx⟩,rfl⟩:=h
    refine Or.inl ⟨k,⟨⟨x,fun h=>hx ((mem_range_childMark_iff childSign k x).mpr h)⟩,rfl⟩⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem cover (parentSign : Fin n→Bool) (count : Fin n→ℕ)
    (childSign : ∀k,Fin (count k)→Bool) :
    (⋃k,range (childAwayMap parentSign count childSign k)) ∪
      range (parentAwayMap parentSign count childSign) ∪ attachingTrace parentSign count childSign=univ := by
  apply eq_univ_of_forall
  intro q
  rcases point_cases parentSign count childSign q with ⟨k,h⟩|h|h
  · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨k,h⟩))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h
end Poincare4D.FiniteAttachmentOffTrace
