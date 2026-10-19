import Poincare4D.FiniteCommonAdjunction

/-! Literal kept branch subsets for the actual finite-family attachment.
The whole trace predicates and representativewise common-coordinate comparison
are proved from the actual markings and their complete parameter equations. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteKinkAttachmentAtlas
open Set Metric Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n:ℕ} (sign:Fin n→Bool) (count:Fin n→ℕ) (childSign:∀k,Fin (count k)→Bool)

def traceInterior : Set (FiniteKinkMarkedAttachment.Trace count) :=
  {a | ‖(a.2.2:Plane)‖<normalRadius}
def traceEdge : Set (FiniteKinkMarkedAttachment.Trace count) :=
  {a | ‖(a.2.2:Plane)‖=normalRadius}
def childrenBoundary : Set (FiniteKinkMarkedAttachment.Children childSign) :=
  {b | b.2∈FiniteKinkBoundary.boundarySet (childSign b.1)}
def keptChildren : Set (FiniteKinkMarkedAttachment.Children childSign) :=
  childrenBoundary count childSign \ FiniteKinkMarkedAttachment.childMark childSign '' traceInterior count
def keptParent : Set (FiniteKinkPlumbing.Space sign) :=
  FiniteKinkBoundary.boundarySet sign \
    FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count) '' traceInterior count
def physicalBoundary : Set (FiniteKinkActualChildren.Next sign count childSign) :=
  MarkedAdjunctionBoundary.quotientSet (FiniteKinkMarkedAttachment.childMark childSign)
    (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count))
    (keptChildren count childSign) (keptParent sign count)

def oldChildrenBoundary : Set (OldChildren (n:=n)) :=
  {b | b.2∈GlobalPlumbingBoundaryDefs.boundarySet false}
def oldKeptChildren : Set (OldChildren (n:=n)) :=
  oldChildrenBoundary (n:=n) \ oldChildMark count '' traceInterior count
def oldKeptParent : Set (OldParents sign) :=
  FiniteKinkGeneratorTubes.modelBoundary sign \ oldParentMark sign count '' traceInterior count
def oldPhysicalBoundary : Set (OldAdjunction sign count) :=
  MarkedAdjunctionBoundary.quotientSet (oldChildMark count) (oldParentMark sign count)
    (oldKeptChildren count) (oldKeptParent sign count)

/-- Both ambient open maps use precisely the same full marking parameters. -/
theorem markedImage_iff {A C B D:Type*} (c:C→B) (d:C→D) (j:A→C) (i:A→B) (f:A→D)
    (hc:Injective c) (hd:Injective d) (hi:∀a,c (j a)=i a) (hf:∀a,d (j a)=f a)
    (S:Set A) (x:C) : c x∈i '' S ↔ d x∈f '' S := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hj:j a=x := hc ((hi a).trans he)
    exact ⟨a,ha,(hf a).symm.trans (congrArg d hj)⟩
  · rintro ⟨a,ha,he⟩
    have hj:j a=x := hd ((hf a).trans he)
    exact ⟨a,ha,(hi a).symm.trans (congrArg c hj)⟩

theorem child_kept_iff (x:ChildCommon count) :
    childOldSigma count x∈oldKeptChildren count ↔
      childNewSigma count childSign x∈keptChildren count childSign := by
  exact and_congr (child_boundary_iff (childSign x.1) x.2)
    (not_congr (markedImage_iff _ _ _ _ _ (isOpenEmbedding_childOldSigma count).injective
      (isOpenEmbedding_childNewSigma count childSign).injective
      (childOldSigma_mark count) (childNewSigma_mark count childSign) (traceInterior count) x))
theorem parent_kept_iff (p:ParentCommon sign) :
    parentOldSigma sign p∈oldKeptParent sign count ↔
      parentNewMap sign p∈keptParent sign count := by
  exact and_congr (parent_boundary_iff sign p)
    (not_congr (markedImage_iff _ _ _ _ _ (isOpenEmbedding_parentOldSigma sign).injective
      (isOpenEmbedding_parentNewMap sign).injective
      (oldParent_mark sign count) (parentNewMap_mark sign count) (traceInterior count) p))

theorem childMark_mem_boundary (a:FiniteKinkMarkedAttachment.Trace count) :
    FiniteKinkMarkedAttachment.childMark childSign a∈childrenBoundary count childSign := by
  apply (FiniteKinkBoundary.outsideInclusion_mem_iff (childSign a.1) _).mpr
  apply (FiniteKinkBoundary.outsideBoundary_iff _).mpr
  exact Or.inl (mem_sphere_zero_iff_norm.mp a.2.1.2)
theorem parentMark_mem_boundary (a:FiniteKinkMarkedAttachment.Trace count) :
    FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count) a∈
      FiniteKinkBoundary.boundarySet sign :=
  FiniteKinkGeneratorTubes.tube_mem_boundary sign a.1 _

theorem mark_mem_kept_iff {A B:Type*} (f:A→B) (hf:Injective f) (Bset:Set B)
    (hB:∀a,f a∈Bset) (S:Set A) (a:A) : f a∈Bset \ f '' S ↔ a∉S := by
  simp only [mem_sdiff,hB,true_and]
  exact not_congr (by constructor; rintro ⟨b,hb,he⟩; exact hf he ▸ hb; intro ha; exact ⟨a,ha,rfl⟩)

theorem not_interior_iff_edge (a:FiniteKinkMarkedAttachment.Trace count) :
    a∉traceInterior count ↔ a∈traceEdge count := by
  change ¬‖(a.2.2:Plane)‖<normalRadius ↔ ‖(a.2.2:Plane)‖=normalRadius
  exact ⟨fun h=>le_antisymm (mem_closedBall_zero_iff.mp a.2.2.2) (le_of_not_gt h),
    fun h=>by rw [h]; exact lt_irrefl _⟩

theorem childMark_mem_kept_iff (a:FiniteKinkMarkedAttachment.Trace count) :
    FiniteKinkMarkedAttachment.childMark childSign a∈keptChildren count childSign ↔ a∈traceEdge count :=
  (mark_mem_kept_iff _ (FiniteKinkMarkedAttachment.injective_childMark childSign) _
    (childMark_mem_boundary count childSign) (traceInterior count) a).trans (not_interior_iff_edge count a)
theorem parentMark_mem_kept_iff (a:FiniteKinkMarkedAttachment.Trace count) :
    FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count) a∈
      keptParent sign count ↔ a∈traceEdge count :=
  (mark_mem_kept_iff _ (injective_actualParentMark sign count) _
    (parentMark_mem_boundary sign count) (traceInterior count) a).trans (not_interior_iff_edge count a)
theorem oldChildMark_mem_kept_iff (a:FiniteKinkMarkedAttachment.Trace count) :
    oldChildMark count a∈oldKeptChildren count ↔ a∈traceEdge count :=
  (mark_mem_kept_iff _ (injective_oldChildMark count) _
    (fun a=>ActualAttachmentBoundary.outerMark_mem_boundary false (oldTorus (count a.1) a.2))
    (traceInterior count) a).trans (not_interior_iff_edge count a)
theorem oldParentMark_mem_kept_iff (a:FiniteKinkMarkedAttachment.Trace count) :
    oldParentMark sign count a∈oldKeptParent sign count ↔ a∈traceEdge count :=
  (mark_mem_kept_iff _ (injective_oldParentMark sign count) _
    (fun a=>ActualAttachmentBoundary.attachMap_mem_boundary (sign a.1) (oldTorus (count a.1) a.2))
    (traceInterior count) a).trans (not_interior_iff_edge count a)

theorem cell_mem_physicalBoundary_iff (b:FiniteKinkMarkedAttachment.Children childSign) :
    adjunctionCell (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count)) b∈
      physicalBoundary sign count childSign ↔ b∈keptChildren count childSign :=
  MarkedAdjunctionBoundary.cell_mem_iff _ _ (FiniteKinkMarkedAttachment.injective_childMark childSign)
    (injective_actualParentMark sign count) _ _ (traceEdge count)
    (childMark_mem_kept_iff count childSign) (parentMark_mem_kept_iff sign count) b
theorem lower_mem_physicalBoundary_iff (x:FiniteKinkPlumbing.Space sign) :
    adjunctionLower (i:=FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count)) x∈
      physicalBoundary sign count childSign ↔ x∈keptParent sign count :=
  MarkedAdjunctionBoundary.lower_mem_iff _ _ (FiniteKinkMarkedAttachment.injective_childMark childSign)
    (injective_actualParentMark sign count) _ _ (traceEdge count)
    (childMark_mem_kept_iff count childSign) (parentMark_mem_kept_iff sign count) x

theorem common_boundary_iff (z:CommonAdjunction sign count) :
    commonOldMap sign count z∈oldPhysicalBoundary sign count ↔
      commonNewMap sign count childSign z∈physicalBoundary sign count childSign := by
  induction z using Quot.ind with
  | mk z=>
    cases z with
    | inl x=>
      exact (MarkedAdjunctionBoundary.cell_mem_iff _ _ (injective_oldChildMark count)
        (injective_oldParentMark sign count) _ _ (traceEdge count)
        (oldChildMark_mem_kept_iff count) (oldParentMark_mem_kept_iff sign count) _).trans
          ((child_kept_iff count childSign x).trans (cell_mem_physicalBoundary_iff sign count childSign _).symm)
    | inr p=>
      exact (MarkedAdjunctionBoundary.lower_mem_iff _ _ (injective_oldChildMark count)
        (injective_oldParentMark sign count) _ _ (traceEdge count)
        (oldChildMark_mem_kept_iff count) (oldParentMark_mem_kept_iff sign count) _).trans
          ((parent_kept_iff sign count p).trans (lower_mem_physicalBoundary_iff sign count childSign _).symm)

theorem preimage_physicalBoundary :
    adjunctionMk (FiniteKinkMarkedAttachment.childMark childSign)
      (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign count)) ⁻¹'
        physicalBoundary sign count childSign =
      Sum.inl '' keptChildren count childSign ∪ Sum.inr '' keptParent sign count :=
  MarkedAdjunctionBoundary.preimage_quotientSet _ _ (FiniteKinkMarkedAttachment.injective_childMark childSign)
    (injective_actualParentMark sign count) _ _ (traceEdge count)
    (childMark_mem_kept_iff count childSign) (parentMark_mem_kept_iff sign count)
theorem oldChild_removed_iff (k:Fin n) (b:Space false) :
    (⟨k,b⟩:OldChildren (n:=n))∈oldChildMark count '' traceInterior count ↔
      b∈ActualAttachmentBoundary.removedChild false := by
  constructor
  · rintro ⟨⟨j,a⟩,ha,h⟩
    have hj:j=k := congrArg Sigma.fst h
    subst j
    exact ⟨oldTorus (count k) a,ha,eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨a,ha,h⟩
    refine ⟨⟨k,(oldTorus (count k)).symm a⟩,ha,?_⟩
    change (⟨k,outerMark false (oldTorus (count k) ((oldTorus (count k)).symm a))⟩:OldChildren)=_
    rw [Homeomorph.apply_symm_apply]
    exact congrArg (Sigma.mk k) h

theorem oldParent_removed_iff (k:Fin n) (b:Space (sign k)) :
    (⟨k,b⟩:OldParents sign)∈oldParentMark sign count '' traceInterior count ↔
      b∈ActualAttachmentBoundary.removedParent (sign k) := by
  constructor
  · rintro ⟨⟨j,a⟩,ha,h⟩
    have hj:j=k := congrArg Sigma.fst h
    subst j
    exact ⟨oldTorus (count k) a,ha,eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨a,ha,h⟩
    refine ⟨⟨k,(oldTorus (count k)).symm a⟩,ha,?_⟩
    change (⟨k,BoundaryTubeMarking.attachMap (sign k)
      (oldTorus (count k) ((oldTorus (count k)).symm a))⟩:OldParents sign)=_
    rw [Homeomorph.apply_symm_apply]
    exact congrArg (Sigma.mk k) h

def modelPhysicalBoundary : Set (Σk:Fin n,ActualPlumbingAttachment.Next (sign k) false) :=
  {q | q.2∈ActualAttachmentBoundary.physicalBoundary (sign q.1) false}

theorem oldModelHomeomorph_boundary_iff (q:OldAdjunction sign count) :
    q∈oldPhysicalBoundary sign count ↔ oldModelHomeomorph sign count q∈modelPhysicalBoundary sign := by
  induction q using Quot.ind with
  | mk q=>
    cases q with
    | inl b=>
      rcases b with ⟨k,b⟩
      change adjunctionCell (oldChildMark count) (oldParentMark sign count) ⟨k,b⟩∈oldPhysicalBoundary sign count ↔
        ActualPlumbingAttachment.childInclusion (sign k) false b∈ActualAttachmentBoundary.physicalBoundary (sign k) false
      rw [oldPhysicalBoundary,MarkedAdjunctionBoundary.cell_mem_iff _ _ (injective_oldChildMark count)
        (injective_oldParentMark sign count) _ _ (traceEdge count)
        (oldChildMark_mem_kept_iff count) (oldParentMark_mem_kept_iff sign count),
        ActualAttachmentBoundary.childInclusion_mem_iff]
      exact and_congr Iff.rfl (not_congr (oldChild_removed_iff count k b))
    | inr p=>
      rcases p with ⟨k,p⟩
      change adjunctionLower (i:=oldChildMark count) (oldParentMark sign count) ⟨k,p⟩∈oldPhysicalBoundary sign count ↔
        ActualPlumbingAttachment.parentInclusion (sign k) false p∈ActualAttachmentBoundary.physicalBoundary (sign k) false
      rw [oldPhysicalBoundary,MarkedAdjunctionBoundary.lower_mem_iff _ _ (injective_oldChildMark count)
        (injective_oldParentMark sign count) _ _ (traceEdge count)
        (oldChildMark_mem_kept_iff count) (oldParentMark_mem_kept_iff sign count),
        ActualAttachmentBoundary.parentInclusion_mem_iff]
      exact and_congr Iff.rfl (not_congr (oldParent_removed_iff sign count k p))
end Poincare4D.FiniteKinkAttachmentAtlas
