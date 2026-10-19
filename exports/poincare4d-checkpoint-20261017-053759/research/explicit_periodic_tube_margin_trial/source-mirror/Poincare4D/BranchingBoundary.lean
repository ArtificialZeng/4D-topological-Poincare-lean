import Poincare4D.BranchingModel

/-! Literal recursive kept boundary and its full frontier-away identification.
The boundary is a concrete quotient subset; no atlas or manifold assertion is
stored in the recursion or supplied as a geometric hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteBranchingPlumbingTower
open Set Metric Topology Function ContinuousMap DifferentialGeometry.Topology GlobalSelfPlumbing
variable (T:LevelTree)

def frontierBoundary (d:ℕ) : Set (Frontier T d) :=
  {p | p.2∈FiniteKinkBoundary.boundarySet (T.sign d p.1)}
def markInterior (d:ℕ) : Set (FiniteKinkMarkedAttachment.Trace (childCount T d)) :=
  {a | ‖(a.2.2:Plane)‖<normalRadius}
def markEdge (d:ℕ) : Set (FiniteKinkMarkedAttachment.Trace (childCount T d)) :=
  {a | ‖(a.2.2:Plane)‖=normalRadius}
def childBoundary (d:ℕ) : Set (FiniteKinkMarkedAttachment.Children (childSign T d)) :=
  (childFrontierHomeomorph T d) ⁻¹' frontierBoundary T (d+1)
def keptChildren (d:ℕ) : Set (FiniteKinkMarkedAttachment.Children (childSign T d)) :=
  childBoundary T d \ FiniteKinkMarkedAttachment.childMark (childSign T d) '' markInterior T d
def keptFrontier (d:ℕ) : Set (Frontier T d) :=
  frontierBoundary T d \ frontierMark T d '' markInterior T d
def keptStage (d:ℕ) (B:Set (Stage T d)) : Set (Stage T d) :=
  B \ markedAttachingMap T d '' markInterior T d

def physicalBoundary : (d:ℕ)→Set (Stage T d)
  | 0=>frontierBoundary T 0
  | d+1=>MarkedAdjunctionBoundary.quotientSet
    (FiniteKinkMarkedAttachment.childMark (childSign T d)) (markedAttachingMap T d)
    (keptChildren T d) (keptStage T d (physicalBoundary d))

theorem childMark_mem_childBoundary (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    FiniteKinkMarkedAttachment.childMark (childSign T d) a∈childBoundary T d := by
  change FiniteKinkPlumbing.outerMark (childSign T d a.1) a.2∈FiniteKinkBoundary.boundarySet _
  apply (FiniteKinkBoundary.outsideInclusion_mem_iff _ _).mpr
  exact (FiniteKinkBoundary.outsideBoundary_iff _).mpr (Or.inl (mem_sphere_zero_iff_norm.mp a.2.1.2))
theorem frontierMark_mem_boundary (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    frontierMark T d a∈frontierBoundary T d := FiniteKinkGeneratorTubes.tube_mem_boundary _ _ _

theorem not_interior_iff_edge (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    a∉markInterior T d ↔ a∈markEdge T d := by
  change ¬‖(a.2.2:Plane)‖<normalRadius ↔ ‖(a.2.2:Plane)‖=normalRadius
  exact ⟨fun h=>le_antisymm (mem_closedBall_zero_iff.mp a.2.2.2) (le_of_not_gt h),
    fun h=>by rw [h]; exact lt_irrefl _⟩

theorem childMark_mem_kept_iff (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    FiniteKinkMarkedAttachment.childMark (childSign T d) a∈keptChildren T d ↔ a∈markEdge T d :=
  (FiniteKinkAttachmentAtlas.mark_mem_kept_iff _ (FiniteKinkMarkedAttachment.injective_childMark _) _
    (childMark_mem_childBoundary T d) _ a).trans
      (not_interior_iff_edge T d a)
theorem frontierMark_mem_kept_iff (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    frontierMark T d a∈keptFrontier T d ↔ a∈markEdge T d :=
  (FiniteKinkAttachmentAtlas.mark_mem_kept_iff _ (injective_frontierMark T d) _
    (frontierMark_mem_boundary T d) _ a).trans
      (not_interior_iff_edge T d a)

/-- Literal boundary membership of all next full markings, together with
the entire frontier-away boundary comparison, is derived simultaneously. -/
theorem boundary_geometry (d:ℕ) :
    (∀a,markedAttachingMap T d a∈physicalBoundary T d) ∧
    (∀x:Away T d,awayInclusion T d x∈physicalBoundary T d ↔ x.val∈frontierBoundary T d) := by
  induction d with
  | zero=>exact ⟨frontierMark_mem_boundary T 0,fun _=>Iff.rfl⟩
  | succ d ih=>
    have hparent (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
        markedAttachingMap T d a∈keptStage T d (physicalBoundary T d) ↔ a∈markEdge T d :=
      (FiniteKinkAttachmentAtlas.mark_mem_kept_iff _ (injective_markedAttachingMap T d) _ ih.1 _ a).trans
        (not_interior_iff_edge T d a)
    have haway (x:Away T (d+1)) :
        awayInclusion T (d+1) x∈physicalBoundary T (d+1) ↔ x.val∈frontierBoundary T (d+1) := by
      change adjunctionCell (FiniteKinkMarkedAttachment.childMark (childSign T d)) (markedAttachingMap T d)
        ((childFrontierHomeomorph T d).symm x.val)∈_ ↔ _
      rw [physicalBoundary,MarkedAdjunctionBoundary.cell_mem_iff _ _
        (FiniteKinkMarkedAttachment.injective_childMark _) (injective_markedAttachingMap T d)
        _ _ (markEdge T d) (childMark_mem_kept_iff T d) hparent]
      have hn:(childFrontierHomeomorph T d).symm x.val∉
          FiniteKinkMarkedAttachment.childMark (childSign T d) '' markInterior T d := by
        rintro ⟨a,_,h⟩
        exact inverse_not_outerTrace T d x.val x.2 ⟨a,h⟩
      change ((childFrontierHomeomorph T d) ((childFrontierHomeomorph T d).symm x.val)∈
        frontierBoundary T (d+1) ∧ _) ↔ _
      rw [Homeomorph.apply_symm_apply]
      exact and_iff_left hn
    refine ⟨?_,haway⟩
    intro a
    exact (haway (markIntoAway T (d+1) a)).mpr (frontierMark_mem_boundary T (d+1) a)

theorem markedAttachingMap_mem_boundary (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    markedAttachingMap T d a∈physicalBoundary T d := (boundary_geometry T d).1 a
theorem away_boundary_iff (d:ℕ) (x:Away T d) :
    awayInclusion T d x∈physicalBoundary T d ↔ x.val∈frontierBoundary T d := (boundary_geometry T d).2 x
theorem markedAttachingMap_mem_kept_iff (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    markedAttachingMap T d a∈keptStage T d (physicalBoundary T d) ↔ a∈markEdge T d :=
  (FiniteKinkAttachmentAtlas.mark_mem_kept_iff _ (injective_markedAttachingMap T d) _
    (markedAttachingMap_mem_boundary T d) _ a).trans
      (not_interior_iff_edge T d a)

theorem preimage_physicalBoundary_succ (d:ℕ) :
    adjunctionMk (FiniteKinkMarkedAttachment.childMark (childSign T d)) (markedAttachingMap T d) ⁻¹'
      physicalBoundary T (d+1)=
      Sum.inl '' keptChildren T d ∪ Sum.inr '' keptStage T d (physicalBoundary T d) :=
  MarkedAdjunctionBoundary.preimage_quotientSet _ _ (FiniteKinkMarkedAttachment.injective_childMark _)
    (injective_markedAttachingMap T d) _ _ (markEdge T d)
    (childMark_mem_kept_iff T d) (markedAttachingMap_mem_kept_iff T d)

def modelPhysicalBoundary (d:ℕ) : Set (ModelStage T d) :=
  MarkedAdjunctionBoundary.quotientSet (FiniteKinkMarkedAttachment.childMark (childSign T d))
    (frontierMark T d) (keptChildren T d) (keptFrontier T d)

theorem keptFrontier_component (d:ℕ) (v:Vertex T d) (x:FiniteKinkPlumbing.Space (T.sign d v)) :
    (⟨v,x⟩:Frontier T d)∈keptFrontier T d ↔
      x∈FiniteKinkAttachmentAtlas.keptParent (T.sign d v) (nodeChildCount T d v) := by
  apply and_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨⟨⟨w,k⟩,z⟩,hz,h⟩
    have hw:w=v := congrArg Sigma.fst h
    subst w
    exact ⟨⟨k,z⟩,hz,eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨⟨k,z⟩,hz,h⟩
    exact ⟨⟨⟨v,k⟩,z⟩,hz,congrArg (Sigma.mk v) h⟩
theorem keptChildren_component (d:ℕ) (v:Vertex T d) (k:Fin (T.kinkCount d v))
    (x:FiniteKinkPlumbing.Space (childSign T d ⟨v,k⟩)) :
    (⟨⟨v,k⟩,x⟩:FiniteKinkMarkedAttachment.Children (childSign T d))∈keptChildren T d ↔
      (⟨k,x⟩:FiniteKinkMarkedAttachment.Children (nodeChildSign T d v))∈
        FiniteKinkAttachmentAtlas.keptChildren (nodeChildCount T d v) (nodeChildSign T d v) := by
  apply and_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨⟨⟨w,l⟩,z⟩,hz,h⟩
    have hw:(⟨w,l⟩:PortIndex T d)=⟨v,k⟩ := congrArg Sigma.fst h
    cases hw
    exact ⟨⟨k,z⟩,hz,congrArg (Sigma.mk k) (eq_of_heq (Sigma.mk.inj h).2)⟩
  · rintro ⟨⟨l,z⟩,hz,h⟩
    have hl:l=k := congrArg Sigma.fst h
    subst l
    exact ⟨⟨⟨v,k⟩,z⟩,hz,congrArg (@Sigma.mk (PortIndex T d)
      (fun a=>FiniteKinkPlumbing.Space (childSign T d a)) ⟨v,k⟩) (eq_of_heq (Sigma.mk.inj h).2)⟩

theorem modelHomeomorph_boundary_iff (d:ℕ) (q:ModelStage T d) :
    q∈modelPhysicalBoundary T d ↔ (modelHomeomorph T d q).2∈
      FiniteKinkAttachmentAtlas.physicalBoundary (T.sign d (modelHomeomorph T d q).1)
        (nodeChildCount T d (modelHomeomorph T d q).1) (nodeChildSign T d (modelHomeomorph T d q).1) := by
  induction q using Quot.ind with
  | mk q=>
    cases q with
    | inl p=>
      rcases p with ⟨⟨v,k⟩,x⟩
      change adjunctionCell (FiniteKinkMarkedAttachment.childMark (childSign T d)) (frontierMark T d)
        ⟨⟨v,k⟩,x⟩∈MarkedAdjunctionBoundary.quotientSet _ _ (keptChildren T d) (keptFrontier T d) ↔
        FiniteKinkActualChildren.childInclusion (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v) k x∈
          FiniteKinkAttachmentAtlas.physicalBoundary (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v)
      exact (MarkedAdjunctionBoundary.cell_mem_iff _ _
        (FiniteKinkMarkedAttachment.injective_childMark _) (injective_frontierMark T d)
        _ _ (markEdge T d) (childMark_mem_kept_iff T d) (frontierMark_mem_kept_iff T d) _).trans
          ((keptChildren_component T d v k x).trans
            (FiniteKinkAttachmentAtlas.cell_mem_physicalBoundary_iff (T.sign d v)
              (nodeChildCount T d v) (nodeChildSign T d v) ⟨k,x⟩).symm)
    | inr p=>
      rcases p with ⟨v,x⟩
      change adjunctionLower (i:=FiniteKinkMarkedAttachment.childMark (childSign T d)) (frontierMark T d)
        ⟨v,x⟩∈MarkedAdjunctionBoundary.quotientSet _ _ (keptChildren T d) (keptFrontier T d) ↔
        FiniteKinkActualChildren.parentInclusion (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v) x∈
          FiniteKinkAttachmentAtlas.physicalBoundary (T.sign d v) (nodeChildCount T d v) (nodeChildSign T d v)
      exact (MarkedAdjunctionBoundary.lower_mem_iff _ _
        (FiniteKinkMarkedAttachment.injective_childMark _) (injective_frontierMark T d)
        _ _ (markEdge T d) (childMark_mem_kept_iff T d) (frontierMark_mem_kept_iff T d) _).trans
          ((keptFrontier_component T d v x).trans
            (FiniteKinkAttachmentAtlas.lower_mem_physicalBoundary_iff (T.sign d v)
              (nodeChildCount T d v) (nodeChildSign T d v) x).symm)
end Poincare4D.FiniteBranchingPlumbingTower
