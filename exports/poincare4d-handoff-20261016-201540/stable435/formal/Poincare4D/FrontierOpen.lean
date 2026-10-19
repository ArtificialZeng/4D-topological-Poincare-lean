import Poincare4D.BranchingTower
import Poincare4D.CompatibleAdjunctionTransfer

/-! The entire actual frontier away from its original outer markings is
open embedded in each recursive stage. Every full next attaching tube lies
in this region, with its actual coordinates and continuous factorization. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteBranchingPlumbingTower
open Set Metric Topology Function ContinuousMap DifferentialGeometry.Topology GlobalSelfPlumbing
variable (T:LevelTree)

def outerMark (d:ℕ) : C(FiniteKinkMarkedAttachment.Trace (T.kinkCount d),Frontier T d) :=
  ⟨FiniteKinkMarkedAttachment.childMark (T.sign d),FiniteKinkMarkedAttachment.continuous_childMark (T.sign d)⟩
theorem isClosedEmbedding_outerMark (d:ℕ) : IsClosedEmbedding (outerMark T d) :=
  (outerMark T d).continuous.isClosedEmbedding (FiniteKinkMarkedAttachment.injective_childMark (T.sign d))

abbrev Away (d:ℕ) := (range (outerMark T d))ᶜ
def awayInclusion (d:ℕ) : Away T d→Stage T d := frontierInclusion T d ∘ Subtype.val

def awayReindex (d:ℕ) : Away T (d+1)→AdjunctionOffTrace.CellAway
    (FiniteKinkMarkedAttachment.childMark (childSign T d)) :=
  fun x=>⟨(childFrontierHomeomorph T d).symm x.val,inverse_not_outerTrace T d x.val x.2⟩
theorem isOpenEmbedding_awayReindex (d:ℕ) : IsOpenEmbedding (awayReindex T d) :=
  TwoKinkAtlas.isOpenEmbedding_intoSubset
    (fun x:Away T (d+1)=>(childFrontierHomeomorph T d).symm x.val)
    ((childFrontierHomeomorph T d).symm.isOpenEmbedding.comp
      (isClosedEmbedding_outerMark T (d+1)).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal)
    (range (FiniteKinkMarkedAttachment.childMark (childSign T d)))ᶜ
      (fun x=>inverse_not_outerTrace T d x.val x.2)

theorem isOpenEmbedding_awayInclusion (d:ℕ) : IsOpenEmbedding (awayInclusion T d) := by
  cases d with
  | zero=>exact (isClosedEmbedding_outerMark T 0).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
  | succ d=>
    have hf:Injective (FiniteKinkMarkedAttachment.parentMark (attachingMap T d)) :=
      injective_markedAttachingMap T d
    have hc:IsClosed (range (FiniteKinkMarkedAttachment.childMark (childSign T d))) :=
      (isCompact_range (FiniteKinkMarkedAttachment.continuous_childMark (childSign T d))).isClosed
    exact (AdjunctionOffTrace.isOpenEmbedding_cellAwayMap _ _ hf hc).comp (isOpenEmbedding_awayReindex T d)

theorem isOpen_range_awayInclusion (d:ℕ) : IsOpen (range (awayInclusion T d)) :=
  (isOpenEmbedding_awayInclusion T d).isOpen_range

def frontierMark (d:ℕ) : C(FiniteKinkMarkedAttachment.Trace (childCount T d),Frontier T d) :=
  ⟨FiniteKinkMarkedAttachment.parentMark (attachingFamily T d),
    FiniteKinkMarkedAttachment.continuous_parentMark (attachingFamily T d)⟩
theorem injective_frontierMark (d:ℕ) : Injective (frontierMark T d) :=
  FiniteKinkMarkedAttachment.injective_parentMark _
    (fun a=>(isClosedEmbedding_frontierPort T d a _).injective) (disjoint_attachingFamily T d)

def markIntoAway (d:ℕ) : C(FiniteKinkMarkedAttachment.Trace (childCount T d),Away T d) :=
  ⟨fun a=>⟨frontierMark T d a,frontierPort_not_outerTrace T d a.1 _ a.2⟩,
    (frontierMark T d).continuous.subtype_mk _⟩
theorem markIntoAway_val (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    (markIntoAway T d a).val=frontierMark T d a := rfl
theorem isClosedEmbedding_markIntoAway (d:ℕ) : IsClosedEmbedding (markIntoAway T d) :=
  (markIntoAway T d).continuous.isClosedEmbedding (fun _a _b h=>injective_frontierMark T d (congrArg Subtype.val h))
theorem awayInclusion_mark (d:ℕ) (a:FiniteKinkMarkedAttachment.Trace (childCount T d)) :
    awayInclusion T d (markIntoAway T d a)=markedAttachingMap T d a := rfl
end Poincare4D.FiniteBranchingPlumbingTower
