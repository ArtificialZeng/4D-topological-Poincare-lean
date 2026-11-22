import B7UpperGeometry
import B7UpperComponents

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContinuousMap
namespace Poincare4D.B7UpperAccess

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Thm51Rows34.R2 (ComponentAccess basedUpperImage)

variable {Q : LevelTree}

theorem oldPiece_compact (Q : LevelTree) (a : PortIndex Q 0) : IsCompact (oldPiece Q a) := by
  change IsCompact (Row4Design.branchSet Q 2 a)
  rw [← B7A.into_range Q a 2]
  exact isCompact_range (B7A.into Q a 2).continuous

theorem newPiece_compact (I : Input Q) (a : PortIndex Q 0) : IsCompact (newPiece I a) := by
  let F := B7BBranch.theorem42AdjustedChildFamily I.h41 I.G I.pin I.C I.lam I.hpos I.hlt
  exact isCompact_range (F.child a).map.continuous

theorem oldPiece_pathConnected (Q : LevelTree) (a : PortIndex Q 0) :
    IsPathConnected (oldPiece Q a) := by
  change IsPathConnected (Row4Design.branchSet Q 2 a)
  rw [← B7A.into_range Q a 2]
  let _ := stage_pathConnected (B7A.tree Q a) 2
  exact isPathConnected_range (B7A.into Q a 2).continuous

theorem newPiece_pathConnected (I : Input Q) (a : PortIndex Q 0) :
    IsPathConnected (newPiece I a) := by
  let D := Row4Design.theorem42ChildReembeddings I.h41 I.G I.pin
  let F := B7BBranch.theorem42AdjustedChildFamily I.h41 I.G I.pin I.C I.lam I.hpos I.hlt
  let _ := stage_pathConnected (D.J a).tree 2
  exact isPathConnected_range (F.child a).map.continuous

theorem oldPiece_isClopen (Q : LevelTree) (a : PortIndex Q 0) :
    IsClopen (Subtype.val ⁻¹' oldPiece Q a : Set ↥(Thm51Rows34.upperPart Q 3)) :=
  piece_isClopen (upper_eq_union Q) (fun b => (oldPiece_compact Q b).isClosed)
    (B7BBranch.branchSet_pairwise_disjoint Q 2) a

theorem newPiece_isClopen (I : Input Q) (a : PortIndex Q 0) :
    IsClopen (Subtype.val ⁻¹' newPiece I a : Set ↥(newUpper I)) :=
  piece_isClopen rfl (fun b => (newPiece_compact I b).isClosed)
    (B7BBranch.theorem42AdjustedChildFamily I.h41 I.G I.pin I.C I.lam I.hpos I.hlt).pairwise_disjoint a

/-- Both access structures are built from actual pieces. One root-block path
is chosen for each port and used for both inclusions. -/
def actualWitness (I : Input Q) : Witness I := by
  let old := portAccessOfPieces (upper_eq_union Q) (fun a => (oldPiece_compact Q a).isClosed)
    (B7BBranch.branchSet_pairwise_disjoint Q 2) (oldPiece_pathConnected Q) (joint_mem_oldPiece Q)
  let new := portAccessOfPieces (show newUpper I = ⋃ a, newPiece I a from rfl)
    (fun a => (newPiece_compact I a).isClosed)
    (B7BBranch.theorem42AdjustedChildFamily I.h41 I.G I.pin I.C I.lam I.hpos I.hlt).pairwise_disjoint
    (newPiece_pathConnected I) (joint_mem_newPiece I)
  refine ⟨oldUpper_off I, newUpper_off I, newUpper_subset I, newPiece_subset I,
    joint_mem_oldPiece Q, joint_mem_newPiece I, rootBase_off I, old, new, ?_⟩
  intro a
  exact (Classical.choice (sharedWhisker I a)).cast rfl (Subtype.ext (old.anchor_eq a))

namespace Witness

variable {I : Input Q} (W : Witness I)

theorem comparison_piece (a : PortIndex Q 0) (x : ↥(newUpper I))
    (hx : x.val ∈ newPiece I a) : (W.comparison x).val ∈ oldPiece Q a :=
  W.piece_sub a hx

theorem comparison_component (x : ↥(newUpper I)) :
    W.old.component (W.comparison x) = W.new.component x := by
  by_contra h
  exact Set.disjoint_left.mp (B7BBranch.branchSet_pairwise_disjoint Q 2 h)
    (W.old.mem_component (W.comparison x)) (W.comparison_piece _ x (W.new.mem_component x))

theorem whisker_eq (a : PortIndex Q 0) :
    W.newAccess.whisker a = (W.oldAccess.whisker a).cast rfl (W.map_anchor a) := rfl

theorem oldLoop_map (a : PortIndex Q 0) (γ : Path (W.new.anchor a) (W.new.anchor a)) :
    (W.oldLoop a γ).map W.oldMap.continuous =
      (γ.map W.newMap.continuous).cast (W.map_anchor a).symm (W.map_anchor a).symm := by
  let h := congrArg W.oldMap (W.comparison_anchor a)
  calc
    _ = ((γ.map W.comparison.continuous).map W.oldMap.continuous).cast h h := rfl
    _ = (γ.map (W.oldMap.continuous.comp W.comparison.continuous)).cast h h := by
      rw [Path.map_map]
    _ = _ := rfl

private theorem whiskered_cast {Y : Type} [TopologicalSpace Y]
    {b x y : Y} (h : y = x) (w : Path b x) (p : Path y y) :
    (((w.cast rfl h).trans p).trans (w.cast rfl h).symm) =
      ((w.trans (p.cast h.symm h.symm)).trans w.symm) := by
  subst y
  rfl

/-- The new loop and its literal old-carrier image give the same based class
in the original root-spine complement. -/
theorem loopClass_eq (a : PortIndex Q 0) (γ : Path (W.new.anchor a) (W.new.anchor a)) :
    W.newAccess.loopClass a γ = W.oldAccess.loopClass a (W.oldLoop a γ) := by
  unfold ComponentAccess.loopClass
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((W.whisker a).cast rfl (W.map_anchor a)).trans (γ.map W.newMap.continuous) |>.trans
        ((W.whisker a).cast rfl (W.map_anchor a)).symm)) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((W.whisker a).trans ((W.oldLoop a γ).map W.oldMap.continuous)).trans (W.whisker a).symm))
  rw [W.oldLoop_map, whiskered_cast]

theorem basedUpperImage_le : basedUpperImage W.newAccess ≤ basedUpperImage W.oldAccess := by
  unfold basedUpperImage
  apply Subgroup.closure_mono
  rintro _ ⟨a, γ, rfl⟩
  exact ⟨a, W.oldLoop a γ, (W.loopClass_eq a γ).symm⟩

end Witness

theorem actualUpperAccess : actualUpperAccessTarget := by
  intro h41 Q G pin B C lam hpos hlt
  let W := actualWitness ⟨h41, G, pin, B, C, lam, hpos, hlt⟩
  exact ⟨W, W.loopClass_eq, W.basedUpperImage_le⟩

end Poincare4D.B7UpperAccess
