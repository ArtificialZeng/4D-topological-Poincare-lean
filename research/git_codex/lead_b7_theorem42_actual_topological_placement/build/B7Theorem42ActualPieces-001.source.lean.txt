import B7RootOverlap
import B7SourceSpineAgreement
import Nov18SmoothStageClosed
import SBA5R4Assembly

/-! Actual half-scale root and child maps for the original four-stage paste. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Theorem42Actual
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open PlacementContractR3 (Stage GeometricTower RootTorus blockIn rootMark physicalBoundary connecting)
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design SmoothStageLead SeamCompression B7Thinning B7BBranch

/-- A base and its actual seam charts on the original host. -/
structure Collars (Q : LevelTree) where
  base : StageBase Q 3
  seam : ∀ s : SeamIndex Q 3, SeamCollar base s

/-- Certified A2 together with the actual R4 parent compatibility supplies the host family. -/
def certifiedCollars (Q : LevelTree) : Collars Q := by
  let h := SBA5.R4.stageBase_of_A2certified_and_parentR4
    ParentCollarLead.pcollA2CertifiedTargetR2_holds_nov18
    SBA5.R4.parentCompatibilityTargetR4_holds Q 3
  exact ⟨Classical.choose h, fun s => Classical.choice (Classical.choose_spec h s)⟩

def half (Q : LevelTree) (_ : PortIndex Q 0) : ℝ := 1 / 2

theorem half_pos (Q : LevelTree) (a : PortIndex Q 0) : 0 < half Q a := by
  norm_num [half]

theorem half_lt_one (Q : LevelTree) (a : PortIndex Q 0) : half Q a < 1 := by
  norm_num [half]

variable {Q : LevelTree}

abbrev ChildTree (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
    (a : PortIndex Q 0) : LevelTree :=
  ((theorem42ChildReembeddings h41 G pin).J a).tree

theorem markCount (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
    (a : PortIndex Q 0) : (ChildTree h41 G pin a).kinkCount 0 (rootVertex _) = childCount Q 0 a :=
  ((theorem42ChildReembeddings h41 G pin).J a).into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)

/-- The original uncompressed parent attachment in the original host stage. -/
def hostAttach (Q : LevelTree) (a : PortIndex Q 0) (p : FiniteKinkPorts.OuterTorus (childCount Q 0 a)) :
    Stage Q 3 :=
  blockIn Q 3 0 (Nat.zero_le 3) a.1
    (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
      (fun k => childCount Q 0 ⟨a.1,k⟩) a.2 p)

variable (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G) (K : Collars Q)

def adjustedFamily : Theorem42AdjustedChildFamily K.seam
    (theorem42ChildReembeddings h41 G pin) (half Q) (half_pos Q) (half_lt_one Q) :=
  theorem42AdjustedChildFamily h41 G pin K.seam (half Q) (half_pos Q) (half_lt_one Q)

omit h41 pin in
def thinnedRoot : RootThinning (half Q) (half_pos Q) (half_lt_one Q) G :=
  rootThinning (half Q) (half_pos Q) (half_lt_one Q) G (fun i => K.seam i.val)

omit h41 pin in
def rootMap : C(B7GraftPaste.RootBlock Q, Stage Q 3) :=
  (thinnedRoot G K).into (half Q) (half_pos Q) (half_lt_one Q)

def childMap (a : PortIndex Q 0) : C(Stage (ChildTree h41 G pin a) 2, Stage Q 3) :=
  ((adjustedFamily h41 G pin K).child a).map

theorem childMap_mark (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)) :
    childMap h41 G pin K a (rootMark (ChildTree h41 G pin a) 2 x) =
      hostAttach Q a (compressMark (half Q a) (half_pos Q a) (half_lt_one Q a)
        (castTorus (markCount h41 G pin a) x)) :=
  ((adjustedFamily h41 G pin K).child a).root_eq x

/-- The whole matched disk is read from the child root mark, with its actual count transport. -/
theorem overlap (a : PortIndex Q 0) :
    range (rootMap G K) ∩ range (childMap h41 G pin K a) =
      range (fun x : RootTorus (ChildTree h41 G pin a) =>
        childMap h41 G pin K a (rootMark (ChildTree h41 G pin a) 2 x)) := by
  let f := fun p => hostAttach Q a (compressMark (half Q a) (half_pos Q a) (half_lt_one Q a) p)
  have h := theorem42_root_matches_children (half Q) (half_pos Q) (half_lt_one Q) h41 G pin K.seam a
  have hrange : range (rootMap G K) ∩ range (childMap h41 G pin K a) = range f := h.1
  rw [hrange]
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    let e := markCount h41 G pin a
    refine ⟨castTorus e.symm p, ?_⟩
    exact (childMap_mark h41 G pin K a (castTorus e.symm p)).trans
      (congrArg f (Row4Design.castTorus_symm e p))
  · rintro ⟨x,rfl⟩
    exact ⟨castTorus (markCount h41 G pin a) x, (childMap_mark h41 G pin K a x).symm⟩

/-- The original source entrance and the original host attachment use the same marked parameter. -/
theorem attach (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)) :
    rootMap G K (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
      childMap h41 G pin K a (rootMark (ChildTree h41 G pin a) 2 x) := by
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let b := rootPort Q k
  let T := ChildTree h41 G pin
  let p := castTorus (markCount h41 G pin b) x
  have ha : B7GraftPaste.attachInRoot Q T b x = (B7Thinning.rootAttach Q k p).val := by
    apply B7GraftPaste.rootBlock_injective Q T 2
    refine (B7GraftPaste.rootBlock_attach Q T 2 b x).trans ?_
    refine (B7GraftSource.into_rootMark Q T b 2 x).symm.trans ?_
    exact B7GraftSource.canonical_into_rootMark Q G pin (theorem42ChildReembeddings h41 G pin).J b x
  change rootMap G K (B7GraftPaste.attachInRoot Q T b x) = _
  rw [ha]
  exact ((thinnedRoot G K).into_attach (half Q) (half_pos Q) (half_lt_one Q) k p).trans
    (childMap_mark h41 G pin K b x).symm

omit h41 pin in
/-- The actual host root disk and each original generator cylinder are fixed pointwise. -/
theorem rootSpineFixed : B7GraftSource.RootSpineFixed G (rootMap G K) := by
  constructor
  · intro x
    let c : PlacementContract.ActualCore (RootSign Q) := ⟨_, mem_range_self x⟩
    exact (thinnedRoot G K).into_core (half Q) (half_pos Q) (half_lt_one Q) c
  · intro a z
    obtain ⟨k,rfl⟩ := rootPort_surjective Q a
    obtain ⟨z,t⟩ := z
    exact (thinnedRoot G K).into_connecting (half Q) (half_pos Q) (half_lt_one Q) k z t

end Poincare4D.B7Theorem42Actual
