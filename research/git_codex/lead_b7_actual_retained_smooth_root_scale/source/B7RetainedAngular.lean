import B7RetainedPatches
import Lean

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace Poincare4D.B7RetainedScale

open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead B7Thinning B7Theorem42Actual
open DifferentialGeometry.Topology
open B7Parent (NormalDisk patchCoordinates radialIsotopy radialDiskAt)

/- The choice and fold are the source-bound private helpers of the accepted
root motion. The literal names keep this proof on the same finite fold. -/
open Lean in
local macro "acceptedFold" : term =>
  pure (mkIdent (((`_private.B7RootMotion).num 0 |>.str "Poincare4D" |>.str "B7Thinning").str "composeList"))

open Lean in
local macro "acceptedFoldOn" : term =>
  pure (mkIdent (((`_private.B7RootMotion).num 0 |>.str "Poincare4D" |>.str "B7Thinning").str "composeList_on"))

def acceptedTiles (Q : LevelTree) :=
  rootTiles (fun i => (certifiedCollars Q).seam i.val) (half Q) (half_pos Q) (half_lt_one Q)

theorem acceptedTiles_support (Q : LevelTree) (k : RootPort Q) :
    (acceptedTiles Q).support k = {p | rootBoundaryIn Q p.2 ∈
      B7Parent.closedImage (collar Q k) ((rootRooms Q).radius k)} := rfl

private theorem motion_tile {Q : LevelTree} (k : RootPort Q)
    (u : unitInterval) (p : RootPositive Q)
    (hp : (u,positiveIn Q p) ∈ (acceptedTiles Q).support k) :
    positiveIn Q ((B7OffSeam.cylinderMotion (Q := Q)).move (u,p)).2 =
      ((acceptedTiles Q).move k (u,positiveIn Q p)).2 := by
  classical
  let D := acceptedTiles Q
  let L : List (RootPort Q) := Finset.univ.toList
  let F := acceptedFold D.move L
  have h : F (u,positiveIn Q p) = D.move k (u,positiveIn Q p) :=
    acceptedFoldOn D.move D.support D.outside D.disjoint L (Finset.nodup_toList _)
      (by simp [L]) hp
  have hr : positiveIn Q ((B7OffSeam.cylinderMotion (Q := Q)).move (u,p)).2 =
      (F (u,positiveIn Q p)).2 := rfl
  exact hr.trans (congrArg Prod.snd h)

variable {Q : LevelTree} (k : RootPort Q)

def movedNormal (u : unitInterval) (z : NormalDisk ((rootRooms Q).radius k)) :
    NormalDisk ((rootRooms Q).radius k) :=
  radialDiskAt ((collar Q k).ε_pos.trans (collar Q k).ε_lt)
    ((rootRooms Q).lower k) (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k)) (u,z)

private theorem tile_move (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    ((acceptedTiles Q).move k (u,positiveIn Q (point (rootRooms Q) k q))).2 =
      seamToRoot Q k ((patchCoordinates (collar Q k) ((rootRooms Q).upper k))
        (q.1,movedNormal k u q.2)).val := by
  let D := rootRooms Q
  let S := Homeomorph.prodCongr (Homeomorph.refl unitInterval) (seamToRoot Q k)
  let C := collar Q k
  let I := radialIsotopy C (D.lower k) (D.upper k) (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k))
  let v := ((patchCoordinates C (D.upper k)) q).val
  have h : S (u,v) = (u,positiveIn Q (point D k q)) := rfl
  rw [← h]
  change (S (I (S.symm (S (u,v))))).2 = _
  rw [Homeomorph.symm_apply_apply]
  change seamToRoot Q k (I (u,v)).2 = _
  exact congrArg (seamToRoot Q k)
    (B7Parent.radialIsotopy_coordinates C (D.lower k) (D.upper k)
      (half_pos Q (rootPort Q k)) (half_lt_one Q (rootPort Q k)) u q)

/-- The selected tile of the old root motion has its literal radial normal
coordinate on the original disjoint closed carrier. -/
theorem motion_point (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    ((B7OffSeam.cylinderMotion (Q := Q)).move (u,point (rootRooms Q) k q)).2 =
      point (rootRooms Q) k (q.1,movedNormal k u q.2) := by
  have hp : (u,positiveIn Q (point (rootRooms Q) k q)) ∈ (acceptedTiles Q).support k := by
    rw [acceptedTiles_support]
    exact point_mem (rootRooms Q) k q
  have he := (motion_tile k u (point (rootRooms Q) k q) hp).trans (tile_move k u q)
  exact Subtype.ext (congrArg (fun p : RootBoundary Q => p.val) he)

theorem movedNormal_inner (u : unitInterval) (z : NormalDisk ((rootRooms Q).radius k))
    (hz : ‖z.val‖ ≤ delta Q k) :
    (movedNormal k u z).val = B7Parent.timeScale (half Q (rootPort Q k)) u • z.val :=
  B7Parent.radialNormal_inner hz

end Poincare4D.B7RetainedScale
