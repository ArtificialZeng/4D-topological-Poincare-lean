import A9XDiskRegular6

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (Label center)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open ThreeStageSmoothAtlas (blockSrc blockMap diskPoint diskChart diskSource portMap)

def depthTwoCrossingRead {Q : LevelTree} (a : PortIndex Q 1) (k : Fin (childCount Q 1 a))
    (b : Bool) (z : Plane) : FourSpace :=
  if b then (center (k,false),
    KinkyPlumbing.planeTwist (Q.sign 2 ((Q.children 1).symm a) k) (z-center (k,true)))
  else (z,0)

theorem depthTwoCrossingRead_at_center {Q : LevelTree} (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (b : Bool) :
    depthTwoCrossingRead a k b (center (k,b)) = (center (k,false),0) := by
  cases b <;> simp [depthTwoCrossingRead]

theorem depthTwoCrossingRead_mem {Q : LevelTree} (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (b : Bool) (z : Plane)
    (hz : dist z (center (k,b)) < normalRadius) :
    depthTwoCrossingRead a k b z ∈ diskSource (k,false) := by
  cases b
  · change dist z (center (k,false)) < 1/2 ∧ ‖(0 : ℂ)‖ < normalRadius
    exact ⟨hz.trans (by norm_num [normalRadius]),by norm_num [normalRadius]⟩
  · change dist (center (k,false)) (center (k,false)) < 1/2 ∧
      ‖KinkyPlumbing.planeTwist _ (z-center (k,true))‖ < normalRadius
    rw [dist_self,ThreeStageSmoothAtlas.norm_planeTwist,← dist_eq_norm]
    exact ⟨by norm_num,hz⟩

/-- Read both literal core sheets in the same left-port chart, near
their respective source centres. The right sheet occupies the other plane. -/
theorem joinedCore_read_child_crossing {Q : LevelTree} (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) (b : Bool) (z : Plane)
    (hz : dist z (center (k,b)) < normalRadius) :
    let w := (Q.children 1).symm a
    let p := depthTwoCrossingRead a k b z
    (joinedCore a z).val = blockIn Q 2 2 le_rfl w
      (blockMap (Q.sign 2 w) (some (k,false)) ⟨p,depthTwoCrossingRead_mem a k b z hz⟩).val := by
  let w := (Q.children 1).symm a
  let sign := Q.sign 2 w
  let j : Label (childCount Q 1 a) := (k,b)
  have hSrc : (z,0) ∈ diskSource j := by
    exact ⟨hz.trans (by norm_num [normalRadius]),by norm_num [normalRadius]⟩
  let d : FiniteKinkCore.SourceDisk (childCount Q 1 a) :=
    ⟨z,mem_closedBall_zero_iff.mpr (ThreeStageSmoothAtlas.diskSource_norm_lt hSrc).le⟩
  let e : FiniteKinkCore.holePiece j :=
    ⟨d,hz.le.trans (by norm_num [normalRadius,portRadius])⟩
  let q := GlobalPlumbingCore.localAxis (sign k) b (FiniteKinkCore.holeCoordinate j e)
  have he : diskPoint sign (k,false) q = depthTwoCrossingRead a k b z := by
    have hh : (ThreeStageSmoothAtlas.homeo sign k q : FourSpace) =
        if b then KinkyPlumbing.signedSwap (sign k) (z-center j,0) else (z-center j,0) := by
      change KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q = _
      exact GlobalPlumbingCore.localAxis_realization _ _ _
    unfold diskPoint depthTwoCrossingRead
    rw [hh]
    cases b
    · change (z-center (k,false),0)+(center (k,false),0) = (z,0)
      exact Prod.ext (sub_add_cancel _ _) (zero_add 0)
    · simp [j,sign,w,portMap,KinkyPlumbing.signedSwap_apply] <;> rfl
  have hp : diskPoint sign (k,false) q ∈ diskSource (k,false) :=
    he.symm ▸ depthTwoCrossingRead_mem a k b z hz
  let P : diskSource (k,false) := ⟨depthTwoCrossingRead a k b z,depthTwoCrossingRead_mem a k b z hz⟩
  let P' : diskSource (k,false) := ⟨diskPoint sign (k,false) q,hp⟩
  have hEq : P' = P := Subtype.ext he
  have hq : diskChart sign (k,false) P = FiniteKinkPlumbing.localInclusion sign k q :=
    (congrArg (diskChart sign (k,false)) hEq.symm).trans
      (ThreeStageSmoothAtlas.diskChart_diskPoint sign (k,false) q hp)
  change (joinTrack a (1,d.val)).val = _
  rw [joinTrack_disk a 1 d]
  change blockIn Q 2 2 le_rfl w (FiniteKinkCore.coreDisk sign d) =
    blockIn Q 2 2 le_rfl w (diskChart sign (k,false)
      ⟨depthTwoCrossingRead a k b z,depthTwoCrossingRead_mem a k b z hz⟩)
  apply congrArg (blockIn Q 2 2 le_rfl w)
  exact (FiniteKinkCore.core_on_holePiece sign j e).trans hq.symm

theorem joinedCore_child_centres_meet {Q : LevelTree} (a : PortIndex Q 1)
    (k : Fin (childCount Q 1 a)) :
    joinedCore a (center (k,false)) = joinedCore a (center (k,true)) := by
  apply Subtype.ext
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  let w := (Q.children 1).symm a
  let p : diskSource (k,false) :=
    ⟨depthTwoCrossingRead a k false (center (k,false)),
      depthTwoCrossingRead_mem a k false _ (by simpa only [dist_self] using hn)⟩
  let q : diskSource (k,false) :=
    ⟨depthTwoCrossingRead a k true (center (k,true)),
      depthTwoCrossingRead_mem a k true _ (by simpa only [dist_self] using hn)⟩
  have hpq : p = q := Subtype.ext ((depthTwoCrossingRead_at_center a k false).trans
    (depthTwoCrossingRead_at_center a k true).symm)
  let E := fun v : diskSource (k,false) =>
    blockIn Q 2 2 le_rfl w (diskChart (Q.sign 2 w) (k,false) v)
  calc
    (joinedCore a (center (k,false))).val = E p := joinedCore_read_child_crossing a k false _
      (by simpa only [dist_self] using hn)
    _ = E q := congrArg E hpq
    _ = (joinedCore a (center (k,true))).val :=
      (joinedCore_read_child_crossing a k true _ (by simpa only [dist_self] using hn)).symm

theorem child_centres_distinct {n : ℕ} (k : Fin n) : center (k,false) ≠ center (k,true) := by
  have hsep := FiniteKinkPorts.center_separation (k,false) (k,true) (show (k,false) ≠ (k,true) from fun e => by
    have h : false = true := congrArg Prod.snd e
    cases h)
  intro he
  rw [he,dist_self] at hsep
  norm_num at hsep

end Poincare4D.A9X
