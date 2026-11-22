import B7OuterRooms

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped ContinuousMap
namespace Poincare4D.B7OuterCollar

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower RootTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open SmoothStageLead SeamCompression B7Thinning B7Theorem42Actual B7RetainedScale
open DifferentialGeometry.Topology
open B7Parent (NormalDisk)
open B7AngularRepair (Rooms)

variable {Q : LevelTree} {I : Rooms Q} (W : OuterRooms I)

def root (G : GeometricTower Q 3) :
    RootThinning (half Q) (half_pos Q) (half_lt_one Q) G :=
  B7AngularRepair.rootThinningWithMotionScale (half Q) (half_pos Q) (half_lt_one Q) G
    (motion W) (replacement (rootRooms Q))

def rootMap (G : GeometricTower Q 3) : C(RootBlock Q, Stage Q 3) :=
  (root W G).into (half Q) (half_pos Q) (half_lt_one Q)

theorem rootSpineFixed (G : GeometricTower Q 3) :
    B7GraftSource.RootSpineFixed G (rootMap W G) := by
  constructor
  · intro x
    let c : PlacementContract.ActualCore (RootSign Q) := ⟨_,mem_range_self x⟩
    exact (root W G).into_core (half Q) (half_pos Q) (half_lt_one Q) c
  · intro a z
    obtain ⟨k,rfl⟩ := rootPort_surjective Q a
    obtain ⟨z,t⟩ := z
    exact (root W G).into_connecting (half Q) (half_pos Q) (half_lt_one Q) k z t

theorem root_matches_child (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)) :
    rootMap W G (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
      (actualPlacement h41 G pin).I.into (B7GraftSource.into Q (ChildTree h41 G pin) a 2
        (PlacementContractR3.rootMark (ChildTree h41 G pin a) 2 x)) := by
  refine Eq.trans ?_ (B7AngularRepair.repairedRoot_matches_child I h41 G pin a x)
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let a := rootPort Q k
  let T := ChildTree h41 G pin
  let p := Thm51Rows34.castTorus (markCount h41 G pin a) x
  have ha : B7GraftPaste.attachInRoot Q T a x = (rootAttach Q k p).val := by
    apply B7GraftPaste.rootBlock_injective Q T 2
    refine (B7GraftPaste.rootBlock_attach Q T 2 a x).trans ?_
    refine (B7GraftSource.into_rootMark Q T a 2 x).symm.trans ?_
    exact B7GraftSource.canonical_into_rootMark Q G pin
      (Row4Design.theorem42ChildReembeddings h41 G pin).J a x
  rw [ha]
  exact ((root W G).into_attach (half Q) (half_pos Q) (half_lt_one Q) k p).trans
    ((B7AngularRepair.repairedRoot I G).into_attach (half Q) (half_pos Q) (half_lt_one Q) k p).symm

theorem root_overlap (G : GeometricTower Q 3) (k : RootPort Q) :
    range (rootMap W G) ∩ oldAttach Q k = range (B7AngularRepair.repairedRootMap I G) ∩ oldAttach Q k :=
  ((root W G).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k).trans
    ((B7AngularRepair.repairedRoot I G).old_overlap (half Q) (half_pos Q) (half_lt_one Q) k).symm

def cylinderPoint (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval) : RootBlock Q :=
  let S := rootSpine G
  S.cylinder (mappingCylinderProduct S.collapse (p,t))

def newTime (p : RootPositive Q) (t : unitInterval) : unitInterval :=
  let d := replacement (rootRooms Q)
  scaledTime d.scale d.pos d.le_one (p,t)

theorem root_cylinder (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval) :
    let b := ((motion W).move (t,p)).2
    rootMap W G (cylinderPoint G p t) = rootIn Q (cylinderPoint G b (newTime b t)) :=
  congrArg (rootIn Q) (B7AngularRepair.rootThinningWithMotionScale_cylinder (half Q) (half_pos Q)
    (half_lt_one Q) G (motion W) (replacement (rootRooms Q)) p t)

theorem frontier_subset_identityRoom (k : RootPort Q) :
    frontier (carrier (rootRooms Q) k) ⊆ identityRoom W k := by
  let D := rootRooms Q
  intro p hp
  have hc : p ∈ carrier D k := by
    have h := frontier_subset_closure hp
    rwa [(closed_carrier D k).closure_eq] at h
  let q := coords D k ⟨p,hc⟩
  have he : point D k q = p := point_coords D k ⟨p,hc⟩
  have hnot : ¬ ‖q.2.val‖ < D.radius k := by
    intro h
    have ho : p ∈ openCarrier D k := he ▸ (point_open_iff D k q).2 h
    have hin : openCarrier D k ⊆ interior (carrier D k) :=
      interior_maximal (openCarrier_subset D k) (open_openCarrier D k)
    exact hp.2 (hin ho)
  rw [← he]
  exact boundary_mem_identityRoom W k q
    (le_antisymm (mem_closedBall_zero_iff.mp q.2.property) (le_of_not_gt hnot))

theorem root_on_identityRoom (G : GeometricTower Q 3) (k : RootPort Q) (p : RootPositive Q)
    (t : unitInterval) (hp : p ∈ identityRoom W k) :
    rootMap W G (cylinderPoint G p t) = rootIn Q (cylinderPoint G p (newTime p t)) := by
  rw [root_cylinder,move_eq_id_on_room W k t hp]

theorem root_cylinder_agrees (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval)
    (he : (motion W).move (t,p) = (B7AngularRepair.repairedMotion I).move (t,p)) :
    rootMap W G (cylinderPoint G p t) = B7AngularRepair.repairedRootMap I G (cylinderPoint G p t) := by
  rw [root_cylinder,he]
  exact (B7AngularRepair.repairedRoot_native I G p t).symm

theorem root_agrees_off_outerWindows (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval)
    (hp : ∀ k, p ∉ outerWindow W k) :
    rootMap W G (cylinderPoint G p t) = B7AngularRepair.repairedRootMap I G (cylinderPoint G p t) :=
  root_cylinder_agrees W G p t (move_agrees_off_outerWindows W t p hp)

theorem root_agrees_off_two_windows (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval)
    (hi : ∀ k, p ∉ B7AngularRepair.bendWindow I k)
    (ho : ∀ k, p ∉ outerWindow W k) :
    rootMap W G (cylinderPoint G p t) = replacedRootMap G (cylinderPoint G p t) :=
  (root_agrees_off_outerWindows W G p t ho).trans
    (B7AngularRepair.repairedRoot_native_localized I G p t hi)

theorem retained_preimage_eq (k : RootPort Q) (u : unitInterval)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) :
    ((motion W).move (u,point (rootRooms Q) k q)).2 ∈ Retained Q ↔
      ((B7AngularRepair.repairedMotion I).move (u,point (rootRooms Q) k q)).2 ∈ Retained Q :=
  (retained_preimage W k u q).trans (B7AngularRepair.retained_preimage I k u q).2.1.symm

theorem scale_eq_metric_on_identityRoom {η : ℝ} (hη : 0 < η) (k : RootPort Q) (p : RootPositive Q)
    (hp : p ∈ identityRoom (chooseOuter (I := I) hη) k) :
    (replacement (rootRooms Q)).scale p = (OldScale Q).scale p := by
  let D := rootRooms Q
  let A := chooseOuter (I := I) hη
  by_cases hc : p ∈ carrier D k
  · let q := coords D k ⟨p,hc⟩
    have hr : B7RetainedScale.outerRadius D k ≤ ‖q.2.val‖ := by
      have h1 := identity_radius A k ⟨p,hc⟩ hp
      have h2 := chooseOuter_metric (I := I) hη k
      linarith [(A k).pos]
    have hpt : point D k q = p := point_coords D k ⟨p,hc⟩
    rw [← hpt]
    exact replacement_outer D k q hr
  · apply pastedScale_off D
    intro j hj
    by_cases he : j = k
    · exact hc (he ▸ hj)
    · exact identity_avoids_other A k hp he hj

theorem root_preserves_inner (G : GeometricTower Q 3) (k : RootPort Q)
    (q : loopCircle × NormalDisk ((rootRooms Q).radius k)) (t : unitInterval)
    (hq : ‖q.2.val‖ ≤ delta Q k + (I k).value) :
    let p := point (rootRooms Q) k q
    rootMap W G (cylinderPoint G p t) = B7AngularRepair.repairedRootMap I G (cylinderPoint G p t) :=
  root_cylinder_agrees W G _ t (move_agrees_below W k t q (hq.trans (W k).separate.le))

end Poincare4D.B7OuterCollar
