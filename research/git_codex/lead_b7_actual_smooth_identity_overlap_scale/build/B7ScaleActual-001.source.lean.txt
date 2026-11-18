import B7ScalePatch

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric
open scoped ContinuousMap ContDiff
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage GeometricTower RootTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)
open B7Thinning B7Theorem42Actual B7RetainedScale B7OuterCollar
open B7AngularRepair (Rooms)
open B7Parent (NormalDisk)
open DifferentialGeometry.Topology

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
  (A : Band W k E) {c : ℝ} (hc : 0 < c) (hc' : c < 1)

def root (G : GeometricTower Q 3) : RootThinning (half Q) (half_pos Q) (half_lt_one Q) G :=
  B7AngularRepair.rootThinningWithMotionScale (half Q) (half_pos Q) (half_lt_one Q) G
    (motion W) (patchedScale A hc hc')

def rootMap (G : GeometricTower Q 3) : C(RootBlock Q, Stage Q 3) :=
  (root A hc hc' G).into (half Q) (half_pos Q) (half_lt_one Q)

theorem rootSpineFixed (G : GeometricTower Q 3) :
    B7GraftSource.RootSpineFixed G (rootMap A hc hc' G) := by
  constructor
  · intro x
    let d : PlacementContract.ActualCore (RootSign Q) := ⟨_,mem_range_self x⟩
    exact (root A hc hc' G).into_core (half Q) (half_pos Q) (half_lt_one Q) d
  · intro a z
    obtain ⟨j,rfl⟩ := rootPort_surjective Q a
    obtain ⟨z,t⟩ := z
    exact (root A hc hc' G).into_connecting (half Q) (half_pos Q) (half_lt_one Q) j z t

theorem root_matches_child (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (a : PortIndex Q 0) (x : RootTorus (ChildTree h41 G pin a)) :
    rootMap A hc hc' G (B7GraftPaste.attachInRoot Q (ChildTree h41 G pin) a x) =
      (actualPlacement h41 G pin).I.into (B7GraftSource.into Q (ChildTree h41 G pin) a 2
        (PlacementContractR3.rootMark (ChildTree h41 G pin a) 2 x)) := by
  refine Eq.trans ?_ (B7OuterCollar.root_matches_child W h41 G pin a x)
  obtain ⟨j,rfl⟩ := rootPort_surjective Q a
  let a := rootPort Q j
  let T := ChildTree h41 G pin
  let p := Thm51Rows34.castTorus (markCount h41 G pin a) x
  have ha : B7GraftPaste.attachInRoot Q T a x = (rootAttach Q j p).val := by
    apply B7GraftPaste.rootBlock_injective Q T 2
    refine (B7GraftPaste.rootBlock_attach Q T 2 a x).trans ?_
    refine (B7GraftSource.into_rootMark Q T a 2 x).symm.trans ?_
    exact B7GraftSource.canonical_into_rootMark Q G pin
      (Row4Design.theorem42ChildReembeddings h41 G pin).J a x
  rw [ha]
  exact ((root A hc hc' G).into_attach (half Q) (half_pos Q) (half_lt_one Q) j p).trans
    ((B7OuterCollar.root W G).into_attach (half Q) (half_pos Q) (half_lt_one Q) j p).symm

def time (p : RootPositive Q) (t : unitInterval) : unitInterval :=
  let d := patchedScale A hc hc'
  scaledTime d.scale d.pos d.le_one (p,t)

def constTime (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (t : unitInterval) : unitInterval :=
  ⟨c*t.val,mul_nonneg hc t.property.1,
    (mul_le_mul_of_nonneg_right hc' t.property.1).trans (by simpa using t.property.2)⟩

theorem root_cylinder (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval) :
    let b := ((motion W).move (t,p)).2
    rootMap A hc hc' G (cylinderPoint G p t) = rootIn Q (cylinderPoint G b (time A hc hc' b t)) :=
  congrArg (rootIn Q) (B7AngularRepair.rootThinningWithMotionScale_cylinder (half Q) (half_pos Q)
    (half_lt_one Q) G (motion W) (patchedScale A hc hc') p t)

theorem root_on_identity (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval)
    (hp : p ∈ identityRoom W k) :
    rootMap A hc hc' G (cylinderPoint G p t) =
      rootIn Q (cylinderPoint G p (time A hc hc' p t)) := by
  rw [root_cylinder,move_eq_id_on_room W k t hp]

theorem root_agrees_where_scale (G : GeometricTower Q 3) (p : RootPositive Q) (t : unitInterval)
    (h : let b := ((motion W).move (t,p)).2
      (patchedScale A hc hc').scale b = (replacement (rootRooms Q)).scale b) :
    rootMap A hc hc' G (cylinderPoint G p t) = B7OuterCollar.rootMap W G (cylinderPoint G p t) := by
  rw [root_cylinder,B7OuterCollar.root_cylinder]
  congr 2
  apply Subtype.ext
  change (patchedScale A hc hc').scale ((motion W).move (t,p)).2 * t.val =
    (replacement (rootRooms Q)).scale ((motion W).move (t,p)).2 * t.val
  rw [h]

theorem root_on_constant_band (G : GeometricTower Q 3)
    (q : loopCircle × NormalDisk (E.rooms.radius k)) (t : unitInterval)
    (hl : R k-A.width ≤ ‖q.2.val‖) (hu : ‖q.2.val‖ ≤ R k+A.width) :
    let p := point E.rooms k q
    rootMap A hc hc' G (cylinderPoint G p t) =
      rootIn Q (cylinderPoint G p (constTime c hc.le hc'.le t)) := by
  dsimp only
  have hp : point E.rooms k q ∈ identityRoom W k :=
    extended_identity k E W q (lt_of_lt_of_le (by linarith [A.lower,A.pos]) hl)
  rw [root_on_identity A hc hc' G _ t hp]
  congr 2
  apply Subtype.ext
  change scaleFun A c (point E.rooms k q) * t.val = c * t.val
  rw [scale_constant A c q hl hu]

end Poincare4D.B7IdentityScale
