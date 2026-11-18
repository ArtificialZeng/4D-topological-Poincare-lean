import B7RoofCoverRetractions
import Poincare4D.FiniteKinkAttachmentPaths

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage blockIn)
open B7Roof (positiveFace rootBlock sign meridianCorePoint)
open Row4Design (branchSet)
open SmoothStageLead (SeamIndex)
open Thm51Rows34 (one)
open ActualPositiveRayOpenProof (coreCompl)
open ActualLowSpinePi1Proof (block_path_pushoff rayHomeo rayHomeo_one oneTime)
open DifferentialGeometry.Topology (loopCircle)
open B7Parent (NormalDisk)

namespace Retraction
variable {Q : LevelTree} {A K : Set (Stage Q 3)} (R : Retraction A K)

def inclusion : C(↥K,↥A) := ⟨Set.inclusion R.subset, continuous_subtype_val.subtype_mk _⟩

def retract : C(↥A,↥K) :=
  ⟨fun x => ⟨(R.motion (1,x)).val,R.one_mem x⟩,
    (continuous_subtype_val.comp (R.motion.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem retract_inclusion (x : ↥K) : R.retract (R.inclusion x) = x :=
  Subtype.ext (congrArg (fun y : ↥A => y.val) (R.fixed 1 (R.inclusion x) x.property))

def track (x : ↥A) : Path x (R.inclusion (R.retract x)) where
  toFun t := R.motion (t,x)
  continuous_toFun := R.motion.continuous.comp (continuous_id.prodMk continuous_const)
  source' := R.zero x
  target' := rfl

def homotopy : (ContinuousMap.id ↥A).Homotopy (R.inclusion.comp R.retract) where
  toContinuousMap := R.motion
  map_zero_left := R.zero
  map_one_left := fun _ => rfl

def homotopyEquiv : ↥A ≃ₕ ↥K where
  toFun := R.retract
  invFun := R.inclusion
  left_inv := ⟨R.homotopy.symm⟩
  right_inv := by
    rw [show R.retract.comp R.inclusion = ContinuousMap.id ↥K from
      ContinuousMap.ext R.retract_inclusion]

include R in
theorem pathConnected (hK : IsPathConnected K) : IsPathConnected A := by
  let h := isPathConnected_iff_pathConnectedSpace.mp hK
  apply isPathConnected_iff_pathConnectedSpace.mpr
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx⟩ := hK.nonempty
    exact ⟨R.inclusion ⟨x,hx⟩⟩
  · intro x y
    exact ⟨((R.track x).trans ((PathConnectedSpace.somePath (R.retract x) (R.retract y)).map
      R.inclusion.continuous)).trans (R.track y).symm⟩
end Retraction

theorem face_pathConnected (Q : LevelTree) : IsPathConnected (positiveFace Q) := by
  let h : PathConnectedSpace ↥(coreCompl (sign Q)) := by
    refine ⟨⟨meridianCorePoint Q one⟩,?_⟩
    intro x y
    have hx : x.val ∉ FiniteKinkRetraction.coreSet (sign Q) := by
      rw [← FiniteKinkRetraction.range_coreDisk]
      exact x.property
    have hy : y.val ∉ FiniteKinkRetraction.coreSet (sign Q) := by
      rw [← FiniteKinkRetraction.range_coreDisk]
      exact y.property
    obtain ⟨p,hp,_⟩ := block_path_pushoff (sign Q) hx hy (PathConnectedSpace.somePath x.val y.val)
    have hpath (t : I) : p t ∈ coreCompl (sign Q) := by
      change p t ∉ range (FiniteKinkCore.coreDisk _)
      rw [FiniteKinkRetraction.range_coreDisk]
      exact hp t
    exact ⟨{
      toFun t := ⟨p t, hpath t⟩
      continuous_toFun := p.continuous.subtype_mk hpath
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }⟩
  let f : ↥(coreCompl (sign Q)) → Stage Q 3 :=
    fun x => rootBlock Q ((rayHomeo (sign Q)).symm x).1.val
  have hf : Continuous f := (rootBlock Q).continuous.comp
    (continuous_subtype_val.comp (continuous_fst.comp (rayHomeo (sign Q)).symm.continuous))
  have he : range f = positiveFace Q := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨_, ((rayHomeo (sign Q)).symm p).1.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      refine ⟨rayHomeo (sign Q) (⟨p,hp⟩,oneTime),?_⟩
      change rootBlock Q ((rayHomeo (sign Q)).symm (rayHomeo (sign Q) (⟨p,hp⟩,oneTime))).1.val = _
      rw [Homeomorph.symm_apply_apply]
  rw [← he]
  exact isPathConnected_range hf

theorem torus_pathConnected (Q : LevelTree) (a : PortIndex Q 0) :
    IsPathConnected (torus Q a) := by
  let s := (seam Q a).val
  let _ : PathConnectedSpace (NormalDisk 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0,by simp⟩)
  let _ : PathConnectedSpace (FiniteKinkPorts.OuterTorus s.count) :=
    (FiniteOuterCoordinates.torusCoordinates s.count 1 (by norm_num)).symm.pathConnectedSpace
  have hm : Continuous s.childMark :=
    (blockIn Q 3 (s.d+1) s.hd s.w).continuous.comp
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).continuous
  exact isPathConnected_range hm

variable {Q : LevelTree} {J : Input Q} (D : Radii J)

theorem principal_pathConnected : IsPathConnected (principal D) :=
  (principalRetraction D).pathConnected (face_pathConnected Q)

theorem childOpen_pathConnected (a : PortIndex Q 0) : IsPathConnected (childOpen D a) :=
  (childRetraction D a).pathConnected (B7UpperAccess.oldPiece_pathConnected Q a)

theorem overlap_pathConnected (a : PortIndex Q 0) : IsPathConnected (principal D ∩ childOpen D a) :=
  (overlapRetraction D a).pathConnected (torus_pathConnected Q a)

end Poincare4D.B7RoofCover
