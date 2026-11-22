import B7MarkedWindingCriterion
import B7KinkPhaseCorrection
import B7WindingAlgebra

/-! Remove all outgoing longitude windings without changing the incoming marked winding. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Metric Topology
open scoped ContinuousMap BigOperators
namespace Poincare4D.B7ChildOutgoing

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex rootVertex_unique)
open DifferentialGeometry.Topology (loopCircle)
open PlacementContractR3 (GeometricTower Stage blockIn)
open Thm51Rows34.R2 (BlockPin)
open GlobalPlumbingPushOff (NormalDisk)
open GlobalSelfPlumbing (normalRadius)
open B7ChildRootCore (markInBlock markedNormal markedMeridianClass)
open FramingInvariant (rotatedNormal)

def rootPortKink (T : LevelTree) : PortIndex T 0 ≃ Fin (T.kinkCount 0 (rootVertex T)) where
  toFun p := Fin.cast (congrArg (T.kinkCount 0) (rootVertex_unique T p.1)) p.2
  invFun k := ⟨rootVertex T,k⟩
  left_inv p := by
    obtain ⟨v,k⟩ := p
    have hv := rootVertex_unique T v
    subst v
    rfl
  right_inv _ := rfl

def outgoingKink (T : LevelTree) : Vertex T 1 ≃ Fin (T.kinkCount 0 (rootVertex T)) :=
  (T.children 0).trans (rootPortKink T)

theorem attach_root_index (T : LevelTree) (w : Vertex T 1) (p : OutgoingParams T w) :
    attach T w p = rootBlock T
      (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (rootVertex T))
        (fun _ => T.kinkCount 1 w) (outgoingKink T w) p) := by
  have h (v : Vertex T 0) (k : Fin (T.kinkCount 0 v)) :
      blockIn T 2 0 (Nat.zero_le _) v
        (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 v) (fun _ => T.kinkCount 1 w) k p) =
        rootBlock T (CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (rootVertex T))
          (fun _ => T.kinkCount 1 w) (rootPortKink T ⟨v,k⟩) p) := by
    have hv := rootVertex_unique T v
    subst v
    rfl
  exact h (T.children 0 w).1 (T.children 0 w).2

variable {Q : LevelTree} (a : PortIndex Q 0)
local notation "T" => B7A.tree Q a
local notation "R" => rootExterior T
local notation "s" => (T).sign 0 (rootVertex T)

private def rootBlockHomeo : FiniteKinkPlumbing.Space s ≃ₜ ↥(range (rootBlock T)) :=
  (SmoothStageLead.isEmbedding_blockIn T 2 0 (Nat.zero_le _) (rootVertex T)).toHomeomorph

def readRootBlock : C(↥R, FiniteKinkPlumbing.Space s) :=
  (⟨(rootBlockHomeo a).symm,(rootBlockHomeo a).symm.continuous⟩ :
    C(↥(range (rootBlock T)),FiniteKinkPlumbing.Space s)).comp (ContinuousMap.inclusion sdiff_subset)

theorem readRootBlock_eq (x : ↥R) (p : FiniteKinkPlumbing.Space s)
    (hp : x.val = rootBlock T p) : readRootBlock a x = p := by
  change (rootBlockHomeo a).symm ⟨x.val,x.property.1⟩ = p
  have he : (⟨x.val,x.property.1⟩ : ↥(range (rootBlock T))) = rootBlockHomeo a p := Subtype.ext hp
  rw [he,Homeomorph.symm_apply_apply]

def rootAngle (w : Vertex T 1) : C(↥R,loopCircle) :=
  (signedKinkPhase s (outgoingKink T w)).comp (readRootBlock a)

private def longitude (w : Vertex T 1) : C(loopCircle,↥R) :=
  (torusOnRoot a w).comp (longitudeParam ((T).kinkCount 1 w))

theorem rootAngle_on_longitude (u w : Vertex T 1) :
    ((rootAngle a u).comp (longitude a w)).Homotopic
      (if u = w then ContinuousMap.id loopCircle else ContinuousMap.const loopCircle 0) := by
  have hr : (readRootBlock a).comp (longitude a w) =
      FiniteKinkGeneratorTubes.coreCircle s (outgoingKink T w) := by
    apply ContinuousMap.ext
    intro θ
    rw [← ExplicitFiniteGeneratorTubes.coreCircle_eq_original]
    apply readRootBlock_eq
    refine (attach_root_index T w (longitudeParam ((T).kinkCount 1 w) θ)).trans ?_
    apply congrArg (rootBlock T)
    let k := outgoingKink T w
    let n := (T).kinkCount 1 w
    let δ := ExplicitFiniteGeneratorTubes.radius s k
    let hd := ExplicitFiniteGeneratorTubes.radius_pos s k
    apply congrArg (ExplicitFiniteGeneratorTubes.tube s k)
    change FiniteOuterCoordinates.torusCoordinates n δ hd
      ((FiniteOuterCoordinates.circleCoordinate n).symm θ,GlobalPlumbingCore.normalZero) =
        (θ,ExplicitFiniteGeneratorTubes.center s k)
    rw [FiniteOuterCoordinates.torusCoordinates_core,Homeomorph.apply_symm_apply]
    rfl
  change (((signedKinkPhase s (outgoingKink T u)).comp
    ((readRootBlock a).comp (longitude a w)))).Homotopic _
  rw [hr]
  have h := signedKinkPhase_center s (outgoingKink T u) (outgoingKink T w)
  unfold diagonalPhase at h
  by_cases he : u = w
  · subst u
    simpa only [ite_true] using h
  · have hk : outgoingKink T u ≠ outgoingKink T w := fun h => he ((outgoingKink T).injective h)
    simpa only [if_neg he,if_neg hk] using h

private def offset (f : C(↥R,loopCircle)) (w : Vertex T 1) : C(↥R,loopCircle) :=
  (f.comp (longitude a w)).comp (rootAngle a w)

theorem offset_longitude (f : C(↥R,loopCircle)) (u w : Vertex T 1) :
    winding ((offset a f u).comp (longitude a w)) =
      if u = w then outgoingLongitudeWinding a f w else 0 := by
  have h := winding_homotopic_eq ((ContinuousMap.Homotopic.refl (f.comp (longitude a u))).comp
    (rootAngle_on_longitude a u w))
  by_cases he : u = w
  · subst u
    rw [ite_eq_left rfl] at h ⊢
    exact h
  · rw [ite_eq_right he] at h ⊢
    exact h.trans (winding_const _)

theorem offset_incoming_meridian (f : C(↥R,loopCircle)) (w : Vertex T 1) :
    winding ((offset a f w).comp (markedCircleAtRoot a)) = 0 := by
  let c := rotatedNormal normalRadius 1 markedNormal
  let j : C(loopCircle,NormalDisk) :=
    ⟨fun θ => (c θ).val,continuous_subtype_val.comp c.continuous⟩
  let g := (f.comp (longitude a w)).comp
    ((signedKinkPhase s (outgoingKink T w)).comp (markInBlock a))
  let : ContractibleSpace NormalDisk :=
    (convex_closedBall (0 : ℂ) normalRadius).contractibleSpace
      ⟨markedNormal.val.val,markedNormal.val.property⟩
  have he : (offset a f w).comp (markedCircleAtRoot a) = g.comp j := by
    apply ContinuousMap.ext
    intro θ
    have hr := readRootBlock_eq a (markedCircleAtRoot a θ) (markInBlock a (c θ).val) rfl
    exact congrArg (fun x => f (longitude a w (signedKinkPhase s (outgoingKink T w) x))) hr
  rw [he]
  exact winding_zero_of_simplyConnected j g

def normalizedCandidate (f : C(↥R,loopCircle)) : C(↥R,loopCircle) :=
  f - ∑ w : Vertex T 1, offset a f w

private theorem normalized_read (f : C(↥R,loopCircle)) (p : C(loopCircle,↥R)) :
    winding ((normalizedCandidate a f).comp p) =
      winding (f.comp p) - ∑ w : Vertex T 1, winding ((offset a f w).comp p) := by
  have he : (normalizedCandidate a f).comp p =
      f.comp p - ∑ w : Vertex T 1, (offset a f w).comp p := by
    apply ContinuousMap.ext
    intro x
    simp [normalizedCandidate,ContinuousMap.sum_apply]
  rw [he,winding_sub,winding_sum]

theorem normalized_outgoing_zero (f : C(↥R,loopCircle)) (w : Vertex T 1) :
    outgoingLongitudeWinding a (normalizedCandidate a f) w = 0 := by
  classical
  change winding ((normalizedCandidate a f).comp (longitude a w)) = 0
  rw [normalized_read]
  simp only [offset_longitude,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change outgoingLongitudeWinding a f w - outgoingLongitudeWinding a f w = 0
  exact sub_self _

theorem normalized_incoming_winding (f : C(↥R,loopCircle)) :
    winding ((normalizedCandidate a f).comp (markedCircleAtRoot a)) =
      winding (f.comp (markedCircleAtRoot a)) := by
  rw [normalized_read]
  simp only [offset_incoming_meridian,Finset.sum_const_zero,sub_zero]

theorem markedMeridian_detected_by_root_winding (G : GeometricTower Q 3) (pin : BlockPin G)
    (f : C(↥R,loopCircle)) (hf : winding (f.comp (markedCircleAtRoot a)) ≠ 0) :
    markedMeridianClass G pin a ≠ 1 := by
  apply markedMeridian_detected_of_outgoing_zero a G pin (normalizedCandidate a f)
  · rw [normalized_incoming_winding]
    exact hf
  · exact normalized_outgoing_zero a f

end Poincare4D.B7ChildOutgoing
