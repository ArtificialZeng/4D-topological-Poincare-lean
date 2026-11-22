import B7RoofVanKampen

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage)
open B7Roof (positiveFace)
open Row4Design (branchSet)

namespace Retraction
variable {Q : LevelTree} {A K T : Set (Stage Q 3)} (R : Retraction A K)

/-- Reading a loop through a retracted leg only changes the basepoint by
the equality from the underlying continuous map. -/
theorem legRead (g : C(↥T,↥A)) (k : C(↥T,↥K)) (h : R.retract.comp g = k)
    (b : ↥T) (p : Path b b) :
    R.pi1Equiv (g b) (FundamentalGroup.map g b (FundamentalGroup.fromPath ⟦p⟧)) =
      FundamentalGroup.fromPath
        ⟦(p.map k.continuous).cast (congrArg (fun f : C(↥T,↥K) => f b) h)
          (congrArg (fun f : C(↥T,↥K) => f b) h)⟧ := by
  rw [ActualLowSpinePi1Proof.map_fromPath, R.pi1Equiv_fromPath]
  apply congrArg (fun q : Path (R.retract (g b)) (R.retract (g b)) => FundamentalGroup.fromPath ⟦q⟧)
  rw [Path.map_map]
  apply Path.ext
  funext t
  exact congrArg (fun f : C(↥T,↥K) => f (p t)) h
end Retraction

variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

/-- The exact anchor used by the old upper access and the open-cover pushout. -/
def markedAnchor : ↥(torus Q a) :=
  ⟨B7UpperAccess.joint Q a, joint_mem_torus D a⟩

def leftTorusLeg : C(↥(torus Q a),↥(principal D)) :=
  (subsetMap (inter_subset_left : principal D ∩ childOpen D a ⊆ principal D)).comp
    (overlapRetraction D a).inclusion

def rightTorusLeg : C(↥(torus Q a),↥(childOpen D a)) :=
  (subsetMap (inter_subset_right : principal D ∩ childOpen D a ⊆ childOpen D a)).comp
    (overlapRetraction D a).inclusion

theorem leftTorusLeg_retract :
    (principalRetraction D).retract.comp (leftTorusLeg D a) = subsetMap (torus_in_face D a) :=
  (torus_legs D a).1

theorem rightTorusLeg_retract :
    (childRetraction D a).retract.comp (rightTorusLeg D a) = subsetMap (torus_in_branch D a) :=
  (torus_legs D a).2

theorem leftTorusPi1 (p : Path (markedAnchor D a) (markedAnchor D a)) :
    let b := markedAnchor D a
    let g := leftTorusLeg D a
    let k := subsetMap (torus_in_face D a)
    let e := congrArg (fun f : C(↥(torus Q a),↥(positiveFace Q)) => f b) (leftTorusLeg_retract D a)
    (principalRetraction D).pi1Equiv (g b)
      (FundamentalGroup.map g b (FundamentalGroup.fromPath ⟦p⟧)) =
      FundamentalGroup.fromPath ⟦(p.map k.continuous).cast e e⟧ :=
  (principalRetraction D).legRead _ _ (leftTorusLeg_retract D a) (markedAnchor D a) p

theorem rightTorusPi1 (p : Path (markedAnchor D a) (markedAnchor D a)) :
    let b := markedAnchor D a
    let g := rightTorusLeg D a
    let k := subsetMap (torus_in_branch D a)
    let e := congrArg (fun f : C(↥(torus Q a),↥(branchSet Q 2 a)) => f b) (rightTorusLeg_retract D a)
    (childRetraction D a).pi1Equiv (g b)
      (FundamentalGroup.map g b (FundamentalGroup.fromPath ⟦p⟧)) =
      FundamentalGroup.fromPath ⟦(p.map k.continuous).cast e e⟧ :=
  (childRetraction D a).legRead _ _ (rightTorusLeg_retract D a) (markedAnchor D a) p

end Poincare4D.B7RoofCover
