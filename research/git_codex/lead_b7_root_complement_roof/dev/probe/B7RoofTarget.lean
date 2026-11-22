import B7ActualUpperAccess
import LowSpineCollar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Roof

open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Stage GeometricTower blockIn lowerSpine)
open Thm51Rows34 (SpineComplement upperPart)
open Thm51Rows34.R2 (BlockPin)
open ActualReembeddingContract (positiveBoundary)
open ActualPositiveRayOpenProof (coreCompl)
open ActualLowSpinePi1Proof (blockPush)

abbrev X {Q : LevelTree} (G : GeometricTower Q 3) := SpineComplement G.spines 0

abbrev sign (Q : LevelTree) := Q.sign 0 (rootVertex Q)

def rootBlock (Q : LevelTree) : C(FiniteKinkPlumbing.Space (sign Q), Stage Q 3) :=
  blockIn Q 3 0 (Nat.zero_le _) (rootVertex Q)

def positiveFace (Q : LevelTree) : Set (Stage Q 3) := rootBlock Q '' positiveBoundary (sign Q)

def roof (Q : LevelTree) : Set (Stage Q 3) := positiveFace Q ∪ upperPart Q 3

structure Deformation {Q : LevelTree} (G : GeometricTower Q 3) where
  off : roof Q ⊆ (lowerSpine G.spines 0)ᶜ
  motion : C(I × X G, X G)
  zero : ∀ x, motion (0,x) = x
  one_mem : ∀ x, (motion (1,x)).val ∈ roof Q
  fixed : ∀ (t : I) (x : X G), x.val ∈ roof Q → motion (t,x) = x
  root_step : ∀ (t : I) (q : ↥(coreCompl (sign Q))) (x : X G),
    x.val = rootBlock Q q.val → (motion (t,x)).val = rootBlock Q (blockPush (sign Q) t q).val

def rootComplementRoofTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G → Nonempty (Deformation G)

namespace Deformation
variable {Q : LevelTree} {G : GeometricTower Q 3} (R : Deformation G)

def inclusion : C(↥(roof Q), X G) :=
  ⟨Set.inclusion R.off, continuous_subtype_val.subtype_mk _⟩

def retract : C(X G, ↥(roof Q)) :=
  ⟨fun x => ⟨(R.motion (1,x)).val, R.one_mem x⟩,
    (continuous_subtype_val.comp (R.motion.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem retract_inclusion (y : ↥(roof Q)) : R.retract (R.inclusion y) = y :=
  Subtype.ext (congrArg (fun x : X G => x.val) (R.fixed 1 (R.inclusion y) y.property))

def track (x : X G) : Path x (R.inclusion (R.retract x)) where
  toFun t := R.motion (t,x)
  continuous_toFun := R.motion.continuous.comp (continuous_id.prodMk continuous_const)
  source' := R.zero x
  target' := rfl

end Deformation
end Poincare4D.B7Roof
