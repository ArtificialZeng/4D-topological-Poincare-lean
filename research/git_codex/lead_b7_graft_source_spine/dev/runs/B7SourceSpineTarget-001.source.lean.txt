import B7GraftSeams

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex)
open PlacementContractR3
open Thm51Rows34.R2 (BlockPin)

/-- The original root core and its actual root-port cylinders, followed by the
literal images of the given pinned child lower spines in the same source tower. -/
def sourceSpineTarget : Prop :=
  ∀ {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1))
    {T : PortIndex Q 0 → LevelTree} (H : ∀ a, GeometricTower (T a) n),
    (∀ a, BlockPin (H a)) →
    ∀ (j : ℕ) (hj : j ≤ n),
      lowerSpine (sourceTower G H).spines ⟨j+1, Nat.succ_lt_succ (Nat.lt_succ_of_le hj)⟩ =
        (B7A.coreRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootVertex Q) ∪
          ⋃ a, B7A.cylinderRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootPortEquiv Q T a)) ∪
        (⋃ a, into Q T a n '' lowerSpine (H a).spines ⟨j, Nat.lt_succ_of_le hj⟩)

end Poincare4D.B7GraftSource
