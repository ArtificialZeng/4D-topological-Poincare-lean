import B7GraftTargets

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 Row4Design
open Thm51Rows34.R2 (BlockPin)

/-- A finite source with the original parent at depth zero and each actual child above it.
The upper nonterminal witnesses come from the child at its literal shifted height. -/
def sourceTower {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1))
    {T : PortIndex Q 0 → LevelTree} (H : ∀ a : PortIndex Q 0, GeometricTower (T a) n) :
    GeometricTower (tree Q T) (n+1) where
  nonterminal := by
    rintro ⟨d,hd⟩ v
    cases d with
    | zero =>
      exact G.nonterminal ⟨0, Nat.zero_lt_succ _⟩ v
    | succ d =>
      let w := vertexEquiv Q T d v
      exact (H w.1).nonterminal ⟨d, Nat.lt_of_succ_lt_succ hd⟩ w.2
  calibration := G.calibration
  spines := SpinesR3Assembly.finiteSpines (tree Q T) (n+1)
  smoothStage := (ParentCollarLead.smoothStageTarget_holds_nov18 (tree Q T) (n+1)).some

theorem sourceTower_pin {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1))
    {T : PortIndex Q 0 → LevelTree} (H : ∀ a : PortIndex Q 0, GeometricTower (T a) n) :
    BlockPin (sourceTower G H) := by
  intro d v
  rfl

/-- Use the actual source trees and tower data of the given reembeddings. -/
def reembeddedTower {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1))
    (P : ∀ a : PortIndex Q 0, TopologicalSubTower G a)
    (J : ∀ a : PortIndex Q 0, Reembedding (P a).tower n) :
    GeometricTower (tree Q (fun a => (J a).tree)) (n+1) :=
  sourceTower G (fun a => (J a).tower)

theorem sourceTowerTarget_holds : sourceTowerTarget := by
  intro Q m n G P J
  exact ⟨reembeddedTower G P J, rfl, sourceTower_pin G (fun a => (J a).tower)⟩

/-- For the canonical branches, each new entrance count is also the original count at that port. -/
theorem canonical_entrance_childCount {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1))
    (pin : BlockPin G) (J : ∀ a : PortIndex Q 0,
      Reembedding (B7A.topologicalSubTower Q m G pin a).tower n) (a : PortIndex Q 0) :
    childCount (tree Q (fun b => (J b).tree)) 0 (rootPortEquiv Q (fun b => (J b).tree) a) =
      childCount Q 0 a := by
  rw [entrance_childCount]
  exact (J a).into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)

/-- The tree for the actual family supplied by the branchwise Theorem 4.1 step. -/
def theorem42Tree (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3)
    (pin : BlockPin G) : LevelTree :=
  tree Q (fun a => ((theorem42ChildReembeddings h41 G pin).J a).tree)

/-- The pinned, smoothed four-stage source for the corrected Theorem 4.2 construction. -/
def theorem42Tower (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3)
    (pin : BlockPin G) : GeometricTower (theorem42Tree h41 G pin) 3 :=
  reembeddedTower G (theorem42Branches G pin) (theorem42ChildReembeddings h41 G pin).J

theorem theorem42Tower_pin (h41 : theorem41Strong) {Q : LevelTree} (G : GeometricTower Q 3)
    (pin : BlockPin G) : BlockPin (theorem42Tower h41 G pin) :=
  sourceTower_pin G (fun a => ((theorem42ChildReembeddings h41 G pin).J a).tower)

end Poincare4D.B7GraftSource
