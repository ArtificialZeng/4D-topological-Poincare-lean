import B7ASpines

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.B7A
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Row4Design
open Poincare4D.Thm51Rows34.R2 (BlockPin)

/-- Exactly the smooth data still needed for the already constructed topological subtower.
The inclusion and its image are fixed before this input is requested. -/
structure SubTowerSmoothInput {Q : LevelTree} {m : ℕ}
    (G : GeometricTower Q (m+1)) (a : PortIndex Q 0) where
  smoothStage : SmoothStage (tree Q a) m
  smooth : letI := smoothStage.charts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (into Q a m)

/-- Nonterminal counts, calibration and pinned spines require no new geometric hypothesis. -/
def tower {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1)) (a : PortIndex Q 0)
    (S : SmoothStage (tree Q a) m) : GeometricTower (tree Q a) m where
  nonterminal d v := G.nonterminal ⟨d.val+1,by omega⟩ (vertex Q a d.val v)
  calibration := G.calibration
  spines := SpinesR3Assembly.finiteSpines (tree Q a) m
  smoothStage := S

theorem tower_pin {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1)) (a : PortIndex Q 0)
    (S : SmoothStage (tree Q a) m) : BlockPin (tower G a S) := by
  intro d v
  rfl

/-- B7a with its two smooth obligations isolated. All tree/topological fields are supplied here. -/
theorem subTower_of_smoothInput {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1))
    (hp : BlockPin G) (a : PortIndex Q 0) :
    SubTowerSmoothInput G a → Nonempty (SubTower G a) := by
  intro h
  exact ⟨{
    tree := tree Q a
    tower := tower G a h.smoothStage
    pin := tower_pin G a h.smoothStage
    into := into Q a m
    embedding := into_embedding Q a m
    range_eq := into_range Q a m
    smooth := h.smooth
    spine_eq := spine_eq G hp a
    root_eq := root_eq Q a m }⟩

/-- The frozen target follows once these very same atlases and smooth inclusions are produced. -/
theorem subTowerTarget_of_smoothInput
    (h : ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G →
      ∀ a : PortIndex Q 0, Nonempty (SubTowerSmoothInput G a)) : subTowerTarget := by
  intro Q m G hp a
  obtain ⟨s⟩ := h Q m G hp a
  exact subTower_of_smoothInput G hp a s

end Poincare4D.B7A
