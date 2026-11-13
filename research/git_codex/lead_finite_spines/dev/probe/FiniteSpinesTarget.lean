import PlacementProjectionR2
import BlockSpineInstances

set_option autoImplicit false
namespace Poincare4D.FiniteSpinesAssembly
open Set Metric Topology
open FiniteBranchingPlumbingTower

/-- The membership required by the existing finite edge and edge_eq fields. -/
def generatorPositiveTarget : Prop :=
  ∀ (T : LevelTree) (d : ℕ) (a : PortIndex T d)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d a))),
    PlacementContract.generatorCircle T d a z ∈ PlacementContract.positiveFace (T.sign d a.1)

/-- Exactly the topological spines field of every finite geometric input. -/
def finiteSpinesTarget : Prop :=
  ∀ (T : LevelTree) (m : ℕ), Nonempty (PlacementContractR2.FiniteSpines T m)

/-- The all-node version of the same block and edge data. -/
def allNodeSpinesTarget : Prop :=
  ∀ T : LevelTree, Nonempty (PlacementContract.SpineData T)

/-- One all-node witness restricts to all finite stages with the original maps. -/
def coherentSpinesTarget : Prop :=
  ∀ T : LevelTree, ∃ D : PlacementContract.SpineData T,
    ∀ m : ℕ, ∃ F : PlacementContractR2.FiniteSpines T m,
      (∀ d v, F.block d v = D.block d.val v) ∧
      (∀ d a, F.edge d a = D.edge d.val a) ∧
      (∀ d a, PlacementContractR2.connecting F d a = PlacementContract.connecting T D d.val a) ∧
      (∀ j, PlacementContractR2.lowerSpine F j = PlacementContract.lowerSpine T D m j)

end Poincare4D.FiniteSpinesAssembly
