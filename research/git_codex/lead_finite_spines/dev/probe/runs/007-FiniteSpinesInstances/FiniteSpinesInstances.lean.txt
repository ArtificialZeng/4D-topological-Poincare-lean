import GeneratorPositive

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteSpinesAssembly
open Set Metric Topology
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower

/-- All nodes use exactly the accepted block presentation and the actual generator lift. -/
def allNodeSpines (T : LevelTree) : PlacementContract.SpineData T where
  block d v := BlockSpineInstances.blockSpine (T.sign d v)
  edge d a := generatorEdge T d a
  edge_eq d a z := generatorEdge_val T d a z

/-- Finite stages use restrictions of this single all-node witness. -/
def finiteSpines (T : LevelTree) (m : ℕ) : PlacementContractR2.FiniteSpines T m :=
  restrictSpines (allNodeSpines T) m

@[simp] theorem allNodeSpines_block (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    (allNodeSpines T).block d v = BlockSpineInstances.blockSpine (T.sign d v) := rfl

@[simp] theorem finiteSpines_block (T : LevelTree) (m : ℕ) (d : Fin (m+1)) (v : Vertex T d.val) :
    (finiteSpines T m).block d v = BlockSpineInstances.blockSpine (T.sign d.val v) := rfl

@[simp] theorem finiteSpines_edge (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val) :
    (finiteSpines T m).edge d a = generatorEdge T d.val a := rfl

 theorem finite_connecting_eq (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val) :
    PlacementContractR2.connecting (finiteSpines T m) d a =
      PlacementContract.connecting T (allNodeSpines T) d.val a := rfl

 theorem finite_lowerSpine_eq (T : LevelTree) (m : ℕ) (j : Fin (m+1)) :
    PlacementContractR2.lowerSpine (finiteSpines T m) j =
      PlacementContract.lowerSpine T (allNodeSpines T) m j := rfl

 theorem connecting_one (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a))) :
    PlacementContractR2.connecting (finiteSpines T m) d a (z,1) =
      PlacementContract.generatorCircle T d.val a z := by
  change (BlockSpineInstances.blockSpine (T.sign d.val a.1)).cylinder
    (mappingCylinderProduct (BlockSpineInstances.blockSpine (T.sign d.val a.1)).collapse
      (generatorEdge T d.val a z,1)) = _
  exact ((BlockSpineInstances.blockSpine (T.sign d.val a.1)).boundary_eq
    (generatorEdge T d.val a z)).trans (generatorEdge_val T d.val a z)

 theorem connecting_zero (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a))) :
    PlacementContractR2.connecting (finiteSpines T m) d a (z,0) =
      ((BlockSpineInstances.blockSpine (T.sign d.val a.1)).collapse (generatorEdge T d.val a z)).val := by
  change (BlockSpineInstances.blockSpine (T.sign d.val a.1)).cylinder
    (mappingCylinderProduct (BlockSpineInstances.blockSpine (T.sign d.val a.1)).collapse
      (generatorEdge T d.val a z,0)) = _
  rw [mappingCylinder_seam]
  exact (BlockSpineInstances.blockSpine (T.sign d.val a.1)).core_eq _

 theorem connecting_zero_mem_core (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a))) :
    PlacementContractR2.connecting (finiteSpines T m) d a (z,0) ∈
      PlacementContract.ActualCore (T.sign d.val a.1) := by
  rw [connecting_zero]
  exact ((BlockSpineInstances.blockSpine (T.sign d.val a.1)).collapse (generatorEdge T d.val a z)).property

 theorem finiteSpinesTarget_holds : finiteSpinesTarget :=
  fun T m => ⟨finiteSpines T m⟩

 theorem allNodeSpinesTarget_holds : allNodeSpinesTarget :=
  fun T => ⟨allNodeSpines T⟩

 theorem coherentSpinesTarget_holds : coherentSpinesTarget := by
  intro T
  refine ⟨allNodeSpines T,fun m => ⟨finiteSpines T m,?_,?_,?_,?_⟩⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ => rfl

end Poincare4D.FiniteSpinesAssembly
