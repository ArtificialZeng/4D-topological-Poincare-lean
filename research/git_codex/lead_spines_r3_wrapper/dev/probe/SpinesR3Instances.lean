import SpinesR3Target
import PlacementSuppliersR3
import FiniteSpinesInstances
import BlockSpineInstances

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.SpinesR3Assembly
open Set Metric Topology FiniteBranchingPlumbingTower

/-- At normal zero the explicit R3 attaching tube has the original center circle.
This does not identify the full tubes or their framings. -/
theorem generatorCircle_eq_original (T : LevelTree) (d : ℕ) (a : PortIndex T d) :
    PlacementContractR3.generatorCircle T d a = PlacementContract.generatorCircle T d a := by
  ext z
  change ExplicitFiniteGeneratorTubes.tube (T.sign d a.1) a.2
    (FiniteOuterCoordinates.torusCoordinates (childCount T d a)
      (ExplicitFiniteGeneratorTubes.radius (T.sign d a.1) a.2)
      (ExplicitFiniteGeneratorTubes.radius_pos (T.sign d a.1) a.2)
      (z,GlobalPlumbingCore.normalZero)) =
    FiniteKinkGeneratorTubes.tube (T.sign d a.1) a.2
    (FiniteOuterCoordinates.torusCoordinates (childCount T d a)
      (FiniteKinkGeneratorTubes.radius (T.sign d a.1) a.2)
      (FiniteKinkGeneratorTubes.radius_pos (T.sign d a.1) a.2)
      (z,GlobalPlumbingCore.normalZero))
  rw [FiniteOuterCoordinates.torusCoordinates_core,FiniteOuterCoordinates.torusCoordinates_core]
  change ExplicitFiniteGeneratorTubes.coreCircle (T.sign d a.1) a.2
      (FiniteOuterCoordinates.circleCoordinate (childCount T d a) z) =
    FiniteKinkGeneratorTubes.coreCircle (T.sign d a.1) a.2
      (FiniteOuterCoordinates.circleCoordinate (childCount T d a) z)
  rw [ExplicitFiniteGeneratorTubes.coreCircle_eq_original]

/-- The complete R3 record, for arbitrary finite tree stages, signs and counts. -/
def finiteSpines (T : LevelTree) (m : ℕ) : PlacementContractR3.Spines T m :=
  PlacementContractR3.spinesOfEdges T m (FiniteSpinesAssembly.finiteSpines T m).edge (by
    intro d a z
    rw [generatorCircle_eq_original]
    exact (FiniteSpinesAssembly.finiteSpines T m).edge_eq d a z)

theorem finiteSpines_block (T : LevelTree) (m : ℕ) (d : Fin (m+1)) (v : Vertex T d.val) :
    (finiteSpines T m).block d v = BlockSpineInstances.blockSpine (T.sign d.val v) := rfl

theorem finiteSpines_edge (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val) :
    (finiteSpines T m).edge d a = (FiniteSpinesAssembly.finiteSpines T m).edge d a := rfl

theorem connecting_eq_original (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val) :
    PlacementContractR3.connecting (finiteSpines T m) d a =
      PlacementContractR2.connecting (FiniteSpinesAssembly.finiteSpines T m) d a := rfl

theorem connecting_one (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a))) :
    PlacementContractR3.connecting (finiteSpines T m) d a (z,1) =
      PlacementContractR3.generatorCircle T d.val a z := by
  rw [connecting_eq_original,FiniteSpinesAssembly.connecting_one,generatorCircle_eq_original]

theorem connecting_zero_mem_core (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a))) :
    PlacementContractR3.connecting (finiteSpines T m) d a (z,0) ∈
      PlacementContract.ActualCore (T.sign d.val a.1) := by
  rw [connecting_eq_original]
  exact FiniteSpinesAssembly.connecting_zero_mem_core T m d a z

theorem spinesR3Target_holds : spinesR3Target := fun T m => ⟨finiteSpines T m⟩

end Poincare4D.SpinesR3Assembly
