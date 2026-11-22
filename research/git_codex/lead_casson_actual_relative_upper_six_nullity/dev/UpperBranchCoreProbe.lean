import ActualUpperBranchAdjunction
import ActualCorrectedFrontierNullity

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set ContinuousMap
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkMarkedAttachment (parentInclusion childInclusion)
open FiniteKinkFundamentalGroup (pinchedCircle actual_circle_factorization)
open AdjunctionGroupGeneration

variable (T : LevelTree) (v : Vertex T 6)

/-- The actual child core with target the selected original descendant union. -/
def branchDisk {k : ℕ} (w : BranchVertex T v k) (i : Fin (T.kinkCount (6+k) w.val)) :
    C(ClosedCell 2,Branch T v (k+1)) :=
  (branchBlock T v (le_refl (k+1)) (branchChild T v w i)).comp
    (FiniteOuterCoordinates.coreDisk (T.sign (6+(k+1)) (branchChild T v w i).val))

theorem branchDisk_val {k : ℕ} (w : BranchVertex T v k) (i : Fin (T.kinkCount (6+k) w.val))
    (p : ClosedCell 2) :
    (branchDisk T v w i p).val = ActualCorrectedFrontier.childDisk T (6+k)
      ((T.children (6+k)).symm ⟨w.val,i⟩) p := rfl

theorem branchDisk_boundary {k : ℕ} (w : BranchVertex T v k) (i : Fin (T.kinkCount (6+k) w.val))
    (s : CellBoundary 2) :
    branchDisk T v w i (cellBoundaryInclusion 2 s) =
      branchStep T v k (branchBlock T v (le_refl k) w
        (FiniteKinkGeneratorTubes.coreCircle (T.sign (6+k) w.val) i
          (BoundaryTubeMarking.boundaryCircleHomeomorph s))) := by
  apply Subtype.ext
  rw [branchDisk_val, branchStep_val, branchBlock_val]
  exact ActualCorrectedFrontier.childDisk_at_port_boundary T (6+k) ⟨w.val,i⟩ s


end Poincare4D.ActualMitosis
