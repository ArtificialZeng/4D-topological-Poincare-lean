import ActualUnaryShellSideDeformations
import ActualUnaryShellOverlapDeformation
import ActualUnaryShellPathConnected

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Function
open scoped unitInterval ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase)

theorem unaryShellLeftCover_pathConnected (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : UnarySignedTail T b d) (W : UnaryShellRadialWindow T b (d+e)) :
    PathConnectedSpace (unaryShellCoverLeft T b d e W) := by
  let := signedFiniteShell_pathConnected T b d hu e
  exact (unaryShellLeftDeformation T b d e W).pathConnectedSpace

theorem unaryShellRightCover_pathConnected (T : LevelTree) (b : End T) (d e : ℕ)
    (hu : UnarySignedTail T b d) (W : UnaryShellRadialWindow T b (d+e)) :
    PathConnectedSpace (unaryShellCoverRight T b d e W) := by
  let := signedClosedShell_pathConnected T b (d+e+1) (hu _ (by omega))
  exact (unaryShellRightDeformation T b d e W).pathConnectedSpace

theorem unaryShellOverlap_pathConnected (T : LevelTree) (b : End T) (d e : ℕ)
    (W : UnaryShellRadialWindow T b (d+e)) :
    PathConnectedSpace ↥(unaryShellCoverLeft T b d e W ∩ unaryShellCoverRight T b d e W : Set _) := by
  let := innerBoundaryParameters_pathConnected
  exact (unaryShellOverlapDeformation T b d e W).pathConnectedSpace

end Poincare4D.ActualFrontier
