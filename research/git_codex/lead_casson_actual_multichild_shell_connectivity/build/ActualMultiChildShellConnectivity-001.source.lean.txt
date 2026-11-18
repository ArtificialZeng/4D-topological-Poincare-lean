import ActualFiniteShellCutConnectivity
import ActualMultiChildShellPeripheral

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters)
open ActualDesignDatum (zeroTubeParam)
open ActualDepthDesign (stdPath continuous_stdPath injective_stdPath stdPath_interior
  isOpen_image_interiorP interiorP)

theorem literalStageTube_pathConnected (T : LevelTree) (n : ℕ) (v : Vertex T n) :
    IsPathConnected (range (stdPath T n v)) := by
  let := actualParameters_pathConnected
  exact isPathConnected_range (continuous_stdPath T n v)

theorem literalStageTube_interior_nonempty (T : LevelTree) (n : ℕ) (v : Vertex T n) :
    (interior (range (stdPath T n v))).Nonempty := by
  have hopen := isOpen_image_interiorP (continuous_stdPath T n v) (injective_stdPath T n v)
    (stdPath_interior T n v)
  refine ⟨stdPath T n v (zeroTubeParam 0),interior_maximal (image_subset_range _ _) hopen ?_⟩
  refine ⟨zeroTubeParam 0,?_,rfl⟩
  change ‖(0 : ℂ)‖ < 2
  norm_num

theorem literalPortChild_frontier_pathConnected (T : LevelTree) (n : ℕ) (v : Vertex T n)
    (k : Fin (T.kinkCount n v)) :
    IsPathConnected (frontier (portChildTube T n v k)) := by
  let := innerBoundaryParameters_pathConnected
  rw [← multiChildInnerMark_range T n v k]
  exact isPathConnected_range (continuous_subtype_val.comp (multiChildInnerMark T n v k).continuous)

theorem literalSuccessorTube_frontier_pathConnected (T : LevelTree) (n : ℕ) (w : Vertex T (n+1)) :
    IsPathConnected (frontier (range (stdPath T (n+1) w))) := by
  let c := T.children n w
  have hw : portChild T n c.1 c.2 = w := (T.children n).symm_apply_apply w
  rw [← hw]
  exact literalPortChild_frontier_pathConnected T n c.1 c.2

/-- The exposed shell of the literal original finite node is path-connected,
including at a zero-valence node, where the removed family is empty. -/
theorem multiChildShell_pathConnected (T : LevelTree) (n : ℕ) (v : Vertex T n) :
    PathConnectedSpace (multiChildShell T n v) := by
  classical
  apply isPathConnected_iff_pathConnectedSpace.mp
  have h := isPathConnected_sdiff_finset_interiors (literalStageTube_pathConnected T n v)
    (Finset.univ : Finset (Fin (T.kinkCount n v))) (portChildTube T n v)
    (fun j _ => (isCompact_range (continuous_stdPath T (n+1) (portChild T n v j))).isClosed)
    (fun j _ => portChildTube_subset_parent T n v j)
    (fun i _ j _ hne => portChildTube_disjoint T n v hne)
    (fun j _ => literalStageTube_interior_nonempty T (n+1) (portChild T n v j))
    (fun j _ => literalPortChild_frontier_pathConnected T n v j)
  simpa only [Finset.mem_univ,iUnion_true,multiChildShell] using h

end Poincare4D.ActualFrontier
