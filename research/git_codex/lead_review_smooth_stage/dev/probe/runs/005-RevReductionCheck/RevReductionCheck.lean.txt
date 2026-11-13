import SmoothStageReduction
import SmoothStageSanity
noncomputable section
open Set Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.SmoothStageLead.Rev
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage SmoothStage physicalBoundary)
theorem exact_reduction : stageBaseTarget ∧ singleSeamRoundingTarget → smoothStageTarget := by
  rintro ⟨hB, hS⟩
  exact smoothStage_of_targets hB hS

theorem literal_map_avoids_boundary (T : LevelTree) (m d : ℕ) (hd : d ≤ m)
    (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v)))
    (p : ThreeStageSmoothAtlas.blockSrc i) :
    stageBlockMap T m d hd v i p ∉ physicalBoundary T m :=
  interiorImage_not_physicalBoundary T m d hd v (stageBlockMap_mem T m d hd v i p)

theorem literal_map_avoids_seams (T : LevelTree) (m d : ℕ) (hd : d ≤ m)
    (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v)))
    (p : ThreeStageSmoothAtlas.blockSrc i) :
    stageBlockMap T m d hd v i p ∉ seamLocus T m :=
  interiorRegion_not_seamLocus (mem_iUnion.mpr ⟨⟨d, by omega⟩,
    mem_iUnion.mpr ⟨v, stageBlockMap_mem T m d hd v i p⟩⟩)

#print axioms exact_reduction
#print axioms literal_map_avoids_boundary
#print axioms literal_map_avoids_seams
end Poincare4D.SmoothStageLead.Rev
