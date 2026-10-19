import Poincare4D.InfiniteBranchingBoundary

/-! Actual Euclidean charts on the open complement of the proved literal
infinite boundary. The existing exponential/logarithmic strict-half-space
model changes the actual compatible charts; no Euclidean standardness of
the whole interior is asserted. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open scoped Manifold

namespace Poincare4D.InfiniteBranchingPlumbingTower
open Set Topology

theorem sigmaCompactSpace_limit (T:FiniteBranchingPlumbingTower.LevelTree) : SigmaCompactSpace (Limit T) := by
  refine ⟨⟨fun n=>range (wholeInclusion T n),?_,iUnion_range_wholeInclusion T⟩⟩
  exact fun n=>isCompact_range (wholeInclusion T n).continuous

theorem secondCountableSpace_limit (T:FiniteBranchingPlumbingTower.LevelTree) : SecondCountableTopology (Limit T) := by
  let : SigmaCompactSpace (Limit T):=sigmaCompactSpace_limit T
  let : ChartedSpace Boundary.Model (Limit T):=Boundary.boundaryChartedSpace_limit T
  let : SecondCountableTopology Boundary.Model := by
    change SecondCountableTopology {x:EuclideanSpace ℝ (Fin 4) // 0≤x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Boundary.Model (Limit T)

end Poincare4D.InfiniteBranchingPlumbingTower

namespace Poincare4D.InfiniteBranchingPlumbingTower.Interior

open Set Topology

abbrev Space (T:FiniteBranchingPlumbingTower.LevelTree) := (Boundary.physicalBoundaryLimit T)ᶜ
abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem isOpen_interior (T:FiniteBranchingPlumbingTower.LevelTree) : IsOpen (Space T : Set (Limit T)) :=
  (Boundary.isClosed_physicalBoundaryLimit T).isOpen_compl

theorem isOpenEmbedding_inclusion (T:FiniteBranchingPlumbingTower.LevelTree) :
    IsOpenEmbedding (Subtype.val : Space T → Limit T) :=
  (isOpen_interior T).isOpenEmbedding_subtypeVal

theorem exists_chart (T:FiniteBranchingPlumbingTower.LevelTree) (x : Space T) :
    ∃ e : OpenPartialHomeomorph (Space T) E4, x ∈ e.source := by
  let : Nonempty (Space T) := ⟨x⟩
  obtain ⟨e, he, hcomp⟩ := Boundary.exists_compatible_chart_limit T x.val
  have hn : (e x.val).val 0 ≠ 0 := fun hz => x.property ((hcomp x.val he).mp hz)
  have hpos : 0 < (e x.val).val 0 := lt_of_le_of_ne (e x.val).property hn.symm
  have htarget : e x.val ∈ InteriorHalfSpace.modelChart.symm.source := by
    rw [OpenPartialHomeomorph.symm_source, InteriorHalfSpace.modelChart_target]
    exact hpos
  let hi := isOpenEmbedding_inclusion T
  let inc := hi.toOpenPartialHomeomorph (Subtype.val : Space T → Limit T)
  refine ⟨inc.trans (e.trans InteriorHalfSpace.modelChart.symm), ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ x
  · change inc x ∈ (e.trans InteriorHalfSpace.modelChart.symm).source
    rw [show inc x = x.val from congrFun (hi.toOpenPartialHomeomorph_apply _) x]
    exact ⟨he, htarget⟩

def chosenChart (T:FiniteBranchingPlumbingTower.LevelTree) (x : Space T) :
    OpenPartialHomeomorph (Space T) E4 := (exists_chart T x).choose

theorem chosenChart_mem_source (T:FiniteBranchingPlumbingTower.LevelTree) (x : Space T) :
    x ∈ (chosenChart T x).source := (exists_chart T x).choose_spec

@[instance_reducible]
def chartedSpace (T:FiniteBranchingPlumbingTower.LevelTree) : ChartedSpace E4 (Space T) where
  atlas := range (chosenChart T)
  chartAt x := chosenChart T x
  mem_chart_source x := chosenChart_mem_source T x
  chart_mem_atlas x := mem_range_self x

theorem isManifold_zero (T:FiniteBranchingPlumbingTower.LevelTree) :
    letI := chartedSpace T
    IsManifold (𝓘(ℝ, E4)) 0 (Space T) := by
  infer_instance

theorem secondCountableSpace (T:FiniteBranchingPlumbingTower.LevelTree) : SecondCountableTopology (Space T) := by
  let := InfiniteBranchingPlumbingTower.secondCountableSpace_limit T
  infer_instance

end Poincare4D.InfiniteBranchingPlumbingTower.Interior
