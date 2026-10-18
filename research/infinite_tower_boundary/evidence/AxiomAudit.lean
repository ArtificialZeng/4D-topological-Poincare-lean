import InfiniteTowerBoundary
import InfiniteLinearAtlas

/-! Actual Euclidean charts on the open complement of the proved literal
infinite boundary. The existing exponential/logarithmic strict-half-space
model changes the actual compatible charts; no Euclidean standardness of
the whole interior is asserted. -/

noncomputable section
set_option autoImplicit false
open scoped Manifold

namespace Poincare4D.InfiniteActualTower.Interior

open Set Topology

abbrev Space (sign : ℕ → Bool) := (Boundary.physicalBoundaryLimit sign)ᶜ
abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem isOpen_interior (sign : ℕ → Bool) : IsOpen (Space sign : Set (Limit sign)) :=
  (Boundary.isClosed_physicalBoundaryLimit sign).isOpen_compl

theorem isOpenEmbedding_inclusion (sign : ℕ → Bool) :
    IsOpenEmbedding (Subtype.val : Space sign → Limit sign) :=
  (isOpen_interior sign).isOpenEmbedding_subtypeVal

theorem exists_chart (sign : ℕ → Bool) (x : Space sign) :
    ∃ e : OpenPartialHomeomorph (Space sign) E4, x ∈ e.source := by
  let : Nonempty (Space sign) := ⟨x⟩
  obtain ⟨e, he, hcomp⟩ := Boundary.exists_compatible_chart_limit sign x.val
  have hn : (e x.val).val 0 ≠ 0 := fun hz => x.property ((hcomp x.val he).mp hz)
  have hpos : 0 < (e x.val).val 0 := lt_of_le_of_ne (e x.val).property hn.symm
  have htarget : e x.val ∈ InteriorHalfSpace.modelChart.symm.source := by
    rw [OpenPartialHomeomorph.symm_source, InteriorHalfSpace.modelChart_target]
    exact hpos
  let hi := isOpenEmbedding_inclusion sign
  let inc := hi.toOpenPartialHomeomorph (Subtype.val : Space sign → Limit sign)
  refine ⟨inc.trans (e.trans InteriorHalfSpace.modelChart.symm), ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ x
  · change inc x ∈ (e.trans InteriorHalfSpace.modelChart.symm).source
    rw [show inc x = x.val from congrFun (hi.toOpenPartialHomeomorph_apply _) x]
    exact ⟨he, htarget⟩

def chosenChart (sign : ℕ → Bool) (x : Space sign) :
    OpenPartialHomeomorph (Space sign) E4 := (exists_chart sign x).choose

theorem chosenChart_mem_source (sign : ℕ → Bool) (x : Space sign) :
    x ∈ (chosenChart sign x).source := (exists_chart sign x).choose_spec

@[instance_reducible]
def chartedSpace (sign : ℕ → Bool) : ChartedSpace E4 (Space sign) where
  atlas := range (chosenChart sign)
  chartAt x := chosenChart sign x
  mem_chart_source x := chosenChart_mem_source sign x
  chart_mem_atlas x := mem_range_self x

theorem isManifold_zero (sign : ℕ → Bool) :
    letI := chartedSpace sign
    IsManifold (𝓘(ℝ, E4)) 0 (Space sign) := by
  infer_instance

theorem secondCountableSpace (sign : ℕ → Bool) : SecondCountableTopology (Space sign) := by
  let := InfiniteActualTower.secondCountableSpace_limit sign
  infer_instance

end Poincare4D.InfiniteActualTower.Interior

#print axioms Poincare4D.InfiniteActualTower.Boundary.Model
#print axioms Poincare4D.InfiniteActualTower.Boundary.openBoundary
#print axioms Poincare4D.InfiniteActualTower.Boundary.physicalBoundaryLimit
#print axioms Poincare4D.InfiniteActualTower.Boundary.step_mem_openBoundary_iff
#print axioms Poincare4D.InfiniteActualTower.Boundary.map_mem_openBoundary_iff
#print axioms Poincare4D.InfiniteActualTower.Boundary.incl_mem_physicalBoundaryLimit_iff
#print axioms Poincare4D.InfiniteActualTower.Boundary.preimage_incl_physicalBoundaryLimit
#print axioms Poincare4D.InfiniteActualTower.Boundary.isClosed_openBoundary
#print axioms Poincare4D.InfiniteActualTower.Boundary.isClosed_physicalBoundaryLimit
#print axioms Poincare4D.InfiniteActualTower.Boundary.exists_compatible_chart_limit
#print axioms Poincare4D.InfiniteActualTower.Boundary.boundaryChart_limit
#print axioms Poincare4D.InfiniteActualTower.Boundary.boundaryChart_limit_mem_source
#print axioms Poincare4D.InfiniteActualTower.Boundary.boundaryChart_limit_compatible
#print axioms Poincare4D.InfiniteActualTower.Boundary.boundaryChartedSpace_limit
#print axioms Poincare4D.InfiniteActualTower.Boundary.isBoundaryPoint_iff
#print axioms Poincare4D.InfiniteActualTower.Boundary.manifoldBoundary_eq
#print axioms Poincare4D.InfiniteActualTower.Boundary.isManifold_zero
#print axioms Poincare4D.InfiniteActualTower.Interior.Space
#print axioms Poincare4D.InfiniteActualTower.Interior.E4
#print axioms Poincare4D.InfiniteActualTower.Interior.isOpen_interior
#print axioms Poincare4D.InfiniteActualTower.Interior.isOpenEmbedding_inclusion
#print axioms Poincare4D.InfiniteActualTower.Interior.exists_chart
#print axioms Poincare4D.InfiniteActualTower.Interior.chosenChart
#print axioms Poincare4D.InfiniteActualTower.Interior.chosenChart_mem_source
#print axioms Poincare4D.InfiniteActualTower.Interior.chartedSpace
#print axioms Poincare4D.InfiniteActualTower.Interior.isManifold_zero
#print axioms Poincare4D.InfiniteActualTower.Interior.secondCountableSpace
