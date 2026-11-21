import A9XJoinStageRank5
import A9XNativeChart

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

abbrev StageE4 := EuclideanSpace ℝ (Fin 4)

/-- Restrict the actual extended smooth-stage chart to its open Euclidean
interior. The boundary remains outside its source. -/
def interiorStageChartE {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2) :
    OpenPartialHomeomorph (Stage Q 2) StageE4 := by
  letI := S.charts
  letI := S.manifold
  let e := extChartAt (𝓡∂ 4) x
  refine
    { toPartialEquiv :=
        { toFun := e
          invFun := e.symm
          source := e.source ∩ e ⁻¹' interior e.target
          target := interior e.target
          map_source' := fun _ h => h.2
          map_target' := ?_
          left_inv' := fun _ h => e.left_inv h.1
          right_inv' := fun _ h => e.right_inv (interior_subset h) }
      open_source := isOpen_extChartAt_preimage' (I := 𝓡∂ 4) x isOpen_interior
      open_target := isOpen_interior
      continuousOn_toFun := (continuousOn_extChartAt (I := 𝓡∂ 4) x).mono inter_subset_left
      continuousOn_invFun := (continuousOn_extChartAt_symm (I := 𝓡∂ 4) x).mono interior_subset }
  intro y hy
  exact ⟨e.map_target (interior_subset hy),by simpa only [mem_preimage,e.right_inv (interior_subset hy)] using hy⟩

theorem interiorStageChartE_source_interior {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2)
    {z : Stage Q 2} (hz : z ∈ (interiorStageChartE S x).source) : z ∉ physicalBoundary Q 2 := by
  letI := S.charts
  letI := S.manifold
  rw [← S.boundary_eq]
  apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint z).mp
  apply ((𝓡∂ 4).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 4) x) _).mpr
  · exact hz.2
  · exact extChartAt_source (𝓡∂ 4) x ▸ hz.1

theorem interiorStageChartE_mem_source {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : x ∈ (interiorStageChartE S x).source := by
  letI := S.charts
  letI := S.manifold
  rw [← S.boundary_eq] at hx
  exact ⟨mem_extChartAt_source (I := 𝓡∂ 4) _,(ModelWithCorners.isInteriorPoint_iff.mp
    (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx))⟩

def interiorStageDiffeomorphE {Q : LevelTree} (S : SmoothStage Q 2) (x : Stage Q 2) :
    letI := S.charts
    PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ,StageE4) (Stage Q 2) StageE4 ∞ := by
  letI := S.charts
  letI := S.manifold
  let e := interiorStageChartE S x
  refine
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }
  · intro y hy
    have he : y ∈ (chartAt (EuclideanHalfSpace 4) x).source := extChartAt_source (𝓡∂ 4) x ▸ hy.1
    exact (contMDiffAt_extChartAt' (I := 𝓡∂ 4) (n := ∞) he).contMDiffWithinAt
  · exact (contMDiffOn_extChartAt_symm (I := 𝓡∂ 4) (n := ∞) x).mono interior_subset

def fourSpaceEuclidean : StageE4 ≃L[ℝ] FourSpace :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [StageE4,FourSpace,Module.finrank_prod,Complex.finrank_real_complex])

end Poincare4D.A9X
