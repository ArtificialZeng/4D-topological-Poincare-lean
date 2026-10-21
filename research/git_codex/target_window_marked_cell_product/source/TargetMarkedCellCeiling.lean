import TargetQuarterSwap
import ActualQuarterFloorImage

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualPuncturedTorusQuadrant

/-- Symmetry of the original full floor domain, including the actual lateral band. -/
theorem swapSurf_mem_floorDomain_iff (s : Bool) (m : torSurf) :
    swapSurf m ∈ floorDomain s false false ↔ m ∈ floorDomain s false false := by
  rw [← range_quarterMap s]
  exact swapSurf_mem_range_quarterMap_iff m

/-- The original FullProductExists ceiling marking stays in precisely the same literal cell. -/
theorem prescribed_ceiling_same_positive_cell_iff (s : Bool) (m : torSurf) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ) ∈
        cell s false false ↔ m ∈ floorDomain s false false := by
  rw [prescribed_ceiling_cell_iff, swapSurf_mem_floorDomain_iff]

/-- Formula in the actual quarter lift, with its actual quotient parameter. -/
theorem quarter_ceiling_eq_mirror_floor (s : Bool) (w : quarterLift) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ) =
      Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening.mirror
        ((floorSurfHomeo (xor s true)).symm (quarterMap (quarterSwapHomeomorph w)) : ℝ × ℂ) := by
  rw [prescribed_ceiling_eq_mirror, quarterMap_swap]

theorem quarter_ceiling_mem_same_cell (s : Bool) (w : quarterLift) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ) ∈
      cell s false false :=
  (prescribed_ceiling_same_positive_cell_iff s (quarterMap w)).mpr (quarterMap_mem_floorDomain s w)

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
