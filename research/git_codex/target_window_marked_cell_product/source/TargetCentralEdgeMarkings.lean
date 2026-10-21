import TargetCentralAxisEdges
import TargetMarkedCellCeiling
import ActualQuarterCornerMarkings

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualQuarterCornerMarkings
open Poincare4D.BingShrinking.Whitehead

def quarterCorner : Fin 3 → ℂ := ![-(1/2:ℂ)*I, (1/2:ℂ)-(1/2:ℂ)*I, (1/2:ℂ)]
def cornerSwap : Fin 3 → Fin 3 := ![2, 1, 0]

theorem swapLift_quarterCorner (i : Fin 3) : swapLift (quarterCorner i)=quarterCorner (cornerSwap i) := by
  fin_cases i <;> apply Complex.ext <;> norm_num [swapLift, quarterCorner, cornerSwap]

theorem floor_corner_axisStart (s : Bool) (i : Fin 3) (w : quarterLift)
    (hw : (w : ℂ)=quarterCorner i) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ)=(axisStart i, 0) := by
  fin_cases i
  · simpa [axisStart] using floor_corner_left s w hw
  · simpa [axisStart, axisAInner, grooveRadius] using floor_corner_inner s w hw
  · simpa [axisStart, axisAOuter, grooveRadius] using floor_corner_outer s w hw

theorem mirror_axisStart (i : Fin 3) :
    mirror (axisStart (cornerSwap i), 0)=(axisFinish i, 0) := by
  fin_cases i <;> apply Prod.ext
  all_goals norm_num [mirror, axisStart, axisFinish, cornerSwap, axisBOuter, axisBInner,
    axisAInner, axisAOuter, θA, θB, grooveRadius, thF']
  all_goals ring

theorem ceiling_corner_axisFinish (s : Bool) (i : Fin 3) (w : quarterLift)
    (hw : (w : ℂ)=quarterCorner i) :
    windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ)=
      (axisFinish i, 0) := by
  have hswap : (quarterSwapHomeomorph w : ℂ)=quarterCorner (cornerSwap i) := by
    change swapLift (w : ℂ)=quarterCorner (cornerSwap i)
    rw [hw, swapLift_quarterCorner]
  rw [quarter_ceiling_eq_mirror_floor, floor_corner_axisStart s (cornerSwap i) _ hswap,
    mirror_axisStart]

/-- The three edge starts are the actual original floor marking, not chosen substitutes. -/
theorem axisEdge_original_floor (s : Bool) (i : Fin 3) (w : quarterLift)
    (hw : (w : ℂ)=quarterCorner i) :
    (axisEdge s i 0 : ℝ × ℂ)=((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ) := by
  rw [axisEdge_zero, floor_corner_axisStart s i w hw]

/-- The three edge ends are the actual original rho-ceiling marking. -/
theorem axisEdge_original_ceiling (s : Bool) (i : Fin 3) (w : quarterLift)
    (hw : (w : ℂ)=quarterCorner i) :
    (axisEdge s i 1 : ℝ × ℂ)=
      windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ) := by
  rw [axisEdge_one, ceiling_corner_axisFinish s i w hw]

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
