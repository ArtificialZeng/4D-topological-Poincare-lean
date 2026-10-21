import TargetRealCutFloorPreimages
import TargetRealCutCeilingPreimages
import TargetImaginaryInnerCutProduct

/-! The opposite cut end-preimages are consequences of the same ONE real
products, the literal target mirror, and source time reversal. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowCutEndPreimages
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut

/-- The opposite outer product meets the original floor only at its same time zero. -/
theorem imaginaryOuterCutProduct_mem_floor_iff (s : Bool)
    (w : imagOuterLiftEdge) (t : unitInterval) :
    (imaginaryOuterCutProduct s (w,t)).val.val ∈ floorSurf (xor s true) ↔ t = 0 := by
  rw [imaginaryOuterCutProduct_formula,
    mirror_mem_floor_iff_ceiling s (outerCutProduct s
      (imagOuterSourceHomeomorph w,unitInterval.symm t)).val.property,
    outerCutProduct_mem_ceiling_iff,unitInterval.symm_eq_one]

/-- The opposite outer product meets the original ceiling only at its same time one. -/
theorem imaginaryOuterCutProduct_mem_ceiling_iff (s : Bool)
    (w : imagOuterLiftEdge) (t : unitInterval) :
    (imaginaryOuterCutProduct s (w,t)).val.val ∈ windowR s '' floorSurf (xor s true) ↔
      t = 1 := by
  rw [imaginaryOuterCutProduct_formula,
    mirror_mem_ceiling_iff_floor s (outerCutProduct s
      (imagOuterSourceHomeomorph w,unitInterval.symm t)).val.property,
    outerCutProduct_mem_floor_iff,unitInterval.symm_eq_zero]

/-- The opposite inner product meets the original floor only at its same time zero. -/
theorem imaginaryInnerCutProduct_mem_floor_iff (s : Bool)
    (w : imagInnerLiftEdge) (t : unitInterval) :
    (imaginaryInnerCutProduct s (w,t)).val ∈ floorSurf (xor s true) ↔ t = 0 := by
  rw [imaginaryInnerCutProduct_formula,
    mirror_mem_floor_iff_ceiling s (innerCutProduct s
      (imagInnerSourceHomeomorph w,unitInterval.symm t)).property.1,
    innerCutProduct_mem_ceiling_iff,unitInterval.symm_eq_one]

/-- The opposite inner product meets the original ceiling only at its same time one. -/
theorem imaginaryInnerCutProduct_mem_ceiling_iff (s : Bool)
    (w : imagInnerLiftEdge) (t : unitInterval) :
    (imaginaryInnerCutProduct s (w,t)).val ∈ windowR s '' floorSurf (xor s true) ↔
      t = 1 := by
  rw [imaginaryInnerCutProduct_formula,
    mirror_mem_ceiling_iff_floor s (innerCutProduct s
      (imagInnerSourceHomeomorph w,unitInterval.symm t)).property.1,
    innerCutProduct_mem_floor_iff,unitInterval.symm_eq_zero]

end Poincare4D.ActualBoundaryPsi.TargetWindowCutEndPreimages
