import TargetSignedQuadrantMarkings
import TargetPositiveCellProduct

/-! The five inputs of the signed-quadrant reduction are supplied by the
actual positive-cell product. This proves the original FullProductExists
contract, with no remaining geometric/cell-product input. It is not a proof
of the subsequent Casson/DET/Poincare theorem. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct

/-- All five original laws are proved for the already constructed actual H. -/
theorem actualPositiveProductLaws (s : Bool) : PositiveProductLaws s (positiveCellProduct s) where
  floor := positiveCellProduct_floor s
  ceiling := positiveCellProduct_ceiling s
  outer := positiveCellProduct_outer s
  real_cut := positiveCellProduct_real_cut_iff s
  imag_cut := positiveCellProduct_imag_cut_iff s

/-- The genuine global product, made from the same positive-cell product and its reflections. -/
def actualFullProductHomeomorph (s : Bool) :
    (torSurf × unitInterval) ≃ₜ targetWindowCoord s :=
  pastedHomeomorph s (positiveCellProduct s) (actualPositiveProductLaws s)

/-- The original full-product obligation is discharged with only its Boolean side parameter. -/
theorem actualFullProductExists (s : Bool) : FullProductExists s :=
  fullProductExists_of_positiveProductLaws s (positiveCellProduct s) (actualPositiveProductLaws s)

theorem actualFullProductHomeomorph_floor (s : Bool) (m : torSurf) :
    (actualFullProductHomeomorph s (m,0)).val =
      ((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ) :=
  pastedHomeomorph_floor s (positiveCellProduct s) (actualPositiveProductLaws s) m

theorem actualFullProductHomeomorph_ceiling (s : Bool) (m : torSurf) :
    (actualFullProductHomeomorph s (m,1)).val = windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ) :=
  pastedHomeomorph_ceiling s (positiveCellProduct s) (actualPositiveProductLaws s) m

theorem actualFullProductHomeomorph_outer (s : Bool) (f : floorSurf (xor s true))
    (hf : ‖(f : ℝ × ℂ).2‖ = 8) (t : unitInterval) :
    (actualFullProductHomeomorph s (floorSurfHomeo (xor s true) f,t)).val =
      (thF'+(t : ℝ)/2,(f : ℝ × ℂ).2) :=
  pastedHomeomorph_outer s (positiveCellProduct s) (actualPositiveProductLaws s) f hf t

end Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
