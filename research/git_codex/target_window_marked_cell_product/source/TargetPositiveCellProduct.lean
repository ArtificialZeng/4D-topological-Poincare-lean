import TargetQuarterCellProductMarkings
import TargetQuarterFloorCutTrace
import TargetQuarterFloorNormTrace

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualBoundaryPsi.TargetWindowSourceCutTrace

theorem quarterMap_inverse_domain (s : Bool) (m : floorDomain s false false) :
    quarterMap ((quarterLiftHomeomorph s).symm m) = m.val :=
  congrArg Subtype.val ((quarterLiftHomeomorph s).apply_symm_apply m)

/-- The original full positive floor quadrant times the original clock is
homeomorphic to the original literal positive target cell. -/
def positiveCellProduct (s : Bool) :
    (floorDomain s false false × unitInterval) ≃ₜ cell s false false :=
  ((quarterLiftHomeomorph s).symm.prodCongr (Homeomorph.refl unitInterval)).trans
    (quarterCellProduct s)

theorem positiveCellProduct_floor (s : Bool) (m : floorDomain s false false) :
    (positiveCellProduct s (m,0)).val =
      ((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ) := by
  change (quarterCellProduct s ((quarterLiftHomeomorph s).symm m,0) : ℝ × ℂ) = _
  rw [quarterCellProduct_floor]
  change ((floorSurfHomeo (xor s true)).symm
    (quarterMap ((quarterLiftHomeomorph s).symm m)) : ℝ × ℂ) = _
  rw [quarterMap_inverse_domain]

theorem positiveCellProduct_ceiling (s : Bool) (m : floorDomain s false false) :
    (positiveCellProduct s (m,1)).val = windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s m.val) : ℝ × ℂ) := by
  change (quarterCellProduct s ((quarterLiftHomeomorph s).symm m,1) : ℝ × ℂ) = _
  rw [quarterCellProduct_ceiling]
  change windowR s ((floorSurfHomeo (xor s true)).symm
    (rhoSurf s (quarterMap ((quarterLiftHomeomorph s).symm m))) : ℝ × ℂ) = _
  rw [quarterMap_inverse_domain]

theorem positiveCellProduct_outer (s : Bool) (m : floorDomain s false false)
    (hm : ‖((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ).2‖ = 8) (t : unitInterval) :
    (positiveCellProduct s (m,t)).val =
      (thF'+t.val/2,((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ).2) := by
  let w := (quarterLiftHomeomorph s).symm m
  have hw : ‖(w : ℂ)‖ = 1/40 := by
    apply (quarterFloor_norm8_iff s w).mp
    rw [quarterMap_inverse_domain]
    exact hm
  change (quarterCellProduct s (w,t) : ℝ × ℂ) = _
  rw [quarterCellProduct_outer s w hw t]
  change (thF'+t.val/2,((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ).2) = _
  rw [quarterMap_inverse_domain]

theorem positiveCellProduct_real_cut_iff (s : Bool) (m : floorDomain s false false) (t : unitInterval) :
    (positiveCellProduct s (m,t)).val.2.re = 0 ↔
      ((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ).2.re = 0 := by
  let w := (quarterLiftHomeomorph s).symm m
  change (quarterCellProduct s (w,t)).val.2.re = 0 ↔ _
  rw [quarterCellProduct_real_cut_iff]
  rw [← quarterFloor_real_cut_iff s w,quarterMap_inverse_domain]

theorem positiveCellProduct_imag_cut_iff (s : Bool) (m : floorDomain s false false) (t : unitInterval) :
    (positiveCellProduct s (m,t)).val.2.im = 0 ↔
      ((floorSurfHomeo (xor s true)).symm m.val : ℝ × ℂ).2.im = 0 := by
  let w := (quarterLiftHomeomorph s).symm m
  change (quarterCellProduct s (w,t)).val.2.im = 0 ↔ _
  rw [quarterCellProduct_imag_cut_iff]
  rw [← quarterFloor_imag_cut_iff s w,quarterMap_inverse_domain]

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
