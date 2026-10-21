import TargetQuarterBoundaryContinuity
import ActualLiteralCellFrontier

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualLiteralCellFrontier

theorem quarterBoundaryValue_mem_frontier (s : Bool) (p : quarterBoundary) :
    quarterBoundaryValue s p.val ∈ frontier (cell s false false) := by
  apply (frontier_cell s _).mpr
  rcases p with ⟨⟨w,t⟩,hp⟩
  change t = 0 ∨ t = 1 ∨ ‖(w : ℂ)‖ = 1/40 ∨ (w : ℂ).re = 0 ∨
    (w : ℂ).im = 0 ∨ (w : ℂ).re = 1/2 ∨ (w : ℂ).im = -(1/2) at hp
  rcases hp with ht | ht | hn | hr | hi | hr | hi
  · subst t
    rw [quarterBoundaryValue_floor]
    exact ⟨⟨floorSurf_subset_targetWindowCoord s
      ((floorSurfHomeo (xor s true)).symm (quarterMap w)).property,
      quarterMap_mem_floorDomain s w⟩,
      Or.inl ((floorSurfHomeo (xor s true)).symm (quarterMap w)).property⟩
  · subst t
    rw [quarterBoundaryValue_ceiling]
    exact ⟨quarter_ceiling_mem_same_cell s w,
      Or.inr (Or.inl ⟨((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ),
        ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w))).property,rfl⟩)⟩
  · rw [quarterBoundaryValue_outer s ⟨w,hn⟩ t]
    exact ⟨(quarterOuterCylinder s (⟨w,hn⟩,t)).property,
      Or.inr (Or.inr (Or.inl (outerArcBase_norm s ⟨w,hn⟩)))⟩
  · rw [quarterBoundaryValue_realOuter s ⟨w,hr⟩ t]
    exact ⟨(outerCutProduct s (⟨w,hr⟩,t)).val.property,
      Or.inr (Or.inr (Or.inr (Or.inl (outerCutProduct s (⟨w,hr⟩,t)).property.1)))⟩
  · rw [quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t]
    exact ⟨(imaginaryOuterCutProduct s (⟨w,hi⟩,t)).val.property,
      Or.inr (Or.inr (Or.inr (Or.inr (imaginaryOuterCutProduct s (⟨w,hi⟩,t)).property.1)))⟩
  · rw [quarterBoundaryValue_realInner s ⟨w,hr⟩ t]
    exact ⟨(innerCutProduct s (⟨w,hr⟩,t)).property.1,
      Or.inr (Or.inr (Or.inr (Or.inl (innerCutProduct s (⟨w,hr⟩,t)).property.2.1)))⟩
  · rw [quarterBoundaryValue_imagInner s ⟨w,hi⟩ t]
    exact ⟨(imaginaryInnerCutProduct s (⟨w,hi⟩,t)).property.1,
      Or.inr (Or.inr (Or.inr (Or.inr (imaginaryInnerCutProduct s (⟨w,hi⟩,t)).property.2.1)))⟩

/-- The single seven-face continuous map lands in the actual ambient frontier. -/
def quarterBoundaryFrontierMap (s : Bool) : C(quarterBoundary,frontier (cell s false false)) where
  toFun p := ⟨quarterBoundaryValue s p.val,quarterBoundaryValue_mem_frontier s p⟩
  continuous_toFun := (quarterBoundaryMap s).continuous.subtype_mk _

theorem quarterBoundaryFrontierMap_val (s : Bool) (p : quarterBoundary) :
    (quarterBoundaryFrontierMap s p).val = quarterBoundaryValue s p.val := rfl

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
