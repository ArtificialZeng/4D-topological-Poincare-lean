import TargetEndSurfaceMirror
import TargetInnerCutProduct
import TargetOuterCutProduct
import TargetQuarterFloorCutTrace

/-! The original floor surface meets either ONE actual real split-cut product
precisely at its prescribed source end. -/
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
open Poincare4D.ActualBoundaryPsi.TargetWindowSourceCutTrace
open Poincare4D.ActualPuncturedTorusQuadrant

/-- The same outer product has no additional floor intersection. -/
theorem outerCutProduct_mem_floor_iff (s : Bool) (w : leftLiftEdge) (t : unitInterval) :
    (outerCutProduct s (w,t)).val.val ∈ floorSurf (xor s true) ↔ t = 0 := by
  constructor
  · intro hf
    obtain ⟨v,hv⟩ := exists_original_floor_parameter s
      (outerCutProduct s (w,t)).val.property hf
    have hre : ((floorSurfHomeo (xor s true)).symm (quarterMap v) : ℝ × ℂ).2.re = 0 := by
      rw [hv]
      exact (outerCutProduct s (w,t)).property.1
    rcases (quarterFloor_real_cut_iff s v).mp hre with h0 | hh
    · let vo : leftLiftEdge := ⟨v,h0⟩
      have he : outerCutProduct s (w,t) = outerCutProduct s (vo,0) := by
        apply Subtype.ext
        apply Subtype.ext
        rw [outerCutProduct_floor]
        exact hv.symm
      exact congrArg Prod.snd ((outerCutProduct s).injective he)
    · let vi : innerLiftEdge := ⟨v,hh⟩
      have hb := (floor_inner_mem_cut s vi).2.2
      change archBRadius ((floorSurfHomeo (xor s true)).symm (quarterMap v) : ℝ × ℂ) ≤
        1-grooveRadius at hb
      rw [hv] at hb
      have ha := (outerCutProduct s (w,t)).property.2
      norm_num [grooveRadius] at hb ha
      linarith
  · intro ht
    subst t
    rw [outerCutProduct_floor]
    exact ((floorSurfHomeo (xor s true)).symm (quarterMap w.val)).property

/-- The same inner product has no additional floor intersection. -/
theorem innerCutProduct_mem_floor_iff (s : Bool) (w : innerLiftEdge) (t : unitInterval) :
    (innerCutProduct s (w,t)).val ∈ floorSurf (xor s true) ↔ t = 0 := by
  constructor
  · intro hf
    obtain ⟨v,hv⟩ := exists_original_floor_parameter s
      (innerCutProduct s (w,t)).property.1 hf
    have hre : ((floorSurfHomeo (xor s true)).symm (quarterMap v) : ℝ × ℂ).2.re = 0 := by
      rw [hv]
      exact (innerCutProduct s (w,t)).property.2.1
    rcases (quarterFloor_real_cut_iff s v).mp hre with h0 | hh
    · let vo : leftLiftEdge := ⟨v,h0⟩
      have ha := (outerCutProduct s (vo,0)).property.2
      change 1+grooveRadius ≤ archBRadius (outerCutProduct s (vo,0)).val.val at ha
      rw [outerCutProduct_floor] at ha
      change 1+grooveRadius ≤
        archBRadius ((floorSurfHomeo (xor s true)).symm (quarterMap v) : ℝ × ℂ) at ha
      rw [hv] at ha
      have hb := (innerCutProduct s (w,t)).property.2.2
      norm_num [grooveRadius] at hb ha
      linarith
    · let vi : innerLiftEdge := ⟨v,hh⟩
      have he : innerCutProduct s (w,t) = innerCutProduct s (vi,0) := by
        apply Subtype.ext
        rw [innerCutProduct_floor]
        exact hv.symm
      exact congrArg Prod.snd ((innerCutProduct s).injective he)
  · intro ht
    subst t
    rw [innerCutProduct_floor]
    exact ((floorSurfHomeo (xor s true)).symm (quarterMap w.val)).property

end Poincare4D.ActualBoundaryPsi.TargetWindowCutEndPreimages
