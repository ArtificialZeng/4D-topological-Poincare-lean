import TargetInnerCutProduct
import TargetOuterCutProduct

/-! Ceiling end-preimages use the already proved exact ranges of the same
original ceiling arcs, then the injectivity of the same actual products. -/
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
open Poincare4D.ActualPuncturedTorusQuadrant

/-- The same original outer product meets the actual ceiling exactly at time one. -/
theorem outerCutProduct_mem_ceiling_iff (s : Bool) (w : leftLiftEdge) (t : unitInterval) :
    (outerCutProduct s (w,t)).val.val ∈ windowR s '' floorSurf (xor s true) ↔ t = 1 := by
  constructor
  · intro hc
    have hb : outerCutProduct s (w,t) ∈ outerCeilingBoundary s :=
      (full_ceiling_iff s (outerCutProduct s (w,t)).val.property.1).mp hc
    obtain ⟨v,hv⟩ := (range_leftCeilingArc s).symm ▸ hb
    have he : outerCutProduct s (w,t) = outerCutProduct s (v,1) := by
      apply Subtype.ext
      apply Subtype.ext
      rw [outerCutProduct_ceiling]
      exact (congrArg (fun z : realOuterCut s => z.val.val) hv).symm
    exact congrArg Prod.snd ((outerCutProduct s).injective he)
  · intro ht
    subst t
    rw [outerCutProduct_ceiling]
    exact ⟨_,((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val))).property,rfl⟩

/-- The same original inner product meets the actual ceiling exactly at time one. -/
theorem innerCutProduct_mem_ceiling_iff (s : Bool) (w : innerLiftEdge) (t : unitInterval) :
    (innerCutProduct s (w,t)).val ∈ windowR s '' floorSurf (xor s true) ↔ t = 1 := by
  constructor
  · intro hc
    have hb : innerCutProduct s (w,t) ∈ innerCeilingBoundary s :=
      (full_ceiling_iff s (innerCutProduct s (w,t)).property.1.1).mp hc
    obtain ⟨v,hv⟩ := (range_innerCeilingArc s).symm ▸ hb
    have he : innerCutProduct s (w,t) = innerCutProduct s (v,1) := by
      apply Subtype.ext
      rw [innerCutProduct_ceiling]
      exact (congrArg Subtype.val hv).symm
    exact congrArg Prod.snd ((innerCutProduct s).injective he)
  · intro ht
    subst t
    rw [innerCutProduct_ceiling]
    exact ⟨_,((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val))).property,rfl⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowCutEndPreimages
