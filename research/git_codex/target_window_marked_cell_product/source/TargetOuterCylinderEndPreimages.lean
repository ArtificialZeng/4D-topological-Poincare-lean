import TargetQuarterOuterCylinder

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualPuncturedTorusQuadrant

theorem ceiling_outer_level (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ windowR s '' floorSurf (xor s true)) (hn : ‖z.2‖ = 8) :
    z.1 = 2*Real.pi+1/4 := by
  obtain ⟨f,hf,rfl⟩ := hz
  have hnf : ‖f.2‖ = 8 := by
    simpa only [windowR,norm_bconj_I_mul] using hn
  have hθ := floorSurf_outer_level (xor s true) ⟨f,hf⟩ hnf
  change 4*Real.pi-f.1 = _
  rw [hθ]
  unfold thF'
  ring

theorem quarterOuterCylinder_mem_floor_iff (s : Bool) (w : outerLiftArc) (t : unitInterval) :
    (quarterOuterCylinder s (w,t) : ℝ × ℂ) ∈ floorSurf (xor s true) ↔ t = 0 := by
  constructor
  · intro hf
    have hθ := floorSurf_outer_level (xor s true)
      ⟨(quarterOuterCylinder s (w,t) : ℝ × ℂ),hf⟩ (outerArcBase_norm s w)
    apply Subtype.ext
    change thF'+t.val/2 = thF' at hθ
    change t.val = 0
    linarith
  · intro ht
    subst t
    rw [quarterOuterCylinder_floor]
    exact ((floorSurfHomeo (xor s true)).symm (quarterMap w.val)).property

theorem quarterOuterCylinder_mem_ceiling_iff (s : Bool) (w : outerLiftArc) (t : unitInterval) :
    (quarterOuterCylinder s (w,t) : ℝ × ℂ) ∈ windowR s '' floorSurf (xor s true) ↔ t = 1 := by
  constructor
  · intro hc
    have hθ := ceiling_outer_level s hc (outerArcBase_norm s w)
    apply Subtype.ext
    change thF'+t.val/2 = 2*Real.pi+1/4 at hθ
    change t.val = 1
    unfold thF' at hθ
    linarith
  · intro ht
    subst t
    rw [quarterOuterCylinder_ceiling]
    exact ⟨((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ),
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val))).property,rfl⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
