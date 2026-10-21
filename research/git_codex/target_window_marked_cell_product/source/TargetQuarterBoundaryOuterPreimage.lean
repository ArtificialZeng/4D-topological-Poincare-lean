import TargetQuarterBoundaryFrontier
import TargetCutOuterPreimages
import TargetQuarterFloorNormTrace

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualBoundaryPsi.TargetWindowSourceCutTrace

theorem quarterCeiling_norm8_iff (s : Bool) (w : quarterLift) :
    ‖(quarterCeiling s w).2‖ = 8 ↔ ‖(w : ℂ)‖ = 1/40 := by
  change ‖(windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ)).2‖ = 8 ↔ _
  rw [quarter_ceiling_eq_mirror_floor,norm_mirror,quarterFloor_norm8_iff]
  change ‖swapLift (w : ℂ)‖ = 1/40 ↔ ‖(w : ℂ)‖ = 1/40
  rw [norm_swapLift]

theorem quarterBoundaryValue_outer_iff (s : Bool) (p : quarterBoundary) :
    ‖(quarterBoundaryValue s p.val).2‖ = 8 ↔ ‖(p.val.1 : ℂ)‖ = 1/40 := by
  rcases p with ⟨⟨w,t⟩,hp⟩
  change t = 0 ∨ t = 1 ∨ ‖(w : ℂ)‖ = 1/40 ∨ (w : ℂ).re = 0 ∨
    (w : ℂ).im = 0 ∨ (w : ℂ).re = 1/2 ∨ (w : ℂ).im = -(1/2) at hp
  rcases hp with ht | ht | hn | hr | hi | hr | hi
  · subst t
    rw [quarterBoundaryValue_floor]
    exact quarterFloor_norm8_iff s w
  · subst t
    rw [quarterBoundaryValue_ceiling]
    exact quarterCeiling_norm8_iff s w
  · rw [quarterBoundaryValue_outer s ⟨w,hn⟩ t]
    exact ⟨fun _ => hn,fun _ => outerArcBase_norm s ⟨w,hn⟩⟩
  · rw [quarterBoundaryValue_realOuter s ⟨w,hr⟩ t,outerCutProduct_outer_iff]
    constructor
    · intro hw; rw [hw]; norm_num
    · intro hn; exact outerLiftArc_re_zero ⟨w,hn⟩ hr
  · rw [quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t,imaginaryOuterCutProduct_outer_iff]
    constructor
    · intro hw; rw [hw]; norm_num
    · intro hn; exact outerLiftArc_im_zero ⟨w,hn⟩ hi
  · rw [quarterBoundaryValue_realInner s ⟨w,hr⟩ t]
    constructor
    · intro h; exact False.elim (innerCutProduct_not_outer s ⟨w,hr⟩ t h)
    · intro hn
      have h := Complex.re_le_norm (w : ℂ)
      rw [hr,hn] at h
      norm_num at h
  · rw [quarterBoundaryValue_imagInner s ⟨w,hi⟩ t]
    constructor
    · intro h; exact False.elim (imaginaryInnerCutProduct_not_outer s ⟨w,hi⟩ t h)
    · intro hn
      have h := Complex.abs_im_le_norm (w : ℂ)
      rw [hi,hn] at h
      norm_num at h

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
