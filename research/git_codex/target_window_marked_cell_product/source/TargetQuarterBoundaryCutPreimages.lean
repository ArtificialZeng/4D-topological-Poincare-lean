import TargetQuarterBoundaryFrontier
import TargetCutAxisPreimages
import TargetQuarterFloorCutTrace

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualBoundaryPsi.TargetWindowSourceCutTrace

theorem quarterCeiling_real_cut_iff (s : Bool) (w : quarterLift) :
    (quarterCeiling s w).2.re = 0 ↔ (w : ℂ).re = 0 ∨ (w : ℂ).re = 1/2 := by
  change (windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ)).2.re = 0 ↔ _
  rw [quarter_ceiling_eq_mirror_floor,mirror_re,quarterFloor_imag_cut_iff]
  change ((swapLift (w : ℂ)).im = 0 ∨ (swapLift (w : ℂ)).im = -(1/2)) ↔ _
  rw [swapLift_im]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem quarterCeiling_imag_cut_iff (s : Bool) (w : quarterLift) :
    (quarterCeiling s w).2.im = 0 ↔ (w : ℂ).im = 0 ∨ (w : ℂ).im = -(1/2) := by
  change (windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ)).2.im = 0 ↔ _
  rw [quarter_ceiling_eq_mirror_floor,mirror_im,quarterFloor_real_cut_iff]
  change ((swapLift (w : ℂ)).re = 0 ∨ (swapLift (w : ℂ)).re = 1/2) ↔ _
  rw [swapLift_re]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem quarterBoundaryValue_real_cut_iff (s : Bool) (p : quarterBoundary) :
    (quarterBoundaryValue s p.val).2.re = 0 ↔
      (p.val.1 : ℂ).re = 0 ∨ (p.val.1 : ℂ).re = 1/2 := by
  rcases p with ⟨⟨w,t⟩,hp⟩
  change t = 0 ∨ t = 1 ∨ ‖(w : ℂ)‖ = 1/40 ∨ (w : ℂ).re = 0 ∨
    (w : ℂ).im = 0 ∨ (w : ℂ).re = 1/2 ∨ (w : ℂ).im = -(1/2) at hp
  rcases hp with ht | ht | hn | hr | hi | hr | hi
  · subst t
    rw [quarterBoundaryValue_floor]
    exact quarterFloor_real_cut_iff s w
  · subst t
    rw [quarterBoundaryValue_ceiling]
    exact quarterCeiling_real_cut_iff s w
  · rw [quarterBoundaryValue_outer s ⟨w,hn⟩ t]
    exact quarterFloor_real_cut_iff s w
  · rw [quarterBoundaryValue_realOuter s ⟨w,hr⟩ t]
    exact ⟨fun _ => Or.inl hr,fun _ => (outerCutProduct s (⟨w,hr⟩,t)).property.1⟩
  · rw [quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t,imaginaryOuterCutProduct_axis_iff]
    constructor
    · intro hw
      right
      rw [hw]
      norm_num
    · rintro (hr | hr)
      · exfalso
        have h := w.property.2.2.2.2
        rw [hr,hi] at h
        norm_num at h
      · apply Complex.ext
        · norm_num
          exact hr
        · norm_num
          exact hi
  · rw [quarterBoundaryValue_realInner s ⟨w,hr⟩ t]
    exact ⟨fun _ => Or.inr hr,fun _ => (innerCutProduct s (⟨w,hr⟩,t)).property.2.1⟩
  · rw [quarterBoundaryValue_imagInner s ⟨w,hi⟩ t,imaginaryInnerCutProduct_axis_iff]
    constructor
    · rintro (hw | hw)
      · left; rw [hw]; norm_num
      · right; rw [hw]; norm_num
    · rintro (hr | hr)
      · left
        apply Complex.ext
        · norm_num; exact hr
        · norm_num; exact hi
      · right
        apply Complex.ext
        · norm_num; exact hr
        · norm_num; exact hi

theorem quarterBoundaryValue_imag_cut_iff (s : Bool) (p : quarterBoundary) :
    (quarterBoundaryValue s p.val).2.im = 0 ↔
      (p.val.1 : ℂ).im = 0 ∨ (p.val.1 : ℂ).im = -(1/2) := by
  rcases p with ⟨⟨w,t⟩,hp⟩
  change t = 0 ∨ t = 1 ∨ ‖(w : ℂ)‖ = 1/40 ∨ (w : ℂ).re = 0 ∨
    (w : ℂ).im = 0 ∨ (w : ℂ).re = 1/2 ∨ (w : ℂ).im = -(1/2) at hp
  rcases hp with ht | ht | hn | hr | hi | hr | hi
  · subst t
    rw [quarterBoundaryValue_floor]
    exact quarterFloor_imag_cut_iff s w
  · subst t
    rw [quarterBoundaryValue_ceiling]
    exact quarterCeiling_imag_cut_iff s w
  · rw [quarterBoundaryValue_outer s ⟨w,hn⟩ t]
    exact quarterFloor_imag_cut_iff s w
  · rw [quarterBoundaryValue_realOuter s ⟨w,hr⟩ t,outerCutProduct_axis_iff]
    constructor
    · intro hw
      right
      rw [hw]
      norm_num
    · rintro (hi | hi)
      · exfalso
        have h := w.property.2.2.2.2
        rw [hr,hi] at h
        norm_num at h
      · apply Complex.ext
        · norm_num; exact hr
        · norm_num; exact hi
  · rw [quarterBoundaryValue_imagOuter s ⟨w,hi⟩ t]
    exact ⟨fun _ => Or.inl hi,fun _ => (imaginaryOuterCutProduct s (⟨w,hi⟩,t)).property.1⟩
  · rw [quarterBoundaryValue_realInner s ⟨w,hr⟩ t,innerCutProduct_axis_iff]
    constructor
    · rintro (hw | hw)
      · right; rw [hw]; norm_num
      · left; rw [hw]; norm_num
    · rintro (hi | hi)
      · right
        apply Complex.ext
        · norm_num; exact hr
        · norm_num; exact hi
      · left
        apply Complex.ext
        · norm_num; exact hr
        · norm_num; exact hi
  · rw [quarterBoundaryValue_imagInner s ⟨w,hi⟩ t]
    exact ⟨fun _ => Or.inr hi,fun _ => (imaginaryInnerCutProduct s (⟨w,hi⟩,t)).property.2.1⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
