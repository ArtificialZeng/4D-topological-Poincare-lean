import TargetQuarterBoundaryValue
import TargetCutAxisPreimages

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
open Poincare4D.BingShrinking.Whitehead

/-- The original inner-circle endpoint on the real outer source edge. -/
def realOuterRimSource : leftLiftEdge :=
  ⟨⟨-(1/40:ℂ)*I,by norm_num [quarterLift]⟩,by change (-(1/40:ℂ)*I).re=0; norm_num⟩

theorem outerCutProduct_outer_iff (s : Bool) (w : leftLiftEdge) (t : unitInterval) :
    ‖(outerCutProduct s (w,t)).val.val.2‖ = 8 ↔ (w.val : ℂ) = -(1/40:ℂ)*I := by
  constructor
  · intro hn
    let z := outerCutProduct s (w,t)
    have hp : 0 ≤ z.val.val.2.im := by simpa [quadrant,sgn] using z.val.property.2.2
    have hs := nsq z.val.val.2
    rw [hn,z.property.1] at hs
    have hi : z.val.val.2.im = 8 := by nlinarith
    have hq : z.val.val.2 = (8:ℂ)*I := by
      apply Complex.ext
      · norm_num
        exact z.property.1
      · norm_num
        exact hi
    have hθ := z.val.property.1.1
    let u : unitInterval := ⟨2*(z.val.val.1-thF'),by
      constructor
      · linarith [hθ.1]
      · unfold thF' at *
        linarith [hθ.2]⟩
    have hz : z.val.val = (thF'+u.val/2,(8:ℂ)*I) := by
      apply Prod.ext
      · dsimp [u]
        ring
      · exact hq
    have hc := outerCutProduct_outer s realOuterRimSource rfl u
    have he : outerCutProduct s (w,t) = outerCutProduct s (realOuterRimSource,u) :=
      Subtype.ext (Subtype.ext (hz.trans hc.symm))
    have hw := congrArg Prod.fst ((outerCutProduct s).injective he)
    change w = realOuterRimSource at hw
    rw [hw]
    rfl
  · intro hw
    rw [outerCutProduct_outer s w hw]
    norm_num

theorem innerCutProduct_not_outer (s : Bool) (w : innerLiftEdge) (t : unitInterval) :
    ‖(innerCutProduct s (w,t)).val.2‖ ≠ 8 := by
  intro hn
  let z := innerCutProduct s (w,t)
  have hs := nsq z.val.2
  rw [hn,z.property.2.1] at hs
  have hR0 : 0 ≤ archBRadius z.val := Real.sqrt_nonneg _
  have hR := z.property.2.2
  have hRs : archBRadius z.val^2 =
      z.val.2.im^2+(max (128*((2*Real.pi+θB)-z.val.1)) 0)^2 := by
    unfold archBRadius
    exact Real.sq_sqrt (by positivity)
  norm_num [grooveRadius] at hR
  nlinarith [sq_nonneg (max (128*((2*Real.pi+θB)-z.val.1)) 0),
    sq_nonneg (archBRadius z.val-1)]

theorem imaginaryOuterCutProduct_outer_iff (s : Bool) (w : imagOuterLiftEdge) (t : unitInterval) :
    ‖(imaginaryOuterCutProduct s (w,t)).val.val.2‖ = 8 ↔ (w.val : ℂ) = (1/40:ℂ) := by
  change ‖(mirror (outerCutProduct s (imagOuterSourceHomeomorph w,unitInterval.symm t)).val.val).2‖ = 8 ↔ _
  rw [norm_mirror,outerCutProduct_outer_iff]
  change swapLift (w.val : ℂ) = -(1/40:ℂ)*I ↔ _
  rw [swapLift_eq_iff]
  have h : swapLift (-(1/40:ℂ)*I) = (1/40:ℂ) := by
    apply Complex.ext <;> norm_num [swapLift]
  rw [h]

theorem imaginaryInnerCutProduct_not_outer (s : Bool) (w : imagInnerLiftEdge) (t : unitInterval) :
    ‖(imaginaryInnerCutProduct s (w,t)).val.2‖ ≠ 8 := by
  change ‖(mirror (innerCutProduct s (imagInnerSourceHomeomorph w,unitInterval.symm t)).val).2‖ ≠ 8
  rw [norm_mirror]
  exact innerCutProduct_not_outer s _ _

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
