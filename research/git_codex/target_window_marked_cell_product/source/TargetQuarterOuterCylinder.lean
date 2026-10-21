import TargetImaginaryOuterCutMarkings

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualPuncturedTorusOuterMarking

def outerLiftArc : Set quarterLift := {w | ‖(w : ℂ)‖ = 1/40}

def outerArcBase (s : Bool) (w : outerLiftArc) : ℂ :=
  ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ).2

theorem outerArcBase_formula (s : Bool) (w : outerLiftArc) :
    outerArcBase s w = (5*(w.val : ℂ))⁻¹ := by
  unfold outerArcBase
  rw [floor_inv_inner_circle s w.val w.property]

theorem outerArcBase_norm (s : Bool) (w : outerLiftArc) : ‖outerArcBase s w‖ = 8 :=
  floor_inv_inner_circle_norm8 s w.val w.property

theorem outerArcBase_quadrant (s : Bool) (w : outerLiftArc) :
    0 ≤ (outerArcBase s w).re ∧ 0 ≤ (outerArcBase s w).im := by
  simpa only [floorDomain, Set.mem_ofPred_eq, quadrant, sgn, Bool.false_eq_true,
    ite_false, one_mul, outerArcBase] using quarterMap_mem_floorDomain s w.val

theorem continuous_outerArcBase (s : Bool) : Continuous (outerArcBase s) := by
  unfold outerArcBase
  fun_prop

def quarterOuterCylinder (s : Bool) : C(outerLiftArc × unitInterval,cell s false false) where
  toFun p := ⟨(thF'+p.2.val/2,outerArcBase s p.1),
    outer_mem_targetWindowCoord s (by
      change thF' ≤ thF'+p.2.val/2 ∧ thF'+p.2.val/2 ≤ 2*Real.pi+1/4
      constructor
      · linarith [p.2.property.1]
      · unfold thF'; linarith [p.2.property.2]) (outerArcBase_norm s p.1),
    by simpa [quadrant,sgn] using outerArcBase_quadrant s p.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (by fun_prop : Continuous fun p : outerLiftArc × unitInterval => thF'+p.2.val/2).prodMk
      ((continuous_outerArcBase s).comp continuous_fst)

theorem quarterOuterCylinder_formula (s : Bool) (w : outerLiftArc) (t : unitInterval) :
    (quarterOuterCylinder s (w,t) : ℝ × ℂ) = (thF'+t.val/2,(5*(w.val : ℂ))⁻¹) := by
  change (thF'+t.val/2,outerArcBase s w) = _
  rw [outerArcBase_formula]

theorem quarterOuterCylinder_floor (s : Bool) (w : outerLiftArc) :
    (quarterOuterCylinder s (w,0) : ℝ × ℂ) =
      ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) := by
  rw [quarterOuterCylinder_formula, floor_inv_inner_circle s w.val w.property]
  simp

theorem quarterOuterCylinder_ceiling (s : Bool) (w : outerLiftArc) :
    (quarterOuterCylinder s (w,1) : ℝ × ℂ) = windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ) := by
  let f := (floorSurfHomeo (xor s true)).symm (quarterMap w.val)
  have hn : ‖(f : ℝ × ℂ).2‖ = 8 := outerArcBase_norm s w
  have he := floorSurf_outer_compatibility s f hn
  rw [Homeomorph.apply_symm_apply] at he
  rw [he]
  apply Prod.ext
  · change thF'+(1:unitInterval).val/2 = _
    norm_num [thF']
    ring
  · rfl

theorem quarterOuterCylinder_injective (s : Bool) : Function.Injective (quarterOuterCylinder s) := by
  rintro ⟨w,t⟩ ⟨v,u⟩ h
  have hθ := congrArg (fun z : cell s false false => z.val.1) h
  have ht : t = u := by
    apply Subtype.ext
    change thF'+t.val/2 = thF'+u.val/2 at hθ
    linarith
  have hb := congrArg (fun z : cell s false false => z.val.2) h
  change outerArcBase s w = outerArcBase s v at hb
  have hf : ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) =
      ((floorSurfHomeo (xor s true)).symm (quarterMap v.val) : ℝ × ℂ) := by
    rw [floor_inv_inner_circle s w.val w.property, floor_inv_inner_circle s v.val v.property]
    apply Prod.ext
    · rfl
    · simpa only [outerArcBase_formula] using hb
  have hm := (floorSurfHomeo (xor s true)).symm.injective (Subtype.ext hf)
  exact Prod.ext (Subtype.ext (quarterMap_injective hm)) ht

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
