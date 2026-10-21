import TargetInnerCutBoundaryShape
import UnitSquareFourEdges

/-! Actual normalized source and target coordinates for the inner split cut. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.UnitSquareBoundaryExtension
open Poincare4D.BingShrinking.Whitehead

theorem innerHeight_gap_pos : 0 < axisAOuter-axisAInner := sub_pos.mpr axis_endpoint_order.2.2.2.1

theorem innerLeft_gap_pos : 0 < innerRoof-axisBInner := by
  have h := axis_endpoint_order
  unfold innerRoof
  linarith [h.2.2.1,h.2.2.2.1,h.2.2.2.2]

def innerHeightUnitHomeomorph : unitInterval ≃ₜ Icc axisAInner axisAOuter where
  toFun u := ⟨axisAInner+u.val*(axisAOuter-axisAInner),lerp_between axis_endpoint_order.2.2.2.1.le u⟩
  invFun y := ⟨(y.val-axisAInner)/(axisAOuter-axisAInner),by
    constructor
    · exact div_nonneg (sub_nonneg.mpr y.property.1) innerHeight_gap_pos.le
    · rw [div_le_one innerHeight_gap_pos]; linarith [y.property.2]⟩
  left_inv u := by apply Subtype.ext; dsimp; field_simp [innerHeight_gap_pos.ne']; ring
  right_inv y := by apply Subtype.ext; dsimp; field_simp [innerHeight_gap_pos.ne']; ring
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def innerSourceParameter (s : Bool) : unitInterval ≃ₜ innerLiftEdge :=
  innerHeightUnitHomeomorph.trans (innerFloorHeightHomeomorph s).symm

theorem innerSourceParameter_height (s : Bool) (u : unitInterval) :
    (innerFloorHeight s (innerSourceParameter s u)).val=axisAInner+u.val*(axisAOuter-axisAInner) := by
  change ((innerFloorHeightHomeomorph s) ((innerFloorHeightHomeomorph s).symm (innerHeightUnitHomeomorph u))).val=_
  rw [Homeomorph.apply_symm_apply]
  rfl

def lowerFraction : ℝ := (axisAInner-axisBInner)/(innerRoof-axisBInner)
def upperFraction : ℝ := (axisAOuter-axisBInner)/(innerRoof-axisBInner)

theorem fractions_order : 0 < lowerFraction ∧ lowerFraction < upperFraction ∧ upperFraction < 1 := by
  have h := axis_endpoint_order
  have hd := innerLeft_gap_pos
  unfold lowerFraction upperFraction
  refine ⟨div_pos (sub_pos.mpr h.2.2.1) hd,?_,?_⟩
  · rw [div_lt_div_iff_of_pos_right hd]
    linarith [h.2.2.2.1]
  · rw [div_lt_one hd]
    unfold innerRoof
    linarith [h.2.2.2.2]

theorem innerLower_zero : innerLower 0=axisBInner := by
  simp only [innerLower,zero_pow (by norm_num : 2≠0),sub_zero]
  rw [Real.sqrt_sq innerRadius_pos.le]
  rfl

theorem rectangle_push (s : Bool) (p : Square) :
    aPush (realInnerCutRectangle s p : ℝ × ℂ)=innerPoint p := aPush_aPull _

theorem aPush_axis_of_outside {θ : ℝ} (hθ : θ ≤ axisAInner ∨ axisAOuter ≤ θ) :
    aPush (θ,(0:ℂ))=(θ,0) := by
  have ha := (aOutside_axis_iff θ).mpr hθ
  have hg : aClearance (θ,(0:ℂ))=0 := le_antisymm
    ((aOutside_iff_clearance (by simp)).mp ha) (aClearance_nonneg _)
  exact aPush_eq_self_of_zero hg

def uBoundary : Set Square := {p | p.1=1 ∨ p.2=0 ∨ p.2=1}

def normalizedInnerCeiling (s : Bool) : C(unitInterval,Square) :=
  ⟨fun u => (realInnerCutRectangle s).symm (innerCeilingArc s (innerSourceParameter s u)),
    (realInnerCutRectangle s).symm.continuous.comp
      ((innerCeilingArc s).continuous.comp (innerSourceParameter s).continuous)⟩

theorem normalizedInnerCeiling_injective (s : Bool) : Function.Injective (normalizedInnerCeiling s) := by
  intro u v h
  exact (innerSourceParameter s).injective
    (innerCeilingArc_injective s ((realInnerCutRectangle s).symm.injective h))

theorem range_normalizedInnerCeiling (s : Bool) : Set.range (normalizedInnerCeiling s)=uBoundary := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    apply (realInnerCutRectangle_ceiling_iff s _).mp
    change realInnerCutRectangle s ((realInnerCutRectangle s).symm
      (innerCeilingArc s (innerSourceParameter s u))) ∈ innerCeilingBoundary s
    rw [Homeomorph.apply_symm_apply]
    exact innerCeilingArc_mem_boundary s _
  · intro hp
    have hz := (realInnerCutRectangle_ceiling_iff s p).mpr hp
    obtain ⟨w,hw⟩ := (range_innerCeilingArc s).symm ▸ hz
    refine ⟨(innerSourceParameter s).symm w,?_⟩
    change (realInnerCutRectangle s).symm (innerCeilingArc s
      (innerSourceParameter s ((innerSourceParameter s).symm w)))=p
    rw [Homeomorph.apply_symm_apply,hw,Homeomorph.symm_apply_apply]

theorem innerSourceParameter_zero (s : Bool) : innerSourceParameter s 0=innerLiftEdgeHomeomorph 0 := by
  apply (innerFloorHeightHomeomorph s).injective
  apply Subtype.ext
  change (innerFloorHeight s (innerSourceParameter s 0)).val=(innerFloorHeight s (innerLiftEdgeHomeomorph 0)).val
  rw [innerSourceParameter_height]
  have hh := floor_corner_axisStart s (1:Fin 3) (innerLiftEdgeHomeomorph 0).val (by
    apply Complex.ext <;> norm_num [innerLiftEdgeHomeomorph,innerLiftPoint,quarterCorner])
  change axisAInner+(0:ℝ)*(axisAOuter-axisAInner)=
    ((floorSurfHomeo (xor s true)).symm (quarterMap (innerLiftEdgeHomeomorph 0).val) : ℝ × ℂ).1
  rw [hh]
  simp [axisStart]

theorem innerSourceParameter_one (s : Bool) : innerSourceParameter s 1=innerLiftEdgeHomeomorph 1 := by
  apply (innerFloorHeightHomeomorph s).injective
  apply Subtype.ext
  change (innerFloorHeight s (innerSourceParameter s 1)).val=(innerFloorHeight s (innerLiftEdgeHomeomorph 1)).val
  rw [innerSourceParameter_height]
  have hh := floor_corner_axisStart s (2:Fin 3) (innerLiftEdgeHomeomorph 1).val (by
    apply Complex.ext <;> norm_num [innerLiftEdgeHomeomorph,innerLiftPoint,quarterCorner])
  change axisAInner+(1:ℝ)*(axisAOuter-axisAInner)=
    ((floorSurfHomeo (xor s true)).symm (quarterMap (innerLiftEdgeHomeomorph 1).val) : ℝ × ℂ).1
  rw [hh]
  simp [axisStart]

theorem normalizedInnerCeiling_zero (s : Bool) : normalizedInnerCeiling s 0=(0,0) := by
  apply (realInnerCutRectangle s).injective
  change realInnerCutRectangle s ((realInnerCutRectangle s).symm (innerCeilingArc s (innerSourceParameter s 0)))=_
  rw [Homeomorph.apply_symm_apply,innerSourceParameter_zero]
  apply Subtype.ext
  rw [innerCeilingArc_val,ceiling_corner_axisFinish s (1:Fin 3) (innerLiftEdgeHomeomorph 0).val (by
    apply Complex.ext <;> norm_num [innerLiftEdgeHomeomorph,innerLiftPoint,quarterCorner])]
  apply aPushHomeomorph.injective
  change aPush (axisBInner,0)=aPush (realInnerCutRectangle s (0,0) : ℝ × ℂ)
  rw [aPush_axis_of_outside (Or.inl axis_endpoint_order.2.2.1.le),rectangle_push]
  simp [innerPoint,innerLower_zero]

theorem normalizedInnerCeiling_one (s : Bool) : normalizedInnerCeiling s 1=(0,1) := by
  apply (realInnerCutRectangle s).injective
  change realInnerCutRectangle s ((realInnerCutRectangle s).symm (innerCeilingArc s (innerSourceParameter s 1)))=_
  rw [Homeomorph.apply_symm_apply,innerSourceParameter_one]
  apply Subtype.ext
  rw [innerCeilingArc_val,ceiling_corner_axisFinish s (2:Fin 3) (innerLiftEdgeHomeomorph 1).val (by
    apply Complex.ext <;> norm_num [innerLiftEdgeHomeomorph,innerLiftPoint,quarterCorner])]
  apply aPushHomeomorph.injective
  change aPush (innerRoof,0)=aPush (realInnerCutRectangle s (0,1) : ℝ × ℂ)
  rw [aPush_axis_of_outside (θ := innerRoof) (Or.inr axis_endpoint_order.2.2.2.2.le),rectangle_push]
  simp [innerPoint,innerRoof]

end Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
