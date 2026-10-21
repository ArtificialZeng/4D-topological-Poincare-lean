import TargetInnerCutRectangle
import TargetCentralEdgeMarkings

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.BingShrinking.Whitehead

def innerLiftEdge : Set quarterLift := {w | (w : ℂ).re=1/2}

def innerBandParam (c : Bool) (w : innerLiftEdge) : ℝ × ℂ :=
  (cA, bconj c (((2 : ℝ) : ℂ)*Complex.exp (((-(2*Real.pi*(w.val : ℂ).im) : ℝ) : ℂ)*I)))

theorem innerBandParam_mem (c : Bool) (w : innerLiftEdge) : innerBandParam c w ∈ Bpar := by
  refine ⟨cA_mem_Icc.1, cA_mem_Icc.2, ?_⟩
  dsimp [innerBandParam]
  rw [norm_bconj, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  norm_num

theorem innerBandParam_chart (c : Bool) (w : innerLiftEdge) :
    bandChart c (innerBandParam c w)=π (w.val : ℂ) := by
  simp only [innerBandParam, bandChart, bandX_cA, bconj_bconj,
    angCls_exp _ (by norm_num : (0 : ℝ)<2), π_apply]
  apply Prod.ext
  · rw [w.property]
  · dsimp only
    congr 1
    field_simp

theorem floor_inner_band (s : Bool) (w : innerLiftEdge) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)=
      bandPt (xor s true) (innerBandParam (xor s true) w) := by
  let c := xor s true
  have hp := innerBandParam_mem c w
  let f : floorSurf c := ⟨bandPt c (innerBandParam c w), Or.inr ⟨_, hp, rfl⟩⟩
  have he : floorSurfHomeo c f=quarterMap w.val := by
    apply Subtype.ext
    change surfChart c (bandPt c (innerBandParam c w))=π (w.val : ℂ)
    rw [surfChart_band c hp]
    exact innerBandParam_chart c w
  have hh := congrArg (fun n => (floorSurfHomeo c).symm n) he
  have hh' : f=(floorSurfHomeo c).symm (quarterMap w.val) := by simpa using hh
  exact congrArg Subtype.val hh'.symm

theorem floor_inner_real_zero (s : Bool) (w : innerLiftEdge) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)).2.re=0 := by
  rw [floor_inner_band]
  change (bandPt (xor s true) (cA, (innerBandParam (xor s true) w).2)).2.re=0
  rw [bandPt_hook (xor s true) sW1_lt_cA.le cA_lt_sW2.le]
  rw [hookAPoint_re, φA_cA, Real.sin_zero, mul_zero]

theorem floor_inner_height_mem (s : Bool) (w : innerLiftEdge) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)).1 ∈ Icc axisAInner axisAOuter := by
  have hp := innerBandParam_mem (xor s true) w
  have hr := abs_le.mp ((Complex.abs_re_le_norm (innerBandParam (xor s true) w).2).trans_eq hp.2.2)
  rw [floor_inner_band]
  change (bandPt (xor s true) (cA, (innerBandParam (xor s true) w).2)).1 ∈ Icc axisAInner axisAOuter
  rw [bandPt_hook (xor s true) sW1_lt_cA.le cA_lt_sW2.le]
  change axisAInner ≤ 2*Real.pi+θA+wtε*((1/4+wtr*(innerBandParam (xor s true) w).2.re)*Real.cos (φA cA)) ∧
    2*Real.pi+θA+wtε*((1/4+wtr*(innerBandParam (xor s true) w).2.re)*Real.cos (φA cA)) ≤ axisAOuter
  rw [φA_cA, Real.cos_zero, mul_one]
  unfold axisAInner axisAOuter grooveRadius wtε wtr
  constructor <;> linarith [hr.1, hr.2]

theorem floor_inner_push (s : Bool) (w : innerLiftEdge) :
    aPush ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)=
      ((((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)).1, 0) := by
  let f := ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)
  have hq : f ∈ quadrant false false := quarterMap_mem_floorDomain s w.val
  have hy : 0 ≤ f.2.im := by simpa [quadrant, sgn] using hq.2
  have hr : aRim f := by
    dsimp [f]
    rw [floor_inner_band]
    exact bandPt_mem_aRim (xor s true) (innerBandParam_mem (xor s true) w)
  have hz := ((aRim_iff_push_ribbon hy).mp hr).1
  apply Prod.ext
  · rfl
  · apply Complex.ext
    · simpa using floor_inner_real_zero s w
    · exact hz

theorem floor_inner_mem_cut (s : Bool) (w : innerLiftEdge) :
    ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) ∈ realInnerCut s := by
  rw [realInnerCut_iff_push, floor_inner_push, innerCutAfterA_graph_iff]
  have hh := floor_inner_height_mem s w
  have ho := axis_endpoint_order
  have hl0 : innerLower 0=axisBInner := by
    simp only [innerLower, zero_pow (by norm_num : 2≠0), sub_zero]
    rw [Real.sqrt_sq innerRadius_pos.le]
    rfl
  refine ⟨rfl, le_rfl, innerRadius_pos.le, ?_, ?_⟩
  · change innerLower 0 ≤ (((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)).1
    rw [hl0]
    linarith [hh.1, ho.2.2.1]
  · exact hh.2.trans ho.2.2.2.2.le

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
