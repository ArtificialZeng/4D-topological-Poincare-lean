import TargetInnerCutFlattening

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.BingShrinking.Whitehead

def innerRadius : ℝ := 1-grooveRadius
def innerLower (y : ℝ) : ℝ := 2*Real.pi+θB-Real.sqrt (innerRadius^2-y^2)/128
def innerRoof : ℝ := 2*Real.pi+1/4

theorem innerRadius_pos : 0 < innerRadius := by norm_num [innerRadius, grooveRadius]

theorem bRadius_inner_iff {z : ℝ × ℂ} (hy : 0 ≤ z.2.im) :
    archBRadius z ≤ innerRadius ↔ z.2.im ≤ innerRadius ∧ innerLower z.2.im ≤ z.1 := by
  have hR : 0 ≤ archBRadius z := Real.sqrt_nonneg _
  have hM : 0 ≤ max (128*((2*Real.pi+θB)-z.1)) 0 := le_max_right _ _
  have hs : (archBRadius z)^2 = z.2.im^2+(max (128*((2*Real.pi+θB)-z.1)) 0)^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  constructor
  · intro hb
    have hy1 : z.2.im ≤ innerRadius := by
      have hp := innerRadius_pos
      nlinarith [sq_nonneg (max (128*((2*Real.pi+θB)-z.1)) 0)]
    have hd : 0 ≤ innerRadius^2-z.2.im^2 := by nlinarith [innerRadius_pos]
    have hD := Real.sq_sqrt hd
    have hD0 := Real.sqrt_nonneg (innerRadius^2-z.2.im^2)
    have hMD : max (128*((2*Real.pi+θB)-z.1)) 0  ≤  Real.sqrt (innerRadius^2-z.2.im^2) := by
      nlinarith
    exact ⟨hy1, by unfold innerLower; linarith [le_max_left (128*((2*Real.pi+θB)-z.1)) 0]⟩
  · rintro ⟨hy1, hθ⟩
    have hd : 0 ≤ innerRadius^2-z.2.im^2 := by nlinarith [innerRadius_pos]
    have hD := Real.sq_sqrt hd
    have hD0 := Real.sqrt_nonneg (innerRadius^2-z.2.im^2)
    have hMD : max (128*((2*Real.pi+θB)-z.1)) 0  ≤  Real.sqrt (innerRadius^2-z.2.im^2) := by
      apply max_le
      · unfold innerLower at hθ
        linarith
      · exact hD0
    nlinarith [innerRadius_pos]

theorem innerLower_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ innerRadius) :
    axisBInner ≤ innerLower y ∧ innerLower y ≤ 2*Real.pi+θB := by
  have hd : 0 ≤ innerRadius^2-y^2 := by nlinarith [innerRadius_pos]
  have hD := Real.sq_sqrt hd
  have hD0 := Real.sqrt_nonneg (innerRadius^2-y^2)
  have hD1 : Real.sqrt (innerRadius^2-y^2) ≤ innerRadius := by nlinarith [innerRadius_pos, sq_nonneg y]
  unfold axisBInner innerLower
  change _ ∧ _
  dsimp [innerRadius] at *
  constructor  <;> linarith

theorem innerRoof_sub_lower_pos (y : ℝ) : 0 < innerRoof-innerLower y := by
  have h := Real.sqrt_nonneg (innerRadius^2-y^2)
  unfold innerRoof innerLower θB
  linarith

theorem innerCutAfterA_graph_iff (z : ℝ × ℂ) :
    z∈innerCutAfterA ↔ z.2.re=0 ∧ 0 ≤ z.2.im ∧ z.2.im ≤ innerRadius ∧
      innerLower z.2.im ≤ z.1 ∧ z.1 ≤ innerRoof := by
  constructor
  · rintro ⟨hw, hx, hy, hb⟩
    have he := (bRadius_inner_iff hy).mp hb
    exact ⟨hx, hy, he.1, he.2, hw.2⟩
  · rintro ⟨hx, hy, hy1, hθ, hroof⟩
    have hbounds := innerLower_bounds hy hy1
    have hfloor : thF' ≤ z.1 := by
      have ho := axis_endpoint_order
      linarith [ho.1, ho.2.1]
    exact ⟨⟨hfloor, hroof⟩, hx, hy, (bRadius_inner_iff hy).mpr ⟨hy1, hθ⟩⟩

theorem continuous_innerLower : Continuous innerLower := by unfold innerLower; fun_prop

def innerPoint (p : unitInterval × unitInterval) : ℝ × ℂ :=
  (innerLower (innerRadius*p.1.val)+p.2.val*(innerRoof-innerLower (innerRadius*p.1.val)),
    ((innerRadius*p.1.val : ℝ) : ℂ)*I)

@[simp] theorem innerPoint_im (p : unitInterval × unitInterval) :
    (innerPoint p).2.im=innerRadius*p.1.val := by simp [innerPoint]
@[simp] theorem innerPoint_fst (p : unitInterval × unitInterval) :
    (innerPoint p).1=innerLower (innerRadius*p.1.val)+p.2.val*(innerRoof-innerLower (innerRadius*p.1.val)) := rfl

theorem innerPoint_mem (p : unitInterval × unitInterval) : innerPoint p ∈ innerCutAfterA := by
  rw [innerCutAfterA_graph_iff]
  have hy0 := mul_nonneg innerRadius_pos.le p.1.property.1
  have hy1 : innerRadius*p.1.val ≤ innerRadius := by
    have h := mul_le_mul_of_nonneg_left p.1.property.2 innerRadius_pos.le
    simpa using h
  have ht := lerp_between (sub_nonneg.mp (innerRoof_sub_lower_pos (innerRadius*p.1.val)).le) p.2
  have hpre : (innerPoint p).2.re=0 := by simp [innerPoint]
  rw [hpre, innerPoint_im]
  exact ⟨rfl, hy0, hy1, ht.1, ht.2⟩

def innerCutAfterARectangle : (unitInterval × unitInterval) ≃ₜ innerCutAfterA where
  toFun p := ⟨innerPoint p, innerPoint_mem p⟩
  invFun z :=
    (⟨z.val.2.im/innerRadius, by
      have h := (innerCutAfterA_graph_iff z).mp z.property
      exact ⟨div_nonneg h.2.1 innerRadius_pos.le, (div_le_one innerRadius_pos).mpr h.2.2.1⟩⟩,
     ⟨(z.val.1-innerLower z.val.2.im)/(innerRoof-innerLower z.val.2.im), by
      have h := (innerCutAfterA_graph_iff z).mp z.property
      exact ⟨div_nonneg (sub_nonneg.mpr h.2.2.2.1) (innerRoof_sub_lower_pos _).le,
        (div_le_one (innerRoof_sub_lower_pos _)).mpr (by linarith [h.2.2.2.2])⟩⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change (innerPoint p).2.im/innerRadius=p.1.val
      rw [innerPoint_im]
      field_simp [ne_of_gt innerRadius_pos]
    · apply Subtype.ext
      change ((innerPoint p).1-innerLower (innerPoint p).2.im)/(innerRoof-innerLower (innerPoint p).2.im)=p.2.val
      rw [innerPoint_im, innerPoint_fst]
      field_simp [ne_of_gt (innerRoof_sub_lower_pos (innerRadius*p.1.val))]
      ring
  right_inv z := by
    apply Subtype.ext
    have hy : innerRadius*(z.val.2.im/innerRadius)=z.val.2.im := by
      field_simp [ne_of_gt innerRadius_pos]
    apply Prod.ext
    · change innerLower (innerRadius*(z.val.2.im/innerRadius))+
        ((z.val.1-innerLower z.val.2.im)/(innerRoof-innerLower z.val.2.im))*
          (innerRoof-innerLower (innerRadius*(z.val.2.im/innerRadius)))=z.val.1
      rw [hy]
      field_simp [ne_of_gt (innerRoof_sub_lower_pos z.val.2.im)]
      ring
    · apply Complex.ext
      · have h := (innerCutAfterA_graph_iff z).mp z.property
        simpa [innerPoint] using h.1.symm
      · simpa [innerPoint] using hy
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold innerPoint innerLower
    fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    · apply Continuous.subtype_mk
      have hc : Continuous (fun z : innerCutAfterA => innerLower z.val.2.im) :=
        continuous_innerLower.comp (by fun_prop)
      exact ((by fun_prop : Continuous (fun z : innerCutAfterA => z.val.1)).sub hc).div
        (continuous_const.sub hc) (fun z => ne_of_gt (innerRoof_sub_lower_pos z.val.2.im))

/-- Literal inner split-cut disk with its real inverse, before any boundary reparametrization. -/
def realInnerCutRectangle (s : Bool) : (unitInterval × unitInterval) ≃ₜ realInnerCut s :=
  innerCutAfterARectangle.trans (innerCutFlattening s).symm

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
