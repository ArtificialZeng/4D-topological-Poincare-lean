import TargetQuarterSwap

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.BingShrinking.Whitehead

def axisBOuter : ℝ := 2*Real.pi+θB-(1+grooveRadius)/128
def axisBInner : ℝ := 2*Real.pi+θB-(1-grooveRadius)/128
def axisAInner : ℝ := 2*Real.pi+θA+(1-grooveRadius)/128
def axisAOuter : ℝ := 2*Real.pi+θA+(1+grooveRadius)/128

theorem axis_endpoint_order :
    thF' < axisBOuter ∧ axisBOuter < axisBInner ∧ axisBInner < axisAInner ∧
      axisAInner < axisAOuter ∧ axisAOuter < 2*Real.pi+1/4 := by
  unfold axisBOuter axisBInner axisAInner axisAOuter thF' θA θB grooveRadius
  repeat' constructor
  all_goals linarith

theorem square_outside_unit (a : ℝ) :
    grooveRadius^2 ≤ (a-1)^2 ↔ a ≤ 1-grooveRadius ∨ 1+grooveRadius ≤ a := by
  norm_num [grooveRadius]
  constructor
  · intro h
    by_cases h1 : a ≤ 31/32
    · exact Or.inl h1
    · right
      by_contra h2
      have hp : 0 < (a-31/32)*(33/32-a) := mul_pos (by linarith) (by linarith)
      nlinarith
  · rintro (h | h) <;> nlinarith

theorem aOutside_axis_iff (θ : ℝ) :
    aOutside (θ, 0) ↔ θ ≤ axisAInner ∨ axisAOuter ≤ θ := by
  have hr : archARadius (θ, 0) = max (128*(θ-(2*Real.pi+θA))) 0 := by
    simp [archARadius]
  simp only [aOutside, hr, Complex.zero_im, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [square_outside_unit, max_le_iff, le_max_iff]
  norm_num [grooveRadius, axisAInner, axisAOuter]
  constructor
  · rintro (h | h) <;> [left; right] <;> linarith
  · rintro (h | h) <;> [left; right] <;> linarith

theorem bOutside_axis_iff (θ : ℝ) :
    bOutside (θ, 0) ↔ θ ≤ axisBOuter ∨ axisBInner ≤ θ := by
  have hr : archBRadius (θ, 0) = max (128*((2*Real.pi+θB)-θ)) 0 := by
    simp [archBRadius]
  simp only [bOutside, hr, Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  rw [square_outside_unit, max_le_iff, le_max_iff]
  norm_num [grooveRadius, axisBInner, axisBOuter]
  constructor
  · rintro (h | h) <;> [right; left] <;> linarith
  · rintro (h | h) <;> [right; left] <;> linarith

/-- All three actual shared central edges; the deleted gaps are retained exactly. -/
theorem targetWindowCoord_axis_iff (s : Bool) (θ : ℝ) :
    (θ, (0 : ℂ)) ∈ targetWindowCoord s ↔
      θ ∈ Icc thF' axisBOuter ∨ θ ∈ Icc axisBInner axisAInner ∨
        θ ∈ Icc axisAOuter (2*Real.pi+1/4) := by
  have ho := axis_endpoint_order
  rw [targetWindowCoord_iff_two_grooves]
  change (θ ∈ windowInterval ∧ ‖(0 : ℂ)‖ ≤ 8 ∧ aOutside (θ, 0) ∧ bOutside (θ, 0)) ↔ _
  rw [aOutside_axis_iff, bOutside_axis_iff]
  norm_num only [norm_zero, and_true, true_and]
  change ((thF' ≤ θ ∧ θ ≤ 2*Real.pi+1/4) ∧
    (θ ≤ axisAInner ∨ axisAOuter ≤ θ) ∧ (θ ≤ axisBOuter ∨ axisBInner ≤ θ)) ↔ _
  constructor
  · rintro ⟨hw, ha, hb⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl ⟨hw.1, hb⟩
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · exfalso; linarith [ho.2.1, ho.2.2.1, ho.2.2.2.1]
    · exact Or.inr (Or.inr ⟨ha, hw.2⟩)
  · rintro (h | h | h)
    · exact ⟨⟨h.1, by linarith [h.2, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2]⟩,
        Or.inl (by linarith [h.2, ho.2.1, ho.2.2.1]), Or.inl h.2⟩
    · exact ⟨⟨by linarith [h.1, ho.1, ho.2.1],
          by linarith [h.2, ho.2.2.2.1, ho.2.2.2.2]⟩, Or.inl h.2, Or.inr h.1⟩
    · exact ⟨⟨by linarith [h.1, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1], h.2⟩,
        Or.inr h.1, Or.inr (by linarith [h.1, ho.2.2.1, ho.2.2.2.1])⟩

def axisStart : Fin 3 → ℝ := ![thF', axisAInner, axisAOuter]
def axisFinish : Fin 3 → ℝ := ![axisBOuter, axisBInner, 2*Real.pi+1/4]
def axisClock (i : Fin 3) (t : unitInterval) : ℝ := axisStart i + (t : ℝ)*(axisFinish i-axisStart i)

theorem axisFinish_ne_start (i : Fin 3) : axisFinish i ≠ axisStart i := by
  have h := axis_endpoint_order
  fin_cases i <;> norm_num [axisStart, axisFinish] <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

theorem lerp_between {a b : ℝ} (h : a ≤ b) (t : unitInterval) :
    a+t.val*(b-a) ∈ Icc a b := by
  have hlo := mul_nonneg t.property.1 (sub_nonneg.mpr h)
  have hhi := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr h)
  exact ⟨by linarith, by nlinarith⟩

theorem lerp_between_rev {a b : ℝ} (h : b ≤ a) (t : unitInterval) :
    a+t.val*(b-a) ∈ Icc b a := by
  have hlo := mul_nonneg t.property.1 (sub_nonneg.mpr h)
  have hhi := mul_le_mul_of_nonneg_right t.property.2 (sub_nonneg.mpr h)
  exact ⟨by nlinarith, by nlinarith⟩

theorem axisClock_mem_target (s : Bool) (i : Fin 3) (t : unitInterval) :
    (axisClock i t, (0 : ℂ)) ∈ targetWindowCoord s := by
  rw [targetWindowCoord_axis_iff]
  have h := axis_endpoint_order
  fin_cases i
  · exact Or.inl (lerp_between h.1.le t)
  · exact Or.inr (Or.inl (lerp_between_rev h.2.2.1.le t))
  · exact Or.inr (Or.inr (lerp_between h.2.2.2.2.le t))

/-- Literal central edges, with the middle one running in the opposite height direction. -/
def axisEdge (s : Bool) (i : Fin 3) : C(unitInterval, cell s false false) where
  toFun t := ⟨(axisClock i t, 0), axisClock_mem_target s i t, by
    simp [quadrant]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    dsimp [axisClock]
    fun_prop

theorem axisEdge_injective (s : Bool) (i : Fin 3) : Function.Injective (axisEdge s i) := by
  intro t u h
  have he := congrArg (fun z : cell s false false => z.val.1) h
  change axisClock i t = axisClock i u at he
  have hd : axisFinish i-axisStart i ≠ 0 := sub_ne_zero.mpr (axisFinish_ne_start i)
  have hm : (t : ℝ)*(axisFinish i-axisStart i) = (u : ℝ)*(axisFinish i-axisStart i) := by
    dsimp [axisClock] at he
    linarith
  exact Subtype.ext (mul_right_cancel₀ hd hm)

theorem axisEdge_isClosedEmbedding (s : Bool) (i : Fin 3) : IsClosedEmbedding (axisEdge s i) :=
  (axisEdge s i).continuous.isClosedEmbedding (axisEdge_injective s i)

theorem axisEdge_zero (s : Bool) (i : Fin 3) :
    (axisEdge s i 0 : ℝ × ℂ) = (axisStart i, 0) := by simp [axisEdge, axisClock]

theorem axisEdge_one (s : Bool) (i : Fin 3) :
    (axisEdge s i 1 : ℝ × ℂ) = (axisFinish i, 0) := by simp [axisEdge, axisClock]

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
