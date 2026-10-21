import TargetOuterCutCeilingImage
import TargetCentralAxisEdges

/-! The graph floor splits exactly into the original central edge and the
curved/top-flat ceiling arc; no false corner identification is made. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.BingShrinking.Whitehead

def bHeight (θ : ℝ) : ℝ := max (128*((2*Real.pi+θB)-θ)) 0

theorem bHeight_nonneg (θ : ℝ) : 0 ≤ bHeight θ := le_max_right _ _

theorem bHeight_le_iff (θ : ℝ) : bHeight θ ≤ 1+grooveRadius ↔ axisBOuter ≤ θ := by
  unfold bHeight
  rw [max_le_iff]
  have hr : 0 ≤ 1+grooveRadius := by norm_num [grooveRadius]
  constructor
  · intro h; unfold axisBOuter; linarith [h.1]
  · intro h; exact ⟨by unfold axisBOuter at h; linarith,hr⟩

theorem bHeight_ge_iff (θ : ℝ) : 1+grooveRadius ≤ bHeight θ ↔ θ ≤ axisBOuter := by
  unfold bHeight
  rw [le_max_iff]
  have hr : 0 < 1+grooveRadius := by norm_num [grooveRadius]
  constructor
  · rintro (h | h)
    · unfold axisBOuter; linarith
    · linarith
  · intro h; left; unfold axisBOuter at h; linarith

theorem outerCutClearance_eq_zero_iff (θ : ℝ) :
    outerCutClearance θ=0 ↔ θ ≤ axisBOuter := by
  have hg := outerCutClearance_sq θ
  have hh := bHeight_nonneg θ
  have hg0 := outerCutClearance_nonneg θ
  have hr : 0 < 1+grooveRadius := by norm_num [grooveRadius]
  change outerCutClearance θ^2=max ((1+grooveRadius)^2-bHeight θ^2) 0 at hg
  constructor
  · intro h
    apply (bHeight_ge_iff θ).mp
    have hm := le_max_left ((1+grooveRadius)^2-bHeight θ^2) 0
    rw [h] at hg
    nlinarith
  · intro h
    have hb := (bHeight_ge_iff θ).mpr h
    have hm : (1+grooveRadius)^2-bHeight θ^2 ≤ 0 := by nlinarith
    rw [max_eq_right hm] at hg
    nlinarith

theorem outer_bRim_iff (θ y : ℝ) (hy : 0 ≤ y)
    (hb : 1+grooveRadius ≤ archBRadius (θ,(y:ℂ)*I)) :
    bRim (θ,(y:ℂ)*I) ↔ y=outerCutClearance θ ∧ axisBOuter ≤ θ := by
  have hR0 : 0 ≤ archBRadius (θ,(y:ℂ)*I) := Real.sqrt_nonneg _
  have hR : archBRadius (θ,(y:ℂ)*I)^2=y^2+bHeight θ^2 := by
    simp only [archBRadius,bHeight,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero]
    exact Real.sq_sqrt (by positivity)
  have hr : 0 < 1+grooveRadius := by norm_num [grooveRadius]
  have hg := outerCutClearance_sq θ
  change outerCutClearance θ^2=max ((1+grooveRadius)^2-bHeight θ^2) 0 at hg
  have hg0 := outerCutClearance_nonneg θ
  have hh0 := bHeight_nonneg θ
  have he : bRim (θ,(y:ℂ)*I) ↔ archBRadius (θ,(y:ℂ)*I)=1+grooveRadius := by
    change ((archBRadius (θ,(y:ℂ)*I)-1)^2+((y:ℂ)*I).re^2=grooveRadius^2) ↔ _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,sub_self,zero_pow (by norm_num : 2 ≠ 0),add_zero]
    constructor
    · intro h; norm_num [grooveRadius] at *; nlinarith
    · intro h; rw [h]; ring
  rw [he]
  constructor
  · intro h
    have hh : bHeight θ ≤ 1+grooveRadius := by rw [h] at hR; nlinarith
    have hm : 0 ≤ (1+grooveRadius)^2-bHeight θ^2 := by nlinarith
    rw [max_eq_left hm] at hg
    rw [h] at hR
    exact ⟨by nlinarith,(bHeight_le_iff θ).mp hh⟩
  · rintro ⟨hyG,hθ⟩
    have hh := (bHeight_le_iff θ).mpr hθ
    have hm : 0 ≤ (1+grooveRadius)^2-bHeight θ^2 := by nlinarith
    rw [max_eq_left hm] at hg
    subst y
    nlinarith

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
