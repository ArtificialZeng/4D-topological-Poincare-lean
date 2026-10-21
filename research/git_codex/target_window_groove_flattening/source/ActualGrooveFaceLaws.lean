import ActualAQuadrantFlattening

/-! Exact geometric ribbon and old-cut markings. A new zero imaginary
coordinate must not be confused with an old coordinate-cut point. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TargetWindowCell

theorem linePull_at_zero {a g : ℝ} (ha : 0 < a) : linePull a g 0 = g := by
  unfold linePull
  rw [sub_zero, zero_add, max_eq_left ha.le, div_mul_cancel₀ _ ha.ne']

theorem linePush_eq_zero_iff {a g : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hga : g < a) (y : ℝ) :
    linePush a g y = 0 ↔ y = g := by
  constructor
  · intro h
    have he := linePull_linePush ha hg hga y
    rw [h, linePull_at_zero ha] at he
    exact he.symm
  · intro h
    have he := linePush_linePull ha hg hga 0
    rw [linePull_at_zero ha] at he
    simpa only [h] using he

theorem aPush_im_eq_zero_iff (z : ℝ × ℂ) : (aPush z).2.im = 0 ↔ z.2.im = aClearance z := by
  rw [aPush_im]
  exact linePush_eq_zero_iff (by norm_num [cutoff]) (aClearance_nonneg z) (aClearance_lt_cutoff z) _

def aRim (z : ℝ × ℂ) : Prop :=
  (archARadius z - 1) ^ 2 + z.2.im ^ 2 = grooveRadius ^ 2

def bRim (z : ℝ × ℂ) : Prop :=
  (archBRadius z - 1) ^ 2 + z.2.re ^ 2 = grooveRadius ^ 2

/-- The new flat A ribbon, specified before and independently of any map image. -/
def aRibbon (z : ℝ × ℂ) : Prop :=
  z.2.im = 0 ∧ (archARadius z - 1) ^ 2 ≤ grooveRadius ^ 2

/-- The remaining original imaginary cut, with its separate explicit label. -/
def oldACutLabel (z : ℝ × ℂ) : Prop :=
  z.2.im = 0 ∧ grooveRadius ^ 2 ≤ (archARadius z - 1) ^ 2

theorem aRim_iff_push_ribbon {z : ℝ × ℂ} (hy : 0 ≤ z.2.im) :
    aRim z ↔ aRibbon (aPush z) := by
  have hs := aClearance_sq z
  have hg := aClearance_nonneg z
  constructor
  · intro h
    have he : z.2.im = aClearance z := by
      have hm : max (grooveRadius ^ 2 - (archARadius z - 1) ^ 2) 0 = z.2.im ^ 2 := by
        rw [show grooveRadius ^ 2 - (archARadius z - 1) ^ 2 = z.2.im ^ 2 by dsimp [aRim] at h; linarith,
          max_eq_left (sq_nonneg _)]
      rw [hm] at hs
      nlinarith
    exact ⟨(aPush_im_eq_zero_iff z).mpr he, by rw [archARadius_aPush]; dsimp [aRim] at h; nlinarith [sq_nonneg z.2.im]⟩
  · rintro ⟨hz, hR⟩
    rw [archARadius_aPush] at hR
    have he := (aPush_im_eq_zero_iff z).mp hz
    rw [max_eq_left (by linarith : 0 ≤ grooveRadius ^ 2 - (archARadius z - 1) ^ 2)] at hs
    dsimp [aRim]
    nlinarith

theorem old_cut_iff_push_oldCutLabel {z : ℝ × ℂ} (hy : 0 ≤ z.2.im) (ha : aOutside z) :
    z.2.im = 0 ↔ oldACutLabel (aPush z) := by
  constructor
  · intro hz
    have hclear := (aOutside_iff_clearance hy).mp ha
    have he : aClearance z = 0 := by rw [hz] at hclear; exact le_antisymm hclear (aClearance_nonneg z)
    rw [aPush_eq_self_of_zero he]
    exact ⟨hz, by dsimp [aOutside] at ha; rw [hz] at ha; simpa using ha⟩
  · rintro ⟨hzero, hR⟩
    have he := (aPush_im_eq_zero_iff z).mp hzero
    rw [archARadius_aPush] at hR
    have hg : aClearance z = 0 := by
      simp [aClearance, max_eq_right (by linarith : grooveRadius ^ 2 - (archARadius z - 1) ^ 2 ≤ 0)]
    exact he.trans hg

/-- The original B rim is fixed pointwise by the A push. -/
theorem aPush_fixed_bRim {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hy : 0 ≤ z.2.im)
    (hb : bRim z) : aPush z = z := by
  by_cases hhigh : cutoff ≤ z.2.im
  · exact aPush_eq_self_of_high hhigh
  by_cases hzero : aClearance z = 0
  · exact aPush_eq_self_of_zero hzero
  have hg : 0 < aClearance z := lt_of_le_of_ne (aClearance_nonneg z) (Ne.symm hzero)
  have h := bOutside_of_a_changed_low hx hy (not_le.mp hhigh).le hg
  dsimp [bRim] at hb
  linarith

theorem flattenA_rim_iff (s : Bool) (z : cell s false false) :
    aRim (z : ℝ × ℂ) ↔ aRibbon (flattenA s z : ℝ × ℂ) :=
  aRim_iff_push_ribbon (by simpa [quadrant, Poincare4D.ActualBoundaryPsi.TorusCore.sgn] using z.property.2.2)

theorem flattenA_oldCut_iff (s : Bool) (z : cell s false false) :
    (z : ℝ × ℂ).2.im = 0 ↔ oldACutLabel (flattenA s z : ℝ × ℂ) := by
  have h := (cell_iff_two_grooves s false false z.val).mp z.property
  exact old_cut_iff_push_oldCutLabel (by simpa [Poincare4D.ActualBoundaryPsi.TorusCore.sgn] using h.2.2.2.2.2)
    h.2.2.1

end Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
