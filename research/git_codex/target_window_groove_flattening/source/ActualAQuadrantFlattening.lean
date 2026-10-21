import ActualAGroovePush

/-! A genuine homeomorphism of the same literal positive quadrant to the
quadrant with its B groove remaining. The A ribbon stays explicitly marked. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell

@[simp] theorem aPush_fst (z : ℝ × ℂ) : (aPush z).1 = z.1 := rfl
@[simp] theorem aPush_re (z : ℝ × ℂ) : (aPush z).2.re = z.2.re := by simp [aPush]
@[simp] theorem aPush_im (z : ℝ × ℂ) : (aPush z).2.im = linePush cutoff (aClearance z) z.2.im := by simp [aPush]
@[simp] theorem aClearance_aPush (z : ℝ × ℂ) : aClearance (aPush z) = aClearance z := by simp [aPush]
@[simp] theorem archARadius_aPush (z : ℝ × ℂ) : archARadius (aPush z) = archARadius z := by simp [archARadius]

theorem aPush_nonneg_iff (z : ℝ × ℂ) : 0 ≤ (aPush z).2.im ↔ aClearance z ≤ z.2.im := by
  rw [aPush_im]
  exact linePush_nonneg_iff (by norm_num [cutoff]) (aClearance_nonneg z) (aClearance_lt_cutoff z) _

theorem aPush_le_cut {z : ℝ × ℂ} (hy : z.2.im ≤ cutoff) : (aPush z).2.im ≤ cutoff := by
  rw [aPush_im]
  exact linePush_le_cut (by norm_num [cutoff]) (aClearance_nonneg z) (aClearance_lt_cutoff z) hy

theorem aPush_eq_self_of_high {z : ℝ × ℂ} (hy : cutoff ≤ z.2.im) : aPush z = z := by
  rw [aPush, linePush_eq_self _ _ _ hy, setImag_self]

theorem aPush_eq_self_of_zero {z : ℝ × ℂ} (hg : aClearance z = 0) : aPush z = z := by
  rw [aPush, hg, linePush_zero_clearance, setImag_self]

theorem norm_lt_three_of_a_changed_low {z : ℝ × ℂ} (hx : 0 ≤ z.2.re)
    (hy0 : 0 ≤ z.2.im) (hy1 : z.2.im ≤ cutoff) (hg : 0 < aClearance z) : ‖z.2‖ < 3 := by
  have hx2 : z.2.re < 2 := by
    by_contra hc
    have he := aClearance_eq_zero_of_two_le_real (not_lt.mp hc)
    rw [he] at hg
    exact (lt_irrefl _ hg)
  have hn := nsq z.2
  unfold cutoff at hy1
  nlinarith [norm_nonneg z.2]

/-- The original outer D8 boundary is fixed pointwise, rather than merely
mapped to itself. Only the low strip needs the clearance support estimate. -/
theorem aPush_fixed_outer {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hy : 0 ≤ z.2.im)
    (hn : ‖z.2‖ = 8) : aPush z = z := by
  by_cases hhigh : cutoff ≤ z.2.im
  · exact aPush_eq_self_of_high hhigh
  · apply aPush_eq_self_of_zero
    apply aClearance_eq_zero_of_two_le_real
    have hs := nsq z.2
    rw [hn] at hs
    unfold cutoff at hhigh
    nlinarith

theorem bOutside_aPush_iff {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hy : 0 ≤ z.2.im)
    (ha : aOutside z) : bOutside (aPush z) ↔ bOutside z := by
  by_cases hhigh : cutoff ≤ z.2.im
  · rw [aPush_eq_self_of_high hhigh]
  by_cases hzero : aClearance z = 0
  · rw [aPush_eq_self_of_zero hzero]
  have hg : 0 < aClearance z := lt_of_le_of_ne (aClearance_nonneg z) (Ne.symm hzero)
  have hy1 := (not_le.mp hhigh).le
  have hp0 := (aPush_nonneg_iff z).mpr ((aOutside_iff_clearance hy).mp ha)
  have hp1 := aPush_le_cut hy1
  have hb := (bOutside_of_a_changed_low hx hy hy1 hg).le
  have hbp := (bOutside_of_a_changed_low (by simpa using hx) hp0 hp1 (by simpa using hg)).le
  exact iff_of_true hbp hb

theorem disk_aPush_iff {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hy : 0 ≤ z.2.im)
    (ha : aOutside z) : ‖(aPush z).2‖ ≤ 8 ↔ ‖z.2‖ ≤ 8 := by
  by_cases hhigh : cutoff ≤ z.2.im
  · rw [aPush_eq_self_of_high hhigh]
  by_cases hzero : aClearance z = 0
  · rw [aPush_eq_self_of_zero hzero]
  have hg : 0 < aClearance z := lt_of_le_of_ne (aClearance_nonneg z) (Ne.symm hzero)
  have hy1 := (not_le.mp hhigh).le
  have hp0 := (aPush_nonneg_iff z).mpr ((aOutside_iff_clearance hy).mp ha)
  have hp1 := aPush_le_cut hy1
  have hn := norm_lt_three_of_a_changed_low hx hy hy1 hg
  have hnp := norm_lt_three_of_a_changed_low (by simpa using hx) hp0 hp1 (by simpa using hg)
  exact iff_of_true (by linarith) (by linarith)

/-- Literal target after the A push: the same window and quarter D8, with
the same actual B inequality. It is not defined as the range of any map. -/
def afterA : Set (ℝ × ℂ) :=
  {z | z.1 ∈ windowInterval ∧ ‖z.2‖ ≤ 8 ∧ 0 ≤ z.2.re ∧ 0 ≤ z.2.im ∧ bOutside z}

theorem cell_iff_afterA_push (s : Bool) (z : ℝ × ℂ) :
    z ∈ cell s false false ↔ aPush z ∈ afterA := by
  constructor
  · intro hz
    obtain ⟨hw, hn, ha, hb, hx, hy⟩ := (cell_iff_two_grooves s false false z).mp hz
    have hx0 : 0 ≤ z.2.re := by simpa [sgn] using hx
    have hy0 : 0 ≤ z.2.im := by simpa [sgn] using hy
    have ha0 : aOutside z := ha
    refine ⟨by simpa using hw, (disk_aPush_iff hx0 hy0 ha0).mpr hn,
      by simpa using hx0, (aPush_nonneg_iff z).mpr ((aOutside_iff_clearance hy0).mp ha0),
      (bOutside_aPush_iff hx0 hy0 ha0).mpr hb⟩
  · rintro ⟨hw, hn, hx, hy, hb⟩
    have hx0 : 0 ≤ z.2.re := by simpa using hx
    have hclear := (aPush_nonneg_iff z).mp hy
    have hy0 : 0 ≤ z.2.im := (aClearance_nonneg z).trans hclear
    have ha0 := (aOutside_iff_clearance hy0).mpr hclear
    apply (cell_iff_two_grooves s false false z).mpr
    exact ⟨by simpa using hw, (disk_aPush_iff hx0 hy0 ha0).mp hn, ha0,
      (bOutside_aPush_iff hx0 hy0 ha0).mp hb, by simpa [sgn] using hx0,
      by simpa [sgn] using hy0⟩

def flattenA (s : Bool) : cell s false false ≃ₜ afterA where
  toFun z := ⟨aPush z.val, (cell_iff_afterA_push s z.val).mp z.property⟩
  invFun z := ⟨aPull z.val, (cell_iff_afterA_push s (aPull z.val)).mpr (by
    rw [aPush_aPull]; exact z.property)⟩
  left_inv z := by
    apply Subtype.ext
    change aPull (aPush z.val) = z.val
    exact aPull_aPush z.val
  right_inv z := by
    apply Subtype.ext
    change aPush (aPull z.val) = z.val
    exact aPush_aPull z.val
  continuous_toFun := (continuous_aPush.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_aPull.comp continuous_subtype_val).subtype_mk _

theorem flattenA_height (s : Bool) (z : cell s false false) :
    (flattenA s z : ℝ × ℂ).1 = (z : ℝ × ℂ).1 := rfl

theorem flattenA_real (s : Bool) (z : cell s false false) :
    (flattenA s z : ℝ × ℂ).2.re = (z : ℝ × ℂ).2.re := by simp [flattenA]

theorem flattenA_outer (s : Bool) (z : cell s false false) (hn : ‖(z : ℝ × ℂ).2‖ = 8) :
    (flattenA s z : ℝ × ℂ) = (z : ℝ × ℂ) := by
  apply aPush_fixed_outer (by simpa [quadrant, sgn] using z.property.2.1)
    (by simpa [quadrant, sgn] using z.property.2.2) hn

/-- Original imaginary cut points are fixed; the A-band ribbon is a
separate new marked part of the same coordinate plane. -/
theorem flattenA_old_imag_cut (s : Bool) (z : cell s false false)
    (hy : (z : ℝ × ℂ).2.im = 0) : (flattenA s z : ℝ × ℂ) = (z : ℝ × ℂ) := by
  have ha : aOutside z.val := ((cell_iff_two_grooves s false false z.val).mp z.property).2.2.1
  have hg := (aOutside_iff_clearance (show 0 ≤ z.val.2.im by rw [hy])).mp ha
  have he : aClearance z.val = 0 := by rw [hy] at hg; exact le_antisymm hg (aClearance_nonneg _)
  exact aPush_eq_self_of_zero he

end Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
