import ActualWholeFloorRibbon

/-! Literal full floor/ceiling and cut-face markings of the real quadrant
flattening. The whole floor includes its original radius-two band. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

theorem floorPage_of_target_at_floor (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ targetWindowCoord s) (hθ : z.1 = thF') : z.2 ∈ floorPage := by
  obtain ⟨_, hn, ha, _⟩ := (targetWindowCoord_iff_two_grooves s z).mp hz
  have hm : max (128 * (z.1 - (2 * Real.pi + θA))) 0 = 0 := by
    apply max_eq_right; rw [hθ]; unfold thF' θA; linarith
  have hR : archARadius z = |z.2.re| := by simp [archARadius, hm, Real.sqrt_sq_eq_abs]
  rw [hR] at ha
  have hp := nsq (z.2 - 1)
  have hm' := nsq (z.2 + 1)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero] at hp hm'
  refine ⟨hn, ?_, ?_⟩ <;> by_cases hx : 0 ≤ z.2.re
  · rw [abs_of_nonneg hx] at ha; nlinarith [norm_nonneg (z.2 - 1)]
  · rw [abs_of_neg (not_le.mp hx)] at ha; nlinarith [norm_nonneg (z.2 - 1)]
  · rw [abs_of_nonneg hx] at ha; nlinarith [norm_nonneg (z.2 + 1)]
  · rw [abs_of_neg (not_le.mp hx)] at ha; nlinarith [norm_nonneg (z.2 + 1)]

theorem full_floor_iff (s c : Bool) {z : ℝ × ℂ} (hz : z ∈ targetWindowCoord s) :
    z ∈ floorSurf c ↔ z.1 = thF' ∨ aRim z := by
  constructor
  · rintro (hp | ⟨p, hp, rfl⟩)
    · exact Or.inl hp.1
    · exact Or.inr (bandPt_mem_aRim c hp)
  · rintro (hθ | hr)
    · exact Or.inl ⟨hθ, floorPage_of_target_at_floor s hz hθ⟩
    · exact Or.inr ((band_image_iff_aRim c hz.1).mpr hr)

theorem inverseWindowR_eq_windowR_not (s : Bool) (z : ℝ × ℂ) :
    inverseWindowR s z = windowR (!s) z := by cases s <;> simp [inverseWindowR, windowR, bconj]

theorem inverseWindowR_windowR (s : Bool) (z : ℝ × ℂ) :
    inverseWindowR s (windowR s z) = z := by
  apply Prod.ext
  · dsimp [inverseWindowR, windowR]; ring
  · change -(bconj (xor s true) I) * (bconj (xor s true) I * z.2) = z.2
    rw [neg_mul, ← mul_assoc, bconj_I_sq]
    ring

theorem inverseWindowR_mem_target (s : Bool) {z : ℝ × ℂ} (hz : z ∈ targetWindowCoord s) :
    inverseWindowR s z ∈ targetWindowCoord s := by
  obtain ⟨hw, hn, ha, hb⟩ := (targetWindowCoord_iff_two_grooves s z).mp hz
  have hfw := inverseWindowR_interval s hw
  apply (targetWindowCoord_iff_two_grooves s _).mpr
  refine ⟨hfw, ?_, ?_, ?_⟩
  · change ‖-(bconj (xor s true) I) * z.2‖ ≤ 8
    rw [neg_mul, norm_neg, norm_bconj_I_mul]
    exact hn
  · by_contra hc
    have hp := (archAProfile_inverseWindowR s z).mp ⟨hfw, not_le.mp hc⟩
    exact (not_lt.mpr hb) hp.2
  · by_contra hc
    have hp : archBProfile (inverseWindowR s z) := ⟨hfw, not_le.mp hc⟩
    rw [inverseWindowR_eq_windowR_not] at hp
    exact (not_lt.mpr ha) ((archBProfile_windowR (!s) z).mp hp).2

theorem aRim_inverseWindowR (s : Bool) (z : ℝ × ℂ) :
    aRim (inverseWindowR s z) ↔ bRim z := by
  have hi : (inverseWindowR s z).2.im ^ 2 = z.2.re ^ 2 := by cases s <;> simp [inverseWindowR, bconj]
  have hr : (inverseWindowR s z).2.re ^ 2 = z.2.im ^ 2 := by cases s <;> simp [inverseWindowR, bconj]
  have hh : 128 * ((inverseWindowR s z).1 - (2 * Real.pi + θA)) =
      128 * ((2 * Real.pi + θB) - z.1) := by dsimp [inverseWindowR, θA, θB]; ring
  have hR : archARadius (inverseWindowR s z) = archBRadius z := by
    simp only [archARadius, archBRadius, hr, hh]
  simp only [aRim, bRim, hR, hi]

theorem full_ceiling_iff (s : Bool) {z : ℝ × ℂ} (hz : z ∈ targetWindowCoord s) :
    z ∈ windowR s '' floorSurf (xor s true) ↔ z.1 = 2 * Real.pi + 1 / 4 ∨ bRim z := by
  have hf := inverseWindowR_mem_target s hz
  have himage : z ∈ windowR s '' floorSurf (xor s true) ↔
      inverseWindowR s z ∈ floorSurf (xor s true) := by
    constructor
    · rintro ⟨f, h, rfl⟩; simpa only [inverseWindowR_windowR] using h
    · intro h; exact ⟨inverseWindowR s z, h, windowR_inverse s z⟩
  rw [himage, full_floor_iff s (xor s true) hf, aRim_inverseWindowR]
  have hθ : (inverseWindowR s z).1 = thF' ↔ z.1 = 2 * Real.pi + 1 / 4 := by
    change 4 * Real.pi - z.1 = thF' ↔ _
    unfold thF'; constructor <;> intro h <;> linarith
  rw [hθ]

def fullFloorLabel (z : ℝ × ℂ) : Prop := z.1 = thF' ∨ aRibbon z

def bRibbon (z : ℝ × ℂ) : Prop := z.2.re = 0 ∧ (archBRadius z - 1) ^ 2 ≤ grooveRadius ^ 2

def fullCeilingLabel (z : ℝ × ℂ) : Prop := z.1 = 2 * Real.pi + 1 / 4 ∨ bRibbon z

def oldBCutLabel (z : ℝ × ℂ) : Prop := z.2.re = 0 ∧ grooveRadius ^ 2 ≤ (archBRadius z - 1) ^ 2

theorem aPush_fixed_top {z : ℝ × ℂ} (hθ : z.1 = 2 * Real.pi + 1 / 4) : aPush z = z := by
  apply aPush_eq_self_of_zero
  have hh : max (128 * (z.1 - (2 * Real.pi + θA))) 0 = 17 := by rw [hθ]; norm_num [θA]
  have hR0 : 0 ≤ archARadius z := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (show 0 ≤ z.2.re ^ 2 + max (128 * (z.1 - (2 * Real.pi + θA))) 0 ^ 2 by positivity)
  change archARadius z ^ 2 = _ at hs
  rw [hh] at hs
  have hR : 2 ≤ archARadius z := by nlinarith [sq_nonneg z.2.re]
  have hm : grooveRadius ^ 2 - (archARadius z - 1) ^ 2 ≤ 0 := by norm_num [grooveRadius]; nlinarith
  simp [aClearance, max_eq_right hm]

theorem bPush_fixed_bottom {z : ℝ × ℂ} (hθ : z.1 = thF') : bPush z = z := by
  have hm : (mirror z).1 = 2 * Real.pi + 1 / 4 := by dsimp [mirror]; rw [hθ]; unfold thF'; ring
  rw [bPush_formula, aPush_fixed_top hm, mirror_mirror]

/-- B fixes the entire already-flattened A ribbon, not merely its edge. -/
theorem bPush_fixed_aRibbon {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hr : aRibbon z) : bPush z = z := by
  by_cases hh : cutoff ≤ z.2.re
  · rw [bPush_formula, aPush_eq_self_of_high (by simpa using hh), mirror_mirror]
  · have hθ : 2 * Real.pi + θA < z.1 := by
      by_contra hc
      have hm : max (128 * (z.1 - (2 * Real.pi + θA))) 0 = 0 := max_eq_right (by linarith)
      have hR : archARadius z = z.2.re := by simp [archARadius, hm, Real.sqrt_sq hx]
      have he := hr.2
      rw [hR] at he
      norm_num [grooveRadius, cutoff] at *
      nlinarith
    have hM : max (128 * ((2 * Real.pi + θB) - z.1)) 0 = 0 := by
      apply max_eq_right; unfold θA θB at *; linarith
    have hR : archBRadius z = 0 := by simp [archBRadius, hM, hr.1]
    have he : aClearance (mirror z) = 0 := by
      norm_num [aClearance, archARadius_mirror, hR, grooveRadius]
    rw [bPush_formula, aPush_eq_self_of_zero he, mirror_mirror]

theorem bPush_fixed_fullFloorLabel {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hp : fullFloorLabel z) : bPush z = z := by
  rcases hp with hθ | hr
  · exact bPush_fixed_bottom hθ
  · exact bPush_fixed_aRibbon hx hr

theorem bPush_nonneg_real {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hb : bOutside z) : 0 ≤ (bPush z).2.re := by
  rw [bPush_formula, mirror_re]
  apply (aPush_nonneg_iff (mirror z)).mpr
  apply (aOutside_iff_clearance (by simpa using hx)).mp
  exact (aOutside_mirror z).mpr hb

theorem fullFloorLabel_bPush_iff {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hb : bOutside z) :
    fullFloorLabel (bPush z) ↔ fullFloorLabel z := by
  constructor
  · intro hp
    have he := bPush_fixed_fullFloorLabel (bPush_nonneg_real hx hb) hp
    have he' : bPush z = z := bPushHomeomorph.injective he
    exact he' ▸ hp
  · intro hp
    rw [bPush_fixed_fullFloorLabel hx hp]
    exact hp

theorem bRim_aPush_iff {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hy : 0 ≤ z.2.im) (ha : aOutside z) :
    bRim (aPush z) ↔ bRim z := by
  constructor
  · intro hb
    have hp0 := (aPush_nonneg_iff z).mpr ((aOutside_iff_clearance hy).mp ha)
    have he := aPush_fixed_bRim (by simpa using hx) hp0 hb
    have he' : aPush z = z := aPushHomeomorph.injective he
    exact he' ▸ hb
  · intro hb
    rw [aPush_fixed_bRim hx hy hb]
    exact hb

theorem bRim_iff_bPush_ribbon {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) :
    bRim z ↔ bRibbon (bPush z) := by
  have h1 : aRim (mirror z) ↔ bRim z := by simp [aRim, bRim]
  have h2 := aRim_iff_push_ribbon (show 0 ≤ (mirror z).2.im by simpa using hx)
  have h3 : aRibbon (aPush (mirror z)) ↔ bRibbon (bPush z) := by
    simp only [bRibbon, bPush_formula, mirror_re, archBRadius_mirror, aRibbon]
  exact h1.symm.trans (h2.trans h3)

theorem old_B_cut_iff_push_label {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hb : bOutside z) :
    z.2.re = 0 ↔ oldBCutLabel (bPush z) := by
  have h := old_cut_iff_push_oldCutLabel (show 0 ≤ (mirror z).2.im by simpa using hx)
    ((aOutside_mirror z).mpr hb)
  simpa only [mirror_im, oldACutLabel, oldBCutLabel, bPush_formula,
    mirror_re, archBRadius_mirror] using h

theorem aOutside_bPush_iff {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hy : 0 ≤ z.2.im) (hb : bOutside z) :
    aOutside (bPush z) ↔ aOutside z := by
  have h := bOutside_aPush_iff (show 0 ≤ (mirror z).2.re by simpa using hy)
    (show 0 ≤ (mirror z).2.im by simpa using hx) ((aOutside_mirror z).mpr hb)
  rw [bPush_formula, aOutside_mirror]
  simpa only [bOutside_mirror] using h

theorem oldACutLabel_bPush_iff {z : ℝ × ℂ} (hx : 0 ≤ z.2.re) (hy : 0 ≤ z.2.im) (hb : bOutside z) :
    oldACutLabel (bPush z) ↔ oldACutLabel z := by
  have h := aOutside_bPush_iff hx hy hb
  by_cases hz : z.2.im = 0
  · simpa [oldACutLabel, aOutside, hz] using h
  · simp [oldACutLabel, hz]

/-- The complete original floor face, including its entire closed band,
becomes exactly the flat bottom disk UNION its separately specified A ribbon. -/
theorem flattenBoth_full_floor_iff (s : Bool) (z : cell s false false) :
    (z : ℝ × ℂ) ∈ floorSurf (xor s true) ↔ fullFloorLabel (flattenBoth s z : ℝ × ℂ) := by
  have hz := (cell_iff_two_grooves s false false z.val).mp z.property
  have hx : 0 ≤ z.val.2.re := by simpa [sgn] using hz.2.2.2.2.1
  have hy : 0 ≤ z.val.2.im := by simpa [sgn] using hz.2.2.2.2.2
  have hA := (cell_iff_afterA_push s z.val).mp z.property
  rw [full_floor_iff s (xor s true) z.property.1, flattenBoth_formula,
    fullFloorLabel_bPush_iff hA.2.2.1 hA.2.2.2.2]
  unfold fullFloorLabel
  rw [aPush_fst, aRim_iff_push_ribbon hy]

/-- The complete original ceiling, including the radius-two B band, has
its exact symmetric top-disk-plus-ribbon label after both actual pushes. -/
theorem flattenBoth_full_ceiling_iff (s : Bool) (z : cell s false false) :
    (z : ℝ × ℂ) ∈ windowR s '' floorSurf (xor s true) ↔
      fullCeilingLabel (flattenBoth s z : ℝ × ℂ) := by
  have hz := (cell_iff_two_grooves s false false z.val).mp z.property
  have hx : 0 ≤ z.val.2.re := by simpa [sgn] using hz.2.2.2.2.1
  have hy : 0 ≤ z.val.2.im := by simpa [sgn] using hz.2.2.2.2.2
  have hb : bRim z.val ↔ bRibbon (bPush (aPush z.val)) :=
    (bRim_aPush_iff hx hy hz.2.2.1).symm.trans (bRim_iff_bPush_ribbon (by simpa using hx))
  rw [full_ceiling_iff s z.property.1, flattenBoth_formula]
  unfold fullCeilingLabel
  rw [bPush_height, aPush_fst, hb]

theorem flattenBoth_old_imag_cut_iff (s : Bool) (z : cell s false false) :
    (z : ℝ × ℂ).2.im = 0 ↔ oldACutLabel (flattenBoth s z : ℝ × ℂ) := by
  have hz := (cell_iff_two_grooves s false false z.val).mp z.property
  have hy : 0 ≤ z.val.2.im := by simpa [sgn] using hz.2.2.2.2.2
  have hA := (cell_iff_afterA_push s z.val).mp z.property
  rw [flattenBoth_formula, oldACutLabel_bPush_iff hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2]
  exact old_cut_iff_push_oldCutLabel hy hz.2.2.1

theorem flattenBoth_old_real_cut_iff (s : Bool) (z : cell s false false) :
    (z : ℝ × ℂ).2.re = 0 ↔ oldBCutLabel (flattenBoth s z : ℝ × ℂ) := by
  have hA := (cell_iff_afterA_push s z.val).mp z.property
  rw [flattenBoth_formula]
  simpa only [aPush_re] using old_B_cut_iff_push_label hA.2.2.1 hA.2.2.2.2

end Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening


