import WhiteheadSpanningDiskTubeCollar

/-!
Fibre identities for the hole-chart construction. Arc I follows the method of
ReviewFF.lean.scratch.txt (independent review, 2026-11-10). Arc III uses the
conjugate-linear frame. Hook identities use the constant plateau frames;
identification with the common WI strip requires the plateau hypotheses below.
All algebraic identities quantify over unrestricted real r and normal offset.
-/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign.HoleFibre
open Poincare4D.BingShrinking.Whitehead

/-- The spatial strip chart, including its normal offset. -/
def strip3 (s t n : ℝ) : Real.Angle × ℂ :=
  ((s : Real.Angle), ((t : ℂ) + (n : ℂ) * Complex.I) * WI s)

theorem FF_arcI {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) (r n' : ℝ) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * arcINormal (ΘI σ)) =
      ((ΘI σ : Real.Angle),
        (((1 - wtr * r / ‖WI (ΘI σ)‖ : ℝ) : ℂ) + ((-(wtr * n') / ‖WI (ΘI σ)‖ : ℝ) : ℂ) * Complex.I) *
          WI (ΘI σ)) := by
  rw [tubeChart_arcI h1 h2]
  set θ := ΘI σ with hθ
  have hW := norm_WI_pos θ
  have hWc : (((‖WI θ‖ : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
  show ((θ : Real.Angle), WI θ + (wtr : ℂ) * frameMap (AI θ) false
      (((r : ℂ) + (n' : ℂ) * Complex.I) * arcINormal θ)) = _
  have hfm : frameMap (AI θ) false (((r : ℂ) + (n' : ℂ) * Complex.I) * arcINormal θ) =
      ((r : ℂ) + (n' : ℂ) * Complex.I) * (-unitWI θ) := by
    have h3 : frameMap (AI θ) false (arcINormal θ) = -unitWI θ := by
      rw [arcINormal, frameMap_frameInv]
    have h4 : ∀ c z : ℂ, frameMap (AI θ) false (c * z) = c * frameMap (AI θ) false z := by
      intro c z
      unfold frameMap
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    rw [h4, h3]
  rw [hfm]
  congr 1
  simp only [unitWI]
  push_cast
  field_simp
  ring

theorem FF_arcIII {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) (r n' : ℝ) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * arcIIINormal (ΘIII σ)) =
      ((ΘIII σ : Real.Angle),
        (((-1 + wtr * r / ‖WI (ΘIII σ)‖ : ℝ) : ℂ) + ((-(wtr * n') / ‖WI (ΘIII σ)‖ : ℝ) : ℂ) * Complex.I) *
          WI (ΘIII σ)) := by
  rw [tubeChart_arcIII h1 h2]
  set θ := ΘIII σ with hθ
  have hW := norm_WI_pos θ
  have hWc : ((‖WI θ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
  show ((θ : Real.Angle), WIII θ + (wtr : ℂ) * frameMap (AIII θ) true
      (((r : ℂ) + (n' : ℂ) * Complex.I) * arcIIINormal θ)) = _
  have hfm : frameMap (AIII θ) true (((r : ℂ) + (n' : ℂ) * Complex.I) * arcIIINormal θ) =
      ((r : ℂ) - (n' : ℂ) * Complex.I) * unitWI θ := by
    have h3 : frameMap (AIII θ) true (arcIIINormal θ) = unitWI θ := by
      rw [arcIIINormal, frameMap_frameInv]
    have h4 : ∀ c z : ℂ, frameMap (AIII θ) true (c * z) = starRingEnd ℂ c * frameMap (AIII θ) true z := by
      intro c z
      unfold frameMap
      simp only [↓reduceIte, map_mul]
      ring
    rw [h4, h3]
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  rw [hfm, WIII]
  congr 1
  simp only [unitWI]
  push_cast
  field_simp
  ring

/-- Unrestricted algebraic extension of the collar coordinate on hook A. -/
def hookAS (σ r : ℝ) : ℝ := spanB + wtε * (1 / 4 - wtr * r) * Real.cos (φA σ)
/-- Unrestricted algebraic extension of the collar coordinate on hook B. -/
def hookBS (σ r : ℝ) : ℝ := spanA - wtε * (1 / 4 - wtr * r) * Real.cos (φB σ)
def hookAT (σ r : ℝ) : ℝ := 4 * (1 / 4 - wtr * r) * Real.sin (φA σ)
def hookBT (σ r : ℝ) : ℝ := 4 * (1 / 4 - wtr * r) * Real.sin (φB σ)

theorem FF_hookA_plateau_frame {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) (r n' : ℝ) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)) =
      ((hookAS σ r : Real.Angle),
        ((hookAT σ r : ℂ) + ((-4 * wtr * n' : ℝ) : ℂ) * Complex.I) * lq) := by
  have hre : (((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)).re = -r := by simp
  have him : (((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)).im = -n' := by simp
  rw [tubeChart_hookA h1 h2, hre, him]
  refine Prod.ext ?_ ?_
  · change (θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * -r) * Real.cos (φA σ)) : ℝ) : Real.Angle) = _
    rw [← Real.Angle.coe_add]
    have he : θA + wtε * ((1 / 4 + wtr * -r) * Real.cos (φA σ)) = hookAS σ r - 2 * Real.pi := by
      unfold hookAS θA spanB
      ring
    rw [he, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
  · change (((1 / 4 + wtr * -r) * Real.sin (φA σ) : ℝ) : ℂ) +
        ((wtr * -n' : ℝ) : ℂ) * Complex.I = _
    unfold hookAT lq
    push_cast
    ring

theorem FF_hookB_plateau_frame {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * Real.pi) (r n' : ℝ) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)) =
      ((hookBS σ r : Real.Angle),
        ((hookBT σ r : ℂ) + ((-4 * wtr * n' : ℝ) : ℂ) * Complex.I) * liq) := by
  have hre : (((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)).re = -r := by simp
  have him : (((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)).im = -n' := by simp
  rw [tubeChart_hookB h1 h2, hre, him]
  refine Prod.ext ?_ ?_
  · change (θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * -r) * Real.cos (φB σ)) : ℝ) : Real.Angle) = _
    rw [← Real.Angle.coe_add]
    apply congrArg (fun x : ℝ => (x : Real.Angle))
    unfold hookBS spanA θB
    ring
  · change (((1 / 4 + wtr * -r) * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I -
        ((wtr * -n' : ℝ) : ℂ) = _
    unfold hookBT liq
    push_cast
    linear_combination ((wtr : ℂ) * (n' : ℂ)) * Complex.I_mul_I

/-- The hook A identity in the common strip chart on its constant-frame region. -/
theorem FF_hookA {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) (r n' : ℝ)
    (hW : 3 / 8 + 1 / 128 ≤ hookAS σ r) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)) =
      strip3 (hookAS σ r) (hookAT σ r) (-4 * wtr * n') := by
  rw [FF_hookA_plateau_frame h1 h2]
  unfold strip3
  rw [WI_of_ge hW]

/-- The hook B identity in the common strip chart on its constant-frame region. -/
theorem FF_hookB {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * Real.pi) (r n' : ℝ)
    (hW : hookBS σ r ≤ 3 / 8 - 1 / 128) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * (-1)) =
      strip3 (hookBS σ r) (hookBT σ r) (-4 * wtr * n') := by
  rw [FF_hookB_plateau_frame h1 h2]
  unfold strip3
  rw [WI_of_le hW]

/-- In particular the common strip formula extends beyond radius 2, to r ≤ 3. -/
theorem hookAS_plateau {σ r : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) (hr : r ≤ 3) :
    3 / 8 + 1 / 128 ≤ hookAS σ r := by
  obtain ⟨hp1, hp2⟩ := φA_mem h1 h2
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hp1 hp2
  have ht : 0 ≤ 1 / 4 - wtr * r := by unfold wtr; linarith
  have hn := mul_nonneg (mul_nonneg wtε_pos.le ht) hc
  unfold hookAS spanB
  linarith [pi_gt']

theorem hookBS_plateau {σ r : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * Real.pi) (hr : r ≤ 3) :
    hookBS σ r ≤ 3 / 8 - 1 / 128 := by
  obtain ⟨hp1, hp2⟩ := φB_mem h1 h2
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hp1 hp2
  have ht : 0 ≤ 1 / 4 - wtr * r := by unfold wtr; linarith
  have hn := mul_nonneg (mul_nonneg wtε_pos.le ht) hc
  unfold hookBS spanA
  linarith


/-- Arc I, expressed using the global collar normal and the common strip chart. -/
theorem FF_arcI_collar {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) (r n' : ℝ) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * collarNormal (σ : Real.Angle)) =
      strip3 (ΘI σ) (1 - wtr * r / ‖WI (ΘI σ)‖) (-(wtr * n') / ‖WI (ΘI σ)‖) := by
  rw [collarNormal_coe h1 (h2.le.trans sW1_lt_sW4_add.le), normalG_of_arcI h2]
  exact FF_arcI h1 h2 r n'

/-- Arc III, with the same negative sign on the strip-normal coordinate. -/
theorem FF_arcIII_collar {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) (r n' : ℝ) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * collarNormal (σ : Real.Angle)) =
      strip3 (ΘIII σ) (-1 + wtr * r / ‖WI (ΘIII σ)‖) (-(wtr * n') / ‖WI (ΘIII σ)‖) := by
  have hl : sW4 < σ := by unfold sW2 at h1; unfold sW4; linarith [pi_gt']
  have hu : σ ≤ sW4 + 2 * Real.pi := by unfold sW3 at h2; unfold sW4; linarith [pi_gt']
  rw [collarNormal_coe hl hu, normalG_of_arcIII h1]
  exact FF_arcIII h1 h2 r n'

/-- Hook A in a neighbourhood extending beyond the radius-2 edge. -/
theorem FF_hookA_collar {σ r : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) (hr : r ≤ 3) (n' : ℝ) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * collarNormal (σ : Real.Angle)) =
      strip3 (hookAS σ r) (hookAT σ r) (-4 * wtr * n') := by
  have hl : sW4 < σ := by unfold sW1 at h1; unfold sW4; linarith [pi_gt']
  have hu : σ ≤ sW4 + 2 * Real.pi := by unfold sW2 at h2; unfold sW4; linarith [pi_gt']
  rw [collarNormal_coe hl hu, normalG_of_hookA h1 h2]
  exact FF_hookA h1 h2 r n' (hookAS_plateau h1 h2 hr)

/-- Hook B in a neighbourhood extending beyond the radius-2 edge. -/
theorem FF_hookB_collar {σ r : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * Real.pi) (hr : r ≤ 3) (n' : ℝ) :
    tubeChart ((σ : Real.Angle), ((r : ℂ) + (n' : ℂ) * Complex.I) * collarNormal (σ : Real.Angle)) =
      strip3 (hookBS σ r) (hookBT σ r) (-4 * wtr * n') := by
  have hl : sW4 < σ := by unfold sW3 at h1; unfold sW4; linarith [pi_gt']
  rw [collarNormal_coe hl h2, normalG_of_hookB h1]
  exact FF_hookB h1 h2 r n' (hookBS_plateau h1 h2 hr)


end Poincare4D.IdealDesign.HoleFibre
#print axioms Poincare4D.IdealDesign.HoleFibre.FF_arcI
#print axioms Poincare4D.IdealDesign.HoleFibre.FF_arcIII
#print axioms Poincare4D.IdealDesign.HoleFibre.FF_hookA_plateau_frame
#print axioms Poincare4D.IdealDesign.HoleFibre.FF_hookB_plateau_frame
