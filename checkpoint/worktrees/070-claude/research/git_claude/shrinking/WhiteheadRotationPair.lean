import WhiteheadSpanningDiskRotatedStages

/-!
# Local pair permission for the rotated descendant stages (CL-ROTATED-PAIR-RELEVEL, checkpoint 1)

Root decision `1ab195bc` accepted the rotated descendant defining sequence (`e6900cf9`) as a deliberately chosen
construction, not a conjugacy of the old infinite `tubeStage`. This file supplies the explicit local relative isotopy
that relates the two second-stage placements inside the first stage, with the outer collar fixed:

* `norm_tubeChart_le_seventeen_sixtyfourths`: the actual tube image of `stageT` has normal size `≤ 17/64`;
* the continuous (piecewise-linear, NOT smooth) cutoff `rotCut r = clamp01 (2 - 2r)` (`= 1` for `r ≤ 1/2`, `= 0` for
  `r ≥ 1`) and the source rotations `rotIsotopy t (u, z) = (u + t·α·rotCut ‖z‖, z)`, `α = rotA = cB + 1/4`, with
  explicit inverse `rotIsotopyInv t (u, z) = (u - t·α·rotCut ‖z‖, z)`;
* `continuous_rotIsotopy` (jointly in `(t, x)`), `rotIsotopyHomeo t` (each a homeomorphism), `rotIsotopy_zero`
  (`A_0 = id`), `rotIsotopy_of_one_le_norm` (the outer collar `‖z‖ ≥ 1` is fixed pointwise for every `t`),
  `rotIsotopy_snd` (the normal coordinate is never changed, so no framing twist), `rotIsotopy_mapsTo_stageT`;
* `rotIsotopy_one_tubeChart`: `A_1 (Φ x) = rotSrc (Φ x)` for every `x ∈ stageT`;
* `rotStage_two_eq`: the rotated second stage is `Φ '' (A_1 '' tubeStage 1)`, and `tubeStage_two_eq`: the unrotated one
  is `Φ '' (A_0 '' tubeStage 1)`. So `t ↦ Φ '' (A_t '' tubeStage 1)` is the image family under the collar-fixed
  ambient isotopy `Φ ∘ A_t ∘ Φ⁻¹` of the first stage.

Not claimed: an infinite-tower conjugacy, smoothness, the signed/ramified tower, radial coherence, or any
Casson/design pair identification.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-! ### The sharpened normal bound -/

/-- **The actual tube image of `stageT` has normal size at most `17/64`** (arcs `≤ 1/4 + 2wtr`, hooks `≤ 1/4 + 4wtr`). -/
theorem norm_tubeChart_le_seventeen_sixtyfourths {u : Real.Angle} {z : ℂ} (hz : ‖z‖ ≤ 2) :
    ‖(tubeChart (u, z)).2‖ ≤ 17 / 64 := by
  have hu : u = ((sOf u : ℝ) : Real.Angle) := (coe_sOf u).symm
  rw [hu]
  have hw : (0 : ℝ) < wtr := by unfold wtr; norm_num
  have hre : |z.re| ≤ 2 := (Complex.abs_re_le_norm z).trans hz
  have him : |z.im| ≤ 2 := (Complex.abs_im_le_norm z).trans hz
  have hd : |1 / 4 + wtr * z.re| ≤ 1 / 4 + wtr * 2 := by
    rw [abs_le]; unfold wtr; constructor <;> nlinarith [abs_le.1 hre]
  rcases sOf_cases u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [tubeChart_arcI h1 h2]
    show ‖WI (ΘI (sOf u)) + (wtr : ℂ) * frameMap (AI (ΘI (sOf u))) false z‖ ≤ 17 / 64
    calc _ ≤ ‖WI (ΘI (sOf u))‖ + ‖(wtr : ℂ) * frameMap (AI (ΘI (sOf u))) false z‖ := norm_add_le _ _
      _ ≤ 1 / 4 + wtr * 2 := by
        rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos hw]
        exact add_le_add (norm_WI_le _) (mul_le_mul_of_nonneg_left hz hw.le)
      _ ≤ 17 / 64 := by unfold wtr; norm_num
  · rw [tubeChart_hookA h1 h2]
    calc _ ≤ ‖(((1 / 4 + wtr * z.re) * Real.sin (φA (sOf u)) : ℝ) : ℂ)‖ + ‖((wtr * z.im : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ ≤ (1 / 4 + wtr * 2) + wtr * 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hd)
          (mul_le_mul_of_nonneg_left him hw.le)
      _ = 17 / 64 := by unfold wtr; norm_num
  · rw [tubeChart_arcIII h1 h2]
    show ‖WIII (ΘIII (sOf u)) + (wtr : ℂ) * frameMap (AIII (ΘIII (sOf u))) true z‖ ≤ 17 / 64
    calc _ ≤ ‖WIII (ΘIII (sOf u))‖ + ‖(wtr : ℂ) * frameMap (AIII (ΘIII (sOf u))) true z‖ := norm_add_le _ _
      _ ≤ 1 / 4 + wtr * 2 := by
        rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos hw, WIII, norm_neg]
        exact add_le_add (norm_WI_le _) (mul_le_mul_of_nonneg_left hz hw.le)
      _ ≤ 17 / 64 := by unfold wtr; norm_num
  · rw [tubeChart_hookB h1 h2]
    calc _ ≤ ‖(((1 / 4 + wtr * z.re) * Real.sin (φB (sOf u)) : ℝ) : ℂ) * Complex.I‖ + ‖((wtr * z.im : ℝ) : ℂ)‖ :=
          _root_.norm_sub_le _ _
      _ ≤ (1 / 4 + wtr * 2) + wtr * 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hw]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hd)
          (mul_le_mul_of_nonneg_left him hw.le)
      _ = 17 / 64 := by unfold wtr; norm_num

/-! ### The cutoff source rotation -/

/-- The continuous piecewise-linear cutoff: `1` on `[0, 1/2]`, `0` on `[1, ∞)`. -/
def rotCut (r : ℝ) : ℝ := clamp01 (2 - 2 * r)

theorem continuous_rotCut : Continuous rotCut := continuous_clamp01.comp (continuous_const.sub (continuous_const.mul continuous_id))

theorem rotCut_of_le {r : ℝ} (h : r ≤ 1 / 2) : rotCut r = 1 := clamp01_of_one_le (by linarith)
theorem rotCut_of_ge {r : ℝ} (h : 1 ≤ r) : rotCut r = 0 := clamp01_of_nonpos (by linarith)

/-- `A_t (u, z) = (u + t·α·rotCut ‖z‖, z)`. -/
def rotIsotopy (t : ℝ) (x : Real.Angle × ℂ) : Real.Angle × ℂ :=
  (x.1 + ((t * rotA * rotCut ‖x.2‖ : ℝ) : Real.Angle), x.2)

/-- The explicit inverse `(u, z) ↦ (u - t·α·rotCut ‖z‖, z)`. -/
def rotIsotopyInv (t : ℝ) (x : Real.Angle × ℂ) : Real.Angle × ℂ :=
  (x.1 - ((t * rotA * rotCut ‖x.2‖ : ℝ) : Real.Angle), x.2)

theorem rotIsotopy_snd (t : ℝ) (x : Real.Angle × ℂ) : (rotIsotopy t x).2 = x.2 := rfl

/-- **Joint continuity** in `(t, x)`. -/
theorem continuous_rotIsotopy : Continuous fun p : ℝ × (Real.Angle × ℂ) => rotIsotopy p.1 p.2 := by
  have hcut : Continuous fun p : ℝ × (Real.Angle × ℂ) => p.1 * rotA * rotCut ‖p.2.2‖ :=
    (continuous_fst.mul continuous_const).mul (continuous_rotCut.comp (continuous_snd.comp continuous_snd).norm)
  exact ((continuous_fst.comp continuous_snd).add (Real.Angle.continuous_coe.comp hcut)).prodMk
    (continuous_snd.comp continuous_snd)

theorem continuous_rotIsotopyInv (t : ℝ) : Continuous (rotIsotopyInv t) := by
  have hcut : Continuous fun x : Real.Angle × ℂ => t * rotA * rotCut ‖x.2‖ :=
    continuous_const.mul (continuous_rotCut.comp continuous_snd.norm)
  exact (continuous_fst.sub (Real.Angle.continuous_coe.comp hcut)).prodMk continuous_snd

/-- **Each `A_t` is a homeomorphism**, with the explicit opposite-angle inverse. -/
def rotIsotopyHomeo (t : ℝ) : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ) where
  toFun := rotIsotopy t
  invFun := rotIsotopyInv t
  left_inv x := by
    show (x.1 + ((t * rotA * rotCut ‖x.2‖ : ℝ) : Real.Angle) - ((t * rotA * rotCut ‖x.2‖ : ℝ) : Real.Angle), x.2) = x
    rw [add_sub_cancel_right]
  right_inv x := by
    show (x.1 - ((t * rotA * rotCut ‖x.2‖ : ℝ) : Real.Angle) + ((t * rotA * rotCut ‖x.2‖ : ℝ) : Real.Angle), x.2) = x
    rw [sub_add_cancel]
  continuous_toFun := continuous_rotIsotopy.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_rotIsotopyInv t

/-- `A_0 = id`. -/
theorem rotIsotopy_zero (x : Real.Angle × ℂ) : rotIsotopy 0 x = x := by
  show (x.1 + (((0 : ℝ) * rotA * rotCut ‖x.2‖ : ℝ) : Real.Angle), x.2) = x
  rw [zero_mul, zero_mul, Real.Angle.coe_zero, add_zero]

/-- **The outer collar `‖z‖ ≥ 1` is fixed pointwise for every `t`.** -/
theorem rotIsotopy_of_one_le_norm (t : ℝ) {x : Real.Angle × ℂ} (h : 1 ≤ ‖x.2‖) : rotIsotopy t x = x := by
  show (x.1 + ((t * rotA * rotCut ‖x.2‖ : ℝ) : Real.Angle), x.2) = x
  rw [rotCut_of_ge h, mul_zero, Real.Angle.coe_zero, add_zero]

theorem rotIsotopy_mapsTo_stageT (t : ℝ) : MapsTo (rotIsotopy t) stageT stageT :=
  fun _ hx => ⟨mem_univ _, hx.2⟩

theorem rotIsotopy_image_stageT (t : ℝ) : rotIsotopy t '' stageT = stageT := by
  refine Subset.antisymm (rotIsotopy_mapsTo_stageT t).image_subset fun x hx => ?_
  exact ⟨rotIsotopyInv t x, ⟨mem_univ _, hx.2⟩, (rotIsotopyHomeo t).apply_symm_apply x⟩

/-- **`A_1 (Φ x) = R_α (Φ x)` for every original `x ∈ stageT`.** -/
theorem rotIsotopy_one_tubeChart {x : Real.Angle × ℂ} (hx : x ∈ stageT) :
    rotIsotopy 1 (tubeChart x) = rotSrc (tubeChart x) := by
  have hn : ‖(tubeChart x).2‖ ≤ 1 / 2 :=
    (norm_tubeChart_le_seventeen_sixtyfourths (u := x.1) (mem_closedBall_zero_iff.1 hx.2)).trans (by norm_num)
  show ((tubeChart x).1 + (((1 : ℝ) * rotA * rotCut ‖(tubeChart x).2‖ : ℝ) : Real.Angle), (tubeChart x).2) =
    ((tubeChart x).1 + (rotA : Real.Angle), (tubeChart x).2)
  rw [rotCut_of_le hn, one_mul, mul_one]

/-! ### The two second-stage placements -/

theorem rotChart_image (S : Set (Real.Angle × ℂ)) : rotChart '' S = tubeChart '' (rotSrc '' S) := by
  rw [show rotChart = tubeChart ∘ rotSrc from rfl, image_comp]

/-- **The rotated second stage is the parent-chart image of the collar-fixed isotopy end `A_1` of the unrotated
pattern.** -/
theorem rotStage_two_eq : rotStage 2 = tubeChart '' (rotIsotopy 1 '' tubeStage 1) := by
  show rotChart '' (rotChart '' stageT) = _
  rw [rotChart_image_stageT, rotChart_image]
  congr 1
  show rotSrc '' (tubeChart '' stageT) = rotIsotopy 1 '' (tubeChart '' stageT)
  refine image_congr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := hy
  exact (rotIsotopy_one_tubeChart hx).symm

/-- The unrotated second stage is the `t = 0` member of the same family. -/
theorem tubeStage_two_eq : tubeStage 2 = tubeChart '' (rotIsotopy 0 '' tubeStage 1) := by
  show tubeChart '' tubeStage 1 = _
  congr 1
  rw [show rotIsotopy 0 = id from funext rotIsotopy_zero, image_id]

end Poincare4D.BingShrinking.Whitehead
