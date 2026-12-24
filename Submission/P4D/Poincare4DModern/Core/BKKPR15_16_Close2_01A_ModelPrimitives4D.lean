import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CollarChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4ThinSheets4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PipingAndGluedMatch4D
import Submission.P4D.Poincare4DModern.DiffTop.TubularAndMorse

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Close-2 Part 01A: Smooth Height Profile, Radial Handle Maps, & Global `C^∞` Straightening

Provides the first part of the pure `ℝ⁴` twisted-collar model:
1. `close2DeltaA > 0`: unconditional compactness margin around `close2ModelKA` inside `thickModelSheetA'`.
2. `close2SmoothHeight η`: `C^∞` height profile matching `3/2` near `0`, `-1` for `|t| ≥ 1/4 + η`,
   and approximating `twistedHeightThin` within `25 * η` everywhere.
3. `close2CapS`, `close2FloorS`: monotone `C^∞` clamping/flooring primitives (`deriv ∈ [0, 1]`).
4. `close2RadV η` & `close2RadU`: global `C^∞` radial diffeomorphisms of `Euc 2` matching
   `(1 - ‖v‖)⁻¹ • v` (within `30 * η` on `‖v‖ ≤ 4/5`) and `(1/8)(1 - ‖u‖)⁻¹ • u` (EXACTLY on
   `3/16 ≤ ‖u‖² ≤ (57/58)²`), with `‖close2RadU u‖ = 1/8` at `‖u‖ = 1/2` and `10 • u` on `‖u‖ ≥ 1`.
5. `close2Straighten η`: global `C^∞` diffeomorphism of `Euc 4` fixing `x₀, x₃`, `{x₀ = 0}`,
   `{‖(y₁, y₂)‖ ≤ 1/5}`, and `{‖(y₁, y₂)‖ ≥ 9}`, while straightening `y₂ = g(x₀, y₁)` identically
   onto `w₂ = g(0, y₁)` on all of `{|y₁| ≤ 7}`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology unitInterval Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Section 1: Compactness Margin `close2DeltaA` & Smooth Twisted Height Profile -/

section SmoothTwistedHeight

/-- Compact core locus of `modelSheetA'` inside `closedBall 0 4`. -/
def close2ModelKA : Set Euc4 :=
  {x : Euc4 | x ∈ Metric.closedBall (0 : Euc4) 4 ∧
    x 3 = 0 ∧ x 2 = 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))}

lemma isCompact_close2ModelKA : IsCompact close2ModelKA := by
  have hp : ∀ i : Fin 4, Continuous (fun x : Euc4 => x i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hcl : IsClosed {x : Euc4 | x 3 = 0 ∧
      x 2 = 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))} := by
    refine (isClosed_eq (hp 3) continuous_const).inter (isClosed_eq (hp 2) ?_)
    exact continuous_const.mul ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
      (continuous_const.sub (((hp 0).pow 2).add ((hp 1).pow 2))))
  exact (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset
    (isClosed_closedBall.inter hcl) (fun _ hx => hx.1)

lemma close2ModelKA_subset_thickModelSheetA' : close2ModelKA ⊆ thickModelSheetA' := by
  intro x ⟨_, hx3, hx2⟩
  let x₀ : Euc4 := mkEuc4 (x 0) (x 1) 0 0
  have hx₀_mem : x₀ ∈ thickModelSheetA := by
    show |x₀ 2| < 1 / 4
    simp [x₀]
  refine ⟨x₀, hx₀_mem, ?_⟩
  have hamp : fingerAmplitude x₀ = 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) := by
    unfold fingerAmplitude
    have hb3 : fingerBump3 0 = 1 :=
      fingerBump3.one_of_mem_closedBall (by simp [fingerBump3])
    simp [x₀, hb3]
  have hev := fingerIsotopy_apply_of_two_eq_zero (x := x₀) (by simp [x₀])
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [hev, one_mul, hamp]
  apply euc4_ext
  · simp [x₀]
  · simp [x₀]
  · simpa [x₀] using hx2.symm
  · simpa [x₀] using hx3.symm

lemma isOpen_thickModelSheetA' : IsOpen thickModelSheetA' := by
  have hopenA : IsOpen thickModelSheetA :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs) continuous_const
  exact (DiffTop.fingerIsotopy.homeo 1).isOpenMap _ hopenA

private lemma exists_close2DeltaA :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧ Metric.thickening δ close2ModelKA ⊆ thickModelSheetA' := by
  obtain ⟨δ, hδpos, hsub⟩ :=
    isCompact_close2ModelKA.exists_thickening_subset_open isOpen_thickModelSheetA'
      close2ModelKA_subset_thickModelSheetA'
  refine ⟨min δ (1 / 16), lt_min hδpos (by norm_num), min_le_right _ _,
    (Metric.thickening_mono (min_le_left _ _) _).trans hsub⟩

/-- Unconditional positive thickening radius `≤ 1/16` around `close2ModelKA` inside `thickModelSheetA'`. -/
def close2DeltaA : ℝ := Classical.choose exists_close2DeltaA

lemma close2DeltaA_pos : 0 < close2DeltaA :=
  (Classical.choose_spec exists_close2DeltaA).1

lemma close2DeltaA_le : close2DeltaA ≤ 1 / 16 :=
  (Classical.choose_spec exists_close2DeltaA).2.1

lemma thickening_close2DeltaA_subset :
    Metric.thickening close2DeltaA close2ModelKA ⊆ thickModelSheetA' :=
  (Classical.choose_spec exists_close2DeltaA).2.2

/-- Smooth approximation to `min 1 (max 0 s)`, exact on `(-∞, 0]`, `[η, 1]`, `[1 + η, ∞)` with error `≤ η`. -/
def close2ClampSmooth (η s : ℝ) : ℝ :=
  s * Real.smoothTransition (s / η) * (1 - Real.smoothTransition ((s - 1) / η)) +
    Real.smoothTransition ((s - 1) / η)

lemma contDiff_close2ClampSmooth (η : ℝ) : ContDiff ℝ ∞ (close2ClampSmooth η) := by
  unfold close2ClampSmooth
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s / η)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.div_const η)
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s - 1) / η)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η)
  exact ((contDiff_id.mul h1).mul (contDiff_const.sub h2)).add h2

lemma close2ClampSmooth_eq_zero {η s : ℝ} (hη : 0 < η) (hs : s ≤ 0) :
    close2ClampSmooth η s = 0 := by
  unfold close2ClampSmooth
  have h1 : Real.smoothTransition (s / η) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hη.le)
  have h2 : Real.smoothTransition ((s - 1) / η) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
  rw [h1, h2]; ring

lemma close2ClampSmooth_eq_one {η s : ℝ} (hη : 0 < η) (hs : 1 + η ≤ s) :
    close2ClampSmooth η s = 1 := by
  unfold close2ClampSmooth
  have h2 : Real.smoothTransition ((s - 1) / η) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith))
  rw [h2]; ring

lemma close2ClampSmooth_bounds {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) :
    0 ≤ close2ClampSmooth η s ∧ close2ClampSmooth η s ≤ 1 + η ∧
      |close2ClampSmooth η s - min 1 (max 0 s)| ≤ η := by
  unfold close2ClampSmooth
  set a := Real.smoothTransition (s / η)
  set b := Real.smoothTransition ((s - 1) / η)
  have ha0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have ha1 : a ≤ 1 := Real.smoothTransition.le_one _
  have hb0 : 0 ≤ b := Real.smoothTransition.nonneg _
  have hb1 : b ≤ 1 := Real.smoothTransition.le_one _
  by_cases hs0 : s ≤ 0
  · have ha : a = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs0 hη.le)
    have hb : b = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
    have hm : min (1 : ℝ) (max 0 s) = 0 := by rw [max_eq_left hs0, min_eq_right zero_le_one]
    rw [ha, hb, hm]; refine ⟨by norm_num, by linarith, by simp [hη.le]⟩
  · push Not at hs0
    by_cases hs1 : s ≤ η
    · have hb : b = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
      have hm : min (1 : ℝ) (max 0 s) = s := by
        rw [max_eq_right hs0.le, min_eq_right (by linarith)]
      rw [hb, hm]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [abs_le]; constructor <;> nlinarith
    · push Not at hs1
      have ha : a = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr hs1.le)
      by_cases hs2 : s ≤ 1
      · have hb : b = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
        have hm : min (1 : ℝ) (max 0 s) = s := by
          rw [max_eq_right hs0.le, min_eq_right hs2]
        rw [ha, hb, hm]
        refine ⟨by linarith, by linarith, ?_⟩
        rw [abs_le]; constructor <;> linarith
      · push Not at hs2
        have hm : min (1 : ℝ) (max 0 s) = 1 := by
          rw [max_eq_right hs0.le, min_eq_left hs2.le]
        by_cases hs3 : s ≤ 1 + η
        · rw [ha, hm]
          have hval : s * 1 * (1 - b) + b = 1 + (s - 1) * (1 - b) := by ring
          rw [hval]
          refine ⟨by nlinarith, by nlinarith, ?_⟩
          rw [abs_le]; constructor <;> nlinarith
        · push Not at hs3
          have hb : b = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith))
          rw [ha, hb, hm]
          refine ⟨by norm_num, by linarith, ?_⟩
          rw [abs_le]; constructor <;> linarith

/-- Smooth twisted height profile approximating `twistedHeightThin` within `25 * η`,
matching `3/2` identically near `0` and `-1` identically for `|t| ≥ 1/4 + η`. -/
def close2SmoothHeight (η t : ℝ) : ℝ :=
  3 / 2 - (5 / 2) * close2ClampSmooth η (8 * (Real.sqrt (t ^ 2 + η ^ 2) - 1 / 8))

lemma contDiff_close2SmoothHeight {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (close2SmoothHeight η) := by
  unfold close2SmoothHeight
  have hrad : ContDiff ℝ ∞ (fun t : ℝ => t ^ 2 + η ^ 2) := (contDiff_id.pow 2).add contDiff_const
  have hsqrt : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (t ^ 2 + η ^ 2)) :=
    hrad.sqrt fun t => by positivity
  exact contDiff_const.sub (contDiff_const.mul ((contDiff_close2ClampSmooth η).comp
    (contDiff_const.mul (hsqrt.sub contDiff_const))))

lemma close2SmoothHeight_eq_three_halves {η t : ℝ} (hη : 0 < η) (ht : |t| ≤ 1 / 8 - η) :
    close2SmoothHeight η t = 3 / 2 := by
  unfold close2SmoothHeight
  have hsq : t ^ 2 + η ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    nlinarith [abs_nonneg t]
  have hle : Real.sqrt (t ^ 2 + η ^ 2) ≤ 1 / 8 :=
    (Real.sqrt_le_left (by norm_num)).mpr hsq
  rw [close2ClampSmooth_eq_zero hη (by linarith)]
  ring

lemma close2SmoothHeight_zero {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 16) :
    close2SmoothHeight η 0 = 3 / 2 :=
  close2SmoothHeight_eq_three_halves hη (by rw [abs_zero]; linarith)

lemma close2SmoothHeight_eq_neg_one {η t : ℝ} (hη : 0 < η) (ht : 1 / 4 + η ≤ |t|) :
    close2SmoothHeight η t = -1 := by
  unfold close2SmoothHeight
  have hge : 1 / 4 + η ≤ Real.sqrt (t ^ 2 + η ^ 2) := by
    have h1 : |t| ≤ Real.sqrt (t ^ 2 + η ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    linarith
  rw [close2ClampSmooth_eq_one hη (by linarith)]
  ring

lemma close2SmoothHeight_bounds {η t : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    -1 - 3 * η ≤ close2SmoothHeight η t ∧ close2SmoothHeight η t ≤ 3 / 2 ∧
      |close2SmoothHeight η t - twistedHeightThin t| ≤ 25 * η := by
  obtain ⟨hc0, hc1, hcerr⟩ := close2ClampSmooth_bounds hη (by linarith : η ≤ 1 / 4)
    (s := 8 * (Real.sqrt (t ^ 2 + η ^ 2) - 1 / 8))
  have hsqrt_lo : |t| ≤ Real.sqrt (t ^ 2 + η ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  have hsqrt_hi : Real.sqrt (t ^ 2 + η ^ 2) ≤ |t| + η := by
    refine (Real.sqrt_le_left (by linarith [abs_nonneg t])).mpr ?_
    rw [← sq_abs t]; nlinarith [abs_nonneg t]
  set s₁ := 8 * (Real.sqrt (t ^ 2 + η ^ 2) - 1 / 8)
  set s₀ := 8 * (|t| - 1 / 8)
  have hs_diff : |s₁ - s₀| ≤ 8 * η := by
    rw [abs_le]; constructor <;> linarith
  have hmin_lip : |min (1 : ℝ) (max 0 s₁) - min 1 (max 0 s₀)| ≤ |s₁ - s₀| := by
    have h1 : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b => by
      rw [abs_le]; rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]; exact abs_le.mp le_rfl
      · rw [max_eq_right ha, max_eq_left hb.le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [max_eq_left ha.le, max_eq_right hb]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [max_eq_left ha.le, max_eq_left hb.le]; simp [abs_nonneg]
    have h2 : ∀ a b : ℝ, |min (1 : ℝ) a - min 1 b| ≤ |a - b| := fun a b => by
      rw [abs_le]; rcases le_or_gt 1 a with ha | ha <;> rcases le_or_gt 1 b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]; simp [abs_nonneg]
      · rw [min_eq_left ha, min_eq_right hb.le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [min_eq_right ha.le, min_eq_left hb]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
      · rw [min_eq_right ha.le, min_eq_right hb.le]; exact abs_le.mp le_rfl
    exact (h2 _ _).trans (h1 s₁ s₀)
  refine ⟨by unfold close2SmoothHeight; linarith, by unfold close2SmoothHeight; linarith, ?_⟩
  have hEq : close2SmoothHeight η t - twistedHeightThin t =
      -(5 / 2) * ((close2ClampSmooth η s₁ - min 1 (max 0 s₁)) +
        (min 1 (max 0 s₁) - min 1 (max 0 s₀))) := by
    unfold close2SmoothHeight twistedHeightThin; ring
  rw [hEq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  have htri := abs_add_le (close2ClampSmooth η s₁ - min 1 (max 0 s₁))
    (min 1 (max 0 s₁) - min 1 (max 0 s₀))
  linarith

/-- Fixed smooth height accuracy parameter `η_h > 0` chosen `< min (1/10000) (close2DeltaA / 10000)`. -/
def close2EtaH : ℝ := min (1 / 10000) (close2DeltaA / 10000)

lemma close2EtaH_pos : 0 < close2EtaH :=
  lt_min (by norm_num) (div_pos close2DeltaA_pos (by norm_num))

lemma close2EtaH_le_const : close2EtaH ≤ 1 / 10000 := min_le_left _ _

lemma close2EtaH_le_delta : close2EtaH ≤ close2DeltaA / 10000 := min_le_right _ _

end SmoothTwistedHeight

/-! ## Section 2: Monotone `C^∞` Cap/Floor & Global Radial Diffeomorphisms `close2RadV`, `close2RadU` -/

section SmoothRadialMaps

/-- Monotone `C^∞` upper cap: equals `s` on `s ≤ a`, constant `= (a + b) / 2` on `s ≥ b`,
with derivative `1 - Real.smoothTransition ((s - a) / (b - a)) ∈ [0, 1]` everywhere. -/
def close2CapS (a b s : ℝ) : ℝ :=
  a + ∫ t in a..s, (1 - Real.smoothTransition ((t - a) / (b - a)))

lemma hasDerivAt_close2CapS (a b s : ℝ) :
    HasDerivAt (close2CapS a b) (1 - Real.smoothTransition ((s - a) / (b - a))) s := by
  have hcont : Continuous (fun t : ℝ => 1 - Real.smoothTransition ((t - a) / (b - a))) :=
    continuous_const.sub ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
      ((continuous_id.sub continuous_const).div_const (b - a)))
  have h1 := (hasDerivAt_const s a).fun_add
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a s)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt)
  simpa [zero_add] using (show HasDerivAt (close2CapS a b) _ s from h1)

lemma contDiff_close2CapS (a b : ℝ) : ContDiff ℝ ∞ (close2CapS a b) := by
  have hd : ContDiff ℝ ∞ (deriv (close2CapS a b)) := by
    have hEq : deriv (close2CapS a b) = fun s => 1 - Real.smoothTransition ((s - a) / (b - a)) :=
      funext fun s => (hasDerivAt_close2CapS a b s).deriv
    rw [hEq]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (b - a)))
  exact contDiff_infty_iff_deriv.mpr ⟨fun s => (hasDerivAt_close2CapS a b s).differentiableAt, hd⟩

lemma deriv_close2CapS_nonneg (a b s : ℝ) : 0 ≤ deriv (close2CapS a b) s := by
  rw [(hasDerivAt_close2CapS a b s).deriv]
  linarith [Real.smoothTransition.le_one ((s - a) / (b - a))]

lemma monotone_close2CapS (a b : ℝ) : Monotone (close2CapS a b) :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_close2CapS a b s).differentiableAt)
    (deriv_close2CapS_nonneg a b)

lemma close2CapS_eq_self {a b s : ℝ} (hab : a < b) (hs : s ≤ a) :
    close2CapS a b s = s := by
  unfold close2CapS
  have hEq : Set.EqOn (fun t : ℝ => 1 - Real.smoothTransition ((t - a) / (b - a))) (fun _ => 1)
      (Set.uIcc a s) := by
    intro t ht
    rw [Set.uIcc_of_ge hs] at ht
    have h0 : Real.smoothTransition ((t - a) / (b - a)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith))
    simp [h0]
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

lemma close2_smoothTransition_symm_add (u : ℝ) :
    Real.smoothTransition u + Real.smoothTransition (1 - u) = 1 := by
  unfold Real.smoothTransition
  have hpos : 0 < expNegInvGlue u + expNegInvGlue (1 - u) :=
    Real.smoothTransition.pos_denom u
  have hsub : 1 - (1 - u) = u := by ring
  rw [hsub, add_comm (expNegInvGlue (1 - u)), ← add_div, div_self hpos.ne']

lemma close2CapS_eq_mid {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    close2CapS a b s = (a + b) / 2 := by
  have hcont : Continuous (fun t : ℝ => 1 - Real.smoothTransition ((t - a) / (b - a))) :=
    continuous_const.sub ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
      ((continuous_id.sub continuous_const).div_const (b - a)))
  unfold close2CapS
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b s)]
  have hzero : ∫ t in b..s, (1 - Real.smoothTransition ((t - a) / (b - a))) = 0 := by
    have hEq : Set.EqOn (fun t : ℝ => 1 - Real.smoothTransition ((t - a) / (b - a))) (fun _ => 0)
        (Set.uIcc b s) := by
      intro t ht
      rw [Set.uIcc_of_le hs] at ht
      have h1 : Real.smoothTransition ((t - a) / (b - a)) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith [ht.1]))
      simp [h1]
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]
  rw [hzero, add_zero]
  set Ival := ∫ t in a..b, (1 - Real.smoothTransition ((t - a) / (b - a)))
  have hsymm : ∫ t in a..b, (1 - Real.smoothTransition ((a + b - t - a) / (b - a))) = Ival := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun t => 1 - Real.smoothTransition ((t - a) / (b - a))) (a + b) (a := a) (b := b)
    have h1 : a + b - b = a := by ring
    have h2 : a + b - a = b := by ring
    simpa [h1, h2, Ival] using h
  have hsum : Ival + Ival = b - a := by
    conv_rhs => rw [show b - a = ∫ _ in a..b, (1 : ℝ) by simp]
    conv_lhs => arg 2; rw [← hsymm]
    have hcont2 : Continuous (fun t : ℝ => 1 - Real.smoothTransition ((a + b - t - a) / (b - a))) :=
      continuous_const.sub ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
        (((continuous_const.sub continuous_id).sub continuous_const).div_const (b - a)))
    rw [← intervalIntegral.integral_add (hcont.intervalIntegrable a b) (hcont2.intervalIntegrable a b)]
    have hpt : ∀ t : ℝ, (1 - Real.smoothTransition ((t - a) / (b - a))) +
        (1 - Real.smoothTransition ((a + b - t - a) / (b - a))) = 1 := fun t => by
      have h1 : (a + b - t - a) / (b - a) = 1 - (t - a) / (b - a) := by
        field_simp [(by linarith : b - a ≠ 0)]; ring
      rw [h1]
      linarith [close2_smoothTransition_symm_add ((t - a) / (b - a))]
    simp_rw [hpt]
  linarith

lemma close2CapS_le_mid {a b s : ℝ} (hab : a < b) :
    close2CapS a b s ≤ (a + b) / 2 := by
  rcases le_or_gt b s with hge | hlt
  · rw [close2CapS_eq_mid hab hge]
  · exact (monotone_close2CapS a b hlt.le).trans_eq (close2CapS_eq_mid hab le_rfl)

/-- Monotone `C^∞` lower floor: equals `s` on `s ≥ b`, constant `= (a + b) / 2` on `s ≤ a`,
with derivative `∈ [0, 1]` everywhere. -/
def close2FloorS (a b s : ℝ) : ℝ :=
  -close2CapS (-b) (-a) (-s)

lemma contDiff_close2FloorS (a b : ℝ) : ContDiff ℝ ∞ (close2FloorS a b) :=
  ((contDiff_close2CapS (-b) (-a)).comp contDiff_neg).neg

lemma hasDerivAt_close2FloorS (a b s : ℝ) :
    HasDerivAt (close2FloorS a b) (1 - Real.smoothTransition ((-s - (-b)) / (-a - (-b)))) s := by
  have h1 := ((hasDerivAt_close2CapS (-b) (-a) (-s)).comp s (hasDerivAt_neg s)).fun_neg
  simpa [mul_neg_one, neg_neg] using (show HasDerivAt (close2FloorS a b) _ s from h1)

lemma deriv_close2FloorS_nonneg (a b s : ℝ) : 0 ≤ deriv (close2FloorS a b) s := by
  rw [(hasDerivAt_close2FloorS a b s).deriv]
  linarith [Real.smoothTransition.le_one ((-s - -b) / (-a - -b))]

lemma monotone_close2FloorS (a b : ℝ) : Monotone (close2FloorS a b) := fun x y hxy => by
  unfold close2FloorS
  linarith [monotone_close2CapS (-b) (-a) (neg_le_neg hxy)]

lemma close2FloorS_eq_self {a b s : ℝ} (hab : a < b) (hs : b ≤ s) :
    close2FloorS a b s = s := by
  unfold close2FloorS
  rw [close2CapS_eq_self (by linarith) (by linarith), neg_neg]

lemma close2FloorS_ge_mid {a b s : ℝ} (hab : a < b) :
    (a + b) / 2 ≤ close2FloorS a b s := by
  unfold close2FloorS
  have h := close2CapS_le_mid (a := -b) (b := -a) (s := -s) (by linarith)
  linarith

/-- Generic `C^∞`, `Injective`, and `Bijective fderiv` lemmas for `z ↦ f(‖z‖²) • z` on `Euc 2`. -/
lemma contDiff_radialSq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Euc 2 => f (‖z‖ ^ 2) • z) := by
  have hnsq : ContDiff ℝ ∞ (fun z : Euc 2 => ‖z‖ ^ 2) := by
    have hEq : (fun z : Euc 2 => ‖z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact (hf.comp hnsq).smul contDiff_id

lemma radialSq_injective_of_pos_mono {f : ℝ → ℝ}
    (hf_pos : ∀ s, 0 ≤ s → 0 < f s)
    (hf_mono : MonotoneOn f (Set.Ici 0)) :
    Function.Injective (fun z : Euc 2 => f (‖z‖ ^ 2) • z) := by
  intro x y hEq
  dsimp only at hEq
  have hnx : ‖f (‖x‖ ^ 2) • x‖ = ‖x‖ * f (‖x‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf_pos _ (sq_nonneg _)), mul_comm]
  have hny : ‖f (‖y‖ ^ 2) • y‖ = ‖y‖ * f (‖y‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf_pos _ (sq_nonneg _)), mul_comm]
  have hnorm_eq : ‖x‖ * f (‖x‖ ^ 2) = ‖y‖ * f (‖y‖ ^ 2) := by
    rw [← hnx, ← hny, hEq]
  have hxy : ‖x‖ = ‖y‖ := by
    rcases lt_trichotomy ‖x‖ ‖y‖ with hlt | heq | hgt
    · have hle : f (‖x‖ ^ 2) ≤ f (‖y‖ ^ 2) :=
        hf_mono (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (sq_nonneg _)) (by nlinarith [norm_nonneg x])
      have hpos : 0 < f (‖y‖ ^ 2) := hf_pos _ (sq_nonneg _)
      have : ‖x‖ * f (‖x‖ ^ 2) < ‖y‖ * f (‖y‖ ^ 2) := by nlinarith [norm_nonneg x]
      exact absurd hnorm_eq (ne_of_lt this)
    · exact heq
    · have hle : f (‖y‖ ^ 2) ≤ f (‖x‖ ^ 2) :=
        hf_mono (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (sq_nonneg _)) (by nlinarith [norm_nonneg y])
      have hpos : 0 < f (‖x‖ ^ 2) := hf_pos _ (sq_nonneg _)
      have : ‖y‖ * f (‖y‖ ^ 2) < ‖x‖ * f (‖x‖ ^ 2) := by nlinarith [norm_nonneg y]
      exact absurd hnorm_eq.symm (ne_of_lt this)
  rw [hxy] at hEq
  exact smul_right_injective (Euc 2) (hf_pos _ (sq_nonneg _)).ne' hEq

lemma radialSq_bijective_fderiv_of_pos_deriv_nonneg {f : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f)
    (hf_pos : ∀ s, 0 ≤ s → 0 < f s)
    (hf_dnonneg : ∀ s, 0 ≤ s → 0 ≤ deriv f s) (z : Euc 2) :
    Function.Bijective (fderiv ℝ (fun w : Euc 2 => f (‖w‖ ^ 2) • w) z) := by
  have hnsq_fd : HasFDerivAt (fun w : Euc 2 => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    simpa [two_smul] using (hasFDerivAt_id z).norm_sq
  have hcomp := (hf_diff (‖z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z hnsq_fd
  have hmap : HasFDerivAt (fun w : Euc 2 => f (‖w‖ ^ 2) • w)
      ((deriv f (‖z‖ ^ 2) • (2 : ℝ) • innerSL ℝ z).smulRight z +
        f (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2)) z := by
    have hm : HasFDerivAt (fun w : Euc 2 => f (‖w‖ ^ 2) • w)
        (f (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2) +
          (deriv f (‖z‖ ^ 2) • (2 : ℝ) • innerSL ℝ z).smulRight z) z :=
      hcomp.smul (hasFDerivAt_id z)
    rwa [add_comm] at hm
  rw [hmap.fderiv]
  have hker : ∀ v : Euc 2,
      (((deriv f (‖z‖ ^ 2) • (2 : ℝ) • innerSL ℝ z).smulRight z +
        f (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2)) v = 0) → v = 0 := by
    intro v hv
    have hv' : (2 * deriv f (‖z‖ ^ 2) * @inner ℝ (Euc 2) _ z v) • z + f (‖z‖ ^ 2) • v = 0 := by
      simpa [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hv
    have hinner := congrArg (fun w : Euc 2 => @inner ℝ (Euc 2) _ z w) hv'
    simp only [inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq] at hinner
    have hfactor : (f (‖z‖ ^ 2) + 2 * deriv f (‖z‖ ^ 2) * ‖z‖ ^ 2) * @inner ℝ (Euc 2) _ z v = 0 := by
      linarith
    have hpos : 0 < f (‖z‖ ^ 2) + 2 * deriv f (‖z‖ ^ 2) * ‖z‖ ^ 2 := by
      have h1 := hf_pos _ (sq_nonneg ‖z‖)
      have h2 := hf_dnonneg _ (sq_nonneg ‖z‖)
      nlinarith [sq_nonneg ‖z‖]
    have hzv : @inner ℝ (Euc 2) _ z v = 0 := (mul_eq_zero.mp hfactor).resolve_left hpos.ne'
    rw [hzv, mul_zero, zero_smul, zero_add] at hv'
    exact (smul_eq_zero.mp hv').resolve_left (hf_pos _ (sq_nonneg _)).ne'
  have hinj : Function.Injective
      ((deriv f (‖z‖ ^ 2) • (2 : ℝ) • innerSL ℝ z).smulRight z +
        f (‖z‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2)) := by
    intro v₁ v₂ hEq
    exact sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smooth radial multiplier for `v_h ↦ v_raw`: matches `(1 - √(‖v‖² + η²))⁻¹` on `‖v‖ ≤ 4/5`,
stays in `[1, 10]` on all of `ℝ`, with `f_v' ≥ 0` everywhere. -/
def close2RadVFactor (η s : ℝ) : ℝ :=
  (1 - Real.sqrt (close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) + η ^ 2))⁻¹

lemma close2RadVFactor_inner_bounds {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) :
    5 / 8 * η ^ 2 ≤ close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) + η ^ 2 ∧
    Real.sqrt (close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) + η ^ 2) ≤ 9 / 10 := by
  have hfl_ge : -(3 / 8) * η ^ 2 ≤ close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s := by
    have := close2FloorS_ge_mid (a := -(η ^ 2 / 2)) (b := -(η ^ 2 / 4)) (s := s) (by nlinarith)
    linarith
  have hcap_ge : -(3 / 8) * η ^ 2 ≤
      close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) := by
    have h1 := monotone_close2CapS (17 / 25) (21 / 25) hfl_ge
    rwa [close2CapS_eq_self (by norm_num) (by nlinarith : -(3 / 8) * η ^ 2 ≤ 17 / 25)] at h1
  have hcap_le : close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) ≤ 19 / 25 := by
    have := close2CapS_le_mid (a := 17 / 25) (b := 21 / 25)
      (s := close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) (by norm_num)
    linarith
  refine ⟨by linarith, (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)⟩

lemma contDiff_close2RadVFactor {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) :
    ContDiff ℝ ∞ (close2RadVFactor η) := by
  unfold close2RadVFactor
  have hinner : ContDiff ℝ ∞ (fun s : ℝ =>
      close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) + η ^ 2) :=
    ((contDiff_close2CapS _ _).comp (contDiff_close2FloorS _ _)).add contDiff_const
  have hsqrt : ContDiff ℝ ∞ (fun s : ℝ =>
      Real.sqrt (close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) + η ^ 2)) :=
    hinner.sqrt fun s => by linarith [(close2RadVFactor_inner_bounds hη hη1 (s := s)).1, sq_pos_of_pos hη]
  exact (contDiff_const.sub hsqrt).inv fun s => by
    linarith [(close2RadVFactor_inner_bounds hη hη1 (s := s)).2]

lemma close2RadVFactor_pos_le {η s : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) :
    1 ≤ close2RadVFactor η s ∧ close2RadVFactor η s ≤ 10 := by
  set rsq := Real.sqrt (close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) s) + η ^ 2)
  have hle : rsq ≤ 9 / 10 := (close2RadVFactor_inner_bounds hη hη1 (s := s)).2
  have hnn : 0 ≤ rsq := Real.sqrt_nonneg _
  change 1 ≤ (1 - rsq)⁻¹ ∧ (1 - rsq)⁻¹ ≤ 10
  constructor
  · exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  · rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

lemma monotone_close2RadVFactor {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) :
    Monotone (close2RadVFactor η) := by
  intro x y hxy
  set rx := Real.sqrt (close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) x) + η ^ 2)
  set ry := Real.sqrt (close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) y) + η ^ 2)
  have hinner : close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) x) + η ^ 2 ≤
      close2CapS (17 / 25) (21 / 25) (close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) y) + η ^ 2 := by
    linarith [monotone_close2CapS (17 / 25) (21 / 25) (monotone_close2FloorS (-(η ^ 2 / 2)) (-(η ^ 2 / 4)) hxy)]
  have hsq : rx ≤ ry := Real.sqrt_le_sqrt hinner
  have hry : ry ≤ 9 / 10 := (close2RadVFactor_inner_bounds hη hη1 (s := y)).2
  change (1 - rx)⁻¹ ≤ (1 - ry)⁻¹
  exact (inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith)

lemma deriv_close2RadVFactor_nonneg {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (s : ℝ) :
    0 ≤ deriv (close2RadVFactor η) s :=
  (monotone_close2RadVFactor hη hη1).deriv_nonneg

lemma close2RadVFactor_eq_exact {η s : ℝ} (hη : 0 < η) (hs0 : 0 ≤ s) (hs1 : s ≤ 17 / 25) :
    close2RadVFactor η s = (1 - Real.sqrt (s + η ^ 2))⁻¹ := by
  unfold close2RadVFactor
  rw [close2FloorS_eq_self (by nlinarith) (by nlinarith : -(η ^ 2 / 4) ≤ s),
    close2CapS_eq_self (by norm_num) hs1]

/-- Global `C^∞` radial map `v_h ↦ v_raw` on `Euc 2`. -/
def close2RadV (η : ℝ) (v : Euc 2) : Euc 2 :=
  close2RadVFactor η (‖v‖ ^ 2) • v

lemma contDiff_close2RadV {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) :
    ContDiff ℝ ∞ (close2RadV η) :=
  contDiff_radialSq (contDiff_close2RadVFactor hη hη1)

lemma injective_close2RadV {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) :
    Function.Injective (close2RadV η) :=
  radialSq_injective_of_pos_mono
    (fun s _ => lt_of_lt_of_le zero_lt_one (close2RadVFactor_pos_le hη hη1).1)
    ((monotone_close2RadVFactor hη hη1).monotoneOn _)

lemma bijective_fderiv_close2RadV {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100) (v : Euc 2) :
    Function.Bijective (fderiv ℝ (close2RadV η) v) :=
  radialSq_bijective_fderiv_of_pos_deriv_nonneg
    ((contDiff_close2RadVFactor hη hη1).differentiable (by simp))
    (fun s _ => lt_of_lt_of_le zero_lt_one (close2RadVFactor_pos_le hη hη1).1)
    (fun s _ => deriv_close2RadVFactor_nonneg hη hη1 s) v

lemma close2RadV_coord_eq_zero_iff {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (v : Euc 2) (i : Fin 2) :
    close2RadV η v i = 0 ↔ v i = 0 := by
  change close2RadVFactor η (‖v‖ ^ 2) * v i = 0 ↔ v i = 0
  exact mul_eq_zero.trans (or_iff_right (lt_of_lt_of_le zero_lt_one (close2RadVFactor_pos_le hη hη1).1).ne')

lemma close2RadV_approx {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    {v : Euc 2} (hv : ‖v‖ ≤ 4 / 5) :
    ‖close2RadV η v - (1 - ‖v‖)⁻¹ • v‖ ≤ 30 * η := by
  have hs : ‖v‖ ^ 2 ≤ 17 / 25 := by nlinarith [norm_nonneg v]
  rw [close2RadV, close2RadVFactor_eq_exact hη (sq_nonneg _) hs, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have h1 : ‖v‖ ≤ Real.sqrt (‖v‖ ^ 2 + η ^ 2) :=
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ Real.sqrt (‖v‖ ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  have h2 : Real.sqrt (‖v‖ ^ 2 + η ^ 2) ≤ ‖v‖ + η :=
    (Real.sqrt_le_left (by linarith [norm_nonneg v])).mpr (by nlinarith [norm_nonneg v])
  have hd1 : 0 < 1 - ‖v‖ := by linarith
  have hd2 : 19 / 100 ≤ 1 - Real.sqrt (‖v‖ ^ 2 + η ^ 2) := by linarith
  have hdiff : (1 - Real.sqrt (‖v‖ ^ 2 + η ^ 2))⁻¹ - (1 - ‖v‖)⁻¹ =
      (Real.sqrt (‖v‖ ^ 2 + η ^ 2) - ‖v‖) / ((1 - Real.sqrt (‖v‖ ^ 2 + η ^ 2)) * (1 - ‖v‖)) := by
    field_simp [hd1.ne', (by linarith : 1 - Real.sqrt (‖v‖ ^ 2 + η ^ 2) ≠ 0)]; ring
  rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) (mul_nonneg (by linarith) hd1.le))]
  have hden : 19 / 500 ≤ (1 - Real.sqrt (‖v‖ ^ 2 + η ^ 2)) * (1 - ‖v‖) := by nlinarith
  have hfrac : (Real.sqrt (‖v‖ ^ 2 + η ^ 2) - ‖v‖) /
      ((1 - Real.sqrt (‖v‖ ^ 2 + η ^ 2)) * (1 - ‖v‖)) ≤ η / (19 / 500) := by
    exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by nlinarith)
  nlinarith [norm_nonneg v]

/-- Upper threshold `b_u` for `close2CapS` so that `close2RadU` equals `(1/8)(1 - ‖u‖)⁻¹ • u`
on `3/16 ≤ ‖u‖² ≤ (57/58)²` and equals `10 • u` on `‖u‖² ≥ b_u` (in particular at `‖u‖ ≥ 1`). -/
def close2RadUA : ℝ := (57 / 58 : ℝ) ^ 2
def close2RadUB : ℝ := 2 * (79 / 80 : ℝ) ^ 2 - (57 / 58 : ℝ) ^ 2

lemma close2RadU_ab_bounds :
    (3 / 16 : ℝ) < close2RadUA ∧ close2RadUA < close2RadUB ∧ close2RadUB < 1 ∧
      (close2RadUA + close2RadUB) / 2 = (79 / 80 : ℝ) ^ 2 := by
  unfold close2RadUA close2RadUB; constructor <;> [norm_num; constructor <;> [norm_num; constructor <;> norm_num]]

/-- Smooth radial multiplier for `u_h ↦ y`: equals `(1/8)(1 - √s)⁻¹` on `s ∈ [3/16, (57/58)²]`,
equals `10` on `s ≥ close2RadUB` (including `s ≥ 1`), strictly in `[1/6, 10]` with `deriv ≥ 0`. -/
def close2RadUFactor (s : ℝ) : ℝ :=
  (1 / 8) * (1 - Real.sqrt (close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s)))⁻¹

lemma close2RadUFactor_inner_bounds (s : ℝ) :
    (1 / 8 : ℝ) ≤ close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s) ∧
    close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s) ≤ (79 / 80 : ℝ) ^ 2 := by
  have hab := close2RadU_ab_bounds
  have hfl : (1 / 8 : ℝ) ≤ close2FloorS (1 / 16) (3 / 16) s := by
    have := close2FloorS_ge_mid (a := 1 / 16) (b := 3 / 16) (s := s) (by norm_num); linarith
  have hlo : (1 / 8 : ℝ) ≤ close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s) := by
    have h1 := monotone_close2CapS close2RadUA close2RadUB hfl
    rwa [close2CapS_eq_self hab.2.1 (by linarith : (1 / 8 : ℝ) ≤ close2RadUA)] at h1
  have hhi : close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s) ≤ (79 / 80 : ℝ) ^ 2 := by
    rw [← hab.2.2.2]; exact close2CapS_le_mid hab.2.1
  exact ⟨hlo, hhi⟩

lemma contDiff_close2RadUFactor : ContDiff ℝ ∞ close2RadUFactor := by
  unfold close2RadUFactor
  have hinner : ContDiff ℝ ∞ (fun s : ℝ =>
      close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s)) :=
    (contDiff_close2CapS _ _).comp (contDiff_close2FloorS _ _)
  have hsqrt : ContDiff ℝ ∞ (fun s : ℝ =>
      Real.sqrt (close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s))) :=
    hinner.sqrt fun s => by linarith [(close2RadUFactor_inner_bounds s).1]
  refine contDiff_const.mul ((contDiff_const.sub hsqrt).inv fun s => ?_)
  have hle : Real.sqrt (close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s)) ≤ 79 / 80 :=
    (Real.sqrt_le_left (by norm_num)).mpr (close2RadUFactor_inner_bounds s).2
  linarith

lemma close2RadUFactor_pos_le (s : ℝ) :
    1 / 8 ≤ close2RadUFactor s ∧ close2RadUFactor s ≤ 10 := by
  set rsq := Real.sqrt (close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) s))
  have hsq_le : rsq ≤ 79 / 80 := (Real.sqrt_le_left (by norm_num)).mpr (close2RadUFactor_inner_bounds s).2
  have hsq_nn : 0 ≤ rsq := Real.sqrt_nonneg _
  change 1 / 8 ≤ (1 / 8) * (1 - rsq)⁻¹ ∧ (1 / 8) * (1 - rsq)⁻¹ ≤ 10
  constructor
  · have : 1 ≤ (1 - rsq)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
    linarith
  · have : (1 - rsq)⁻¹ ≤ 80 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith

lemma monotone_close2RadUFactor : Monotone close2RadUFactor := by
  intro x y hxy
  set rx := Real.sqrt (close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) x))
  set ry := Real.sqrt (close2CapS close2RadUA close2RadUB (close2FloorS (1 / 16) (3 / 16) y))
  have hsq : rx ≤ ry := Real.sqrt_le_sqrt
    (monotone_close2CapS close2RadUA close2RadUB (monotone_close2FloorS (1 / 16) (3 / 16) hxy))
  have hle_y : ry ≤ 79 / 80 := (Real.sqrt_le_left (by norm_num)).mpr (close2RadUFactor_inner_bounds y).2
  have hinv : (1 - rx)⁻¹ ≤ (1 - ry)⁻¹ := (inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith)
  change (1 / 8) * (1 - rx)⁻¹ ≤ (1 / 8) * (1 - ry)⁻¹
  linarith

lemma deriv_close2RadUFactor_nonneg (s : ℝ) : 0 ≤ deriv close2RadUFactor s :=
  monotone_close2RadUFactor.deriv_nonneg

lemma close2RadUFactor_eq_exact {s : ℝ} (hs0 : 3 / 16 ≤ s) (hs1 : s ≤ close2RadUA) :
    close2RadUFactor s = (1 / 8) * (1 - Real.sqrt s)⁻¹ := by
  unfold close2RadUFactor
  rw [close2FloorS_eq_self (by norm_num) hs0, close2CapS_eq_self close2RadU_ab_bounds.2.1 hs1]

lemma close2RadUFactor_eq_ten {s : ℝ} (hs : close2RadUB ≤ s) :
    close2RadUFactor s = 10 := by
  have hab := close2RadU_ab_bounds
  unfold close2RadUFactor
  rw [close2FloorS_eq_self (by norm_num) (by linarith), close2CapS_eq_mid hab.2.1 hs, hab.2.2.2,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 79 / 80)]
  norm_num

/-- Global `C^∞` radial map `u_h ↦ y` on `Euc 2`. -/
def close2RadU (u : Euc 2) : Euc 2 :=
  close2RadUFactor (‖u‖ ^ 2) • u

lemma contDiff_close2RadU : ContDiff ℝ ∞ close2RadU :=
  contDiff_radialSq contDiff_close2RadUFactor

lemma injective_close2RadU : Function.Injective close2RadU :=
  radialSq_injective_of_pos_mono
    (fun s _ => lt_of_lt_of_le (by norm_num) (close2RadUFactor_pos_le s).1)
    (monotone_close2RadUFactor.monotoneOn _)

lemma bijective_fderiv_close2RadU (u : Euc 2) :
    Function.Bijective (fderiv ℝ close2RadU u) :=
  radialSq_bijective_fderiv_of_pos_deriv_nonneg
    (contDiff_close2RadUFactor.differentiable (by simp))
    (fun s _ => lt_of_lt_of_le (by norm_num) (close2RadUFactor_pos_le s).1)
    (fun s _ => deriv_close2RadUFactor_nonneg s) u

lemma norm_close2RadU_eq (u : Euc 2) :
    ‖close2RadU u‖ = ‖u‖ * close2RadUFactor (‖u‖ ^ 2) := by
  unfold close2RadU
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (lt_of_lt_of_le (by norm_num) (close2RadUFactor_pos_le _).1), mul_comm]

lemma close2RadU_eq_exact {u : Euc 2} (hlo : 3 / 16 ≤ ‖u‖ ^ 2) (hhi : ‖u‖ ^ 2 ≤ close2RadUA) :
    close2RadU u = ((1 / 8 : ℝ) * (1 - ‖u‖)⁻¹) • u := by
  unfold close2RadU
  rw [close2RadUFactor_eq_exact hlo hhi, Real.sqrt_sq (norm_nonneg u)]

lemma norm_close2RadU_half {u : Euc 2} (hu : ‖u‖ = 1 / 2) :
    ‖close2RadU u‖ = 1 / 8 := by
  rw [norm_close2RadU_eq, close2RadUFactor_eq_exact (by rw [hu]; norm_num)
    (by rw [hu]; unfold close2RadUA; norm_num), Real.sqrt_sq (norm_nonneg u), hu]
  norm_num

lemma close2RadU_eq_ten {u : Euc 2} (hu : 1 ≤ ‖u‖) :
    close2RadU u = (10 : ℝ) • u := by
  unfold close2RadU
  have hsq : close2RadUB ≤ ‖u‖ ^ 2 := by
    have := close2RadU_ab_bounds.2.2.1; nlinarith
  rw [close2RadUFactor_eq_ten hsq]

lemma norm_close2RadU_le_iff_half {u : Euc 2} :
    ‖close2RadU u‖ ≤ 1 / 8 ↔ ‖u‖ ≤ 1 / 2 := by
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hmono : close2RadUFactor ((1 / 2 : ℝ) ^ 2) ≤ close2RadUFactor (‖u‖ ^ 2) :=
      monotone_close2RadUFactor (by nlinarith)
    have hf_half : close2RadUFactor ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by
      rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [norm_close2RadU_eq] at hle
    nlinarith
  · intro hle
    have hmono : close2RadUFactor (‖u‖ ^ 2) ≤ close2RadUFactor ((1 / 2 : ℝ) ^ 2) :=
      monotone_close2RadUFactor (by nlinarith [norm_nonneg u])
    have hf_half : close2RadUFactor ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by
      rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [norm_close2RadU_eq]
    nlinarith [norm_nonneg u, (close2RadUFactor_pos_le (‖u‖ ^ 2)).1]

lemma norm_close2RadU_ge_iff_half {u : Euc 2} :
    1 / 8 ≤ ‖close2RadU u‖ ↔ 1 / 2 ≤ ‖u‖ := by
  constructor
  · intro hge
    by_contra hlt
    push Not at hlt
    have hmono : close2RadUFactor (‖u‖ ^ 2) ≤ close2RadUFactor ((1 / 2 : ℝ) ^ 2) :=
      monotone_close2RadUFactor (by nlinarith [norm_nonneg u])
    have hf_half : close2RadUFactor ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by
      rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [norm_close2RadU_eq] at hge
    nlinarith [norm_nonneg u, (close2RadUFactor_pos_le (‖u‖ ^ 2)).1]
  · intro hge
    have hmono : close2RadUFactor ((1 / 2 : ℝ) ^ 2) ≤ close2RadUFactor (‖u‖ ^ 2) :=
      monotone_close2RadUFactor (by nlinarith)
    have hf_half : close2RadUFactor ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by
      rw [close2RadUFactor_eq_exact (by norm_num) (by unfold close2RadUA; norm_num),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [norm_close2RadU_eq]; nlinarith

lemma norm_close2RadU_le_iff_one {u : Euc 2} :
    ‖close2RadU u‖ ≤ 10 ↔ ‖u‖ ≤ 1 := by
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    rw [close2RadU_eq_ten hgt.le, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 10)] at hle
    linarith
  · intro hle
    rw [norm_close2RadU_eq]
    have := (close2RadUFactor_pos_le (‖u‖ ^ 2)).2
    nlinarith [norm_nonneg u]

lemma norm_close2RadU_quarter_ge {u : Euc 2} (hu : 3 / 16 ≤ ‖u‖) :
    (3 / 128 : ℝ) ≤ ‖close2RadU u‖ := by
  rw [norm_close2RadU_eq]
  have := (close2RadUFactor_pos_le (‖u‖ ^ 2)).1
  nlinarith

end SmoothRadialMaps

/-! ## Section 3: Global `C^∞` Straightening `close2Straighten` (`Φ₁`) -/

section GlobalStraightening

/-- Reference model sheet A' height at `x₀ = 0`: `g(0, w₁) = 2 * smoothTransition (1 - w₁²) - 3/2`. -/
def close2G0 (w₁ : ℝ) : ℝ :=
  2 * Real.smoothTransition (1 - w₁ ^ 2) - 3 / 2

lemma contDiff_close2G0 : ContDiff ℝ ∞ close2G0 :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2)))).sub
    contDiff_const

lemma close2G0_bounds (w₁ : ℝ) : -3 / 2 ≤ close2G0 w₁ ∧ close2G0 w₁ ≤ 1 / 2 := by
  unfold close2G0
  have h0 := Real.smoothTransition.nonneg (1 - w₁ ^ 2)
  have h1 := Real.smoothTransition.le_one (1 - w₁ ^ 2)
  constructor <;> linarith

/-- Height of `modelSheetA'` in `(x₀, y₁, y₂)` coordinates: `g_η(x₀, y₁) = 2 * st(1 - x₀² - y₁²) - h_η(x₀)`. -/
def close2G (η x₀ y₁ : ℝ) : ℝ :=
  2 * Real.smoothTransition (1 - (x₀ ^ 2 + y₁ ^ 2)) - close2SmoothHeight η x₀

lemma contDiff_close2G {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => close2G η p.1 p.2) := by
  unfold close2G
  have hst : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition (1 - (p.1 ^ 2 + p.2 ^ 2))) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
  exact (contDiff_const.mul hst).sub ((contDiff_close2SmoothHeight hη).comp contDiff_fst)

lemma close2G_zero {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 16) (y₁ : ℝ) :
    close2G η 0 y₁ = close2G0 y₁ := by
  unfold close2G close2G0
  rw [close2SmoothHeight_zero hη hη8]; ring_nf

/-- Smooth lower fence `L(y₁)`: equals `+1/5` on `y₁² ≤ 1/25` and `-4` on `y₁² ≥ 1/20`. -/
def close2FenceL (y₁ : ℝ) : ℝ :=
  (1 / 5) * Real.smoothTransition (100 * (1 / 20 - y₁ ^ 2)) -
    4 * (1 - Real.smoothTransition (100 * (1 / 20 - y₁ ^ 2)))

lemma contDiff_close2FenceL : ContDiff ℝ ∞ close2FenceL := by
  unfold close2FenceL
  have hχ : ContDiff ℝ ∞ (fun y₁ : ℝ => Real.smoothTransition (100 * (1 / 20 - y₁ ^ 2))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))
  exact (contDiff_const.mul hχ).sub (contDiff_const.mul (contDiff_const.sub hχ))

lemma close2FenceL_eq_fifth {y₁ : ℝ} (hy : y₁ ^ 2 ≤ 1 / 25) :
    close2FenceL y₁ = 1 / 5 := by
  unfold close2FenceL
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

lemma close2FenceL_eq_neg_four {y₁ : ℝ} (hy : 1 / 20 ≤ y₁ ^ 2) :
    close2FenceL y₁ = -4 := by
  unfold close2FenceL
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

lemma close2FenceL_bounds (y₁ : ℝ) : -4 ≤ close2FenceL y₁ ∧ close2FenceL y₁ ≤ 1 / 5 := by
  unfold close2FenceL
  have h0 := Real.smoothTransition.nonneg (100 * (1 / 20 - y₁ ^ 2))
  have h1 := Real.smoothTransition.le_one (100 * (1 / 20 - y₁ ^ 2))
  constructor <;> linarith

attribute [irreducible] close2FenceL

/-- Elementary lower bound: `Real.smoothTransition u ≥ 9 / 10` for `u ≥ 4 / 5`. -/
lemma smoothTransition_ge_nine_tenths {u : ℝ} (hu : 4 / 5 ≤ u) :
    (9 / 10 : ℝ) ≤ Real.smoothTransition u := by
  rcases le_or_gt 1 u with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le h1]; norm_num
  · have h0 : 0 < u := by linarith
    have h1u : 0 < 1 - u := by linarith
    unfold Real.smoothTransition
    simp only [expNegInvGlue, not_le.mpr h0, not_le.mpr h1u, ↓reduceIte]
    have hpos : 0 < Real.exp (-u⁻¹) + Real.exp (-(1 - u)⁻¹) := by positivity
    rw [le_div_iff₀ hpos]
    -- Need `9 * exp(-(1 - u)⁻¹) ≤ exp(-u⁻¹)`, i.e. `9 ≤ exp((1 - u)⁻¹ - u⁻¹)`:
    have hdiff : (3 : ℝ) ≤ (1 - u)⁻¹ - u⁻¹ := by
      have h1' : (5 : ℝ) ≤ (1 - u)⁻¹ := (le_inv_comm₀ (by norm_num) h1u).mpr (by linarith)
      have h2' : u⁻¹ ≤ 5 / 4 := (inv_le_comm₀ h0 (by norm_num)).mpr (by linarith)
      linarith
    have hexp9 : (9 : ℝ) ≤ Real.exp ((1 - u)⁻¹ - u⁻¹) := by
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have h3 : (9 : ℝ) ≤ Real.exp 3 := by
        have h3eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h3eq]
        exact (by norm_num : (9 : ℝ) ≤ (5 / 2 : ℝ) ^ 3).trans (pow_le_pow_left₀ (by norm_num) he1 3)
      exact h3.trans (Real.exp_le_exp.mpr hdiff)
    have hmul := mul_le_mul_of_nonneg_right hexp9 (Real.exp_pos (-(1 - u)⁻¹)).le
    rw [← Real.exp_add, show (1 - u)⁻¹ - u⁻¹ + -(1 - u)⁻¹ = -u⁻¹ by ring] at hmul
    linarith

lemma close2G_in_fence {η x₀ y₁ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000) :
    close2FenceL y₁ + 1 / 10 ≤ close2G η x₀ y₁ ∧ close2G η x₀ y₁ ≤ 4 - 1 / 2 := by
  obtain ⟨hlo, hhi, _⟩ := close2SmoothHeight_bounds hη (by linarith) (t := x₀)
  constructor
  · by_cases hy : 1 / 20 ≤ y₁ ^ 2
    · rw [close2FenceL_eq_neg_four hy]
      unfold close2G
      linarith [Real.smoothTransition.nonneg (1 - (x₀ ^ 2 + y₁ ^ 2))]
    · push Not at hy
      have hL : close2FenceL y₁ ≤ 1 / 5 := (close2FenceL_bounds y₁).2
      by_cases hx : 1 / 4 + η ≤ |x₀|
      · unfold close2G
        rw [close2SmoothHeight_eq_neg_one hη hx]
        linarith [Real.smoothTransition.nonneg (1 - (x₀ ^ 2 + y₁ ^ 2))]
      · push Not at hx
        have hx2 : x₀ ^ 2 ≤ (1 / 4 + 1 / 1000 : ℝ) ^ 2 := by
          rw [← sq_abs x₀]; nlinarith [abs_nonneg x₀]
        have hu : (4 / 5 : ℝ) ≤ 1 - (x₀ ^ 2 + y₁ ^ 2) := by nlinarith
        have hst := smoothTransition_ge_nine_tenths hu
        unfold close2G
        linarith
  · unfold close2G
    linarith [Real.smoothTransition.le_one (1 - (x₀ ^ 2 + y₁ ^ 2))]

/-- Smooth bump `φ_shift(u) = st(100 u) * st(100 (1 - u))` supported in `(0, 1)` and `= 1` on `[1/100, 99/100]`. -/
def close2ShiftBump (u : ℝ) : ℝ :=
  Real.smoothTransition (100 * u) * Real.smoothTransition (100 * (1 - u))

lemma contDiff_close2ShiftBump : ContDiff ℝ ∞ close2ShiftBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma close2ShiftBump_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : close2ShiftBump u = 0 := by
  unfold close2ShiftBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma close2ShiftBump_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : close2ShiftBump u = 0 := by
  unfold close2ShiftBump
  rw [Real.smoothTransition.zero_of_nonpos (x := 100 * (1 - u)) (by linarith), mul_zero]

lemma close2ShiftBump_eq_one {u : ℝ} (h1 : 1 / 100 ≤ u) (h2 : u ≤ 99 / 100) :
    close2ShiftBump u = 1 := by
  unfold close2ShiftBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Uniform upper bound `|deriv Real.smoothTransition t| ≤ 10` for all `t : ℝ`. -/
lemma abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ 10 := by
  by_cases h0 : t ≤ 0
  · rcases lt_or_eq_of_le h0 with hlt | rfl
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
        Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs =>
          Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]; norm_num
    · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0
      have hd_left : HasDerivWithinAt Real.smoothTransition 0 (Set.Iio 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iio 0) (0 : ℝ)).congr (fun s hs => ?_)
          (Real.smoothTransition.zero_of_nonpos le_rfl)
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      have hEq : deriv Real.smoothTransition 0 = 0 :=
        ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Iio 0)).derivWithin
          (uniqueDiffWithinAt_Iio 0)).symm.trans (hd_left.derivWithin (uniqueDiffWithinAt_Iio 0))
      rw [hEq]; norm_num
  · push Not at h0
    by_cases h1 : 1 ≤ t
    · rcases lt_or_eq_of_le h1 with hgt | rfl
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
          Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s hs =>
            Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]; norm_num
      · have hdiff := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 1
        have hd_right : HasDerivWithinAt Real.smoothTransition 0 (Set.Ioi 1) 1 := by
          refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ioi 1) (1 : ℝ)).congr (fun s hs => ?_)
            (Real.smoothTransition.one_of_one_le le_rfl)
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        have hEq : deriv Real.smoothTransition 1 = 0 :=
          ((hdiff.hasDerivAt.hasDerivWithinAt (s := Set.Ioi 1)).derivWithin
            (uniqueDiffWithinAt_Ioi 1)).symm.trans (hd_right.derivWithin (uniqueDiffWithinAt_Ioi 1))
        rw [hEq]; norm_num
    · push Not at h1
      set a := Real.exp (-t⁻¹)
      set b := Real.exp (-(1 - t)⁻¹)
      have ha : 0 < a := Real.exp_pos _
      have hb : 0 < b := Real.exp_pos _
      have hev : Real.smoothTransition =ᶠ[𝓝 t]
          fun s => Real.exp (-s⁻¹) / (Real.exp (-s⁻¹) + Real.exp (-(1 - s)⁻¹)) := by
        refine Filter.mem_of_superset ((isOpen_Ioo.mem_nhds ⟨h0, h1⟩)) fun s hs => ?_
        change Real.smoothTransition s = _
        unfold Real.smoothTransition
        have hs1 : 0 < 1 - s := by linarith [hs.2]
        simp only [expNegInvGlue, not_le.mpr hs.1, not_le.mpr hs1, ↓reduceIte]
      have hda : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (a * t⁻¹ ^ 2) t := by
        have hinv : HasDerivAt (fun s : ℝ => -s⁻¹) (t⁻¹ ^ 2) t := by
          simpa using (hasDerivAt_inv h0.ne').fun_neg
        exact (Real.hasDerivAt_exp (-t⁻¹)).comp t hinv
      have hdb : HasDerivAt (fun s : ℝ => Real.exp (-(1 - s)⁻¹)) (-(b * (1 - t)⁻¹ ^ 2)) t := by
        have h1m : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        have hinv : HasDerivAt (fun s : ℝ => -(1 - s)⁻¹) (-(1 - t)⁻¹ ^ 2) t := by
          have h := (hasDerivAt_inv (by linarith : 1 - t ≠ 0)).comp t h1m
          have h' : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
            rw [show (1 - t)⁻¹ ^ 2 = -((1 - t) ^ 2)⁻¹ * -1 by field_simp [(by linarith : 1 - t ≠ 0)]]
            exact h
          simpa using h'.fun_neg
        rw [show -(b * (1 - t)⁻¹ ^ 2) = Real.exp (-(1 - t)⁻¹) * -(1 - t)⁻¹ ^ 2 by dsimp only [b]; ring]
        exact (Real.hasDerivAt_exp (-(1 - t)⁻¹)).comp t hinv
      have hdq := hda.fun_div (hda.fun_add hdb) (by positivity : a + b ≠ 0)
      have hd_eq : deriv Real.smoothTransition t =
          (a * b / (a + b) ^ 2) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2) := by
        rw [hev.deriv_eq, hdq.deriv]
        dsimp only [a, b]
        field_simp [(by positivity : Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹) ≠ 0)]
        ring
      rw [hd_eq, abs_of_nonneg (by positivity)]
      have hkey : ∀ u : ℝ, 2 ≤ u → u ^ 2 * Real.exp (2 - u) ≤ 4 := fun u hu => by
        have hx : 0 ≤ u - 2 := by linarith
        have hexp : 1 + (u - 2) + (u - 2) ^ 2 / 2 ≤ Real.exp (u - 2) := by
          have := Real.sum_le_exp_of_nonneg hx 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hpoly : u ^ 2 ≤ 4 * (1 + (u - 2) + (u - 2) ^ 2 / 2) := by nlinarith
        have hle : u ^ 2 ≤ 4 * Real.exp (u - 2) := hpoly.trans (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (2 - u)).le
        rw [mul_assoc, ← Real.exp_add, show u - 2 + (2 - u) = 0 by ring, Real.exp_zero, mul_one] at hmul
        exact hmul
      rcases le_or_gt t (1 / 2) with ht | ht
      · have hu2 : (2 : ℝ) ≤ t⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) h0).mpr (by linarith)
        have h1t : (1 - t)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith : 0 < 1 - t) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
        have h1t_sq : (1 - t)⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_pos.mpr (by linarith : 0 < 1 - t)]
        have hab_quarter : a * b / (a + b) ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (a - b)]
        have hab_ratio : a * b / (a + b) ^ 2 ≤ a / b := by
          rw [div_le_div_iff₀ (by positivity) hb]; nlinarith [sq_nonneg a]
        have ha_div_b : a / b ≤ Real.exp (2 - t⁻¹) := by
          dsimp only [a, b]; rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith)
        have hterm1 : (a * b / (a + b) ^ 2) * t⁻¹ ^ 2 ≤ 4 := by
          calc (a * b / (a + b) ^ 2) * t⁻¹ ^ 2
              ≤ (a / b) * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hab_ratio (sq_nonneg _)
            _ ≤ Real.exp (2 - t⁻¹) * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_right ha_div_b (sq_nonneg _)
            _ = t⁻¹ ^ 2 * Real.exp (2 - t⁻¹) := mul_comm _ _
            _ ≤ 4 := hkey t⁻¹ hu2
        have hterm2 : (a * b / (a + b) ^ 2) * (1 - t)⁻¹ ^ 2 ≤ 1 := by
          calc (a * b / (a + b) ^ 2) * (1 - t)⁻¹ ^ 2
              ≤ (1 / 4) * 4 := mul_le_mul hab_quarter h1t_sq (sq_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        linarith
      · have h1t_pos : 0 < 1 - t := by linarith
        have hu2 : (2 : ℝ) ≤ (1 - t)⁻¹ := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) h1t_pos).mpr (by linarith)
        have ht_le : t⁻¹ ≤ 2 := (inv_le_comm₀ h0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
        have ht_sq : t⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_pos.mpr h0]
        have hab_quarter : a * b / (a + b) ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (a - b)]
        have hab_ratio : a * b / (a + b) ^ 2 ≤ b / a := by
          rw [div_le_div_iff₀ (by positivity) ha]; nlinarith [sq_nonneg b]
        have hb_div_a : b / a ≤ Real.exp (2 - (1 - t)⁻¹) := by
          dsimp only [a, b]; rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith)
        have hterm1 : (a * b / (a + b) ^ 2) * t⁻¹ ^ 2 ≤ 1 := by
          calc (a * b / (a + b) ^ 2) * t⁻¹ ^ 2
              ≤ (1 / 4) * 4 := mul_le_mul hab_quarter ht_sq (sq_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        have hterm2 : (a * b / (a + b) ^ 2) * (1 - t)⁻¹ ^ 2 ≤ 4 := by
          calc (a * b / (a + b) ^ 2) * (1 - t)⁻¹ ^ 2
              ≤ (b / a) * (1 - t)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hab_ratio (sq_nonneg _)
            _ ≤ Real.exp (2 - (1 - t)⁻¹) * (1 - t)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hb_div_a (sq_nonneg _)
            _ = (1 - t)⁻¹ ^ 2 * Real.exp (2 - (1 - t)⁻¹) := mul_comm _ _
            _ ≤ 4 := hkey (1 - t)⁻¹ hu2
        linarith

lemma abs_deriv_close2ShiftBump_le (u : ℝ) :
    |deriv close2ShiftBump u| ≤ 2000 := by
  have hd1 : HasDerivAt (fun s : ℝ => Real.smoothTransition (100 * s))
      (deriv Real.smoothTransition (100 * u) * 100) u := by
    have hdiff := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (100 * u)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => 100 * s) 100 u := by
      simpa using (hasDerivAt_id u).const_mul 100
    exact hdiff.comp u hlin
  have hd2 : HasDerivAt (fun s : ℝ => Real.smoothTransition (100 * (1 - s)))
      (deriv Real.smoothTransition (100 * (1 - u)) * (-100)) u := by
    have hdiff := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (100 * (1 - u))).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => 100 * (1 - s)) (-100) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).const_mul 100
    exact hdiff.comp u hlin
  have hd := hd1.fun_mul hd2
  rw [show deriv close2ShiftBump u = _ from hd.deriv]
  have h1 := abs_deriv_smoothTransition_le (100 * u)
  have h2 := abs_deriv_smoothTransition_le (100 * (1 - u))
  have hb1 : |Real.smoothTransition (100 * u)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hb2 : |Real.smoothTransition (100 * (1 - u))| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hterm1 : |deriv Real.smoothTransition (100 * u)| * 100 * |Real.smoothTransition (100 * (1 - u))| ≤ 1000 := by
    nlinarith [abs_nonneg (deriv Real.smoothTransition (100 * u)),
      abs_nonneg (Real.smoothTransition (100 * (1 - u)))]
  have hterm2 : |Real.smoothTransition (100 * u)| * (|deriv Real.smoothTransition (100 * (1 - u))| * 100) ≤ 1000 := by
    nlinarith [abs_nonneg (deriv Real.smoothTransition (100 * (1 - u))),
      abs_nonneg (Real.smoothTransition (100 * u))]
  calc |deriv Real.smoothTransition (100 * u) * 100 * Real.smoothTransition (100 * (1 - u)) +
        Real.smoothTransition (100 * u) * (deriv Real.smoothTransition (100 * (1 - u)) * -100)|
      ≤ |deriv Real.smoothTransition (100 * u) * 100 * Real.smoothTransition (100 * (1 - u))| +
        |Real.smoothTransition (100 * u) * (deriv Real.smoothTransition (100 * (1 - u)) * -100)| := abs_add_le _ _
    _ = |deriv Real.smoothTransition (100 * u)| * 100 * |Real.smoothTransition (100 * (1 - u))| +
        |Real.smoothTransition (100 * u)| * (|deriv Real.smoothTransition (100 * (1 - u))| * 100) := by
          simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    _ ≤ 2000 := by linarith

/-- One elementary shift step `S_c(u) = u + c * close2ShiftBump u`. -/
def close2ShiftStep (c u : ℝ) : ℝ :=
  u + c * close2ShiftBump u

lemma contDiff_close2ShiftStep : ContDiff ℝ ∞ (fun p : ℝ × ℝ => close2ShiftStep p.1 p.2) :=
  contDiff_snd.add (contDiff_fst.mul (contDiff_close2ShiftBump.comp contDiff_snd))

lemma deriv_close2ShiftStep_pos {c : ℝ} (hc : |c| ≤ 1 / 4000) (u : ℝ) :
    1 / 2 ≤ deriv (close2ShiftStep c) u := by
  have hd : HasDerivAt (close2ShiftStep c) (1 + c * deriv close2ShiftBump u) u := by
    have hdiff := (contDiff_close2ShiftBump.differentiable (by simp) u).hasDerivAt
    exact (hasDerivAt_id u).add (hdiff.const_mul c)
  rw [hd.deriv]
  have h1 := abs_deriv_close2ShiftBump_le u
  have hprod : |c * deriv close2ShiftBump u| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |c| * |deriv close2ShiftBump u| ≤ (1 / 4000) * 2000 :=
          mul_le_mul hc h1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  linarith [(abs_le.mp hprod).1]

lemma strictMono_close2ShiftStep {c : ℝ} (hc : |c| ≤ 1 / 4000) :
    StrictMono (close2ShiftStep c) :=
  strictMono_of_deriv_pos fun u => lt_of_lt_of_le (by norm_num) (deriv_close2ShiftStep_pos hc u)

/-- `N`-fold iterate of `close2ShiftStep c` (`N = 4000` suffices since `|u_dst - u_src| < 1` gives `|c| ≤ 1/4000`). -/
def close2ShiftIter : ℕ → ℝ → ℝ → ℝ
  | 0, _, u => u
  | n + 1, c, u => close2ShiftStep c (close2ShiftIter n c u)

lemma contDiff_close2ShiftIter (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => close2ShiftIter n p.1 p.2) := by
  induction n with
  | zero => exact contDiff_snd
  | succ k ih => exact contDiff_close2ShiftStep.comp (contDiff_fst.prodMk ih)

lemma deriv_close2ShiftIter_pos (n : ℕ) {c : ℝ} (hc : |c| ≤ 1 / 4000) (u : ℝ) :
    (1 / 2 : ℝ) ^ n ≤ deriv (close2ShiftIter n c) u := by
  induction n with
  | zero => simp [close2ShiftIter]
  | succ k ih =>
    have hdiff_k : DifferentiableAt ℝ (close2ShiftIter k c) u :=
      ((contDiff_close2ShiftIter k).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) u
    have hdiff_s : DifferentiableAt ℝ (close2ShiftStep c) (close2ShiftIter k c u) :=
      (contDiff_close2ShiftStep.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have hcomp := hdiff_s.hasDerivAt.comp u hdiff_k.hasDerivAt
    have hd : deriv (close2ShiftIter (k + 1) c) u =
        deriv (close2ShiftStep c) (close2ShiftIter k c u) * deriv (close2ShiftIter k c) u :=
      hcomp.deriv
    rw [hd, pow_succ']
    exact mul_le_mul (deriv_close2ShiftStep_pos hc _) ih (by positivity) (by linarith [deriv_close2ShiftStep_pos hc (close2ShiftIter k c u)])

lemma strictMono_close2ShiftIter (n : ℕ) {c : ℝ} (hc : |c| ≤ 1 / 4000) :
    StrictMono (close2ShiftIter n c) :=
  strictMono_of_deriv_pos fun u => lt_of_lt_of_le (by positivity) (deriv_close2ShiftIter_pos n hc u)

lemma close2ShiftIter_eq_self_of_nonpos (n : ℕ) (c : ℝ) {u : ℝ} (hu : u ≤ 0) :
    close2ShiftIter n c u = u := by
  induction n with
  | zero => rfl
  | succ k ih => simp [close2ShiftIter, ih, close2ShiftStep, close2ShiftBump_zero_of_nonpos hu]

lemma close2ShiftIter_eq_self_of_one_le (n : ℕ) (c : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    close2ShiftIter n c u = u := by
  induction n with
  | zero => rfl
  | succ k ih => simp [close2ShiftIter, ih, close2ShiftStep, close2ShiftBump_zero_of_one_le hu]

lemma close2ShiftIter_eq_self_of_c_zero (n : ℕ) (u : ℝ) :
    close2ShiftIter n 0 u = u := by
  induction n with
  | zero => rfl
  | succ k ih => simp [close2ShiftIter, ih, close2ShiftStep]

lemma close2ShiftIter_add_of_mem_interior (n : ℕ) (c u : ℝ)
    (h1 : 1 / 100 ≤ u) (h2 : u ≤ 99 / 100)
    (h3 : 1 / 100 ≤ u + n * c) (h4 : u + n * c ≤ 99 / 100) :
    close2ShiftIter n c u = u + n * c := by
  induction n with
  | zero => simp [close2ShiftIter]
  | succ k ih =>
    have hk_lo : 1 / 100 ≤ u + k * c := by
      have hkn : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
      rcases le_or_gt 0 c with hc | hc
      · nlinarith
      · have : u + ((k + 1 : ℕ) : ℝ) * c ≤ u + (k : ℝ) * c := by push_cast; nlinarith
        linarith
    have hk_hi : u + k * c ≤ 99 / 100 := by
      rcases le_or_gt 0 c with hc | hc
      · have : u + (k : ℝ) * c ≤ u + ((k + 1 : ℕ) : ℝ) * c := by push_cast; nlinarith
        linarith
      · nlinarith
    rw [close2ShiftIter, ih hk_lo hk_hi, close2ShiftStep, close2ShiftBump_eq_one hk_lo hk_hi]
    push_cast; ring

attribute [irreducible] close2ShiftIter

/-- Step parameter `c(η, x₀, y₁)` for the 4000-step vertical straightening map `Φ₁`. -/
def close2StraightenStep (η x₀ y₁ : ℝ) : ℝ :=
  Real.smoothTransition (64 - y₁ ^ 2) *
    ((close2G0 y₁ - close2G η x₀ y₁) / (4 - close2FenceL y₁)) / 4000

lemma contDiff_close2StraightenStep {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => close2StraightenStep η p.1 p.2) := by
  unfold close2StraightenStep
  have hχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition (64 - p.2 ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_snd.pow 2))
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ => close2G0 p.2 - close2G η p.1 p.2) :=
    (contDiff_close2G0.comp contDiff_snd).sub (contDiff_close2G hη)
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 4 - close2FenceL p.2) :=
    contDiff_const.sub (contDiff_close2FenceL.comp contDiff_snd)
  have hden_ne : ∀ p : ℝ × ℝ, 4 - close2FenceL p.2 ≠ 0 := fun p => by
    linarith [(close2FenceL_bounds p.2).2]
  exact ((hχ.mul (hnum.div hden hden_ne)).div_const 4000)

lemma abs_close2StraightenStep_le {η x₀ y₁ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000) :
    |close2StraightenStep η x₀ y₁| ≤ 1 / 4000 := by
  unfold close2StraightenStep
  obtain ⟨hGlo, hGhi⟩ := close2G_in_fence hη hη1 (x₀ := x₀) (y₁ := y₁)
  obtain ⟨hG0lo, hG0hi⟩ := close2G_in_fence hη hη1 (x₀ := 0) (y₁ := y₁)
  rw [close2G_zero hη (by linarith)] at hG0lo hG0hi
  have hden_pos : 0 < 4 - close2FenceL y₁ := by linarith [(close2FenceL_bounds y₁).2]
  have hdiff : |close2G0 y₁ - close2G η x₀ y₁| ≤ 4 - close2FenceL y₁ := by
    rw [abs_le]; constructor <;> linarith
  have hfrac : |(close2G0 y₁ - close2G η x₀ y₁) / (4 - close2FenceL y₁)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]; exact hdiff
  have hχ0 := Real.smoothTransition.nonneg (64 - y₁ ^ 2)
  have hχ1 := Real.smoothTransition.le_one (64 - y₁ ^ 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4000), abs_mul, abs_of_nonneg hχ0]
  have hmul : Real.smoothTransition (64 - y₁ ^ 2) *
      |(close2G0 y₁ - close2G η x₀ y₁) / (4 - close2FenceL y₁)| ≤ 1 := by
    nlinarith [abs_nonneg ((close2G0 y₁ - close2G η x₀ y₁) / (4 - close2FenceL y₁))]
  linarith

attribute [irreducible] close2StraightenStep

/-- Fixed iteration count `4000` kept irreducible so Lean never unfolds 4000 steps in `whnf`. -/
irreducible_def close2ShiftN : ℕ := 4000

lemma close2ShiftN_cast : (close2ShiftN : ℝ) = 4000 := by rw [close2ShiftN_def]; norm_num

/-- Global `C^∞` straightening diffeomorphism `Φ₁ : Euc 4 → Euc 4` acting only on the `y₂`-coordinate:
sends `(x₀, y₁, y₂, x₃)` to `(x₀, y₁, w₂, x₃)` with `w₂ = g(0, y₁)` whenever `y₂ = g(x₀, y₁)` and `|y₁| ≤ 7`,
fixing `{x₀ = 0}`, `{‖(y₁, y₂)‖ ≤ 1/5}`, and `{‖(y₁, y₂)‖ ≥ 9}` identically. -/
def close2StraightenW2Gen (n : ℕ) (η x₀ y₁ y₂ : ℝ) : ℝ :=
  close2FenceL y₁ + (4 - close2FenceL y₁) *
    close2ShiftIter n (close2StraightenStep η x₀ y₁)
      ((y₂ - close2FenceL y₁) / (4 - close2FenceL y₁))

def close2StraightenW2 (η x₀ y₁ y₂ : ℝ) : ℝ :=
  close2StraightenW2Gen close2ShiftN η x₀ y₁ y₂

def close2Straighten (η : ℝ) (y : Euc4) : Euc4 :=
  mkEuc4 (y 0) (y 1) (close2StraightenW2 η (y 0) (y 1) (y 2)) (y 3)

private lemma contDiff_comp_fun {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => g (f x)) :=
  hg.comp hf

lemma contDiff_close2StraightenW2Gen_prod (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => close2StraightenW2Gen n η p.1 p.2.1 p.2.2) := by
  unfold close2StraightenW2Gen
  have hp0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := contDiff_fst
  have hp1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) := contDiff_comp_fun contDiff_fst contDiff_snd
  have hp2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.2) := contDiff_comp_fun contDiff_snd contDiff_snd
  have hL : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => close2FenceL p.2.1) :=
    contDiff_comp_fun contDiff_close2FenceL hp1
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 4 - close2FenceL p.2.1) :=
    contDiff_const.sub hL
  have hden_ne : ∀ p : ℝ × ℝ × ℝ, 4 - close2FenceL p.2.1 ≠ 0 := fun p => by
    linarith [(close2FenceL_bounds p.2.1).2]
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.2.2 - close2FenceL p.2.1) / (4 - close2FenceL p.2.1)) :=
    (hp2.sub hL).div hden hden_ne
  have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => close2StraightenStep η p.1 p.2.1) :=
    contDiff_comp_fun (contDiff_close2StraightenStep hη) (hp0.prodMk hp1)
  have hiter : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      close2ShiftIter n (close2StraightenStep η p.1 p.2.1)
        ((p.2.2 - close2FenceL p.2.1) / (4 - close2FenceL p.2.1))) :=
    contDiff_comp_fun (contDiff_close2ShiftIter n) (hc.prodMk hu)
  exact hL.add (hden.mul hiter)

attribute [irreducible] close2StraightenW2Gen

lemma contDiff_close2StraightenW2Gen (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun y : Euc4 => close2StraightenW2Gen n η (y 0) (y 1) (y 2)) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : Euc4 => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_comp_fun (contDiff_close2StraightenW2Gen_prod n hη) ((hp 0).prodMk ((hp 1).prodMk (hp 2)))

lemma contDiff_close2StraightenW2 {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun y : Euc4 => close2StraightenW2 η (y 0) (y 1) (y 2)) :=
  contDiff_close2StraightenW2Gen close2ShiftN hη

lemma contDiff_close2Straighten {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (close2Straighten η) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun y : Euc4 => y i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_mkEuc4 (hp 0) (hp 1) (contDiff_close2StraightenW2 hη) (hp 3)

lemma injective_close2Straighten {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000) :
    Function.Injective (close2Straighten η) := by
  intro y z hEq
  have h0 : y 0 = z 0 := by simpa [close2Straighten] using congrArg (fun p : Euc4 => p 0) hEq
  have h1 : y 1 = z 1 := by simpa [close2Straighten] using congrArg (fun p : Euc4 => p 1) hEq
  have h3 : y 3 = z 3 := by simpa [close2Straighten] using congrArg (fun p : Euc4 => p 3) hEq
  have h2 : close2StraightenW2 η (z 0) (z 1) (y 2) = close2StraightenW2 η (z 0) (z 1) (z 2) := by
    have h := congrArg (fun p : Euc4 => p 2) hEq
    simpa [close2Straighten, h0, h1] using h
  have hden_pos : 0 < 4 - close2FenceL (z 1) := by linarith [(close2FenceL_bounds (z 1)).2]
  have hiter_eq : close2ShiftIter close2ShiftN (close2StraightenStep η (z 0) (z 1))
      ((y 2 - close2FenceL (z 1)) / (4 - close2FenceL (z 1))) =
      close2ShiftIter close2ShiftN (close2StraightenStep η (z 0) (z 1))
      ((z 2 - close2FenceL (z 1)) / (4 - close2FenceL (z 1))) := by
    unfold close2StraightenW2 close2StraightenW2Gen at h2
    have hmul : (4 - close2FenceL (z 1)) *
        close2ShiftIter close2ShiftN (close2StraightenStep η (z 0) (z 1))
          ((y 2 - close2FenceL (z 1)) / (4 - close2FenceL (z 1))) =
        (4 - close2FenceL (z 1)) *
        close2ShiftIter close2ShiftN (close2StraightenStep η (z 0) (z 1))
          ((z 2 - close2FenceL (z 1)) / (4 - close2FenceL (z 1))) := by linarith
    exact mul_left_cancel₀ hden_pos.ne' hmul
  have hu_eq := (strictMono_close2ShiftIter close2ShiftN (abs_close2StraightenStep_le hη hη1)).injective hiter_eq
  have h2' : y 2 = z 2 := by
    have := div_left_inj' hden_pos.ne' |>.mp hu_eq
    linarith
  exact euc4_ext h0 h1 h2' h3

lemma bijective_fderiv_close2Straighten {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000) (y : Euc4) :
    Function.Bijective (fderiv ℝ (close2Straighten η) y) := by
  have hdiff := (contDiff_close2Straighten hη).differentiable (by simp) y
  have hker : ∀ v : Euc4, fderiv ℝ (close2Straighten η) y v = 0 → v = 0 := by
    intro v hv
    have hproj (i : Fin 4) (hi : i = 0 ∨ i = 1 ∨ i = 3) : v i = 0 := by
      have hEq : (fun z : Euc4 => close2Straighten η z i) = fun z => z i := by
        funext z; rcases hi with rfl | rfl | rfl <;> simp [close2Straighten]
      have hfd1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).comp y hdiff.hasFDerivAt
      have hfd2 : HasFDerivAt (fun z : Euc4 => close2Straighten η z i)
          (EuclideanSpace.proj (𝕜 := ℝ) i) y := by
        rw [hEq]; exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have hfeq := hfd1.unique hfd2
      have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) hfeq
      simpa [hv] using this.symm
    have hv0 : v 0 = 0 := hproj 0 (Or.inl rfl)
    have hv1 : v 1 = 0 := hproj 1 (Or.inr (Or.inl rfl))
    have hv3 : v 3 = 0 := hproj 3 (Or.inr (Or.inr rfl))
    have hv_eq : v = v 2 • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single, hv0, hv1, hv3]
    set L := close2FenceL (y 1)
    set c := close2StraightenStep η (y 0) (y 1)
    have hden_pos : 0 < 4 - L := by linarith [(close2FenceL_bounds (y 1)).2]
    have hline : HasDerivAt (fun t : ℝ => close2Straighten η (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2)
        (deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L))) 0 := by
      have hEq : (fun t : ℝ => close2Straighten η (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) =
          fun t => L + (4 - L) * close2ShiftIter close2ShiftN c ((y 2 - L) / (4 - L) + t / (4 - L)) := by
        funext t
        have h0' : (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 = y 0 := by simp [EuclideanSpace.single]
        have h1' : (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 1 = y 1 := by simp [EuclideanSpace.single]
        have h2' : (y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2 = y 2 + t := by simp [EuclideanSpace.single]
        change close2StraightenW2 η _ _ _ = _
        rw [h0', h1', h2']
        unfold close2StraightenW2 close2StraightenW2Gen
        have hdiv : (y 2 + t - L) / (4 - L) = (y 2 - L) / (4 - L) + t / (4 - L) := by ring
        rw [hdiv]
      rw [hEq]
      have hlin : HasDerivAt (fun t : ℝ => (y 2 - L) / (4 - L) + t / (4 - L)) (1 / (4 - L)) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) ((y 2 - L) / (4 - L))).fun_add
          ((hasDerivAt_id (0 : ℝ)).div_const (4 - L))
      have h0eq : (y 2 - L) / (4 - L) + (0 : ℝ) / (4 - L) = (y 2 - L) / (4 - L) := by ring
      have hd_it : HasDerivAt (close2ShiftIter close2ShiftN c)
          (deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)))
          ((y 2 - L) / (4 - L) + (0 : ℝ) / (4 - L)) := by
        rw [h0eq]
        exact (((contDiff_close2ShiftIter close2ShiftN).comp
          ((contDiff_const (c := c)).prodMk contDiff_id)).differentiable
          (by simp) ((y 2 - L) / (4 - L))).hasDerivAt
      have hcomp := hd_it.comp (0 : ℝ) hlin
      have hmul := (hasDerivAt_const (0 : ℝ) L).fun_add (hcomp.const_mul (4 - L))
      rw [show deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)) =
          0 + (4 - L) * (deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)) * (1 / (4 - L))) by
        field_simp [hden_pos.ne']; ring]
      exact hmul
    have hline_arg : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) (0 : ℝ) := by
      simpa using (hasDerivAt_const (0 : ℝ) y).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
    have h0_pt : y + (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = y := by simp
    have hfd_proj := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt).comp y hdiff.hasFDerivAt
    rw [← h0_pt] at hfd_proj
    have hcomp_fd := hfd_proj.comp_hasDerivAt (0 : ℝ) hline_arg
    rw [h0_pt] at hcomp_fd
    have hderiv_val : (fderiv ℝ (close2Straighten η) y (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2 =
        deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)) :=
      (hcomp_fd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).unique hline
    have hpos : 0 < deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)) :=
      lt_of_lt_of_le (by positivity) (deriv_close2ShiftIter_pos close2ShiftN (abs_close2StraightenStep_le hη hη1) _)
    have hv2_mul : v 2 * deriv (close2ShiftIter close2ShiftN c) ((y 2 - L) / (4 - L)) = 0 := by
      have h := congrArg (fun p : Euc4 => p 2) hv
      rw [hv_eq, map_smul] at h
      simpa [hderiv_val] using h
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hv2_mul).resolve_right hpos.ne'
    exact euc4_ext hv0 hv1 hv2 hv3
  have hinj : Function.Injective (fderiv ℝ (close2Straighten η) y) := fun v₁ v₂ hEq =>
    sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hEq, sub_self]))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma close2Straighten_eq_self_of_x0_zero {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 16)
    {y : Euc4} (hy0 : y 0 = 0) :
    close2Straighten η y = y := by
  have hc0 : close2StraightenStep η (y 0) (y 1) = 0 := by
    rw [hy0]; unfold close2StraightenStep; rw [close2G_zero hη hη8]; simp
  apply euc4_ext
  · simp [close2Straighten]
  · simp [close2Straighten]
  · change close2StraightenW2 η (y 0) (y 1) (y 2) = y 2
    simp only [close2StraightenW2, close2StraightenW2Gen, hc0, close2ShiftIter_eq_self_of_c_zero]
    have hden : 4 - close2FenceL (y 1) ≠ 0 := by linarith [(close2FenceL_bounds (y 1)).2]
    field_simp [hden]; ring
  · simp [close2Straighten]

lemma close2Straighten_eq_self_of_norm_le {η : ℝ} {y : Euc4}
    (hy : y 1 ^ 2 + y 2 ^ 2 ≤ (1 / 5 : ℝ) ^ 2) :
    close2Straighten η y = y := by
  have hy1 : y 1 ^ 2 ≤ 1 / 25 := by nlinarith [sq_nonneg (y 2)]
  have hy2 : y 2 ≤ 1 / 5 := by nlinarith [sq_nonneg (y 1)]
  have hL : close2FenceL (y 1) = 1 / 5 := close2FenceL_eq_fifth hy1
  have hu : (y 2 - close2FenceL (y 1)) / (4 - close2FenceL (y 1)) ≤ 0 := by
    rw [hL]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  apply euc4_ext
  · simp [close2Straighten]
  · simp [close2Straighten]
  · change close2StraightenW2 η (y 0) (y 1) (y 2) = y 2
    simp only [close2StraightenW2, close2StraightenW2Gen, close2ShiftIter_eq_self_of_nonpos _ _ hu]
    rw [hL]; ring
  · simp [close2Straighten]

lemma close2Straighten_eq_self_of_norm_ge {η : ℝ} {y : Euc4}
    (hy : (9 : ℝ) ^ 2 ≤ y 1 ^ 2 + y 2 ^ 2) :
    close2Straighten η y = y := by
  by_cases hy1 : (8 : ℝ) ^ 2 ≤ y 1 ^ 2
  · have hc0 : close2StraightenStep η (y 0) (y 1) = 0 := by
      unfold close2StraightenStep
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_div]
    apply euc4_ext
    · simp [close2Straighten]
    · simp [close2Straighten]
    · change close2StraightenW2 η (y 0) (y 1) (y 2) = y 2
      simp only [close2StraightenW2, close2StraightenW2Gen, hc0, close2ShiftIter_eq_self_of_c_zero]
      have hden : 4 - close2FenceL (y 1) ≠ 0 := by linarith [(close2FenceL_bounds (y 1)).2]
      field_simp [hden]; ring
    · simp [close2Straighten]
  · push Not at hy1
    have hy2sq : (4 : ℝ) ^ 2 < y 2 ^ 2 := by nlinarith
    have hden_pos : 0 < 4 - close2FenceL (y 1) := by linarith [(close2FenceL_bounds (y 1)).2]
    have hL_ge : -4 ≤ close2FenceL (y 1) := (close2FenceL_bounds (y 1)).1
    apply euc4_ext
    · simp [close2Straighten]
    · simp [close2Straighten]
    · change close2StraightenW2 η (y 0) (y 1) (y 2) = y 2
      unfold close2StraightenW2 close2StraightenW2Gen
      rcases le_or_gt 0 (y 2) with hpos | hneg
      · have hy2 : 4 ≤ y 2 := by nlinarith
        have hu : 1 ≤ (y 2 - close2FenceL (y 1)) / (4 - close2FenceL (y 1)) :=
          (one_le_div hden_pos).mpr (by linarith)
        rw [close2ShiftIter_eq_self_of_one_le _ _ hu]
        field_simp [hden_pos.ne']; ring
      · have hy2 : y 2 ≤ -4 := by nlinarith
        have hu : (y 2 - close2FenceL (y 1)) / (4 - close2FenceL (y 1)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
        rw [close2ShiftIter_eq_self_of_nonpos _ _ hu]
        field_simp [hden_pos.ne']; ring
    · simp [close2Straighten]

/-- Key straightening identity: for `|y₁| ≤ 7`, `close2Straighten η` maps `y₂ = close2G η x₀ y₁`
EXACTLY onto `w₂ = close2G0 y₁`! -/
lemma close2StraightenW2_straightens {η x₀ y₁ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000)
    (hy1 : y₁ ^ 2 ≤ 63) :
    close2StraightenW2 η x₀ y₁ (close2G η x₀ y₁) = close2G0 y₁ := by
  unfold close2StraightenW2 close2StraightenW2Gen
  set L := close2FenceL y₁
  have hL_ge : -4 ≤ L := (close2FenceL_bounds y₁).1
  have hL_le : L ≤ 1 / 5 := (close2FenceL_bounds y₁).2
  have hden_pos : 0 < 4 - L := by linarith
  have hden_le : 4 - L ≤ 8 := by linarith
  obtain ⟨hGlo, hGhi⟩ := close2G_in_fence hη hη1 (x₀ := x₀) (y₁ := y₁)
  obtain ⟨hG0lo, hG0hi⟩ := close2G_in_fence hη hη1 (x₀ := 0) (y₁ := y₁)
  rw [close2G_zero hη (by linarith)] at hG0lo hG0hi
  have hχ1 : Real.smoothTransition (64 - y₁ ^ 2) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hc_eq : (close2ShiftN : ℝ) * close2StraightenStep η x₀ y₁ = (close2G0 y₁ - close2G η x₀ y₁) / (4 - L) := by
    rw [close2ShiftN_cast]; unfold close2StraightenStep; rw [hχ1, one_mul]; ring
  set u₀ := (close2G η x₀ y₁ - L) / (4 - L)
  set u₁ := (close2G0 y₁ - L) / (4 - L)
  have hu_add : u₀ + (close2ShiftN : ℝ) * close2StraightenStep η x₀ y₁ = u₁ := by
    rw [hc_eq]; dsimp only [u₀, u₁]; field_simp [hden_pos.ne']; ring
  have hu0_lo : 1 / 100 ≤ u₀ := by
    dsimp only [u₀]; rw [le_div_iff₀ hden_pos]; linarith
  have hu0_hi : u₀ ≤ 99 / 100 := by
    dsimp only [u₀]; rw [div_le_iff₀ hden_pos]; linarith
  have hu1_lo : 1 / 100 ≤ u₁ := by
    dsimp only [u₁]; rw [le_div_iff₀ hden_pos]; linarith
  have hu1_hi : u₁ ≤ 99 / 100 := by
    dsimp only [u₁]; rw [div_le_iff₀ hden_pos]; linarith
  have hstep := close2ShiftIter_add_of_mem_interior close2ShiftN (close2StraightenStep η x₀ y₁) u₀
    hu0_lo hu0_hi (hu_add ▸ hu1_lo) (hu_add ▸ hu1_hi)
  dsimp only [u₀] at hstep
  rw [hstep, show (close2G η x₀ y₁ - L) / (4 - L) + (close2ShiftN : ℝ) * close2StraightenStep η x₀ y₁ = u₁ from hu_add]
  dsimp only [u₁]
  field_simp [hden_pos.ne']; ring

/-- Surjectivity of `close2Straighten η` on every annular shell `{r₁ ≤ ‖(y₁, y₂)‖ ≤ r₂}`
with `r₁ ≤ 1/5` and `9 ≤ r₂`! -/
lemma close2Straighten_maps_shell {η r₁ r₂ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000)
    (hr₁ : 0 ≤ r₁) (hr₁' : r₁ ≤ 1 / 5) (hr₂ : 9 ≤ r₂) (y : Euc4) :
    (r₁ ^ 2 ≤ close2Straighten η y 1 ^ 2 + close2Straighten η y 2 ^ 2 ∧
      close2Straighten η y 1 ^ 2 + close2Straighten η y 2 ^ 2 ≤ r₂ ^ 2) ↔
    (r₁ ^ 2 ≤ y 1 ^ 2 + y 2 ^ 2 ∧ y 1 ^ 2 + y 2 ^ 2 ≤ r₂ ^ 2) := by
  have hmono : ∀ a b : ℝ, a < b →
      close2StraightenW2 η (y 0) (y 1) a < close2StraightenW2 η (y 0) (y 1) b := fun a b hab => by
    unfold close2StraightenW2 close2StraightenW2Gen
    have hden_pos : 0 < 4 - close2FenceL (y 1) := by linarith [(close2FenceL_bounds (y 1)).2]
    have hlt : (a - close2FenceL (y 1)) / (4 - close2FenceL (y 1)) <
        (b - close2FenceL (y 1)) / (4 - close2FenceL (y 1)) :=
      div_lt_div_of_pos_right (by linarith) hden_pos
    have hsm := strictMono_close2ShiftIter close2ShiftN
      (abs_close2StraightenStep_le (x₀ := y 0) (y₁ := y 1) hη hη1) hlt
    nlinarith
  have hfix_lo : ∀ a : ℝ, y 1 ^ 2 + a ^ 2 ≤ (1 / 5 : ℝ) ^ 2 →
      close2StraightenW2 η (y 0) (y 1) a = a := fun a ha => by
    have h := congrArg (fun p : Euc4 => p 2)
      (close2Straighten_eq_self_of_norm_le (η := η) (y := mkEuc4 (y 0) (y 1) a (y 3)) (by simpa using ha))
    simpa [close2Straighten] using h
  have hfix_hi : ∀ a : ℝ, (9 : ℝ) ^ 2 ≤ y 1 ^ 2 + a ^ 2 →
      close2StraightenW2 η (y 0) (y 1) a = a := fun a ha => by
    have h := congrArg (fun p : Euc4 => p 2)
      (close2Straighten_eq_self_of_norm_ge (η := η) (y := mkEuc4 (y 0) (y 1) a (y 3)) (by simpa using ha))
    simpa [close2Straighten] using h
  have hiff_lo : r₁ ^ 2 ≤ y 1 ^ 2 + close2StraightenW2 η (y 0) (y 1) (y 2) ^ 2 ↔
      r₁ ^ 2 ≤ y 1 ^ 2 + y 2 ^ 2 := by
    by_cases h1 : r₁ ^ 2 ≤ y 1 ^ 2
    · exact iff_of_true (by nlinarith [sq_nonneg (close2StraightenW2 η (y 0) (y 1) (y 2))])
        (by nlinarith [sq_nonneg (y 2)])
    · push Not at h1
      set s := Real.sqrt (r₁ ^ 2 - y 1 ^ 2)
      have hs_sq : s ^ 2 = r₁ ^ 2 - y 1 ^ 2 := Real.sq_sqrt (by linarith)
      have hfs_pos : close2StraightenW2 η (y 0) (y 1) s = s := hfix_lo s (by nlinarith)
      have hfs_neg : close2StraightenW2 η (y 0) (y 1) (-s) = -s := hfix_lo (-s) (by nlinarith)
      have hiff_in : ∀ w : ℝ, r₁ ^ 2 ≤ y 1 ^ 2 + w ^ 2 ↔ (w ≤ -s ∨ s ≤ w) := fun w => by
        constructor
        · intro hw
          have : s ^ 2 ≤ w ^ 2 := by linarith
          rcases le_or_gt 0 w with h0 | h0
          · right; nlinarith [Real.sqrt_nonneg (r₁ ^ 2 - y 1 ^ 2)]
          · left; nlinarith [Real.sqrt_nonneg (r₁ ^ 2 - y 1 ^ 2)]
        · rintro (h | h) <;> nlinarith [Real.sqrt_nonneg (r₁ ^ 2 - y 1 ^ 2)]
      rw [hiff_in, hiff_in]
      have hmono_le : ∀ a b : ℝ, close2StraightenW2 η (y 0) (y 1) a ≤ close2StraightenW2 η (y 0) (y 1) b ↔ a ≤ b :=
        fun a b => ⟨fun h => by by_contra hgt; push Not at hgt; linarith [hmono b a hgt],
          fun h => by rcases lt_or_eq_of_le h with hlt | rfl; exact (hmono a b hlt).le; exact le_rfl⟩
      refine or_congr ?_ ?_
      · conv_lhs => rw [← hfs_neg]
        exact hmono_le _ _
      · conv_lhs => rw [← hfs_pos]
        exact hmono_le _ _
  have hiff_hi : y 1 ^ 2 + close2StraightenW2 η (y 0) (y 1) (y 2) ^ 2 ≤ r₂ ^ 2 ↔
      y 1 ^ 2 + y 2 ^ 2 ≤ r₂ ^ 2 := by
    by_cases h1 : r₂ ^ 2 < y 1 ^ 2
    · exact iff_of_false (by nlinarith [sq_nonneg (close2StraightenW2 η (y 0) (y 1) (y 2))])
        (by nlinarith [sq_nonneg (y 2)])
    · push Not at h1
      set s := Real.sqrt (r₂ ^ 2 - y 1 ^ 2)
      have hs_sq : s ^ 2 = r₂ ^ 2 - y 1 ^ 2 := Real.sq_sqrt (by linarith)
      have hfs_pos : close2StraightenW2 η (y 0) (y 1) s = s := hfix_hi s (by nlinarith)
      have hfs_neg : close2StraightenW2 η (y 0) (y 1) (-s) = -s := hfix_hi (-s) (by nlinarith)
      have hiff_in : ∀ w : ℝ, y 1 ^ 2 + w ^ 2 ≤ r₂ ^ 2 ↔ (-s ≤ w ∧ w ≤ s) := fun w => by
        constructor
        · intro hw
          have : w ^ 2 ≤ s ^ 2 := by linarith
          constructor <;> nlinarith [Real.sqrt_nonneg (r₂ ^ 2 - y 1 ^ 2)]
        · rintro ⟨hlo, hhi⟩; nlinarith [Real.sqrt_nonneg (r₂ ^ 2 - y 1 ^ 2)]
      rw [hiff_in, hiff_in]
      have hmono_le : ∀ a b : ℝ, close2StraightenW2 η (y 0) (y 1) a ≤ close2StraightenW2 η (y 0) (y 1) b ↔ a ≤ b :=
        fun a b => ⟨fun h => by by_contra hgt; push Not at hgt; linarith [hmono b a hgt],
          fun h => by rcases lt_or_eq_of_le h with hlt | rfl; exact (hmono a b hlt).le; exact le_rfl⟩
      refine and_congr ?_ ?_
      · conv_lhs => rw [← hfs_neg]
        exact hmono_le _ _
      · conv_lhs => rw [← hfs_pos]
        exact hmono_le _ _
  simpa [close2Straighten] using and_congr hiff_lo hiff_hi

lemma surjective_close2Straighten {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 1000) :
    Function.Surjective (close2Straighten η) := by
  intro z
  set f : ℝ → ℝ := fun a => close2StraightenW2 η (z 0) (z 1) a
  have hf_cont : Continuous f := by
    have hcomp := (contDiff_close2StraightenW2 hη).continuous.comp
      (show Continuous (fun a : ℝ => mkEuc4 (z 0) (z 1) a (z 3)) from by
        apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        exact continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_const;
          exact continuous_id; exact continuous_const])
    exact hcomp
  let M : ℝ := max 9 (|z 2| + 1)
  have hM_ge : (9 : ℝ) ≤ M := le_max_left _ _
  have hM_gt : |z 2| < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hf_neg : f (-M) = -M := by
    have h := congrArg (fun p : Euc4 => p 2)
      (close2Straighten_eq_self_of_norm_ge (η := η) (y := mkEuc4 (z 0) (z 1) (-M) (z 3))
        (by simp; nlinarith [sq_nonneg (z 1)]))
    simpa [f, close2Straighten] using h
  have hf_pos : f M = M := by
    have h := congrArg (fun p : Euc4 => p 2)
      (close2Straighten_eq_self_of_norm_ge (η := η) (y := mkEuc4 (z 0) (z 1) M (z 3))
        (by simp; nlinarith [sq_nonneg (z 1)]))
    simpa [f, close2Straighten] using h
  have hmem : z 2 ∈ Set.Icc (f (-M)) (f M) := by
    rw [hf_neg, hf_pos]
    exact ⟨by linarith [(abs_lt.mp hM_gt).1], by linarith [(abs_lt.mp hM_gt).2]⟩
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hf_cont.continuousOn hmem
  refine ⟨mkEuc4 (z 0) (z 1) a (z 3), ?_⟩
  apply euc4_ext <;> simp [close2Straighten, show close2StraightenW2 η (z 0) (z 1) a = z 2 from ha]

end GlobalStraightening

end Poincare4DModern.Core
