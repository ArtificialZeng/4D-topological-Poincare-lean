import A9XJoinSupport5
import JunctionBlend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric Topology Filter intervalIntegral MeasureTheory
open scoped ContDiff

namespace Poincare4D.A9Y
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open GlobalSelfPlumbing (normalRadius)
open ThreeStageSmoothAtlas (stD hasDerivAt_st stD_nonneg)
open A9X

/-! ### Derived R2 support -/

/-- Unified R2 bend support: the original `joinSupport` union the closed exterior `{‖z‖ ≥ r}`.
One closed definition for every tree, port, and kink sign; leaves the open child disk fixed. -/
def joinSupportR2 {Q : LevelTree} (a : PortIndex Q 1) : Set Plane :=
  joinSupport a ∪ {z : Plane | FiniteKinkPorts.outerRadius (childCount Q 1 a) ≤ ‖z‖}

theorem joinSupportR2_closed {Q : LevelTree} (a : PortIndex Q 1) : IsClosed (joinSupportR2 a) :=
  (joinSupport_closed a).union (isClosed_le continuous_const continuous_norm)

theorem joinSupport_subset_R2 {Q : LevelTree} (a : PortIndex Q 1) :
    joinSupport a ⊆ joinSupportR2 a := subset_union_left

theorem not_mem_joinSupportR2_norm_lt {Q : LevelTree} (a : PortIndex Q 1) {z : Plane}
    (hz : z ∉ joinSupportR2 a) : ‖z‖ < FiniteKinkPorts.outerRadius (childCount Q 1 a) :=
  lt_of_not_ge fun h => hz (Or.inr h)

/-! ### Angular arm cutoffs `χ₁, χ₂` -/

/-- Left-arm cutoff `χ₁`: `1` on `(-∞, 3/16]`, `0` on `[1/4, ∞)`, non-increasing. -/
def chi1 (τ : ℝ) : ℝ := 1 - Real.smoothTransition ((τ - 3 / 16) / (1 / 16))

/-- Right-arm cutoff `χ₂`: `0` on `(-∞, 1/4]`, `1` on `[5/16, ∞)`, non-decreasing. -/
def chi2 (τ : ℝ) : ℝ := Real.smoothTransition ((τ - 1 / 4) / (1 / 16))

theorem contDiff_chi1 : ContDiff ℝ ∞ chi1 := by
  unfold chi1
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem contDiff_chi2 : ContDiff ℝ ∞ chi2 := by
  unfold chi2
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem chi1_bounds (τ : ℝ) : 0 ≤ chi1 τ ∧ chi1 τ ≤ 1 := by
  unfold chi1
  exact ⟨by linarith [Real.smoothTransition.le_one ((τ - 3 / 16) / (1 / 16))],
    by linarith [Real.smoothTransition.nonneg ((τ - 3 / 16) / (1 / 16))]⟩

theorem chi2_bounds (τ : ℝ) : 0 ≤ chi2 τ ∧ chi2 τ ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem chi1_eq_one {τ : ℝ} (h : τ ≤ 3 / 16) : chi1 τ = 1 := by
  unfold chi1; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem chi1_eq_zero {τ : ℝ} (h : 1 / 4 ≤ τ) : chi1 τ = 0 := by
  unfold chi1; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem chi2_eq_zero {τ : ℝ} (h : τ ≤ 1 / 4) : chi2 τ = 0 := by
  unfold chi2; exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem chi2_eq_one {τ : ℝ} (h : 5 / 16 ≤ τ) : chi2 τ = 1 := by
  unfold chi2; exact Real.smoothTransition.one_of_one_le (by linarith)

theorem chi1_or_chi2_zero (τ : ℝ) : chi1 τ = 0 ∨ chi2 τ = 0 := by
  rcases le_total τ (1 / 4) with h | h
  · exact Or.inr (chi2_eq_zero h)
  · exact Or.inl (chi1_eq_zero h)

theorem hasDerivAt_chi1 (τ : ℝ) : HasDerivAt chi1 (-stD ((τ - 3 / 16) / (1 / 16)) * 16) τ := by
  have hlin : HasDerivAt (fun x : ℝ => (x - 3 / 16) / (1 / 16)) (16 : ℝ) τ :=
    (((hasDerivAt_id τ).sub_const (3 / 16)).div_const (1 / 16 : ℝ)).congr_deriv (by norm_num)
  unfold chi1
  exact (((hasDerivAt_st _).comp τ hlin).const_sub 1).congr_deriv (by ring)

theorem hasDerivAt_chi2 (τ : ℝ) : HasDerivAt chi2 (stD ((τ - 1 / 4) / (1 / 16)) * 16) τ := by
  have hlin : HasDerivAt (fun x : ℝ => (x - 1 / 4) / (1 / 16)) (16 : ℝ) τ :=
    (((hasDerivAt_id τ).sub_const (1 / 4)).div_const (1 / 16 : ℝ)).congr_deriv (by norm_num)
  unfold chi2; exact (hasDerivAt_st _).comp τ hlin

theorem deriv_chi1_nonpos (τ : ℝ) : deriv chi1 τ ≤ 0 := by
  rw [(hasDerivAt_chi1 τ).deriv]; linarith [stD_nonneg ((τ - 3 / 16) / (1 / 16))]

theorem deriv_chi2_nonneg (τ : ℝ) : 0 ≤ deriv chi2 τ := by
  rw [(hasDerivAt_chi2 τ).deriv]; linarith [stD_nonneg ((τ - 1 / 4) / (1 / 16))]

/-! ### Smooth radial depth profile `D(u)` -/

def profU3 (r D₀ : ℝ) : ℝ := r / (r + D₀)
def profU2 (r D₀ : ℝ) : ℝ := r / (r + 2 * D₀)

theorem profU_bounds {r D₀ : ℝ} (hr : 0 < r) (hD₀ : 0 < D₀) (hDr : D₀ ≤ r / 32) :
    (7 / 8 : ℝ) < profU2 r D₀ ∧ profU2 r D₀ < profU3 r D₀ ∧ profU3 r D₀ < 1 ∧
      (15 / 16 : ℝ) < profU2 r D₀ / profU3 r D₀ := by
  have h1 : 0 < r + D₀ := by linarith
  have h2 : 0 < r + 2 * D₀ := by linarith
  unfold profU2 profU3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) h2]; linarith
  · rw [div_lt_div_iff₀ h2 h1]; nlinarith
  · rw [div_lt_one h1]; linarith
  · rw [div_div_div_eq, mul_comm (r + 2 * D₀) r, mul_div_mul_left _ _ hr.ne',
      div_lt_div_iff₀ (by norm_num) h2]; linarith

def collarDepthIntegrand (r D₀ t : ℝ) : ℝ :=
  if t ≤ profU2 r D₀ / 2 then 0
  else (r / t ^ 2) * Real.smoothTransition ((t - profU2 r D₀) / (profU3 r D₀ - profU2 r D₀))

/-- Smooth depth profile `D(u)`: equals `r * (1/u - 1)` on `[u₃, 1]` and constant `D_max ∈ [D₀, 2D₀]` on `(-∞, u₂]`. -/
def collarDepthProf (r D₀ u : ℝ) : ℝ :=
  ∫ t in u..1, collarDepthIntegrand r D₀ t

theorem collarDepthProf_one (r D₀ : ℝ) : collarDepthProf r D₀ 1 = 0 := by
  unfold collarDepthProf; exact integral_same

theorem collarDepthIntegrand_nonneg {r : ℝ} (hr : 0 < r) (D₀ t : ℝ) :
    0 ≤ collarDepthIntegrand r D₀ t := by
  unfold collarDepthIntegrand; split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg hr.le (sq_nonneg t)) (Real.smoothTransition.nonneg _)

section DepthProfile
variable {r D₀ : ℝ} (hr : 0 < r) (hD₀ : 0 < D₀) (hDr : D₀ ≤ r / 32)
include hr hD₀ hDr

theorem contDiff_collarDepthIntegrand : ContDiff ℝ ∞ (collarDepthIntegrand r D₀) := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  have hdiff : 0 < profU3 r D₀ - profU2 r D₀ := sub_pos.mpr h23
  rw [contDiff_iff_contDiffAt]; intro t
  rcases lt_or_ge t (profU2 r D₀) with ht | ht
  · have hev : collarDepthIntegrand r D₀ =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with x hx
      have hx' : x < profU2 r D₀ := mem_Iio.mp hx
      unfold collarDepthIntegrand; split_ifs with hle
      · rfl
      · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdiff.le),
          mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have ht' : profU2 r D₀ / 2 < t := by linarith
    have hev : collarDepthIntegrand r D₀ =ᶠ[𝓝 t] fun x =>
        (r / x ^ 2) * Real.smoothTransition ((x - profU2 r D₀) / (profU3 r D₀ - profU2 r D₀)) := by
      filter_upwards [Ioi_mem_nhds ht'] with x hx
      unfold collarDepthIntegrand; exact ite_eq_right (not_le.mpr (mem_Ioi.mp hx))
    have hcd : ContDiffAt ℝ ∞ (fun x =>
        (r / x ^ 2) * Real.smoothTransition ((x - profU2 r D₀) / (profU3 r D₀ - profU2 r D₀))) t :=
      (contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 (by linarith))).mul
        (Real.smoothTransition.contDiff.contDiffAt.comp t
          ((contDiffAt_id.sub contDiffAt_const).div_const _))
    exact hcd.congr_of_eventuallyEq hev

theorem collarDepthIntegrand_zero_of_le {t : ℝ} (ht : t ≤ profU2 r D₀) :
    collarDepthIntegrand r D₀ t = 0 := by
  obtain ⟨_, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  unfold collarDepthIntegrand; split_ifs
  · rfl
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
      mul_zero]

theorem collarDepthIntegrand_eq_of_ge {t : ℝ} (ht : profU3 r D₀ ≤ t) :
    collarDepthIntegrand r D₀ t = r / t ^ 2 := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  unfold collarDepthIntegrand; rw [ite_eq_right (by linarith)]
  have hge : 1 ≤ (t - profU2 r D₀) / (profU3 r D₀ - profU2 r D₀) := by rw [one_le_div (by linarith)]; linarith
  rw [Real.smoothTransition.one_of_one_le hge, mul_one]

theorem collarDepthIntegrand_pos {t : ℝ} (ht : profU2 r D₀ < t) : 0 < collarDepthIntegrand r D₀ t := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  unfold collarDepthIntegrand; rw [ite_eq_right (by linarith)]
  exact mul_pos (div_pos hr (sq_pos_of_pos (by linarith)))
    (Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith)))

theorem collarDepthIntegrand_le {t : ℝ} (ht : profU2 r D₀ ≤ t) : collarDepthIntegrand r D₀ t ≤ r / t ^ 2 := by
  obtain ⟨h2l, _, _, _⟩ := profU_bounds hr hD₀ hDr
  unfold collarDepthIntegrand; rw [ite_eq_right (by linarith)]
  exact mul_le_of_le_one_right (div_nonneg hr.le (sq_nonneg t)) (Real.smoothTransition.le_one _)

theorem hasDerivAt_collarDepthProf (u : ℝ) :
    HasDerivAt (collarDepthProf r D₀) (-collarDepthIntegrand r D₀ u) u := by
  have hc := (contDiff_collarDepthIntegrand hr hD₀ hDr).continuous
  exact integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem contDiff_collarDepthProf : ContDiff ℝ ∞ (collarDepthProf r D₀) := by
  rw [contDiff_infty]; intro n
  cases n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun u =>
      (hasDerivAt_collarDepthProf hr hD₀ hDr u).continuousAt)
  | succ m =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl]
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun u => (hasDerivAt_collarDepthProf hr hD₀ hDr u).differentiableAt,
      fun h => absurd h (by simp), ?_⟩
    have hderiv : deriv (collarDepthProf r D₀) = fun u => -collarDepthIntegrand r D₀ u :=
      funext fun u => (hasDerivAt_collarDepthProf hr hD₀ hDr u).deriv
    rw [hderiv]; exact (contDiff_collarDepthIntegrand hr hD₀ hDr).neg.of_le (by simp : (m : WithTop ℕ∞) ≤ ∞)

theorem collarDepthProf_eq_of_ge {u : ℝ} (hu : profU3 r D₀ ≤ u) (hu1 : u ≤ 1) :
    collarDepthProf r D₀ u = r * (1 / u - 1) := by
  obtain ⟨h2l, h23, _, _⟩ := profU_bounds hr hD₀ hDr
  have heq : EqOn (collarDepthIntegrand r D₀) (fun t => r / t ^ 2) (uIcc u 1) := by
    intro t ht; rw [uIcc_of_le hu1] at ht; exact collarDepthIntegrand_eq_of_ge hr hD₀ hDr (hu.trans ht.1)
  unfold collarDepthProf; rw [integral_congr heq]
  have hFTC := integral_eq_sub_of_hasDerivAt (f := fun t => -r / t) (f' := fun t => r / t ^ 2) (a := u) (b := 1)
    (fun t ht => by
      rw [uIcc_of_le hu1] at ht
      have hd := (hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)).const_mul (-r)
      convert hd using 1 <;> [ext x; skip] <;> field_simp)
    (ContinuousOn.intervalIntegrable fun t ht => by
      rw [uIcc_of_le hu1] at ht
      exact (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (show id t ≠ 0 by dsimp; linarith [ht.1]))).continuousWithinAt)
  rw [hFTC]; ring

theorem collarDepthProf_const_of_le {u : ℝ} (hu : u ≤ profU2 r D₀) :
    collarDepthProf r D₀ u = collarDepthProf r D₀ (profU2 r D₀) := by
  have hc := (contDiff_collarDepthIntegrand hr hD₀ hDr).continuous
  unfold collarDepthProf
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable u (profU2 r D₀))
    (hc.intervalIntegrable (profU2 r D₀) 1)]
  have h0 : ∫ t in u..profU2 r D₀, collarDepthIntegrand r D₀ t = 0 := by
    rw [integral_congr (g := fun _ => 0) (fun t ht => by
      rw [uIcc_of_le hu] at ht; exact collarDepthIntegrand_zero_of_le hr hD₀ hDr ht.2)]
    exact integral_zero
  rw [h0, zero_add]

theorem collarDepthProf_antitone : Antitone (collarDepthProf r D₀) :=
  antitone_of_deriv_nonpos (fun u => (hasDerivAt_collarDepthProf hr hD₀ hDr u).differentiableAt) fun u => by
    rw [(hasDerivAt_collarDepthProf hr hD₀ hDr u).deriv]; linarith [collarDepthIntegrand_nonneg hr D₀ u]

theorem collarDepthProf_strictAntiOn : StrictAntiOn (collarDepthProf r D₀) (Ici (profU2 r D₀)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _) (contDiff_collarDepthProf hr hD₀ hDr).continuous.continuousOn
    fun u hu => by
      rw [interior_Ici] at hu; rw [(hasDerivAt_collarDepthProf hr hD₀ hDr u).deriv]
      linarith [collarDepthIntegrand_pos hr hD₀ hDr hu]

theorem collarDepthProf_max_bounds :
    D₀ ≤ collarDepthProf r D₀ (profU2 r D₀) ∧ collarDepthProf r D₀ (profU2 r D₀) ≤ 2 * D₀ := by
  obtain ⟨h2l, h23, h31, _⟩ := profU_bounds hr hD₀ hDr
  have hc := (contDiff_collarDepthIntegrand hr hD₀ hDr).continuous
  constructor
  · have hge := collarDepthProf_antitone hr hD₀ hDr h23.le
    rw [collarDepthProf_eq_of_ge hr hD₀ hDr le_rfl h31.le] at hge
    have hval : r * (1 / profU3 r D₀ - 1) = D₀ := by unfold profU3; field_simp; ring
    linarith
  · have hInt : ContinuousOn (fun t : ℝ => r / t ^ 2) (uIcc (profU2 r D₀) 1) := by
      intro t ht; rw [uIcc_of_le (h23.trans h31).le] at ht
      exact (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (show id t ≠ 0 by dsimp; linarith [ht.1]))).continuousWithinAt
    have hle : collarDepthProf r D₀ (profU2 r D₀) ≤ ∫ t in profU2 r D₀..1, r / t ^ 2 :=
      integral_mono_on (h23.trans h31).le (hc.intervalIntegrable _ _) hInt.intervalIntegrable
        fun t ht => collarDepthIntegrand_le hr hD₀ hDr ht.1
    have hFTC := integral_eq_sub_of_hasDerivAt (f := fun t => -r / t) (f' := fun t => r / t ^ 2)
      (a := profU2 r D₀) (b := 1)
      (fun t ht => by
        rw [uIcc_of_le (h23.trans h31).le] at ht
        have hd := (hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)).const_mul (-r)
        convert hd using 1 <;> [ext x; skip] <;> field_simp)
      hInt.intervalIntegrable
    have hval : -r / 1 - -r / profU2 r D₀ = 2 * D₀ := by unfold profU2; field_simp; ring
    linarith

theorem collarDepthProf_bounds {u : ℝ} (hu1 : u ≤ 1) :
    0 ≤ collarDepthProf r D₀ u ∧ collarDepthProf r D₀ u ≤ 2 * D₀ := by
  constructor
  · rw [← collarDepthProf_one r D₀]; exact collarDepthProf_antitone hr hD₀ hDr hu1
  · rcases le_total u (profU2 r D₀) with h | h
    · rw [collarDepthProf_const_of_le hr hD₀ hDr h]; exact (collarDepthProf_max_bounds hr hD₀ hDr).2
    · exact (collarDepthProf_antitone hr hD₀ hDr h).trans (collarDepthProf_max_bounds hr hD₀ hDr).2

theorem collarDepthProf_pos {u : ℝ} (hu : u < 1) : 0 < collarDepthProf r D₀ u := by
  obtain ⟨_, h23, h31, _⟩ := profU_bounds hr hD₀ hDr
  rcases le_or_gt u (profU2 r D₀) with h | h
  · rw [collarDepthProf_const_of_le hr hD₀ hDr h]
    exact lt_of_lt_of_le hD₀ (collarDepthProf_max_bounds hr hD₀ hDr).1
  · rw [← collarDepthProf_one r D₀]
    exact collarDepthProf_strictAntiOn hr hD₀ hDr h.le (h23.trans h31).le hu

end DepthProfile
end Poincare4D.A9Y
