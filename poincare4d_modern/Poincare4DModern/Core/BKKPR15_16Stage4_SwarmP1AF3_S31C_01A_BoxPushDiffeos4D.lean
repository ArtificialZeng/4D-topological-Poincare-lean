import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch_V5
import Poincare4DModern.DiffTop.SardTransversality

/-!
# Frontier #3 Stage-4 `Sub3.1` Helper A (`S31C_01A_BoxPushDiffeos4D`):
Elementary 1D/4D Coordinate-Axis Box Diffeomorphisms & Sard Box Clearing

Provides the modular, zero-ODE analytic diffeomorphism toolkit for clearing Stage-3 cap attaching
boundaries `b_A k ∪ b_B k` inside meridian box charts without touching any external obstacle:

1. **1D Smooth Interval Push & Expansion (`s31c_exists_1dMove`, `s31c_exists_1dExpandInterval`)**:
   - Explicitly integrates a smooth positive density `ρ(t) = 1 ± c₁ ψ₁(t) ∓ c₂ ψ₂(t)` built from
     flat-top `Real.smoothTransition` plateaus, giving a `C^∞` strictly increasing diffeomorphism
     `φ : ℝ → ℝ` equal to `id` outside `(a, b)` with exact control `φ x₀ = y₀`.
2. **4D Coordinate-Axis Smooth Diffeomorphisms (`s31c_pushW1`, `s31c_pushW0`, `s31c_pushR`)**:
   - Smoothly blends `id` and `φ` on one coordinate (`w₁`, `w₀`, or `r = ‖u‖`) using a smooth
     bump `β` on the remaining coordinates, yielding `SmoothEucDiffeo 4` supported strictly inside
     a 4D open box `{r_lo < ‖u‖ < r_hi, a₀ < w₀ < b₀, a₁ < w₁ < b₁}` (`r_lo > 0`).
3. **3-Step Sard Box Clearing (`s31c_clear_box_sard`)**:
   - Given any `S : CInfFramedSphere M K_obs`, any `C^∞` regular injective chart `Φ : U → M`, and
     a closed target slice `{‖u‖ = 1, c₀ ≤ w₀ ≤ d₀, c₁ ≤ w₁ ≤ d₁}` strictly inside an open box
     `B_box ⊆ K_box ⊆ U`, uses `SardTransversality.volume_image_eq_zero_of_lt (2 < 3)` to find an
     avoided 3D cube in `(‖u‖, w₀, w₁)` and composes `s31c_pushW0`, `s31c_pushW1`, `s31c_pushR`
     to produce `Ψ : SmoothDiffeo4D M` equal to `id` outside `Φ '' B_box` clearing the target!
4. **One-Sided `w₁ > 0` Box Clearing (`s31c_clear_bB_pos_box`)**:
   - Given `S.core` already disjoint from `Φ '' {‖u‖ = 1, |w₀| ≤ 1, w₁ = 0}`, uses a single
     `s31c_pushW1` supported strictly inside `{1 - ε < ‖u‖ < 1 + ε, |w₀| < 1 + ε, 0 < w₁ < 1 + ε}`
     to clear `Φ '' {‖u‖ = 1, |w₀| ≤ 1, 0 ≤ w₁ ≤ 1}` without touching `{w₁ ≤ 0}`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Smooth Plateau Bump & 1D Smooth Push / Interval-Expansion Diffeomorphisms -/

section S31C1DPush

/-- Smooth `[0, 1]`-valued plateau supported in `(a, b)`, equal to `1` on `[a + δ, b - δ]`. -/
def s31cPlateau (a b δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / δ) * (1 - Real.smoothTransition ((t - (b - δ)) / δ))

lemma contDiff_s31cPlateau (a b δ : ℝ) : ContDiff ℝ ∞ (s31cPlateau a b δ) := by
  unfold s31cPlateau
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ)))

lemma s31cPlateau_bounds (a b δ t : ℝ) :
    0 ≤ s31cPlateau a b δ t ∧ s31cPlateau a b δ t ≤ 1 := by
  unfold s31cPlateau
  have h1 := Real.smoothTransition.nonneg ((t - a) / δ)
  have h2 := Real.smoothTransition.le_one ((t - a) / δ)
  have h3 := Real.smoothTransition.nonneg ((t - (b - δ)) / δ)
  have h4 := Real.smoothTransition.le_one ((t - (b - δ)) / δ)
  constructor <;> nlinarith

lemma s31cPlateau_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) :
    s31cPlateau a b δ t = 0 := by
  unfold s31cPlateau
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    zero_mul]

lemma s31cPlateau_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b ≤ t) :
    s31cPlateau a b δ t = 0 := by
  unfold s31cPlateau
  have hge : 1 ≤ (t - (b - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [Real.smoothTransition.one_of_one_le hge, sub_self, mul_zero]

lemma s31cPlateau_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (h1 : a + δ ≤ t) (h2 : t ≤ b - δ) :
    s31cPlateau a b δ t = 1 := by
  unfold s31cPlateau
  have hge : 1 ≤ (t - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hle : (t - (b - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [Real.smoothTransition.one_of_one_le hge, Real.smoothTransition.zero_of_nonpos hle]
  ring

lemma s31cPlateau_integral_ge {a b δ : ℝ} (hδ : 0 < δ) (hab : a + 2 * δ ≤ b) :
    b - a - 2 * δ ≤ ∫ t in a..b, s31cPlateau a b δ t := by
  have hcont : Continuous (s31cPlateau a b δ) := (contDiff_s31cPlateau a b δ).continuous
  have hI1 : IntervalIntegrable (s31cPlateau a b δ) volume a (a + δ) :=
    hcont.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (s31cPlateau a b δ) volume (a + δ) (b - δ) :=
    hcont.intervalIntegrable _ _
  have hI3 : IntervalIntegrable (s31cPlateau a b δ) volume (b - δ) b :=
    hcont.intervalIntegrable _ _
  have hsplit1 : (∫ t in a..b, s31cPlateau a b δ t) =
      (∫ t in a..(a + δ), s31cPlateau a b δ t) + (∫ t in (a + δ)..b, s31cPlateau a b δ t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI1 (hI2.trans hI3)).symm
  have hsplit2 : (∫ t in (a + δ)..b, s31cPlateau a b δ t) =
      (∫ t in (a + δ)..(b - δ), s31cPlateau a b δ t) + (∫ t in (b - δ)..b, s31cPlateau a b δ t) :=
    (intervalIntegral.integral_add_adjacent_intervals hI2 hI3).symm
  have hnn1 : 0 ≤ ∫ t in a..(a + δ), s31cPlateau a b δ t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => (s31cPlateau_bounds a b δ t).1
  have hnn3 : 0 ≤ ∫ t in (b - δ)..b, s31cPlateau a b δ t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => (s31cPlateau_bounds a b δ t).1
  have hmid : (∫ t in (a + δ)..(b - δ), s31cPlateau a b δ t) = (b - δ) - (a + δ) := by
    have hcongr : ∫ t in (a + δ)..(b - δ), s31cPlateau a b δ t =
        ∫ _t in (a + δ)..(b - δ), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact s31cPlateau_eq_one hδ ht.1 ht.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

/-- Smooth `[0, 1]`-valued bump equal to `1` on `[c, d]` and `0` outside `(a, b)`
(whenever `a < c`, `d < b`). -/
def s31cBump1D (a c d b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (c - a)) * (1 - Real.smoothTransition ((t - d) / (b - d)))

lemma contDiff_s31cBump1D (a c d b : ℝ) : ContDiff ℝ ∞ (s31cBump1D a c d b) := by
  unfold s31cBump1D
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))

lemma s31cBump1D_bounds (a c d b t : ℝ) :
    0 ≤ s31cBump1D a c d b t ∧ s31cBump1D a c d b t ≤ 1 := by
  unfold s31cBump1D
  have h1 := Real.smoothTransition.nonneg ((t - a) / (c - a))
  have h2 := Real.smoothTransition.le_one ((t - a) / (c - a))
  have h3 := Real.smoothTransition.nonneg ((t - d) / (b - d))
  have h4 := Real.smoothTransition.le_one ((t - d) / (b - d))
  constructor <;> nlinarith

lemma s31cBump1D_eq_one {a c d b t : ℝ} (hac : a < c) (hdb : d < b) (h1 : c ≤ t) (h2 : t ≤ d) :
    s31cBump1D a c d b t = 1 := by
  unfold s31cBump1D
  have hge : 1 ≤ (t - a) / (c - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hle : (t - d) / (b - d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge, Real.smoothTransition.zero_of_nonpos hle]
  ring

lemma s31cBump1D_eq_zero_of_le {a c d b t : ℝ} (hac : a < c) (ht : t ≤ a) :
    s31cBump1D a c d b t = 0 := by
  unfold s31cBump1D
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    zero_mul]

lemma s31cBump1D_eq_zero_of_ge {a c d b t : ℝ} (hdb : d < b) (ht : b ≤ t) :
    s31cBump1D a c d b t = 0 := by
  unfold s31cBump1D
  have hge : 1 ≤ (t - d) / (b - d) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [Real.smoothTransition.one_of_one_le hge, sub_self, mul_zero]

/-- Helper: given `C^∞` density `ρ : ℝ → ℝ` with `∀ t, 0 < ρ t`, `ρ = 1` outside `(a, b)`,
and `∫ s in a..b, ρ s = b - a`, its antiderivative `φ t = a + ∫ s in a..t, ρ s` is a global
`C^∞` strictly increasing diffeomorphism equal to `id` outside `(a, b)`. -/
private lemma s31c_diffeo_of_density {a b : ℝ} (hab : a < b) (ρ : ℝ → ℝ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ t, 0 < ρ t)
    (hρ_le : ∀ t, t ≤ a → ρ t = 1) (hρ_ge : ∀ t, b ≤ t → ρ t = 1)
    (hρ_int : ∫ s in a..b, ρ s = b - a) :
    let φ : ℝ → ℝ := fun t => a + ∫ s in a..t, ρ s
    ContDiff ℝ ∞ φ ∧
    (∀ t, HasDerivAt φ (ρ t) t) ∧
    (∀ t, t ≤ a → φ t = t) ∧
    (∀ t, b ≤ t → φ t = t) ∧
    StrictMono φ ∧
    Function.Bijective φ := by
  intro φ
  have hρ_cont : Continuous ρ := hρ_cd.continuous
  have hderiv : ∀ t, HasDerivAt φ (ρ t) t := fun t => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hρ_cont.intervalIntegrable a t) (hρ_cont.stronglyMeasurableAtFilter _ _) hρ_cont.continuousAt
    simpa [φ] using h1.const_add a
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [contDiff_infty]
    intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
    | succ k =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hderiv t).differentiableAt, by simp, ?_⟩
      have heq : deriv φ = ρ := funext fun t => (hderiv t).deriv
      rw [heq]
      exact hρ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφ_le : ∀ t, t ≤ a → φ t = t := fun t ht => by
    dsimp only [φ]
    have hcongr : ∫ s in a..t, ρ s = ∫ _s in a..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_ge ht] at hs
      exact hρ_le s hs.2
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hφ_ge : ∀ t, b ≤ t → φ t = t := fun t ht => by
    dsimp only [φ]
    have hsplit : (∫ s in a..t, ρ s) = (∫ s in a..b, ρ s) + (∫ s in b..t, ρ s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hρ_cont.intervalIntegrable a b) (hρ_cont.intervalIntegrable b t)).symm
    have hcongr : ∫ s in b..t, ρ s = ∫ _s in b..t, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      exact hρ_ge s hs.1
    rw [hsplit, hρ_int, hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hsm : StrictMono φ :=
    strictMono_of_deriv_pos fun t => by rw [(hderiv t).deriv]; exact hρ_pos t
  have hsurj : Function.Surjective φ := fun y => by
    let lo : ℝ := min a y
    let hi : ℝ := max b y
    have hlo_le : lo ≤ hi := le_trans (min_le_left a y) (le_trans hab.le (le_max_left b y))
    have hφ_lo : φ lo = lo := hφ_le lo (min_le_left a y)
    have hφ_hi : φ hi = hi := hφ_ge hi (le_max_left b y)
    have hymem : y ∈ Set.Icc (φ lo) (φ hi) := ⟨by rw [hφ_lo]; exact min_le_right a y,
      by rw [hφ_hi]; exact le_max_right b y⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hlo_le hφ_cd.continuous.continuousOn hymem
    exact ⟨t, ht⟩
  exact ⟨hφ_cd, hderiv, hφ_le, hφ_ge, hsm, hsm.injective, hsurj⟩

/-- **1D Smooth Point-Moving Diffeomorphism (`s31c_exists_1dMove`)**:
For ANY `a < x₀ < b` and `a < y₀ < b`, constructs a `C^∞` strictly increasing bijection
`φ : ℝ → ℝ` equal to `id` outside `(a, b)` with `0 < deriv φ t` everywhere and `φ x₀ = y₀`. -/
theorem s31c_exists_1dMove {a b x₀ y₀ : ℝ}
    (hax : a < x₀) (hxb : x₀ < b) (hay : a < y₀) (hyb : y₀ < b) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ a → φ t = t) ∧
      (∀ t, b ≤ t → φ t = t) ∧
      StrictMono φ ∧
      Function.Bijective φ ∧
      φ x₀ = y₀ := by
  rcases lt_trichotomy x₀ y₀ with hlt | rfl | hgt
  · -- Case `x₀ < y₀`: increase density on `(a, x₀)`, decrease on `(x₀, b)`
    let δ₁ : ℝ := (x₀ - a) / 4
    let δ₂ : ℝ := (b - y₀) / 4
    have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; linarith
    have hδ₂ : 0 < δ₂ := by dsimp only [δ₂]; linarith
    let ψ₁ : ℝ → ℝ := s31cPlateau a x₀ δ₁
    let ψ₂ : ℝ → ℝ := s31cPlateau x₀ b δ₂
    set I₁ : ℝ := ∫ s in a..x₀, ψ₁ s
    set I₂ : ℝ := ∫ s in x₀..b, ψ₂ s
    have hI₁_pos : 0 < I₁ := by
      have h := s31cPlateau_integral_ge hδ₁ (by dsimp only [δ₁]; linarith : a + 2 * δ₁ ≤ x₀)
      dsimp only [δ₁] at h; linarith
    have hI₂_gt : y₀ - x₀ < I₂ := by
      have h := s31cPlateau_integral_ge hδ₂ (by dsimp only [δ₂]; linarith : x₀ + 2 * δ₂ ≤ b)
      dsimp only [δ₂] at h; linarith
    let c₁ : ℝ := (y₀ - x₀) / I₁
    let c₂ : ℝ := (y₀ - x₀) / I₂
    have hc₁_pos : 0 < c₁ := div_pos (by linarith) hI₁_pos
    have hc₂_pos : 0 < c₂ := div_pos (by linarith) (by linarith)
    have hc₂_lt1 : c₂ < 1 := (div_lt_one (by linarith)).mpr hI₂_gt
    let ρ : ℝ → ℝ := fun t => 1 + c₁ * ψ₁ t - c₂ * ψ₂ t
    have hρ_cd : ContDiff ℝ ∞ ρ :=
      (contDiff_const.add (contDiff_const.mul (contDiff_s31cPlateau a x₀ δ₁))).sub
        (contDiff_const.mul (contDiff_s31cPlateau x₀ b δ₂))
    have hρ_pos : ∀ t, 0 < ρ t := fun t => by
      have hb1 := s31cPlateau_bounds a x₀ δ₁ t
      have hb2 := s31cPlateau_bounds x₀ b δ₂ t
      dsimp only [ρ]; nlinarith
    have hρ_le : ∀ t, t ≤ a → ρ t = 1 := fun t ht => by
      dsimp only [ρ, ψ₁, ψ₂]
      rw [s31cPlateau_eq_zero_of_le hδ₁ ht, s31cPlateau_eq_zero_of_le hδ₂ (by linarith)]
      ring
    have hρ_ge : ∀ t, b ≤ t → ρ t = 1 := fun t ht => by
      dsimp only [ρ, ψ₁, ψ₂]
      rw [s31cPlateau_eq_zero_of_ge hδ₁ (by linarith), s31cPlateau_eq_zero_of_ge hδ₂ ht]
      ring
    have hInt_ax : (∫ s in a..x₀, ρ s) = y₀ - a := by
      have hcongr : ∫ s in a..x₀, ρ s = ∫ s in a..x₀, (1 + c₁ * ψ₁ s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hax.le] at hs
        dsimp only [ρ, ψ₂]
        rw [s31cPlateau_eq_zero_of_le hδ₂ hs.2]; ring
      rw [hcongr, intervalIntegral.integral_add (continuous_const.intervalIntegrable a x₀)
        (((contDiff_s31cPlateau a x₀ δ₁).continuous.intervalIntegrable a x₀).const_mul c₁),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_one]
      have hmul : c₁ * I₁ = y₀ - x₀ := div_mul_cancel₀ _ hI₁_pos.ne'
      change x₀ - a + c₁ * I₁ = y₀ - a
      linarith
    have hInt_xb : (∫ s in x₀..b, ρ s) = b - y₀ := by
      have hcongr : ∫ s in x₀..b, ρ s = ∫ s in x₀..b, (1 - c₂ * ψ₂ s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hxb.le] at hs
        dsimp only [ρ, ψ₁]
        rw [s31cPlateau_eq_zero_of_ge hδ₁ hs.1]; ring
      rw [hcongr, intervalIntegral.integral_sub (continuous_const.intervalIntegrable x₀ b)
        (((contDiff_s31cPlateau x₀ b δ₂).continuous.intervalIntegrable x₀ b).const_mul c₂),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_one]
      have hmul : c₂ * I₂ = y₀ - x₀ := div_mul_cancel₀ _ (by linarith)
      change b - x₀ - c₂ * I₂ = b - y₀
      linarith
    have hInt_ab : (∫ s in a..b, ρ s) = b - a := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hρ_cd.continuous.intervalIntegrable (μ := volume) a x₀)
        (hρ_cd.continuous.intervalIntegrable (μ := volume) x₀ b)
      linarith
    obtain ⟨hcd, hd, hle, hge, hsm, hbij⟩ :=
      s31c_diffeo_of_density (hax.trans hxb) ρ hρ_cd hρ_pos hρ_le hρ_ge hInt_ab
    refine ⟨fun t => a + ∫ s in a..t, ρ s, hcd, fun t => by rw [(hd t).deriv]; exact hρ_pos t,
      hle, hge, hsm, hbij, by linarith⟩
  · -- Case `x₀ = y₀`: identity!
    refine ⟨id, contDiff_id, fun t => by simp, fun _ _ => rfl, fun _ _ => rfl,
      strictMono_id, Function.bijective_id, rfl⟩
  · -- Case `y₀ < x₀`: decrease density on `(a, x₀)`, increase on `(x₀, b)`
    let δ₁ : ℝ := (y₀ - a) / 4
    let δ₂ : ℝ := (b - x₀) / 4
    have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; linarith
    have hδ₂ : 0 < δ₂ := by dsimp only [δ₂]; linarith
    let ψ₁ : ℝ → ℝ := s31cPlateau a x₀ δ₁
    let ψ₂ : ℝ → ℝ := s31cPlateau x₀ b δ₂
    set I₁ : ℝ := ∫ s in a..x₀, ψ₁ s
    set I₂ : ℝ := ∫ s in x₀..b, ψ₂ s
    have hI₁_gt : x₀ - y₀ < I₁ := by
      have h := s31cPlateau_integral_ge hδ₁ (by dsimp only [δ₁]; linarith : a + 2 * δ₁ ≤ x₀)
      dsimp only [δ₁] at h; linarith
    have hI₂_pos : 0 < I₂ := by
      have h := s31cPlateau_integral_ge hδ₂ (by dsimp only [δ₂]; linarith : x₀ + 2 * δ₂ ≤ b)
      dsimp only [δ₂] at h; linarith
    let c₁ : ℝ := (x₀ - y₀) / I₁
    let c₂ : ℝ := (x₀ - y₀) / I₂
    have hc₁_pos : 0 < c₁ := div_pos (by linarith) (by linarith)
    have hc₁_lt1 : c₁ < 1 := (div_lt_one (by linarith)).mpr hI₁_gt
    have hc₂_pos : 0 < c₂ := div_pos (by linarith) hI₂_pos
    let ρ : ℝ → ℝ := fun t => 1 - c₁ * ψ₁ t + c₂ * ψ₂ t
    have hρ_cd : ContDiff ℝ ∞ ρ :=
      (contDiff_const.sub (contDiff_const.mul (contDiff_s31cPlateau a x₀ δ₁))).add
        (contDiff_const.mul (contDiff_s31cPlateau x₀ b δ₂))
    have hρ_pos : ∀ t, 0 < ρ t := fun t => by
      have hb1 := s31cPlateau_bounds a x₀ δ₁ t
      have hb2 := s31cPlateau_bounds x₀ b δ₂ t
      dsimp only [ρ]; nlinarith
    have hρ_le : ∀ t, t ≤ a → ρ t = 1 := fun t ht => by
      dsimp only [ρ, ψ₁, ψ₂]
      rw [s31cPlateau_eq_zero_of_le hδ₁ ht, s31cPlateau_eq_zero_of_le hδ₂ (by linarith)]
      ring
    have hρ_ge : ∀ t, b ≤ t → ρ t = 1 := fun t ht => by
      dsimp only [ρ, ψ₁, ψ₂]
      rw [s31cPlateau_eq_zero_of_ge hδ₁ (by linarith), s31cPlateau_eq_zero_of_ge hδ₂ ht]
      ring
    have hInt_ax : (∫ s in a..x₀, ρ s) = y₀ - a := by
      have hcongr : ∫ s in a..x₀, ρ s = ∫ s in a..x₀, (1 - c₁ * ψ₁ s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hax.le] at hs
        dsimp only [ρ, ψ₂]
        rw [s31cPlateau_eq_zero_of_le hδ₂ hs.2]; ring
      rw [hcongr, intervalIntegral.integral_sub (continuous_const.intervalIntegrable a x₀)
        (((contDiff_s31cPlateau a x₀ δ₁).continuous.intervalIntegrable a x₀).const_mul c₁),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_one]
      have hmul : c₁ * I₁ = x₀ - y₀ := div_mul_cancel₀ _ (by linarith)
      change x₀ - a - c₁ * I₁ = y₀ - a
      linarith
    have hInt_xb : (∫ s in x₀..b, ρ s) = b - y₀ := by
      have hcongr : ∫ s in x₀..b, ρ s = ∫ s in x₀..b, (1 + c₂ * ψ₂ s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le hxb.le] at hs
        dsimp only [ρ, ψ₁]
        rw [s31cPlateau_eq_zero_of_ge hδ₁ hs.1]; ring
      rw [hcongr, intervalIntegral.integral_add (continuous_const.intervalIntegrable x₀ b)
        (((contDiff_s31cPlateau x₀ b δ₂).continuous.intervalIntegrable x₀ b).const_mul c₂),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_one]
      have hmul : c₂ * I₂ = x₀ - y₀ := div_mul_cancel₀ _ hI₂_pos.ne'
      change b - x₀ + c₂ * I₂ = b - y₀
      linarith
    have hInt_ab : (∫ s in a..b, ρ s) = b - a := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hρ_cd.continuous.intervalIntegrable (μ := volume) a x₀)
        (hρ_cd.continuous.intervalIntegrable (μ := volume) x₀ b)
      linarith
    obtain ⟨hcd, hd, hle, hge, hsm, hbij⟩ :=
      s31c_diffeo_of_density (hax.trans hxb) ρ hρ_cd hρ_pos hρ_le hρ_ge hInt_ab
    refine ⟨fun t => a + ∫ s in a..t, ρ s, hcd, fun t => by rw [(hd t).deriv]; exact hρ_pos t,
      hle, hge, hsm, hbij, by linarith⟩

/-- **1D Smooth Interval-Expanding Diffeomorphism (`s31c_exists_1dExpandInterval`)**:
For ANY `[x₁, x₂] ⊂ (a, b)` and `[y₁, y₂] ⊂ (a, b)`, constructs a `C^∞` strictly increasing
bijection `φ : ℝ → ℝ` equal to `id` outside `(a, b)` with `0 < deriv φ t` everywhere,
`φ x₁ ≤ y₁`, and `y₂ ≤ φ x₂` (so `[y₁, y₂] ⊆ φ '' [x₁, x₂]`). -/
theorem s31c_exists_1dExpandInterval {a b x₁ x₂ y₁ y₂ : ℝ}
    (hax1 : a < x₁) (hx12 : x₁ < x₂) (hx2b : x₂ < b)
    (hay1 : a < y₁) (hy12 : y₁ < y₂) (hy2b : y₂ < b) :
    ∃ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ ∧
      (∀ t, 0 < deriv φ t) ∧
      (∀ t, t ≤ a → φ t = t) ∧
      (∀ t, b ≤ t → φ t = t) ∧
      StrictMono φ ∧
      Function.Bijective φ ∧
      φ x₁ ≤ y₁ ∧ y₂ ≤ φ x₂ := by
  let z₁ : ℝ := min x₁ y₁
  let z₂ : ℝ := max x₂ y₂
  have haz1 : a < z₁ := lt_min hax1 hay1
  have hz1x2 : z₁ < x₂ := lt_of_le_of_lt (min_le_left x₁ y₁) hx12
  have hz1z2 : z₁ < z₂ := lt_of_lt_of_le hz1x2 (le_max_left x₂ y₂)
  have hz2b : z₂ < b := max_lt hx2b hy2b
  -- Step 1: move `x₁` to `z₁` inside `(a, x₂)` (fixing `x₂`!)
  obtain ⟨φ₁, hcd₁, hd₁, hle₁, hge₁, hsm₁, hbij₁, hmv₁⟩ :=
    s31c_exists_1dMove hax1 hx12 haz1 hz1x2
  -- Step 2: move `x₂` to `z₂` inside `(z₁, b)` (fixing `z₁`!)
  obtain ⟨φ₂, hcd₂, hd₂, hle₂, hge₂, hsm₂, hbij₂, hmv₂⟩ :=
    s31c_exists_1dMove hz1x2 hx2b hz1z2 hz2b
  refine ⟨φ₂ ∘ φ₁, hcd₂.comp hcd₁, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    hsm₂.comp hsm₁, hbij₂.comp hbij₁, ?_, ?_⟩
  · have hd_comp : HasDerivAt (φ₂ ∘ φ₁) (deriv φ₂ (φ₁ t) * deriv φ₁ t) t :=
      ((hcd₂.differentiable (by simp) (φ₁ t)).hasDerivAt).comp t
        ((hcd₁.differentiable (by simp) t).hasDerivAt)
    rw [hd_comp.deriv]
    exact mul_pos (hd₂ (φ₁ t)) (hd₁ t)
  · simp only [Function.comp_apply, hle₁ t ht, hle₂ t (by linarith)]
  · simp only [Function.comp_apply, hge₁ t (by linarith), hge₂ t ht]
  · simp only [Function.comp_apply, hmv₁, hle₂ z₁ le_rfl]; exact min_le_right x₁ y₁
  · simp only [Function.comp_apply, hge₁ x₂ le_rfl, hmv₂]; exact le_max_right x₂ y₂

end S31C1DPush

/-! ## Section 2: 4D Smooth Coordinate-Axis Box Diffeomorphisms (`W1`, `W0`, `R`) -/

section S31C4DBoxDiffeos

/-- Upgrade any global `C^∞` bijection `f : Euc4 → Euc4` with everywhere bijective `fderiv`
to a `SmoothEucDiffeo 4` via the Inverse Function Theorem. -/
def s31c_smoothEucDiffeo_of_bijective (f : Euc4 → Euc4)
    (hcd : ContDiff ℝ ∞ f) (hbij : Function.Bijective f)
    (hfd : ∀ z : Euc4, Function.Bijective (fderiv ℝ f z)) : SmoothEucDiffeo 4 :=
  let e : Euc4 ≃ Euc4 := Equiv.ofBijective f hbij
  { toEquiv := e
    contDiff_toFun := hcd
    contDiff_invFun := by
      rw [contDiff_iff_contDiffAt]; intro y
      set x := e.symm y
      have hcd_x : ContDiffAt ℝ ∞ f x := hcd.contDiffAt
      have hbij_x := hfd x
      let Lx : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x)
        (LinearMap.ker_eq_bot.mpr hbij_x.1) (LinearMap.range_eq_top.mpr hbij_x.2)
      have hstr_x : HasStrictFDerivAt f (Lx : Euc4 →L[ℝ] Euc4) x :=
        hcd_x.hasStrictFDerivAt (by simp)
      let loc_x := hstr_x.toOpenPartialHomeomorph f
      have hxy : f x = y := e.apply_symm_apply y
      have hinv_x : ContDiffAt ℝ ∞ loc_x.symm y := by
        rw [← hxy]; exact hcd_x.to_localInverse hstr_x.hasFDerivAt (by simp)
      have hev_sym : (e.symm : Euc4 → Euc4) =ᶠ[𝓝 y] loc_x.symm := by
        have hsrc_x : x ∈ loc_x.source := hstr_x.mem_toOpenPartialHomeomorph_source
        have htgt_x : y ∈ loc_x.target := hxy ▸ loc_x.map_source hsrc_x
        filter_upwards [loc_x.open_target.mem_nhds htgt_x] with y' hy'
        exact e.injective ((e.apply_symm_apply y').trans (loc_x.right_inv hy').symm)
      exact hinv_x.congr_of_eventuallyEq hev_sym }

/-- Helper: convex blend `t ↦ (1 - lam) * t + lam * φ t` for `lam ∈ [0, 1]` and `0 < deriv φ` is
bijective on `ℝ` when `φ = id` outside `(a, b)`. -/
private lemma s31c_blend1D_bijective {a b lam : ℝ} (hab : a < b) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {φ : ℝ → ℝ} (hcd : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hle : ∀ t, t ≤ a → φ t = t) (hge : ∀ t, b ≤ t → φ t = t) :
    let g : ℝ → ℝ := fun t => (1 - lam) * t + lam * φ t
    StrictMono g ∧ Function.Bijective g := by
  intro g
  have hgd : ∀ t, HasDerivAt g ((1 - lam) + lam * deriv φ t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (1 - lam) * s) (1 - lam) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - lam)
    have h2 : HasDerivAt (fun s : ℝ => lam * φ s) (lam * deriv φ t) t :=
      ((hcd.differentiable (by simp) t).hasDerivAt).const_mul lam
    exact h1.add h2
  have hg_pos : ∀ t, 0 < (1 - lam) + lam * deriv φ t := fun t => by
    have hdt := hd t
    by_cases h0 : lam = 0
    · subst h0; norm_num
    · have hlamp : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
      nlinarith
  have hsm : StrictMono g :=
    strictMono_of_deriv_pos fun t => by rw [(hgd t).deriv]; exact hg_pos t
  have hsurj : Function.Surjective g := fun y => by
    let lo : ℝ := min a y
    let hi : ℝ := max b y
    have hlo_le : lo ≤ hi := le_trans (min_le_left a y) (le_trans hab.le (le_max_left b y))
    have hg_lo : g lo = lo := by dsimp only [g]; rw [hle lo (min_le_left a y)]; ring
    have hg_hi : g hi = hi := by dsimp only [g]; rw [hge hi (le_max_left b y)]; ring
    have hg_cont : Continuous g :=
      (continuous_const.mul continuous_id).add (continuous_const.mul hcd.continuous)
    have hymem : y ∈ Set.Icc (g lo) (g hi) := ⟨by rw [hg_lo]; exact min_le_right a y,
      by rw [hg_hi]; exact le_max_right b y⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc hlo_le hg_cont.continuousOn hymem
    exact ⟨t, ht⟩
  exact ⟨hsm, hsm.injective, hsurj⟩

def s31c_pushW1_fun (φ : ℝ → ℝ) (β : Euc4 → ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1, z 2, (1 - β z) * z 3 + β z * φ (z 3)]

/-- **4D `w₁`-Axis Smooth Box Diffeomorphism (`s31c_pushW1`)**:
Fixes `z 0, z 1, z 2` identically and maps `z 3 ↦ (1 - β(z 0, z 1, z 2)) * z 3 + β(z 0, z 1, z 2) * φ(z 3)`. -/
def s31c_pushW1 {a₁ b₁ : ℝ} (hab : a₁ < b₁)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ a₁ → φ t = t) (hφ_ge : ∀ t, b₁ ≤ t → φ t = t)
    (β : Euc4 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ z, 0 ≤ β z ∧ β z ≤ 1)
    (hβ_indep3 : ∀ z (t : ℝ), β (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = β z) :
    SmoothEucDiffeo 4 := by
  let F : Euc4 → Euc4 := s31c_pushW1_fun φ β
  have hF_cd : ContDiff ℝ ∞ F := by
    have hEq : F = fun z => (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![z 0, z 1, z 2, (1 - β z) * z 3 + β z * φ (z 3)] := rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    · exact ((contDiff_const.sub hβ_cd).mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff).add
        (hβ_cd.mul (hφ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff))
  have hβ_same : ∀ z w : Euc4, z 0 = w 0 → z 1 = w 1 → z 2 = w 2 → β z = β w := by
    intro z w h0 h1 h2
    have heq : z = w + (z 3 - w 3) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single, h0, h1, h2]
    rw [heq, hβ_indep3]
  have hF_bij : Function.Bijective F := by
    constructor
    · intro z w hEq
      have h0 : z 0 = w 0 := by simpa [F, s31c_pushW1_fun] using congrArg (fun v : Euc4 => v 0) hEq
      have h1 : z 1 = w 1 := by simpa [F, s31c_pushW1_fun] using congrArg (fun v : Euc4 => v 1) hEq
      have h2 : z 2 = w 2 := by simpa [F, s31c_pushW1_fun] using congrArg (fun v : Euc4 => v 2) hEq
      have h3 : (1 - β z) * z 3 + β z * φ (z 3) = (1 - β w) * w 3 + β w * φ (w 3) := by
        simpa [F, s31c_pushW1_fun] using congrArg (fun v : Euc4 => v 3) hEq
      rw [hβ_same z w h0 h1 h2] at h3
      have h3eq := (s31c_blend1D_bijective hab (hβ_bnd w).1 (hβ_bnd w).2 hφ_cd hφ_d hφ_le hφ_ge).2.1 h3
      ext i; fin_cases i <;> assumption
    · intro y
      obtain ⟨t, ht⟩ :=
        (s31c_blend1D_bijective hab (hβ_bnd y).1 (hβ_bnd y).2 hφ_cd hφ_d hφ_le hφ_ge).2.2 (y 3)
      let z : Euc4 := y + (t - y 3) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
      have hz0 : z 0 = y 0 := by simp [z, EuclideanSpace.single]
      have hz1 : z 1 = y 1 := by simp [z, EuclideanSpace.single]
      have hz2 : z 2 = y 2 := by simp [z, EuclideanSpace.single]
      have hz3 : z 3 = t := by simp [z, EuclideanSpace.single]
      refine ⟨z, ?_⟩
      ext i; fin_cases i
      · simp [F, s31c_pushW1_fun, hz0]
      · simp [F, s31c_pushW1_fun, hz1]
      · simp [F, s31c_pushW1_fun, hz2]
      · change (1 - β z) * z 3 + β z * φ (z 3) = y 3
        rw [hz3, hβ_same z y hz0 hz1 hz2]; exact ht
  have hF_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ F z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hdiff := hF_cd.differentiable (by simp) z
      have hproj (k : Fin 4) (hk : k ≠ 3) : v k = 0 := by
        let πk : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
        have hcomp : πk ∘ F = πk := by
          funext w; fin_cases k <;> simp_all [πk, F, s31c_pushW1_fun]
        have hfd := fderiv_comp z πk.differentiableAt hdiff
        rw [hcomp, πk.fderiv] at hfd
        have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) hfd
        simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at this
        exact this
      have hv0 : v 0 = 0 := hproj 0 (by decide)
      have hv1 : v 1 = 0 := hproj 1 (by decide)
      have hv2 : v 2 = 0 := hproj 2 (by decide)
      have hv_eq : v = v 3 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single, hv0, hv1, hv2]
      have hline : HasDerivAt (fun t : ℝ => (F (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) 3)
          ((1 - β z) + β z * deriv φ (z 3)) 0 := by
        have hEq : (fun t : ℝ => (F (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) 3) =
            fun t => (1 - β z) * (z 3 + t) + β z * φ (z 3 + t) := by
          funext t
          change (1 - β (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) *
              (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 3 +
            β (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) *
              φ ((z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 3) = _
          rw [hβ_indep3]
          simp [EuclideanSpace.single]
        rw [hEq]
        have h1 : HasDerivAt (fun t : ℝ => (1 - β z) * (z 3 + t)) (1 - β z) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z 3)).const_mul (1 - β z)
        have h2 : HasDerivAt (fun t : ℝ => β z * φ (z 3 + t)) (β z * deriv φ (z 3)) 0 := by
          have hd0 : HasDerivAt φ (deriv φ (z 3 + 0)) (z 3 + 0) :=
            (hφ_cd.differentiable (by simp) _).hasDerivAt
          have hc := hd0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (z 3))
          simpa using hc.const_mul (β z)
        exact h1.fun_add h2
      have hchain : HasDerivAt (fun t : ℝ => (F (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) 3)
          ((fderiv ℝ F z (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) 3) 0 := by
        let π3 : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
        have hg : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
            (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))).const_add z
        have h0 : z + (0 : ℝ) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) = z := by simp
        have hF0 : HasFDerivAt (π3 ∘ F) (π3.comp (fderiv ℝ F z)) (z + (0 : ℝ) • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) := by
          rw [h0]; exact π3.hasFDerivAt.comp z hdiff.hasFDerivAt
        exact hF0.comp_hasDerivAt 0 hg
      have he3 : (fderiv ℝ F z (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) 3 = (1 - β z) + β z * deriv φ (z 3) :=
        hchain.unique hline
      have hprod : v 3 * ((1 - β z) + β z * deriv φ (z 3)) = 0 := by
        have := congrArg (fun w : Euc4 => w 3) hv
        rw [hv_eq, map_smul, PiLp.smul_apply, smul_eq_mul, he3] at this
        simpa using this
      have hpos : 0 < (1 - β z) + β z * deriv φ (z 3) := by
        have hdt := hφ_d (z 3); have hb := hβ_bnd z
        by_cases h0 : β z = 0
        · rw [h0]; norm_num
        · have hbp : 0 < β z := lt_of_le_of_ne hb.1 (Ne.symm h0); nlinarith
      have hv3 : v 3 = 0 := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
      rw [hv_eq, hv3, zero_smul]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact s31c_smoothEucDiffeo_of_bijective F hF_cd hF_bij hF_fd

lemma s31c_pushW1_apply {a₁ b₁ : ℝ} (hab : a₁ < b₁)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ a₁ → φ t = t) (hφ_ge : ∀ t, b₁ ≤ t → φ t = t)
    (β : Euc4 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ z, 0 ≤ β z ∧ β z ≤ 1)
    (hβ_indep3 : ∀ z (t : ℝ), β (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = β z) (z : Euc4) :
    (s31c_pushW1 hab φ hφ_cd hφ_d hφ_le hφ_ge β hβ_cd hβ_bnd hβ_indep3).toEquiv z =
      WithLp.toLp 2 ![z 0, z 1, z 2, (1 - β z) * z 3 + β z * φ (z 3)] := rfl

def s31c_pushW0_fun (φ : ℝ → ℝ) (β : Euc4 → ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1, (1 - β z) * z 2 + β z * φ (z 2), z 3]

/-- **4D `w₀`-Axis Smooth Box Diffeomorphism (`s31c_pushW0`)**:
Fixes `z 0, z 1, z 3` identically and maps `z 2 ↦ (1 - β) * z 2 + β * φ(z 2)`. -/
def s31c_pushW0 {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ a₀ → φ t = t) (hφ_ge : ∀ t, b₀ ≤ t → φ t = t)
    (β : Euc4 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ z, 0 ≤ β z ∧ β z ≤ 1)
    (hβ_indep2 : ∀ z (t : ℝ), β (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = β z) :
    SmoothEucDiffeo 4 := by
  let F : Euc4 → Euc4 := s31c_pushW0_fun φ β
  have hF_cd : ContDiff ℝ ∞ F := by
    have hEq : F = fun z => (EuclideanSpace.equiv (Fin 4) ℝ).symm
        ![z 0, z 1, (1 - β z) * z 2 + β z * φ (z 2), z 3] := rfl
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    · exact ((contDiff_const.sub hβ_cd).mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff).add
        (hβ_cd.mul (hφ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff))
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have hβ_same : ∀ z w : Euc4, z 0 = w 0 → z 1 = w 1 → z 3 = w 3 → β z = β w := by
    intro z w h0 h1 h3
    have heq : z = w + (z 2 - w 2) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single, h0, h1, h3]
    rw [heq, hβ_indep2]
  have hF_bij : Function.Bijective F := by
    constructor
    · intro z w hEq
      have h0 : z 0 = w 0 := by simpa [F, s31c_pushW0_fun] using congrArg (fun v : Euc4 => v 0) hEq
      have h1 : z 1 = w 1 := by simpa [F, s31c_pushW0_fun] using congrArg (fun v : Euc4 => v 1) hEq
      have h3 : z 3 = w 3 := by simpa [F, s31c_pushW0_fun] using congrArg (fun v : Euc4 => v 3) hEq
      have h2 : (1 - β z) * z 2 + β z * φ (z 2) = (1 - β w) * w 2 + β w * φ (w 2) := by
        simpa [F, s31c_pushW0_fun] using congrArg (fun v : Euc4 => v 2) hEq
      rw [hβ_same z w h0 h1 h3] at h2
      have h2eq := (s31c_blend1D_bijective hab (hβ_bnd w).1 (hβ_bnd w).2 hφ_cd hφ_d hφ_le hφ_ge).2.1 h2
      ext i; fin_cases i <;> assumption
    · intro y
      obtain ⟨t, ht⟩ :=
        (s31c_blend1D_bijective hab (hβ_bnd y).1 (hβ_bnd y).2 hφ_cd hφ_d hφ_le hφ_ge).2.2 (y 2)
      let z : Euc4 := y + (t - y 2) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
      have hz0 : z 0 = y 0 := by simp [z, EuclideanSpace.single]
      have hz1 : z 1 = y 1 := by simp [z, EuclideanSpace.single]
      have hz2 : z 2 = t := by simp [z, EuclideanSpace.single]
      have hz3 : z 3 = y 3 := by simp [z, EuclideanSpace.single]
      refine ⟨z, ?_⟩
      ext i; fin_cases i
      · simp [F, s31c_pushW0_fun, hz0]
      · simp [F, s31c_pushW0_fun, hz1]
      · change (1 - β z) * z 2 + β z * φ (z 2) = y 2
        rw [hz2, hβ_same z y hz0 hz1 hz3]; exact ht
      · simp [F, s31c_pushW0_fun, hz3]
  have hF_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ F z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hdiff := hF_cd.differentiable (by simp) z
      have hproj (k : Fin 4) (hk : k ≠ 2) : v k = 0 := by
        let πk : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
        have hcomp : πk ∘ F = πk := by
          funext w; fin_cases k <;> simp_all [πk, F, s31c_pushW0_fun]
        have hfd := fderiv_comp z πk.differentiableAt hdiff
        rw [hcomp, πk.fderiv] at hfd
        have := congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) hfd
        simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at this
        exact this
      have hv0 : v 0 = 0 := hproj 0 (by decide)
      have hv1 : v 1 = 0 := hproj 1 (by decide)
      have hv3 : v 3 = 0 := hproj 3 (by decide)
      have hv_eq : v = v 2 • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single, hv0, hv1, hv3]
      have hline : HasDerivAt (fun t : ℝ => (F (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2)
          ((1 - β z) + β z * deriv φ (z 2)) 0 := by
        have hEq : (fun t : ℝ => (F (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2) =
            fun t => (1 - β z) * (z 2 + t) + β z * φ (z 2 + t) := by
          funext t
          change (1 - β (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) *
              (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2 +
            β (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) *
              φ ((z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) = _
          rw [hβ_indep2]
          simp [EuclideanSpace.single]
        rw [hEq]
        have h1 : HasDerivAt (fun t : ℝ => (1 - β z) * (z 2 + t)) (1 - β z) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add (z 2)).const_mul (1 - β z)
        have h2 : HasDerivAt (fun t : ℝ => β z * φ (z 2 + t)) (β z * deriv φ (z 2)) 0 := by
          have hd0 : HasDerivAt φ (deriv φ (z 2 + 0)) (z 2 + 0) :=
            (hφ_cd.differentiable (by simp) _).hasDerivAt
          have hc := hd0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (z 2))
          simpa using hc.const_mul (β z)
        exact h1.fun_add h2
      have hchain : HasDerivAt (fun t : ℝ => (F (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2)
          ((fderiv ℝ F z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2) 0 := by
        let π2 : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
        have hg : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
            (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))).const_add z
        have h0 : z + (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = z := by simp
        have hF0 : HasFDerivAt (π2 ∘ F) (π2.comp (fderiv ℝ F z)) (z + (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := by
          rw [h0]; exact π2.hasFDerivAt.comp z hdiff.hasFDerivAt
        exact hF0.comp_hasDerivAt 0 hg
      have he2 : (fderiv ℝ F z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2 = (1 - β z) + β z * deriv φ (z 2) :=
        hchain.unique hline
      have hprod : v 2 * ((1 - β z) + β z * deriv φ (z 2)) = 0 := by
        have := congrArg (fun w : Euc4 => w 2) hv
        rw [hv_eq, map_smul, PiLp.smul_apply, smul_eq_mul, he2] at this
        simpa using this
      have hpos : 0 < (1 - β z) + β z * deriv φ (z 2) := by
        have hdt := hφ_d (z 2); have hb := hβ_bnd z
        by_cases h0 : β z = 0
        · rw [h0]; norm_num
        · have hbp : 0 < β z := lt_of_le_of_ne hb.1 (Ne.symm h0); nlinarith
      have hv2 : v 2 = 0 := (mul_eq_zero.mp hprod).resolve_right hpos.ne'
      rw [hv_eq, hv2, zero_smul]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact s31c_smoothEucDiffeo_of_bijective F hF_cd hF_bij hF_fd

lemma s31c_pushW0_apply {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ a₀ → φ t = t) (hφ_ge : ∀ t, b₀ ≤ t → φ t = t)
    (β : Euc4 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ z, 0 ≤ β z ∧ β z ≤ 1)
    (hβ_indep2 : ∀ z (t : ℝ), β (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = β z) (z : Euc4) :
    (s31c_pushW0 hab φ hφ_cd hφ_d hφ_le hφ_ge β hβ_cd hβ_bnd hβ_indep2).toEquiv z =
      WithLp.toLp 2 ![z 0, z 1, (1 - β z) * z 2 + β z * φ (z 2), z 3] := rfl

def s31c_pushR_fun (φ : ℝ → ℝ) (β : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  euc2ProdToEuc4 (if ‖u‖ = 0 then u else (((1 - β w) * ‖u‖ + β w * φ ‖u‖) / ‖u‖) • u, w)

/-- **4D Radial `r = ‖euc4FstCLM z‖` Smooth Box Diffeomorphism (`s31c_pushR`)**:
Fixes `euc4SndCLM z` and the direction of `euc4FstCLM z` identically, mapping
`‖euc4FstCLM z‖ ↦ (1 - β(euc4SndCLM z)) * ‖euc4FstCLM z‖ + β(euc4SndCLM z) * φ(‖euc4FstCLM z‖)`
for `0 < r₁ < r₂`. -/
def s31c_pushR {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ r₁ → φ t = t) (hφ_ge : ∀ t, r₂ ≤ t → φ t = t)
    (β : Euc 2 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ w, 0 ≤ β w ∧ β w ≤ 1) :
    SmoothEucDiffeo 4 := by
  let gR : Euc 2 → ℝ → ℝ := fun w r => (1 - β w) * r + β w * φ r
  let F : Euc4 → Euc4 := s31c_pushR_fun φ β
  have hF_id_small : ∀ z : Euc4, ‖euc4FstCLM z‖ ≤ r₁ → F z = z := fun z hz => by
    dsimp only [F, s31c_pushR_fun]
    by_cases h0 : ‖euc4FstCLM z‖ = 0
    · simp only [h0, ↓reduceIte]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    · simp only [h0, ↓reduceIte]
      have hg : (1 - β (euc4SndCLM z)) * ‖euc4FstCLM z‖ + β (euc4SndCLM z) * φ ‖euc4FstCLM z‖ = ‖euc4FstCLM z‖ := by
        rw [hφ_le _ hz]; ring
      rw [hg, div_self h0, one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hgR_pos : ∀ w r, 0 < r → 0 < gR w r := fun w r hr => by
    have hsm := (s31c_blend1D_bijective hr₁₂ (hβ_bnd w).1 (hβ_bnd w).2 hφ_cd hφ_d hφ_le hφ_ge).1
    have h0 : gR w 0 = 0 := by dsimp only [gR]; rw [hφ_le 0 hr₁.le]; ring
    rw [← h0]; exact hsm hr
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hlt : ‖euc4FstCLM z‖ < r₁
    · have hev : F =ᶠ[𝓝 z] id := by
        filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt] with w hw
        exact hF_id_small w hw.le
      exact contDiffAt_id.congr_of_eventuallyEq hev
    · have hpos : 0 < ‖euc4FstCLM z‖ := lt_of_lt_of_le hr₁ (not_lt.mp hlt)
      have hne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp hpos
      let F_nz : Euc4 → Euc4 := fun w =>
        euc2ProdToEuc4 ((gR (euc4SndCLM w) ‖euc4FstCLM w‖ / ‖euc4FstCLM w‖) • euc4FstCLM w, euc4SndCLM w)
      have hev : F =ᶠ[𝓝 z] F_nz := by
        filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hpos] with w hw
        dsimp only [F, s31c_pushR_fun, F_nz, gR]
        rw [ite_eq_right (ne_of_gt hw)]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hnorm_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) z :=
        (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
      have hβz_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => β (euc4SndCLM w)) z :=
        (hβ_cd.comp euc4SndCLM.contDiff).contDiffAt
      have hg_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => gR (euc4SndCLM w) ‖euc4FstCLM w‖) z :=
        ((contDiffAt_const.sub hβz_cd).mul hnorm_cd).add
          (hβz_cd.mul (hφ_cd.contDiffAt.comp z hnorm_cd))
      have hsc_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => gR (euc4SndCLM w) ‖euc4FstCLM w‖ / ‖euc4FstCLM w‖) z :=
        hg_cd.div hnorm_cd hpos.ne'
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
        ((hsc_cd.smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)
  have hF_snd : ∀ z : Euc4, euc4SndCLM (F z) = euc4SndCLM z := fun z => by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hF_fst_norm : ∀ z : Euc4, ‖euc4FstCLM (F z)‖ = gR (euc4SndCLM z) ‖euc4FstCLM z‖ := fun z => by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    by_cases h0 : ‖euc4FstCLM z‖ = 0
    · simp only [h0, ↓reduceIte]
      dsimp only [gR]; rw [hφ_le 0 hr₁.le]; simp
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < ‖euc4FstCLM z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hgpos : 0 < gR (euc4SndCLM z) ‖euc4FstCLM z‖ := hgR_pos _ _ hpos
      change ‖(gR (euc4SndCLM z) ‖euc4FstCLM z‖ / ‖euc4FstCLM z‖) • euc4FstCLM z‖ = _
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hgpos.le hpos.le), div_mul_cancel₀ _ h0]
  have hF_bij : Function.Bijective F := by
    constructor
    · intro z₁ z₂ hEq
      have hw : euc4SndCLM z₁ = euc4SndCLM z₂ := by
        rw [← hF_snd z₁, ← hF_snd z₂, hEq]
      have hn : ‖euc4FstCLM z₁‖ = ‖euc4FstCLM z₂‖ := by
        have h := congrArg (fun v => ‖euc4FstCLM v‖) hEq
        rw [hF_fst_norm, hF_fst_norm, hw] at h
        exact (s31c_blend1D_bijective hr₁₂ (hβ_bnd (euc4SndCLM z₂)).1 (hβ_bnd (euc4SndCLM z₂)).2
          hφ_cd hφ_d hφ_le hφ_ge).2.1 h
      have hfst : euc4FstCLM z₁ = euc4FstCLM z₂ := by
        by_cases h0 : ‖euc4FstCLM z₁‖ = 0
        · have h0' : ‖euc4FstCLM z₂‖ = 0 := hn.symm.trans h0
          rw [norm_eq_zero.mp h0, norm_eq_zero.mp h0']
        · have h0' : ‖euc4FstCLM z₂‖ ≠ 0 := hn ▸ h0
          have hpos : 0 < ‖euc4FstCLM z₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0')
          have hgpos : 0 < gR (euc4SndCLM z₂) ‖euc4FstCLM z₂‖ := hgR_pos _ _ hpos
          have hf := congrArg euc4FstCLM hEq
          have hf1 : euc4FstCLM (F z₁) = (gR (euc4SndCLM z₁) ‖euc4FstCLM z₁‖ / ‖euc4FstCLM z₁‖) • euc4FstCLM z₁ := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_right h0]
          have hf2 : euc4FstCLM (F z₂) = (gR (euc4SndCLM z₂) ‖euc4FstCLM z₂‖ / ‖euc4FstCLM z₂‖) • euc4FstCLM z₂ := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_right h0']
          rw [hf1, hf2, hw, hn] at hf
          exact smul_right_injective (Euc 2) (div_pos hgpos hpos).ne' hf
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      change euc2ProdToEuc4 (euc4FstCLM z₁, euc4SndCLM z₁) = euc2ProdToEuc4 (euc4FstCLM z₂, euc4SndCLM z₂)
      rw [hfst, hw]
    · intro y
      let w := euc4SndCLM y
      let u_y := euc4FstCLM y
      by_cases h0 : ‖u_y‖ = 0
      · refine ⟨y, hF_id_small y (by rw [h0]; exact hr₁.le)⟩
      · have hypos : 0 < ‖u_y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        obtain ⟨r, hr⟩ := (s31c_blend1D_bijective hr₁₂ (hβ_bnd w).1 (hβ_bnd w).2
          hφ_cd hφ_d hφ_le hφ_ge).2.2 ‖u_y‖
        have hrpos : 0 < r := by
          have hsm := (s31c_blend1D_bijective hr₁₂ (hβ_bnd w).1 (hβ_bnd w).2
            hφ_cd hφ_d hφ_le hφ_ge).1
          have h0g : gR w 0 = 0 := by dsimp only [gR]; rw [hφ_le 0 hr₁.le]; ring
          by_contra hle
          have := hsm.monotone (not_lt.mp hle)
          linarith
        let u : Euc 2 := (r / ‖u_y‖) • u_y
        have hun : ‖u‖ = r := by
          dsimp only [u]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrpos.le hypos.le), div_mul_cancel₀ _ h0]
        let z : Euc4 := euc2ProdToEuc4 (u, w)
        have hzf : euc4FstCLM z = u := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hzs : euc4SndCLM z = w := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).2 = w; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨z, ?_⟩
        dsimp only [F, s31c_pushR_fun]
        rw [hzf, hzs, hun, ite_eq_right hrpos.ne']
        change euc2ProdToEuc4 ((gR w r / r) • u, w) = y
        change gR w r = ‖u_y‖ at hr
        rw [hr]
        have heq_u : (‖u_y‖ / r) • u = u_y := by
          dsimp only [u]; rw [smul_smul]; field_simp [hrpos.ne', h0]; simp
        rw [heq_u]
        exact euc2ProdToEuc4_euc4ToEuc2Prod y
  have hF_fd : ∀ z : Euc4, Function.Bijective (fderiv ℝ F z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ F z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hdiff := hF_cd.differentiable (by simp) z
      have hv_snd : euc4SndCLM v = 0 := by
        have hcomp : euc4SndCLM ∘ F = euc4SndCLM := funext hF_snd
        have hfd := fderiv_comp z euc4SndCLM.differentiableAt hdiff
        rw [hcomp, euc4SndCLM.fderiv] at hfd
        have := congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) hfd
        simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at this
        exact this
      by_cases hlt : ‖euc4FstCLM z‖ < r₁
      · have hev : F =ᶠ[𝓝 z] id := by
          filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hlt] with w hw
          exact hF_id_small w hw.le
        rw [hev.fderiv_eq, fderiv_id] at hv
        simpa using hv
      · have hrpos : 0 < ‖euc4FstCLM z‖ := lt_of_lt_of_le hr₁ (not_lt.mp hlt)
        let u := euc4FstCLM z
        let w := euc4SndCLM z
        let v₁ := euc4FstCLM v
        have hcurve_snd (t : ℝ) : euc4SndCLM (z + t • v) = w := by
          rw [map_add, map_smul, hv_snd, smul_zero, add_zero]
        have hcurve_fst (t : ℝ) : euc4FstCLM (z + t • v) = u + t • v₁ := by
          rw [map_add, map_smul]
        have hchain : HasDerivAt (fun t : ℝ => euc4FstCLM (F (z + t • v))) 0 0 := by
          have hg : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
          have h0 : z + (0 : ℝ) • v = z := by simp
          have hF0 : HasFDerivAt (euc4FstCLM ∘ F) (euc4FstCLM.comp (fderiv ℝ F z)) (z + (0 : ℝ) • v) := by
            rw [h0]; exact euc4FstCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
          have hc := hF0.comp_hasDerivAt 0 hg
          have hval : (euc4FstCLM.comp (fderiv ℝ F z)) v = 0 := by simp [hv]
          rw [hval] at hc
          exact hc
        have hnorm_d : HasDerivAt (fun t : ℝ => ‖u + t • v₁‖) (@inner ℝ _ _ u v₁ / ‖u‖) 0 := by
          have hsq : HasDerivAt (fun t : ℝ => ‖u + t • v₁‖ ^ 2) (2 * @inner ℝ _ _ u v₁) 0 := by
            have hEq : (fun t : ℝ => ‖u + t • v₁‖ ^ 2) =
                fun t => ‖u‖ ^ 2 + 2 * @inner ℝ _ _ u v₁ * t + ‖v₁‖ ^ 2 * t ^ 2 := by
              funext t
              rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
              ring
            rw [hEq]
            have h1 : HasDerivAt (fun t : ℝ => ‖u‖ ^ 2 + 2 * @inner ℝ _ _ u v₁ * t) (2 * @inner ℝ _ _ u v₁) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * @inner ℝ _ _ u v₁)).const_add (‖u‖ ^ 2)
            have h2 : HasDerivAt (fun t : ℝ => ‖v₁‖ ^ 2 * t ^ 2) 0 0 := by
              simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖v₁‖ ^ 2)
            simpa using h1.fun_add h2
          have h0sq : ‖u + (0 : ℝ) • v₁‖ ^ 2 = ‖u‖ ^ 2 := by simp
          have hsqrt0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖u + (0 : ℝ) • v₁‖ ^ 2))) (‖u + (0 : ℝ) • v₁‖ ^ 2) := by
            rw [h0sq]; exact Real.hasDerivAt_sqrt (by positivity : ‖u‖ ^ 2 ≠ 0)
          have hsqrt := hsqrt0.comp (0 : ℝ) hsq
          have hrew : (Real.sqrt ∘ fun t : ℝ => ‖u + t • v₁‖ ^ 2) = fun t => ‖u + t • v₁‖ := by
            funext t; exact Real.sqrt_sq (norm_nonneg _)
          rw [hrew, h0sq, Real.sqrt_sq (norm_nonneg u)] at hsqrt
          convert hsqrt using 1; field_simp [hrpos.ne']
        have hdg : HasDerivAt (gR w) ((1 - β w) + β w * deriv φ ‖u‖) ‖u‖ := by
          have h1 : HasDerivAt (fun s : ℝ => (1 - β w) * s) (1 - β w) ‖u‖ := by
            simpa using (hasDerivAt_id ‖u‖).const_mul (1 - β w)
          have h2 : HasDerivAt (fun s : ℝ => β w * φ s) (β w * deriv φ ‖u‖) ‖u‖ :=
            ((hφ_cd.differentiable (by simp) ‖u‖).hasDerivAt).const_mul (β w)
          exact h1.fun_add h2
        have hdg_pos : 0 < (1 - β w) + β w * deriv φ ‖u‖ := by
          have hdt := hφ_d ‖u‖; have hb := hβ_bnd w
          by_cases h0 : β w = 0
          · rw [h0]; norm_num
          · have hbp : 0 < β w := lt_of_le_of_ne hb.1 (Ne.symm h0); nlinarith
        have hF_norm_curve : (fun t : ℝ => ‖euc4FstCLM (F (z + t • v))‖) =
            fun t => gR w ‖u + t • v₁‖ := by
          funext t; rw [hF_fst_norm, hcurve_snd, hcurve_fst]
        have h0u : ‖u + (0 : ℝ) • v₁‖ = ‖u‖ := by simp
        have hdg0 : HasDerivAt (gR w) ((1 - β w) + β w * deriv φ ‖u‖) ‖u + (0 : ℝ) • v₁‖ := by
          rwa [h0u]
        have hcomp_norm : HasDerivAt (fun t : ℝ => ‖euc4FstCLM (F (z + t • v))‖)
            (((1 - β w) + β w * deriv φ ‖u‖) * (@inner ℝ _ _ u v₁ / ‖u‖)) 0 := by
          rw [hF_norm_curve]
          exact hdg0.comp (0 : ℝ) hnorm_d
        have hF_norm_zero : HasDerivAt (fun t : ℝ => ‖euc4FstCLM (F (z + t • v))‖) 0 0 := by
          have hFz_ne : euc4FstCLM (F z) ≠ 0 := by
            rw [← norm_pos_iff, hF_fst_norm]; exact hgR_pos w ‖u‖ hrpos
          have h0 : euc4FstCLM (F (z + (0 : ℝ) • v)) = euc4FstCLM (F z) := by simp
          have hFz0_ne : euc4FstCLM (F (z + (0 : ℝ) • v)) ≠ 0 := by rwa [h0]
          have hdn := ((contDiffAt_norm ℝ hFz0_ne : ContDiffAt ℝ ∞ norm _).differentiableAt (by simp)).hasFDerivAt
          have hc := hdn.comp_hasDerivAt 0 hchain
          change HasDerivAt (norm ∘ fun t : ℝ => euc4FstCLM (F (z + t • v))) 0 0
          simpa using hc
        have hmul0 := hcomp_norm.unique hF_norm_zero
        have hinner0 : @inner ℝ _ _ u v₁ = 0 := by
          have hdiv0 : @inner ℝ _ _ u v₁ / ‖u‖ = 0 := (mul_eq_zero.mp hmul0).resolve_left hdg_pos.ne'
          exact (div_eq_zero_iff.mp hdiv0).resolve_right hrpos.ne'
        have hnorm_d0 : HasDerivAt (fun t : ℝ => ‖u + t • v₁‖) 0 0 := by
          simpa [hinner0] using hnorm_d
        have hsc_d0 : HasDerivAt (fun t : ℝ => gR w ‖u + t • v₁‖ / ‖u + t • v₁‖) 0 0 := by
          have hnum : HasDerivAt (fun t : ℝ => gR w ‖u + t • v₁‖) 0 0 := by
            have hc := hdg0.comp (0 : ℝ) hnorm_d0
            change HasDerivAt (gR w ∘ fun t : ℝ => ‖u + t • v₁‖) 0 0
            simpa using hc
          have hq := hnum.fun_div hnorm_d0 (by rw [h0u]; exact hrpos.ne')
          simpa using hq
        have hlin_d : HasDerivAt (fun t : ℝ => u + t • v₁) v₁ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₁).const_add u
        have hsmul_d : HasDerivAt (fun t : ℝ => (gR w ‖u + t • v₁‖ / ‖u + t • v₁‖) • (u + t • v₁))
            ((gR w ‖u‖ / ‖u‖) • v₁) 0 := by
          have h0 := hsc_d0.fun_smul hlin_d
          simpa [h0u] using h0
        have hev_fst : (fun t : ℝ => euc4FstCLM (F (z + t • v))) =ᶠ[𝓝 (0 : ℝ)]
            fun t => (gR w ‖u + t • v₁‖ / ‖u + t • v₁‖) • (u + t • v₁) := by
          have hcont_t : Continuous (fun t : ℝ => ‖u + t • v₁‖) :=
            (continuous_const.add (continuous_id.smul continuous_const)).norm
          filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) hcont_t).mem_nhds
            (by show (0 : ℝ) < ‖u + (0 : ℝ) • v₁‖; rw [h0u]; exact hrpos)] with t ht
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hcurve_fst, hcurve_snd, ite_eq_right (ne_of_gt ht)]
        have hv1_smul0 : (gR w ‖u‖ / ‖u‖) • v₁ = 0 :=
          (hsmul_d.congr_of_eventuallyEq hev_fst).unique hchain
        have hv1 : v₁ = 0 :=
          (smul_eq_zero.mp hv1_smul0).resolve_left (div_pos (hgR_pos w ‖u‖ hrpos) hrpos).ne'
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
        change euc2ProdToEuc4 (v₁, euc4SndCLM v) = 0
        rw [hv1, hv_snd]; exact map_zero euc2ProdToEuc4CLM
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact s31c_smoothEucDiffeo_of_bijective F hF_cd hF_bij hF_fd

lemma s31c_pushR_apply {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ r₁ → φ t = t) (hφ_ge : ∀ t, r₂ ≤ t → φ t = t)
    (β : Euc 2 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ w, 0 ≤ β w ∧ β w ≤ 1)
    (z : Euc4) :
    (s31c_pushR hr₁ hr₁₂ φ hφ_cd hφ_d hφ_le hφ_ge β hβ_cd hβ_bnd).toEquiv z =
      s31c_pushR_fun φ β z := rfl

lemma s31c_pushR_apply_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ r₁ → φ t = t) (hφ_ge : ∀ t, r₂ ≤ t → φ t = t)
    (β : Euc 2 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ w, 0 ≤ β w ∧ β w ≤ 1)
    (z : Euc4) (hz : 0 < ‖euc4FstCLM z‖) :
    (s31c_pushR hr₁ hr₁₂ φ hφ_cd hφ_d hφ_le hφ_ge β hβ_cd hβ_bnd).toEquiv z =
      euc2ProdToEuc4 ((((1 - β (euc4SndCLM z)) * ‖euc4FstCLM z‖ +
          β (euc4SndCLM z) * φ ‖euc4FstCLM z‖) / ‖euc4FstCLM z‖) • euc4FstCLM z,
        euc4SndCLM z) := by
  rw [s31c_pushR_apply, s31c_pushR_fun, ite_eq_right hz.ne']

lemma s31c_pushR_fst_norm {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ r₁ → φ t = t) (hφ_ge : ∀ t, r₂ ≤ t → φ t = t)
    (β : Euc 2 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ w, 0 ≤ β w ∧ β w ≤ 1)
    (z : Euc4) :
    ‖euc4FstCLM ((s31c_pushR hr₁ hr₁₂ φ hφ_cd hφ_d hφ_le hφ_ge β hβ_cd hβ_bnd).toEquiv z)‖ =
      (1 - β (euc4SndCLM z)) * ‖euc4FstCLM z‖ + β (euc4SndCLM z) * φ ‖euc4FstCLM z‖ := by
  rw [s31c_pushR_apply, s31c_pushR_fun]
  by_cases h0 : ‖euc4FstCLM z‖ = 0
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_left h0, h0, hφ_le 0 hr₁.le]; ring
  · have hpos : 0 < ‖euc4FstCLM z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, ite_eq_right h0]
    have hsm := (s31c_blend1D_bijective hr₁₂ (hβ_bnd (euc4SndCLM z)).1 (hβ_bnd (euc4SndCLM z)).2
      hφ_cd hφ_d hφ_le hφ_ge).1
    have h0g : (1 - β (euc4SndCLM z)) * 0 + β (euc4SndCLM z) * φ 0 = 0 := by
      rw [hφ_le 0 hr₁.le]; ring
    have hgpos : 0 < (1 - β (euc4SndCLM z)) * ‖euc4FstCLM z‖ + β (euc4SndCLM z) * φ ‖euc4FstCLM z‖ := by
      rw [← h0g]; exact hsm hpos
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hgpos.le hpos.le), div_mul_cancel₀ _ h0]

lemma s31c_pushR_snd {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ r₁ → φ t = t) (hφ_ge : ∀ t, r₂ ≤ t → φ t = t)
    (β : Euc 2 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ w, 0 ≤ β w ∧ β w ≤ 1)
    (z : Euc4) :
    euc4SndCLM ((s31c_pushR hr₁ hr₁₂ φ hφ_cd hφ_d hφ_le hφ_ge β hβ_cd hβ_bnd).toEquiv z) =
      euc4SndCLM z := by
  rw [s31c_pushR_apply, s31c_pushR_fun]
  change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma s31c_pushR_eq_self {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_d : ∀ t, 0 < deriv φ t)
    (hφ_le : ∀ t, t ≤ r₁ → φ t = t) (hφ_ge : ∀ t, r₂ ≤ t → φ t = t)
    (β : Euc 2 → ℝ) (hβ_cd : ContDiff ℝ ∞ β) (hβ_bnd : ∀ w, 0 ≤ β w ∧ β w ≤ 1)
    {z : Euc4} (hz : β (euc4SndCLM z) = 0 ∨ ‖euc4FstCLM z‖ ≤ r₁ ∨ r₂ ≤ ‖euc4FstCLM z‖) :
    (s31c_pushR hr₁ hr₁₂ φ hφ_cd hφ_d hφ_le hφ_ge β hβ_cd hβ_bnd).toEquiv z = z := by
  rw [s31c_pushR_apply, s31c_pushR_fun]
  by_cases h0 : ‖euc4FstCLM z‖ = 0
  · rw [ite_eq_left h0]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
  · rw [ite_eq_right h0]
    have hg : (1 - β (euc4SndCLM z)) * ‖euc4FstCLM z‖ + β (euc4SndCLM z) * φ ‖euc4FstCLM z‖ =
        ‖euc4FstCLM z‖ := by
      rcases hz with hβ | hle | hge
      · rw [hβ]; ring
      · rw [hφ_le _ hle]; ring
      · rw [hφ_ge _ hge]; ring
    rw [hg, div_self h0, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z

end S31C4DBoxDiffeos

/-! ## Section 3: 3-Step Sard Box Clearing & One-Sided `w₁ > 0` Box Clearing -/

section S31CBoxClearing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Every point of `SphereS2` is hit by either `sphereS2HemispherePlus` or `-sphereS2HemispherePlus`. -/
private lemma s31c_sphereS2_covered_by_two_charts (y : SphereS2) :
    (∃ u : Euc 2, sphereS2HemispherePlus u = y.1) ∨
    (∃ u : Euc 2, -sphereS2HemispherePlus u = y.1) := by
  have hy_sq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
    have hn : ‖y.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp y.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  by_cases hneg : y.1 2 = -1
  · right
    refine ⟨0, ?_⟩
    have h01 : y.1 0 = 0 ∧ y.1 1 = 0 := by
      have : y.1 0 ^ 2 + y.1 1 ^ 2 = 0 := by nlinarith
      exact ⟨by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)],
             by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]⟩
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, hneg, h01.1, h01.2]
  · left
    have hgt : -1 < y.1 2 := lt_of_le_of_ne (by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]) (Ne.symm hneg)
    have hp : 0 < 1 + y.1 2 := by linarith
    let u : Euc 2 := WithLp.toLp 2 ![y.1 0 / (1 + y.1 2), y.1 1 / (1 + y.1 2)]
    refine ⟨u, ?_⟩
    have hden : stereoDenom u = 2 / (1 + y.1 2) := by
      unfold stereoDenom
      change 1 + (y.1 0 / (1 + y.1 2)) ^ 2 + (y.1 1 / (1 + y.1 2)) ^ 2 = 2 / (1 + y.1 2)
      field_simp [hp.ne']
      nlinarith
    ext i; fin_cases i
    · change 2 * (y.1 0 / (1 + y.1 2)) / stereoDenom u = y.1 0
      rw [hden]; field_simp [hp.ne']
    · change 2 * (y.1 1 / (1 + y.1 2)) / stereoDenom u = y.1 1
      rw [hden]; field_simp [hp.ne']
    · change (1 - (y.1 0 / (1 + y.1 2)) ^ 2 - (y.1 1 / (1 + y.1 2)) ^ 2) / stereoDenom u = y.1 2
      rw [hden]; field_simp [hp.ne']; nlinarith

set_option maxHeartbeats 800000 in
/-- **3-Step Sard Box Clearing (`s31c_clear_box_sard`)**:
Given any `S : CInfFramedSphere M K_obs`, an open `U ⊆ Euc4`, a smooth regular injective chart
`Φ : U → M`, and a target slice `{‖u‖ = 1, c₀ ≤ w₀ ≤ d₀, c₁ ≤ w₁ ≤ d₁}` strictly inside an open
box `B_box = {r_lo < ‖u‖ < r_hi, a₀ < w₀ < b₀, a₁ < w₁ < b₁}` whose closed box `K_box ⊆ U`,
constructs a `SmoothDiffeo4D M` equal to `id` outside `Φ '' B_box`, preserving `Φ '' B_box`,
such that `Ψ ∘ S.core` is 100% disjoint from `Φ '' {‖u‖ = 1, c₀ ≤ w₀ ≤ d₀, c₁ ≤ w₁ ≤ d₁}`! -/
theorem s31c_clear_box_sard {K_obs : Set M} (S : CInfFramedSphere M K_obs)
    {U : Set Euc4} {Φ : Euc4 → M}
    (hU_open : IsOpen U)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : Set.InjOn Φ U)
    {r_lo r_hi a₀ c₀ d₀ b₀ a₁ c₁ d₁ b₁ : ℝ}
    (hr_lo_pos : 0 < r_lo) (hr_lo1 : r_lo < 1) (hr_1hi : 1 < r_hi)
    (ha₀c₀ : a₀ < c₀) (hc₀d₀ : c₀ < d₀) (hd₀b₀ : d₀ < b₀)
    (ha₁c₁ : a₁ < c₁) (hc₁d₁ : c₁ < d₁) (hd₁b₁ : d₁ < b₁)
    (hK_sub : {z : Euc4 | r_lo ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ r_hi ∧
      a₀ ≤ z 2 ∧ z 2 ≤ b₀ ∧ a₁ ≤ z 3 ∧ z 3 ≤ b₁} ⊆ U) :
    let B_box : Set Euc4 := {z : Euc4 | r_lo < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < r_hi ∧
      a₀ < z 2 ∧ z 2 < b₀ ∧ a₁ < z 3 ∧ z 3 < b₁}
    let K_tgt : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ = 1 ∧ c₀ ≤ z 2 ∧ z 2 ≤ d₀ ∧ c₁ ≤ z 3 ∧ z 3 ≤ d₁}
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ Φ '' B_box → Ψ x = x) ∧
      MapsTo Ψ (Φ '' B_box) (Φ '' B_box) ∧
      Disjoint (Set.range (Ψ ∘ S.core)) (Φ '' K_tgt) := by
  intro B_box K_tgt
  let K_box : Set Euc4 := {z : Euc4 | r_lo ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ r_hi ∧
    a₀ ≤ z 2 ∧ z 2 ≤ b₀ ∧ a₁ ≤ z 3 ∧ z 3 ≤ b₁}
  have hB_open : IsOpen B_box :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter <|
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter <|
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter <|
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter <|
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).inter
              (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const)
  have hBK : B_box ⊆ K_box := fun _ hz =>
    ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.1.le, hz.2.2.2.2.2.le⟩
  have hK_cpt : IsCompact K_box := by
    let R : ℝ := r_hi + max |a₀| |b₀| + max |a₁| |b₁| + 1
    have hsub : K_box ⊆ Metric.closedBall (0 : Euc4) R := by
      intro z hz; rw [mem_closedBall_zero_iff]
      have h2 : |z 2| ≤ max |a₀| |b₀| := by
        rw [abs_le]; constructor
        · linarith [neg_abs_le a₀, le_max_left |a₀| |b₀|, hz.2.2.1]
        · linarith [le_abs_self b₀, le_max_right |a₀| |b₀|, hz.2.2.2.1]
      have h3 : |z 3| ≤ max |a₁| |b₁| := by
        rw [abs_le]; constructor
        · linarith [neg_abs_le a₁, le_max_left |a₁| |b₁|, hz.2.2.2.2.1]
        · linarith [le_abs_self b₁, le_max_right |a₁| |b₁|, hz.2.2.2.2.2]
      have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have h2sq : z 2 ^ 2 ≤ (max |a₀| |b₀|) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2)]
      have h3sq : z 3 ^ 2 ≤ (max |a₁| |b₁|) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
      have hR_nn : 0 ≤ R := by dsimp only [R]; linarith [abs_nonneg a₀, le_max_left |a₀| |b₀|, abs_nonneg a₁, le_max_left |a₁| |b₁|]
      have hsq_le : ‖z‖ ^ 2 ≤ R ^ 2 := by
        rw [hsq]
        have ha : 0 ≤ max |a₀| |b₀| := le_trans (abs_nonneg a₀) (le_max_left _ _)
        have hb : 0 ≤ max |a₁| |b₁| := le_trans (abs_nonneg a₁) (le_max_left _ _)
        dsimp only [R]; nlinarith [hz.1, hz.2.1]
      nlinarith [norm_nonneg z]
    have hcl : IsClosed K_box :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter <|
        (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter <|
          (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous).inter <|
            (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const).inter <|
              (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).inter
                (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const)
    exact (isCompact_closedBall (0 : Euc4) R).of_isClosed_subset hcl hsub
  -- Obtain smooth open inverse `inv : Φ '' W → W` on an open neighborhood `W` of `K_box`!
  obtain ⟨W, inv, hW_open, hK_W, hW_U, _, hΦW_open, hinv_cd, hleft, hright⟩ :=
    exists_open_diffeo_of_compact_injOn hU_open hK_cpt hK_sub hΦ_cd hΦ_bij (hΦ_inj.mono hK_sub)
  -- Step 0 (Sard `2 < 3`): find `(r*, w₀*, w₁*)` in open box avoiding `π(S.core)`!
  let π3 : Euc4 → Euc 3 := fun z => WithLp.toLp 2 ![‖euc4FstCLM z‖, z 2, z 3]
  have hπ3_cd : ContDiffOn ℝ ∞ π3 {z : Euc4 | 0 < ‖euc4FstCLM z‖} := by
    intro z hz
    have hne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp hz
    have hcd_n : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖euc4FstCLM w‖) z :=
      (contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mpr fun i => ?_)).contDiffWithinAt
    fin_cases i
    · exact hcd_n
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
  -- Shrink `W` to `W₀ := W ∩ {0 < ‖euc4FstCLM z‖}` (still open and containing `K_box`):
  let W₀ : Set Euc4 := W ∩ {z : Euc4 | 0 < ‖euc4FstCLM z‖}
  have hW₀_open : IsOpen W₀ := hW_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hK_W₀ : K_box ⊆ W₀ := fun z hz => ⟨hK_W hz, lt_of_lt_of_le hr_lo_pos hz.1⟩
  have hΦW₀_open : IsOpen (Φ '' W₀) := by
    have hEq : Φ '' W₀ = (Φ '' W) ∩ inv ⁻¹' W₀ := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz.1, rfl⟩, by change inv (Φ z) ∈ W₀; rw [hleft z hz.1]; exact hz⟩
      · rintro ⟨hxW, hinv⟩; exact ⟨inv x, hinv, hright x hxW⟩
    rw [hEq]
    exact hinv_cd.continuousOn.isOpen_inter_preimage hΦW_open hW₀_open
  -- Image `π3 '' (inv '' (Set.range S.core ∩ Φ '' W₀))` is covered by two smooth `Euc 2 → Euc 3` maps!
  let γ_pos : Euc 2 → M := fun u => S.extMap (sphereS2HemispherePlus u, 0)
  let γ_neg : Euc 2 → M := fun u => S.extMap (-sphereS2HemispherePlus u, 0)
  have hγp_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ_pos :=
    S.contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff
  have hγn_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ_neg :=
    S.contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.neg.prodMk contDiff_const).contMDiff
  let S_p : Set (Euc 2) := γ_pos ⁻¹' (Φ '' W₀)
  let S_n : Set (Euc 2) := γ_neg ⁻¹' (Φ '' W₀)
  have hSp_open : IsOpen S_p := hΦW₀_open.preimage hγp_sm.continuous
  have hSn_open : IsOpen S_n := hΦW₀_open.preimage hγn_sm.continuous
  have hdiff_p : DifferentiableOn ℝ (π3 ∘ inv ∘ γ_pos) S_p := fun u hu => by
    have hmemW : γ_pos u ∈ Φ '' W := Set.image_mono Set.inter_subset_left hu
    have hinv_u : inv (γ_pos u) ∈ W₀ := by
      rcases hu with ⟨z, hz, hEq⟩; rw [← hEq, hleft z hz.1]; exact hz
    have h1 : ContDiffAt ℝ ∞ (inv ∘ γ_pos) u :=
      contMDiffAt_iff_contDiffAt.mp
        ((hinv_cd.contMDiffAt (hΦW_open.mem_nhds hmemW)).comp u (hγp_sm u))
    have h2 : ContDiffAt ℝ ∞ π3 (inv (γ_pos u)) :=
      hπ3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hinv_u.2)
    exact ((h2.comp u h1).differentiableAt (by simp)).differentiableWithinAt
  have hdiff_n : DifferentiableOn ℝ (π3 ∘ inv ∘ γ_neg) S_n := fun u hu => by
    have hmemW : γ_neg u ∈ Φ '' W := Set.image_mono Set.inter_subset_left hu
    have hinv_u : inv (γ_neg u) ∈ W₀ := by
      rcases hu with ⟨z, hz, hEq⟩; rw [← hEq, hleft z hz.1]; exact hz
    have h1 : ContDiffAt ℝ ∞ (inv ∘ γ_neg) u :=
      contMDiffAt_iff_contDiffAt.mp
        ((hinv_cd.contMDiffAt (hΦW_open.mem_nhds hmemW)).comp u (hγn_sm u))
    have h2 : ContDiffAt ℝ ∞ π3 (inv (γ_neg u)) :=
      hπ3_cd.contDiffAt ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hinv_u.2)
    exact ((h2.comp u h1).differentiableAt (by simp)).differentiableWithinAt
  have hvol0 : volume ((π3 ∘ inv ∘ γ_pos) '' S_p ∪ (π3 ∘ inv ∘ γ_neg) '' S_n) = 0 :=
    measure_union_null (volume_image_eq_zero_of_lt (by decide : 2 < 3) hdiff_p)
      (volume_image_eq_zero_of_lt (by decide : 2 < 3) hdiff_n)
  -- Open 3D box `Q_open := (r_lo, r_hi) × (a₀, b₀) × (a₁, b₁)` in `Euc 3` has positive measure!
  let Q_open : Set (Euc 3) := {q : Euc 3 | r_lo < q 0 ∧ q 0 < r_hi ∧ a₀ < q 1 ∧ q 1 < b₀ ∧ a₁ < q 2 ∧ q 2 < b₁}
  have hQ_open : IsOpen Q_open :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter <|
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const).inter <|
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter <|
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const).inter <|
            (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
              (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const)
  have hQ_ne : Q_open.Nonempty :=
    ⟨WithLp.toLp 2 ![(1 : ℝ), (c₀ + d₀) / 2, (c₁ + d₁) / 2],
      by simp [Q_open]; exact ⟨hr_lo1, hr_1hi, by linarith, by linarith, by linarith, by linarith⟩⟩
  have hQ_not_sub : ¬ Q_open ⊆ (π3 ∘ inv ∘ γ_pos) '' S_p ∪ (π3 ∘ inv ∘ γ_neg) '' S_n := fun hsub =>
    (hQ_open.measure_ne_zero volume hQ_ne) (measure_mono_null hsub hvol0)
  obtain ⟨q_star, hq_star_Q, hq_star_not⟩ := Set.not_subset.mp hQ_not_sub
  set r_s : ℝ := q_star 0
  set w₀_s : ℝ := q_star 1
  set w₁_s : ℝ := q_star 2
  -- Show `S.core` avoids `{z ∈ B_box | π3 z = q_star}`, hence by compactness avoids a closed cube around `q_star`!
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hA_cpt : IsCompact (Φ ⁻¹' Set.range S.core ∩ K_box) := by
    have hcl : IsClosed (Φ ⁻¹' Set.range S.core ∩ K_box) := by
      have h1 : IsClosed (K_box ∩ Φ ⁻¹' Set.range S.core) :=
        (hΦ_cd.continuousOn.mono hK_sub).preimage_isClosed_of_isClosed hK_cpt.isClosed
          (isCompact_range S.core.continuous).isClosed
      rwa [Set.inter_comm] at h1
    exact hK_cpt.of_isClosed_subset hcl Set.inter_subset_right
  have hπA_cpt : IsCompact (π3 '' (Φ ⁻¹' Set.range S.core ∩ K_box)) :=
    hA_cpt.image_of_continuousOn
      (hπ3_cd.continuousOn.mono fun z hz => lt_of_lt_of_le hr_lo_pos hz.2.1)
  have hq_not_πA : q_star ∉ π3 '' (Φ ⁻¹' Set.range S.core ∩ K_box) := by
    rintro ⟨z, ⟨⟨y, hyEq⟩, hzK⟩, hπz⟩
    have hzW₀ : z ∈ W₀ := hK_W₀ hzK
    have hinv_y : inv (S.core y) = z := by rw [hyEq, hleft z hzW₀.1]
    have hcore_mem : S.core y ∈ Φ '' W₀ := hyEq ▸ ⟨z, hzW₀, rfl⟩
    rcases s31c_sphereS2_covered_by_two_charts y with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hγ_eq : γ_pos u = S.core y := by
        dsimp only [γ_pos]; rw [hu]; exact S.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
      apply hq_star_not; left
      exact ⟨u, by show γ_pos u ∈ Φ '' W₀; rwa [hγ_eq],
        by change π3 (inv (γ_pos u)) = q_star; rw [hγ_eq, hinv_y, hπz]⟩
    · have hγ_eq : γ_neg u = S.core y := by
        dsimp only [γ_neg]; rw [hu]; exact S.extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
      apply hq_star_not; right
      exact ⟨u, by show γ_neg u ∈ Φ '' W₀; rwa [hγ_eq],
        by change π3 (inv (γ_neg u)) = q_star; rw [hγ_eq, hinv_y, hπz]⟩
  obtain ⟨δ_ball, hδb_pos, hδb_sub⟩ :=
    Metric.isOpen_iff.mp (hQ_open.inter hπA_cpt.isClosed.isOpen_compl) q_star ⟨hq_star_Q, hq_not_πA⟩
  -- Pick `δ > 0` so cube `[r_s - δ, r_s + δ] × [w₀_s - δ, w₀_s + δ] × [w₁_s - δ, w₁_s + δ]` lies in `ball q_star δ_ball`!
  let δ : ℝ := δ_ball / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hCube_in : ∀ r w₀ w₁ : ℝ, |r - r_s| ≤ δ → |w₀ - w₀_s| ≤ δ → |w₁ - w₁_s| ≤ δ →
      (WithLp.toLp 2 ![r, w₀, w₁] : Euc 3) ∈ Q_open ∧
      (WithLp.toLp 2 ![r, w₀, w₁] : Euc 3) ∉ π3 '' (Φ ⁻¹' Set.range S.core ∩ K_box) := by
    intro r w₀ w₁ hr hw₀ hw₁
    apply hδb_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![r, w₀, w₁] : Euc 3) - q_star‖ ^ 2 ≤ 3 * δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : (r - r_s) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (r - r_s)]
      have h2 : (w₀ - w₀_s) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w₀ - w₀_s)]
      have h3 : (w₁ - w₁_s) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w₁ - w₁_s)]
      change (r - r_s) ^ 2 + (w₀ - w₀_s) ^ 2 + (w₁ - w₁_s) ^ 2 ≤ 3 * δ ^ 2
      linarith
    have hδb_sq : 3 * δ ^ 2 < δ_ball ^ 2 := by dsimp only [δ]; nlinarith
    nlinarith [norm_nonneg ((WithLp.toLp 2 ![r, w₀, w₁] : Euc 3) - q_star)]
  have hCube_lo : r_lo < r_s - δ ∧ r_s + δ < r_hi ∧ a₀ < w₀_s - δ ∧ w₀_s + δ < b₀ ∧
      a₁ < w₁_s - δ ∧ w₁_s + δ < b₁ := by
    have h1 := (hCube_in (r_s - δ) (w₀_s - δ) (w₁_s - δ)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos])
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos])
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos])).1
    have h2 := (hCube_in (r_s + δ) (w₀_s + δ) (w₁_s + δ)
      (by rw [add_sub_cancel_left, abs_of_pos hδ_pos])
      (by rw [add_sub_cancel_left, abs_of_pos hδ_pos])
      (by rw [add_sub_cancel_left, abs_of_pos hδ_pos])).1
    exact ⟨h1.1, h2.2.1, h1.2.2.1, h2.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.2.2⟩
  -- Define nested inner intervals in `w₀` and `w₁`:
  let c₀' : ℝ := (2 * a₀ + c₀) / 3
  let c₀'' : ℝ := (a₀ + 2 * c₀) / 3
  let d₀'' : ℝ := (2 * d₀ + b₀) / 3
  let d₀' : ℝ := (d₀ + 2 * b₀) / 3
  let c₁' : ℝ := (a₁ + c₁) / 2
  let d₁' : ℝ := (d₁ + b₁) / 2
  -- **Step 1**: Expand `w₀` from `[w₀_s - δ, w₀_s + δ]` to cover `[c₀', d₀']` inside `(a₀, b₀)`!
  obtain ⟨φ_w₀, hφw₀_cd, hφw₀_d, hφw₀_le, hφw₀_ge, hφw₀_sm, _, hφw₀_lo, hφw₀_hi⟩ :=
    s31c_exists_1dExpandInterval (a := a₀) (b := b₀) (x₁ := w₀_s - δ) (x₂ := w₀_s + δ)
      (y₁ := c₀') (y₂ := d₀') hCube_lo.2.2.1 (by linarith) hCube_lo.2.2.2.1
      (by dsimp only [c₀']; linarith) (by dsimp only [c₀', d₀']; linarith) (by dsimp only [d₀']; linarith)
  let β₁ : Euc4 → ℝ := fun z =>
    s31cBump1D ((r_s - δ) ^ 2) ((r_s - δ / 2) ^ 2) ((r_s + δ / 2) ^ 2) ((r_s + δ) ^ 2) (‖euc4FstCLM z‖ ^ 2) *
    s31cBump1D (w₁_s - δ) (w₁_s - δ / 2) (w₁_s + δ / 2) (w₁_s + δ) (z 3)
  have hnorm_fst_sq_cd : ContDiff ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖ ^ 2) := by
    have hEq : (fun z : Euc4 => ‖euc4FstCLM z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)
  have hβ₁_cd : ContDiff ℝ ∞ β₁ :=
    ((contDiff_s31cBump1D _ _ _ _).comp hnorm_fst_sq_cd).mul
      ((contDiff_s31cBump1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have hβ₁_bnd : ∀ z, 0 ≤ β₁ z ∧ β₁ z ≤ 1 := fun z => by
    have h1 := s31cBump1D_bounds ((r_s - δ) ^ 2) ((r_s - δ / 2) ^ 2) ((r_s + δ / 2) ^ 2) ((r_s + δ) ^ 2) (‖euc4FstCLM z‖ ^ 2)
    have h2 := s31cBump1D_bounds (w₁_s - δ) (w₁_s - δ / 2) (w₁_s + δ / 2) (w₁_s + δ) (z 3)
    dsimp only [β₁]; constructor <;> nlinarith
  have hβ₁_indep2 : ∀ z (t : ℝ), β₁ (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = β₁ z := fun z t => by
    have hf : euc4FstCLM (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = euc4FstCLM z := by
      ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, EuclideanSpace.single]
    have h3 : (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 3 = z 3 := by simp [EuclideanSpace.single]
    dsimp only [β₁]; rw [hf, h3]
  let g₁ : SmoothEucDiffeo 4 :=
    s31c_pushW0 (ha₀c₀.trans (hc₀d₀.trans hd₀b₀)) φ_w₀ hφw₀_cd hφw₀_d hφw₀_le hφw₀_ge β₁ hβ₁_cd hβ₁_bnd hβ₁_indep2
  -- **Step 2**: Expand `w₁` from `[w₁_s - δ/2, w₁_s + δ/2]` to cover `[c₁', d₁']` inside `(a₁, b₁)`!
  obtain ⟨φ_w₁, hφw₁_cd, hφw₁_d, hφw₁_le, hφw₁_ge, hφw₁_sm, _, hφw₁_lo, hφw₁_hi⟩ :=
    s31c_exists_1dExpandInterval (a := a₁) (b := b₁) (x₁ := w₁_s - δ / 2) (x₂ := w₁_s + δ / 2)
      (y₁ := c₁') (y₂ := d₁')
      (by linarith [hCube_lo.2.2.2.2.1]) (by linarith) (by linarith [hCube_lo.2.2.2.2.2])
      (by dsimp only [c₁']; linarith) (by dsimp only [c₁', d₁']; linarith) (by dsimp only [d₁']; linarith)
  let β₂ : Euc4 → ℝ := fun z =>
    s31cBump1D ((r_s - δ / 2) ^ 2) ((r_s - δ / 4) ^ 2) ((r_s + δ / 4) ^ 2) ((r_s + δ / 2) ^ 2) (‖euc4FstCLM z‖ ^ 2) *
    s31cBump1D c₀' c₀'' d₀'' d₀' (z 2)
  have hβ₂_cd : ContDiff ℝ ∞ β₂ :=
    ((contDiff_s31cBump1D _ _ _ _).comp hnorm_fst_sq_cd).mul
      ((contDiff_s31cBump1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  have hβ₂_bnd : ∀ z, 0 ≤ β₂ z ∧ β₂ z ≤ 1 := fun z => by
    have h1 := s31cBump1D_bounds ((r_s - δ / 2) ^ 2) ((r_s - δ / 4) ^ 2) ((r_s + δ / 4) ^ 2) ((r_s + δ / 2) ^ 2) (‖euc4FstCLM z‖ ^ 2)
    have h2 := s31cBump1D_bounds c₀' c₀'' d₀'' d₀' (z 2)
    dsimp only [β₂]; constructor <;> nlinarith
  have hβ₂_indep3 : ∀ z (t : ℝ), β₂ (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = β₂ z := fun z t => by
    have hf : euc4FstCLM (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = euc4FstCLM z := by
      ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, EuclideanSpace.single]
    have h2 : (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 2 = z 2 := by simp [EuclideanSpace.single]
    dsimp only [β₂]; rw [hf, h2]
  let g₂ : SmoothEucDiffeo 4 :=
    s31c_pushW1 (ha₁c₁.trans (hc₁d₁.trans hd₁b₁)) φ_w₁ hφw₁_cd hφw₁_d hφw₁_le hφw₁_ge β₂ hβ₂_cd hβ₂_bnd hβ₂_indep3
  -- **Step 3**: Move `r_s` to `1` inside `(r_lo, r_hi)`!
  obtain ⟨φ_r, hφr_cd, hφr_d, hφr_le, hφr_ge, hφr_sm, _, hφr_mv⟩ :=
    s31c_exists_1dMove hq_star_Q.1 hq_star_Q.2.1 hr_lo1 hr_1hi
  let β₃ : Euc 2 → ℝ := fun w =>
    s31cBump1D c₀'' c₀ d₀ d₀'' (w 0) * s31cBump1D c₁' c₁ d₁ d₁' (w 1)
  have hβ₃_cd : ContDiff ℝ ∞ β₃ :=
    ((contDiff_s31cBump1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      ((contDiff_s31cBump1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hβ₃_bnd : ∀ w, 0 ≤ β₃ w ∧ β₃ w ≤ 1 := fun w => by
    have h1 := s31cBump1D_bounds c₀'' c₀ d₀ d₀'' (w 0)
    have h2 := s31cBump1D_bounds c₁' c₁ d₁ d₁' (w 1)
    dsimp only [β₃]; constructor <;> nlinarith
  let g₃ : SmoothEucDiffeo 4 :=
    s31c_pushR hr_lo_pos (hr_lo1.trans hr_1hi) φ_r hφr_cd hφr_d hφr_le hφr_ge β₃ hβ₃_cd hβ₃_bnd
  -- Compose `g := g₁.trans (g₂.trans g₃)` (so `g z = g₃ (g₂ (g₁ z))`), verify `g = id` outside `B_box`!
  let g : SmoothEucDiffeo 4 := (g₁.trans g₂).trans g₃
  have hg₁_id : ∀ z : Euc4, z ∉ B_box → g₁.toEquiv z = z := fun z hz => by
    rw [s31c_pushW0_apply]
    have hkill : β₁ z = 0 ∨ z 2 ≤ a₀ ∨ b₀ ≤ z 2 := by
      by_contra h; push Not at h
      obtain ⟨hβne, h2lo, h2hi⟩ := h
      have h1_gt : (r_s - δ) ^ 2 < ‖euc4FstCLM z‖ ^ 2 := by
        by_contra hle; push Not at hle
        exact hβne (by dsimp only [β₁]; rw [s31cBump1D_eq_zero_of_le (by nlinarith [hCube_lo.1]) hle, zero_mul])
      have h1_lt : ‖euc4FstCLM z‖ ^ 2 < (r_s + δ) ^ 2 := by
        by_contra hge; push Not at hge
        exact hβne (by dsimp only [β₁]; rw [s31cBump1D_eq_zero_of_ge (by nlinarith [hCube_lo.1]) hge, zero_mul])
      have h3_gt : w₁_s - δ < z 3 := by
        by_contra hle; push Not at hle
        exact hβne (by dsimp only [β₁]; rw [s31cBump1D_eq_zero_of_le (by linarith) hle, mul_zero])
      have h3_lt : z 3 < w₁_s + δ := by
        by_contra hge; push Not at hge
        exact hβne (by dsimp only [β₁]; rw [s31cBump1D_eq_zero_of_ge (by linarith) hge, mul_zero])
      have hr_gt : r_lo < ‖euc4FstCLM z‖ := by nlinarith [norm_nonneg (euc4FstCLM z), hCube_lo.1]
      have hr_lt : ‖euc4FstCLM z‖ < r_hi := by nlinarith [norm_nonneg (euc4FstCLM z), hCube_lo.2.1]
      exact hz ⟨hr_gt, hr_lt, h2lo, h2hi, lt_trans hCube_lo.2.2.2.2.1 h3_gt, lt_trans h3_lt hCube_lo.2.2.2.2.2⟩
    have h2eq : (1 - β₁ z) * z 2 + β₁ z * φ_w₀ (z 2) = z 2 := by
      rcases hkill with h0 | hle | hge
      · rw [h0]; ring
      · rw [hφw₀_le _ hle]; ring
      · rw [hφw₀_ge _ hge]; ring
    ext i; fin_cases i <;> simp [h2eq]
  have hg₂_id : ∀ z : Euc4, z ∉ B_box → g₂.toEquiv z = z := fun z hz => by
    rw [s31c_pushW1_apply]
    have hkill : β₂ z = 0 ∨ z 3 ≤ a₁ ∨ b₁ ≤ z 3 := by
      by_contra h; push Not at h
      obtain ⟨hβne, h3lo, h3hi⟩ := h
      have h1_gt : (r_s - δ / 2) ^ 2 < ‖euc4FstCLM z‖ ^ 2 := by
        by_contra hle; push Not at hle
        exact hβne (by dsimp only [β₂]; rw [s31cBump1D_eq_zero_of_le (by nlinarith [hCube_lo.1]) hle, zero_mul])
      have h1_lt : ‖euc4FstCLM z‖ ^ 2 < (r_s + δ / 2) ^ 2 := by
        by_contra hge; push Not at hge
        exact hβne (by dsimp only [β₂]; rw [s31cBump1D_eq_zero_of_ge (by nlinarith [hCube_lo.1]) hge, zero_mul])
      have h2_gt : c₀' < z 2 := by
        by_contra hle; push Not at hle
        exact hβne (by dsimp only [β₂]; rw [s31cBump1D_eq_zero_of_le (by dsimp only [c₀', c₀'']; linarith) hle, mul_zero])
      have h2_lt : z 2 < d₀' := by
        by_contra hge; push Not at hge
        exact hβne (by dsimp only [β₂]; rw [s31cBump1D_eq_zero_of_ge (by dsimp only [d₀'', d₀']; linarith) hge, mul_zero])
      have hr_gt : r_lo < ‖euc4FstCLM z‖ := by nlinarith [norm_nonneg (euc4FstCLM z), hCube_lo.1]
      have hr_lt : ‖euc4FstCLM z‖ < r_hi := by nlinarith [norm_nonneg (euc4FstCLM z), hCube_lo.2.1]
      exact hz ⟨hr_gt, hr_lt, by dsimp only [c₀'] at h2_gt; linarith, by dsimp only [d₀'] at h2_lt; linarith, h3lo, h3hi⟩
    have h3eq : (1 - β₂ z) * z 3 + β₂ z * φ_w₁ (z 3) = z 3 := by
      rcases hkill with h0 | hle | hge
      · rw [h0]; ring
      · rw [hφw₁_le _ hle]; ring
      · rw [hφw₁_ge _ hge]; ring
    ext i; fin_cases i <;> simp [h3eq]
  have hg₃_id : ∀ z : Euc4, z ∉ B_box → g₃.toEquiv z = z := fun z hz => by
    apply s31c_pushR_eq_self
    by_contra h; push Not at h
    obtain ⟨hβne, hrlo, hrhi⟩ := h
    have h2_gt : c₀'' < z 2 := by
      by_contra hle; push Not at hle
      exact hβne (by dsimp only [β₃]; rw [s31cBump1D_eq_zero_of_le (by dsimp only [c₀'']; linarith)
        (show (euc4SndCLM z) 0 ≤ c₀'' from hle), zero_mul])
    have h2_lt : z 2 < d₀'' := by
      by_contra hge; push Not at hge
      exact hβne (by dsimp only [β₃]; rw [s31cBump1D_eq_zero_of_ge (by dsimp only [d₀'']; linarith)
        (show d₀'' ≤ (euc4SndCLM z) 0 from hge), zero_mul])
    have h3_gt : c₁' < z 3 := by
      by_contra hle; push Not at hle
      exact hβne (by dsimp only [β₃]; rw [s31cBump1D_eq_zero_of_le (by dsimp only [c₁']; linarith)
        (show (euc4SndCLM z) 1 ≤ c₁' from hle), mul_zero])
    have h3_lt : z 3 < d₁' := by
      by_contra hge; push Not at hge
      exact hβne (by dsimp only [β₃]; rw [s31cBump1D_eq_zero_of_ge (by dsimp only [d₁']; linarith)
        (show d₁' ≤ (euc4SndCLM z) 1 from hge), mul_zero])
    exact hz ⟨hrlo, hrhi, by dsimp only [c₀''] at h2_gt; linarith, by dsimp only [d₀''] at h2_lt; linarith,
      by dsimp only [c₁'] at h3_gt; linarith, by dsimp only [d₁'] at h3_lt; linarith⟩
  have hg_id : ∀ z : Euc4, z ∉ B_box → g.toEquiv z = z := fun z hz => by
    change g₃.toEquiv (g₂.toEquiv (g₁.toEquiv z)) = z
    rw [hg₁_id z hz, hg₂_id z hz, hg₃_id z hz]
  -- Lift `g` to `Ψ : SmoothDiffeo4D M` via `exists_smoothDiffeo4D_of_compact_supported`!
  obtain ⟨Ψ, hΨ_K, hΨ_out, hΨ_maps⟩ :=
    SwarmV5.exists_smoothDiffeo4D_of_compact_supported hU_open hB_open hK_cpt hBK hK_sub
      hΦ_cd hΦ_bij hΦ_inj g hg_id
  refine ⟨Ψ, hΨ_out, hΨ_maps, ?_⟩
  -- Prove `Disjoint (Set.range (Ψ ∘ S.core)) (Φ '' K_tgt)` by running the 3 steps backwards!
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨w_tgt, hw_tgt, hEq_tgt⟩
  have hKtgt_sub_B : K_tgt ⊆ B_box := fun z hz =>
    ⟨by rw [hz.1]; exact hr_lo1, by rw [hz.1]; exact hr_1hi,
      lt_of_lt_of_le ha₀c₀ hz.2.1, lt_of_le_of_lt hz.2.2.1 hd₀b₀,
      lt_of_lt_of_le ha₁c₁ hz.2.2.2.1, lt_of_le_of_lt hz.2.2.2.2 hd₁b₁⟩
  -- Pull back `S.core y` into `B_box`!
  have hSy_in_B : S.core y ∈ Φ '' B_box := by
    by_contra hnot
    have hfix := hΨ_out (S.core y) hnot
    change Φ w_tgt = Ψ (S.core y) at hEq_tgt
    rw [hfix] at hEq_tgt
    exact hnot (hEq_tgt ▸ ⟨w_tgt, hKtgt_sub_B hw_tgt, rfl⟩)
  rcases hSy_in_B with ⟨z₀, hz₀_B, hz₀_eq⟩
  have hgz₀_eq : g.toEquiv z₀ = w_tgt := by
    have h1 : Φ (g.toEquiv z₀) = Φ w_tgt := by
      rw [← hΨ_K z₀ (hBK hz₀_B), hz₀_eq]; exact hEq_tgt.symm
    have hgz₀_in : g.toEquiv z₀ ∈ B_box := by
      by_contra hnot
      have hfix : g.toEquiv (g.toEquiv z₀) = g.toEquiv z₀ := hg_id (g.toEquiv z₀) hnot
      exact hnot (by rw [g.toEquiv.injective hfix]; exact hz₀_B)
    exact hΦ_inj (hK_sub (hBK hgz₀_in)) (hK_sub (hBK (hKtgt_sub_B hw_tgt))) h1
  set z₁ := g₁.toEquiv z₀
  set z₂ := g₂.toEquiv z₁
  have hz₃ : g₃.toEquiv z₂ = w_tgt := hgz₀_eq
  -- Back-track Step 3: `z₂` has `‖euc4FstCLM z₂‖ = r_s`, `z₂ 2 = w_tgt 2 ∈ [c₀, d₀]`, `z₂ 3 = w_tgt 3 ∈ [c₁, d₁]`!
  have hz₂_snd : euc4SndCLM z₂ = euc4SndCLM w_tgt := by
    rw [← hz₃, s31c_pushR_snd]
  have hz₂_2 : z₂ 2 = w_tgt 2 := by
    have := congrArg (fun v : Euc 2 => v 0) hz₂_snd; simpa [euc4SndCLM, euc4ToEuc2Prod] using this
  have hz₂_3 : z₂ 3 = w_tgt 3 := by
    have := congrArg (fun v : Euc 2 => v 1) hz₂_snd; simpa [euc4SndCLM, euc4ToEuc2Prod] using this
  have hβ₃_1 : β₃ (euc4SndCLM z₂) = 1 := by
    dsimp only [β₃]
    change s31cBump1D c₀'' c₀ d₀ d₀'' (z₂ 2) * s31cBump1D c₁' c₁ d₁ d₁' (z₂ 3) = 1
    rw [hz₂_2, hz₂_3,
      s31cBump1D_eq_one (by dsimp only [c₀'']; linarith) (by dsimp only [d₀'']; linarith) hw_tgt.2.1 hw_tgt.2.2.1,
      s31cBump1D_eq_one (by dsimp only [c₁']; linarith) (by dsimp only [d₁']; linarith) hw_tgt.2.2.2.1 hw_tgt.2.2.2.2,
      mul_one]
  have hz₂_r : ‖euc4FstCLM z₂‖ = r_s := by
    have hn : ‖euc4FstCLM w_tgt‖ = (1 - β₃ (euc4SndCLM z₂)) * ‖euc4FstCLM z₂‖ +
        β₃ (euc4SndCLM z₂) * φ_r ‖euc4FstCLM z₂‖ := by
      rw [← hz₃, s31c_pushR_fst_norm]
    rw [hβ₃_1, hw_tgt.1] at hn
    have hφeq : φ_r ‖euc4FstCLM z₂‖ = φ_r r_s := by linarith [hφr_mv]
    exact hφr_sm.injective hφeq
  -- Back-track Step 2: `z₁` has `‖euc4FstCLM z₁‖ = r_s`, `z₁ 2 = w_tgt 2 ∈ [c₀, d₀]`, `z₁ 3 ∈ [w₁_s - δ/2, w₁_s + δ/2]`!
  have hz₁_012 : z₂ 0 = z₁ 0 ∧ z₂ 1 = z₁ 1 ∧ z₂ 2 = z₁ 2 := by
    change (g₂.toEquiv z₁) 0 = _ ∧ (g₂.toEquiv z₁) 1 = _ ∧ (g₂.toEquiv z₁) 2 = _
    rw [s31c_pushW1_apply]; simp
  have hz₁_r : ‖euc4FstCLM z₁‖ = r_s := by
    have hf : euc4FstCLM z₂ = euc4FstCLM z₁ := by
      ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, hz₁_012.1, hz₁_012.2.1]
    rw [← hf, hz₂_r]
  have hz₁_2 : z₁ 2 = w_tgt 2 := hz₁_012.2.2.symm.trans hz₂_2
  have hβ₂_1 : β₂ z₁ = 1 := by
    dsimp only [β₂]; rw [hz₁_r, hz₁_2]
    have h1 : s31cBump1D ((r_s - δ / 2) ^ 2) ((r_s - δ / 4) ^ 2) ((r_s + δ / 4) ^ 2) ((r_s + δ / 2) ^ 2) (r_s ^ 2) = 1 :=
      s31cBump1D_eq_one
        (by nlinarith only [hr_lo_pos, hCube_lo.1, hδ_pos])
        (by nlinarith only [hr_lo_pos, hCube_lo.1, hδ_pos])
        (by nlinarith only [hr_lo_pos, hCube_lo.1, hδ_pos])
        (by nlinarith only [hr_lo_pos, hCube_lo.1, hδ_pos])
    have h2 : s31cBump1D c₀' c₀'' d₀'' d₀' (w_tgt 2) = 1 :=
      s31cBump1D_eq_one (by dsimp only [c₀', c₀'']; linarith) (by dsimp only [d₀'', d₀']; linarith)
        (by dsimp only [c₀'']; linarith [hw_tgt.2.1]) (by dsimp only [d₀'']; linarith [hw_tgt.2.2.1])
    rw [h1, h2, mul_one]
  have hz₁_3_in : w₁_s - δ / 2 ≤ z₁ 3 ∧ z₁ 3 ≤ w₁_s + δ / 2 := by
    have h3 : z₂ 3 = (1 - β₂ z₁) * z₁ 3 + β₂ z₁ * φ_w₁ (z₁ 3) := by
      change (g₂.toEquiv z₁) 3 = _; rw [s31c_pushW1_apply]; simp
    rw [hβ₂_1, hz₂_3] at h3
    have hφeq : φ_w₁ (z₁ 3) = w_tgt 3 := by linarith
    have hle1 : φ_w₁ (w₁_s - δ / 2) ≤ φ_w₁ (z₁ 3) := by
      rw [hφeq]; exact hφw₁_lo.trans (by dsimp only [c₁']; linarith [hw_tgt.2.2.2.1])
    have hle2 : φ_w₁ (z₁ 3) ≤ φ_w₁ (w₁_s + δ / 2) := by
      rw [hφeq]; exact (by dsimp only [d₁']; linarith [hw_tgt.2.2.2.2] : w_tgt 3 ≤ d₁').trans hφw₁_hi
    exact ⟨hφw₁_sm.le_iff_le.mp hle1, hφw₁_sm.le_iff_le.mp hle2⟩
  -- Back-track Step 1: `z₀` has `‖euc4FstCLM z₀‖ = r_s`, `z₀ 3 = z₁ 3 ∈ [w₁_s - δ/2, w₁_s + δ/2]`, `z₀ 2 ∈ [w₀_s - δ, w₀_s + δ]`!
  have hz₀_013 : z₁ 0 = z₀ 0 ∧ z₁ 1 = z₀ 1 ∧ z₁ 3 = z₀ 3 := by
    change (g₁.toEquiv z₀) 0 = _ ∧ (g₁.toEquiv z₀) 1 = _ ∧ (g₁.toEquiv z₀) 3 = _
    rw [s31c_pushW0_apply]; simp
  have hz₀_r : ‖euc4FstCLM z₀‖ = r_s := by
    have hf : euc4FstCLM z₁ = euc4FstCLM z₀ := by
      ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, hz₀_013.1, hz₀_013.2.1]
    rw [← hf, hz₁_r]
  have hz₀_3 : z₀ 3 = z₁ 3 := hz₀_013.2.2.symm
  have hβ₁_1 : β₁ z₀ = 1 := by
    dsimp only [β₁]; rw [hz₀_r, hz₀_3]
    have h1 : s31cBump1D ((r_s - δ) ^ 2) ((r_s - δ / 2) ^ 2) ((r_s + δ / 2) ^ 2) ((r_s + δ) ^ 2) (r_s ^ 2) = 1 :=
      s31cBump1D_eq_one
        (by nlinarith only [hr_lo_pos, hCube_lo.1, hδ_pos])
        (by nlinarith only [hr_lo_pos, hCube_lo.1, hδ_pos])
        (by nlinarith only [hr_lo_pos, hCube_lo.1, hδ_pos])
        (by nlinarith only [hr_lo_pos, hCube_lo.1, hδ_pos])
    have h2 : s31cBump1D (w₁_s - δ) (w₁_s - δ / 2) (w₁_s + δ / 2) (w₁_s + δ) (z₁ 3) = 1 :=
      s31cBump1D_eq_one (by linarith) (by linarith) hz₁_3_in.1 hz₁_3_in.2
    rw [h1, h2, mul_one]
  have hz₀_2_in : w₀_s - δ ≤ z₀ 2 ∧ z₀ 2 ≤ w₀_s + δ := by
    have h2 : z₁ 2 = (1 - β₁ z₀) * z₀ 2 + β₁ z₀ * φ_w₀ (z₀ 2) := by
      change (g₁.toEquiv z₀) 2 = _; rw [s31c_pushW0_apply]; simp
    rw [hβ₁_1, hz₁_2] at h2
    have hφeq : φ_w₀ (z₀ 2) = w_tgt 2 := by linarith
    have hle1 : φ_w₀ (w₀_s - δ) ≤ φ_w₀ (z₀ 2) := by
      rw [hφeq]; exact hφw₀_lo.trans (by dsimp only [c₀']; linarith [hw_tgt.2.1])
    have hle2 : φ_w₀ (z₀ 2) ≤ φ_w₀ (w₀_s + δ) := by
      rw [hφeq]; exact (by dsimp only [d₀']; linarith [hw_tgt.2.2.1] : w_tgt 2 ≤ d₀').trans hφw₀_hi
    exact ⟨hφw₀_sm.le_iff_le.mp hle1, hφw₀_sm.le_iff_le.mp hle2⟩
  -- Contradiction: `π3 z₀` lies in the forbidden cube around `q_star`!
  have hbad := (hCube_in ‖euc4FstCLM z₀‖ (z₀ 2) (z₀ 3)
    (by rw [hz₀_r, sub_self, abs_zero]; exact hδ_pos.le)
    (abs_le.mpr ⟨by linarith [hz₀_2_in.1], by linarith [hz₀_2_in.2]⟩)
    (abs_le.mpr ⟨by linarith [hz₀_3, hz₁_3_in.1], by linarith [hz₀_3, hz₁_3_in.2]⟩)).2
  exact hbad ⟨z₀, ⟨⟨y, hz₀_eq.symm⟩, hBK hz₀_B⟩, rfl⟩

omit [SecondCountableTopology M] in
/-- **One-Sided `w₁ > 0` Box Clearing (`s31c_clear_bB_pos_box`)**:
Given `S : CInfFramedSphere M K_obs` whose core already avoids `Φ '' {‖u‖ = 1, |w₀| ≤ 1, w₁ = 0}`,
constructs a `SmoothDiffeo4D M` supported strictly inside
`B_pos = {1 - ε < ‖u‖ < 1 + ε, |w₀| < 1 + ε, 0 < w₁ < 1 + ε}` (never touching `{w₁ ≤ 0}`!)
that clears ALL of `Φ '' {‖u‖ = 1, |w₀| ≤ 1, 0 ≤ w₁ ≤ 1}`! -/
theorem s31c_clear_bB_pos_box {K_obs : Set M} (S : CInfFramedSphere M K_obs)
    {U : Set Euc4} {Φ : Euc4 → M}
    (hU_open : IsOpen U)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : Set.InjOn Φ U)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hK_sub : {z : Euc4 | 1 - ε ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 + ε ∧
      |z 2| ≤ 1 + ε ∧ 0 ≤ z 3 ∧ z 3 ≤ 1 + ε} ⊆ U)
    (hDisj0 : Disjoint (Set.range S.core)
      (Φ '' {z : Euc4 | ‖euc4FstCLM z‖ = 1 ∧ |z 2| ≤ 1 ∧ z 3 = 0})) :
    let B_pos : Set Euc4 := {z : Euc4 | 1 - ε < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 1 + ε ∧
      |z 2| < 1 + ε ∧ 0 < z 3 ∧ z 3 < 1 + ε}
    let K_tgt : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ = 1 ∧ |z 2| ≤ 1 ∧ 0 ≤ z 3 ∧ z 3 ≤ 1}
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ Φ '' B_pos → Ψ x = x) ∧
      MapsTo Ψ (Φ '' B_pos) (Φ '' B_pos) ∧
      Disjoint (Set.range (Ψ ∘ S.core)) (Φ '' K_tgt) := by
  intro B_pos K_tgt
  let K_box : Set Euc4 := {z : Euc4 | 1 - ε ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 + ε ∧
    |z 2| ≤ 1 + ε ∧ 0 ≤ z 3 ∧ z 3 ≤ 1 + ε}
  have hB_open : IsOpen B_pos :=
    (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter <|
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter <|
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter <|
          (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).inter
            (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const)
  have hBK : B_pos ⊆ K_box := fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.le⟩
  have hK_cpt : IsCompact K_box := by
    have hsub : K_box ⊆ Metric.closedBall (0 : Euc4) 4 := by
      intro z hz; rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have h2sq : z 2 ^ 2 ≤ (1 + ε) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2), hz.2.2.1]
      have hsq_le : ‖z‖ ^ 2 ≤ 16 := by rw [hsq]; nlinarith [hz.1, hz.2.1, hz.2.2.2.1, hz.2.2.2.2]
      nlinarith [norm_nonneg z]
    have hcl : IsClosed K_box :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter <|
        (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter <|
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter <|
            (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).inter
              (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const)
    exact (isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset hcl hsub
  -- Compact preimage `A := K_box ∩ Φ⁻¹(range S.core)` is disjoint from `{‖u‖ = 1, |w₀| ≤ 1, w₁ = 0}`!
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let A : Set Euc4 := K_box ∩ Φ ⁻¹' Set.range S.core
  have hA_cpt : IsCompact A :=
    hK_cpt.of_isClosed_subset
      ((hΦ_cd.continuousOn.mono hK_sub).preimage_isClosed_of_isClosed hK_cpt.isClosed
        (isCompact_range S.core.continuous).isClosed)
      Set.inter_subset_left
  -- Find uniform `δ ∈ (0, ε)` so `A` avoids `{|‖u‖ - 1| ≤ δ, |w₀| ≤ 1 + δ, 0 ≤ w₁ ≤ δ}`!
  let S_n (n : ℕ) : Set Euc4 :=
    let d := ε / (2 * (n + 1 : ℕ))
    {z : Euc4 | 1 - d ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 + d ∧ |z 2| ≤ 1 + d ∧ 0 ≤ z 3 ∧ z 3 ≤ d}
  have hSn_sub_K : ∀ n, S_n n ⊆ K_box := fun n z hz => by
    have hd_le : ε / (2 * (n + 1 : ℕ)) ≤ ε := by
      have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], hz.2.2.2.1, by linarith [hz.2.2.2.2]⟩
  have hSn_cl : ∀ n, IsClosed (S_n n) := fun n =>
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter <|
      (isClosed_le euc4FstCLM.continuous.norm continuous_const).inter <|
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs continuous_const).inter <|
          (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous).inter
            (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const)
  have h_exists_n : ∃ n : ℕ, Disjoint (S_n n) A := by
    by_contra hall; push Not at hall
    have hne : ∀ n, (S_n n ∩ A).Nonempty := fun n => Set.not_disjoint_iff_nonempty_inter.mp (hall n)
    have hanti : Antitone S_n := fun m n hmn z hz => by
      have hle : ε / (2 * (n + 1 : ℕ)) ≤ ε / (2 * (m + 1 : ℕ)) := by
        apply div_le_div_of_nonneg_left hε0.le (by positivity)
        have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
        linarith
      exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], hz.2.2.2.1, by linarith [hz.2.2.2.2]⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => S_n n ∩ A) (fun n => Set.inter_subset_inter_left A (hanti (Nat.le_succ n)))
      hne (hA_cpt.inter_left (hSn_cl 0)) (fun n => (hSn_cl n).inter hA_cpt.isClosed)
    have hz_all : ∀ n, z ∈ S_n n := fun n => (Set.mem_iInter.mp hz n).1
    have hz_A : z ∈ A := (Set.mem_iInter.mp hz 0).2
    have hd_t0 : Tendsto (fun n : ℕ => ε / (2 * (n + 1 : ℕ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      have h2 : Tendsto (fun n : ℕ => ε * ((2 : ℝ) * ((n : ℝ) + 1))⁻¹) atTop (𝓝 (ε * 0)) :=
        tendsto_const_nhds.mul h1.inv_tendsto_atTop
      simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one, mul_zero] using h2
    have hr1 : ‖euc4FstCLM z‖ = 1 :=
      le_antisymm
        (ge_of_tendsto (by simpa using tendsto_const_nhds.add hd_t0) (Eventually.of_forall fun n => (hz_all n).2.1))
        (le_of_tendsto (by simpa using tendsto_const_nhds.sub hd_t0) (Eventually.of_forall fun n => (hz_all n).1))
    have hw0 : |z 2| ≤ 1 :=
      ge_of_tendsto (by simpa using tendsto_const_nhds.add hd_t0) (Eventually.of_forall fun n => (hz_all n).2.2.1)
    have hw1 : z 3 = 0 :=
      le_antisymm (ge_of_tendsto hd_t0 (Eventually.of_forall fun n => (hz_all n).2.2.2.2)) (hz_all 0).2.2.2.1
    exact Set.disjoint_left.mp hDisj0 hz_A.2 ⟨z, ⟨hr1, hw0, hw1⟩, rfl⟩
  obtain ⟨n, hn_disj⟩ := h_exists_n
  set δ : ℝ := ε / (2 * (n + 1 : ℕ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_eps : δ < ε := by
    have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  -- Build 1D push `φ` on `(0, 1 + ε)` moving `δ` to `1 + ε / 2`!
  obtain ⟨φ, hφ_cd, hφ_d, hφ_le, hφ_ge, hφ_sm, _, hφ_mv⟩ :=
    s31c_exists_1dMove hδ_pos (by linarith) (by linarith) (by linarith : 1 + ε / 2 < 1 + ε)
  let β : Euc4 → ℝ := fun z =>
    s31cBump1D ((1 - δ) ^ 2) ((1 - δ / 2) ^ 2) ((1 + δ / 2) ^ 2) ((1 + δ) ^ 2) (‖euc4FstCLM z‖ ^ 2) *
    s31cBump1D (-(1 + δ)) (-1) 1 (1 + δ) (z 2)
  have hnorm_fst_sq_cd : ContDiff ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖ ^ 2) := by
    have hEq : (fun z : Euc4 => ‖euc4FstCLM z‖ ^ 2) = fun z => z 0 ^ 2 + z 1 ^ 2 := by
      funext z; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2)
  have hβ_cd : ContDiff ℝ ∞ β :=
    ((contDiff_s31cBump1D _ _ _ _).comp hnorm_fst_sq_cd).mul
      ((contDiff_s31cBump1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  have hβ_bnd : ∀ z, 0 ≤ β z ∧ β z ≤ 1 := fun z => by
    have h1 := s31cBump1D_bounds ((1 - δ) ^ 2) ((1 - δ / 2) ^ 2) ((1 + δ / 2) ^ 2) ((1 + δ) ^ 2) (‖euc4FstCLM z‖ ^ 2)
    have h2 := s31cBump1D_bounds (-(1 + δ)) (-1) 1 (1 + δ) (z 2)
    dsimp only [β]; constructor <;> nlinarith
  have hβ_indep3 : ∀ z (t : ℝ), β (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = β z := fun z t => by
    have hf : euc4FstCLM (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = euc4FstCLM z := by
      ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, EuclideanSpace.single]
    have h2 : (z + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) 2 = z 2 := by simp [EuclideanSpace.single]
    dsimp only [β]; rw [hf, h2]
  let g : SmoothEucDiffeo 4 :=
    s31c_pushW1 (by linarith : (0 : ℝ) < 1 + ε) φ hφ_cd hφ_d hφ_le hφ_ge β hβ_cd hβ_bnd hβ_indep3
  have hg_id : ∀ z : Euc4, z ∉ B_pos → g.toEquiv z = z := fun z hz => by
    rw [s31c_pushW1_apply]
    have hkill : β z = 0 ∨ z 3 ≤ 0 ∨ 1 + ε ≤ z 3 := by
      by_contra h; push Not at h
      obtain ⟨hβne, h3lo, h3hi⟩ := h
      have h1_gt : (1 - δ) ^ 2 < ‖euc4FstCLM z‖ ^ 2 := by
        by_contra hle; push Not at hle
        exact hβne (by dsimp only [β]; rw [s31cBump1D_eq_zero_of_le (by nlinarith) hle, zero_mul])
      have h1_lt : ‖euc4FstCLM z‖ ^ 2 < (1 + δ) ^ 2 := by
        by_contra hge; push Not at hge
        exact hβne (by dsimp only [β]; rw [s31cBump1D_eq_zero_of_ge (by nlinarith) hge, zero_mul])
      have h2_gt : -(1 + δ) < z 2 := by
        by_contra hle; push Not at hle
        exact hβne (by dsimp only [β]; rw [s31cBump1D_eq_zero_of_le (by linarith) hle, mul_zero])
      have h2_lt : z 2 < 1 + δ := by
        by_contra hge; push Not at hge
        exact hβne (by dsimp only [β]; rw [s31cBump1D_eq_zero_of_ge (by linarith) hge, mul_zero])
      exact hz ⟨by nlinarith [norm_nonneg (euc4FstCLM z)], by nlinarith [norm_nonneg (euc4FstCLM z)],
        abs_lt.mpr ⟨by linarith, by linarith⟩, h3lo, h3hi⟩
    have h3eq : (1 - β z) * z 3 + β z * φ (z 3) = z 3 := by
      rcases hkill with h0 | hle | hge
      · rw [h0]; ring
      · rw [hφ_le _ hle]; ring
      · rw [hφ_ge _ hge]; ring
    ext i; fin_cases i <;> simp [h3eq]
  obtain ⟨Ψ, hΨ_K, hΨ_out, hΨ_maps⟩ :=
    SwarmV5.exists_smoothDiffeo4D_of_compact_supported hU_open hB_open hK_cpt hBK hK_sub
      hΦ_cd hΦ_bij hΦ_inj g hg_id
  refine ⟨Ψ, hΨ_out, hΨ_maps, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨w_tgt, hw_tgt, hEq_tgt⟩
  by_cases hw3_0 : w_tgt 3 = 0
  · -- At `w_tgt 3 = 0`: `w_tgt ∉ B_pos`, so `Ψ` fixes `Φ w_tgt` (`Ψ (S.core y) = Φ w_tgt ⇒ S.core y = Φ w_tgt`)!
    have hnot : Φ w_tgt ∉ Φ '' B_pos := by
      rintro ⟨z, hzB, hEq⟩
      have heq := hΦ_inj (hK_sub (hBK hzB)) (hK_sub ⟨by rw [hw_tgt.1]; linarith,
        by rw [hw_tgt.1]; linarith, hw_tgt.2.1.trans (by linarith), hw_tgt.2.2.1,
        hw_tgt.2.2.2.trans (by linarith)⟩) hEq
      linarith [hzB.2.2.2.1, heq ▸ hw3_0]
    have hSy_eq : S.core y = Φ w_tgt :=
      Ψ.injective (hEq_tgt.symm.trans (hΨ_out (Φ w_tgt) hnot).symm)
    exact Set.disjoint_left.mp hDisj0 ⟨y, hSy_eq⟩ ⟨w_tgt, ⟨hw_tgt.1, hw_tgt.2.1, hw3_0⟩, rfl⟩
  · -- At `0 < w_tgt 3 ≤ 1`: `w_tgt ∈ B_pos`!
    have hw3_pos : 0 < w_tgt 3 := lt_of_le_of_ne hw_tgt.2.2.1 (Ne.symm hw3_0)
    have hwtgt_B : w_tgt ∈ B_pos :=
      ⟨by rw [hw_tgt.1]; linarith, by rw [hw_tgt.1]; linarith,
        hw_tgt.2.1.trans_lt (by linarith), hw3_pos, hw_tgt.2.2.2.trans_lt (by linarith)⟩
    have hSy_in_B : S.core y ∈ Φ '' B_pos := by
      by_contra hnot
      have hfix := hΨ_out (S.core y) hnot
      change Φ w_tgt = Ψ (S.core y) at hEq_tgt
      rw [hfix] at hEq_tgt
      exact hnot (hEq_tgt ▸ ⟨w_tgt, hwtgt_B, rfl⟩)
    rcases hSy_in_B with ⟨z₀, hz₀_B, hz₀_eq⟩
    have hgz₀_eq : g.toEquiv z₀ = w_tgt := by
      have h1 : Φ (g.toEquiv z₀) = Φ w_tgt := by rw [← hΨ_K z₀ (hBK hz₀_B), hz₀_eq]; exact hEq_tgt.symm
      have hgz₀_in : g.toEquiv z₀ ∈ B_pos := by
        by_contra hnot
        have hfix : g.toEquiv (g.toEquiv z₀) = g.toEquiv z₀ := hg_id (g.toEquiv z₀) hnot
        exact hnot (by rw [g.toEquiv.injective hfix]; exact hz₀_B)
      exact hΦ_inj (hK_sub (hBK hgz₀_in)) (hK_sub (hBK hwtgt_B)) h1
    have hz₀_012 : w_tgt 0 = z₀ 0 ∧ w_tgt 1 = z₀ 1 ∧ w_tgt 2 = z₀ 2 := by
      rw [← hgz₀_eq, s31c_pushW1_apply]; simp
    have hz₀_r : ‖euc4FstCLM z₀‖ = 1 := by
      have hf : euc4FstCLM w_tgt = euc4FstCLM z₀ := by
        ext i; fin_cases i <;> simp [euc4FstCLM, euc4ToEuc2Prod, hz₀_012.1, hz₀_012.2.1]
      rw [← hf, hw_tgt.1]
    have hβ_1 : β z₀ = 1 := by
      dsimp only [β]; rw [hz₀_r, ← hz₀_012.2.2]
      rw [s31cBump1D_eq_one (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith),
        s31cBump1D_eq_one (by linarith) (by linarith) (abs_le.mp hw_tgt.2.1).1 (abs_le.mp hw_tgt.2.1).2,
        mul_one]
    have h3 : w_tgt 3 = (1 - β z₀) * z₀ 3 + β z₀ * φ (z₀ 3) := by
      have := congrArg (fun v : Euc4 => v 3) hgz₀_eq
      rw [s31c_pushW1_apply] at this; simpa using this.symm
    rw [hβ_1] at h3
    have hφ_lt : φ (z₀ 3) < φ δ := by linarith [hw_tgt.2.2.2, hφ_mv]
    have hz₀_3_lt : z₀ 3 < δ := hφ_sm.lt_iff_lt.mp hφ_lt
    exact Set.disjoint_left.mp hn_disj
      ⟨by rw [hz₀_r]; linarith, by rw [hz₀_r]; linarith,
        by rw [← hz₀_012.2.2]; exact hw_tgt.2.1.trans (by linarith), hz₀_B.2.2.2.1.le, hz₀_3_lt.le⟩
      ⟨hBK hz₀_B, ⟨y, hz₀_eq.symm⟩⟩

end S31CBoxClearing

#print axioms s31c_exists_1dMove
#print axioms s31c_exists_1dExpandInterval
#print axioms s31c_pushW1
#print axioms s31c_pushW0
#print axioms s31c_pushR
#print axioms s31c_clear_box_sard
#print axioms s31c_clear_bB_pos_box

end Poincare4DModern.Core
