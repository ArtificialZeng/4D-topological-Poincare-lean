import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmShiftedClifford4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PiecePrepared4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth Long-Neck Symmetric Contraction Sphere Model & Chart Lift (Swarm Pillar A Stage 4)

Constructs a globally `C^∞`, everywhere-regular (`bijective fderiv`) 0-framed long-neck symmetric
contraction sphere `CInfFramedSphere M K` along ANY `M_B : CInfFramedDisc` agreeing with
`swarmModelMeridianB` on the outer collar `{1/2 ≤ ‖u‖ ≤ 1}` inside any `SmoothChart4D M K`
(`4 * C.scale < C.radius`).

Key properties proved unconditionally with standard axioms only:
1. Matches `M_B.framing (u, (±1/2, 0))` identically on the two disjoint closed spherical caps
   `{x ∈ SphereS2 | 1/2 ≤ x.1 2}` and `{x ∈ SphereS2 | x.1 2 ≤ -1/2}` (hence survives arbitrary
   interior tubing of `M_B` into dual pushoffs inside `{‖u‖ < 1/2}`).
2. Its connecting long neck `{x ∈ SphereS2 | |x.1 2| ≤ 1/2} ≃ₜ Icc 0 1 × BoundaryS1` wraps the
   long way around `S¹_θ` across `0` and `-π`, mapping its core entirely inside
   `L.model.toThickened.thickening ∪ Set.range L.punctureCap.disc.framing`.
3. Meets `C.scaledEmbed '' (ModelWhitneyQuarter ∩ closedBall 0 4)` on the neck UNIQUELY at
   `swarmContractionHitPole ↦ C.scaledEmbed (cliffordParam 1 (0, 0))`, with tangent plane equal
   to the tangent plane of `cliffordParam 1` at `(0, 0)` (hence transverse to ANY Whitney disc
   transverse to `cliffordParam 1`!).
4. Everywhere regular (`bijective fderiv`) on `SphereS2 × ClosedD2` whenever `M_B` is regular,
   and controlled framing containment inside the union of `M_B`'s offset slices and
   `C.scaledEmbed '' (ball 0 2 ∩ cliffordTubularNhd 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section SwarmContractionModel

/-! ## Section 1: Basic Profile Functions on `ℝ` and `Euc 2` -/

/-- Smooth radial clamp on `Euc 2`, equal to `id` on `{‖v‖ ≤ √2}` (an open neighborhood of
`ClosedD2`) and bounded in norm by `2` everywhere. -/
def swarmClamp2D (v : Euc 2) : Euc 2 :=
  Real.smoothTransition (3 - ‖v‖ ^ 2) • v

lemma contDiff_swarmClamp2D : ContDiff ℝ ∞ swarmClamp2D := by
  unfold swarmClamp2D
  have hsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
    have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => v 0 ^ 2 + v 1 ^ 2 := by
      funext v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2)
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub hsq)).smul contDiff_id

lemma swarmClamp2D_eq_self_of_sq_le {v : Euc 2} (hv : ‖v‖ ^ 2 ≤ 2) : swarmClamp2D v = v := by
  have hge : (1 : ℝ) ≤ 3 - ‖v‖ ^ 2 := by linarith
  simp only [swarmClamp2D, Real.smoothTransition.one_of_one_le hge, one_smul]

lemma swarmClamp2D_eq_self {v : Euc 2} (hv : ‖v‖ ≤ 1) : swarmClamp2D v = v :=
  swarmClamp2D_eq_self_of_sq_le (by nlinarith [norm_nonneg v])

lemma swarmClamp2D_norm_lt_two (v : Euc 2) : ‖swarmClamp2D v‖ < 2 := by
  by_cases h : ‖v‖ ^ 2 < 3
  · rw [swarmClamp2D, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    have hle := Real.smoothTransition.le_one (3 - ‖v‖ ^ 2)
    have hvlt : ‖v‖ < 2 := by nlinarith [norm_nonneg v]
    nlinarith [norm_nonneg v]
  · push Not at h
    have hnp : 3 - ‖v‖ ^ 2 ≤ 0 := by linarith
    simp only [swarmClamp2D, Real.smoothTransition.zero_of_nonpos hnp, zero_smul, norm_zero]
    norm_num

private lemma smoothTransition_half : Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
  unfold Real.smoothTransition
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  have hpos : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  field_simp [hpos.ne']
  ring

/-- Short cap angular profile `θ_sh(s)` moving smoothly from `-1/16` (`s ≤ -495/1000`) through `0`
(`s = 0`) to `+1/16` (`s ≥ 495/1000`). Used for the cap parameter `swarmCapArg`. -/
def swarmThetaShort (s : ℝ) : ℝ :=
  (1 / 16 : ℝ) * (2 * Real.smoothTransition ((s + 495 / 1000) / (99 / 100)) - 1)

lemma contDiff_swarmThetaShort : ContDiff ℝ ∞ swarmThetaShort := by
  unfold swarmThetaShort
  exact contDiff_const.mul ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _))).sub contDiff_const)

lemma swarmThetaShort_eq_pos {s : ℝ} (hs : 495 / 1000 ≤ s) : swarmThetaShort s = 1 / 16 := by
  unfold swarmThetaShort
  have hge : (1 : ℝ) ≤ (s + 495 / 1000) / (99 / 100) := by linarith
  rw [Real.smoothTransition.one_of_one_le hge]; norm_num

lemma swarmThetaShort_eq_neg {s : ℝ} (hs : s ≤ -(495 / 1000)) : swarmThetaShort s = -(1 / 16) := by
  unfold swarmThetaShort
  have hle : (s + 495 / 1000) / (99 / 100) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos hle]; norm_num

lemma swarmThetaShort_abs_le (s : ℝ) : |swarmThetaShort s| ≤ 1 / 16 := by
  unfold swarmThetaShort
  have h0 := Real.smoothTransition.nonneg ((s + 495 / 1000) / (99 / 100))
  have h1 := Real.smoothTransition.le_one ((s + 495 / 1000) / (99 / 100))
  rw [abs_le]; constructor <;> linarith

private lemma exists_swarmZeroAngle :
    ∃ φ : ℝ, swarmShiftAngle φ = 0 ∧ -(1 : ℝ) < φ ∧ φ < -(1 / 4 : ℝ) := by
  have hlo : swarmShiftAngle (-1) < 0 := by
    unfold swarmShiftAngle
    rw [Real.sin_neg]
    have hsin : Real.sin 1 ≤ 1 := (abs_le.mp (Real.abs_sin_le_one 1)).2
    linarith
  have hhi : 0 < swarmShiftAngle (-(1 / 4 : ℝ)) := by
    unfold swarmShiftAngle
    rw [Real.sin_neg]
    have hsin : (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 3 / 6 < Real.sin (1 / 4) :=
      Real.sin_gt_sub_cube (by norm_num)
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (swarmShiftAngle (-1)) (swarmShiftAngle (-(1 / 4 : ℝ))) :=
    ⟨hlo.le, hhi.le⟩
  obtain ⟨φ, ⟨hφ1, hφ2⟩, hφ0⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -(1 / 4))
    contDiff_swarmShiftAngle.continuous.continuousOn hmem
  refine ⟨φ, hφ0, lt_of_le_of_ne hφ1 (fun heq => by rw [← heq] at hφ0; linarith),
    lt_of_le_of_ne hφ2 (fun heq => by rw [heq] at hφ0; linarith)⟩

/-- Unique preimage `φ_* ∈ (-1, -1/4)` of `0` under `swarmShiftAngle`. -/
def swarmZeroAngle : ℝ := Classical.choose exists_swarmZeroAngle

lemma swarmShiftAngle_swarmZeroAngle : swarmShiftAngle swarmZeroAngle = 0 :=
  (Classical.choose_spec exists_swarmZeroAngle).1

lemma swarmZeroAngle_bounds : -(1 : ℝ) < swarmZeroAngle ∧ swarmZeroAngle < -(1 / 4 : ℝ) :=
  (Classical.choose_spec exists_swarmZeroAngle).2

/-- Normalized midpoint target `c_* = (-1/16 - φ_*) / (2π - 1/8) ∈ (1/64, 1/2)`. -/
def swarmLongC : ℝ := (-(1 / 16 : ℝ) - swarmZeroAngle) / (2 * Real.pi - 1 / 8)

lemma swarmLongC_bounds : (1 / 64 : ℝ) < swarmLongC ∧ swarmLongC < 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := swarmZeroAngle_bounds
  have hpi2 := Real.two_le_pi
  have hpi4 := Real.pi_lt_four
  have hden : 0 < 2 * Real.pi - 1 / 8 := by linarith
  unfold swarmLongC
  constructor
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_iff₀ hden]; linarith

/-- Monotone polynomial mixing weight `α = (128 c_* - 1) / 63 ∈ (0, 1)`. -/
def swarmLongAlpha : ℝ := (128 * swarmLongC - 1) / 63

lemma swarmLongAlpha_bounds : 0 < swarmLongAlpha ∧ swarmLongAlpha < 1 := by
  obtain ⟨h1, h2⟩ := swarmLongC_bounds
  unfold swarmLongAlpha
  constructor <;> linarith

lemma swarmLongPoly_half :
    swarmLongAlpha * (1 / 2 : ℝ) + (1 - swarmLongAlpha) * (1 / 2 : ℝ) ^ 7 = swarmLongC := by
  unfold swarmLongAlpha; ring

/-- Long-neck pre-shift angular profile `θ_pre(s)` moving smoothly and strictly decreasing from
`-1/16` (`s ≤ -495/1000`) through `swarmZeroAngle` (`s = 0`) to `1/16 - 2π` (`s ≥ 495/1000`). -/
def swarmThetaPreLong (s : ℝ) : ℝ :=
  let u := Real.smoothTransition ((s + 495 / 1000) / (99 / 100))
  (-(1 / 16 : ℝ)) - (2 * Real.pi - 1 / 8) * (swarmLongAlpha * u + (1 - swarmLongAlpha) * u ^ 7)

lemma contDiff_swarmThetaPreLong : ContDiff ℝ ∞ swarmThetaPreLong := by
  unfold swarmThetaPreLong
  have hu : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition ((s + 495 / 1000) / (99 / 100))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  exact contDiff_const.sub (contDiff_const.mul
    ((contDiff_const.mul hu).add (contDiff_const.mul (hu.pow 7))))

lemma swarmThetaPreLong_zero : swarmThetaPreLong 0 = swarmZeroAngle := by
  unfold swarmThetaPreLong
  have harg : ((0 : ℝ) + 495 / 1000) / (99 / 100) = 1 / 2 := by norm_num
  dsimp only
  rw [harg, smoothTransition_half, swarmLongPoly_half]
  unfold swarmLongC
  have hden : 2 * Real.pi - 1 / 8 ≠ 0 := by linarith [Real.two_le_pi]
  rw [mul_div_cancel₀ _ hden]; ring

lemma swarmThetaPreLong_eq_pos {s : ℝ} (hs : 495 / 1000 ≤ s) :
    swarmThetaPreLong s = 1 / 16 - 2 * Real.pi := by
  unfold swarmThetaPreLong
  have hge : (1 : ℝ) ≤ (s + 495 / 1000) / (99 / 100) := by linarith
  rw [Real.smoothTransition.one_of_one_le hge]; ring

lemma swarmThetaPreLong_eq_neg {s : ℝ} (hs : s ≤ -(495 / 1000)) :
    swarmThetaPreLong s = -(1 / 16) := by
  unfold swarmThetaPreLong
  have hle : (s + 495 / 1000) / (99 / 100) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos hle]; ring

lemma swarmThetaPreLong_bounds (s : ℝ) :
    1 / 16 - 2 * Real.pi ≤ swarmThetaPreLong s ∧ swarmThetaPreLong s ≤ -(1 / 16) := by
  unfold swarmThetaPreLong
  set u := Real.smoothTransition ((s + 495 / 1000) / (99 / 100))
  have hu0 : 0 ≤ u := Real.smoothTransition.nonneg _
  have hu1 : u ≤ 1 := Real.smoothTransition.le_one _
  obtain ⟨ha0, ha1⟩ := swarmLongAlpha_bounds
  have hu7_0 : 0 ≤ u ^ 7 := pow_nonneg hu0 7
  have hu7_1 : u ^ 7 ≤ 1 := pow_le_one₀ hu0 hu1
  have hp0 : 0 ≤ swarmLongAlpha * u + (1 - swarmLongAlpha) * u ^ 7 := by nlinarith
  have hp1 : swarmLongAlpha * u + (1 - swarmLongAlpha) * u ^ 7 ≤ 1 := by nlinarith
  have hden : 0 < 2 * Real.pi - 1 / 8 := by linarith [Real.two_le_pi]
  constructor <;> nlinarith

lemma hasDerivAt_swarmThetaPreLong (s : ℝ) :
    let u := Real.smoothTransition ((s + 495 / 1000) / (99 / 100))
    HasDerivAt swarmThetaPreLong
      (-((2 * Real.pi - 1 / 8) * (swarmLongAlpha + 7 * (1 - swarmLongAlpha) * u ^ 6) *
        (100 / 99) * deriv Real.smoothTransition ((s + 495 / 1000) / (99 / 100)))) s := by
  intro u
  have hlin : HasDerivAt (fun t : ℝ => (t + 495 / 1000) / (99 / 100)) (100 / 99) s := by
    have h := ((hasDerivAt_id s).add_const (495 / 1000 : ℝ)).div_const (99 / 100 : ℝ)
    exact h.congr_deriv (by norm_num)
  have hst : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t + 495 / 1000) / (99 / 100)))
      (deriv Real.smoothTransition ((s + 495 / 1000) / (99 / 100)) * (100 / 99)) s :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s hlin
  have hpow : HasDerivAt (fun t : ℝ => (Real.smoothTransition ((t + 495 / 1000) / (99 / 100))) ^ 7)
      (7 * u ^ 6 * (deriv Real.smoothTransition ((s + 495 / 1000) / (99 / 100)) * (100 / 99))) s := by
    have h := (hasDerivAt_pow 7 u).comp s hst
    exact h.congr_deriv (by ring)
  have hpoly := (hst.const_mul swarmLongAlpha).fun_add (hpow.const_mul (1 - swarmLongAlpha))
  have hfull := (hasDerivAt_const s (-(1 / 16 : ℝ))).fun_sub (hpoly.const_mul (2 * Real.pi - 1 / 8))
  exact hfull.congr_deriv (by ring)

lemma deriv_swarmThetaPreLong_neg {s : ℝ} (hs : |s| < 495 / 1000) :
    deriv swarmThetaPreLong s < 0 := by
  rw [(hasDerivAt_swarmThetaPreLong s).deriv]
  have hab := abs_lt.mp hs
  have hlo : (0 : ℝ) < (s + 495 / 1000) / (99 / 100) := by linarith
  have hhi : (s + 495 / 1000) / (99 / 100) < 1 := by linarith
  have hd := deriv_smoothTransition_pos hlo hhi
  obtain ⟨ha0, ha1⟩ := swarmLongAlpha_bounds
  have hu0 : 0 ≤ Real.smoothTransition ((s + 495 / 1000) / (99 / 100)) := Real.smoothTransition.nonneg _
  have hp : 0 < swarmLongAlpha + 7 * (1 - swarmLongAlpha) *
      Real.smoothTransition ((s + 495 / 1000) / (99 / 100)) ^ 6 := by
    have h6 : 0 ≤ Real.smoothTransition ((s + 495 / 1000) / (99 / 100)) ^ 6 := pow_nonneg hu0 6
    nlinarith
  have hden : 0 < 2 * Real.pi - 1 / 8 := by linarith [Real.two_le_pi]
  have hpos : 0 < (2 * Real.pi - 1 / 8) *
      (swarmLongAlpha + 7 * (1 - swarmLongAlpha) *
        Real.smoothTransition ((s + 495 / 1000) / (99 / 100)) ^ 6) *
      (100 / 99) * deriv Real.smoothTransition ((s + 495 / 1000) / (99 / 100)) := by positivity
  linarith

lemma deriv_swarmThetaPreLong_zero_of_abs_ge {s : ℝ} (hs : 495 / 1000 ≤ |s|) :
    deriv swarmThetaPreLong s = 0 := by
  rcases le_abs.mp hs with hpos | hneg
  · by_cases hgt : 495 / 1000 < s
    · have hev : swarmThetaPreLong =ᶠ[𝓝 s] fun _ => (1 / 16 - 2 * Real.pi) :=
        Filter.Eventually.mono (isOpen_lt continuous_const continuous_id |>.mem_nhds hgt)
          fun t ht => swarmThetaPreLong_eq_pos (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const]
    · have heq : s = 495 / 1000 := le_antisymm (not_lt.mp hgt) hpos
      subst heq
      have hcont : Continuous (deriv swarmThetaPreLong) :=
        (contDiff_swarmThetaPreLong.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv (by simp)
      have hlim : Filter.Tendsto (deriv swarmThetaPreLong) (𝓝[>] (495 / 1000 : ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hev : swarmThetaPreLong =ᶠ[𝓝 t] fun _ => (1 / 16 - 2 * Real.pi) :=
          Filter.Eventually.mono (isOpen_lt continuous_const continuous_id |>.mem_nhds ht)
            fun u hu => swarmThetaPreLong_eq_pos (le_of_lt hu)
        exact (hev.deriv_eq.trans (deriv_const _ _)).symm
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  · by_cases hlt : s < -(495 / 1000)
    · have hev : swarmThetaPreLong =ᶠ[𝓝 s] fun _ => -(1 / 16 : ℝ) :=
        Filter.Eventually.mono (isOpen_lt continuous_id continuous_const |>.mem_nhds hlt)
          fun t ht => swarmThetaPreLong_eq_neg (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const]
    · have heq : s = -(495 / 1000) := le_antisymm (by linarith) (not_lt.mp hlt)
      subst heq
      have hcont : Continuous (deriv swarmThetaPreLong) :=
        (contDiff_swarmThetaPreLong.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv (by simp)
      have hlim : Filter.Tendsto (deriv swarmThetaPreLong) (𝓝[<] (-(495 / 1000 : ℝ))) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hev : swarmThetaPreLong =ᶠ[𝓝 t] fun _ => -(1 / 16 : ℝ) :=
          Filter.Eventually.mono (isOpen_lt continuous_id continuous_const |>.mem_nhds ht)
            fun u hu => swarmThetaPreLong_eq_neg (le_of_lt hu)
        exact (hev.deriv_eq.trans (deriv_const _ _)).symm
      exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim

lemma swarmThetaPreLong_eq_zeroAngle_iff {s : ℝ} :
    swarmThetaPreLong s = swarmZeroAngle ↔ s = 0 := by
  constructor
  · intro h
    by_contra hne
    have hanti : StrictAntiOn swarmThetaPreLong (Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        contDiff_swarmThetaPreLong.continuous.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      exact deriv_swarmThetaPreLong_neg (abs_lt.mpr ht)
    obtain ⟨hz1, hz2⟩ := swarmZeroAngle_bounds
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases h1 : s ≤ -(495 / 1000)
      · rw [swarmThetaPreLong_eq_neg h1] at h; linarith
      · push Not at h1
        have hlt' := hanti ⟨h1.le, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt
        rw [swarmThetaPreLong_zero] at hlt'; linarith
    · by_cases h1 : 495 / 1000 ≤ s
      · rw [swarmThetaPreLong_eq_pos h1] at h; linarith [Real.two_le_pi]
      · push Not at h1
        have hgt' := hanti ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1.le⟩ hgt
        rw [swarmThetaPreLong_zero] at hgt'; linarith
  · rintro rfl; exact swarmThetaPreLong_zero

lemma swarmShiftAngle_swarmThetaPreLong_bounds (s : ℝ) :
    -(2 * Real.pi) < swarmShiftAngle (swarmThetaPreLong s) ∧
      swarmShiftAngle (swarmThetaPreLong s) < 2 * Real.pi := by
  obtain ⟨hlo, hhi⟩ := swarmThetaPreLong_bounds s
  have h1 : swarmShiftAngle (1 / 16 - 2 * Real.pi) ≤ swarmShiftAngle (swarmThetaPreLong s) :=
    strictMono_swarmShiftAngle.monotone hlo
  have h2 : swarmShiftAngle (swarmThetaPreLong s) ≤ swarmShiftAngle (-(1 / 16)) :=
    strictMono_swarmShiftAngle.monotone hhi
  have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
    have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi)
    rw [sub_add_cancel] at h; linarith
  have hb_pos := swarmShiftAngle_bounds_on_eighth (θ := 1 / 16) (by norm_num)
  have hb_neg := swarmShiftAngle_bounds_on_eighth (θ := -(1 / 16)) (by norm_num)
  have hpi := Real.two_le_pi
  constructor <;> linarith

lemma swarmShiftAngle_swarmThetaPreLong_hit_iff {s : ℝ} :
    (Real.sin (swarmShiftAngle (swarmThetaPreLong s)) = 0 ∧
      0 ≤ Real.cos (swarmShiftAngle (swarmThetaPreLong s))) ↔ s = 0 := by
  constructor
  · rintro ⟨hsin, hcos⟩
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    obtain ⟨hlo, hhi⟩ := swarmShiftAngle_swarmThetaPreLong_bounds s
    rw [← hk] at hlo hhi hcos
    have hpi : 0 < Real.pi := Real.pi_pos
    have hk_gt : (-2 : ℤ) < k := by
      by_contra hle; push Not at hle
      have hcast : (k : ℝ) ≤ -2 := by exact_mod_cast hle
      nlinarith
    have hk_lt : k < (2 : ℤ) := by
      by_contra hge; push Not at hge
      have hcast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith
    have hk0 : k = 0 := by
      have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · simp at hcos; linarith
      · rfl
      · simp at hcos; linarith
    rw [hk0, Int.cast_zero, zero_mul] at hk
    have hpre : swarmThetaPreLong s = swarmZeroAngle :=
      strictMono_swarmShiftAngle.injective (hk.symm.trans swarmShiftAngle_swarmZeroAngle.symm)
    exact swarmThetaPreLong_eq_zeroAngle_iff.mp hpre
  · rintro rfl
    rw [swarmThetaPreLong_zero, swarmShiftAngle_swarmZeroAngle, Real.sin_zero, Real.cos_zero]
    exact ⟨rfl, zero_le_one⟩

/-- Radial profile `r₁(s)` equal to `1` on `s² ≤ 16/100` and `63/64` on `s² ≥ 23/100`. -/
def swarmR1 (s : ℝ) : ℝ :=
  1 - (1 / 64 : ℝ) * Real.smoothTransition ((s ^ 2 - 16 / 100) / (7 / 100))

lemma contDiff_swarmR1 : ContDiff ℝ ∞ swarmR1 := by
  unfold swarmR1
  exact contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)))

lemma swarmR1_eq_one {s : ℝ} (hs : s ^ 2 ≤ 16 / 100) : swarmR1 s = 1 := by
  unfold swarmR1
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]

lemma swarmR1_eq_63_64 {s : ℝ} (hs : 23 / 100 ≤ s ^ 2) : swarmR1 s = 63 / 64 := by
  unfold swarmR1
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; norm_num

lemma swarmR1_bounds (s : ℝ) : 63 / 64 ≤ swarmR1 s ∧ swarmR1 s ≤ 1 := by
  unfold swarmR1
  have h0 := Real.smoothTransition.nonneg ((s ^ 2 - 16 / 100) / (7 / 100))
  have h1 := Real.smoothTransition.le_one ((s ^ 2 - 16 / 100) / (7 / 100))
  constructor <;> linarith

lemma deriv_swarmR1_zero_of_sq_ge {s : ℝ} (hs : 235 / 1000 ≤ s ^ 2) : deriv swarmR1 s = 0 := by
  have hgt : (23 / 100 : ℝ) < s ^ 2 := by linarith
  have hev : swarmR1 =ᶠ[𝓝 s] fun _ => (63 / 64 : ℝ) :=
    Filter.Eventually.mono
      ((isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds hgt)
      fun t ht => swarmR1_eq_63_64 (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

/-- Blending cutoff `β(s)` equal to `0` on `s² ≤ 235/1000` and `1` on `s² ≥ 1/4`. -/
def swarmBeta (s : ℝ) : ℝ :=
  Real.smoothTransition ((s ^ 2 - 235 / 1000) / (15 / 1000))

lemma contDiff_swarmBeta : ContDiff ℝ ∞ swarmBeta :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

lemma swarmBeta_eq_zero {s : ℝ} (hs : s ^ 2 ≤ 235 / 1000) : swarmBeta s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma swarmBeta_eq_one {s : ℝ} (hs : 1 / 4 ≤ s ^ 2) : swarmBeta s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma swarmBeta_bounds (s : ℝ) : 0 ≤ swarmBeta s ∧ swarmBeta s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma hasDerivAt_swarmBeta (s : ℝ) :
    HasDerivAt swarmBeta
      (deriv Real.smoothTransition ((s ^ 2 - 235 / 1000) / (15 / 1000)) * (2 * s / (15 / 1000))) s := by
  have hq : HasDerivAt (fun t : ℝ => (t ^ 2 - 235 / 1000) / (15 / 1000)) (2 * s / (15 / 1000)) s := by
    have h := (((hasDerivAt_pow 2 s).sub_const (235 / 1000 : ℝ)).div_const (15 / 1000 : ℝ))
    convert h using 1; ring
  exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s hq

/-- Sphere-restricted cap radius `g_s(s) = (63/64) * (2/√3) * √(1 - s²)`. -/
def swarmG (s : ℝ) : ℝ :=
  (63 / 64 : ℝ) * (2 / Real.sqrt 3) * Real.sqrt (1 - s ^ 2)

lemma swarmG_eq_63_64 {s : ℝ} (hs : s ^ 2 = 1 / 4) : swarmG s = 63 / 64 := by
  unfold swarmG
  rw [hs, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
    show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h3]

lemma swarmG_lt_one_of_sq_gt {s : ℝ} (hlo : 235 / 1000 < s ^ 2) (hhi : s ^ 2 < 1) :
    swarmG s < 1 := by
  have hnn : 0 ≤ swarmG s := by unfold swarmG; positivity
  have h23 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hsq : swarmG s ^ 2 < 1 := by
    unfold swarmG
    rw [mul_pow, mul_pow, h23, Real.sq_sqrt (by linarith)]
    nlinarith
  nlinarith

lemma swarmG_ge_63_64_of_sq_le {s : ℝ} (hhi : s ^ 2 ≤ 1 / 4) : 63 / 64 ≤ swarmG s := by
  have hnn : 0 ≤ swarmG s := by unfold swarmG; positivity
  have h23 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hsq : (63 / 64 : ℝ) ^ 2 ≤ swarmG s ^ 2 := by
    unfold swarmG
    rw [mul_pow, mul_pow, h23, Real.sq_sqrt (by linarith)]
    nlinarith
  nlinarith

lemma contDiffOn_swarmG : ContDiffOn ℝ ∞ swarmG (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) := by
  unfold swarmG
  refine contDiffOn_const.mul ?_
  intro s hs
  have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  exact ((Real.contDiffAt_sqrt hpos.ne').comp s
    (contDiff_const.sub (contDiff_id.pow 2)).contDiffAt).contDiffWithinAt

lemma hasDerivAt_swarmG {s : ℝ} (hs : |s| < 3 / 4) :
    HasDerivAt swarmG (-((63 / 64 : ℝ) * (2 / Real.sqrt 3) * (s / Real.sqrt (1 - s ^ 2)))) s := by
  have hab := abs_lt.mp hs
  have hpos : 0 < 1 - s ^ 2 := by nlinarith [hab.1, hab.2]
  have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * s) / (2 * Real.sqrt (1 - s ^ 2))) s := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * s) s := by
      have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)
      exact h.congr_deriv (by ring)
    have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp s h1
    exact h2.congr_deriv (by ring)
  have hfull := hsq.const_mul ((63 / 64 : ℝ) * (2 / Real.sqrt 3))
  have hrt : Real.sqrt (1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  exact hfull.congr_deriv (by field_simp [hrt])

/-- Sphere-restricted second radial profile `r₂(s) = 1 - β(s) * (1 - g_s(s))`. -/
def swarmR2 (s : ℝ) : ℝ :=
  1 - swarmBeta s * (1 - swarmG s)

lemma contDiffOn_swarmR2 : ContDiffOn ℝ ∞ swarmR2 (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) :=
  contDiffOn_const.sub (contDiff_swarmBeta.contDiffOn.mul (contDiffOn_const.sub contDiffOn_swarmG))

lemma swarmR2_eq_one {s : ℝ} (hs : s ^ 2 ≤ 235 / 1000) : swarmR2 s = 1 := by
  unfold swarmR2; rw [swarmBeta_eq_zero hs, zero_mul, sub_zero]

lemma swarmR2_eq_G {s : ℝ} (hs : 1 / 4 ≤ s ^ 2) : swarmR2 s = swarmG s := by
  unfold swarmR2; rw [swarmBeta_eq_one hs, one_mul]; ring

lemma swarmR2_bounds {s : ℝ} (hs : |s| ≤ 1 / 2) : 63 / 64 ≤ swarmR2 s ∧ swarmR2 s ≤ 1 := by
  have hsq : s ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  by_cases h0 : s ^ 2 ≤ 235 / 1000
  · rw [swarmR2_eq_one h0]; norm_num
  · push Not at h0
    have hg1 : swarmG s < 1 := swarmG_lt_one_of_sq_gt h0 (by linarith)
    have hg2 : 63 / 64 ≤ swarmG s := swarmG_ge_63_64_of_sq_le hsq
    obtain ⟨hb0, hb1⟩ := swarmBeta_bounds s
    unfold swarmR2
    constructor <;> nlinarith

lemma hasDerivAt_swarmR2 {s : ℝ} (hs : |s| < 3 / 4) :
    HasDerivAt swarmR2
      (-(deriv Real.smoothTransition ((s ^ 2 - 235 / 1000) / (15 / 1000)) *
          (2 * s / (15 / 1000)) * (1 - swarmG s)) -
        swarmBeta s * ((63 / 64 : ℝ) * (2 / Real.sqrt 3) * (s / Real.sqrt (1 - s ^ 2)))) s := by
  have h1 := hasDerivAt_swarmBeta s
  have h2 := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_swarmG hs)
  have h3 := (hasDerivAt_const s (1 : ℝ)).fun_sub (h1.fun_mul h2)
  exact h3.congr_deriv (by ring)

lemma deriv_swarmR2_zero_of_sq_le {s : ℝ} (hs : s ^ 2 < 235 / 1000) : deriv swarmR2 s = 0 := by
  have hev : swarmR2 =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
    Filter.Eventually.mono ((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds hs)
      fun t ht => swarmR2_eq_one (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

lemma deriv_swarmR2_ne_zero_of_sq_gt {s : ℝ} (hlo : 235 / 1000 < s ^ 2) (hhi : |s| < 3 / 4) :
    (0 < s → deriv swarmR2 s < 0) ∧ (s < 0 → 0 < deriv swarmR2 s) := by
  have hab := abs_lt.mp hhi
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hab.1, hab.2]
  have hGlt : swarmG s < 1 := swarmG_lt_one_of_sq_gt hlo (by linarith)
  have hrt : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hd_st_nn : 0 ≤ deriv Real.smoothTransition ((s ^ 2 - 235 / 1000) / (15 / 1000)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hb_pos : 0 < swarmBeta s := by
    unfold swarmBeta
    by_cases h1 : 1 / 4 ≤ s ^ 2
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]; norm_num
    · push Not at h1
      exact Real.smoothTransition.pos_of_pos (by linarith)
  have hderiv := (hasDerivAt_swarmR2 hhi).deriv
  constructor
  · intro hspos
    rw [hderiv]
    have hA : 0 ≤ deriv Real.smoothTransition ((s ^ 2 - 235 / 1000) / (15 / 1000)) *
        (2 * s / (15 / 1000)) * (1 - swarmG s) := by
      have h1 : 0 ≤ 2 * s / (15 / 1000) := by positivity
      have h2 : 0 ≤ 1 - swarmG s := by linarith
      exact mul_nonneg (mul_nonneg hd_st_nn h1) h2
    have hB : 0 < swarmBeta s * ((63 / 64 : ℝ) * (2 / Real.sqrt 3) * (s / Real.sqrt (1 - s ^ 2))) := by
      positivity
    linarith
  · intro hsneg
    rw [hderiv]
    have hA : deriv Real.smoothTransition ((s ^ 2 - 235 / 1000) / (15 / 1000)) *
        (2 * s / (15 / 1000)) * (1 - swarmG s) ≤ 0 := by
      have h1 : 2 * s / (15 / 1000) ≤ 0 := by linarith
      have h2 : 0 ≤ 1 - swarmG s := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hd_st_nn h1) h2
    have hB : swarmBeta s * ((63 / 64 : ℝ) * (2 / Real.sqrt 3) * (s / Real.sqrt (1 - s ^ 2))) < 0 := by
      have hdiv : s / Real.sqrt (1 - s ^ 2) < 0 := div_neg_of_neg_of_pos hsneg hrt
      have hc : (0 : ℝ) < (63 / 64 : ℝ) * (2 / Real.sqrt 3) := by positivity
      exact mul_neg_of_pos_of_neg hb_pos (mul_neg_of_pos_of_neg hc hdiv)
    linarith

lemma swarm_speed_sq_pos {s : ℝ} (hs : |s| < 3 / 4) :
    0 < deriv swarmThetaPreLong s ^ 2 + deriv swarmR2 s ^ 2 := by
  by_cases h1 : |s| < 495 / 1000
  · have hneg := deriv_swarmThetaPreLong_neg h1
    nlinarith [sq_nonneg (deriv swarmR2 s)]
  · push Not at h1
    have hsq : 235 / 1000 < s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
    have hne : deriv swarmR2 s ≠ 0 := by
      rcases lt_or_gt_of_ne (show s ≠ 0 by intro h0; rw [h0, abs_zero] at h1; norm_num at h1) with hlt | hgt
      · exact ((deriv_swarmR2_ne_zero_of_sq_gt hsq hs).2 hlt).ne'
      · exact ((deriv_swarmR2_ne_zero_of_sq_gt hsq hs).1 hgt).ne
    nlinarith [sq_nonneg (deriv swarmThetaPreLong s), sq_pos_of_ne_zero hne]

/-- Normalized `(θ_pre, r₂)` normal vector components `λ(s), μ(s)` on `(-3/4, 3/4)` (clamped smoothly
to `±1, 0` outside `|s| ≥ 495/1000`). -/
def swarmSpeed (s : ℝ) : ℝ :=
  Real.sqrt (deriv swarmThetaPreLong s ^ 2 + deriv swarmR2 s ^ 2)

def swarmLambda (s : ℝ) : ℝ :=
  if 1 / 2 ≤ s then -1
  else if s ≤ -(1 / 2) then 1
  else deriv swarmR2 s / swarmSpeed s

def swarmMu (s : ℝ) : ℝ :=
  if 1 / 2 ≤ |s| then 0
  else deriv swarmThetaPreLong s / swarmSpeed s

lemma swarmLambda_eq_neg_one {s : ℝ} (hs : 495 / 1000 ≤ s) (hhi : s < 3 / 4) :
    swarmLambda s = -1 := by
  unfold swarmLambda
  by_cases h5 : 1 / 2 ≤ s
  · simp only [h5, ↓reduceIte]
  · simp only [h5, show ¬(s ≤ -(1 / 2)) by linarith, ↓reduceIte]
    have ht0 : deriv swarmThetaPreLong s = 0 :=
      deriv_swarmThetaPreLong_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; exact hs)
    have hsq : 235 / 1000 < s ^ 2 := by nlinarith
    have hrneg : deriv swarmR2 s < 0 := (deriv_swarmR2_ne_zero_of_sq_gt hsq (by rw [abs_of_pos (by linarith)]; exact hhi)).1 (by linarith)
    unfold swarmSpeed
    rw [ht0, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hrneg]
    field_simp [hrneg.ne]

lemma swarmLambda_eq_pos_one {s : ℝ} (hs : s ≤ -(495 / 1000)) (_hlo : -(3 / 4) < s) :
    swarmLambda s = 1 := by
  unfold swarmLambda
  by_cases h5 : s ≤ -(1 / 2)
  · simp only [show ¬(1 / 2 ≤ s) by linarith, h5, ↓reduceIte]
  · simp only [show ¬(1 / 2 ≤ s) by linarith, h5, ↓reduceIte]
    have ht0 : deriv swarmThetaPreLong s = 0 :=
      deriv_swarmThetaPreLong_zero_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith)
    have hsq : 235 / 1000 < s ^ 2 := by nlinarith
    have hrpos : 0 < deriv swarmR2 s := (deriv_swarmR2_ne_zero_of_sq_gt hsq (by rw [abs_of_neg (by linarith)]; linarith)).2 (by linarith)
    unfold swarmSpeed
    rw [ht0, zero_pow (by norm_num), zero_add, Real.sqrt_sq hrpos.le]
    field_simp [hrpos.ne']

lemma swarmLambda_eq_neg_one_of_ge_half {s : ℝ} (hs : 1 / 2 ≤ s) : swarmLambda s = -1 := by
  unfold swarmLambda; simp only [hs, ↓reduceIte]

lemma swarmLambda_eq_pos_one_of_le_neg_half {s : ℝ} (hs : s ≤ -(1 / 2)) : swarmLambda s = 1 := by
  unfold swarmLambda; simp only [show ¬(1 / 2 ≤ s) by linarith, hs, ↓reduceIte]

lemma swarmLambda_eq_div {s : ℝ} (hs : |s| < 3 / 4) :
    swarmLambda s = deriv swarmR2 s / swarmSpeed s := by
  rcases lt_or_ge s (-(1 / 2)) with h1 | h1
  · rw [swarmLambda_eq_pos_one_of_le_neg_half h1.le]
    have ht0 : deriv swarmThetaPreLong s = 0 :=
      deriv_swarmThetaPreLong_zero_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith)
    have hrpos : 0 < deriv swarmR2 s := (deriv_swarmR2_ne_zero_of_sq_gt (by nlinarith) hs).2 (by linarith)
    unfold swarmSpeed
    rw [ht0, zero_pow (by norm_num), zero_add, Real.sqrt_sq hrpos.le, div_self hrpos.ne']
  · rcases le_or_gt (1 / 2) s with h2 | h2
    · rw [swarmLambda_eq_neg_one_of_ge_half h2]
      have ht0 : deriv swarmThetaPreLong s = 0 :=
        deriv_swarmThetaPreLong_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
      have hrneg : deriv swarmR2 s < 0 := (deriv_swarmR2_ne_zero_of_sq_gt (by nlinarith) hs).1 (by linarith)
      unfold swarmSpeed
      rw [ht0, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs, abs_of_neg hrneg]
      field_simp [hrneg.ne]
    · unfold swarmLambda
      by_cases h1' : s = -(1 / 2)
      · subst h1'
        simp only [show ¬((1 / 2 : ℝ) ≤ -(1 / 2)) by norm_num, le_rfl, ↓reduceIte]
        have ht0 : deriv swarmThetaPreLong (-(1 / 2)) = 0 :=
          deriv_swarmThetaPreLong_zero_of_abs_ge (by norm_num)
        have hrpos : 0 < deriv swarmR2 (-(1 / 2)) := (deriv_swarmR2_ne_zero_of_sq_gt (by norm_num) (by norm_num)).2 (by norm_num)
        unfold swarmSpeed
        rw [ht0, zero_pow (by norm_num), zero_add, Real.sqrt_sq hrpos.le, div_self hrpos.ne']
      · simp only [not_le.mpr h2, not_le.mpr (lt_of_le_of_ne h1 (Ne.symm h1')), ↓reduceIte]

lemma swarmMu_eq_zero_of_abs_ge {s : ℝ} (hs : 495 / 1000 ≤ |s|) : swarmMu s = 0 := by
  unfold swarmMu
  by_cases h5 : 1 / 2 ≤ |s|
  · simp only [h5, ↓reduceIte]
  · simp only [h5, ↓reduceIte, deriv_swarmThetaPreLong_zero_of_abs_ge hs, zero_div]

lemma swarmMu_eq_div {s : ℝ} (_hs : |s| < 3 / 4) :
    swarmMu s = deriv swarmThetaPreLong s / swarmSpeed s := by
  unfold swarmMu
  by_cases h5 : 1 / 2 ≤ |s|
  · have h495 : (495 / 1000 : ℝ) ≤ |s| := by linarith
    simp only [h5, ↓reduceIte, deriv_swarmThetaPreLong_zero_of_abs_ge h495, zero_div]
  · simp only [h5, ↓reduceIte]

lemma swarmLambda_sq_add_mu_sq (s : ℝ) : swarmLambda s ^ 2 + swarmMu s ^ 2 = 1 := by
  by_cases h : |s| < 3 / 4
  · rw [swarmLambda_eq_div h, swarmMu_eq_div h]
    have hsp := swarm_speed_sq_pos h
    have hrt : swarmSpeed s ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
    rw [div_pow, div_pow, ← add_div, show swarmSpeed s ^ 2 = deriv swarmThetaPreLong s ^ 2 + deriv swarmR2 s ^ 2 from
      Real.sq_sqrt hsp.le, add_comm, div_self hsp.ne']
  · push Not at h
    rw [swarmMu_eq_zero_of_abs_ge (by linarith)]
    rcases le_abs.mp h with hpos | hneg
    · rw [swarmLambda_eq_neg_one_of_ge_half (by linarith)]; norm_num
    · rw [swarmLambda_eq_pos_one_of_le_neg_half (by linarith)]; norm_num

lemma swarmLambda_abs_le_one (s : ℝ) : |swarmLambda s| ≤ 1 := by
  have h := swarmLambda_sq_add_mu_sq s
  have hsq : swarmLambda s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (swarmMu s)]
  rw [← sq_abs] at hsq; nlinarith [abs_nonneg (swarmLambda s)]

lemma swarmMu_abs_le_one (s : ℝ) : |swarmMu s| ≤ 1 := by
  have h := swarmLambda_sq_add_mu_sq s
  have hsq : swarmMu s ^ 2 ≤ 1 := by nlinarith [sq_nonneg (swarmLambda s)]
  rw [← sq_abs] at hsq; nlinarith [abs_nonneg (swarmMu s)]

private lemma contDiffOn_deriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (deriv f) U := by
  rw [contDiffOn_infty] at hf ⊢
  intro n
  exact (hf (n + 1)).deriv_of_isOpen hU (by simp)

lemma contDiff_swarmLambda : ContDiff ℝ ∞ swarmLambda := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases h1 : 1 / 2 < s
  · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    exact Filter.Eventually.mono ((isOpen_lt continuous_const continuous_id).mem_nhds h1)
      fun t ht => swarmLambda_eq_neg_one_of_ge_half ht.le
  · by_cases h2 : s < -(1 / 2)
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      exact Filter.Eventually.mono ((isOpen_lt continuous_id continuous_const).mem_nhds h2)
        fun t ht => swarmLambda_eq_pos_one_of_le_neg_half ht.le
    · have hs : |s| < 3 / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hopen : IsOpen (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) := isOpen_Ioo
      have hmem : s ∈ Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) := abs_lt.mp hs
      have hdR2 : ContDiffOn ℝ ∞ (deriv swarmR2) (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) :=
        contDiffOn_deriv_of_contDiffOn hopen contDiffOn_swarmR2
      have hdT : ContDiffOn ℝ ∞ (deriv swarmThetaPreLong) (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) :=
        contDiffOn_deriv_of_contDiffOn hopen contDiff_swarmThetaPreLong.contDiffOn
      have hsp_cd : ContDiffAt ℝ ∞ swarmSpeed s := by
        have hsq := ((hdT.contDiffAt (hopen.mem_nhds hmem)).pow 2).add
          ((hdR2.contDiffAt (hopen.mem_nhds hmem)).pow 2)
        exact (Real.contDiffAt_sqrt (swarm_speed_sq_pos hs).ne').comp s hsq
      have hdiv := (hdR2.contDiffAt (hopen.mem_nhds hmem)).div hsp_cd
        (Real.sqrt_pos.mpr (swarm_speed_sq_pos hs)).ne'
      refine hdiv.congr_of_eventuallyEq ?_
      exact Filter.Eventually.mono (hopen.mem_nhds hmem) fun t ht =>
        swarmLambda_eq_div (abs_lt.mpr ht)

lemma contDiff_swarmMu : ContDiff ℝ ∞ swarmMu := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases h1 : 1 / 2 < |s|
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact Filter.Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds h1)
      fun t ht => swarmMu_eq_zero_of_abs_ge (by linarith)
  · have hs : |s| < 3 / 4 := by linarith
    have hopen : IsOpen (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) := isOpen_Ioo
    have hmem : s ∈ Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) := abs_lt.mp hs
    have hdR2 : ContDiffOn ℝ ∞ (deriv swarmR2) (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) :=
      contDiffOn_deriv_of_contDiffOn hopen contDiffOn_swarmR2
    have hdT : ContDiffOn ℝ ∞ (deriv swarmThetaPreLong) (Set.Ioo (-(3 / 4 : ℝ)) (3 / 4)) :=
      contDiffOn_deriv_of_contDiffOn hopen contDiff_swarmThetaPreLong.contDiffOn
    have hsp_cd : ContDiffAt ℝ ∞ swarmSpeed s := by
      have hsq := ((hdT.contDiffAt (hopen.mem_nhds hmem)).pow 2).add
        ((hdR2.contDiffAt (hopen.mem_nhds hmem)).pow 2)
      exact (Real.contDiffAt_sqrt (swarm_speed_sq_pos hs).ne').comp s hsq
    have hdiv := (hdT.contDiffAt (hopen.mem_nhds hmem)).div hsp_cd
      (Real.sqrt_pos.mpr (swarm_speed_sq_pos hs)).ne'
    refine hdiv.congr_of_eventuallyEq ?_
    exact Filter.Eventually.mono (hopen.mem_nhds hmem) fun t ht =>
      swarmMu_eq_div (abs_lt.mpr ht)

lemma swarmLambda_zero_of_sq_lt {s : ℝ} (hs : s ^ 2 < 235 / 1000) : swarmLambda s = 0 := by
  have habs : |s| < 3 / 4 := by
    rw [← sq_abs] at hs; nlinarith [abs_nonneg s]
  rw [swarmLambda_eq_div habs, deriv_swarmR2_zero_of_sq_le hs, zero_div]

lemma deriv_swarmR1_mul_swarmLambda_eq_zero (s : ℝ) : deriv swarmR1 s * swarmLambda s = 0 := by
  by_cases h : 235 / 1000 ≤ s ^ 2
  · rw [deriv_swarmR1_zero_of_sq_ge h, zero_mul]
  · rw [swarmLambda_zero_of_sq_lt (not_le.mp h), mul_zero]

/-! ## Section 2: Spherical Caps, Offsets, and Neck Annulus Homeomorphism -/

/-- The two distinct normal offsets `(±1/2, 0)` on `a4ModelMeridianB`. -/
def swarmContractionOffset (s : Bool) : ClosedD2 :=
  ⟨WithLp.toLp 2 ![if s then (1 / 2 : ℝ) else -(1 / 2), 0], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![if s then (1 / 2 : ℝ) else -(1 / 2), 0] : Euc 2)‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      cases s <;> norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![if s then (1 / 2 : ℝ) else -(1 / 2), 0] : Euc 2)]⟩

lemma swarmContractionOffset_ne : swarmContractionOffset true ≠ swarmContractionOffset false := by
  intro h
  have h0 := congrArg (fun p : ClosedD2 => (p : Euc 2) 0) h
  norm_num [swarmContractionOffset] at h0

/-- Continuous embedding of `ClosedD2` onto the North (`s = true`) or South (`s = false`)
closed cap `{x ∈ SphereS2 | ±x.1 2 ≥ 1/2}`. -/
def swarmContractionCapParam (s : Bool) : C(ClosedD2, SphereS2) where
  toFun u :=
    let z := Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2)
    ⟨WithLp.toLp 2 ![-(Real.sqrt 3 / 2) * (u : Euc 2) 0, -(Real.sqrt 3 / 2) * (u : Euc 2) 1,
        if s then z else -z], by
      rw [SphereS2, mem_sphere_zero_iff_norm]
      have hu : ‖(u : Euc 2)‖ ^ 2 ≤ 1 := by
        have h := mem_closedBall_zero_iff.mp u.2; nlinarith [norm_nonneg (u : Euc 2)]
      have hsq2 : (u : Euc 2) 0 ^ 2 + (u : Euc 2) 1 ^ 2 = ‖(u : Euc 2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hsq : ‖(WithLp.toLp 2 ![-(Real.sqrt 3 / 2) * (u : Euc 2) 0,
            -(Real.sqrt 3 / 2) * (u : Euc 2) 1, if s then z else -z] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hz2 : (if s then z else -z) ^ 2 = 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by
          cases s <;> simp [z, Real.sq_sqrt (show 0 ≤ 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 by nlinarith)]
        rw [hz2]
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsq2, h3]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-(Real.sqrt 3 / 2) * (u : Euc 2) 0,
        -(Real.sqrt 3 / 2) * (u : Euc 2) 1, if s then z else -z] : Euc 3)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)
    · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val)
    · have hz : Continuous (fun u : ClosedD2 => Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
          (continuous_subtype_val.norm.pow 2)))
      cases s
      · exact hz.neg
      · exact hz

lemma swarmContractionCapParam_embedding (s : Bool) :
    IsEmbedding (swarmContractionCapParam s) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ((swarmContractionCapParam s).continuous.isClosedEmbedding fun u v hEq => ?_).isEmbedding
  have h0 := congrArg (fun p : SphereS2 => p.1 0) hEq
  have h1 := congrArg (fun p : SphereS2 => p.1 1) hEq
  have hc : -(Real.sqrt 3 / 2) ≠ 0 := by
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); linarith
  apply Subtype.ext; ext i; fin_cases i
  · exact mul_left_cancel₀ hc h0
  · exact mul_left_cancel₀ hc h1

lemma swarmContractionCapParam_z_true (u : ClosedD2) :
    1 / 2 ≤ (swarmContractionCapParam true u).1 2 := by
  change 1 / 2 ≤ Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2)
  have hu : ‖(u : Euc 2)‖ ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.mp u.2; nlinarith [norm_nonneg (u : Euc 2)]
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by nlinarith
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact Real.sqrt_le_sqrt hsq

lemma swarmContractionCapParam_z_false (u : ClosedD2) :
    (swarmContractionCapParam false u).1 2 ≤ -(1 / 2) := by
  change -Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) ≤ -(1 / 2)
  have h := swarmContractionCapParam_z_true u
  change 1 / 2 ≤ Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) at h
  linarith

lemma swarmContractionCapParam_disjoint :
    Disjoint (Set.range (swarmContractionCapParam true))
      (Set.range (swarmContractionCapParam false)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hEq⟩
  have h1 := swarmContractionCapParam_z_true u
  have h2 := swarmContractionCapParam_z_false v
  rw [hEq] at h2; linarith

/-- The connecting neck `{x ∈ SphereS2 | |x.1 2| ≤ 1/2}`. -/
def swarmContractionNeck : Set SphereS2 :=
  {x : SphereS2 | |x.1 2| ≤ 1 / 2}

lemma swarmContraction_param_cover :
    swarmContractionNeck ∪ Set.range (swarmContractionCapParam true) ∪
      Set.range (swarmContractionCapParam false) = Set.univ := by
  ext x; simp only [mem_union, mem_univ, iff_true]
  by_cases h1 : |x.1 2| ≤ 1 / 2
  · exact Or.inl (Or.inl h1)
  · push Not at h1
    have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp x.2
      have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    let u_raw : Euc 2 := WithLp.toLp 2 ![-(2 / Real.sqrt 3) * x.1 0, -(2 / Real.sqrt 3) * x.1 1]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hu_sq : ‖u_raw‖ ^ 2 = (4 / 3 : ℝ) * (1 - x.1 2 ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u_raw, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hdiv : (-(2 / Real.sqrt 3)) ^ 2 = 4 / 3 := by field_simp [h3pos.ne']; nlinarith
      nlinarith [hxsq, hdiv]
    have hx2_sq : 1 / 4 < x.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    have hu_le : ‖u_raw‖ ≤ 1 := by nlinarith [norm_nonneg u_raw]
    let u : ClosedD2 := ⟨u_raw, mem_closedBall_zero_iff.mpr hu_le⟩
    have hsqrt_eq : Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) = |x.1 2| := by
      have hval : 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 = x.1 2 ^ 2 := by
        change 1 - (3 / 4 : ℝ) * ‖u_raw‖ ^ 2 = _; rw [hu_sq]; ring
      rw [hval, Real.sqrt_sq_eq_abs]
    rcases lt_abs.mp h1 with hpos | hneg
    · refine Or.inl (Or.inr ⟨u, Subtype.ext ?_⟩)
      ext i; fin_cases i
      · change -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * x.1 0) = x.1 0
        field_simp [h3pos.ne']
      · change -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * x.1 1) = x.1 1
        field_simp [h3pos.ne']
      · change Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) = x.1 2
        rw [hsqrt_eq, abs_of_pos (by linarith)]
    · refine Or.inr ⟨u, Subtype.ext ?_⟩
      ext i; fin_cases i
      · change -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * x.1 0) = x.1 0
        field_simp [h3pos.ne']
      · change -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * x.1 1) = x.1 1
        field_simp [h3pos.ne']
      · change -Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) = x.1 2
        rw [hsqrt_eq, abs_of_neg (by linarith)]; ring

lemma swarmContractionNeck_annulus :
    Nonempty (swarmContractionNeck ≃ₜ (Set.Icc (0 : ℝ) 1 × BoundaryS1)) := by
  have hx_norm_xy : ∀ x : swarmContractionNeck,
      0 < Real.sqrt (1 - x.1.1 2 ^ 2) ∧
        ‖(WithLp.toLp 2 ![x.1.1 0, x.1.1 1] : Euc 2)‖ = Real.sqrt (1 - x.1.1 2 ^ 2) := fun x => by
    have hxsq : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 + x.1.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp x.1.2
      have hn : ‖x.1.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have h2 : x.1.1 2 ^ 2 ≤ 1 / 4 := by
      have h : |x.1.1 2| ≤ 1 / 2 := x.2
      rw [← sq_abs]; nlinarith [abs_nonneg (x.1.1 2)]
    have hpos : 0 < 1 - x.1.1 2 ^ 2 := by linarith
    refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
    have hsq : ‖(WithLp.toLp 2 ![x.1.1 0, x.1.1 1] : Euc 2)‖ ^ 2 = 1 - x.1.1 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  refine ⟨{
    toFun := fun x =>
      (⟨x.1.1 2 + 1 / 2, by have h : |x.1.1 2| ≤ 1 / 2 := x.2; have := abs_le.mp h; constructor <;> linarith⟩,
       ⟨(Real.sqrt (1 - x.1.1 2 ^ 2))⁻¹ • WithLp.toLp 2 ![x.1.1 0, x.1.1 1], by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hx_norm_xy x).1.le),
          (hx_norm_xy x).2, inv_mul_cancel₀ (hx_norm_xy x).1.ne']⟩)
    invFun := fun p =>
      let s := p.1.1 - 1 / 2
      let r := Real.sqrt (1 - s ^ 2)
      ⟨⟨WithLp.toLp 2 ![r * p.2.1 0, r * p.2.1 1, s], by
        rw [SphereS2, mem_sphere_zero_iff_norm]
        obtain ⟨hp0, hp1⟩ := p.1.2
        have hs : s ^ 2 ≤ 1 / 4 := by dsimp only [s]; nlinarith
        have hp : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 := by
          have h := mem_sphere_zero_iff_norm.mp p.2.2
          have hn : ‖p.2.1‖ ^ 2 = 1 := by rw [h, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
          simpa [Real.norm_eq_abs, sq_abs] using hn
        have hsq : ‖(WithLp.toLp 2 ![r * p.2.1 0, r * p.2.1 1, s] : Euc 3)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hr2 : r ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
          nlinarith [hp, hr2]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r * p.2.1 0, r * p.2.1 1, s] : Euc 3)]⟩,
        by
          change |s| ≤ 1 / 2
          obtain ⟨hp0, hp1⟩ := p.1.2
          dsimp only [s]; rw [abs_le]; constructor <;> linarith⟩
    left_inv := fun x => by
      apply Subtype.ext; apply Subtype.ext; ext i
      have hpos := (hx_norm_xy x).1
      fin_cases i
      · change Real.sqrt (1 - (x.1.1 2 + 1 / 2 - 1 / 2) ^ 2) *
            ((Real.sqrt (1 - x.1.1 2 ^ 2))⁻¹ * x.1.1 0) = x.1.1 0
        rw [add_sub_cancel_right]; field_simp [hpos.ne']
      · change Real.sqrt (1 - (x.1.1 2 + 1 / 2 - 1 / 2) ^ 2) *
            ((Real.sqrt (1 - x.1.1 2 ^ 2))⁻¹ * x.1.1 1) = x.1.1 1
        rw [add_sub_cancel_right]; field_simp [hpos.ne']
      · change x.1.1 2 + 1 / 2 - 1 / 2 = x.1.1 2; ring
    right_inv := fun p => by
      apply Prod.ext
      · apply Subtype.ext; change p.1.1 - 1 / 2 + 1 / 2 = p.1.1; ring
      · apply Subtype.ext; ext i
        obtain ⟨hp0, hp1⟩ := p.1.2
        have hs : (p.1.1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
        have hpos : 0 < Real.sqrt (1 - (p.1.1 - 1 / 2) ^ 2) := Real.sqrt_pos.mpr (by linarith)
        fin_cases i
        · change (Real.sqrt (1 - (p.1.1 - 1 / 2) ^ 2))⁻¹ *
              (Real.sqrt (1 - (p.1.1 - 1 / 2) ^ 2) * p.2.1 0) = p.2.1 0
          exact inv_mul_cancel_left₀ hpos.ne' _
        · change (Real.sqrt (1 - (p.1.1 - 1 / 2) ^ 2))⁻¹ *
              (Real.sqrt (1 - (p.1.1 - 1 / 2) ^ 2) * p.2.1 1) = p.2.1 1
          exact inv_mul_cancel_left₀ hpos.ne' _
    continuous_toFun := by
      have hx2 : Continuous (fun x : swarmContractionNeck => x.1.1 2) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)
      have hinv_r : Continuous (fun x : swarmContractionNeck => (Real.sqrt (1 - x.1.1 2 ^ 2))⁻¹) :=
        Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_const.sub (hx2.pow 2)))
          (fun x => (hx_norm_xy x).1.ne')
      have hxy : Continuous (fun x : swarmContractionNeck => (WithLp.toLp 2 ![x.1.1 0, x.1.1 1] : Euc 2)) := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)
      exact Continuous.prodMk
        (Continuous.subtype_mk (hx2.add continuous_const) _)
        (Continuous.subtype_mk (hinv_r.smul hxy) _)
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have hs : Continuous (fun p : Set.Icc (0 : ℝ) 1 × BoundaryS1 => p.1.1 - 1 / 2) :=
        (continuous_subtype_val.comp continuous_fst).sub continuous_const
      have hr : Continuous (fun p : Set.Icc (0 : ℝ) 1 × BoundaryS1 => Real.sqrt (1 - (p.1.1 - 1 / 2) ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (hs.pow 2))
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hr.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd))
      · exact hr.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd))
      · exact hs }⟩

/-- The unique equatorial point `(cos φ_*, sin φ_*, 0) ∈ SphereS2` hitting
`DiffTop.cliffordParam 1 (0, 0)` under the shifted long-neck contraction map. -/
def swarmContractionHitPole : SphereS2 :=
  ⟨WithLp.toLp 2 ![Real.cos swarmZeroAngle, Real.sin swarmZeroAngle, 0], by
    rw [SphereS2, mem_sphere_zero_iff_norm]
    have hcs := Real.cos_sq_add_sin_sq swarmZeroAngle
    have hsq : ‖(WithLp.toLp 2 ![Real.cos swarmZeroAngle, Real.sin swarmZeroAngle, 0] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos swarmZeroAngle, Real.sin swarmZeroAngle, 0] : Euc 3)]⟩

/-! ## Section 3: Unshifted Raw Long Neck & Globally `C^∞` Shifted Long Neck in `Euc4` -/

/-- Projection of `x : Euc 3` onto its horizontal `(x 0, x 1)` component in `Euc 2`. -/
def swarmXY (x : Euc 3) : Euc 2 :=
  WithLp.toLp 2 ![x 0, x 1]

lemma contDiff_swarmXY : ContDiff ℝ ∞ swarmXY := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff

lemma norm_swarmXY_sq (x : Euc 3) : ‖swarmXY x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [swarmXY, Real.norm_eq_abs, sq_abs]

/-- Smooth radial cutoff in `‖xy‖`, equal to `0` for `‖xy‖ ≤ 3/5` and `1` for `‖xy‖ ≥ 3/4`. -/
def swarmChiXY (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - 3 / 5) / (3 / 20))

lemma contDiff_swarmChiXY : ContDiff ℝ ∞ swarmChiXY :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma swarmChiXY_eq_zero {r : ℝ} (hr : r ≤ 3 / 5) : swarmChiXY r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma swarmChiXY_eq_one {r : ℝ} (hr : 3 / 4 ≤ r) : swarmChiXY r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Unshifted long-neck Euclidean map `Euc 3 × Euc 2 → Euc4` (smooth on `{‖swarmXY x‖ > 1/2}`),
wrapping around `S¹_θ` via `swarmThetaPreLong`. -/
def swarmBlendNeckRaw (η : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let x := p.1
  let v := swarmClamp2D p.2
  let xy := swarmXY x
  let rxy := ‖xy‖
  let χ := swarmChiXY rxy
  let s := x 2
  let g_xy := (63 / 64 : ℝ) * (2 / Real.sqrt 3) * rxy
  let r2_xy := 1 - swarmBeta s * (1 - g_xy)
  let θ := swarmThetaPreLong s + (η / 8) * swarmLambda s * v 0
  let R1 := ((63 / 64 : ℝ) + χ * (swarmR1 s - 63 / 64)) +
    (1 - Real.cos (η * v 1 / 8) - Real.sin (η * v 1 / 8)) / 64
  let R2 := (g_xy + χ * (r2_xy - g_xy)) *
    ((1 - (Real.cos (η * v 1 / 8) - Real.sin (η * v 1 / 8)) / 64) / (63 / 64)) -
    χ * (η / 8) * swarmMu s * v 0
  euc2ProdToEuc4 (R1 • rotAngle2D θ torusBaseE0, (R2 / rxy) • xy)

/-- Globally `C^∞` shifted long-neck map `Euc 3 × Euc 2 → Euc4`:
- Equals `swarmMeridianBExt (swarmCapArg η p)` identically on `{‖swarmXY p.1‖ ≤ 3/5}` (all `s ∈ ℝ`)
  AND on `{1/2 ≤ |p.1 2|}` (all `xy ∈ Euc 2`);
- Equals `swarmPsiShift (swarmBlendNeckRaw η p)` identically on `{3/4 ≤ ‖swarmXY p.1‖}` whenever
  both radii `R1, R2 > 0` (covering an open neighborhood of `{|x 2| ≤ 5/8}` on `SphereS2`)! -/
def swarmBlendNeckShifted (η : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let x := p.1
  let v := swarmClamp2D p.2
  let xy := swarmXY x
  let rxy := ‖xy‖
  let χ := swarmChiXY rxy
  let s := x 2
  let g_xy := (63 / 64 : ℝ) * (2 / Real.sqrt 3) * rxy
  let r2_xy := 1 - swarmBeta s * (1 - g_xy)
  let θ_sh := swarmThetaShort s + (η / 8) * swarmLambda s * v 0
  let θ_lg := swarmThetaPreLong s + (η / 8) * swarmLambda s * v 0
  let R1_cap := 1 - (Real.cos (η * v 1 / 8) + Real.sin (η * v 1 / 8)) / 64
  let R1_lg := swarmR1 s + (1 - Real.cos (η * v 1 / 8) - Real.sin (η * v 1 / 8)) / 64
  let z1_cap := R1_cap • rotAngle2D (swarmShiftAngle θ_sh) torusBaseE0
  let z1_lg := R1_lg • rotAngle2D (swarmShiftAngle θ_lg) torusBaseE0
  let z1 := (1 - χ) • z1_cap + χ • z1_lg
  let c2 := (1 - (Real.cos (η * v 1 / 8) - Real.sin (η * v 1 / 8)) / 64) / (63 / 64)
  let z2_cap := ((63 / 64 : ℝ) * c2) • swarmDiskShift2D ((2 / Real.sqrt 3) • xy)
  let z2_delta := if rxy = 0 then (0 : Euc 2) else
    ((χ * ((r2_xy - g_xy) * c2 - (η / 8) * swarmMu s * v 0)) / rxy) • swarmAngleShift2D xy
  euc2ProdToEuc4 (z1, z2_cap + z2_delta)

/-- Exact cap parameter map `Euc 3 × Euc 2 → Euc4` feeding `M_B.extMap`. -/
def swarmCapArg (η : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let v := swarmClamp2D p.2
  let s := p.1 2
  euc2ProdToEuc4 (-(2 / Real.sqrt 3) • swarmXY p.1,
    WithLp.toLp 2 ![8 * swarmThetaShort s + η * swarmLambda s * v 0, η * v 1])

lemma contDiff_swarmCapArg (η : ℝ) : ContDiff ℝ ∞ (swarmCapArg η) := by
  unfold swarmCapArg
  have hs : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => swarmClamp2D p.2) :=
    contDiff_swarmClamp2D.comp contDiff_snd
  have hv0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv
  have hv1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv
  have h1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => -(2 / Real.sqrt 3) • swarmXY p.1) :=
    (contDiff_swarmXY.comp contDiff_fst).const_smul (-(2 / Real.sqrt 3))
  have h2 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (WithLp.toLp 2 ![8 * swarmThetaShort (p.1 2) + η * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0,
        η * (swarmClamp2D p.2) 1] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_const.mul (contDiff_swarmThetaShort.comp hs)).add
        ((contDiff_const.mul (contDiff_swarmLambda.comp hs)).mul hv0)
    · exact contDiff_const.mul hv1
  exact euc2ProdToEuc4CLM.contDiff.comp (h1.prodMk h2)

lemma swarmBlendNeckShifted_eq_meridianB_of_chi_zero (η : ℝ) (p : Euc 3 × Euc 2)
    (hchi : ‖swarmXY p.1‖ ≤ 3 / 5) :
    swarmBlendNeckShifted η p = swarmMeridianBExt (swarmCapArg η p) := by
  dsimp only [swarmBlendNeckShifted, swarmMeridianBExt, swarmCapArg]
  rw [swarmChiXY_eq_zero hchi]
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, sub_zero, one_smul, zero_smul, add_zero, zero_mul, zero_div,
    ite_self, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, neg_neg]
  apply congrArg euc2ProdToEuc4
  rw [Prod.mk.injEq]
  constructor
  · congr 1; congr 2; ring
  · congr 1; ring

lemma swarmBlendNeckShifted_eq_meridianB_of_abs_ge_half (η : ℝ) (p : Euc 3 × Euc 2)
    (hs : 1 / 2 ≤ |p.1 2|) :
    swarmBlendNeckShifted η p = swarmMeridianBExt (swarmCapArg η p) := by
  have hsq : 1 / 4 ≤ p.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p.1 2)]
  have hrot_eq :
      rotAngle2D (swarmShiftAngle (swarmThetaPreLong (p.1 2) +
          (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0)) torusBaseE0 =
      rotAngle2D (swarmShiftAngle (swarmThetaShort (p.1 2) +
          (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0)) torusBaseE0 := by
    rcases le_abs.mp hs with hpos | hneg
    · rw [swarmThetaPreLong_eq_pos (by linarith), swarmThetaShort_eq_pos (by linarith)]
      have hsub : 1 / 16 - 2 * Real.pi + η / 8 * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0 =
          (1 / 16 + η / 8 * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0) - 2 * Real.pi := by ring
      rw [hsub]
      have hper : swarmShiftAngle ((1 / 16 + η / 8 * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0) - 2 * Real.pi) =
          swarmShiftAngle (1 / 16 + η / 8 * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0) - 2 * Real.pi := by
        have h := swarmShiftAngle_add_two_pi ((1 / 16 + η / 8 * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0) - 2 * Real.pi)
        rw [sub_add_cancel] at h; linarith
      rw [hper]
      ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    · rw [swarmThetaPreLong_eq_neg (by linarith), swarmThetaShort_eq_neg (by linarith)]
  dsimp only [swarmBlendNeckShifted, swarmMeridianBExt, swarmCapArg]
  rw [swarmR1_eq_63_64 (by linarith), swarmBeta_eq_one hsq, swarmMu_eq_zero_of_abs_ge (by linarith),
    hrot_eq]
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, one_mul, sub_sub_cancel, sub_self, zero_mul, mul_zero,
    zero_div, zero_smul, ite_self, add_zero, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, neg_neg]
  apply congrArg euc2ProdToEuc4
  rw [Prod.mk.injEq]
  constructor
  · have hR1 : (63 / 64 : ℝ) + (1 - Real.cos (η * (swarmClamp2D p.2) 1 / 8) -
        Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64 =
        1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) + Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64 := by ring
    rw [hR1, ← add_smul, sub_add_cancel, one_smul]
    congr 1; congr 2; ring
  · congr 1; ring

lemma swarmBlendNeckShifted_eq_psi_raw (η : ℝ) (p : Euc 3 × Euc 2)
    (hrxy : 3 / 4 ≤ ‖swarmXY p.1‖)
    (hR1pos : 0 < swarmR1 (p.1 2) +
      (1 - Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64)
    (hR2pos : 0 < (1 - swarmBeta (p.1 2) * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖)) *
      ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu (p.1 2) * (swarmClamp2D p.2) 0) :
    swarmBlendNeckShifted η p = swarmPsiShift (swarmBlendNeckRaw η p) := by
  have hrpos : 0 < ‖swarmXY p.1‖ := by linarith
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu_sq : (1 / 2 : ℝ) ≤ ‖(2 / Real.sqrt 3) • swarmXY p.1‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), div_pow, h3sq]
    nlinarith
  have hdisk : swarmDiskShift2D ((2 / Real.sqrt 3) • swarmXY p.1) =
      (2 / Real.sqrt 3) • swarmAngleShift2D (swarmXY p.1) := by
    rw [swarmDiskShift2D_eq_angleShift hu_sq, swarmAngleShift2D_smul_pos (by positivity)]
  dsimp only [swarmBlendNeckShifted, swarmPsiShift, swarmBlendNeckRaw]
  rw [swarmChiXY_eq_one hrxy, hdisk]
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, sub_self, zero_smul, one_smul, zero_add, one_mul, add_sub_cancel,
    hrpos.ne', ↓reduceIte]
  apply congrArg euc2ProdToEuc4
  rw [Prod.mk.injEq]
  constructor
  · exact (swarmAngleShift2D_smul_rotBase hR1pos _).symm
  · rw [smul_smul, ← add_smul]
    have hcoeff : (63 / 64 : ℝ) * ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) -
          Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) / (63 / 64)) * (2 / Real.sqrt 3) +
        ((1 - swarmBeta (p.1 2) * (1 - 63 / 64 * (2 / Real.sqrt 3) * ‖swarmXY p.1‖) -
            63 / 64 * (2 / Real.sqrt 3) * ‖swarmXY p.1‖) *
          ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) -
            Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) / (63 / 64)) -
          η / 8 * swarmMu (p.1 2) * (swarmClamp2D p.2) 0) / ‖swarmXY p.1‖ =
        ((1 - swarmBeta (p.1 2) * (1 - 63 / 64 * (2 / Real.sqrt 3) * ‖swarmXY p.1‖)) *
          ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) -
            Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) / (63 / 64)) -
          η / 8 * swarmMu (p.1 2) * (swarmClamp2D p.2) 0) / ‖swarmXY p.1‖ := by
      field_simp [hrpos.ne']; ring
    rw [hcoeff]
    exact (swarmAngleShift2D_smul_pos (div_pos hR2pos hrpos) _).symm

lemma contDiff_swarmBlendNeckShifted (η : ℝ) : ContDiff ℝ ∞ (swarmBlendNeckShifted η) := by
  have hxy : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => swarmXY p.1) := contDiff_swarmXY.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
  have hv : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => swarmClamp2D p.2) :=
    contDiff_swarmClamp2D.comp contDiff_snd
  have hv0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hv
  have hv1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hv
  have hχ : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => swarmChiXY ‖swarmXY p.1‖) := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases h : ‖swarmXY p.1‖ < 3 / 5
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hxy.continuous.norm continuous_const).mem_nhds h] with q hq
      exact swarmChiXY_eq_zero hq.le
    · push Not at h
      have hne : swarmXY p.1 ≠ 0 := norm_pos_iff.mp (by linarith)
      exact contDiff_swarmChiXY.contDiffAt.comp p ((contDiffAt_norm ℝ hne).comp p hxy.contDiffAt)
  have hrot : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin
  have harg : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => η * (swarmClamp2D p.2) 1 / 8) :=
    (contDiff_const.mul hv1).div_const 8
  have hcos : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => Real.cos (η * (swarmClamp2D p.2) 1 / 8)) :=
    Real.contDiff_cos.comp harg
  have hsin : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => Real.sin (η * (swarmClamp2D p.2) 1 / 8)) :=
    Real.contDiff_sin.comp harg
  have hθ_sh : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      swarmThetaShort (p.1 2) + (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0) :=
    (contDiff_swarmThetaShort.comp hs).add ((contDiff_const.mul (contDiff_swarmLambda.comp hs)).mul hv0)
  have hθ_lg : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      swarmThetaPreLong (p.1 2) + (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0) :=
    (contDiff_swarmThetaPreLong.comp hs).add ((contDiff_const.mul (contDiff_swarmLambda.comp hs)).mul hv0)
  have hz1_cap : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) + Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) •
        rotAngle2D (swarmShiftAngle (swarmThetaShort (p.1 2) + (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0)) torusBaseE0) :=
    (contDiff_const.sub ((hcos.add hsin).div_const 64)).smul (hrot.comp (contDiff_swarmShiftAngle.comp hθ_sh))
  have hz1_lg : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (swarmR1 (p.1 2) + (1 - Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) •
        rotAngle2D (swarmShiftAngle (swarmThetaPreLong (p.1 2) + (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0)) torusBaseE0) :=
    ((contDiff_swarmR1.comp hs).add (((contDiff_const.sub hcos).sub hsin).div_const 64)).smul
      (hrot.comp (contDiff_swarmShiftAngle.comp hθ_lg))
  have hz1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (1 - swarmChiXY ‖swarmXY p.1‖) •
        ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) + Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle (swarmThetaShort (p.1 2) + (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0)) torusBaseE0) +
      swarmChiXY ‖swarmXY p.1‖ •
        ((swarmR1 (p.1 2) + (1 - Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle (swarmThetaPreLong (p.1 2) + (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0)) torusBaseE0)) :=
    ((contDiff_const.sub hχ).smul hz1_cap).add (hχ.smul hz1_lg)
  have hc2 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) / (63 / 64)) :=
    (contDiff_const.sub ((hcos.sub hsin).div_const 64)).div_const (63 / 64)
  have hz2_cap : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      ((63 / 64 : ℝ) * ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) / (63 / 64))) •
        swarmDiskShift2D ((2 / Real.sqrt 3) • swarmXY p.1)) :=
    (contDiff_const.mul hc2).smul (contDiff_swarmDiskShift2D.comp ((contDiff_const (c := (2 / Real.sqrt 3 : ℝ))).smul hxy))
  have hz2_delta : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      if ‖swarmXY p.1‖ = 0 then (0 : Euc 2) else
        ((swarmChiXY ‖swarmXY p.1‖ *
          ((1 - swarmBeta (p.1 2) * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖) -
            (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖) *
            ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) / (63 / 64)) -
            (η / 8) * swarmMu (p.1 2) * (swarmClamp2D p.2) 0)) / ‖swarmXY p.1‖) •
          swarmAngleShift2D (swarmXY p.1)) := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases h : ‖swarmXY p.1‖ < 3 / 5
    · refine (contDiffAt_const (c := (0 : Euc 2))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hxy.continuous.norm continuous_const).mem_nhds h] with q hq
      rw [swarmChiXY_eq_zero hq.le]; simp
    · push Not at h
      have hpos : 0 < ‖swarmXY p.1‖ := by linarith
      have hne : swarmXY p.1 ≠ 0 := norm_pos_iff.mp hpos
      have hrxy_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => ‖swarmXY q.1‖) p :=
        (contDiffAt_norm ℝ hne).comp p hxy.contDiffAt
      have hang_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => swarmAngleShift2D (swarmXY q.1)) p :=
        ContDiffAt.comp (g := swarmAngleShift2D) p
          (contDiffOn_swarmAngleShift2D.contDiffAt (isOpen_ne.mem_nhds hne)) hxy.contDiffAt
      have hg_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 => (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY q.1‖) p :=
        contDiffAt_const.mul hrxy_cd
      have hnum_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
          swarmChiXY ‖swarmXY q.1‖ *
            ((1 - swarmBeta (q.1 2) * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY q.1‖) -
              (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY q.1‖) *
              ((1 - (Real.cos (η * (swarmClamp2D q.2) 1 / 8) - Real.sin (η * (swarmClamp2D q.2) 1 / 8)) / 64) / (63 / 64)) -
              (η / 8) * swarmMu (q.1 2) * (swarmClamp2D q.2) 0)) p :=
        hχ.contDiffAt.mul ((((contDiffAt_const.sub ((contDiff_swarmBeta.comp hs).contDiffAt.mul
          (contDiffAt_const.sub hg_cd))).sub hg_cd).mul hc2.contDiffAt).sub
          ((contDiffAt_const.mul (contDiff_swarmMu.comp hs).contDiffAt).mul hv0.contDiffAt))
      refine ((hnum_cd.div hrxy_cd hpos.ne').smul hang_cd).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hxy.continuous.norm).mem_nhds hpos] with q hq
      simp [(show ‖swarmXY q.1‖ ≠ 0 from hq.ne')]
  exact euc2ProdToEuc4CLM.contDiff.comp (hz1.prodMk (hz2_cap.add hz2_delta))

lemma contDiffOn_swarmBlendNeckRaw (η : ℝ) :
    ContDiffOn ℝ ∞ (swarmBlendNeckRaw η) {p : Euc 3 × Euc 2 | 1 / 2 < ‖swarmXY p.1‖} := by
  let Ω : Set (Euc 3 × Euc 2) := {p | 1 / 2 < ‖swarmXY p.1‖}
  have hxy : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => swarmXY p.1) Ω :=
    (contDiff_swarmXY.comp contDiff_fst).contDiffOn
  have hrxy : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => ‖swarmXY p.1‖) Ω := fun p hp =>
    have hp' : (0 : ℝ) < ‖(swarmXY ∘ Prod.fst) p‖ := lt_trans (by norm_num) (show 1 / 2 < ‖swarmXY p.1‖ from hp)
    ((contDiffAt_norm ℝ (norm_pos_iff.mp hp')).comp p
      (contDiff_swarmXY.comp contDiff_fst).contDiffAt).contDiffWithinAt
  have hs : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 2) Ω :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => swarmClamp2D p.2) Ω :=
    (contDiff_swarmClamp2D.comp contDiff_snd).contDiffOn
  have hv0 : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 0) Ω :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv
  have hv1 : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => (swarmClamp2D p.2) 1) Ω :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv
  have hχ : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => swarmChiXY ‖swarmXY p.1‖) Ω :=
    contDiff_swarmChiXY.comp_contDiffOn hrxy
  have hg : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 => (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖) Ω :=
    contDiffOn_const.mul hrxy
  have hr2 : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      1 - swarmBeta (p.1 2) * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖)) Ω :=
    contDiffOn_const.sub ((contDiff_swarmBeta.comp_contDiffOn hs).mul (contDiffOn_const.sub hg))
  have hθ : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      swarmThetaPreLong (p.1 2) + (η / 8) * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0) Ω :=
    (contDiff_swarmThetaPreLong.comp_contDiffOn hs).add
      ((contDiffOn_const.mul (contDiff_swarmLambda.comp_contDiffOn hs)).mul hv0)
  have hR1 : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      ((63 / 64 : ℝ) + swarmChiXY ‖swarmXY p.1‖ * (swarmR1 (p.1 2) - 63 / 64)) +
        (1 - Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) Ω :=
    (contDiffOn_const.add (hχ.mul ((contDiff_swarmR1.comp_contDiffOn hs).sub contDiffOn_const))).add
      (((contDiffOn_const.sub (Real.contDiff_cos.comp_contDiffOn ((contDiffOn_const.mul hv1).div_const 8))).sub
        (Real.contDiff_sin.comp_contDiffOn ((contDiffOn_const.mul hv1).div_const 8))).div_const 64)
  have hR2 : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      ((63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖ +
        swarmChiXY ‖swarmXY p.1‖ * (1 - swarmBeta (p.1 2) *
          (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖) -
          (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖)) *
        ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) /
          (63 / 64)) -
      swarmChiXY ‖swarmXY p.1‖ * (η / 8) * swarmMu (p.1 2) * (swarmClamp2D p.2) 0) Ω :=
    ((hg.add (hχ.mul (hr2.sub hg))).mul
      ((contDiffOn_const.sub
        (((Real.contDiff_cos.comp_contDiffOn ((contDiffOn_const.mul hv1).div_const 8)).sub
          (Real.contDiff_sin.comp_contDiffOn ((contDiffOn_const.mul hv1).div_const 8))).div_const 64)).div_const
        (63 / 64))).sub
      (((hχ.mul contDiffOn_const).mul (contDiff_swarmMu.comp_contDiffOn hs)).mul hv0)
  have hrot : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin
  have hR2_div : ContDiffOn ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      (((63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖ +
        swarmChiXY ‖swarmXY p.1‖ * (1 - swarmBeta (p.1 2) *
          (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖) -
          (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY p.1‖)) *
        ((1 - (Real.cos (η * (swarmClamp2D p.2) 1 / 8) - Real.sin (η * (swarmClamp2D p.2) 1 / 8)) / 64) /
          (63 / 64)) -
      swarmChiXY ‖swarmXY p.1‖ * (η / 8) * swarmMu (p.1 2) * (swarmClamp2D p.2) 0) / ‖swarmXY p.1‖) Ω :=
    hR2.div hrxy (fun p hp => (show 0 < ‖swarmXY p.1‖ by have hp' : 1 / 2 < ‖swarmXY p.1‖ := hp; linarith).ne')
  exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
    ((hR1.smul (hrot.comp_contDiffOn hθ)).prodMk (hR2_div.smul hxy))

/-! ### Neck Evaluation on `SphereS2` & Containment in `swarmModelStage.thickening ∪ range swarmModelPuncture.framing` -/

lemma swarmBlendNeckRaw_on_sphere_neck {η : ℝ} (x : SphereS2) (v : ClosedD2)
    (hx : |x.1 2| ≤ 5 / 8) :
    let s := x.1 2
    let rxy := Real.sqrt (1 - s ^ 2)
    let θ := swarmThetaPreLong s + (η / 8) * swarmLambda s * (v : Euc 2) 0
    let R1 := swarmR1 s + (1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64
    let R2 := swarmR2 s * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu s * (v : Euc 2) 0
    swarmBlendNeckRaw η (x.1, v.1) =
      euc2ProdToEuc4 (R1 • rotAngle2D θ torusBaseE0, (R2 / rxy) • swarmXY x.1) := by
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_norm : ‖swarmXY x.1‖ = Real.sqrt (1 - x.1 2 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
  have hxy_ge : 3 / 4 ≤ ‖swarmXY x.1‖ := by
    rw [hxy_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    apply Real.sqrt_le_sqrt
    have hsq : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    linarith
  dsimp only [swarmBlendNeckRaw]
  rw [swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp v.2), swarmChiXY_eq_one hxy_ge, hxy_norm]
  simp only [one_mul, add_sub_cancel, swarmR2, swarmG]

private lemma swarm_chordInv_sq_eq {a : Euc 2} (ha : ‖a‖ = 1) (h0 : -1 < a 0) :
    chordInv a ^ 2 = ‖a - torusBaseE0‖ ^ 2 := by
  have hsq : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have h : ‖a‖ ^ 2 = 1 := by rw [ha, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hpos : 0 < (1 + a 0) / 2 := by linarith
  have hdist : ‖a - torusBaseE0‖ ^ 2 = 2 * (1 - a 0) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, sub_zero]
    linarith
  rw [chordInv, div_pow, Real.sq_sqrt hpos.le, hdist]
  have h1p : 1 + a 0 ≠ 0 := by linarith
  field_simp [hpos.ne', h1p]; nlinarith

private lemma a4ModelStage_baseMap_apply_local (w v : Euc 2) :
    a4ModelStage.baseMap (euc2ProdToEuc4 (w, v)) =
      a4CliffordTwist (a4RawBaseMap (euc2ProdToEuc4 (w, v))) := rfl

private lemma a4RawBaseMap_apply_local (w v : Euc 2) :
    a4RawBaseMap (euc2ProdToEuc4 (w, v)) =
      torusChordMap (euc2ProdToEuc4 (EuclideanGeometry.inversion (0 : Euc2) (1 / 8) w, v)) := by
  have h1 : euc4FstCLM (euc2ProdToEuc4 (w, v)) = w := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).1 = w; simp
  have h2 : euc4SndCLM (euc2ProdToEuc4 (w, v)) = v := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (w, v))).2 = v; simp
  change torusChordMap (euc2ProdToEuc4 (EuclideanGeometry.inversion (0 : Euc2) (1 / 8)
      (euc4FstCLM (euc2ProdToEuc4 (w, v))), euc4SndCLM (euc2ProdToEuc4 (w, v)))) = _
  rw [h1, h2]

/-- EVERY point `(r₁ • θ, r₂ • φ)` with `r₁, r₂ ∈ [63/64, 1]` and ANY unit vectors `θ, φ ∈ S¹`
belongs to `a4ModelStage.toThickened.thickening ∪ Set.range a4ModelPuncture.framing`! -/
lemma mem_a4ModelStage_or_puncture_of_square {r₁ r₂ : ℝ} {θ φ : Euc 2}
    (hr1 : 63 / 64 ≤ r₁ ∧ r₁ ≤ 1) (hr2 : 63 / 64 ≤ r₂ ∧ r₂ ≤ 1)
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) :
    euc2ProdToEuc4 (r₁ • θ, r₂ • φ) ∈
      a4ModelStage.toThickened.thickening ∪ Set.range a4ModelPuncture.framing := by
  let θ_raw : BoundaryS1 := ⟨-θ, by rw [mem_sphere_zero_iff_norm, norm_neg, hθ]⟩
  let φ_raw : BoundaryS1 := ⟨-φ, by rw [mem_sphere_zero_iff_norm, norm_neg, hφ]⟩
  let v : ClosedD2 := ⟨WithLp.toLp 2 ![32 * ((r₁ - 1) + (r₂ - 1)), 32 * ((r₁ - 1) - (r₂ - 1))], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![32 * ((r₁ - 1) + (r₂ - 1)), 32 * ((r₁ - 1) - (r₂ - 1))] : Euc 2)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (r₁ - 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr1.1, hr1.2]
      have h2 : (r₂ - 1) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by nlinarith [hr2.1, hr2.2]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![32 * ((r₁ - 1) + (r₂ - 1)), 32 * ((r₁ - 1) - (r₂ - 1))] : Euc 2)]⟩
  have hv0 : |v.1 0| < 2 := by
    change |32 * ((r₁ - 1) + (r₂ - 1))| < 2; rw [abs_lt]; constructor <;> linarith [hr1.1, hr1.2, hr2.1, hr2.2]
  have hv1 : |v.1 1| < 2 := by
    change |32 * ((r₁ - 1) - (r₂ - 1))| < 2; rw [abs_lt]; constructor <;> linarith [hr1.1, hr1.2, hr2.1, hr2.2]
  have htw : a4CliffordTwist (torusThickMap θ_raw.1 φ_raw.1 v.1) = euc2ProdToEuc4 (r₁ • θ, r₂ • φ) := by
    rw [a4CliffordTwist_torusThickMap (mem_sphere_zero_iff_norm.mp θ_raw.2)
      (mem_sphere_zero_iff_norm.mp φ_raw.2) hv0 hv1]
    simp only [θ_raw, φ_raw, v, neg_neg, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1; refine Prod.ext ?_ ?_ <;> (congr 1; ring)
  by_cases hbig : (1 / 16 : ℝ) ≤ ‖θ_raw.1 - torusBaseE0‖ ^ 2 + ‖φ_raw.1 - torusBaseE0‖ ^ 2
  · left
    rw [a4ModelStage.thickening_eq]; right
    exact Set.mem_iUnion.mpr ⟨a4ModelIdx0, torusThickMap θ_raw.1 φ_raw.1 v.1,
      ⟨((θ_raw, φ_raw), v), ⟨hbig, trivial⟩, rfl⟩, htw⟩
  · push Not at hbig
    have hθ0 : -1 < θ_raw.1 0 := by
      have h1 : (θ_raw.1 0 - 1) ^ 2 ≤ ‖θ_raw.1 - torusBaseE0‖ ^ 2 := by
        have h := PiLp.norm_apply_le (θ_raw.1 - torusBaseE0) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h
        have hsq : |θ_raw.1 0 - 1| ^ 2 ≤ ‖θ_raw.1 - torusBaseE0‖ ^ 2 := by
          have hc : (θ_raw.1 - torusBaseE0) 0 = θ_raw.1 0 - 1 := by simp [torusBaseE0]
          rw [hc] at h; nlinarith [abs_nonneg (θ_raw.1 0 - 1), norm_nonneg (θ_raw.1 - torusBaseE0)]
        rwa [sq_abs] at hsq
      nlinarith [sq_nonneg ‖φ_raw.1 - torusBaseE0‖]
    have hφ0 : -1 < φ_raw.1 0 := by
      have h1 : (φ_raw.1 0 - 1) ^ 2 ≤ ‖φ_raw.1 - torusBaseE0‖ ^ 2 := by
        have h := PiLp.norm_apply_le (φ_raw.1 - torusBaseE0) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h
        have hsq : |φ_raw.1 0 - 1| ^ 2 ≤ ‖φ_raw.1 - torusBaseE0‖ ^ 2 := by
          have hc : (φ_raw.1 - torusBaseE0) 0 = φ_raw.1 0 - 1 := by simp [torusBaseE0]
          rw [hc] at h; nlinarith [abs_nonneg (φ_raw.1 0 - 1), norm_nonneg (φ_raw.1 - torusBaseE0)]
        rwa [sq_abs] at hsq
      nlinarith [sq_nonneg ‖θ_raw.1 - torusBaseE0‖]
    let q : Euc 2 := WithLp.toLp 2 ![chordInv θ_raw.1, chordInv φ_raw.1]
    have hq_sq : ‖q‖ ^ 2 = ‖θ_raw.1 - torusBaseE0‖ ^ 2 + ‖φ_raw.1 - torusBaseE0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [q, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [swarm_chordInv_sq_eq (mem_sphere_zero_iff_norm.mp θ_raw.2) hθ0,
        swarm_chordInv_sq_eq (mem_sphere_zero_iff_norm.mp φ_raw.2) hφ0]
    have hq_lt : ‖q‖ < 1 / 4 := by nlinarith [norm_nonneg q]
    have hchord_eq : torusChordMap (euc2ProdToEuc4 (q, v.1)) = torusThickMap θ_raw.1 φ_raw.1 v.1 := by
      unfold torusChordMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, q, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [chordS1_chordInv (mem_sphere_zero_iff_norm.mp θ_raw.2) hθ0,
        chordS1_chordInv (mem_sphere_zero_iff_norm.mp φ_raw.2) hφ0]
    by_cases hsmall : ‖q‖ ≤ 1 / 64
    · right
      let u : ClosedD2 := ⟨(64 : ℝ) • q, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith⟩
      refine ⟨(u, v), ?_⟩
      change a4ModelPunctureExt (handleToEuc4 (u, v)) = _
      rw [a4ModelPunctureExt_eq_twist (u, v)]
      have hsmul : (1 / 64 : ℝ) • (u : Euc 2) = q := by
        change (1 / 64 : ℝ) • ((64 : ℝ) • q) = q; rw [smul_smul]; norm_num
      rw [hsmul, hchord_eq, htw]
    · left
      push Not at hsmall
      have hq_pos : 0 < ‖q‖ := by linarith
      let u_raw : Euc 2 := EuclideanGeometry.inversion (0 : Euc2) (1 / 8) q
      have hu_norm : ‖u_raw‖ = (1 / 64 : ℝ) / ‖q‖ := by
        dsimp only [u_raw]
        have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) q (1 / 8 : ℝ)
        rw [dist_zero_right, dist_zero_right, show (1 / 8 : ℝ) ^ 2 = 1 / 64 by norm_num] at h
        exact h
      have hu_le : ‖u_raw‖ ≤ 1 := by rw [hu_norm, div_le_iff₀ hq_pos]; linarith
      have hu_ge : 1 / 16 ≤ ‖u_raw‖ := by rw [hu_norm, le_div_iff₀ hq_pos]; linarith
      let u : ClosedD2 := ⟨u_raw, mem_closedBall_zero_iff.mpr hu_le⟩
      have hinv_back : EuclideanGeometry.inversion (0 : Euc2) (1 / 8) u_raw = q :=
        EuclideanGeometry.inversion_inversion (0 : Euc2) (by norm_num : (1 / 8 : ℝ) ≠ 0) q
      have hp_mem : (u, v) ∈ puncturedDiscBase 1 (by omega) := by
        intro j
        have hc : punctureCenter 1 j = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
        have hr : punctureRadius 1 = 1 / 16 := by unfold punctureRadius; norm_num
        simpa [hc, hr] using hu_ge
      rw [a4ModelStage.thickening_eq]; left
      refine ⟨handleToEuc4 (u, v), ⟨(u, v), hp_mem, rfl⟩, ?_⟩
      rw [show handleToEuc4 (u, v) = euc2ProdToEuc4 (u.1, v.1) from rfl,
        a4ModelStage_baseMap_apply_local, a4RawBaseMap_apply_local,
        show u.1 = u_raw from rfl, hinv_back, hchord_eq, htw]

lemma swarmBlendNeckShifted_core_mem_body_or_puncture (η : ℝ) {x : SphereS2}
    (hx : x ∈ swarmContractionNeck) :
    swarmBlendNeckShifted η (x.1, 0) ∈
      swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing := by
  have hx58 : |x.1 2| ≤ 5 / 8 := hx.trans (by norm_num)
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_norm : ‖swarmXY x.1‖ = Real.sqrt (1 - x.1 2 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
  have hxy_ge : 3 / 4 ≤ ‖swarmXY x.1‖ := by
    rw [hxy_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    apply Real.sqrt_le_sqrt
    have hsq : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    linarith
  have hrpos : 0 < Real.sqrt (1 - x.1 2 ^ 2) := by
    apply Real.sqrt_pos.mpr; rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2), hx]
  have hpsi : swarmBlendNeckShifted η (x.1, 0) = swarmPsiShift (swarmBlendNeckRaw η (x.1, 0)) := by
    refine swarmBlendNeckShifted_eq_psi_raw η (x.1, 0) hxy_ge ?_ ?_
    · rw [swarmClamp2D_eq_self (by simp)]
      simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_self, add_zero]
      linarith [(swarmR1_bounds (x.1 2)).1]
    · rw [swarmClamp2D_eq_self (by simp), hxy_norm]
      simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
        show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one]
      change 0 < swarmR2 (x.1 2)
      linarith [(swarmR2_bounds hx).1]
  have hraw0 : swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) =
      euc2ProdToEuc4 (swarmR1 (x.1 2) • rotAngle2D (swarmThetaPreLong (x.1 2)) torusBaseE0,
        swarmR2 (x.1 2) • ((Real.sqrt (1 - x.1 2 ^ 2))⁻¹ • swarmXY x.1)) := by
    have h := swarmBlendNeckRaw_on_sphere_neck (η := η) x ⟨0, mem_closedBall_self zero_le_one⟩ hx58
    rw [h]; dsimp only
    simp only [PiLp.zero_apply, mul_zero, zero_div, add_zero, sub_zero, Real.cos_zero, Real.sin_zero,
      sub_self, show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one]
    congr 1; exact Prod.ext rfl (by rw [smul_smul, div_eq_mul_inv])
  have hθ_norm : ‖rotAngle2D (swarmThetaPreLong (x.1 2)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hφ_norm : ‖(Real.sqrt (1 - x.1 2 ^ 2))⁻¹ • swarmXY x.1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le), hxy_norm, inv_mul_cancel₀ hrpos.ne']
  have hmem_raw : swarmBlendNeckRaw η (x.1, 0) ∈
      a4ModelStage.toThickened.thickening ∪ Set.range a4ModelPuncture.framing := by
    change swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) ∈ _
    rw [hraw0]
    exact mem_a4ModelStage_or_puncture_of_square (swarmR1_bounds _) (swarmR2_bounds hx) hθ_norm hφ_norm
  rw [hpsi]
  rcases hmem_raw with hB | hP
  · left; exact ⟨_, hB, rfl⟩
  · right; rw [swarmModelPuncture_framing_range_eq]; exact ⟨_, hP, rfl⟩

lemma swarmBlendNeckShifted_hitPole (η : ℝ) :
    swarmBlendNeckShifted η (swarmContractionHitPole.1, 0) = DiffTop.cliffordParam 1 (0, 0) := by
  have hs0 : swarmContractionHitPole.1 2 = 0 := rfl
  have hxy_eq : swarmXY swarmContractionHitPole.1 = rotAngle2D swarmZeroAngle torusBaseE0 := by
    ext i; fin_cases i <;> simp [swarmXY, swarmContractionHitPole, rotAngle2D, torusBaseE0]
  have hxy_norm : ‖swarmXY swarmContractionHitPole.1‖ = 1 := by
    rw [hxy_eq, norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hpsi : swarmBlendNeckShifted η (swarmContractionHitPole.1, 0) =
      swarmPsiShift (swarmBlendNeckRaw η (swarmContractionHitPole.1, 0)) := by
    refine swarmBlendNeckShifted_eq_psi_raw η (swarmContractionHitPole.1, 0) (by rw [hxy_norm]; norm_num) ?_ ?_
    · rw [swarmClamp2D_eq_self (by simp), hs0, swarmR1_eq_one (by norm_num)]
      simp [Real.cos_zero, Real.sin_zero]
    · rw [swarmClamp2D_eq_self (by simp), hs0, swarmBeta_eq_zero (by norm_num)]
      simp [Real.cos_zero, Real.sin_zero]; norm_num
  have hraw := swarmBlendNeckRaw_on_sphere_neck (η := η) swarmContractionHitPole
    ⟨0, mem_closedBall_self zero_le_one⟩ (by rw [hs0, abs_zero]; norm_num)
  change swarmBlendNeckShifted η (swarmContractionHitPole.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = _
  rw [show swarmBlendNeckShifted η (swarmContractionHitPole.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) =
    swarmPsiShift (swarmBlendNeckRaw η (swarmContractionHitPole.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1))
    from hpsi, hraw]
  dsimp only
  rw [hs0, swarmThetaPreLong_zero, swarmR1_eq_one (by norm_num), swarmR2_eq_one (by norm_num), hxy_eq]
  simp only [PiLp.zero_apply, mul_zero, zero_div, add_zero, sub_zero, Real.cos_zero, Real.sin_zero,
    sub_self, show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one, zero_pow (by norm_num : 2 ≠ 0),
    Real.sqrt_one, div_one, one_smul]
  unfold swarmPsiShift
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4, swarmAngleShift2D_rotBase, swarmShiftAngle_swarmZeroAngle]
  ext i; fin_cases i <;>
    simp [DiffTop.cliffordParam, euc2ProdToEuc4, rotAngle2D, torusBaseE0]

set_option maxHeartbeats 1600000 in
lemma swarmBlendNeckShifted_inter_whitneyQuarter_iff (η : ℝ) {x : SphereS2}
    (hx : x ∈ swarmContractionNeck) :
    swarmBlendNeckShifted η (x.1, 0) ∈ DiffTop.ModelWhitneyQuarter ↔ x = swarmContractionHitPole := by
  constructor
  · intro hW
    have hx58 : |x.1 2| ≤ 5 / 8 := hx.trans (by norm_num)
    have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp x.2
      have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hxy_norm : ‖swarmXY x.1‖ = Real.sqrt (1 - x.1 2 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
    have hxy_ge : 3 / 4 ≤ ‖swarmXY x.1‖ := by
      rw [hxy_norm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      apply Real.sqrt_le_sqrt
      have hsq : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
      linarith
    have hr1 : 0 < swarmR1 (x.1 2) := by linarith [(swarmR1_bounds (x.1 2)).1]
    have hr2 : 0 < swarmR2 (x.1 2) := by linarith [(swarmR2_bounds hx).1]
    have hrxy : 0 < Real.sqrt (1 - x.1 2 ^ 2) := by
      apply Real.sqrt_pos.mpr; rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2), hx]
    have hpsi : swarmBlendNeckShifted η (x.1, 0) = swarmPsiShift (swarmBlendNeckRaw η (x.1, 0)) := by
      refine swarmBlendNeckShifted_eq_psi_raw η (x.1, 0) hxy_ge ?_ ?_
      · rw [swarmClamp2D_eq_self (by simp)]
        simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_self, add_zero]
        exact hr1
      · rw [swarmClamp2D_eq_self (by simp), hxy_norm]
        simp only [PiLp.zero_apply, mul_zero, zero_div, Real.cos_zero, Real.sin_zero, sub_zero,
          show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one]
        exact hr2
    have hraw0 : swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) =
        euc2ProdToEuc4 (swarmR1 (x.1 2) • rotAngle2D (swarmThetaPreLong (x.1 2)) torusBaseE0,
          (swarmR2 (x.1 2) / Real.sqrt (1 - x.1 2 ^ 2)) • swarmXY x.1) := by
      have h := swarmBlendNeckRaw_on_sphere_neck (η := η) x ⟨0, mem_closedBall_self zero_le_one⟩ hx58
      rw [h]; dsimp only
      simp only [PiLp.zero_apply, mul_zero, zero_div, add_zero, sub_zero, Real.cos_zero, Real.sin_zero,
        sub_self, show ((1 - (1 : ℝ) / 64) / (63 / 64)) = 1 by norm_num, mul_one]
    rw [hpsi] at hW
    change swarmPsiShift (swarmBlendNeckRaw η (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1)) ∈ _ at hW
    rw [hraw0] at hW
    unfold swarmPsiShift at hW
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4] at hW
    rw [swarmAngleShift2D_smul_rotBase hr1, swarmAngleShift2D_smul_pos (div_pos hr2 hrxy)] at hW
    have h0_nn : 0 ≤ swarmR1 (x.1 2) * Real.cos (swarmShiftAngle (swarmThetaPreLong (x.1 2))) := by
      simpa [euc2ProdToEuc4, rotAngle2D, torusBaseE0] using hW.1
    have h1_z : swarmR1 (x.1 2) * Real.sin (swarmShiftAngle (swarmThetaPreLong (x.1 2))) = 0 := by
      simpa [euc2ProdToEuc4, rotAngle2D, torusBaseE0] using hW.2.1
    have hcos_nn : 0 ≤ Real.cos (swarmShiftAngle (swarmThetaPreLong (x.1 2))) :=
      nonneg_of_mul_nonneg_right h0_nn hr1
    have hsin_z : Real.sin (swarmShiftAngle (swarmThetaPreLong (x.1 2))) = 0 :=
      (mul_eq_zero.mp h1_z).resolve_left hr1.ne'
    have hx2 : x.1 2 = 0 := swarmShiftAngle_swarmThetaPreLong_hit_iff.mp ⟨hsin_z, hcos_nn⟩
    have hxy_n1 : ‖swarmXY x.1‖ = 1 := by rw [hxy_norm, hx2]; simp
    have h2_nn : 0 ≤ (swarmR2 (x.1 2) / Real.sqrt (1 - x.1 2 ^ 2)) * (swarmAngleShift2D (swarmXY x.1)) 0 := by
      simpa [euc2ProdToEuc4] using hW.2.2.1
    have h3_z : (swarmR2 (x.1 2) / Real.sqrt (1 - x.1 2 ^ 2)) * (swarmAngleShift2D (swarmXY x.1)) 1 = 0 := by
      simpa [euc2ProdToEuc4] using hW.2.2.2
    have hash0 : 0 ≤ (swarmAngleShift2D (swarmXY x.1)) 0 :=
      nonneg_of_mul_nonneg_right h2_nn (div_pos hr2 hrxy)
    have hash1 : (swarmAngleShift2D (swarmXY x.1)) 1 = 0 :=
      (mul_eq_zero.mp h3_z).resolve_left (div_pos hr2 hrxy).ne'
    have hash_n1 : ‖swarmAngleShift2D (swarmXY x.1)‖ = 1 := by rw [norm_swarmAngleShift2D, hxy_n1]
    have hash_eq : swarmAngleShift2D (swarmXY x.1) = torusBaseE0 := by
      have hsq : (swarmAngleShift2D (swarmXY x.1)) 0 ^ 2 + (swarmAngleShift2D (swarmXY x.1)) 1 ^ 2 = 1 := by
        have h : ‖swarmAngleShift2D (swarmXY x.1)‖ ^ 2 = 1 := by rw [hash_n1, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hash1] at hsq
      have ha0 : (swarmAngleShift2D (swarmXY x.1)) 0 = 1 := by nlinarith
      ext i; fin_cases i <;> simp [torusBaseE0, ha0, hash1]
    have hrot_eq : swarmAngleShift2D (rotAngle2D swarmZeroAngle torusBaseE0) = torusBaseE0 := by
      rw [swarmAngleShift2D_rotBase, swarmShiftAngle_swarmZeroAngle]
      ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    have hxy_ne : swarmXY x.1 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hrot_ne : rotAngle2D swarmZeroAngle torusBaseE0 ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq])
    have hxy_val : swarmXY x.1 = rotAngle2D swarmZeroAngle torusBaseE0 :=
      swarmAngleShift2D_injOn hxy_ne hrot_ne (hash_eq.trans hrot_eq.symm)
    have hx0 : x.1 0 = Real.cos swarmZeroAngle := by
      simpa [swarmXY, rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 0) hxy_val
    have hx1 : x.1 1 = Real.sin swarmZeroAngle := by
      simpa [swarmXY, rotAngle2D, torusBaseE0] using congrArg (fun u : Euc 2 => u 1) hxy_val
    apply Subtype.ext; ext i; fin_cases i <;> simp [swarmContractionHitPole, hx0, hx1, hx2]
  · rintro rfl
    rw [swarmBlendNeckShifted_hitPole]
    exact ⟨by simp [DiffTop.cliffordParam], by simp [DiffTop.cliffordParam],
      by simp [DiffTop.cliffordParam], by simp [DiffTop.cliffordParam]⟩

/-! ### Small-`η` Compactness Bounds & Regularity of the Neck Map -/

/-- Exact 3×3 rescaled Jacobian matrix of `(s, v₀, v₁) ↦ (R₁, Θ, R₂)` on `(-3/4, 3/4) × ℝ²`,
continuous at `η = 0` with strictly positive determinant on `[-5/8, 5/8] × ClosedD2`. -/
private def swarmNeckMat (η s v0 v1 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![deriv swarmR1 s, 0, (Real.sin (η * v1 / 8) - Real.cos (η * v1 / 8)) / 512],
    ![deriv swarmThetaPreLong s + (η / 8) * deriv swarmLambda s * v0, (1 / 8 : ℝ) * swarmLambda s, 0],
    ![deriv swarmR2 s * ((1 - (Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64) / (63 / 64)) -
        (η / 8) * deriv swarmMu s * v0,
      -(1 / 8 : ℝ) * swarmMu s,
      swarmR2 s / (63 / 64) * ((Real.sin (η * v1 / 8) + Real.cos (η * v1 / 8)) / 512)]]

private lemma swarmNeckMat_det_zero {s v0 v1 : ℝ} (hs : |s| < 3 / 4) :
    0 < (swarmNeckMat 0 s v0 v1).det := by
  have hdet : (swarmNeckMat 0 s v0 v1).det =
      (1 / 4096 : ℝ) * (deriv swarmThetaPreLong s * swarmMu s + deriv swarmR2 s * swarmLambda s) +
      (1 / 4096 : ℝ) * (swarmR2 s / (63 / 64)) * (deriv swarmR1 s * swarmLambda s) := by
    rw [Matrix.det_fin_three]
    simp [swarmNeckMat, Real.cos_zero, Real.sin_zero]; ring
  rw [hdet, deriv_swarmR1_mul_swarmLambda_eq_zero s, mul_zero, add_zero,
    swarmMu_eq_div hs, swarmLambda_eq_div hs]
  have hsp := swarm_speed_sq_pos hs
  have hrt : 0 < swarmSpeed s := Real.sqrt_pos.mpr hsp
  have hsum : deriv swarmThetaPreLong s * (deriv swarmThetaPreLong s / swarmSpeed s) +
      deriv swarmR2 s * (deriv swarmR2 s / swarmSpeed s) = swarmSpeed s := by
    have hsq : swarmSpeed s ^ 2 = deriv swarmThetaPreLong s ^ 2 + deriv swarmR2 s ^ 2 := Real.sq_sqrt hsp.le
    field_simp [hrt.ne']; linarith
  rw [hsum]; positivity

private lemma swarmNeckMat_det_eq (η s v0 v1 : ℝ) :
    (swarmNeckMat η s v0 v1).det =
      deriv swarmR1 s * ((1 / 8 : ℝ) * swarmLambda s) *
        (swarmR2 s / (63 / 64) * ((Real.sin (η * v1 / 8) + Real.cos (η * v1 / 8)) / 512)) +
      ((Real.sin (η * v1 / 8) - Real.cos (η * v1 / 8)) / 512) *
        ((deriv swarmThetaPreLong s + (η / 8) * deriv swarmLambda s * v0) * (-(1 / 8 : ℝ) * swarmMu s) -
         ((1 / 8 : ℝ) * swarmLambda s) *
          (deriv swarmR2 s * ((1 - (Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64) / (63 / 64)) -
            (η / 8) * deriv swarmMu s * v0)) := by
  rw [Matrix.det_fin_three]; simp [swarmNeckMat]; ring

private lemma swarmNeckMat_det_zero_eq (s : ℝ) :
    (swarmNeckMat 0 s 0 0).det =
      deriv swarmR1 s * ((1 / 8 : ℝ) * swarmLambda s) * (swarmR2 s / (63 / 64) * (1 / 512)) +
      (-(1 / 512 : ℝ)) *
        (deriv swarmThetaPreLong s * (-(1 / 8 : ℝ) * swarmMu s) -
          ((1 / 8 : ℝ) * swarmLambda s) * deriv swarmR2 s) := by
  rw [swarmNeckMat_det_eq]; simp; ring

private lemma swarmNeckMat_det_sub_bound {η s v0 v1 B : ℝ}
    (hηpos : 0 < η) (hηle : η ≤ 1 / 16) (hB : 1 ≤ B)
    (hv0 : |v0| ≤ 1) (hv1 : |v1| ≤ 1)
    (hdR1 : |deriv swarmR1 s| ≤ B) (hdT : |deriv swarmThetaPreLong s| ≤ B)
    (hdL : |deriv swarmLambda s| ≤ B) (hdM : |deriv swarmMu s| ≤ B)
    (hdR2 : |deriv swarmR2 s| ≤ B) (hR2 : |swarmR2 s| ≤ B) :
    |(swarmNeckMat η s v0 v1).det - (swarmNeckMat 0 s 0 0).det| ≤ 7 * B ^ 2 * η := by
  have hB_nn : 0 ≤ B := by linarith
  have hB_le_sq : B ≤ B ^ 2 := by nlinarith
  set t : ℝ := η * v1 / 8
  set a : ℝ := Real.sin t
  set b : ℝ := Real.cos t - 1
  set c : ℝ := η * v0
  have ht_abs : |t| ≤ η / 8 := by
    dsimp only [t]
    rw [abs_div, abs_mul, abs_of_pos hηpos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hmul : η * |v1| ≤ η * 1 := mul_le_mul_of_nonneg_left hv1 hηpos.le
    linarith
  have ha_abs : |a| ≤ η := (Real.abs_sin_le_abs (x := t)).trans (by linarith)
  have hb_abs : |b| ≤ η := by
    have hcos_id : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have h1 : Real.cos t = Real.cos (2 * (t / 2)) := by congr 1; ring
      rw [h1, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hb_eq : b = -(2 * Real.sin (t / 2) ^ 2) := by dsimp only [b]; linarith
    rw [hb_eq, abs_neg, abs_of_nonneg (by positivity)]
    have hsin_le : |Real.sin (t / 2)| ≤ |t| / 2 := by
      simpa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using Real.abs_sin_le_abs (x := t / 2)
    have hsq : Real.sin (t / 2) ^ 2 ≤ (|t| / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have ht_le1 : |t| ≤ 1 := by linarith
    have ht_sq : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have hstep : 2 * (|t| / 2) ^ 2 = |t| ^ 2 / 2 := by ring
    linarith
  have hc_abs : |c| ≤ η := by
    dsimp only [c]; rw [abs_mul, abs_of_pos hηpos]
    have := mul_le_mul_of_nonneg_left hv0 hηpos.le; linarith
  have hL : |swarmLambda s| ≤ 1 := swarmLambda_abs_le_one s
  have hM : |swarmMu s| ≤ 1 := swarmMu_abs_le_one s
  set T1_diff : ℝ := deriv swarmR1 s * ((1 / 8 : ℝ) * swarmLambda s) *
      (swarmR2 s / (63 / 64) * ((a + b) / 512))
  set P0 : ℝ := -(1 / 512 : ℝ)
  set dP : ℝ := (a - b) / 512
  set Q0 : ℝ := deriv swarmThetaPreLong s * (-(1 / 8 : ℝ) * swarmMu s) -
      ((1 / 8 : ℝ) * swarmLambda s) * deriv swarmR2 s
  set dQ : ℝ := ((c / 8) * deriv swarmLambda s) * (-(1 / 8 : ℝ) * swarmMu s) -
      ((1 / 8 : ℝ) * swarmLambda s) * (deriv swarmR2 s * ((a - b) / 63) - (c / 8) * deriv swarmMu s)
  have hdiff : (swarmNeckMat η s v0 v1).det - (swarmNeckMat 0 s 0 0).det =
      T1_diff + dP * Q0 + (P0 + dP) * dQ := by
    rw [swarmNeckMat_det_eq, swarmNeckMat_det_zero_eq]
    have hcos_eq : Real.cos t = 1 + b := by dsimp only [b]; ring
    have hsin_eq : Real.sin t = a := rfl
    change _ = T1_diff + dP * Q0 + (P0 + dP) * dQ
    have hmul_c : η / 8 * deriv swarmLambda s * v0 = (c / 8) * deriv swarmLambda s := by dsimp only [c]; ring
    have hmul_c2 : η / 8 * deriv swarmMu s * v0 = (c / 8) * deriv swarmMu s := by dsimp only [c]; ring
    rw [show η * v1 / 8 = t from rfl, hsin_eq, hcos_eq, hmul_c, hmul_c2]
    dsimp only [T1_diff, P0, dP, Q0, dQ]; ring
  have hT1 : |T1_diff| ≤ B ^ 2 * η := by
    dsimp only [T1_diff]
    rw [abs_mul, abs_mul]
    have h1 : |deriv swarmR1 s * ((1 / 8 : ℝ) * swarmLambda s)| ≤ B := by
      rw [abs_mul, abs_mul, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      have h1b : (1 / 8 : ℝ) * |swarmLambda s| ≤ 1 := by linarith
      exact (mul_le_mul hdR1 h1b (by positivity) hB_nn).trans (by linarith)
    have h2 : |swarmR2 s / (63 / 64) * ((a + b) / 512)| ≤ B * η := by
      rw [abs_mul, abs_div (swarmR2 s) (63 / 64), abs_div (a + b) 512,
        show |(63 / 64 : ℝ)| = 63 / 64 by norm_num,
        show |(512 : ℝ)| = 512 by norm_num]
      have h2a : |swarmR2 s| / (63 / 64) ≤ 2 * B := by linarith [abs_nonneg (swarmR2 s)]
      have h2b : |a + b| / 512 ≤ η / 2 := by
        have hab : |a + b| ≤ 2 * η := (abs_add_le a b).trans (by linarith)
        linarith
      exact (mul_le_mul h2a h2b (by positivity) (by positivity)).trans (by linarith)
    have h12 : |deriv swarmR1 s| * |(1 / 8 : ℝ) * swarmLambda s| ≤ B := by
      simpa [abs_mul] using h1
    have hmul := mul_le_mul h12 h2 (abs_nonneg _) hB_nn
    linarith
  have hdP : |dP| ≤ η := by
    dsimp only [dP]; rw [abs_div, show |(512 : ℝ)| = 512 by norm_num]
    have : |a - b| ≤ 2 * η := (abs_sub a b).trans (by linarith)
    linarith
  have hPdP : |P0 + dP| ≤ 1 := by
    refine (abs_add_le P0 dP).trans ?_
    have hP0 : |P0| = 1 / 512 := by dsimp only [P0]; norm_num
    rw [hP0]; linarith
  have hQ0 : |Q0| ≤ 2 * B ^ 2 := by
    dsimp only [Q0]
    refine (abs_sub _ _).trans ?_
    have h1 : |deriv swarmThetaPreLong s * (-(1 / 8 : ℝ) * swarmMu s)| ≤ B := by
      rw [abs_mul, abs_mul, show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      have : (1 / 8 : ℝ) * |swarmMu s| ≤ 1 := by linarith
      exact (mul_le_mul hdT this (by positivity) hB_nn).trans (by linarith)
    have h2 : |((1 / 8 : ℝ) * swarmLambda s) * deriv swarmR2 s| ≤ B := by
      rw [abs_mul, abs_mul, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      have : (1 / 8 : ℝ) * |swarmLambda s| ≤ 1 := by linarith
      exact (mul_le_mul this hdR2 (abs_nonneg _) (by norm_num)).trans (by linarith)
    linarith
  have hdQ : |dQ| ≤ 4 * B ^ 2 * η := by
    dsimp only [dQ]
    refine (abs_sub _ _).trans ?_
    have hterm1 : |c / 8 * deriv swarmLambda s * (-(1 / 8 : ℝ) * swarmMu s)| ≤ B * η := by
      rw [abs_mul, abs_mul, abs_mul, abs_div, show |(8 : ℝ)| = 8 by norm_num,
        show |-(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      have h1a : |c| / 8 * |deriv swarmLambda s| ≤ η * B :=
        mul_le_mul (by linarith) hdL (abs_nonneg _) hηpos.le
      have h1b : (1 / 8 : ℝ) * |swarmMu s| ≤ 1 := by linarith
      exact (mul_le_mul h1a h1b (by positivity) (by positivity)).trans (by linarith)
    have hterm2 : |(1 / 8 : ℝ) * swarmLambda s * (deriv swarmR2 s * ((a - b) / 63) - c / 8 * deriv swarmMu s)| ≤ 3 * B * η := by
      rw [abs_mul, abs_mul, show |(1 / 8 : ℝ)| = 1 / 8 by norm_num]
      have h2a : (1 / 8 : ℝ) * |swarmLambda s| ≤ 1 := by linarith
      have h2b : |deriv swarmR2 s * ((a - b) / 63) - c / 8 * deriv swarmMu s| ≤ 3 * B * η := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_div, show |(63 : ℝ)| = 63 by norm_num, abs_mul, abs_div,
          show |(8 : ℝ)| = 8 by norm_num]
        have hab : |a - b| / 63 ≤ 2 * η := by
          have : |a - b| ≤ 2 * η := (abs_sub a b).trans (by linarith)
          linarith
        have hp1 : |deriv swarmR2 s| * (|a - b| / 63) ≤ B * (2 * η) :=
          mul_le_mul hdR2 hab (by positivity) hB_nn
        have hp2 : |c| / 8 * |deriv swarmMu s| ≤ η * B :=
          mul_le_mul (by linarith) hdM (abs_nonneg _) hηpos.le
        linarith
      exact (mul_le_mul h2a h2b (abs_nonneg _) (by norm_num)).trans (by linarith)
    have h4 : 4 * B * η ≤ 4 * B ^ 2 * η := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le_sq (by norm_num : (0 : ℝ) ≤ 4)) hηpos.le
      linarith
    linarith
  rw [hdiff]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  rw [abs_mul dP Q0, abs_mul (P0 + dP) dQ]
  have hmul1 : |dP| * |Q0| ≤ η * (2 * B ^ 2) := mul_le_mul hdP hQ0 (abs_nonneg _) hηpos.le
  have hmul2 : |P0 + dP| * |dQ| ≤ 1 * (4 * B ^ 2 * η) := mul_le_mul hPdP hdQ (abs_nonneg _) (by norm_num)
  linarith

private lemma swarmNeck_radii_bounds {η s : ℝ} {v : ClosedD2}
    (hηpos : 0 < η) (hηle : η ≤ 1 / 16) (hs : s ∈ Set.Icc (-(5 / 8 : ℝ)) (5 / 8)) :
    (3 / 4 : ℝ) < swarmR1 s + (1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64 ∧
    swarmR1 s + (1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64 < 5 / 4 ∧
    (3 / 4 : ℝ) < swarmR2 s * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu s * (v : Euc 2) 0 ∧
    swarmR2 s * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu s * (v : Euc 2) 0 < 5 / 4 := by
  have hv0 : |(v : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 0).trans
    (mem_closedBall_zero_iff.mp v.2)
  have hcs1 : |1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)| ≤ 3 := by
    have hc := Real.abs_cos_le_one (η * (v : Euc 2) 1 / 8)
    have hsi := Real.abs_sin_le_one (η * (v : Euc 2) 1 / 8)
    rw [abs_le] at hc hsi ⊢; constructor <;> linarith
  have hcs2 : |Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)| ≤ 2 := by
    have hc := Real.abs_cos_le_one (η * (v : Euc 2) 1 / 8)
    have hsi := Real.abs_sin_le_one (η * (v : Euc 2) 1 / 8)
    rw [abs_le] at hc hsi ⊢; constructor <;> linarith
  have hr1b := swarmR1_bounds s
  have hr2b : 63 / 64 * (4 / 5 : ℝ) < swarmR2 s ∧ swarmR2 s ≤ 1 := by
    by_cases h5 : |s| ≤ 1 / 2
    · have hb := swarmR2_bounds h5; exact ⟨by linarith [hb.1], hb.2⟩
    · push Not at h5
      have hsq : 1 / 4 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      rw [swarmR2_eq_G hsq]
      have hsqhi : s ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; have h := abs_le.mpr hs; nlinarith [abs_nonneg s]
      have hgnn : 0 ≤ swarmG s := by unfold swarmG; positivity
      have h23 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hg_sq : (63 / 64 * (4 / 5 : ℝ)) ^ 2 < swarmG s ^ 2 := by
        unfold swarmG
        rw [mul_pow, mul_pow, mul_pow, h23, Real.sq_sqrt (by linarith)]
        have h1ms : (39 / 64 : ℝ) ≤ 1 - s ^ 2 := by linarith
        have hcalc : (63 / 64 : ℝ) ^ 2 * (4 / 5) ^ 2 < (63 / 64 : ℝ) ^ 2 * (4 / 3) * (39 / 64) := by norm_num
        nlinarith
      exact ⟨by nlinarith, (swarmG_lt_one_of_sq_gt (by linarith) (by linarith)).le⟩
  have hmu : |(η / 8) * swarmMu s * (v : Euc 2) 0| ≤ 1 / 128 := by
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < η / 8)]
    have h1 := swarmMu_abs_le_one s
    have h12 : η / 8 * |swarmMu s| ≤ 1 / 128 := by nlinarith [abs_nonneg (swarmMu s)]
    nlinarith [abs_nonneg ((v : Euc 2) 0)]
  refine ⟨by linarith [(abs_le.mp hcs1).1, hr1b.1], by linarith [(abs_le.mp hcs1).2, hr1b.2], ?_, ?_⟩
  · have hfac : (62 / 64 : ℝ) / (63 / 64) ≤
        (1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64) := by
      rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 63 / 64)]
      linarith [(abs_le.mp hcs2).2]
    have hprod : 63 / 64 * (4 / 5 : ℝ) * ((62 / 64 : ℝ) / (63 / 64)) ≤
        swarmR2 s * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) :=
      mul_le_mul hr2b.1.le hfac (by norm_num) (by linarith [hr2b.1])
    linarith [(abs_le.mp hmu).2]
  · have hfac : (1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64) ≤
        (66 / 64 : ℝ) / (63 / 64) := by
      rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 63 / 64)]
      linarith [(abs_le.mp hcs2).1]
    have hprod : swarmR2 s * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) ≤
        1 * ((66 / 64 : ℝ) / (63 / 64)) :=
      mul_le_mul hr2b.2 hfac (by linarith [(abs_le.mp hcs2).2]) (by norm_num)
    linarith [(abs_le.mp hmu).1]

private lemma exists_swarmNeck_eta :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 8 ∧
      ∀ η ∈ Set.Ioo (0 : ℝ) η₀, ∀ s ∈ Set.Icc (-(5 / 8 : ℝ)) (5 / 8), ∀ v : ClosedD2,
        0 < (swarmNeckMat η s ((v : Euc 2) 0) ((v : Euc 2) 1)).det ∧
        (3 / 4 : ℝ) < swarmR1 s + (1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64 ∧
        swarmR1 s + (1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64 < 5 / 4 ∧
        (3 / 4 : ℝ) < swarmR2 s * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) -
          (η / 8) * swarmMu s * (v : Euc 2) 0 ∧
        swarmR2 s * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) -
          (η / 8) * swarmMu s * (v : Euc 2) 0 < 5 / 4 := by
  let I : Set ℝ := Set.Icc (-(5 / 8 : ℝ)) (5 / 8)
  have hI_ne : I.Nonempty := ⟨0, by dsimp only [I]; norm_num⟩
  have hI_sub : I ⊆ Set.Ioo (-(3 / 4 : ℝ)) (3 / 4) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcont_dR1 : Continuous (deriv swarmR1) :=
    (contDiff_swarmR1.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv (by simp)
  have hcont_dT : Continuous (deriv swarmThetaPreLong) :=
    (contDiff_swarmThetaPreLong.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv (by simp)
  have hcont_dL : Continuous (deriv swarmLambda) :=
    (contDiff_swarmLambda.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv (by simp)
  have hcont_dM : Continuous (deriv swarmMu) :=
    (contDiff_swarmMu.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv (by simp)
  have hcont_R2 : ContinuousOn swarmR2 I := contDiffOn_swarmR2.continuousOn.mono hI_sub
  have hcont_dR2 : ContinuousOn (deriv swarmR2) I :=
    (contDiffOn_deriv_of_contDiffOn isOpen_Ioo contDiffOn_swarmR2).continuousOn.mono hI_sub
  have hcont_det0 : ContinuousOn (fun s : ℝ => (swarmNeckMat 0 s 0 0).det) I := by
    have h1 : ContinuousOn (fun s : ℝ =>
        deriv swarmR1 s * ((1 / 8 : ℝ) * swarmLambda s) * (swarmR2 s / (63 / 64) * (1 / 512)) +
        (-(1 / 512 : ℝ)) *
          (deriv swarmThetaPreLong s * (-(1 / 8 : ℝ) * swarmMu s) -
            ((1 / 8 : ℝ) * swarmLambda s) * deriv swarmR2 s)) I :=
      ((hcont_dR1.continuousOn.mul (continuousOn_const.mul contDiff_swarmLambda.continuous.continuousOn)).mul
        ((hcont_R2.div_const (63 / 64)).mul continuousOn_const)).add
        (continuousOn_const.mul ((hcont_dT.continuousOn.mul (continuousOn_const.mul contDiff_swarmMu.continuous.continuousOn)).sub
          ((continuousOn_const.mul contDiff_swarmLambda.continuous.continuousOn).mul hcont_dR2)))
    exact h1.congr fun s _ => swarmNeckMat_det_zero_eq s
  obtain ⟨s₀, hs₀I, hs₀min⟩ := isCompact_Icc.exists_isMinOn hI_ne hcont_det0
  let m : ℝ := (swarmNeckMat 0 s₀ 0 0).det
  have hm_pos : 0 < m := swarmNeckMat_det_zero (abs_lt.mpr (hI_sub hs₀I))
  let G : ℝ → ℝ := fun s =>
    |deriv swarmR1 s| + |deriv swarmThetaPreLong s| + |deriv swarmLambda s| +
    |deriv swarmMu s| + |deriv swarmR2 s| + |swarmR2 s|
  have hcont_G : ContinuousOn G I :=
    (((((hcont_dR1.abs.continuousOn.add hcont_dT.abs.continuousOn).add hcont_dL.abs.continuousOn).add
      hcont_dM.abs.continuousOn).add hcont_dR2.abs).add hcont_R2.abs)
  obtain ⟨s₁, hs₁I, hs₁max⟩ := isCompact_Icc.exists_isMaxOn hI_ne hcont_G
  let B : ℝ := 1 + G s₁
  have hGs₁_nn : 0 ≤ G s₁ := by dsimp only [G]; positivity
  have hB_ge : 1 ≤ B := by dsimp only [B]; linarith
  have hB2_pos : 0 < 14 * B ^ 2 := by positivity
  let η₀ : ℝ := min (m / (14 * B ^ 2)) (1 / 16)
  refine ⟨η₀, lt_min (div_pos hm_pos hB2_pos) (by norm_num),
    (min_le_right _ _).trans (by norm_num), fun η hη s hs v => ?_⟩
  have hη_le : η ≤ 1 / 16 := hη.2.le.trans (min_le_right _ _)
  have hη_lt : η < m / (14 * B ^ 2) := hη.2.trans_le (min_le_left _ _)
  have hG_le : G s ≤ B := by
    have h1 : G s ≤ G s₁ := hs₁max hs
    dsimp only [B]; linarith
  have hv0 : |(v : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 0).trans
    (mem_closedBall_zero_iff.mp v.2)
  have hv1 : |(v : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 1).trans
    (mem_closedBall_zero_iff.mp v.2)
  have hdiff := swarmNeckMat_det_sub_bound hη.1 hη_le hB_ge hv0 hv1
    (by dsimp only [G] at hG_le; linarith [abs_nonneg (deriv swarmThetaPreLong s), abs_nonneg (deriv swarmLambda s), abs_nonneg (deriv swarmMu s), abs_nonneg (deriv swarmR2 s), abs_nonneg (swarmR2 s)])
    (by dsimp only [G] at hG_le; linarith [abs_nonneg (deriv swarmR1 s), abs_nonneg (deriv swarmLambda s), abs_nonneg (deriv swarmMu s), abs_nonneg (deriv swarmR2 s), abs_nonneg (swarmR2 s)])
    (by dsimp only [G] at hG_le; linarith [abs_nonneg (deriv swarmR1 s), abs_nonneg (deriv swarmThetaPreLong s), abs_nonneg (deriv swarmMu s), abs_nonneg (deriv swarmR2 s), abs_nonneg (swarmR2 s)])
    (by dsimp only [G] at hG_le; linarith [abs_nonneg (deriv swarmR1 s), abs_nonneg (deriv swarmThetaPreLong s), abs_nonneg (deriv swarmLambda s), abs_nonneg (deriv swarmR2 s), abs_nonneg (swarmR2 s)])
    (by dsimp only [G] at hG_le; linarith [abs_nonneg (deriv swarmR1 s), abs_nonneg (deriv swarmThetaPreLong s), abs_nonneg (deriv swarmLambda s), abs_nonneg (deriv swarmMu s), abs_nonneg (swarmR2 s)])
    (by dsimp only [G] at hG_le; linarith [abs_nonneg (deriv swarmR1 s), abs_nonneg (deriv swarmThetaPreLong s), abs_nonneg (deriv swarmLambda s), abs_nonneg (deriv swarmMu s), abs_nonneg (deriv swarmR2 s)])
  have hsmall : 7 * B ^ 2 * η < m / 2 := by
    have hmul : 14 * B ^ 2 * η < m := by
      have := mul_lt_mul_of_pos_left hη_lt hB2_pos
      rwa [mul_div_cancel₀ _ hB2_pos.ne'] at this
    linarith
  have hm_le : m ≤ (swarmNeckMat 0 s 0 0).det := hs₀min hs
  have hdet : 0 < (swarmNeckMat η s ((v : Euc 2) 0) ((v : Euc 2) 1)).det := by
    linarith [(abs_le.mp hdiff).1]
  exact ⟨hdet, swarmNeck_radii_bounds hη.1 hη_le hs⟩

/-- Helper: local left-inverse implies bijective `fderiv` on `Euc n`. -/
private lemma bij_fderiv_of_local_leftInv {n : ℕ} {f g : Euc n → Euc n} {z : Euc n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g (f z))
    (hinv : (g ∘ f) =ᶠ[𝓝 z] id) : Function.Bijective (fderiv ℝ f z) := by
  have h1 : fderiv ℝ (g ∘ f) z = fderiv ℝ id z := hinv.fderiv_eq
  rw [fderiv_comp z hg hf, fderiv_id] at h1
  have hinj : Function.Injective (fderiv ℝ f z) := fun a b hab => by
    have ha (w : Euc n) : fderiv ℝ g (f z) (fderiv ℝ f z w) = w :=
      congrArg (fun L : Euc n →L[ℝ] Euc n => L w) h1
    rw [← ha a, ← ha b, hab]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma contDiff_sphereLocalParam4D_swarm (x : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · exact contDiff_sphereS2HemisphereMinusOriented

private lemma sphereLocalParam4D_mem_sphere (x : SphereS2) (u : Euc 2) :
    sphereLocalParam4D x u ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere u
  · exact sphereS2HemisphereMinus_mem_sphere _

private lemma sphereLocalParam4D_leftInv_plus (u : Euc 2) :
    let q := sphereS2HemispherePlus u
    (WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)] : Euc 2) = u := by
  intro q
  have hd : stereoDenom u ≠ 0 := stereoDenom_ne_zero u
  have h1q : 1 + q 2 = 2 / stereoDenom u := by
    change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = _
    unfold stereoDenom at hd ⊢; field_simp [hd]; ring
  ext i; fin_cases i
  · change (2 * u 0 / stereoDenom u) / (1 + q 2) = u 0
    rw [h1q]; field_simp [hd]
  · change (2 * u 1 / stereoDenom u) / (1 + q 2) = u 1
    rw [h1q]; field_simp [hd]

private lemma sphereLocalParam4D_leftInv_minus (u : Euc 2) :
    let q := sphereS2HemisphereMinusOriented u
    (WithLp.toLp 2 ![q 0 / (1 - q 2), -(q 1 / (1 - q 2))] : Euc 2) = u := by
  intro q
  let u' : Euc 2 := WithLp.toLp 2 ![u 0, -u 1]
  have hd : stereoDenom u' ≠ 0 := stereoDenom_ne_zero u'
  have h1q : 1 - q 2 = 2 / stereoDenom u' := by
    change 1 - (u' 0 ^ 2 + u' 1 ^ 2 - 1) / stereoDenom u' = _
    unfold stereoDenom at hd ⊢; field_simp [hd]; ring
  ext i; fin_cases i
  · change (2 * u' 0 / stereoDenom u') / (1 - q 2) = u 0
    have hu'0 : u' 0 = u 0 := rfl
    rw [h1q, hu'0]; field_simp [hd]
  · change -((2 * u' 1 / stereoDenom u') / (1 - q 2)) = u 1
    have hu'1 : u' 1 = -u 1 := rfl
    rw [h1q, hu'1]; field_simp [hd]

private def swarmNeckM3d (η : ℝ) (w : Euc4) : Euc4 :=
  let s := w 0
  let α := w 1
  let v0 := w 2
  let v1 := w 3
  let θ := swarmThetaPreLong s + (η / 8) * swarmLambda s * v0
  let R1 := swarmR1 s + (1 - Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64
  let R2 := swarmR2 s * ((1 - (Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64) / (63 / 64)) -
    (η / 8) * swarmMu s * v0
  WithLp.toLp 2 ![R1, θ, R2, α]

private def swarmNeckPolar (φ₀ : Euc 2) (p : Euc4) : Euc4 :=
  euc2ProdToEuc4 (p 0 • rotAngle2D (p 1) torusBaseE0, p 2 • rotAngle2D (p 3) φ₀)

private lemma swarmNeckM3d_contDiffAt {η : ℝ} {w₀ : Euc4} (hs34 : |w₀ 0| < 3 / 4) :
    ContDiffAt ℝ ∞ (swarmNeckM3d η) w₀ := by
  have h0 : ContDiffAt ℝ ∞ (fun w : Euc4 => w 0) w₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun w : Euc4 => w 1) w₀ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun w : Euc4 => w 2) w₀ := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun w : Euc4 => w 3) w₀ := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
  have hR2_at : ContDiffAt ℝ ∞ swarmR2 (w₀ 0) :=
    contDiffOn_swarmR2.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hs34))
  have hR2_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => swarmR2 (w 0)) w₀ :=
    ContDiffAt.comp (g := swarmR2) w₀ hR2_at h0
  have harg : ContDiffAt ℝ ∞ (fun w : Euc4 => η * w 3 / 8) w₀ := (contDiffAt_const.mul h3).div_const 8
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_swarmR1.contDiffAt.comp w₀ h0).add
      (((contDiffAt_const.sub (Real.contDiff_cos.contDiffAt.comp w₀ harg)).sub
        (Real.contDiff_sin.contDiffAt.comp w₀ harg)).div_const 64)
  · exact (contDiff_swarmThetaPreLong.contDiffAt.comp w₀ h0).add
      ((contDiffAt_const.mul (contDiff_swarmLambda.contDiffAt.comp w₀ h0)).mul h2)
  · exact (hR2_cd.mul (((contDiffAt_const.sub (((Real.contDiff_cos.contDiffAt.comp w₀ harg).sub
      (Real.contDiff_sin.contDiffAt.comp w₀ harg)).div_const 64)).div_const (63 / 64)))).sub
      ((contDiffAt_const.mul (contDiff_swarmMu.contDiffAt.comp w₀ h0)).mul h2)
  · exact h1

private lemma swarmNeckM3d_bij {η : ℝ} (hηpos : 0 < η) {w₀ : Euc4} (hs34 : |w₀ 0| < 3 / 4)
    (hdet : 0 < (swarmNeckMat η (w₀ 0) (w₀ 2) (w₀ 3)).det) :
    Function.Bijective (fderiv ℝ (swarmNeckM3d η) w₀) := by
  have hM_diff : DifferentiableAt ℝ (swarmNeckM3d η) w₀ :=
    (swarmNeckM3d_contDiffAt hs34).differentiableAt (by simp)
  let s₀ := w₀ 0
  let v0 := w₀ 2
  let v1 := w₀ 3
  let A := swarmNeckMat η s₀ v0 v1
  have hcoord_line (k j : Fin 4) (val : ℝ)
      (hd : HasDerivAt (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single k (1 : ℝ)) j) val 0) :
      (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single k (1 : ℝ))) j = val := by
    have hline : HasDerivAt (fun t : ℝ => w₀ + t • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) w₀).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ)))
    have h0' : w₀ + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) = w₀ := by simp
    have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp w₀ hM_diff.hasFDerivAt
    rw [← h0'] at hfd
    have hcomp := hfd.comp_hasDerivAt 0 hline
    rw [h0'] at hcomp
    exact hcomp.unique hd
  have hR1_d : HasDerivAt swarmR1 (deriv swarmR1 s₀) (s₀ + 0) := by
    rw [add_zero]; exact (contDiff_swarmR1.differentiable (by simp) s₀).hasDerivAt
  have hT_d : HasDerivAt swarmThetaPreLong (deriv swarmThetaPreLong s₀) (s₀ + 0) := by
    rw [add_zero]; exact (contDiff_swarmThetaPreLong.differentiable (by simp) s₀).hasDerivAt
  have hL_d : HasDerivAt swarmLambda (deriv swarmLambda s₀) (s₀ + 0) := by
    rw [add_zero]; exact (contDiff_swarmLambda.differentiable (by simp) s₀).hasDerivAt
  have hMu_d : HasDerivAt swarmMu (deriv swarmMu s₀) (s₀ + 0) := by
    rw [add_zero]; exact (contDiff_swarmMu.differentiable (by simp) s₀).hasDerivAt
  have hR2_d : HasDerivAt swarmR2 (deriv swarmR2 s₀) (s₀ + 0) := by
    rw [add_zero]
    exact ((contDiffOn_swarmR2.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hs34))).differentiableAt (by simp)).hasDerivAt
  have hadd_e (k : Fin 4) (t : ℝ) : ∀ j : Fin 4,
      (w₀ + t • EuclideanSpace.single k (1 : ℝ)) j = w₀ j + if j = k then t else 0 := fun j => by
    simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  have hs_t : HasDerivAt (fun t : ℝ => s₀ + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) s₀).fun_add (hasDerivAt_id 0)
  have hcol0_0 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (0 : Fin 4) 1)) 0 = A 0 0 := by
    apply hcoord_line 0 0
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (0 : Fin 4) 1) 0) =
        fun t => swarmR1 (s₀ + t) + (1 - Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64 := by
      funext t; simp [swarmNeckM3d, hadd_e, s₀, v1]
    rw [hEq]
    have h1 := (hR1_d.comp (0 : ℝ) hs_t).add_const
      ((1 - Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64)
    exact h1.congr_deriv (by simp [A, swarmNeckMat])
  have hcol0_1 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (0 : Fin 4) 1)) 1 = A 1 0 := by
    apply hcoord_line 0 1
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (0 : Fin 4) 1) 1) =
        fun t => swarmThetaPreLong (s₀ + t) + (η / 8) * swarmLambda (s₀ + t) * v0 := by
      funext t; simp [swarmNeckM3d, hadd_e, s₀, v0]
    rw [hEq]
    have h1 := hT_d.comp (0 : ℝ) hs_t
    have h2 := ((hL_d.comp (0 : ℝ) hs_t).const_mul (η / 8)).mul_const v0
    exact (h1.fun_add h2).congr_deriv (by simp [A, swarmNeckMat])
  have hcol0_2 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (0 : Fin 4) 1)) 2 = A 2 0 := by
    apply hcoord_line 0 2
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (0 : Fin 4) 1) 2) =
        fun t => swarmR2 (s₀ + t) * ((1 - (Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64) / (63 / 64)) -
          (η / 8) * swarmMu (s₀ + t) * v0 := by
      funext t; simp [swarmNeckM3d, hadd_e, s₀, v0, v1]
    rw [hEq]
    have h1 := (hR2_d.comp (0 : ℝ) hs_t).mul_const ((1 - (Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64) / (63 / 64))
    have h2 := ((hMu_d.comp (0 : ℝ) hs_t).const_mul (η / 8)).mul_const v0
    exact (h1.fun_sub h2).congr_deriv (by simp [A, swarmNeckMat])
  have hcol0_3 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (0 : Fin 4) 1)) 3 = 0 := by
    apply hcoord_line 0 3
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (0 : Fin 4) 1) 3) = fun _ => w₀ 1 := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hcol1_0 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (1 : Fin 4) 1)) 0 = 0 := by
    apply hcoord_line 1 0
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (1 : Fin 4) 1) 0) = fun _ => swarmNeckM3d η w₀ 0 := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hcol1_1 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (1 : Fin 4) 1)) 1 = 0 := by
    apply hcoord_line 1 1
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (1 : Fin 4) 1) 1) = fun _ => swarmNeckM3d η w₀ 1 := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hcol1_2 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (1 : Fin 4) 1)) 2 = 0 := by
    apply hcoord_line 1 2
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (1 : Fin 4) 1) 2) = fun _ => swarmNeckM3d η w₀ 2 := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hcol1_3 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (1 : Fin 4) 1)) 3 = 1 := by
    apply hcoord_line 1 3
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (1 : Fin 4) 1) 3) = fun t => w₀ 1 + t := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; simpa using (hasDerivAt_const (0 : ℝ) (w₀ 1)).fun_add (hasDerivAt_id 0)
  have hv0_t : HasDerivAt (fun t : ℝ => v0 + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) v0).fun_add (hasDerivAt_id 0)
  have hcol2_0 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (2 : Fin 4) 1)) 0 = η * A 0 1 := by
    apply hcoord_line 2 0
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (2 : Fin 4) 1) 0) = fun _ => swarmNeckM3d η w₀ 0 := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; exact (hasDerivAt_const (0 : ℝ) (swarmNeckM3d η w₀ 0)).congr_deriv (by simp [A, swarmNeckMat])
  have hcol2_1 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (2 : Fin 4) 1)) 1 = η * A 1 1 := by
    apply hcoord_line 2 1
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (2 : Fin 4) 1) 1) =
        fun t => swarmThetaPreLong s₀ + (η / 8) * swarmLambda s₀ * (v0 + t) := by
      funext t; simp [swarmNeckM3d, hadd_e, s₀, v0]
    rw [hEq]
    have h1 := hv0_t.const_mul ((η / 8) * swarmLambda s₀)
    exact ((hasDerivAt_const (0 : ℝ) (swarmThetaPreLong s₀)).fun_add h1).congr_deriv (by simp [A, swarmNeckMat]; ring)
  have hcol2_2 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (2 : Fin 4) 1)) 2 = η * A 2 1 := by
    apply hcoord_line 2 2
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (2 : Fin 4) 1) 2) =
        fun t => swarmR2 s₀ * ((1 - (Real.cos (η * v1 / 8) - Real.sin (η * v1 / 8)) / 64) / (63 / 64)) -
          (η / 8) * swarmMu s₀ * (v0 + t) := by
      funext t; simp [swarmNeckM3d, hadd_e, s₀, v0, v1]
    rw [hEq]
    have h1 := hv0_t.const_mul ((η / 8) * swarmMu s₀)
    exact ((hasDerivAt_const (0 : ℝ) _).fun_sub h1).congr_deriv (by simp [A, swarmNeckMat]; ring)
  have hcol2_3 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (2 : Fin 4) 1)) 3 = 0 := by
    apply hcoord_line 2 3
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (2 : Fin 4) 1) 3) = fun _ => w₀ 1 := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have harg_d : HasDerivAt (fun t : ℝ => η * (v1 + t) / 8) (η / 8) 0 := by
    have h := (((hasDerivAt_const (0 : ℝ) v1).fun_add (hasDerivAt_id 0)).const_mul η).div_const 8
    exact h.congr_deriv (by ring)
  have hcol3_0 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (3 : Fin 4) 1)) 0 = η * A 0 2 := by
    apply hcoord_line 3 0
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (3 : Fin 4) 1) 0) =
        fun t => swarmR1 s₀ + (1 - Real.cos (η * (v1 + t) / 8) - Real.sin (η * (v1 + t) / 8)) / 64 := by
      funext t; simp [swarmNeckM3d, hadd_e, s₀, v1]
    rw [hEq]
    have hcos := (Real.hasDerivAt_cos (η * (v1 + 0) / 8)).comp (0 : ℝ) harg_d
    have hsin := (Real.hasDerivAt_sin (η * (v1 + 0) / 8)).comp (0 : ℝ) harg_d
    have h1 := (hasDerivAt_const (0 : ℝ) (swarmR1 s₀)).fun_add
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hcos).fun_sub hsin).div_const 64)
    exact h1.congr_deriv (by simp [A, swarmNeckMat]; ring)
  have hcol3_1 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (3 : Fin 4) 1)) 1 = η * A 1 2 := by
    apply hcoord_line 3 1
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (3 : Fin 4) 1) 1) = fun _ => swarmNeckM3d η w₀ 1 := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; exact (hasDerivAt_const (0 : ℝ) (swarmNeckM3d η w₀ 1)).congr_deriv (by simp [A, swarmNeckMat])
  have hcol3_2 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (3 : Fin 4) 1)) 2 = η * A 2 2 := by
    apply hcoord_line 3 2
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (3 : Fin 4) 1) 2) =
        fun t => swarmR2 s₀ * ((1 - (Real.cos (η * (v1 + t) / 8) - Real.sin (η * (v1 + t) / 8)) / 64) / (63 / 64)) -
          (η / 8) * swarmMu s₀ * v0 := by
      funext t; simp [swarmNeckM3d, hadd_e, s₀, v0, v1]
    rw [hEq]
    have hcos := (Real.hasDerivAt_cos (η * (v1 + 0) / 8)).comp (0 : ℝ) harg_d
    have hsin := (Real.hasDerivAt_sin (η * (v1 + 0) / 8)).comp (0 : ℝ) harg_d
    have h1 := ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hcos.fun_sub hsin).div_const 64)).div_const (63 / 64)).const_mul (swarmR2 s₀)).sub_const ((η / 8) * swarmMu s₀ * v0)
    exact h1.congr_deriv (by simp [A, swarmNeckMat]; ring)
  have hcol3_3 : (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single (3 : Fin 4) 1)) 3 = 0 := by
    apply hcoord_line 3 3
    have hEq : (fun t : ℝ => swarmNeckM3d η (w₀ + t • EuclideanSpace.single (3 : Fin 4) 1) 3) = fun _ => w₀ 1 := by
      funext t; simp [swarmNeckM3d, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hinj : Function.Injective (fderiv ℝ (swarmNeckM3d η) w₀) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha_decomp : a = a 0 • EuclideanSpace.single (0 : Fin 4) 1 +
        a 1 • EuclideanSpace.single (1 : Fin 4) 1 +
        a 2 • EuclideanSpace.single (2 : Fin 4) 1 +
        a 3 • EuclideanSpace.single (3 : Fin 4) 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have happly (j : Fin 4) : (fderiv ℝ (swarmNeckM3d η) w₀ a) j =
        a 0 * (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single 0 1)) j +
        a 1 * (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single 1 1)) j +
        a 2 * (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single 2 1)) j +
        a 3 * (fderiv ℝ (swarmNeckM3d η) w₀ (EuclideanSpace.single 3 1)) j := by
      conv_lhs => rw [ha_decomp]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have ha1 : a 1 = 0 := by
      have h3 := congrArg (fun u : Euc4 => u 3) ha
      rw [happly 3, hcol0_3, hcol1_3, hcol2_3, hcol3_3] at h3
      simpa using h3
    let uvec : Fin 3 → ℝ := ![a 0, η * a 2, η * a 3]
    have hAu : A.mulVec uvec = 0 := by
      ext j
      fin_cases j
      · have h0 := congrArg (fun u : Euc4 => u 0) ha
        rw [happly 0, hcol0_0, hcol1_0, hcol2_0, hcol3_0] at h0
        simp only [PiLp.zero_apply] at h0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, uvec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
        change A 0 0 * a 0 + A 0 1 * (η * a 2) + A 0 2 * (η * a 3) = 0
        linarith
      · have h1 := congrArg (fun u : Euc4 => u 1) ha
        rw [happly 1, hcol0_1, hcol1_1, hcol2_1, hcol3_1] at h1
        simp only [PiLp.zero_apply] at h1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, uvec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
        change A 1 0 * a 0 + A 1 1 * (η * a 2) + A 1 2 * (η * a 3) = 0
        linarith
      · have h2 := congrArg (fun u : Euc4 => u 2) ha
        rw [happly 2, hcol0_2, hcol1_2, hcol2_2, hcol3_2] at h2
        simp only [PiLp.zero_apply] at h2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, uvec, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
        change A 2 0 * a 0 + A 2 1 * (η * a 2) + A 2 2 * (η * a 3) = 0
        linarith
    have hu0 : uvec = 0 := by
      have h := congrArg (fun w => A⁻¹.mulVec w) hAu
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet.ne'),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    have ha0 : a 0 = 0 := congrFun hu0 0
    have ha2 : a 2 = 0 := (mul_eq_zero.mp (congrFun hu0 1)).resolve_left hηpos.ne'
    have ha3 : a 3 = 0 := (mul_eq_zero.mp (congrFun hu0 2)).resolve_left hηpos.ne'
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma swarmNeckPolar_contDiff (φ₀ : Euc 2) :
    ContDiff ℝ ∞ (swarmNeckPolar φ₀) := by
  have hp (k : Fin 4) : ContDiff ℝ ∞ (fun p : Euc4 => p k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hrot1 : ContDiff ℝ ∞ (fun p : Euc4 => rotAngle2D (p 1) torusBaseE0) := by
    have hEq : (fun p : Euc4 => rotAngle2D (p 1) torusBaseE0) = fun p => WithLp.toLp 2 ![Real.cos (p 1), Real.sin (p 1)] := by
      funext p; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos.comp (hp 1); exact Real.contDiff_sin.comp (hp 1)
  have hrot2 : ContDiff ℝ ∞ (fun p : Euc4 => rotAngle2D (p 3) φ₀) := by
    have hEq : (fun p : Euc4 => rotAngle2D (p 3) φ₀) = fun p =>
        WithLp.toLp 2 ![Real.cos (p 3) * φ₀ 0 - Real.sin (p 3) * φ₀ 1,
          Real.sin (p 3) * φ₀ 0 + Real.cos (p 3) * φ₀ 1] := by
      funext p; ext i; fin_cases i <;> simp [rotAngle2D]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((Real.contDiff_cos.comp (hp 3)).mul contDiff_const).sub ((Real.contDiff_sin.comp (hp 3)).mul contDiff_const)
    · exact ((Real.contDiff_sin.comp (hp 3)).mul contDiff_const).add ((Real.contDiff_cos.comp (hp 3)).mul contDiff_const)
  exact euc2ProdToEuc4CLM.contDiff.comp (((hp 0).smul hrot1).prodMk ((hp 2).smul hrot2))

private lemma swarmNeckPolar_bij {φ₀ : Euc 2} (hφ₀_sq : φ₀ 0 ^ 2 + φ₀ 1 ^ 2 = 1)
    {p₀ : Euc4} (hp0_pos : 0 < p₀ 0) (hp2_pos : 0 < p₀ 2) (hp3_0 : p₀ 3 = 0) :
    Function.Bijective (fderiv ℝ (swarmNeckPolar φ₀) p₀) := by
  have hP_diff : DifferentiableAt ℝ (swarmNeckPolar φ₀) p₀ :=
    (swarmNeckPolar_contDiff φ₀).differentiable (by simp) p₀
  have hcoord_line (k j : Fin 4) (val : ℝ)
      (hd : HasDerivAt (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single k (1 : ℝ)) j) val 0) :
      (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single k (1 : ℝ))) j = val := by
    have hline : HasDerivAt (fun t : ℝ => p₀ + t • EuclideanSpace.single k (1 : ℝ))
        (EuclideanSpace.single k (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p₀).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ)))
    have h0' : p₀ + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) = p₀ := by simp
    have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp p₀ hP_diff.hasFDerivAt
    rw [← h0'] at hfd
    have hcomp := hfd.comp_hasDerivAt 0 hline
    rw [h0'] at hcomp
    exact hcomp.unique hd
  have hadd_e (k : Fin 4) (t : ℝ) : ∀ j : Fin 4,
      (p₀ + t • EuclideanSpace.single k (1 : ℝ)) j = p₀ j + if j = k then t else 0 := fun j => by
    simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  have hc00 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) 0 = Real.cos (p₀ 1) := by
    apply hcoord_line 0 0
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 0 1) 0) = fun t => (p₀ 0 + t) * Real.cos (p₀ 1) := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, rotAngle2D, torusBaseE0, hadd_e]
    rw [hEq]
    exact (((hasDerivAt_const 0 (p₀ 0)).fun_add (hasDerivAt_id 0)).mul_const (Real.cos (p₀ 1))).congr_deriv (by ring)
  have hc01 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) 1 = Real.sin (p₀ 1) := by
    apply hcoord_line 0 1
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 0 1) 1) = fun t => (p₀ 0 + t) * Real.sin (p₀ 1) := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, rotAngle2D, torusBaseE0, hadd_e]
    rw [hEq]
    exact (((hasDerivAt_const 0 (p₀ 0)).fun_add (hasDerivAt_id 0)).mul_const (Real.sin (p₀ 1))).congr_deriv (by ring)
  have hc02 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) 2 = 0 := by
    apply hcoord_line 0 2
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 0 1) 2) = fun _ => swarmNeckPolar φ₀ p₀ 2 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc03 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) 3 = 0 := by
    apply hcoord_line 0 3
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 0 1) 3) = fun _ => swarmNeckPolar φ₀ p₀ 3 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc10 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) 0 = -(p₀ 0 * Real.sin (p₀ 1)) := by
    apply hcoord_line 1 0
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 1 1) 0) = fun t => p₀ 0 * Real.cos (p₀ 1 + t) := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, rotAngle2D, torusBaseE0, hadd_e]
    rw [hEq]
    have h := ((Real.hasDerivAt_cos (p₀ 1 + 0)).comp (0 : ℝ) ((hasDerivAt_const 0 (p₀ 1)).fun_add (hasDerivAt_id 0))).const_mul (p₀ 0)
    exact h.congr_deriv (by simp)
  have hc11 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) 1 = p₀ 0 * Real.cos (p₀ 1) := by
    apply hcoord_line 1 1
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 1 1) 1) = fun t => p₀ 0 * Real.sin (p₀ 1 + t) := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, rotAngle2D, torusBaseE0, hadd_e]
    rw [hEq]
    have h := ((Real.hasDerivAt_sin (p₀ 1 + 0)).comp (0 : ℝ) ((hasDerivAt_const 0 (p₀ 1)).fun_add (hasDerivAt_id 0))).const_mul (p₀ 0)
    exact h.congr_deriv (by simp)
  have hc12 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) 2 = 0 := by
    apply hcoord_line 1 2
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 1 1) 2) = fun _ => swarmNeckPolar φ₀ p₀ 2 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc13 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) 3 = 0 := by
    apply hcoord_line 1 3
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 1 1) 3) = fun _ => swarmNeckPolar φ₀ p₀ 3 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc20 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) 0 = 0 := by
    apply hcoord_line 2 0
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 2 1) 0) = fun _ => swarmNeckPolar φ₀ p₀ 0 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc21 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) 1 = 0 := by
    apply hcoord_line 2 1
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 2 1) 1) = fun _ => swarmNeckPolar φ₀ p₀ 1 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc22 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) 2 = φ₀ 0 := by
    apply hcoord_line 2 2
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 2 1) 2) = fun t => (p₀ 2 + t) * φ₀ 0 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, rotAngle2D, hadd_e, hp3_0]
    rw [hEq]
    exact (((hasDerivAt_const 0 (p₀ 2)).fun_add (hasDerivAt_id 0)).mul_const (φ₀ 0)).congr_deriv (by ring)
  have hc23 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) 3 = φ₀ 1 := by
    apply hcoord_line 2 3
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 2 1) 3) = fun t => (p₀ 2 + t) * φ₀ 1 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, rotAngle2D, hadd_e, hp3_0]
    rw [hEq]
    exact (((hasDerivAt_const 0 (p₀ 2)).fun_add (hasDerivAt_id 0)).mul_const (φ₀ 1)).congr_deriv (by ring)
  have hc30 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) 0 = 0 := by
    apply hcoord_line 3 0
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 3 1) 0) = fun _ => swarmNeckPolar φ₀ p₀ 0 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc31 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) 1 = 0 := by
    apply hcoord_line 3 1
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 3 1) 1) = fun _ => swarmNeckPolar φ₀ p₀ 1 := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, hadd_e]
    rw [hEq]; exact hasDerivAt_const 0 _
  have hc32 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) 2 = -(p₀ 2 * φ₀ 1) := by
    apply hcoord_line 3 2
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 3 1) 2) =
        fun t => p₀ 2 * (Real.cos t * φ₀ 0 - Real.sin t * φ₀ 1) := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, rotAngle2D, hadd_e, hp3_0]
    rw [hEq]
    have h := (((Real.hasDerivAt_cos 0).mul_const (φ₀ 0)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (φ₀ 1))).const_mul (p₀ 2)
    exact h.congr_deriv (by simp)
  have hc33 : (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) 3 = p₀ 2 * φ₀ 0 := by
    apply hcoord_line 3 3
    have hEq : (fun t : ℝ => swarmNeckPolar φ₀ (p₀ + t • EuclideanSpace.single 3 1) 3) =
        fun t => p₀ 2 * (Real.sin t * φ₀ 0 + Real.cos t * φ₀ 1) := by
      funext t; simp [swarmNeckPolar, euc2ProdToEuc4, rotAngle2D, hadd_e, hp3_0]
    rw [hEq]
    have h := (((Real.hasDerivAt_sin 0).mul_const (φ₀ 0)).fun_add ((Real.hasDerivAt_cos 0).mul_const (φ₀ 1))).const_mul (p₀ 2)
    exact h.congr_deriv (by simp)
  have hinj : Function.Injective (fderiv ℝ (swarmNeckPolar φ₀) p₀) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha_decomp : a = a 0 • EuclideanSpace.single (0 : Fin 4) 1 +
        a 1 • EuclideanSpace.single (1 : Fin 4) 1 +
        a 2 • EuclideanSpace.single (2 : Fin 4) 1 +
        a 3 • EuclideanSpace.single (3 : Fin 4) 1 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have happly (j : Fin 4) : (fderiv ℝ (swarmNeckPolar φ₀) p₀ a) j =
        a 0 * (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 0 1)) j +
        a 1 * (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 1 1)) j +
        a 2 * (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 2 1)) j +
        a 3 * (fderiv ℝ (swarmNeckPolar φ₀) p₀ (EuclideanSpace.single 3 1)) j := by
      conv_lhs => rw [ha_decomp]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : a 0 * Real.cos (p₀ 1) - a 1 * p₀ 0 * Real.sin (p₀ 1) = 0 := by
      have h := congrArg (fun u : Euc4 => u 0) ha
      rw [happly 0, hc00, hc10, hc20, hc30] at h
      simp only [PiLp.zero_apply] at h; linarith
    have h1 : a 0 * Real.sin (p₀ 1) + a 1 * p₀ 0 * Real.cos (p₀ 1) = 0 := by
      have h := congrArg (fun u : Euc4 => u 1) ha
      rw [happly 1, hc01, hc11, hc21, hc31] at h
      simp only [PiLp.zero_apply] at h; linarith
    have h2 : a 2 * φ₀ 0 - a 3 * p₀ 2 * φ₀ 1 = 0 := by
      have h := congrArg (fun u : Euc4 => u 2) ha
      rw [happly 2, hc02, hc12, hc22, hc32] at h
      simp only [PiLp.zero_apply] at h; linarith
    have h3 : a 2 * φ₀ 1 + a 3 * p₀ 2 * φ₀ 0 = 0 := by
      have h := congrArg (fun u : Euc4 => u 3) ha
      rw [happly 3, hc03, hc13, hc23, hc33] at h
      simp only [PiLp.zero_apply] at h; linarith
    have hsc := Real.sin_sq_add_cos_sq (p₀ 1)
    have ha0 : a 0 = 0 := by
      calc a 0 = a 0 * (Real.sin (p₀ 1) ^ 2 + Real.cos (p₀ 1) ^ 2) := by rw [hsc, mul_one]
        _ = (a 0 * Real.cos (p₀ 1) - a 1 * p₀ 0 * Real.sin (p₀ 1)) * Real.cos (p₀ 1) +
            (a 0 * Real.sin (p₀ 1) + a 1 * p₀ 0 * Real.cos (p₀ 1)) * Real.sin (p₀ 1) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have ha1 : a 1 = 0 := by
      have hmul : a 1 * p₀ 0 = 0 := by
        calc a 1 * p₀ 0 = (a 1 * p₀ 0) * (Real.sin (p₀ 1) ^ 2 + Real.cos (p₀ 1) ^ 2) := by rw [hsc, mul_one]
          _ = -(a 0 * Real.cos (p₀ 1) - a 1 * p₀ 0 * Real.sin (p₀ 1)) * Real.sin (p₀ 1) +
              (a 0 * Real.sin (p₀ 1) + a 1 * p₀ 0 * Real.cos (p₀ 1)) * Real.cos (p₀ 1) := by ring
          _ = 0 := by rw [h0, h1]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hp0_pos.ne'
    have ha2 : a 2 = 0 := by
      calc a 2 = a 2 * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hφ₀_sq, mul_one]
        _ = (a 2 * φ₀ 0 - a 3 * p₀ 2 * φ₀ 1) * φ₀ 0 + (a 2 * φ₀ 1 + a 3 * p₀ 2 * φ₀ 0) * φ₀ 1 := by ring
        _ = 0 := by rw [h2, h3]; ring
    have ha3 : a 3 = 0 := by
      have hmul : a 3 * p₀ 2 = 0 := by
        calc a 3 * p₀ 2 = (a 3 * p₀ 2) * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hφ₀_sq, mul_one]
          _ = -(a 2 * φ₀ 0 - a 3 * p₀ 2 * φ₀ 1) * φ₀ 1 + (a 2 * φ₀ 1 + a 3 * p₀ 2 * φ₀ 0) * φ₀ 0 := by ring
          _ = 0 := by rw [h2, h3]; ring
      exact (mul_eq_zero.mp hmul).resolve_right hp2_pos.ne'
    ext i; fin_cases i <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Polar-coordinate chart regular map on `S² × D²`: at `|x.1 2| ≤ 5/8`, `swarmBlendNeckRaw η` has
bijective `fderiv` on `sphereLocalFramedMap4D`! -/
private lemma swarmBlendNeckRaw_bij_on_neck {η : ℝ} (hηpos : 0 < η)
    {x : SphereS2} {v : ClosedD2} (hx : |x.1 2| ≤ 5 / 8)
    (hdet : 0 < (swarmNeckMat η (x.1 2) ((v : Euc 2) 0) ((v : Euc 2) 1)).det)
    (hR1pos : 0 < swarmR1 (x.1 2) + (1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64)
    (hR2pos : 0 < swarmR2 (x.1 2) * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu (x.1 2) * (v : Euc 2) 0) :
    let F : Euc4 → Euc4 := fun z =>
      swarmBlendNeckRaw η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  intro F
  set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_gt : 3 / 4 < ‖swarmXY x.1‖ := by
    have h2 : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    have hsq : ‖swarmXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
    nlinarith [norm_nonneg (swarmXY x.1)]
  have hxy_pos : 0 < ‖swarmXY x.1‖ := by linarith
  let φ₀ : Euc 2 := ‖swarmXY x.1‖⁻¹ • swarmXY x.1
  have hφ₀_norm : ‖φ₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxy_pos.le), inv_mul_cancel₀ hxy_pos.ne']
  have hφ₀_sq : φ₀ 0 ^ 2 + φ₀ 1 ^ 2 = 1 := by
    have h : ‖φ₀‖ ^ 2 = 1 := by rw [hφ₀_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  let φ₀_perp : Euc 2 := WithLp.toLp 2 ![-φ₀ 1, φ₀ 0]
  let G : Euc4 → Euc4 := fun z =>
    let q := sphereLocalParam4D x (euc4ToEuc2Prod z).1
    let xy := swarmXY q
    let α := Real.arcsin ((xy 0 * φ₀_perp 0 + xy 1 * φ₀_perp 1) / ‖xy‖)
    WithLp.toLp 2 ![q 2, α, (euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1]
  set w₀ : Euc4 := WithLp.toLp 2 ![x.1 2, 0, v.1 0, v.1 1]
  have hq_z0 : sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 = x.1 := by
    dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  have hG_z0 : G z₀ = w₀ := by
    have hsin0 : (swarmXY x.1 0 * φ₀_perp 0 + swarmXY x.1 1 * φ₀_perp 1) / ‖swarmXY x.1‖ = 0 := by
      have hnum : swarmXY x.1 0 * φ₀_perp 0 + swarmXY x.1 1 * φ₀_perp 1 = 0 := by
        simp only [φ₀_perp, φ₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hnum, zero_div]
    ext i; fin_cases i
    · change (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1) 2 = x.1 2; rw [hq_z0]
    · change Real.arcsin ((swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1) 0 * φ₀_perp 0 +
          swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1) 1 * φ₀_perp 1) /
        ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1)‖) = 0
      rw [hq_z0, hsin0, Real.arcsin_zero]
    · change (euc4ToEuc2Prod z₀).2 0 = v.1 0; dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · change (euc4ToEuc2Prod z₀).2 1 = v.1 1; dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hq_cont : Continuous (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1) :=
    (contDiff_sphereLocalParam4D_swarm x).continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous)
  have hU_open : IsOpen {z : Euc4 | 3 / 4 < ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖ ∧
      0 < swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 * φ₀ 0 +
          swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 * φ₀ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
    have hc1 : Continuous (fun z : Euc4 => ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖) :=
      (contDiff_swarmXY.continuous.comp hq_cont).norm
    have hc2 : Continuous (fun z : Euc4 =>
        swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 * φ₀ 0 +
        swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 * φ₀ 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (contDiff_swarmXY.continuous.comp hq_cont)).mul continuous_const).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (contDiff_swarmXY.continuous.comp hq_cont)).mul continuous_const)
    have hc3 : Continuous (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖ ^ 2) :=
      (continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm.pow 2
    exact (isOpen_lt continuous_const hc1).inter ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc3 continuous_const))
  have hz0_inU : z₀ ∈ {z : Euc4 | 3 / 4 < ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖ ∧
      0 < swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 * φ₀ 0 +
          swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 * φ₀ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
    refine ⟨hq_z0.symm ▸ hxy_gt, ?_, ?_⟩
    · rw [hq_z0]
      have hdot : swarmXY x.1 0 * φ₀ 0 + swarmXY x.1 1 * φ₀ 1 = ‖swarmXY x.1‖ := by
        simp only [φ₀, PiLp.smul_apply, smul_eq_mul]
        have hsq := norm_swarmXY_sq x.1
        change x.1 0 * (‖swarmXY x.1‖⁻¹ * x.1 0) + x.1 1 * (‖swarmXY x.1‖⁻¹ * x.1 1) = _
        field_simp [hxy_pos.ne']; linarith
      rw [hdot]; exact hxy_pos
    · rw [show (euc4ToEuc2Prod z₀).2 = v.1 from by dsimp [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
      have hv := mem_closedBall_zero_iff.mp v.2; nlinarith [norm_nonneg v.1]
  have hrot_eq : ∀ q : Euc 3, q ∈ SphereS2 → 0 < ‖swarmXY q‖ →
      0 < swarmXY q 0 * φ₀ 0 + swarmXY q 1 * φ₀ 1 →
      rotAngle2D (Real.arcsin ((swarmXY q 0 * φ₀_perp 0 + swarmXY q 1 * φ₀_perp 1) / ‖swarmXY q‖)) φ₀ =
        ‖swarmXY q‖⁻¹ • swarmXY q := by
    intro q _ hqn hdot
    let u : Euc 2 := ‖swarmXY q‖⁻¹ • swarmXY q
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hn : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqn.le), inv_mul_cancel₀ hqn.ne']
      have h2 : ‖u‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2
    set c : ℝ := u 0 * φ₀ 0 + u 1 * φ₀ 1
    set s : ℝ := u 0 * φ₀_perp 0 + u 1 * φ₀_perp 1
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hφp0 : φ₀_perp 0 = -φ₀ 1 := rfl
      have hφp1 : φ₀_perp 1 = φ₀ 0 := rfl
      have hc_eq : c = u 0 * φ₀ 0 + u 1 * φ₀ 1 := rfl
      have hs_eq' : s = u 0 * (-φ₀ 1) + u 1 * φ₀ 0 := by rw [← hφp0, ← hφp1]
      calc c ^ 2 + s ^ 2 = (u 0 ^ 2 + u 1 ^ 2) * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hc_eq, hs_eq']; ring
        _ = 1 * 1 := by rw [hu_sq, hφ₀_sq]
        _ = 1 := one_mul 1
    have hc_pos : 0 < c := by
      have heq : c = ‖swarmXY q‖⁻¹ * (swarmXY q 0 * φ₀ 0 + swarmXY q 1 * φ₀ 1) := by
        change (‖swarmXY q‖⁻¹ • swarmXY q) 0 * φ₀ 0 + (‖swarmXY q‖⁻¹ • swarmXY q) 1 * φ₀ 1 = _
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact mul_pos (inv_pos.mpr hqn) hdot
    have hs_eq : (swarmXY q 0 * φ₀_perp 0 + swarmXY q 1 * φ₀_perp 1) / ‖swarmXY q‖ = s := by
      change _ = (‖swarmXY q‖⁻¹ • swarmXY q) 0 * φ₀_perp 0 + (‖swarmXY q‖⁻¹ • swarmXY q) 1 * φ₀_perp 1
      simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hqn.ne']
    rw [hs_eq]
    have hs_sq : s ^ 2 ≤ 1 := by linarith [hcs, sq_nonneg c]
    have hs_abs : |s| ≤ 1 := by rw [← sq_abs] at hs_sq; nlinarith [abs_nonneg s]
    have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin (abs_le.mp hs_abs).1 (abs_le.mp hs_abs).2
    have hcos : Real.cos (Real.arcsin s) = c := by
      rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 by linarith, Real.sqrt_sq hc_pos.le]
    ext i; fin_cases i
    · change Real.cos (Real.arcsin s) * φ₀ 0 - Real.sin (Real.arcsin s) * φ₀ 1 = u 0
      rw [hcos, hsin]
      have hφp0 : φ₀_perp 0 = -φ₀ 1 := rfl
      have hφp1 : φ₀_perp 1 = φ₀ 0 := rfl
      have hc_eq : c = u 0 * φ₀ 0 + u 1 * φ₀ 1 := rfl
      have hs_eq' : s = u 0 * (-φ₀ 1) + u 1 * φ₀ 0 := by rw [← hφp0, ← hφp1]
      calc c * φ₀ 0 - s * φ₀ 1 = u 0 * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hc_eq, hs_eq']; ring
        _ = u 0 := by rw [hφ₀_sq, mul_one]
    · change Real.sin (Real.arcsin s) * φ₀ 0 + Real.cos (Real.arcsin s) * φ₀ 1 = u 1
      rw [hcos, hsin]
      have hφp0 : φ₀_perp 0 = -φ₀ 1 := rfl
      have hφp1 : φ₀_perp 1 = φ₀ 0 := rfl
      have hc_eq : c = u 0 * φ₀ 0 + u 1 * φ₀ 1 := rfl
      have hs_eq' : s = u 0 * (-φ₀ 1) + u 1 * φ₀ 0 := by rw [← hφp0, ← hφp1]
      calc s * φ₀ 0 + c * φ₀ 1 = u 1 * (φ₀ 0 ^ 2 + φ₀ 1 ^ 2) := by rw [hc_eq, hs_eq']; ring
        _ = u 1 := by rw [hφ₀_sq, mul_one]
  have hF_eq : F =ᶠ[𝓝 z₀] swarmNeckPolar φ₀ ∘ swarmNeckM3d η ∘ G := by
    filter_upwards [hU_open.mem_nhds hz0_inU] with z ⟨hz1, hz2, hz3⟩
    have hq_mem : sphereLocalParam4D x (euc4ToEuc2Prod z).1 ∈ SphereS2 :=
      sphereLocalParam4D_mem_sphere x _
    have hq_sq : (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 ^ 2 +
        (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 ^ 2 +
        (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp hq_mem
      have hn : ‖sphereLocalParam4D x (euc4ToEuc2Prod z).1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hxy_n : ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖ =
        Real.sqrt (1 - (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
    dsimp only [F, Function.comp_apply, swarmBlendNeckRaw, swarmNeckPolar, swarmNeckM3d, G]
    rw [swarmClamp2D_eq_self_of_sq_le hz3.le, swarmChiXY_eq_one hz1.le]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul, add_sub_cancel]
    rw [hrot_eq _ hq_mem (by linarith) hz2, smul_smul, ← div_eq_mul_inv, hxy_n]
    rfl
  have hG_cd : ContDiffAt ℝ ∞ G z₀ := by
    have hq_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1) z₀ :=
      ((contDiff_sphereLocalParam4D_swarm x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).contDiffAt
    have hxy_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)) z₀ :=
      contDiff_swarmXY.contDiffAt.comp z₀ hq_cd
    have hnorm_cd : ContDiffAt ℝ ∞ (fun z : Euc4 => ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖) z₀ :=
      (contDiffAt_norm ℝ (norm_pos_iff.mp (hq_z0.symm ▸ hxy_pos))).comp z₀ hxy_cd
    have hnum_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
        swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 * φ₀_perp 0 +
        swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 * φ₀_perp 1) z₀ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp z₀ hxy_cd).mul contDiffAt_const).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp z₀ hxy_cd).mul contDiffAt_const)
    have hdiv_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
        (swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 * φ₀_perp 0 +
         swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 * φ₀_perp 1) /
        ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖) z₀ :=
      hnum_cd.div hnorm_cd (hq_z0.symm ▸ hxy_pos).ne'
    have hdiv_0 : (swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1) 0 * φ₀_perp 0 +
        swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1) 1 * φ₀_perp 1) /
        ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1)‖ = 0 := by
      rw [hq_z0]; have hnum : swarmXY x.1 0 * φ₀_perp 0 + swarmXY x.1 1 * φ₀_perp 1 = 0 := by
        simp only [φ₀_perp, φ₀, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hnum, zero_div]
    have harcsin_cd : ContDiffAt ℝ ∞ (fun z : Euc4 =>
        Real.arcsin ((swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 * φ₀_perp 0 +
          swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 * φ₀_perp 1) /
          ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖)) z₀ :=
      (Real.contDiffAt_arcsin (by rw [hdiv_0]; norm_num) (by rw [hdiv_0]; norm_num)).comp z₀ hdiv_cd
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp z₀ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp z₀ hq_cd
    · exact harcsin_cd
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contDiffAt
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contDiffAt
  have hG_bij : Function.Bijective (fderiv ℝ G z₀) := by
    let qInv : Euc4 → Euc 3 := fun w =>
      let r := Real.sqrt (1 - w 0 ^ 2)
      let φ := rotAngle2D (w 1) φ₀
      WithLp.toLp 2 ![r * φ 0, r * φ 1, w 0]
    let H_G : Euc4 → Euc4 := fun w =>
      let q := qInv w
      let u : Euc 2 := if 0 ≤ x.1 2 then
        WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]
      else
        WithLp.toLp 2 ![q 0 / (1 - q 2), -(q 1 / (1 - q 2))]
      euc2ProdToEuc4 (u, WithLp.toLp 2 ![w 2, w 3])
    have hqInv_cd : ContDiffAt ℝ ∞ qInv w₀ := by
      have hr : ContDiffAt ℝ ∞ (fun w : Euc4 => Real.sqrt (1 - w 0 ^ 2)) w₀ := by
        have hpos : 0 < 1 - w₀ 0 ^ 2 := by
          change 0 < 1 - x.1 2 ^ 2; rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2), hx]
        exact (Real.contDiffAt_sqrt hpos.ne').comp w₀
          (contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.pow 2)).contDiffAt
      have hφ : ContDiff ℝ ∞ (fun w : Euc4 => rotAngle2D (w 1) φ₀) := by
        have hEq : (fun w : Euc4 => rotAngle2D (w 1) φ₀) = fun w =>
            WithLp.toLp 2 ![Real.cos (w 1) * φ₀ 0 - Real.sin (w 1) * φ₀ 1,
              Real.sin (w 1) * φ₀ 0 + Real.cos (w 1) * φ₀ 1] := by
          funext w; ext i; fin_cases i <;> simp [rotAngle2D]
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        have hw1 : ContDiff ℝ ∞ (fun w : Euc4 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
        fin_cases i
        · exact ((Real.contDiff_cos.comp hw1).mul contDiff_const).sub ((Real.contDiff_sin.comp hw1).mul contDiff_const)
        · exact ((Real.contDiff_sin.comp hw1).mul contDiff_const).add ((Real.contDiff_cos.comp hw1).mul contDiff_const)
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact hr.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hφ).contDiffAt
      · exact hr.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hφ).contDiffAt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
    have hHG_cd : ContDiffAt ℝ ∞ H_G w₀ := by
      have hden_ne : (if 0 ≤ x.1 2 then 1 + qInv w₀ 2 else 1 - qInv w₀ 2) ≠ 0 := by
        change (if 0 ≤ x.1 2 then 1 + x.1 2 else 1 - x.1 2) ≠ 0
        split_ifs <;> linarith [abs_le.mp hx]
      have hu_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => if 0 ≤ x.1 2 then
          (WithLp.toLp 2 ![qInv w 0 / (1 + qInv w 2), qInv w 1 / (1 + qInv w 2)] : Euc 2)
        else
          (WithLp.toLp 2 ![qInv w 0 / (1 - qInv w 2), -(qInv w 1 / (1 - qInv w 2))] : Euc 2)) w₀ := by
        split_ifs with hx2
        · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
          have hd : ContDiffAt ℝ ∞ (fun w : Euc4 => 1 + qInv w 2) w₀ :=
            contDiffAt_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp w₀ hqInv_cd)
          have hne : 1 + qInv w₀ 2 ≠ 0 := by simpa [hx2] using hden_ne
          fin_cases i
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp w₀ hqInv_cd).div hd hne
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp w₀ hqInv_cd).div hd hne
        · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w₀ (contDiffAt_pi.mpr fun i => ?_)
          have hd : ContDiffAt ℝ ∞ (fun w : Euc4 => 1 - qInv w 2) w₀ :=
            contDiffAt_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp w₀ hqInv_cd)
          have hne : 1 - qInv w₀ 2 ≠ 0 := by simpa [hx2] using hden_ne
          fin_cases i
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp w₀ hqInv_cd).div hd hne
          · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp w₀ hqInv_cd).div hd hne).neg
      have hv_cd : ContDiff ℝ ∞ (fun w : Euc4 => (WithLp.toLp 2 ![w 2, w 3] : Euc 2)) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i; exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
          exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w₀ (hu_cd.prodMk hv_cd.contDiffAt)
    have hinv : (H_G ∘ G) =ᶠ[𝓝 z₀] id := by
      filter_upwards [hU_open.mem_nhds hz0_inU] with z ⟨hz1, hz2, _⟩
      have hq_mem := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
      have hq_sq : (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 ^ 2 +
          (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 ^ 2 +
          (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ^ 2 = 1 := by
        have h := mem_sphere_zero_iff_norm.mp hq_mem
        have hn : ‖sphereLocalParam4D x (euc4ToEuc2Prod z).1‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      have hxy_n : Real.sqrt (1 - (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2 ^ 2) =
          ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
      have hqInv_G : qInv (G z) = sphereLocalParam4D x (euc4ToEuc2Prod z).1 := by
        dsimp only [qInv, G]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hxy_n, hrot_eq _ hq_mem (by linarith) hz2]
        ext i; fin_cases i
        · change ‖swarmXY _‖ * (‖swarmXY _‖⁻¹ * _) = _
          rw [mul_inv_cancel_left₀ (by linarith : ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖ ≠ 0)]; rfl
        · change ‖swarmXY _‖ * (‖swarmXY _‖⁻¹ * _) = _
          rw [mul_inv_cancel_left₀ (by linarith : ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖ ≠ 0)]; rfl
        · rfl
      change H_G (G z) = z
      dsimp only [H_G]
      rw [hqInv_G]
      have hu_eq : (if 0 ≤ x.1 2 then
          (WithLp.toLp 2 ![(sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 / (1 + (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2),
            (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 / (1 + (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2)] : Euc 2)
        else
          (WithLp.toLp 2 ![(sphereLocalParam4D x (euc4ToEuc2Prod z).1) 0 / (1 - (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2),
            -((sphereLocalParam4D x (euc4ToEuc2Prod z).1) 1 / (1 - (sphereLocalParam4D x (euc4ToEuc2Prod z).1) 2))] : Euc 2)) =
          (euc4ToEuc2Prod z).1 := by
        unfold sphereLocalParam4D
        split_ifs with hx2
        · exact sphereLocalParam4D_leftInv_plus _
        · exact sphereLocalParam4D_leftInv_minus _
      rw [hu_eq]
      have hv_eq : (WithLp.toLp 2 ![G z 2, G z 3] : Euc 2) = (euc4ToEuc2Prod z).2 := by
        ext i; fin_cases i <;> rfl
      rw [hv_eq, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [← hG_z0] at hHG_cd
    exact bij_fderiv_of_local_leftInv (hG_cd.differentiableAt (by simp))
      (hHG_cd.differentiableAt (by simp)) hinv
  have hs34 : |w₀ 0| < 3 / 4 := by change |x.1 2| < 3 / 4; linarith
  have hM_cd : ContDiffAt ℝ ∞ (swarmNeckM3d η) w₀ := swarmNeckM3d_contDiffAt hs34
  have hM_bij : Function.Bijective (fderiv ℝ (swarmNeckM3d η) w₀) :=
    swarmNeckM3d_bij hηpos hs34 hdet
  have hP_cd : ContDiff ℝ ∞ (swarmNeckPolar φ₀) := swarmNeckPolar_contDiff φ₀
  have hP_bij : Function.Bijective (fderiv ℝ (swarmNeckPolar φ₀) (swarmNeckM3d η w₀)) :=
    swarmNeckPolar_bij hφ₀_sq hR1pos hR2pos rfl
  rw [hF_eq.fderiv_eq]
  have hMG_diff : DifferentiableAt ℝ (swarmNeckM3d η ∘ G) z₀ :=
    (hG_z0.symm ▸ hM_cd.differentiableAt (by simp)).comp z₀ (hG_cd.differentiableAt (by simp))
  have hP_diff : DifferentiableAt ℝ (swarmNeckPolar φ₀) ((swarmNeckM3d η ∘ G) z₀) :=
    hP_cd.differentiable (by simp) _
  rw [show swarmNeckPolar φ₀ ∘ swarmNeckM3d η ∘ G = swarmNeckPolar φ₀ ∘ (swarmNeckM3d η ∘ G) from rfl,
    fderiv_comp z₀ hP_diff hMG_diff,
    fderiv_comp z₀ (hG_z0.symm ▸ hM_cd.differentiableAt (by simp)) (hG_cd.differentiableAt (by simp))]
  change Function.Bijective
    (fderiv ℝ (swarmNeckPolar φ₀) (swarmNeckM3d η (G z₀)) ∘ fderiv ℝ (swarmNeckM3d η) (G z₀) ∘ fderiv ℝ G z₀)
  rw [hG_z0]
  exact hP_bij.comp (hM_bij.comp hG_bij)

/-- Chain-rule regularity of `swarmBlendNeckShifted η` on the neck `|x.1 2| ≤ 5/8`. -/
private lemma swarmBlendNeckShifted_bij_on_neck {η : ℝ} (hηpos : 0 < η)
    {x : SphereS2} {v : ClosedD2} (hx : |x.1 2| ≤ 5 / 8)
    (hdet : 0 < (swarmNeckMat η (x.1 2) ((v : Euc 2) 0) ((v : Euc 2) 1)).det)
    (hR1lo : 3 / 4 < swarmR1 (x.1 2) + (1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64)
    (hR1hi : swarmR1 (x.1 2) + (1 - Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64 < 5 / 4)
    (hR2lo : 3 / 4 < swarmR2 (x.1 2) * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu (x.1 2) * (v : Euc 2) 0)
    (hR2hi : swarmR2 (x.1 2) * ((1 - (Real.cos (η * (v : Euc 2) 1 / 8) - Real.sin (η * (v : Euc 2) 1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu (x.1 2) * (v : Euc 2) 0 < 5 / 4) :
    let F : Euc4 → Euc4 := fun z =>
      swarmBlendNeckShifted η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  intro F
  set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  let Fraw : Euc4 → Euc4 := fun z =>
    swarmBlendNeckRaw η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_n : ‖swarmXY x.1‖ = Real.sqrt (1 - x.1 2 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
  have hxy_gt : 3 / 4 < ‖swarmXY x.1‖ := by
    have h2 : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    have hsq : ‖swarmXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
    nlinarith [norm_nonneg (swarmXY x.1)]
  have hq_z0 : sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 = x.1 := by
    dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  have hv_z0 : (euc4ToEuc2Prod z₀).2 = v.1 := by dsimp [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let R1f : Euc4 → ℝ := fun z =>
    let q := sphereLocalParam4D x (euc4ToEuc2Prod z).1
    let w := swarmClamp2D (euc4ToEuc2Prod z).2
    swarmR1 (q 2) + (1 - Real.cos (η * w 1 / 8) - Real.sin (η * w 1 / 8)) / 64
  let R2f : Euc4 → ℝ := fun z =>
    let q := sphereLocalParam4D x (euc4ToEuc2Prod z).1
    let w := swarmClamp2D (euc4ToEuc2Prod z).2
    (1 - swarmBeta (q 2) * (1 - (63 / 64 : ℝ) * (2 / Real.sqrt 3) * ‖swarmXY q‖)) *
      ((1 - (Real.cos (η * w 1 / 8) - Real.sin (η * w 1 / 8)) / 64) / (63 / 64)) -
      (η / 8) * swarmMu (q 2) * w 0
  have hq_cont : Continuous (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1) :=
    (contDiff_sphereLocalParam4D_swarm x).continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous)
  have hw_cont : Continuous (fun z : Euc4 => swarmClamp2D (euc4ToEuc2Prod z).2) :=
    contDiff_swarmClamp2D.continuous.comp (continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous)
  have hs_cont : Continuous (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hq_cont
  have hR1_cont : Continuous R1f := by
    have hw1 : Continuous (fun z : Euc4 => (swarmClamp2D (euc4ToEuc2Prod z).2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hw_cont
    have harg : Continuous (fun z : Euc4 => η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1 / 8) :=
      (continuous_const.mul hw1).div_const 8
    exact (contDiff_swarmR1.continuous.comp hs_cont).add
      (((continuous_const.sub (Real.continuous_cos.comp harg)).sub (Real.continuous_sin.comp harg)).div_const 64)
  have hR2_cont : Continuous R2f := by
    have hw0 : Continuous (fun z : Euc4 => (swarmClamp2D (euc4ToEuc2Prod z).2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hw_cont
    have hw1 : Continuous (fun z : Euc4 => (swarmClamp2D (euc4ToEuc2Prod z).2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hw_cont
    have harg : Continuous (fun z : Euc4 => η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1 / 8) :=
      (continuous_const.mul hw1).div_const 8
    have hrxy := (contDiff_swarmXY.continuous.comp hq_cont).norm
    exact ((continuous_const.sub ((contDiff_swarmBeta.continuous.comp hs_cont).mul
        (continuous_const.sub (continuous_const.mul hrxy)))).mul
      ((continuous_const.sub (((Real.continuous_cos.comp harg).sub (Real.continuous_sin.comp harg)).div_const 64)).div_const (63 / 64))).sub
      ((continuous_const.mul (contDiff_swarmMu.continuous.comp hs_cont)).mul hw0)
  have hU_open : IsOpen {z : Euc4 | 3 / 4 < ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖ ∧
      0 < R1f z ∧ 0 < R2f z} :=
    (isOpen_lt continuous_const (contDiff_swarmXY.continuous.comp hq_cont).norm).inter
      ((isOpen_lt continuous_const hR1_cont).inter (isOpen_lt continuous_const hR2_cont))
  have hz0_in : z₀ ∈ {z : Euc4 | 3 / 4 < ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z).1)‖ ∧
      0 < R1f z ∧ 0 < R2f z} := by
    refine ⟨hq_z0.symm ▸ hxy_gt, ?_, ?_⟩
    · dsimp only [R1f]; rw [hq_z0, hv_z0, swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp v.2)]; linarith
    · dsimp only [R2f]; rw [hq_z0, hv_z0, swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp v.2), hxy_n]
      change 0 < swarmR2 (x.1 2) * _ - _; linarith
  have hev : F =ᶠ[𝓝 z₀] swarmPsiShift ∘ Fraw := by
    filter_upwards [hU_open.mem_nhds hz0_in] with z ⟨hz1, hz2, hz3⟩
    exact swarmBlendNeckShifted_eq_psi_raw η _ hz1.le hz2 hz3
  have hFraw_z0 : Fraw z₀ = swarmBlendNeckRaw η (x.1, v.1) := by dsimp only [Fraw]; rw [hq_z0, hv_z0]
  have hFraw_dom : Fraw z₀ ∈ a4TorusAnnulusDom := by
    rw [hFraw_z0]
    have hbn := swarmBlendNeckRaw_on_sphere_neck (η := η) x v hx
    have hrot1 : ‖rotAngle2D (swarmThetaPreLong (x.1 2) + η / 8 * swarmLambda (x.1 2) * v.1 0) torusBaseE0‖ = 1 := by
      rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
    have hrt_pos : 0 < Real.sqrt (1 - x.1 2 ^ 2) := by rw [← hxy_n]; linarith
    have hn1 : ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, v.1))).1‖ =
        swarmR1 (x.1 2) + (1 - Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64 := by
      rw [hbn, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith), hrot1, mul_one]
    have hn2 : ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, v.1))).2‖ =
        swarmR2 (x.1 2) * ((1 - (Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64) / (63 / 64)) -
          η / 8 * swarmMu (x.1 2) * v.1 0 := by
      rw [hbn, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hrt_pos.le),
        hxy_n, div_mul_cancel₀ _ hrt_pos.ne']
    exact ⟨by change 1 / 2 < ‖(euc4ToEuc2Prod _).1‖; rw [hn1]; linarith,
      by change ‖(euc4ToEuc2Prod _).1‖ < 3 / 2; rw [hn1]; linarith,
      by change 1 / 2 < ‖(euc4ToEuc2Prod _).2‖; rw [hn2]; linarith,
      by change ‖(euc4ToEuc2Prod _).2‖ < 3 / 2; rw [hn2]; linarith⟩
  have hFraw_diff : DifferentiableAt ℝ Fraw z₀ := by
    have hpair_cd : ContDiff ℝ ∞ (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
      ((contDiff_sphereLocalParam4D_swarm x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
        (contDiff_snd.comp euc4ToEuc2Prod_contDiff)
    exact (((contDiffOn_swarmBlendNeckRaw η).contDiffAt
      ((isOpen_lt continuous_const (contDiff_swarmXY.continuous.comp continuous_fst).norm).mem_nhds
        (by change 1 / 2 < ‖swarmXY (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1)‖; rw [hq_z0]; linarith))).comp
      z₀ hpair_cd.contDiffAt).differentiableAt (by simp)
  have hPsi_diff : DifferentiableAt ℝ swarmPsiShift (Fraw z₀) :=
    (swarmPsiShift_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds hFraw_dom)).differentiableAt (by simp)
  rw [hev.fderiv_eq, fderiv_comp z₀ hPsi_diff hFraw_diff]
  exact (swarmPsiShift_bijective_fderiv hFraw_dom).comp
    (swarmBlendNeckRaw_bij_on_neck hηpos hx hdet (by linarith) (by linarith))

private def swarmCapInv (sgn : ℝ) (posX2 : Bool) (η : ℝ) (y : Euc4) : Euc4 :=
  let u_cap := (euc4ToEuc2Prod y).1
  let w_cap := (euc4ToEuc2Prod y).2
  let x0 := -(Real.sqrt 3 / 2) * u_cap 0
  let x1 := -(Real.sqrt 3 / 2) * u_cap 1
  let x2 := sgn * Real.sqrt (1 - (3 / 4 : ℝ) * (u_cap 0 ^ 2 + u_cap 1 ^ 2))
  let u_st : Euc 2 := if posX2 then
    WithLp.toLp 2 ![x0 / (1 + x2), x1 / (1 + x2)]
  else
    WithLp.toLp 2 ![x0 / (1 - x2), -(x1 / (1 - x2))]
  let v_rec : Euc 2 := WithLp.toLp 2 ![(-sgn) * (w_cap 0 - sgn * (1 / 2)) / η, w_cap 1 / η]
  euc2ProdToEuc4 (u_st, v_rec)

private lemma swarmCapInv_contDiffAt {sgn η : ℝ} {posX2 : Bool} {y₀ : Euc4}
    (hrad_pos : 0 < 1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod y₀).1 0 ^ 2 + (euc4ToEuc2Prod y₀).1 1 ^ 2))
    (hden : if posX2 then
        1 + sgn * Real.sqrt (1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod y₀).1 0 ^ 2 + (euc4ToEuc2Prod y₀).1 1 ^ 2)) ≠ 0
      else
        1 - sgn * Real.sqrt (1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod y₀).1 0 ^ 2 + (euc4ToEuc2Prod y₀).1 1 ^ 2)) ≠ 0) :
    ContDiffAt ℝ ∞ (swarmCapInv sgn posX2 η) y₀ := by
  have hu0 : ContDiff ℝ ∞ (fun y : Euc4 => (euc4ToEuc2Prod y).1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)
  have hu1 : ContDiff ℝ ∞ (fun y : Euc4 => (euc4ToEuc2Prod y).1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)
  have hw0 : ContDiff ℝ ∞ (fun y : Euc4 => (euc4ToEuc2Prod y).2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)
  have hw1 : ContDiff ℝ ∞ (fun y : Euc4 => (euc4ToEuc2Prod y).2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp euc4ToEuc2Prod_contDiff)
  have hx2_cd : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      sgn * Real.sqrt (1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod y).1 0 ^ 2 + (euc4ToEuc2Prod y).1 1 ^ 2))) y₀ :=
    contDiffAt_const.mul ((Real.contDiffAt_sqrt hrad_pos.ne').comp y₀
      (contDiff_const.sub (contDiff_const.mul ((hu0.pow 2).add (hu1.pow 2)))).contDiffAt)
  have hv_rec_cd : ContDiff ℝ ∞ (fun y : Euc4 =>
      (WithLp.toLp 2 ![(-sgn) * ((euc4ToEuc2Prod y).2 0 - sgn * (1 / 2)) / η,
        (euc4ToEuc2Prod y).2 1 / η] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (contDiff_const.mul (hw0.sub contDiff_const)).div_const η
    · exact hw1.div_const η
  have hu_st_cd : ContDiffAt ℝ ∞ (fun y : Euc4 =>
      let x0 := -(Real.sqrt 3 / 2) * (euc4ToEuc2Prod y).1 0
      let x1 := -(Real.sqrt 3 / 2) * (euc4ToEuc2Prod y).1 1
      let x2 := sgn * Real.sqrt (1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod y).1 0 ^ 2 + (euc4ToEuc2Prod y).1 1 ^ 2))
      if posX2 then
        (WithLp.toLp 2 ![x0 / (1 + x2), x1 / (1 + x2)] : Euc 2)
      else
        (WithLp.toLp 2 ![x0 / (1 - x2), -(x1 / (1 - x2))] : Euc 2)) y₀ := by
    cases posX2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hden ⊢
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y₀ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (contDiffAt_const.mul hu0.contDiffAt).div (contDiffAt_const.sub hx2_cd) hden
      · exact ((contDiffAt_const.mul hu1.contDiffAt).div (contDiffAt_const.sub hx2_cd) hden).neg
    · simp only [↓reduceIte] at hden ⊢
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y₀ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (contDiffAt_const.mul hu0.contDiffAt).div (contDiffAt_const.add hx2_cd) hden
      · exact (contDiffAt_const.mul hu1.contDiffAt).div (contDiffAt_const.add hx2_cd) hden
  exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp y₀ (hu_st_cd.prodMk hv_rec_cd.contDiffAt)

/-- Regularity of `swarmCapArg η` on the North/South caps `|x.1 2| > 1/2`. -/
private lemma swarmCapArg_bij_on_cap {η : ℝ} (hηpos : 0 < η)
    {x : SphereS2} {v : ClosedD2} (hx : 1 / 2 < |x.1 2|) :
    let F : Euc4 → Euc4 := fun z =>
      swarmCapArg η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
    Function.Bijective (fderiv ℝ F (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  intro F
  set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hF_cd : ContDiffAt ℝ ∞ F z₀ :=
    ((contDiff_swarmCapArg η).comp (((contDiff_sphereLocalParam4D_swarm x).comp
      (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
      (contDiff_snd.comp euc4ToEuc2Prod_contDiff))).contDiffAt
  have hq_z0 : sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 = x.1 := by
    dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let sgn : ℝ := if 0 < x.1 2 then 1 else -1
  have hsgn_z : sgn * x.1 2 = |x.1 2| := by
    rcases lt_abs.mp hx with hpos | hneg
    · dsimp only [sgn]; simp only [show 0 < x.1 2 by linarith, ↓reduceIte, one_mul, abs_of_pos (by linarith : 0 < x.1 2)]
    · dsimp only [sgn]; simp only [show ¬(0 < x.1 2) by linarith, ↓reduceIte, neg_one_mul, abs_of_neg (by linarith : x.1 2 < 0)]
  let posX2 : Bool := decide (0 ≤ x.1 2)
  let H_C : Euc4 → Euc4 := swarmCapInv sgn posX2 η
  have hU_open : IsOpen {z : Euc4 | 1 / 2 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| ∧
      0 < sgn * sphereLocalParam4D x (euc4ToEuc2Prod z).1 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
    have hq_cont : Continuous (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereLocalParam4D_swarm x).continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous)))
    exact (isOpen_lt continuous_const hq_cont.abs).inter
      ((isOpen_lt continuous_const (continuous_const.mul hq_cont)).inter
        (isOpen_lt ((continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm.pow 2) continuous_const))
  have hz0_inU : z₀ ∈ {z : Euc4 | 1 / 2 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| ∧
      0 < sgn * sphereLocalParam4D x (euc4ToEuc2Prod z).1 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
    refine ⟨hq_z0.symm ▸ hx, ?_, ?_⟩
    · rw [hq_z0, hsgn_z]; linarith
    · rw [show (euc4ToEuc2Prod z₀).2 = v.1 from by dsimp [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
      have hv := mem_closedBall_zero_iff.mp v.2; nlinarith [norm_nonneg v.1]
  have hinv : (H_C ∘ F) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hU_open.mem_nhds hz0_inU] with z ⟨hz1, hz2, hz3⟩
    set q := sphereLocalParam4D x (euc4ToEuc2Prod z).1
    have hq_mem := sphereLocalParam4D_mem_sphere x (euc4ToEuc2Prod z).1
    have hq_sq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp hq_mem
      have hn : ‖q‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hclamp : swarmClamp2D (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 :=
      swarmClamp2D_eq_self_of_sq_le hz3.le
    change swarmCapInv sgn posX2 η (swarmCapArg η (q, (euc4ToEuc2Prod z).2)) = z
    dsimp only [swarmCapInv, swarmCapArg]
    rw [hclamp, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hx0 : -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) • swarmXY q) 0 = q 0 := by
      have h0 : (-(2 / Real.sqrt 3) • swarmXY q) 0 = -(2 / Real.sqrt 3) * q 0 := rfl
      rw [h0]; field_simp [h3pos.ne']
    have hx1 : -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) • swarmXY q) 1 = q 1 := by
      have h1 : (-(2 / Real.sqrt 3) • swarmXY q) 1 = -(2 / Real.sqrt 3) * q 1 := rfl
      rw [h1]; field_simp [h3pos.ne']
    have hrad : 1 - (3 / 4 : ℝ) * ((-(2 / Real.sqrt 3) • swarmXY q) 0 ^ 2 +
        (-(2 / Real.sqrt 3) • swarmXY q) 1 ^ 2) = q 2 ^ 2 := by
      have h0 : (-(2 / Real.sqrt 3) • swarmXY q) 0 = -(2 / Real.sqrt 3) * q 0 := rfl
      have h1 : (-(2 / Real.sqrt 3) • swarmXY q) 1 = -(2 / Real.sqrt 3) * q 1 := rfl
      rw [h0, h1]
      have hdiv : (-(2 / Real.sqrt 3)) ^ 2 = 4 / 3 := by field_simp [h3pos.ne']; nlinarith
      nlinarith [hq_sq, hdiv]
    have hx2 : sgn * Real.sqrt (1 - (3 / 4 : ℝ) * ((-(2 / Real.sqrt 3) • swarmXY q) 0 ^ 2 +
        (-(2 / Real.sqrt 3) • swarmXY q) 1 ^ 2)) = q 2 := by
      rw [hrad, Real.sqrt_sq_eq_abs]
      dsimp only [sgn] at hz2 ⊢
      split_ifs at hz2 ⊢
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [neg_one_mul, abs_of_neg (by linarith)]; ring
    rw [hx0, hx1, hx2]
    have hu_rec : (if posX2 then
        (WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)] : Euc 2)
      else
        (WithLp.toLp 2 ![q 0 / (1 - q 2), -(q 1 / (1 - q 2))] : Euc 2)) = (euc4ToEuc2Prod z).1 := by
      dsimp only [q, sphereLocalParam4D, posX2]
      by_cases hx2' : 0 ≤ x.1 2
      · simp only [hx2', decide_true, ↓reduceIte]; exact sphereLocalParam4D_leftInv_plus _
      · simp only [hx2', decide_false, Bool.false_eq_true, ↓reduceIte]; exact sphereLocalParam4D_leftInv_minus _
    have hθ_eq : 8 * swarmThetaShort (q 2) = sgn * (1 / 2) := by
      dsimp only [sgn] at hz2 ⊢
      split_ifs at hz2 ⊢
      · have hpos : 1 / 2 ≤ q 2 := by rw [abs_of_pos (by linarith)] at hz1; linarith
        rw [swarmThetaShort_eq_pos (by linarith)]; norm_num
      · have hneg : q 2 ≤ -(1 / 2) := by rw [abs_of_neg (by linarith)] at hz1; linarith
        rw [swarmThetaShort_eq_neg (by linarith)]; norm_num
    have hLam_eq : swarmLambda (q 2) = -sgn := by
      dsimp only [sgn] at hz2 ⊢
      split_ifs at hz2 ⊢
      · have hpos : 1 / 2 ≤ q 2 := by rw [abs_of_pos (by linarith)] at hz1; linarith
        rw [swarmLambda_eq_neg_one_of_ge_half hpos]
      · have hneg : q 2 ≤ -(1 / 2) := by rw [abs_of_neg (by linarith)] at hz1; linarith
        rw [swarmLambda_eq_pos_one_of_le_neg_half hneg]; norm_num
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hv_rec : (WithLp.toLp 2 ![(-sgn) * (8 * swarmThetaShort (q 2) + η * swarmLambda (q 2) * (euc4ToEuc2Prod z).2 0 -
        sgn * (1 / 2)) / η, η * (euc4ToEuc2Prod z).2 1 / η] : Euc 2) = (euc4ToEuc2Prod z).2 := by
      rw [hθ_eq, hLam_eq]
      ext i; fin_cases i
      · change (-sgn) * (sgn * (1 / 2) + η * (-sgn) * (euc4ToEuc2Prod z).2 0 - sgn * (1 / 2)) / η = (euc4ToEuc2Prod z).2 0
        have h1 : (-sgn) * (sgn * (1 / 2) + η * (-sgn) * (euc4ToEuc2Prod z).2 0 - sgn * (1 / 2)) =
            sgn ^ 2 * (η * (euc4ToEuc2Prod z).2 0) := by ring
        rw [h1, hsgn_sq, one_mul]; field_simp [hηpos.ne']
      · change η * (euc4ToEuc2Prod z).2 1 / η = (euc4ToEuc2Prod z).2 1
        field_simp [hηpos.ne']
    rw [hu_rec]
    simpa only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, hv_rec] using
      euc2ProdToEuc4_euc4ToEuc2Prod z
  have hHC_cd : ContDiffAt ℝ ∞ H_C (F z₀) := by
    have hFz0_1 : (euc4ToEuc2Prod (F z₀)).1 = -(2 / Real.sqrt 3) • swarmXY x.1 := by
      dsimp only [F, swarmCapArg]; rw [hq_z0, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp x.2
      have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hdiv : (-(2 / Real.sqrt 3)) ^ 2 = 4 / 3 := by field_simp [h3pos.ne']; nlinarith
    have hval : 1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod (F z₀)).1 0 ^ 2 + (euc4ToEuc2Prod (F z₀)).1 1 ^ 2) = x.1 2 ^ 2 := by
      rw [hFz0_1]
      have h0 : (-(2 / Real.sqrt 3) • swarmXY x.1) 0 = -(2 / Real.sqrt 3) * x.1 0 := rfl
      have h1 : (-(2 / Real.sqrt 3) • swarmXY x.1) 1 = -(2 / Real.sqrt 3) * x.1 1 := rfl
      rw [h0, h1]; nlinarith [hxsq, hdiv]
    have hrad_pos : 0 < 1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod (F z₀)).1 0 ^ 2 + (euc4ToEuc2Prod (F z₀)).1 1 ^ 2) := by
      rw [hval]; rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2), hx]
    have hx2_at : sgn * Real.sqrt (1 - (3 / 4 : ℝ) * ((euc4ToEuc2Prod (F z₀)).1 0 ^ 2 +
        (euc4ToEuc2Prod (F z₀)).1 1 ^ 2)) = x.1 2 := by
      rw [hval, Real.sqrt_sq_eq_abs]
      rcases lt_abs.mp hx with hpos | hneg
      · dsimp only [sgn]; simp only [show 0 < x.1 2 by linarith, ↓reduceIte, one_mul, abs_of_pos (by linarith : 0 < x.1 2)]
      · dsimp only [sgn]; simp only [show ¬(0 < x.1 2) by linarith, ↓reduceIte, neg_one_mul, abs_of_neg (by linarith : x.1 2 < 0)]; ring
    refine swarmCapInv_contDiffAt hrad_pos ?_
    dsimp only [posX2]; by_cases hx2' : 0 ≤ x.1 2
    · simp only [hx2', decide_true, ↓reduceIte]; rw [hx2_at]; linarith
    · simp only [hx2', decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hx2_at]; linarith
  exact bij_fderiv_of_local_leftInv (hF_cd.differentiableAt (by simp))
    (hHC_cd.differentiableAt (by simp)) hinv

/-! ## Section 4: Tangent-Plane Equivalence at `swarmContractionHitPole` -/

lemma sphereReflectTo_hitPole (v : Euc 3) :
    let c := Real.cos swarmZeroAngle
    let s := Real.sin swarmZeroAngle
    let d := c * v 0 + s * v 1 - v 2
    sphereReflectTo swarmContractionHitPole v = WithLp.toLp 2 ![v 0 - c * d, v 1 - s * d, v 2 + d] := by
  intro c s d
  unfold sphereReflectTo
  have hne : swarmContractionHitPole.1 ≠ northPoleS2.1 := fun h => by
    have h2 := congrArg (fun x : Euc 3 => x 2) h
    norm_num [swarmContractionHitPole, northPoleS2] at h2
  simp only [hne, ↓reduceIte]
  set w : Euc 3 := swarmContractionHitPole.1 - northPoleS2.1
  have hw_eq : w = WithLp.toLp 2 ![c, s, -1] := by
    ext i; fin_cases i <;> simp [w, swarmContractionHitPole, northPoleS2, c, s]
  have hcs := Real.cos_sq_add_sin_sq swarmZeroAngle
  have hw2 : ‖w‖ ^ 2 = 2 := by
    rw [hw_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  have hin : inner ℝ v w = d := by
    rw [hw_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, d]
    ring
  rw [hw2, hin, hw_eq]
  ext i; fin_cases i
  · change v 0 - (2 * d / 2) * c = v 0 - c * d; ring
  · change v 1 - (2 * d / 2) * s = v 1 - s * d; ring
  · change v 2 - (2 * d / 2) * (-1 : ℝ) = v 2 + d; ring

private lemma sphereReflectTo_hitPole_norm_eq {v : Euc 3} (hv : v ∈ SphereS2) :
    sphereReflectTo swarmContractionHitPole v ∈ SphereS2 := by
  rw [SphereS2, mem_sphere_zero_iff_norm] at hv ⊢
  have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hcs := Real.cos_sq_add_sin_sq swarmZeroAngle
  rw [sphereReflectTo_hitPole]
  have hsq : ‖(WithLp.toLp 2 ![v 0 - Real.cos swarmZeroAngle * (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2),
      v 1 - Real.sin swarmZeroAngle * (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2),
      v 2 + (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2)] : Euc 3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    calc (v 0 - Real.cos swarmZeroAngle * (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2)) ^ 2 +
            (v 1 - Real.sin swarmZeroAngle * (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2)) ^ 2 +
            (v 2 + (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2)) ^ 2
        = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
            (Real.cos swarmZeroAngle ^ 2 + Real.sin swarmZeroAngle ^ 2 - 1) *
              (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2) ^ 2 := by ring
      _ = 1 := by rw [hvsq, hcs]; ring
  nlinarith [norm_nonneg (WithLp.toLp 2 ![v 0 - Real.cos swarmZeroAngle * (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2),
      v 1 - Real.sin swarmZeroAngle * (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2),
      v 2 + (Real.cos swarmZeroAngle * v 0 + Real.sin swarmZeroAngle * v 1 - v 2)] : Euc 3)]

private lemma sphereReflectTo_hitPole_zero :
    sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0) = swarmContractionHitPole.1 := by
  rw [sphereReflectTo_hitPole]
  ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, swarmContractionHitPole]

/-- At `u = 0`, the shifted long-neck contraction core parametrization
`u ↦ swarmBlendNeckShifted η (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u), 0)`
has the EXACT same tangent plane as `u ↦ DiffTop.cliffordParam 1 (u 0, u 1)` (`span {e₁, e₃}`)! -/
lemma swarmBlendNeckShifted_tangent_range_eq_cliffordParam (η : ℝ) :
    let β : Euc 2 → Euc4 := fun u =>
      swarmBlendNeckShifted η (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u), 0)
    let γ : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
    LinearMap.range (fderiv ℝ β 0).toLinearMap = LinearMap.range (fderiv ℝ γ 0).toLinearMap := by
  intro β γ
  set c := Real.cos swarmZeroAngle
  set s := Real.sin swarmZeroAngle
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq swarmZeroAngle
  let qf : Euc 2 → Euc 3 := fun u => sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u)
  have hqf_cd : ContDiff ℝ ∞ qf := by
    have hEq : qf = fun u =>
        let v := sphereS2HemispherePlus u
        let d := c * v 0 + s * v 1 - v 2
        WithLp.toLp 2 ![v 0 - c * d, v 1 - s * d, v 2 + d] := by
      funext u; exact sphereReflectTo_hitPole _
    rw [hEq]
    have hv0 : ContDiff ℝ ∞ (fun u : Euc 2 => sphereS2HemispherePlus u 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_sphereS2HemispherePlus
    have hv1 : ContDiff ℝ ∞ (fun u : Euc 2 => sphereS2HemispherePlus u 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_sphereS2HemispherePlus
    have hv2 : ContDiff ℝ ∞ (fun u : Euc 2 => sphereS2HemispherePlus u 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_sphereS2HemispherePlus
    have hd : ContDiff ℝ ∞ (fun u : Euc 2 => c * sphereS2HemispherePlus u 0 + s * sphereS2HemispherePlus u 1 - sphereS2HemispherePlus u 2) :=
      ((contDiff_const.mul hv0).add (contDiff_const.mul hv1)).sub hv2
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hv0.sub (contDiff_const.mul hd)
    · exact hv1.sub (contDiff_const.mul hd)
    · exact hv2.add hd
  have hqf0 : qf 0 = swarmContractionHitPole.1 := sphereReflectTo_hitPole_zero
  have hxy0_norm : ‖swarmXY (qf 0)‖ = 1 := by
    rw [hqf0]
    have hsq : ‖swarmXY swarmContractionHitPole.1‖ ^ 2 = 1 := by
      rw [norm_swarmXY_sq]; change c ^ 2 + s ^ 2 = 1; exact hcs
    nlinarith [norm_nonneg (swarmXY swarmContractionHitPole.1)]
  let q0 : Euc 2 → Euc 2 := fun u =>
    WithLp.toLp 2 ![qf u 2, Real.arcsin ((qf u 0 * (-s) + qf u 1 * c) / ‖swarmXY (qf u)‖)]
  let D_diag : Euc 2 → Euc 2 := fun a =>
    WithLp.toLp 2 ![swarmShiftAngle (swarmThetaPreLong (a 0)), swarmShiftAngle (swarmZeroAngle + a 1)]
  have hq0_0 : q0 0 = 0 := by
    ext i; fin_cases i
    · change (qf 0) 2 = 0; rw [hqf0]; rfl
    · change Real.arcsin (((qf 0) 0 * (-s) + (qf 0) 1 * c) / ‖swarmXY (qf 0)‖) = 0
      rw [hqf0]
      have hnum : swarmContractionHitPole.1 0 * (-s) + swarmContractionHitPole.1 1 * c = 0 := by
        change c * (-s) + s * c = 0; ring
      rw [hnum, zero_div, Real.arcsin_zero]
  have hD_0 : D_diag 0 = 0 := by
    ext i; fin_cases i
    · change swarmShiftAngle (swarmThetaPreLong 0) = 0
      rw [swarmThetaPreLong_zero, swarmShiftAngle_swarmZeroAngle]
    · change swarmShiftAngle (swarmZeroAngle + 0) = 0
      rw [add_zero, swarmShiftAngle_swarmZeroAngle]
  have hU_open : IsOpen {u : Euc 2 | (qf u 2) ^ 2 < 16 / 100 ∧ 3 / 4 < ‖swarmXY (qf u)‖ ∧
      0 < qf u 0 * c + qf u 1 * s} := by
    have h0c : Continuous (fun u : Euc 2 => qf u 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp hqf_cd.continuous
    have h1c : Continuous (fun u : Euc 2 => qf u 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp hqf_cd.continuous
    have h2c : Continuous (fun u : Euc 2 => qf u 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp hqf_cd.continuous
    exact (isOpen_lt (h2c.pow 2) continuous_const).inter
      ((isOpen_lt continuous_const (contDiff_swarmXY.continuous.comp hqf_cd.continuous).norm).inter
        (isOpen_lt continuous_const ((h0c.mul continuous_const).add (h1c.mul continuous_const))))
  have h0_inU : (0 : Euc 2) ∈ {u : Euc 2 | (qf u 2) ^ 2 < 16 / 100 ∧ 3 / 4 < ‖swarmXY (qf u)‖ ∧
      0 < qf u 0 * c + qf u 1 * s} := by
    refine ⟨?_, by rw [hxy0_norm]; norm_num, ?_⟩
    · rw [hqf0]; change (0 : ℝ) ^ 2 < 16 / 100; norm_num
    · rw [hqf0]; change 0 < c * c + s * s; nlinarith [hcs]
  have hβ_eq : β =ᶠ[𝓝 (0 : Euc 2)] γ ∘ D_diag ∘ q0 := by
    filter_upwards [hU_open.mem_nhds h0_inU] with u ⟨hu1, hu2, hu3⟩
    have hq_mem : qf u ∈ SphereS2 := sphereReflectTo_hitPole_norm_eq (sphereS2HemispherePlus_mem_sphere u)
    have hq_sq : qf u 0 ^ 2 + qf u 1 ^ 2 + qf u 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp hq_mem
      have hn : ‖qf u‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn; simpa [Real.norm_eq_abs, sq_abs] using hn
    have hrxy_pos : 0 < ‖swarmXY (qf u)‖ := by linarith
    have hpsi : β u = swarmPsiShift (swarmBlendNeckRaw η (qf u, 0)) := by
      refine swarmBlendNeckShifted_eq_psi_raw η (qf u, 0) hu2.le ?_ ?_
      · rw [swarmClamp2D_eq_self (by simp), swarmR1_eq_one hu1.le]; simp [Real.cos_zero, Real.sin_zero]
      · rw [swarmClamp2D_eq_self (by simp), swarmBeta_eq_zero (by linarith)]; simp [Real.cos_zero, Real.sin_zero]; norm_num
    have hraw : swarmBlendNeckRaw η (qf u, 0) =
        euc2ProdToEuc4 (rotAngle2D (swarmThetaPreLong (qf u 2)) torusBaseE0,
          ‖swarmXY (qf u)‖⁻¹ • swarmXY (qf u)) := by
      dsimp only [swarmBlendNeckRaw]
      rw [swarmClamp2D_eq_self (by simp), swarmChiXY_eq_one hu2.le, swarmR1_eq_one hu1.le,
        swarmBeta_eq_zero (by linarith)]
      simp only [PiLp.zero_apply, mul_zero, zero_div, add_zero, sub_zero, Real.cos_zero, Real.sin_zero,
        sub_self, one_mul, add_sub_cancel, one_smul]
      congr 1; exact Prod.ext rfl (by
        congr 1
        have hnum : (1 - (0 : ℝ) * (1 - 63 / 64 * (2 / Real.sqrt 3) * ‖swarmXY (qf u)‖)) * ((1 - 1 / 64) / (63 / 64)) = 1 := by norm_num
        rw [hnum, one_div])
    have hrot_xy : ‖swarmXY (qf u)‖⁻¹ • swarmXY (qf u) =
        rotAngle2D (swarmZeroAngle + q0 u 1) torusBaseE0 := by
      let w : Euc 2 := ‖swarmXY (qf u)‖⁻¹ • swarmXY (qf u)
      have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
        have hn : ‖w‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrxy_pos.le), inv_mul_cancel₀ hrxy_pos.ne']
        have h2 : ‖w‖ ^ 2 = 1 := by rw [hn, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2; simpa [Real.norm_eq_abs, sq_abs] using h2
      set ca : ℝ := w 0 * c + w 1 * s
      set sa : ℝ := w 0 * (-s) + w 1 * c
      have hcsa : ca ^ 2 + sa ^ 2 = 1 := by
        calc ca ^ 2 + sa ^ 2 = (w 0 ^ 2 + w 1 ^ 2) * (c ^ 2 + s ^ 2) := by ring
          _ = 1 * 1 := by rw [hw_sq, hcs]
          _ = 1 := one_mul 1
      have hca_pos : 0 < ca := by
        have hEq : ca = ‖swarmXY (qf u)‖⁻¹ * (qf u 0 * c + qf u 1 * s) := by
          change (‖swarmXY (qf u)‖⁻¹ * qf u 0) * c + (‖swarmXY (qf u)‖⁻¹ * qf u 1) * s = _; ring
        rw [hEq]; exact mul_pos (inv_pos.mpr hrxy_pos) hu3
      have hsa_eq : (qf u 0 * (-s) + qf u 1 * c) / ‖swarmXY (qf u)‖ = sa := by
        change _ = (‖swarmXY (qf u)‖⁻¹ * qf u 0) * (-s) + (‖swarmXY (qf u)‖⁻¹ * qf u 1) * c
        field_simp [hrxy_pos.ne']
      have hsa_abs : |sa| ≤ 1 := by
        have hsq : sa ^ 2 ≤ 1 := by linarith [hcsa, sq_nonneg ca]
        rw [← sq_abs] at hsq; nlinarith [abs_nonneg sa]
      have hq0_1 : q0 u 1 = Real.arcsin sa := by change Real.arcsin _ = _; rw [hsa_eq]
      have hsin_a : Real.sin (q0 u 1) = sa := by rw [hq0_1]; exact Real.sin_arcsin (abs_le.mp hsa_abs).1 (abs_le.mp hsa_abs).2
      have hcos_a : Real.cos (q0 u 1) = ca := by
        rw [hq0_1, Real.cos_arcsin, show 1 - sa ^ 2 = ca ^ 2 by linarith, Real.sqrt_sq hca_pos.le]
      ext i; fin_cases i
      · change w 0 = Real.cos (swarmZeroAngle + q0 u 1) * 1 - Real.sin (swarmZeroAngle + q0 u 1) * 0
        rw [mul_one, mul_zero, sub_zero, Real.cos_add, hcos_a, hsin_a]
        change w 0 = c * (w 0 * c + w 1 * s) - s * (w 0 * (-s) + w 1 * c)
        calc w 0 = w 0 * (c ^ 2 + s ^ 2) := by rw [hcs, mul_one]
          _ = c * (w 0 * c + w 1 * s) - s * (w 0 * (-s) + w 1 * c) := by ring
      · change w 1 = Real.sin (swarmZeroAngle + q0 u 1) * 1 + Real.cos (swarmZeroAngle + q0 u 1) * 0
        rw [mul_one, mul_zero, add_zero, Real.sin_add, hcos_a, hsin_a]
        change w 1 = s * (w 0 * c + w 1 * s) + c * (w 0 * (-s) + w 1 * c)
        calc w 1 = w 1 * (c ^ 2 + s ^ 2) := by rw [hcs, mul_one]
          _ = s * (w 0 * c + w 1 * s) + c * (w 0 * (-s) + w 1 * c) := by ring
    rw [hpsi, hraw, hrot_xy]
    unfold swarmPsiShift
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, swarmAngleShift2D_rotBase]
    ext i; fin_cases i <;>
      simp [γ, D_diag, q0, DiffTop.cliffordParam, euc2ProdToEuc4, rotAngle2D, torusBaseE0]
  have hD_cd : ContDiff ℝ ∞ D_diag := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_swarmShiftAngle.comp (contDiff_swarmThetaPreLong.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    · exact contDiff_swarmShiftAngle.comp (contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  have hq0_cd : ContDiffAt ℝ ∞ q0 0 := by
    have hxy_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => swarmXY (qf u)) 0 := contDiff_swarmXY.contDiffAt.comp 0 hqf_cd.contDiffAt
    have hnorm_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖swarmXY (qf u)‖) 0 :=
      (contDiffAt_norm ℝ (norm_pos_iff.mp (by rw [hxy0_norm]; norm_num))).comp 0 hxy_cd
    have hnum_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => qf u 0 * (-s) + qf u 1 * c) 0 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp 0 hqf_cd.contDiffAt).mul contDiffAt_const).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp 0 hqf_cd.contDiffAt).mul contDiffAt_const)
    have hdiv_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => (qf u 0 * (-s) + qf u 1 * c) / ‖swarmXY (qf u)‖) 0 :=
      hnum_cd.div hnorm_cd (by rw [hxy0_norm]; norm_num)
    have hdiv0 : (qf 0 0 * (-s) + qf 0 1 * c) / ‖swarmXY (qf 0)‖ = 0 := by
      rw [hqf0]; have h : swarmContractionHitPole.1 0 * (-s) + swarmContractionHitPole.1 1 * c = 0 := by
        change c * (-s) + s * c = 0; ring
      rw [h, zero_div]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp 0 (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp 0 hqf_cd.contDiffAt
    · exact (Real.contDiffAt_arcsin (by rw [hdiv0]; norm_num) (by rw [hdiv0]; norm_num)).comp 0 hdiv_cd
  have hD_bij : Function.Bijective (fderiv ℝ D_diag 0) := by
    have hd_line (k j : Fin 2) (val : ℝ)
        (hd : HasDerivAt (fun t : ℝ => D_diag (t • EuclideanSpace.single k (1 : ℝ)) j) val 0) :
        (fderiv ℝ D_diag 0 (EuclideanSpace.single k (1 : ℝ))) j = val := by
      have hline : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))
      have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp 0 (hD_cd.differentiable (by simp) 0).hasFDerivAt
      have h0' : (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) = 0 := zero_smul _ _
      rw [← h0'] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [h0'] at hcomp
      exact hcomp.unique hd
    set d1 := deriv swarmShiftAngle swarmZeroAngle * deriv swarmThetaPreLong 0
    set d2 := deriv swarmShiftAngle swarmZeroAngle
    have hd2_pos : 0 < d2 := by linarith [deriv_swarmShiftAngle_ge swarmZeroAngle]
    have hd1_neg : d1 < 0 := mul_neg_of_pos_of_neg hd2_pos (deriv_swarmThetaPreLong_neg (by norm_num))
    have hc00 : (fderiv ℝ D_diag 0 (EuclideanSpace.single (0 : Fin 2) 1)) 0 = d1 := by
      apply hd_line 0 0
      have hEq : (fun t : ℝ => D_diag (t • EuclideanSpace.single (0 : Fin 2) 1) 0) =
          fun t => swarmShiftAngle (swarmThetaPreLong t) := by
        funext t; simp [D_diag, EuclideanSpace.single]
      rw [hEq]
      have hsh : HasDerivAt swarmShiftAngle (deriv swarmShiftAngle swarmZeroAngle) (swarmThetaPreLong 0) := by
        rw [swarmThetaPreLong_zero]; exact (contDiff_swarmShiftAngle.differentiable (by simp) _).hasDerivAt
      exact hsh.comp (0 : ℝ) (contDiff_swarmThetaPreLong.differentiable (by simp) 0).hasDerivAt
    have hc01 : (fderiv ℝ D_diag 0 (EuclideanSpace.single (0 : Fin 2) 1)) 1 = 0 := by
      apply hd_line 0 1
      have hEq : (fun t : ℝ => D_diag (t • EuclideanSpace.single (0 : Fin 2) 1) 1) = fun _ => swarmShiftAngle swarmZeroAngle := by
        funext t; simp [D_diag, EuclideanSpace.single]
      rw [hEq]; exact hasDerivAt_const 0 _
    have hc10 : (fderiv ℝ D_diag 0 (EuclideanSpace.single (1 : Fin 2) 1)) 0 = 0 := by
      apply hd_line 1 0
      have hEq : (fun t : ℝ => D_diag (t • EuclideanSpace.single (1 : Fin 2) 1) 0) = fun _ => swarmShiftAngle (swarmThetaPreLong 0) := by
        funext t; simp [D_diag, EuclideanSpace.single]
      rw [hEq]; exact hasDerivAt_const 0 _
    have hc11 : (fderiv ℝ D_diag 0 (EuclideanSpace.single (1 : Fin 2) 1)) 1 = d2 := by
      apply hd_line 1 1
      have hEq : (fun t : ℝ => D_diag (t • EuclideanSpace.single (1 : Fin 2) 1) 1) =
          fun t => swarmShiftAngle (swarmZeroAngle + t) := by
        funext t; simp [D_diag, EuclideanSpace.single]
      rw [hEq]
      have hlin : HasDerivAt (fun t : ℝ => swarmZeroAngle + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) swarmZeroAngle).fun_add (hasDerivAt_id 0)
      have hsh : HasDerivAt swarmShiftAngle d2 (swarmZeroAngle + 0) := by
        rw [add_zero]; exact (contDiff_swarmShiftAngle.differentiable (by simp) _).hasDerivAt
      exact (hsh.comp (0 : ℝ) hlin).congr_deriv (mul_one d2)
    have hinj : Function.Injective (fderiv ℝ D_diag 0) := by
      rw [injective_iff_map_eq_zero]; intro a ha
      have ha_d : a = a 0 • EuclideanSpace.single (0 : Fin 2) 1 + a 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      have h0 : a 0 * d1 = 0 := by
        have h := congrArg (fun u : Euc 2 => u 0) ha
        conv_lhs at h => rw [ha_d]
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc00, hc10, mul_zero, add_zero, PiLp.zero_apply] at h
        exact h
      have h1 : a 1 * d2 = 0 := by
        have h := congrArg (fun u : Euc 2 => u 1) ha
        conv_lhs at h => rw [ha_d]
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc01, hc11, mul_zero, zero_add, PiLp.zero_apply] at h
        exact h
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right hd1_neg.ne
      · exact (mul_eq_zero.mp h1).resolve_right hd2_pos.ne'
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hq0_bij : Function.Bijective (fderiv ℝ q0 0) := by
    have hq_line (k j : Fin 2) (val : ℝ)
        (hd : HasDerivAt (fun t : ℝ => q0 (t • EuclideanSpace.single k (1 : ℝ)) j) val 0) :
        (fderiv ℝ q0 0 (EuclideanSpace.single k (1 : ℝ))) j = val := by
      have hline : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))
      have hfd := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp 0 (hq0_cd.differentiableAt (by simp)).hasFDerivAt
      have h0' : (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) = 0 := zero_smul _ _
      rw [← h0'] at hfd
      have hcomp := hfd.comp_hasDerivAt 0 hline
      rw [h0'] at hcomp
      exact hcomp.unique hd
    have h2t : HasDerivAt (fun t : ℝ => 2 * t / (1 + t ^ 2)) 2 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).fun_div
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_pow 2 0)) (by norm_num)
      exact h.congr_deriv (by norm_num)
    have hq_e0_z : ∀ t : ℝ, qf (t • EuclideanSpace.single (0 : Fin 2) 1) 2 = c * (2 * t / (1 + t ^ 2)) := fun t => by
      dsimp only [qf]; rw [sphereReflectTo_hitPole]
      change sphereS2HemispherePlus (t • EuclideanSpace.single (0 : Fin 2) 1) 2 +
        (c * sphereS2HemispherePlus (t • EuclideanSpace.single (0 : Fin 2) 1) 0 +
         s * sphereS2HemispherePlus (t • EuclideanSpace.single (0 : Fin 2) 1) 1 -
         sphereS2HemispherePlus (t • EuclideanSpace.single (0 : Fin 2) 1) 2) = _
      simp only [sphereS2HemispherePlus, stereoDenom, EuclideanSpace.single, PiLp.single_apply,
        PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      ring
    have hq_e1_z : ∀ t : ℝ, qf (t • EuclideanSpace.single (1 : Fin 2) 1) 2 = s * (2 * t / (1 + t ^ 2)) := fun t => by
      dsimp only [qf]; rw [sphereReflectTo_hitPole]
      change sphereS2HemispherePlus (t • EuclideanSpace.single (1 : Fin 2) 1) 2 +
        (c * sphereS2HemispherePlus (t • EuclideanSpace.single (1 : Fin 2) 1) 0 +
         s * sphereS2HemispherePlus (t • EuclideanSpace.single (1 : Fin 2) 1) 1 -
         sphereS2HemispherePlus (t • EuclideanSpace.single (1 : Fin 2) 1) 2) = _
      simp only [sphereS2HemispherePlus, stereoDenom, EuclideanSpace.single, PiLp.single_apply,
        PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
      ring
    have hq_e0_perp : ∀ t : ℝ, qf (t • EuclideanSpace.single (0 : Fin 2) 1) 0 * (-s) +
        qf (t • EuclideanSpace.single (0 : Fin 2) 1) 1 * c = (-s) * (2 * t / (1 + t ^ 2)) := fun t => by
      dsimp only [qf]; rw [sphereReflectTo_hitPole]
      set v := sphereS2HemispherePlus (t • EuclideanSpace.single (0 : Fin 2) 1)
      set d := c * v 0 + s * v 1 - v 2
      have hsimp : (v 0 - c * d) * (-s) + (v 1 - s * d) * c = v 0 * (-s) + v 1 * c := by ring
      change (v 0 - c * d) * (-s) + (v 1 - s * d) * c = _
      rw [hsimp]
      simp only [v, sphereS2HemispherePlus, stereoDenom, EuclideanSpace.single, PiLp.single_apply,
        PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      ring
    have hq_e1_perp : ∀ t : ℝ, qf (t • EuclideanSpace.single (1 : Fin 2) 1) 0 * (-s) +
        qf (t • EuclideanSpace.single (1 : Fin 2) 1) 1 * c = c * (2 * t / (1 + t ^ 2)) := fun t => by
      dsimp only [qf]; rw [sphereReflectTo_hitPole]
      set v := sphereS2HemispherePlus (t • EuclideanSpace.single (1 : Fin 2) 1)
      set d := c * v 0 + s * v 1 - v 2
      have hsimp : (v 0 - c * d) * (-s) + (v 1 - s * d) * c = v 0 * (-s) + v 1 * c := by ring
      change (v 0 - c * d) * (-s) + (v 1 - s * d) * c = _
      rw [hsimp]
      simp only [v, sphereS2HemispherePlus, stereoDenom, EuclideanSpace.single, PiLp.single_apply,
        PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0)]
      ring
    have hnorm_diff (k : Fin 2) : DifferentiableAt ℝ (fun t : ℝ => ‖swarmXY (qf (t • EuclideanSpace.single k (1 : ℝ)))‖) 0 := by
      have hline : ContDiff ℝ ∞ (fun t : ℝ => t • EuclideanSpace.single k (1 : ℝ)) := contDiff_id.smul contDiff_const
      have h0' : (0 : ℝ) • EuclideanSpace.single k (1 : ℝ) = 0 := zero_smul _ _
      have hne : swarmXY (qf ((0 : ℝ) • EuclideanSpace.single k (1 : ℝ))) ≠ 0 := by
        rw [h0']; exact norm_pos_iff.mp (by rw [hxy0_norm]; norm_num)
      exact ((contDiffAt_norm ℝ hne).comp 0 (contDiff_swarmXY.comp (hqf_cd.comp hline)).contDiffAt).differentiableAt (by simp)
    have hdiv_deriv (k : Fin 2) (α : ℝ) :
        HasDerivAt (fun t : ℝ => (α * (2 * t / (1 + t ^ 2))) / ‖swarmXY (qf (t • EuclideanSpace.single k (1 : ℝ)))‖)
          (2 * α) 0 := by
      have h0' : ‖swarmXY (qf ((0 : ℝ) • EuclideanSpace.single k (1 : ℝ)))‖ = 1 := by
        rw [zero_smul, hxy0_norm]
      have hnum : HasDerivAt (fun t : ℝ => α * (2 * t / (1 + t ^ 2))) (2 * α) 0 := by
        simpa [mul_comm] using h2t.const_mul α
      have hden : HasDerivAt (fun t : ℝ => ‖swarmXY (qf (t • EuclideanSpace.single k (1 : ℝ)))‖)
          (deriv (fun t : ℝ => ‖swarmXY (qf (t • EuclideanSpace.single k (1 : ℝ)))‖) 0) 0 :=
        (hnorm_diff k).hasDerivAt
      have hq := hnum.fun_div hden (by rw [h0']; norm_num)
      exact hq.congr_deriv (by rw [h0']; ring)
    have hcol00 : (fderiv ℝ q0 0 (EuclideanSpace.single (0 : Fin 2) 1)) 0 = 2 * c := by
      apply hq_line 0 0
      have hEq : (fun t : ℝ => q0 (t • EuclideanSpace.single (0 : Fin 2) 1) 0) = fun t => c * (2 * t / (1 + t ^ 2)) :=
        funext hq_e0_z
      rw [hEq]; exact (h2t.const_mul c).congr_deriv (by ring)
    have hcol10 : (fderiv ℝ q0 0 (EuclideanSpace.single (1 : Fin 2) 1)) 0 = 2 * s := by
      apply hq_line 1 0
      have hEq : (fun t : ℝ => q0 (t • EuclideanSpace.single (1 : Fin 2) 1) 0) = fun t => s * (2 * t / (1 + t ^ 2)) :=
        funext hq_e1_z
      rw [hEq]; exact (h2t.const_mul s).congr_deriv (by ring)
    have hcol01 : (fderiv ℝ q0 0 (EuclideanSpace.single (0 : Fin 2) 1)) 1 = -(2 * s) := by
      apply hq_line 0 1 (-(2 * s))
      have hEq : (fun t : ℝ => q0 (t • EuclideanSpace.single (0 : Fin 2) 1) 1) =
          fun t => Real.arcsin (((-s) * (2 * t / (1 + t ^ 2))) / ‖swarmXY (qf (t • EuclideanSpace.single (0 : Fin 2) 1))‖) := by
        funext t; change Real.arcsin _ = _; rw [hq_e0_perp t]
      rw [hEq]
      have h0val : ((-s) * (2 * (0 : ℝ) / (1 + 0 ^ 2))) / ‖swarmXY (qf ((0 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1))‖ = 0 := by
        simp
      have harc : HasDerivAt Real.arcsin 1
          (((-s) * (2 * (0 : ℝ) / (1 + 0 ^ 2))) / ‖swarmXY (qf ((0 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1))‖) := by
        rw [h0val]; simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
      exact (harc.comp (0 : ℝ) (hdiv_deriv 0 (-s))).congr_deriv (show 1 * (2 * -s) = -(2 * s) by ring)
    have hcol11 : (fderiv ℝ q0 0 (EuclideanSpace.single (1 : Fin 2) 1)) 1 = 2 * c := by
      apply hq_line 1 1 (2 * c)
      have hEq : (fun t : ℝ => q0 (t • EuclideanSpace.single (1 : Fin 2) 1) 1) =
          fun t => Real.arcsin ((c * (2 * t / (1 + t ^ 2))) / ‖swarmXY (qf (t • EuclideanSpace.single (1 : Fin 2) 1))‖) := by
        funext t; change Real.arcsin _ = _; rw [hq_e1_perp t]
      rw [hEq]
      have h0val : (c * (2 * (0 : ℝ) / (1 + 0 ^ 2))) / ‖swarmXY (qf ((0 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1))‖ = 0 := by
        simp
      have harc : HasDerivAt Real.arcsin 1
          ((c * (2 * (0 : ℝ) / (1 + 0 ^ 2))) / ‖swarmXY (qf ((0 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1))‖) := by
        rw [h0val]; simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
      exact (harc.comp (0 : ℝ) (hdiv_deriv 1 c)).congr_deriv (show 1 * (2 * c) = 2 * c by ring)
    have hinj : Function.Injective (fderiv ℝ q0 0) := by
      rw [injective_iff_map_eq_zero]; intro a ha
      have ha_d : a = a 0 • EuclideanSpace.single (0 : Fin 2) 1 + a 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      have h0 : a 0 * (2 * c) + a 1 * (2 * s) = 0 := by
        have h := congrArg (fun u : Euc 2 => u 0) ha
        conv_lhs at h => rw [ha_d]
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcol00, hcol10, PiLp.zero_apply] at h
        exact h
      have h1 : a 0 * (-(2 * s)) + a 1 * (2 * c) = 0 := by
        have h := congrArg (fun u : Euc 2 => u 1) ha
        conv_lhs at h => rw [ha_d]
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcol01, hcol11, PiLp.zero_apply] at h
        exact h
      have ha0 : a 0 = 0 := by
        have hcomb : 2 * (c ^ 2 + s ^ 2) * a 0 = 0 := by linear_combination c * h0 - s * h1
        rw [hcs] at hcomb; linarith
      have ha1 : a 1 = 0 := by
        have hcomb : 2 * (c ^ 2 + s ^ 2) * a 1 = 0 := by linear_combination s * h0 + c * h1
        rw [hcs] at hcomb; linarith
      ext i; fin_cases i <;> assumption
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have hEq : γ = fun u : Euc 2 => WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] := by
      funext u; ext i; fin_cases i <;> simp [γ, DiffTop.cliffordParam]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    fin_cases i; exact Real.contDiff_cos.comp h0; exact Real.contDiff_sin.comp h0
    exact Real.contDiff_cos.comp h1; exact Real.contDiff_sin.comp h1
  have hH_diff : DifferentiableAt ℝ (D_diag ∘ q0) 0 :=
    (hD_cd.differentiable (by simp) _).comp 0 (hq0_cd.differentiableAt (by simp))
  have hH_bij : Function.Bijective (fderiv ℝ (D_diag ∘ q0) 0) := by
    rw [fderiv_comp 0 (hD_cd.differentiable (by simp) _) (hq0_cd.differentiableAt (by simp)), hq0_0]
    exact hD_bij.comp hq0_bij
  have hH_range_top : LinearMap.range (fderiv ℝ (D_diag ∘ q0) 0).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hH_bij.2
  rw [hβ_eq.fderiv_eq, show γ ∘ D_diag ∘ q0 = γ ∘ (D_diag ∘ q0) from rfl,
    fderiv_comp 0 (hγ_cd.differentiable (by simp) _) hH_diff,
    show (D_diag ∘ q0) 0 = 0 by simp [hq0_0, hD_0]]
  change LinearMap.range ((fderiv ℝ γ 0).toLinearMap.comp (fderiv ℝ (D_diag ∘ q0) 0).toLinearMap) = _
  rw [LinearMap.range_comp, hH_range_top, Submodule.map_top]

/-! ## Section 5: Universal Smooth Manifold Long-Neck Contraction Sphere Lift -/

/-- Complete output bundle of the smooth long-neck symmetric contraction sphere built from ANY `M_B`
agreeing with `C.scaledEmbed ∘ swarmModelMeridianB` on `{1/2 ≤ ‖u‖ ≤ 1}` inside `C : SmoothChart4D M K`. -/
structure SwarmLiftedContraction
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K Obs : Set M} (C : SmoothChart4D M K) (hKObs : K ⊆ Obs)
    (L : SwarmLiftedCliffordModel C hKObs)
    (M_B : CInfFramedDisc (preparedWeakenBoundary
      (L.model.toThickened.basisB ((0 : Fin 1).cast L.genus_one.symm)) hKObs)) where
  η : ℝ
  η_pos : 0 < η
  η_le : η ≤ 1 / 8
  sphere : CInfFramedSphere M K
  cap_agrees : ∀ (s : Bool) (u : ClosedD2),
    sphere.core (swarmContractionCapParam s u) = M_B.framing (u, swarmContractionOffset s)
  neck_in_body : sphere.core '' swarmContractionNeck ⊆
    L.model.toThickened.thickening ∪ Set.range L.punctureCap.disc.framing
  framing_subset : Set.range sphere.framing ⊆
    (M_B.framing '' {p : StandardHandle |
      ‖(p.2 : Euc 2) - (swarmContractionOffset true).1‖ ≤ η ∨
      ‖(p.2 : Euc 2) - (swarmContractionOffset false).1‖ ≤ η}) ∪
    C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1)
  hit_eq : sphere.core swarmContractionHitPole = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  neck_inter_whitney : ∀ u ∈ swarmContractionNeck,
    sphere.core u ∈ C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4) ↔
      u = swarmContractionHitPole
  hit_transverse_of_clifford :
    ∀ {α : Euc 2 → M} {x₀ : Euc 2},
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α x₀ →
      IsManifoldTransverseAt 4 α (fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x₀ 0 →
      IsManifoldTransverseAt 4 α
        (fun v : Euc 2 => sphere.extMap (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) x₀ 0
  regular_of_MB_regular :
    (∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M_B.extMap (handleToEuc4 p)) ∘ M_B.extMap) (handleToEuc4 p))) →
    ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (sphere.framing (x, v)) ∘ sphereLocalFramedMap4D sphere x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))

private lemma swarmCapArg_w_norm_le_one {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1 / 8)
    (s : ℝ) (v : Euc 2) :
    ‖(WithLp.toLp 2 ![8 * swarmThetaShort s + η * swarmLambda s * (swarmClamp2D v) 0,
      η * (swarmClamp2D v) 1] : Euc 2)‖ ≤ 1 := by
  let w_val : Euc 2 := WithLp.toLp 2 ![8 * swarmThetaShort s + η * swarmLambda s * (swarmClamp2D v) 0,
    η * (swarmClamp2D v) 1]
  have hθ : |8 * swarmThetaShort s| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [swarmThetaShort_abs_le s]
  have hv := swarmClamp2D_norm_lt_two v
  have hv0 : |(swarmClamp2D v) 0| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D v) 0).trans_lt hv
  have hv1 : |(swarmClamp2D v) 1| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmClamp2D v) 1).trans_lt hv
  have hLam := swarmLambda_abs_le_one s
  have hw0 : |w_val 0| ≤ 3 / 4 := by
    change |8 * swarmThetaShort s + η * swarmLambda s * (swarmClamp2D v) 0| ≤ 3 / 4
    have h1 : η * |swarmLambda s| ≤ 1 / 8 := by nlinarith [abs_nonneg (swarmLambda s)]
    have hterm : |η * swarmLambda s * (swarmClamp2D v) 0| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hηpos]
      nlinarith [abs_nonneg (swarmLambda s), abs_nonneg ((swarmClamp2D v) 0)]
    exact (abs_add_le _ _).trans (by linarith)
  have hw1 : |w_val 1| ≤ 1 / 4 := by
    change |η * (swarmClamp2D v) 1| ≤ 1 / 4
    rw [abs_mul, abs_of_pos hηpos]; nlinarith [abs_nonneg ((swarmClamp2D v) 1)]
  have hsq : ‖w_val‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0s : w_val 0 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w_val 0)]
    have h1s : w_val 1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w_val 1)]
    linarith
  nlinarith [norm_nonneg w_val]

private lemma swarm_norm_sq_split (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma swarmBlendNeckShifted_mem_ball2_inter_tub {η : ℝ} {x : SphereS2} {v : ClosedD2}
    (hx : |x.1 2| ≤ 5 / 8)
    (hR1lo : 3 / 4 < swarmR1 (x.1 2) + (1 - Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64)
    (hR1hi : swarmR1 (x.1 2) + (1 - Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64 < 5 / 4)
    (hR2lo : 3 / 4 < swarmR2 (x.1 2) * ((1 - (Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64) / (63 / 64)) -
      η / 8 * swarmMu (x.1 2) * v.1 0)
    (hR2hi : swarmR2 (x.1 2) * ((1 - (Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64) / (63 / 64)) -
      η / 8 * swarmMu (x.1 2) * v.1 0 < 5 / 4) :
    swarmBlendNeckShifted η (x.1, v.1) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 := by
  have hbn := swarmBlendNeckRaw_on_sphere_neck (η := η) x v hx
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_n : ‖swarmXY x.1‖ = Real.sqrt (1 - x.1 2 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_swarmXY_sq]; congr 1; linarith
  have hxy_gt : 3 / 4 < ‖swarmXY x.1‖ := by
    have h2 : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    have hsq : ‖swarmXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
    nlinarith [norm_nonneg (swarmXY x.1)]
  have hrt_pos : 0 < Real.sqrt (1 - x.1 2 ^ 2) := by rw [← hxy_n]; linarith
  have hrot1 : ‖rotAngle2D (swarmThetaPreLong (x.1 2) + η / 8 * swarmLambda (x.1 2) * v.1 0) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
  have hn1 : ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, v.1))).1‖ =
      swarmR1 (x.1 2) + (1 - Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64 := by
    rw [hbn, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith), hrot1, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, v.1))).2‖ =
      swarmR2 (x.1 2) * ((1 - (Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64) / (63 / 64)) -
        η / 8 * swarmMu (x.1 2) * v.1 0 := by
    rw [hbn, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hrt_pos.le),
      hxy_n, div_mul_cancel₀ _ hrt_pos.ne']
  have hball2 : swarmBlendNeckRaw η (x.1, v.1) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖swarmBlendNeckRaw η (x.1, v.1)‖ ^ 2 < 2 ^ 2 := by
      rw [swarm_norm_sq_split, hn1, hn2]; nlinarith
    nlinarith [norm_nonneg (swarmBlendNeckRaw η (x.1, v.1))]
  have htub_raw : swarmBlendNeckRaw η (x.1, v.1) ∈ DiffTop.cliffordTubularNhd 1 := by
    have hsq1 : (swarmBlendNeckRaw η (x.1, v.1) 0) ^ 2 + (swarmBlendNeckRaw η (x.1, v.1) 1) ^ 2 =
        ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, v.1))).1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]
    have hsq2 : (swarmBlendNeckRaw η (x.1, v.1) 2) ^ 2 + (swarmBlendNeckRaw η (x.1, v.1) 3) ^ 2 =
        ‖(euc4ToEuc2Prod (swarmBlendNeckRaw η (x.1, v.1))).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]
    change (Real.sqrt ((swarmBlendNeckRaw η (x.1, v.1) 0) ^ 2 + (swarmBlendNeckRaw η (x.1, v.1) 1) ^ 2) - 1) ^ 2 +
        (Real.sqrt ((swarmBlendNeckRaw η (x.1, v.1) 2) ^ 2 + (swarmBlendNeckRaw η (x.1, v.1) 3) ^ 2) - 1) ^ 2 <
        (1 / 2 : ℝ) ^ 2
    rw [hsq1, hsq2, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), hn1, hn2]
    nlinarith
  have hpsi : swarmBlendNeckShifted η (x.1, v.1) = swarmPsiShift (swarmBlendNeckRaw η (x.1, v.1)) := by
    refine swarmBlendNeckShifted_eq_psi_raw η (x.1, v.1) hxy_gt.le ?_ ?_
    · rw [swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp v.2)]; linarith
    · rw [swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp v.2), hxy_n]
      change 0 < swarmR2 (x.1 2) * _ - _; linarith
  rw [hpsi]
  exact ⟨swarmPsiShift_mem_ball2 hball2, swarmPsiShift_mem_tubNhd htub_raw⟩

private def swarmLiftContractionExt
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (M_B_ext : Euc4 → M) (η : ℝ) (p : Euc 3 × Euc 2) : M :=
  if ‖swarmXY p.1‖ ≤ 58 / 100 then
    M_B_ext (swarmCapArg η p)
  else
    C.scaledEmbed (a4BallClamp (swarmBlendNeckShifted η p))

private lemma swarmLiftContraction_capArg_in_collar {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1 / 8)
    (p : Euc 3 × Euc 2) (hlo : 55 / 100 < ‖swarmXY p.1‖) (hhi : ‖swarmXY p.1‖ < 60 / 100) :
    ∃ q : StandardHandle, 1 / 2 ≤ ‖(q.1 : Euc 2)‖ ∧ swarmCapArg η p = handleToEuc4 q := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let u_val : Euc 2 := -(2 / Real.sqrt 3) • swarmXY p.1
  let w_val : Euc 2 := WithLp.toLp 2 ![8 * swarmThetaShort (p.1 2) + η * swarmLambda (p.1 2) * (swarmClamp2D p.2) 0,
    η * (swarmClamp2D p.2) 1]
  have hu_norm : ‖u_val‖ = (2 / Real.sqrt 3) * ‖swarmXY p.1‖ := by
    dsimp only [u_val]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos)]
  have hu_sq : ‖u_val‖ ^ 2 = (4 / 3 : ℝ) * ‖swarmXY p.1‖ ^ 2 := by
    rw [hu_norm, mul_pow, div_pow, h3sq]; norm_num
  have hu_ge : 1 / 2 ≤ ‖u_val‖ := by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ (4 / 3 : ℝ) * ‖swarmXY p.1‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg u_val]
  have hu_le : ‖u_val‖ ≤ 1 := by
    have h1 : (4 / 3 : ℝ) * ‖swarmXY p.1‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg u_val]
  have hw_le : ‖w_val‖ ≤ 1 := swarmCapArg_w_norm_le_one hηpos hηle (p.1 2) p.2
  exact ⟨(⟨u_val, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨w_val, mem_closedBall_zero_iff.mpr hw_le⟩),
    hu_ge, rfl⟩

private lemma swarmLiftContractionExt_contMDiff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B_ext : Euc4 → M) (M_B_framing : StandardHandle → M)
    (hMB_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ M_B_ext)
    (hMB_ext_eq : ∀ q : StandardHandle, M_B_ext (handleToEuc4 q) = M_B_framing q)
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B_framing p = C.scaledEmbed (swarmModelMeridianB.framing p))
    {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1 / 8) :
    ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ (swarmLiftContractionExt C M_B_ext η) := by
  have hOverlap_eq : ∀ (p : Euc 3 × Euc 2),
      55 / 100 < ‖swarmXY p.1‖ → ‖swarmXY p.1‖ < 60 / 100 →
      M_B_ext (swarmCapArg η p) = C.scaledEmbed (a4BallClamp (swarmBlendNeckShifted η p)) := by
    intro p hlo hhi
    obtain ⟨q, hqge, hqEq⟩ := swarmLiftContraction_capArg_in_collar hηpos hηle p hlo hhi
    have hball2 : swarmBlendNeckShifted η p ∈ Metric.closedBall (0 : Euc4) 2 := by
      rw [swarmBlendNeckShifted_eq_meridianB_of_chi_zero η p (by linarith), hqEq]
      exact Metric.ball_subset_closedBall (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩)
    rw [a4BallClamp_eq_self hball2,
      swarmBlendNeckShifted_eq_meridianB_of_chi_zero η p (by linarith),
      hqEq, hMB_ext_eq q, hMB_collar q hqge]
    rfl
  have hChart_clamp_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ a4BallClamp) := by
    have hC_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
      (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on
    exact hC_sm.comp_contMDiff contDiff_a4BallClamp.contMDiff fun z =>
      Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)
  intro p
  by_cases h1 : ‖swarmXY p.1‖ < 60 / 100
  · have hopen : IsOpen {q : Euc 3 × Euc 2 | ‖swarmXY q.1‖ < 60 / 100} :=
      isOpen_lt (contDiff_swarmXY.continuous.comp continuous_fst).norm continuous_const
    refine (hMB_sm.comp (contDiff_swarmCapArg η).contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds h1] with q hq
    dsimp only [swarmLiftContractionExt]
    split_ifs with hle
    · rfl
    · exact (hOverlap_eq q (by linarith) hq).symm
  · have hgt : 55 / 100 < ‖swarmXY p.1‖ := by linarith
    have hopen : IsOpen {q : Euc 3 × Euc 2 | 55 / 100 < ‖swarmXY q.1‖} :=
      isOpen_lt continuous_const (contDiff_swarmXY.continuous.comp continuous_fst).norm
    have hbn : ContMDiffAt (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun q => C.scaledEmbed (a4BallClamp (swarmBlendNeckShifted η q))) p :=
      hChart_clamp_sm.contMDiffAt.comp p (contDiff_swarmBlendNeckShifted η).contMDiff.contMDiffAt
    refine hbn.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hgt] with q hq
    dsimp only [swarmLiftContractionExt]
    split_ifs with hle
    · exact hOverlap_eq q hq (by linarith)
    · rfl

private lemma swarmLiftContractionExt_eq_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K)
    (M_B_ext : Euc4 → M) (M_B_framing : StandardHandle → M)
    (hMB_ext_eq : ∀ q : StandardHandle, M_B_ext (handleToEuc4 q) = M_B_framing q)
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B_framing p = C.scaledEmbed (swarmModelMeridianB.framing p))
    {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1 / 8)
    (x : SphereS2) (v : ClosedD2) (hx : 1 / 2 ≤ |x.1 2|) :
    swarmLiftContractionExt C M_B_ext η (x.1, v.1) = M_B_ext (swarmCapArg η (x.1, v.1)) := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp only [swarmLiftContractionExt]
  split_ifs with hle
  · rfl
  · push Not at hle
    have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp x.2
      have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hxy_le : ‖swarmXY x.1‖ ≤ Real.sqrt 3 / 2 := by
      have h2 : 1 / 4 ≤ x.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
      have hsq : ‖swarmXY x.1‖ ^ 2 ≤ 3 / 4 := by rw [norm_swarmXY_sq]; linarith
      have h34 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, h3sq]; norm_num
      nlinarith [norm_nonneg (swarmXY x.1), h3pos]
    let u_val : Euc 2 := -(2 / Real.sqrt 3) • swarmXY x.1
    have hu_norm : ‖u_val‖ = (2 / Real.sqrt 3) * ‖swarmXY x.1‖ := by
      dsimp only [u_val]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos)]
    have hu_le : ‖u_val‖ ≤ 1 := by
      rw [hu_norm]
      calc (2 / Real.sqrt 3) * ‖swarmXY x.1‖ ≤ (2 / Real.sqrt 3) * (Real.sqrt 3 / 2) :=
            mul_le_mul_of_nonneg_left hxy_le (by positivity)
        _ = 1 := by field_simp [h3pos.ne']
    have hu_ge : 1 / 2 ≤ ‖u_val‖ := by
      have hsq : ‖u_val‖ ^ 2 = (4 / 3 : ℝ) * ‖swarmXY x.1‖ ^ 2 := by
        rw [hu_norm, mul_pow, div_pow, h3sq]; norm_num
      have h1 : (1 / 2 : ℝ) ^ 2 ≤ (4 / 3 : ℝ) * ‖swarmXY x.1‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg u_val]
    let w_val : Euc 2 := WithLp.toLp 2 ![8 * swarmThetaShort (x.1 2) + η * swarmLambda (x.1 2) * (swarmClamp2D v.1) 0,
      η * (swarmClamp2D v.1) 1]
    have hw_le : ‖w_val‖ ≤ 1 := swarmCapArg_w_norm_le_one hηpos hηle (x.1 2) v.1
    let q : StandardHandle := (⟨u_val, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨w_val, mem_closedBall_zero_iff.mpr hw_le⟩)
    have hqEq : swarmCapArg η (x.1, v.1) = handleToEuc4 q := rfl
    rw [swarmBlendNeckShifted_eq_meridianB_of_abs_ge_half η (x.1, v.1) hx, hqEq]
    change C.scaledEmbed (a4BallClamp (swarmModelMeridianB.framing q)) = M_B_ext (handleToEuc4 q)
    rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩)),
      hMB_ext_eq q, ← hMB_collar q hu_ge]

private lemma swarmLiftContractionExt_neck_bounds
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (M_B_ext : Euc4 → M) {η : ℝ}
    (x : SphereS2) (v : ClosedD2) (hx : |x.1 2| ≤ 5 / 8)
    (hR1lo : 3 / 4 < swarmR1 (x.1 2) + (1 - Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64)
    (hR1hi : swarmR1 (x.1 2) + (1 - Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64 < 5 / 4)
    (hR2lo : 3 / 4 < swarmR2 (x.1 2) * ((1 - (Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64) / (63 / 64)) -
      η / 8 * swarmMu (x.1 2) * v.1 0)
    (hR2hi : swarmR2 (x.1 2) * ((1 - (Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64) / (63 / 64)) -
      η / 8 * swarmMu (x.1 2) * v.1 0 < 5 / 4) :
    swarmBlendNeckShifted η (x.1, v.1) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 ∧
    swarmLiftContractionExt C M_B_ext η (x.1, v.1) = C.scaledEmbed (swarmBlendNeckShifted η (x.1, v.1)) := by
  have hmem := swarmBlendNeckShifted_mem_ball2_inter_tub hx hR1lo hR1hi hR2lo hR2hi
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hxy_gt : 3 / 4 < ‖swarmXY x.1‖ := by
    have h2 : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    have hsq : ‖swarmXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
    nlinarith [norm_nonneg (swarmXY x.1)]
  refine ⟨hmem, ?_⟩
  dsimp only [swarmLiftContractionExt]
  simp only [show ¬(‖swarmXY x.1‖ ≤ 58 / 100) by linarith, ↓reduceIte]
  rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hmem.1)]

private lemma swarmLiftContractionExt_framing_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K)
    (M_B_ext : Euc4 → M) (M_B_framing : StandardHandle → M)
    (hMB_ext_eq : ∀ q : StandardHandle, M_B_ext (handleToEuc4 q) = M_B_framing q)
    {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1 / 8)
    (hExt_cap : ∀ (x : SphereS2) (v : ClosedD2), 1 / 2 ≤ |x.1 2| →
      swarmLiftContractionExt C M_B_ext η (x.1, v.1) = M_B_ext (swarmCapArg η (x.1, v.1)))
    (hNeck_bounds : ∀ (x : SphereS2) (v : ClosedD2), |x.1 2| ≤ 5 / 8 →
      swarmBlendNeckShifted η (x.1, v.1) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 ∧
      swarmLiftContractionExt C M_B_ext η (x.1, v.1) = C.scaledEmbed (swarmBlendNeckShifted η (x.1, v.1))) :
    (fun p : SphereS2 × ClosedD2 => swarmLiftContractionExt C M_B_ext η (p.1.1, p.2.1)) '' Set.univ ⊆
      (M_B_framing '' {p : StandardHandle |
        ‖(p.2 : Euc 2) - (swarmContractionOffset true).1‖ ≤ η ∨
        ‖(p.2 : Euc 2) - (swarmContractionOffset false).1‖ ≤ η}) ∪
      C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1) := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rintro _ ⟨⟨x, v⟩, -, rfl⟩
  by_cases hx : |x.1 2| ≤ 1 / 2
  · right
    obtain ⟨hmem, hEq⟩ := hNeck_bounds x v (hx.trans (by norm_num))
    exact ⟨swarmBlendNeckShifted η (x.1, v.1), hmem, hEq.symm⟩
  · left
    push Not at hx
    dsimp only
    rw [hExt_cap x v hx.le]
    have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp x.2
      have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    let u_val : Euc 2 := -(2 / Real.sqrt 3) • swarmXY x.1
    have hu_le : ‖u_val‖ ≤ 1 := by
      have hsq : ‖u_val‖ ^ 2 = (4 / 3 : ℝ) * (1 - x.1 2 ^ 2) := by
        dsimp only [u_val]
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos),
          div_pow, h3sq, norm_swarmXY_sq]
        nlinarith [hxsq]
      have h2 : 1 / 4 < x.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
      nlinarith [norm_nonneg u_val]
    let w_val : Euc 2 := WithLp.toLp 2 ![8 * swarmThetaShort (x.1 2) + η * swarmLambda (x.1 2) * v.1 0, η * v.1 1]
    have hclamp : swarmClamp2D v.1 = v.1 := swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp v.2)
    have hv_le : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hdist : ‖w_val - (swarmContractionOffset true).1‖ ≤ η ∨ ‖w_val - (swarmContractionOffset false).1‖ ≤ η := by
      rcases lt_abs.mp hx with hpos | hneg
      · left
        have hsub : w_val - (swarmContractionOffset true).1 = WithLp.toLp 2 ![-(η * v.1 0), η * v.1 1] := by
          ext i; fin_cases i
          · change 8 * swarmThetaShort (x.1 2) + η * swarmLambda (x.1 2) * v.1 0 - (1 / 2 : ℝ) = -(η * v.1 0)
            rw [swarmThetaShort_eq_pos (by linarith), swarmLambda_eq_neg_one_of_ge_half (by linarith)]; ring
          · change η * v.1 1 - 0 = η * v.1 1; ring
        rw [hsub]
        have hsq : ‖(WithLp.toLp 2 ![-(η * v.1 0), η * v.1 1] : Euc 2)‖ ^ 2 = η ^ 2 * ‖v.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have hvsq : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v.1]
        have hsq_le : ‖(WithLp.toLp 2 ![-(η * v.1 0), η * v.1 1] : Euc 2)‖ ^ 2 ≤ η ^ 2 := by
          rw [hsq]; nlinarith [sq_nonneg η]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-(η * v.1 0), η * v.1 1] : Euc 2)]
      · right
        have hsub : w_val - (swarmContractionOffset false).1 = WithLp.toLp 2 ![η * v.1 0, η * v.1 1] := by
          ext i; fin_cases i
          · change 8 * swarmThetaShort (x.1 2) + η * swarmLambda (x.1 2) * v.1 0 - (-(1 / 2 : ℝ)) = η * v.1 0
            rw [swarmThetaShort_eq_neg (by linarith), swarmLambda_eq_pos_one_of_le_neg_half (by linarith)]; ring
          · change η * v.1 1 - 0 = η * v.1 1; ring
        rw [hsub]
        have hsq : ‖(WithLp.toLp 2 ![η * v.1 0, η * v.1 1] : Euc 2)‖ ^ 2 = η ^ 2 * ‖v.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have hvsq : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v.1]
        have hsq_le : ‖(WithLp.toLp 2 ![η * v.1 0, η * v.1 1] : Euc 2)‖ ^ 2 ≤ η ^ 2 := by
          rw [hsq]; nlinarith [sq_nonneg η]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![η * v.1 0, η * v.1 1] : Euc 2)]
    have hw_le : ‖w_val‖ ≤ 1 := by
      rcases hdist with hd | hd
      · calc ‖w_val‖ ≤ ‖w_val - (swarmContractionOffset true).1‖ + ‖(swarmContractionOffset true).1‖ := by
              simpa [sub_add_cancel] using norm_add_le (w_val - (swarmContractionOffset true).1) (swarmContractionOffset true).1
          _ ≤ η + 1 / 2 := by
            have h1 : ‖(swarmContractionOffset true).1‖ = 1 / 2 := by
              have hsq : ‖(swarmContractionOffset true).1‖ ^ 2 = 1 / 4 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [swarmContractionOffset]
              nlinarith [norm_nonneg (swarmContractionOffset true).1]
            linarith
          _ ≤ 1 := by linarith
      · calc ‖w_val‖ ≤ ‖w_val - (swarmContractionOffset false).1‖ + ‖(swarmContractionOffset false).1‖ := by
              simpa [sub_add_cancel] using norm_add_le (w_val - (swarmContractionOffset false).1) (swarmContractionOffset false).1
          _ ≤ η + 1 / 2 := by
            have h1 : ‖(swarmContractionOffset false).1‖ = 1 / 2 := by
              have hsq : ‖(swarmContractionOffset false).1‖ ^ 2 = 1 / 4 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [swarmContractionOffset]
              nlinarith [norm_nonneg (swarmContractionOffset false).1]
            linarith
          _ ≤ 1 := by linarith
    let q : StandardHandle := (⟨u_val, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨w_val, mem_closedBall_zero_iff.mpr hw_le⟩)
    refine ⟨q, hdist, ?_⟩
    rw [← hMB_ext_eq q]
    congr 1
    change handleToEuc4 q = swarmCapArg η (x.1, v.1)
    unfold handleToEuc4 swarmCapArg
    rw [hclamp]

private lemma smoothChart4D_scaledEmbed_bij
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {w₀ : Euc4} (hw₀ : w₀ ∈ Metric.ball (0 : Euc4) 4) :
    ContDiffAt ℝ ∞ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀ ∧
    Function.Bijective (fderiv ℝ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀) := by
  let hO := OpenChart4D_A4.ofSmoothChart4D C hR
  have hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀) :=
    hO.regular w₀ hw₀
  have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.scaledEmbed w₀) ∘ C.scaledEmbed) w₀ :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp w₀
      (hO.smooth_on.contMDiffAt (hO.isOpen_dom.mem_nhds hw₀)))
  exact ⟨hcd, hbij⟩

private lemma bij_fderiv_of_open_eventuallyEq_comp
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F_open : Euc 3 × Euc 2 → M) (e : Euc4 → M) (h_open : Euc 3 × Euc 2 → Euc4)
    (g : Euc4 → Euc 3 × Euc 2) (z₀ : Euc4) (y₀ : Euc 3 × Euc 2) (w₀ : Euc4) (p₀ : M)
    (hg0 : g z₀ = y₀) (hh0 : h_open y₀ = w₀) (hp0 : p₀ = e w₀)
    (hev_open : F_open =ᶠ[𝓝 y₀] e ∘ h_open)
    (htend : Filter.Tendsto g (𝓝 z₀) (𝓝 y₀))
    (he_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (e w₀) ∘ e) w₀)
    (he_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (e w₀) ∘ e) w₀))
    (hh_cd : ContDiffAt ℝ ∞ h_open y₀)
    (hg_cd : ContDiffAt ℝ ∞ g z₀)
    (hfn_bij : Function.Bijective (fderiv ℝ (fun z => h_open (g z)) z₀)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 p₀ ∘ fun z => F_open (g z)) z₀) := by
  subst hp0
  have hev : (fun z => F_open (g z)) =ᶠ[𝓝 z₀] e ∘ (fun z => h_open (g z)) :=
    hev_open.comp_tendsto htend
  have hfn0 : h_open (g z₀) = w₀ := by rw [hg0, hh0]
  have hfn_cd : ContDiffAt ℝ ∞ (fun z => h_open (g z)) z₀ := by
    have hh' : ContDiffAt ℝ ∞ h_open (g z₀) := by rw [hg0]; exact hh_cd
    exact hh'.comp z₀ hg_cd
  rw [(hev.fun_comp (chartAt Euc4 (e w₀))).fderiv_eq,
    show chartAt Euc4 (e w₀) ∘ e ∘ (fun z => h_open (g z)) =
      (chartAt Euc4 (e w₀) ∘ e) ∘ (fun z => h_open (g z)) from rfl,
    fderiv_comp z₀ (by rw [hfn0]; exact he_cd.differentiableAt (by simp))
      (hfn_cd.differentiableAt (by simp)), hfn0]
  exact he_bij.comp hfn_bij

private lemma swarmLiftContractionExt_eventuallyEq_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (M_B_ext : Euc4 → M) {η : ℝ}
    {qv₀ : Euc 3 × Euc 2}
    (hxy : 58 / 100 < ‖swarmXY qv₀.1‖)
    (hmem : swarmBlendNeckShifted η qv₀ ∈ Metric.ball (0 : Euc4) 2) :
    swarmLiftContractionExt C M_B_ext η =ᶠ[𝓝 qv₀] C.scaledEmbed ∘ swarmBlendNeckShifted η := by
  have h1 : IsOpen {qv : Euc 3 × Euc 2 | 58 / 100 < ‖swarmXY qv.1‖} :=
    isOpen_lt continuous_const (contDiff_swarmXY.continuous.comp continuous_fst).norm
  have h2 : IsOpen ((swarmBlendNeckShifted η) ⁻¹' Metric.ball (0 : Euc4) 2) :=
    Metric.isOpen_ball.preimage (contDiff_swarmBlendNeckShifted η).continuous
  filter_upwards [(h1.inter h2).mem_nhds ⟨hxy, hmem⟩] with qv ⟨hq1, hq2⟩
  have hq1' : 58 / 100 < ‖swarmXY qv.1‖ := hq1
  change (if ‖swarmXY qv.1‖ ≤ 58 / 100 then M_B_ext (swarmCapArg η qv)
    else C.scaledEmbed (a4BallClamp (swarmBlendNeckShifted η qv))) = C.scaledEmbed (swarmBlendNeckShifted η qv)
  simp only [not_le.mpr hq1', ↓reduceIte]
  rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hq2)]

private lemma swarmXY_gt_58_of_abs_le {x : SphereS2} (hx : |x.1 2| ≤ 5 / 8) :
    58 / 100 < ‖swarmXY x.1‖ := by
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have h2' : x.1 2 ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
  have hsq : ‖swarmXY x.1‖ ^ 2 = 1 - x.1 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
  nlinarith [norm_nonneg (swarmXY x.1)]

private lemma sphereLocalParam4D_pair_props (x : SphereS2) (v : ClosedD2) :
    (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).2) = (x.1, v.1) ∧
    ContDiffAt ℝ ∞ (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) ∧
    Filter.Tendsto (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      (𝓝 (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) (𝓝 (x.1, v.1)) := by
  have hg_cd : ContDiff ℝ ∞ (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) :=
    ((contDiff_sphereLocalParam4D_swarm x).comp (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
      (contDiff_snd.comp euc4ToEuc2Prod_contDiff)
  have hg0 : (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).2) = (x.1, v.1) := by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  refine ⟨hg0, hg_cd.contDiffAt, ?_⟩
  rw [← hg0]; exact hg_cd.continuous.continuousAt

private lemma swarmLiftContractionExt_bij_neck
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B_ext : Euc4 → M) {η : ℝ} (hηpos : 0 < η)
    (x : SphereS2) (v : ClosedD2) (hx : |x.1 2| ≤ 5 / 8)
    (hdet : 0 < (swarmNeckMat η (x.1 2) (v.1 0) (v.1 1)).det)
    (hR1lo : 3 / 4 < swarmR1 (x.1 2) + (1 - Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64)
    (hR1hi : swarmR1 (x.1 2) + (1 - Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64 < 5 / 4)
    (hR2lo : 3 / 4 < swarmR2 (x.1 2) * ((1 - (Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64) / (63 / 64)) -
      η / 8 * swarmMu (x.1 2) * v.1 0)
    (hR2hi : swarmR2 (x.1 2) * ((1 - (Real.cos (η * v.1 1 / 8) - Real.sin (η * v.1 1 / 8)) / 64) / (63 / 64)) -
      η / 8 * swarmMu (x.1 2) * v.1 0 < 5 / 4) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (swarmLiftContractionExt C M_B_ext η (x.1, v.1)) ∘
      fun z : Euc4 => swarmLiftContractionExt C M_B_ext η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  obtain ⟨hmem, hEq⟩ := swarmLiftContractionExt_neck_bounds C M_B_ext x v hx hR1lo hR1hi hR2lo hR2hi
  obtain ⟨he_C_cd, he_C_bij⟩ := smoothChart4D_scaledEmbed_bij C hR (Metric.ball_subset_ball (by norm_num) hmem.1)
  obtain ⟨hg0, hg_cd, htend⟩ := sphereLocalParam4D_pair_props x v
  exact bij_fderiv_of_open_eventuallyEq_comp
    (swarmLiftContractionExt C M_B_ext η) C.scaledEmbed (swarmBlendNeckShifted η)
    (fun z : Euc4 => (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
    (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) (x.1, v.1) (swarmBlendNeckShifted η (x.1, v.1))
    (swarmLiftContractionExt C M_B_ext η (x.1, v.1))
    hg0 rfl hEq
    (swarmLiftContractionExt_eventuallyEq_open C M_B_ext (swarmXY_gt_58_of_abs_le hx) hmem.1)
    htend he_C_cd he_C_bij (contDiff_swarmBlendNeckShifted η).contDiffAt hg_cd
    (swarmBlendNeckShifted_bij_on_neck hηpos hx hdet hR1lo hR1hi hR2lo hR2hi)

private lemma swarmLiftContractionExt_locInj_neck
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (extM : Euc 3 × Euc 2 → M)
    (hExt_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM)
    (x : SphereS2) (v : ClosedD2)
    (hbij_at : Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (x.1, v.1)) ∘
      fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    ∃ U ∈ 𝓝 (x, v), Set.InjOn (fun q : SphereS2 × ClosedD2 => extM (q.1.1, q.2.1)) U := by
  let locF : Euc4 → M := fun z => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hloc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ locF :=
    hExt_sm.comp (((contDiff_sphereLocalParam4D_swarm x).comp
      (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
      (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).contMDiff
  have hloc_at : locF (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)) = extM (x.1, v.1) := by
    dsimp only [locF]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  have hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (locF (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) ∘ locF)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
    rw [hloc_at]; exact hbij_at
  obtain ⟨W, hW_open, hzW, _, hWinj⟩ :=
    exists_open_nhds_injOn_of_bij_fderiv_4d isOpen_univ hloc_sm.contMDiffOn (Set.mem_univ _) hbij
  by_cases hx2 : 0 ≤ x.1 2
  · have hopen_h : IsOpen {y : SphereS2 | -(3 / 4 : ℝ) < y.1 2} :=
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
    let toZ : SphereS2 × ClosedD2 → Euc4 := fun q =>
      euc2ProdToEuc4 (WithLp.toLp 2 ![q.1.1 0 / (1 + q.1.1 2), q.1.1 1 / (1 + q.1.1 2)], q.2.1)
    have hcont_toZ : ContinuousOn toZ ({y : SphereS2 | -(3 / 4 : ℝ) < y.1 2} ×ˢ Set.univ) := by
      refine euc2ProdToEuc4_contDiff_local.continuous.comp_continuousOn (ContinuousOn.prodMk ?_
        (continuous_subtype_val.comp continuous_snd).continuousOn)
      have hd : ContinuousOn (fun q : SphereS2 × ClosedD2 => 1 + q.1.1 2)
          ({y : SphereS2 | -(3 / 4 : ℝ) < y.1 2} ×ˢ Set.univ) :=
        continuousOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn
      have hne : ∀ q ∈ ({y : SphereS2 | -(3 / 4 : ℝ) < y.1 2} ×ˢ (Set.univ : Set ClosedD2)), 1 + q.1.1 2 ≠ 0 :=
        fun q hq => by have : -(3 / 4 : ℝ) < q.1.1 2 := hq.1; linarith
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn).div hd hne
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn).div hd hne
    let U := ({y : SphereS2 | -(3 / 4 : ℝ) < y.1 2} ×ˢ (Set.univ : Set ClosedD2)) ∩ toZ ⁻¹' W
    have hU_open : IsOpen U := hcont_toZ.isOpen_inter_preimage (hopen_h.prod isOpen_univ) hW_open
    have hxv_U : (x, v) ∈ U := ⟨⟨show -(3 / 4 : ℝ) < x.1 2 by linarith, trivial⟩,
      by simpa [toZ, sphereLocalCoord4D, hx2] using hzW⟩
    refine ⟨U, hU_open.mem_nhds hxv_U, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have hloc_q (q : SphereS2 × ClosedD2) (hq : q ∈ U) : locF (toZ q) = extM (q.1.1, q.2.1) := by
      dsimp only [locF, toZ]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hp : sphereLocalParam4D x (WithLp.toLp 2 ![q.1.1 0 / (1 + q.1.1 2), q.1.1 1 / (1 + q.1.1 2)]) = q.1.1 := by
        unfold sphereLocalParam4D; simp only [hx2, ↓reduceIte]
        exact sphereS2HemispherePlus_uPlus (by have : -(3 / 4 : ℝ) < q.1.1 2 := hq.1.1; linarith)
      rw [hp]
    have hzEq : toZ q₁ = toZ q₂ := hWinj hq₁.2 hq₂.2 ((hloc_q q₁ hq₁).trans (hEq.trans (hloc_q q₂ hq₂).symm))
    have hvEq : q₁.2 = q₂.2 := Subtype.ext (by
      have h := congrArg (fun z => (euc4ToEuc2Prod z).2) hzEq
      simpa [toZ, euc4ToEuc2Prod_euc2ProdToEuc4] using h)
    have huEq : (WithLp.toLp 2 ![q₁.1.1 0 / (1 + q₁.1.1 2), q₁.1.1 1 / (1 + q₁.1.1 2)] : Euc 2) =
        WithLp.toLp 2 ![q₂.1.1 0 / (1 + q₂.1.1 2), q₂.1.1 1 / (1 + q₂.1.1 2)] := by
      have h := congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
      simpa [toZ, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hxEq : q₁.1 = q₂.1 := Subtype.ext (by
      have h1 := sphereS2HemispherePlus_uPlus (y := q₁.1) (by have : -(3 / 4 : ℝ) < q₁.1.1 2 := hq₁.1.1; linarith)
      have h2 := sphereS2HemispherePlus_uPlus (y := q₂.1) (by have : -(3 / 4 : ℝ) < q₂.1.1 2 := hq₂.1.1; linarith)
      exact h1.symm.trans ((congrArg sphereS2HemispherePlus huEq).trans h2))
    exact Prod.ext hxEq hvEq
  · have hopen_h : IsOpen {y : SphereS2 | y.1 2 < (3 / 4 : ℝ)} :=
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
    let toZ : SphereS2 × ClosedD2 → Euc4 := fun q =>
      euc2ProdToEuc4 (WithLp.toLp 2 ![q.1.1 0 / (1 - q.1.1 2), -(q.1.1 1 / (1 - q.1.1 2))], q.2.1)
    have hcont_toZ : ContinuousOn toZ ({y : SphereS2 | y.1 2 < (3 / 4 : ℝ)} ×ˢ Set.univ) := by
      refine euc2ProdToEuc4_contDiff_local.continuous.comp_continuousOn (ContinuousOn.prodMk ?_
        (continuous_subtype_val.comp continuous_snd).continuousOn)
      have hd : ContinuousOn (fun q : SphereS2 × ClosedD2 => 1 - q.1.1 2)
          ({y : SphereS2 | y.1 2 < (3 / 4 : ℝ)} ×ˢ Set.univ) :=
        continuousOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn
      have hne : ∀ q ∈ ({y : SphereS2 | y.1 2 < (3 / 4 : ℝ)} ×ˢ (Set.univ : Set ClosedD2)), 1 - q.1.1 2 ≠ 0 :=
        fun q hq => by have : q.1.1 2 < (3 / 4 : ℝ) := hq.1; linarith
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn).div hd hne
      · exact ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
          (continuous_subtype_val.comp continuous_fst)).continuousOn).div hd hne).neg
    let U := ({y : SphereS2 | y.1 2 < (3 / 4 : ℝ)} ×ˢ (Set.univ : Set ClosedD2)) ∩ toZ ⁻¹' W
    have hU_open : IsOpen U := hcont_toZ.isOpen_inter_preimage (hopen_h.prod isOpen_univ) hW_open
    have hxv_U : (x, v) ∈ U := ⟨⟨show x.1 2 < 3 / 4 by linarith, trivial⟩,
      by simpa [toZ, sphereLocalCoord4D, hx2] using hzW⟩
    refine ⟨U, hU_open.mem_nhds hxv_U, fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have hloc_q (q : SphereS2 × ClosedD2) (hq : q ∈ U) : locF (toZ q) = extM (q.1.1, q.2.1) := by
      dsimp only [locF, toZ]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hp : sphereLocalParam4D x (WithLp.toLp 2 ![q.1.1 0 / (1 - q.1.1 2), -(q.1.1 1 / (1 - q.1.1 2))]) = q.1.1 := by
        unfold sphereLocalParam4D; simp only [hx2, ↓reduceIte]
        exact sphereS2HemisphereMinusOriented_uMinus (by have : q.1.1 2 < (3 / 4 : ℝ) := hq.1.1; linarith)
      rw [hp]
    have hzEq : toZ q₁ = toZ q₂ := hWinj hq₁.2 hq₂.2 ((hloc_q q₁ hq₁).trans (hEq.trans (hloc_q q₂ hq₂).symm))
    have hvEq : q₁.2 = q₂.2 := Subtype.ext (by
      have h := congrArg (fun z => (euc4ToEuc2Prod z).2) hzEq
      simpa [toZ, euc4ToEuc2Prod_euc2ProdToEuc4] using h)
    have huEq : (WithLp.toLp 2 ![q₁.1.1 0 / (1 - q₁.1.1 2), -(q₁.1.1 1 / (1 - q₁.1.1 2))] : Euc 2) =
        WithLp.toLp 2 ![q₂.1.1 0 / (1 - q₂.1.1 2), -(q₂.1.1 1 / (1 - q₂.1.1 2))] := by
      have h := congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
      simpa [toZ, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hxEq : q₁.1 = q₂.1 := Subtype.ext (by
      have h1 := sphereS2HemisphereMinusOriented_uMinus (y := q₁.1) (by have : q₁.1.1 2 < (3 / 4 : ℝ) := hq₁.1.1; linarith)
      have h2 := sphereS2HemisphereMinusOriented_uMinus (y := q₂.1) (by have : q₂.1.1 2 < (3 / 4 : ℝ) := hq₂.1.1; linarith)
      exact h1.symm.trans ((congrArg sphereS2HemisphereMinusOriented huEq).trans h2))
    exact Prod.ext hxEq hvEq

private lemma swarmLiftContractionExt_locInj_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (extM : Euc 3 × Euc 2 → M) (M_B_ext : Euc4 → M) (M_B_framing : StandardHandle → M)
    (hMB_ext_eq : ∀ q : StandardHandle, M_B_ext (handleToEuc4 q) = M_B_framing q)
    (hMB_locInj : ∀ q : StandardHandle, ∃ V ∈ 𝓝 q, Set.InjOn M_B_framing V)
    {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1 / 8)
    (hExt_cap : ∀ (x : SphereS2) (v : ClosedD2), 1 / 2 ≤ |x.1 2| →
      extM (x.1, v.1) = M_B_ext (swarmCapArg η (x.1, v.1)))
    (x : SphereS2) (v : ClosedD2) (hx : 5 / 8 ≤ |x.1 2|) :
    ∃ U ∈ 𝓝 (x, v), Set.InjOn (fun q : SphereS2 × ClosedD2 => extM (q.1.1, q.2.1)) U := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let sgn : ℝ := if 0 < x.1 2 then 1 else -1
  have hopen_cap : IsOpen {y : SphereS2 | 1 / 2 < sgn * y.1 2} :=
    isOpen_lt continuous_const (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val))
  have hx_in : x ∈ {y : SphereS2 | 1 / 2 < sgn * y.1 2} := by
    change 1 / 2 < sgn * x.1 2
    rcases le_abs.mp hx with hpos | hneg
    · dsimp only [sgn]; simp only [show 0 < x.1 2 by linarith, ↓reduceIte, one_mul]; linarith
    · dsimp only [sgn]; simp only [show ¬(0 < x.1 2) by linarith, ↓reduceIte, neg_one_mul]; linarith
  have htoH_mem : ∀ (q : SphereS2 × ClosedD2), 1 / 2 < sgn * q.1.1 2 →
      ‖-(2 / Real.sqrt 3) • swarmXY q.1.1‖ ≤ 1 ∧
      ‖(WithLp.toLp 2 ![sgn * (1 / 2) - sgn * η * q.2.1 0, η * q.2.1 1] : Euc 2)‖ ≤ 1 := by
    intro q hq
    have hqabs : 1 / 2 < |q.1.1 2| := by
      dsimp only [sgn] at hq; split_ifs at hq
      · rw [one_mul] at hq; rw [abs_of_pos (by linarith)]; exact hq
      · rw [neg_one_mul] at hq; rw [abs_of_neg (by linarith)]; linarith
    have hqsq : q.1.1 0 ^ 2 + q.1.1 1 ^ 2 + q.1.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp q.1.2
      have hn : ‖q.1.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    constructor
    · have hsq : ‖-(2 / Real.sqrt 3) • swarmXY q.1.1‖ ^ 2 = (4 / 3 : ℝ) * (1 - q.1.1 2 ^ 2) := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos),
          div_pow, h3sq, norm_swarmXY_sq]; nlinarith [hqsq]
      have h2 : 1 / 4 < q.1.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q.1.1 2)]
      nlinarith [norm_nonneg (-(2 / Real.sqrt 3) • swarmXY q.1.1)]
    · have hv0 : |q.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 0).trans (mem_closedBall_zero_iff.mp q.2.2)
      have hv1 : |q.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.2.1 1).trans (mem_closedBall_zero_iff.mp q.2.2)
      have hsgn_abs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hw0 : |sgn * (1 / 2) - sgn * η * q.2.1 0| ≤ 3 / 4 := by
        have h1 : |sgn * (1 / 2)| = 1 / 2 := by rw [abs_mul, hsgn_abs, one_mul]; norm_num
        have h2 : |sgn * η * q.2.1 0| ≤ 1 / 8 := by
          rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hηpos]; nlinarith
        exact (abs_sub _ _).trans (by linarith)
      have hw1 : |η * q.2.1 1| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos hηpos]; nlinarith
      have hsq : ‖(WithLp.toLp 2 ![sgn * (1 / 2) - sgn * η * q.2.1 0, η * q.2.1 1] : Euc 2)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h0s : (sgn * (1 / 2) - sgn * η * q.2.1 0) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (sgn * (1 / 2) - sgn * η * q.2.1 0)]
        have h1s : (η * q.2.1 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (η * q.2.1 1)]
        linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![sgn * (1 / 2) - sgn * η * q.2.1 0, η * q.2.1 1] : Euc 2)]
  let toH : {y : SphereS2 // 1 / 2 < sgn * y.1 2} × ClosedD2 → StandardHandle := fun q =>
    (⟨-(2 / Real.sqrt 3) • swarmXY q.1.1.1, mem_closedBall_zero_iff.mpr (htoH_mem (q.1.1, q.2) q.1.2).1⟩,
     ⟨WithLp.toLp 2 ![sgn * (1 / 2) - sgn * η * q.2.1 0, η * q.2.1 1],
      mem_closedBall_zero_iff.mpr (htoH_mem (q.1.1, q.2) q.1.2).2⟩)
  have htoH_cont : Continuous toH := by
    have hq1_cont : Continuous (fun q : {y : SphereS2 // 1 / 2 < sgn * y.1 2} × ClosedD2 => q.1.1.1) :=
      continuous_subtype_val.comp ((continuous_subtype_val (p := fun y : SphereS2 => 1 / 2 < sgn * y.1 2)).comp continuous_fst)
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact (continuous_const (y := -(2 / Real.sqrt 3 : ℝ))).smul (contDiff_swarmXY.continuous.comp hq1_cont)
    · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.sub (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))
      · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd))
  obtain ⟨V, hV_nhds, hV_inj⟩ := hMB_locInj (toH (⟨x, hx_in⟩, v))
  obtain ⟨V', hV'sub, hV'open, hV'mem⟩ := _root_.mem_nhds_iff.mp hV_nhds
  let Wsub : Set ({y : SphereS2 // 1 / 2 < sgn * y.1 2} × ClosedD2) := toH ⁻¹' V'
  have hWsub_open : IsOpen Wsub := hV'open.preimage htoH_cont
  let U : Set (SphereS2 × ClosedD2) := {q | ∃ hq : 1 / 2 < sgn * q.1.1 2, (⟨q.1, hq⟩, q.2) ∈ Wsub}
  have hU_open : IsOpen U := by
    let e_emb : {y : SphereS2 // 1 / 2 < sgn * y.1 2} × ClosedD2 → SphereS2 × ClosedD2 := fun q => (q.1.1, q.2)
    have he_open : IsOpenMap e_emb := (hopen_cap.isOpenMap_subtype_val).prodMap IsOpenMap.id
    have hEqU : U = e_emb '' Wsub := by
      ext ⟨y, w⟩; constructor
      · rintro ⟨hy, hmem⟩; exact ⟨(⟨y, hy⟩, w), hmem, rfl⟩
      · rintro ⟨⟨⟨y', hy'⟩, w'⟩, hmem, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨hy', hmem⟩
    rw [hEqU]; exact he_open _ hWsub_open
  refine ⟨U, hU_open.mem_nhds ⟨hx_in, hV'mem⟩, fun q₁ ⟨hq1, hm1⟩ q₂ ⟨hq2, hm2⟩ hEq => ?_⟩
  have hMB_eq (q : SphereS2 × ClosedD2) (hq : 1 / 2 < sgn * q.1.1 2) :
      extM (q.1.1, q.2.1) = M_B_framing (toH (⟨q.1, hq⟩, q.2)) := by
    have hqabs : 1 / 2 < |q.1.1 2| := by
      dsimp only [sgn] at hq; split_ifs at hq
      · rw [one_mul] at hq; rw [abs_of_pos (by linarith)]; exact hq
      · rw [neg_one_mul] at hq; rw [abs_of_neg (by linarith)]; linarith
    rw [hExt_cap q.1 q.2 hqabs.le, ← hMB_ext_eq]
    congr 1
    dsimp only [swarmCapArg, handleToEuc4, toH]
    rw [swarmClamp2D_eq_self (mem_closedBall_zero_iff.mp q.2.2)]
    congr 1; exact Prod.ext rfl (by
      ext i; fin_cases i
      · dsimp only [sgn] at hq ⊢; split_ifs at hq ⊢
        · rw [one_mul] at hq; rw [swarmThetaShort_eq_pos (by linarith), swarmLambda_eq_neg_one_of_ge_half (by linarith)]; ring
        · rw [neg_one_mul] at hq; rw [swarmThetaShort_eq_neg (by linarith), swarmLambda_eq_pos_one_of_le_neg_half (by linarith)]; ring
      · rfl)
  have hH_eq : toH (⟨q₁.1, hq1⟩, q₁.2) = toH (⟨q₂.1, hq2⟩, q₂.2) :=
    hV_inj (hV'sub hm1) (hV'sub hm2) ((hMB_eq q₁ hq1).symm.trans (hEq.trans (hMB_eq q₂ hq2)))
  have hu_eq := congrArg (fun p : StandardHandle => p.1.1) hH_eq
  have hw_eq := congrArg (fun p : StandardHandle => p.2.1) hH_eq
  have hxy_eq : swarmXY q₁.1.1 = swarmXY q₂.1.1 :=
    smul_right_injective Euc2 (by have := div_pos (by norm_num : (0 : ℝ) < 2) h3pos; linarith) hu_eq
  have h0 : q₁.1.1 0 = q₂.1.1 0 := congrArg (fun u : Euc 2 => u 0) hxy_eq
  have h1 : q₁.1.1 1 = q₂.1.1 1 := congrArg (fun u : Euc 2 => u 1) hxy_eq
  have h2 : q₁.1.1 2 = q₂.1.1 2 := by
    have hsq (q : SphereS2) : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp q.2
      have hn : ‖q.1‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hsq1 := hsq q₁.1; have hsq2 := hsq q₂.1
    rw [h0, h1] at hsq1
    have hsq_eq : q₁.1.1 2 ^ 2 = q₂.1.1 2 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | hneg
    · exact heq
    · exfalso; dsimp only [sgn] at hq1 hq2; split_ifs at hq1 hq2 <;> linarith
  have hv0 : q₁.2.1 0 = q₂.2.1 0 := by
    have h := congrArg (fun u : Euc 2 => u 0) hw_eq
    change sgn * (1 / 2) - sgn * η * q₁.2.1 0 = sgn * (1 / 2) - sgn * η * q₂.2.1 0 at h
    have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hmul : sgn * η * q₁.2.1 0 = sgn * η * q₂.2.1 0 := by linarith
    exact mul_left_cancel₀ (mul_ne_zero hsgn_ne hηpos.ne') hmul
  have hv1 : q₁.2.1 1 = q₂.2.1 1 := by
    have h := congrArg (fun u : Euc 2 => u 1) hw_eq
    change η * q₁.2.1 1 = η * q₂.2.1 1 at h
    exact mul_left_cancel₀ hηpos.ne' h
  exact Prod.ext (Subtype.ext (by ext i; fin_cases i <;> assumption))
    (Subtype.ext (by ext i; fin_cases i <;> assumption))

private lemma swarmLiftContractionExt_hit_transverse
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (M_B_ext : Euc4 → M) {η : ℝ}
    (hHit_eq : swarmLiftContractionExt C M_B_ext η (swarmContractionHitPole.1, 0) =
      C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)))
    {α : Euc 2 → M} {x₀ : Euc 2}
    (htr : IsManifoldTransverseAt 4 α (fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x₀ 0) :
    IsManifoldTransverseAt 4 α
      (fun v : Euc 2 => swarmLiftContractionExt C M_B_ext η (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) x₀ 0 := by
  let β : Euc 2 → Euc4 := fun u =>
    swarmBlendNeckShifted η (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u), 0)
  let γ : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
  intro hEq_hit
  have hβ0 : β 0 = DiffTop.cliffordParam 1 (0, 0) := by
    dsimp only [β]; rw [sphereReflectTo_hitPole_zero]; exact swarmBlendNeckShifted_hitPole η
  have hEq_at0 : swarmLiftContractionExt C M_B_ext η (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus 0), 0) =
      C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) := by
    rw [sphereReflectTo_hitPole_zero]; exact hHit_eq
  have hα_eq : α x₀ = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) := hEq_hit.trans hEq_at0
  have hspan_cl := htr hα_eq
  let e := chartAt Euc4 (α x₀)
  have hsp_cont : Continuous (fun u : Euc 2 => sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u)) :=
    (contDiff_sphereReflectTo _).continuous.comp contDiff_sphereS2HemispherePlus.continuous
  have h1 : IsOpen {u : Euc 2 | 58 / 100 < ‖swarmXY (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u))‖} :=
    isOpen_lt continuous_const (contDiff_swarmXY.continuous.comp hsp_cont).norm
  have h2 : Continuous β := (contDiff_swarmBlendNeckShifted η).continuous.comp (hsp_cont.prodMk continuous_const)
  have hopen : IsOpen {u : Euc 2 | 58 / 100 < ‖swarmXY (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u))‖ ∧
      β u ∈ Metric.ball (0 : Euc4) 2} :=
    h1.inter (Metric.isOpen_ball.preimage h2)
  have h0_in : (0 : Euc 2) ∈ {u : Euc 2 | 58 / 100 < ‖swarmXY (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u))‖ ∧
      β u ∈ Metric.ball (0 : Euc4) 2} := by
    refine ⟨?_, ?_⟩
    · rw [sphereReflectTo_hitPole_zero]
      have hsq : ‖swarmXY swarmContractionHitPole.1‖ ^ 2 = 1 := by
        rw [norm_swarmXY_sq]; change Real.cos swarmZeroAngle ^ 2 + Real.sin swarmZeroAngle ^ 2 = 1
        exact Real.cos_sq_add_sin_sq _
      nlinarith [norm_nonneg (swarmXY swarmContractionHitPole.1)]
    · rw [hβ0, mem_ball_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hev : (fun u : Euc 2 => swarmLiftContractionExt C M_B_ext η (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u), 0)) =ᶠ[𝓝 (0 : Euc 2)]
      C.scaledEmbed ∘ β := by
    filter_upwards [hopen.mem_nhds h0_in] with u ⟨hu1, hu2⟩
    dsimp only [swarmLiftContractionExt, Function.comp_apply]
    simp only [show ¬(‖swarmXY (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus u))‖ ≤ 58 / 100) by linarith, ↓reduceIte]
    rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hu2)]
  have he_cd : ContDiffAt ℝ ∞ (e ∘ C.scaledEmbed) (DiffTop.cliffordParam 1 (0, 0)) := by
    have hmem4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 4 := by
      rw [mem_ball_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [DiffTop.cliffordParam]; norm_num
      nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hC_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) :=
      ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on).contMDiffAt (Metric.isOpen_ball.mem_nhds hmem4)
    have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (hα_eq ▸ mem_chart_source Euc4 (α x₀))
    exact contMDiffAt_iff_contDiffAt.mp (he_sm.comp _ hC_sm)
  have hβ_diff : DifferentiableAt ℝ β 0 :=
    ((contDiff_swarmBlendNeckShifted η).comp
      (((contDiff_sphereReflectTo _).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const)).differentiable
      (by simp) 0
  have hγ_diff : DifferentiableAt ℝ γ 0 := by
    have hEq : γ = fun u : Euc 2 => WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] := by
      funext u; ext i; fin_cases i <;> simp [γ, DiffTop.cliffordParam]
    rw [hEq]
    have hcd : ContDiff ℝ ∞ (fun u : Euc 2 => (WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] : Euc4)) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      fin_cases i; exact Real.contDiff_cos.comp h0; exact Real.contDiff_sin.comp h0
      exact Real.contDiff_cos.comp h1; exact Real.contDiff_sin.comp h1
    exact hcd.differentiable (by simp) 0
  have hrange_eq : LinearMap.range (fderiv ℝ (e ∘ fun v : Euc 2 =>
        swarmLiftContractionExt C M_B_ext η (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => C.scaledEmbed (γ u)) 0).toLinearMap := by
    rw [(hev.fun_comp e).fderiv_eq,
      show e ∘ C.scaledEmbed ∘ β = (e ∘ C.scaledEmbed) ∘ β from rfl,
      show e ∘ (fun u => C.scaledEmbed (γ u)) = (e ∘ C.scaledEmbed) ∘ γ from rfl,
      fderiv_comp (f := β) 0 (hβ0.symm ▸ he_cd.differentiableAt (by simp)) hβ_diff,
      fderiv_comp (f := γ) 0 (he_cd.differentiableAt (by simp)) hγ_diff, hβ0]
    change LinearMap.range ((fderiv ℝ (e ∘ C.scaledEmbed) (DiffTop.cliffordParam 1 (0, 0))).toLinearMap.comp
        (fderiv ℝ β 0).toLinearMap) =
      LinearMap.range ((fderiv ℝ (e ∘ C.scaledEmbed) (DiffTop.cliffordParam 1 (0, 0))).toLinearMap.comp
        (fderiv ℝ γ 0).toLinearMap)
    rw [LinearMap.range_comp, LinearMap.range_comp, swarmBlendNeckShifted_tangent_range_eq_cliffordParam η]
  change LinearMap.range (fderiv ℝ (e ∘ α) x₀).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ fun v : Euc 2 =>
      swarmLiftContractionExt C M_B_ext η (sphereReflectTo swarmContractionHitPole (sphereS2HemispherePlus v), 0)) 0).toLinearMap = ⊤
  rw [hrange_eq]; exact hspan_cl

private lemma swarmLiftContractionExt_regular_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K)
    (M_B_ext : Euc4 → M) (M_B_framing : StandardHandle → M)
    (hMB_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ M_B_ext)
    (hMB_ext_eq : ∀ q : StandardHandle, M_B_ext (handleToEuc4 q) = M_B_framing q)
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B_framing p = C.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (M_B_ext (handleToEuc4 p)) ∘ M_B_ext) (handleToEuc4 p)))
    {η : ℝ} (hηpos : 0 < η) (hηle : η ≤ 1 / 8)
    (hExt_cap : ∀ (x : SphereS2) (v : ClosedD2), 1 / 2 ≤ |x.1 2| →
      swarmLiftContractionExt C M_B_ext η (x.1, v.1) = M_B_ext (swarmCapArg η (x.1, v.1)))
    (x : SphereS2) (v : ClosedD2) (hx : 5 / 8 < |x.1 2|) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (swarmLiftContractionExt C M_B_ext η (x.1, v.1)) ∘
      fun z : Euc4 => swarmLiftContractionExt C M_B_ext η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hq_z0 : sphereLocalParam4D x (euc4ToEuc2Prod z₀).1 = x.1 := by
    dsimp only [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_sphereLocalCoord4D]
  have hv_z0 : (euc4ToEuc2Prod z₀).2 = v.1 := by dsimp [z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hopen2 : IsOpen {z : Euc4 | 1 / 2 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| ∧
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
    have hq_cont : Continuous (fun z : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod z).1 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((contDiff_sphereLocalParam4D_swarm x).continuous.comp (continuous_fst.comp euc4ToEuc2Prod_contDiff.continuous)))
    exact (isOpen_lt continuous_const hq_cont.abs).inter
      (isOpen_lt ((continuous_snd.comp euc4ToEuc2Prod_contDiff.continuous).norm.pow 2) continuous_const)
  have hz0_in2 : z₀ ∈ {z : Euc4 | 1 / 2 < |sphereLocalParam4D x (euc4ToEuc2Prod z).1 2| ∧
      ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 2} := by
    refine ⟨by rw [hq_z0]; linarith, ?_⟩
    rw [hv_z0]; have hv := mem_closedBall_zero_iff.mp v.2; nlinarith [norm_nonneg v.1]
  have hev : (fun z : Euc4 => swarmLiftContractionExt C M_B_ext η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =ᶠ[𝓝 z₀]
      M_B_ext ∘ fun z : Euc4 => swarmCapArg η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
    filter_upwards [hopen2.mem_nhds hz0_in2] with z ⟨hz1, _⟩
    set q := sphereLocalParam4D x (euc4ToEuc2Prod z).1
    have hq_mem : q ∈ SphereS2 := sphereLocalParam4D_mem_sphere x _
    change swarmLiftContractionExt C M_B_ext η (q, (euc4ToEuc2Prod z).2) = M_B_ext (swarmCapArg η (q, (euc4ToEuc2Prod z).2))
    dsimp only [swarmLiftContractionExt]
    split_ifs with hle
    · rfl
    · push Not at hle
      have hqsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
        have h := mem_sphere_zero_iff_norm.mp hq_mem
        have hn : ‖q‖ ^ 2 = 1 := by rw [h, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      let u_val : Euc 2 := -(2 / Real.sqrt 3) • swarmXY q
      have hu_sq : ‖u_val‖ ^ 2 = (4 / 3 : ℝ) * (1 - q 2 ^ 2) := by
        dsimp only [u_val]
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos),
          div_pow, h3sq, norm_swarmXY_sq]; nlinarith [hqsq]
      have hq2sq : 1 / 4 < q 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 2)]
      have hu_le : ‖u_val‖ ≤ 1 := by nlinarith [norm_nonneg u_val]
      have hu_ge : 1 / 2 ≤ ‖u_val‖ := by
        have hxy_sq : ‖swarmXY q‖ ^ 2 = 1 - q 2 ^ 2 := by rw [norm_swarmXY_sq]; linarith
        nlinarith [norm_nonneg u_val]
      let w_val : Euc 2 := WithLp.toLp 2 ![8 * swarmThetaShort (q 2) +
          η * swarmLambda (q 2) * (swarmClamp2D (euc4ToEuc2Prod z).2) 0,
        η * (swarmClamp2D (euc4ToEuc2Prod z).2) 1]
      have hw_le : ‖w_val‖ ≤ 1 := swarmCapArg_w_norm_le_one hηpos hηle (q 2) (euc4ToEuc2Prod z).2
      let pH : StandardHandle := (⟨u_val, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨w_val, mem_closedBall_zero_iff.mpr hw_le⟩)
      have hpEq : swarmCapArg η (q, (euc4ToEuc2Prod z).2) = handleToEuc4 pH := rfl
      rw [swarmBlendNeckShifted_eq_meridianB_of_abs_ge_half η (q, (euc4ToEuc2Prod z).2) hz1.le, hpEq]
      change C.scaledEmbed (a4BallClamp (swarmModelMeridianB.framing pH)) = M_B_ext (handleToEuc4 pH)
      rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall (swarmModelMeridianB_framing_subset_ball2 ⟨pH, rfl⟩)),
        hMB_ext_eq pH, ← hMB_collar pH hu_ge]
  have hx12 : 1 / 2 < |x.1 2| := by linarith
  have hxsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.2
    have hn : ‖x.1‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  let u_val : Euc 2 := -(2 / Real.sqrt 3) • swarmXY x.1
  have hu_le : ‖u_val‖ ≤ 1 := by
    have hsq : ‖u_val‖ ^ 2 = (4 / 3 : ℝ) * (1 - x.1 2 ^ 2) := by
      dsimp only [u_val]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) h3pos),
        div_pow, h3sq, norm_swarmXY_sq]; nlinarith [hxsq]
    have h2 : 1 / 4 < x.1 2 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.1 2)]
    nlinarith [norm_nonneg u_val]
  let w_val : Euc 2 := WithLp.toLp 2 ![8 * swarmThetaShort (x.1 2) +
      η * swarmLambda (x.1 2) * (swarmClamp2D v.1) 0, η * (swarmClamp2D v.1) 1]
  have hw_le : ‖w_val‖ ≤ 1 := swarmCapArg_w_norm_le_one hηpos hηle (x.1 2) v.1
  let pH : StandardHandle := (⟨u_val, mem_closedBall_zero_iff.mpr hu_le⟩, ⟨w_val, mem_closedBall_zero_iff.mpr hw_le⟩)
  have hpEq : swarmCapArg η (x.1, v.1) = handleToEuc4 pH := rfl
  have hcap_z0 : swarmCapArg η (sphereLocalParam4D x (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) =
      handleToEuc4 pH := by rw [hq_z0, hv_z0, hpEq]
  rw [hExt_cap x v hx12.le, hpEq, (hev.fun_comp (chartAt Euc4 (M_B_ext (handleToEuc4 pH)))).fderiv_eq]
  have hFcap_cd : ContDiffAt ℝ ∞
      (fun z : Euc4 => swarmCapArg η (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) z₀ :=
    ((contDiff_swarmCapArg η).comp (((contDiff_sphereLocalParam4D_swarm x).comp
      (contDiff_fst.comp euc4ToEuc2Prod_contDiff)).prodMk
      (contDiff_snd.comp euc4ToEuc2Prod_contDiff))).contDiffAt
  have he_MB_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (M_B_ext (handleToEuc4 pH)) ∘ M_B_ext) (handleToEuc4 pH) :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp _ hMB_sm.contMDiffAt)
  rw [show chartAt Euc4 (M_B_ext (handleToEuc4 pH)) ∘ M_B_ext ∘ _ =
      (chartAt Euc4 (M_B_ext (handleToEuc4 pH)) ∘ M_B_ext) ∘ _ from rfl,
    fderiv_comp z₀ (hcap_z0.symm ▸ he_MB_cd.differentiableAt (by simp)) (hFcap_cd.differentiableAt (by simp)),
    hcap_z0]
  exact (hMB_bij pH).comp (swarmCapArg_bij_on_cap hηpos hx12)

/-- **Universal Smooth Long-Neck Symmetric Contraction Sphere Builder**:
Given ANY `C : SmoothChart4D M K` (`4 * C.scale < C.radius`), `L := swarmLiftCliffordModel C ...`,
and ANY `M_B : CInfFramedDisc` agreeing with `C.scaledEmbed ∘ swarmModelMeridianB` on `{1/2 ≤ ‖u‖ ≤ 1}`,
constructs `SwarmLiftedContraction` with ZERO `sorry` and standard axioms only! -/
theorem exists_swarmLiftContraction
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K Obs : Set M} (C : SmoothChart4D M K)
    (hR : 4 * C.scale < C.radius) (hKObs : K ⊆ Obs)
    (hObsBody : Disjoint (C.scaledEmbed '' swarmModelStage.toThickened.thickening) Obs)
    (hObsPunc : Disjoint (C.scaledEmbed '' Set.range swarmModelPuncture.framing) Obs)
    (M_B : CInfFramedDisc (preparedWeakenBoundary
      ((swarmLiftCliffordModel C hR hKObs hObsBody hObsPunc).model.toThickened.basisB
        ((0 : Fin 1).cast (swarmLiftCliffordModel C hR hKObs hObsBody hObsPunc).genus_one.symm)) hKObs))
    (hMB_collar : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (swarmModelMeridianB.framing p)) :
    Nonempty (SwarmLiftedContraction C hKObs
      (swarmLiftCliffordModel C hR hKObs hObsBody hObsPunc) M_B) := by
  classical
  obtain ⟨η₀, hη₀pos, hη₀le, hη_props⟩ := exists_swarmNeck_eta
  let η : ℝ := η₀ / 2
  have hηpos : 0 < η := half_pos hη₀pos
  have hηlt : η < η₀ := half_lt_self hη₀pos
  have hηle : η ≤ 1 / 8 := hηlt.le.trans hη₀le
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let extM := swarmLiftContractionExt C M_B.extMap η
  have hExt_sm : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM :=
    swarmLiftContractionExt_contMDiff C hR M_B.extMap M_B.framing M_B.contMDiff_extMap
      M_B.extMap_eq hMB_collar hηpos hηle
  have hExt_cap : ∀ (x : SphereS2) (v : ClosedD2), 1 / 2 ≤ |x.1 2| →
      extM (x.1, v.1) = M_B.extMap (swarmCapArg η (x.1, v.1)) :=
    swarmLiftContractionExt_eq_cap C M_B.extMap M_B.framing M_B.extMap_eq hMB_collar hηpos hηle
  have hNeck_bounds : ∀ (x : SphereS2) (v : ClosedD2), |x.1 2| ≤ 5 / 8 →
      swarmBlendNeckShifted η (x.1, v.1) ∈ Metric.ball (0 : Euc4) 2 ∩ DiffTop.cliffordTubularNhd 1 ∧
      extM (x.1, v.1) = C.scaledEmbed (swarmBlendNeckShifted η (x.1, v.1)) := fun x v hx => by
    obtain ⟨_, hR1lo, hR1hi, hR2lo, hR2hi⟩ := hη_props η ⟨hηpos, hηlt⟩ (x.1 2) (abs_le.mp hx) v
    exact swarmLiftContractionExt_neck_bounds C M_B.extMap x v hx hR1lo hR1hi hR2lo hR2hi
  have hFraming_sub :=
    swarmLiftContractionExt_framing_subset C M_B.extMap M_B.framing M_B.extMap_eq hηpos hηle hExt_cap hNeck_bounds
  have hDisj_K : Disjoint (Set.range fun p : SphereS2 × ClosedD2 => extM (p.1.1, p.2.1)) K := by
    rw [← Set.image_univ]
    refine (Disjoint.union_left (M_B.disjoint_K.mono_left (Set.image_subset_range _ _)) ?_).mono_left hFraming_sub
    exact C.disjoint_K.mono_left ((Set.image_mono (Set.inter_subset_left.trans
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4))))).trans
      (C.scaledEmbed_subset_imgBall hR.le))
  have hBij_neck : ∀ (x : SphereS2) (v : ClosedD2), |x.1 2| ≤ 5 / 8 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extM (x.1, v.1)) ∘
        fun z : Euc4 => extM (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := fun x v hx => by
    obtain ⟨hdet, hR1lo, hR1hi, hR2lo, hR2hi⟩ := hη_props η ⟨hηpos, hηlt⟩ (x.1 2) (abs_le.mp hx) v
    exact swarmLiftContractionExt_bij_neck C hR M_B.extMap hηpos x v hx hdet hR1lo hR1hi hR2lo hR2hi
  have hLocInj : ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : SphereS2 × ClosedD2 => extM (q.1.1, q.2.1)) U := fun ⟨x, v⟩ => by
    by_cases hx : |x.1 2| < 5 / 8
    · exact swarmLiftContractionExt_locInj_neck extM hExt_sm x v (hBij_neck x v hx.le)
    · push Not at hx
      exact swarmLiftContractionExt_locInj_cap extM M_B.extMap M_B.framing M_B.extMap_eq
        M_B.locally_injective hηpos hηle hExt_cap x v hx
  have hHit_eq : extM (swarmContractionHitPole.1, 0) = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) := by
    have h := (hNeck_bounds swarmContractionHitPole ⟨0, mem_closedBall_self zero_le_one⟩
      (by simp [swarmContractionHitPole]; norm_num)).2
    exact h.trans (congrArg C.scaledEmbed (swarmBlendNeckShifted_hitPole η))
  let S_con : CInfFramedSphere M K := {
    framing := ⟨fun p => extM (p.1.1, p.2.1), hExt_sm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
    disjoint_K := hDisj_K
    locally_injective := hLocInj
    extMap := extM
    contMDiff_extMap := hExt_sm
    extMap_eq := fun _ _ => rfl }
  refine ⟨{
    η := η
    η_pos := hηpos
    η_le := hηle
    sphere := S_con
    cap_agrees := fun s u => by
      have hz : 1 / 2 ≤ |(swarmContractionCapParam s u).1 2| := by
        cases s
        · have h := swarmContractionCapParam_z_false u
          rw [abs_of_neg (by linarith)]; linarith
        · have h := swarmContractionCapParam_z_true u
          rw [abs_of_pos (by linarith)]; exact h
      change extM ((swarmContractionCapParam s u).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = _
      rw [hExt_cap _ _ hz, ← M_B.extMap_eq]
      congr 1
      dsimp only [swarmCapArg, handleToEuc4]
      rw [swarmClamp2D_eq_self (by simp)]
      congr 1
      refine Prod.ext ?_ ?_
      · ext i; fin_cases i
        · change -(2 / Real.sqrt 3) * (-(Real.sqrt 3 / 2) * (u : Euc 2) 0) = (u : Euc 2) 0
          field_simp [h3pos.ne']
        · change -(2 / Real.sqrt 3) * (-(Real.sqrt 3 / 2) * (u : Euc 2) 1) = (u : Euc 2) 1
          field_simp [h3pos.ne']
      · ext i; fin_cases i
        · cases s
          · have h := swarmContractionCapParam_z_false u
            simp only [WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero,
              swarmContractionOffset, Bool.false_eq_true, ↓reduceIte]
            rw [swarmThetaShort_eq_neg (by linarith)]; norm_num
          · have h := swarmContractionCapParam_z_true u
            simp only [WithLp.ofLp_toLp, PiLp.zero_apply, mul_zero, add_zero,
              swarmContractionOffset, ↓reduceIte]
            rw [swarmThetaShort_eq_pos (by linarith)]; norm_num
        · simp [swarmContractionOffset]
    neck_in_body := by
      rintro _ ⟨x, hx, rfl⟩
      change extM (x.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) ∈
        (C.scaledEmbed '' swarmModelStage.toThickened.thickening) ∪
          Set.range (C.scaledEmbed ∘ swarmModelPuncture.framing)
      rw [(hNeck_bounds x ⟨0, mem_closedBall_self zero_le_one⟩ (hx.trans (by norm_num))).2, Set.range_comp]
      rcases swarmBlendNeckShifted_core_mem_body_or_puncture η hx with hB | hP
      · left; exact ⟨swarmBlendNeckShifted η (x.1, 0), hB, rfl⟩
      · right; exact ⟨swarmBlendNeckShifted η (x.1, 0), hP, rfl⟩
    framing_subset := by rw [← Set.image_univ]; exact hFraming_sub
    hit_eq := hHit_eq
    neck_inter_whitney := fun u hu => by
      change extM (u.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) ∈ _ ↔ _
      rw [(hNeck_bounds u ⟨0, mem_closedBall_self zero_le_one⟩ (hu.trans (by norm_num))).2]
      have hInj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR.le
      have h4 : swarmBlendNeckShifted η (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)
          (Metric.ball_subset_closedBall (hNeck_bounds u ⟨0, mem_closedBall_self zero_le_one⟩ (hu.trans (by norm_num))).1.1)
      constructor
      · rintro ⟨w, ⟨hwQ, hw4⟩, hEq⟩
        have hEq' : swarmBlendNeckShifted η (u.1, 0) = w := hInj4 h4 hw4 hEq.symm
        exact (swarmBlendNeckShifted_inter_whitneyQuarter_iff η hu).mp (hEq'.symm ▸ hwQ)
      · rintro rfl
        exact ⟨DiffTop.cliffordParam 1 (0, 0),
          ⟨⟨by simp [DiffTop.cliffordParam], by simp [DiffTop.cliffordParam],
              by simp [DiffTop.cliffordParam], by simp [DiffTop.cliffordParam]⟩,
           by rw [← swarmBlendNeckShifted_hitPole η]; exact h4⟩,
          congrArg C.scaledEmbed (swarmBlendNeckShifted_hitPole η).symm⟩
    hit_transverse_of_clifford := fun _ htr =>
      swarmLiftContractionExt_hit_transverse C hR M_B.extMap hHit_eq htr
    regular_of_MB_regular := fun hMB_bij x v => by
      by_cases hx : |x.1 2| ≤ 5 / 8
      · exact hBij_neck x v hx
      · push Not at hx
        exact swarmLiftContractionExt_regular_cap C M_B.extMap M_B.framing M_B.contMDiff_extMap
          M_B.extMap_eq hMB_collar hMB_bij hηpos hηle hExt_cap x v hx }⟩

end SwarmContractionModel

#print axioms swarmContractionOffset_ne
#print axioms swarmContractionCapParam_embedding
#print axioms swarmContractionCapParam_disjoint
#print axioms swarmContraction_param_cover
#print axioms swarmContractionNeck_annulus
#print axioms swarmBlendNeckShifted_core_mem_body_or_puncture
#print axioms swarmBlendNeckShifted_hitPole
#print axioms swarmBlendNeckShifted_inter_whitneyQuarter_iff
#print axioms swarmBlendNeckShifted_tangent_range_eq_cliffordParam
#print axioms exists_swarmLiftContraction

end Poincare4DModern.Core
