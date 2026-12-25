import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerTrajectories5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 (Part E) — Pure 2-Handle & Pure 3-Handle Smooth Morse Layer Packages

Given `D : AdaptedMorse2StripData5D`, `O : ObstacleAvoidingFlow5D D`, and
`T : Morse2TrajectoriesData5D hF_sm hreg_b D O` on a smooth metrizable second-countable 5-manifold
`X` over a Morse strip `[a, b]` (`a < v < b`), this module constructs:

1. **Part 1 — Pure 2-Handle Strip Package (`Morse2LayerPackage5D`,
   `exists_lower2HandleLayer_of_morse2Trajectories_5d`)**:
   Using the exact radial-stretch + flared-seam handle chart on `ModelH2 = D² × D³`:
   - `cSeam r = if r ≤ 1/2 then r else 3 * r - 1` (`[0, 1] ≃ [0, 2]`),
   - `aMax c` preserving exact Morse flowlines `‖u‖² ‖v'‖² = ε² r² (r² + 1)` for `r ∈ [1/2, 1]`
     (which by AM–GM satisfy `‖(u, v')‖² ≥ (√5/2) ε > ε/4`, completely avoiding `clObsSet D`!),
   constructs a genuine `Lower2HandleCobordism5D {x : X // a ≤ F x ∧ F x ≤ b} M_a M_b (CritInStrip5D F a b)`
   whose attaching maps, belt maps, radius-2 belt tubes `loTube`, smooth annular belt spheres
   `beltAnn`, and exterior flow `loFlow` agree **identically** with `T`, together with ALL six
   lower intersection axioms of `Regular23HandleCobordism5D` and uniform 3-slab `r_sm`-trapping
   bounds on `collarLo` and `H2 p`!

2. **Part 2 — Pure 3-Handle Strip Package (`Morse3LayerPackage5D`,
   `exists_upper3HandleLayer_of_morse3Strip_5d`)**:
   By exact `(-F, -X_vf, fun k => slabCut (k + 1), fun k => δ_wall (k + 1))` duality plus
   `modelH2EquivModelH3 : ModelH2 ≃ₜ ModelH3`, constructs a genuine
   `Upper3HandleCobordism5D {x : X // a ≤ F x ∧ F x ≤ b} M_a M_b (CritInStrip5D F a b)`
   with radius-2 attaching tubes `hiTube`, smooth annular attaching spheres `attAnn` (bijective
   `fderiv`), upper belt maps `hiBelt3`, exterior flow `hiFlow`, ALL six upper intersection
   axioms of `Regular23HandleCobordism5D`, and uniform 3-slab `r_sm`-trapping bounds!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1A — Exact Radial-Stretch & Flared-Seam Model Geometry -/

section HandleModelGeometry5D

/-- Piecewise-linear seam height parameter mapping `r ∈ [0, 1]` bijectively onto `c ∈ [0, 2]`. -/
def cSeam (r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then r else 3 * r - 1

/-- Exact inverse of `cSeam` mapping `c ∈ [0, 2]` bijectively onto `r ∈ [0, 1]`. -/
def rOfC (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then c else (c + 1) / 3

lemma cSeam_continuous : Continuous cSeam :=
  continuous_if_le continuous_id continuous_const continuousOn_id
    ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
    (fun r hr => by linarith)

lemma rOfC_continuous : Continuous rOfC :=
  continuous_if_le continuous_id continuous_const continuousOn_id
    ((continuousOn_id.add continuousOn_const).div_const (3 : ℝ))
    (fun c hc => by linarith)

lemma rOfC_cSeam (r : ℝ) : rOfC (cSeam r) = r := by
  unfold cSeam rOfC
  split_ifs with h1 h2 h2 <;> linarith

lemma cSeam_rOfC (c : ℝ) : cSeam (rOfC c) = c := by
  unfold cSeam rOfC
  split_ifs with h1 h2 h2 <;> linarith

lemma cSeam_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ cSeam r := by
  unfold cSeam; split_ifs <;> linarith

lemma cSeam_le_two {r : ℝ} (hr : r ≤ 1) : cSeam r ≤ 2 := by
  unfold cSeam; split_ifs <;> linarith

lemma rOfC_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ rOfC c := by
  unfold rOfC; split_ifs <;> linarith

lemma rOfC_le_one {c : ℝ} (hc : c ≤ 2) : rOfC c ≤ 1 := by
  unfold rOfC; split_ifs <;> linarith

lemma cSeam_one : cSeam 1 = 2 := by unfold cSeam; norm_num

/-- Radial stretch on `Euc 3` mapping `unitDisk 3` homeomorphically onto `closedBall 0 2`,
equal to `id` on `closedBall 0 (1/2)` and `2 • Y` on `unitSphere 3`. -/
def radialStretch3 (Y : Euc 3) : Euc 3 :=
  if ‖Y‖ ≤ 1 / 2 then Y else ((3 * ‖Y‖ - 1) / ‖Y‖) • Y

/-- Exact inverse radial unstretch on `Euc 3`. -/
def radialUnstretch3 (Y' : Euc 3) : Euc 3 :=
  if ‖Y'‖ ≤ 1 / 2 then Y' else (((‖Y'‖ + 1) / 3) / ‖Y'‖) • Y'

lemma norm_radialStretch3 (Y : Euc 3) : ‖radialStretch3 Y‖ = cSeam ‖Y‖ := by
  unfold radialStretch3 cSeam
  split_ifs with h
  · rfl
  · push Not at h
    have hpos : 0 < ‖Y‖ := by linarith
    have hnum : 0 ≤ 3 * ‖Y‖ - 1 := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum hpos.le),
      div_mul_cancel₀ _ hpos.ne']

lemma norm_radialUnstretch3 (Y' : Euc 3) : ‖radialUnstretch3 Y'‖ = rOfC ‖Y'‖ := by
  unfold radialUnstretch3 rOfC
  split_ifs with h
  · rfl
  · push Not at h
    have hpos : 0 < ‖Y'‖ := by linarith
    have hnum : 0 ≤ (‖Y'‖ + 1) / 3 := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum hpos.le),
      div_mul_cancel₀ _ hpos.ne']

lemma radialStretch3_eq_two_smul {Y : Euc 3} (hY : ‖Y‖ = 1) :
    radialStretch3 Y = (2 : ℝ) • Y := by
  unfold radialStretch3
  rw [hY, if_neg (by norm_num)]
  norm_num

lemma radialUnstretch3_radialStretch3 (Y : Euc 3) : radialUnstretch3 (radialStretch3 Y) = Y := by
  have hnorm : ‖radialStretch3 Y‖ = cSeam ‖Y‖ := norm_radialStretch3 Y
  unfold radialUnstretch3
  rw [hnorm]
  by_cases h : ‖Y‖ ≤ 1 / 2
  · have hc : cSeam ‖Y‖ ≤ 1 / 2 := by unfold cSeam; rw [if_pos h]; exact h
    rw [if_pos hc]; unfold radialStretch3; rw [if_pos h]
  · push Not at h
    have hc : ¬ cSeam ‖Y‖ ≤ 1 / 2 := by unfold cSeam; rw [if_neg (not_le.mpr h)]; linarith
    rw [if_neg hc]
    unfold radialStretch3; rw [if_neg (not_le.mpr h)]
    have hc_eq : cSeam ‖Y‖ = 3 * ‖Y‖ - 1 := by unfold cSeam; rw [if_neg (not_le.mpr h)]
    rw [hc_eq, smul_smul]
    have h1 : 3 * ‖Y‖ - 1 ≠ 0 := by linarith
    have h2 : ‖Y‖ ≠ 0 := by linarith
    have hfac : ((3 * ‖Y‖ - 1 + 1) / 3 / (3 * ‖Y‖ - 1)) * ((3 * ‖Y‖ - 1) / ‖Y‖) = 1 := by
      field_simp [h1, h2]; ring
    rw [hfac, one_smul]

lemma radialStretch3_radialUnstretch3 (Y' : Euc 3) : radialStretch3 (radialUnstretch3 Y') = Y' := by
  have hnorm : ‖radialUnstretch3 Y'‖ = rOfC ‖Y'‖ := norm_radialUnstretch3 Y'
  unfold radialStretch3
  rw [hnorm]
  by_cases h : ‖Y'‖ ≤ 1 / 2
  · have hr : rOfC ‖Y'‖ ≤ 1 / 2 := by unfold rOfC; rw [if_pos h]; exact h
    rw [if_pos hr]; unfold radialUnstretch3; rw [if_pos h]
  · push Not at h
    have hr : ¬ rOfC ‖Y'‖ ≤ 1 / 2 := by unfold rOfC; rw [if_neg (not_le.mpr h)]; linarith
    rw [if_neg hr]
    unfold radialUnstretch3; rw [if_neg (not_le.mpr h)]
    have hr_eq : rOfC ‖Y'‖ = (‖Y'‖ + 1) / 3 := by unfold rOfC; rw [if_neg (not_le.mpr h)]
    rw [hr_eq, smul_smul]
    have h1 : ‖Y'‖ + 1 ≠ 0 := by linarith
    have h2 : ‖Y'‖ ≠ 0 := by linarith
    have hfac : ((3 * ((‖Y'‖ + 1) / 3) - 1) / ((‖Y'‖ + 1) / 3)) * (((‖Y'‖ + 1) / 3) / ‖Y'‖) = 1 := by
      field_simp [h1, h2]; ring
    rw [hfac, one_smul]

lemma continuous_radialStretch3 : Continuous radialStretch3 := by
  rw [continuous_iff_continuousAt]
  intro Y₀
  by_cases hlt : ‖Y₀‖ < 1 / 2
  · have hev : radialStretch3 =ᶠ[𝓝 Y₀] id := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with Y hY
      unfold radialStretch3; rw [if_pos hY.le]; rfl
    exact continuousAt_id.congr hev.symm
  · have hpos_nhds : {Y : Euc 3 | (1 / 4 : ℝ) < ‖Y‖} ∈ 𝓝 Y₀ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (show (1 / 4 : ℝ) < ‖Y₀‖ by linarith [not_lt.mp hlt])
    let g : Euc 3 → Euc 3 := fun Y => (max (1 : ℝ) ((3 * ‖Y‖ - 1) / max (1 / 4 : ℝ) ‖Y‖)) • Y
    have hg_cont : Continuous g := by
      have hfac : Continuous (fun Y : Euc 3 => max (1 : ℝ) ((3 * ‖Y‖ - 1) / max (1 / 4 : ℝ) ‖Y‖)) :=
        continuous_const.max (((continuous_const.mul continuous_norm).sub continuous_const).div
          (continuous_const.max continuous_norm) (fun Y => by
            have : (1 / 4 : ℝ) ≤ max (1 / 4 : ℝ) ‖Y‖ := le_max_left _ _
            exact ne_of_gt (by linarith)))
      exact hfac.smul continuous_id
    have hev : radialStretch3 =ᶠ[𝓝 Y₀] g := by
      filter_upwards [hpos_nhds] with Y hY
      have hm : max (1 / 4 : ℝ) ‖Y‖ = ‖Y‖ := max_eq_right (le_of_lt hY)
      have hYpos : 0 < ‖Y‖ := by linarith [Set.mem_setOf_eq.mp hY]
      unfold radialStretch3 g
      rw [hm]
      by_cases hle : ‖Y‖ ≤ 1 / 2
      · rw [if_pos hle, max_eq_left, one_smul]
        rw [div_le_one hYpos]; linarith
      · rw [if_neg hle, max_eq_right]
        rw [le_div_iff₀ hYpos]; linarith
    exact hg_cont.continuousAt.congr hev.symm

lemma continuous_radialUnstretch3 : Continuous radialUnstretch3 := by
  rw [continuous_iff_continuousAt]
  intro Y₀
  by_cases hlt : ‖Y₀‖ < 1 / 2
  · have hev : radialUnstretch3 =ᶠ[𝓝 Y₀] id := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with Y hY
      unfold radialUnstretch3; rw [if_pos hY.le]; rfl
    exact continuousAt_id.congr hev.symm
  · have hpos_nhds : {Y : Euc 3 | (1 / 4 : ℝ) < ‖Y‖} ∈ 𝓝 Y₀ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (show (1 / 4 : ℝ) < ‖Y₀‖ by linarith [not_lt.mp hlt])
    let g : Euc 3 → Euc 3 := fun Y => (min (1 : ℝ) (((‖Y‖ + 1) / 3) / max (1 / 4 : ℝ) ‖Y‖)) • Y
    have hg_cont : Continuous g := by
      have hfac : Continuous (fun Y : Euc 3 => min (1 : ℝ) (((‖Y‖ + 1) / 3) / max (1 / 4 : ℝ) ‖Y‖)) :=
        continuous_const.min (((continuous_norm.add continuous_const).div_const (3 : ℝ)).div
          (continuous_const.max continuous_norm) (fun Y => by
            have : (1 / 4 : ℝ) ≤ max (1 / 4 : ℝ) ‖Y‖ := le_max_left _ _
            exact ne_of_gt (by linarith)))
      exact hfac.smul continuous_id
    have hev : radialUnstretch3 =ᶠ[𝓝 Y₀] g := by
      filter_upwards [hpos_nhds] with Y hY
      have hm : max (1 / 4 : ℝ) ‖Y‖ = ‖Y‖ := max_eq_right (le_of_lt hY)
      have hYpos : 0 < ‖Y‖ := by linarith [Set.mem_setOf_eq.mp hY]
      unfold radialUnstretch3 g
      rw [hm]
      by_cases hle : ‖Y‖ ≤ 1 / 2
      · rw [if_pos hle, min_eq_left, one_smul]
        rw [le_div_iff₀ hYpos]; linarith
      · rw [if_neg hle, min_eq_right]
        rw [div_le_one hYpos]; linarith
    exact hg_cont.continuousAt.congr hev.symm

/-- Exact maximum `‖X'‖`-radius `aMax c ∈ (0, 1]` of the handle body `H2 p` at slice radius
`c = ‖Y'‖ ∈ [0, 2]`. -/
def aMax (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then 1
  else if c ≤ 1 then
    (((c + 1) / 3) / c) * Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / (c ^ 2 + 1))
  else
    ((c + 1) / 3) * Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / 2)

lemma aMax_of_le_half {c : ℝ} (hc : c ≤ 1 / 2) : aMax c = 1 := by
  unfold aMax; rw [if_pos hc]

lemma aMax_two : aMax 2 = 1 := by
  unfold aMax
  rw [if_neg (by norm_num), if_neg (by norm_num)]
  norm_num

lemma aMax_pos {c : ℝ} (hc : 0 ≤ c) : 0 < aMax c := by
  unfold aMax
  split_ifs with h1 h2
  · exact one_pos
  · push Not at h1
    exact mul_pos (div_pos (by linarith) (by linarith)) (Real.sqrt_pos.mpr (by positivity))
  · push Not at h1 h2
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))

lemma aMax_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) : aMax c ≤ 1 := by
  unfold aMax
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    have hr_le : (c + 1) / 3 ≤ c := by linarith
    have hr_pos : 0 < (c + 1) / 3 := by linarith
    have hf1 : (c + 1) / 3 / c ≤ 1 := (div_le_one (by linarith)).mpr hr_le
    have hf2 : Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / (c ^ 2 + 1)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by positivity)]
      nlinarith
    nlinarith [div_nonneg hr_pos.le (by linarith : (0 : ℝ) ≤ c),
      Real.sqrt_nonneg ((((c + 1) / 3) ^ 2 + 1) / (c ^ 2 + 1))]
  · push Not at h1 h2
    have hr_le : (c + 1) / 3 ≤ 1 := by linarith
    have hr_pos : 0 < (c + 1) / 3 := by linarith
    have hf2 : Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / 2) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by norm_num)]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((((c + 1) / 3) ^ 2 + 1) / 2)]

lemma continuous_aMax : Continuous aMax := by
  have hlo_cont : Continuous (fun c : ℝ => (((c + 1) / 3) / max (1 / 4 : ℝ) c) *
      Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / (c ^ 2 + 1))) := by
    refine (((continuous_id.add continuous_const).div_const (3 : ℝ)).div
      (continuous_const.max continuous_id) (fun c : ℝ => by
        change max (1 / 4 : ℝ) c ≠ 0
        have : (1 / 4 : ℝ) ≤ max (1 / 4 : ℝ) c := le_max_left _ _
        exact ne_of_gt (by linarith))).mul ?_
    exact Real.continuous_sqrt.comp
      (((((continuous_id.add continuous_const).div_const (3 : ℝ)).pow 2).add continuous_const).div
        ((continuous_id.pow 2).add continuous_const) (fun c : ℝ => by positivity))
  have hhi : Continuous (fun c : ℝ => ((c + 1) / 3) * Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / 2)) :=
    ((continuous_id.add continuous_const).div_const (3 : ℝ)).mul
      (Real.continuous_sqrt.comp (((((continuous_id.add continuous_const).div_const (3 : ℝ)).pow 2).add
        continuous_const).div_const (2 : ℝ)))
  let g2 : ℝ → ℝ := fun c =>
    if c ≤ 1 then (((c + 1) / 3) / max (1 / 4 : ℝ) c) *
        Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / (c ^ 2 + 1))
    else ((c + 1) / 3) * Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / 2)
  have hg2_cont : Continuous g2 := by
    refine continuous_if_le continuous_id continuous_const hlo_cont.continuousOn hhi.continuousOn (fun c hc => ?_)
    rw [hc, max_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 1)]; norm_num
  have hEq : aMax = fun c => if c ≤ 1 / 2 then 1 else g2 c := by
    funext c; unfold aMax g2
    by_cases h1 : c ≤ 1 / 2
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      push Not at h1
      by_cases h2 : c ≤ 1
      · rw [if_pos h2, if_pos h2, max_eq_right (by linarith)]
      · rw [if_neg h2, if_neg h2]
  rw [hEq]
  refine continuous_if_le continuous_id continuous_const continuousOn_const hg2_cont.continuousOn (fun c hc => ?_)
  dsimp only [g2]
  rw [hc, if_pos (by norm_num : (1 / 2 : ℝ) ≤ 1), max_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
  norm_num

lemma aMax_sq_mid {c : ℝ} (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 1) :
    (aMax c) ^ 2 * c ^ 2 * (c ^ 2 + 1) = ((c + 1) / 3) ^ 2 * (((c + 1) / 3) ^ 2 + 1) := by
  by_cases hhalf : c = 1 / 2
  · subst hhalf; rw [aMax_of_le_half le_rfl]; norm_num
  · have hgt : 1 / 2 < c := lt_of_le_of_ne hc1 (Ne.symm hhalf)
    have hval : aMax c = (((c + 1) / 3) / c) * Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / (c ^ 2 + 1)) := by
      unfold aMax; rw [if_neg (not_le.mpr hgt), if_pos hc2]
    rw [hval, mul_pow, Real.sq_sqrt (by positivity)]
    have hc0 : c ≠ 0 := by linarith
    have hc2p : c ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hc0, hc2p]

lemma aMax_sq_hi {c : ℝ} (hc1 : 1 ≤ c) :
    2 * (aMax c) ^ 2 = ((c + 1) / 3) ^ 2 * (((c + 1) / 3) ^ 2 + 1) := by
  by_cases hone : c = 1
  · subst hone
    have hval : aMax 1 = ((1 + 1) / 3 / 1) * Real.sqrt ((((1 + 1) / 3) ^ 2 + 1) / (1 ^ 2 + 1)) := by
      unfold aMax; rw [if_neg (by norm_num), if_pos le_rfl]
    rw [hval, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  · have hgt : 1 < c := lt_of_le_of_ne hc1 (Ne.symm hone)
    have hval : aMax c = ((c + 1) / 3) * Real.sqrt ((((c + 1) / 3) ^ 2 + 1) / 2) := by
      unfold aMax; rw [if_neg (by linarith), if_neg (not_le.mpr hgt)]
    rw [hval, mul_pow, Real.sq_sqrt (by positivity)]
    ring

/-- The monotone bijection `ρ(r) = r * √((r² + 1) / 2)` sending `r ∈ [0, 1]` onto `[0, 1]`. -/
def rhoBelt (r : ℝ) : ℝ :=
  r * Real.sqrt ((r ^ 2 + 1) / 2)

lemma rhoBelt_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ rhoBelt r :=
  mul_nonneg hr (Real.sqrt_nonneg _)

lemma rhoBelt_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : rhoBelt r ≤ 1 := by
  unfold rhoBelt
  have hs : Real.sqrt ((r ^ 2 + 1) / 2) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one (by norm_num)]; nlinarith
  nlinarith [Real.sqrt_nonneg ((r ^ 2 + 1) / 2)]

lemma two_mul_rhoBelt_sq (r : ℝ) : 2 * rhoBelt r ^ 2 = r ^ 2 * (r ^ 2 + 1) := by
  unfold rhoBelt
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

lemma rhoBelt_eq_aMax {r : ℝ} (hr : 2 / 3 ≤ r) : rhoBelt r = aMax (3 * r - 1) := by
  unfold rhoBelt aMax
  by_cases h : r = 2 / 3
  · subst h
    rw [if_neg (by norm_num), if_pos (by norm_num)]
    norm_num
  · have hgt : 2 / 3 < r := lt_of_le_of_ne hr (Ne.symm h)
    rw [if_neg (by linarith), if_neg (by linarith)]
    have hsimp : (3 * r - 1 + 1) / 3 = r := by ring
    rw [hsimp]

end HandleModelGeometry5D

/-! ## Part 1B — Exact Chimney Map, Outer-Annulus Flowlines, and Pure 2-Handle Layer -/

section Pure2HandleLayer5D

/-- Auxiliary slab-trapping helper: any forward `O.Φ_N` trajectory avoiding `obsSet D` stays inside
every wall window `(none, 2*m+1)` or `(some (2*m), 2*k+1)` that contains its starting point! -/
lemma ObstacleAvoidingFlow5D.trap_N_slab_bounds
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut) (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    {N : ℕ} {z : X} {t : ℝ}
    (hza : a ≤ F z) (ht0 : 0 ≤ t) (htb : F z + t ≤ b)
    (havoid : ∀ τ ∈ Set.Icc 0 t, O.Φ_N N τ z ∉ obsSet D) :
    (∀ m : ℕ, 2 * m + 1 ≤ 2 * N + 4 → r_sm z < slabCut (2 * m + 1) →
      ∀ τ ∈ Set.Icc 0 t, r_sm (O.Φ_N N τ z) < slabCut (2 * m + 1)) ∧
    (∀ m k : ℕ, 2 * k + 1 ≤ 2 * N + 4 →
      slabCut (2 * m) < r_sm z → r_sm z < slabCut (2 * k + 1) →
      ∀ τ ∈ Set.Icc 0 t, slabCut (2 * m) < r_sm (O.Φ_N N τ z) ∧ r_sm (O.Φ_N N τ z) < slabCut (2 * k + 1)) := by
  have hΦN_cont : Continuous (Function.uncurry (O.Φ_N N)) := (O.ΦN_sm N).continuous
  let W_pos : Set X := O.W_N N ∩ {w : X | 0 < D.X_glob.lieDeriv F w}
  have hWpos_open : IsOpen W_pos :=
    (O.WN_open N).inter (isOpen_lt continuous_const (D.X_glob.contMDiff_lieDeriv hF_sm).continuous)
  have hXN_F : ∀ w ∈ W_pos, (O.X_N N).lieDeriv F w = 1 := fun w hw => O.XN_F N w hw.1
  have hXN_even : ∀ (m : ℕ) (w : X), w ∈ W_pos →
      |r_sm w - slabCut (2 * m)| ≤ δ_wall (2 * m) → 0 < (O.X_N N).lieDeriv r_sm w := by
    intro m w hw hwal
    have hFpos : 0 < D.X_glob.lieDeriv F w := hw.2
    have hrpos : 0 < D.X_glob.lieDeriv r_sm w := D.X_glob_walls.1 m w hwal
    change 0 < mfderivReal 5 r_sm w ((O.X_N N).toFun w)
    rw [O.XN_col N w hw.1, map_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hFpos) hrpos
  have hXN_odd : ∀ (k : ℕ) (w : X), w ∈ W_pos →
      |r_sm w - slabCut (2 * k + 1)| ≤ δ_wall (2 * k + 1) → (O.X_N N).lieDeriv r_sm w < 0 := by
    intro k w hw hwal
    have hFpos : 0 < D.X_glob.lieDeriv F w := hw.2
    have hrneg : D.X_glob.lieDeriv r_sm w < 0 := D.X_glob_walls.2 k w hwal
    change mfderivReal 5 r_sm w ((O.X_N N).toFun w) < 0
    rw [O.XN_col N w hw.1, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hFpos) hrneg
  have hKW_base : ∀ (lo : Option ℕ) (hi : ℕ), hi ≤ 2 * N + 4 →
      ∀ w ∈ closedWallWindowOn r_sm slabCut lo hi, a ≤ F w → F w ≤ b → w ∉ obsSet D → w ∈ W_pos := by
    intro lo hi hhi w hw hFa hFb hno
    have hr_le : r_sm w ≤ slabCut (2 * N + 4) := by
      have h1 : r_sm w ≤ slabCut hi := by
        cases lo with
        | none => exact hw
        | some l => exact hw.2
      exact h1.trans (hslab_mono.monotone hhi)
    refine ⟨O.KN_sub N w hr_le hFa hFb hno, ?_⟩
    exact (D.X_glob_pos_iff w hFa hFb).mpr fun hc => hno (crit_mem_obsSet D hFa hFb hc)
  constructor
  · intro m hm hz τ hτ
    have hres := selfTrappingWindowOn_forward_avoiding hr_sm hδ_pos hF_sm (O.ΦN_zero N) hΦN_cont
      (O.ΦN_deriv N) hWpos_open hXN_F (lo := none) (hi := 2 * m + 1)
      (fun w hw hwal => hXN_odd m w hw hwal)
      (fun _ hl => by cases hl)
      (hKW_base none (2 * m + 1) hm) hz hza ht0 htb havoid τ hτ
    exact hres.1
  · intro m k hk hzlo hzhi τ hτ
    have hres := selfTrappingWindowOn_forward_avoiding hr_sm hδ_pos hF_sm (O.ΦN_zero N) hΦN_cont
      (O.ΦN_deriv N) hWpos_open hXN_F (lo := some (2 * m)) (hi := 2 * k + 1)
      (fun w hw hwal => hXN_odd k w hw hwal)
      (fun l hl w hw hwal => by injection hl with hl'; subst hl'; exact hXN_even m w hw hwal)
      (hKW_base (some (2 * m)) (2 * k + 1) hk) ⟨hzlo, hzhi⟩ hza ht0 htb havoid τ hτ
    exact hres.1

/-- Auxiliary slab-trapping helper for `O.Φ_ext`: forward trajectory avoiding `clObsSet D` respects
all odd upper walls and even lower walls! -/
lemma ObstacleAvoidingFlow5D.trap_ext_slab_bounds
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    {z : X} {t : ℝ} (hza : a ≤ F z) (ht0 : 0 ≤ t) (htb : F z + t ≤ b)
    (havoid_all : ∀ N : ℕ, r_sm z < slabCut (2 * N + 2) → ∀ τ ∈ Set.Icc 0 t, O.Φ_N N τ z ∉ obsSet D) :
    (∀ m : ℕ, r_sm z < slabCut (2 * m + 1) →
      ∀ τ ∈ Set.Icc 0 t, r_sm (O.Φ_ext τ z) < slabCut (2 * m + 1)) ∧
    (∀ m : ℕ, slabCut (2 * m) < r_sm z →
      ∀ τ ∈ Set.Icc 0 t, slabCut (2 * m) < r_sm (O.Φ_ext τ z)) := by
  obtain ⟨N₀, hN₀⟩ := hslab_unbdd z
  constructor
  · intro m hzm τ hτ
    let N : ℕ := max N₀ m
    have hzr : r_sm z < slabCut (2 * N + 2) :=
      lt_of_lt_of_le hN₀ (hslab_mono.monotone (by omega))
    have havN : ∀ s ∈ Set.uIcc 0 t, O.Φ_N N s z ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le ht0] at hs; exact havoid_all N hzr s hs
    have hEq := O.Φ_ext_eq_N N z t hzr hza (by linarith) (by linarith) htb havN τ
      (by rw [Set.uIcc_of_le ht0]; exact hτ)
    rw [hEq]
    exact (O.trap_N_slab_bounds hF_sm hr_sm hslab_mono hδ_pos hza ht0 htb
      (havoid_all N hzr)).1 m (by omega) hzm τ hτ
  · intro m hzm τ hτ
    let k : ℕ := N₀ + 1
    let N : ℕ := max N₀ k
    have hzr : r_sm z < slabCut (2 * N + 2) :=
      lt_of_lt_of_le hN₀ (hslab_mono.monotone (by omega))
    have hzk : r_sm z < slabCut (2 * k + 1) :=
      lt_trans hN₀ (hslab_mono (by omega))
    have havN : ∀ s ∈ Set.uIcc 0 t, O.Φ_N N s z ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le ht0] at hs; exact havoid_all N hzr s hs
    have hEq := O.Φ_ext_eq_N N z t hzr hza (by linarith) (by linarith) htb havN τ
      (by rw [Set.uIcc_of_le ht0]; exact hτ)
    rw [hEq]
    exact ((O.trap_N_slab_bounds hF_sm hr_sm hslab_mono hδ_pos hza ht0 htb
      (havoid_all N hzr)).2 m k (by omega) hzm hzk τ hτ).1

/-- Full chimney map `chimneyPoint D O b p : unitDisk 2 × closedBall 0 2 → X`, equal to
`(stdHandle23HomeoDisk hε).symm` inside `rawHandle2 D p` (`‖Y'‖ ≤ 1`) and flowing vertically up
along `O.Φ_ext` from `rawTubePt` to `M_b` for `1 ≤ ‖Y'‖ ≤ 2`. -/
def chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v : ℝ} (b : ℝ)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D)
    (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) : X :=
  if hY : ‖Y'.1‖ ≤ 1 then
    (D.φ p).symm (prodEucIso 2 3
      (Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) • X'.1, Real.sqrt (D.ε p) • Y'.1))
  else
    let θ' : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
      have hpos : 0 < ‖Y'.1‖ := by linarith [not_le.mp hY]
      rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
    let w' : Metric.closedBall (0 : Euc 2) 2 := ⟨X'.1, by
      rw [mem_closedBall_zero_iff]
      have h1 : ‖X'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp X'.2
      linarith⟩
    let z := rawTubePt D p w' θ'
    O.Φ_ext ((‖Y'.1‖ - 1) * (b - F z)) z

lemma chimneyPoint_of_le_one
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : ‖Y'.1‖ ≤ 1) :
    chimneyPoint b D O p X' Y' =
      (D.φ p).symm (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm
        (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY⟩)).1) := by
  unfold chimneyPoint; rw [dif_pos hY]; rfl

lemma chimneyPoint_mem_rawHandle2_of_le_one
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : ‖Y'.1‖ ≤ 1) :
    chimneyPoint b D O p X' Y' ∈ rawHandle2 D p := by
  rw [chimneyPoint_of_le_one D O p X' Y' hY]
  exact ⟨_, ⟨_, ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY⟩)).2, rfl⟩, rfl⟩

lemma chimneyPoint_eq_rawTubePt_of_norm_eq_one
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : ‖Y'.1‖ = 1) :
    chimneyPoint b D O p X' Y' =
      rawTubePt D p ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
        ⟨Y'.1, mem_sphere_zero_iff_norm.mpr hY⟩ := by
  unfold chimneyPoint rawTubePt
  rw [dif_pos hY.le]
  congr 1; congr 1; apply Prod.ext
  · change Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) • X'.1 = Real.sqrt (2 * D.ε p) • X'.1
    rw [hY]; norm_num; rw [mul_comm]
  · rfl

lemma chimneyPoint_eq_Φ_N_of_ge_one
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : 1 ≤ ‖Y'.1‖)
    {N : ℕ} (hNp : D.slabOf p ≤ 2 * N + 2) :
    let θ' : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
      have hpos : 0 < ‖Y'.1‖ := by linarith
      rw [abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
    let w' : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
    let z := rawTubePt D p w' θ'
    let τ := (‖Y'.1‖ - 1) * (b - F z)
    chimneyPoint b D O p X' Y' = O.Φ_N N τ z ∧
    F (chimneyPoint b D O p X' Y') = F z + τ ∧
    0 ≤ τ ∧ τ ≤ b - F z ∧
    r_sm z < slabCut (2 * N + 2) ∧
    (∀ s ∈ Set.Icc 0 (b - F z), O.Φ_N N s z ∉ clObsSet D) := by
  intro θ' w' z τ
  have hY2 : ‖Y'.1‖ ≤ 2 := mem_closedBall_zero_iff.mp Y'.2
  have hFz_Icc := F_rawTubePt_mem_Icc D p w' θ'
  have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith) (by linarith [hFz_Icc.2])
  have hτ_le : τ ≤ b - F z := by
    have h1 : ‖Y'.1‖ - 1 ≤ 1 := by linarith
    nlinarith [hFz_Icc.2]
  have hz_slab : z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) :=
    D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
      (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w' θ')), rfl⟩
  have hzr : r_sm z < slabCut (2 * N + 2) :=
    lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos hz_slab) (hslab_mono.monotone hNp)
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
    (rawTubePt_u_sq_le_16 D p w' θ') (rawTubePt_coord_norm_sq D p w' θ').2.1 hzr
  have hav_cl : ∀ s ∈ Set.Icc 0 (b - F z), O.Φ_N N s z ∉ clObsSet D := hup.2.2.2.2.1
  have hav_obs : ∀ s ∈ Set.uIcc 0 τ, O.Φ_N N s z ∉ obsSet D := fun s hs => by
    rw [Set.uIcc_of_le hτ_nn] at hs
    exact fun h => hav_cl s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h)
  have htr := O.trap_N N z τ hzr hFz_Icc.1 hFz_Icc.2 (by linarith) (by linarith) hav_obs τ
    (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
  have hEq : chimneyPoint b D O p X' Y' = O.Φ_N N τ z := by
    by_cases h1 : ‖Y'.1‖ = 1
    · have hτ0 : τ = 0 := by dsimp only [τ]; rw [h1]; ring
      rw [hτ0, O.ΦN_zero, chimneyPoint_eq_rawTubePt_of_norm_eq_one D O p X' Y' h1]
      congr 1; apply Subtype.ext; dsimp only [θ']; rw [h1]; simp
    · have hgt : 1 < ‖Y'.1‖ := lt_of_le_of_ne hY (Ne.symm h1)
      have hch : chimneyPoint b D O p X' Y' = O.Φ_ext τ z := by
        unfold chimneyPoint; rw [dif_neg (not_le.mpr hgt)]
      rw [hch]
      exact O.Φ_ext_eq_N N z τ hzr hFz_Icc.1 hFz_Icc.2 (by linarith) (by linarith) hav_obs τ
        (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
  exact ⟨hEq, by rw [hEq]; exact htr.2.1, hτ_nn, hτ_le, hzr, hav_cl⟩

lemma chimneyPoint_F_mem_Icc
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) :
    a ≤ F (chimneyPoint b D O p X' Y') ∧ F (chimneyPoint b D O p X' Y') ≤ b := by
  by_cases hY : ‖Y'.1‖ ≤ 1
  · have hm := rawHandle2_F_bounds D p (chimneyPoint_mem_rawHandle2_of_le_one D O p X' Y' hY)
    have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
    have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
    exact ⟨by linarith [D.ε_pos p], by linarith [D.ε_pos p]⟩
  · push Not at hY
    have hspec := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p X' Y' hY.le (N := D.slabOf p) (by omega)
    have hFz := F_rawTubePt_mem_Icc D p
      ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
      ⟨(1 / ‖Y'.1‖) • Y'.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
    rw [hspec.2.1]
    exact ⟨by linarith [hFz.1, hspec.2.2.1], by linarith [hspec.2.2.2.1]⟩

lemma continuous_chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b) :
    Continuous (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 =>
      chimneyPoint b D O p q.1 q.2) := by
  let S₁ : Set (unitDisk 2 × Metric.closedBall (0 : Euc 3) 2) := {q | ‖q.2.1‖ ≤ 1}
  let S₂ : Set (unitDisk 2 × Metric.closedBall (0 : Euc 3) 2) := {q | 1 ≤ ‖q.2.1‖}
  have hS₁ : IsClosed S₁ := isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
  have hcov : S₁ ∪ S₂ = Set.univ := by ext q; simp [S₁, S₂]; exact le_total _ _
  have hc₁ : ContinuousOn (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2) S₁ := by
    let g₁ : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 → Euc5 := fun q =>
      prodEucIso 2 3 (Real.sqrt (D.ε p * (‖q.2.1‖ ^ 2 + 1)) • q.1.1, Real.sqrt (D.ε p) • q.2.1)
    have hg₁_cont : Continuous g₁ := by
      refine (prodEucIso 2 3).continuous.comp (Continuous.prodMk ?_ ?_)
      · exact (Real.continuous_sqrt.comp (continuous_const.mul
          (((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2).add continuous_const))).smul
          (continuous_subtype_val.comp continuous_fst)
      · exact (continuous_subtype_val.comp continuous_snd).const_smul (Real.sqrt (D.ε p))
    have hg₁_tgt : Set.MapsTo g₁ S₁ (D.φ p).target := fun q hq => by
      have hmem : (Real.sqrt (D.ε p * (‖q.2.1‖ ^ 2 + 1)) • q.1.1, Real.sqrt (D.ε p) • q.2.1) ∈ StdHandle23 (D.ε p) :=
        ((stdHandle23HomeoDisk (D.ε_pos p)).symm (q.1, ⟨q.2.1, mem_closedBall_zero_iff.mpr hq⟩)).2
      have hsq := stdHandle23_norm_sq_le (D.ε_pos p) hmem
      have hεR := D.ε_le_R p; have hRp := D.R_pos p
      exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg (g₁ q)]))
    have hcomp : ContinuousOn (fun q => (D.φ p).symm (g₁ q)) S₁ :=
      (D.φ p).symm.continuousOn.comp hg₁_cont.continuousOn hg₁_tgt
    exact hcomp.congr fun q hq => by unfold chimneyPoint; rw [dif_pos (Set.mem_setOf_eq.mp hq)]
  have hc₂ : ContinuousOn (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2) S₂ := by
    let N : ℕ := D.slabOf p
    let zFun : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 → X := fun q =>
      (D.φ p).symm (prodEucIso 2 3
        (Real.sqrt (2 * D.ε p) • q.1.1, Real.sqrt (D.ε p) • ((1 / max (1 / 2 : ℝ) ‖q.2.1‖) • q.2.1)))
    have hzFun_cont : ContinuousOn zFun S₂ := by
      let yFun : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 → Euc5 := fun q =>
        prodEucIso 2 3
          (Real.sqrt (2 * D.ε p) • q.1.1, Real.sqrt (D.ε p) • ((1 / max (1 / 2 : ℝ) ‖q.2.1‖) • q.2.1))
      have hy_cont : Continuous yFun := by
        refine (prodEucIso 2 3).continuous.comp (Continuous.prodMk ?_ ?_)
        · exact (continuous_subtype_val.comp continuous_fst).const_smul (Real.sqrt (2 * D.ε p))
        · refine Continuous.const_smul ?_ (Real.sqrt (D.ε p))
          refine (continuous_const.div (continuous_const.max (continuous_norm.comp
            (continuous_subtype_val.comp continuous_snd))) (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => by
              change max (1 / 2 : ℝ) ‖q.2.1‖ ≠ 0
              have : (1 / 2 : ℝ) ≤ max (1 / 2 : ℝ) ‖q.2.1‖ := le_max_left _ _
              exact ne_of_gt (by linarith))).smul
            (continuous_subtype_val.comp continuous_snd)
      have hy_tgt : Set.MapsTo yFun S₂ (D.φ p).target := fun q hq => by
        have h1 : (1 / 2 : ℝ) ≤ ‖q.2.1‖ := by linarith [Set.mem_setOf_eq.mp hq]
        have hm : max (1 / 2 : ℝ) ‖q.2.1‖ = ‖q.2.1‖ := max_eq_right h1
        have hpos : 0 < ‖q.2.1‖ := by linarith
        let θ' : unitSphere 3 := ⟨(1 / ‖q.2.1‖) • q.2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos hpos), one_div, inv_mul_cancel₀ hpos.ne']⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨q.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp q.1.2])⟩
        have hy_eq : yFun q = prodEucIso 2 3 (Real.sqrt (2 * D.ε p) • w'.1, Real.sqrt (D.ε p) • θ'.1) := by
          dsimp only [yFun, w', θ']; rw [hm]
        rw [hy_eq]
        exact D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w' θ')))
      exact (D.φ p).symm.continuousOn.comp hy_cont.continuousOn hy_tgt
    let g₂ : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 → X := fun q =>
      O.Φ_N N ((‖q.2.1‖ - 1) * (b - F (zFun q))) (zFun q)
    have hg₂_cont : ContinuousOn g₂ S₂ := by
      have hτ_cont : ContinuousOn (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 =>
          (‖q.2.1‖ - 1) * (b - F (zFun q))) S₂ :=
        (((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_const).continuousOn).mul
          (continuousOn_const.sub (hF_sm.continuous.comp_continuousOn hzFun_cont))
      exact (O.ΦN_sm N).continuous.comp_continuousOn (hτ_cont.prodMk hzFun_cont)
    refine hg₂_cont.congr fun q hq => ?_
    have hspec := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p q.1 q.2 hq (N := N) (by omega)
    have hm : max (1 / 2 : ℝ) ‖q.2.1‖ = ‖q.2.1‖ := max_eq_right (by linarith [Set.mem_setOf_eq.mp hq])
    have hz_eq : zFun q = rawTubePt D p
        ⟨q.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp q.1.2])⟩
        ⟨(1 / ‖q.2.1‖) • q.2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith [Set.mem_setOf_eq.mp hq])),
            one_div, inv_mul_cancel₀ (by linarith [Set.mem_setOf_eq.mp hq])]⟩ := by
      dsimp only [zFun, rawTubePt]; rw [hm]
    rw [hspec.1]; dsimp only [g₂]; rw [hz_eq]
  -- Glue on closed cover `S₁ ∪ S₂ = univ`.
  rw [continuous_iff_isClosed]
  intro C hC
  have hpre : (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2) ⁻¹' C =
      (S₁ ∩ (fun q => chimneyPoint b D O p q.1 q.2) ⁻¹' C) ∪
      (S₂ ∩ (fun q => chimneyPoint b D O p q.1 q.2) ⁻¹' C) := by
    ext q; have hq : q ∈ S₁ ∪ S₂ := hcov.symm ▸ Set.mem_univ q
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage]; rcases hq with h | h <;> tauto
  rw [hpre]
  exact (hc₁.preimage_isClosed_of_isClosed hS₁ hC).union (hc₂.preimage_isClosed_of_isClosed hS₂ hC)

/-- Strictly above `∂_+ rawHandle2 D p` (`1 < ‖Y'‖`), `chimneyPoint` never lands in ANY `rawHandle2 D q`! -/
lemma chimneyPoint_gt_one_not_rawHandle2
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) (hY : 1 < ‖Y'.1‖)
    (q : CritInStrip5D F a b) :
    chimneyPoint b D O p X' Y' ∉ rawHandle2 D q := by
  let N : ℕ := D.slabOf p
  have hspec := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
    O p X' Y' hY.le (N := N) (by omega)
  let θ' : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
  let w' : Metric.closedBall (0 : Euc 2) 2 :=
    ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
  let z := rawTubePt D p w' θ'
  let τ := (‖Y'.1‖ - 1) * (b - F z)
  have hFz_lt : F z < b := by
    have hFz_eq := F_rawTubePt D p w' θ'
    have h2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
    rw [hFz_eq]; nlinarith [sq_nonneg ‖w'.1‖, D.ε_pos p]
  have hτ_pos : 0 < τ := mul_pos (by linarith) (by linarith)
  have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
    (rawTubePt_u_sq_le_16 D p w' θ') (rawTubePt_coord_norm_sq D p w' θ').2.1 hspec.2.2.2.2.1
  rw [hspec.1]
  by_cases hqp : q = p
  · subst hqp
    intro hmem
    -- Compare `τ` against `t_hi = (v + 10 * ε) - F z`!
    let t_hi : ℝ := (v + 10 * D.ε q) - F z
    by_cases hle : τ ≤ t_hi
    · -- On `[0, τ] ⊆ [0, t_hi]`, trajectory stays in `openMorseAnnulus D q`, so `‖v'(τ)‖² > ε`!
      have hFz_Icc := F_rawTubePt_mem_Icc D q w' θ'
      have hW_seg : ∀ s ∈ Set.Icc 0 τ, O.Φ_N N s z ∈ O.W_N N := fun s hs =>
        (O.trap_N N z τ hspec.2.2.2.2.1 hFz_Icc.1 hFz_Icc.2 (by linarith) (by linarith [hspec.2.2.2.1])
          (fun r hr => by
            rw [Set.uIcc_of_le hτ_pos.le] at hr
            exact fun h => hspec.2.2.2.2.2 r ⟨hr.1, hr.2.trans hspec.2.2.2.1⟩ (obsSet_subset_clObsSet D h))
          s (by rw [Set.uIcc_of_le hτ_pos.le]; exact hs)).2.2
      have hin_seg : ∀ s ∈ Set.Icc 0 τ,
          O.Φ_N N s z ∈ (D.φ q).symm '' (Metric.closedBall (0 : Euc5) (D.R q / 2) \ {0}) := fun s hs => by
        rcases hup.2.2.1 s ⟨hs.1, hs.2.trans hle⟩ with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
        refine ⟨y, ⟨Metric.ball_subset_closedBall hy_b, fun h0 => hy_cl ?_⟩, hy_eq⟩
        rw [h0, Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg _
      have hex := O.morse23_exact_on_segment hF_sm hτ_pos.le hW_seg hin_seg
      -- At `s = 0`: `u 0 = √(2ε) • w'`, `v 0 = √ε • θ'`, `F z = v - ‖u 0‖² + ε`.
      -- At `s = τ`: `F = F z + τ > F z`, `-‖u τ‖² + ‖v τ‖² > -‖u 0‖² + ‖v 0‖²`, and `‖u τ‖² ≤ ‖u 0‖²`,
      -- wait: `‖v τ‖² = F(τ) - v + ‖u τ‖²`! Actually `‖u τ‖² ‖v τ‖² = ‖u 0‖² ‖v 0‖²` and
      -- `‖v τ‖² - ‖u τ‖² = (‖v 0‖² - ‖u 0‖²) + τ > ‖v 0‖² - ‖u 0‖²`, which STRICTLY forces `‖v τ‖² > ‖v 0‖² = ε`!
      have hy0_tgt : prodEucIso 2 3 (Real.sqrt (2 * D.ε q) • w'.1, Real.sqrt (D.ε q) • θ'.1) ∈ (D.φ q).target :=
        D.cbR_sub_tgt q (Metric.closedBall_subset_closedBall (by linarith [D.R_pos q])
          (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D q w' θ')))
      have h0_val : (prodEucIso 2 3).symm (D.φ q (O.Φ_N N 0 z)) =
          (Real.sqrt (2 * D.ε q) • w'.1, Real.sqrt (D.ε q) • θ'.1) := by
        rw [O.ΦN_zero]; dsimp only [z, rawTubePt]
        rw [(D.φ q).right_inv hy0_tgt, (prodEucIso 2 3).symm_apply_apply]
      have hv0_sq : ‖((prodEucIso 2 3).symm (D.φ q (O.Φ_N N 0 z))).2‖ ^ 2 = D.ε q := by
        rw [h0_val]; exact (rawTubePt_coord_norm_sq D q w' θ').2.1
      have hu0_sq : ‖((prodEucIso 2 3).symm (D.φ q (O.Φ_N N 0 z))).1‖ ^ 2 = 2 * D.ε q * ‖w'.1‖ ^ 2 := by
        rw [h0_val]; exact (rawTubePt_coord_norm_sq D q w' θ').1
      have hprod := hex.1 τ ⟨hτ_pos.le, le_rfl⟩
      dsimp only at hprod
      rw [hv0_sq, hu0_sq] at hprod
      rcases hmem with ⟨_, ⟨pt, hpt, rfl⟩, hpt_eq⟩
      have hpt_tgt : prodEucIso 2 3 pt ∈ (D.φ q).target := by
        have h1 := stdHandle23_norm_sq_le (D.ε_pos q) hpt
        have hεR := D.ε_le_R q; have hRp := D.R_pos q
        exact D.cbR_sub_tgt q (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg (prodEucIso 2 3 pt)]))
      have hτ_val : (prodEucIso 2 3).symm (D.φ q (O.Φ_N N τ z)) = pt := by
        rw [← hpt_eq, (D.φ q).right_inv hpt_tgt, (prodEucIso 2 3).symm_apply_apply]
      rw [hτ_val] at hprod
      have hF_pt : F (O.Φ_N N τ z) = v - ‖pt.1‖ ^ 2 + ‖pt.2‖ ^ 2 := by
        rw [← hpt_eq, D.φ_quad q _ hpt_tgt, morseQuad_prodEucIso_23]; unfold morseModel; ring
      have hF_τ : F (O.Φ_N N τ z) = F z + τ := by rw [← hspec.1]; exact hspec.2.1
      have hFz_eq := F_rawTubePt D q w' θ'
      have hdiff : ‖pt.2‖ ^ 2 - ‖pt.1‖ ^ 2 = D.ε q - 2 * D.ε q * ‖w'.1‖ ^ 2 + τ := by linarith
      have hv_le : ‖pt.2‖ ^ 2 ≤ D.ε q := hpt.2
      have hv_ge := (hex.2.1 0 ⟨le_rfl, hτ_pos.le⟩ τ ⟨hτ_pos.le, le_rfl⟩ hτ_pos.le).2
      dsimp only at hv_ge
      rw [hv0_sq, hτ_val] at hv_ge
      have hv_eq : ‖pt.2‖ ^ 2 = D.ε q := le_antisymm hv_le hv_ge
      have hu_eq : ‖pt.1‖ ^ 2 = 2 * D.ε q * ‖w'.1‖ ^ 2 - τ := by linarith
      nlinarith [D.ε_pos q]
    · -- `t_hi < τ`: `F = F z + τ > v + 10 ε > v + ε`, impossible in `rawHandle2 D q`!
      push Not at hle
      have hF_le := (rawHandle2_F_bounds D q hmem).2
      have hF_τ : F (O.Φ_N N τ z) = F z + τ := by rw [← hspec.1]; exact hspec.2.1
      have hεp := D.ε_pos q
      linarith
  · -- `q ≠ p`: direct from `up_from_tube_coords_exact.2.2.2.2.2`!
    rintro ⟨_, ⟨pt, hpt, rfl⟩, hEq⟩
    have hu_le : ‖pt.1‖ ^ 2 ≤ 16 * D.ε q := by
      have h1 : -D.ε q ≤ -‖pt.1‖ ^ 2 + ‖pt.2‖ ^ 2 := hpt.1
      have h2 : ‖pt.2‖ ^ 2 ≤ D.ε q := hpt.2
      linarith [D.ε_pos q]
    exact hup.2.2.2.2.2 τ ⟨hτ_pos.le, hspec.2.2.2.1⟩ q hqp pt.1 pt.2 hu_le hpt.2 hEq.symm

/-- Injectivity of `chimneyPoint b D O p` on `unitDisk 2 × closedBall 0 2`! -/
lemma injective_chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) :
    Function.Injective (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 =>
      chimneyPoint b D O p q.1 q.2) := by
  rintro ⟨X₁, Y₁⟩ ⟨X₂, Y₂⟩ hEq
  dsimp only at hEq
  by_cases h1 : ‖Y₁.1‖ ≤ 1
  · by_cases h2 : ‖Y₂.1‖ ≤ 1
    · rw [chimneyPoint_of_le_one D O p X₁ Y₁ h1, chimneyPoint_of_le_one D O p X₂ Y₂ h2] at hEq
      have hm1 := ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X₁, ⟨Y₁.1, mem_closedBall_zero_iff.mpr h1⟩)).2
      have hm2 := ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X₂, ⟨Y₂.1, mem_closedBall_zero_iff.mpr h2⟩)).2
      have htgt : ∀ pt ∈ StdHandle23 (D.ε p), prodEucIso 2 3 pt ∈ (D.φ p).target := fun pt hpt => by
        have hsq := stdHandle23_norm_sq_le (D.ε_pos p) hpt
        have hεR := D.ε_le_R p; have hRp := D.R_pos p
        exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith [norm_nonneg (prodEucIso 2 3 pt)]))
      have hφ := congrArg (D.φ p) hEq
      rw [(D.φ p).right_inv (htgt _ hm1), (D.φ p).right_inv (htgt _ hm2)] at hφ
      have hpt : (stdHandle23HomeoDisk (D.ε_pos p)).symm (X₁, ⟨Y₁.1, mem_closedBall_zero_iff.mpr h1⟩) =
          (stdHandle23HomeoDisk (D.ε_pos p)).symm (X₂, ⟨Y₂.1, mem_closedBall_zero_iff.mpr h2⟩) :=
        Subtype.ext ((prodEucIso 2 3).injective hφ)
      have hpair := (stdHandle23HomeoDisk (D.ε_pos p)).symm.injective hpt
      exact Prod.ext (congrArg (fun z : unitDisk 2 × unitDisk 3 => z.1) hpair)
        (Subtype.ext (congrArg (fun z : unitDisk 2 × unitDisk 3 => z.2.1) hpair))
    · push Not at h2
      exact (chimneyPoint_gt_one_not_rawHandle2 hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p X₂ Y₂ h2 p (hEq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p X₁ Y₁ h1)).elim
  · push Not at h1
    by_cases h2 : ‖Y₂.1‖ ≤ 1
    · exact (chimneyPoint_gt_one_not_rawHandle2 hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p X₁ Y₁ h1 p (hEq.symm ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p X₂ Y₂ h2)).elim
    · push Not at h2
      -- Both `1 < ‖Y₁‖` and `1 < ‖Y₂‖`: flow forward to `M_b` and use `T.injective_loTube p`!
      let N : ℕ := D.slabOf p
      have hs1 := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p X₁ Y₁ h1.le (N := N) (by omega)
      have hs2 := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p X₂ Y₂ h2.le (N := N) (by omega)
      let θ₁ : unitSphere 3 := ⟨(1 / ‖Y₁.1‖) • Y₁.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
      let θ₂ : unitSphere 3 := ⟨(1 / ‖Y₂.1‖) • Y₂.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
      let w₁ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨X₁.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₁.2])⟩
      let w₂ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨X₂.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₂.2])⟩
      let z₁ := rawTubePt D p w₁ θ₁
      let z₂ := rawTubePt D p w₂ θ₂
      have hF_eq : F z₁ + (‖Y₁.1‖ - 1) * (b - F z₁) = F z₂ + (‖Y₂.1‖ - 1) * (b - F z₂) := by
        rw [← hs1.2.1, ← hs2.2.1, hEq]
      -- Flow forward by `b - F (chimneyPoint ...)` via `O.Φ_N N` to hit `T.loTube p (w₁, θ₁) = T.loTube p (w₂, θ₂)`!
      let Δ : ℝ := b - F (chimneyPoint b D O p X₁ Y₁)
      have hΔ1 : Δ + (‖Y₁.1‖ - 1) * (b - F z₁) = b - F z₁ := by dsimp only [Δ]; rw [hs1.2.1]; ring
      have hΔ2 : Δ + (‖Y₂.1‖ - 1) * (b - F z₂) = b - F z₂ := by dsimp only [Δ]; rw [hEq, hs2.2.1]; ring
      have htube1 : (T.loTube p (w₁, θ₁)).1 = O.Φ_N N (b - F z₁) z₁ := by
        rw [T.loTube_val p w₁ θ₁]
        have hFz := F_rawTubePt_mem_Icc D p w₁ θ₁
        exact O.Φ_ext_eq_N N z₁ (b - F z₁) hs1.2.2.2.2.1 hFz.1 hFz.2 (by linarith) (by linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith [hFz.2])] at hs; exact fun h => hs1.2.2.2.2.2 s hs (obsSet_subset_clObsSet D h))
          _ Set.right_mem_uIcc
      have htube2 : (T.loTube p (w₂, θ₂)).1 = O.Φ_N N (b - F z₂) z₂ := by
        rw [T.loTube_val p w₂ θ₂]
        have hFz := F_rawTubePt_mem_Icc D p w₂ θ₂
        exact O.Φ_ext_eq_N N z₂ (b - F z₂) hs2.2.2.2.2.1 hFz.1 hFz.2 (by linarith) (by linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith [hFz.2])] at hs; exact fun h => hs2.2.2.2.2.2 s hs (obsSet_subset_clObsSet D h))
          _ Set.right_mem_uIcc
      have htube_eq : T.loTube p (w₁, θ₁) = T.loTube p (w₂, θ₂) := by
        apply Subtype.ext
        rw [htube1, htube2, ← hΔ1, ← hΔ2, ← O.ΦN_add, ← O.ΦN_add, ← hs1.1, ← hs2.1, hEq]
      have hpair := T.injective_loTube p htube_eq
      have hX_eq : X₁ = X₂ := Subtype.ext (congrArg (fun pr => pr.1.1) hpair)
      have hθ_eq : θ₁ = θ₂ := congrArg Prod.snd hpair
      have hw_eq : w₁ = w₂ := congrArg Prod.fst hpair
      have hz_eq : z₁ = z₂ := by
        dsimp only [z₁, z₂]; rw [hw_eq, hθ_eq]
      have hFz_lt : F z₁ < b := by
        have hFz_eq := F_rawTubePt D p w₁ θ₁
        have h2b : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
        rw [hFz_eq]; nlinarith [sq_nonneg ‖w₁.1‖, D.ε_pos p]
      have hnY_eq : ‖Y₁.1‖ = ‖Y₂.1‖ := by
        rw [hz_eq] at hF_eq
        have hpos : 0 < b - F z₂ := by rw [← hz_eq]; linarith
        nlinarith
      have hY_eq : Y₁ = Y₂ := by
        apply Subtype.ext
        have hθv : (1 / ‖Y₁.1‖) • Y₁.1 = (1 / ‖Y₂.1‖) • Y₂.1 := congrArg Subtype.val hθ_eq
        rw [hnY_eq] at hθv
        have hpos : (1 / ‖Y₂.1‖) ≠ 0 := (div_pos one_pos (by linarith)).ne'
        exact smul_right_injective (Euc 3) hpos hθv
      exact Prod.ext hX_eq hY_eq

/-- Pairwise disjointness of `Set.range (chimneyPoint b D O p)` across distinct critical points! -/
lemma disjoint_chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O) :
    Pairwise (Disjoint on fun p : CritInStrip5D F a b =>
      Set.range (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2)) := by
  intro p₁ p₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨⟨X₁, Y₁⟩, rfl⟩ ⟨⟨X₂, Y₂⟩, hEq⟩
  dsimp only at hEq
  by_cases h1 : ‖Y₁.1‖ ≤ 1
  · by_cases h2 : ‖Y₂.1‖ ≤ 1
    · have hm1 := rawHandle2_sub_halfBall D p₁ (chimneyPoint_mem_rawHandle2_of_le_one D O p₁ X₁ Y₁ h1)
      have hm2 := rawHandle2_sub_halfBall D p₂ (chimneyPoint_mem_rawHandle2_of_le_one D O p₂ X₂ Y₂ h2)
      rcases hm1 with ⟨u₁, hu₁, hu₁_eq⟩
      rcases hm2 with ⟨u₂, hu₂, hu₂_eq⟩
      exact Set.disjoint_left.mp (D.BR_disj hne)
        ⟨u₁, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₁]) (Metric.ball_subset_closedBall hu₁), hu₁_eq⟩
        ⟨u₂, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p₂]) (Metric.ball_subset_closedBall hu₂), hu₂_eq.trans hEq⟩
    · push Not at h2
      exact chimneyPoint_gt_one_not_rawHandle2 hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p₂ X₂ Y₂ h2 p₁ (hEq.symm ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p₁ X₁ Y₁ h1)
  · push Not at h1
    by_cases h2 : ‖Y₂.1‖ ≤ 1
    · exact chimneyPoint_gt_one_not_rawHandle2 hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p₁ X₁ Y₁ h1 p₂ (hEq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p₂ X₂ Y₂ h2)
    · push Not at h2
      let N : ℕ := max (D.slabOf p₁) (D.slabOf p₂)
      have hs1 := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p₁ X₁ Y₁ h1.le (N := N) (by omega)
      have hs2 := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
        O p₂ X₂ Y₂ h2.le (N := N) (by omega)
      let θ₁ : unitSphere 3 := ⟨(1 / ‖Y₁.1‖) • Y₁.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
      let θ₂ : unitSphere 3 := ⟨(1 / ‖Y₂.1‖) • Y₂.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
      let w₁ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨X₁.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₁.2])⟩
      let w₂ : Metric.closedBall (0 : Euc 2) 2 :=
        ⟨X₂.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₂.2])⟩
      let z₁ := rawTubePt D p₁ w₁ θ₁
      let z₂ := rawTubePt D p₂ w₂ θ₂
      let Δ : ℝ := b - F (chimneyPoint b D O p₁ X₁ Y₁)
      have hΔ1 : Δ + (‖Y₁.1‖ - 1) * (b - F z₁) = b - F z₁ := by dsimp only [Δ]; rw [hs1.2.1]; ring
      have hΔ2 : Δ + (‖Y₂.1‖ - 1) * (b - F z₂) = b - F z₂ := by dsimp only [Δ]; rw [← hEq, hs2.2.1]; ring
      have htube1 : (T.loTube p₁ (w₁, θ₁)).1 = O.Φ_N N (b - F z₁) z₁ := by
        rw [T.loTube_val p₁ w₁ θ₁]
        have hFz := F_rawTubePt_mem_Icc D p₁ w₁ θ₁
        exact O.Φ_ext_eq_N N z₁ (b - F z₁) hs1.2.2.2.2.1 hFz.1 hFz.2 (by linarith) (by linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith [hFz.2])] at hs; exact fun h => hs1.2.2.2.2.2 s hs (obsSet_subset_clObsSet D h))
          _ Set.right_mem_uIcc
      have htube2 : (T.loTube p₂ (w₂, θ₂)).1 = O.Φ_N N (b - F z₂) z₂ := by
        rw [T.loTube_val p₂ w₂ θ₂]
        have hFz := F_rawTubePt_mem_Icc D p₂ w₂ θ₂
        exact O.Φ_ext_eq_N N z₂ (b - F z₂) hs2.2.2.2.2.1 hFz.1 hFz.2 (by linarith) (by linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith [hFz.2])] at hs; exact fun h => hs2.2.2.2.2.2 s hs (obsSet_subset_clObsSet D h))
          _ Set.right_mem_uIcc
      have htube_eq : T.loTube p₁ (w₁, θ₁) = T.loTube p₂ (w₂, θ₂) := by
        apply Subtype.ext
        rw [htube1, htube2, ← hΔ1, ← hΔ2, ← O.ΦN_add, ← O.ΦN_add, ← hs1.1, ← hs2.1, hEq]
      exact Set.disjoint_left.mp (T.disjoint_loTube hne) ⟨(w₁, θ₁), rfl⟩ ⟨(w₂, θ₂), htube_eq.symm⟩

/-- Local finiteness of `Set.range (chimneyPoint b D O p)` via backward `O.trap_N`! -/
lemma locallyFinite_chimneyPoint
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) :
    LocallyFinite (fun p : CritInStrip5D F a b =>
      Set.range (fun q : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 => chimneyPoint b D O p q.1 q.2)) := by
  intro x₀
  obtain ⟨M, hM⟩ := hslab_unbdd x₀
  refine ⟨{w : X | r_sm w < slabCut (2 * M + 2)},
    (isOpen_lt hr_cont continuous_const).mem_nhds hM,
    (D.slabOf_fin (2 * M + 4)).subset ?_⟩
  intro p hp
  rcases hp with ⟨w, ⟨⟨X', Y'⟩, rfl⟩, hw_lt⟩
  change r_sm (chimneyPoint b D O p X' Y') < slabCut (2 * M + 2) at hw_lt
  change D.slabOf p ≤ 2 * M + 4
  by_cases hY : ‖Y'.1‖ ≤ 1
  · have hm := rawHandle2_sub_halfBall D p (chimneyPoint_mem_rawHandle2_of_le_one D O p X' Y' hY)
    rcases hm with ⟨u, hu, hu_eq⟩
    have hslab := D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩
    by_contra hgt; push Not at hgt
    have hlo : slabCut (D.slabOf p - 1) < r_sm (chimneyPoint b D O p X' Y') :=
      wallFreeSlabOn_gt_slabCut hδ_pos (by rwa [Nat.sub_add_cancel (by omega)] :
        chimneyPoint b D O p X' Y' ∈ wallFreeSlabOn r_sm slabCut δ_wall ((D.slabOf p - 1) + 1))
    have hmono : slabCut (2 * M + 2) ≤ slabCut (D.slabOf p - 1) := hslab_mono.monotone (by omega)
    linarith
  · push Not at hY
    let N : ℕ := max M (D.slabOf p)
    have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p X' Y' hY.le (N := N) (by omega)
    let θ' : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
    let w' : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩
    let z := rawTubePt D p w' θ'
    let τ := (‖Y'.1‖ - 1) * (b - F z)
    let y := chimneyPoint b D O p X' Y'
    have hy_eq : y = O.Φ_N N τ z := hs.1
    have hFy_Icc := chimneyPoint_F_mem_Icc hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p X' Y'
    have hFz_Icc := F_rawTubePt_mem_Icc D p w' θ'
    have hav_back_N : ∀ s ∈ Set.uIcc 0 (-τ), O.Φ_N N s y ∉ obsSet D := fun s hs' => by
      rw [Set.uIcc_of_ge (by linarith [hs.2.2.1])] at hs'
      rw [hy_eq, O.ΦN_add]
      exact fun h => hs.2.2.2.2.2 (s + τ) ⟨by linarith [hs'.1], by linarith [hs'.2, hs.2.2.2.1]⟩
        (obsSet_subset_clObsSet D h)
    have hagree := O.agree_N N M y (-τ)
      (lt_of_lt_of_le hw_lt (hslab_mono.monotone (by omega))) hw_lt
      hFy_Icc.1 hFy_Icc.2 (by rw [hs.2.1]; linarith [hFz_Icc.1]) (by rw [hs.2.1]; linarith [hFz_Icc.2])
      hav_back_N
    have hav_back_M : ∀ s ∈ Set.uIcc 0 (-τ), O.Φ_N M s y ∉ obsSet D := fun s hs' => by
      rw [← hagree s hs']; exact hav_back_N s hs'
    have htr := O.trap_N M y (-τ) hw_lt hFy_Icc.1 hFy_Icc.2
      (by rw [hs.2.1]; linarith [hFz_Icc.1]) (by rw [hs.2.1]; linarith [hFz_Icc.2])
      hav_back_M (-τ) Set.right_mem_uIcc
    have hz_back : O.Φ_N M (-τ) y = z := by
      rw [← hagree (-τ) Set.right_mem_uIcc, hy_eq, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
    rw [hz_back] at htr
    have hz_slab : z ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) :=
      D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
        (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w' θ')), rfl⟩
    by_contra hgt; push Not at hgt
    have hlo : slabCut (D.slabOf p - 1) < r_sm z :=
      wallFreeSlabOn_gt_slabCut hδ_pos (by rwa [Nat.sub_add_cancel (by omega)] :
        z ∈ wallFreeSlabOn r_sm slabCut δ_wall ((D.slabOf p - 1) + 1))
    have hmono : slabCut (2 * M + 3) ≤ slabCut (D.slabOf p - 1) := hslab_mono.monotone (by omega)
    linarith [htr.1]

set_option maxHeartbeats 400000 in
/-- **Outer-Annulus Exact Flowline Lemma (`outer_attach_flowline_exact`)**:
For ANY critical point `p`, `α ∈ unitSphere 2`, `θ ∈ unitSphere 3`, and `r ∈ [1/2, 1]`, let
`z_A := (D.φ p).symm (prodEucIso 2 3 (√(ε(r²+1)) • α, √ε • (r • θ)))` (= `rawAttachPt`).
Because `‖u‖² ‖v'‖² = ε² r² (r² + 1) ≥ (5/16) ε²` implies `‖u‖² + ‖v'‖² ≥ (√5/2) ε > ε/4` by AM–GM:
1. The ENTIRE forward trajectory from `z_A` to `rawTubePt D p (rhoBelt r • α) θ` stays in
   `openMorseAnnulus D p` (avoiding `clObsSet D`)!
2. At `c ∈ [r, 1]` with `a_c := (r / c) * √((r² + 1) / (c² + 1))`, the point
   `chimneyPoint b D O p (a_c • α) (c • θ)` lies **EXACTLY** on the `O.Φ_ext` trajectory from `z_A`!
3. At `c = 1`, it hits `rawTubePt D p (rhoBelt r • α) θ` **EXACTLY**!
4. Combined with `down_from_rawAttachPt_exact` and `up_from_tube_coords_exact`, the FULL flowline
   from `T.attach2Map p q` (`F = a`) through `z_A` and `rawTubePt` to `T.loTube p (rhoBelt r • α, θ)`
   (`F = b`) avoids `clObsSet D` at EVERY time `τ ∈ [0, b - a]`! -/
lemma outer_attach_flowline_exact
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b)
    (α : unitSphere 2) (θ : unitSphere 3) {r : ℝ} (hr1 : 1 / 2 ≤ r) (hr2 : r ≤ 1)
    {N : ℕ} (hNp : D.slabOf p ≤ 2 * N + 2) :
    let ε := D.ε p
    let zA := (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)))
    let wTop : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨rhoBelt r • α.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg (by linarith)),
          mem_sphere_zero_iff_norm.mp α.2, mul_one]
        linarith [rhoBelt_le_one (by linarith) hr2]⟩
    let zTop := rawTubePt D p wTop θ
    let tMid : ℝ := F zTop - (v - ε)
    0 ≤ tMid ∧
    F zA = v - ε ∧
    r_sm zA < slabCut (2 * N + 2) ∧
    (∀ τ ∈ Set.Icc 0 tMid, O.Φ_N N τ zA ∈ openMorseAnnulus D p) ∧
    O.Φ_N N tMid zA = zTop ∧
    (∀ (c : ℝ) (hc1 : r ≤ c) (hc2 : c ≤ 1),
      let ac : ℝ := (r / c) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1))
      let zc := (D.φ p).symm (prodEucIso 2 3
        (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1)))
      0 ≤ F zc - (v - ε) ∧ F zc - (v - ε) ≤ tMid ∧ O.Φ_N N (F zc - (v - ε)) zA = zc) ∧
    (∀ τ ∈ Set.Icc 0 (b - (v - ε)), O.Φ_N N τ zA ∉ clObsSet D) := by
  intro ε zA wTop zTop tMid
  have hε : 0 < ε := D.ε_pos p
  have hεR := D.ε_le_R p
  have hεgap := D.ε_le_gap p
  have hRp := D.R_pos p
  have hα : ‖α.1‖ = 1 := mem_sphere_zero_iff_norm.mp α.2
  have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have huA_sq : ‖Real.sqrt (ε * (r ^ 2 + 1)) • α.1‖ ^ 2 = ε * (r ^ 2 + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity), hα]; ring
  have hvA_sq : ‖Real.sqrt ε • (r • θ.1)‖ ^ 2 = ε * r ^ 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by linarith), mul_pow, mul_pow,
      Real.sq_sqrt hε.le, hθ]; ring
  have hyA_sq : ‖prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1))‖ ^ 2 =
      ε * (2 * r ^ 2 + 1) := by
    rw [prodEucIso_norm_sq, huA_sq, hvA_sq]; ring
  have hyA_ball : prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) ∈
      Metric.ball (0 : Euc5) (D.R p / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    have hle3 : ε * (2 * r ^ 2 + 1) ≤ 3 * ε := by nlinarith
    nlinarith [norm_nonneg (prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)))]
  have hyA_tgt : prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hyA_ball))
  have hyA_ncl : prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) ∉
      Metric.closedBall (0 : Euc5) (Real.sqrt (ε / 4)) := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le]
    have hsq : Real.sqrt (ε / 4) ^ 2 < ‖prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1))‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hyA_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (ε / 4),
      norm_nonneg (prodEucIso 2 3 (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)))]
  have hzA_ann : zA ∈ openMorseAnnulus D p := ⟨_, ⟨hyA_ball, hyA_ncl⟩, rfl⟩
  have hFzA : F zA = v - ε := by
    dsimp only [zA]; rw [D.φ_quad p _ hyA_tgt, morseQuad_prodEucIso_23]
    unfold morseModel; rw [huA_sq, hvA_sq]; ring
  have hFzTop : F zTop = v + ε * (1 - r ^ 2 * (r ^ 2 + 1)) := by
    dsimp only [zTop]; rw [F_rawTubePt D p wTop θ]
    have hw_sq : ‖wTop.1‖ ^ 2 = rhoBelt r ^ 2 := by
      dsimp only [wTop]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg (by linarith)), hα, mul_one]
    rw [hw_sq]
    have h2rho := two_mul_rhoBelt_sq r
    nlinarith
  have htMid_nn : 0 ≤ tMid := by
    dsimp only [tMid]; rw [hFzTop]
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith
    have hle2 : r ^ 2 * (r ^ 2 + 1) ≤ 2 := by nlinarith
    nlinarith
  have hFzA_ge : a ≤ F zA := by
    rw [hFzA]; have : ε ≤ (v - a) / 4000 := hεgap.trans (by linarith [min_le_left (v - a) (b - v)])
    linarith
  have hFzTop_le : F zTop ≤ b := (F_rawTubePt_mem_Icc D p wTop θ).2
  have hzA_slab : zA ∈ wallFreeSlabOn r_sm slabCut δ_wall (D.slabOf p) :=
    D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hyA_ball), rfl⟩
  have hzrA : r_sm zA < slabCut (2 * N + 2) :=
    lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos hzA_slab) (hslab_mono.monotone hNp)
  have hγ_cont : Continuous (fun τ => O.Φ_N N τ zA) :=
    (O.ΦN_sm N).continuous.comp (continuous_id.prodMk continuous_const)
  -- Step 1: Stay strictly inside `openMorseAnnulus D p` on `[0, tMid]`!
  have hstay : ∀ τ ∈ Set.Icc 0 tMid, O.Φ_N N τ zA ∈ openMorseAnnulus D p := by
    by_contra hnot; push Not at hnot
    let Bad : Set ℝ := {τ ∈ Set.Icc 0 tMid | O.Φ_N N τ zA ∉ openMorseAnnulus D p}
    have hBad_ne : Bad.Nonempty := by rcases hnot with ⟨τ, hτ, hno⟩; exact ⟨τ, hτ, hno⟩
    have hBad_cl : IsClosed Bad := isClosed_Icc.inter ((isOpen_openMorseAnnulus D p).isClosed_compl.preimage hγ_cont)
    let τ₁ : ℝ := sInf Bad
    have hτ₁_mem : τ₁ ∈ Bad := hBad_cl.csInf_mem hBad_ne ⟨0, fun _ h => h.1.1⟩
    have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hτ₁_mem.1.1 fun h0 => by
      have h0' := hτ₁_mem.2; rw [← h0, O.ΦN_zero N] at h0'; exact h0' hzA_ann
    have hin_Ico : ∀ s ∈ Set.Ico 0 τ₁, O.Φ_N N s zA ∈ openMorseAnnulus D p := fun s hs => by
      by_contra hno
      have hge := csInf_le ⟨0, fun _ h => (by exact h.1.1)⟩ (show s ∈ Bad from ⟨⟨hs.1, hs.2.le.trans hτ₁_mem.1.2⟩, hno⟩)
      linarith [hs.2]
    have hlim := halfBall_closure_of_openAnnulus_limit D p hγ_cont hτ₁_pos hin_Ico
    have hin_Icc : ∀ s ∈ Set.Icc 0 τ₁,
        O.Φ_N N s zA ∈ (D.φ p).symm '' (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rcases hlim with ⟨y, ⟨hy_cb, hy_nb⟩, hy_eq⟩
        refine ⟨y, ⟨hy_cb, fun h0 => hy_nb ?_⟩, hy_eq⟩
        rw [h0, Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by positivity)
      · rcases hin_Ico s ⟨hs.1, hlt⟩ with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
        refine ⟨y, ⟨Metric.ball_subset_closedBall hy_b, fun h0 => hy_cl ?_⟩, hy_eq⟩
        rw [h0, Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg _
    have hav_obs : ∀ s ∈ Set.uIcc 0 τ₁, O.Φ_N N s zA ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_le hτ₁_pos.le] at hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rcases hlim with ⟨y, ⟨hy_cb, hy_nb⟩, hy_eq⟩
        rw [← hy_eq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) hy_cb)]
        exact hy_nb
      · rcases hin_Ico s ⟨hs.1, hlt⟩ with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
        rw [← hy_eq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy_b))]
        exact fun hb => hy_cl (Metric.ball_subset_closedBall hb)
    have htr := O.trap_N N zA τ₁ hzrA hFzA_ge (by linarith) (by linarith) (by linarith [hτ₁_mem.1.2]) hav_obs
    have hW_seg : ∀ s ∈ Set.Icc 0 τ₁, O.Φ_N N s zA ∈ O.W_N N := fun s hs =>
      (htr s (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact hs)).2.2
    have hex := O.morse23_exact_on_segment hF_sm hτ₁_pos.le hW_seg hin_Icc
    have h0_val : (prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 zA)) =
        (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) := by
      rw [O.ΦN_zero]; dsimp only [zA]
      rw [(D.φ p).right_inv hyA_tgt, (prodEucIso 2 3).symm_apply_apply]
    rcases hlim with ⟨y₁, ⟨hy₁_cb, _⟩, hy₁_eq⟩
    have hy₁_tgt : y₁ ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy₁_cb)
    set pt₁ := (prodEucIso 2 3).symm y₁
    have hy₁_val : (prodEucIso 2 3).symm (D.φ p (O.Φ_N N τ₁ zA)) = pt₁ := by
      rw [← hy₁_eq, (D.φ p).right_inv hy₁_tgt]
    have hprod := hex.1 τ₁ ⟨hτ₁_pos.le, le_rfl⟩
    dsimp only at hprod
    rw [h0_val, hy₁_val, huA_sq, hvA_sq] at hprod
    have hmono := hex.2.1 0 ⟨le_rfl, hτ₁_pos.le⟩ τ₁ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos.le
    dsimp only at hmono
    rw [h0_val, hy₁_val, huA_sq, hvA_sq] at hmono
    -- Upper bound `‖pt₁.2‖² ≤ ε`:
    have hF_y₁ : F (O.Φ_N N τ₁ zA) = v - ‖pt₁.1‖ ^ 2 + ‖pt₁.2‖ ^ 2 := by
      rw [← hy₁_eq, D.φ_quad p _ hy₁_tgt]
      have : y₁ = prodEucIso 2 3 pt₁ := ((prodEucIso 2 3).apply_symm_apply y₁).symm
      rw [this, morseQuad_prodEucIso_23]; unfold morseModel; ring
    have hF_le : F (O.Φ_N N τ₁ zA) ≤ F zTop := by
      have h1 := (htr τ₁ (by rw [Set.uIcc_of_le hτ₁_pos.le]; exact ⟨hτ₁_pos.le, le_rfl⟩)).2.1
      have ht : τ₁ ≤ F zTop - (v - ε) := hτ₁_mem.1.2
      linarith
    have hdiff_le : ‖pt₁.2‖ ^ 2 - ‖pt₁.1‖ ^ 2 ≤ ε - ε * r ^ 2 * (r ^ 2 + 1) := by linarith
    have hv₁_le : ‖pt₁.2‖ ^ 2 ≤ ε := by
      by_contra hgt; push Not at hgt
      have hfac : 0 < (‖pt₁.2‖ ^ 2 - ε) * (‖pt₁.2‖ ^ 2 + ε * r ^ 2 * (r ^ 2 + 1)) :=
        mul_pos (by linarith) (by positivity)
      nlinarith only [hfac, hprod, hdiff_le, hgt, sq_nonneg ‖pt₁.1‖, sq_nonneg ‖pt₁.2‖]
    have hy₁_nsq : ‖y₁‖ ^ 2 = ‖pt₁.1‖ ^ 2 + ‖pt₁.2‖ ^ 2 := by
      have : y₁ = prodEucIso 2 3 pt₁ := ((prodEucIso 2 3).apply_symm_apply y₁).symm
      rw [this, prodEucIso_norm_sq]
    -- Strictly inside `ball 0 (R p / 2)`:
    have hy₁_ball : y₁ ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr1, hr2]
      have hle3 : ‖y₁‖ ^ 2 ≤ 3 * ε := by nlinarith only [hy₁_nsq, hmono.1, hv₁_le, hr2_le, hε]
      nlinarith only [hle3, hεR, hRp, hε, norm_nonneg y₁]
    -- Strictly outside `closedBall 0 √(ε / 4)` by AM–GM!
    have hy₁_ncl : y₁ ∉ Metric.closedBall (0 : Euc5) (Real.sqrt (ε / 4)) := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      have hamgm : 4 * (ε * (r ^ 2 + 1) * (ε * r ^ 2)) ≤ (‖pt₁.1‖ ^ 2 + ‖pt₁.2‖ ^ 2) ^ 2 := by
        nlinarith only [hprod, sq_nonneg (‖pt₁.1‖ ^ 2 - ‖pt₁.2‖ ^ 2)]
      have h54 : (5 / 4 : ℝ) * ε ^ 2 ≤ 4 * (ε * (r ^ 2 + 1) * (ε * r ^ 2)) := by
        have hr2_ge : (1 / 4 : ℝ) ≤ r ^ 2 := by nlinarith only [hr1]
        have hr4 : (5 / 16 : ℝ) ≤ r ^ 2 * (r ^ 2 + 1) := by nlinarith only [hr2_ge]
        nlinarith only [hr4, sq_nonneg ε]
      have hgt_sq : (ε / 4) < ‖y₁‖ ^ 2 := by
        rw [hy₁_nsq]; nlinarith only [hamgm, h54, hε, sq_nonneg ‖pt₁.1‖, sq_nonneg ‖pt₁.2‖]
      have hsq : Real.sqrt (ε / 4) ^ 2 < ‖y₁‖ ^ 2 := by rwa [Real.sq_sqrt (by positivity)]
      nlinarith only [hsq, Real.sqrt_nonneg (ε / 4), norm_nonneg y₁]
    exact hτ₁_mem.2 ⟨y₁, ⟨hy₁_ball, hy₁_ncl⟩, hy₁_eq⟩
  -- Step 2: Apply `morse23_exact_on_segment` on `[0, tMid]`!
  have hav_mid : ∀ s ∈ Set.uIcc 0 tMid, O.Φ_N N s zA ∉ obsSet D := fun s hs => by
    rw [Set.uIcc_of_le htMid_nn] at hs
    rcases hstay s hs with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
    rw [← hy_eq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy_b))]
    exact fun hb => hy_cl (Metric.ball_subset_closedBall hb)
  have htr_mid := O.trap_N N zA tMid hzrA hFzA_ge (by linarith) (by linarith) (by linarith) hav_mid
  have hW_mid : ∀ s ∈ Set.Icc 0 tMid, O.Φ_N N s zA ∈ O.W_N N := fun s hs =>
    (htr_mid s (by rw [Set.uIcc_of_le htMid_nn]; exact hs)).2.2
  have hin_mid : ∀ s ∈ Set.Icc 0 tMid,
      O.Φ_N N s zA ∈ (D.φ p).symm '' (Metric.closedBall (0 : Euc5) (D.R p / 2) \ {0}) := fun s hs => by
    rcases hstay s hs with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
    refine ⟨y, ⟨Metric.ball_subset_closedBall hy_b, fun h0 => hy_cl ?_⟩, hy_eq⟩
    rw [h0, Metric.mem_closedBall, dist_self]; exact Real.sqrt_nonneg _
  have hex_mid := O.morse23_exact_on_segment hF_sm htMid_nn hW_mid hin_mid
  have h0_val : (prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 zA)) =
      (Real.sqrt (ε * (r ^ 2 + 1)) • α.1, Real.sqrt ε • (r • θ.1)) := by
    rw [O.ΦN_zero]; dsimp only [zA]
    rw [(D.φ p).right_inv hyA_tgt, (prodEucIso 2 3).symm_apply_apply]
  have hvA_ne : ((prodEucIso 2 3).symm (D.φ p (O.Φ_N N 0 zA))).2 ≠ 0 := by
    rw [h0_val]; intro h0; dsimp only at h0
    have hsq : ‖Real.sqrt ε • (r • θ.1)‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [hvA_sq] at hsq
    have hr2_pos : 0 < r ^ 2 := by nlinarith
    nlinarith only [hsq, hε, hr2_pos]
  -- Helper: evaluate `O.Φ_N N τ zA` for any `c ∈ [r, 1]`!
  have heval_c : ∀ (c : ℝ) (hc1 : r ≤ c) (hc2 : c ≤ 1),
      let ac : ℝ := (r / c) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1))
      let zc := (D.φ p).symm (prodEucIso 2 3
        (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1)))
      0 ≤ F zc - (v - ε) ∧ F zc - (v - ε) ≤ tMid ∧ O.Φ_N N (F zc - (v - ε)) zA = zc := by
    intro c hc1 hc2 ac zc
    have hc_pos : 0 < c := by linarith
    have hac_nn : 0 ≤ ac := mul_nonneg (div_nonneg (by linarith) hc_pos.le) (Real.sqrt_nonneg _)
    have huc_sq : ‖Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1)‖ ^ 2 = ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hac_nn, hα, mul_one, mul_pow,
        Real.sq_sqrt (by positivity)]
      dsimp only [ac]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hc2p : c ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hc_pos.ne', hc2p]
    have hvc_sq : ‖Real.sqrt ε • (c • θ.1)‖ ^ 2 = ε * c ^ 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hc_pos.le, hθ, mul_one, mul_pow,
        Real.sq_sqrt hε.le]
    have hyc_sq : ‖prodEucIso 2 3 (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1))‖ ^ 2 ≤ 3 * ε := by
      rw [prodEucIso_norm_sq, huc_sq, hvc_sq]
      have h1 : ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 ≤ ε * (r ^ 2 + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have : r ^ 2 ≤ c ^ 2 := by nlinarith only [hr1, hc1]
        have hpos : 0 ≤ ε * (r ^ 2 + 1) := by positivity
        nlinarith only [this, hpos]
      have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr1, hr2]
      have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc2]
      nlinarith only [h1, hε, hr2_le, hc2_le]
    have hyc_tgt : prodEucIso 2 3 (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1)) ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        nlinarith only [hyc_sq, hεR, hRp, hε,
          norm_nonneg (prodEucIso 2 3 (Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt ε • (c • θ.1)))]))
    have hFzc : F zc = v - ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 + ε * c ^ 2 := by
      dsimp only [zc]; rw [D.φ_quad p _ hyc_tgt, morseQuad_prodEucIso_23]
      unfold morseModel; rw [huc_sq, hvc_sq]; ring
    have hτc_nn : 0 ≤ F zc - (v - ε) := by
      rw [hFzc]
      have h1 : ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 ≤ ε * (r ^ 2 + 1) := by
        rw [div_le_iff₀ (by positivity)]
        have : r ^ 2 ≤ c ^ 2 := by nlinarith only [hr1, hc1]
        have hpos : 0 ≤ ε * (r ^ 2 + 1) := by positivity
        nlinarith only [this, hpos]
      have h2 : r ^ 2 ≤ c ^ 2 := by nlinarith only [hr1, hc1]
      nlinarith only [h1, h2, hε]
    have hτc_le : F zc - (v - ε) ≤ tMid := by
      dsimp only [tMid]; rw [hFzc, hFzTop]
      have h2 : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc2]
      have h1 : ε * r ^ 2 * (r ^ 2 + 1) ≤ ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hr_nn : 0 ≤ ε * r ^ 2 * (r ^ 2 + 1) := by positivity
        nlinarith only [h2, hr_nn]
      nlinarith only [h1, h2, hε]
    refine ⟨hτc_nn, hτc_le, ?_⟩
    set τc := F zc - (v - ε)
    have hτc_mem : τc ∈ Set.Icc 0 tMid := ⟨hτc_nn, hτc_le⟩
    have hprod := hex_mid.1 τc hτc_mem
    have hvec := hex_mid.2.2 hvA_ne τc hτc_mem
    dsimp only at hprod hvec
    rcases hin_mid τc hτc_mem with ⟨y, ⟨hy_cb, _⟩, hy_eq⟩
    have hy_tgt : y ∈ (D.φ p).target := D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith) hy_cb)
    set pt := (prodEucIso 2 3).symm y
    have hy_val : (prodEucIso 2 3).symm (D.φ p (O.Φ_N N τc zA)) = pt := by
      rw [← hy_eq, (D.φ p).right_inv hy_tgt]
    rw [h0_val, hy_val, huA_sq, hvA_sq] at hprod
    rw [h0_val, hy_val, hvA_sq] at hvec
    have hF_τc : F (O.Φ_N N τc zA) = F zc := by
      have h1 := (htr_mid τc (by rw [Set.uIcc_of_le htMid_nn]; exact hτc_mem)).2.1
      rw [hFzA] at h1; dsimp only [τc] at h1; linarith
    have hF_pt : F (O.Φ_N N τc zA) = v - ‖pt.1‖ ^ 2 + ‖pt.2‖ ^ 2 := by
      rw [← hy_eq, D.φ_quad p _ hy_tgt]
      have : y = prodEucIso 2 3 pt := ((prodEucIso 2 3).apply_symm_apply y).symm
      rw [this, morseQuad_prodEucIso_23]; unfold morseModel; ring
    -- Quadratic factoring `(‖pt.2‖² - ε c²)(‖pt.2‖² + ε r²(r²+1)/c²) = 0`!
    set A := ε * c ^ 2
    set B := ε * r ^ 2 * (r ^ 2 + 1) / c ^ 2
    have hAB_prod : A * B = ε * (r ^ 2 + 1) * (ε * r ^ 2) := by
      dsimp only [A, B]; field_simp [hc_pos.ne']
    have hAB_diff : ‖pt.2‖ ^ 2 - ‖pt.1‖ ^ 2 = A - B := by
      dsimp only [A, B]; linarith
    have hfac0 : (‖pt.2‖ ^ 2 - A) * (‖pt.2‖ ^ 2 + B) = 0 := by
      have h1 : ‖pt.2‖ ^ 2 * (‖pt.2‖ ^ 2 - (A - B)) = A * B := by
        rw [← hAB_diff, hAB_prod]; linear_combination hprod
      linear_combination h1
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hv_eq : ‖pt.2‖ ^ 2 = ε * c ^ 2 := by
      rcases mul_eq_zero.mp hfac0 with h | h
      · linarith
      · linarith [hvec.1]
    have hrat : ‖pt.2‖ ^ 2 / (ε * r ^ 2) = (c / r) ^ 2 := by
      rw [hv_eq]; field_simp [hε.ne', (show r ≠ 0 by linarith)]
    have hsq_rat : Real.sqrt (‖pt.2‖ ^ 2 / (ε * r ^ 2)) = c / r := by
      rw [hrat, Real.sqrt_sq (div_nonneg hc_pos.le (by linarith))]
    have hpt2 : pt.2 = Real.sqrt ε • (c • θ.1) := by
      rw [hvec.2.2, hsq_rat, smul_smul, smul_smul, smul_smul]
      congr 1; field_simp [(show r ≠ 0 by linarith)]
    have hpt1 : pt.1 = Real.sqrt (ε * (c ^ 2 + 1)) • (ac • α.1) := by
      rw [hvec.2.1, hsq_rat, smul_smul, smul_smul]
      congr 1
      dsimp only [ac]
      have hLHS : 1 / (c / r) * Real.sqrt (ε * (r ^ 2 + 1)) = (r / c) * Real.sqrt (ε * (r ^ 2 + 1)) := by
        field_simp [hc_pos.ne', (show r ≠ 0 by linarith)]
      rw [hLHS]
      have hsq_eq : Real.sqrt (ε * (c ^ 2 + 1)) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1)) =
          Real.sqrt (ε * (r ^ 2 + 1)) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [(show c ^ 2 + 1 ≠ 0 by positivity)]
      rw [← hsq_eq]; ring
    rw [← hy_eq]
    have hy_pt : y = prodEucIso 2 3 pt := ((prodEucIso 2 3).apply_symm_apply y).symm
    rw [hy_pt]; dsimp only [zc]; congr 1; congr 1; exact Prod.ext hpt1 hpt2
  -- Step 3: Evaluate at `c = 1` to get `O.Φ_N N tMid zA = zTop`!
  have htop : O.Φ_N N tMid zA = zTop := by
    have h1 := heval_c 1 hr2 le_rfl
    dsimp only at h1
    have hz1_eq : (D.φ p).symm (prodEucIso 2 3
        (Real.sqrt (ε * (1 ^ 2 + 1)) • (((r / 1) * Real.sqrt ((r ^ 2 + 1) / (1 ^ 2 + 1))) • α.1),
         Real.sqrt ε • ((1 : ℝ) • θ.1))) = zTop := by
      dsimp only [zTop, rawTubePt, wTop, rhoBelt]
      congr 1; congr 1; apply Prod.ext
      · have h11 : (1 : ℝ) ^ 2 + 1 = 2 := by norm_num
        rw [h11, div_one, mul_comm ε 2]
      · rw [one_smul]
    rw [hz1_eq] at h1
    exact h1.2.2
  -- Step 4: Combine `[0, tMid]` and `[tMid, b - (v - ε)]` via `up_from_tube_coords_exact`!
  have hav_all : ∀ τ ∈ Set.Icc 0 (b - (v - ε)), O.Φ_N N τ zA ∉ clObsSet D := by
    intro τ hτ
    by_cases hle : τ ≤ tMid
    · rcases hstay τ ⟨hτ.1, hle⟩ with ⟨y, ⟨hy_b, hy_cl⟩, hy_eq⟩
      rw [← hy_eq, mem_clObsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy_b))]
      exact hy_cl
    · push Not at hle
      have hzrTop : r_sm zTop < slabCut (2 * N + 2) :=
        lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
          (D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith)
            (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p wTop θ)), rfl⟩))
          (hslab_mono.monotone hNp)
      have hup := up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
        (rawTubePt_u_sq_le_16 D p wTop θ) (rawTubePt_coord_norm_sq D p wTop θ).2.1 hzrTop
      have hsplit : O.Φ_N N τ zA = O.Φ_N N (τ - tMid) zTop := by
        rw [← htop, O.ΦN_add, sub_add_cancel]
      rw [hsplit]
      exact hup.2.2.2.2.1 (τ - tMid) ⟨by linarith, by change τ - tMid ≤ b - F zTop; dsimp only [tMid]; linarith [hτ.2]⟩
  exact ⟨htMid_nn, hFzA, hzrA, hstay, htop, heval_c, hav_all⟩

/-- Radial-stretch + flared-seam map `ModelH2 → unitDisk 2 × closedBall 0 2`. -/
private def toChim (q : ModelH2) : unitDisk 2 × Metric.closedBall (0 : Euc 3) 2 :=
  let d := modelH2ToDiskCap one_pos q
  let Y' := radialStretch3 d.2.1
  have hY' : ‖Y'‖ ≤ 2 := by
    rw [norm_radialStretch3]; exact cSeam_le_two (mem_closedBall_zero_iff.mp d.2.2)
  let X' := aMax ‖Y'‖ • d.1.1
  have hX' : ‖X'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (aMax_pos (norm_nonneg Y'))]
    have h1 : aMax ‖Y'‖ ≤ 1 := aMax_le_one (norm_nonneg Y') hY'
    have h2 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
    nlinarith only [h1, h2, aMax_pos (norm_nonneg Y'), norm_nonneg d.1.1]
  (⟨X', mem_closedBall_zero_iff.mpr hX'⟩, ⟨Y', mem_closedBall_zero_iff.mpr hY'⟩)

private lemma continuous_toChim : Continuous toChim := by
  have hd : Continuous (modelH2ToDiskCap one_pos) := (modelH2ToDiskCap one_pos).continuous
  have hY' : Continuous (fun q : ModelH2 => radialStretch3 (modelH2ToDiskCap one_pos q).2.1) :=
    continuous_radialStretch3.comp (continuous_subtype_val.comp (continuous_snd.comp hd))
  have hX' : Continuous (fun q : ModelH2 =>
      aMax ‖radialStretch3 (modelH2ToDiskCap one_pos q).2.1‖ • (modelH2ToDiskCap one_pos q).1.1) :=
    (continuous_aMax.comp (continuous_norm.comp hY')).smul
      (continuous_subtype_val.comp (continuous_fst.comp hd))
  exact (hX'.subtype_mk _).prodMk (hY'.subtype_mk _)

private lemma injective_toChim : Function.Injective toChim := by
  intro q₁ q₂ hEq
  have hY_eq : radialStretch3 (modelH2ToDiskCap one_pos q₁).2.1 =
      radialStretch3 (modelH2ToDiskCap one_pos q₂).2.1 := congrArg (fun p => p.2.1) hEq
  have hd2_eq : (modelH2ToDiskCap one_pos q₁).2 = (modelH2ToDiskCap one_pos q₂).2 := by
    apply Subtype.ext
    have := congrArg radialUnstretch3 hY_eq
    rwa [radialUnstretch3_radialStretch3, radialUnstretch3_radialStretch3] at this
  have hX_eq : aMax ‖radialStretch3 (modelH2ToDiskCap one_pos q₁).2.1‖ • (modelH2ToDiskCap one_pos q₁).1.1 =
      aMax ‖radialStretch3 (modelH2ToDiskCap one_pos q₂).2.1‖ • (modelH2ToDiskCap one_pos q₂).1.1 :=
    congrArg (fun p => p.1.1) hEq
  rw [hY_eq] at hX_eq
  have hd1_eq : (modelH2ToDiskCap one_pos q₁).1 = (modelH2ToDiskCap one_pos q₂).1 :=
    Subtype.ext (smul_right_injective (Euc 2) (aMax_pos (norm_nonneg _)).ne' hX_eq)
  exact (modelH2ToDiskCap one_pos).injective (Prod.ext hd1_eq hd2_eq)

private lemma mem_range_toChim (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2) :
    (X', Y') ∈ Set.range toChim ↔ ‖X'.1‖ ≤ aMax ‖Y'.1‖ := by
  constructor
  · rintro ⟨q, hq⟩
    have hX_eq : aMax ‖radialStretch3 (modelH2ToDiskCap one_pos q).2.1‖ • (modelH2ToDiskCap one_pos q).1.1 = X'.1 :=
      congrArg (fun p => p.1.1) hq
    have hY_eq : radialStretch3 (modelH2ToDiskCap one_pos q).2.1 = Y'.1 :=
      congrArg (fun p => p.2.1) hq
    rw [← hX_eq, hY_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (aMax_pos (norm_nonneg Y'.1))]
    have h1 : ‖(modelH2ToDiskCap one_pos q).1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos q).1.2
    nlinarith only [h1, aMax_pos (norm_nonneg Y'.1)]
  · intro hle
    let Y : unitDisk 3 := ⟨radialUnstretch3 Y'.1, by
      change radialUnstretch3 Y'.1 ∈ Metric.closedBall (0 : Euc 3) 1
      rw [mem_closedBall_zero_iff, norm_radialUnstretch3]
      exact rOfC_le_one (mem_closedBall_zero_iff.mp Y'.2)⟩
    let X0 : unitDisk 2 := ⟨(aMax ‖Y'.1‖)⁻¹ • X'.1, by
      change (aMax ‖Y'.1‖)⁻¹ • X'.1 ∈ Metric.closedBall (0 : Euc 2) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (aMax_pos (norm_nonneg Y'.1)))]
      rw [inv_mul_le_iff₀ (aMax_pos (norm_nonneg Y'.1)), mul_one]; exact hle⟩
    refine ⟨(modelH2ToDiskCap one_pos).symm (X0, Y), ?_⟩
    ext1
    · apply Subtype.ext
      change aMax ‖radialStretch3 ((modelH2ToDiskCap one_pos ((modelH2ToDiskCap one_pos).symm (X0, Y))).2.1)‖ •
        ((modelH2ToDiskCap one_pos ((modelH2ToDiskCap one_pos).symm (X0, Y))).1.1) = X'.1
      rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
      dsimp only [Y, X0]
      rw [radialStretch3_radialUnstretch3, smul_smul, mul_inv_cancel₀ (aMax_pos (norm_nonneg Y'.1)).ne', one_smul]
    · apply Subtype.ext
      change radialStretch3 ((modelH2ToDiskCap one_pos ((modelH2ToDiskCap one_pos).symm (X0, Y))).2.1) = Y'.1
      rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
      exact radialStretch3_radialUnstretch3 Y'.1

private lemma obsSet_subset_iUnion_rawHandle2
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b) :
    obsSet D ⊆ ⋃ q : CritInStrip5D F a b, rawHandle2 D q := by
  rintro x' hobs
  rcases Set.mem_iUnion.mp hobs with ⟨q, y, hyb, rfl⟩
  refine Set.mem_iUnion.mpr ⟨q, y, ⟨(prodEucIso 2 3).symm y, ?_, (prodEucIso 2 3).apply_symm_apply y⟩, rfl⟩
  have hny : ‖y‖ ^ 2 < D.ε q / 4 := by
    have h1 : ‖y‖ < Real.sqrt (D.ε q / 4) := by simpa [Metric.mem_ball, dist_zero_right] using hyb
    have h2 : ‖y‖ ^ 2 < Real.sqrt (D.ε q / 4) ^ 2 := by nlinarith only [h1, norm_nonneg y, Real.sqrt_nonneg (D.ε q / 4)]
    rwa [Real.sq_sqrt (div_nonneg (D.ε_pos q).le (by norm_num))] at h2
  have hsp : ‖((prodEucIso 2 3).symm y).1‖ ^ 2 + ‖((prodEucIso 2 3).symm y).2‖ ^ 2 = ‖y‖ ^ 2 := by
    have := prodEucIso_norm_sq ((prodEucIso 2 3).symm y); rw [(prodEucIso 2 3).apply_symm_apply] at this; exact this.symm
  exact ⟨by unfold morseModel; linarith [sq_nonneg ‖((prodEucIso 2 3).symm y).1‖, sq_nonneg ‖((prodEucIso 2 3).symm y).2‖, D.ε_pos q],
    by linarith [sq_nonneg ‖((prodEucIso 2 3).symm y).1‖, D.ε_pos q]⟩

/-- Ambient-valued handle map `ModelH2 → X`. -/
private def h2MapX
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} {slabCut δ_wall : ℕ → ℝ} {a v : ℝ} (b : ℝ)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b) (q : ModelH2) : X :=
  chimneyPoint b D O p (toChim q).1 (toChim q).2

private lemma h2MapX_F_eq_b_iff
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D) (p : CritInStrip5D F a b) (q : ModelH2) :
    F (h2MapX b D O p q) = b ↔ q.1 ∈ ModelBelt2 := by
  constructor
  · intro hFb
    have hd2_le : ‖(modelH2ToDiskCap one_pos q).2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos q).2.2
    have hY'_le : ‖(toChim q).2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp (toChim q).2.2
    have hY'_eq2 : ‖(toChim q).2.1‖ = 2 := by
      by_contra hne
      have hlt2 : ‖(toChim q).2.1‖ < 2 := lt_of_le_of_ne hY'_le hne
      by_cases hle1 : ‖(toChim q).2.1‖ ≤ 1
      · have hF_le := (rawHandle2_F_bounds D p (chimneyPoint_mem_rawHandle2_of_le_one D O p (toChim q).1 (toChim q).2 hle1)).2
        have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
        unfold h2MapX at hFb
        linarith [D.ε_pos p]
      · push Not at hle1
        have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p (toChim q).1 (toChim q).2 hle1.le (N := D.slabOf p) (by omega)
        let θ' : unitSphere 3 := ⟨(1 / ‖(toChim q).2.1‖) • (toChim q).2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨(toChim q).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim q).1.2])⟩
        have hFz_lt : F (rawTubePt D p w' θ') < b := by
          have hFz := F_rawTubePt D p w' θ'
          have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
          rw [hFz]; nlinarith only [hε2, sq_nonneg ‖w'.1‖, D.ε_pos p, hvb]
        unfold h2MapX at hFb
        rw [hs.2.1] at hFb
        nlinarith only [hFb, hlt2, hFz_lt]
    have hc2 : cSeam ‖(modelH2ToDiskCap one_pos q).2.1‖ = 2 := by
      rw [← norm_radialStretch3]; exact hY'_eq2
    have hd2_1 : ‖(modelH2ToDiskCap one_pos q).2.1‖ = 1 := by
      unfold cSeam at hc2; split_ifs at hc2 <;> linarith
    exact (modelH2ToDiskCap_mem_ModelBelt2 one_pos q).mp (mem_sphere_zero_iff_norm.mpr hd2_1)
  · intro hB
    have hd2 : ‖(modelH2ToDiskCap one_pos q).2.1‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelBelt2 one_pos q).mpr hB)
    have hY'_norm : ‖(toChim q).2.1‖ = 2 := by
      change ‖radialStretch3 (modelH2ToDiskCap one_pos q).2.1‖ = 2
      rw [norm_radialStretch3, hd2, cSeam_one]
    have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p (toChim q).1 (toChim q).2 (by rw [hY'_norm]; norm_num) (N := D.slabOf p) (by omega)
    unfold h2MapX
    have hF1 := hs.2.1
    rw [hF1]
    set w' : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨(toChim q).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim q).1.2])⟩
    set θ' : unitSphere 3 := ⟨(1 / ‖(toChim q).2.1‖) • (toChim q).2.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (by rw [hY'_norm]; norm_num)), one_div, inv_mul_cancel₀ (by rw [hY'_norm]; norm_num)]⟩
    set z := rawTubePt D p w' θ'
    change F z + (‖(toChim q).2.1‖ - 1) * (b - F z) = b
    rw [hY'_norm]; ring

private lemma h2MapX_belt_val
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) (q : ModelBelt2) :
    h2MapX b D O p ⟨q.1, q.2.1⟩ = (T.belt2Map p q).1 := by
  have hd2 : ‖(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2)
  have hY' : radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1 =
      (2 : ℝ) • (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1 := radialStretch3_eq_two_smul hd2
  have hY'_norm : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ = 2 := by
    change ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ = 2
    rw [norm_radialStretch3, hd2, cSeam_one]
  unfold h2MapX
  rw [T.belt2Map_eq_loTube p q, T.loTube_val p]
  unfold chimneyPoint
  rw [dite_eq_right (by linarith [hY'_norm])]
  let θ' : unitSphere 3 := ⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos (by rw [hY'_norm]; norm_num)), one_div, inv_mul_cancel₀ (by rw [hY'_norm]; norm_num)]⟩
  let w' : Metric.closedBall (0 : Euc 2) 2 :=
    ⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩
  have hθ_eq : θ' =
      ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
       (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩ := by
    apply Subtype.ext
    change (1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1 = _
    rw [hY'_norm, hY', smul_smul]; norm_num
  have hw_eq : w' =
      ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1,
       mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2])⟩ := by
    apply Subtype.ext
    change aMax ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ • (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1 = _
    have h2 : ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1‖ = 2 := hY'_norm
    rw [h2, aMax_two, one_smul]
  change O.Φ_ext ((‖(toChim ⟨q.1, q.2.1⟩).2.1‖ - 1) * (b - F (rawTubePt D p w' θ'))) (rawTubePt D p w' θ') = _
  rw [hY'_norm, hθ_eq, hw_eq]
  norm_num

/-- **Complete Pure 2-Handle Strip Package (`Morse2LayerPackage5D`)**:
Constructs `Lower2HandleCobordism5D` on `{x : X // a ≤ F x ∧ F x ≤ b}` with `lo.attach2`,
`lo.belt2`, and `T.loFlow` matching `T` **identically**, together with ALL six lower axioms of
`Regular23HandleCobordism5D` and uniform odd/even wall trapping on `collarLo` and `H2 p`! -/
structure Morse2LayerPackage5D
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {slabCut δ_wall : ℕ → ℝ} {a v b : ℝ}
    (hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x)
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D)
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O) where
  lo : Lower2HandleCobordism5D {x : X // a ≤ F x ∧ F x ≤ b}
    {x : X // F x = a} {x : X // F x = b} (CritInStrip5D F a b)
  topEmb_val : ∀ y : {x : X // F x = b}, (lo.topEmb y).1 = y.1
  attach2_val : ∀ (p : CritInStrip5D F a b) (q : ModelA2),
    (lo.attach2 p q).1 = T.attach2Map p q
  belt2_eq : lo.belt2 = T.belt2Map
  collarLo_bot_val : ∀ x : {x : X // F x = a},
    (lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = x.1
  loFlow_collar : ∀ (m : ((⋃ p, T.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set {x : X // F x = a})),
    lo.topEmb (T.loFlow m).1 = (lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
  lo_inter_collar_H2 : ∀ (p : CritInStrip5D F a b) (m : {x : X // F x = a})
    (t : Set.Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (lo.collarLoHomeo.symm (m, t)).1 = ((lo.h2Chart p).symm q).1 →
      ∃ hA : q.1 ∈ ModelA2, t.1 = 1 / 3 ∧ m = (lo.attach2 p ⟨q.1, hA⟩).1
  lo_inter_top_collar : ∀ (m₀ : {x : X // F x = a}) (t : Set.Icc (0 : ℝ) (1 / 3))
    (m : {x : X // F x = b}),
    (lo.collarLoHomeo.symm (m₀, t)).1 = lo.topEmb m →
      t.1 = 1 / 3 ∧
      ∃ hm₀ : m₀ ∈ (⋃ p, T.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ,
        m = (T.loFlow ⟨m₀, hm₀⟩).1
  lo_inter_top_H2 : ∀ (p : CritInStrip5D F a b) (m : {x : X // F x = b}) (q : ModelH2),
    lo.topEmb m = ((lo.h2Chart p).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt2, m = lo.belt2 p ⟨q.1, hB⟩
  collarLo_slab_upper : ∀ (x : {x : X // F x = a}) (t : Set.Icc (0 : ℝ) (1 / 3)) (m : ℕ),
    r_sm x.1 < slabCut (2 * m + 1) → r_sm (lo.collarLoHomeo.symm (x, t)).1.1 < slabCut (2 * m + 1)
  collarLo_slab_lower : ∀ (x : {x : X // F x = a}) (t : Set.Icc (0 : ℝ) (1 / 3)) (m : ℕ),
    slabCut (2 * m) < r_sm x.1 → slabCut (2 * m) < r_sm (lo.collarLoHomeo.symm (x, t)).1.1
  h2_slab_upper : ∀ (p : CritInStrip5D F a b) (q : ModelH2) (m : ℕ),
    D.slabOf p ≤ 2 * m + 1 → r_sm ((lo.h2Chart p).symm q).1.1 < slabCut (2 * m + 1)
  h2_slab_lower : ∀ (p : CritInStrip5D F a b) (q : ModelH2) (m : ℕ),
    2 * m + 1 ≤ D.slabOf p → slabCut (2 * m) < r_sm ((lo.h2Chart p).symm q).1.1

set_option maxHeartbeats 2400000 in
private lemma seam_flow_exact_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) (q : ModelA2) :
    let z_s : X := h2MapX b D O p ⟨q.1, q.2.1⟩
    let x_a : {x : X // F x = a} := T.attach2Map p q
    a < F z_s ∧ F z_s ≤ b ∧
    (∀ N : ℕ, r_sm x_a.1 < slabCut (2 * N + 2) →
      (∀ τ ∈ Set.Icc 0 (F z_s - a), O.Φ_N N τ x_a.1 ∉ clObsSet D) ∧
      O.Φ_N N (F z_s - a) x_a.1 = z_s ∧
      (∀ τ ∈ Set.Ico 0 (F z_s - a), O.Φ_N N τ x_a.1 ∉ ⋃ p', Set.range (h2MapX b D O p'))) := by
  intro z_s x_a
  have hεp : 0 < D.ε p := D.ε_pos p
  let d := modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩
  have hd1_norm : ‖d.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelA2 one_pos ⟨q.1, q.2.1⟩).mpr q.2)
  have hd2_le : ‖d.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2.2
  let r : ℝ := ‖d.2.1‖
  have hzA_eq : rawAttachPt D p q =
      (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • d.1.1, Real.sqrt (D.ε p) • d.2.1)) := by
    unfold rawAttachPt stdHandle23HomeoModelH2Cap
    simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
    rfl
  have hFzA : F (rawAttachPt D p q) = v - D.ε p := F_rawAttachPt D p q
  have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
  have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
  have hva_pos : a < v - D.ε p := by linarith [D.ε_pos p]
  have hFz_Icc : a ≤ F z_s ∧ F z_s ≤ b := chimneyPoint_F_mem_Icc hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2
  -- Split by `r ≤ 1/2` vs `1/2 < r ≤ 1`:
  by_cases hr_half : r ≤ 1 / 2
  · -- `r ≤ 1/2`: `z_s = rawAttachPt D p q`, `F z_s = v - D.ε p`!
    have hzs_eq : z_s = rawAttachPt D p q := by
      have hY' : radialStretch3 d.2.1 = d.2.1 := by unfold radialStretch3; rw [ite_eq_left hr_half]
      have hA1 : aMax ‖radialStretch3 d.2.1‖ = 1 := by rw [hY']; exact aMax_of_le_half hr_half
      have hY'_le1 : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 := by change ‖radialStretch3 d.2.1‖ ≤ 1; rw [hY']; linarith
      unfold z_s h2MapX
      rw [chimneyPoint_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_le1]
      unfold rawAttachPt stdHandle23HomeoModelH2Cap
      simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
      have hP : ((toChim ⟨q.1, q.2.1⟩).1,
          (⟨(toChim ⟨q.1, q.2.1⟩).2.1, mem_closedBall_zero_iff.mpr hY'_le1⟩ : unitDisk 3)) = d := by
        apply Prod.ext
        · apply Subtype.ext; change aMax ‖radialStretch3 d.2.1‖ • d.1.1 = d.1.1; rw [hA1, one_smul]
        · apply Subtype.ext; change radialStretch3 d.2.1 = d.2.1; exact hY'
      rw [hP]
    have hFzs : F z_s = v - D.ε p := by rw [hzs_eq]; exact hFzA
    refine ⟨by linarith, hFz_Icc.2, ?_⟩
    intro N hxN
    let M : ℕ := max N (D.slabOf p)
    have hzA_r : r_sm (rawAttachPt D p q) < slabCut (2 * M + 2) := by
      have hmem : rawAttachPt D p q ∈ rawHandle2 D p :=
        ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩
      rcases rawHandle2_sub_halfBall D p hmem with ⟨u, hu, hu_eq⟩
      exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
        (D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩))
        (hslab_mono.monotone (by omega))
    have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzA_r
    have hx_eq_M : x_a.1 = O.Φ_N M (a - (v - D.ε p)) (rawAttachPt D p q) := by
      dsimp only [x_a]; rw [T.attach2Map_val p q]
      exact O.Φ_ext_eq_N M (rawAttachPt D p q) (a - (v - D.ε p)) hzA_r
        (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
        (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
        (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
        _ Set.right_mem_uIcc
    have hav_M : ∀ τ ∈ Set.Icc 0 (v - D.ε p - a), O.Φ_N M τ x_a.1 ∉ clObsSet D := fun τ hτ => by
      rw [hx_eq_M, O.ΦN_add]
      exact hdn.2.1 (τ + (a - (v - D.ε p))) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hagree := O.agree_N M N x_a.1 (v - D.ε p - a)
      (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega))) hxN
      (by rw [x_a.2]) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith [D.ε_pos p])
      (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hav_M s hs (obsSet_subset_clObsSet D h))
    refine ⟨fun τ hτ => ?_, ?_, fun τ hτ => ?_⟩
    · rw [hFzs] at hτ
      rw [← hagree τ (by rw [Set.uIcc_of_le (by linarith)]; exact hτ)]
      exact hav_M τ hτ
    · rw [hFzs, ← hagree (v - D.ε p - a) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, le_rfl⟩),
        hx_eq_M, O.ΦN_add, show v - D.ε p - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero, hzs_eq]
    · rw [hFzs] at hτ
      rw [← hagree τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le⟩), hx_eq_M, O.ΦN_add]
      rintro ⟨_, ⟨p', rfl⟩, q', hq'_eq⟩
      have hF_pt : F (O.Φ_N M (τ + (a - (v - D.ε p))) (rawAttachPt D p q)) = a + τ := by
        have htr := O.trap_N M (rawAttachPt D p q) (a - (v - D.ε p)) hzA_r
          (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
          (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
          (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
          (τ + (a - (v - D.ε p))) (by rw [Set.uIcc_of_ge hdn.1]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        rw [htr.2.1, hFzA]; ring
      -- Can it be in `chimney p'`? Check `‖Y'‖ ≤ 1` (`rawHandle2 D p'`) vs `‖Y'‖ > 1`!
      let pr := toChim q'
      by_cases hY' : ‖pr.2.1‖ ≤ 1
      · have hmH : O.Φ_N M (τ + (a - (v - D.ε p))) (rawAttachPt D p q) ∈ rawHandle2 D p' :=
          hq'_eq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 pr.2 hY'
        by_cases hpp' : p' = p
        · subst hpp'
          exact hdn.2.2.2 (τ + (a - (v - D.ε p'))) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ hmH
        · exact hdn.2.2.1 (τ + (a - (v - D.ε p))) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ p' hpp' hmH
      · push Not at hY'
        -- Wait: if `O.Φ_N M s (rawAttachPt D p q) = chimneyPoint p' pr.1 pr.2` with `‖pr.2‖ > 1`,
        -- flowing DOWN from `chimneyPoint p' pr.1 pr.2` by `(‖pr.2‖ - 1) * (b - F z')` hits `rawTubePt D p' ∈ rawHandle2 D p'`
        -- at a time strictly LESS than `s` (hence STILL in `[a - (v - ε), 0)`), contradicting `hdn.2.2`!
        let M' : ℕ := max M (D.slabOf p')
        have hs' := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p' pr.1 pr.2 hY'.le (N := M') (by omega)
        let θ' : unitSphere 3 := ⟨(1 / ‖pr.2.1‖) • pr.2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨pr.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp pr.1.2])⟩
        let z' := rawTubePt D p' w' θ'
        let τ' := (‖pr.2.1‖ - 1) * (b - F z')
        have hFz'_Icc := F_rawTubePt_mem_Icc D p' w' θ'
        have hτ'_pos : 0 < τ' := by
          have hFz'_lt : F z' < b := by
            have hFz' := F_rawTubePt D p' w' θ'
            have hε2' : D.ε p' ≤ (b - v) / 4000 := (D.ε_le_gap p').trans (by linarith [min_le_right (v - a) (b - v)])
            nlinarith only [hFz', hε2', sq_nonneg ‖w'.1‖, D.ε_pos p', hvb]
          exact mul_pos (by linarith) (by linarith)
        have hagree' := O.agree_N M M' (rawAttachPt D p q) (a - (v - D.ε p)) hzA_r
          (lt_of_lt_of_le hzA_r (hslab_mono.monotone (by omega)))
          (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
          (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
          (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
        have hEqM' : O.Φ_N M' (τ + (a - (v - D.ε p))) (rawAttachPt D p q) = O.Φ_N M' τ' z' := by
          rw [← hagree' _ (by rw [Set.uIcc_of_ge hdn.1]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩),
            ← hq'_eq]
          exact hs'.1
        have hz'_eq : z' = O.Φ_N M' (τ + (a - (v - D.ε p)) - τ') (rawAttachPt D p q) := by
          have h1 := congrArg (O.Φ_N M' (-τ')) hEqM'
          rw [O.ΦN_add, O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h1
          rw [← h1]; congr 1; ring
        have hFz'_eq : F z' = a + τ - τ' := by
          have h1 := hs'.2.1; change F (h2MapX b D O p' q') = F z' + τ' at h1
          rw [hq'_eq, hF_pt] at h1; linarith
        have htime_ge : a - (v - D.ε p) ≤ τ + (a - (v - D.ε p)) - τ' := by linarith [hFz'_Icc.1]
        have htime_lt : τ + (a - (v - D.ε p)) - τ' < 0 := by linarith [hτ.2]
        have hz'_in_H : z' ∈ rawHandle2 D p' := by
          have hY1 : ‖(⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ : Metric.closedBall (0 : Euc 3) 2).1‖ = 1 :=
            mem_sphere_zero_iff_norm.mp θ'.2
          have hz'_ch := chimneyPoint_eq_rawTubePt_of_norm_eq_one D O p' pr.1
            ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ hY1
          have hz'_eq_ch : z' = chimneyPoint b D O p' pr.1
              ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ := by
            rw [hz'_ch]
          rw [hz'_eq_ch]
          exact chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 _ hY1.le
        have hzA_r' : r_sm (rawAttachPt D p q) < slabCut (2 * M' + 2) :=
          lt_of_lt_of_le hzA_r (hslab_mono.monotone (by omega))
        have hdn' := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzA_r'
        by_cases hpp' : p' = p
        · subst hpp'; exact hdn'.2.2.2 _ ⟨htime_ge, htime_lt⟩ (hz'_eq ▸ hz'_in_H)
        · exact hdn'.2.2.1 _ ⟨htime_ge, htime_lt.le⟩ p' hpp' (hz'_eq ▸ hz'_in_H)
  · -- `1/2 < r ≤ 1`: use `outer_attach_flowline_exact`!
    push Not at hr_half
    have hr_pos : 0 < r := by linarith
    let α : unitSphere 2 := ⟨d.1.1, mem_sphere_zero_iff_norm.mpr hd1_norm⟩
    let θ : unitSphere 3 := ⟨(1 / r) • d.2.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos hr_pos), one_div, inv_mul_cancel₀ hr_pos.ne']⟩
    have hd2_eq : d.2.1 = r • θ.1 := by
      dsimp only [θ]; rw [smul_smul, mul_one_div_cancel hr_pos.ne', one_smul]
    have hzs_F_ge : v - D.ε p ≤ F z_s := by
      unfold z_s h2MapX
      by_cases hY' : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1
      · exact (rawHandle2_F_bounds D p (chimneyPoint_mem_rawHandle2_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY')).1
      · push Not at hY'
        have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'.le (N := D.slabOf p) (by omega)
        rw [hs.2.1]
        let θ' : unitSphere 3 := ⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩
        have hFz := F_rawTubePt D p w' θ'
        have hw1 : ‖w'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2
        have hwsq : ‖w'.1‖ ^ 2 ≤ 1 := by nlinarith only [hw1, norm_nonneg w'.1]
        nlinarith only [hFz, hwsq, hs.2.2.1, D.ε_pos p]
    refine ⟨by linarith, hFz_Icc.2, ?_⟩
    intro N hxN
    let M : ℕ := max N (D.slabOf p)
    have hout := outer_attach_flowline_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p α θ hr_half.le hd2_le (N := M) (by omega)
    have hzA_eq' : rawAttachPt D p q =
        (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1))) := by
      rw [hzA_eq, hd2_eq]
    have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q
      (hzA_eq'.symm ▸ hout.2.2.1)
    have hx_eq_M : x_a.1 = O.Φ_N M (a - (v - D.ε p)) (rawAttachPt D p q) := by
      dsimp only [x_a]; rw [T.attach2Map_val p q]
      exact O.Φ_ext_eq_N M (rawAttachPt D p q) (a - (v - D.ε p)) (hzA_eq'.symm ▸ hout.2.2.1)
        (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
        (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
        (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
        _ Set.right_mem_uIcc
    -- Full flowline from `x_a` to `b` avoids `clObsSet D`!
    have hav_full_M : ∀ τ ∈ Set.Icc 0 (b - a), O.Φ_N M τ x_a.1 ∉ clObsSet D := fun τ hτ => by
      rw [hx_eq_M, O.ΦN_add]
      by_cases hle : τ + (a - (v - D.ε p)) ≤ 0
      · exact hdn.2.1 _ ⟨by linarith [hτ.1], hle⟩
      · push Not at hle
        rw [hzA_eq']
        exact hout.2.2.2.2.2.2 _ ⟨hle.le, by linarith [hτ.2]⟩
    -- Show `O.Φ_N M (F z_s - (v - D.ε p)) (rawAttachPt D p q) = z_s`!
    have hzs_on_flow : O.Φ_N M (F z_s - (v - D.ε p)) (rawAttachPt D p q) = z_s := by
      have hY'_norm : ‖radialStretch3 d.2.1‖ = 3 * r - 1 := by
        rw [norm_radialStretch3]; unfold cSeam; rw [if_neg (not_le.mpr hr_half)]
      have hY'_eq : radialStretch3 d.2.1 = (3 * r - 1) • θ.1 := by
        unfold radialStretch3; rw [if_neg (not_le.mpr hr_half)]
        dsimp only [θ]; rw [smul_smul]; congr 1
        have hr_def : ‖d.2.1‖ = r := rfl
        rw [hr_def]; field_simp [hr_pos.ne']
      by_cases hr23 : r ≤ 2 / 3
      · -- `3*r - 1 ∈ (1/2, 1]`: `z_s` is inside `rawHandle2 D p`, direct from `hout.2.2.2.2.2.1`!
        have hc1 : r ≤ 3 * r - 1 := by linarith
        have hc2 : 3 * r - 1 ≤ 1 := by linarith
        have hev := hout.2.2.2.2.2.1 (3 * r - 1) hc1 hc2
        have hzs_match : z_s = (D.φ p).symm (prodEucIso 2 3
            (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
              (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1),
             Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1))) := by
          have hY'_le1 : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 := by change ‖radialStretch3 d.2.1‖ ≤ 1; rw [hY'_norm]; linarith
          unfold z_s h2MapX
          rw [chimneyPoint_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_le1]
          apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
          change (Real.sqrt (D.ε p * (‖radialStretch3 d.2.1‖ ^ 2 + 1)) • (aMax ‖radialStretch3 d.2.1‖ • d.1.1),
            Real.sqrt (D.ε p) • radialStretch3 d.2.1) = _
          have ha_eq : aMax (3 * r - 1) = (r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1)) := by
            unfold aMax
            rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
            have hs : (3 * r - 1 + 1) / 3 = r := by ring
            rw [hs]
          rw [hY'_norm, hY'_eq, ha_eq]
        rw [hzs_match, hzA_eq']
        exact hev.2.2
      · -- `2/3 < r ≤ 1`: `3*r - 1 ∈ (1, 2]`, `z_s` is in the chimney above `zTop = O.Φ_N M tMid zA`!
        push Not at hr23
        have hY'_gt1 : 1 < ‖radialStretch3 d.2.1‖ := by rw [hY'_norm]; linarith
        have hs_chim := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_gt1.le (N := M) (by omega)
        let wTop : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨rhoBelt r • α.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (rhoBelt_nonneg hr_pos.le), mem_sphere_zero_iff_norm.mp α.2, mul_one]
            linarith [rhoBelt_le_one hr_pos.le hd2_le]⟩
        have ha_eq : aMax (3 * r - 1) = rhoBelt r := (rhoBelt_eq_aMax hr23.le).symm
        have hθ_match : (⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos (by change 0 < ‖radialStretch3 d.2.1‖; linarith)),
              one_div, inv_mul_cancel₀ (by change ‖radialStretch3 d.2.1‖ ≠ 0; linarith)]⟩ : unitSphere 3) = θ := by
          apply Subtype.ext; change (1 / ‖radialStretch3 d.2.1‖) • radialStretch3 d.2.1 = θ.1
          rw [hY'_norm, hY'_eq, smul_smul, one_div_mul_cancel (by linarith), one_smul]
        have hw_match : (⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr
            (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩ :
            Metric.closedBall (0 : Euc 2) 2) = wTop := by
          apply Subtype.ext; change aMax ‖radialStretch3 d.2.1‖ • d.1.1 = rhoBelt r • α.1
          rw [hY'_norm, ha_eq]
        have hnorm_sub : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ - 1 = 3 * r - 2 := by
          change ‖radialStretch3 d.2.1‖ - 1 = 3 * r - 2; rw [hY'_norm]; ring
        have hzs_eq_Φ : z_s = O.Φ_N M ((3 * r - 2) * (b - F (rawTubePt D p wTop θ))) (rawTubePt D p wTop θ) := by
          change chimneyPoint b D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 = _
          rw [hs_chim.1, hnorm_sub, hθ_match, hw_match]
        have hFzs_eq : F z_s = F (rawTubePt D p wTop θ) + (3 * r - 2) * (b - F (rawTubePt D p wTop θ)) := by
          have h1 := hs_chim.2.1
          change F z_s = _ at h1
          rwa [hnorm_sub, hθ_match, hw_match] at h1
        calc O.Φ_N M (F z_s - (v - D.ε p)) (rawAttachPt D p q)
            = O.Φ_N M (((3 * r - 2) * (b - F (rawTubePt D p wTop θ))) +
                (F (rawTubePt D p wTop θ) - (v - D.ε p))) (rawAttachPt D p q) := by
              rw [hFzs_eq]; congr 1; ring
          _ = O.Φ_N M ((3 * r - 2) * (b - F (rawTubePt D p wTop θ)))
                (O.Φ_N M (F (rawTubePt D p wTop θ) - (v - D.ε p)) (rawAttachPt D p q)) :=
              (O.ΦN_add _ _ _ _).symm
          _ = z_s := by rw [hzA_eq', hout.2.2.2.2.1, ← hzs_eq_Φ]
    have hagree := O.agree_N M N x_a.1 (b - a)
      (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega))) hxN
      (by rw [x_a.2]) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith)
      (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hav_full_M s hs (obsSet_subset_clObsSet D h))
    refine ⟨fun τ hτ => ?_, ?_, fun τ hτ => ?_⟩
    · rw [← hagree τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.trans (by linarith)⟩)]
      exact hav_full_M τ ⟨hτ.1, hτ.2.trans (by linarith)⟩
    · rw [← hagree (F z_s - a) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩),
        hx_eq_M, O.ΦN_add, show F z_s - a + (a - (v - D.ε p)) = F z_s - (v - D.ε p) by ring]
      exact hzs_on_flow
    · -- Show `O.Φ_N N τ x_a.1 ∉ ⋃ p', Set.range (h2Map p')` for `0 ≤ τ < F z_s - a`!
      rw [← hagree τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le.trans (by linarith)⟩)]
      rintro ⟨_, ⟨p', rfl⟩, q', hq'_eq⟩
      have hF_τ : F (O.Φ_N M τ x_a.1) = a + τ := by
        have htr := O.trap_N M x_a.1 (b - a) (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega)))
          (by rw [x_a.2]) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith) (by rw [x_a.2]; linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hav_full_M s hs (obsSet_subset_clObsSet D h))
          τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le.trans (by linarith)⟩)
        rw [htr.2.1, x_a.2]
      -- Case A: `a + τ < v - D.ε p`: same backward argument as `r ≤ 1/2`!
      -- Case B: `v - D.ε p ≤ a + τ < F z_s`: `O.Φ_N M τ x_a.1` is ALREADY in `chimney p` with `‖X'‖ > aMax ‖Y'‖`!
      by_cases hlt_v : a + τ < v - D.ε p
      · -- Below `v - D.ε p`: same contradiction with `hdn`!
        rw [hx_eq_M, O.ΦN_add] at hq'_eq
        let pr := toChim q'
        by_cases hY' : ‖pr.2.1‖ ≤ 1
        · have hmH : O.Φ_N M (τ + (a - (v - D.ε p))) (rawAttachPt D p q) ∈ rawHandle2 D p' :=
            hq'_eq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 pr.2 hY'
          by_cases hpp' : p' = p
          · subst hpp'; exact hdn.2.2.2 _ ⟨by linarith [hτ.1], by linarith⟩ hmH
          · exact hdn.2.2.1 _ ⟨by linarith [hτ.1], by linarith⟩ p' hpp' hmH
        · push Not at hY'
          let M' : ℕ := max M (D.slabOf p')
          have hs' := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
            O p' pr.1 pr.2 hY'.le (N := M') (by omega)
          let θ' : unitSphere 3 := ⟨(1 / ‖pr.2.1‖) • pr.2.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
          let w' : Metric.closedBall (0 : Euc 2) 2 :=
            ⟨pr.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp pr.1.2])⟩
          let z' := rawTubePt D p' w' θ'
          let τ' := (‖pr.2.1‖ - 1) * (b - F z')
          have hFz'_Icc := F_rawTubePt_mem_Icc D p' w' θ'
          have hτ'_pos : 0 < τ' := by
            have hFz'_lt : F z' < b := by
              have hFz' := F_rawTubePt D p' w' θ'
              have hε2' : D.ε p' ≤ (b - v) / 4000 := (D.ε_le_gap p').trans (by linarith [min_le_right (v - a) (b - v)])
              nlinarith only [hFz', hε2', sq_nonneg ‖w'.1‖, D.ε_pos p', hvb]
            exact mul_pos (by linarith) (by linarith)
          have hagree' := O.agree_N M M' (rawAttachPt D p q) (a - (v - D.ε p)) (hzA_eq'.symm ▸ hout.2.2.1)
            (lt_of_lt_of_le (hzA_eq'.symm ▸ hout.2.2.1) (hslab_mono.monotone (by omega)))
            (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
            (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
            (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
          have hEqM' : O.Φ_N M' (τ + (a - (v - D.ε p))) (rawAttachPt D p q) = O.Φ_N M' τ' z' := by
            rw [← hagree' _ (by rw [Set.uIcc_of_ge hdn.1]; exact ⟨by linarith [hτ.1], by linarith⟩), ← hq'_eq]
            exact hs'.1
          have hz'_eq : z' = O.Φ_N M' (τ + (a - (v - D.ε p)) - τ') (rawAttachPt D p q) := by
            have h1 := congrArg (O.Φ_N M' (-τ')) hEqM'
            rw [O.ΦN_add, O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h1
            rw [← h1]; congr 1; ring
          have hFz'_eq : F z' = a + τ - τ' := by
            have h1 := hs'.2.1; change F (h2MapX b D O p' q') = F z' + τ' at h1
            rw [← O.ΦN_add, ← hx_eq_M] at hq'_eq
            rw [hq'_eq, hF_τ] at h1; linarith
          have hz'_in_H : z' ∈ rawHandle2 D p' := by
            have hY1 : ‖(⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ : Metric.closedBall (0 : Euc 3) 2).1‖ = 1 :=
              mem_sphere_zero_iff_norm.mp θ'.2
            have hz'_ch := chimneyPoint_eq_rawTubePt_of_norm_eq_one D O p' pr.1
              ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ hY1
            have hz'_eq_ch : z' = chimneyPoint b D O p' pr.1
                ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ := by
              rw [hz'_ch]
            rw [hz'_eq_ch]
            exact chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 _ hY1.le
          have hzA_r' : r_sm (rawAttachPt D p q) < slabCut (2 * M' + 2) :=
            lt_of_lt_of_le (hzA_eq'.symm ▸ hout.2.2.1) (hslab_mono.monotone (by omega))
          have hdn' := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzA_r'
          by_cases hpp' : p' = p
          · subst hpp'; exact hdn'.2.2.2 _ ⟨by linarith [hFz'_Icc.1], by linarith⟩ (hz'_eq ▸ hz'_in_H)
          · exact hdn'.2.2.1 _ ⟨by linarith [hFz'_Icc.1], by linarith⟩ p' hpp' (hz'_eq ▸ hz'_in_H)
      · -- `v - D.ε p ≤ a + τ < F z_s`: show `O.Φ_N M τ x_a.1 = chimneyPoint b D O p X_t Y_t` with `aMax ‖Y_t‖ < ‖X_t‖`!
        push Not at hlt_v
        let s_t : ℝ := a + τ - (v - D.ε p)
        have hst_nn : 0 ≤ s_t := by linarith
        have hst_lt : s_t < F z_s - (v - D.ε p) := by linarith [hτ.2]
        have hpt_eq : O.Φ_N M τ x_a.1 = O.Φ_N M s_t (rawAttachPt D p q) := by
          rw [hx_eq_M, O.ΦN_add]; congr 1; dsimp only [s_t]; ring
        -- Express `O.Φ_N M s_t (rawAttachPt D p q)` explicitly as `chimneyPoint b D O p X_t Y_t` with `‖X_t‖ > aMax ‖Y_t‖`!
        have hex_chim : ∃ (X_t : unitDisk 2) (Y_t : Metric.closedBall (0 : Euc 3) 2),
            O.Φ_N M τ x_a.1 = chimneyPoint b D O p X_t Y_t ∧ aMax ‖Y_t.1‖ < ‖X_t.1‖ := by
          let wTop : Metric.closedBall (0 : Euc 2) 2 :=
            ⟨rhoBelt r • α.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (rhoBelt_nonneg hr_pos.le), mem_sphere_zero_iff_norm.mp α.2, mul_one]
              linarith [rhoBelt_le_one hr_pos.le hd2_le]⟩
          let zTop := rawTubePt D p wTop θ
          let tMid : ℝ := F zTop - (v - D.ε p)
          by_cases hs_le : s_t ≤ tMid
          · -- Inside `rawHandle2 D p`: find `c ∈ [r, 1]` with `F zc = a + τ` via closed-form root of `ε c² - Δ c - ε r²(r²+1) = 0`!
            let Δ : ℝ := (a + τ - v) / D.ε p
            let disc : ℝ := Δ ^ 2 + 4 * r ^ 2 * (r ^ 2 + 1)
            have hdisc_pos : 0 < disc := by dsimp only [disc]; positivity
            let c2 : ℝ := (Δ + Real.sqrt disc) / 2
            have hΔ_ge : -1 ≤ Δ := by dsimp only [Δ]; rw [le_div_iff₀ (D.ε_pos p)]; linarith
            have hFzTop : F zTop = v + D.ε p * (1 - r ^ 2 * (r ^ 2 + 1)) := by
              dsimp only [zTop]; rw [F_rawTubePt D p wTop θ]
              have hw_sq : ‖wTop.1‖ ^ 2 = rhoBelt r ^ 2 := by
                dsimp only [wTop]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hr_pos.le),
                  mem_sphere_zero_iff_norm.mp α.2, mul_one]
              rw [hw_sq]; have hrb := two_mul_rhoBelt_sq r; linear_combination -D.ε p * hrb
            have hΔ_le : Δ ≤ 1 - r ^ 2 * (r ^ 2 + 1) := by
              dsimp only [Δ]; rw [div_le_iff₀ (D.ε_pos p)]
              dsimp only [s_t, tMid] at hs_le; linarith
            have hc2_ge : r ^ 2 ≤ c2 := by
              dsimp only [c2]
              have h1 : 2 * r ^ 2 - Δ ≤ Real.sqrt disc := by
                have hsq : (2 * r ^ 2 - Δ) ^ 2 ≤ disc := by dsimp only [disc]; nlinarith only [hΔ_ge, sq_nonneg r]
                nlinarith only [hsq, Real.sqrt_nonneg disc, Real.sq_sqrt hdisc_pos.le]
              linarith
            have hc2_le : c2 ≤ 1 := by
              dsimp only [c2]
              have h1 : Real.sqrt disc ≤ 2 - Δ := by
                have h2Δ : 0 ≤ 2 - Δ := by nlinarith only [hΔ_le, sq_nonneg r]
                have hsq : disc ≤ (2 - Δ) ^ 2 := by dsimp only [disc]; nlinarith only [hΔ_le]
                nlinarith only [hsq, h2Δ, Real.sqrt_nonneg disc, Real.sq_sqrt hdisc_pos.le]
              linarith
            let c : ℝ := Real.sqrt c2
            have hc_sq : c ^ 2 = c2 := Real.sq_sqrt (by nlinarith only [hc2_ge, sq_nonneg r])
            have hc_ge_r : r ≤ c := by nlinarith only [hc2_ge, hr_pos, Real.sqrt_nonneg c2, hc_sq]
            have hc_le_1 : c ≤ 1 := by nlinarith only [hc2_le, Real.sqrt_nonneg c2, hc_sq]
            have hc_pos : 0 < c := by linarith
            have hc_quad : c2 ^ 2 - Δ * c2 - r ^ 2 * (r ^ 2 + 1) = 0 := by
              have hD : (2 * c2 - Δ) ^ 2 = disc := by dsimp only [c2]; rw [show 2 * ((Δ + Real.sqrt disc) / 2) - Δ = Real.sqrt disc by ring, Real.sq_sqrt hdisc_pos.le]
              dsimp only [disc] at hD; linear_combination hD / 4
            let ac : ℝ := (r / c) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1))
            have hac_le1 : ac ≤ 1 := by
              have h1 : r / c ≤ 1 := (div_le_one hc_pos).mpr hc_ge_r
              have h2 : Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1)) ≤ 1 := by
                rw [Real.sqrt_le_one, div_le_one (by positivity)]; nlinarith only [hc_ge_r, hr_pos, hc_pos]
              nlinarith only [h1, h2, div_nonneg hr_pos.le hc_pos.le, Real.sqrt_nonneg ((r ^ 2 + 1) / (c ^ 2 + 1))]
            have hev := hout.2.2.2.2.2.1 c hc_ge_r hc_le_1
            -- Verify `F zc = a + τ`!
            let zc := (D.φ p).symm (prodEucIso 2 3
              (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1)))
            have huc_sq : ‖Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1)‖ ^ 2 = D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 := by
              have hsq1 : Real.sqrt (D.ε p * (c ^ 2 + 1)) ^ 2 = D.ε p * (c ^ 2 + 1) :=
                Real.sq_sqrt (mul_nonneg hεp.le (by positivity))
              have hsq2 : Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1)) ^ 2 = (r ^ 2 + 1) / (c ^ 2 + 1) :=
                Real.sq_sqrt (div_nonneg (by positivity) (by positivity))
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg (div_nonneg hr_pos.le hc_pos.le) (Real.sqrt_nonneg _)),
                mem_sphere_zero_iff_norm.mp α.2, mul_one, mul_pow, hsq1]
              change D.ε p * (c ^ 2 + 1) * ((r / c) * Real.sqrt ((r ^ 2 + 1) / (c ^ 2 + 1))) ^ 2 = _
              rw [mul_pow, hsq2]
              field_simp [hc_pos.ne', (show c ^ 2 + 1 ≠ 0 by positivity)]
            have hvc_sq : ‖Real.sqrt (D.ε p) • (c • θ.1)‖ ^ 2 = D.ε p * c ^ 2 := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hc_pos.le,
                mem_sphere_zero_iff_norm.mp θ.2, mul_one, mul_pow, Real.sq_sqrt (D.ε_pos p).le]
            have hyc_tgt : prodEucIso 2 3 (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1)) ∈ (D.φ p).target := by
              have hnsq : ‖prodEucIso 2 3 (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1))‖ ^ 2 ≤ 3 * D.ε p := by
                rw [prodEucIso_norm_sq, huc_sq, hvc_sq]
                have h1 : D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 ≤ D.ε p * (r ^ 2 + 1) := by
                  rw [div_le_iff₀ (by positivity)]
                  have hrc : r ^ 2 ≤ c ^ 2 := by nlinarith only [hc_ge_r, hr_pos]
                  have hpos : 0 ≤ D.ε p * (r ^ 2 + 1) := by positivity
                  nlinarith only [hrc, hpos]
                have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr_pos, hd2_le]
                have hc2_le : c ^ 2 ≤ 1 := by nlinarith only [hc_pos, hc_le_1]
                nlinarith only [h1, D.ε_pos p, hr2_le, hc2_le]
              exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith only [hnsq, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1)))]))
            have hFzc : F zc = a + τ := by
              have h1 : F zc = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 + D.ε p * c ^ 2 := by
                dsimp only [zc]; rw [D.φ_quad p _ hyc_tgt, morseQuad_prodEucIso_23]
                unfold morseModel; rw [huc_sq, hvc_sq]; ring
              rw [h1, hc_sq]
              have h2 : c2 - r ^ 2 * (r ^ 2 + 1) / c2 = Δ := by
                have hc2_pos : 0 < c2 := by nlinarith
                field_simp [hc2_pos.ne']; linarith
              have h3 : D.ε p * (c2 - r ^ 2 * (r ^ 2 + 1) / c2) = a + τ - v := by
                rw [h2]; dsimp only [Δ]; exact mul_div_cancel₀ _ (D.ε_pos p).ne'
              have h4 : D.ε p * r ^ 2 * (r ^ 2 + 1) / c2 = D.ε p * (r ^ 2 * (r ^ 2 + 1) / c2) := by ring
              linarith
            -- Show `c < 3 * r - 1` (since `F zc = a + τ < F z_s`)!
            have hc_lt_seam : c < 3 * r - 1 := by
              by_contra hge; push Not at hge
              -- If `3 * r - 1 ≤ c ≤ 1`, then `r ≤ 2/3` and `F z_s ≤ F zc = a + τ`, contradicting `a + τ < F z_s`!
              have hr23 : r ≤ 2 / 3 := by linarith
              have h3r_pos : 0 < 3 * r - 1 := by linarith
              have hY'_norm : ‖radialStretch3 d.2.1‖ = 3 * r - 1 := by
                rw [norm_radialStretch3]; unfold cSeam; rw [ite_eq_right (not_le.mpr hr_half)]
              have hY'_eq : radialStretch3 d.2.1 = (3 * r - 1) • θ.1 := by
                unfold radialStretch3; rw [ite_eq_right (not_le.mpr hr_half)]
                dsimp only [θ]; rw [smul_smul]; congr 1
                have hr_def : ‖d.2.1‖ = r := rfl
                rw [hr_def]; field_simp [hr_pos.ne']
              have hFzs_eq : F z_s = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 + D.ε p * (3 * r - 1) ^ 2 := by
                have hzs_match : z_s = (D.φ p).symm (prodEucIso 2 3
                    (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
                      (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1),
                     Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1))) := by
                  have hY'_le1 : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 := by change ‖radialStretch3 d.2.1‖ ≤ 1; rw [hY'_norm]; linarith
                  unfold z_s h2MapX
                  rw [chimneyPoint_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_le1]
                  apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
                  change (Real.sqrt (D.ε p * (‖radialStretch3 d.2.1‖ ^ 2 + 1)) • (aMax ‖radialStretch3 d.2.1‖ • d.1.1),
                    Real.sqrt (D.ε p) • radialStretch3 d.2.1) = _
                  have ha_eq : aMax (3 * r - 1) = (r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1)) := by
                    unfold aMax; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
                    rw [show (3 * r - 1 + 1) / 3 = r by ring]
                  rw [hY'_norm, hY'_eq, ha_eq]
                have hev_s := hout.2.2.2.2.2.1 (3 * r - 1) (by linarith) (by linarith)
                -- Compute `F z_s` directly from `D.φ_quad`!
                have hu_s : ‖Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
                    (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1)‖ ^ 2 =
                    D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg (Real.sqrt_nonneg _),
                    abs_of_nonneg (mul_nonneg (div_nonneg hr_pos.le (by linarith)) (Real.sqrt_nonneg _)),
                    mem_sphere_zero_iff_norm.mp α.2, mul_one, mul_pow, Real.sq_sqrt (by positivity),
                    mul_pow, Real.sq_sqrt (by positivity)]
                  field_simp [(show 3 * r - 1 ≠ 0 by linarith), (show (3 * r - 1) ^ 2 + 1 ≠ 0 by positivity)]
                have hv_s : ‖Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1)‖ ^ 2 = D.ε p * (3 * r - 1) ^ 2 := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by linarith),
                    mem_sphere_zero_iff_norm.mp θ.2, mul_one, mul_pow, Real.sq_sqrt (D.ε_pos p).le]
                have hnsq_s : ‖prodEucIso 2 3 (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
                    (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1),
                    Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1))‖ ^ 2 ≤ 3 * D.ε p := by
                  rw [prodEucIso_norm_sq, hu_s, hv_s]
                  have h1 : D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 ≤ D.ε p * (r ^ 2 + 1) := by
                    rw [div_le_iff₀ (by positivity)]
                    have hrr : r ^ 2 ≤ (3 * r - 1) ^ 2 := by nlinarith only [hr_half]
                    have hpos : 0 ≤ D.ε p * (r ^ 2 + 1) := by positivity
                    nlinarith only [hrr, hpos]
                  have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr_pos, hd2_le]
                  have h3r_le : (3 * r - 1) ^ 2 ≤ 1 := by nlinarith only [hr_half, hr23]
                  nlinarith only [h1, D.ε_pos p, hr2_le, h3r_le]
                have htgt_s := D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith only [hnsq_s, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) • (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1), Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1)))]))
                rw [hzs_match, D.φ_quad p _ htgt_s, morseQuad_prodEucIso_23]
                unfold morseModel; rw [hu_s, hv_s]; ring
              have hFzc' : F zc = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 + D.ε p * c ^ 2 := by
                dsimp only [zc]; rw [D.φ_quad p _ hyc_tgt, morseQuad_prodEucIso_23]
                unfold morseModel; rw [huc_sq, hvc_sq]; ring
              have hinv_le : D.ε p * r ^ 2 * (r ^ 2 + 1) / c ^ 2 ≤ D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hge, h3r_pos, hc_pos])
              have hcsq_ge : (3 * r - 1) ^ 2 ≤ c ^ 2 := by nlinarith only [hge, h3r_pos, hc_pos]
              nlinarith only [hFzc, hFzc', hFzs_eq, hinv_le, hcsq_ge, hτ.2, hεp]
            let X_t : unitDisk 2 := ⟨ac • α.1, by
              unfold unitDisk; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (div_nonneg hr_pos.le hc_pos.le) (Real.sqrt_nonneg _)),
                mem_sphere_zero_iff_norm.mp α.2, mul_one]; exact hac_le1⟩
            let Y_t : Metric.closedBall (0 : Euc 3) 2 := ⟨c • θ.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_pos.le,
                mem_sphere_zero_iff_norm.mp θ.2, mul_one]; linarith⟩
            have hnYt : ‖Y_t.1‖ = c := by
              dsimp only [Y_t]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_pos.le,
                mem_sphere_zero_iff_norm.mp θ.2, mul_one]
            have hnXt : ‖X_t.1‖ = ac := by
              dsimp only [X_t]; rw [norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (mul_nonneg (div_nonneg hr_pos.le hc_pos.le) (Real.sqrt_nonneg _)),
                mem_sphere_zero_iff_norm.mp α.2, mul_one]
            refine ⟨X_t, Y_t, ?_, ?_⟩
            · rw [hpt_eq, hzA_eq', show s_t = F zc - (v - D.ε p) by dsimp only [s_t]; linarith, hev.2.2]
              rw [chimneyPoint_of_le_one D O p X_t Y_t (by rw [hnYt]; exact hc_le_1)]
              apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
              change (Real.sqrt (D.ε p * (c ^ 2 + 1)) • (ac • α.1), Real.sqrt (D.ε p) • (c • θ.1)) =
                (Real.sqrt (D.ε p * (‖Y_t.1‖ ^ 2 + 1)) • X_t.1, Real.sqrt (D.ε p) • Y_t.1)
              rw [hnYt]
            · rw [hnYt, hnXt]
              have h1 : (aMax c) ^ 2 * c ^ 2 * (c ^ 2 + 1) = ((c + 1) / 3) ^ 2 * (((c + 1) / 3) ^ 2 + 1) :=
                aMax_sq_mid (by linarith) hc_le_1
              have h2 : ac ^ 2 * c ^ 2 * (c ^ 2 + 1) = r ^ 2 * (r ^ 2 + 1) := by
                dsimp only [ac]; rw [mul_pow, Real.sq_sqrt (by positivity)]
                field_simp [hc_pos.ne', (show c ^ 2 + 1 ≠ 0 by positivity)]
              have hr_gt : (c + 1) / 3 < r := by linarith
              have hsq_lt : (aMax c) ^ 2 < ac ^ 2 := by
                have hsq1 : ((c + 1) / 3) ^ 2 < r ^ 2 := by nlinarith only [hr_gt, hc_pos]
                have hprod_lt : ((c + 1) / 3) ^ 2 * (((c + 1) / 3) ^ 2 + 1) < r ^ 2 * (r ^ 2 + 1) := by
                  nlinarith only [hsq1, sq_nonneg ((c + 1) / 3), sq_nonneg r]
                have hfac : 0 < c ^ 2 * (c ^ 2 + 1) := mul_pos (sq_pos_of_pos hc_pos) (by positivity)
                nlinarith only [h1, h2, hprod_lt, hfac]
              nlinarith only [hsq_lt, aMax_pos hc_pos.le,
                mul_nonneg (div_nonneg hr_pos.le hc_pos.le) (Real.sqrt_nonneg ((r ^ 2 + 1) / (c ^ 2 + 1)))]
          · -- `tMid < s_t`: strictly in the chimney above `zTop`!
            push Not at hs_le
            have hFzTop_lt : F zTop < b := by
              have hFz' := F_rawTubePt D p wTop θ
              have hε2' : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
              nlinarith only [hFz', hε2', sq_nonneg ‖wTop.1‖, D.ε_pos p, hvb]
            let c : ℝ := 1 + (a + τ - F zTop) / (b - F zTop)
            have hc_gt1 : 1 < c := by
              dsimp only [c]
              have hpos1 : 0 < a + τ - F zTop := by dsimp only [s_t, tMid] at hs_le; linarith
              have hpos2 : 0 < b - F zTop := by linarith
              linarith [div_pos hpos1 hpos2]
            have hc_le2 : c ≤ 2 := by
              dsimp only [c]; have : (a + τ - F zTop) / (b - F zTop) ≤ 1 :=
                (div_le_one (by linarith)).mpr (by linarith [hτ.2, hFz_Icc.2])
              linarith
            -- Check `c < 3 * r - 1`: since `a + τ < F z_s` and `F zTop < a + τ`, we MUST have `2/3 < r`!
            have hr23 : 2 / 3 < r := by
              by_contra hle; push Not at hle
              have hY'_norm : ‖radialStretch3 d.2.1‖ = 3 * r - 1 := by
                rw [norm_radialStretch3]; unfold cSeam; rw [ite_eq_right (not_le.mpr hr_half)]
              have hzs_le : F z_s ≤ F zTop := by
                have hev := hout.2.2.2.2.2.1 (3 * r - 1) (by linarith) (by linarith)
                have hzs_match : z_s = (D.φ p).symm (prodEucIso 2 3
                    (Real.sqrt (D.ε p * ((3 * r - 1) ^ 2 + 1)) •
                      (((r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1))) • α.1),
                     Real.sqrt (D.ε p) • ((3 * r - 1) • θ.1))) := by
                  have hY'_le1 : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 := by change ‖radialStretch3 d.2.1‖ ≤ 1; rw [hY'_norm]; linarith
                  unfold z_s h2MapX
                  rw [chimneyPoint_of_le_one D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'_le1]
                  apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
                  change (Real.sqrt (D.ε p * (‖radialStretch3 d.2.1‖ ^ 2 + 1)) • (aMax ‖radialStretch3 d.2.1‖ • d.1.1),
                    Real.sqrt (D.ε p) • radialStretch3 d.2.1) = _
                  have hY'_eq : radialStretch3 d.2.1 = (3 * r - 1) • θ.1 := by
                    unfold radialStretch3; rw [ite_eq_right (not_le.mpr hr_half)]
                    dsimp only [θ]; rw [smul_smul]; congr 1
                    have hr_def : ‖d.2.1‖ = r := rfl
                    rw [hr_def]; field_simp [hr_pos.ne']
                  have ha_eq : aMax (3 * r - 1) = (r / (3 * r - 1)) * Real.sqrt ((r ^ 2 + 1) / ((3 * r - 1) ^ 2 + 1)) := by
                    unfold aMax; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
                    rw [show (3 * r - 1 + 1) / 3 = r by ring]
                  rw [hY'_norm, hY'_eq, ha_eq]
                rw [hzs_match]; dsimp only [tMid] at hev; linarith [hev.2.1]
              dsimp only [s_t, tMid] at hs_le; linarith [hτ.2]
            have hc_lt_seam : c < 3 * r - 1 := by
              have hY'_norm : ‖radialStretch3 d.2.1‖ = 3 * r - 1 := by
                rw [norm_radialStretch3]; unfold cSeam; rw [ite_eq_right (not_le.mpr hr_half)]
              have hY'_eq : radialStretch3 d.2.1 = (3 * r - 1) • θ.1 := by
                unfold radialStretch3; rw [ite_eq_right (not_le.mpr hr_half)]
                dsimp only [θ]; rw [smul_smul]; congr 1
                have hr_def : ‖d.2.1‖ = r := rfl
                rw [hr_def]; field_simp [hr_pos.ne']
              have hs_chim := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
                O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 (by change 1 ≤ ‖radialStretch3 d.2.1‖; rw [hY'_norm]; linarith) (N := M) (by omega)
              have hFzs_eq : F z_s = F zTop + (3 * r - 2) * (b - F zTop) := by
                have h1 := hs_chim.2.1
                have hθ_m : (⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
                    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                      abs_of_pos (div_pos one_pos (by change 0 < ‖radialStretch3 d.2.1‖; linarith)),
                      one_div, inv_mul_cancel₀ (by change ‖radialStretch3 d.2.1‖ ≠ 0; linarith)]⟩ : unitSphere 3) = θ := by
                  apply Subtype.ext; change (1 / ‖radialStretch3 d.2.1‖) • radialStretch3 d.2.1 = θ.1
                  rw [hY'_norm, hY'_eq, smul_smul, one_div_mul_cancel (by linarith), one_smul]
                have hw_m : (⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr
                    (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩ :
                    Metric.closedBall (0 : Euc 2) 2) = wTop := by
                  apply Subtype.ext; change aMax ‖radialStretch3 d.2.1‖ • d.1.1 = rhoBelt r • α.1
                  rw [hY'_norm, ← rhoBelt_eq_aMax hr23.le]
                have hns : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ - 1 = 3 * r - 2 := by
                  change ‖radialStretch3 d.2.1‖ - 1 = 3 * r - 2; rw [hY'_norm]; ring
                change F z_s = _ at h1; rwa [hns, hθ_m, hw_m] at h1
              dsimp only [c]
              have hlt_div : (a + τ - F zTop) / (b - F zTop) < 3 * r - 2 := by
                rw [div_lt_iff₀ (by linarith)]; linarith [hτ.2]
              linarith
            let X_t : unitDisk 2 := ⟨rhoBelt r • α.1, by
              unfold unitDisk; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (rhoBelt_nonneg hr_pos.le), mem_sphere_zero_iff_norm.mp α.2, mul_one]
              exact rhoBelt_le_one hr_pos.le hd2_le⟩
            let Y_t : Metric.closedBall (0 : Euc 3) 2 := ⟨c • θ.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
                mem_sphere_zero_iff_norm.mp θ.2, mul_one]; exact hc_le2⟩
            have hnYt : ‖Y_t.1‖ = c := by
              dsimp only [Y_t]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
                mem_sphere_zero_iff_norm.mp θ.2, mul_one]
            have hnXt : ‖X_t.1‖ = rhoBelt r := by
              dsimp only [X_t]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hr_pos.le),
                mem_sphere_zero_iff_norm.mp α.2, mul_one]
            have hs_t := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
              O p X_t Y_t (by rw [hnYt]; exact hc_gt1.le) (N := M) (by omega)
            refine ⟨X_t, Y_t, ?_, ?_⟩
            · rw [hs_t.1]
              have hθ_m : (⟨(1 / ‖Y_t.1‖) • Y_t.1, by
                  rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (div_pos one_pos (by rw [hnYt]; linarith)), one_div,
                    inv_mul_cancel₀ (by rw [hnYt]; linarith)]⟩ : unitSphere 3) = θ := by
                apply Subtype.ext; change (1 / ‖Y_t.1‖) • Y_t.1 = θ.1
                rw [hnYt]; dsimp only [Y_t]; rw [smul_smul, one_div_mul_cancel (by linarith), one_smul]
              have hw_m : (⟨X_t.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X_t.2])⟩ :
                  Metric.closedBall (0 : Euc 2) 2) = wTop := rfl
              have hmul : (‖Y_t.1‖ - 1) * (b - F zTop) = s_t - tMid := by
                rw [hnYt]; dsimp only [c, s_t, tMid]
                rw [add_sub_cancel_left, div_mul_cancel₀ _ (by linarith)]; ring
              rw [hθ_m, hw_m]; change O.Φ_N M τ x_a.1 = O.Φ_N M ((‖Y_t.1‖ - 1) * (b - F zTop)) zTop
              rw [hmul]; dsimp only [zTop]
              rw [← hout.2.2.2.2.1, O.ΦN_add, show s_t - tMid + (F (rawTubePt D p wTop θ) - (v - D.ε p)) = s_t by
                dsimp only [tMid, zTop]; ring, ← hzA_eq', hpt_eq]
            · rw [hnYt, hnXt]
              have h1 := aMax_sq_hi hc_gt1.le
              have h2 := two_mul_rhoBelt_sq r
              have hr_gt : (c + 1) / 3 < r := by linarith
              have hsq_lt : (aMax c) ^ 2 < rhoBelt r ^ 2 := by
                have hsq1 : ((c + 1) / 3) ^ 2 < r ^ 2 := by nlinarith only [hr_gt, hc_gt1]
                have hprod_lt : ((c + 1) / 3) ^ 2 * (((c + 1) / 3) ^ 2 + 1) < r ^ 2 * (r ^ 2 + 1) := by
                  nlinarith only [hsq1, sq_nonneg ((c + 1) / 3), sq_nonneg r]
                nlinarith only [h1, h2, hprod_lt]
              nlinarith only [hsq_lt, aMax_pos (by linarith : (0 : ℝ) ≤ c), rhoBelt_nonneg hr_pos.le]
        rcases hex_chim with ⟨X_t, Y_t, hXt_eq, hXt_gt⟩
        have hpp' : p' = p := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T hne)
            ⟨toChim q', hq'_eq⟩ ⟨(X_t, Y_t), hXt_eq.symm⟩
        subst hpp'
        have hq'_chim : chimneyPoint b D O p' (toChim q').1 (toChim q').2 =
            chimneyPoint b D O p' X_t Y_t := by
          have hdef : h2MapX b D O p' q' = chimneyPoint b D O p' (toChim q').1 (toChim q').2 := rfl
          exact hdef.symm.trans (hq'_eq.trans hXt_eq)
        have hpair : toChim q' = (X_t, Y_t) :=
          injective_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T p' hq'_chim
        have hmem : (X_t, Y_t) ∈ Set.range toChim := ⟨q', hpair⟩
        exact not_le_of_gt hXt_gt ((mem_range_toChim X_t Y_t).mp hmem)

private lemma isOpen_intAttach_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) :
    IsOpen (T.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2}) := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨q₀, hq₀_nB, rfl⟩
  obtain ⟨Nx, hNx⟩ := hslab_unbdd (T.attach2Map p q₀).1
  let N : ℕ := max Nx (D.slabOf p)
  have hx₀_r : r_sm (T.attach2Map p q₀).1 < slabCut (2 * N + 2) :=
    lt_of_lt_of_le hNx (hslab_mono.monotone (by omega))
  have hzA_r : r_sm (rawAttachPt D p q₀) < slabCut (2 * N + 2) := by
    have hm : rawAttachPt D p q₀ ∈ rawHandle2 D p :=
      ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₀.1, q₀.2.1⟩).2, rfl⟩, rfl⟩
    rcases rawHandle2_sub_halfBall D p hm with ⟨u, hu, hu_eq⟩
    exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
      (D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩))
      (hslab_mono.monotone (by omega))
  have hdn₀ := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q₀ hzA_r
  have hFzA := F_rawAttachPt D p q₀
  have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
  have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
  have ht₀_pos : 0 < (v - D.ε p) - a := by linarith [D.ε_pos p]
  have hx₀_eq : (T.attach2Map p q₀).1 = O.Φ_N N (a - (v - D.ε p)) (rawAttachPt D p q₀) := by
    rw [T.attach2Map_val p q₀]
    exact O.Φ_ext_eq_N N (rawAttachPt D p q₀) (a - (v - D.ε p)) hzA_r
      (by rw [hFzA]; linarith) (by rw [hFzA]; linarith [D.ε_pos p])
      (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
      (fun s hs => by rw [Set.uIcc_of_ge hdn₀.1] at hs; exact fun h => hdn₀.2.1 s hs (obsSet_subset_clObsSet D h))
      _ Set.right_mem_uIcc
  -- By tube lemma on compact `[0, (v - ε) - a]`, an open neighborhood `V₁ ∋ x₀` avoids `clObsSet D`!
  have hΦ_av0 : ∀ τ ∈ Set.Icc 0 ((v - D.ε p) - a), O.Φ_N N τ (T.attach2Map p q₀).1 ∉ clObsSet D := fun τ hτ => by
    rw [hx₀_eq, O.ΦN_add]
    exact hdn₀.2.1 (τ + (a - (v - D.ε p))) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have htube : ∀ τ ∈ Set.Icc 0 ((v - D.ε p) - a),
      ∃ Uτ : Set ℝ, ∃ Vτ : Set {x : X // F x = a}, IsOpen Uτ ∧ IsOpen Vτ ∧ τ ∈ Uτ ∧ T.attach2Map p q₀ ∈ Vτ ∧
        ∀ s ∈ Uτ, ∀ x ∈ Vτ, O.Φ_N N s x.1 ∉ clObsSet D := fun τ hτ => by
    have hopen : IsOpen ((fun p' : ℝ × {x : X // F x = a} => O.Φ_N N p'.1 p'.2.1) ⁻¹' (clObsSet D)ᶜ) :=
      (isClosed_clObsSet hr_cont hslab_mono hslab_unbdd hδ_pos D).isOpen_compl.preimage
        ((O.ΦN_sm N).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    obtain ⟨Uτ, Vτ, hUτ, hVτ, hmemU, hmemV, hsub⟩ :=
      isOpen_prod_iff.mp hopen τ (T.attach2Map p q₀) (hΦ_av0 τ hτ)
    exact ⟨Uτ, Vτ, hUτ, hVτ, hmemU, hmemV, fun s hs x hx => hsub (Set.mk_mem_prod hs hx)⟩
  choose Uτ Vτ hUτ_op hVτ_op hτU hxV hUV_av using htube
  obtain ⟨S_fin, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun τ : Set.Icc 0 ((v - D.ε p) - a) => Uτ τ.1 τ.2)
    (fun τ => hUτ_op τ.1 τ.2)
    (fun τ hτ => Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, hτU τ hτ⟩)
  let V₁ : Set {x : X // F x = a} := {x : {x : X // F x = a} | r_sm x.1 < slabCut (2 * N + 2)} ∩
    ⋂ τ ∈ S_fin, Vτ τ.1 τ.2
  have hV₁_open : IsOpen V₁ :=
    (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const).inter
      (isOpen_biInter_finset fun τ _ => hVτ_op τ.1 τ.2)
  have hx₀_V₁ : T.attach2Map p q₀ ∈ V₁ :=
    ⟨hx₀_r, Set.mem_iInter₂.mpr fun τ _ => hxV τ.1 τ.2⟩
  -- Open neighborhood `O_int` of `rawAttachPt D p q₀` in `X` where `‖v'‖² < D.ε p` inside `ball 0 (R/2)`!
  let O_euc : Set Euc5 := Metric.ball (0 : Euc5) (D.R p / 2) ∩
    {y : Euc5 | ‖((prodEucIso 2 3).symm y).2‖ ^ 2 < D.ε p}
  have hOeuc_open : IsOpen O_euc :=
    Metric.isOpen_ball.inter (isOpen_lt
      ((continuous_norm.comp (continuous_snd.comp (prodEucIso 2 3).symm.continuous)).pow 2) continuous_const)
  let O_X : Set X := (D.φ p).source ∩ (D.φ p) ⁻¹' O_euc
  have hOX_open : IsOpen O_X := (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source hOeuc_open
  have hg_cont : Continuous (fun x : {x : X // F x = a} => O.Φ_N N ((v - D.ε p) - a) x.1) :=
    (O.ΦN_sm N).continuous.comp (continuous_const.prodMk continuous_subtype_val)
  let V : Set {x : X // F x = a} := V₁ ∩ (fun x : {x : X // F x = a} => O.Φ_N N ((v - D.ε p) - a) x.1) ⁻¹' O_X
  have hV_open : IsOpen V := hV₁_open.inter (hOX_open.preimage hg_cont)
  have hx₀_V : T.attach2Map p q₀ ∈ V := by
    refine ⟨hx₀_V₁, ?_⟩
    have hg0 : O.Φ_N N ((v - D.ε p) - a) (T.attach2Map p q₀).1 = rawAttachPt D p q₀ := by
      rw [hx₀_eq, O.ΦN_add, show v - D.ε p - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
    rw [Set.mem_preimage, hg0]
    let pt₀ := (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q₀.1, q₀.2.1⟩
    have hpt₀_b : prodEucIso 2 3 pt₀.1 ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
      have h1 := stdHandle23_norm_sq_le (D.ε_pos p) pt₀.2
      rw [Metric.mem_ball, dist_zero_right]; nlinarith [D.ε_le_R p, D.R_pos p, norm_nonneg (prodEucIso 2 3 pt₀.1)]
    have hpt₀_tgt : prodEucIso 2 3 pt₀.1 ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hpt₀_b))
    refine ⟨(D.φ p).map_target hpt₀_tgt, ?_⟩
    change D.φ p ((D.φ p).symm (prodEucIso 2 3 pt₀.1)) ∈ O_euc
    rw [(D.φ p).right_inv hpt₀_tgt]
    refine ⟨hpt₀_b, ?_⟩
    change ‖((prodEucIso 2 3).symm (prodEucIso 2 3 pt₀.1)).2‖ ^ 2 < D.ε p
    rw [(prodEucIso 2 3).symm_apply_apply]
    have hle : ‖pt₀.1.2‖ ^ 2 ≤ D.ε p := pt₀.2.2
    refine lt_of_le_of_ne hle fun heq => hq₀_nB ?_
    have hb := (stdHandle23HomeoModelH2Cap_belt (D.ε_pos p) pt₀).mpr heq
    rwa [(stdHandle23HomeoModelH2Cap (D.ε_pos p)).apply_symm_apply] at hb
  refine Filter.mem_of_superset (hV_open.mem_nhds hx₀_V) fun x hxV => ?_
  have hav_x : ∀ τ ∈ Set.Icc 0 ((v - D.ε p) - a), O.Φ_N N τ x.1 ∉ clObsSet D := fun τ hτ => by
    obtain ⟨τ', hτ'S, hτU'⟩ := Set.mem_iUnion₂.mp (hS_cov hτ)
    exact hUV_av τ'.1 τ'.2 τ hτU' x (Set.mem_iInter₂.mp hxV.1.2 τ' hτ'S)
  have htr_x := O.trap_N N x.1 ((v - D.ε p) - a) hxV.1.1
    (by rw [x.2]) (by rw [x.2]; linarith) (by rw [x.2]; linarith) (by rw [x.2]; linarith [D.ε_pos p])
    (fun s hs => by rw [Set.uIcc_of_le ht₀_pos.le] at hs; exact fun h => hav_x s hs (obsSet_subset_clObsSet D h))
    ((v - D.ε p) - a) (by rw [Set.uIcc_of_le ht₀_pos.le]; exact ⟨ht₀_pos.le, le_rfl⟩)
  have hFg : F (O.Φ_N N ((v - D.ε p) - a) x.1) = v - D.ε p := by rw [htr_x.2.1, x.2]; ring
  set z := O.Φ_N N ((v - D.ε p) - a) x.1
  set y := D.φ p z
  set pt := (prodEucIso 2 3).symm y
  have hy_tgt : y ∈ (D.φ p).target :=
    D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hxV.2.2.1))
  have hz_symm : (D.φ p).symm (prodEucIso 2 3 pt) = z := by
    have : prodEucIso 2 3 pt = y := (prodEucIso 2 3).apply_symm_apply y
    rw [this]; exact (D.φ p).left_inv hxV.2.1
  have hmod_pt : morseModel 2 3 pt = -D.ε p := by
    have hqF := D.φ_quad p (prodEucIso 2 3 pt) (by rwa [(prodEucIso 2 3).apply_symm_apply])
    rw [hz_symm, hFg, morseQuad_prodEucIso_23] at hqF
    linarith
  have hpt_std : pt ∈ StdHandle23 (D.ε p) := ⟨by linarith, hxV.2.2.2.le⟩
  let q_x : ModelH2 := stdHandle23HomeoModelH2Cap (D.ε_pos p) ⟨pt, hpt_std⟩
  have hqx_A : q_x.1 ∈ ModelA2 := (stdHandle23HomeoModelH2Cap_attach (D.ε_pos p) ⟨pt, hpt_std⟩).mpr hmod_pt
  have hqx_nB : q_x.1 ∉ ModelBelt2 := fun hB => by
    have hEq := (stdHandle23HomeoModelH2Cap_belt (D.ε_pos p) ⟨pt, hpt_std⟩).mp hB
    exact ne_of_lt hxV.2.2.2 hEq
  refine ⟨⟨q_x.1, hqx_A⟩, hqx_nB, ?_⟩
  -- Show `T.attach2Map p ⟨q_x.1, hqx_A⟩ = x`!
  apply Subtype.ext
  have hraw_eq : rawAttachPt D p ⟨q_x.1, hqx_A⟩ = z := by
    unfold rawAttachPt
    have hsub : (⟨q_x.1, hqx_A.1⟩ : ModelH2) = q_x := Subtype.ext rfl
    rw [hsub, (stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm_apply_apply]
    exact hz_symm
  have hzr : r_sm z < slabCut (2 * N + 2) := by
    have hz_H : z ∈ rawHandle2 D p := ⟨_, ⟨pt, hpt_std, rfl⟩, hz_symm⟩
    rcases rawHandle2_sub_halfBall D p hz_H with ⟨u, hu, hu_eq⟩
    exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
      (D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩))
      (hslab_mono.monotone (by omega))
  have hdn_x := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p ⟨q_x.1, hqx_A⟩ (hraw_eq.symm ▸ hzr)
  rw [T.attach2Map_val p ⟨q_x.1, hqx_A⟩,
    O.Φ_ext_eq_N N (rawAttachPt D p ⟨q_x.1, hqx_A⟩) (a - (v - D.ε p)) (hraw_eq.symm ▸ hzr)
      (by rw [hraw_eq, hFg]; linarith) (by rw [hraw_eq, hFg]; linarith [D.ε_pos p])
      (by rw [hraw_eq, hFg]; linarith) (by rw [hraw_eq, hFg]; linarith)
      (fun s hs => by rw [Set.uIcc_of_ge hdn_x.1] at hs; exact fun h => hdn_x.2.1 s hs (obsSet_subset_clObsSet D h))
      _ Set.right_mem_uIcc,
    hraw_eq]
  dsimp only [z]; rw [O.ΦN_add, show a - (v - D.ε p) + (v - D.ε p - a) = 0 by ring, O.ΦN_zero]

set_option maxHeartbeats 400000 in
private lemma cover_lo_chimney_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    {O : ObstacleAvoidingFlow5D D}
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O)
    (p : CritInStrip5D F a b) (X' : unitDisk 2) (Y' : Metric.closedBall (0 : Euc 3) 2)
    {w : X} (hw_ch : chimneyPoint b D O p X' Y' = w) (hgt : aMax ‖Y'.1‖ < ‖X'.1‖) :
    ∃ (q_r : ModelA2) (N : ℕ),
      r_sm (T.attach2Map p q_r).1 < slabCut (2 * N + 2) ∧
      O.Φ_N N (F w - a) (T.attach2Map p q_r).1 = w ∧
      F w ≤ F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) := by
  have hεp : 0 < D.ε p := D.ε_pos p
  have hX_le1 : ‖X'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp X'.2
  have hY_le2 : ‖Y'.1‖ ≤ 2 := mem_closedBall_zero_iff.mp Y'.2
  have hY_gt_half : 1 / 2 < ‖Y'.1‖ := by
    by_contra hle; push Not at hle
    rw [aMax_of_le_half hle] at hgt; linarith
  have hX_pos : 0 < ‖X'.1‖ := lt_trans (aMax_pos (norm_nonneg Y'.1)) hgt
  have hY_pos : 0 < ‖Y'.1‖ := by linarith
  let α : unitSphere 2 := ⟨(1 / ‖X'.1‖) • X'.1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hX_pos), one_div, inv_mul_cancel₀ hX_pos.ne']⟩
  let θ : unitSphere 3 := ⟨(1 / ‖Y'.1‖) • Y'.1, by
    rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hY_pos), one_div, inv_mul_cancel₀ hY_pos.ne']⟩
  -- Recover the exact flowline parameter `r ∈ ((‖Y'‖ + 1)/3, 1]` by solving `r²(r² + 1) = P`!
  let P_val : ℝ := if ‖Y'.1‖ ≤ 1 then ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) else 2 * ‖X'.1‖ ^ 2
  have hP_gt : ((‖Y'.1‖ + 1) / 3) ^ 2 * (((‖Y'.1‖ + 1) / 3) ^ 2 + 1) < P_val := by
    dsimp only [P_val]
    split_ifs with h1
    · rw [← aMax_sq_mid hY_gt_half.le h1]
      have : (aMax ‖Y'.1‖) ^ 2 < ‖X'.1‖ ^ 2 := by nlinarith only [hgt, aMax_pos (norm_nonneg Y'.1)]
      have hfac : 0 < ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := mul_pos (sq_pos_of_pos hY_pos) (by positivity)
      nlinarith only [this, hfac]
    · push Not at h1
      rw [← aMax_sq_hi h1.le]
      nlinarith only [hgt, aMax_pos (norm_nonneg Y'.1)]
  have hP_le2 : P_val ≤ 2 := by
    dsimp only [P_val]; split_ifs with h1
    · have hX2 : ‖X'.1‖ ^ 2 ≤ 1 := by nlinarith only [hX_le1, hX_pos]
      have hY2 : ‖Y'.1‖ ^ 2 ≤ 1 := by nlinarith only [h1, hY_pos]
      have hXY : ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 ≤ 1 := by nlinarith only [hX2, hY2, sq_nonneg ‖X'.1‖, sq_nonneg ‖Y'.1‖]
      have hXY_nn : 0 ≤ ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 := by positivity
      nlinarith only [hXY, hXY_nn, hY2]
    · nlinarith only [hX_le1, hX_pos]
  let r2 : ℝ := (-1 + Real.sqrt (1 + 4 * P_val)) / 2
  have hP_pos : 0 < P_val := lt_trans (by positivity) hP_gt
  have hr2_quad : r2 * (r2 + 1) = P_val := by
    dsimp only [r2]
    have hsq : Real.sqrt (1 + 4 * P_val) ^ 2 = 1 + 4 * P_val := Real.sq_sqrt (by linarith)
    nlinarith
  have hr2_gt : ((‖Y'.1‖ + 1) / 3) ^ 2 < r2 := by
    by_contra hle; push Not at hle
    have hr2_nn : 0 ≤ r2 := by
      dsimp only [r2]; have : (1 : ℝ) ≤ Real.sqrt (1 + 4 * P_val) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      linarith
    nlinarith [sq_nonneg ((‖Y'.1‖ + 1) / 3)]
  have hr2_le1 : r2 ≤ 1 := by
    by_contra hgt1; push Not at hgt1; nlinarith
  let r : ℝ := Real.sqrt r2
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt (by linarith [sq_nonneg ((‖Y'.1‖ + 1) / 3)])
  have hr_gt : (‖Y'.1‖ + 1) / 3 < r := by
    have : ((‖Y'.1‖ + 1) / 3) ^ 2 < r ^ 2 := by rwa [hr_sq]
    nlinarith [Real.sqrt_nonneg r2]
  have hr_le1 : r ≤ 1 := by nlinarith [Real.sqrt_nonneg r2, hr_sq]
  have hr_half : 1 / 2 < r := by linarith
  have hr_prod : r ^ 2 * (r ^ 2 + 1) = P_val := by rw [hr_sq]; exact hr2_quad
  -- Construct the attaching point `q_r : ModelA2` for `(α, r • θ)`!
  let qH : ModelH2 := (modelH2ToDiskCap one_pos).symm
    (⟨α.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp α.2).le⟩,
     ⟨r • θ.1, by unfold unitDisk; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]; exact hr_le1⟩)
  have hqH_A : qH.1 ∈ ModelA2 := (modelH2ToDiskCap_mem_ModelA2 one_pos qH).mp (by
    dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply]; exact α.2)
  let q_r : ModelA2 := ⟨qH.1, hqH_A⟩
  let x_a : {x : X // F x = a} := T.attach2Map p q_r
  -- Show `w` lies on the `O.Φ_ext` flowline from `x_a` at height `F w ≤ F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩)`!
  obtain ⟨Nx, hNx⟩ := hslab_unbdd x_a.1
  let N : ℕ := max Nx (D.slabOf p)
  have hNx' : r_sm x_a.1 < slabCut (2 * N + 2) := lt_of_lt_of_le hNx (hslab_mono.monotone (by omega))
  have hout := outer_attach_flowline_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
    O p α θ hr_half.le hr_le1 (N := N) (by omega)
  have hraw_eq : rawAttachPt D p q_r =
      (D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1))) := by
    unfold rawAttachPt stdHandle23HomeoModelH2Cap
    simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm]
    have hsub : (⟨q_r.1, q_r.2.1⟩ : ModelH2) = qH := Subtype.ext rfl
    rw [hsub]; dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
    have hnr : ‖r • θ.1‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    apply congrArg (fun z => (D.φ p).symm (prodEucIso 2 3 z))
    change (Real.sqrt (D.ε p * (‖r • θ.1‖ ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1)) = _
    rw [hnr]
  have hdn := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q_r
    (hraw_eq.symm ▸ hout.2.2.1)
  have hFzA := F_rawAttachPt D p q_r
  have hx_eq_N : x_a.1 = O.Φ_N N (a - (v - D.ε p)) (rawAttachPt D p q_r) := by
    dsimp only [x_a]; rw [T.attach2Map_val p q_r]
    have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
    have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
    exact O.Φ_ext_eq_N N (rawAttachPt D p q_r) (a - (v - D.ε p)) (hraw_eq.symm ▸ hout.2.2.1)
      (by rw [hFzA]; linarith [D.ε_pos p]) (by rw [hFzA]; linarith [D.ε_pos p])
      (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
      (fun s hs => by rw [Set.uIcc_of_ge hdn.1] at hs; exact fun h => hdn.2.1 s hs (obsSet_subset_clObsSet D h))
      _ Set.right_mem_uIcc
  -- Verify `w = O.Φ_N N (F w - a) x_a.1` AND `F w < hSeam x_a`!
  have hw_on_flow : O.Φ_N N (F w - a) x_a.1 = w ∧ F w ≤ F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) := by
    have hX'_eq : X'.1 = ‖X'.1‖ • α.1 := by dsimp only [α]; rw [smul_smul, mul_one_div_cancel hX_pos.ne', one_smul]
    have hY'_eq : Y'.1 = ‖Y'.1‖ • θ.1 := by dsimp only [θ]; rw [smul_smul, mul_one_div_cancel hY_pos.ne', one_smul]
    have hF_flow : O.Φ_N N (F w - a) x_a.1 = w := by
      rw [hx_eq_N, O.ΦN_add, show F w - a + (a - (v - D.ε p)) = F w - (v - D.ε p) by ring, hraw_eq]
      by_cases hY1 : ‖Y'.1‖ ≤ 1
      · have hP_eq : P_val = ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := by dsimp only [P_val]; rw [ite_eq_left hY1]
        have hr_le_Y : r ≤ ‖Y'.1‖ := by
          have hprod_le : r ^ 2 * (r ^ 2 + 1) ≤ ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := by
            rw [hr_prod, hP_eq]
            have hX2 : ‖X'.1‖ ^ 2 ≤ 1 := by nlinarith only [hX_le1, hX_pos]
            have hfac : 0 ≤ ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := by positivity
            nlinarith only [hX2, hfac]
          by_contra hgt'; push Not at hgt'
          have hsq_gt : ‖Y'.1‖ ^ 2 < r ^ 2 := by nlinarith only [hgt', hY_pos]
          nlinarith only [hprod_le, hsq_gt, sq_nonneg ‖Y'.1‖, sq_nonneg r]
        have hac_eq : (r / ‖Y'.1‖) * Real.sqrt ((r ^ 2 + 1) / (‖Y'.1‖ ^ 2 + 1)) = ‖X'.1‖ := by
          have hsq : ((r / ‖Y'.1‖) * Real.sqrt ((r ^ 2 + 1) / (‖Y'.1‖ ^ 2 + 1))) ^ 2 = ‖X'.1‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [hY_pos.ne', (show ‖Y'.1‖ ^ 2 + 1 ≠ 0 by positivity)]
            rw [hr_prod, hP_eq]; ring
          have hnn : 0 ≤ (r / ‖Y'.1‖) * Real.sqrt ((r ^ 2 + 1) / (‖Y'.1‖ ^ 2 + 1)) :=
            mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ r) hY_pos.le) (Real.sqrt_nonneg _)
          nlinarith only [hsq, hX_pos, hnn]
        have hev := hout.2.2.2.2.2.1 ‖Y'.1‖ hr_le_Y hY1
        dsimp only at hev
        have hzc_eq : (D.φ p).symm (prodEucIso 2 3
            (Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) •
              (((r / ‖Y'.1‖) * Real.sqrt ((r ^ 2 + 1) / (‖Y'.1‖ ^ 2 + 1))) • α.1),
             Real.sqrt (D.ε p) • (‖Y'.1‖ • θ.1))) = w := by
          rw [hac_eq, ← hX'_eq, ← hY'_eq, ← hw_ch, chimneyPoint_of_le_one D O p X' Y' hY1]; rfl
        rw [hzc_eq] at hev; exact hev.2.2
      · push Not at hY1
        have hP_eq : P_val = 2 * ‖X'.1‖ ^ 2 := by dsimp only [P_val]; rw [ite_eq_right (not_le.mpr hY1)]
        have hhr_nn : (0 : ℝ) ≤ r := by linarith
        have hrho_eq : rhoBelt r = ‖X'.1‖ := by
          have h1 := two_mul_rhoBelt_sq r; rw [hr_prod, hP_eq] at h1
          nlinarith only [h1, rhoBelt_nonneg hhr_nn, hX_pos]
        have hs_w := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p X' Y' hY1.le (N := N) (by omega)
        let wTop : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨rhoBelt r • α.1, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hhr_nn),
              mem_sphere_zero_iff_norm.mp α.2, mul_one]; linarith [rhoBelt_le_one hhr_nn hr_le1]⟩
        have hw_m : (⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩ : Metric.closedBall (0 : Euc 2) 2) = wTop := by
          apply Subtype.ext; change X'.1 = rhoBelt r • α.1; rw [hrho_eq]; exact hX'_eq
        have hθ_m : (⟨(1 / ‖Y'.1‖) • Y'.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos hY_pos), one_div, inv_mul_cancel₀ hY_pos.ne']⟩ : unitSphere 3) = θ := rfl
        have hw_eq_Φ : w = O.Φ_N N ((‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ))) (rawTubePt D p wTop θ) := by
          have h1 := hs_w.1; rw [hw_ch, hw_m, hθ_m] at h1; exact h1
        have hFw_eq : F w = F (rawTubePt D p wTop θ) + (‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ)) := by
          have h1 := hs_w.2.1; rw [hw_ch, hw_m, hθ_m] at h1; exact h1
        calc O.Φ_N N (F w - (v - D.ε p))
              ((D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1))))
            = O.Φ_N N (((‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ))) +
                (F (rawTubePt D p wTop θ) - (v - D.ε p)))
                ((D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1)))) := by
              rw [hFw_eq]; congr 1; ring
          _ = O.Φ_N N ((‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ)))
                (O.Φ_N N (F (rawTubePt D p wTop θ) - (v - D.ε p))
                  ((D.φ p).symm (prodEucIso 2 3 (Real.sqrt (D.ε p * (r ^ 2 + 1)) • α.1, Real.sqrt (D.ε p) • (r • θ.1))))) :=
              (O.ΦN_add _ _ _ _).symm
          _ = w := by rw [hout.2.2.2.2.1, ← hw_eq_Φ]
    refine ⟨hF_flow, ?_⟩
    -- Show `F w ≤ F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩)` by contradiction: if `F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) < F w`, then `z_s` is strictly below `w` on the same flowline,
    -- impossible since `‖Y'‖ < 3 * r - 1`!
    by_contra hgt_s; push Not at hgt_s
    -- Since `F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) < F w ≤ b`, `O.Φ_N N (hSeam x_a - a) x_a.1 = (h2Map p ⟨q_r.1, q_r.2.1⟩).1`,
    -- wait: we can directly compute `hSeam x_a` from `q_r` and compare against `F w`!
        -- Note `(h2Map p ⟨q_r.1, q_r.2.1⟩).1` has `‖Y'_seam‖ = 3 * r - 1 > ‖Y'‖`, while BOTH lie on the SAME strictly-increasing-`F`
    -- trajectory `τ ↦ O.Φ_N N τ x_a.1`! Wait: check `F(z_s) > F(w)` directly via the 3 cases!
        -- Actually, even simpler! On the trajectory `τ ↦ O.Φ_N N τ x_a.1`, `F` is strictly increasing AND
    -- `‖Y'‖ < 3 * r - 1`: if `‖Y'‖ ≤ 1 < 3 * r - 1`, `w ∈ rawHandle2` has `F w ≤ F zTop < F z_s`;
    -- if `‖Y'‖ ≤ 3 * r - 1 ≤ 1`, `F` inside `rawHandle2` is strictly increasing in `c` (`ε(c² - P/c²)`);
    -- if `1 < ‖Y'‖ < 3 * r - 1`, `F` in chimney is `F zTop + (c - 1)(b - F zTop)`, strictly increasing in `c`!
    have h3r_gt : ‖Y'.1‖ < 3 * r - 1 := by linarith
    have hY'_s_norm : ‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ = 3 * r - 1 := by
      have hsub : (⟨q_r.1, q_r.2.1⟩ : ModelH2) = qH := Subtype.ext rfl
      change ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q_r.1, q_r.2.1⟩).2.1‖ = _
      rw [hsub]; dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply, norm_radialStretch3]
      have hnr : ‖r • θ.1‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      rw [hnr]; unfold cSeam; rw [if_neg (not_le.mpr hr_half)]
    have hY'_s_eq : (toChim ⟨q_r.1, q_r.2.1⟩).2.1 = (3 * r - 1) • θ.1 := by
      have hsub : (⟨q_r.1, q_r.2.1⟩ : ModelH2) = qH := Subtype.ext rfl
      change radialStretch3 (modelH2ToDiskCap one_pos ⟨q_r.1, q_r.2.1⟩).2.1 = _
      rw [hsub]; dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
      have hnr : ‖r • θ.1‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      dsimp only; unfold radialStretch3; rw [hnr, if_neg (not_le.mpr hr_half), smul_smul]
      congr 1; field_simp [(show r ≠ 0 by linarith)]
    have hX'_s_eq : (toChim ⟨q_r.1, q_r.2.1⟩).1.1 = aMax (3 * r - 1) • α.1 := by
      have hsub : (⟨q_r.1, q_r.2.1⟩ : ModelH2) = qH := Subtype.ext rfl
      change aMax ‖radialStretch3 (modelH2ToDiskCap one_pos ⟨q_r.1, q_r.2.1⟩).2.1‖ •
        (modelH2ToDiskCap one_pos ⟨q_r.1, q_r.2.1⟩).1.1 = _
      have hn := hY'_s_norm; change ‖radialStretch3 _‖ = 3 * r - 1 at hn
      rw [hn, hsub]; dsimp only [qH]; rw [(modelH2ToDiskCap one_pos).apply_symm_apply]
    -- Compute `F w` vs `F (h2Map p ⟨q_r.1, q_r.2.1⟩).1` in the 3 cases!
    have hhr_nn : (0 : ℝ) ≤ r := by linarith
    let wTop : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨rhoBelt r • α.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hhr_nn),
          mem_sphere_zero_iff_norm.mp α.2, mul_one]; linarith [rhoBelt_le_one hhr_nn hr_le1]⟩
    have hFzTop : F (rawTubePt D p wTop θ) = v + D.ε p * (1 - r ^ 2 * (r ^ 2 + 1)) := by
      rw [F_rawTubePt D p wTop θ]
      have hw2 : ‖wTop.1‖ ^ 2 = rhoBelt r ^ 2 := by
        dsimp only [wTop]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (rhoBelt_nonneg hhr_nn),
          mem_sphere_zero_iff_norm.mp α.2, mul_one]
      rw [hw2]; have hrb := two_mul_rhoBelt_sq r; linear_combination -D.ε p * hrb
    have hFw_calc : (‖Y'.1‖ ≤ 1 → F w = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / ‖Y'.1‖ ^ 2 + D.ε p * ‖Y'.1‖ ^ 2) ∧
        (1 < ‖Y'.1‖ → F w = F (rawTubePt D p wTop θ) + (‖Y'.1‖ - 1) * (b - F (rawTubePt D p wTop θ))) := by
      constructor
      · intro hY1
        rw [← hw_ch, chimneyPoint_of_le_one D O p X' Y' hY1]
        have hmem := ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY1⟩)).2
        have htgt : prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY1⟩)).1 ∈ (D.φ p).target := by
          have hsq := stdHandle23_norm_sq_le (D.ε_pos p) hmem
          exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith only [hsq, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm (X', ⟨Y'.1, mem_closedBall_zero_iff.mpr hY1⟩)).1)]))
        rw [D.φ_quad p _ htgt, morseQuad_prodEucIso_23]; unfold morseModel
        have hn1 : ‖Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) • X'.1‖ ^ 2 = D.ε p * (‖Y'.1‖ ^ 2 + 1) * ‖X'.1‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
        have hn2 : ‖Real.sqrt (D.ε p) • Y'.1‖ ^ 2 = D.ε p * ‖Y'.1‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (D.ε_pos p).le]
        change v + (-‖Real.sqrt (D.ε p * (‖Y'.1‖ ^ 2 + 1)) • X'.1‖ ^ 2 + ‖Real.sqrt (D.ε p) • Y'.1‖ ^ 2) = _
        rw [hn1, hn2]
        have hP_eq : r ^ 2 * (r ^ 2 + 1) = ‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1) := by
          rw [hr_prod]; dsimp only [P_val]; rw [ite_eq_left hY1]
        have hP' : D.ε p * r ^ 2 * (r ^ 2 + 1) = D.ε p * (‖X'.1‖ ^ 2 * ‖Y'.1‖ ^ 2 * (‖Y'.1‖ ^ 2 + 1)) := by
          rw [mul_assoc, hP_eq]
        rw [hP']; field_simp [hY_pos.ne']; ring
      · intro hY1
        have hs_w := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p X' Y' hY1.le (N := N) (by omega)
        have hP_eq : P_val = 2 * ‖X'.1‖ ^ 2 := by dsimp only [P_val]; rw [ite_eq_right (not_le.mpr hY1)]
        have hrho_eq : rhoBelt r = ‖X'.1‖ := by
          have h1 := two_mul_rhoBelt_sq r; rw [hr_prod, hP_eq] at h1
          nlinarith only [h1, rhoBelt_nonneg hhr_nn, hX_pos]
        have hw_m : (⟨X'.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X'.2])⟩ : Metric.closedBall (0 : Euc 2) 2) = wTop := by
          apply Subtype.ext; change X'.1 = rhoBelt r • α.1; rw [hrho_eq]; exact hX'_eq
        have hθ_m : (⟨(1 / ‖Y'.1‖) • Y'.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos hY_pos), one_div, inv_mul_cancel₀ hY_pos.ne']⟩ : unitSphere 3) = θ := rfl
        have h1 := hs_w.2.1; rw [hw_ch, hw_m, hθ_m] at h1; exact h1
    have hFs_calc : (3 * r - 1 ≤ 1 → F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) = v - D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 + D.ε p * (3 * r - 1) ^ 2) ∧
        (1 < 3 * r - 1 → F (h2MapX b D O p ⟨q_r.1, q_r.2.1⟩) = F (rawTubePt D p wTop θ) + (3 * r - 2) * (b - F (rawTubePt D p wTop θ))) := by
      constructor
      · intro h31
        change F (chimneyPoint b D O p (toChim ⟨q_r.1, q_r.2.1⟩).1 (toChim ⟨q_r.1, q_r.2.1⟩).2) = _
        rw [chimneyPoint_of_le_one D O p _ _ (by rw [hY'_s_norm]; exact h31)]
        have hmem := ((stdHandle23HomeoDisk (D.ε_pos p)).symm ((toChim ⟨q_r.1, q_r.2.1⟩).1, ⟨(toChim ⟨q_r.1, q_r.2.1⟩).2.1, mem_closedBall_zero_iff.mpr (by rw [hY'_s_norm]; exact h31)⟩)).2
        have htgt : prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm ((toChim ⟨q_r.1, q_r.2.1⟩).1, ⟨(toChim ⟨q_r.1, q_r.2.1⟩).2.1, mem_closedBall_zero_iff.mpr (by rw [hY'_s_norm]; exact h31)⟩)).1 ∈ (D.φ p).target := by
          have hsq := stdHandle23_norm_sq_le (D.ε_pos p) hmem
          exact D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; nlinarith only [hsq, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm ((toChim ⟨q_r.1, q_r.2.1⟩).1, ⟨(toChim ⟨q_r.1, q_r.2.1⟩).2.1, mem_closedBall_zero_iff.mpr (by rw [hY'_s_norm]; exact h31)⟩)).1)]))
        rw [D.φ_quad p _ htgt, morseQuad_prodEucIso_23]; unfold morseModel
        change v + (-‖Real.sqrt (D.ε p * (‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ ^ 2 + 1)) • (toChim ⟨q_r.1, q_r.2.1⟩).1.1‖ ^ 2 +
          ‖Real.sqrt (D.ε p) • (toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ ^ 2) = _
        have hn1 : ‖Real.sqrt (D.ε p * (‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ ^ 2 + 1)) • (toChim ⟨q_r.1, q_r.2.1⟩).1.1‖ ^ 2 =
            D.ε p * ((3 * r - 1) ^ 2 + 1) * aMax (3 * r - 1) ^ 2 := by
          rw [hY'_s_norm, hX'_s_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (aMax_pos (by linarith)),
            mem_sphere_zero_iff_norm.mp α.2, mul_one, mul_pow, Real.sq_sqrt (by positivity)]
        have hn2 : ‖Real.sqrt (D.ε p) • (toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ ^ 2 = D.ε p * (3 * r - 1) ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (D.ε_pos p).le, hY'_s_norm]
        rw [hn1, hn2]
        have ha2 := aMax_sq_mid (by linarith : (1 / 2 : ℝ) ≤ 3 * r - 1) h31
        rw [show (3 * r - 1 + 1) / 3 = r by ring] at ha2
        field_simp [(show 3 * r - 1 ≠ 0 by linarith)]
        linear_combination -D.ε p * ha2
      · intro h31
        change F (chimneyPoint b D O p (toChim ⟨q_r.1, q_r.2.1⟩).1 (toChim ⟨q_r.1, q_r.2.1⟩).2) = _
        have hs_s := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p (toChim ⟨q_r.1, q_r.2.1⟩).1 (toChim ⟨q_r.1, q_r.2.1⟩).2 (by rw [hY'_s_norm]; exact h31.le) (N := N) (by omega)
        have hw_m : (⟨(toChim ⟨q_r.1, q_r.2.1⟩).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q_r.1, q_r.2.1⟩).1.2])⟩ : Metric.closedBall (0 : Euc 2) 2) = wTop := by
          apply Subtype.ext; change (toChim ⟨q_r.1, q_r.2.1⟩).1.1 = rhoBelt r • α.1
          rw [hX'_s_eq, ← rhoBelt_eq_aMax (by linarith)]
        have hθ_m : (⟨(1 / ‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖) • (toChim ⟨q_r.1, q_r.2.1⟩).2.1, by
            rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (div_pos one_pos (by rw [hY'_s_norm]; linarith)), one_div, inv_mul_cancel₀ (by rw [hY'_s_norm]; linarith)]⟩ : unitSphere 3) = θ := by
          apply Subtype.ext
          change (1 / ‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖) • (toChim ⟨q_r.1, q_r.2.1⟩).2.1 = θ.1
          rw [hY'_s_norm, hY'_s_eq, smul_smul, one_div_mul_cancel (by linarith), one_smul]
        have h1 := hs_s.2.1; rw [hw_m, hθ_m] at h1
        change F (chimneyPoint b D O p (toChim ⟨q_r.1, q_r.2.1⟩).1 (toChim ⟨q_r.1, q_r.2.1⟩).2) =
          F (rawTubePt D p wTop θ) + (‖(toChim ⟨q_r.1, q_r.2.1⟩).2.1‖ - 1) * (b - F (rawTubePt D p wTop θ)) at h1
        rw [hY'_s_norm] at h1; linarith
    by_cases hY1 : ‖Y'.1‖ ≤ 1
    · by_cases h31 : 3 * r - 1 ≤ 1
      · rw [hFw_calc.1 hY1, hFs_calc.1 h31] at hgt_s
        have hinv : D.ε p * r ^ 2 * (r ^ 2 + 1) / (3 * r - 1) ^ 2 ≤ D.ε p * r ^ 2 * (r ^ 2 + 1) / ‖Y'.1‖ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [h3r_gt, hY_pos])
        have hsq_lt : ‖Y'.1‖ ^ 2 < (3 * r - 1) ^ 2 := by nlinarith only [h3r_gt, hY_pos]
        nlinarith only [hgt_s, hinv, hsq_lt, D.ε_pos p]
      · push Not at h31
        rw [hFw_calc.1 hY1, hFs_calc.2 h31] at hgt_s
        have hYsq : ‖Y'.1‖ ^ 2 ≤ 1 := by nlinarith only [hY1, hY_pos]
        have hinv : D.ε p * r ^ 2 * (r ^ 2 + 1) ≤ D.ε p * r ^ 2 * (r ^ 2 + 1) / ‖Y'.1‖ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hPnn : 0 ≤ D.ε p * r ^ 2 * (r ^ 2 + 1) := by positivity
          nlinarith only [hYsq, hPnn]
        have hFzTop_le : F (rawTubePt D p wTop θ) ≤ b := (F_rawTubePt_mem_Icc D p wTop θ).2
        nlinarith only [hgt_s, hFzTop, hFzTop_le, hinv, hYsq, h31, D.ε_pos p]
    · push Not at hY1
      have h31 : 1 < 3 * r - 1 := by linarith
      rw [hFw_calc.2 hY1, hFs_calc.2 h31] at hgt_s
      have hFzTop_le : F (rawTubePt D p wTop θ) ≤ b := (F_rawTubePt_mem_Icc D p wTop θ).2
      nlinarith only [hgt_s, hFzTop_le, h3r_gt]
  exact ⟨q_r, N, hNx', hw_on_flow.1, hw_on_flow.2⟩

set_option maxHeartbeats 400000 in
private lemma cover_lo_exterior_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_cont : Continuous r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    {D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b}
    (O : ObstacleAvoidingFlow5D D)
    {w : X} (hwa : a ≤ F w) (hwb : F w ≤ b)
    (hCh : ¬ ∃ p, ∃ X' Y', chimneyPoint b D O p X' Y' = w) :
    ∃ (M : ℕ) (x_a : {x : X // F x = a}),
      r_sm w < slabCut (2 * M + 2) ∧
      r_sm x_a.1 < slabCut (2 * (M + 1) + 2) ∧
      (∀ τ ∈ Set.Icc (a - F w) 0, O.Φ_N M τ w ∉ ⋃ p, rawHandle2 D p) ∧
      (∀ s ∈ Set.uIcc 0 (a - F w), O.Φ_N M s w ∉ obsSet D) ∧
      x_a.1 = O.Φ_N M (a - F w) w := by
  obtain ⟨M, hM⟩ := hslab_unbdd w
  have hUnion_raw_cl : IsClosed (⋃ p : CritInStrip5D F a b, rawHandle2 D p) := by
    have hlf : LocallyFinite (fun p : CritInStrip5D F a b => rawHandle2 D p) :=
      (locallyFinite_BR hr_cont hslab_mono hslab_unbdd hδ_pos D).subset fun p => fun z hz => by
        rcases rawHandle2_sub_halfBall D p hz with ⟨u, hu, hu_eq⟩
        exact ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩
    exact hlf.isClosed_iUnion fun p => by
      have hcomp : IsCompact (rawHandle2 D p) := by
        have hEq : rawHandle2 D p = (fun q : unitDisk 2 × unitDisk 3 =>
            (D.φ p).symm (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).1)) '' Set.univ := by
          ext z; constructor
          · rintro ⟨_, ⟨pt, hpt, rfl⟩, rfl⟩
            refine ⟨stdHandle23HomeoDisk (D.ε_pos p) ⟨pt, hpt⟩, Set.mem_univ _, ?_⟩
            dsimp only
            rw [(stdHandle23HomeoDisk (D.ε_pos p)).symm_apply_apply]
          · rintro ⟨q, _, rfl⟩
            exact ⟨_, ⟨_, ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).2, rfl⟩, rfl⟩
        rw [hEq]
        have hcont : Continuous (fun q : unitDisk 2 × unitDisk 3 =>
            (D.φ p).symm (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).1)) :=
          (D.φ p).continuousOn_symm.comp_continuous
            ((prodEucIso 2 3).continuous.comp
              (continuous_subtype_val.comp (stdHandle23HomeoDisk (D.ε_pos p)).symm.continuous))
            (fun q => D.cbR_sub_tgt p (Metric.mem_closedBall.mpr (by
              rw [dist_zero_right]
              have hsq := stdHandle23_norm_sq_le (D.ε_pos p) ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).2
              nlinarith only [hsq, D.ε_le_R p, D.R_pos p, D.ε_pos p,
                norm_nonneg (prodEucIso 2 3 ((stdHandle23HomeoDisk (D.ε_pos p)).symm q).1)])))
        have : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
        have : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
        exact isCompact_univ.image hcont
      exact hcomp.isClosed
  have hno_raw : ∀ τ ∈ Set.Icc (a - F w) 0, O.Φ_N M τ w ∉ ⋃ p, rawHandle2 D p := by
    by_contra hhit; push Not at hhit
    let Hit : Set ℝ := {τ ∈ Set.Icc (a - F w) 0 | O.Φ_N M τ w ∈ ⋃ p, rawHandle2 D p}
    have hHit_ne : Hit.Nonempty := by rcases hhit with ⟨τ, hτ, hm⟩; exact ⟨τ, hτ, hm⟩
    have hγ_cont : Continuous (fun τ => O.Φ_N M τ w) :=
      (O.ΦN_sm M).continuous.comp (continuous_id.prodMk continuous_const)
    have hHit_cl : IsClosed Hit := isClosed_Icc.inter (hUnion_raw_cl.preimage hγ_cont)
    let τ₂ : ℝ := sSup Hit
    have hτ₂_mem : τ₂ ∈ Hit := hHit_cl.csSup_mem hHit_ne ⟨0, fun _ h => h.1.2⟩
    have hτ₂_neg : τ₂ < 0 := lt_of_le_of_ne hτ₂_mem.1.2 fun h0 => by
      rcases Set.mem_iUnion.mp hτ₂_mem.2 with ⟨p, _, ⟨pt, hpt, rfl⟩, hpt_eq⟩
      rw [h0, O.ΦN_zero] at hpt_eq
      let d := stdHandle23HomeoDisk (D.ε_pos p) ⟨pt, hpt⟩
      let Y_d : Metric.closedBall (0 : Euc 3) 2 :=
        ⟨d.2.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp d.2.2])⟩
      refine hCh ⟨p, d.1, Y_d, ?_⟩
      rw [chimneyPoint_of_le_one D O p d.1 Y_d (mem_closedBall_zero_iff.mp d.2.2)]
      have hd_eq : (d.1, (⟨Y_d.1, mem_closedBall_zero_iff.mpr (mem_closedBall_zero_iff.mp d.2.2)⟩ : unitDisk 3)) = d := rfl
      rw [hd_eq, (stdHandle23HomeoDisk (D.ε_pos p)).symm_apply_apply]; exact hpt_eq
    obtain ⟨p, hp_raw⟩ := Set.mem_iUnion.mp hτ₂_mem.2
    have hno_after : ∀ s ∈ Set.Ioc τ₂ 0, O.Φ_N M s w ∉ ⋃ q, rawHandle2 D q := fun s hs hmem => by
      have hle := le_csSup ⟨0, fun _ h => (by exact h.1.2)⟩ (show s ∈ Hit from ⟨⟨hτ₂_mem.1.1.trans hs.1.le, hs.2⟩, hmem⟩)
      linarith [hs.1]
    -- Note `z₂ := O.Φ_N M τ₂ w` cannot be in `clObsSet D` (since `clObsSet D` is strictly inside the interior of `rawHandle2 D p`)!
    set z₂ := O.Φ_N M τ₂ w
    rcases hp_raw with ⟨_, ⟨pt₂, hpt₂, rfl⟩, hpt₂_eq⟩
    have hpt₂_b : prodEucIso 2 3 pt₂ ∈ Metric.ball (0 : Euc5) (D.R p / 2) := by
      have h1 := stdHandle23_norm_sq_le (D.ε_pos p) hpt₂
      rw [Metric.mem_ball, dist_zero_right]; nlinarith only [h1, D.ε_le_R p, D.R_pos p, D.ε_pos p, norm_nonneg (prodEucIso 2 3 pt₂)]
    have hpt₂_tgt : prodEucIso 2 3 pt₂ ∈ (D.φ p).target :=
      D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hpt₂_b))
    -- Show `‖pt₂.2‖² = D.ε p`! (Otherwise `‖pt₂.2‖² < ε`, and for small `s > 0`, `F` increases so `morseModel > -ε` and `‖v'‖² < ε`, putting `O.Φ_N M (τ₂ + s) w ∈ rawHandle2 D p`, contradicting `hno_after`!)
    have hv₂_eq : ‖pt₂.2‖ ^ 2 = D.ε p := by
      by_contra hne
      have hv₂_lt : ‖pt₂.2‖ ^ 2 < D.ε p := lt_of_le_of_ne hpt₂.2 hne
      -- Wait: if `pt₂` is in `clObsSet D`, it is ALSO in the open interior of `rawHandle2 D p` (`‖y‖² < ε/2`),
      -- and in fact ANY point of `rawHandle2 D p` with `‖pt₂.2‖² < ε` and `morseModel > -ε` is in the interior of `rawHandle2 D p`;
      -- if `morseModel = -ε` and `‖pt₂.2‖² < ε`, then `‖pt₂.1‖² ≥ ε > ε/4`, so `z₂ ∉ clObsSet D`, hence `F` strictly increases at `τ₂`!
      have hopen_int : ∀ z', z' ∈ (D.φ p).source → D.φ p z' ∈ Metric.ball (0 : Euc5) (D.R p / 2) →
          ‖((prodEucIso 2 3).symm (D.φ p z')).2‖ ^ 2 < D.ε p →
          v - D.ε p ≤ F z' → z' ∈ rawHandle2 D p := fun z' hz's hz'b hz'v hz'F => by
        have hz't : D.φ p z' ∈ (D.φ p).target :=
          D.cbR_sub_tgt p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hz'b))
        have hqF := D.φ_quad p (D.φ p z') hz't
        rw [(D.φ p).left_inv hz's] at hqF
        have hmod : -D.ε p ≤ morseModel 2 3 ((prodEucIso 2 3).symm (D.φ p z')) := by
          have := morseQuad_prodEucIso_23 ((prodEucIso 2 3).symm (D.φ p z'))
          rw [(prodEucIso 2 3).apply_symm_apply] at this; linarith
        refine ⟨D.φ p z', ⟨(prodEucIso 2 3).symm (D.φ p z'), ⟨hmod, hz'v.le⟩, (prodEucIso 2 3).apply_symm_apply _⟩,
          (D.φ p).left_inv hz's⟩
      -- `O_small` is an open neighborhood of `z₂` in `X` where `z' ∈ (D.φ p).source`, `D.φ p z' ∈ ball 0 (R/2)`, and `‖v'‖² < ε`!
      let O_euc : Set Euc5 := Metric.ball (0 : Euc5) (D.R p / 2) ∩
        {y : Euc5 | ‖((prodEucIso 2 3).symm y).2‖ ^ 2 < D.ε p}
      let O_small : Set X := (D.φ p).source ∩ (D.φ p) ⁻¹' O_euc
      have hOs_open : IsOpen O_small := (D.φ p).continuousOn.isOpen_inter_preimage (D.φ p).open_source
        (Metric.isOpen_ball.inter (isOpen_lt ((continuous_norm.comp (continuous_snd.comp (prodEucIso 2 3).symm.continuous)).pow 2) continuous_const))
      have hz₂_Os : z₂ ∈ O_small := by
        refine ⟨hpt₂_eq ▸ (D.φ p).map_target hpt₂_tgt, ?_⟩
        change D.φ p z₂ ∈ O_euc; rw [← hpt₂_eq, (D.φ p).right_inv hpt₂_tgt]
        exact ⟨hpt₂_b, by change ‖((prodEucIso 2 3).symm (prodEucIso 2 3 pt₂)).2‖ ^ 2 < D.ε p; rw [(prodEucIso 2 3).symm_apply_apply]; exact hv₂_lt⟩
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp (hOs_open.preimage hγ_cont) τ₂ hz₂_Os
      -- Pick `s ∈ (τ₂, min 0 (τ₂ + δ₁))`:
      let s : ℝ := (τ₂ + min 0 (τ₂ + δ₁)) / 2
      have hs_gt : τ₂ < s := by dsimp only [s]; linarith [lt_min hτ₂_neg (show τ₂ < τ₂ + δ₁ by linarith)]
      have hs_le0 : s ≤ 0 := by dsimp only [s]; linarith [min_le_left 0 (τ₂ + δ₁)]
      have hs_Os : O.Φ_N M s w ∈ O_small := hδ₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; dsimp only [s]
        linarith [min_le_right 0 (τ₂ + δ₁)])
      -- Check `v - D.ε p ≤ F (O.Φ_N M s w)`!
      -- Note `∀ r ∈ (τ₂, 0], O.Φ_N M r w ∉ obsSet D` (since `obsSet D ⊆ ⋃ q, rawHandle2 D q`!),
      -- so by backward `O.trap_N` on `[s, 0]` (avoiding `obsSet D`), `F (O.Φ_N M r w) = F w + r` on `[s, 0]`,
      -- and by continuity at `τ₂`, `F (O.Φ_N M τ₂ w) = F w + τ₂`, so `F (O.Φ_N M s w) = F z₂ + (s - τ₂) > F z₂ ≥ v - ε`!
      have hF_after : ∀ r ∈ Set.Ioc τ₂ 0, F (O.Φ_N M r w) = F w + r := fun r hr => by
        have htr := O.trap_N M w r hM hwa hwb
          (by linarith [hτ₂_mem.1.1, hr.1]) (by linarith [hr.2, hwb])
          (fun r' hr' => by rw [Set.uIcc_of_ge hr.2] at hr'; exact fun h => hno_after r' ⟨lt_of_lt_of_le hr.1 hr'.1, hr'.2⟩ (obsSet_subset_iUnion_rawHandle2 D h))
          r Set.right_mem_uIcc
        exact htr.2.1
      have hF_z2 : F z₂ = F w + τ₂ := by
        -- Limit of `F (O.Φ_N M r w) = F w + r` as `r → τ₂⁺`!
        have hlim1 : Tendsto (fun r => F (O.Φ_N M r w)) (𝓝[>] τ₂) (𝓝 (F z₂)) :=
          (hF_sm.continuous.comp hγ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun r => F w + r) (𝓝[>] τ₂) (𝓝 (F w + τ₂)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : (fun r => F (O.Φ_N M r w)) =ᶠ[𝓝[>] τ₂] fun r => F w + r := by
          filter_upwards [Ioo_mem_nhdsGT hτ₂_neg] with r hr; exact hF_after r ⟨hr.1, hr.2.le⟩
        exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
      have hFs_ge : v - D.ε p ≤ F (O.Φ_N M s w) := by
        have hFz2_ge : v - D.ε p ≤ F z₂ := (rawHandle2_F_bounds D p ⟨_, ⟨pt₂, hpt₂, rfl⟩, hpt₂_eq⟩).1
        rw [hF_after s ⟨hs_gt, hs_le0⟩]; linarith
      exact hno_after s ⟨hs_gt, hs_le0⟩ (Set.mem_iUnion.mpr ⟨p, hopen_int _ hs_Os.1 hs_Os.2.1 hs_Os.2.2 hFs_ge⟩)
    -- Now `‖pt₂.2‖² = D.ε p` and `-ε ≤ -‖pt₂.1‖² + ε ⇒ ‖pt₂.1‖² ≤ 2 ε`, so `z₂ = rawTubePt D p X₂ θ₂`!
    have hu₂_le : ‖pt₂.1‖ ^ 2 ≤ 2 * D.ε p := by have h1 : -D.ε p ≤ -‖pt₂.1‖ ^ 2 + ‖pt₂.2‖ ^ 2 := hpt₂.1; linarith
    let X₂ : unitDisk 2 := ⟨(1 / Real.sqrt (2 * D.ε p)) • pt₂.1, by
      unfold unitDisk; rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (by linarith [D.ε_pos p])))]
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr (by linarith [D.ε_pos p]))]
      have hsq : ‖pt₂.1‖ ^ 2 ≤ Real.sqrt (2 * D.ε p) ^ 2 := by rw [Real.sq_sqrt (by linarith [D.ε_pos p])]; exact hu₂_le
      nlinarith only [hsq, norm_nonneg pt₂.1, Real.sqrt_nonneg (2 * D.ε p)]⟩
    let θ₂ : unitSphere 3 := ⟨(1 / Real.sqrt (D.ε p)) • pt₂.2, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (D.ε_pos p))), one_div_mul_eq_div,
        div_eq_one_iff_eq (Real.sqrt_pos.mpr (D.ε_pos p)).ne']
      have hsq : ‖pt₂.2‖ ^ 2 = Real.sqrt (D.ε p) ^ 2 := by rw [Real.sq_sqrt (D.ε_pos p).le]; exact hv₂_eq
      nlinarith only [hsq, norm_nonneg pt₂.2, Real.sqrt_nonneg (D.ε p)]⟩
    let w₂ : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨X₂.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₂.2])⟩
    have hz₂_tube : z₂ = rawTubePt D p w₂ θ₂ := by
      rw [← hpt₂_eq]; unfold rawTubePt; congr 1; congr 1; apply Prod.ext
      · dsimp only [w₂, X₂]; rw [smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr (by linarith [D.ε_pos p])).ne', one_smul]
      · dsimp only [θ₂]; rw [smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr (D.ε_pos p)).ne', one_smul]
    -- And `w = O.Φ_N M (-τ₂) z₂` with `0 < -τ₂ ≤ b - F z₂`, so `w = chimneyPoint b D O p X₂ Y₂`!
    have hFz₂_lt : F z₂ < b := by
      rw [hz₂_tube]; have hFz2 := F_rawTubePt D p w₂ θ₂
      have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
      nlinarith only [hFz2, hε2, sq_nonneg ‖w₂.1‖, D.ε_pos p, hvb]
    have hz₂_nobs : z₂ ∉ obsSet D := by
      rw [← hpt₂_eq, mem_obsSet_of_mem_BR_iff D p (Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hpt₂_b))]
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have h1 : Real.sqrt (D.ε p / 4) ^ 2 ≤ ‖prodEucIso 2 3 pt₂‖ ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg (D.ε_pos p).le (by norm_num)), prodEucIso_norm_sq, hv₂_eq]; linarith [sq_nonneg ‖pt₂.1‖, D.ε_pos p]
      nlinarith only [h1, Real.sqrt_nonneg (D.ε p / 4), norm_nonneg (prodEucIso 2 3 pt₂)]
    have hav_τ₂ : ∀ s ∈ Set.uIcc 0 τ₂, O.Φ_N M s w ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge hτ₂_neg.le] at hs
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hz₂_nobs
      · exact fun h => hno_after s ⟨hlt, hs.2⟩ (obsSet_subset_iUnion_rawHandle2 D h)
    have htr_τ₂ := O.trap_N M w τ₂ hM hwa hwb
      (by linarith [hτ₂_mem.1.1]) (by linarith [hwb]) hav_τ₂ τ₂ Set.right_mem_uIcc
    have hFz₂ : F z₂ = F w + τ₂ := htr_τ₂.2.1
    let c₂ : ℝ := 1 + (-τ₂) / (b - F z₂)
    have hc₂_gt1 : 1 < c₂ := by
      dsimp only [c₂]
      have hpos1 : 0 < -τ₂ := by linarith
      have hpos2 : 0 < b - F z₂ := by linarith
      linarith [div_pos hpos1 hpos2]
    have hc₂_le2 : c₂ ≤ 2 := by
      dsimp only [c₂]; have : (-τ₂) / (b - F z₂) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hwb])
      linarith
    let Y₂ : Metric.closedBall (0 : Euc 3) 2 := ⟨c₂ • θ₂.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        mem_sphere_zero_iff_norm.mp θ₂.2, mul_one]; exact hc₂_le2⟩
    have hnY₂ : ‖Y₂.1‖ = c₂ := by
      dsimp only [Y₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        mem_sphere_zero_iff_norm.mp θ₂.2, mul_one]
    let M' : ℕ := max M (D.slabOf p)
    have hs₂ := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
      O p X₂ Y₂ (by rw [hnY₂]; exact hc₂_gt1.le) (N := M') (by omega)
    have hagree' := O.agree_N M M' w τ₂ hM (lt_of_lt_of_le hM (hslab_mono.monotone (by omega)))
      hwa hwb (by linarith [hτ₂_mem.1.1]) (by linarith [hwb]) hav_τ₂
    refine hCh ⟨p, X₂, Y₂, ?_⟩
    have hθ_m : (⟨(1 / ‖Y₂.1‖) • Y₂.1, by
        rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (by rw [hnY₂]; linarith)), one_div, inv_mul_cancel₀ (by rw [hnY₂]; linarith)]⟩ : unitSphere 3) = θ₂ := by
      apply Subtype.ext; dsimp only [Y₂]; rw [hnY₂, smul_smul, one_div_mul_cancel (by linarith), one_smul]
    have hw_m : (⟨X₂.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp X₂.2])⟩ : Metric.closedBall (0 : Euc 2) 2) = w₂ := rfl
    have hmul : (‖Y₂.1‖ - 1) * (b - F (rawTubePt D p w₂ θ₂)) = -τ₂ := by
      rw [hnY₂, ← hz₂_tube]; dsimp only [c₂]; rw [add_sub_cancel_left, div_mul_cancel₀ _ (by linarith)]
    have h1 := hs₂.1; rw [hθ_m, hw_m, hmul, ← hz₂_tube] at h1
    rw [h1]
    dsimp only [z₂]; rw [hagree' τ₂ Set.right_mem_uIcc, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
  -- Since `O.Φ_N M τ w ∉ ⋃ p, rawHandle2 D p` on `[a - F w, 0]`, it avoids `obsSet D` too!
  have hav_dn : ∀ s ∈ Set.uIcc 0 (a - F w), O.Φ_N M s w ∉ obsSet D := fun s hs => by
    rw [Set.uIcc_of_ge (by linarith [hwa])] at hs
    exact fun h => hno_raw s hs (obsSet_subset_iUnion_rawHandle2 D h)
  have htr_dn := O.trap_N M w (a - F w) hM hwa hwb
    (by linarith) (by linarith) hav_dn (a - F w) Set.right_mem_uIcc
  let x_a : {x : X // F x = a} := ⟨O.Φ_N M (a - F w) w, by rw [htr_dn.2.1]; ring⟩
  have hx_r : r_sm x_a.1 < slabCut (2 * (M + 1) + 2) :=
    lt_trans htr_dn.1 (hslab_mono (by omega))
  -- Verify `F w ≤ hSeam x_a`!
  exact ⟨M, x_a, hM, hx_r, hno_raw, hav_dn, rfl⟩

set_option maxHeartbeats 8000000 in
/-- **Main Pure 2-Handle Layer Theorem (`exists_lower2HandleLayer_of_morse2Trajectories_5d`)**:
Unconditionally constructs `Morse2LayerPackage5D` from `(D, O, T)` using the exact radial-stretch
and flared-seam handle chart on `ModelH2 = D² × D³`! -/
theorem exists_lower2HandleLayer_of_morse2Trajectories_5d
    {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]
    {F r_sm : X → ℝ} (hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ r_sm)
    {slabCut δ_wall : ℕ → ℝ} (hslab_mono : StrictMono slabCut)
    (hslab_unbdd : ∀ x : X, ∃ N : ℕ, r_sm x < slabCut (2 * N + 2))
    (hδ_pos : ∀ k, 0 < δ_wall k)
    {a v b : ℝ} (hav : a < v) (hvb : v < b)
    (hK_cpt : ∀ k : ℕ, IsCompact {x : X | r_sm x ≤ slabCut k ∧ a ≤ F x ∧ F x ≤ b})
    {hreg_b : ∀ x : X, F x = b → ¬ IsCriticalPt 5 F x}
    (D : AdaptedMorse2StripData5D F r_sm slabCut δ_wall a v b)
    (O : ObstacleAvoidingFlow5D D)
    (T : Morse2TrajectoriesData5D hF_sm hreg_b D O) :
    Nonempty (Morse2LayerPackage5D hF_sm hreg_b D O T) := by
  classical
  have hr_cont : Continuous r_sm := hr_sm.continuous
  let W_ab := {x : X // a ≤ F x ∧ F x ≤ b}
  let M_a := {x : X // F x = a}
  let M_b := {x : X // F x = b}
  let DomA : Set M_a := (⋃ p, T.attach2Map p '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ
  -- Step 1: Define `h2Map p : ModelH2 → W_ab` and `H2 p = Set.range (h2Map p)`.
  -- Step 1: Define `h2Map p : ModelH2 → W_ab` and `H2 p = Set.range (h2Map p)`.
  let h2Map : CritInStrip5D F a b → ModelH2 → W_ab := fun p q =>
    ⟨h2MapX b D O p q,
      chimneyPoint_F_mem_Icc hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p _ _⟩
  have hh2Map_cont : ∀ p, Continuous (h2Map p) := fun p =>
    ((continuous_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p).comp continuous_toChim).subtype_mk _
  have hh2Map_inj : ∀ p, Function.Injective (h2Map p) := fun p q₁ q₂ hEq =>
    injective_toChim (injective_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T p
      (congrArg Subtype.val hEq))
  have hModelH2_cpt : CompactSpace ModelH2 := by
    have : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
    exact (modelH2ToDiskCap one_pos).symm.compactSpace
  have hh2_emb : ∀ p, Topology.IsClosedEmbedding (h2Map p) := fun p =>
    (hh2Map_cont p).isClosedEmbedding (hh2Map_inj p)
  let H2 : CritInStrip5D F a b → Set W_ab := fun p => Set.range (h2Map p)
  let h2Chart : ∀ p, H2 p ≃ₜ ModelH2 := fun p =>
    ((hh2_emb p).isEmbedding.toHomeomorph).symm
  have hh2Chart_symm : ∀ p (q : ModelH2), ((h2Chart p).symm q).1 = h2Map p q := fun _ _ => rfl
  -- Step 2: Attaching homeomorphisms `attach2 p : ModelA2 ≃ₜ A p` with `(attach2 p q).1 = T.attach2Map p q` by `rfl`!
  have hModelA2_cpt : CompactSpace ModelA2 := by
    have hcl : IsClosed {q : ModelH2 | q.1 ∈ ModelA2} := by
      have hEq : {q : ModelH2 | q.1 ∈ ModelA2} = (fun q : ModelH2 => (modelH2ToDiskCap one_pos q).1.1) ⁻¹' unitSphere 2 := by
        ext q; exact (modelH2ToDiskCap_mem_ModelA2 one_pos q).symm
      rw [hEq]
      exact Metric.isClosed_sphere.preimage (continuous_subtype_val.comp (continuous_fst.comp (modelH2ToDiskCap one_pos).continuous))
    have : CompactSpace {q : ModelH2 | q.1 ∈ ModelA2} := isCompact_iff_compactSpace.mp hcl.isCompact
    have eA : ModelA2 ≃ₜ {q : ModelH2 | q.1 ∈ ModelA2} :=
      { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2⟩
        invFun := fun q => ⟨q.1.1, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact eA.symm.compactSpace
  let A_set : CritInStrip5D F a b → Set M_a := fun p => Set.range (T.attach2Map p)
  have hA_emb : ∀ p, Topology.IsClosedEmbedding (T.attach2Map p) := fun p =>
    (T.continuous_attach2Map p).isClosedEmbedding (T.injective_attach2Map p)
  let attach2 : ∀ p, ModelA2 ≃ₜ A_set p := fun p => (hA_emb p).isEmbedding.toHomeomorph
  have hattach2_val : ∀ p (q : ModelA2), (attach2 p q).1 = T.attach2Map p q := fun _ _ => rfl
  -- Step 3: Exact flowline identity on `ModelA2` (from hoisted `seam_flow_exact_5d`)!
  have hseam_flow := seam_flow_exact_5d hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T
  let hSeam : M_a → ℝ := fun x =>
    if hx : ∃ p, x ∈ A_set p then
      let p := hx.choose
      let q : ModelA2 := (attach2 p).symm ⟨x, hx.choose_spec⟩
      F (h2Map p ⟨q.1, q.2.1⟩).1
    else b
  have hhSeam_attach : ∀ (p : CritInStrip5D F a b) (q : ModelA2),
      hSeam (T.attach2Map p q) = F (h2Map p ⟨q.1, q.2.1⟩).1 := by
    intro p q
    have hx : ∃ p', T.attach2Map p q ∈ A_set p' := ⟨p, q, rfl⟩
    unfold hSeam; rw [dif_pos hx]
    have hp_eq : hx.choose = p := by
      by_contra hne
      exact Set.disjoint_left.mp (T.disjoint_attach2Map hne) hx.choose_spec ⟨q, rfl⟩
    have hq_eq : (attach2 hx.choose).symm ⟨T.attach2Map p q, hx.choose_spec⟩ = q := by
      apply (attach2 hx.choose).injective
      apply Subtype.ext
      rw [(attach2 hx.choose).apply_symm_apply]
      change T.attach2Map p q = T.attach2Map hx.choose q
      rw [hp_eq]
    dsimp only
    rw [hq_eq, hp_eq]
  have hhSeam_corner : ∀ (p : CritInStrip5D F a b) (q : ModelA2), q.1 ∈ ModelBelt2 →
      hSeam (T.attach2Map p q) = b := fun p q hB => by
    rw [hhSeam_attach p q]
    exact (h2MapX_F_eq_b_iff hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p ⟨q.1, q.2.1⟩).mpr hB
  have hhSeam_DomA : ∀ x ∈ DomA, hSeam x = b := by
    intro x hx
    by_cases hex : ∃ p, x ∈ A_set p
    · rcases hex with ⟨p, q, rfl⟩
      have hB : q.1 ∈ ModelBelt2 := by
        by_contra hnotB
        exact hx (Set.mem_iUnion.mpr ⟨p, q, hnotB, rfl⟩)
      exact hhSeam_corner p q hB
    · unfold hSeam; rw [dif_neg hex]
  have hhSeam_bounds : ∀ x : M_a, a < hSeam x ∧ hSeam x ≤ b := by
    intro x
    by_cases hex : ∃ p, x ∈ A_set p
    · rcases hex with ⟨p, q, rfl⟩
      rw [hhSeam_attach p q]
      exact ⟨(hseam_flow p q).1, (hseam_flow p q).2.1⟩
    · unfold hSeam; rw [dif_neg hex]; exact ⟨by linarith, le_rfl⟩
  have hh2_F_eq_b_iff := h2MapX_F_eq_b_iff hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O
  have hh2_belt_val := h2MapX_belt_val hF_sm T
  have hisOpen_intAttach := isOpen_intAttach_5d hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T
  have hDomA_cl : IsClosed DomA := isClosed_compl_iff.mpr (isOpen_iUnion hisOpen_intAttach)
  have hhSeam_cont : Continuous hSeam := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := T.locallyFinite_attach2Map x₀
    obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀_V₀⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    let F_fin : Finset (CritInStrip5D F a b) := hU₀_fin.toFinset
    -- Restrict to the open set `V₀` where `hSeam` is covered by the finite closed cover `{DomA} ∪ {A_set p | p ∈ F_fin}`!
    have hcov_V₀ : V₀ ⊆ DomA ∪ ⋃ p ∈ F_fin, A_set p := fun x hx => by
      by_cases hD : x ∈ DomA
      · exact Or.inl hD
      · obtain ⟨p, q, _, rfl⟩ := Set.mem_iUnion.mp (not_not.mp hD)
        have hp_fin : p ∈ F_fin := hU₀_fin.mem_toFinset.mpr ⟨T.attach2Map p q, ⟨q, rfl⟩, hV₀_sub hx⟩
        exact Or.inr (Set.mem_biUnion hp_fin ⟨q, rfl⟩)
    -- Show `ContinuousOn hSeam V₀` by closed cover of `V₀`!
    have hc_V₀ : ContinuousOn hSeam V₀ := by
      rw [continuousOn_iff_continuous_restrict]
      rw [continuous_iff_isClosed]
      intro S hS
      let fV : V₀ → ℝ := fun x => hSeam x.1
      have hpre : fV ⁻¹' S = (((Subtype.val : V₀ → M_a) ⁻¹' DomA) ∩ fV ⁻¹' S) ∪
          ⋃ p ∈ F_fin, (((Subtype.val : V₀ → M_a) ⁻¹' A_set p) ∩ fV ⁻¹' S) := by
        ext x
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion]
        have hx := hcov_V₀ x.2
        rcases hx with hD | hA
        · constructor
          · intro h; exact Or.inl ⟨hD, h⟩
          · rintro (⟨_, h⟩ | ⟨_, _, _, h⟩) <;> exact h
        · obtain ⟨p, hp, hxA⟩ := Set.mem_iUnion₂.mp hA
          constructor
          · intro h; exact Or.inr ⟨p, hp, hxA, h⟩
          · rintro (⟨_, h⟩ | ⟨_, _, _, h⟩) <;> exact h
      change IsClosed (fV ⁻¹' S)
      rw [hpre]
      refine IsClosed.union ?_ (F_fin.finite_toSet.isClosed_biUnion fun p _ => ?_)
      · have hcD : ContinuousOn fV ((Subtype.val : V₀ → M_a) ⁻¹' DomA) :=
          continuousOn_const.congr fun x hx => hhSeam_DomA x.1 hx
        exact hcD.preimage_isClosed_of_isClosed (hDomA_cl.preimage continuous_subtype_val) hS
      · have hAp_cl : IsClosed (A_set p) := (hA_emb p).isClosed_range
        have hcAp : ContinuousOn hSeam (A_set p) := by
          have hg : Continuous (fun z : A_set p => F (h2Map p ⟨((attach2 p).symm z).1, ((attach2 p).symm z).2.1⟩).1) :=
            hF_sm.continuous.comp (continuous_subtype_val.comp
              ((hh2Map_cont p).comp (((continuous_subtype_val.comp (attach2 p).symm.continuous).subtype_mk _))))
          rw [continuousOn_iff_continuous_restrict]
          refine hg.congr fun z => ?_
          obtain ⟨q, hq⟩ := z.2
          have hz_eq : z = attach2 p q := Subtype.ext hq.symm
          rw [hz_eq, (attach2 p).symm_apply_apply]
          exact (hhSeam_attach p q).symm
        have hcfV : ContinuousOn fV ((Subtype.val : V₀ → M_a) ⁻¹' A_set p) :=
          hcAp.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
        exact hcfV.preimage_isClosed_of_isClosed (hAp_cl.preimage continuous_subtype_val) hS
    exact hc_V₀.continuousAt (hV₀_open.mem_nhds hx₀_V₀)
  -- Step 5: Universal `clObsSet D`-avoidance on `[0, hSeam x - a]` for EVERY `x : M_a`, plus `collarLo` & `collarLoHomeo`!
  have havoid_to_seam : ∀ (x : M_a) (N : ℕ), r_sm x.1 < slabCut (2 * N + 2) →
      (∀ τ ∈ Set.Icc 0 (hSeam x - a), O.Φ_N N τ x.1 ∉ clObsSet D) ∧
      (∀ τ ∈ Set.Ico 0 (hSeam x - a), O.Φ_N N τ x.1 ∉ ⋃ p', Set.range (h2MapX b D O p')) := by
    intro x N hxN
    by_cases hex : ∃ p, x ∈ A_set p
    · rcases hex with ⟨p, q, rfl⟩
      rw [hhSeam_attach p q]
      exact ⟨(hseam_flow p q).2.2 N hxN |>.1, (hseam_flow p q).2.2 N hxN |>.2.2⟩
    · have hxD : x ∈ DomA := by
        intro hmem; obtain ⟨p, q, _, rfl⟩ := Set.mem_iUnion.mp hmem; exact hex ⟨p, q, rfl⟩
      rw [hhSeam_DomA x hxD]
      have hup := T.avoid_up_not_intAttach x hxD N hxN
      refine ⟨hup.1, fun τ hτ => ?_⟩
      rintro ⟨_, ⟨p', rfl⟩, q', hq'_eq⟩
      let pr := toChim q'
      by_cases hY' : ‖pr.2.1‖ ≤ 1
      · have hmH : O.Φ_N N τ x.1 ∈ rawHandle2 D p' :=
          hq'_eq ▸ chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 pr.2 hY'
        obtain ⟨q_a, _, hx_eq, _⟩ := (hup.2 τ ⟨hτ.1, hτ.2.le⟩ p').mp hmH
        exact hex ⟨p', q_a, hx_eq.symm⟩
      · push Not at hY'
        let M' : ℕ := max N (D.slabOf p')
        have hs' := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
          O p' pr.1 pr.2 hY'.le (N := M') (by omega)
        let θ' : unitSphere 3 := ⟨(1 / ‖pr.2.1‖) • pr.2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨pr.1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp pr.1.2])⟩
        let z' := rawTubePt D p' w' θ'
        let τ' := (‖pr.2.1‖ - 1) * (b - F z')
        have hFz'_Icc := F_rawTubePt_mem_Icc D p' w' θ'
        have hagree' := O.agree_N N M' x.1 (b - a) hxN
          (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega)))
          (by rw [x.2]) (by rw [x.2]; linarith) (by rw [x.2]; linarith) (by rw [x.2]; linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hup.1 s hs (obsSet_subset_clObsSet D h))
        have htr_x := O.trap_N N x.1 (b - a) hxN (by rw [x.2]) (by rw [x.2]; linarith)
          (by rw [x.2]; linarith) (by rw [x.2]; linarith)
          (fun s hs => by rw [Set.uIcc_of_le (by linarith)] at hs; exact fun h => hup.1 s hs (obsSet_subset_clObsSet D h))
          τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le⟩)
        have hF_τ : F (O.Φ_N N τ x.1) = a + τ := by rw [htr_x.2.1, x.2]
        have hEqM' : O.Φ_N M' τ x.1 = O.Φ_N M' τ' z' := by
          rw [← hagree' τ (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hτ.1, hτ.2.le⟩), ← hq'_eq]; exact hs'.1
        have hz'_eq : z' = O.Φ_N M' (τ - τ') x.1 := by
          have h1 := congrArg (O.Φ_N M' (-τ')) hEqM'
          rw [O.ΦN_add, O.ΦN_add, neg_add_cancel, O.ΦN_zero] at h1
          rw [← h1]; congr 1; ring
        have hFz'_eq : F z' = a + τ - τ' := by
          have h1 := hs'.2.1; change F (h2MapX b D O p' q') = F z' + τ' at h1
          rw [hq'_eq, hF_τ] at h1; linarith
        have hz'_in_H : z' ∈ rawHandle2 D p' := by
          have hY1 : ‖(⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ : Metric.closedBall (0 : Euc 3) 2).1‖ = 1 :=
            mem_sphere_zero_iff_norm.mp θ'.2
          have hz'_ch := chimneyPoint_eq_rawTubePt_of_norm_eq_one D O p' pr.1
            ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ hY1
          have hz'_eq_ch : z' = chimneyPoint b D O p' pr.1
              ⟨θ'.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp θ'.2]; norm_num)⟩ := by
            rw [hz'_ch]
          rw [hz'_eq_ch]
          exact chimneyPoint_mem_rawHandle2_of_le_one D O p' pr.1 _ hY1.le
        have hup' := T.avoid_up_not_intAttach x hxD M' (lt_of_lt_of_le hxN (hslab_mono.monotone (by omega)))
        obtain ⟨q_a, _, hx_eq, _⟩ := (hup'.2 (τ - τ') ⟨by linarith [hFz'_Icc.1], by linarith [hτ.2, hs'.2.2.1]⟩ p').mp (hz'_eq ▸ hz'_in_H)
        exact hex ⟨p', q_a, hx_eq.symm⟩
  -- Define `collarLoMap : M_a × Icc 0 (1/3) → W_ab`!
  have hcol_mem : ∀ (p : M_a × Set.Icc (0 : ℝ) (1 / 3)),
      let τ := (3 * p.2.1) * (hSeam p.1 - a)
      a ≤ F (O.Φ_ext τ p.1.1) ∧ F (O.Φ_ext τ p.1.1) ≤ b := by
    intro p τ
    obtain ⟨N, hN⟩ := hslab_unbdd p.1.1
    have hsb := hhSeam_bounds p.1
    have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith [p.2.2.1]) (by linarith [hsb.1])
    have hτ_le : τ ≤ hSeam p.1 - a := by
      have h3t : 3 * p.2.1 ≤ 1 := by linarith [p.2.2.2]
      nlinarith [hsb.1]
    have hav := (havoid_to_seam p.1 N hN).1
    have hEq := O.Φ_ext_eq_N N p.1.1 τ hN (by rw [p.1.2]) (by rw [p.1.2]; linarith)
      (by rw [p.1.2]; linarith) (by rw [p.1.2]; linarith [hsb.2])
      (fun s hs => by rw [Set.uIcc_of_le hτ_nn] at hs; exact fun h => hav s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))
      τ (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
    have htr := O.trap_N N p.1.1 τ hN (by rw [p.1.2]) (by rw [p.1.2]; linarith)
      (by rw [p.1.2]; linarith) (by rw [p.1.2]; linarith [hsb.2])
      (fun s hs => by rw [Set.uIcc_of_le hτ_nn] at hs; exact fun h => hav s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))
      τ (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
    rw [hEq, htr.2.1, p.1.2]; exact ⟨by linarith, by linarith [hsb.2]⟩
  let collarLoMap : M_a × Set.Icc (0 : ℝ) (1 / 3) → W_ab := fun p =>
    ⟨O.Φ_ext ((3 * p.2.1) * (hSeam p.1 - a)) p.1.1, hcol_mem p⟩
  have hcol_eq_N : ∀ (p : M_a × Set.Icc (0 : ℝ) (1 / 3)) (N : ℕ),
      r_sm p.1.1 < slabCut (2 * N + 2) →
      (collarLoMap p).1 = O.Φ_N N ((3 * p.2.1) * (hSeam p.1 - a)) p.1.1 ∧
      F (collarLoMap p).1 = a + (3 * p.2.1) * (hSeam p.1 - a) := by
    intro p N hN
    have hsb := hhSeam_bounds p.1
    set τ := (3 * p.2.1) * (hSeam p.1 - a)
    have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith [p.2.2.1]) (by linarith [hsb.1])
    have hτ_le : τ ≤ hSeam p.1 - a := by
      have : 3 * p.2.1 ≤ 1 := by linarith [p.2.2.2]
      nlinarith only [this, hsb.1]
    have hav := (havoid_to_seam p.1 N hN).1
    have hEq := O.Φ_ext_eq_N N p.1.1 τ hN (by rw [p.1.2]) (by rw [p.1.2]; linarith)
      (by rw [p.1.2]; linarith) (by rw [p.1.2]; linarith [hsb.2])
      (fun s hs => by rw [Set.uIcc_of_le hτ_nn] at hs; exact fun h => hav s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))
      τ (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
    have htr := O.trap_N N p.1.1 τ hN (by rw [p.1.2]) (by rw [p.1.2]; linarith)
      (by rw [p.1.2]; linarith) (by rw [p.1.2]; linarith [hsb.2])
      (fun s hs => by rw [Set.uIcc_of_le hτ_nn] at hs; exact fun h => hav s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))
      τ (by rw [Set.uIcc_of_le hτ_nn]; exact ⟨hτ_nn, le_rfl⟩)
    exact ⟨hEq, by change F (O.Φ_ext τ p.1.1) = _; rw [hEq, htr.2.1, p.1.2]⟩
  have hcol_cont : Continuous collarLoMap := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro p₀
    obtain ⟨N, hN⟩ := hslab_unbdd p₀.1.1
    have hO : IsOpen {p : M_a × Set.Icc (0 : ℝ) (1 / 3) | r_sm p.1.1 < slabCut (2 * N + 2)} :=
      isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
    have hev : (fun p => (collarLoMap p).1) =ᶠ[𝓝 p₀]
        fun p => O.Φ_N N ((3 * p.2.1) * (hSeam p.1 - a)) p.1.1 := by
      filter_upwards [hO.mem_nhds hN] with p hp; exact (hcol_eq_N p N hp).1
    have hN_cont : Continuous (fun p : M_a × Set.Icc (0 : ℝ) (1 / 3) =>
        O.Φ_N N ((3 * p.2.1) * (hSeam p.1 - a)) p.1.1) :=
      (O.ΦN_sm N).continuous.comp
        ((((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
          ((hhSeam_cont.comp continuous_fst).sub continuous_const))).prodMk
          (continuous_subtype_val.comp continuous_fst))
    exact hN_cont.continuousAt.congr hev.symm
  -- Exact backward recovery from any `w = collarLoMap (x, t)`:
  have hcol_back : ∀ (p : M_a × Set.Icc (0 : ℝ) (1 / 3)) (M : ℕ),
      r_sm (collarLoMap p).1 < slabCut (2 * M + 2) →
      O.Φ_N M (a - F (collarLoMap p).1) (collarLoMap p).1 = p.1.1 ∧
      r_sm p.1.1 < slabCut (2 * M + 3) := by
    intro p M hM
    obtain ⟨Nx, hNx⟩ := hslab_unbdd p.1.1
    let N : ℕ := max Nx M
    have hNx' : r_sm p.1.1 < slabCut (2 * N + 2) := lt_of_lt_of_le hNx (hslab_mono.monotone (by omega))
    have hcolN := hcol_eq_N p N hNx'
    have hsb := hhSeam_bounds p.1
    set τ := (3 * p.2.1) * (hSeam p.1 - a)
    have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith [p.2.2.1]) (by linarith [hsb.1])
    have hτ_le : τ ≤ hSeam p.1 - a := by
      have : 3 * p.2.1 ≤ 1 := by linarith [p.2.2.2]
      nlinarith only [this, hsb.1]
    have havN := (havoid_to_seam p.1 N hNx').1
    have hav_back_N : ∀ s ∈ Set.uIcc 0 (-τ), O.Φ_N N s (collarLoMap p).1 ∉ obsSet D := fun s hs => by
      rw [Set.uIcc_of_ge (by linarith)] at hs
      rw [hcolN.1, O.ΦN_add]
      exact fun h => havN (s + τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (obsSet_subset_clObsSet D h)
    have hagree := O.agree_N N M (collarLoMap p).1 (-τ)
      (lt_of_lt_of_le hM (hslab_mono.monotone (by omega))) hM
      (collarLoMap p).2.1 (collarLoMap p).2.2
      (by rw [hcolN.2]; linarith) (by rw [hcolN.2]; linarith) hav_back_N
    have hav_back_M : ∀ s ∈ Set.uIcc 0 (-τ), O.Φ_N M s (collarLoMap p).1 ∉ obsSet D := fun s hs => by
      rw [← hagree s hs]; exact hav_back_N s hs
    have htrM := O.trap_N M (collarLoMap p).1 (-τ) hM (collarLoMap p).2.1 (collarLoMap p).2.2
      (by rw [hcolN.2]; linarith) (by rw [hcolN.2]; linarith) hav_back_M (-τ) Set.right_mem_uIcc
    have hF_neg : a - F (collarLoMap p).1 = -τ := by rw [hcolN.2]; ring
    have hrec : O.Φ_N M (-τ) (collarLoMap p).1 = p.1.1 := by
      rw [← hagree (-τ) Set.right_mem_uIcc, hcolN.1, O.ΦN_add, neg_add_cancel, O.ΦN_zero]
    rw [hF_neg, hrec]
    exact ⟨rfl, hrec ▸ htrM.1⟩
  have hcol_inj : Function.Injective collarLoMap := by
    intro p₁ p₂ hEq
    obtain ⟨M, hM⟩ := hslab_unbdd (collarLoMap p₁).1
    have hb1 := hcol_back p₁ M hM
    have hb2 := hcol_back p₂ M (hEq ▸ hM)
    have hx_eq : p₁.1 = p₂.1 := Subtype.ext (by rw [← hb1.1, ← hb2.1, hEq])
    have hF1 := (hcol_eq_N p₁ (M + 1) (lt_trans hb1.2 (hslab_mono (by omega)))).2
    have hF2 := (hcol_eq_N p₂ (M + 1) (lt_trans hb2.2 (hslab_mono (by omega)))).2
    rw [hEq, hx_eq] at hF1
    have hsb := hhSeam_bounds p₂.1
    have ht_eq : p₁.2 = p₂.2 := Subtype.ext (by nlinarith [hsb.1])
    exact Prod.ext hx_eq ht_eq
  let collarLo : Set W_ab := Set.range collarLoMap
  have hcol_closed : IsClosed collarLo := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro w₀ hw₀
    obtain ⟨M, hM⟩ := hslab_unbdd w₀.1
    let K_M : Set M_a := {x : M_a | r_sm x.1 ≤ slabCut (2 * M + 3)}
    have hKM_cpt : IsCompact K_M := by
      have hK_X : IsCompact {x : X | r_sm x ≤ slabCut (2 * M + 3) ∧ F x = a} :=
        (hK_cpt (2 * M + 3)).of_isClosed_subset
          ((isClosed_le hr_cont continuous_const).inter (isClosed_eq hF_sm.continuous continuous_const))
          (fun x hx => ⟨hx.1, hx.2.symm.le, hx.2.symm ▸ (hav.le.trans hvb.le)⟩)
      have himg : ((Subtype.val : M_a → X) '' K_M) = {x : X | r_sm x ≤ slabCut (2 * M + 3) ∧ F x = a} := by
        ext x; constructor
        · rintro ⟨⟨z, hz⟩, hzr, rfl⟩; exact ⟨hzr, hz⟩
        · rintro ⟨hxr, hxF⟩; exact ⟨⟨x, hxF⟩, hxr, rfl⟩
      exact (Topology.IsInducing.subtypeVal'.isCompact_iff).mpr (himg.symm ▸ hK_X)
    have hImg_closed : IsClosed (collarLoMap '' (K_M ×ˢ Set.univ)) :=
      (hKM_cpt.prod isCompact_univ).image hcol_cont |>.isClosed
    let U_M : Set W_ab := {w : W_ab | r_sm w.1 < slabCut (2 * M + 2)} \ (collarLoMap '' (K_M ×ˢ Set.univ))
    have hUM_open : IsOpen U_M :=
      (isOpen_lt (hr_cont.comp continuous_subtype_val) continuous_const).sdiff hImg_closed
    have hw₀_UM : w₀ ∈ U_M := ⟨hM, fun ⟨p, _, hp_eq⟩ => hw₀ ⟨p, hp_eq⟩⟩
    refine Filter.mem_of_superset (hUM_open.mem_nhds hw₀_UM) fun w hw => ?_
    rintro ⟨p, rfl⟩
    exact hw.2 ⟨p, ⟨(hcol_back p M hw.1).2.le, Set.mem_univ _⟩, rfl⟩
  let collarLoTo : collarLo → M_a × Set.Icc (0 : ℝ) (1 / 3) := fun w => w.2.choose
  have hcolTo_spec : ∀ w : collarLo, collarLoMap (collarLoTo w) = w.1 := fun w => w.2.choose_spec
  have hcolTo_cont : Continuous collarLoTo := by
    rw [continuous_iff_continuousAt]
    intro w₀
    obtain ⟨M, hM⟩ := hslab_unbdd w₀.1.1
    have hO : IsOpen {w : collarLo | r_sm w.1.1 < slabCut (2 * M + 2)} :=
      isOpen_lt (hr_cont.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    let g_fst : collarLo → M_a := fun w =>
      if hw : F (O.Φ_N M (a - F w.1.1) w.1.1) = a then ⟨O.Φ_N M (a - F w.1.1) w.1.1, hw⟩
      else (collarLoTo w).1
    have hg_eq : ∀ w : collarLo, r_sm w.1.1 < slabCut (2 * M + 2) →
        (collarLoTo w).1.1 = O.Φ_N M (a - F w.1.1) w.1.1 ∧
        (collarLoTo w).2.1 = (F w.1.1 - a) / (3 * (hSeam (collarLoTo w).1 - a)) := by
      intro w hwM
      have hspec := hcolTo_spec w
      have hb := hcol_back (collarLoTo w) M (hspec.symm ▸ hwM)
      have hF := (hcol_eq_N (collarLoTo w) (M + 1) (lt_trans hb.2 (hslab_mono (by omega)))).2
      rw [hspec] at hb hF
      refine ⟨hb.1.symm, ?_⟩
      have hsb := hhSeam_bounds (collarLoTo w).1
      have hden : 3 * (hSeam (collarLoTo w).1 - a) ≠ 0 := by linarith [hsb.1]
      rw [eq_div_iff hden]; linarith
    have hfst_cont : ContinuousAt (fun w : collarLo => (collarLoTo w).1) w₀ := by
      rw [show ContinuousAt (fun w : collarLo => (collarLoTo w).1) w₀ ↔
            ContinuousAt (fun w : collarLo => (collarLoTo w).1.1) w₀ from
          Topology.IsInducing.subtypeVal'.continuousAt_iff]
      have hev : (fun w : collarLo => (collarLoTo w).1.1) =ᶠ[𝓝 w₀]
          fun w : collarLo => O.Φ_N M (a - F w.1.1) w.1.1 := by
        filter_upwards [hO.mem_nhds hM] with w hw; exact (hg_eq w hw).1
      exact (((O.ΦN_sm M).continuous.comp
        ((continuous_const.sub (hF_sm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
          (continuous_subtype_val.comp continuous_subtype_val))).continuousAt).congr hev.symm
    have hsnd_cont : ContinuousAt (fun w : collarLo => (collarLoTo w).2) w₀ := by
      rw [show ContinuousAt (fun w : collarLo => (collarLoTo w).2) w₀ ↔
            ContinuousAt (fun w : collarLo => (collarLoTo w).2.1) w₀ from
          Topology.IsInducing.subtypeVal'.continuousAt_iff]
      have hev : (fun w : collarLo => (collarLoTo w).2.1) =ᶠ[𝓝 w₀]
          fun w : collarLo => (F w.1.1 - a) / (3 * (hSeam (collarLoTo w).1 - a)) := by
        filter_upwards [hO.mem_nhds hM] with w hw; exact (hg_eq w hw).2
      have hden_ne : 3 * (hSeam (collarLoTo w₀).1 - a) ≠ 0 := by linarith [(hhSeam_bounds (collarLoTo w₀).1).1]
      exact ((((hF_sm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const).continuousAt).div
        (continuousAt_const.mul ((hhSeam_cont.continuousAt.comp hfst_cont).sub continuousAt_const)) hden_ne).congr hev.symm
    exact hfst_cont.prodMk hsnd_cont
  let collarLoHomeo : collarLo ≃ₜ (M_a × Set.Icc (0 : ℝ) (1 / 3)) :=
    { toFun := collarLoTo
      invFun := fun p => ⟨collarLoMap p, p, rfl⟩
      left_inv := fun w => Subtype.ext (hcolTo_spec w)
      right_inv := fun p => hcol_inj (hcolTo_spec ⟨collarLoMap p, p, rfl⟩)
      continuous_toFun := hcolTo_cont
      continuous_invFun := hcol_cont.subtype_mk _ }
  -- Step 6: Covering `cover_lo : collarLo ∪ ⋃ p, H2 p = Set.univ`!
  -- Step 6: Covering `cover_lo : collarLo ∪ ⋃ p, H2 p = Set.univ`!
  have hcover_lo : collarLo ∪ ⋃ p, H2 p = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hH : ∃ p, w ∈ H2 p
    · exact Or.inr hH
    · left
      by_cases hCh : ∃ p, ∃ X' Y', chimneyPoint b D O p X' Y' = w.1
      · rcases hCh with ⟨p, X', Y', hw_ch⟩
        have hgt : aMax ‖Y'.1‖ < ‖X'.1‖ := by
          by_contra hle; push Not at hle
          obtain ⟨q, hq⟩ := (mem_range_toChim X' Y').mpr hle
          exact hH ⟨p, q, Subtype.ext (by change chimneyPoint b D O p (toChim q).1 (toChim q).2 = w.1; rw [hq, hw_ch])⟩
        obtain ⟨q_r, N, hNx', hw_flow, hw_le⟩ :=
          cover_lo_chimney_5d hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T p X' Y' hw_ch hgt
        let x_a : M_a := T.attach2Map p q_r
        have hsb := hhSeam_bounds x_a
        have hw_le_s : F w.1 ≤ hSeam x_a := by rwa [hhSeam_attach p q_r]
        let t_w : Set.Icc (0 : ℝ) (1 / 3) := ⟨(F w.1 - a) / (3 * (hSeam x_a - a)),
          div_nonneg (by linarith [w.2.1]) (by linarith [hsb.1]),
          (div_le_iff₀ (by linarith [hsb.1])).mpr (by linarith)⟩
        refine ⟨(x_a, t_w), Subtype.ext ?_⟩
        rw [(hcol_eq_N (x_a, t_w) N hNx').1]
        have hmul : (3 * t_w.1) * (hSeam x_a - a) = F w.1 - a := by
          dsimp only [t_w]; field_simp [(show hSeam x_a - a ≠ 0 by linarith [hsb.1])]
        rw [hmul]; exact hw_flow
      · obtain ⟨M, x_a, hM, hx_r, hno_raw, hav_dn, hx_eq_M⟩ :=
          cover_lo_exterior_5d hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O w.2.1 w.2.2 hCh
        have hFw_le_seam : F w.1 ≤ hSeam x_a := by
          by_cases hex : ∃ p, x_a ∈ A_set p
          · rcases hex with ⟨p, q, hq_eq⟩
            have hFw_lt_ve : F w.1 < v - D.ε p := by
              by_contra hge; push Not at hge
              let M' : ℕ := max (M + 1) (D.slabOf p)
              have hagree := O.agree_N M M' w.1 (a - F w.1) hM (lt_of_lt_of_le hM (hslab_mono.monotone (by omega)))
                w.2.1 w.2.2 (by linarith) (by linarith) hav_dn
              have hzA_r' : r_sm (rawAttachPt D p q) < slabCut (2 * M' + 2) := by
                have hm : rawAttachPt D p q ∈ rawHandle2 D p :=
                  ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩
                rcases rawHandle2_sub_halfBall D p hm with ⟨u, hu, hu_eq⟩
                exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
                  (D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩))
                  (hslab_mono.monotone (by omega))
              have hdn_p := down_from_rawAttachPt_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p q hzA_r'
              have hFzA := F_rawAttachPt D p q
              have hε1 : D.ε p ≤ (v - a) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_left (v - a) (b - v)])
              have hε2 : D.ε p ≤ (b - v) / 4000 := (D.ε_le_gap p).trans (by linarith [min_le_right (v - a) (b - v)])
              have hx_p : x_a.1 = O.Φ_N M' (a - (v - D.ε p)) (rawAttachPt D p q) := by
                rw [← hq_eq, T.attach2Map_val p q]
                exact O.Φ_ext_eq_N M' (rawAttachPt D p q) (a - (v - D.ε p)) hzA_r'
                  (by rw [hFzA]; linarith [D.ε_pos p]) (by rw [hFzA]; linarith [D.ε_pos p])
                  (by rw [hFzA]; linarith) (by rw [hFzA]; linarith)
                  (fun s hs => by rw [Set.uIcc_of_ge hdn_p.1] at hs; exact fun h => hdn_p.2.1 s hs (obsSet_subset_clObsSet D h))
                  _ Set.right_mem_uIcc
              have hhit_raw : O.Φ_N M ((v - D.ε p) - F w.1) w.1 = rawAttachPt D p q := by
                rw [hagree ((v - D.ε p) - F w.1) (by rw [Set.uIcc_of_ge (by linarith [w.2.1])]; exact ⟨by linarith [D.ε_pos p], by linarith⟩)]
                have h1 : x_a.1 = O.Φ_N M' (a - F w.1) w.1 := hx_eq_M.trans (hagree (a - F w.1) Set.right_mem_uIcc)
                have h2 : O.Φ_N M' ((v - D.ε p) - a) x_a.1 = rawAttachPt D p q := by
                  rw [hx_p, O.ΦN_add, show v - D.ε p - a + (a - (v - D.ε p)) = 0 by ring, O.ΦN_zero]
                rw [← h2, h1, O.ΦN_add]; congr 1; ring
              exact hno_raw ((v - D.ε p) - F w.1) ⟨by linarith [D.ε_pos p], by linarith⟩
                (Set.mem_iUnion.mpr ⟨p, hhit_raw ▸ ⟨_, ⟨_, ((stdHandle23HomeoModelH2Cap (D.ε_pos p)).symm ⟨q.1, q.2.1⟩).2, rfl⟩, rfl⟩⟩)
            have hseam_ge : v - D.ε p ≤ hSeam x_a := by
              rw [← hq_eq, hhSeam_attach p q]
              change v - D.ε p ≤ F (chimneyPoint b D O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2)
              by_cases hY' : ‖(toChim ⟨q.1, q.2.1⟩).2.1‖ ≤ 1
              · exact (rawHandle2_F_bounds D p (chimneyPoint_mem_rawHandle2_of_le_one D O p _ _ hY')).1
              · push Not at hY'
                have hs := chimneyPoint_eq_Φ_N_of_ge_one hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb
                  O p (toChim ⟨q.1, q.2.1⟩).1 (toChim ⟨q.1, q.2.1⟩).2 hY'.le (N := D.slabOf p) (by omega)
                rw [hs.2.1]
                let θ' : unitSphere 3 := ⟨(1 / ‖(toChim ⟨q.1, q.2.1⟩).2.1‖) • (toChim ⟨q.1, q.2.1⟩).2.1, by
                  rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                    abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
                let w' : Metric.closedBall (0 : Euc 2) 2 :=
                  ⟨(toChim ⟨q.1, q.2.1⟩).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2])⟩
                have hFz := F_rawTubePt D p w' θ'
                have hw1 : ‖w'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (toChim ⟨q.1, q.2.1⟩).1.2
                have hwsq : ‖w'.1‖ ^ 2 ≤ 1 := by nlinarith only [hw1, norm_nonneg w'.1]
                nlinarith only [hFz, hwsq, hs.2.2.1, D.ε_pos p]
            linarith
          · unfold hSeam; rw [dif_neg hex]; exact w.2.2
        have hsb := hhSeam_bounds x_a
        let t_w : Set.Icc (0 : ℝ) (1 / 3) := ⟨(F w.1 - a) / (3 * (hSeam x_a - a)),
          div_nonneg (by linarith [w.2.1]) (by linarith [hsb.1]),
          (div_le_iff₀ (by linarith [hsb.1])).mpr (by linarith)⟩
        refine ⟨(x_a, t_w), Subtype.ext ?_⟩
        rw [(hcol_eq_N (x_a, t_w) (M + 1) hx_r).1]
        have hmul : (3 * t_w.1) * (hSeam x_a - a) = F w.1 - a := by
          dsimp only [t_w]; field_simp [(show hSeam x_a - a ≠ 0 by linarith [hsb.1])]
        rw [hmul]
        have hagree := O.agree_N M (M + 1) w.1 (a - F w.1) hM (lt_trans hM (hslab_mono (by omega)))
          w.2.1 w.2.2 (by linarith) (by linarith) hav_dn
        have hx_M1 : x_a.1 = O.Φ_N (M + 1) (a - F w.1) w.1 := hx_eq_M.trans (hagree (a - F w.1) Set.right_mem_uIcc)
        rw [hx_M1, O.ΦN_add, show F w.1 - a + (a - F w.1) = 0 by ring, O.ΦN_zero]
  -- Step 7: Assemble `Lower2HandleCobordism5D` and verify ALL remaining fields of `Morse2LayerPackage5D`!
  let topEmb : M_b → W_ab := fun y => ⟨y.1, by rw [y.2]; exact hav.le.trans hvb.le, by rw [y.2]⟩
  have htopEmb_cont : Continuous topEmb := continuous_subtype_val.subtype_mk _
  have hh2_attach_eq : ∀ (p : CritInStrip5D F a b) (q : ModelA2),
      ((h2Chart p).symm ⟨q.1, q.2.1⟩).1 =
        (collarLoHomeo.symm ((attach2 p q).1, ⟨1 / 3, by norm_num, le_rfl⟩)).1 := by
    intro p q
    apply Subtype.ext
    change (h2Map p ⟨q.1, q.2.1⟩).1 = (collarLoMap (T.attach2Map p q, ⟨1 / 3, by norm_num, le_rfl⟩)).1
    obtain ⟨N, hN⟩ := hslab_unbdd (T.attach2Map p q).1
    rw [(hcol_eq_N (T.attach2Map p q, ⟨1 / 3, by norm_num, le_rfl⟩) N hN).1, hhSeam_attach p q]
    have hmul : (3 * (1 / 3 : ℝ)) * (F (h2Map p ⟨q.1, q.2.1⟩).1 - a) = F (h2Map p ⟨q.1, q.2.1⟩).1 - a := by ring
    rw [hmul]
    exact ((hseam_flow p q).2.2 N hN).2.1.symm
  let hlo : Lower2HandleCobordism5D W_ab M_a M_b (CritInStrip5D F a b) :=
    { collarLo := collarLo
      isClosed_collarLo := hcol_closed
      collarLoHomeo := collarLoHomeo
      H2 := H2
      isClosed_H2 := fun p => (hh2_emb p).isClosed_range
      disjoint_H2 := fun p₁ p₂ hne => by
        change Disjoint (H2 p₁) (H2 p₂)
        rw [Set.disjoint_left]
        rintro w ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
        exact Set.disjoint_left.mp (disjoint_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T hne)
          ⟨toChim q₁, rfl⟩ ⟨toChim q₂, congrArg Subtype.val hEq⟩
      locallyFinite_H2 := fun w => by
        obtain ⟨U, hU_nhds, hU_fin⟩ := locallyFinite_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O w.1
        refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU_nhds, hU_fin.subset fun p hp => ?_⟩
        rcases hp with ⟨z, ⟨q, rfl⟩, hzU⟩
        exact ⟨(h2Map p q).1, ⟨toChim q, rfl⟩, hzU⟩
      h2Chart := h2Chart
      cover_lo := hcover_lo
      A := A_set
      isClosed_A := fun p => (hA_emb p).isClosed_range
      disjoint_A := T.disjoint_attach2Map
      locallyFinite_A := T.locallyFinite_attach2Map
      attach2 := attach2
      h2_attach_eq := hh2_attach_eq
      topEmb := topEmb
      continuous_topEmb := htopEmb_cont
      belt2 := T.belt2Map
      continuous_belt2 := fun p => by
        have hcont : Continuous (fun q : ModelBelt2 => T.loTube p
            (⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.1, by
              rw [mem_closedBall_zero_iff]; linarith [mem_closedBall_zero_iff.mp (modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).1.2]⟩,
             ⟨(modelH2ToDiskCap one_pos ⟨q.1, q.2.1⟩).2.1,
              (modelH2ToDiskCap_mem_ModelBelt2 one_pos ⟨q.1, q.2.1⟩).mpr q.2⟩)) := by
          refine (T.continuous_loTube p).comp (Continuous.prodMk ?_ ?_)
          · exact continuous_mk_fst_of_comp (e := modelH2ToDiskCap one_pos) (modelH2ToDiskCap one_pos).continuous
              (continuous_subtype_val.subtype_mk _) _
          · exact continuous_mk_snd_of_comp (e := modelH2ToDiskCap one_pos) (modelH2ToDiskCap one_pos).continuous
              (continuous_subtype_val.subtype_mk _) _
        exact hcont.congr fun q => (T.belt2Map_eq_loTube p q).symm
      topEmb_belt2 := fun p q => Subtype.ext (hh2_belt_val p q).symm }
  refine ⟨{
    lo := hlo
    topEmb_val := fun _ => rfl
    attach2_val := fun _ _ => rfl
    belt2_eq := rfl
    collarLo_bot_val := fun x => by
      obtain ⟨N, hN⟩ := hslab_unbdd x.1
      change (collarLoMap (x, ⟨0, le_rfl, by norm_num⟩)).1 = x.1
      rw [(hcol_eq_N (x, ⟨0, le_rfl, by norm_num⟩) N hN).1]
      simp [O.ΦN_zero]
    loFlow_collar := fun m => by
      apply Subtype.ext
      change (T.loFlow m).1.1 = (collarLoMap (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
      rw [T.loFlow_val m]
      change O.Φ_ext (b - a) m.1.1 = O.Φ_ext ((3 * (1 / 3 : ℝ)) * (hSeam m.1 - a)) m.1.1
      rw [hhSeam_DomA m.1 m.2]; ring_nf
    lo_inter_collar_H2 := fun p m t q hEq => by
      obtain ⟨N, hN⟩ := hslab_unbdd m.1
      have hcolN := hcol_eq_N (m, t) N hN
      have hsb := hhSeam_bounds m
      have ht_eq : t.1 = 1 / 3 := by
        by_contra hne
        have hlt : t.1 < 1 / 3 := lt_of_le_of_ne t.2.2 hne
        have hτ_lt : (3 * t.1) * (hSeam m - a) < hSeam m - a := by nlinarith [hsb.1]
        have hτ_nn : 0 ≤ (3 * t.1) * (hSeam m - a) := mul_nonneg (by linarith [t.2.1]) (by linarith [hsb.1])
        have hnot := (havoid_to_seam m N hN).2 _ ⟨hτ_nn, hτ_lt⟩
        apply hnot
        refine Set.mem_iUnion.mpr ⟨p, q, ?_⟩
        rw [← hcolN.1]; exact (congrArg Subtype.val hEq).symm
      -- Now `t.1 = 1 / 3`!
      by_cases hex : ∃ p₀, m ∈ A_set p₀
      · rcases hex with ⟨p₀, q₀, rfl⟩
        have hcol_h2 : (collarLoHomeo.symm (T.attach2Map p₀ q₀, t)).1 = h2Map p₀ ⟨q₀.1, q₀.2.1⟩ := by
          have ht' : t = ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext ht_eq
          rw [ht']; exact (hh2_attach_eq p₀ q₀).symm
        have hEq2 : h2Map p₀ ⟨q₀.1, q₀.2.1⟩ = h2Map p q := hcol_h2.symm.trans hEq
        have hp_eq : p₀ = p := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_chimneyPoint hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb T hne)
            ⟨toChim ⟨q₀.1, q₀.2.1⟩, rfl⟩ ⟨toChim q, (congrArg Subtype.val hEq2).symm⟩
        subst hp_eq
        have hq_eq : (⟨q₀.1, q₀.2.1⟩ : ModelH2) = q := hh2Map_inj p₀ hEq2
        have hA : q.1 ∈ ModelA2 := by rw [← congrArg Subtype.val hq_eq]; exact q₀.2
        refine ⟨hA, ht_eq, ?_⟩
        rw [hattach2_val p₀ ⟨q.1, hA⟩]
        congr 1; exact Subtype.ext (congrArg (Subtype.val : ModelH2 → _) hq_eq)
      · -- `m ∉ ⋃ p₀, A_set p₀` ⇒ `m ∈ DomA`, so `t = 1/3` puts `collarLoMap (m, t)` at `T.loFlow m ∈ M_b`, impossible!
        have hmD : m ∈ DomA := by
          intro hmem; obtain ⟨p₀, q₀, _, rfl⟩ := Set.mem_iUnion.mp hmem; exact hex ⟨p₀, q₀, rfl⟩
        have hEq_val : (collarLoMap (m, t)).1 = h2MapX b D O p q := congrArg Subtype.val hEq
        have hFb : F (h2MapX b D O p q) = b := by
          rw [← hEq_val, hcolN.2, ht_eq, hhSeam_DomA m hmD]; ring
        have hB : q.1 ∈ ModelBelt2 := (hh2_F_eq_b_iff p q).mp hFb
        have hFlow_eq : (T.loFlow ⟨m, hmD⟩).1 = T.belt2Map p ⟨q.1, hB⟩ := by
          apply Subtype.ext
          change (T.loFlow ⟨m, hmD⟩).1.1 = (T.belt2Map p ⟨q.1, hB⟩).1
          rw [T.loFlow_val ⟨m, hmD⟩, ← hh2_belt_val p ⟨q.1, hB⟩]
          have hEq_val' : (collarLoMap (m, t)).1 = h2MapX b D O p ⟨q.1, hB.1⟩ := hEq_val
          rw [← hEq_val']
          change O.Φ_ext (b - a) m.1 = O.Φ_ext ((3 * t.1) * (hSeam m - a)) m.1
          rw [ht_eq, hhSeam_DomA m hmD]; ring_nf
        have hA : q.1 ∈ ModelA2 := by
          by_contra hnotA
          exact (T.loFlow ⟨m, hmD⟩).2 (Set.mem_iUnion.mpr ⟨p, ⟨q.1, hB⟩, hnotA, hFlow_eq.symm⟩)
        have hAtt_D : T.attach2Map p ⟨q.1, hA⟩ ∈ DomA := by
          rintro hmem
          obtain ⟨p', q', hnotB', hEq'⟩ := Set.mem_iUnion.mp hmem
          have hp' : p' = p := by
            by_contra hne
            exact Set.disjoint_left.mp (T.disjoint_attach2Map hne) ⟨q', rfl⟩ ⟨⟨q.1, hA⟩, hEq'.symm⟩
          subst hp'
          have hqq' : q' = ⟨q.1, hA⟩ := T.injective_attach2Map p' hEq'
          exact hnotB' (hqq' ▸ hB)
        have hm_eq : m = T.attach2Map p ⟨q.1, hA⟩ := by
          have h1 : T.loFlow ⟨m, hmD⟩ = T.loFlow ⟨T.attach2Map p ⟨q.1, hA⟩, hAtt_D⟩ :=
            Subtype.ext (hFlow_eq.trans (T.loFlow_corner p ⟨q.1, hA⟩ hB hAtt_D).symm)
          exact congrArg Subtype.val (T.loFlow.injective h1)
        exact (hex ⟨p, ⟨q.1, hA⟩, hm_eq.symm⟩).elim
    lo_inter_top_collar := fun m₀ t m hEq => by
      obtain ⟨N, hN⟩ := hslab_unbdd m₀.1
      have hcolN := hcol_eq_N (m₀, t) N hN
      have hsb := hhSeam_bounds m₀
      have hEq_val : (collarLoMap (m₀, t)).1 = m.1 := congrArg Subtype.val hEq
      have hFb : a + (3 * t.1) * (hSeam m₀ - a) = b := by
        rw [← hcolN.2, hEq_val]; exact m.2
      have h3t_le : 3 * t.1 ≤ 1 := by linarith [t.2.2]
      have ht_eq : t.1 = 1 / 3 := by nlinarith [hsb.1, hsb.2]
      have hSeam_b : hSeam m₀ = b := by rw [ht_eq] at hFb; linarith
      have hm₀_D : m₀ ∈ DomA := by
        intro hmem
        obtain ⟨p, q, hnotB, rfl⟩ := Set.mem_iUnion.mp hmem
        rw [hhSeam_attach p q] at hSeam_b
        exact hnotB ((hh2_F_eq_b_iff p ⟨q.1, q.2.1⟩).mp hSeam_b)
      refine ⟨ht_eq, hm₀_D, Subtype.ext ?_⟩
      change m.1 = (T.loFlow ⟨m₀, hm₀_D⟩).1.1
      rw [T.loFlow_val ⟨m₀, hm₀_D⟩, ← hEq_val]
      change O.Φ_ext ((3 * t.1) * (hSeam m₀ - a)) m₀.1 = O.Φ_ext (b - a) m₀.1
      rw [ht_eq, hSeam_b]; ring_nf
    lo_inter_top_H2 := fun p m q hEq => by
      have hEq_val : m.1 = h2MapX b D O p q := congrArg Subtype.val hEq
      have hFb : F (h2MapX b D O p q) = b := by rw [← hEq_val]; exact m.2
      have hB : q.1 ∈ ModelBelt2 := (hh2_F_eq_b_iff p q).mp hFb
      refine ⟨hB, Subtype.ext ?_⟩
      change m.1 = (T.belt2Map p ⟨q.1, hB⟩).1
      have hEq_val' : m.1 = h2MapX b D O p ⟨q.1, hB.1⟩ := hEq_val
      rw [← hh2_belt_val p ⟨q.1, hB⟩, hEq_val']
    collarLo_slab_upper := fun x t m hxm => by
      have hsb := hhSeam_bounds x
      set τ := (3 * t.1) * (hSeam x - a)
      have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith [t.2.1]) (by linarith [hsb.1])
      have hτ_le : τ ≤ hSeam x - a := by
        have : 3 * t.1 ≤ 1 := by linarith [t.2.2]
        nlinarith only [this, hsb.1]
      exact (O.trap_ext_slab_bounds hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos
        (by rw [x.2]) hτ_nn (by rw [x.2]; linarith [hsb.2])
        (fun N hN s hs => fun h => (havoid_to_seam x N hN).1 s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))).1
        m hxm τ ⟨hτ_nn, le_rfl⟩
    collarLo_slab_lower := fun x t m hxm => by
      have hsb := hhSeam_bounds x
      set τ := (3 * t.1) * (hSeam x - a)
      have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith [t.2.1]) (by linarith [hsb.1])
      have hτ_le : τ ≤ hSeam x - a := by
        have : 3 * t.1 ≤ 1 := by linarith [t.2.2]
        nlinarith only [this, hsb.1]
      exact (O.trap_ext_slab_bounds hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos
        (by rw [x.2]) hτ_nn (by rw [x.2]; linarith [hsb.2])
        (fun N hN s hs => fun h => (havoid_to_seam x N hN).1 s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))).2
        m hxm τ ⟨hτ_nn, le_rfl⟩
    h2_slab_upper := fun p q m hpm => by
      change r_sm (chimneyPoint b D O p (toChim q).1 (toChim q).2) < slabCut (2 * m + 1)
      by_cases hY : ‖(toChim q).2.1‖ ≤ 1
      · rcases rawHandle2_sub_halfBall D p (chimneyPoint_mem_rawHandle2_of_le_one D O p _ _ hY) with ⟨u, hu, hu_eq⟩
        have hslab := D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩
        exact lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos hslab) (hslab_mono.monotone hpm)
      · push Not at hY
        let θ' : unitSphere 3 := ⟨(1 / ‖(toChim q).2.1‖) • (toChim q).2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨(toChim q).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim q).1.2])⟩
        let z := rawTubePt D p w' θ'
        let τ := (‖(toChim q).2.1‖ - 1) * (b - F z)
        have hFz := F_rawTubePt_mem_Icc D p w' θ'
        have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith) (by linarith [hFz.2])
        have hτ_le : τ ≤ b - F z := by have : ‖(toChim q).2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp (toChim q).2.2; nlinarith [hFz.2]
        have hz_r : r_sm z < slabCut (2 * m + 1) :=
          lt_of_lt_of_le (wallFreeSlabOn_lt_slabCut hδ_pos
            (D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
              (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w' θ')), rfl⟩))
            (hslab_mono.monotone hpm)
        have hch : chimneyPoint b D O p (toChim q).1 (toChim q).2 = O.Φ_ext τ z := by
          unfold chimneyPoint; rw [dif_neg (not_le.mpr hY)]
        rw [hch]
        exact (O.trap_ext_slab_bounds hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos
          hFz.1 hτ_nn (by linarith)
          (fun N hN s hs => fun h =>
            (up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
              (rawTubePt_u_sq_le_16 D p w' θ') (rawTubePt_coord_norm_sq D p w' θ').2.1 hN).2.2.2.2.1
              s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))).1
          m hz_r τ ⟨hτ_nn, le_rfl⟩
    h2_slab_lower := fun p q m hpm => by
      change slabCut (2 * m) < r_sm (chimneyPoint b D O p (toChim q).1 (toChim q).2)
      by_cases hY : ‖(toChim q).2.1‖ ≤ 1
      · rcases rawHandle2_sub_halfBall D p (chimneyPoint_mem_rawHandle2_of_le_one D O p _ _ hY) with ⟨u, hu, hu_eq⟩
        have hslab := D.BR_sub_slab p ⟨u, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p]) (Metric.ball_subset_closedBall hu), hu_eq⟩
        exact lt_of_le_of_lt (hslab_mono.monotone (by omega))
          (wallFreeSlabOn_gt_slabCut hδ_pos (by rwa [Nat.sub_add_cancel (by omega)] :
            chimneyPoint b D O p (toChim q).1 (toChim q).2 ∈ wallFreeSlabOn r_sm slabCut δ_wall ((D.slabOf p - 1) + 1)))
      · push Not at hY
        let θ' : unitSphere 3 := ⟨(1 / ‖(toChim q).2.1‖) • (toChim q).2.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos one_pos (by linarith)), one_div, inv_mul_cancel₀ (by linarith)]⟩
        let w' : Metric.closedBall (0 : Euc 2) 2 :=
          ⟨(toChim q).1.1, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (toChim q).1.2])⟩
        let z := rawTubePt D p w' θ'
        let τ := (‖(toChim q).2.1‖ - 1) * (b - F z)
        have hFz := F_rawTubePt_mem_Icc D p w' θ'
        have hτ_nn : 0 ≤ τ := mul_nonneg (by linarith) (by linarith [hFz.2])
        have hτ_le : τ ≤ b - F z := by have : ‖(toChim q).2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp (toChim q).2.2; nlinarith [hFz.2]
        have hz_slab := D.BR_sub_slab p ⟨_, Metric.closedBall_subset_closedBall (by linarith [D.R_pos p])
          (Metric.ball_subset_closedBall (rawTubePt_mem_halfBall D p w' θ')), rfl⟩
        have hz_r : slabCut (2 * m) < r_sm z :=
          lt_of_le_of_lt (hslab_mono.monotone (by omega))
            (wallFreeSlabOn_gt_slabCut hδ_pos (by rwa [Nat.sub_add_cancel (by omega)] :
              z ∈ wallFreeSlabOn r_sm slabCut δ_wall ((D.slabOf p - 1) + 1)))
        have hch : chimneyPoint b D O p (toChim q).1 (toChim q).2 = O.Φ_ext τ z := by
          unfold chimneyPoint; rw [dif_neg (not_le.mpr hY)]
        rw [hch]
        exact (O.trap_ext_slab_bounds hF_sm hr_sm hslab_mono hslab_unbdd hδ_pos
          hFz.1 hτ_nn (by linarith)
          (fun N hN s hs => fun h =>
            (up_from_tube_coords_exact hF_sm hr_cont hslab_mono hslab_unbdd hδ_pos hav hvb O p
              (rawTubePt_u_sq_le_16 D p w' θ') (rawTubePt_coord_norm_sq D p w' θ').2.1 hN).2.2.2.2.1
              s ⟨hs.1, hs.2.trans hτ_le⟩ (obsSet_subset_clObsSet D h))).2
          m hz_r τ ⟨hτ_nn, le_rfl⟩ }⟩

end Pure2HandleLayer5D

end Poincare4DModern.Outer


