import ActualBoundaryPsiTargetLevels

/-!
# E1.3a: the explicit normalization of the flat target levels

Same task. The target level pants at `θ ∈ levelRange` has its holes at `± holeI θ`, which move through the connector, and
its hole-boundary parametrization carries the level-dependent frame and zero-framing twist. `levelNormal θ` is an
explicit planar homeomorphism, the identity for `‖q‖ ≥ 4`, sending every level pants to the fixed reference pants with
holes at `±1`, and making the hole-boundary parametrization level-independent:
* `innerRot`: the rotation by `-arg(4·WI θ)` in the `baseConj` frame, cut off between radii `2` and `4`;
* `holeShear`: the horizontal shear moving `± holeMod θ` rigidly to `±1` (nontrivial only in the connector);
* `holeTwist`: the rotations about `±1` absorbing the frame `AI θ`, the source twist `2 sigI θ` and the rotation of the
  first step.

Not claimed: the planar disk map, the slab map, rN, E2, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

section Normalization

open Poincare4D.BingShrinking.Whitehead

theorem four_WI (θ : ℝ) : (4 : ℂ) * WI θ = (kapS θ : ℂ) + ((1 - kapS θ : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have := WI_re θ
    have h4 : ((4 : ℂ)).re = 4 := by norm_num
    have h4' : ((4 : ℂ)).im = 0 := by norm_num
    rw [h4, h4', this]
    ring
  · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have := WI_im θ
    have h4 : ((4 : ℂ)).re = 4 := by norm_num
    have h4' : ((4 : ℂ)).im = 0 := by norm_num
    rw [h4, h4', this, WI_re]
    ring

theorem kapS_mem (θ : ℝ) : 0 ≤ kapS θ ∧ kapS θ ≤ 1 := ⟨clamp01_nonneg _, clamp01_le_one _⟩

/-- The hole modulus `‖4·WI θ‖`. -/
def holeMod (θ : ℝ) : ℝ := ‖(4 : ℂ) * WI θ‖

theorem holeMod_sq (θ : ℝ) : holeMod θ ^ 2 = kapS θ ^ 2 + (1 - kapS θ) ^ 2 := by
  unfold holeMod
  rw [four_WI, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

theorem holeMod_nonneg (θ : ℝ) : 0 ≤ holeMod θ := norm_nonneg _

theorem holeMod_le_one (θ : ℝ) : holeMod θ ≤ 1 := by
  obtain ⟨h0, h1⟩ := kapS_mem θ
  have hsq := holeMod_sq θ
  have h0' := holeMod_nonneg θ
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

theorem holeMod_sq_ge (θ : ℝ) : 1 / 2 ≤ holeMod θ ^ 2 := by
  rw [holeMod_sq]
  nlinarith [sq_nonneg (2 * kapS θ - 1)]

/-- `holeMod θ > 7/10`. -/
theorem holeMod_gt (θ : ℝ) : 7 / 10 < holeMod θ := by
  have h := holeMod_sq_ge θ
  have h0 := holeMod_nonneg θ
  nlinarith

theorem continuous_kapS' : Continuous kapS := continuous_kapS

theorem continuous_holeMod : Continuous holeMod := by
  unfold holeMod
  exact continuous_norm.comp (continuous_const.mul continuous_WI)

/-- `4·WI θ` lies in the slit plane. -/
theorem four_WI_mem_slitPlane (θ : ℝ) : (4 : ℂ) * WI θ ∈ Complex.slitPlane := by
  rw [four_WI]
  obtain ⟨h0, h1⟩ := kapS_mem θ
  rcases lt_or_eq_of_le h0 with hk | hk
  · left
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linarith
  · right
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    rw [← hk]
    norm_num

/-- The connector argument `arg (4·WI θ)`. -/
def connArg (θ : ℝ) : ℝ := Complex.arg ((4 : ℂ) * WI θ)

theorem continuous_connArg : Continuous connArg := by
  apply continuous_iff_continuousAt.2
  intro θ
  have hc : Continuous (fun θ : ℝ => (4 : ℂ) * WI θ) := continuous_const.mul continuous_WI
  show ContinuousAt (fun θ => Complex.arg ((4 : ℂ) * WI θ)) θ
  exact ContinuousAt.comp (f := fun θ : ℝ => (4 : ℂ) * WI θ) (g := Complex.arg)
    (Complex.continuousAt_arg (four_WI_mem_slitPlane θ)) hc.continuousAt

theorem exp_neg_connArg (θ : ℝ) :
    Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * ((4 : ℂ) * WI θ) = (holeMod θ : ℂ) := by
  set w : ℂ := (4 : ℂ) * WI θ with hw
  have h := Complex.norm_mul_exp_arg_mul_I w
  unfold connArg holeMod
  rw [← hw]
  calc Complex.exp (-((Complex.arg w : ℝ) : ℂ) * Complex.I) * w
      = Complex.exp (-((Complex.arg w : ℝ) : ℂ) * Complex.I) * ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by
        rw [h]
    _ = (‖w‖ : ℂ) * Complex.exp (-((Complex.arg w : ℝ) : ℂ) * Complex.I + (Complex.arg w : ℂ) * Complex.I) := by
        rw [Complex.exp_add]; ring
    _ = (‖w‖ : ℂ) := by
        rw [show -((Complex.arg w : ℝ) : ℂ) * Complex.I + (Complex.arg w : ℂ) * Complex.I = 0 by ring,
          Complex.exp_zero, mul_one]

theorem baseConj_baseConj (w : ℂ) : baseConj s (baseConj s w) = w := by
  unfold baseConj; split_ifs <;> simp

theorem baseConj_ofReal (r : ℝ) : baseConj s (r : ℂ) = r := by
  unfold baseConj; split_ifs <;> simp

theorem baseConj_add (w w' : ℂ) : baseConj s (w + w') = baseConj s w + baseConj s w' := by
  unfold baseConj; split_ifs <;> simp [map_add]

theorem baseConj_neg (w : ℂ) : baseConj s (-w) = -baseConj s w := by
  unfold baseConj; split_ifs <;> simp [map_neg]

theorem baseConj_smul (r : ℝ) (w : ℂ) : baseConj s (r • w) = r • baseConj s w := by
  unfold baseConj; split_ifs <;> simp [Complex.real_smul]

theorem continuous_baseConj : Continuous (baseConj s) := by
  unfold baseConj; split_ifs
  · exact Complex.continuous_conj
  · exact continuous_id

theorem baseConj_holeI (θ : ℝ) : baseConj s (holeI s θ) = (4 : ℂ) * WI θ := by
  unfold holeI
  rw [baseConj_smul, baseConj_baseConj, Complex.real_smul]
  push_cast
  ring

/-! ### Step 1: the inner rotation -/

/-- The rotation cutoff: `1` for `r ≤ 2`, `0` for `r ≥ 4`. -/
def rotCut (r : ℝ) : ℝ := clampI ((4 - r) / 2)

theorem continuous_rotCut : Continuous rotCut := by unfold rotCut; exact continuous_clampI.comp (by fun_prop)

theorem rotCut_of_le {r : ℝ} (h : r ≤ 2) : rotCut r = 1 := by
  unfold rotCut; exact clampI_of_one_le (by linarith)

theorem rotCut_of_ge {r : ℝ} (h : 4 ≤ r) : rotCut r = 0 := by
  unfold rotCut; exact clampI_of_nonpos (by linarith)

/-- **Step 1.** The rotation by `-arg(4·WI θ)` in the `baseConj` frame, cut off between radii `2` and `4`. -/
def innerRotBy (φ : ℝ) (q : ℂ) : ℂ :=
  baseConj s (Complex.exp (-((φ * rotCut ‖q‖ : ℝ) : ℂ) * Complex.I) * baseConj s q)

def innerRot (θ : ℝ) (q : ℂ) : ℂ := innerRotBy s (connArg θ) q

theorem norm_exp_real_mul_I (t : ℝ) : ‖Complex.exp (((t : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

theorem norm_innerRotBy (φ : ℝ) (q : ℂ) : ‖innerRotBy s φ q‖ = ‖q‖ := by
  unfold innerRotBy
  rw [norm_baseConj, norm_mul, norm_baseConj, show -((φ * rotCut ‖q‖ : ℝ) : ℂ) * Complex.I =
    ((-(φ * rotCut ‖q‖) : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_exp_real_mul_I, one_mul]

theorem innerRotBy_neg (φ : ℝ) (q : ℂ) : innerRotBy s (-φ) (innerRotBy s φ q) = q := by
  unfold innerRotBy
  rw [show ‖baseConj s (Complex.exp (-((φ * rotCut ‖q‖ : ℝ) : ℂ) * Complex.I) * baseConj s q)‖ = ‖q‖ from
    norm_innerRotBy s φ q, baseConj_baseConj, ← mul_assoc, ← Complex.exp_add]
  rw [show -((-φ * rotCut ‖q‖ : ℝ) : ℂ) * Complex.I + -((φ * rotCut ‖q‖ : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
    Complex.exp_zero, one_mul, baseConj_baseConj]

theorem innerRotBy_bijective (φ : ℝ) : Function.Bijective (innerRotBy s φ) := by
  constructor
  · intro q q' h
    rw [← innerRotBy_neg s φ q, h, innerRotBy_neg]
  · intro q
    refine ⟨innerRotBy s (-φ) q, ?_⟩
    have := innerRotBy_neg s (-φ) q
    rwa [neg_neg] at this

theorem innerRotBy_of_ge (φ : ℝ) {q : ℂ} (h : 4 ≤ ‖q‖) : innerRotBy s φ q = q := by
  unfold innerRotBy
  rw [rotCut_of_ge h, mul_zero]
  simp [baseConj_baseConj]

theorem innerRotBy_of_le (φ : ℝ) {q : ℂ} (h : ‖q‖ ≤ 2) :
    innerRotBy s φ q = baseConj s (Complex.exp (-((φ : ℝ) : ℂ) * Complex.I) * baseConj s q) := by
  unfold innerRotBy
  rw [rotCut_of_le h, mul_one]

theorem continuous_innerRot : Continuous (fun p : ℝ × ℂ => innerRot s p.1 p.2) := by
  unfold innerRot innerRotBy
  have hb := continuous_baseConj s
  have hc := continuous_connArg
  have hr := continuous_rotCut
  fun_prop

/-- After step 1 the arc I hole centre is the positive real `holeMod θ`, rigidly. -/
theorem innerRot_holeI (θ : ℝ) (w : ℂ) (hw : ‖holeI s θ + w‖ ≤ 2) :
    innerRot s θ (holeI s θ + w) =
      (holeMod θ : ℂ) + baseConj s (Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * baseConj s w) := by
  unfold innerRot
  rw [innerRotBy_of_le s _ hw, baseConj_add, baseConj_holeI, mul_add, exp_neg_connArg, baseConj_add, baseConj_ofReal]

/-- After step 1 the arc III hole centre is `- holeMod θ`, rigidly. -/
theorem innerRot_holeIII (θ : ℝ) (w : ℂ) (hw : ‖holeIII s θ + w‖ ≤ 2) :
    innerRot s θ (holeIII s θ + w) =
      -(holeMod θ : ℂ) + baseConj s (Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * baseConj s w) := by
  unfold innerRot
  rw [innerRotBy_of_le s _ hw, baseConj_add, holeIII_eq, baseConj_neg, baseConj_holeI, mul_add, mul_neg,
    exp_neg_connArg, baseConj_add, baseConj_neg, baseConj_ofReal]

/-! ### Step 2: the rigid hole shear -/

/-- The radial bump `1` for `|t| ≤ 1/16`, `0` for `|t| ≥ 1/2`. -/
def bump (t : ℝ) : ℝ := clampI ((1 / 2 - |t|) / (7 / 16))

theorem continuous_bump : Continuous bump := by unfold bump; exact continuous_clampI.comp (by fun_prop)

theorem bump_of_le {t : ℝ} (h : |t| ≤ 1 / 16) : bump t = 1 := by
  unfold bump; exact clampI_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem bump_of_ge {t : ℝ} (h : 1 / 2 ≤ |t|) : bump t = 0 := by
  unfold bump; exact clampI_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := clampI_nonneg _

theorem clampI_lipschitz (a b : ℝ) : |clampI a - clampI b| ≤ |a - b| := by
  have h : LipschitzWith 1 clampI := (LipschitzWith.id.const_min 1).const_max 0
  have := h.dist_le_mul a b
  rw [Real.dist_eq, Real.dist_eq] at this
  simpa using this

/-- The bump is `16/7`-Lipschitz. -/
theorem abs_bump_sub (t t' : ℝ) : |bump t - bump t'| ≤ 16 / 7 * |t - t'| := by
  unfold bump
  refine (clampI_lipschitz _ _).trans ?_
  rw [show (1 / 2 - |t|) / (7 / 16) - (1 / 2 - |t'|) / (7 / 16) = (|t'| - |t|) * (16 / 7) by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 16 / 7), mul_comm]
  exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact abs_abs_sub_abs_le_abs_sub t t') (by norm_num)

/-- The odd profile: `1` near `x = h`, `-1` near `x = -h`. -/
def oddProfile (h x : ℝ) : ℝ := bump (x - h) - bump (-x - h)

theorem continuous_oddProfile : Continuous (fun p : ℝ × ℝ => oddProfile p.1 p.2) := by
  unfold oddProfile; have := continuous_bump; fun_prop

theorem oddProfile_of_nonneg {h x : ℝ} (hh : 1 / 2 < h) (hx : 0 ≤ x) : oddProfile h x = bump (x - h) := by
  unfold oddProfile
  rw [bump_of_ge (show 1 / 2 ≤ |-x - h| by rw [abs_of_neg (by linarith)]; linarith)]
  ring

theorem oddProfile_of_nonpos {h x : ℝ} (hh : 1 / 2 < h) (hx : x ≤ 0) : oddProfile h x = -bump (-x - h) := by
  unfold oddProfile
  rw [bump_of_ge (show 1 / 2 ≤ |x - h| by rw [abs_of_neg (by linarith)]; linarith)]
  ring

theorem bump_le_of_nonneg {h x : ℝ} (hh : 1 / 2 < h) (hx : 0 ≤ x) : bump (x - h) ≤ 16 / 7 * x := by
  have h0 : bump (0 - h) = 0 := bump_of_ge (by rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith)
  have := abs_bump_sub (x - h) (0 - h)
  rw [h0, sub_zero, show x - h - (0 - h) = x by ring, abs_of_nonneg hx] at this
  exact (le_abs_self _).trans this

/-- **The odd profile is `16/7`-Lipschitz** (its two bumps are separated by the gap at the origin). -/
theorem abs_oddProfile_sub {h : ℝ} (hh : 1 / 2 < h) (x x' : ℝ) :
    |oddProfile h x - oddProfile h x'| ≤ 16 / 7 * |x - x'| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 x' with hx' | hx'
  · rw [oddProfile_of_nonneg hh hx, oddProfile_of_nonneg hh hx']
    refine (abs_bump_sub _ _).trans ?_
    rw [show x - h - (x' - h) = x - x' by ring]
  · rw [oddProfile_of_nonneg hh hx, oddProfile_of_nonpos hh hx']
    have h1 := bump_le_of_nonneg hh hx
    have h2 := bump_le_of_nonneg hh (show 0 ≤ -x' by linarith)
    rw [show -x' - h = -x' - h from rfl] at h2
    rw [abs_of_nonneg (by linarith [bump_nonneg (x - h), bump_nonneg (-x' - h)]), abs_of_nonneg (by linarith)]
    linarith
  · rw [oddProfile_of_nonpos hh hx, oddProfile_of_nonneg hh hx']
    have h1 := bump_le_of_nonneg hh (show 0 ≤ -x by linarith)
    have h2 := bump_le_of_nonneg hh hx'
    rw [abs_of_nonpos (by linarith [bump_nonneg (-x - h), bump_nonneg (x' - h)]), abs_of_nonpos (by linarith)]
    linarith
  · rw [oddProfile_of_nonpos hh hx, oddProfile_of_nonpos hh hx']
    rw [show -bump (-x - h) - -bump (-x' - h) = -(bump (-x - h) - bump (-x' - h)) by ring, abs_neg]
    refine (abs_bump_sub _ _).trans ?_
    rw [show -x - h - (-x' - h) = -(x - x') by ring, abs_neg]

/-- The shear amplitude `1 - holeMod θ ∈ [0, 3/10)`. -/
def shearAmp (θ : ℝ) : ℝ := 1 - holeMod θ

theorem shearAmp_nonneg (θ : ℝ) : 0 ≤ shearAmp θ := by unfold shearAmp; linarith [holeMod_le_one θ]

theorem shearAmp_lt (θ : ℝ) : shearAmp θ < 3 / 10 := by unfold shearAmp; linarith [holeMod_gt θ]

/-- **Step 2.** The horizontal shear moving `± holeMod θ` rigidly to `±1`. -/
def holeShear (θ : ℝ) (q : ℂ) : ℂ :=
  q + ((shearAmp θ * bump q.im * oddProfile (holeMod θ) q.re : ℝ) : ℂ)

theorem continuous_holeShear : Continuous (fun p : ℝ × ℂ => holeShear p.1 p.2) := by
  unfold holeShear shearAmp
  have h1 := continuous_holeMod
  have h2 := continuous_bump
  have h3 : Continuous (fun p : ℝ × ℂ => oddProfile (holeMod p.1) p.2.re) :=
    continuous_oddProfile.comp ((h1.comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd))
  fun_prop

/-- The real part map of the shear at a fixed height. -/
def shearLine (c h x : ℝ) : ℝ := x + c * oddProfile h x

theorem shearLine_strictMono {c h : ℝ} (hh : 1 / 2 < h) (hc0 : 0 ≤ c) (hc : c < 3 / 10) :
    StrictMono (shearLine c h) := by
  intro x x' hlt
  unfold shearLine
  have hL := abs_oddProfile_sub hh x' x
  have hd : |oddProfile h x' - oddProfile h x| ≤ 16 / 7 * (x' - x) := by
    rwa [abs_of_pos (sub_pos.2 hlt)] at hL
  have := neg_abs_le (oddProfile h x' - oddProfile h x)
  nlinarith

theorem shearLine_of_ge {c h x : ℝ} (hh : 1 / 2 < h) (hx : h + 1 / 2 ≤ |x|) : shearLine c h x = x := by
  unfold shearLine oddProfile
  rw [bump_of_ge (show 1 / 2 ≤ |x - h| by
      have := abs_sub_abs_le_abs_sub x h; rw [abs_of_pos (by linarith : (0 : ℝ) < h)] at this; linarith),
    bump_of_ge (show 1 / 2 ≤ |-x - h| by
      have := abs_sub_abs_le_abs_sub (-x) h; rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < h)] at this; linarith)]
  ring

theorem continuous_shearLine (c h : ℝ) : Continuous (shearLine c h) := by
  unfold shearLine oddProfile; have := continuous_bump; fun_prop

theorem shearLine_surjective {c h : ℝ} (hh : 1 / 2 < h) : Function.Surjective (shearLine c h) := by
  intro y
  set A := max (|y|) (h + 1 / 2) with hA
  have hA1 : h + 1 / 2 ≤ A := le_max_right _ _
  have hy : |y| ≤ A := le_max_left _ _
  have hlo : shearLine c h (-A) = -A := shearLine_of_ge hh (by rw [abs_neg, abs_of_pos (by linarith)]; exact hA1)
  have hhi : shearLine c h A = A := shearLine_of_ge hh (by rw [abs_of_pos (by linarith)]; exact hA1)
  have hmem : y ∈ Icc (shearLine c h (-A)) (shearLine c h A) := by
    rw [hlo, hhi]; exact abs_le.1 hy
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -A ≤ A by linarith) (continuous_shearLine c h).continuousOn hmem
  exact ⟨x, hx⟩

theorem holeShear_re (θ : ℝ) (q : ℂ) :
    (holeShear θ q).re = shearLine (shearAmp θ * bump q.im) (holeMod θ) q.re := by
  unfold holeShear shearLine
  simp

theorem holeShear_im (θ : ℝ) (q : ℂ) : (holeShear θ q).im = q.im := by
  unfold holeShear; simp

theorem shearCoeff_bounds (θ y : ℝ) : 0 ≤ shearAmp θ * bump y ∧ shearAmp θ * bump y < 3 / 10 := by
  have h1 := shearAmp_nonneg θ
  have h2 := shearAmp_lt θ
  have h3 := bump_nonneg y
  have h4 : bump y ≤ 1 := clampI_le_one _
  constructor
  · exact mul_nonneg h1 h3
  · nlinarith

theorem holeShear_bijective (θ : ℝ) : Function.Bijective (holeShear θ) := by
  have hh : 1 / 2 < holeMod θ := by linarith [holeMod_gt θ]
  constructor
  · intro q q' hqq
    have him : q.im = q'.im := by rw [← holeShear_im θ q, ← holeShear_im θ q', hqq]
    have hre := congrArg Complex.re hqq
    rw [holeShear_re, holeShear_re, ← him] at hre
    obtain ⟨c0, c1⟩ := shearCoeff_bounds θ q.im
    exact Complex.ext ((shearLine_strictMono hh c0 c1).injective hre) him
  · intro p
    obtain ⟨x, hx⟩ := shearLine_surjective (c := shearAmp θ * bump p.im) hh p.re
    refine ⟨⟨x, p.im⟩, Complex.ext ?_ ?_⟩
    · rw [holeShear_re]; exact hx
    · rw [holeShear_im]

theorem holeShear_of_far (θ : ℝ) {q : ℂ} (hq : 2 ≤ ‖q‖) : holeShear θ q = q := by
  have hh : 1 / 2 < holeMod θ := by linarith [holeMod_gt θ]
  unfold holeShear
  by_cases him : 1 / 2 ≤ |q.im|
  · rw [bump_of_ge him]; simp
  · rw [not_le] at him
    have hre : holeMod θ + 1 / 2 ≤ |q.re| := by
      have hsq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h4 : 4 ≤ q.re ^ 2 + q.im ^ 2 := by nlinarith
      have hi2 : q.im ^ 2 < 1 / 4 := by nlinarith [abs_nonneg q.im, sq_abs q.im]
      have hr2 : 15 / 4 < q.re ^ 2 := by linarith
      have := sq_abs q.re
      nlinarith [holeMod_le_one θ, abs_nonneg q.re]
    have h0 : oddProfile (holeMod θ) q.re = 0 := by
      have := shearLine_of_ge (c := 1) hh hre
      unfold shearLine at this; linarith
    rw [h0]; simp

/-- After step 2 the hole centres are at `±1`, rigidly. -/
theorem holeShear_near_pos (θ : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1 / 32) :
    holeShear θ ((holeMod θ : ℂ) + w) = 1 + w := by
  have hh : 1 / 2 < holeMod θ := by linarith [holeMod_gt θ]
  have hre : |w.re| ≤ 1 / 32 := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ 1 / 32 := (Complex.abs_im_le_norm w).trans hw
  unfold holeShear
  have hb : bump ((holeMod θ : ℂ) + w).im = 1 := by
    simp only [Complex.add_im, Complex.ofReal_im, zero_add]; exact bump_of_le (by linarith)
  have hm : oddProfile (holeMod θ) ((holeMod θ : ℂ) + w).re = 1 := by
    simp only [Complex.add_re, Complex.ofReal_re]
    rw [oddProfile_of_nonneg hh (by linarith [(abs_le.1 hre).1]),
      bump_of_le (by rw [show holeMod θ + w.re - holeMod θ = w.re by ring]; linarith)]
  rw [hb, hm, shearAmp]
  push_cast
  ring

theorem holeShear_near_neg (θ : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1 / 32) :
    holeShear θ (-(holeMod θ : ℂ) + w) = -1 + w := by
  have hh : 1 / 2 < holeMod θ := by linarith [holeMod_gt θ]
  have hre : |w.re| ≤ 1 / 32 := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ 1 / 32 := (Complex.abs_im_le_norm w).trans hw
  unfold holeShear
  have hb : bump (-(holeMod θ : ℂ) + w).im = 1 := by
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add]; exact bump_of_le (by linarith)
  have hm : oddProfile (holeMod θ) (-(holeMod θ : ℂ) + w).re = -1 := by
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    rw [oddProfile_of_nonpos hh (by linarith [(abs_le.1 hre).2]),
      bump_of_le (by rw [show -(-holeMod θ + w.re) - holeMod θ = -w.re by ring, abs_neg]; linarith)]
  rw [hb, hm, shearAmp]
  push_cast
  ring

/-! ### Step 3: the twists about the reference holes -/

/-- The twist cutoff: `1` for `r ≤ 1/16`, `0` for `r ≥ 1/4`. -/
def twCut (r : ℝ) : ℝ := clampI ((1 / 4 - r) / (3 / 16))

theorem continuous_twCut : Continuous twCut := by unfold twCut; exact continuous_clampI.comp (by fun_prop)

theorem twCut_of_le {r : ℝ} (h : r ≤ 1 / 16) : twCut r = 1 := by
  unfold twCut; exact clampI_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem twCut_of_ge {r : ℝ} (h : 1 / 4 ≤ r) : twCut r = 0 := by
  unfold twCut; exact clampI_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- **Step 3.** The rotation by `ω` about `c`, cut off between radii `1/16` and `1/4`. -/
def holeTwist (c : ℂ) (ω : ℝ) (q : ℂ) : ℂ :=
  c + Complex.exp (((ω * twCut ‖q - c‖ : ℝ) : ℂ) * Complex.I) * (q - c)

theorem norm_holeTwist_sub (c : ℂ) (ω : ℝ) (q : ℂ) : ‖holeTwist c ω q - c‖ = ‖q - c‖ := by
  unfold holeTwist
  rw [add_sub_cancel_left, norm_mul, norm_exp_real_mul_I, one_mul]

theorem holeTwist_neg (c : ℂ) (ω : ℝ) (q : ℂ) : holeTwist c (-ω) (holeTwist c ω q) = q := by
  unfold holeTwist
  rw [show ‖c + Complex.exp (((ω * twCut ‖q - c‖ : ℝ) : ℂ) * Complex.I) * (q - c) - c‖ = ‖q - c‖ by
    rw [add_sub_cancel_left, norm_mul, norm_exp_real_mul_I, one_mul], add_sub_cancel_left, ← mul_assoc,
    ← Complex.exp_add]
  rw [show ((-ω * twCut ‖q - c‖ : ℝ) : ℂ) * Complex.I + ((ω * twCut ‖q - c‖ : ℝ) : ℂ) * Complex.I = 0 by
    push_cast; ring, Complex.exp_zero, one_mul]
  ring

theorem holeTwist_bijective (c : ℂ) (ω : ℝ) : Function.Bijective (holeTwist c ω) := by
  constructor
  · intro q q' h
    rw [← holeTwist_neg c ω q, h, holeTwist_neg]
  · intro q
    refine ⟨holeTwist c (-ω) q, ?_⟩
    have := holeTwist_neg c (-ω) q
    rwa [neg_neg] at this

theorem holeTwist_of_far (c : ℂ) (ω : ℝ) {q : ℂ} (h : 1 / 4 ≤ ‖q - c‖) : holeTwist c ω q = q := by
  unfold holeTwist
  rw [twCut_of_ge h, mul_zero]
  simp

theorem holeTwist_near (c : ℂ) (ω : ℝ) (w : ℂ) (h : ‖w‖ ≤ 1 / 16) :
    holeTwist c ω (c + w) = c + Complex.exp (((ω : ℝ) : ℂ) * Complex.I) * w := by
  unfold holeTwist
  rw [add_sub_cancel_left, twCut_of_le h, mul_one]

theorem continuous_holeTwist (c : ℂ) : Continuous (fun p : ℝ × ℂ => holeTwist c p.1 p.2) := by
  unfold holeTwist; have := continuous_twCut; fun_prop

/-! ### The level normalization and the exact hole normalization -/

/-- The orientation sign of `baseConj`. -/
def epsS : ℝ := if xor s true then -1 else 1

theorem baseConj_exp_mul (ψ : ℝ) (v : ℂ) :
    baseConj s (Complex.exp ((ψ : ℂ) * Complex.I) * v) =
      Complex.exp (((epsS s * ψ : ℝ) : ℂ) * Complex.I) * baseConj s v := by
  unfold baseConj epsS
  split_ifs with h
  · rw [map_mul, ← Complex.exp_conj]
    congr 1
    congr 1
    simp [Complex.conj_ofReal]
  · simp

theorem baseConj_real_mul (r : ℝ) (u : ℂ) : baseConj s ((r : ℂ) * u) = (r : ℂ) * baseConj s u := by
  unfold baseConj; split_ifs <;> simp [map_mul, Complex.conj_ofReal]

/-- The twist angle about `+1` (arc I). -/
def omegaI (θ : ℝ) : ℝ := -(epsS s * (AI θ + 2 * sigI θ - connArg θ))

/-- The twist angle about `-1` (arc III). -/
def omegaIII (θ : ℝ) : ℝ := -(epsS s * (Real.pi + AI θ - 2 * sigIII θ - connArg θ))

/-- **The level normalization** `R_θ`. -/
def levelNormal (θ : ℝ) (q : ℂ) : ℂ :=
  holeTwist 1 (omegaI s θ) (holeTwist (-1) (omegaIII s θ) (holeShear θ (innerRot s θ q)))

theorem continuous_levelNormal : Continuous (fun p : ℝ × ℂ => levelNormal s p.1 p.2) := by
  unfold levelNormal omegaI omegaIII
  have h1 := continuous_innerRot s
  have h2 := continuous_holeShear
  have hA := continuous_AI
  have hc := continuous_connArg
  have hI : Continuous sigI := by unfold sigI; fun_prop
  have hIII : Continuous sigIII := by unfold sigIII; fun_prop
  have hs : Continuous (fun p : ℝ × ℂ => holeShear p.1 (innerRot s p.1 p.2)) :=
    h2.comp (continuous_fst.prodMk h1)
  have ht3 : Continuous (fun p : ℝ × ℂ => holeTwist (-1)
      (-(epsS s * (Real.pi + AI p.1 - 2 * sigIII p.1 - connArg p.1))) (holeShear p.1 (innerRot s p.1 p.2))) :=
    (continuous_holeTwist (-1)).comp ((by fun_prop : Continuous (fun p : ℝ × ℂ =>
      -(epsS s * (Real.pi + AI p.1 - 2 * sigIII p.1 - connArg p.1)))).prodMk hs)
  exact (continuous_holeTwist 1).comp ((by fun_prop : Continuous (fun p : ℝ × ℂ =>
      -(epsS s * (AI p.1 + 2 * sigI p.1 - connArg p.1)))).prodMk ht3)

theorem levelNormal_bijective (θ : ℝ) : Function.Bijective (levelNormal s θ) := by
  unfold levelNormal
  exact (holeTwist_bijective 1 _).comp ((holeTwist_bijective (-1) _).comp
    ((holeShear_bijective θ).comp (innerRotBy_bijective s _)))

/-- Far from the holes the normalization is the identity. -/
theorem levelNormal_of_far (θ : ℝ) {q : ℂ} (hq : 4 ≤ ‖q‖) : levelNormal s θ q = q := by
  unfold levelNormal innerRot
  rw [innerRotBy_of_ge s _ hq, holeShear_of_far θ (by linarith)]
  have h1 : 1 / 4 ≤ ‖q - (-1)‖ := by
    have := norm_sub_norm_le q (-1 : ℂ); rw [norm_neg, norm_one] at this; linarith
  rw [holeTwist_of_far (-1) _ h1]
  have h2 : 1 / 4 ≤ ‖q - 1‖ := by
    have := norm_sub_norm_le q (1 : ℂ); rw [norm_one] at this; linarith
  rw [holeTwist_of_far 1 _ h2]

theorem norm_four_wtr_mul_le (v : ℂ) (hv : ‖v‖ ≤ 2) : ‖(4 * wtr : ℂ) * v‖ ≤ 1 / 32 := by
  rw [norm_mul, show (4 * wtr : ℂ) = ((4 * wtr : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by unfold wtr; norm_num)]
  unfold wtr; nlinarith [norm_nonneg v]

theorem toCircle_sq (t : ℝ) : ((((t : ℝ) : Real.Angle).toCircle : Circle) : ℂ) ^ 2 =
    Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
  rw [Real.Angle.toCircle_coe, Circle.coe_exp, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem exp_I_mul_exp_I (a b : ℝ) (v : ℂ) :
    Complex.exp ((a : ℂ) * Complex.I) * (Complex.exp ((b : ℂ) * Complex.I) * v) =
      Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) * v := by
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem norm_two_add_ge (w : ℂ) (hw : ‖w‖ ≤ 1 / 32) : 1 / 4 ≤ ‖(1 : ℂ) + w - (-1)‖ := by
  have := norm_sub_norm_le (2 : ℂ) (-w)
  rw [norm_neg w, sub_neg_eq_add] at this
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [show (1 : ℂ) + w - -1 = 2 + w by ring]
  linarith

theorem norm_neg_two_add_ge (w : ℂ) (hw : ‖w‖ ≤ 1 / 32) : 1 / 4 ≤ ‖(-1 : ℂ) + w - 1‖ := by
  have := norm_sub_norm_le (-2 : ℂ) (-w)
  rw [norm_neg w, sub_neg_eq_add] at this
  have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [show (-1 : ℂ) + w - 1 = -2 + w by ring]
  linarith

theorem norm_holeI_le (θ : ℝ) : ‖holeI s θ‖ ≤ 1 := by
  unfold holeI
  rw [norm_smul, norm_baseConj, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have := holeMod_le_one θ
  unfold holeMod at this
  rw [norm_mul] at this
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at this
  exact this

/-- The exact cancellation of the frame rotation. -/
theorem twist_cancel (ω α φ : ℝ) (hω : ω = -(epsS s * (φ - α))) (v : ℂ) (r : ℝ) :
    Complex.exp ((ω : ℂ) * Complex.I) *
      baseConj s (Complex.exp (-((α : ℝ) : ℂ) * Complex.I) * baseConj s ((r : ℂ) *
        baseConj s (Complex.exp ((φ : ℂ) * Complex.I) * v))) = (r : ℂ) * baseConj s v := by
  rw [baseConj_real_mul, baseConj_baseConj, mul_left_comm, show -((α : ℝ) : ℂ) * Complex.I =
    ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring, exp_I_mul_exp_I, baseConj_real_mul, baseConj_exp_mul,
    mul_left_comm, exp_I_mul_exp_I]
  rw [show ω + epsS s * (-α + φ) = 0 by rw [hω]; ring]
  simp

/-- **The arc I hole normalization.** On every flat level, the normalized arc I coface base is
`1 + 4·wtr·C(conj^{rN} z)`, independent of `θ`. -/
theorem levelNormal_arcI (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2) :
    levelNormal s θ ((target s true rN (((Real.pi - vL θ : ℝ) : Real.Angle), z)).1 : ℂ) =
      1 + ((4 * wtr : ℝ) : ℂ) * baseConj s (gaugeNormal rN z) := by
  have hz : ‖gaugeNormal rN z‖ ≤ 2 := by rw [norm_gaugeNormal]; exact mem_closedBall_zero_iff.1 z.2
  set v : ℂ := gaugeNormal rN z with hv
  set φ : ℝ := AI θ + 2 * sigI θ with hφ
  set w : ℂ := ((4 * wtr : ℝ) : ℂ) * baseConj s (Complex.exp ((φ : ℂ) * Complex.I) * v) with hw
  have hbase : ((target s true rN (((Real.pi - vL θ : ℝ) : Real.Angle), z)).1 : ℂ) = holeI s θ + w := by
    rw [target_base_arcI s rN hθ, toCircle_sq, ← hv]
    unfold frameMap holeI
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [exp_I_mul_exp_I, ← hφ, baseConj_add, show (wtr : ℂ) = ((wtr : ℝ) : ℂ) from rfl, baseConj_real_mul, hw,
      smul_add, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hwn : ‖w‖ ≤ 1 / 32 := by
    rw [hw, show ((4 * wtr : ℝ) : ℂ) = (4 * wtr : ℂ) by push_cast; ring]
    apply norm_four_wtr_mul_le
    rw [norm_baseConj, norm_mul, norm_exp_real_mul_I, one_mul]; exact hz
  have hcen : ‖holeI s θ + w‖ ≤ 2 := by
    have h1 := norm_holeI_le s θ
    calc ‖holeI s θ + w‖ ≤ ‖holeI s θ‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  rw [hbase]
  unfold levelNormal
  rw [innerRot_holeI s θ w hcen]
  set w₁ : ℂ := baseConj s (Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * baseConj s w) with hw₁
  have hw₁n : ‖w₁‖ ≤ 1 / 32 := by
    rw [hw₁, norm_baseConj, norm_mul, show -((connArg θ : ℝ) : ℂ) * Complex.I = ((-connArg θ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, norm_exp_real_mul_I, one_mul, norm_baseConj]; exact hwn
  rw [holeShear_near_pos θ w₁ hw₁n, holeTwist_of_far (-1) _ (norm_two_add_ge w₁ hw₁n),
    holeTwist_near 1 _ w₁ (by linarith)]
  congr 1
  rw [hw₁, hw]
  exact twist_cancel s _ _ _ (by unfold omegaI; rw [hφ]) v _

theorem conj_exp_mul (t : ℝ) (v : ℂ) :
    (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I) * v) =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) v := by
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

/-- **The arc III hole normalization.** On every flat level, the normalized arc III coface base is
`-1 + 4·wtr·C(conj(conj^{rN} z))`, independent of `θ`. -/
theorem levelNormal_arcIII (rN : Bool) {θ : ℝ} (hθ : θ ∈ levelRange) (z : closedBall (0 : ℂ) 2) :
    levelNormal s θ ((target s true rN (((vR θ : ℝ) : Real.Angle), z)).1 : ℂ) =
      -1 + ((4 * wtr : ℝ) : ℂ) * baseConj s ((starRingEnd ℂ) (gaugeNormal rN z)) := by
  have hz : ‖(starRingEnd ℂ) (gaugeNormal rN z)‖ ≤ 2 := by
    rw [Complex.norm_conj, norm_gaugeNormal]; exact mem_closedBall_zero_iff.1 z.2
  set v : ℂ := (starRingEnd ℂ) (gaugeNormal rN z) with hv
  set φ : ℝ := Real.pi + AI θ - 2 * sigIII θ with hφ
  set w : ℂ := ((4 * wtr : ℝ) : ℂ) * baseConj s (Complex.exp ((φ : ℂ) * Complex.I) * v) with hw
  have hbase : ((target s true rN (((vR θ : ℝ) : Real.Angle), z)).1 : ℂ) = holeIII s θ + w := by
    rw [target_base_arcIII s rN hθ, toCircle_sq]
    unfold frameMap holeIII AIII
    simp only [↓reduceIte]
    rw [conj_exp_mul, ← hv, exp_I_mul_exp_I, show Real.pi + AI θ + -(2 * sigIII θ) = φ by rw [hφ]; ring,
      baseConj_add, show (wtr : ℂ) = ((wtr : ℝ) : ℂ) from rfl, baseConj_real_mul, hw, smul_add,
      Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hwn : ‖w‖ ≤ 1 / 32 := by
    rw [hw, show ((4 * wtr : ℝ) : ℂ) = (4 * wtr : ℂ) by push_cast; ring]
    apply norm_four_wtr_mul_le
    rw [norm_baseConj, norm_mul, norm_exp_real_mul_I, one_mul]; exact hz
  have hcen : ‖holeIII s θ + w‖ ≤ 2 := by
    have h1 : ‖holeIII s θ‖ ≤ 1 := by rw [holeIII_eq, norm_neg]; exact norm_holeI_le s θ
    calc ‖holeIII s θ + w‖ ≤ ‖holeIII s θ‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  rw [hbase]
  unfold levelNormal
  rw [innerRot_holeIII s θ w hcen]
  set w₁ : ℂ := baseConj s (Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * baseConj s w) with hw₁
  have hw₁n : ‖w₁‖ ≤ 1 / 32 := by
    rw [hw₁, norm_baseConj, norm_mul, show -((connArg θ : ℝ) : ℂ) * Complex.I = ((-connArg θ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, norm_exp_real_mul_I, one_mul, norm_baseConj]; exact hwn
  rw [holeShear_near_neg θ w₁ hw₁n, holeTwist_near (-1) _ w₁ (by linarith)]
  have hrot : ‖Complex.exp (((omegaIII s θ : ℝ) : ℂ) * Complex.I) * w₁‖ ≤ 1 / 32 := by
    rw [norm_mul, norm_exp_real_mul_I, one_mul]; exact hw₁n
  rw [holeTwist_of_far 1 _ (norm_neg_two_add_ge _ hrot)]
  congr 1
  rw [hw₁, hw]
  exact twist_cancel s _ _ _ (by unfold omegaIII; rw [hφ]) v _

/-- The rigid rotation part of the normalization at the arc I hole. -/
def rotI (θ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((omegaI s θ : ℝ) : ℂ) * Complex.I) *
    baseConj s (Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * baseConj s w)

/-- The rigid rotation part of the normalization at the arc III hole. -/
def rotIII (θ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((omegaIII s θ : ℝ) : ℂ) * Complex.I) *
    baseConj s (Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * baseConj s w)

theorem norm_rot_aux (ω α : ℝ) (w : ℂ) :
    ‖Complex.exp (((ω : ℝ) : ℂ) * Complex.I) *
      baseConj s (Complex.exp (-((α : ℝ) : ℂ) * Complex.I) * baseConj s w)‖ = ‖w‖ := by
  rw [norm_mul, norm_exp_real_mul_I, one_mul, norm_baseConj, norm_mul,
    show -((α : ℝ) : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_exp_real_mul_I, one_mul,
    norm_baseConj]

theorem norm_rotI (θ : ℝ) (w : ℂ) : ‖rotI s θ w‖ = ‖w‖ := norm_rot_aux s _ _ w

theorem norm_rotIII (θ : ℝ) (w : ℂ) : ‖rotIII s θ w‖ = ‖w‖ := norm_rot_aux s _ _ w

/-- **Rigidity at the arc I hole.** The whole closed `1/32`-disk about `holeI θ` is moved rigidly onto the disk about
`1`. -/
theorem levelNormal_near_holeI (θ : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1 / 32) :
    levelNormal s θ (holeI s θ + w) = 1 + rotI s θ w := by
  have hcen : ‖holeI s θ + w‖ ≤ 2 := by
    have h1 := norm_holeI_le s θ
    calc ‖holeI s θ + w‖ ≤ ‖holeI s θ‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  unfold levelNormal
  rw [innerRot_holeI s θ w hcen]
  set w₁ : ℂ := baseConj s (Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * baseConj s w) with hw₁
  have hw₁n : ‖w₁‖ ≤ 1 / 32 := by
    rw [hw₁, norm_baseConj, norm_mul, show -((connArg θ : ℝ) : ℂ) * Complex.I = ((-connArg θ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, norm_exp_real_mul_I, one_mul, norm_baseConj]; exact hw
  rw [holeShear_near_pos θ w₁ hw₁n, holeTwist_of_far (-1) _ (norm_two_add_ge w₁ hw₁n),
    holeTwist_near 1 _ w₁ (by linarith)]
  rfl

/-- **Rigidity at the arc III hole.** -/
theorem levelNormal_near_holeIII (θ : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1 / 32) :
    levelNormal s θ (holeIII s θ + w) = -1 + rotIII s θ w := by
  have hcen : ‖holeIII s θ + w‖ ≤ 2 := by
    have h1 : ‖holeIII s θ‖ ≤ 1 := by rw [holeIII_eq, norm_neg]; exact norm_holeI_le s θ
    calc ‖holeIII s θ + w‖ ≤ ‖holeIII s θ‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  unfold levelNormal
  rw [innerRot_holeIII s θ w hcen]
  set w₁ : ℂ := baseConj s (Complex.exp (-((connArg θ : ℝ) : ℂ) * Complex.I) * baseConj s w) with hw₁
  have hw₁n : ‖w₁‖ ≤ 1 / 32 := by
    rw [hw₁, norm_baseConj, norm_mul, show -((connArg θ : ℝ) : ℂ) * Complex.I = ((-connArg θ : ℝ) : ℂ) * Complex.I
      by push_cast; ring, norm_exp_real_mul_I, one_mul, norm_baseConj]; exact hw
  rw [holeShear_near_neg θ w₁ hw₁n, holeTwist_near (-1) _ w₁ (by linarith)]
  have hrot : ‖Complex.exp (((omegaIII s θ : ℝ) : ℂ) * Complex.I) * w₁‖ ≤ 1 / 32 := by
    rw [norm_mul, norm_exp_real_mul_I, one_mul]; exact hw₁n
  rw [holeTwist_of_far 1 _ (norm_neg_two_add_ge _ hrot)]
  rfl

end Normalization

end Poincare4D.ActualBoundaryPsi
