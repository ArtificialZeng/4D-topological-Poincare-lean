import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropSlit4D

/-!
# Frontier #5 Teardrop Model Outlet Disks — Module 1: Controlled Monotone Resolution & Symmetric Teardrop Branch Chart (`OAI_SwarmL4Teardrop_ModelStage4D`)

Builds the exact Euclidean 4D resolution primitives needed to equip every multi-kink
`TowerStage .partiallyCapped` (and every actual re-rooted 3-level chart
`SwarmActualRerootedThreeLevel_ST`) with explicit, embedded, `0`-framed `.second` model
outlet disks `D_o`:

1. **Section 1 — Controlled Monotone Smooth Radius Profile (`tdSmoothAbs`)**:
   - Constructs an explicit `C^∞` even radius profile `tdSmoothAbs t : ℝ → ℝ` (`0 < t`) satisfying:
     * `tdSmoothAbs t 0 = t`, `t ≤ tdSmoothAbs t s`, `|s| ≤ tdSmoothAbs t s ≤ |s| + t`,
     * `tdSmoothAbs t s = |s|` for `|s| ≥ tdCutFactor * t`,
     * **EXACT derivative control**: `|deriv (tdSmoothAbs t) s| ≤ 1` and
       `0 ≤ s * deriv (tdSmoothAbs t) s` for EVERY `s : ℝ`!
   - Drop-in resolution cylinder `tdResCyl t`, thickened resolution `tdThickRes t`, and thimble
     cap `tdCapParam t`, proving `tdThickRes_thickening`, `tdResCyl_embeddingOn`,
     `tdCapParam_embeddingOn`, and `tdResCyl_eq_tdCapParam_iff`.

2. **Section 2 — Symmetric Branch-Product Resolution Chart (`tdBranchChart`)**:
   - Defines `tdBranchSum σ (ζ, ω) = kinkCoreRaw σ (3 • fsMobiusPos ζ) + kinkCoreRaw σ (3 • fsMobiusNeg ω) - (0, 1/2)`
     and `tdBranchChart σ := tdBranchSum σ ∘ diagonalCoordinates`.
   - Proves exact `fsKinkSymmetry`-equivariance (`tdBranchChart σ (conj x, conj y) = fsKinkSymmetry (tdBranchChart σ (x, y))`),
     `LocalDiffeoAt (tdBranchChart σ) 0` (block-diagonal Jacobian in `fsKinkTeardropPlane ⊕ fsKinkNormalPlane`),
     and exact agreement on `resolutionCylinder 0 (u, s)` with `kinkCoreRaw σ (3 • fsMobiusPos (s • u))` (`s > 0`)
     and `kinkCoreRaw σ (3 • fsMobiusNeg (-s • u))` (`s < 0`).
   - Proves exact flat teardrop-plane formulas on real `(x, y)` (the `u = 1` `.second` neck!),
     `u = -1` clearance (`Re z₂ ≤ 1/2`), `tdCapParam` clearance (`Re z₂ ≤ Re (tdBranchChart σ (t, 0)).2`
     with unique boundary touch at `z = 1`), rounded-neck star-shapedness `(x - 3/4) y' - y x' ≥ 3/25 > 0`,
     and exact orthogonal-plane framing (`e₁.1.re > 0` and constant sign `det(e₁, v₂)` in `fsKinkNormalPlane`).

3. **Section 3 — Explicit `C^∞` Star-Shaped Planar Disk Builder (`tdStarShapedDisk`)**:
   - Given ANY smooth star-shaped closed curve `γ : unitCircle → ℂ` around `0` with strictly
     positive star-shaped determinant `γ.re * γ.im' - γ.im * γ.re' > 0` and unique positive-real
     crossing, constructs an explicit `C^∞` diffeomorphism `d : ℂ → ℂ` on `closedUnitDisk`
     matching `γ` pointwise on `unitCircleSet` and mapping `ball 0 1` strictly inside the open
     star-shaped interior `{c • γ v | 0 ≤ c < 1, v : unitCircle}`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Controlled Monotone Smooth Radius Profile & Resolution Cylinder -/

section MonotoneRadiusProfile

private lemma td_exists_smoothTransition_deriv_bound :
    ∃ L : ℝ, 2 ≤ L ∧ ∀ u : ℝ, 0 ≤ deriv Real.smoothTransition u ∧
      deriv Real.smoothTransition u ≤ L / 2 := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 2 (2 * |M| + 2), le_max_left _ _, fun u => ?_⟩
  refine ⟨Real.smoothTransition.monotone.deriv_nonneg, ?_⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have hb : ‖deriv Real.smoothTransition u‖ ≤ M := hM u hu
    rw [Real.norm_eq_abs] at hb
    have h1 : deriv Real.smoothTransition u ≤ |M| := (le_abs_self _).trans (hb.trans (le_abs_self M))
    have h2 : 2 * |M| + 2 ≤ max 2 (2 * |M| + 2) := le_max_right _ _
    linarith
  · have hzero : deriv Real.smoothTransition u = 0 := by
      rcases not_and_or.mp hu with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun x hx =>
            Real.smoothTransition.zero_of_nonpos hx.le
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x hx =>
            Real.smoothTransition.one_of_one_le hx.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero]
    have h2 : (2 : ℝ) ≤ max 2 (2 * |M| + 2) := le_max_left _ _
    linarith

/-- Universal slope constant `L ≥ 2` such that `deriv Real.smoothTransition u ∈ [0, L/2]`. -/
def tdProfileL : ℝ := td_exists_smoothTransition_deriv_bound.choose

lemma tdProfileL_ge_two : 2 ≤ tdProfileL := td_exists_smoothTransition_deriv_bound.choose_spec.1

lemma tdProfileL_pos : 0 < tdProfileL := lt_of_lt_of_le (by norm_num) tdProfileL_ge_two

lemma deriv_smoothTransition_bounds (u : ℝ) :
    0 ≤ deriv Real.smoothTransition u ∧ deriv Real.smoothTransition u ≤ tdProfileL / 2 :=
  td_exists_smoothTransition_deriv_bound.choose_spec.2 u

/-- Cutoff multiplier `tdCutFactor := 1 + tdProfileL ≥ 3` (`tdSmoothAbs t s = |s|` for `|s| ≥ tdCutFactor * t`). -/
def tdCutFactor : ℝ := 1 + tdProfileL

lemma tdCutFactor_ge_three : 3 ≤ tdCutFactor := by
  unfold tdCutFactor; linarith [tdProfileL_ge_two]

lemma tdCutFactor_pos : 0 < tdCutFactor := lt_of_lt_of_le (by norm_num) tdCutFactor_ge_three

/-- Smooth bump `tdBump x = 1 - smoothTransition ((x - 1) / tdProfileL)`. -/
def tdBump (x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x - 1) / tdProfileL)

lemma contDiff_tdBump : ContDiff ℝ ∞ tdBump :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma tdBump_eq_one {x : ℝ} (hx : x ≤ 1) : tdBump x = 1 := by
  unfold tdBump
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) tdProfileL_pos.le),
    sub_zero]

lemma tdBump_eq_zero {x : ℝ} (hx : 1 + tdProfileL ≤ x) : tdBump x = 0 := by
  unfold tdBump
  have h1 : 1 ≤ (x - 1) / tdProfileL := (one_le_div tdProfileL_pos).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, sub_self]

lemma tdBump_nonneg (x : ℝ) : 0 ≤ tdBump x := by
  unfold tdBump; linarith [Real.smoothTransition.le_one ((x - 1) / tdProfileL)]

lemma tdBump_le_one (x : ℝ) : tdBump x ≤ 1 := by
  unfold tdBump; linarith [Real.smoothTransition.nonneg ((x - 1) / tdProfileL)]

lemma hasDerivAt_tdBump (x : ℝ) :
    HasDerivAt tdBump (-(deriv Real.smoothTransition ((x - 1) / tdProfileL) / tdProfileL)) x := by
  have h1 : HasDerivAt (fun u : ℝ => (u - 1) / tdProfileL) (1 / tdProfileL) x :=
    ((hasDerivAt_id x).sub_const 1).div_const tdProfileL
  have h2 : HasDerivAt (fun u : ℝ => Real.smoothTransition ((u - 1) / tdProfileL))
      (deriv Real.smoothTransition ((x - 1) / tdProfileL) * (1 / tdProfileL)) x :=
    (Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt.comp x h1
  exact ((hasDerivAt_const x (1 : ℝ)).sub h2).congr_deriv (by ring)

lemma deriv_tdBump_bounds (x : ℝ) :
    -(1 / 2 : ℝ) ≤ deriv tdBump x ∧ deriv tdBump x ≤ 0 := by
  rw [(hasDerivAt_tdBump x).deriv]
  have hb := deriv_smoothTransition_bounds ((x - 1) / tdProfileL)
  have hdiv : deriv Real.smoothTransition ((x - 1) / tdProfileL) / tdProfileL ≤ 1 / 2 := by
    rw [div_le_div_iff₀ tdProfileL_pos (by norm_num)]
    linarith [hb.2]
  have hnn : 0 ≤ deriv Real.smoothTransition ((x - 1) / tdProfileL) / tdProfileL :=
    div_nonneg hb.1 tdProfileL_pos.le
  exact ⟨by linarith, by linarith⟩

/-- Squared smooth radius profile `tdSmoothAbsSq t s = s² + t² * tdBump ((s/t)²)`. -/
def tdSmoothAbsSq (t s : ℝ) : ℝ :=
  s ^ 2 + t ^ 2 * tdBump ((s / t) ^ 2)

/-- Controlled smooth even radius profile `tdSmoothAbs t s = √(s² + t² * tdBump ((s/t)²))`. -/
def tdSmoothAbs (t s : ℝ) : ℝ :=
  Real.sqrt (tdSmoothAbsSq t s)

lemma tdSmoothAbsSq_ge_sq (t s : ℝ) : s ^ 2 ≤ tdSmoothAbsSq t s := by
  unfold tdSmoothAbsSq
  nlinarith [sq_nonneg t, tdBump_nonneg ((s / t) ^ 2)]

lemma tdSmoothAbsSq_ge_t_sq {t : ℝ} (ht : 0 < t) (s : ℝ) : t ^ 2 ≤ tdSmoothAbsSq t s := by
  by_cases hs : |s| ≤ t
  · have hdiv : (s / t) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos ht)]
      have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith [abs_le.mp hs]
      exact hsq
    unfold tdSmoothAbsSq
    rw [tdBump_eq_one hdiv]
    nlinarith [sq_nonneg s]
  · push Not at hs
    have hsq : t ^ 2 ≤ s ^ 2 := by
      rcases lt_abs.mp hs with h | h <;> nlinarith
    exact hsq.trans (tdSmoothAbsSq_ge_sq t s)

lemma tdSmoothAbsSq_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < tdSmoothAbsSq t s :=
  lt_of_lt_of_le (sq_pos_of_pos ht) (tdSmoothAbsSq_ge_t_sq ht s)

lemma tdSmoothAbs_ge_t {t : ℝ} (ht : 0 < t) (s : ℝ) : t ≤ tdSmoothAbs t s := by
  calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.le).symm
    _ ≤ Real.sqrt (tdSmoothAbsSq t s) := Real.sqrt_le_sqrt (tdSmoothAbsSq_ge_t_sq ht s)

lemma tdSmoothAbs_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < tdSmoothAbs t s :=
  lt_of_lt_of_le ht (tdSmoothAbs_ge_t ht s)

lemma tdSmoothAbs_ge_abs (t s : ℝ) : |s| ≤ tdSmoothAbs t s := by
  unfold tdSmoothAbs
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (tdSmoothAbsSq_ge_sq t s)

lemma tdSmoothAbs_le_add {t : ℝ} (ht : 0 < t) (s : ℝ) : tdSmoothAbs t s ≤ |s| + t := by
  unfold tdSmoothAbs
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  unfold tdSmoothAbsSq
  have hb : tdBump ((s / t) ^ 2) ≤ 1 := tdBump_le_one _
  have h1 : t ^ 2 * tdBump ((s / t) ^ 2) ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have h2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  nlinarith [abs_nonneg s]

lemma tdSmoothAbs_zero {t : ℝ} (ht : 0 < t) : tdSmoothAbs t 0 = t := by
  unfold tdSmoothAbs tdSmoothAbsSq
  rw [zero_div, zero_pow two_ne_zero, tdBump_eq_one (by norm_num)]
  simp [Real.sqrt_sq ht.le]

lemma tdSmoothAbs_even (t s : ℝ) : tdSmoothAbs t (-s) = tdSmoothAbs t s := by
  unfold tdSmoothAbs tdSmoothAbsSq
  rw [neg_sq, neg_div, neg_sq]

lemma tdSmoothAbs_eq_abs {t s : ℝ} (ht : 0 < t) (hs : tdCutFactor * t ≤ |s|) :
    tdSmoothAbs t s = |s| := by
  unfold tdSmoothAbs tdSmoothAbsSq
  have h1 : tdCutFactor ≤ |s| / t := (le_div_iff₀ ht).mpr hs
  have h2 : 1 + tdProfileL ≤ (s / t) ^ 2 := by
    have hc : 3 ≤ tdCutFactor := tdCutFactor_ge_three
    have hsq : (|s| / t) ^ 2 = (s / t) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
    rw [← hsq]
    unfold tdCutFactor at h1 hc
    nlinarith
  rw [tdBump_eq_zero h2, mul_zero, add_zero, Real.sqrt_sq_eq_abs]

lemma contDiff_tdSmoothAbs {t : ℝ} (ht : 0 < t) : ContDiff ℝ ∞ (tdSmoothAbs t) := by
  have hsq : ContDiff ℝ ∞ (tdSmoothAbsSq t) :=
    (contDiff_id.pow 2).add (contDiff_const.mul
      (contDiff_tdBump.comp ((contDiff_id.div_const t).pow 2)))
  exact hsq.sqrt (fun s => (tdSmoothAbsSq_pos ht s).ne')

lemma smoothAt_tdSmoothAbs {t : ℝ} (ht : 0 < t) (s : ℝ) : SmoothAt (tdSmoothAbs t) s :=
  SmoothAt.of_contDiff (contDiff_tdSmoothAbs ht)

lemma hasDerivAt_tdSmoothAbs {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (tdSmoothAbs t)
      (s / tdSmoothAbs t s * (1 + deriv tdBump ((s / t) ^ 2))) s := by
  have hdiv : HasDerivAt (fun u : ℝ => (u / t) ^ 2) (2 * s / t ^ 2) s := by
    have h1 : HasDerivAt (fun u : ℝ => u / t) (1 / t) s := (hasDerivAt_id s).div_const t
    have h2 := h1.pow 2
    refine h2.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [ht.ne']
  have hb : HasDerivAt (fun u : ℝ => tdBump ((u / t) ^ 2))
      (deriv tdBump ((s / t) ^ 2) * (2 * s / t ^ 2)) s :=
    (contDiff_tdBump.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt.comp s hdiv
  have hsq : HasDerivAt (tdSmoothAbsSq t) (2 * s * (1 + deriv tdBump ((s / t) ^ 2))) s := by
    have h := ((hasDerivAt_pow 2 s).add (hb.const_mul (t ^ 2)))
    refine h.congr_deriv ?_
    field_simp [ht.ne']; ring
  have hrt := hsq.sqrt (tdSmoothAbsSq_pos ht s).ne'
  refine hrt.congr_deriv ?_
  change _ = s / Real.sqrt (tdSmoothAbsSq t s) * (1 + deriv tdBump ((s / t) ^ 2))
  have hpos : Real.sqrt (tdSmoothAbsSq t s) ≠ 0 := (tdSmoothAbs_pos ht s).ne'
  field_simp [hpos]

lemma tdSmoothAbs_deriv_abs_le_one {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |deriv (tdSmoothAbs t) s| ≤ 1 := by
  rw [(hasDerivAt_tdSmoothAbs ht s).deriv, abs_mul, abs_div, abs_of_pos (tdSmoothAbs_pos ht s)]
  have hb := deriv_tdBump_bounds ((s / t) ^ 2)
  have h1 : |1 + deriv tdBump ((s / t) ^ 2)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |s| / tdSmoothAbs t s ≤ 1 := (div_le_one (tdSmoothAbs_pos ht s)).mpr (tdSmoothAbs_ge_abs t s)
  have hnn : 0 ≤ |s| / tdSmoothAbs t s := div_nonneg (abs_nonneg s) (tdSmoothAbs_pos ht s).le
  nlinarith [abs_nonneg (1 + deriv tdBump ((s / t) ^ 2))]

lemma tdSmoothAbs_mul_deriv_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ) :
    0 ≤ s * deriv (tdSmoothAbs t) s := by
  rw [(hasDerivAt_tdSmoothAbs ht s).deriv]
  have hb := deriv_tdBump_bounds ((s / t) ^ 2)
  have hpos : 0 < tdSmoothAbs t s := tdSmoothAbs_pos ht s
  have h1 : 0 ≤ s * (s / tdSmoothAbs t s) := by
    rw [← mul_div_assoc]; exact div_nonneg (mul_self_nonneg s) hpos.le
  rw [← mul_assoc]
  exact mul_nonneg h1 (by linarith)

/-- Controlled resolution cylinder `tdResCyl t (u, s) = (tdSmoothAbs t s • u, s • u)`. -/
def tdResCyl (t : ℝ) (x : openCylinder) : complexTwoSpace :=
  (tdSmoothAbs t x.2 • x.1.val, x.2 • x.1.val)

/-- Controlled thickened resolution `tdThickRes t ((u, s), w)`. -/
def tdThickRes (t : ℝ) (y : openCylinder × ℂ) : complexTwoSpace :=
  ((tdSmoothAbs t y.1.2 * (1 - y.2.re)) • y.1.1.val,
    toComplex y.1.2 y.2.im * y.1.1.val)

/-- Thimble `.first` cap `tdCapParam t z = (t • z, 0)`. -/
def tdCapParam (t : ℝ) (z : ℂ) : complexTwoSpace :=
  (t • z, 0)

/-- Inverse coordinates for `tdThickRes t` on `{z | z.1 ≠ 0}`. -/
def tdResCoords (t : ℝ) (z : complexTwoSpace) : openCylinder × ℂ :=
  ((radialDirection z.1, (rotatingCoordinate z).re),
    toComplex (1 - ‖z.1‖ * (tdSmoothAbs t (rotatingCoordinate z).re)⁻¹) (rotatingCoordinate z).im)

@[simp] lemma tdThickRes_zero (t : ℝ) (y : openCylinder) :
    tdThickRes t (y, 0) = tdResCyl t y := by
  simp [tdThickRes, tdResCyl]

lemma tdThickRes_eq_tdCapParam {t : ℝ} (ht : 0 < t) (z : ℂ) :
    tdThickRes t ((radialDirection z, 0), (1 - (‖z‖ : ℂ))) = tdCapParam t z := by
  simp only [tdThickRes, tdCapParam]
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_sub_cancel, mul_smul,
    scale_radialDirection, tdSmoothAbs_zero ht]
  simp

lemma tdResCyl_of_cone {t : ℝ} {x : openCylinder} (ht : 0 < t) (hx : tdCutFactor * t ≤ |x.2|) :
    tdResCyl t x = resolutionCylinder 0 x := by
  simp [tdResCyl, resolutionCylinder, tdSmoothAbs_eq_abs ht hx, smoothedAbs]

lemma norm_tdResCyl_le {t : ℝ} (ht : 0 < t) (x : openCylinder) :
    ‖tdResCyl t x‖ ≤ |x.2| + t := by
  refine max_le ?_ ?_
  · change ‖tdSmoothAbs t x.2 • x.1.val‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (tdSmoothAbs_pos ht x.2).le, x.1.unit, mul_one]
    exact tdSmoothAbs_le_add ht x.2
  · change ‖x.2 • x.1.val‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, x.1.unit, mul_one]
    linarith

lemma norm_tdCapParam_le {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ closedUnitDisk) :
    ‖tdCapParam t z‖ ≤ t := by
  refine max_le ?_ (by simp [tdCapParam, ht.le])
  change ‖t • z‖ ≤ t
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  nlinarith [mem_closedUnitDisk_iff.mp hz]

lemma tdResCoords_left {t : ℝ} (ht : 0 < t) {y : openCylinder × ℂ} (hy : y.2.re < 1) :
    tdResCoords t (tdThickRes t y) = y := by
  rcases y with ⟨⟨x, d⟩, z⟩
  let m := tdSmoothAbs t d * (1 - z.re)
  have hm : 0 < m := mul_pos (tdSmoothAbs_pos ht d) (sub_pos.mpr hy)
  have he : radialDirection (tdThickRes t ((x, d), z)).1 = x :=
    radialDirection_fromPolar (q := (x, m)) hm
  have hr : ‖(tdThickRes t ((x, d), z)).1‖ = m :=
    norm_fromPolar (q := (x, m)) hm.le
  have hj : rotatingCoordinate (tdThickRes t ((x, d), z)) = toComplex d z.im := by
    simp only [rotatingCoordinate]
    rw [he]
    exact mul_inv_cancel_right₀ (unitSphere.ne x) _
  unfold tdResCoords
  rw [he, hr, hj, toComplex_re, toComplex_im, show m = tdSmoothAbs t d * (1 - z.re) from rfl,
    mul_comm (tdSmoothAbs t d) (1 - z.re), mul_inv_cancel_right₀ (tdSmoothAbs_pos ht d).ne',
    sub_sub_cancel, toComplex_pair]

lemma smoothAt_tdResCoords {t : ℝ} (ht : 0 < t) {z : complexTwoSpace} (hz : z.1 ≠ 0) :
    SmoothAt (tdResCoords t) z := by
  have hg : SmoothAt rotatingCoordinate z := by
    have e := unitSphere.ne (radialDirection z.1)
    unfold rotatingCoordinate; fun_prop (disch := assumption)
  have hsm := smoothAt_tdSmoothAbs ht
  have hm : tdSmoothAbs t (rotatingCoordinate z).re ≠ 0 := (tdSmoothAbs_pos ht _).ne'
  suffices ∀ f : complexTwoSpace → ℂ, SmoothAt f z →
      SmoothAt (fun u => ((radialDirection u.1, (f u).re),
        toComplex (1 - ‖u.1‖ * (tdSmoothAbs t (f u).re)⁻¹) (f u).im)) z from this _ hg
  intro f hf
  have hv : tdSmoothAbs t (f z).re ≠ 0 := (tdSmoothAbs_pos ht _).ne'
  fun_prop (disch := assumption)

lemma tdThickRes_thickening {t : ℝ} (ht : 0 < t) (x : openCylinder) :
    ThickeningAt (tdThickRes t) (tdResCyl t) x := by
  have hv : LeftInverseGerm (tdThickRes t) (tdResCoords t) (x, 0) := by
    constructor
    · have a := smoothAt_tdSmoothAbs ht
      unfold tdThickRes; fun_prop
    · rw [tdThickRes_zero]
      exact smoothAt_tdResCoords ht (smul_ne_zero (tdSmoothAbs_pos ht _).ne' (unitSphere.ne _))
    · exact ((Complex.continuous_re.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (by simp)) |>.mono fun y hy => tdResCoords_left ht hy)
  exact ⟨hv.immersionAt.localDiffeoAt_of_dim_eq
    (by simp [localDim_split, size_unitCircle, localDim_eq_finrank, Complex.finrank_real_complex]),
    Eventually.of_forall fun _ => tdThickRes_zero t _⟩

lemma tdResCyl_embeddingOn {t : ℝ} (ht : 0 < t) : EmbeddingOn (tdResCyl t) univ := by
  have hr : LeftInverse (fun z => (tdResCoords t z).1) (tdResCyl t) := fun x => by
    simpa [tdThickRes_zero] using congrArg Prod.fst (tdResCoords_left ht (y := (x, 0)) (by simp))
  exact ⟨fun x _ => (tdThickRes_thickening ht x).immersionAt, fun _ _ _ _ e => hr.injective e⟩

lemma tdCapParam_embeddingOn {t : ℝ} (ht : 0 < t) : EmbeddingOn (tdCapParam t) closedUnitDisk := by
  refine ⟨fun z _ => (LeftInverseGerm.immersionAt (g := fun p : complexTwoSpace => t⁻¹ • p.1)
    ⟨by unfold tdCapParam; fun_prop, by fun_prop,
     Eventually.of_forall fun w => by
       change t⁻¹ • (t • w) = w
       rw [inv_smul_smul₀ ht.ne']⟩),
    fun x _ y _ h => ?_⟩
  have h1 := congrArg Prod.fst h
  exact smul_right_injective ℂ ht.ne' h1

lemma tdResCyl_eq_tdCapParam_iff {t : ℝ} (ht : 0 < t) {x : openCylinder} {z : ℂ}
    (_hz : z ∈ closedUnitDisk) (he : tdResCyl t x = tdCapParam t z) :
    x.2 = 0 ∧ z = x.1.val := by
  have h2 : x.2 • x.1.val = 0 := congrArg Prod.snd he
  have hx2 : x.2 = 0 := (smul_eq_zero.mp h2).resolve_right (unitSphere.ne x.1)
  have h1 : tdSmoothAbs t x.2 • x.1.val = t • z := congrArg Prod.fst he
  rw [hx2, tdSmoothAbs_zero ht] at h1
  exact ⟨hx2, (smul_right_injective ℂ ht.ne' h1).symm⟩

end MonotoneRadiusProfile

/-! ## Section 2 — Symmetric Branch-Product Resolution Chart `tdBranchChart` -/

section SymmetricBranchChart

/-- Scaled positive Möbius branch `3 • fsMobiusPos u = I * (1 - u) / (1 + u)` (`0 ↦ I`). -/
def tdMobiusPos (u : ℂ) : ℂ :=
  Complex.I * (1 - u) / (1 + u)

/-- Scaled negative Möbius branch `3 • fsMobiusNeg u = I * (conj u - 1) / (conj u + 1)` (`0 ↦ -I`). -/
def tdMobiusNeg (u : ℂ) : ℂ :=
  Complex.I * (starRingEnd ℂ u - 1) / (starRingEnd ℂ u + 1)

lemma three_smul_fsMobiusPos (u : ℂ) : (3 : ℝ) • fsMobiusPos u = tdMobiusPos u := by
  unfold fsMobiusPos tdMobiusPos
  simp only [Complex.real_smul]; push_cast; ring

lemma three_smul_fsMobiusNeg (u : ℂ) : (3 : ℝ) • fsMobiusNeg u = tdMobiusNeg u := by
  unfold fsMobiusNeg tdMobiusNeg
  simp only [Complex.real_smul]; push_cast; ring

@[simp] lemma tdMobiusPos_zero : tdMobiusPos 0 = Complex.I := by
  simp [tdMobiusPos]

@[simp] lemma tdMobiusNeg_zero : tdMobiusNeg 0 = -Complex.I := by
  simp [tdMobiusNeg]

lemma tdMobiusPos_conj (u : ℂ) : tdMobiusPos (starRingEnd ℂ u) = -starRingEnd ℂ (tdMobiusPos u) := by
  unfold tdMobiusPos
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, Complex.conj_I]
  ring

lemma tdMobiusNeg_conj (u : ℂ) : tdMobiusNeg (starRingEnd ℂ u) = -starRingEnd ℂ (tdMobiusNeg u) := by
  unfold tdMobiusNeg
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, Complex.conj_I, starRingEnd_self_apply]
  ring

lemma tdMobiusPos_real (a : ℝ) :
    tdMobiusPos (a : ℂ) = toComplex 0 ((1 - a) / (1 + a)) := by
  unfold tdMobiusPos
  by_cases h1 : (1 : ℝ) + a = 0
  · have ha : a = -1 := by linarith
    subst ha
    have h0 : (1 : ℂ) + ((-1 : ℝ) : ℂ) = 0 := by norm_num
    have hr0 : (1 : ℝ) + (-1 : ℝ) = 0 := by norm_num
    rw [h0, div_zero, hr0, div_zero]
    apply Complex.ext <;> simp
  · rw [mul_div_assoc, show (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) + (a : ℂ) = ((1 + a : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_div]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im] <;> ring

lemma tdMobiusNeg_real (a : ℝ) :
    tdMobiusNeg (a : ℂ) = toComplex 0 ((a - 1) / (a + 1)) := by
  unfold tdMobiusNeg
  simp only [Complex.conj_ofReal]
  by_cases h1 : a + 1 = 0
  · have ha : a = -1 := by linarith
    subst ha
    have h0 : ((-1 : ℝ) : ℂ) + (1 : ℂ) = 0 := by norm_num
    have hr0 : (-1 : ℝ) + 1 = 0 := by norm_num
    rw [h0, div_zero, hr0, div_zero]
    apply Complex.ext <;> simp
  · rw [mul_div_assoc, show (a : ℂ) - (1 : ℂ) = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
      show (a : ℂ) + (1 : ℂ) = ((a + 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_div]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im] <;> ring

/-- Real-linear multiplication by a complex scalar `c : ℂ` as a `ℂ →L[ℝ] ℂ`. -/
def tdMulLeftCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

@[simp] lemma tdMulLeftCLM_apply (c v : ℂ) : tdMulLeftCLM c v = c * v := rfl

lemma hasFDerivAt_tdMobiusPos_zero :
    HasFDerivAt tdMobiusPos (tdMulLeftCLM (-2 * Complex.I)) 0 := by
  have h1 : HasDerivAt (fun u : ℂ => (1 : ℂ) - u) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun u : ℂ => (1 : ℂ) + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
  have hq : HasDerivAt (fun u : ℂ => ((1 : ℂ) - u) / ((1 : ℂ) + u)) (-2) 0 := by
    refine (h1.div h2 (by norm_num)).congr_deriv ?_; norm_num
  have hm : HasDerivAt tdMobiusPos (-2 * Complex.I) 0 := by
    have h : HasDerivAt tdMobiusPos (Complex.I * (-2)) 0 :=
      (hq.const_mul Complex.I).congr_of_eventuallyEq
        (Eventually.of_forall fun u => by unfold tdMobiusPos; rw [mul_div_assoc])
    exact h.congr_deriv (by ring)
  refine (hm.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext v
  simp [tdMulLeftCLM]; ring

lemma hasFDerivAt_tdMobiusNeg_zero :
    HasFDerivAt tdMobiusNeg
      ((tdMulLeftCLM (2 * Complex.I)).comp Complex.conjCLE.toContinuousLinearMap) 0 := by
  have heq : tdMobiusNeg = fun u => -tdMobiusPos (starRingEnd ℂ u) := by
    funext u; unfold tdMobiusNeg tdMobiusPos; ring
  rw [heq]
  have hc : HasFDerivAt (fun u : ℂ => starRingEnd ℂ u) Complex.conjCLE.toContinuousLinearMap 0 :=
    Complex.conjCLE.hasFDerivAt
  have hneg : HasFDerivAt (-tdMobiusPos) (-tdMulLeftCLM (-2 * Complex.I)) ((starRingEnd ℂ) 0) := by
    simpa using hasFDerivAt_tdMobiusPos_zero.neg
  have hcomp := hneg.comp (0 : ℂ) hc
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [tdMulLeftCLM]

/-- Explicit `fsKinkSymmetry`-equivariant branch-product map `P_σ(ζ, ω)` centered at `(0, 1/2)`. -/
def tdBranchSum (σ : Bool) (p : complexTwoSpace) : complexTwoSpace :=
  (OAIBridge.kinkCoreRaw σ (tdMobiusPos p.1)).1 + (OAIBridge.kinkCoreRaw σ (tdMobiusNeg p.2)).1 |>
    fun z₁ => (z₁, (OAIBridge.kinkCoreRaw σ (tdMobiusPos p.1)).2 +
      (OAIBridge.kinkCoreRaw σ (tdMobiusNeg p.2)).2 - (1 / 2 : ℂ))

/-- Symmetric resolution chart `tdBranchChart σ := tdBranchSum σ ∘ diagonalCoordinates`. -/
def tdBranchChart (σ : Bool) : ambientSelfMap :=
  tdBranchSum σ ∘ diagonalCoordinates

lemma kinkCoreRaw_I (σ : Bool) : OAIBridge.kinkCoreRaw σ Complex.I = (0, (1 / 2 : ℂ)) := by
  unfold OAIBridge.kinkCoreRaw OAIBridge.kinkH
  simp only [Complex.I_re, Complex.I_im, zero_pow two_ne_zero, one_pow, zero_add, mul_zero, zero_mul]
  rw [OAIBridge.kinkG_eq_inv (by norm_num)]
  apply Prod.ext <;> apply Complex.ext <;> simp <;> norm_num

lemma kinkCoreRaw_neg_I (σ : Bool) : OAIBridge.kinkCoreRaw σ (-Complex.I) = (0, (1 / 2 : ℂ)) := by
  unfold OAIBridge.kinkCoreRaw OAIBridge.kinkH
  simp only [Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero,
    zero_pow two_ne_zero, neg_sq, one_pow, zero_add, mul_zero, zero_mul]
  rw [OAIBridge.kinkG_eq_inv (by norm_num)]
  apply Prod.ext <;> apply Complex.ext <;> simp <;> norm_num

@[simp] lemma tdBranchSum_zero (σ : Bool) : tdBranchSum σ 0 = (0, (1 / 2 : ℂ)) := by
  simp only [tdBranchSum, Prod.fst_zero, Prod.snd_zero, tdMobiusPos_zero, tdMobiusNeg_zero,
    kinkCoreRaw_I, kinkCoreRaw_neg_I]
  apply Prod.ext <;> simp

@[simp] lemma tdBranchChart_zero (σ : Bool) : tdBranchChart σ 0 = (0, (1 / 2 : ℂ)) := by
  simp [tdBranchChart, diagonalCoordinates_zero]

lemma tdBranchSum_left (σ : Bool) (ζ : ℂ) :
    tdBranchSum σ (ζ, 0) = OAIBridge.kinkCoreRaw σ (tdMobiusPos ζ) := by
  simp only [tdBranchSum, tdMobiusNeg_zero, kinkCoreRaw_neg_I]
  apply Prod.ext <;> simp

lemma tdBranchSum_right (σ : Bool) (om : ℂ) :
    tdBranchSum σ (0, om) = OAIBridge.kinkCoreRaw σ (tdMobiusNeg om) := by
  simp only [tdBranchSum, tdMobiusPos_zero, kinkCoreRaw_I]
  apply Prod.ext <;> simp

lemma tdBranchChart_cone_pos (σ : Bool) (u : unitCircle) {s : ℝ} (hs : 0 < s) :
    tdBranchChart σ (resolutionCylinder 0 (u, s)) = OAIBridge.kinkCoreRaw σ (tdMobiusPos (s • u.val)) := by
  unfold tdBranchChart
  rw [Function.comp_apply, diagonalCoordinates_right u hs.le, tdBranchSum_left]

lemma tdBranchChart_cone_neg (σ : Bool) (u : unitCircle) {s : ℝ} (hs : s < 0) :
    tdBranchChart σ (resolutionCylinder 0 (u, s)) = OAIBridge.kinkCoreRaw σ (tdMobiusNeg (-s • u.val)) := by
  unfold tdBranchChart
  rw [Function.comp_apply, diagonalCoordinates_left u hs.le, tdBranchSum_right]

lemma tdBranchSum_equivariant (σ : Bool) (p : complexTwoSpace) :
    tdBranchSum σ (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = fsKinkSymmetry (tdBranchSum σ p) := by
  unfold tdBranchSum fsKinkSymmetry
  dsimp only
  rw [tdMobiusPos_conj, tdMobiusNeg_conj,
    kinkCoreRaw_equivariant_symmetry, kinkCoreRaw_equivariant_symmetry]
  simp only [fsKinkSymmetry, map_add, map_sub, map_div₀, map_one, map_ofNat]
  apply Prod.ext <;> ring

lemma tdBranchChart_equivariant (σ : Bool) (p : complexTwoSpace) :
    tdBranchChart σ (starRingEnd ℂ p.1, starRingEnd ℂ p.2) = fsKinkSymmetry (tdBranchChart σ p) := by
  unfold tdBranchChart diagonalCoordinates
  have h1 : (starRingEnd ℂ p.1 + starRingEnd ℂ p.2) / 2 = starRingEnd ℂ ((p.1 + p.2) / 2) := by
    simp [map_div₀, map_add, map_ofNat]
  have h2 : (starRingEnd ℂ p.1 - starRingEnd ℂ p.2) / 2 = starRingEnd ℂ ((p.1 - p.2) / 2) := by
    simp [map_div₀, map_sub, map_ofNat]
  simp only [Function.comp_apply, h1, h2]
  exact tdBranchSum_equivariant σ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)

lemma tdBranchChart_real_mem_teardropPlane (σ : Bool) (x y : ℝ) :
    tdBranchChart σ ((x : ℂ), (y : ℂ)) ∈ fsKinkTeardropPlane := by
  rw [← fsKinkSymmetry_eq_self_iff, ← tdBranchChart_equivariant]
  simp

lemma smoothAt_tdMobiusPos {u : ℂ} (hu : 1 + u ≠ 0) : SmoothAt tdMobiusPos u := by
  have hcd : ContDiffOn ℝ ∞ tdMobiusPos {z : ℂ | 1 + z ≠ 0} :=
    ((contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
      (contDiffOn_const.add contDiffOn_id) (fun _ hz => hz)).restrict_scalars ℝ
  have hopen : IsOpen {z : ℂ | 1 + z ≠ 0} := isOpen_ne.preimage (continuous_const.add continuous_id)
  exact SmoothAt.of_contDiffOn hcd (hopen.mem_nhds hu)

lemma smoothAt_tdMobiusNeg {u : ℂ} (hu : starRingEnd ℂ u + 1 ≠ 0) : SmoothAt tdMobiusNeg u := by
  have h1 : 1 + starRingEnd ℂ u ≠ 0 := by rwa [add_comm]
  have heq : tdMobiusNeg = fun z => -tdMobiusPos (starRingEnd ℂ z) := by
    funext z; unfold tdMobiusNeg tdMobiusPos; ring
  rw [heq]
  exact ((SmoothAt.of_contDiff Complex.conjCLE.contDiff).thenComp (smoothAt_tdMobiusPos h1)).neg

lemma smoothAt_tdBranchSum (σ : Bool) {p : complexTwoSpace}
    (h1 : 1 + p.1 ≠ 0) (h2 : starRingEnd ℂ p.2 + 1 ≠ 0) :
    SmoothAt (tdBranchSum σ) p := by
  have hcd1 : SmoothAt (fun q : complexTwoSpace => OAIBridge.kinkCoreRaw σ (tdMobiusPos q.1)) p :=
    ((SmoothAt.fst p).thenComp (smoothAt_tdMobiusPos h1)).thenComp
      (SmoothAt.of_contDiff (OAIBridge.contDiff_kinkCoreRaw σ))
  have hcd2 : SmoothAt (fun q : complexTwoSpace => OAIBridge.kinkCoreRaw σ (tdMobiusNeg q.2)) p :=
    ((SmoothAt.snd p).thenComp (smoothAt_tdMobiusNeg h2)).thenComp
      (SmoothAt.of_contDiff (OAIBridge.contDiff_kinkCoreRaw σ))
  exact ((hcd1.thenComp (SmoothAt.fst _)).add (hcd2.thenComp (SmoothAt.fst _))).mk
    (((hcd1.thenComp (SmoothAt.snd _)).add (hcd2.thenComp (SmoothAt.snd _))).sub (SmoothAt.const p (1 / 2 : ℂ)))

/-- Explicit invertible differential of `tdBranchSum σ` at `0`:
`L(ζ, ω) = (2(ζ.im + ω.im) + 2 i (ω.re - ζ.re), (ζ.re + ω.re) + i s (ζ.im - ω.im))`. -/
def tdBranchSumDerivZero (σ : Bool) : complexTwoSpace →L[ℝ] complexTwoSpace :=
  let s : ℝ := if σ then 1 else -1
  { toLinearMap :=
      { toFun := fun p =>
          (toComplex (2 * (p.1.im + p.2.im)) (2 * (p.2.re - p.1.re)),
            toComplex (p.1.re + p.2.re) (s * (p.1.im - p.2.im)))
        map_add' := fun p q => by
          apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
        map_smul' := fun c p => by
          apply Prod.ext <;> apply Complex.ext <;> simp <;> ring }
    cont := by
      have htc : Continuous (fun q : ℝ × ℝ => toComplex q.1 q.2) :=
        Complex.equivRealProdCLM.symm.continuous
      refine Continuous.prodMk ?_ ?_
      · exact htc.comp ((continuous_const.mul ((Complex.continuous_im.comp continuous_fst).add
          (Complex.continuous_im.comp continuous_snd))).prodMk
          (continuous_const.mul ((Complex.continuous_re.comp continuous_snd).sub
            (Complex.continuous_re.comp continuous_fst))))
      · exact htc.comp (((Complex.continuous_re.comp continuous_fst).add
          (Complex.continuous_re.comp continuous_snd)).prodMk
          (continuous_const.mul ((Complex.continuous_im.comp continuous_fst).sub
            (Complex.continuous_im.comp continuous_snd)))) }

/-- Explicit inverse of `tdBranchSumDerivZero σ`. -/
def tdBranchSumDerivZeroInv (σ : Bool) : complexTwoSpace →L[ℝ] complexTwoSpace :=
  let s : ℝ := if σ then 1 else -1
  { toLinearMap :=
      { toFun := fun q =>
          (toComplex ((2 * q.2.re - q.1.im) / 4) ((q.1.re + 2 * s * q.2.im) / 4),
            toComplex ((2 * q.2.re + q.1.im) / 4) ((q.1.re - 2 * s * q.2.im) / 4))
        map_add' := fun p q => by
          apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
        map_smul' := fun c p => by
          apply Prod.ext <;> apply Complex.ext <;> simp <;> ring }
    cont := by
      have htc : Continuous (fun q : ℝ × ℝ => toComplex q.1 q.2) :=
        Complex.equivRealProdCLM.symm.continuous
      refine Continuous.prodMk ?_ ?_
      · exact htc.comp ((((continuous_const.mul (Complex.continuous_re.comp continuous_snd)).sub
          (Complex.continuous_im.comp continuous_fst)).div_const 4).prodMk
          (((Complex.continuous_re.comp continuous_fst).add
            (continuous_const.mul (Complex.continuous_im.comp continuous_snd))).div_const 4))
      · exact htc.comp ((((continuous_const.mul (Complex.continuous_re.comp continuous_snd)).add
          (Complex.continuous_im.comp continuous_fst)).div_const 4).prodMk
          (((Complex.continuous_re.comp continuous_fst).sub
            (continuous_const.mul (Complex.continuous_im.comp continuous_snd))).div_const 4)) }

lemma tdBranchSumDerivZero_isInvertible (σ : Bool) :
    (tdBranchSumDerivZero σ).IsInvertible := by
  have hs2 : (if σ then (1 : ℝ) else -1) ^ 2 = 1 := by cases σ <;> norm_num
  have hL : ∀ p : complexTwoSpace, tdBranchSumDerivZeroInv σ (tdBranchSumDerivZero σ p) = p := fun p => by
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [tdBranchSumDerivZero, tdBranchSumDerivZeroInv, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, toComplex_re, toComplex_im]
    · ring
    · have : (if σ then (1 : ℝ) else -1) * ((if σ then (1 : ℝ) else -1) * (p.1.im - p.2.im)) = p.1.im - p.2.im := by
        rw [← mul_assoc, ← sq, hs2, one_mul]
      linarith
    · ring
    · have : (if σ then (1 : ℝ) else -1) * ((if σ then (1 : ℝ) else -1) * (p.1.im - p.2.im)) = p.1.im - p.2.im := by
        rw [← mul_assoc, ← sq, hs2, one_mul]
      linarith
  have hR : ∀ q : complexTwoSpace, tdBranchSumDerivZero σ (tdBranchSumDerivZeroInv σ q) = q := fun q => by
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [tdBranchSumDerivZero, tdBranchSumDerivZeroInv, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, toComplex_re, toComplex_im]
    · ring
    · ring
    · ring
    · have : (if σ then (1 : ℝ) else -1) * ((if σ then (1 : ℝ) else -1) * q.2.im) = q.2.im := by
        rw [← mul_assoc, ← sq, hs2, one_mul]
      linarith
  exact make_iso ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

lemma hasFDerivAt_tdBranchSum_zero (σ : Bool) :
    HasFDerivAt (tdBranchSum σ) (tdBranchSumDerivZero σ) 0 := by
  have hk1 : HasFDerivAt (OAIBridge.kinkCoreRaw σ) (fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I) Complex.I :=
    ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp) Complex.I).hasFDerivAt
  have hk2 : HasFDerivAt (OAIBridge.kinkCoreRaw σ) (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I)) (-Complex.I) :=
    ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp) (-Complex.I)).hasFDerivAt
  have hf1 : HasFDerivAt (fun p : complexTwoSpace => OAIBridge.kinkCoreRaw σ (tdMobiusPos p.1))
      ((fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I).comp
        ((tdMulLeftCLM (-2 * Complex.I)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) 0 := by
    have hk1' : HasFDerivAt (OAIBridge.kinkCoreRaw σ) (fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I)
        (tdMobiusPos 0) := by rwa [tdMobiusPos_zero]
    have h := hk1'.comp (0 : ℂ) hasFDerivAt_tdMobiusPos_zero
    exact h.comp (0 : complexTwoSpace) (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
  have hf2 : HasFDerivAt (fun p : complexTwoSpace => OAIBridge.kinkCoreRaw σ (tdMobiusNeg p.2))
      ((fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I)).comp
        (((tdMulLeftCLM (2 * Complex.I)).comp Complex.conjCLE.toContinuousLinearMap).comp
          (ContinuousLinearMap.snd ℝ ℂ ℂ))) 0 := by
    have hk2' : HasFDerivAt (OAIBridge.kinkCoreRaw σ) (fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I))
        (tdMobiusNeg 0) := by rwa [tdMobiusNeg_zero]
    have h := hk2'.comp (0 : ℂ) hasFDerivAt_tdMobiusNeg_zero
    exact h.comp (0 : complexTwoSpace) (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
  have hsum : HasFDerivAt (tdBranchSum σ)
      (((fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I).comp
          ((tdMulLeftCLM (-2 * Complex.I)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) +
        ((fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I)).comp
          (((tdMulLeftCLM (2 * Complex.I)).comp Complex.conjCLE.toContinuousLinearMap).comp
            (ContinuousLinearMap.snd ℝ ℂ ℂ)))) 0 := by
    have h1 := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp (0 : complexTwoSpace) hf1).add
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp (0 : complexTwoSpace) hf2)
    have h2 := (((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp (0 : complexTwoSpace) hf1).add
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp (0 : complexTwoSpace) hf2)).sub
      (hasFDerivAt_const (1 / 2 : ℂ) (0 : complexTwoSpace))
    exact (h1.prodMk h2).congr_fderiv (by ext ⟨u, v⟩ <;> simp)
  obtain ⟨hd1, hd2, hd3, hd4⟩ := OAIBridge.fderiv_kinkCoreRaw_I_neg_I σ
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨ζ, om⟩
  have hde1 : -2 * Complex.I * ζ = (2 * ζ.im : ℝ) • (1 : ℂ) + (-2 * ζ.re : ℝ) • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hde2 : 2 * Complex.I * starRingEnd ℂ om = (2 * om.im : ℝ) • (1 : ℂ) + (2 * om.re : ℝ) • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  change fderiv ℝ (OAIBridge.kinkCoreRaw σ) Complex.I (-2 * Complex.I * ζ) +
      fderiv ℝ (OAIBridge.kinkCoreRaw σ) (-Complex.I) (2 * Complex.I * starRingEnd ℂ om) =
    (toComplex (2 * (ζ.im + om.im)) (2 * (om.re - ζ.re)),
      toComplex (ζ.re + om.re) ((if σ then (1 : ℝ) else -1) * (ζ.im - om.im)))
  rw [hde1, hde2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hd1, hd2, hd3, hd4]
  cases σ <;> (apply Prod.ext <;> apply Complex.ext <;>
    (simp [Complex.real_smul, toComplex_re, toComplex_im]; try ring))

lemma localDiffeoAt_tdBranchChart_zero (σ : Bool) : LocalDiffeoAt (tdBranchChart σ) 0 := by
  have hsum_ld : LocalDiffeoAt (tdBranchSum σ) 0 := by
    refine LocalDiffeoAt.of_iso (smoothAt_tdBranchSum σ (by norm_num) (by norm_num)) ?_
    rw [differential_eq_fderiv, (hasFDerivAt_tdBranchSum_zero σ).fderiv]
    exact tdBranchSumDerivZero_isInvertible σ
  exact (diagonalCoordinates_localDiffeoAt 0).join (by rw [diagonalCoordinates_zero]; exact hsum_ld)

/-- Exact planar coordinates of `tdBranchSum σ (ζ, ω)` for real `ζ, ω ∈ [-1/3, 1/3]`. -/
def tdBranchX (u : ℝ) : ℝ := u / (1 + u ^ 2)

def tdBranchY (u : ℝ) : ℝ := 2 * u * (1 - u) / ((1 + u) * (1 + u ^ 2))

lemma tdBranchSum_real_coords (σ : Bool) {ζ om : ℝ} (hζ : |ζ| ≤ 1 / 3) (hom : |om| ≤ 1 / 3) :
    tdBranchSum σ ((ζ : ℂ), (om : ℂ)) =
      (toComplex 0 (tdBranchY om - tdBranchY ζ),
        toComplex (1 / 2 + tdBranchX ζ + tdBranchX om) 0) := by
  have h1z : 0 < 1 + ζ := by linarith [(abs_le.mp hζ).1]
  have h1w : 0 < 1 + om := by linarith [(abs_le.mp hom).1]
  have hb1 : ((1 - ζ) / (1 + ζ)) ^ 2 ≤ 4 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos h1z)]
    rcases abs_le.mp hζ with ⟨hlo, hhi⟩; nlinarith
  have hb2 : ((om - 1) / (om + 1)) ^ 2 ≤ 4 := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < om + 1))]
    rcases abs_le.mp hom with ⟨hlo, hhi⟩; nlinarith
  have hx1 : fsTeardropX ((1 - ζ) / (1 + ζ)) = 1 / 2 + tdBranchX ζ := by
    unfold fsTeardropX tdBranchX
    have hsq : ((1 - ζ) / (1 + ζ)) ^ 2 + 1 = 2 * (1 + ζ ^ 2) / (1 + ζ) ^ 2 := by
      field_simp [h1z.ne']; ring
    rw [hsq]; field_simp [h1z.ne', (show 1 + ζ ^ 2 ≠ 0 by positivity)]; ring
  have hy1 : fsTeardropY ((1 - ζ) / (1 + ζ)) = -tdBranchY ζ := by
    unfold fsTeardropY tdBranchY
    have hsq : ((1 - ζ) / (1 + ζ)) ^ 2 + 1 = 2 * (1 + ζ ^ 2) / (1 + ζ) ^ 2 := by
      field_simp [h1z.ne']; ring
    have hsub : ((1 - ζ) / (1 + ζ)) ^ 2 - 1 = -4 * ζ / (1 + ζ) ^ 2 := by
      field_simp [h1z.ne']; ring
    rw [hsq, hsub]; field_simp [h1z.ne', (show 1 + ζ ^ 2 ≠ 0 by positivity)]; ring
  have h1w' : om + 1 ≠ 0 := by linarith
  have hx2 : fsTeardropX ((om - 1) / (om + 1)) = 1 / 2 + tdBranchX om := by
    unfold fsTeardropX tdBranchX
    have hsq : ((om - 1) / (om + 1)) ^ 2 + 1 = 2 * (1 + om ^ 2) / (om + 1) ^ 2 := by
      field_simp [h1w']; ring
    rw [hsq]; field_simp [h1w', (show 1 + om ^ 2 ≠ 0 by positivity)]; ring
  have hy2 : fsTeardropY ((om - 1) / (om + 1)) = tdBranchY om := by
    unfold fsTeardropY tdBranchY
    have hsq : ((om - 1) / (om + 1)) ^ 2 + 1 = 2 * (1 + om ^ 2) / (om + 1) ^ 2 := by
      field_simp [h1w']; ring
    have hsub : ((om - 1) / (om + 1)) ^ 2 - 1 = -4 * om / (om + 1) ^ 2 := by
      field_simp [h1w']; ring
    rw [hsq, hsub]; field_simp [h1w', h1w.ne', (show 1 + om ^ 2 ≠ 0 by positivity)]; ring
  unfold tdBranchSum
  dsimp only
  rw [tdMobiusPos_real, tdMobiusNeg_real,
    fsTeardrop_eq_kinkCoreRaw σ hb1, fsTeardrop_eq_kinkCoreRaw σ hb2, hx1, hy1, hx2, hy2]
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      toComplex_re, toComplex_im] <;> ring

lemma tdBranchChart_real_coords (σ : Bool) {x y : ℝ} (hx : |x| ≤ 1 / 3) (hy : |y| ≤ 1 / 3) :
    let ζ := (x + y) / 2
    let om := (x - y) / 2
    tdBranchChart σ ((x : ℂ), (y : ℂ)) =
      (toComplex 0 (tdBranchY om - tdBranchY ζ),
        toComplex (1 / 2 + tdBranchX ζ + tdBranchX om) 0) := by
  intro ζ om
  have hζ : |ζ| ≤ 1 / 3 := abs_le.mpr ⟨by dsimp [ζ]; linarith [(abs_le.mp hx).1, (abs_le.mp hy).1],
    by dsimp [ζ]; linarith [(abs_le.mp hx).2, (abs_le.mp hy).2]⟩
  have hom : |om| ≤ 1 / 3 := abs_le.mpr ⟨by dsimp [om]; linarith [(abs_le.mp hx).1, (abs_le.mp hy).2],
    by dsimp [om]; linarith [(abs_le.mp hx).2, (abs_le.mp hy).1]⟩
  have hdiag : diagonalCoordinates ((x : ℂ), (y : ℂ)) = ((ζ : ℂ), (om : ℂ)) := by
    apply Prod.ext <;> simp [diagonalCoordinates, ζ, om]
  change tdBranchSum σ (diagonalCoordinates ((x : ℂ), (y : ℂ))) = _
  rw [hdiag]
  exact tdBranchSum_real_coords σ hζ hom

/-- Clearance for the `u = -1` slice of `tdResCyl t`: `Re z₂ ≤ 1/2` (strictly left of the teardrop!). -/
lemma tdBranchChart_neg_one_re_le_half (σ : Bool) {t s : ℝ} (ht : 0 < t)
    (hbound : |s| + t ≤ 1 / 3) :
    (tdBranchChart σ (tdResCyl t (-1, s))).2.re ≤ 1 / 2 := by
  have hx : |-tdSmoothAbs t s| ≤ 1 / 3 := by
    rw [abs_neg, abs_of_pos (tdSmoothAbs_pos ht s)]
    exact (tdSmoothAbs_le_add ht s).trans hbound
  have hy : |-s| ≤ 1 / 3 := by rw [abs_neg]; linarith [abs_nonneg s]
  have heq : tdResCyl t (-1, s) = (((-tdSmoothAbs t s : ℝ) : ℂ), ((-s : ℝ) : ℂ)) := by
    apply Prod.ext <;> simp [tdResCyl, Complex.real_smul]
  rw [heq, tdBranchChart_real_coords σ hx hy, toComplex_re]
  have hζ_le : (-tdSmoothAbs t s + -s) / 2 ≤ 0 := by
    linarith [tdSmoothAbs_ge_abs t s, (abs_le.mp (le_refl |s|)).1]
  have hω_le : (-tdSmoothAbs t s - -s) / 2 ≤ 0 := by
    linarith [tdSmoothAbs_ge_abs t s, (abs_le.mp (le_refl |s|)).2]
  have h1 : tdBranchX ((-tdSmoothAbs t s + -s) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hζ_le (by positivity)
  have h2 : tdBranchX ((-tdSmoothAbs t s - -s) / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hω_le (by positivity)
  linarith

/-- Clearance for real points of `tdCapParam t`: `Im z₁ = 0` and `Re z₂ ≤ Re (tdBranchChart σ (t, 0)).2`
with equality ONLY at `x = 1`! -/
lemma tdBranchChart_capParam_real_le (σ : Bool) {t x : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 3)
    (hx : |x| ≤ 1) :
    (tdBranchChart σ (tdCapParam t (x : ℂ))).1 = 0 ∧
    (tdBranchChart σ (tdCapParam t (x : ℂ))).2.re ≤ (tdBranchChart σ (tdResCyl t (1, 0))).2.re ∧
    (x < 1 → (tdBranchChart σ (tdCapParam t (x : ℂ))).2.re < (tdBranchChart σ (tdResCyl t (1, 0))).2.re) := by
  have htx : |t * x| ≤ 1 / 3 := by
    rw [abs_mul, abs_of_pos ht]; nlinarith
  have ht0 : |t| ≤ 1 / 3 := by rw [abs_of_pos ht]; exact ht2
  have hcap : tdCapParam t (x : ℂ) = (((t * x : ℝ) : ℂ), ((0 : ℝ) : ℂ)) := by
    apply Prod.ext <;> simp [tdCapParam, Complex.real_smul]
  have hcyl : tdResCyl t (1, 0) = (((t : ℝ) : ℂ), ((0 : ℝ) : ℂ)) := by
    apply Prod.ext <;> simp [tdResCyl, tdSmoothAbs_zero ht, Complex.real_smul]
  rw [hcap, hcyl, tdBranchChart_real_coords σ htx (by simp), tdBranchChart_real_coords σ ht0 (by simp)]
  simp only [add_zero, sub_zero, sub_self, toComplex_zero, Complex.ofReal_re]
  have hmono : ∀ a b : ℝ, -1 / 3 ≤ a → b ≤ 1 / 3 → a ≤ b → tdBranchX a ≤ tdBranchX b := by
    intro a b ha hb hab
    unfold tdBranchX
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ (b - a) * (1 - a * b) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have hstrict : ∀ a b : ℝ, -1 / 3 ≤ a → b ≤ 1 / 3 → a < b → tdBranchX a < tdBranchX b := by
    intro a b ha hb hab
    unfold tdBranchX
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 < (b - a) * (1 - a * b) := mul_pos (by linarith) (by nlinarith)
    nlinarith
  have htx_lo : -1 / 3 ≤ t * x / 2 := by linarith [(abs_le.mp htx).1]
  have ht_hi : t / 2 ≤ 1 / 3 := by linarith
  have hle : t * x / 2 ≤ t / 2 := by nlinarith [(abs_le.mp hx).2]
  refine ⟨rfl, ?_, fun hxlt => ?_⟩
  · have h := hmono _ _ htx_lo ht_hi hle; linarith
  · have h := hstrict _ _ htx_lo ht_hi (by nlinarith); linarith

lemma hasDerivAt_tdBranchX (u : ℝ) :
    HasDerivAt tdBranchX ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) u := by
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
  refine ((hasDerivAt_id u).div h1 hden).congr_deriv ?_
  change (1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2 = (1 - u ^ 2) / (1 + u ^ 2) ^ 2
  ring

lemma hasDerivAt_tdBranchY {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt tdBranchY
      (2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2)) u := by
  have hd2 : 1 + u ^ 2 ≠ 0 := by positivity
  have hden : (1 + u) * (1 + u ^ 2) ≠ 0 := mul_ne_zero hu hd2
  have hnum : HasDerivAt (fun v : ℝ => 2 * v * (1 - v)) (2 - 4 * u) u := by
    have h1 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    exact (h1.mul h2).congr_deriv (by ring)
  have hbot : HasDerivAt (fun v : ℝ => (1 + v) * (1 + v ^ 2)) (1 + 2 * u + 3 * u ^ 2) u := by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 u := by simpa using (hasDerivAt_id u).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
    exact (h1.mul h2).congr_deriv (by ring)
  exact (hnum.div hbot hden).congr_deriv (by field_simp [hu, hd2]; ring)

lemma tdBranchY_deriv_ge_one {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 50) :
    1 ≤ 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2) := by
  rw [one_le_div (by positivity)]
  have h1 : u ^ 2 ≤ 1 / 2500 := by nlinarith
  have h2 : u ^ 3 ≤ 1 / 50 := by nlinarith
  have h3 : u ^ 4 ≤ 1 / 2500 := by nlinarith
  have h4 : u ^ 5 ≤ 1 / 50 := by nlinarith
  have h5 : u ^ 6 ≤ 1 / 2500 := by nlinarith
  nlinarith

lemma tdBranchX_deriv_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 50) :
    0 ≤ (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ∧ (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ≤ 1 := by
  refine ⟨div_nonneg (by nlinarith) (by positivity), (div_le_one (by positivity)).mpr (by nlinarith)⟩

/-- Planar coordinates of the rounded neck curve `s ↦ tdBranchChart σ (tdResCyl t (1, s))`. -/
def tdNeckX (t s : ℝ) : ℝ :=
  1 / 2 + tdBranchX ((tdSmoothAbs t s + s) / 2) + tdBranchX ((tdSmoothAbs t s - s) / 2)

def tdNeckY (t s : ℝ) : ℝ :=
  tdBranchY ((tdSmoothAbs t s - s) / 2) - tdBranchY ((tdSmoothAbs t s + s) / 2)

lemma tdBranchChart_neck_eq (σ : Bool) {t s : ℝ} (ht : 0 < t) (hbound : |s| + t ≤ 1 / 3) :
    tdBranchChart σ (tdResCyl t (1, s)) = (toComplex 0 (tdNeckY t s), toComplex (tdNeckX t s) 0) := by
  have hx : |tdSmoothAbs t s| ≤ 1 / 3 := by
    rw [abs_of_pos (tdSmoothAbs_pos ht s)]; exact (tdSmoothAbs_le_add ht s).trans hbound
  have hy : |s| ≤ 1 / 3 := by linarith
  have heq : tdResCyl t (1, s) = (((tdSmoothAbs t s : ℝ) : ℂ), ((s : ℝ) : ℂ)) := by
    apply Prod.ext <;> simp [tdResCyl, Complex.real_smul]
  rw [heq, tdBranchChart_real_coords σ hx hy]
  rfl

/-- **Rounded-Neck Star-Shapedness Around `(3/4, 0)`**:
For `0 < t` and `|s| + t ≤ 1/50`, the rounded neck `(tdNeckX t s, tdNeckY t s)` satisfies:
- `tdNeckX t s - 3/4 ≤ -1/5 < 0`,
- `deriv (tdNeckY t) s ≤ -1 < 0`,
- `(tdNeckX t s - 3/4) * deriv (tdNeckY t) s - tdNeckY t s * deriv (tdNeckX t) s ≥ 3/25 > 0`,
- and `tdBranchChart σ (tdResCyl t (1, s))` lies strictly inside `fsKinkTeardropInt` whenever `|s| < tdCutFactor * t`
  and `tdSmoothAbs t s > |s|` (and on `fsKinkTeardropInt` closure for all `s`). -/
theorem tdNeck_starShaped_pos {t s : ℝ} (ht : 0 < t) (hbound : |s| + t ≤ 1 / 50) :
    tdNeckX t s - 3 / 4 ≤ -(1 / 5 : ℝ) ∧
    deriv (tdNeckY t) s ≤ -1 ∧
    (3 / 25 : ℝ) ≤ (tdNeckX t s - 3 / 4) * deriv (tdNeckY t) s -
      tdNeckY t s * deriv (tdNeckX t) s := by
  set ρ := tdSmoothAbs t s
  set ρ' := deriv (tdSmoothAbs t) s
  set ζ := (ρ + s) / 2
  set om := (ρ - s) / 2
  set ζ' := (ρ' + 1) / 2
  set om' := (ρ' - 1) / 2
  have hρ_ge : |s| ≤ ρ := tdSmoothAbs_ge_abs t s
  have hρ_le : ρ ≤ |s| + t := tdSmoothAbs_le_add ht s
  have hρ'_abs : |ρ'| ≤ 1 := tdSmoothAbs_deriv_abs_le_one ht s
  have hζ0 : 0 ≤ ζ := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).1]
  have hom0 : 0 ≤ om := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).2]
  have hζ_le : ζ ≤ 1 / 50 := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).2]
  have hom_le : om ≤ 1 / 50 := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).1]
  have hζ'0 : 0 ≤ ζ' := by dsimp [ζ']; linarith [(abs_le.mp hρ'_abs).1]
  have hom'0 : om' ≤ 0 := by dsimp [om']; linarith [(abs_le.mp hρ'_abs).2]
  have hρd : HasDerivAt (tdSmoothAbs t) ρ' s := by
    dsimp [ρ']
    have h := hasDerivAt_tdSmoothAbs ht s
    rw [h.deriv]; exact h
  have hζd : HasDerivAt (fun u => (tdSmoothAbs t u + u) / 2) ζ' s :=
    (hρd.add (hasDerivAt_id s)).div_const 2
  have homd : HasDerivAt (fun u => (tdSmoothAbs t u - u) / 2) om' s :=
    (hρd.sub (hasDerivAt_id s)).div_const 2
  have hXd : HasDerivAt (tdNeckX t)
      (((1 - ζ ^ 2) / (1 + ζ ^ 2) ^ 2) * ζ' + ((1 - om ^ 2) / (1 + om ^ 2) ^ 2) * om') s := by
    have h1 := (hasDerivAt_tdBranchX ζ).comp s hζd
    have h2 := (hasDerivAt_tdBranchX om).comp s homd
    exact ((h1.const_add (1 / 2 : ℝ)).add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have hYd : HasDerivAt (tdNeckY t)
      ((2 * (1 - 2 * om - 2 * om ^ 2 - 2 * om ^ 3 + om ^ 4) / ((1 + om) ^ 2 * (1 + om ^ 2) ^ 2)) * om' -
       (2 * (1 - 2 * ζ - 2 * ζ ^ 2 - 2 * ζ ^ 3 + ζ ^ 4) / ((1 + ζ) ^ 2 * (1 + ζ ^ 2) ^ 2)) * ζ') s := by
    have h1 := (hasDerivAt_tdBranchY (by linarith : 1 + om ≠ 0)).comp s homd
    have h2 := (hasDerivAt_tdBranchY (by linarith : 1 + ζ ≠ 0)).comp s hζd
    exact h1.sub h2
  have hx_bound : tdNeckX t s - 3 / 4 ≤ -(1 / 5 : ℝ) := by
    have h1 : tdBranchX ζ ≤ ζ := by
      unfold tdBranchX; exact div_le_self hζ0 (by nlinarith)
    have h2 : tdBranchX om ≤ om := by
      unfold tdBranchX; exact div_le_self hom0 (by nlinarith)
    change 1 / 2 + tdBranchX ζ + tdBranchX om - 3 / 4 ≤ -(1 / 5 : ℝ)
    linarith
  have hy'_le : deriv (tdNeckY t) s ≤ -1 := by
    rw [hYd.deriv]
    have hgom := tdBranchY_deriv_ge_one hom0 hom_le
    have hgζ := tdBranchY_deriv_ge_one hζ0 hζ_le
    have h1 : (2 * (1 - 2 * om - 2 * om ^ 2 - 2 * om ^ 3 + om ^ 4) / ((1 + om) ^ 2 * (1 + om ^ 2) ^ 2)) * om' ≤ 1 * om' :=
      mul_le_mul_of_nonpos_right hgom hom'0
    have h2 : 1 * ζ' ≤ (2 * (1 - 2 * ζ - 2 * ζ ^ 2 - 2 * ζ ^ 3 + ζ ^ 4) / ((1 + ζ) ^ 2 * (1 + ζ ^ 2) ^ 2)) * ζ' :=
      mul_le_mul_of_nonneg_right hgζ hζ'0
    have hdiff : om' - ζ' = -1 := by dsimp [om', ζ']; ring
    linarith
  have hx'_abs : |deriv (tdNeckX t) s| ≤ 1 := by
    rw [hXd.deriv]
    have h1 := tdBranchX_deriv_bounds hζ0 hζ_le
    have h2 := tdBranchX_deriv_bounds hom0 hom_le
    have hζ'_le : ζ' ≤ 1 := by dsimp [ζ']; linarith [(abs_le.mp hρ'_abs).2]
    have hom'_ge : -1 ≤ om' := by dsimp [om']; linarith [(abs_le.mp hρ'_abs).1]
    have hsum : ζ' - om' = 1 := by dsimp [ζ', om']; ring
    rw [abs_le]
    constructor <;> nlinarith
  have hy_abs : |tdNeckY t s| ≤ 2 / 25 := by
    have hby : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 50 → 0 ≤ tdBranchY u ∧ tdBranchY u ≤ 2 * u := by
      intro u hu0 hu
      unfold tdBranchY
      refine ⟨div_nonneg (by nlinarith) (by positivity), ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hden : 1 ≤ (1 + u) * (1 + u ^ 2) := by nlinarith
      nlinarith
    have h1 := hby ζ hζ0 hζ_le
    have h2 := hby om hom0 hom_le
    change |tdBranchY om - tdBranchY ζ| ≤ 2 / 25
    rw [abs_le]; constructor <;> linarith
  refine ⟨hx_bound, hy'_le, ?_⟩
  have hprod1 : (1 / 5 : ℝ) ≤ (tdNeckX t s - 3 / 4) * deriv (tdNeckY t) s := by nlinarith
  have hprod2 : |tdNeckY t s * deriv (tdNeckX t) s| ≤ 2 / 25 := by
    rw [abs_mul]; nlinarith [abs_nonneg (tdNeckY t s), abs_nonneg (deriv (tdNeckX t) s)]
  linarith [(abs_le.mp hprod2).2]

/-- Exact sign of `tdNeckY t s`: `< 0` for `s > 0`, `= 0` for `s = 0`, `> 0` for `s < 0`! -/
lemma tdNeckY_sign {t s : ℝ} (ht : 0 < t) (hbound : |s| + t ≤ 1 / 50) :
    (0 < s → tdNeckY t s < 0) ∧ (s = 0 → tdNeckY t s = 0) ∧ (s < 0 → 0 < tdNeckY t s) := by
  have hY0 : tdNeckY t 0 = 0 := by simp [tdNeckY]
  have hmono : ∀ a b : ℝ, -(1 / 50 - t) ≤ a → b ≤ 1 / 50 - t → a < b → tdNeckY t b < tdNeckY t a := by
    intro a b ha hb hab
    have hcd : ContinuousOn (tdNeckY t) (Icc a b) := by
      refine ContinuousOn.sub ?_ ?_
      · intro u hu
        have hom0 : 0 ≤ (tdSmoothAbs t u - u) / 2 := by
          linarith [tdSmoothAbs_ge_abs t u, (abs_le.mp (le_refl |u|)).2]
        have h1 : ContinuousAt tdBranchY ((tdSmoothAbs t u - u) / 2) :=
          (hasDerivAt_tdBranchY (by linarith : 1 + (tdSmoothAbs t u - u) / 2 ≠ 0)).continuousAt
        have h2 : ContinuousAt (fun v => (tdSmoothAbs t v - v) / 2) u :=
          (((contDiff_tdSmoothAbs ht).continuous.sub continuous_id).div_const 2).continuousAt
        exact (ContinuousAt.comp (f := fun v => (tdSmoothAbs t v - v) / 2) h1 h2).continuousWithinAt
      · intro u hu
        have hζ0 : 0 ≤ (tdSmoothAbs t u + u) / 2 := by
          linarith [tdSmoothAbs_ge_abs t u, (abs_le.mp (le_refl |u|)).1]
        have h1 : ContinuousAt tdBranchY ((tdSmoothAbs t u + u) / 2) :=
          (hasDerivAt_tdBranchY (by linarith : 1 + (tdSmoothAbs t u + u) / 2 ≠ 0)).continuousAt
        have h2 : ContinuousAt (fun v => (tdSmoothAbs t v + v) / 2) u :=
          (((contDiff_tdSmoothAbs ht).continuous.add continuous_id).div_const 2).continuousAt
        exact (ContinuousAt.comp (f := fun v => (tdSmoothAbs t v + v) / 2) h1 h2).continuousWithinAt
    have hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (tdNeckY t) u := by
      intro u hu
      have hom0 : 0 ≤ (tdSmoothAbs t u - u) / 2 := by
        linarith [tdSmoothAbs_ge_abs t u, (abs_le.mp (le_refl |u|)).2]
      have hζ0 : 0 ≤ (tdSmoothAbs t u + u) / 2 := by
        linarith [tdSmoothAbs_ge_abs t u, (abs_le.mp (le_refl |u|)).1]
      have h1 := (hasDerivAt_tdBranchY (by linarith : 1 + (tdSmoothAbs t u - u) / 2 ≠ 0)).comp u
        (((hasDerivAt_tdSmoothAbs ht u).sub (hasDerivAt_id u)).div_const 2)
      have h2 := (hasDerivAt_tdBranchY (by linarith : 1 + (tdSmoothAbs t u + u) / 2 ≠ 0)).comp u
        (((hasDerivAt_tdSmoothAbs ht u).add (hasDerivAt_id u)).div_const 2)
      exact (h1.sub h2).differentiableAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (tdNeckY t) hab hcd (fun u hu => (hdiff u hu).differentiableWithinAt)
    have hc' : |c| + t ≤ 1 / 50 := by
      have habs : |c| ≤ 1 / 50 - t := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
      linarith
    have hneg : deriv (tdNeckY t) c ≤ -1 := (tdNeck_starShaped_pos ht hc').2.1
    rw [hmv, div_le_iff₀ (sub_pos.mpr hab)] at hneg
    linarith
  have hs_lo : -(1 / 50 - t) ≤ s := by linarith [(abs_le.mp (by linarith : |s| ≤ 1 / 50 - t)).1]
  have hs_hi : s ≤ 1 / 50 - t := by linarith [(abs_le.mp (by linarith : |s| ≤ 1 / 50 - t)).2]
  have h0_lo : -(1 / 50 - t) ≤ 0 := by linarith [abs_nonneg s]
  have h0_hi : (0 : ℝ) ≤ 1 / 50 - t := by linarith [abs_nonneg s]
  exact ⟨fun hs => by rw [← hY0]; exact hmono 0 s h0_lo hs_hi hs,
    fun hs => hs ▸ hY0,
    fun hs => by rw [← hY0]; exact hmono s 0 hs_lo h0_hi hs⟩

/-- **Exact Orthogonal-Plane Surface-Tangent Derivative along the Rounded Neck (`u = 1`)**:
At every `s` with `|s| + t ≤ 1/50`, the `θ`-derivative of `tdBranchChart σ (tdResCyl t (circleParam θ, s))`
at `θ = 0` lies strictly in `fsKinkNormalPlane` (`Im z₁ = 0 ∧ Re z₂ = 0`) with strictly positive
`Re z₁` component `2π * (2ζ/(1+ζ)² + 2om/(1+om)²) > 0`! -/
theorem tdNeck_theta_deriv_normalPlane (σ : Bool) {t s : ℝ} (ht : 0 < t) (hbound : |s| + t ≤ 1 / 50) :
    let ζ := (tdSmoothAbs t s + s) / 2
    let om := (tdSmoothAbs t s - s) / 2
    let sgn : ℝ := if σ then 1 else -1
    let v₁ : ℝ := 2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2 + 2 * om / (1 + om) ^ 2)
    let v₂ : ℝ := 2 * Real.pi * sgn *
      (ζ * (1 - ζ) / ((1 + ζ) * (1 + ζ ^ 2)) - om * (1 - om) / ((1 + om) * (1 + om ^ 2)))
    0 < v₁ ∧
    HasDerivAt (fun θ : ℝ => tdBranchChart σ (tdResCyl t (circleParam θ, s)))
      (toComplex v₁ 0, toComplex 0 v₂) 0 := by
  intro ζ om sgn v₁ v₂
  set ρ := tdSmoothAbs t s
  have hρ_pos : 0 < ρ := tdSmoothAbs_pos ht s
  have hρ_ge : |s| ≤ ρ := tdSmoothAbs_ge_abs t s
  have hρ_le : ρ ≤ |s| + t := tdSmoothAbs_le_add ht s
  have hζ0 : 0 ≤ ζ := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).1]
  have hom0 : 0 ≤ om := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).2]
  have hζ_le : ζ ≤ 1 / 50 := by dsimp [ζ]; linarith [(abs_le.mp (le_refl |s|)).2]
  have hom_le : om ≤ 1 / 50 := by dsimp [om]; linarith [(abs_le.mp (le_refl |s|)).1]
  have h1z : 0 < 1 + ζ := by linarith
  have h1w : 0 < 1 + om := by linarith
  have hv₁_pos : 0 < v₁ := by
    dsimp only [v₁]
    have hsum : 0 < 2 * ζ / (1 + ζ) ^ 2 + 2 * om / (1 + om) ^ 2 := by
      have h1 : 0 ≤ 2 * ζ / (1 + ζ) ^ 2 := by positivity
      have h2 : 0 ≤ 2 * om / (1 + om) ^ 2 := by positivity
      have h3 : 0 < ζ + om := by dsimp [ζ, om]; linarith
      rcases lt_or_eq_of_le hζ0 with h | h
      · exact add_pos_of_pos_of_nonneg (by positivity) h2
      · have hw_pos : 0 < om := by linarith
        exact add_pos_of_nonneg_of_pos h1 (by positivity)
    exact mul_pos (by positivity) hsum
  refine ⟨hv₁_pos, ?_⟩
  have hcp : HasDerivAt (fun θ : ℝ => (circleParam θ).val) (toComplex 0 (2 * Real.pi)) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) 0 := by
      have hd : HasDerivAt (fun θ : ℝ => 2 * Real.pi * θ) (2 * Real.pi) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
      exact (hd.ofReal_comp).mul_const Complex.I
    have h2 : HasDerivAt (fun θ : ℝ => Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I))
        (Complex.exp 0 * (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) 0 := by
      simpa using h1.cexp
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_) |>.congr_deriv ?_
    · rw [circleParam_val]
    · rw [Complex.exp_zero, one_mul]
      apply Complex.ext <;> simp [toComplex_re, toComplex_im]
  have hζ_θ : HasDerivAt (fun θ : ℝ => (tdSmoothAbs t s • (circleParam θ).val + s • (circleParam θ).val) / 2)
      (toComplex 0 (2 * Real.pi * ζ)) 0 := by
    have h := ((hcp.const_smul ρ).add (hcp.const_smul s)).div_const (2 : ℂ)
    refine h.congr_deriv ?_
    apply Complex.ext <;> (simp [Complex.real_smul, toComplex_re, toComplex_im, ζ, ρ]; try ring)
  have hom_θ : HasDerivAt (fun θ : ℝ => (tdSmoothAbs t s • (circleParam θ).val - s • (circleParam θ).val) / 2)
      (toComplex 0 (2 * Real.pi * om)) 0 := by
    have h := ((hcp.const_smul ρ).sub (hcp.const_smul s)).div_const (2 : ℂ)
    refine h.congr_deriv ?_
    apply Complex.ext <;> (simp [Complex.real_smul, toComplex_re, toComplex_im, om, ρ]; try ring)
  have hmp : HasDerivAt (fun θ : ℝ => tdMobiusPos ((tdSmoothAbs t s • (circleParam θ).val + s • (circleParam θ).val) / 2))
      (toComplex (2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2)) 0) 0 := by
    have hz0 : (tdSmoothAbs t s • (circleParam 0).val + s • (circleParam 0).val) / 2 = (ζ : ℂ) := by
      simp [circleParam_zero, Complex.real_smul, ζ]
    have h1zc : (1 : ℂ) + (ζ : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hd_num : HasDerivAt (fun θ : ℝ => (1 : ℂ) - (tdSmoothAbs t s • (circleParam θ).val + s • (circleParam θ).val) / 2)
        (-toComplex 0 (2 * Real.pi * ζ)) 0 := by simpa using hζ_θ.const_sub (1 : ℂ)
    have hd_den : HasDerivAt (fun θ : ℝ => (1 : ℂ) + (tdSmoothAbs t s • (circleParam θ).val + s • (circleParam θ).val) / 2)
        (toComplex 0 (2 * Real.pi * ζ)) 0 := by simpa using hζ_θ.const_add (1 : ℂ)
    have hdiv := (hd_num.const_mul Complex.I).div hd_den (by rw [hz0]; exact h1zc)
    refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun θ => rfl) |>.congr_deriv ?_
    rw [hz0]
    have hnum_eq : Complex.I * -toComplex 0 (2 * Real.pi * ζ) * (1 + (ζ : ℂ)) -
        Complex.I * (1 - (ζ : ℂ)) * toComplex 0 (2 * Real.pi * ζ) =
        ((2 * Real.pi * (2 * ζ) : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
          Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im] <;> ring
    have hden_eq : ((1 : ℂ) + (ζ : ℂ)) ^ 2 = (((1 + ζ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hnum_eq, hden_eq, ← Complex.ofReal_div]
    apply Complex.ext <;>
      (simp only [Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im]; try ring)
  have hmn : HasDerivAt (fun θ : ℝ => tdMobiusNeg ((tdSmoothAbs t s • (circleParam θ).val - s • (circleParam θ).val) / 2))
      (toComplex (2 * Real.pi * (2 * om / (1 + om) ^ 2)) 0) 0 := by
    have hw0 : (tdSmoothAbs t s • (circleParam 0).val - s • (circleParam 0).val) / 2 = (om : ℂ) := by
      simp [circleParam_zero, Complex.real_smul, om]
    have h1wc : (om : ℂ) + (1 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hconj : HasDerivAt (fun θ : ℝ => starRingEnd ℂ ((tdSmoothAbs t s • (circleParam θ).val - s • (circleParam θ).val) / 2))
        (starRingEnd ℂ (toComplex 0 (2 * Real.pi * om))) 0 :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hom_θ
    have hd_num : HasDerivAt (fun θ : ℝ => starRingEnd ℂ ((tdSmoothAbs t s • (circleParam θ).val - s • (circleParam θ).val) / 2) - 1)
        (starRingEnd ℂ (toComplex 0 (2 * Real.pi * om))) 0 := hconj.sub_const 1
    have hd_den : HasDerivAt (fun θ : ℝ => starRingEnd ℂ ((tdSmoothAbs t s • (circleParam θ).val - s • (circleParam θ).val) / 2) + 1)
        (starRingEnd ℂ (toComplex 0 (2 * Real.pi * om))) 0 := hconj.add_const 1
    have hdiv := (hd_num.const_mul Complex.I).div hd_den (by rw [hw0, Complex.conj_ofReal]; exact h1wc)
    refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun θ => rfl) |>.congr_deriv ?_
    rw [hw0, Complex.conj_ofReal]
    have hnum_eq : Complex.I * starRingEnd ℂ (toComplex 0 (2 * Real.pi * om)) * ((om : ℂ) + 1) -
        Complex.I * ((om : ℂ) - 1) * starRingEnd ℂ (toComplex 0 (2 * Real.pi * om)) =
        ((2 * Real.pi * (2 * om) : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
          Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im] <;> ring
    have hden_eq : ((om : ℂ) + (1 : ℂ)) ^ 2 = (((1 + om) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hnum_eq, hden_eq, ← Complex.ofReal_div]
    apply Complex.ext <;>
      (simp only [Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im]; try ring)
  set b₁ : ℝ := (1 - ζ) / (1 + ζ)
  set b₂ : ℝ := (om - 1) / (om + 1)
  have hb1_lt : b₁ ^ 2 < 4 := by
    dsimp [b₁]; rw [div_pow, div_lt_iff₀ (sq_pos_of_pos h1z)]; nlinarith
  have hb2_lt : b₂ ^ 2 < 4 := by
    dsimp [b₂]; rw [div_pow, div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < om + 1))]; nlinarith
  have hmp0 : tdMobiusPos ((tdSmoothAbs t s • (circleParam 0).val + s • (circleParam 0).val) / 2) = toComplex 0 b₁ := by
    have hz0 : (tdSmoothAbs t s • (circleParam 0).val + s • (circleParam 0).val) / 2 = (ζ : ℂ) := by
      simp [circleParam_zero, Complex.real_smul, ζ]
    rw [hz0, tdMobiusPos_real]
  have hmn0 : tdMobiusNeg ((tdSmoothAbs t s • (circleParam 0).val - s • (circleParam 0).val) / 2) = toComplex 0 b₂ := by
    have hw0 : (tdSmoothAbs t s • (circleParam 0).val - s • (circleParam 0).val) / 2 = (om : ℂ) := by
      simp [circleParam_zero, Complex.real_smul, om]
    rw [hw0, tdMobiusNeg_real]
  have hk_a : ∀ b : ℝ, b ^ 2 < 4 →
      fderiv ℝ (OAIBridge.kinkCoreRaw σ) (toComplex 0 b) 1 =
        ((1 : ℂ), toComplex 0 (sgn * b / (b ^ 2 + 1))) := by
    intro b hb
    have hline : HasDerivAt (fun a : ℝ => toComplex a b) (1 : ℂ) 0 := by
      have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 b))
      refine h.congr_deriv ?_; apply Complex.ext <;> simp
    have hf := ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp) (toComplex 0 b)).hasFDerivAt
    have hcomp := hf.comp_hasDerivAt 0 hline
    exact hcomp.unique (fs_kinkCoreRaw_a_deriv_on_teardrop σ hb)
  have hkc1 : HasDerivAt (fun θ : ℝ => OAIBridge.kinkCoreRaw σ
      (tdMobiusPos ((tdSmoothAbs t s • (circleParam θ).val + s • (circleParam θ).val) / 2)))
      ((2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2)) •
        ((1 : ℂ), toComplex 0 (sgn * b₁ / (b₁ ^ 2 + 1)))) 0 := by
    have hf := ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp) (toComplex 0 b₁)).hasFDerivAt
    have hcomp := (hmp0 ▸ hf).comp_hasDerivAt 0 hmp
    refine hcomp.congr_deriv ?_
    rw [hmp0, show toComplex (2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2)) 0 =
        (2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2)) • (1 : ℂ) by apply Complex.ext <;> simp,
      map_smul, hk_a b₁ hb1_lt]
  have hkc2 : HasDerivAt (fun θ : ℝ => OAIBridge.kinkCoreRaw σ
      (tdMobiusNeg ((tdSmoothAbs t s • (circleParam θ).val - s • (circleParam θ).val) / 2)))
      ((2 * Real.pi * (2 * om / (1 + om) ^ 2)) •
        ((1 : ℂ), toComplex 0 (sgn * b₂ / (b₂ ^ 2 + 1)))) 0 := by
    have hf := ((OAIBridge.contDiff_kinkCoreRaw σ).differentiable (by simp) (toComplex 0 b₂)).hasFDerivAt
    have hcomp := (hmn0 ▸ hf).comp_hasDerivAt 0 hmn
    refine hcomp.congr_deriv ?_
    rw [hmn0, show toComplex (2 * Real.pi * (2 * om / (1 + om) ^ 2)) 0 =
        (2 * Real.pi * (2 * om / (1 + om) ^ 2)) • (1 : ℂ) by apply Complex.ext <;> simp,
      map_smul, hk_a b₂ hb2_lt]
  have htot : HasDerivAt (fun θ : ℝ => tdBranchChart σ (tdResCyl t (circleParam θ, s)))
      (((2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2)) • (1 : ℂ) +
        (2 * Real.pi * (2 * om / (1 + om) ^ 2)) • (1 : ℂ)),
       ((2 * Real.pi * (2 * ζ / (1 + ζ) ^ 2)) • toComplex 0 (sgn * b₁ / (b₁ ^ 2 + 1)) +
        (2 * Real.pi * (2 * om / (1 + om) ^ 2)) • toComplex 0 (sgn * b₂ / (b₂ ^ 2 + 1)))) 0 := by
    have hf1 := ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hkc1).add
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hkc2)
    have hf2 := (((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hkc1).add
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hkc2)).sub_const (1 / 2 : ℂ)
    exact hf1.prodMk hf2
  refine htot.congr_deriv ?_
  have hb1_id : b₁ / (b₁ ^ 2 + 1) = (1 - ζ ^ 2) / (2 * (1 + ζ ^ 2)) := by
    dsimp only [b₁]
    have hsq : ((1 - ζ) / (1 + ζ)) ^ 2 + 1 = 2 * (1 + ζ ^ 2) / (1 + ζ) ^ 2 := by
      field_simp [h1z.ne']; ring
    rw [hsq]; field_simp [h1z.ne', (show 1 + ζ ^ 2 ≠ 0 by positivity)]; ring
  have h1w' : om + 1 ≠ 0 := by linarith
  have hb2_id : b₂ / (b₂ ^ 2 + 1) = -(1 - om ^ 2) / (2 * (1 + om ^ 2)) := by
    dsimp only [b₂]
    have hsq : ((om - 1) / (om + 1)) ^ 2 + 1 = 2 * (1 + om ^ 2) / (om + 1) ^ 2 := by
      field_simp [h1w']; ring
    rw [hsq]; field_simp [h1w', (show 1 + om ^ 2 ≠ 0 by positivity)]; ring
  apply Prod.ext <;> apply Complex.ext
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, toComplex_re, v₁]; ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, toComplex_im]; ring
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, toComplex_re, toComplex_im]; ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, add_zero, v₂]
    rw [mul_div_assoc sgn, hb1_id, mul_div_assoc sgn, hb2_id]
    field_simp [h1z.ne', h1w.ne', (show 1 + ζ ^ 2 ≠ 0 by positivity), (show 1 + om ^ 2 ≠ 0 by positivity)]
    ring

end SymmetricBranchChart

#print axioms tdSmoothAbs_deriv_abs_le_one
#print axioms tdNeck_starShaped_pos
#print axioms tdNeck_theta_deriv_normalPlane
#print axioms localDiffeoAt_tdBranchChart_zero

end Poincare4DModern.Core
