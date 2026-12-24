import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06B1_VertCorridorKeepClosedEngine4D
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module S31C_02C1: Parallel-Torus `b_B` Wall Necessity, `C^∞` Strip-Clearing Flow & Good-Arc Path
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_02C1_ParTorusClearAndFlow4D`)

Provides the complete 100% `v6StepDKbB`-free Stage-1 `.parallelTorus` wall-clearing toolkit:

1. **`s31cParTorusStripG` & `s31cParTorusBadThetaCl`**:
   - `s31cParTorusStripG y := -(stripDeriv y)⁻¹` with exact derivative Euler identity
     `y * g'(y) - g(y) = (1 - 4 * y^4 * deriv smoothTransition (4*y^2 - 1)) / (-g(y))`.
   - `s31c_stage1_parTorus_hit_bB_necessity`: builds directly on compiled `R2B_05B2` + `R2B_05B3A`
     to prove that on a uniform `(1 + 2 * ε₀)`-collar of ANY `.parallelTorus` Stage-1 chart
     `(S1.t l).torusMap j`, hitting `v6StepDKbB Qv` forces BOTH
     `θ ∈ s31cParTorusBadThetaCl` (strictly outside `{‖θ - e₀‖ ≤ 7/16}` by a uniform margin
     `2 * η_ang > 0`) AND `v 0 = s31cParTorusStripG (v 1)`.
2. **2D `CompactVectorField` Strip-Clearing Flow (`s31c_exists_strip_flow_2d`)**:
   - In `(u, y) = (x - g(y), y)` coordinates, flows along
     `W(u, y) = ψ_cut(u, y) • (u, (1 - smoothTransition (4 * (u + g(y)))) * y)`.
   - Exact 3-case calculus proof that `d/dt (x^2 + y^2) > 0` everywhere on `{u > 0 ∧ x^2 + y^2 ≥ 1}`
     (using ONLY `deriv smoothTransition ≥ 0` and `smoothTransition (1/2) = 1/2`).
   - Elementary zero-exponential exit at `T = 4 / δ₀`: pushes ALL of `{u ≥ δ₀ ∧ ‖v‖ ≤ 1}` strictly
     outside `ClosedD2`, fixes `{u ≤ δ₀ / 2} ∪ {‖v‖ ≥ 1 + ε}` pointwise, and preserves `{u ≥ δ₀}`
     and `{‖v‖ < 1 + ε}` for all `t ≥ 0`!
3. **4D Ambient Flow Pushout (`s31c_parTorus_badTheta_flow_pushout_4d`)**:
   - Gates the 2D flow time by `t = (4 / δ₀) * χ_flow(θ)` supported strictly inside
     `{Q > (7 / 16)^2} × {‖v‖ < 1 + ε}`, pushing any `v6StepDKbB`-free map `f₀` on `parabLens2D`
     cleanly off `T '' (s31cParTorusBadThetaMid × S¹ × ClosedD2)` while staying 100% disjoint from
     `K_avoid ∪ v6StepDKbB Qv` and fixing `parabLensBdry2D`!
4. **Wall-Avoiding Path to Seam (`s31c_parTorus_good_path_to_seam`)**:
   - For ANY `(θ₀, φ₀) ∈ torusPunctured2D` with `θ₀ ∉ s31cParTorusBadThetaCl`, constructs an
     explicit continuous path `γ : C(unitInterval, BoundaryS1 × BoundaryS1)` to
     `torusPuncturedBdry` staying inside `torusPunctured2D` with `(γ s).1 ∉ s31cParTorusBadThetaCl`
     for all `s : unitInterval`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace unitInterval Classical NNReal
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

/-! ## Section 1: Strip Curve `s31cParTorusStripG` & Exact `b_B` Wall Necessity -/

section StripCurveAndWallNecessity

/-- Exact `b_B` normal-fiber wall curve `g(y) = -(stripDeriv y)⁻¹ = -√(1 - y²(1 - st(4y² - 1)))`. -/
def s31cParTorusStripG (y : ℝ) : ℝ :=
  -(stripDeriv y)⁻¹

lemma s31cParTorusStripG_eq_neg_sqrt (y : ℝ) :
    s31cParTorusStripG y =
      -Real.sqrt (1 - y ^ 2 * (1 - Real.smoothTransition (4 * y ^ 2 - 1))) := by
  unfold s31cParTorusStripG stripDeriv
  rw [one_div, inv_inv]

lemma contDiff_s31cParTorusStripG : ContDiff ℝ ∞ s31cParTorusStripG :=
  (contDiff_stripDeriv.inv fun s => by linarith [(stripDeriv_bounds s).1]).neg

lemma s31cParTorusStripG_bounds (y : ℝ) :
    -1 ≤ s31cParTorusStripG y ∧ s31cParTorusStripG y ≤ -(1 / Real.sqrt 2) := by
  obtain ⟨hlo, hhi⟩ := stripDeriv_bounds y
  have h1 : (stripDeriv y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlo
  have h2 : 1 / Real.sqrt 2 ≤ (stripDeriv y)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (lt_of_lt_of_le zero_lt_one hlo) hhi
  unfold s31cParTorusStripG
  exact ⟨by linarith, by linarith⟩

lemma s31cParTorusStripG_neg_pos (y : ℝ) : 0 < -s31cParTorusStripG y := by
  have h2 := (s31cParTorusStripG_bounds y).2
  have hsq : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  linarith

lemma s31cParTorusStripG_le_x_of_norm_le_one {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    s31cParTorusStripG (v 1) ≤ v 0 := by
  have hvsq : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := by
    have h := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [norm_nonneg v]
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  have hsd := stripDeriv_one_sub_sq_mul_sq_le_one hv1
  have hsd_pos : 0 < stripDeriv (v 1) := lt_of_lt_of_le zero_lt_one (stripDeriv_bounds (v 1)).1
  have hv0_sq : (v 0) ^ 2 ≤ ((stripDeriv (v 1))⁻¹) ^ 2 := by
    rw [inv_pow]
    have h1 : (v 0) ^ 2 * (stripDeriv (v 1)) ^ 2 ≤ 1 := by
      have : (v 0) ^ 2 ≤ 1 - (v 1) ^ 2 := by linarith
      nlinarith [sq_nonneg (stripDeriv (v 1))]
    rw [← one_div]
    exact (le_div_iff₀ (sq_pos_of_pos hsd_pos)).mpr (by linarith)
  have habs : |v 0| ≤ (stripDeriv (v 1))⁻¹ :=
    abs_le_of_sq_le_sq hv0_sq (inv_nonneg.mpr hsd_pos.le)
  unfold s31cParTorusStripG
  linarith [(abs_le.mp habs).1]

lemma s31cParTorusStripG_eq_neg_one_of_sq_ge_half {y : ℝ} (hy : (1 / 2 : ℝ) ≤ y ^ 2) :
    s31cParTorusStripG y = -1 := by
  rw [s31cParTorusStripG_eq_neg_sqrt]
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 4 * y ^ 2 - 1)]
  norm_num

lemma hasDerivAt_s31cParTorusStripG (y : ℝ) :
    HasDerivAt s31cParTorusStripG
      (-((-2 * y * (1 - Real.smoothTransition (4 * y ^ 2 - 1)) +
          8 * y ^ 3 * deriv Real.smoothTransition (4 * y ^ 2 - 1)) /
        (2 * (-s31cParTorusStripG y)))) y := by
  set d : ℝ → ℝ := fun s => 1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1))
  have hd_pos : 0 < d y := lt_of_lt_of_le (by norm_num) (stripDeriv_denom_bounds y).1
  have hst_diff : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (4 * y ^ 2 - 1))
      (4 * y ^ 2 - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have harg : HasDerivAt (fun s : ℝ => 4 * s ^ 2 - 1) (8 * y) y := by
    have h1 := ((hasDerivAt_pow 2 y).const_mul (4 : ℝ)).sub_const (1 : ℝ)
    refine h1.congr_deriv ?_; ring
  have hst_comp : HasDerivAt (fun s : ℝ => Real.smoothTransition (4 * s ^ 2 - 1))
      (deriv Real.smoothTransition (4 * y ^ 2 - 1) * (8 * y)) y :=
    show HasDerivAt (Real.smoothTransition ∘ fun s : ℝ => 4 * s ^ 2 - 1) _ y from
      hst_diff.comp y harg
  have h1sub : HasDerivAt (fun s : ℝ => 1 - Real.smoothTransition (4 * s ^ 2 - 1))
      (-(deriv Real.smoothTransition (4 * y ^ 2 - 1) * (8 * y))) y := hst_comp.const_sub 1
  have hprod : HasDerivAt (fun s : ℝ => s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)))
      ((2 * y) * (1 - Real.smoothTransition (4 * y ^ 2 - 1)) +
        y ^ 2 * (-(deriv Real.smoothTransition (4 * y ^ 2 - 1) * (8 * y)))) y := by
    have hsq := hasDerivAt_pow 2 y
    have := hsq.mul h1sub
    refine this.congr_deriv ?_; ring
  have hd_deriv : HasDerivAt d
      (-2 * y * (1 - Real.smoothTransition (4 * y ^ 2 - 1)) +
        8 * y ^ 3 * deriv Real.smoothTransition (4 * y ^ 2 - 1)) y := by
    refine (hprod.const_sub 1).congr_deriv ?_; ring
  have hsqrt : HasDerivAt (fun s => Real.sqrt (d s))
      ((-2 * y * (1 - Real.smoothTransition (4 * y ^ 2 - 1)) +
        8 * y ^ 3 * deriv Real.smoothTransition (4 * y ^ 2 - 1)) / (2 * Real.sqrt (d y))) y :=
    hd_deriv.sqrt hd_pos.ne'
  have hneg_g : -s31cParTorusStripG y = Real.sqrt (d y) := by
    rw [s31cParTorusStripG_eq_neg_sqrt, neg_neg]
  rw [hneg_g]
  exact hsqrt.neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall s31cParTorusStripG_eq_neg_sqrt)

lemma s31cParTorusStripG_euler_identity (y : ℝ) :
    y * deriv s31cParTorusStripG y - s31cParTorusStripG y =
      (1 - 4 * y ^ 4 * deriv Real.smoothTransition (4 * y ^ 2 - 1)) / (-s31cParTorusStripG y) := by
  rw [(hasDerivAt_s31cParTorusStripG y).deriv]
  have hpos : 0 < -s31cParTorusStripG y := s31cParTorusStripG_neg_pos y
  have hne : -s31cParTorusStripG y ≠ 0 := hpos.ne'
  have hne' : s31cParTorusStripG y ≠ 0 := by linarith
  have hsq : (s31cParTorusStripG y) ^ 2 =
      1 - y ^ 2 * (1 - Real.smoothTransition (4 * y ^ 2 - 1)) := by
    have h1 : (-s31cParTorusStripG y) ^ 2 =
        1 - y ^ 2 * (1 - Real.smoothTransition (4 * y ^ 2 - 1)) := by
      rw [s31cParTorusStripG_eq_neg_sqrt, neg_neg]
      exact Real.sq_sqrt (le_trans (by norm_num) (stripDeriv_denom_bounds y).1)
    linarith
  field_simp [hne, hne']
  rw [hsq]; ring

lemma s31cParTorusStripG_deriv_zero_of_sq_gt_half {y : ℝ} (hy : (1 / 2 : ℝ) < y ^ 2) :
    deriv s31cParTorusStripG y = 0 := by
  have hopen : IsOpen {s : ℝ | (1 / 2 : ℝ) < s ^ 2} :=
    isOpen_lt continuous_const (continuous_id.pow 2)
  have hev : s31cParTorusStripG =ᶠ[𝓝 y] fun _ => (-1 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hy) fun s hs =>
      s31cParTorusStripG_eq_neg_one_of_sq_ge_half hs.le
  rw [hev.deriv_eq, deriv_const]

/-- Closed angular neighborhood on `BoundaryS1` containing all `θ` that can hit `b_B` under
`swarmParTorusMap` (preimage of `{u 0 ≤ 0 ∧ |u 1| ≤ sin (1/4)}` under `swarmPuncDiskDiffeo2D`). -/
def s31cParTorusBadThetaCl : Set BoundaryS1 :=
  {θ : BoundaryS1 |
    (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 ∧
    |(swarmPuncDiskDiffeo2D.toEquiv θ.1) 1| ≤ Real.sin (1 / 4)}

lemma isClosed_s31cParTorusBadThetaCl : IsClosed s31cParTorusBadThetaCl := by
  have hc : Continuous (fun θ : BoundaryS1 => swarmPuncDiskDiffeo2D.toEquiv θ.1) :=
    swarmPuncDiskDiffeo2D.contDiff_toFun.continuous.comp continuous_subtype_val
  exact (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hc) continuous_const).inter
    (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hc).abs) continuous_const)

lemma isCompact_s31cParTorusBadThetaCl : IsCompact s31cParTorusBadThetaCl := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  exact isClosed_s31cParTorusBadThetaCl.isCompact

/-- If `swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D θ) = rotAngle2D s torusAntiE0` with `|s| ≤ 1/8`
and `lam ∈ (0, 1]`, then `θ ∈ s31cParTorusBadThetaCl` (with strict inequalities). -/
lemma s31c_narrowPinch_hit_imp_badTheta {lam s : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hs : |s| ≤ 1 / 8) {θ : BoundaryS1}
    (hEq : swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv θ.1) = rotAngle2D s torusAntiE0) :
    (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 < 0 ∧
    |(swarmPuncDiskDiffeo2D.toEquiv θ.1) 1| < Real.sin (1 / 4) := by
  set u : Euc 2 := swarmPuncDiskDiffeo2D.toEquiv θ.1
  have hu_n : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_swarmPuncDiskDiffeo2D, mem_sphere_zero_iff_norm.mp θ.2]
  have hpi := Real.pi_gt_three
  have hcos_s_pos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
  have hsin_s_le : |Real.sin s| ≤ 1 / 8 := Real.abs_sin_le_abs.trans hs
  have hu0_neg : u 0 < 0 := by
    by_contra hge; push Not at hge
    have hid := swarmNarrowPinchMap_eq_id_of_nonneg (lam := lam) hge
    rw [hid] at hEq
    have h0 := congrArg (fun w : Euc 2 => w 0) hEq
    simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_zero] at h0
    linarith
  have hu1_lt38 : |u 1| < 3 / 8 := by
    by_contra hge; push Not at hge
    have hid := swarmNarrowPinchMap_eq_id_of_abs_ge (lam := lam) (by rw [hu_n]; exact zero_lt_one)
      (by rw [hu_n, mul_one]; exact hge)
    rw [hid] at hEq
    have h1 := congrArg (fun w : Euc 2 => w 1) hEq
    simp only [rotAngle2D_torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [h1, abs_neg] at hge
    linarith
  have hcond : u 0 < 0 ∧ |u 1| < (7 / 8 : ℝ) * ‖u‖ :=
    ⟨hu0_neg, by rw [hu_n, mul_one]; linarith⟩
  unfold swarmNarrowPinchMap at hEq
  rw [ite_eq_left hcond] at hEq
  dsimp only at hEq
  rw [hu_n, div_one, one_smul] at hEq
  set sin_arg : ℝ := Real.arcsin (-u 1)
  have hsin_arg_abs : |sin_arg| ≤ 1 := by
    have h1 : |(-u 1)| ≤ Real.sin 1 := by
      rw [abs_neg]
      have := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    have h2 : Real.arcsin (Real.sin (-1)) ≤ sin_arg :=
      Real.arcsin_le_arcsin (by rw [Real.sin_neg]; linarith [(abs_le.mp h1).1])
    have h3 : sin_arg ≤ Real.arcsin (Real.sin 1) :=
      Real.arcsin_le_arcsin (abs_le.mp h1).2
    rw [Real.arcsin_sin (by linarith) (by linarith)] at h2 h3
    exact abs_le.mpr ⟨h2, h3⟩
  have hsn_abs : |swarmNarrowPinchAngle lam sin_arg| ≤ 1 := by
    have hmono := (swarmNarrowPinchAngle_strictMono hlam0 hlam1).monotone
    have hlo := hmono (abs_le.mp hsin_arg_abs).1
    have hhi := hmono (abs_le.mp hsin_arg_abs).2
    rw [swarmNarrowPinchAngle_eq_self (by norm_num : (3 / 8 : ℝ) ≤ |(-1 : ℝ)|)] at hlo
    rw [swarmNarrowPinchAngle_eq_self (by norm_num : (3 / 8 : ℝ) ≤ |(1 : ℝ)|)] at hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hEq_base : rotAngle2D (swarmNarrowPinchAngle lam sin_arg) torusBaseE0 =
      rotAngle2D s torusBaseE0 := by
    have hneg := congrArg Neg.neg hEq
    ext i; fin_cases i
    · have := congrArg (fun w : Euc 2 => w 0) hneg
      simpa [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0] using this
    · have := congrArg (fun w : Euc 2 => w 1) hneg
      simpa [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0] using this
  have hsn_eq : swarmNarrowPinchAngle lam sin_arg = s :=
    r2b_rotAngle2D_base_eq_of_abs_sub_lt
      (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hsn_abs).1, (abs_le.mp hsn_abs).2,
        (abs_le.mp hs).1, (abs_le.mp hs).2]) hEq_base
  have hq_gt := r2b_swarmNarrowPinchAngle_quarter_gt hlam0.le hlam1
  have hsin_lt_q : |sin_arg| < 1 / 4 := by
    rw [abs_lt]; constructor
    · by_contra hle; push Not at hle
      have h1 := (swarmNarrowPinchAngle_strictMono hlam0 hlam1).monotone hle
      rw [hsn_eq, r2b_swarmNarrowPinchAngle_neg] at h1
      linarith [(abs_le.mp hs).1]
    · by_contra hge; push Not at hge
      have h1 := (swarmNarrowPinchAngle_strictMono hlam0 hlam1).monotone hge
      rw [hsn_eq] at h1
      linarith [(abs_le.mp hs).2]
  have hu1_eq : |u 1| = Real.sin |sin_arg| := by
    have hsin : Real.sin sin_arg = -u 1 :=
      Real.sin_arcsin (by linarith [(abs_lt.mp hu1_lt38).2]) (by linarith [(abs_lt.mp hu1_lt38).1])
    rcases le_or_gt 0 sin_arg with hnn | hneg
    · have hsn_nn : 0 ≤ Real.sin sin_arg :=
        Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [(abs_lt.mp hsin_lt_q).2])
      rw [abs_of_nonneg hnn, hsin, abs_of_nonpos (by linarith)]
    · have hsn_nn : 0 ≤ Real.sin (-sin_arg) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_lt.mp hsin_lt_q).1])
      rw [Real.sin_neg, hsin, neg_neg] at hsn_nn
      rw [abs_of_neg hneg, Real.sin_neg, hsin, neg_neg, abs_of_nonneg hsn_nn]
  refine ⟨hu0_neg, ?_⟩
  rw [hu1_eq]
  exact Real.strictMonoOn_sin ⟨by linarith [abs_nonneg sin_arg], by linarith [(abs_lt.mp hsin_lt_q).2]⟩
    ⟨by linarith, by linarith⟩ hsin_lt_q

/-- Every `θ : BoundaryS1` with `‖θ.1 - torusBaseE0‖ ≤ 7 / 16` lies strictly outside
`s31cParTorusBadThetaCl`! -/
lemma s31c_near_e0_not_mem_badThetaCl {θ : BoundaryS1}
    (hθ : ‖(θ : Euc 2) - torusBaseE0‖ ≤ 7 / 16) :
    θ ∉ s31cParTorusBadThetaCl := by
  have hθn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hsq : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hθn] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hd2 : (θ.1 0 - 1) ^ 2 + (θ.1 1) ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq ((θ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two] at h
    have h0 : ((θ : Euc 2) - torusBaseE0) 0 = θ.1 0 - 1 := by simp [torusBaseE0]
    have h1 : ((θ : Euc 2) - torusBaseE0) 1 = θ.1 1 := by simp [torusBaseE0]
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    nlinarith [h, hθ, norm_nonneg ((θ : Euc 2) - torusBaseE0)]
  have hθ0_pos : (0 : ℝ) < θ.1 0 := by nlinarith
  have hθ1_le : |θ.1 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (θ.1 0)]
  set t : ℝ := Real.arcsin (θ.1 1)
  have hsin_t : Real.sin t = θ.1 1 := Real.sin_arcsin (abs_le.mp hθ1_le).1 (abs_le.mp hθ1_le).2
  have hcos_t : Real.cos t = θ.1 0 := by
    have hnn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hcs := Real.cos_sq_add_sin_sq t; rw [hsin_t] at hcs; nlinarith
  have hθ_eq : (θ : Euc 2) = rotAngle2D t torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos_t, hsin_t]
  have hpi := Real.pi_gt_three
  have ht_abs : |t| ≤ 4412 / 10000 := by
    have h2sin : 2 * |Real.sin (t / 2)| ≤ 7 / 16 := by
      have hsq_half : (2 * Real.sin (t / 2)) ^ 2 = 2 - 2 * Real.cos t := by
        have h := Real.cos_two_mul' (t / 2)
        have hcs := Real.cos_sq_add_sin_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h; nlinarith
      have : 2 - 2 * Real.cos t ≤ (7 / 16 : ℝ) ^ 2 := by rw [hcos_t]; nlinarith
      have hab : (2 * |Real.sin (t / 2)|) ^ 2 ≤ (7 / 16 : ℝ) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]; linarith
      nlinarith [abs_nonneg (Real.sin (t / 2))]
    have ht_half_le : |t / 2| ≤ Real.pi / 4 := by
      have h1 := Real.neg_pi_div_two_le_arcsin (θ.1 1)
      have h2 := Real.arcsin_le_pi_div_two (θ.1 1)
      rw [abs_le]; constructor <;> linarith
    by_contra hgt; push Not at hgt
    have hsin_lb : Real.sin (2206 / 10000) ≤ |Real.sin (t / 2)| := by
      have habs_eq : |Real.sin (t / 2)| = Real.sin |t / 2| := by
        rcases le_or_gt 0 (t / 2) with hnn | hneg
        · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [(abs_le.mp ht_half_le).2]))]
        · rw [abs_of_neg hneg, Real.sin_neg, abs_of_nonpos]
          have : 0 ≤ Real.sin (-(t / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_le.mp ht_half_le).1])
          rw [Real.sin_neg] at this; linarith
      rw [habs_eq]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [abs_nonneg (t / 2)], by linarith⟩
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    have hcube := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 2206 / 10000)
    linarith
  have hu_eq : swarmPuncDiskDiffeo2D.toEquiv θ.1 =
      rotAngle2D ((swarmStepAngleC 1)^[swarmStepCount] (circlePinchAngle (1 / 64) t)) torusBaseE0 := by
    rw [hθ_eq]
    exact r2b_swarmPuncDiskDiffeo2D_polar_small (ht_abs.trans (by norm_num))
  set γ : ℝ := (swarmStepAngleC 1)^[swarmStepCount] (circlePinchAngle (1 / 64) t)
  have hs0_hi : circlePinchAngle (1 / 64) t < 165 / 1000 :=
    r2b_circlePinchAngle_near_7_16_lt (abs_le.mp ht_abs).2
  have hs0_lo : -(165 / 1000 : ℝ) < circlePinchAngle (1 / 64) t := by
    have hodd : circlePinchAngle (1 / 64) (-t) = -circlePinchAngle (1 / 64) t := by
      unfold circlePinchAngle; rw [circlePinchDelta_odd]; ring
    have h1 := r2b_circlePinchAngle_near_7_16_lt (t := -t) (by linarith [(abs_le.mp ht_abs).1])
    linarith
  have hNT : (swarmStepCount : ℝ) * swarmStepT = swarmParBeta := by
    unfold swarmStepT
    have hpos : (0 : ℝ) < swarmStepCount := Nat.cast_pos.mpr swarmStepCount_pos
    field_simp [hpos.ne']
  have hγ_b := r2b_swarmStepAngleC_iter_bounds swarmStepCount (circlePinchAngle (1 / 64) t)
  rw [hNT] at hγ_b
  have hβ_lt : swarmParBeta < Real.pi - 415 / 1000 := by
    unfold swarmParBeta; linarith [r2b_swarmParZeroAngle_lt]
  have hγ_lo : -(165 / 1000 : ℝ) < γ := lt_of_lt_of_le hs0_lo hγ_b.1
  have hγ_hi : γ < Real.pi - 1 / 4 := by linarith [hγ_b.2, hs0_hi, hβ_lt]
  rintro ⟨hu0, hu1⟩
  rw [hu_eq] at hu0 hu1
  simp only [rotAngle2D_torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one] at hu0 hu1
  have hγ_gt_half : Real.pi / 2 ≤ γ := by
    by_contra hlt; push Not at hlt
    have hc : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    linarith
  have hsin_gt : Real.sin (1 / 4) < Real.sin γ := by
    rw [← Real.sin_pi_sub γ]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hsin_pos : 0 < Real.sin γ :=
    lt_trans (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)) hsin_gt
  rw [abs_of_pos hsin_pos] at hu1
  linarith

/-- Uniform angular margin `η_ang ∈ (0, 1 / 16]` separating `{‖θ - e₀‖ ≤ 7 / 16}` from
`{u 0 ≤ 0 ∧ |u 1| ≤ sin (1 / 4) + 2 * η_ang}`! -/
lemma s31c_exists_badTheta_margin :
    ∃ η_ang : ℝ, 0 < η_ang ∧ η_ang ≤ 1 / 16 ∧
      ∀ θ : BoundaryS1, ‖(θ : Euc 2) - torusBaseE0‖ ≤ 7 / 16 →
        ¬ ((swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 ∧
           |(swarmPuncDiskDiffeo2D.toEquiv θ.1) 1| ≤ Real.sin (1 / 4) + 2 * η_ang) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let C_left : Set BoundaryS1 :=
    {θ | ‖(θ : Euc 2) - torusBaseE0‖ ≤ 7 / 16 ∧ (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0}
  have hc_punc : Continuous (fun θ : BoundaryS1 => swarmPuncDiskDiffeo2D.toEquiv θ.1) :=
    swarmPuncDiskDiffeo2D.contDiff_toFun.continuous.comp continuous_subtype_val
  have hC_cpt : IsCompact C_left :=
    ((isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const).inter
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hc_punc) continuous_const)).isCompact
  by_cases hne : C_left.Nonempty
  · obtain ⟨θ_min, hθmin_mem, hθmin_le⟩ := hC_cpt.exists_isMinOn hne
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hc_punc).abs).continuousOn
    have hgt : Real.sin (1 / 4) < |(swarmPuncDiskDiffeo2D.toEquiv θ_min.1) 1| := by
      by_contra hle; push Not at hle
      exact s31c_near_e0_not_mem_badThetaCl hθmin_mem.1 ⟨hθmin_mem.2, hle⟩
    let η_ang : ℝ := min ((|(swarmPuncDiskDiffeo2D.toEquiv θ_min.1) 1| - Real.sin (1 / 4)) / 4) (1 / 16)
    have hη0 : 0 < η_ang := lt_min (by linarith) (by norm_num)
    refine ⟨η_ang, hη0, min_le_right _ _, fun θ hθ ⟨hu0, hu1⟩ => ?_⟩
    have hle : |(swarmPuncDiskDiffeo2D.toEquiv θ_min.1) 1| ≤ |(swarmPuncDiskDiffeo2D.toEquiv θ.1) 1| :=
      hθmin_le ⟨hθ, hu0⟩
    have hη_le : η_ang ≤ (|(swarmPuncDiskDiffeo2D.toEquiv θ_min.1) 1| - Real.sin (1 / 4)) / 4 :=
      min_le_left _ _
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 16, by norm_num, le_rfl, fun θ hθ ⟨hu0, _⟩ => ?_⟩
    have hmem : θ ∈ C_left := ⟨hθ, hu0⟩
    rw [hne] at hmem; exact hmem

/-- **Master `.parallelTorus` `v6StepDKbB` Necessity Theorem (`s31c_stage1_parTorus_hit_bB_necessity`)**:
On a uniform `(1 + 2 * ε₀)`-collar (`0 < ε₀ ≤ 1/8`) of ANY `.parallelTorus` Stage-1 torus
`(S1.t l).torusMap j`, hitting `v6StepDKbB Qv` forces ALL THREE of:
1. `θ ∈ s31cParTorusBadThetaCl`,
2. `(7 / 16)^2 < ‖θ.1 - torusBaseE0‖^2 + ‖φ.1 - torusBaseE0‖^2`,
3. `v 0 = s31cParTorusStripG (v 1)`! -/
theorem s31c_stage1_parTorus_hit_bB_necessity
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hbasisA hbasisB)
    (hkind_eq : S1.kind l j = .parallelTorus m sgn α ρ_par hα hρ0 hρ hbasisA hbasisB) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let T_col : Set Euc4 :=
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
        T_col ⊆ (S1.t l).torusOpenDom j ∧
        Set.InjOn ((S1.t l).torusMap j) T_col ∧
        ∀ (θ φ : BoundaryS1) (v : Euc 2),
          (θ, φ) ∈ torusPunctured2D →
          ‖v‖ ≤ 1 + 2 * ε →
          (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv →
            θ ∈ s31cParTorusBadThetaCl ∧
            (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
            v 0 = s31cParTorusStripG (v 1) := by
  have hk_kind := hKind l j
  have hk_ext := hExt l j
  rw [hkind_eq] at hk_kind hk_ext
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
  obtain ⟨ε_for, hεfor0, hεfor8, hFor⟩ :=
    v0_stage1_parTorus_collar_clear_foreign_capBdy Qv hLift S1 hKind l j m sgn α ρ_par hα hρ0 hρ
      hbasisA hbasisB hkind_eq
  obtain ⟨ε_in, hεin0, hIn⟩ :=
    r2b_stage1_innerQ_collar_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt l j
  let ε₀ : ℝ := min (min ε_for (ε_in / 2)) (min (ε_ext / 3) (1 / 16))
  have hε₀0 : 0 < ε₀ := lt_min (lt_min hεfor0 (half_pos hεin0)) (lt_min (by positivity) (by norm_num))
  have hε₀8 : ε₀ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  refine ⟨ε₀, hε₀0, hε₀8, fun ε hε0 hεle => ?_⟩
  have hε_for : ε ≤ ε_for := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_in : 2 * ε ≤ ε_in := by
    have := hεle.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hε_ext : 2 * ε < ε_ext := by
    have := hεle.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hε_16 : ε ≤ 1 / 16 := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hT_sub, hT_inj, hFor_disj⟩ := hFor ε hε0 hε_for
  refine ⟨hT_sub, hT_inj, fun θ φ v hq hv hmem => ?_⟩
  have hQ_gt : (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := by
    by_contra hQle; push Not at hQle
    have hnot := (hIn (θ, φ) v hq hQle (by linarith)).2
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    exact hnot (Set.mem_iUnion.mpr ⟨k, Or.inr hk⟩)
  have hv_lt_ext : ‖v‖ < 1 + ε_ext := by linarith
  have hmap_eq := (hExt_eq θ φ v hQ_gt hv_lt_ext).2
  rcases Set.mem_iUnion.mp hmem with ⟨k, p, hp⟩
  have hkm : k = m := by
    by_contra hne
    have hy_T : (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∈
        (S1.t l).torusMap j '' ((fun q : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap q.1.1.1 q.1.2.1 q.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      ⟨torusThickMap θ.1 φ.1 v, ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩
    exact Set.disjoint_left.mp (hFor_disj k hne) hy_T (Or.inr ⟨p, hp⟩)
  subst hkm
  have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
    rw [hLift.basisB_map_eq k p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
  have hv0 : |v 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv).trans_lt (by linarith)
  have hv1 : |v 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv).trans_lt (by linarith)
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1).2
  have hz4 : swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
  have hscaled_eq :
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v)) =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
    change (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap (torusThickMap θ.1 φ.1 v) = _
    rw [← hmap_eq, ← hp, hp_eq]
  have hmodel_eq := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
    hz4 hp4 hscaled_eq
  obtain ⟨s, hsb, hθs, hv0_eq⟩ :=
    (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1).mp ⟨p, hmodel_eq⟩
  have hs_le : |s| ≤ 1 / 8 := by
    have : s ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (α + ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1))]
    exact abs_le_of_sq_le_sq this (by norm_num)
  obtain ⟨hu0, hu1⟩ := s31c_narrowPinch_hit_imp_badTheta hρ0 (by linarith) hs_le hθs
  exact ⟨⟨hu0.le, hu1.le⟩, hQ_gt, hv0_eq⟩

end StripCurveAndWallNecessity

/-! ## Section 2: 2D `CompactVectorField` Strip-Clearing Flow -/

section StripFlow2D

/-- Global `C^∞` shear `T(x, y) = (x - g(y), y)` straightening the wall `x = g(y)` to `{u = 0}`. -/
def s31cStripCoord (v : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![v 0 - s31cParTorusStripG (v 1), v 1]

/-- Inverse global `C^∞` shear `T⁻¹(u, y) = (u + g(y), y)`. -/
def s31cStripCoordInv (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![w 0 + s31cParTorusStripG (w 1), w 1]

lemma s31cStripCoordInv_s31cStripCoord (v : Euc 2) :
    s31cStripCoordInv (s31cStripCoord v) = v := by
  ext i; fin_cases i <;> simp [s31cStripCoord, s31cStripCoordInv]

lemma s31cStripCoord_s31cStripCoordInv (w : Euc 2) :
    s31cStripCoord (s31cStripCoordInv w) = w := by
  ext i; fin_cases i <;> simp [s31cStripCoord, s31cStripCoordInv]

lemma contDiff_s31cStripCoord : ContDiff ℝ ∞ s31cStripCoord := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub
      (contDiff_s31cParTorusStripG.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

lemma contDiff_s31cStripCoordInv : ContDiff ℝ ∞ s31cStripCoordInv := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add
      (contDiff_s31cParTorusStripG.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- Smooth cutoff `ψ_cut(u, y) ∈ [0, 1]` equal to `1` on `{u ≥ δ₀ ∧ ‖T⁻¹(u, y)‖ ≤ 1 + ε/2}` and
`0` on `{u ≤ δ₀ / 2} ∪ {‖T⁻¹(u, y)‖ ≥ 1 + ε}`. -/
def s31cStripFlowCutoff (δ₀ ε : ℝ) (w : Euc 2) : ℝ :=
  let x := w 0 + s31cParTorusStripG (w 1)
  let y := w 1
  Real.smoothTransition ((2 / δ₀) * (w 0 - δ₀ / 2)) *
    (1 - Real.smoothTransition (((x ^ 2 + y ^ 2) - (1 + ε / 2) ^ 2) /
      ((1 + ε) ^ 2 - (1 + ε / 2) ^ 2)))

/-- Smooth compactly supported vector field `W(u, y) = ψ_cut(u, y) • (u, (1 - st(4x)) * y)`. -/
def s31cStripFlowVec (δ₀ ε : ℝ) (w : Euc 2) : Euc 2 :=
  let x := w 0 + s31cParTorusStripG (w 1)
  let y := w 1
  s31cStripFlowCutoff δ₀ ε w •
    WithLp.toLp 2 ![w 0, (1 - Real.smoothTransition (4 * x)) * y]

lemma contDiff_s31cStripFlowCutoff (δ₀ ε : ℝ) : ContDiff ℝ ∞ (s31cStripFlowCutoff δ₀ ε) := by
  unfold s31cStripFlowCutoff
  have hw0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hw1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hx : ContDiff ℝ ∞ (fun w : Euc 2 => w 0 + s31cParTorusStripG (w 1)) :=
    hw0.add (contDiff_s31cParTorusStripG.comp hw1)
  have h1 : ContDiff ℝ ∞ (fun w : Euc 2 => Real.smoothTransition ((2 / δ₀) * (w 0 - δ₀ / 2))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (hw0.sub contDiff_const))
  have h2 : ContDiff ℝ ∞ (fun w : Euc 2 =>
      1 - Real.smoothTransition ((((w 0 + s31cParTorusStripG (w 1)) ^ 2 + (w 1) ^ 2) - (1 + ε / 2) ^ 2) /
        ((1 + ε) ^ 2 - (1 + ε / 2) ^ 2))) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((hx.pow 2).add (hw1.pow 2)).sub contDiff_const).div_const _))
  exact h1.mul h2

lemma contDiff_s31cStripFlowVec (δ₀ ε : ℝ) : ContDiff ℝ ∞ (s31cStripFlowVec δ₀ ε) := by
  unfold s31cStripFlowVec
  have hw0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hw1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hx : ContDiff ℝ ∞ (fun w : Euc 2 => w 0 + s31cParTorusStripG (w 1)) :=
    hw0.add (contDiff_s31cParTorusStripG.comp hw1)
  have hv : ContDiff ℝ ∞ (fun w : Euc 2 =>
      (WithLp.toLp 2 ![w 0, (1 - Real.smoothTransition (4 * (w 0 + s31cParTorusStripG (w 1)))) * w 1] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact hw0
    · exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul hx))).mul hw1
  exact (contDiff_s31cStripFlowCutoff δ₀ ε).smul hv

lemma s31cStripFlowCutoff_bounds (δ₀ ε : ℝ) (w : Euc 2) :
    0 ≤ s31cStripFlowCutoff δ₀ ε w ∧ s31cStripFlowCutoff δ₀ ε w ≤ 1 := by
  unfold s31cStripFlowCutoff
  have h1 := Real.smoothTransition.nonneg ((2 / δ₀) * (w 0 - δ₀ / 2))
  have h2 := Real.smoothTransition.le_one ((2 / δ₀) * (w 0 - δ₀ / 2))
  have h3 := Real.smoothTransition.nonneg
    ((((w 0 + s31cParTorusStripG (w 1)) ^ 2 + (w 1) ^ 2) - (1 + ε / 2) ^ 2) /
      ((1 + ε) ^ 2 - (1 + ε / 2) ^ 2))
  have h4 := Real.smoothTransition.le_one
    ((((w 0 + s31cParTorusStripG (w 1)) ^ 2 + (w 1) ^ 2) - (1 + ε / 2) ^ 2) /
      ((1 + ε) ^ 2 - (1 + ε / 2) ^ 2))
  exact ⟨mul_nonneg h1 (by linarith), by nlinarith⟩

lemma s31cStripFlowCutoff_zero_of_u_le {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) {w : Euc 2}
    (hu : w 0 ≤ δ₀ / 2) : s31cStripFlowCutoff δ₀ ε w = 0 := by
  unfold s31cStripFlowCutoff
  have hnp : (2 / δ₀) * (w 0 - δ₀ / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul]

lemma s31cStripFlowCutoff_zero_of_norm_ge {δ₀ ε : ℝ} (hε0 : 0 < ε) {w : Euc 2}
    (hr : 1 + ε ≤ ‖s31cStripCoordInv w‖) : s31cStripFlowCutoff δ₀ ε w = 0 := by
  unfold s31cStripFlowCutoff
  dsimp only
  have hden : 0 < (1 + ε) ^ 2 - (1 + ε / 2) ^ 2 := by nlinarith
  have hsq : (1 + ε) ^ 2 ≤ (w 0 + s31cParTorusStripG (w 1)) ^ 2 + (w 1) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (s31cStripCoordInv w)
    rw [Fin.sum_univ_two] at h
    have h0 : (s31cStripCoordInv w) 0 = w 0 + s31cParTorusStripG (w 1) := rfl
    have h1 : (s31cStripCoordInv w) 1 = w 1 := rfl
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    nlinarith [norm_nonneg (s31cStripCoordInv w)]
  have hge1 : 1 ≤ (((w 0 + s31cParTorusStripG (w 1)) ^ 2 + (w 1) ^ 2) - (1 + ε / 2) ^ 2) /
      ((1 + ε) ^ 2 - (1 + ε / 2) ^ 2) := (one_le_div hden).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge1, sub_self, mul_zero]

lemma s31cStripFlowCutoff_one_of_mem {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε0 : 0 < ε) {w : Euc 2}
    (hu : δ₀ ≤ w 0) (hr : ‖s31cStripCoordInv w‖ ≤ 1 + ε / 2) :
    s31cStripFlowCutoff δ₀ ε w = 1 := by
  unfold s31cStripFlowCutoff
  dsimp only
  have hge1 : 1 ≤ (2 / δ₀) * (w 0 - δ₀ / 2) := by
    have h1 : δ₀ / 2 ≤ w 0 - δ₀ / 2 := by linarith
    have h2 : (2 / δ₀) * (δ₀ / 2) = 1 := by field_simp [hδ₀.ne']
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hδ₀]
  have hden : 0 < (1 + ε) ^ 2 - (1 + ε / 2) ^ 2 := by nlinarith
  have hsq : (w 0 + s31cParTorusStripG (w 1)) ^ 2 + (w 1) ^ 2 ≤ (1 + ε / 2) ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq (s31cStripCoordInv w)
    rw [Fin.sum_univ_two] at h
    have h0 : (s31cStripCoordInv w) 0 = w 0 + s31cParTorusStripG (w 1) := rfl
    have h1 : (s31cStripCoordInv w) 1 = w 1 := rfl
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    nlinarith [norm_nonneg (s31cStripCoordInv w)]
  have hle0 : (((w 0 + s31cParTorusStripG (w 1)) ^ 2 + (w 1) ^ 2) - (1 + ε / 2) ^ 2) /
      ((1 + ε) ^ 2 - (1 + ε / 2) ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  rw [Real.smoothTransition.one_of_one_le hge1, Real.smoothTransition.zero_of_nonpos hle0]; norm_num

lemma s31cStripFlowVec_zero_outside_ball4 {δ₀ ε : ℝ} (hδ₀ : 0 < δ₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {w : Euc 2} (hw : w ∉ Metric.closedBall (0 : Euc 2) 4) :
    s31cStripFlowVec δ₀ ε w = 0 := by
  have hnorm_gt : 4 < ‖w‖ := by
    rw [mem_closedBall_zero_iff] at hw; exact lt_of_not_ge hw
  have hinv_ge : 1 + ε ≤ ‖s31cStripCoordInv w‖ := by
    have hgb := s31cParTorusStripG_bounds (w 1)
    have hsub : ‖w - s31cStripCoordInv w‖ ≤ 1 := by
      have hsq : ‖w - s31cStripCoordInv w‖ ^ 2 = (s31cParTorusStripG (w 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : (w - s31cStripCoordInv w) 0 = -s31cParTorusStripG (w 1) := by
          change w 0 - (w 0 + s31cParTorusStripG (w 1)) = _; ring
        have h1 : (w - s31cStripCoordInv w) 1 = 0 := by
          change w 1 - w 1 = 0; ring
        rw [h0, h1]; simp [Real.norm_eq_abs, sq_abs]
      have hg_sq : (s31cParTorusStripG (w 1)) ^ 2 ≤ 1 := by
        have hpos := s31cParTorusStripG_neg_pos (w 1)
        nlinarith [hgb.1]
      nlinarith [norm_nonneg (w - s31cStripCoordInv w)]
    have htri := norm_add_le (s31cStripCoordInv w) (w - s31cStripCoordInv w)
    rw [add_sub_cancel] at htri
    linarith
  unfold s31cStripFlowVec
  rw [s31cStripFlowCutoff_zero_of_norm_ge hε0 hinv_ge, zero_smul]

/-- **Exact 3-Case Radial Derivative Positivity (`s31c_stripFlow_radial_deriv_pos`)**:
For EVERY `w : Euc 2` with `0 < w 0` and `1 ≤ ‖s31cStripCoordInv w‖ ^ 2`, the un-cut vector field
`(u, (1 - st(4x)) * y)` strictly increases `x^2 + y^2`! Uses ONLY `deriv smoothTransition ≥ 0`
and `smoothTransition (1/2) = 1/2`! -/
lemma s31c_stripFlow_radial_deriv_pos {w : Euc 2} (hu : 0 < w 0)
    (hr : 1 ≤ (w 0 + s31cParTorusStripG (w 1)) ^ 2 + (w 1) ^ 2) :
    let x := w 0 + s31cParTorusStripG (w 1)
    let y := w 1
    let β := 1 - Real.smoothTransition (4 * x)
    0 < 2 * x * (w 0 + deriv s31cParTorusStripG y * (β * y)) + 2 * y * (β * y) := by
  intro x y β
  by_cases hx_neg : x < 0
  · -- Case 1: `x < 0` ⇒ `β = 1`, use exact Euler identity `y*g'(y) - g(y) = (1 - 4*y^4*st')/(-g(y))`!
    have hβ1 : β = 1 := by
      dsimp only [β]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * x ≤ 0), sub_zero]
    rw [hβ1, one_mul]
    have hrew : 2 * x * (w 0 + deriv s31cParTorusStripG y * y) + 2 * y * y =
        2 * (x ^ 2 + y ^ 2) + 2 * x * (y * deriv s31cParTorusStripG y - s31cParTorusStripG y) := by
      dsimp only [x]; ring
    rw [hrew, s31cParTorusStripG_euler_identity y]
    have hg_pos : 0 < -s31cParTorusStripG y := s31cParTorusStripG_neg_pos y
    have hst_nn : 0 ≤ deriv Real.smoothTransition (4 * y ^ 2 - 1) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hterm_nn : 0 ≤ 2 * x * (-(4 * y ^ 4 * deriv Real.smoothTransition (4 * y ^ 2 - 1))) /
        (-s31cParTorusStripG y) :=
      div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (neg_nonpos.mpr (by positivity))) hg_pos.le
    have hratio : -(1 : ℝ) < x / (-s31cParTorusStripG y) := by
      rw [lt_div_iff₀ hg_pos]; dsimp only [x]; linarith
    have hsplit : 2 * x * ((1 - 4 * y ^ 4 * deriv Real.smoothTransition (4 * y ^ 2 - 1)) /
        (-s31cParTorusStripG y)) =
        2 * (x / (-s31cParTorusStripG y)) +
        2 * x * (-(4 * y ^ 4 * deriv Real.smoothTransition (4 * y ^ 2 - 1))) /
          (-s31cParTorusStripG y) := by
      field_simp [hg_pos.ne']; ring
    rw [hsplit]
    linarith
  · push Not at hx_neg
    by_cases hx_q : (1 / 4 : ℝ) ≤ x
    · -- Case 2: `x ≥ 1/4` ⇒ `β = 0`, `d/dt(x^2 + y^2) = 2 * x * u > 0`!
      have hβ0 : β = 0 := by
        dsimp only [β]
        rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 4 * x), sub_self]
      rw [hβ0, zero_mul, mul_zero, add_zero, mul_zero, add_zero]
      nlinarith
    · -- Case 3: `0 ≤ x < 1/4` and `x^2 + y^2 ≥ 1` ⇒ `y^2 ≥ 15/16 > 1/2` ⇒ `g(y) = -1, g'(y) = 0`!
      push Not at hx_q
      have hy2 : (15 / 16 : ℝ) ≤ y ^ 2 := by nlinarith
      have hgy : s31cParTorusStripG y = -1 := s31cParTorusStripG_eq_neg_one_of_sq_ge_half (by linarith)
      have hgd : deriv s31cParTorusStripG y = 0 := s31cParTorusStripG_deriv_zero_of_sq_gt_half (by linarith)
      rw [hgd, zero_mul, add_zero]
      have hβ_nn : 0 ≤ β := sub_nonneg.mpr (Real.smoothTransition.le_one _)
      by_cases hx_8 : (1 / 8 : ℝ) ≤ x
      · nlinarith [mul_nonneg hβ_nn (sq_nonneg y)]
      · push Not at hx_8
        have hst_le : Real.smoothTransition (4 * x) ≤ 1 / 2 :=
          (Real.smoothTransition.monotone (by linarith : 4 * x ≤ 1 / 2)).trans_eq r2b_smoothTransition_half
        have hβ_ge : (1 / 2 : ℝ) ≤ β := by dsimp only [β]; linarith
        nlinarith

/-- **2D Strip-Clearing Flow Existence (`s31c_exists_strip_flow_2d`)**:
For any `0 < δ₀ ≤ 1/4` and `0 < ε ≤ 1/8`, produces a globally continuous flow `H_v : ℝ → Euc 2 → Euc 2`
and exit time `T_flow = 4 / δ₀` clearing `{v 0 - g(v 1) ≥ δ₀} ∩ ClosedD2` out of `ClosedD2`,
fixing `{v 0 - g(v 1) ≤ δ₀ / 2} ∪ {‖v‖ ≥ 1 + ε}`, and preserving `{v 0 - g(v 1) ≥ δ₀}` and
`{‖v‖ < 1 + ε}` for all `t ≥ 0`! -/
theorem s31c_exists_strip_flow_2d {δ₀ ε : ℝ}
    (hδ₀0 : 0 < δ₀) (_hδ₀_le : δ₀ ≤ 1 / 4) (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    ∃ H_v : ℝ → Euc 2 → Euc 2,
      Continuous (fun p : ℝ × Euc 2 => H_v p.1 p.2) ∧
      (∀ v : Euc 2, H_v 0 v = v) ∧
      (∀ t : ℝ, ∀ v : Euc 2,
        v 0 - s31cParTorusStripG (v 1) ≤ δ₀ / 2 ∨ 1 + ε ≤ ‖v‖ → H_v t v = v) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : Euc 2,
        δ₀ ≤ v 0 - s31cParTorusStripG (v 1) →
        δ₀ ≤ (H_v t v) 0 - s31cParTorusStripG ((H_v t v) 1)) ∧
      (∀ t : ℝ, ∀ v : Euc 2, ‖v‖ < 1 + ε → ‖H_v t v‖ < 1 + ε) ∧
      (∀ t : ℝ, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε → ‖H_v t v‖ ≤ 1 + ε) ∧
      (∀ v : Euc 2, δ₀ ≤ v 0 - s31cParTorusStripG (v 1) → 1 < ‖H_v (4 / δ₀) v‖) := by
  have hK_cpt : IsCompact (Metric.closedBall (0 : Euc 2) 4) := isCompact_closedBall 0 4
  have hW_cd : ContDiff ℝ ∞ (s31cStripFlowVec δ₀ ε) := contDiff_s31cStripFlowVec δ₀ ε
  have hW_van : ∀ w ∉ Metric.closedBall (0 : Euc 2) 4, s31cStripFlowVec δ₀ ε w = 0 :=
    fun _ hw => s31cStripFlowVec_zero_outside_ball4 hδ₀0 hε0 (by linarith) hw
  obtain ⟨K_lip, hK_lip⟩ := exists_lipschitzWith_of_contDiff_vanish_outside
    (hW_cd.of_le (by simp)) hK_cpt hW_van
  obtain ⟨C_bd, hC_bd⟩ := hK_cpt.exists_bound_of_continuousOn hW_cd.continuous.continuousOn
  let M_bd : ℝ≥0 := Real.toNNReal (max C_bd 0)
  let VF : CompactVectorField 2 := {
    V := fun _ w => s31cStripFlowVec δ₀ ε w
    K := K_lip
    M := M_bd
    supp := Metric.closedBall (0 : Euc 2) 4
    isCompact_supp := hK_cpt
    continuous_time := fun _ => continuous_const
    lipschitz_space := fun _ => hK_lip
    norm_le := fun _ w => by
      by_cases hw : w ∈ Metric.closedBall (0 : Euc 2) 4
      · exact (hC_bd w hw).trans ((le_max_left C_bd 0).trans (Real.le_coe_toNNReal _))
      · rw [hW_van w hw, norm_zero]; exact M_bd.coe_nonneg
    vanish_outside := fun _ w hw => hW_van w hw
  }
  let H_v : ℝ → Euc 2 → Euc 2 := fun t v =>
    s31cStripCoordInv (VF.globalFlow 0 t (s31cStripCoord v))
  have hHv_cont : Continuous (fun p : ℝ × Euc 2 => H_v p.1 p.2) :=
    contDiff_s31cStripCoordInv.continuous.comp
      ((VF.globalFlow_continuous 0).comp
        (continuous_fst.prodMk (contDiff_s31cStripCoord.continuous.comp continuous_snd)))
  have hHv_0 : ∀ v : Euc 2, H_v 0 v = v := fun v => by
    dsimp only [H_v]; rw [VF.globalFlow_self, s31cStripCoordInv_s31cStripCoord]
  have hFlow_fix_of_zero : ∀ w : Euc 2, s31cStripFlowVec δ₀ ε w = 0 →
      ∀ t : ℝ, VF.globalFlow 0 t w = w := fun w hw0 t => by
    have hfun : (fun _ : ℝ => w) = fun τ => VF.globalFlow 0 τ w :=
      VF.globalFlow_unique rfl fun τ => by
        change HasDerivAt (fun _ : ℝ => w) (s31cStripFlowVec δ₀ ε w) τ
        rw [hw0]; exact hasDerivAt_const τ w
    exact (congrFun hfun t).symm
  have hHv_fix : ∀ t : ℝ, ∀ v : Euc 2,
      v 0 - s31cParTorusStripG (v 1) ≤ δ₀ / 2 ∨ 1 + ε ≤ ‖v‖ → H_v t v = v := by
    intro t v hcond
    have hw0 : s31cStripFlowVec δ₀ ε (s31cStripCoord v) = 0 := by
      unfold s31cStripFlowVec
      rcases hcond with hu | hr
      · rw [s31cStripFlowCutoff_zero_of_u_le hδ₀0 hu, zero_smul]
      · rw [s31cStripFlowCutoff_zero_of_norm_ge hε0 (by rwa [s31cStripCoordInv_s31cStripCoord]), zero_smul]
    dsimp only [H_v]; rw [hFlow_fix_of_zero _ hw0 t, s31cStripCoordInv_s31cStripCoord]
  have hHv_inv_ball : ∀ t : ℝ, ∀ v : Euc 2, ‖v‖ < 1 + ε → ‖H_v t v‖ < 1 + ε := by
    intro t v hv
    by_contra hge; push Not at hge
    have hfix : H_v (-t) (H_v t v) = H_v t v := hHv_fix (-t) (H_v t v) (Or.inr hge)
    -- Wait: `VF.V` is autonomous, so `VF.globalFlow t 0 = VF.globalFlow 0 (-t)`? Even simpler:
    -- `VF.flowHomeo 0 t` fixes `s31cStripCoord (H_v t v)` directly!
    have hw0 : s31cStripFlowVec δ₀ ε (VF.globalFlow 0 t (s31cStripCoord v)) = 0 := by
      unfold s31cStripFlowVec
      rw [s31cStripFlowCutoff_zero_of_norm_ge hε0 hge, zero_smul]
    have hstay := hFlow_fix_of_zero (VF.globalFlow 0 t (s31cStripCoord v)) hw0 t
    have hinj := (VF.flowHomeo 0 t).injective
    have heq : VF.globalFlow 0 t (s31cStripCoord v) = s31cStripCoord v :=
      hinj (by simpa [CompactVectorField.flowHomeo_apply] using hstay)
    have hveq : H_v t v = v := by
      dsimp only [H_v]; rw [heq, s31cStripCoordInv_s31cStripCoord]
    rw [hveq] at hge; linarith
  have hHv_inv_closed : ∀ t : ℝ, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε → ‖H_v t v‖ ≤ 1 + ε := by
    intro t v hv
    rcases hv.eq_or_lt with heq | hlt
    · rw [hHv_fix t v (Or.inr heq.ge)]; exact hv
    · exact (hHv_inv_ball t v hlt).le
  have hFlow_u_gt_half : ∀ (w₀ : Euc 2), δ₀ / 2 < w₀ 0 →
      ∀ t : ℝ, δ₀ / 2 < (VF.globalFlow 0 t w₀) 0 := by
    intro w₀ hw₀ t
    by_contra hle; push Not at hle
    have hzero : s31cStripFlowVec δ₀ ε (VF.globalFlow 0 t w₀) = 0 := by
      unfold s31cStripFlowVec
      rw [s31cStripFlowCutoff_zero_of_u_le hδ₀0 hle, zero_smul]
    have hstay := hFlow_fix_of_zero (VF.globalFlow 0 t w₀) hzero t
    have heq : VF.globalFlow 0 t w₀ = w₀ :=
      (VF.flowHomeo 0 t).injective (by simpa [CompactVectorField.flowHomeo_apply] using hstay)
    rw [heq] at hle; linarith
  have hFlow_u_mono : ∀ (w₀ : Euc 2), δ₀ / 2 < w₀ 0 →
      Monotone (fun t : ℝ => (VF.globalFlow 0 t w₀) 0) := by
    intro w₀ hw₀
    refine monotone_of_deriv_nonneg ?_ ?_
    · exact fun t => ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        (VF.globalFlow_hasDerivAt 0 t w₀)).differentiableAt
    · intro t
      have hd : HasDerivAt (fun τ => (VF.globalFlow 0 τ w₀) 0)
          ((VF.V t (VF.globalFlow 0 t w₀)) 0) t :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
          (VF.globalFlow_hasDerivAt 0 t w₀)
      rw [hd.deriv]
      change s31cStripFlowCutoff δ₀ ε (VF.globalFlow 0 t w₀) * (VF.globalFlow 0 t w₀) 0 ≥ 0
      exact mul_nonneg (s31cStripFlowCutoff_bounds δ₀ ε _).1 (by linarith [hFlow_u_gt_half w₀ hw₀ t])
  have hHv_u_ge : ∀ t : ℝ, 0 ≤ t → ∀ v : Euc 2,
      δ₀ ≤ v 0 - s31cParTorusStripG (v 1) →
      δ₀ ≤ (H_v t v) 0 - s31cParTorusStripG ((H_v t v) 1) := by
    intro t ht v hv
    have h0 : (s31cStripCoord v) 0 = v 0 - s31cParTorusStripG (v 1) := rfl
    have hgt : δ₀ / 2 < (s31cStripCoord v) 0 := by linarith
    have hm := hFlow_u_mono (s31cStripCoord v) hgt ht
    dsimp only at hm
    rw [VF.globalFlow_self] at hm
    have hcoord : (H_v t v) 0 - s31cParTorusStripG ((H_v t v) 1) =
        (VF.globalFlow 0 t (s31cStripCoord v)) 0 := by
      dsimp only [H_v, s31cStripCoordInv]; simp
    rw [hcoord]; linarith
  have hHv_exit : ∀ v : Euc 2, δ₀ ≤ v 0 - s31cParTorusStripG (v 1) → 1 < ‖H_v (4 / δ₀) v‖ := by
    intro v hv
    set T : ℝ := 4 / δ₀
    have hT0 : 0 < T := by positivity
    set w : ℝ → Euc 2 := fun t => VF.globalFlow 0 t (s31cStripCoord v)
    set R : ℝ → ℝ := fun t => (w t 0 + s31cParTorusStripG (w t 1)) ^ 2 + (w t 1) ^ 2
    have hR_eq : ∀ t : ℝ, R t = ‖H_v t v‖ ^ 2 := fun t => by
      dsimp only [R, H_v, w]
      have h := EuclideanSpace.norm_sq_eq (s31cStripCoordInv (VF.globalFlow 0 t (s31cStripCoord v)))
      rw [Fin.sum_univ_two] at h
      have h0 : (s31cStripCoordInv (VF.globalFlow 0 t (s31cStripCoord v))) 0 =
          (VF.globalFlow 0 t (s31cStripCoord v)) 0 + s31cParTorusStripG ((VF.globalFlow 0 t (s31cStripCoord v)) 1) := rfl
      have h1 : (s31cStripCoordInv (VF.globalFlow 0 t (s31cStripCoord v))) 1 =
          (VF.globalFlow 0 t (s31cStripCoord v)) 1 := rfl
      rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
      exact h.symm
    have hw_u_ge : ∀ t : ℝ, 0 ≤ t → δ₀ ≤ w t 0 := fun t ht => by
      have hgt : δ₀ / 2 < (s31cStripCoord v) 0 := by change δ₀ / 2 < v 0 - s31cParTorusStripG (v 1); linarith
      have hm := hFlow_u_mono (s31cStripCoord v) hgt ht
      dsimp only at hm
      rw [VF.globalFlow_self] at hm
      exact le_trans hv hm
    have hR_deriv : ∀ t : ℝ, HasDerivAt R
        (s31cStripFlowCutoff δ₀ ε (w t) *
          (2 * (w t 0 + s31cParTorusStripG (w t 1)) *
            (w t 0 + deriv s31cParTorusStripG (w t 1) *
              ((1 - Real.smoothTransition (4 * (w t 0 + s31cParTorusStripG (w t 1)))) * w t 1)) +
          2 * w t 1 *
            ((1 - Real.smoothTransition (4 * (w t 0 + s31cParTorusStripG (w t 1)))) * w t 1))) t := by
      intro t
      have hw0_d : HasDerivAt (fun τ => w τ 0)
          (s31cStripFlowCutoff δ₀ ε (w t) * w t 0) t := by
        have h1 : HasDerivAt (fun τ => w τ 0) ((VF.V t (w t)) 0) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
            (VF.globalFlow_hasDerivAt 0 t (s31cStripCoord v))
        exact h1.congr_deriv (by simp [VF, s31cStripFlowVec])
      have hw1_d : HasDerivAt (fun τ => w τ 1)
          (s31cStripFlowCutoff δ₀ ε (w t) *
            ((1 - Real.smoothTransition (4 * (w t 0 + s31cParTorusStripG (w t 1)))) * w t 1)) t := by
        have h1 : HasDerivAt (fun τ => w τ 1) ((VF.V t (w t)) 1) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
            (VF.globalFlow_hasDerivAt 0 t (s31cStripCoord v))
        exact h1.congr_deriv (by simp [VF, s31cStripFlowVec])
      have hg_d : HasDerivAt (fun τ => s31cParTorusStripG (w τ 1))
          (deriv s31cParTorusStripG (w t 1) *
            (s31cStripFlowCutoff δ₀ ε (w t) *
              ((1 - Real.smoothTransition (4 * (w t 0 + s31cParTorusStripG (w t 1)))) * w t 1))) t := by
        have hgd : HasDerivAt s31cParTorusStripG (deriv s31cParTorusStripG (w t 1)) (w t 1) :=
          (contDiff_s31cParTorusStripG.differentiable (by simp) (w t 1)).hasDerivAt
        exact show HasDerivAt (s31cParTorusStripG ∘ fun τ => w τ 1) _ t from hgd.comp t hw1_d
      have hx_d := hw0_d.add hg_d
      have hsq_d := (hx_d.pow 2).add (hw1_d.pow 2)
      refine hsq_d.congr_deriv ?_; dsimp only [Pi.add_apply]; ring
    by_contra hle; push Not at hle
    have hRT_le : R T ≤ 1 := by rw [hR_eq T]; nlinarith [norm_nonneg (H_v T v)]
    -- Step A: `R t ≤ 1` for ALL `t ∈ [0, T]` (barrier argument: if `R t₁ > 1`, first entry `t₂` into `{R ≤ 1}` has `R' ≥ 0` on `[t₁, t₂]`)!
    have hR_le_all : ∀ t ∈ Set.Icc (0 : ℝ) T, R t ≤ 1 := by
      intro t₁ ht₁
      by_contra hgt1; push Not at hgt1
      let S_hit : Set ℝ := {t ∈ Set.Icc t₁ T | R t ≤ 1}
      have hS_ne : S_hit.Nonempty := ⟨T, ⟨ht₁.2, le_rfl⟩, hRT_le⟩
      have hR_cont : Continuous R :=
        continuous_iff_continuousAt.mpr fun t => (hR_deriv t).continuousAt
      have hS_cl : IsClosed S_hit := isClosed_Icc.inter (isClosed_le hR_cont continuous_const)
      have hS_bdd : BddBelow S_hit := ⟨t₁, fun _ h => h.1.1⟩
      let t₂ : ℝ := sInf S_hit
      have ht₂_mem : t₂ ∈ S_hit := hS_cl.csInf_mem hS_ne hS_bdd
      have ht₁_lt_t₂ : t₁ < t₂ :=
        lt_of_le_of_ne ht₂_mem.1.1 fun heq => by linarith [heq ▸ ht₂_mem.2]
      have hR_ge_on : ∀ t ∈ Set.Icc t₁ t₂, 1 ≤ R t := by
        intro t ht
        rcases ht.2.eq_or_lt with rfl | hlt
        · by_contra hlt1; push Not at hlt1
          -- `R t₂ < 1` contradicts `t₂ = sInf S_hit` because `R` is continuous and `t₁ < t₂`!
          have hopen : IsOpen {s : ℝ | R s < 1} := isOpen_lt hR_cont continuous_const
          obtain ⟨δ_s, hδs0, hδs_sub⟩ := Metric.isOpen_iff.mp hopen t₂ hlt1
          let t' : ℝ := max t₁ (t₂ - δ_s / 2)
          have ht'_lt : t' < t₂ := max_lt ht₁_lt_t₂ (by linarith)
          have ht'_mem : t' ∈ S_hit := by
            refine ⟨⟨le_max_left _ _, ht'_lt.le.trans ht₂_mem.1.2⟩, (hδs_sub ?_).le⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [le_max_right t₁ (t₂ - δ_s / 2)]
          linarith [csInf_le hS_bdd ht'_mem]
        · by_contra hlt1; push Not at hlt1
          have ht_mem : t ∈ S_hit := ⟨⟨ht.1, hlt.le.trans ht₂_mem.1.2⟩, hlt1.le⟩
          linarith [csInf_le hS_bdd ht_mem]
      have hR_mono : MonotoneOn R (Set.Icc t₁ t₂) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hR_cont.continuousOn
          (fun t _ => (hR_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
        have ht_icc : t ∈ Set.Icc t₁ t₂ := interior_subset ht
        rw [(hR_deriv t).deriv]
        have hu_pos : 0 < w t 0 := lt_of_lt_of_le hδ₀0 (hw_u_ge t (ht₁.1.trans ht_icc.1))
        exact mul_nonneg (s31cStripFlowCutoff_bounds δ₀ ε (w t)).1
          (s31c_stripFlow_radial_deriv_pos hu_pos (hR_ge_on t ht_icc)).le
      have hle_12 : R t₁ ≤ R t₂ := hR_mono ⟨le_rfl, ht₁_lt_t₂.le⟩ ⟨ht₁_lt_t₂.le, le_rfl⟩ ht₁_lt_t₂.le
      linarith [ht₂_mem.2]
    -- Step B: On `[0, T]`, `ψ_cut(w t) = 1` so `u'(t) = u(t) ≥ δ₀` ⇒ `w T 0 ≥ δ₀ + 4 > 4`, contradicting `R T ≤ 1`!
    have hcut_one : ∀ t ∈ Set.Icc (0 : ℝ) T, s31cStripFlowCutoff δ₀ ε (w t) = 1 := by
      intro t ht
      refine s31cStripFlowCutoff_one_of_mem hδ₀0 hε0 (hw_u_ge t ht.1) ?_
      have h1 : ‖H_v t v‖ ^ 2 ≤ 1 := by rw [← hR_eq t]; exact hR_le_all t ht
      have h2 : ‖H_v t v‖ ≤ 1 := by nlinarith [norm_nonneg (H_v t v)]
      linarith
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (f := fun t => w t 0) (C := δ₀)
      (convex_Icc 0 T)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        ((VF.globalFlow_continuous 0).comp (continuous_id.prodMk continuous_const))).continuousOn
      (fun t _ => ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        (VF.globalFlow_hasDerivAt 0 t (s31cStripCoord v))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht_icc : t ∈ Set.Icc (0 : ℝ) T := interior_subset ht
        have hd : HasDerivAt (fun τ => w τ 0) ((VF.V t (w t)) 0) t :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
            (VF.globalFlow_hasDerivAt 0 t (s31cStripCoord v))
        rw [hd.deriv]
        change δ₀ ≤ s31cStripFlowCutoff δ₀ ε (w t) * w t 0
        rw [hcut_one t ht_icc, one_mul]
        exact hw_u_ge t ht_icc.1)
      0 ⟨le_rfl, hT0.le⟩ T ⟨hT0.le, le_rfl⟩ hT0.le
    have hδT : δ₀ * (T - 0) = 4 := by dsimp only [T]; field_simp [hδ₀0.ne']; ring
    have hw0_eq : w 0 0 = v 0 - s31cParTorusStripG (v 1) := by dsimp only [w]; rw [VF.globalFlow_self]; rfl
    have hwT_gt : 4 < w T 0 := by linarith
    have hxT_le : |w T 0 + s31cParTorusStripG (w T 1)| ≤ 1 := by
      have : (w T 0 + s31cParTorusStripG (w T 1)) ^ 2 ≤ (1 : ℝ) ^ 2 := by nlinarith [sq_nonneg (w T 1)]
      exact abs_le_of_sq_le_sq this zero_le_one
    have hgT_b := s31cParTorusStripG_bounds (w T 1)
    linarith [(abs_le.mp hxT_le).2, hgT_b.1]
  exact ⟨H_v, hHv_cont, hHv_0, hHv_fix, hHv_u_ge, hHv_inv_ball, hHv_inv_closed, hHv_exit⟩

end StripFlow2D

/-! ## Section 3: 4D Ambient Flow Pushout & Wall-Avoiding Seam Path -/

section FlowPushout4DAndGoodPath

private lemma s31c_norm_euc2ProdToEuc4_sq (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, WithLp.ofLp_toLp]
  ring

private lemma s31c_euc2ProdToEuc4_sub (a₁ b₁ a₂ b₂ : Euc 2) :
    euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂) = euc2ProdToEuc4 (a₁ - a₂, b₁ - b₂) := by
  ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]

private lemma s31c_r2bTorusUnpackTheta_norm {z : Euc4} (hz : z ∈ r2bTorusUnpackDom) :
    ‖r2bTorusUnpackTheta z‖ = 1 := by
  unfold r2bTorusUnpackTheta
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]

private lemma s31c_r2bTorusUnpackPhi_norm {z : Euc4} (hz : z ∈ r2bTorusUnpackDom) :
    ‖r2bTorusUnpackPhi z‖ = 1 := by
  unfold r2bTorusUnpackPhi
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.2)]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: generic continuous self-push of `f : Euc 2 → M` inside an injective smooth immersion
chart `G : Euc4 → M` on compact `K_supp ⊆ UG`, via a continuous map `Ψ : Euc4 → Euc4` preserving
`K_supp` and fixing `K_supp \ V_supp` (for open `V_supp ⊆ K_supp`). -/
lemma s31c_push_in_immersion_chart
    {G : Euc4 → M} {UG K_supp V_supp : Set Euc4}
    (hUG_open : IsOpen UG) (hKcpt : IsCompact K_supp) (hKU : K_supp ⊆ UG)
    (hVopen : IsOpen V_supp) (hVK : V_supp ⊆ K_supp)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_inj : Set.InjOn G K_supp)
    {Ψ : Euc4 → Euc4} (hΨ_cont : ContinuousOn Ψ K_supp)
    (hΨ_maps : ∀ z ∈ K_supp, Ψ z ∈ K_supp)
    (hΨ_id : ∀ z ∈ K_supp, z ∉ V_supp → Ψ z = z)
    {S : Set (Euc 2)} {f : Euc 2 → M} (hf_cont : ContinuousOn f S) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' S ∧
      (∀ p, ∀ z ∈ K_supp, f p = G z → f' p = G (Ψ z)) ∧
      (∀ p, f p ∉ G '' V_supp → f' p = f p) := by
  classical
  have : CompactSpace K_supp := isCompact_iff_compactSpace.mp hKcpt
  let gMap : K_supp → G '' K_supp := fun z => ⟨G z.1, z.1, z.2, rfl⟩
  have hg_cont : Continuous gMap :=
    Continuous.subtype_mk
      ((hG_cd.continuousOn.mono hKU).comp_continuous continuous_subtype_val fun z => z.2) _
  have hg_bij : Function.Bijective gMap := by
    refine ⟨fun a b hab => Subtype.ext (hG_inj a.2 b.2 (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨_, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  let eG : K_supp ≃ G '' K_supp := Equiv.ofBijective gMap hg_bij
  let hG : K_supp ≃ₜ G '' K_supp := Continuous.homeoOfEquivCompactToT2 (f := eG) hg_cont
  have hG_inv_eq : ∀ z (hz : z ∈ K_supp), (hG.symm ⟨G z, z, hz, rfl⟩).1 = z := fun z hz => by
    have := hG.symm_apply_apply ⟨z, hz⟩; exact congrArg Subtype.val this
  let f' : Euc 2 → M := fun p =>
    if h : f p ∈ G '' K_supp then G (Ψ (hG.symm ⟨f p, h⟩).1) else f p
  have hf'_on : ∀ p, ∀ z ∈ K_supp, f p = G z → f' p = G (Ψ z) := fun p z hz hp => by
    have hmem : f p ∈ G '' K_supp := ⟨z, hz, hp.symm⟩
    dsimp only [f']; rw [dite_eq_left hmem]
    have hsub : (⟨f p, hmem⟩ : G '' K_supp) = ⟨G z, z, hz, rfl⟩ := Subtype.ext hp
    rw [hsub, hG_inv_eq z hz]
  have hf'_out : ∀ p, f p ∉ G '' V_supp → f' p = f p := fun p hnot => by
    by_cases hmem : f p ∈ G '' K_supp
    · rcases hmem with ⟨z, hz, hp⟩
      rw [hf'_on p z hz hp.symm, hΨ_id z hz (fun hzV => hnot ⟨z, hzV, hp⟩), hp]
    · dsimp only [f']; rw [dite_eq_right hmem]
  have hGK_cl : IsClosed (G '' K_supp) :=
    (hKcpt.image_of_continuousOn (hG_cd.continuousOn.mono hKU)).isClosed
  have hGV_open : IsOpen (G '' V_supp) :=
    r2b_open_image_of_local_diffeo hUG_open hVopen (hVK.trans hKU) hG_cd hG_bij
  have hcont : ContinuousOn f' S := by
    rw [continuousOn_iff_continuous_restrict]
    let C₁ : Set S := {p | f p.1 ∈ G '' K_supp}
    let C₂ : Set S := {p | f p.1 ∉ G '' V_supp}
    have hC₁_cl : IsClosed C₁ :=
      hGK_cl.preimage (continuousOn_iff_continuous_restrict.mp hf_cont)
    have hC₂_cl : IsClosed C₂ :=
      hGV_open.isClosed_compl.preimage (continuousOn_iff_continuous_restrict.mp hf_cont)
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext p; simp only [C₁, C₂, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      by_cases h : f p.1 ∈ G '' V_supp
      · exact Or.inl (Set.image_mono hVK h)
      · exact Or.inr h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁_cl hC₂_cl
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun p : C₁ => G (Ψ (hG.symm ⟨f p.1.1, p.2⟩).1)) :=
        (hG_cd.continuousOn.mono hKU).comp_continuous
          (hΨ_cont.comp_continuous
            (continuous_subtype_val.comp (hG.symm.continuous.comp
              (Continuous.subtype_mk ((continuousOn_iff_continuous_restrict.mp hf_cont).comp continuous_subtype_val) _)))
            fun p => (hG.symm ⟨f p.1.1, p.2⟩).2)
          fun p => hΨ_maps _ (hG.symm ⟨f p.1.1, p.2⟩).2
      exact h1.congr fun p => by
        have hp2 : f p.1.1 ∈ G '' K_supp := p.2
        change G (Ψ (hG.symm ⟨f p.1.1, hp2⟩).1) = f' p.1.1
        dsimp only [f']; rw [dif_pos hp2]
    · exact ((continuousOn_iff_continuous_restrict.mp hf_cont).continuousOn).congr fun p hp =>
        hf'_out p.1 hp
  exact ⟨f', hcont, hf'_on, hf'_out⟩

/-- Signed angle coordinate `arcsin (-((swarmPuncDiskDiffeo2D θ) 1))` around the antipode `-e₀`. -/
def s31cThetaAntiAngle (θ : Euc 2) : ℝ :=
  Real.arcsin (-((swarmPuncDiskDiffeo2D.toEquiv θ) 1))

/-- Globally continuous clamped angular distance `∈ [0, 1/2]` to the antipode `-e₀` in
`swarmPuncDiskDiffeo2D`-coordinates (`≤ a` iff `u 0 ≤ 0 ∧ |arcsin (-u 1)| ≤ a`, for `a < 1/2`). -/
def s31cThetaAbsAntiAngle (θ : Euc 2) : ℝ :=
  if (swarmPuncDiskDiffeo2D.toEquiv θ) 0 ≤ 0 then min (1 / 2 : ℝ) |s31cThetaAntiAngle θ| else 1 / 2

lemma continuousOn_s31cThetaAbsAntiAngle :
    ContinuousOn s31cThetaAbsAntiAngle (Metric.sphere (0 : Euc 2) 1) := by
  have hd_c : Continuous (fun θ : Euc 2 => swarmPuncDiskDiffeo2D.toEquiv θ) :=
    swarmPuncDiskDiffeo2D.contDiff_toFun.continuous
  have hraw_c : Continuous s31cThetaAntiAngle :=
    Real.continuous_arcsin.comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hd_c).neg)
  have hx_c : Continuous (fun θ : Euc 2 => (swarmPuncDiskDiffeo2D.toEquiv θ) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hd_c
  rw [continuousOn_iff_continuous_domRestrict]
  let S₁ : Set (Metric.sphere (0 : Euc 2) 1) := {θ | (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0}
  let S₂ : Set (Metric.sphere (0 : Euc 2) 1) := {θ | 0 ≤ (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0}
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext θ; simp only [S₁, S₂, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le (hx_c.comp continuous_subtype_val) continuous_const)
    (isClosed_le continuous_const (hx_c.comp continuous_subtype_val))
  · exact (continuous_const.min (hraw_c.comp continuous_subtype_val).abs).continuousOn.congr fun θ hθ => by
      change s31cThetaAbsAntiAngle θ.1 = min (1 / 2 : ℝ) |s31cThetaAntiAngle θ.1|
      unfold s31cThetaAbsAntiAngle; exact ite_eq_left hθ
  · exact continuous_const.continuousOn.congr fun θ hθ => by
      change s31cThetaAbsAntiAngle θ.1 = (1 / 2 : ℝ)
      unfold s31cThetaAbsAntiAngle
      by_cases h0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0
      · rw [ite_eq_left h0]
        have heq0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 = 0 := le_antisymm h0 hθ
        have hn : ‖swarmPuncDiskDiffeo2D.toEquiv θ.1‖ = 1 := by
          rw [norm_swarmPuncDiskDiffeo2D, mem_sphere_zero_iff_norm.mp θ.2]
        have hsq : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ^ 2 +
            (swarmPuncDiskDiffeo2D.toEquiv θ.1) 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq (swarmPuncDiskDiffeo2D.toEquiv θ.1)
          rw [Fin.sum_univ_two, hn] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
        rw [heq0, zero_pow two_ne_zero, zero_add] at hsq
        have ha1 : |(swarmPuncDiskDiffeo2D.toEquiv θ.1) 1| = 1 := by
          rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
        have hraw_eq : |s31cThetaAntiAngle θ.1| = Real.pi / 2 := by
          unfold s31cThetaAntiAngle
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha1 with h | h <;>
            simp [h, Real.arcsin_one, Real.arcsin_neg, abs_of_pos (half_pos Real.pi_pos)]
        rw [hraw_eq, min_eq_left (by linarith [Real.pi_gt_three])]
      · exact ite_eq_right h0

lemma s31c_theta_eq_rotAnti_of_absAntiAngle_le {θ : BoundaryS1} {a : ℝ} (ha : a < 1 / 2)
    (h : s31cThetaAbsAntiAngle θ.1 ≤ a) :
    (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 < 0 ∧
    |s31cThetaAntiAngle θ.1| ≤ a ∧
    swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D (s31cThetaAntiAngle θ.1) torusAntiE0 := by
  have hx_le : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 := by
    by_contra hgt; push Not at hgt
    have heq : s31cThetaAbsAntiAngle θ.1 = 1 / 2 := ite_eq_right (not_le.mpr hgt)
    linarith
  have hmin : min (1 / 2 : ℝ) |s31cThetaAntiAngle θ.1| ≤ a := by
    simpa [s31cThetaAbsAntiAngle, hx_le] using h
  have habs : |s31cThetaAntiAngle θ.1| ≤ a := by
    rcases le_total (1 / 2 : ℝ) |s31cThetaAntiAngle θ.1| with hm | hm
    · rw [min_eq_left hm] at hmin; linarith
    · rwa [min_eq_right hm] at hmin
  have hpi := Real.pi_gt_three
  have hcos_pos : 0 < Real.cos (s31cThetaAntiAngle θ.1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hn : ‖swarmPuncDiskDiffeo2D.toEquiv θ.1‖ = 1 := by
    rw [norm_swarmPuncDiskDiffeo2D, norm_eq_one_of_boundaryS1 θ]
  have hy_le : |(swarmPuncDiskDiffeo2D.toEquiv θ.1) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmPuncDiskDiffeo2D.toEquiv θ.1) (1 : Fin 2)).trans_eq hn
  have hsin : Real.sin (s31cThetaAntiAngle θ.1) = -((swarmPuncDiskDiffeo2D.toEquiv θ.1) 1) :=
    Real.sin_arcsin (by linarith [(abs_le.mp hy_le).2]) (by linarith [(abs_le.mp hy_le).1])
  have hsq : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ^ 2 +
      (swarmPuncDiskDiffeo2D.toEquiv θ.1) 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (swarmPuncDiskDiffeo2D.toEquiv θ.1)
    rw [Fin.sum_univ_two, hn] at this; simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hcs := Real.cos_sq_add_sin_sq (s31cThetaAntiAngle θ.1)
  have hsin2 : Real.sin (s31cThetaAntiAngle θ.1) ^ 2 = (swarmPuncDiskDiffeo2D.toEquiv θ.1) 1 ^ 2 := by
    rw [hsin, neg_sq]
  have hx_eq : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 = -Real.cos (s31cThetaAntiAngle θ.1) := by
    have : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ^ 2 = Real.cos (s31cThetaAntiAngle θ.1) ^ 2 := by linarith
    nlinarith
  refine ⟨by linarith, habs, ?_⟩
  ext i; fin_cases i
  · simp [rotAngle2D_torusAntiE0, hx_eq]
  · simp [rotAngle2D_torusAntiE0]; linarith

lemma s31c_absAntiAngle_of_rotAnti {θ : BoundaryS1} {a : ℝ} (ha : |a| < 1 / 2)
    (heq : swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D a torusAntiE0) :
    s31cThetaAntiAngle θ.1 = a ∧ s31cThetaAbsAntiAngle θ.1 = |a| := by
  have hpi := Real.pi_gt_three
  have hcos_pos : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp ha).1], by linarith [(abs_lt.mp ha).2]⟩
  have hx0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 := by
    rw [heq]; simp [rotAngle2D_torusAntiE0]; linarith
  have hraw : s31cThetaAntiAngle θ.1 = a := by
    unfold s31cThetaAntiAngle; rw [heq]
    simp only [rotAngle2D_torusAntiE0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith [(abs_lt.mp ha).1]) (by linarith [(abs_lt.mp ha).2])
  exact ⟨hraw, by unfold s31cThetaAbsAntiAngle; rw [ite_eq_left hx0, hraw, min_eq_right ha.le]⟩

/-- Pinch-angle thresholds `0 < α₀ < α₀' < α₁_mid < α₁ < α_s < 1/4` for `swarmNarrowPinchAngle ρ`. -/
lemma s31c_exists_pinch_thresholds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ α₀ α₀' α₁_mid α₁ α_s : ℝ,
      0 < α₀ ∧ α₀ < α₀' ∧ α₀' < α₁_mid ∧ α₁_mid < α₁ ∧ α₁ < α_s ∧ α_s < 1 / 4 ∧
      swarmNarrowPinchAngle ρ α₀ = 1 / 10 ∧
      swarmNarrowPinchAngle ρ α₀' = 1 / 9 ∧
      swarmNarrowPinchAngle ρ α₁_mid = 1251 / 10000 ∧
      swarmNarrowPinchAngle ρ α₁ = 1253 / 10000 ∧
      swarmNarrowPinchAngle ρ α_s = 1256 / 10000 := by
  have hcont : Continuous (swarmNarrowPinchAngle ρ) :=
    contDiff_swarmNarrowPinchAngle.continuous.comp (continuous_const.prodMk continuous_id)
  have hsm : StrictMono (swarmNarrowPinchAngle ρ) := swarmNarrowPinchAngle_strictMono hρ0 hρ1
  have h0 : swarmNarrowPinchAngle ρ 0 = 0 := by
    rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
  have hq : (1258 / 10000 : ℝ) < swarmNarrowPinchAngle ρ (1 / 4) :=
    r2b_swarmNarrowPinchAngle_quarter_gt hρ0.le hρ1
  have hpick : ∀ y : ℝ, 0 < y → y < 1258 / 10000 →
      ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ swarmNarrowPinchAngle ρ a = y := fun y hy0 hy1 =>
    intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨α₀, _, hα₀⟩ := hpick (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨α₀', _, hα₀'⟩ := hpick (1 / 9) (by norm_num) (by norm_num)
  obtain ⟨α₁_mid, _, hα₁m⟩ := hpick (1251 / 10000) (by norm_num) (by norm_num)
  obtain ⟨α₁, _, hα₁⟩ := hpick (1253 / 10000) (by norm_num) (by norm_num)
  obtain ⟨α_s, _, hαs⟩ := hpick (1256 / 10000) (by norm_num) (by norm_num)
  exact ⟨α₀, α₀', α₁_mid, α₁, α_s,
    hsm.lt_iff_lt.mp (by rw [h0, hα₀]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₀, hα₀']; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₀', hα₁m]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₁m, hα₁]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₁, hαs]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hαs]; linarith),
    hα₀, hα₀', hα₁m, hα₁, hαs⟩

/-- Piecewise-linear outward 1D stretch fixing `[0, α₀]` and `[α_s, ∞)` and mapping `[α₀', α_s]`
into `[α₁, α_s]`. -/
def s31cStretch1D (α₀ α₀' α₁ α_s t : ℝ) : ℝ :=
  if t ≤ α₀ then t
  else if t ≤ α₀' then α₀ + (α₁ - α₀) / (α₀' - α₀) * (t - α₀)
  else if t ≤ α_s then α₁ + (α_s - α₁) / (α_s - α₀') * (t - α₀')
  else t

lemma continuous_s31cStretch1D {α₀ α₀' α₁ α_s : ℝ}
    (h1 : α₀ < α₀') (h2 : α₀' < α₁) (h3 : α₁ < α_s) :
    Continuous (s31cStretch1D α₀ α₀' α₁ α_s) := by
  have hd1 : α₀' - α₀ ≠ 0 := by linarith
  have hd2 : α_s - α₀' ≠ 0 := by linarith
  have hc3 : Continuous (fun t => if t ≤ α_s then α₁ + (α_s - α₁) / (α_s - α₀') * (t - α₀') else t) := by
    refine Continuous.if_le ?_ continuous_id continuous_id continuous_const fun t ht => ?_
    · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    · rw [ht]; field_simp [hd2]; ring
  have hc2 : Continuous (fun t =>
      if t ≤ α₀' then α₀ + (α₁ - α₀) / (α₀' - α₀) * (t - α₀)
      else if t ≤ α_s then α₁ + (α_s - α₁) / (α_s - α₀') * (t - α₀') else t) := by
    refine Continuous.if_le ?_ hc3 continuous_id continuous_const fun t ht => ?_
    · exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
    · rw [ht, ite_eq_left (by linarith : α₀' ≤ α_s)]; field_simp [hd1]; ring
  refine Continuous.if_le continuous_id hc2 continuous_id continuous_const fun t ht => ?_
  rw [ht, ite_eq_left h1.le]; ring

lemma s31cStretch1D_props {α₀ α₀' α₁ α_s : ℝ}
    (h1 : α₀ < α₀') (h2 : α₀' < α₁) (h3 : α₁ < α_s) (t : ℝ) :
    t ≤ s31cStretch1D α₀ α₀' α₁ α_s t ∧
    (t ≤ α₀ → s31cStretch1D α₀ α₀' α₁ α_s t = t) ∧
    (α_s ≤ t → s31cStretch1D α₀ α₀' α₁ α_s t = t) ∧
    (t ≤ α_s → s31cStretch1D α₀ α₀' α₁ α_s t ≤ α_s) ∧
    (α₀' < t → α₁ < s31cStretch1D α₀ α₀' α₁ α_s t) := by
  have hd1 : 0 < α₀' - α₀ := by linarith
  have hd2 : 0 < α_s - α₀' := by linarith
  unfold s31cStretch1D
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with c1 c2 c3
    · exact le_rfl
    · have hslope : 1 ≤ (α₁ - α₀) / (α₀' - α₀) := (one_le_div hd1).mpr (by linarith)
      nlinarith
    · have hval : α₁ + (α_s - α₁) / (α_s - α₀') * (t - α₀') - t =
          (α₁ - α₀') * (α_s - t) / (α_s - α₀') := by field_simp [hd2.ne']; ring
      have hnn : 0 ≤ (α₁ - α₀') * (α_s - t) / (α_s - α₀') :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hd2.le
      linarith
    · exact le_rfl
  · intro ht; rw [ite_eq_left ht]
  · intro ht
    split_ifs with c1 c2 c3
    · rfl
    · linarith
    · have hteq : t = α_s := le_antisymm c3 ht
      rw [hteq]; field_simp [hd2.ne']; ring
    · rfl
  · intro ht
    split_ifs with c1 c2
    · exact ht
    · have hle : (α₁ - α₀) / (α₀' - α₀) * (t - α₀) ≤ α₁ - α₀ := by
        have h1' : t - α₀ ≤ α₀' - α₀ := by linarith
        have := mul_le_mul_of_nonneg_left h1' (div_nonneg (by linarith : 0 ≤ α₁ - α₀) hd1.le)
        rwa [div_mul_cancel₀ _ hd1.ne'] at this
      linarith
    · have hle : (α_s - α₁) / (α_s - α₀') * (t - α₀') ≤ α_s - α₁ := by
        have h1' : t - α₀' ≤ α_s - α₀' := by linarith
        have := mul_le_mul_of_nonneg_left h1' (div_nonneg (by linarith : 0 ≤ α_s - α₁) hd2.le)
        rwa [div_mul_cancel₀ _ hd2.ne'] at this
      linarith
  · intro ht
    rw [ite_eq_right (by linarith : ¬ t ≤ α₀), ite_eq_right (not_le.mpr ht)]
    split_ifs with c3
    · have : 0 < (α_s - α₁) / (α_s - α₀') * (t - α₀') :=
        mul_pos (div_pos (by linarith) hd2) (by linarith)
      linarith
    · linarith

set_option maxHeartbeats 2400000 in
/-- **4D Ambient `v6StepDKbB`-Free Wall-Clearing Pushout (`s31c_parTorus_badTheta_flow_pushout_4d`)**:
Combines Step 1A (monotone `θ`-slide on `[α₀, α_s]`, emptying `[α₀', α₁]` of wall-hitting points)
and Step 1B (our 2D `CompactVectorField` strip-clearing flow `s31c_exists_strip_flow_2d` gated on
`[0, α₁]`!) to push ANY `v6StepDKbB`-free continuous map `f₀` on `parabLens2D` completely off
`T '' ({s31cThetaAbsAntiAngle θ ≤ α₁_mid} × S¹ × ClosedD2)` while:
- fixing `parabLensBdry2D`,
- staying 100% disjoint from `K_avoid ∪ v6StepDKbB Qv` and inside `U_shell`,
- guaranteeing that EVERY `θ` with `s31cThetaAbsAntiAngle θ ≥ α₁_mid` has its entire `(1 + 2 * ε)`
  normal collar 100% disjoint from `v6StepDKbB Qv`! -/
theorem s31c_parTorus_badTheta_flow_pushout_4d
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hbasisA hbasisB)
    (hkind_eq : S1.kind l j = .parallelTorus m sgn α ρ_par hα hρ0 hρ hbasisA hbasisB)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    {f₀ : Euc 2 → M} (hf₀_cont : ContinuousOn f₀ parabLens2D)
    (hf₀_avoid : Disjoint (f₀ '' parabLens2D) (K_avoid ∪ v6StepDKbB Qv))
    (hf₀_shell : f₀ '' parabLens2D ⊆ U_shell)
    (hTorExt_avoid : Disjoint
      ((S1.t l).torusMap j '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
        ({q : BoundaryS1 × BoundaryS1 |
            (7 / 16 : ℝ) ^ 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ Set.univ)))
      K_avoid)
    (hTorExt_shell :
      (S1.t l).torusMap j '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
        ({q : BoundaryS1 × BoundaryS1 |
            (7 / 16 : ℝ) ^ 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ Set.univ)) ⊆
      U_shell)
    (hTorExt_bdry : Disjoint (f₀ '' parabLensBdry2D)
      ((S1.t l).torusMap j '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
        ({q : BoundaryS1 × BoundaryS1 |
            (7 / 16 : ℝ) ^ 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ Set.univ)))) :
    ∃ (α_cut : ℝ) (f₁ : Euc 2 → M),
      0 < α_cut ∧ α_cut < 1 / 4 ∧
      (1 / 8 : ℝ) < swarmNarrowPinchAngle ρ_par α_cut ∧
      (∀ θ : BoundaryS1, s31cThetaAbsAntiAngle θ.1 ≤ α_cut → (7 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖) ∧
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = f₀ p) ∧
      Disjoint (f₁ '' parabLens2D) (K_avoid ∪ v6StepDKbB Qv) ∧
      f₁ '' parabLens2D ⊆ U_shell ∧
      Disjoint (f₁ '' parabLens2D)
        ((S1.t l).torusMap j ''
          ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
            ({q : BoundaryS1 × BoundaryS1 | s31cThetaAbsAntiAngle q.1.1 ≤ α_cut} ×ˢ Set.univ))) := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hk_kind := hKind l j
  have hk_ext := hExt l j
  rw [hkind_eq] at hk_kind hk_ext
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
  obtain ⟨α₀, α₀', α₁_mid, α₁, α_s, hα₀0, hα01, hα12, hα23, hα34, hαs_q,
    hsn0, hsn0', hsn1m, hsn1, hsns⟩ := s31c_exists_pinch_thresholds hρ0 (by linarith)
  obtain ⟨ε_bB, hεbB0, hεbB8, hbB_nec⟩ :=
    s31c_stage1_parTorus_hit_bB_necessity Qv hLift hCorner_pw S1 hKind hExt l j m sgn α ρ_par
      hα hρ0 hρ hbasisA hbasisB hkind_eq
  let G : Euc4 → M := (S1.t l).torusMap j
  let UG : Set Euc4 := (S1.t l).torusOpenDom j
  have hUG_open : IsOpen UG := (S1.t l).htor_open j
  have hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG := (S1.t l).htor_cd j
  have hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z) := (S1.t l).htor_bij j
  let Q_ext : Set (BoundaryS1 × BoundaryS1) :=
    {q | (7 / 16 : ℝ) ^ 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
  have hQext_sub_punc : Q_ext ⊆ torusPunctured2D := fun q hq => by
    show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
    have hq' : (7 / 16 : ℝ) ^ 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 := hq
    nlinarith
  have hQext_cpt : IsCompact Q_ext :=
    (isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
  -- Every `θ` with `s31cThetaAbsAntiAngle θ.1 ≤ α_s` has `7 / 16 < ‖θ.1 - torusBaseE0‖`!
  have hAbs_gt_716 : ∀ θ : BoundaryS1, s31cThetaAbsAntiAngle θ.1 ≤ α_s →
      (7 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ := by
    intro θ hθ
    obtain ⟨_, habs, heq⟩ := s31c_theta_eq_rotAnti_of_absAntiAngle_le (by linarith) hθ
    have hsm := (swarmNarrowPinchAngle_strictMono hρ0 (by linarith)).monotone
    have hs_le : |swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)| ≤ 1258 / 10000 := by
      rw [abs_le]; constructor
      · have := hsm (abs_le.mp habs).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
      · exact (hsm (abs_le.mp habs).2).trans (by linarith)
    by_contra hle; push Not at hle
    refine r2b_parTorus_theta_not_in_wall_of_near_e0 hρ0 (by linarith) hle hs_le ?_
    rw [heq]
    have ha : rotAngle2D (s31cThetaAntiAngle θ.1) torusAntiE0 =
        rotAngle2D (Real.pi + s31cThetaAntiAngle θ.1) torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
    rw [ha]; exact r2b_swarmNarrowPinchMap_rotAnti (by linarith)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_cont : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  -- Pick `0 < ε ≤ min ε_bB (ε_ext / 3)` so `B_flow := mkT '' (Q_ext × closedBall 0 (1 + ε))` avoids `K_avoid`, `f₀ '' bdry`, stays in `U_shell`!
  let K_ext0 : Set Euc4 := mkT '' (Q_ext ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKext0_eq : K_ext0 =
      (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
        (Q_ext ×ˢ Set.univ) := by
    ext z; constructor
    · rintro ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩; exact ⟨(q, ⟨v, hv⟩), ⟨hq, trivial⟩, rfl⟩
    · rintro ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩; exact ⟨(q, v.1), ⟨hq, v.2⟩, rfl⟩
  have hKext0_cpt : IsCompact K_ext0 := (hQext_cpt.prod (isCompact_closedBall 0 1)).image hmkT_cont
  have hBdry_sub_lens : parabLensBdry2D ⊆ parabLens2D := fun z ⟨h0, h1⟩ => by
    have hsq : z 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0)]
    rcases h1 with h1 | h1 <;> exact ⟨h0, by linarith, by linarith⟩
  have hBdry_cpt : IsCompact parabLensBdry2D := by
    have hcl : IsClosed parabLensBdry2D := by
      have h0 : Continuous (fun z : Euc 2 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have h1 : Continuous (fun z : Euc 2 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      exact (isClosed_le h0.abs continuous_const).inter
        ((isClosed_eq h1 ((h0.pow 2).sub continuous_const)).union
          (isClosed_eq h1 (continuous_const.sub (h0.pow 2))))
    exact isCompact_parabLens2D.of_isClosed_subset hcl hBdry_sub_lens
  have hf₀bdry_cl : IsClosed (f₀ '' parabLensBdry2D) :=
    (hBdry_cpt.image_of_continuousOn (hf₀_cont.mono hBdry_sub_lens)).isClosed
  let U_good : Set M := U_shell ∩ K_avoidᶜ ∩ (f₀ '' parabLensBdry2D)ᶜ
  have hUgood_open : IsOpen U_good := (hU_open.inter hK_cl.isOpen_compl).inter hf₀bdry_cl.isOpen_compl
  let W_good : Set Euc4 := UG ∩ G ⁻¹' U_good
  have hWgood_open : IsOpen W_good := hG_cd.continuousOn.isOpen_inter_preimage hUG_open hUgood_open
  have hKext0_sub_W : K_ext0 ⊆ W_good := by
    intro z hz; rw [hKext0_eq] at hz
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, _⟩, rfl⟩
    refine ⟨(S1.t l).htor_dom j ⟨((θ, φ), v), ⟨hQext_sub_punc hq, trivial⟩, rfl⟩,
      ⟨hTorExt_shell ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩,
       Set.disjoint_left.mp hTorExt_avoid ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩⟩,
      fun hb => Set.disjoint_left.mp hTorExt_bdry hb ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩⟩
  obtain ⟨r_w, hrw0, hrw_sub⟩ := hKext0_cpt.exists_thickening_subset_open hWgood_open hKext0_sub_W
  let ε : ℝ := min (min ε_bB (ε_ext / 3)) (min (r_w / 2) (1 / 16))
  have hε0 : 0 < ε := lt_min (lt_min hεbB0 (by positivity)) (lt_min (half_pos hrw0) (by norm_num))
  have hε_bB : ε ≤ ε_bB := (min_le_left _ _).trans (min_le_left _ _)
  have hε_ext : 2 * ε < ε_ext := by
    have hε_le : ε ≤ ε_ext / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hε_rw : ε ≤ r_w / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_16 : ε ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hT_sub, hT_inj, hT_bB⟩ := hbB_nec ε hε0 hε_bB
  let B_flow : Set Euc4 := mkT '' (Q_ext ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε))
  have hBflow_cpt : IsCompact B_flow :=
    (hQext_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + ε))).image hmkT_cont
  have hBflow_sub_Tcol : B_flow ⊆
      mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    exact ⟨(q, v), ⟨hQext_sub_punc hq, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩
  have hBflow_sub_W : B_flow ⊆ W_good := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    have hv_le : ‖v‖ ≤ 1 + ε := mem_closedBall_zero_iff.mp hv
    by_cases hv1 : ‖v‖ ≤ 1
    · exact hKext0_sub_W ⟨((θ, φ), v), ⟨hq, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    · push Not at hv1
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀_n : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          inv_mul_cancel₀ (by linarith)]
      have hdist : dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v₀) < r_w := by
        rw [dist_eq_norm]
        have hdiff_v : ‖v - v₀‖ = ‖v‖ - 1 := by
          have heq : v - v₀ = ((‖v‖ - 1) * ‖v‖⁻¹) • v := by
            dsimp only [v₀]; rw [sub_mul, one_mul, mul_inv_cancel₀ (by linarith : ‖v‖ ≠ 0), sub_smul, one_smul]
          rw [heq, norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith))),
            mul_assoc, inv_mul_cancel₀ (by linarith), mul_one]
        have hsq : ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀‖ ^ 2 =
            (1 / 16 : ℝ) * ‖v - v₀‖ ^ 2 := by
          have h1 : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
              euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 - v₀ 0)) • θ.1, ((1 / 4 : ℝ) * (v 1 - v₀ 1)) • φ.1) := by
            unfold torusThickMap
            rw [s31c_euc2ProdToEuc4_sub]
            refine congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)
            · dsimp only; rw [← sub_smul]; exact congrArg (· • θ.1)
                (show (1 + (1 / 4 : ℝ) * v 0) - (1 + (1 / 4 : ℝ) * v₀ 0) = (1 / 4 : ℝ) * (v 0 - v₀ 0) by ring)
            · dsimp only; rw [← sub_smul]; exact congrArg (· • φ.1)
                (show (1 + (1 / 4 : ℝ) * v 1) - (1 + (1 / 4 : ℝ) * v₀ 1) = (1 / 4 : ℝ) * (v 1 - v₀ 1) by ring)
          rw [h1, s31c_norm_euc2ProdToEuc4_sq, norm_smul, norm_smul,
            norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
          have hvsq := EuclideanSpace.norm_sq_eq (v - v₀)
          rw [Fin.sum_univ_two] at hvsq
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hvsq
          rw [hvsq]; ring
        have hle_v : ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀‖ ≤ ‖v - v₀‖ := by
          nlinarith [norm_nonneg (torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀), norm_nonneg (v - v₀)]
        linarith
      exact hrw_sub (Metric.mem_thickening_iff.mpr
        ⟨torusThickMap θ.1 φ.1 v₀, ⟨((θ, φ), v₀), ⟨hq, mem_closedBall_zero_iff.mpr hv₀_n.le⟩, rfl⟩, hdist⟩)
  have hBflow_sub_UG : B_flow ⊆ UG := hBflow_sub_Tcol.trans hT_sub
  have hBflow_inj : Set.InjOn G B_flow := hT_inj.mono hBflow_sub_Tcol
  have hBflow_sub_unpack : B_flow ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    have hv_le : ‖v‖ ≤ 1 + ε := mem_closedBall_zero_iff.mp hv
    have hv0 : -4 < v 0 := by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le)).1]
    have hv1 : -4 < v 1 := by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le)).1]
    exact (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1).1
  -- Open interior `V_flow ⊆ B_flow`: `{s31cThetaAbsAntiAngle θ < α_s} × S¹ × ball 0 (1 + ε)`!
  let V_flow : Set Euc4 :=
    r2bTorusUnpackDom ∩ {z | s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z) < α_s ∧
      ‖r2bTorusUnpackV z‖ < 1 + ε}
  have hVflow_open : IsOpen V_flow := by
    have hθ_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm]; exact s31c_r2bTorusUnpackTheta_norm hz
    have hα_cont : ContinuousOn (fun z => s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z)) r2bTorusUnpackDom :=
      continuousOn_s31cThetaAbsAntiAngle.comp continuousOn_r2bTorusUnpackTheta hθ_sph
    have hVeq : V_flow =
        (r2bTorusUnpackDom ∩ (fun z => s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z)) ⁻¹' Set.Iio α_s) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio (1 + ε)) := by
      ext z; simp only [V_flow, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iio]; tauto
    rw [hVeq]
    exact (hα_cont.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio).inter
      ((contDiffOn_r2bTorusUnpackV.continuousOn.norm).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio)
  have hVflow_sub_B : V_flow ⊆ B_flow := by
    intro z ⟨hz_dom, hα_lt, hv_lt⟩
    let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackTheta_norm hz_dom)⟩
    let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackPhi_norm hz_dom)⟩
    have hgt := hAbs_gt_716 θ hα_lt.le
    have hq : (θ, φ) ∈ Q_ext := by
      show (7 / 16 : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
    refine ⟨((θ, φ), r2bTorusUnpackV z), ⟨hq, mem_closedBall_zero_iff.mpr hv_lt.le⟩, ?_⟩
    exact r2bTorusUnpack_reconstruct hz_dom
  -- Helper: exact `v6StepDKbB` characterization on `B_flow` with `s31cThetaAbsAntiAngle θ.1 ≤ α_s`!
  have hBflow_mem_bB_iff : ∀ (θ φ : BoundaryS1) (v : Euc 2),
      s31cThetaAbsAntiAngle θ.1 ≤ α_s → ‖v‖ ≤ 1 + ε →
      (G (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv ↔
        (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)) ^ 2 +
          (α + ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
        v 0 = s31cParTorusStripG (v 1)) := by
    intro θ φ v hθ_le hv_le
    have hgt716 := hAbs_gt_716 θ hθ_le
    have hQ_gt : (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
      nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
    have hq_punc : (θ, φ) ∈ torusPunctured2D := hQext_sub_punc hQ_gt.le
    have hv_lt_ext : ‖v‖ < 1 + ε_ext := by linarith
    have hmap_eq : G (torusThickMap θ.1 φ.1 v) =
        (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v)) :=
      (hExt_eq θ φ v hQ_gt hv_lt_ext).2
    have hv0 : |v 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le).trans_lt (by linarith)
    have hv1 : |v 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le).trans_lt (by linarith)
    obtain ⟨_, ha_le, hu_eq⟩ := s31c_theta_eq_rotAnti_of_absAntiAngle_le (by linarith) hθ_le
    have hpinch_eq : swarmNarrowPinchMap ρ_par (swarmPuncDiskDiffeo2D.toEquiv θ.1) =
        rotAngle2D (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)) torusAntiE0 := by
      rw [hu_eq]
      have ha : rotAngle2D (s31cThetaAntiAngle θ.1) torusAntiE0 =
          rotAngle2D (Real.pi + s31cThetaAntiAngle θ.1) torusBaseE0 := by
        ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
      rw [ha]; exact r2b_swarmNarrowPinchMap_rotAnti (by linarith)
    have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα hρ0 hρ
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1).2
    have hz4 : swarmParTorusMap sgn α ρ_par (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
    constructor
    · intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨k, p, hp⟩
      have hkm : k = m := by
        by_contra hne
        have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
            (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
          rw [hLift.basisB_map_eq k p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
        have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
        have h1 : G (torusThickMap θ.1 φ.1 v) ∈ (Qv.Q.cornerChart m).chart.imgBall := by
          rw [hmap_eq]; exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hz4, rfl⟩
        have h2 : G (torusThickMap θ.1 φ.1 v) ∈ (Qv.Q.cornerChart k).chart.imgBall := by
          rw [← hp, hp_eq]; exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le ⟨_, hp4, rfl⟩
        exact Set.disjoint_left.mp (hCorner_pw hne) h2 h1
      subst hkm
      have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
        rw [hLift.basisB_map_eq k p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
      have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
      have hmodel_eq := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        hz4 hp4 (hmap_eq.symm.trans (hp.symm.trans hp_eq))
      obtain ⟨s, hsb, hθs, hv0_eq⟩ :=
        (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1).mp ⟨p, hmodel_eq⟩
      rw [hpinch_eq] at hθs
      have hsn_abs : |swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)| ≤ 1 / 4 := by
        have hsm := (swarmNarrowPinchAngle_strictMono hρ0 (by linarith)).monotone
        rw [abs_le]; constructor
        · have := hsm (abs_le.mp ha_le).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
        · exact (hsm (abs_le.mp ha_le).2).trans (by linarith)
      have hs_abs : |s| ≤ 1 / 8 := by
        have : s ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [sq_nonneg (α + ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1))]
        exact abs_le_of_sq_le_sq this (by norm_num)
      have hEq_base : rotAngle2D (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)) torusBaseE0 =
          rotAngle2D s torusBaseE0 := by
        have hneg := congrArg Neg.neg hθs
        ext i; fin_cases i
        · simpa [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0] using congrArg (fun w : Euc 2 => w 0) hneg
        · simpa [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0] using congrArg (fun w : Euc 2 => w 1) hneg
      have hs_eq : swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1) = s :=
        r2b_rotAngle2D_base_eq_of_abs_sub_lt
          (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hsn_abs).1, (abs_le.mp hsn_abs).2,
            (abs_le.mp hs_abs).1, (abs_le.mp hs_abs).2, Real.pi_gt_three]) hEq_base
      exact ⟨hs_eq ▸ hsb, hv0_eq⟩
    · rintro ⟨hsb, hv0_eq⟩
      obtain ⟨p, hp⟩ := (r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1).mpr
        ⟨swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1), hsb, hpinch_eq, hv0_eq⟩
      refine Set.mem_iUnion.mpr ⟨m, p, ?_⟩
      rw [hmap_eq, hp, hLift.basisB_map_eq m p, swarmModelMeridianB.agrees_boundary p]
  -- Extract positive gap `δ₀ ∈ (0, 1/4]` on `s31cThetaAbsAntiAngle θ.1 ≤ α₀'` for `f₀ '' parabLens2D`!
  have hβ_le : ∀ v : Euc 2, ‖v‖ ≤ 1 + ε → |α + ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1)| < 1 / 100 := by
    intro v hv
    have hv1 : |(swarmParFlipV1 sgn v) 1| ≤ 1 + ε := by
      rw [swarmParFlipV1_apply1]; split_ifs
      · rw [abs_neg]; exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
      · exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
    have hsa : |stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ 2 := by
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := stripAngle) (f' := stripDeriv) (s := Set.univ) (C := Real.sqrt 2)
        (fun s _ => (hasDerivAt_stripAngle s).hasDerivWithinAt)
        (fun s _ => by rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (stripDeriv_bounds s).1)]; exact (stripDeriv_bounds s).2)
        convex_univ (mem_univ 0) (mem_univ ((swarmParFlipV1 sgn v) 1))
      have h0 : stripAngle 0 = 0 := by unfold stripAngle; simp
      rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
      have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [abs_nonneg ((swarmParFlipV1 sgn v) 1)]
    have hmul : |ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ 2 * ρ_par := by
      rw [abs_mul, abs_of_pos hρ0]; nlinarith
    have := abs_add_le α (ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1))
    rw [abs_of_pos hα0] at this; linarith
  have hGap_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      ∀ p ∈ parabLens2D, ∀ (θ φ : BoundaryS1) (v : Euc 2),
        s31cThetaAbsAntiAngle θ.1 ≤ α₀' → ‖v‖ ≤ 1 + ε →
        f₀ p = G (torusThickMap θ.1 φ.1 v) →
        δ₀ ≤ |v 0 - s31cParTorusStripG (v 1)| := by
    let K_f0 : Set M := f₀ '' parabLens2D
    have hKf0_cl : IsClosed K_f0 := (isCompact_parabLens2D.image_of_continuousOn hf₀_cont).isClosed
    let S_a0 : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
      {q | s31cThetaAbsAntiAngle q.1.1.1 ≤ α₀' ∧ ‖q.2‖ ≤ 1 + ε ∧ G (mkT q) ∈ K_f0}
    have hS_sub_B : ∀ q, s31cThetaAbsAntiAngle q.1.1.1 ≤ α₀' → ‖q.2‖ ≤ 1 + ε → mkT q ∈ B_flow := by
      intro ⟨⟨θ, φ⟩, v⟩ hα hv
      have hgt := hAbs_gt_716 θ (hα.trans (by linarith))
      exact ⟨((θ, φ), v), ⟨by show (7 / 16 : ℝ) ^ 2 ≤ _; nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖],
        mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    have hS_cpt : IsCompact S_a0 := by
      let B_prod : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
        {q : BoundaryS1 × BoundaryS1 | s31cThetaAbsAntiAngle q.1.1 ≤ α₀'} ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε)
      have hBprod_cpt : IsCompact B_prod := by
        have hc1 : Continuous (fun q : BoundaryS1 × BoundaryS1 => s31cThetaAbsAntiAngle q.1.1) :=
          continuousOn_s31cThetaAbsAntiAngle.comp_continuous
            (continuous_subtype_val.comp continuous_fst) fun q => q.1.2
        exact (isClosed_le hc1 continuous_const).isCompact.prod (isCompact_closedBall 0 (1 + ε))
      have hGmk_cont : ContinuousOn (fun q => G (mkT q)) B_prod :=
        (hG_cd.continuousOn.mono hBflow_sub_UG).comp hmkT_cont.continuousOn
          fun q hq => hS_sub_B q hq.1 (mem_closedBall_zero_iff.mp hq.2)
      have hS_eq : S_a0 = B_prod ∩ (fun q => G (mkT q)) ⁻¹' K_f0 := by
        ext q; simp [S_a0, B_prod, mem_closedBall_zero_iff, and_assoc]
      rw [hS_eq]
      exact hBprod_cpt.of_isClosed_subset
        (hGmk_cont.preimage_isClosed_of_isClosed hBprod_cpt.isClosed hKf0_cl) Set.inter_subset_left
    have hS_pos : ∀ q ∈ S_a0, 0 < |q.2 0 - s31cParTorusStripG (q.2 1)| := by
      rintro ⟨⟨θ, φ⟩, v⟩ ⟨hα_le, hv_le, hmem⟩
      rw [abs_pos, sub_ne_zero]
      intro hv0_eq
      obtain ⟨_, ha_le, _⟩ := s31c_theta_eq_rotAnti_of_absAntiAngle_le (by linarith) hα_le
      have hsm := (swarmNarrowPinchAngle_strictMono hρ0 (by linarith)).monotone
      have hsn_le : |swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)| ≤ 1 / 9 := by
        rw [abs_le]; constructor
        · have := hsm (abs_le.mp ha_le).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
        · exact (hsm (abs_le.mp ha_le).2).trans hsn0'.le
      have hβ := hβ_le v hv_le
      have hsb : (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)) ^ 2 +
          (α + ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        have h1 : (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1))]
        have h2 : (α + ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (α + ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1))]
        linarith
      have hbB := (hBflow_mem_bB_iff θ φ v (hα_le.trans (by linarith)) hv_le).mpr ⟨hsb, hv0_eq⟩
      exact Set.disjoint_left.mp hf₀_avoid hmem (Or.inr hbB)
    by_cases hne : S_a0.Nonempty
    · have hcont_u : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 =>
          |q.2 0 - s31cParTorusStripG (q.2 1)|) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd).sub
          (contDiff_s31cParTorusStripG.continuous.comp
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))).abs
      obtain ⟨q_min, hqmin, hmin⟩ := hS_cpt.exists_isMinOn hne hcont_u.continuousOn
      refine ⟨min |q_min.2 0 - s31cParTorusStripG (q_min.2 1)| (1 / 4),
        lt_min (hS_pos q_min hqmin) (by norm_num), min_le_right _ _, ?_⟩
      intro p hp θ φ v hα_le hv_le hEq
      have hmem_K : G (mkT ((θ, φ), v)) ∈ K_f0 := ⟨p, hp, hEq⟩
      have hmem_S : ((θ, φ), v) ∈ S_a0 := ⟨hα_le, hv_le, hmem_K⟩
      exact (min_le_left _ _).trans (hmin hmem_S)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 4, by norm_num, le_rfl, fun p hp θ φ v hα_le hv_le hEq => ?_⟩
      have hmem_K : G (mkT ((θ, φ), v)) ∈ K_f0 := ⟨p, hp, hEq⟩
      have hmem : ((θ, φ), v) ∈ S_a0 := ⟨hα_le, hv_le, hmem_K⟩
      rw [hne] at hmem; exact hmem.elim
  obtain ⟨δ₀, hδ₀0, hδ₀_q, hGap⟩ := hGap_ex
  -- =========================================================================
  -- STEP 1A: Monotone outward `θ`-slide `Ψ_slide` on `[α₀, α_s] × D²(1 + ε)`!
  -- =========================================================================
  let lam_v : Euc 2 → ℝ := fun v => 1 - Real.smoothTransition ((‖v‖ - (1 + ε / 2)) / (ε / 2))
  have hlamv_cont : Continuous lam_v :=
    continuous_const.sub ((Real.smoothTransition.contDiff (n := 1)).continuous.comp
      ((continuous_norm.sub continuous_const).div_const _))
  have hlamv_bounds : ∀ v : Euc 2, 0 ≤ lam_v v ∧ lam_v v ≤ 1 := fun v =>
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), by
      dsimp only [lam_v]
      linarith [Real.smoothTransition.nonneg ((‖v‖ - (1 + ε / 2)) / (ε / 2))]⟩
  have hlamv_one : ∀ v : Euc 2, ‖v‖ ≤ 1 + ε / 2 → lam_v v = 1 := fun v hv => by
    dsimp only [lam_v]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hε0).le), sub_zero]
  have hlamv_zero : ∀ v : Euc 2, 1 + ε ≤ ‖v‖ → lam_v v = 0 := fun v hv => by
    dsimp only [lam_v]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hε0)).mpr (by linarith)), sub_self]
  let slideAngle : Euc 2 → Euc 2 → ℝ := fun θ v =>
    let a := s31cThetaAntiAngle θ
    let r := (1 - lam_v v) * |a| + lam_v v * s31cStretch1D α₀ α₀' α₁ α_s |a|
    if 0 ≤ a then r else -r
  let slideTheta : Euc 2 → Euc 2 → Euc 2 := fun θ v =>
    if s31cThetaAbsAntiAngle θ ≤ α_s then
      swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (slideAngle θ v) torusAntiE0)
    else θ
  let Ψ_slide : Euc4 → Euc4 := fun z =>
    torusThickMap (slideTheta (r2bTorusUnpackTheta z) (r2bTorusUnpackV z))
      (r2bTorusUnpackPhi z) (r2bTorusUnpackV z)
  have hslideTheta_props : ∀ (θ : BoundaryS1) (v : Euc 2),
      ‖slideTheta θ.1 v‖ = 1 ∧
      ∀ (hα_le : s31cThetaAbsAntiAngle θ.1 ≤ α_s),
        let θ' : BoundaryS1 := ⟨slideTheta θ.1 v, mem_sphere_zero_iff_norm.mpr (by
          dsimp only [slideTheta]; rw [ite_eq_left hα_le]
          have h1 := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D (slideAngle θ.1 v) torusAntiE0))
          rw [Equiv.apply_symm_apply, norm_rotAngle2D, norm_torusAntiE0] at h1; exact h1.symm)⟩
        s31cThetaAntiAngle θ'.1 = slideAngle θ.1 v ∧
        s31cThetaAbsAntiAngle θ'.1 = |slideAngle θ.1 v| ∧
        |s31cThetaAntiAngle θ.1| ≤ |slideAngle θ.1 v| ∧
        |slideAngle θ.1 v| ≤ α_s ∧
        (s31cThetaAbsAntiAngle θ.1 ≤ α₀ → slideTheta θ.1 v = θ.1) ∧
        (s31cThetaAbsAntiAngle θ.1 = α_s → slideTheta θ.1 v = θ.1) ∧
        (1 + ε ≤ ‖v‖ → slideTheta θ.1 v = θ.1) ∧
        (‖v‖ ≤ 1 + ε / 2 → α₀' < s31cThetaAbsAntiAngle θ.1 → α₁ < s31cThetaAbsAntiAngle θ'.1) := by
    intro θ v
    have hnorm_symm : ∀ w : Euc 2, ‖swarmPuncDiskDiffeo2D.toEquiv.symm w‖ = ‖w‖ := fun w => by
      have h := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm w)
      rw [Equiv.apply_symm_apply] at h; exact h.symm
    have hnorm : ‖slideTheta θ.1 v‖ = 1 := by
      dsimp only [slideTheta]; split_ifs
      · rw [hnorm_symm, norm_rotAngle2D, norm_torusAntiE0]
      · exact norm_eq_one_of_boundaryS1 θ
    refine ⟨hnorm, fun hle => ?_⟩
    obtain ⟨hu0, ha_le, hu_eq⟩ := s31c_theta_eq_rotAnti_of_absAntiAngle_le (by linarith) hle
    have hst := s31cStretch1D_props hα01 (hα12.trans hα23) hα34 |s31cThetaAntiAngle θ.1|
    have hlb := hlamv_bounds v
    set r : ℝ := (1 - lam_v v) * |s31cThetaAntiAngle θ.1| + lam_v v * s31cStretch1D α₀ α₀' α₁ α_s |s31cThetaAntiAngle θ.1|
    have hr_ge : |s31cThetaAntiAngle θ.1| ≤ r := by dsimp only [r]; nlinarith [hst.1, hlb.1, hlb.2]
    have hr_le : r ≤ α_s := by dsimp only [r]; nlinarith [hst.2.2.2.1 ha_le, hlb.1, hlb.2]
    have hr_nn : 0 ≤ r := le_trans (abs_nonneg _) hr_ge
    have habs_sl : |slideAngle θ.1 v| = r := by
      dsimp only [slideAngle]
      split_ifs
      · exact abs_of_nonneg hr_nn
      · rw [abs_neg]; exact abs_of_nonneg hr_nn
    let θ' : BoundaryS1 := ⟨slideTheta θ.1 v, mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hθ'_punc : swarmPuncDiskDiffeo2D.toEquiv θ'.1 = rotAngle2D (slideAngle θ.1 v) torusAntiE0 := by
      change swarmPuncDiskDiffeo2D.toEquiv (slideTheta θ.1 v) = _
      dsimp only [slideTheta]; rw [ite_eq_left hle, Equiv.apply_symm_apply]
    obtain ⟨hraw', habs'⟩ := s31c_absAntiAngle_of_rotAnti (by rw [habs_sl]; linarith) hθ'_punc
    have hθ_abs_eq : s31cThetaAbsAntiAngle θ.1 = |s31cThetaAntiAngle θ.1| := by
      unfold s31cThetaAbsAntiAngle; rw [ite_eq_left hu0.le, min_eq_right (by linarith)]
    have hback : ∀ h_r_eq : r = |s31cThetaAntiAngle θ.1|, slideTheta θ.1 v = θ.1 := fun hr_eq => by
      have hsl_eq : slideAngle θ.1 v = s31cThetaAntiAngle θ.1 := by
        dsimp only [slideAngle]; rw [show (1 - lam_v v) * |s31cThetaAntiAngle θ.1| +
          lam_v v * s31cStretch1D α₀ α₀' α₁ α_s |s31cThetaAntiAngle θ.1| = |s31cThetaAntiAngle θ.1| from hr_eq]
        split_ifs with hsgn
        · exact abs_of_nonneg hsgn
        · rw [abs_of_neg (lt_of_not_ge hsgn), neg_neg]
      dsimp only [slideTheta]; rw [ite_eq_left hle, hsl_eq, ← hu_eq, Equiv.symm_apply_apply]
    refine ⟨hraw', habs', by rwa [habs_sl], by rwa [habs_sl], ?_, ?_, ?_, ?_⟩
    · intro hα0; rw [hθ_abs_eq] at hα0
      exact hback (by dsimp only [r]; rw [hst.2.1 hα0]; ring)
    · intro hαs; rw [hθ_abs_eq] at hαs
      exact hback (by dsimp only [r]; rw [hst.2.2.1 hαs.ge]; ring)
    · intro hv1; exact hback (by dsimp only [r]; rw [hlamv_zero v hv1]; ring)
    · intro hv_in hα0'
      rw [hθ_abs_eq] at hα0'
      rw [habs', habs_sl]
      dsimp only [r]; rw [hlamv_one v hv_in]; ring_nf
      simpa using hst.2.2.2.2 hα0'
  have hslide_cont : ContinuousOn Ψ_slide B_flow := by
    -- Split `B_flow` into closed sets `{s31cThetaAbsAntiAngle θ ≤ α_s}` and `{α_s ≤ s31cThetaAbsAntiAngle θ}`!
    have hθ_sph : ∀ z ∈ B_flow, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm]; exact s31c_r2bTorusUnpackTheta_norm (hBflow_sub_unpack hz)
    have hα_cont_B : ContinuousOn (fun z => s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z)) B_flow :=
      continuousOn_s31cThetaAbsAntiAngle.comp (continuousOn_r2bTorusUnpackTheta.mono hBflow_sub_unpack) hθ_sph
    have hraw_cont_B : ContinuousOn (fun z => s31cThetaAntiAngle (r2bTorusUnpackTheta z)) B_flow :=
      (Real.continuous_arcsin.comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        swarmPuncDiskDiffeo2D.contDiff_toFun.continuous).neg)).comp_continuousOn
        (continuousOn_r2bTorusUnpackTheta.mono hBflow_sub_unpack)
    let C_in : Set Euc4 := B_flow ∩ {z | s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z) ≤ α_s}
    let C_out : Set Euc4 := B_flow ∩ {z | α_s ≤ s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z)}
    have hC_cov : C_in ∪ C_out = B_flow := by
      ext z; simp only [C_in, C_out, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_total (s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z)) α_s with hle | hge
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hge⟩
    have hCin_cl : IsClosed C_in :=
      (hα_cont_B.preimage_isClosed_of_isClosed hBflow_cpt.isClosed isClosed_Iic)
    have hCout_cl : IsClosed C_out :=
      (hα_cont_B.preimage_isClosed_of_isClosed hBflow_cpt.isClosed isClosed_Ici)
    rw [← hC_cov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hCin_cl hCout_cl
    · -- On `C_in`, `slideAngle` is continuous because `r(0) = 0` (`s31cStretch1D ... 0 = 0`)!
      have hstr_cont := continuous_s31cStretch1D hα01 (hα12.trans hα23) hα34
      have hr_cont : ContinuousOn (fun z =>
          (1 - lam_v (r2bTorusUnpackV z)) * |s31cThetaAntiAngle (r2bTorusUnpackTheta z)| +
          lam_v (r2bTorusUnpackV z) * s31cStretch1D α₀ α₀' α₁ α_s |s31cThetaAntiAngle (r2bTorusUnpackTheta z)|) C_in := by
        have hlv : ContinuousOn (fun z => lam_v (r2bTorusUnpackV z)) C_in :=
          hlamv_cont.comp_continuousOn (contDiffOn_r2bTorusUnpackV.continuousOn.mono
            (Set.inter_subset_left.trans hBflow_sub_unpack))
        have ha : ContinuousOn (fun z => |s31cThetaAntiAngle (r2bTorusUnpackTheta z)|) C_in :=
          (hraw_cont_B.mono Set.inter_subset_left).abs
        exact ((continuousOn_const.sub hlv).mul ha).add (hlv.mul (hstr_cont.comp_continuousOn ha))
      have hsl_cont : ContinuousOn (fun z => slideAngle (r2bTorusUnpackTheta z) (r2bTorusUnpackV z)) C_in := by
        let D_pos : Set Euc4 := C_in ∩ {z | 0 ≤ s31cThetaAntiAngle (r2bTorusUnpackTheta z)}
        let D_neg : Set Euc4 := C_in ∩ {z | s31cThetaAntiAngle (r2bTorusUnpackTheta z) ≤ 0}
        have hD_cov : D_pos ∪ D_neg = C_in := by
          ext z; simp only [D_pos, D_neg, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; rcases le_total 0 (s31cThetaAntiAngle (r2bTorusUnpackTheta z)) with h1 | h2
            · exact Or.inl ⟨h, h1⟩
            · exact Or.inr ⟨h, h2⟩
        have hDp_cl : IsClosed D_pos :=
          ((hraw_cont_B.mono Set.inter_subset_left).preimage_isClosed_of_isClosed hCin_cl isClosed_Ici)
        have hDn_cl : IsClosed D_neg :=
          ((hraw_cont_B.mono Set.inter_subset_left).preimage_isClosed_of_isClosed hCin_cl isClosed_Iic)
        rw [← hD_cov]
        refine ContinuousOn.union_of_isClosed ?_ ?_ hDp_cl hDn_cl
        · exact (hr_cont.mono Set.inter_subset_left).congr fun z hz => by
            dsimp only [slideAngle]; exact ite_eq_left hz.2
        · exact (hr_cont.mono Set.inter_subset_left).neg.congr fun z hz => by
            dsimp only [slideAngle]
            by_cases h0 : 0 ≤ s31cThetaAntiAngle (r2bTorusUnpackTheta z)
            · rw [ite_eq_left h0]
              have ha0 : s31cThetaAntiAngle (r2bTorusUnpackTheta z) = 0 := le_antisymm hz.2 h0
              have hst0 := (s31cStretch1D_props hα01 (hα12.trans hα23) hα34 0).2.1 hα₀0.le
              simp [ha0, hst0]
            · exact ite_eq_right h0
      have hrot_cont : Continuous (fun a : ℝ => rotAngle2D a torusAntiE0) := by
        have heq : (fun a : ℝ => rotAngle2D a torusAntiE0) =
            fun a => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-Real.cos a, -Real.sin a] := by
          funext a; ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0]
        rw [heq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact Real.continuous_cos.neg
        · exact Real.continuous_sin.neg
      have hth_cont : ContinuousOn (fun z => slideTheta (r2bTorusUnpackTheta z) (r2bTorusUnpackV z)) C_in :=
        ((swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp hrot_cont).comp_continuousOn hsl_cont).congr
          fun z hz => by dsimp only [slideTheta]; exact ite_eq_left hz.2
      exact s32c_torusThickMap_continuous.comp_continuousOn
        ((hth_cont.prodMk (continuousOn_r2bTorusUnpackPhi.mono (Set.inter_subset_left.trans hBflow_sub_unpack))).prodMk
          (contDiffOn_r2bTorusUnpackV.continuousOn.mono (Set.inter_subset_left.trans hBflow_sub_unpack)))
    · -- On `C_out`, `Ψ_slide = id`!
      refine continuousOn_id.congr fun z hz => ?_
      have hz_dom := hBflow_sub_unpack hz.1
      let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackTheta_norm hz_dom)⟩
      dsimp only [Ψ_slide]
      have hth_eq : slideTheta θ.1 (r2bTorusUnpackV z) = θ.1 := by
        have hge : α_s ≤ s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z) := hz.2
        rcases hge.eq_or_lt with heq | hlt
        · exact ((hslideTheta_props θ (r2bTorusUnpackV z)).2 heq.symm.le).2.2.2.2.2.1 heq.symm
        · dsimp only [slideTheta]; exact ite_eq_right (not_le.mpr hlt)
      change torusThickMap (slideTheta θ.1 (r2bTorusUnpackV z)) (r2bTorusUnpackPhi z) (r2bTorusUnpackV z) = z
      rw [hth_eq]; exact r2bTorusUnpack_reconstruct hz_dom
  have hslide_maps : ∀ z ∈ B_flow, Ψ_slide z ∈ B_flow := by
    intro z hz
    have hz_dom := hBflow_sub_unpack hz
    let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackTheta_norm hz_dom)⟩
    let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackPhi_norm hz_dom)⟩
    let v : Euc 2 := r2bTorusUnpackV z
    have hv_le : ‖v‖ ≤ 1 + ε := by
      rcases hz with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨_, hv₀⟩, rfl⟩
      have hv₀_le := mem_closedBall_zero_iff.mp hv₀
      have hu := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
        (by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le)).1])
        (by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le)).1])
      change ‖r2bTorusUnpackV (torusThickMap θ₀.1 φ₀.1 v₀)‖ ≤ _
      rw [hu.2.1]; exact hv₀_le
    by_cases hle : s31cThetaAbsAntiAngle θ.1 ≤ α_s
    · obtain ⟨hnorm, hp⟩ := hslideTheta_props θ v
      let θ' : BoundaryS1 := ⟨slideTheta θ.1 v, mem_sphere_zero_iff_norm.mpr hnorm⟩
      have hle' : s31cThetaAbsAntiAngle θ'.1 ≤ α_s := by
        have h1 := (hp hle).2.1; have h2 := (hp hle).2.2.2.1; linarith
      have hgt := hAbs_gt_716 θ' hle'
      exact ⟨((θ', φ), v), ⟨by show (7 / 16 : ℝ) ^ 2 ≤ _; nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖],
        mem_closedBall_zero_iff.mpr hv_le⟩, rfl⟩
    · have hEq : Ψ_slide z = z := by
        have hle' : ¬ s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z) ≤ α_s := hle
        dsimp only [Ψ_slide, slideTheta]; rw [ite_eq_right hle']; exact r2bTorusUnpack_reconstruct hz_dom
      rw [hEq]; exact hz
  have hslide_id : ∀ z ∈ B_flow, z ∉ V_flow → Ψ_slide z = z := by
    intro z hz hnotV
    have hz_dom := hBflow_sub_unpack hz
    let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackTheta_norm hz_dom)⟩
    let v : Euc 2 := r2bTorusUnpackV z
    have hnot : α_s ≤ s31cThetaAbsAntiAngle θ.1 ∨ 1 + ε ≤ ‖v‖ := by
      by_contra h; push Not at h; exact hnotV ⟨hz_dom, h.1, h.2⟩
    dsimp only [Ψ_slide]
    have hth : slideTheta θ.1 v = θ.1 := by
      rcases hnot with hα | hv
      · rcases hα.eq_or_lt with heq | hlt
        · exact ((hslideTheta_props θ v).2 heq.symm.le).2.2.2.2.2.1 heq.symm
        · dsimp only [slideTheta]; exact ite_eq_right (not_le.mpr hlt)
      · by_cases hle : s31cThetaAbsAntiAngle θ.1 ≤ α_s
        · exact ((hslideTheta_props θ v).2 hle).2.2.2.2.2.2.1 hv
        · dsimp only [slideTheta]; exact ite_eq_right hle
    change torusThickMap (slideTheta θ.1 v) (r2bTorusUnpackPhi z) v = z
    rw [hth]; exact r2bTorusUnpack_reconstruct hz_dom
  obtain ⟨f_mid, hfmid_cont, hfmid_on, hfmid_out⟩ :=
    s31c_push_in_immersion_chart hUG_open hBflow_cpt hBflow_sub_UG hVflow_open hVflow_sub_B
      hG_cd hG_bij hBflow_inj hslide_cont hslide_maps hslide_id hf₀_cont
  -- Verify `f_mid` properties: agrees on `parabLensBdry2D`, stays in `U_shell`, avoids `K_avoid ∪ v6StepDKbB Qv`,
  -- AND has `|v 0 - g(v 1)| ≥ δ₀` on `{s31cThetaAbsAntiAngle θ ≤ α₁} × S¹ × D²(1 + ε/2)`!
  have hfmid_bdry : ∀ p ∈ parabLensBdry2D, f_mid p = f₀ p := fun p hp =>
    hfmid_out p fun ⟨z, hzV, hGz⟩ => (hBflow_sub_W (hVflow_sub_B hzV)).2.2 ⟨p, hp, hGz.symm⟩
  have hfmid_shell : f_mid '' parabLens2D ⊆ U_shell := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hm : f₀ p ∈ G '' V_flow
    · rcases hm with ⟨z, hzV, hGz⟩
      rw [hfmid_on p z (hVflow_sub_B hzV) hGz.symm]
      exact (hBflow_sub_W (hslide_maps z (hVflow_sub_B hzV))).2.1.1
    · rw [hfmid_out p hm]; exact hf₀_shell ⟨p, hp, rfl⟩
  have hfmid_avoid : Disjoint (f_mid '' parabLens2D) (K_avoid ∪ v6StepDKbB Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hbad
    by_cases hm : f₀ p ∈ G '' V_flow
    · rcases hm with ⟨z, hzV, hGz⟩
      have hzB := hVflow_sub_B hzV
      rw [hfmid_on p z hzB hGz.symm] at hbad
      rcases hbad with hK | hbB
      · exact (hBflow_sub_W (hslide_maps z hzB)).2.1.2 hK
      · have hz_dom := hBflow_sub_unpack hzB
        let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackTheta_norm hz_dom)⟩
        let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackPhi_norm hz_dom)⟩
        let v : Euc 2 := r2bTorusUnpackV z
        have hv_le : ‖v‖ ≤ 1 + ε := hzV.2.2.le
        have hθ_le : s31cThetaAbsAntiAngle θ.1 ≤ α_s := hzV.2.1.le
        obtain ⟨hnorm, hp_s⟩ := hslideTheta_props θ v
        let θ' : BoundaryS1 := ⟨slideTheta θ.1 v, mem_sphere_zero_iff_norm.mpr hnorm⟩
        have hθ'_le : s31cThetaAbsAntiAngle θ'.1 ≤ α_s := by
          have := (hp_s hθ_le).2.1; have := (hp_s hθ_le).2.2.2.1; linarith
        have hG_eq : G (Ψ_slide z) = G (torusThickMap θ'.1 φ.1 v) := rfl
        rw [hG_eq] at hbB
        obtain ⟨hsb', hv0_eq⟩ := (hBflow_mem_bB_iff θ' φ v hθ'_le hv_le).mp hbB
        have ha_le_a' : |s31cThetaAntiAngle θ.1| ≤ |s31cThetaAntiAngle θ'.1| := by
          rw [(hp_s hθ_le).1]; exact (hp_s hθ_le).2.2.1
        have hsm := (swarmNarrowPinchAngle_strictMono hρ0 (by linarith)).monotone
        have hsn_le : |swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)| ≤
            |swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ'.1)| := by
          have habs_odd : ∀ x : ℝ, |swarmNarrowPinchAngle ρ_par x| = swarmNarrowPinchAngle ρ_par |x| := fun x => by
            have h0 : swarmNarrowPinchAngle ρ_par 0 = 0 := by rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
            rcases le_or_gt 0 x with hnn | hneg
            · rw [abs_of_nonneg hnn, abs_of_nonneg (by rw [← h0]; exact hsm hnn)]
            · rw [abs_of_neg hneg, r2b_swarmNarrowPinchAngle_neg, abs_of_nonpos]
              have := hsm hneg.le; rw [h0] at this; exact this
          rw [habs_odd, habs_odd]; exact hsm ha_le_a'
        have hsb : (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)) ^ 2 +
            (α + ρ_par * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have : (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1)) ^ 2 ≤
              (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ'.1)) ^ 2 := by
            rw [← sq_abs, ← sq_abs (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ'.1))]
            nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ_par (s31cThetaAntiAngle θ.1))]
          linarith
        have hbB0 := (hBflow_mem_bB_iff θ φ v hθ_le hv_le).mpr ⟨hsb, hv0_eq⟩
        have hz_eq : torusThickMap θ.1 φ.1 v = z := r2bTorusUnpack_reconstruct hz_dom
        rw [hz_eq, hGz] at hbB0
        exact Set.disjoint_left.mp hf₀_avoid ⟨p, hp, rfl⟩ (Or.inr hbB0)
    · rw [hfmid_out p hm] at hbad; exact Set.disjoint_left.mp hf₀_avoid ⟨p, hp, rfl⟩ hbad
  -- Crucial Step-1A guarantee: EVERY point of `f_mid '' parabLens2D` in `{s31cThetaAbsAntiAngle θ ≤ α₁} × S¹ × D²(1 + ε/2)` has `|v 0 - g(v 1)| ≥ δ₀`!
  have hfmid_gap : ∀ p ∈ parabLens2D, ∀ (θ φ : BoundaryS1) (v : Euc 2),
      s31cThetaAbsAntiAngle θ.1 ≤ α₁ → ‖v‖ ≤ 1 + ε / 2 →
      f_mid p = G (torusThickMap θ.1 φ.1 v) →
      δ₀ ≤ |v 0 - s31cParTorusStripG (v 1)| := by
    intro p hp θ φ v hθ_le hv_le hEq
    have hgt716 := hAbs_gt_716 θ (hθ_le.trans hα34.le)
    have hz_B : torusThickMap θ.1 φ.1 v ∈ B_flow :=
      ⟨((θ, φ), v), ⟨by show (7 / 16 : ℝ) ^ 2 ≤ _; nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖],
        mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hm : f₀ p ∈ G '' V_flow
    · rcases hm with ⟨z₀, hz₀V, hGz₀⟩
      have hz₀B := hVflow_sub_B hz₀V
      have hslide_eq : G (Ψ_slide z₀) = G (torusThickMap θ.1 φ.1 v) := by
        rw [← hfmid_on p z₀ hz₀B hGz₀.symm, hEq]
      have hΨ_eq : Ψ_slide z₀ = torusThickMap θ.1 φ.1 v :=
        hBflow_inj (hslide_maps z₀ hz₀B) hz_B hslide_eq
      have hz₀_dom := hBflow_sub_unpack hz₀B
      let θ₀ : BoundaryS1 := ⟨r2bTorusUnpackTheta z₀, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackTheta_norm hz₀_dom)⟩
      let φ₀ : BoundaryS1 := ⟨r2bTorusUnpackPhi z₀, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackPhi_norm hz₀_dom)⟩
      let v₀ : Euc 2 := r2bTorusUnpackV z₀
      have hv₀_le : ‖v₀‖ ≤ 1 + ε := hz₀V.2.2.le
      obtain ⟨hnorm0, hp0⟩ := hslideTheta_props θ₀ v₀
      let θ₀' : BoundaryS1 := ⟨slideTheta θ₀.1 v₀, mem_sphere_zero_iff_norm.mpr hnorm0⟩
      have hv0_b : -4 < v₀ 0 ∧ -4 < v₀ 1 :=
        ⟨by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le)).1],
         by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le)).1]⟩
      have hv_b : -4 < v 0 ∧ -4 < v 1 :=
        ⟨by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans (by linarith : ‖v‖ ≤ 1 + ε))).1],
         by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans (by linarith : ‖v‖ ≤ 1 + ε))).1]⟩
      have hu1 := r2bTorusUnpack_torusThickMap (θ := θ₀') (φ := φ₀) hv0_b.1 hv0_b.2
      have hu2 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv_b.1 hv_b.2
      have hv_eq : v₀ = v := by
        have := congrArg r2bTorusUnpackV hΨ_eq
        change r2bTorusUnpackV (torusThickMap θ₀'.1 φ₀.1 v₀) = _ at this
        rwa [hu1.2.1, hu2.2.1] at this
      have hθ'_eq : θ₀'.1 = θ.1 := by
        have := congrArg r2bTorusUnpackTheta hΨ_eq
        change r2bTorusUnpackTheta (torusThickMap θ₀'.1 φ₀.1 v₀) = _ at this
        rwa [hu1.2.2.1, hu2.2.2.1] at this
      have hα₀'_le : s31cThetaAbsAntiAngle θ₀.1 ≤ α₀' := by
        by_contra hgt; push Not at hgt
        have h1 := (hp0 hz₀V.2.1.le).2.2.2.2.2.2.2 (by rw [hv_eq]; exact hv_le) hgt
        rw [hθ'_eq] at h1; linarith
      have hf₀_eq : f₀ p = G (torusThickMap θ₀.1 φ₀.1 v₀) := by
        rw [← hGz₀, r2bTorusUnpack_reconstruct hz₀_dom]
      rw [← hv_eq]
      exact hGap p hp θ₀ φ₀ v₀ hα₀'_le hv₀_le hf₀_eq
    · have hf₀_eq : f₀ p = G (torusThickMap θ.1 φ.1 v) := by rw [← hfmid_out p hm, hEq]
      have hv_b : -4 < v 0 ∧ -4 < v 1 :=
        ⟨by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans (by linarith : ‖v‖ ≤ 1 + ε))).1],
         by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans (by linarith : ‖v‖ ≤ 1 + ε))).1]⟩
      have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv_b.1 hv_b.2
      exfalso; refine hm ⟨torusThickMap θ.1 φ.1 v, ⟨hu.1, ?_, ?_⟩, hf₀_eq.symm⟩
      · rw [hu.2.2.1]; linarith
      · rw [hu.2.1]; linarith
  -- =========================================================================
  -- STEP 1B: 2D `CompactVectorField` Strip-Clearing Flow gated on `[0, α₁]`!
  -- =========================================================================
  obtain ⟨H_v, hHv_cont, hHv_0, hHv_fix, hHv_u_ge, hHv_inv_ball, hHv_inv_closed, hHv_exit⟩ :=
    s31c_exists_strip_flow_2d hδ₀0 hδ₀_q (half_pos hε0) (by linarith)
  let χ_fl : Euc 2 → ℝ := fun θ =>
    1 - Real.smoothTransition ((s31cThetaAbsAntiAngle θ - α₁_mid) / (α₁ - α₁_mid))
  have hχfl_cont : ContinuousOn χ_fl (Metric.sphere (0 : Euc 2) 1) :=
    continuousOn_const.sub ((Real.smoothTransition.contDiff (n := 1)).continuous.comp_continuousOn
      ((continuousOn_s31cThetaAbsAntiAngle.sub continuousOn_const).div_const _))
  have hχfl_nn : ∀ θ, 0 ≤ χ_fl θ := fun θ => sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hχfl_one : ∀ θ, s31cThetaAbsAntiAngle θ ≤ α₁_mid → χ_fl θ = 1 := fun θ h => by
    dsimp only [χ_fl]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
  have hχfl_zero : ∀ θ, α₁ ≤ s31cThetaAbsAntiAngle θ → χ_fl θ = 0 := fun θ h => by
    dsimp only [χ_fl]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith : 0 < α₁ - α₁_mid)).mpr (by linarith)), sub_self]
  let Ψ_flow : Euc4 → Euc4 := fun z =>
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
      (H_v ((4 / δ₀) * χ_fl (r2bTorusUnpackTheta z)) (r2bTorusUnpackV z))
  let V_fl2 : Set Euc4 :=
    r2bTorusUnpackDom ∩ {z | s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z) < α₁ ∧
      ‖r2bTorusUnpackV z‖ < 1 + ε / 2}
  have hVfl2_open : IsOpen V_fl2 := by
    have hθ_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm]; exact s31c_r2bTorusUnpackTheta_norm hz
    have hα_cont : ContinuousOn (fun z => s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z)) r2bTorusUnpackDom :=
      continuousOn_s31cThetaAbsAntiAngle.comp continuousOn_r2bTorusUnpackTheta hθ_sph
    have hVeq : V_fl2 =
        (r2bTorusUnpackDom ∩ (fun z => s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z)) ⁻¹' Set.Iio α₁) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio (1 + ε / 2)) := by
      ext z; simp only [V_fl2, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iio]; tauto
    rw [hVeq]
    exact (hα_cont.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio).inter
      ((contDiffOn_r2bTorusUnpackV.continuousOn.norm).isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio)
  have hVfl2_sub_B : V_fl2 ⊆ B_flow := fun z ⟨hz_dom, hα_lt, hv_lt⟩ =>
    hVflow_sub_B ⟨hz_dom, hα_lt.trans hα34, by linarith⟩
  have hΨfl_cont : ContinuousOn Ψ_flow B_flow := by
    have hθ_sph : ∀ z ∈ B_flow, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm]; exact s31c_r2bTorusUnpackTheta_norm (hBflow_sub_unpack hz)
    have ht_cont : ContinuousOn (fun z => (4 / δ₀) * χ_fl (r2bTorusUnpackTheta z)) B_flow :=
      continuousOn_const.mul (hχfl_cont.comp (continuousOn_r2bTorusUnpackTheta.mono hBflow_sub_unpack) hθ_sph)
    have hv_cont : ContinuousOn (fun z =>
        H_v ((4 / δ₀) * χ_fl (r2bTorusUnpackTheta z)) (r2bTorusUnpackV z)) B_flow :=
      hHv_cont.comp_continuousOn
        (ht_cont.prodMk (contDiffOn_r2bTorusUnpackV.continuousOn.mono hBflow_sub_unpack))
    exact s32c_torusThickMap_continuous.comp_continuousOn
      (((continuousOn_r2bTorusUnpackTheta.mono hBflow_sub_unpack).prodMk
        (continuousOn_r2bTorusUnpackPhi.mono hBflow_sub_unpack)).prodMk hv_cont)
  have hΨfl_maps : ∀ z ∈ B_flow, Ψ_flow z ∈ B_flow := by
    intro z hz
    have hz_dom := hBflow_sub_unpack hz
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hv_b : -4 < v 0 ∧ -4 < v 1 :=
      ⟨by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le)).1],
       by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le)).1]⟩
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv_b.1 hv_b.2
    dsimp only [Ψ_flow]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
    have hvn' : ‖H_v ((4 / δ₀) * χ_fl θ.1) v‖ ≤ 1 + ε := by
      by_cases hhalf : ‖v‖ ≤ 1 + ε / 2
      · exact (hHv_inv_closed _ v hhalf).trans (by linarith)
      · push Not at hhalf
        rw [hHv_fix _ v (Or.inr hhalf.le)]; exact hv_le
    exact ⟨((θ, φ), H_v ((4 / δ₀) * χ_fl θ.1) v), ⟨hq, mem_closedBall_zero_iff.mpr hvn'⟩, rfl⟩
  have hΨfl_id : ∀ z ∈ B_flow, z ∉ V_fl2 → Ψ_flow z = z := by
    intro z hz hnotV
    have hz_dom := hBflow_sub_unpack hz
    have hnot : α₁ ≤ s31cThetaAbsAntiAngle (r2bTorusUnpackTheta z) ∨ 1 + ε / 2 ≤ ‖r2bTorusUnpackV z‖ := by
      by_contra h; push Not at h; exact hnotV ⟨hz_dom, h.1, h.2⟩
    dsimp only [Ψ_flow]
    have hveq : H_v ((4 / δ₀) * χ_fl (r2bTorusUnpackTheta z)) (r2bTorusUnpackV z) = r2bTorusUnpackV z := by
      rcases hnot with hα | hv
      · rw [hχfl_zero _ hα, mul_zero, hHv_0]
      · exact hHv_fix _ _ (Or.inr hv)
    rw [hveq]; exact r2bTorusUnpack_reconstruct hz_dom
  obtain ⟨f₁, hf₁_cont, hf₁_on, hf₁_out⟩ :=
    s31c_push_in_immersion_chart hUG_open hBflow_cpt hBflow_sub_UG hVfl2_open hVfl2_sub_B
      hG_cd hG_bij hBflow_inj hΨfl_cont hΨfl_maps hΨfl_id hfmid_cont
  -- Verify all 5 conclusions for `f₁`!
  refine ⟨α₁_mid, f₁, by linarith, by linarith, by rw [hsn1m]; norm_num,
    fun θ hθ => hAbs_gt_716 θ (hθ.trans (by linarith)), hf₁_cont, ?_, ?_, ?_, ?_⟩
  · -- (1) Agrees with `f₀` on `parabLensBdry2D`
    intro p hp
    have h1 := hfmid_bdry p hp
    have h2 : f_mid p ∉ G '' V_fl2 := by
      rw [h1]; rintro ⟨z, hzV, hGz⟩
      exact (hBflow_sub_W (hVfl2_sub_B hzV)).2.2 ⟨p, hp, hGz.symm⟩
    rw [hf₁_out p h2, h1]
  · -- (2) Disjoint from `K_avoid ∪ v6StepDKbB Qv`
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hbad
    by_cases hm : f_mid p ∈ G '' V_fl2
    · rcases hm with ⟨z, hzV, hGz⟩
      have hzB := hVfl2_sub_B hzV
      rw [hf₁_on p z hzB hGz.symm] at hbad
      rcases hbad with hK | hbB
      · exact (hBflow_sub_W (hΨfl_maps z hzB)).2.1.2 hK
      · have hz_dom := hBflow_sub_unpack hzB
        let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackTheta_norm hz_dom)⟩
        let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackPhi_norm hz_dom)⟩
        let v : Euc 2 := r2bTorusUnpackV z
        have hv_half : ‖v‖ ≤ 1 + ε / 2 := hzV.2.2.le
        have hθ_le : s31cThetaAbsAntiAngle θ.1 ≤ α₁ := hzV.2.1.le
        have hfmid_eq : f_mid p = G (torusThickMap θ.1 φ.1 v) := by
          rw [← hGz, r2bTorusUnpack_reconstruct hz_dom]
        have hgap := hfmid_gap p hp θ φ v hθ_le hv_half hfmid_eq
        let v' : Euc 2 := H_v ((4 / δ₀) * χ_fl θ.1) v
        have hv'_le : ‖v'‖ ≤ 1 + ε := (hHv_inv_closed _ v hv_half).trans (by linarith)
        have hv'0_eq : v' 0 = s31cParTorusStripG (v' 1) :=
          ((hBflow_mem_bB_iff θ φ v' (hθ_le.trans hα34.le) hv'_le).mp hbB).2
        rcases le_abs.mp hgap with hpos | hneg
        · have ht_nn : 0 ≤ (4 / δ₀) * χ_fl θ.1 := mul_nonneg (by positivity) (hχfl_nn θ.1)
          have hge := hHv_u_ge _ ht_nn v (by linarith)
          linarith
        · have hle_half : v 0 - s31cParTorusStripG (v 1) ≤ δ₀ / 2 := by linarith
          have hfix : v' = v := hHv_fix _ v (Or.inl hle_half)
          rw [hfix] at hv'0_eq; linarith
    · rw [hf₁_out p hm] at hbad; exact Set.disjoint_left.mp hfmid_avoid ⟨p, hp, rfl⟩ hbad
  · -- (3) Inside `U_shell`
    rintro _ ⟨p, hp, rfl⟩
    by_cases hm : f_mid p ∈ G '' V_fl2
    · rcases hm with ⟨z, hzV, hGz⟩
      rw [hf₁_on p z (hVfl2_sub_B hzV) hGz.symm]
      exact (hBflow_sub_W (hΨfl_maps z (hVfl2_sub_B hzV))).2.1.1
    · rw [hf₁_out p hm]; exact hfmid_shell ⟨p, hp, rfl⟩
  · -- (4) Disjoint from `G '' ({s31cThetaAbsAntiAngle θ ≤ α₁_mid} × S¹ × ClosedD2)`!
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨z_tgt, ⟨⟨⟨θ_t, φ_t⟩, v_t⟩, ⟨hθt_le, _⟩, rfl⟩, hEq_t⟩
    have hgt_t := hAbs_gt_716 θ_t (hθt_le.trans (by linarith))
    have hzt_B : torusThickMap θ_t.1 φ_t.1 v_t.1 ∈ B_flow :=
      ⟨((θ_t, φ_t), v_t.1), ⟨by show (7 / 16 : ℝ) ^ 2 ≤ _; nlinarith [sq_nonneg ‖φ_t.1 - torusBaseE0‖],
        mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp v_t.2).trans (by linarith))⟩, rfl⟩
    have hv_t_b : -4 < v_t.1 0 ∧ -4 < v_t.1 1 :=
      ⟨by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_t.1 0).trans (mem_closedBall_zero_iff.mp v_t.2))).1],
       by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_t.1 1).trans (mem_closedBall_zero_iff.mp v_t.2))).1]⟩
    have hut := r2bTorusUnpack_torusThickMap (θ := θ_t) (φ := φ_t) hv_t_b.1 hv_t_b.2
    have hzt_V : torusThickMap θ_t.1 φ_t.1 v_t.1 ∈ V_fl2 := by
      have hθt_le' : s31cThetaAbsAntiAngle θ_t.1 ≤ α₁_mid := hθt_le
      refine ⟨hut.1, ?_, ?_⟩
      · rw [hut.2.2.1]; linarith
      · rw [hut.2.1]; linarith [mem_closedBall_zero_iff.mp v_t.2]
    by_cases hm : f_mid p ∈ G '' V_fl2
    · rcases hm with ⟨z, hzV, hGz⟩
      have hzB := hVfl2_sub_B hzV
      rw [hf₁_on p z hzB hGz.symm] at hEq_t
      have hΨ_eq : Ψ_flow z = torusThickMap θ_t.1 φ_t.1 v_t.1 :=
        hBflow_inj (hΨfl_maps z hzB) hzt_B hEq_t.symm
      have hz_dom := hBflow_sub_unpack hzB
      let θ : BoundaryS1 := ⟨r2bTorusUnpackTheta z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackTheta_norm hz_dom)⟩
      let φ : BoundaryS1 := ⟨r2bTorusUnpackPhi z, mem_sphere_zero_iff_norm.mpr (s31c_r2bTorusUnpackPhi_norm hz_dom)⟩
      let v : Euc 2 := r2bTorusUnpackV z
      let v' : Euc 2 := H_v ((4 / δ₀) * χ_fl θ.1) v
      have hv_half : ‖v‖ ≤ 1 + ε / 2 := hzV.2.2.le
      have hv'_le : ‖v'‖ ≤ 1 + ε := (hHv_inv_closed _ v hv_half).trans (by linarith)
      have hv'_b : -4 < v' 0 ∧ -4 < v' 1 :=
        ⟨by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'_le)).1],
         by linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'_le)).1]⟩
      have hu' := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv'_b.1 hv'_b.2
      have hθ_eq : θ.1 = θ_t.1 := by
        have := congrArg r2bTorusUnpackTheta hΨ_eq
        change r2bTorusUnpackTheta (torusThickMap θ.1 φ.1 v') = _ at this
        rwa [hu'.2.2.1, hut.2.2.1] at this
      have hv'_eq : v' = v_t.1 := by
        have := congrArg r2bTorusUnpackV hΨ_eq
        change r2bTorusUnpackV (torusThickMap θ.1 φ.1 v') = _ at this
        rwa [hu'.2.1, hut.2.1] at this
      have hfmid_eq : f_mid p = G (torusThickMap θ.1 φ.1 v) := by
        rw [← hGz, r2bTorusUnpack_reconstruct hz_dom]
      have hgap := hfmid_gap p hp θ φ v hzV.2.1.le hv_half hfmid_eq
      have hχ1 : χ_fl θ.1 = 1 := hχfl_one θ.1 (hθ_eq.symm ▸ hθt_le)
      rcases le_abs.mp hgap with hpos | hneg
      · have hexit : 1 < ‖v'‖ := by
          dsimp only [v']; rw [hχ1, mul_one]; exact hHv_exit v (by linarith)
        rw [hv'_eq] at hexit
        linarith [mem_closedBall_zero_iff.mp v_t.2]
      · have hfix : v' = v := hHv_fix _ v (Or.inl (by linarith))
        rw [hfix] at hv'_eq
        have hle_g := s31cParTorusStripG_le_x_of_norm_le_one (hv'_eq.symm ▸ mem_closedBall_zero_iff.mp v_t.2)
        linarith
    · rw [hf₁_out p hm] at hEq_t
      exact hm ⟨torusThickMap θ_t.1 φ_t.1 v_t.1, hzt_V, hEq_t⟩

/-- **Wall-Avoiding Continuous Path to `torusPuncturedBdry` (`s31c_parTorus_good_path_to_seam`)**:
For ANY `α_cut ∈ (0, 1/4)` (such that `s31cThetaAbsAntiAngle θ ≤ α_cut → 7/16 < ‖θ - e₀‖`) and ANY
`(θ₀, φ₀) ∈ torusPunctured2D` with `α_cut ≤ s31cThetaAbsAntiAngle θ₀.1`, constructs an explicit
continuous path `γ : C(unitInterval, BoundaryS1 × BoundaryS1)` from `(θ₀, φ₀)` to
`torusPuncturedBdry` staying inside `torusPunctured2D` with `α_cut ≤ s31cThetaAbsAntiAngle (γ s).1.1`
for ALL `s : unitInterval`! -/
theorem s31c_parTorus_good_path_to_seam {α_cut : ℝ} (hα0 : 0 < α_cut) (hα_q : α_cut < 1 / 4)
    (hα_gt_716 : ∀ θ : BoundaryS1, s31cThetaAbsAntiAngle θ.1 ≤ α_cut → (7 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    (hθ₀_good : α_cut ≤ s31cThetaAbsAntiAngle θ₀.1) :
    ∃ γ : C(unitInterval, BoundaryS1 × BoundaryS1),
      γ 0 = (θ₀, φ₀) ∧
      γ 1 ∈ torusPuncturedBdry ∧
      (∀ s : unitInterval, γ s ∈ torusPunctured2D) ∧
      (∀ s : unitInterval, α_cut ≤ s31cThetaAbsAntiAngle (γ s).1.1) := by
  classical
  have hpi := Real.pi_gt_three
  -- Helper: any `u : BoundaryS1` has an angle `β ∈ [-π, π]` with `u.1 = rotAngle2D β torusBaseE0`!
  have hex_ang : ∀ u : BoundaryS1, ∃ β : ℝ, -Real.pi ≤ β ∧ β ≤ Real.pi ∧ u.1 = rotAngle2D β torusBaseE0 := by
    intro u
    have hun : ‖(u : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 u
    have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u.1; rw [Fin.sum_univ_two, hun] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    have hu0_le : |u.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u.1 0).trans_eq hun
    set c := Real.arccos (u.1 0)
    have hc0 : 0 ≤ c := Real.arccos_nonneg _
    have hcpi : c ≤ Real.pi := Real.arccos_le_pi _
    have hcos : Real.cos c = u.1 0 := Real.cos_arccos (abs_le.mp hu0_le).1 (abs_le.mp hu0_le).2
    have hsin_nn : 0 ≤ Real.sin c := Real.sin_nonneg_of_nonneg_of_le_pi hc0 hcpi
    have hsin_sq : Real.sin c ^ 2 = u.1 1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq c; rw [hcos] at this; linarith
    by_cases h1 : 0 ≤ u.1 1
    · refine ⟨c, by linarith, hcpi, ?_⟩
      have hsin : Real.sin c = u.1 1 := by nlinarith
      ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos, hsin]
    · push Not at h1
      refine ⟨-c, by linarith, by linarith, ?_⟩
      have hsin : Real.sin c = -u.1 1 := by nlinarith
      ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos, hsin]
  let e0S1 : BoundaryS1 := ⟨torusBaseE0, by
    rw [mem_sphere_zero_iff_norm]
    have : ‖(torusBaseE0 : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusBaseE0]
    nlinarith [norm_nonneg torusBaseE0]⟩
  -- Helper: given any continuous path `γ₀ : unitInterval → BoundaryS1 × BoundaryS1` with
  -- `γ₀ 0 ∈ torusPunctured2D` and `Q(γ₀ 1) ≤ 1/16`, stop at the FIRST `s_*` where `Q(γ₀ s_*) = 1/16`!
  have hstop : ∀ (γ₀ : C(unitInterval, BoundaryS1 × BoundaryS1)),
      γ₀ 0 ∈ torusPunctured2D →
      ‖(γ₀ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ₀ 1).2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 →
      (∀ s : unitInterval, α_cut ≤ s31cThetaAbsAntiAngle (γ₀ s).1.1) →
      ∃ γ : C(unitInterval, BoundaryS1 × BoundaryS1),
        γ 0 = γ₀ 0 ∧ γ 1 ∈ torusPuncturedBdry ∧
        (∀ s : unitInterval, γ s ∈ torusPunctured2D) ∧
        (∀ s : unitInterval, α_cut ≤ s31cThetaAbsAntiAngle (γ s).1.1) := by
    intro γ₀ hσ0 hσ1 hσ_good
    let Q_fn : ℝ → ℝ := fun t =>
      let s : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one t
      ‖(γ₀ s).1.1 - torusBaseE0‖ ^ 2 + ‖(γ₀ s).2.1 - torusBaseE0‖ ^ 2
    have hQ_cont : Continuous Q_fn :=
      (((((continuous_subtype_val.comp continuous_fst).comp (γ₀.continuous.comp continuous_projIcc)).sub continuous_const).norm).pow 2).add
        (((((continuous_subtype_val.comp continuous_snd).comp (γ₀.continuous.comp continuous_projIcc)).sub continuous_const).norm).pow 2)
    let S_hit : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | Q_fn t ≤ 1 / 16}
    have hS_ne : S_hit.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
      dsimp only [Q_fn]; rw [Set.projIcc_right]; exact hσ1⟩
    have hS_cl : IsClosed S_hit := isClosed_Icc.inter (isClosed_le hQ_cont continuous_const)
    have hS_bdd : BddBelow S_hit := ⟨0, fun _ h => h.1.1⟩
    let t_star : ℝ := sInf S_hit
    have ht_mem : t_star ∈ S_hit := hS_cl.csInf_mem hS_ne hS_bdd
    have hQ_star : Q_fn t_star = 1 / 16 := by
      rcases ht_mem.2.eq_or_lt with heq | hlt
      · exact heq
      · exfalso
        have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1.1 fun h0 => by
          have hq0 : (1 / 16 : ℝ) ≤ Q_fn 0 := by
            dsimp only [Q_fn]; rw [Set.projIcc_left]; exact hσ0
          linarith [h0 ▸ hlt]
        have hopen : IsOpen {t : ℝ | Q_fn t < 1 / 16} := isOpen_lt hQ_cont continuous_const
        obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hopen t_star hlt
        let t' : ℝ := max 0 (t_star - δ / 2)
        have ht'_lt : t' < t_star := max_lt ht_pos (by linarith)
        have ht'_mem : t' ∈ S_hit := ⟨⟨le_max_left _ _, ht'_lt.le.trans ht_mem.1.2⟩,
          (hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (t_star - δ / 2)])).le⟩
        linarith [csInf_le hS_bdd ht'_mem]
    let γ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
      ⟨fun s => γ₀ ⟨(s : ℝ) * t_star, mul_nonneg s.2.1 ht_mem.1.1,
          (mul_le_mul_of_nonneg_right s.2.2 ht_mem.1.1).trans (by linarith [ht_mem.1.2])⟩,
       γ₀.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _)⟩
    refine ⟨γ, by simp [γ], ?_, ?_, fun s => hσ_good _⟩
    · show ‖(γ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ 1).2.1 - torusBaseE0‖ ^ 2 = 1 / 16
      have h1 : γ 1 = γ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one t_star) := by
        change γ₀ ⟨(1 : unitInterval).1 * t_star, _⟩ = γ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one t_star)
        congr 1; apply Subtype.ext
        rw [Set.projIcc_of_mem zero_le_one ht_mem.1]; simp
      rw [h1]; exact hQ_star
    · intro s
      by_cases hs1 : (s : ℝ) = 1
      · have h1 : γ s = γ 1 := by congr 1; exact Subtype.ext hs1
        rw [h1]
        show (1 / 16 : ℝ) ≤ ‖(γ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ 1).2.1 - torusBaseE0‖ ^ 2
        have heq : ‖(γ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ 1).2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := by
          have h1' : γ 1 = γ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one t_star) := by
            change γ₀ ⟨(1 : unitInterval).1 * t_star, _⟩ = γ₀ (Set.projIcc (0 : ℝ) 1 zero_le_one t_star)
            congr 1; apply Subtype.ext
            rw [Set.projIcc_of_mem zero_le_one ht_mem.1]; simp
          rw [h1']; exact hQ_star
        linarith
      · by_cases ht0 : t_star = 0
        · have h0 : γ s = γ₀ 0 := by
            change γ₀ ⟨(s : ℝ) * t_star, _⟩ = γ₀ 0
            congr 1; apply Subtype.ext; simp [ht0]
          rw [h0]; exact hσ0
        · have hlt : (s : ℝ) * t_star < t_star :=
            mul_lt_of_lt_one_left (lt_of_le_of_ne ht_mem.1.1 (Ne.symm ht0)) (lt_of_le_of_ne s.2.2 hs1)
          by_contra hlt16
          have hlt' : Q_fn ((s : ℝ) * t_star) < 1 / 16 := by
            dsimp only [Q_fn]
            have hpr : Set.projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) * t_star) =
                ⟨(s : ℝ) * t_star, mul_nonneg s.2.1 ht_mem.1.1,
                  (mul_le_mul_of_nonneg_right s.2.2 ht_mem.1.1).trans (by linarith [ht_mem.1.2])⟩ :=
              Set.projIcc_of_mem zero_le_one ⟨mul_nonneg s.2.1 ht_mem.1.1,
                (mul_le_mul_of_nonneg_right s.2.2 ht_mem.1.1).trans (by linarith [ht_mem.1.2])⟩
            rw [hpr]; exact lt_of_not_ge hlt16
          have hsm : (s : ℝ) * t_star ∈ S_hit := ⟨⟨mul_nonneg s.2.1 ht_mem.1.1,
            (mul_le_mul_of_nonneg_right s.2.2 ht_mem.1.1).trans (by linarith [ht_mem.1.2])⟩, hlt'.le⟩
          linarith [csInf_le hS_bdd hsm]
  -- Now split into 2 cases on `‖θ₀.1 - torusBaseE0‖`:
  by_cases hθ_sm : ‖θ₀.1 - torusBaseE0‖ ^ 2 < 1 / 16
  · -- Case 1: `θ₀` is already inside `‖θ₀ - e₀‖ < 1/4`; keep `θ = θ₀` fixed and move `φ` to `e₀`!
    obtain ⟨βφ, _, _, hφ_eq⟩ := hex_ang φ₀
    let γ₀ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
      ⟨fun s => (θ₀, r2bUnitCircle ((1 - (s : ℝ)) * βφ)),
       continuous_const.prodMk (r2bUnitCircle_continuous.comp
         ((continuous_const.sub continuous_subtype_val).mul continuous_const))⟩
    have hσ0 : γ₀ 0 = (θ₀, φ₀) := by
      change (θ₀, r2bUnitCircle ((1 - (0 : ℝ)) * βφ)) = (θ₀, φ₀)
      refine Prod.ext rfl (Subtype.ext ?_); simp [r2bUnitCircle, hφ_eq]
    have hσ1 : ‖(γ₀ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ₀ 1).2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 := by
      have h2 : (γ₀ 1).2.1 = torusBaseE0 := by
        change (r2bUnitCircle ((1 - (1 : ℝ)) * βφ)).1 = torusBaseE0
        simp [r2bUnitCircle, rotAngle2D_zero]
      rw [h2, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]; exact hθ_sm.le
    obtain ⟨γ, hγ0, hγ1, hγm, hγg⟩ := hstop γ₀ (hσ0.symm ▸ hmem) hσ1 (fun _ => hθ₀_good)
    exact ⟨γ, hγ0.trans hσ0, hγ1, hγm, hγg⟩
  · -- Case 2: `‖θ₀ - e₀‖² ≥ 1/16`: first move `φ` to `e₀` (keeping `θ = θ₀`), then move `θ` along
    -- `swarmPuncDiskDiffeo2D⁻¹(rotAngle2D α_path e₀)` inside `[-π + α_cut, π - α_cut]` to `e₀`!
    push Not at hθ_sm
    obtain ⟨βφ, _, _, hφ_eq⟩ := hex_ang φ₀
    let u₀ : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv θ₀.1, by
      rw [mem_sphere_zero_iff_norm, norm_swarmPuncDiskDiffeo2D, norm_eq_one_of_boundaryS1 θ₀]⟩
    obtain ⟨β₀, hβ0_lo, hβ0_hi, hu₀_eq⟩ := hex_ang u₀
    have hβ₀_bounds : -Real.pi + α_cut ≤ β₀ ∧ β₀ ≤ Real.pi - α_cut := by
      constructor
      · by_contra hlt; push Not at hlt
        set a := β₀ + Real.pi
        have ha_abs : |a| < α_cut := by rw [abs_lt]; constructor <;> linarith
        have hu_anti : swarmPuncDiskDiffeo2D.toEquiv θ₀.1 = rotAngle2D a torusAntiE0 := by
          change u₀.1 = _; rw [hu₀_eq]
          ext i; fin_cases i <;>
            simp [a, rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add, Real.sin_add]
        have habs := (s31c_absAntiAngle_of_rotAnti (by linarith) hu_anti).2
        linarith
      · by_contra hgt; push Not at hgt
        set a := β₀ - Real.pi
        have ha_abs : |a| < α_cut := by rw [abs_lt]; constructor <;> linarith
        have hu_anti : swarmPuncDiskDiffeo2D.toEquiv θ₀.1 = rotAngle2D a torusAntiE0 := by
          change u₀.1 = _; rw [hu₀_eq]
          ext i; fin_cases i <;>
            simp [a, rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_sub, Real.sin_sub]
        have habs := (s31c_absAntiAngle_of_rotAnti (by linarith) hu_anti).2
        linarith
    have hβ_target : -Real.pi + α_cut ≤ swarmParBeta ∧ swarmParBeta ≤ Real.pi - α_cut :=
      ⟨by linarith [swarmParBeta_bounds.1], by linarith [swarmParBeta_bounds.2]⟩
    have hnorm_symm : ∀ w : Euc 2, ‖swarmPuncDiskDiffeo2D.toEquiv.symm w‖ = ‖w‖ := fun w => by
      have h := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm w)
      rw [Equiv.apply_symm_apply] at h; exact h.symm
    let θ_seg : unitInterval → BoundaryS1 := fun s =>
      ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D ((1 - (s : ℝ)) * β₀ + (s : ℝ) * swarmParBeta) torusBaseE0),
       by rw [mem_sphere_zero_iff_norm, hnorm_symm, norm_rotAngle2D, norm_torusBaseE0]⟩
    have hrot_cont : Continuous (fun a : ℝ => rotAngle2D a torusBaseE0) := by
      have heq : (fun a : ℝ => rotAngle2D a torusBaseE0) =
          fun a => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos a, Real.sin a] := by
        funext a; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0]
      rw [heq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
    have hθseg_cont : Continuous θ_seg :=
      Continuous.subtype_mk (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp
        (hrot_cont.comp (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)))) _
    have hθseg_good : ∀ s : unitInterval, α_cut ≤ s31cThetaAbsAntiAngle (θ_seg s).1 := fun s => by
      set γa := (1 - (s : ℝ)) * β₀ + (s : ℝ) * swarmParBeta
      have hγ_lo : -Real.pi + α_cut ≤ γa := by dsimp only [γa]; nlinarith [s.2.1, s.2.2, hβ₀_bounds.1, hβ_target.1]
      have hγ_hi : γa ≤ Real.pi - α_cut := by dsimp only [γa]; nlinarith [s.2.1, s.2.2, hβ₀_bounds.2, hβ_target.2]
      by_contra hlt; push Not at hlt
      obtain ⟨_, ha_le, hu_eq⟩ := s31c_theta_eq_rotAnti_of_absAntiAngle_le (by linarith) hlt.le
      have hu_eq2 : swarmPuncDiskDiffeo2D.toEquiv (θ_seg s).1 = rotAngle2D γa torusBaseE0 :=
        Equiv.apply_symm_apply _ _
      rw [hu_eq2] at hu_eq
      set a := s31cThetaAntiAngle (θ_seg s).1
      have ha_lt : |a| < α_cut := by
        have habs := (s31c_absAntiAngle_of_rotAnti (by linarith) (hu_eq2.trans hu_eq)).2
        linarith
      by_cases hγ0 : 0 ≤ γa
      · have hEq' : rotAngle2D γa torusBaseE0 = rotAngle2D (Real.pi + a) torusBaseE0 := by
          rw [hu_eq]; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add, Real.sin_add]
        have heq := r2b_rotAngle2D_base_eq_of_abs_sub_lt
          (by rw [abs_lt]; constructor <;> linarith [(abs_lt.mp ha_lt).1, (abs_lt.mp ha_lt).2]) hEq'
        linarith [(abs_lt.mp ha_lt).1]
      · push Not at hγ0
        have hEq' : rotAngle2D γa torusBaseE0 = rotAngle2D (-Real.pi + a) torusBaseE0 := by
          rw [hu_eq]; ext i; fin_cases i <;>
            simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add, Real.sin_add]
        have heq := r2b_rotAngle2D_base_eq_of_abs_sub_lt
          (by rw [abs_lt]; constructor <;> linarith [(abs_lt.mp ha_lt).1, (abs_lt.mp ha_lt).2]) hEq'
        linarith [(abs_lt.mp ha_lt).2]
    have hθseg0 : θ_seg 0 = θ₀ := by
      apply Subtype.ext; dsimp only [θ_seg]
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rw [← hu₀_eq]; exact Equiv.symm_apply_apply _ _
    have hθseg1 : θ_seg 1 = e0S1 := by
      apply Subtype.ext; dsimp only [θ_seg, e0S1]
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      rw [← swarmPuncDiskDiffeo2D_baseE0]; exact Equiv.symm_apply_apply _ _
    -- Concatenate `[0, 1/2]` (move `φ` from `φ₀` to `e₀`) and `[1/2, 1]` (move `θ` via `θ_seg` from `θ₀` to `e₀`)!
    let σ_fn : unitInterval → BoundaryS1 × BoundaryS1 := fun s =>
      if (s : ℝ) ≤ 1 / 2 then
        (θ₀, r2bUnitCircle ((1 - 2 * (s : ℝ)) * βφ))
      else
        (θ_seg (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ) - 1)), e0S1)
    have hσ_cont : Continuous σ_fn := by
      refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const fun s hs => ?_
      · exact continuous_const.prodMk (r2bUnitCircle_continuous.comp
          ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).mul continuous_const))
      · exact (hθseg_cont.comp (continuous_projIcc.comp
          ((continuous_const.mul continuous_subtype_val).sub continuous_const))).prodMk continuous_const
      · have h1 : (1 - 2 * (s : ℝ)) * βφ = 0 := by rw [hs]; ring
        have h2 : 2 * (s : ℝ) - 1 = 0 := by rw [hs]; ring
        have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (s : ℝ) - 1) = 0 := by
          rw [h2]; exact Subtype.ext (congrArg Subtype.val (Set.projIcc_left (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
        rw [h1, hp, hθseg0]
        refine Prod.ext rfl (Subtype.ext ?_); simp [r2bUnitCircle, rotAngle2D_zero, e0S1]
    let γ₀ : C(unitInterval, BoundaryS1 × BoundaryS1) := ⟨σ_fn, hσ_cont⟩
    have hσ0 : γ₀ 0 = (θ₀, φ₀) := by
      change σ_fn 0 = (θ₀, φ₀)
      dsimp only [σ_fn]; rw [ite_eq_left (by norm_num : ((0 : unitInterval) : ℝ) ≤ 1 / 2)]
      refine Prod.ext rfl (Subtype.ext ?_); simp [r2bUnitCircle, hφ_eq]
    have hσ1 : ‖(γ₀ 1).1.1 - torusBaseE0‖ ^ 2 + ‖(γ₀ 1).2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 := by
      have h1 : γ₀ 1 = (e0S1, e0S1) := by
        change σ_fn 1 = (e0S1, e0S1)
        dsimp only [σ_fn]; rw [ite_eq_right (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]
        have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
          rw [show (2 : ℝ) * ((1 : unitInterval) : ℝ) - 1 = 1 by simp; norm_num]
          exact Subtype.ext (congrArg Subtype.val (Set.projIcc_right (a := (0 : ℝ)) (b := 1) (h := zero_le_one)))
        rw [hp, hθseg1]
      rw [h1]; simp [e0S1]
    have hσ_good : ∀ s : unitInterval, α_cut ≤ s31cThetaAbsAntiAngle (γ₀ s).1.1 := fun s => by
      change α_cut ≤ s31cThetaAbsAntiAngle (σ_fn s).1.1
      dsimp only [σ_fn]; split_ifs
      · exact hθ₀_good
      · exact hθseg_good _
    obtain ⟨γ, hγ0, hγ1, hγm, hγg⟩ := hstop γ₀ (hσ0.symm ▸ hmem) hσ1 hσ_good
    exact ⟨γ, hγ0.trans hσ0, hγ1, hγm, hγg⟩

end FlowPushout4DAndGoodPath

#print axioms s31c_stage1_parTorus_hit_bB_necessity
#print axioms s31c_exists_strip_flow_2d
#print axioms s31c_parTorus_badTheta_flow_pushout_4d
#print axioms s31c_parTorus_good_path_to_seam

end Poincare4DModern.Core
