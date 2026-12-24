import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A2A_ChildAH2DAndCCurve4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildA` — Module R2B_09B: Entry Straightening Immersion & Global 2D Core Injectivity
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_09B_ChildAStraightenAndCoreInj4D`)

Self-contained straightening and global 2D core injectivity layer for `ChildA` Piece 1
(`R2BChildAModelTaperData`), built strictly on compiled `.olean`s (`Sub32V2_05A1`, `Sub32V2_05A2A`):

1. **Section 1 — Zero-Centered Fiber Decomposition (`r2b_09b_wInOff`, `r2b_09b_fiberMap`) & Smooth Cutoff Bounds**:
   - Factors `childA_wIn τ s ε_t1 sgn y = (8 * τ, 8 * s) + r2b_09b_wInOff ε_t1 sgn y` with
     `r2b_09b_wInOff ε_t1 sgn 0 = 0`, and defines `r2b_09b_fiberMap` in `M_opp` coordinates matching
     `childA_A_par ∘ childA_wIn`, with `‖·‖ < ρ_y` and bijective 2D `fderiv` on `‖y‖ ≤ 1`.
2. **Section 2 — Straightened Entry Immersion (`r2b_09b_straightEntryMap`) & `ε_t1`-Independent `fderiv` Bijectivity**:
   - Smoothly blends `childA_entryMap` (on `[59/64, 1]`) to the exact product map
     `r2b_09b_prodEntryMap` (on `[29/32, 117/128]`).
   - Factors the map on `[29/32, 59/64)` through the `ε_t1`-independent perturbation `r2b_09b_PhiStr`
     composed with `diag(id, childA_wIn)`, proving bijective 4D `fderiv` on all of `K_ent` with
     ZERO `ε_t1` dependence!
3. **Section 3 — Global 2D Core Injectivity on `{29/32 ≤ ‖u‖ ≤ 1}` & Master Theorem (`r2b_09b_exists_straightened_entry`)**:
   - Inner annulus `[29/32, 15/16]`: exact radial-monotonicity lower bound `c_min * ‖x₁ - x₂‖`
     + straight-line MVT perturbation bound.
   - Outer annulus `[59/64, 1]`: 3-term `ρ_v`-telescoping (`s`, `t`, `θ`) + compactness on `tr`,
     completely independent of `ε_s, ε_t0, ε_t1`.
   - Norm separation between `[29/32, 59/64]` and `[15/16, 1]` combines both into global 2D core
     injectivity on ALL of `{29/32 ≤ ‖u‖ ≤ 1}` and strict separation above `childA_lam c_Lam (29/32)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

/-! ## Section 1: Fiber Offset Decomposition & Elementary Calculus Helpers -/

section FiberAndCalcHelpers

private lemma r2b_09b_fst_euc2Prod (a b : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma r2b_09b_snd_euc2Prod (a b : Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma r2b_09b_euc2Prod_fst_snd (u : Euc4) :
    euc2ProdToEuc4 (euc4FstCLM u, euc4SndCLM u) = u :=
  euc2ProdToEuc4_euc4ToEuc2Prod u

private lemma r2b_09b_norm_sq_euc4 (z : Euc4) :
    ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma r2b_09b_norm_le_fst_add_snd (z : Euc4) :
    ‖z‖ ≤ ‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ := by
  have hsq := r2b_09b_norm_sq_euc4 z
  nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]

private lemma r2b_09b_norm_fst_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have hsq := r2b_09b_norm_sq_euc4 z
  nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), sq_nonneg ‖euc4SndCLM z‖]

private lemma r2b_09b_norm_snd_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
  have hsq := r2b_09b_norm_sq_euc4 z
  nlinarith [norm_nonneg z, norm_nonneg (euc4SndCLM z), sq_nonneg ‖euc4FstCLM z‖]

private lemma r2b_09b_contDiffAt_norm_euc2 {x : Euc 2} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x := by
  have hEq : (fun u : Euc 2 => ‖u‖) = fun u => Real.sqrt (‖u‖ ^ 2) :=
    funext fun u => (Real.sqrt_sq (norm_nonneg u)).symm
  rw [hEq]
  exact (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
    s2b_contDiff_norm_sq_euc2'.contDiffAt

private lemma r2b_09b_hasFDerivAt_norm_euc2 {x : Euc 2} (hx : x ≠ 0) :
    HasFDerivAt (fun u : Euc 2 => ‖u‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun u : Euc 2 => ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have h0 := (p0.hasFDerivAt (x := x)).mul (p0.hasFDerivAt (x := x))
    have h1 := (p1.hasFDerivAt (x := x)).mul (p1.hasFDerivAt (x := x))
    have hsum := h0.add h1
    have hfn : (fun u : Euc 2 => p0 u * p0 u + p1 u * p1 u) = fun u => ‖u‖ ^ 2 := by
      funext u
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [p0, p1, Real.norm_eq_abs, sq]
    have hlin : (p0 x • p0 + p0 x • p0) + (p1 x • p1 + p1 x • p1) = (2 : ℝ) • innerSL ℝ x := by
      ext v
      simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        smul_eq_mul, RCLike.inner_apply, conj_trivial]
      change (x 0 * v 0 + x 0 * v 0) + (x 1 * v 1 + x 1 * v 1) = 2 * (v 0 * x 0 + v 1 * x 1)
      ring
    have hsum' : HasFDerivAt (fun u : Euc 2 => p0 u * p0 u + p1 u * p1 u)
        ((p0 x • p0 + p0 x • p0) + (p1 x • p1 + p1 x • p1)) x := hsum
    rwa [hfn, hlin] at hsum'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hr_pos.ne')
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have hEq : Real.sqrt ∘ (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => ‖u‖ := by
    funext u; exact Real.sqrt_sq (norm_nonneg u)
  rw [hEq, Real.sqrt_sq hr_pos.le] at hcomp
  have hL : (1 / (2 * ‖x‖)) • ((2 : ℝ) • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; field_simp [hr_pos.ne']
  rwa [hL] at hcomp

private def r2b_09b_rotCLM (α : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => rotAngle2D α v
      map_add' := fun a b => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring }

private lemma r2b_09b_rotCLM_norm (α : ℝ) (v : Euc 2) : ‖r2b_09b_rotCLM α v‖ = ‖v‖ :=
  norm_rotAngle2D α v

private lemma r2b_09b_rotCLM_contDiff (α : ℝ) : ContDiff ℝ ∞ (fun v : Euc 2 => rotAngle2D α v) :=
  (r2b_09b_rotCLM α).contDiff

private lemma r2b_09b_rotAngle2D_pi_add (φ : ℝ) (u : Euc 2) :
    rotAngle2D (φ + Real.pi) u = rotAngle2D φ (-u) := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add_pi, Real.sin_add_pi]

private lemma r2b_09b_rotAngle2D_smul (α c : ℝ) (u : Euc 2) :
    rotAngle2D α (c • u) = c • rotAngle2D α u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma r2b_09b_rotAngle2D_inj (α : ℝ) : Function.Injective (fun u : Euc 2 => rotAngle2D α u) := by
  intro u₁ u₂ h
  dsimp only at h
  have h1 : ‖rotAngle2D α (u₁ - u₂)‖ = 0 := by
    have : rotAngle2D α (u₁ - u₂) = rotAngle2D α u₁ - rotAngle2D α u₂ := by
      ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
    rw [this, h, sub_self, norm_zero]
  rw [norm_rotAngle2D, norm_eq_zero] at h1
  exact sub_eq_zero.mp h1

private lemma r2b_09b_smoothTransition_deriv_bound :
    ∃ M_ST : ℝ, 1 ≤ M_ST ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_ST := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (2 : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 M0, le_max_left _ _, fun t => ?_⟩
  by_cases h0 : t < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h0] with s hs
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · by_cases h1 : 1 < t
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds h1] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_left _ _)
    · have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_not_gt h0, le_of_not_gt h1⟩
      exact (Real.norm_eq_abs _ ▸ hM0 t ht).trans (le_max_right _ _)

private lemma r2b_09b_unitVec_fderiv_norm_le {x : Euc 2} (hr0 : 3 / 4 ≤ ‖x‖) (dx : Euc 2) :
    ‖fderiv ℝ (fun u : Euc 2 => ‖u‖⁻¹ • u) x dx‖ ≤ 4 * ‖dx‖ := by
  set r : ℝ := ‖x‖
  have hr_pos : 0 < r := by linarith
  have hrx_ne : x ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hnorm_fd := r2b_09b_hasFDerivAt_norm_euc2 hrx_ne
  have hinv_fd : HasFDerivAt (fun u : Euc 2 => ‖u‖⁻¹) (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)) x := by
    have := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt x hnorm_fd
    simpa [Function.comp_def, smul_smul] using this
  have hsmul_fd : HasFDerivAt (fun u : Euc 2 => ‖u‖⁻¹ • u)
      (r⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) +
        (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)).smulRight x) x :=
    hinv_fd.smul (hasFDerivAt_id x)
  rw [hsmul_fd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  have h1 : ‖r⁻¹ • dx‖ = r⁻¹ * ‖dx‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  have h2 : ‖(-(r ^ 2)⁻¹ * (r⁻¹ * inner ℝ x dx)) • x‖ ≤ r⁻¹ * ‖dx‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos (pow_pos hr_pos 2),
      abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
    have hcs : |inner ℝ x dx| ≤ r * ‖dx‖ := abs_real_inner_le_norm x dx
    have hmul : (r ^ 2)⁻¹ * (r⁻¹ * |inner ℝ x dx|) * r ≤ (r ^ 2)⁻¹ * (r⁻¹ * (r * ‖dx‖)) * r := by
      gcongr
    have hsimp : (r ^ 2)⁻¹ * (r⁻¹ * (r * ‖dx‖)) * r = r⁻¹ * ‖dx‖ := by
      field_simp [hr_pos.ne']
    linarith
  have htri := norm_add_le (r⁻¹ • dx) ((-(r ^ 2)⁻¹ * (r⁻¹ * inner ℝ x dx)) • x)
  have hrinv : r⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hr_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  nlinarith [norm_nonneg dx]

private lemma r2b_09b_unitRot_fderiv_norm_le {φ : ℝ} {x : Euc 2} (hr0 : 3 / 4 ≤ ‖x‖) (dx : Euc 2) :
    ‖fderiv ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x dx‖ ≤ 4 * ‖dx‖ := by
  have hr_pos : 0 < ‖x‖ := by linarith
  have hrx_ne : x ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hu_cd : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖⁻¹ • u) x :=
    ((r2b_09b_contDiffAt_norm_euc2 hrx_ne).inv hr_pos.ne').smul contDiffAt_id
  have hEq : (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) =
      r2b_09b_rotCLM (φ + Real.pi) ∘ (fun u : Euc 2 => ‖u‖⁻¹ • u) := by
    funext u; exact (r2b_09b_rotAngle2D_pi_add φ (‖u‖⁻¹ • u)).symm
  rw [hEq, fderiv_comp x (r2b_09b_rotCLM (φ + Real.pi)).differentiableAt (hu_cd.differentiableAt (by simp)),
    (r2b_09b_rotCLM (φ + Real.pi)).fderiv, ContinuousLinearMap.comp_apply, r2b_09b_rotCLM_norm]
  exact r2b_09b_unitVec_fderiv_norm_le hr0 dx

/-- Zero-centered normal-fiber offset `w_in(y) - (8 τ, 8 s) = childA_wIn 0 0 ε_t1 sgn y`. -/
def r2b_09b_wInOff (ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) : Euc 2 :=
  childA_wIn 0 0 ε_t1 sgn y

lemma r2b_09b_wInOff_zero (ε_t1 : ℝ) (sgn : Bool) :
    r2b_09b_wInOff ε_t1 sgn 0 = 0 := by
  ext i; fin_cases i
  · change childA_wIn 0 0 ε_t1 sgn 0 0 = 0
    rw [childA_wIn_apply0]; cases sgn <;> simp
  · change childA_wIn 0 0 ε_t1 sgn 0 1 = 0
    rw [childA_wIn_apply1]; simp

lemma r2b_09b_wIn_eq_add (τ s ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) :
    childA_wIn τ s ε_t1 sgn y = WithLp.toLp 2 ![8 * τ, 8 * s] + r2b_09b_wInOff ε_t1 sgn y := by
  ext i; fin_cases i
  · change childA_wIn τ s ε_t1 sgn y 0 = (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2) 0 + childA_wIn 0 0 ε_t1 sgn y 0
    rw [childA_wIn_apply0, childA_wIn_apply0]; simp only [Matrix.cons_val_zero]; ring
  · change childA_wIn τ s ε_t1 sgn y 1 = (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2) 1 + childA_wIn 0 0 ε_t1 sgn y 1
    rw [childA_wIn_apply1, childA_wIn_apply1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring

lemma r2b_09b_wInOff_norm_lt_one {ε_t1 : ℝ} (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024)
    (sgn : Bool) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    ‖r2b_09b_wInOff ε_t1 sgn y‖ < 1 :=
  (childA_wIn_norm_lt_13_16 (by simp) (by simp) hε1 hε1_le sgn hy).trans (by norm_num)

/-- Scaled normal-fiber map in `M_opp` coordinates matching `childA_A_par ∘ r2b_09b_wInOff`. -/
def r2b_09b_fiberMap (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) (y : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![
    ρ_y * (r2b_09b_wInOff ε_t1 sgn y) 0,
    (if sgn_y then -ρ_y else ρ_y) * (r2b_09b_wInOff ε_t1 sgn y) 1]

lemma r2b_09b_fiberMap_zero (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) :
    r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 0 = 0 := by
  unfold r2b_09b_fiberMap; rw [r2b_09b_wInOff_zero]; ext i; fin_cases i <;> simp

lemma r2b_09b_A_par_snd_wIn (sgn_y sgn : Bool) (o_y ρ_y τ s ε_t1 : ℝ) (u y : Euc 2) :
    euc4SndCLM (childA_A_par sgn_y o_y ρ_y (euc2ProdToEuc4 (u, childA_wIn τ s ε_t1 sgn y))) =
      WithLp.toLp 2 ![ρ_y * (8 * τ), o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)] +
        r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 y := by
  unfold childA_A_par r2b_09b_fiberMap
  rw [r2b_09b_snd_euc2Prod, r2b_09b_snd_euc2Prod]
  have hadd := r2b_09b_wIn_eq_add τ s ε_t1 sgn y
  ext i; fin_cases i
  · change ρ_y * (childA_wIn τ s ε_t1 sgn y) 0 = ρ_y * (8 * τ) + ρ_y * (r2b_09b_wInOff ε_t1 sgn y) 0
    rw [hadd]; simp only [PiLp.add_apply, Matrix.cons_val_zero]; ring
  · change o_y + (if sgn_y then -ρ_y else ρ_y) * (childA_wIn τ s ε_t1 sgn y) 1 =
      (o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)) +
        (if sgn_y then -ρ_y else ρ_y) * (r2b_09b_wInOff ε_t1 sgn y) 1
    rw [hadd]; simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private def r2b_09b_scaleDiagCLM (sgn_y : Bool) (ρ_y : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![ρ_y * w 0, (if sgn_y then -ρ_y else ρ_y) * w 1]
      map_add' := fun a b => by cases sgn_y <;> ext i <;> fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by cases sgn_y <;> ext i <;> fin_cases i <;> simp <;> ring }

lemma contDiff_r2b_09b_fiberMap (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) :
    ContDiff ℝ ∞ (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1) :=
  (r2b_09b_scaleDiagCLM sgn_y ρ_y).contDiff.comp (contDiff_childA_wIn 0 0 ε_t1 sgn)

lemma r2b_09b_fiberMap_norm_lt {sgn_y sgn : Bool} {ρ_y ε_t1 : ℝ}
    (hρ0 : 0 < ρ_y) (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    ‖r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 y‖ < ρ_y := by
  have hsq : ‖r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 y‖ ^ 2 = ρ_y ^ 2 * ‖r2b_09b_wInOff ε_t1 sgn y‖ ^ 2 := by
    unfold r2b_09b_fiberMap
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    cases sgn_y <;> simp [Real.norm_eq_abs, mul_pow, sq_abs] <;> ring
  have hw := r2b_09b_wInOff_norm_lt_one hε1 hε1_le sgn hy
  have hw2 : ‖r2b_09b_wInOff ε_t1 sgn y‖ ^ 2 < 1 := by nlinarith [norm_nonneg (r2b_09b_wInOff ε_t1 sgn y)]
  have hlt2 : ‖r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 y‖ ^ 2 < ρ_y ^ 2 := by
    rw [hsq]; nlinarith [sq_pos_of_pos hρ0]
  nlinarith [norm_nonneg (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 y)]

lemma r2b_09b_fiberMap_bijective_fderiv {sgn_y sgn : Bool} {ρ_y ε_t1 : ℝ}
    (hρ : ρ_y ≠ 0) (hε1 : 0 < ε_t1) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1) y) := by
  have hEq : r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 = r2b_09b_scaleDiagCLM sgn_y ρ_y ∘ childA_wIn 0 0 ε_t1 sgn := rfl
  rw [hEq, fderiv_comp y (r2b_09b_scaleDiagCLM sgn_y ρ_y).differentiableAt
      ((contDiff_childA_wIn 0 0 ε_t1 sgn).differentiable (by simp) y),
    (r2b_09b_scaleDiagCLM sgn_y ρ_y).fderiv]
  have hL_inj : Function.Injective (r2b_09b_scaleDiagCLM sgn_y ρ_y) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 : ρ_y * w 0 = 0 := by simpa [r2b_09b_scaleDiagCLM] using congrArg (fun v : Euc 2 => v 0) hw
    have h1 : (if sgn_y then -ρ_y else ρ_y) * w 1 = 0 := by
      simpa [r2b_09b_scaleDiagCLM] using congrArg (fun v : Euc 2 => v 1) hw
    have hsgn_ne : (if sgn_y then -ρ_y else ρ_y) ≠ 0 := by cases sgn_y <;> simp [hρ]
    ext i; fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left hρ
    · exact (mul_eq_zero.mp h1).resolve_left hsgn_ne
  have hL_bij : Function.Bijective (r2b_09b_scaleDiagCLM sgn_y ρ_y) :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  exact hL_bij.comp (childA_wIn_bij_fderiv hε1 sgn (by linarith))

end FiberAndCalcHelpers

/-! ## Section 2: Straightened Entry Immersion & `ε_t1`-Independent `fderiv` Bijectivity -/

section StraightEntryImmersion

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth straightening blend `β_str : ℝ → ℝ`:
`= 0` on `[59/64, ∞)` and `= 1` on `(-∞, 117/128]` (strictly containing `29/32 = 116/128`). -/
def r2b_09b_betaStr (r : ℝ) : ℝ :=
  Real.smoothTransition (128 * (59 / 64 - r))

lemma contDiff_r2b_09b_betaStr : ContDiff ℝ ∞ r2b_09b_betaStr :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

lemma r2b_09b_betaStr_zero {r : ℝ} (hr : 59 / 64 ≤ r) : r2b_09b_betaStr r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma r2b_09b_betaStr_one {r : ℝ} (hr : r ≤ 117 / 128) : r2b_09b_betaStr r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma r2b_09b_betaStr_bounds (r : ℝ) : 0 ≤ r2b_09b_betaStr r ∧ r2b_09b_betaStr r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma r2b_09b_deriv_betaStr_eq (r : ℝ) :
    deriv r2b_09b_betaStr r = -(128 * deriv Real.smoothTransition (128 * (59 / 64 - r))) := by
  have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
    (128 * (59 / 64 - r))).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => 128 * (59 / 64 - s)) (-128) r := by
    have h := ((hasDerivAt_const r (59 / 64 : ℝ)).sub (hasDerivAt_id r)).const_mul (128 : ℝ)
    rwa [show (128 : ℝ) * (0 - 1) = -128 by norm_num] at h
  have hc : HasDerivAt r2b_09b_betaStr (deriv Real.smoothTransition (128 * (59 / 64 - r)) * (-128)) r :=
    h1.comp r h2
  rw [hc.deriv]; ring

private lemma r2b_09b_deriv_betaStr_zero_of_ge {r : ℝ} (hr : 59 / 64 ≤ r) :
    deriv r2b_09b_betaStr r = 0 := by
  by_cases hgt : 59 / 64 < r
  · have hev : r2b_09b_betaStr =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact r2b_09b_betaStr_zero (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]
  · have heq : r = 59 / 64 := le_antisymm (le_of_not_gt hgt) hr
    subst heq
    have hcont : Continuous (deriv r2b_09b_betaStr) :=
      (contDiff_r2b_09b_betaStr.of_le (by simp : (2 : ℕ∞) ≤ ∞)).continuous_deriv (by simp)
    have ht1 : Tendsto (deriv r2b_09b_betaStr) (𝓝[>] (59 / 64 : ℝ)) (𝓝 (deriv r2b_09b_betaStr (59 / 64))) :=
      (hcont.tendsto (59 / 64)).mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (deriv r2b_09b_betaStr) (𝓝[>] (59 / 64 : ℝ)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hev : r2b_09b_betaStr =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs] with u hu
        exact r2b_09b_betaStr_zero (le_of_lt hu)
      exact (hev.deriv_eq.trans (deriv_const s (0 : ℝ))).symm
    exact tendsto_nhds_unique ht1 ht2

/-- Exact product target map `P₀(x, y) = (childA_lam c_Lam ‖x‖ • rotAngle2D φ (-(‖x‖⁻¹ • x)), childA_wIn ... y)`. -/
def r2b_09b_prodEntryMap (τ φ s ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (childA_lam c_Lam ‖euc4FstCLM z‖ • rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
     childA_wIn τ s ε_t1 sgn (euc4SndCLM z))

lemma contDiffOn_r2b_09b_prodEntryMap (τ φ s ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) :
    ContDiffOn ℝ ∞ (r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam) childA_entryAnnulus := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) childA_entryAnnulus := fun z hz =>
    ((r2b_09b_contDiffAt_norm_euc2 (norm_ne_zero_iff.mp (by linarith [hz.1]))).comp z
      euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hlam : ContDiffOn ℝ ∞ (fun z : Euc4 => childA_lam c_Lam ‖euc4FstCLM z‖) childA_entryAnnulus :=
    (contDiff_childA_lam c_Lam).comp_contDiffOn hnorm
  have hunit : ContDiffOn ℝ ∞ (fun z : Euc4 => -(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)) childA_entryAnnulus :=
    ((hnorm.inv fun z hz => by linarith [hz.1]).smul euc4FstCLM.contDiff.contDiffOn).neg
  have hrot : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)))
      childA_entryAnnulus :=
    (r2b_09b_rotCLM_contDiff φ).comp_contDiffOn hunit
  have hw : ContDiffOn ℝ ∞ (fun z : Euc4 => childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) childA_entryAnnulus :=
    (contDiff_childA_wIn τ s ε_t1 sgn).comp_contDiffOn euc4SndCLM.contDiff.contDiffOn
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hlam.smul hrot).prodMk hw)

/-- Straightened collar entry map `Q_C`: agrees with `childA_entryMap` on `‖x‖ ≥ 59/64` and with
`r2b_09b_prodEntryMap` on `‖x‖ ≤ 117/128`. -/
def r2b_09b_straightEntryMap
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) (z : Euc4) : Euc4 :=
  (1 - r2b_09b_betaStr ‖euc4FstCLM z‖) • childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z +
    r2b_09b_betaStr ‖euc4FstCLM z‖ • r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z

omit [SecondCountableTopology M] in
lemma r2b_09b_straightEntryMap_eq_entry
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) {z : Euc4}
    (hr : 59 / 64 ≤ ‖euc4FstCLM z‖) :
    r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z =
      childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z := by
  unfold r2b_09b_straightEntryMap
  rw [r2b_09b_betaStr_zero hr, sub_zero, one_smul, zero_smul, add_zero]

omit [SecondCountableTopology M] in
lemma r2b_09b_straightEntryMap_eq_prod
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) {z : Euc4}
    (hr : ‖euc4FstCLM z‖ ≤ 117 / 128) :
    r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z =
      r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z := by
  unfold r2b_09b_straightEntryMap
  rw [r2b_09b_betaStr_one hr, sub_self, zero_smul, zero_add, one_smul]

/-- Lower bound on `deriv (childA_lam c_Lam)` on `(-∞, 15/16]`. -/
private lemma r2b_09b_deriv_lam_ge_on_le_15_16 {c_Lam r : ℝ} (hc0 : 0 < c_Lam) (hr : r ≤ 15 / 16) :
    c_Lam * Real.smoothTransition (1 / 2) ≤ deriv (childA_lam c_Lam) r := by
  have hd_τ : HasDerivAt (fun s => Real.smoothTransition (32 * (61 / 64 - s)))
      (deriv Real.smoothTransition (32 * (61 / 64 - r)) * (-32)) r := by
    have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
      (32 * (61 / 64 - r))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 32 * (61 / 64 - s)) (-32) r := by
      have h := ((hasDerivAt_const r (61 / 64 : ℝ)).sub (hasDerivAt_id r)).const_mul (32 : ℝ)
      rwa [show (32 : ℝ) * (0 - 1) = -32 by norm_num] at h
    exact h1.comp r h2
  have hd_sub : HasDerivAt (fun s : ℝ => 61 / 64 - s) (-1) r := by
    have h := (hasDerivAt_const r (61 / 64 : ℝ)).sub (hasDerivAt_id r)
    rwa [show (0 : ℝ) - 1 = -1 by norm_num] at h
  have hd : HasDerivAt (childA_lam c_Lam)
      (-(c_Lam * (deriv Real.smoothTransition (32 * (61 / 64 - r)) * (-32) * (61 / 64 - r) +
        Real.smoothTransition (32 * (61 / 64 - r)) * (-1)))) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).sub ((hd_τ.mul hd_sub).const_mul c_Lam)
    rwa [zero_sub] at h
  rw [hd.deriv]
  have hd0 : 0 ≤ deriv Real.smoothTransition (32 * (61 / 64 - r)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hst : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (32 * (61 / 64 - r)) :=
    Real.smoothTransition.monotone (by linarith)
  have hterm : 0 ≤ c_Lam * (deriv Real.smoothTransition (32 * (61 / 64 - r)) * (32 * (61 / 64 - r))) := by
    have hpos : 0 ≤ 32 * (61 / 64 - r) := by linarith
    positivity
  nlinarith

/-- Upper bound `|deriv (childA_lam c_Lam) r| ≤ M_ST` on `r ≤ 15/16` (for `0 < c_Lam ≤ 1/2`). -/
private lemma r2b_09b_abs_deriv_lam_le {c_Lam M_ST r : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (hM_ge : 1 ≤ M_ST) (hM_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_ST)
    (hr : r ≤ 15 / 16) :
    |deriv (childA_lam c_Lam) r| ≤ M_ST := by
  by_cases h59 : r < 59 / 64
  · have hev : childA_lam c_Lam =ᶠ[𝓝 r] fun s => 1 - c_Lam * (61 / 64 - s) := by
      filter_upwards [Iio_mem_nhds h59] with s hs
      exact childA_lam_linear (le_of_lt hs)
    have hd : HasDerivAt (fun s : ℝ => 1 - c_Lam * (61 / 64 - s)) c_Lam r := by
      have h := (hasDerivAt_const r (1 : ℝ)).sub
        (((hasDerivAt_const r (61 / 64 : ℝ)).sub (hasDerivAt_id r)).const_mul c_Lam)
      rwa [show (0 : ℝ) - c_Lam * (0 - 1) = c_Lam by ring] at h
    rw [hev.deriv_eq, hd.deriv, abs_of_pos hc0]; linarith
  · push Not at h59
    have hd_τ : HasDerivAt (fun s => Real.smoothTransition (32 * (61 / 64 - s)))
        (deriv Real.smoothTransition (32 * (61 / 64 - r)) * (-32)) r := by
      have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
        (32 * (61 / 64 - r))).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => 32 * (61 / 64 - s)) (-32) r := by
        have h := ((hasDerivAt_const r (61 / 64 : ℝ)).sub (hasDerivAt_id r)).const_mul (32 : ℝ)
        rwa [show (32 : ℝ) * (0 - 1) = -32 by norm_num] at h
      exact h1.comp r h2
    have hd_sub : HasDerivAt (fun s : ℝ => 61 / 64 - s) (-1) r := by
      have h := (hasDerivAt_const r (61 / 64 : ℝ)).sub (hasDerivAt_id r)
      rwa [show (0 : ℝ) - 1 = -1 by norm_num] at h
    have hd : HasDerivAt (childA_lam c_Lam)
        (-(c_Lam * (deriv Real.smoothTransition (32 * (61 / 64 - r)) * (-32) * (61 / 64 - r) +
          Real.smoothTransition (32 * (61 / 64 - r)) * (-1)))) r := by
      have h := (hasDerivAt_const r (1 : ℝ)).sub ((hd_τ.mul hd_sub).const_mul c_Lam)
      rwa [zero_sub] at h
    rw [hd.deriv]
    have hnn := deriv_childA_lam_nonneg hc0 r
    rw [hd.deriv] at hnn
    rw [abs_of_nonneg hnn]
    have hd0 : 0 ≤ deriv Real.smoothTransition (32 * (61 / 64 - r)) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hdM : deriv Real.smoothTransition (32 * (61 / 64 - r)) ≤ M_ST :=
      (le_abs_self _).trans (hM_bd _)
    have hst1 : Real.smoothTransition (32 * (61 / 64 - r)) ≤ 1 := Real.smoothTransition.le_one _
    have h32 : 32 * (61 / 64 - r) ≤ 1 := by linarith
    have h32nn : 0 ≤ 32 * (61 / 64 - r) := by linarith
    have hprod : deriv Real.smoothTransition (32 * (61 / 64 - r)) * (32 * (61 / 64 - r)) ≤ M_ST := by
      nlinarith
    have hbound : -(c_Lam * (deriv Real.smoothTransition (32 * (61 / 64 - r)) * (-32) * (61 / 64 - r) +
        Real.smoothTransition (32 * (61 / 64 - r)) * (-1))) =
        c_Lam * (deriv Real.smoothTransition (32 * (61 / 64 - r)) * (32 * (61 / 64 - r)) +
          Real.smoothTransition (32 * (61 / 64 - r))) := by ring
    rw [hbound]
    nlinarith

/-- Exact `fderiv` lower bound on the 2D radial-polar map
`u ↦ childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))` for `29/32 ≤ ‖x‖ < 59/64`. -/
private lemma r2b_09b_prodFst_fderiv_lower {φ c_Lam : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    {x : Euc 2} (hr0 : 29 / 32 ≤ ‖x‖) (hr1 : ‖x‖ < 59 / 64) (dx : Euc 2) :
    c_Lam * ‖dx‖ ≤ ‖fderiv ℝ (fun u : Euc 2 =>
        childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) x dx‖ := by
  set r : ℝ := ‖x‖
  have hr_pos : 0 < r := by linarith
  have hrx_ne : x ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  set a : ℝ := 1 - (61 / 64 : ℝ) * c_Lam
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith
  have hopen : IsOpen {u : Euc 2 | 0 < ‖u‖ ∧ ‖u‖ < 59 / 64} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hev : (fun u : Euc 2 => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) =ᶠ[𝓝 x]
      fun u => r2b_09b_rotCLM (φ + Real.pi) (c_Lam • u + a • (‖u‖⁻¹ • u)) := by
    filter_upwards [hopen.mem_nhds ⟨hr_pos, hr1⟩] with u hu
    rw [childA_lam_linear hu.2.le, ← r2b_09b_rotAngle2D_pi_add, ← r2b_09b_rotAngle2D_smul]
    change rotAngle2D (φ + Real.pi) ((1 - c_Lam * (61 / 64 - ‖u‖)) • (‖u‖⁻¹ • u)) =
      rotAngle2D (φ + Real.pi) (c_Lam • u + a • (‖u‖⁻¹ • u))
    congr 1
    have hun : ‖u‖ ≠ 0 := hu.1.ne'
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a]
    field_simp [hun]; ring
  rw [hev.fderiv_eq]
  have hnorm_fd := r2b_09b_hasFDerivAt_norm_euc2 hrx_ne
  have hinv_fd : HasFDerivAt (fun u : Euc 2 => ‖u‖⁻¹) (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)) x := by
    have := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt x hnorm_fd
    simpa [Function.comp_def, smul_smul] using this
  have hunit_fd : HasFDerivAt (fun u : Euc 2 => ‖u‖⁻¹ • u)
      (r⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) +
        (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)).smulRight x) x :=
    hinv_fd.smul (hasFDerivAt_id x)
  have hinner_fd : HasFDerivAt (fun u : Euc 2 => c_Lam • u + a • (‖u‖⁻¹ • u))
      (c_Lam • ContinuousLinearMap.id ℝ (Euc 2) +
        a • (r⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) +
          (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)).smulRight x)) x :=
    ((hasFDerivAt_id x).const_smul c_Lam).add (hunit_fd.const_smul a)
  have hfull := (r2b_09b_rotCLM (φ + Real.pi)).hasFDerivAt.comp x hinner_fd
  change c_Lam * ‖dx‖ ≤ ‖fderiv ℝ ((r2b_09b_rotCLM (φ + Real.pi)) ∘
      (fun u : Euc 2 => c_Lam • u + a • (‖u‖⁻¹ • u))) x dx‖
  rw [hfull.fderiv, ContinuousLinearMap.comp_apply, r2b_09b_rotCLM_norm]
  set w : Euc 2 := (c_Lam • ContinuousLinearMap.id ℝ (Euc 2) +
      a • (r⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) +
        (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)).smulRight x)) dx
  have hinner_ge : c_Lam * ‖dx‖ ^ 2 ≤ ⟪dx, w⟫ := by
    have hw_eq : w = c_Lam • dx + (a * r⁻¹) • (dx - (r⁻¹ * ⟪r⁻¹ • x, dx⟫) • x) := by
      dsimp only [w]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [real_inner_smul_left]; field_simp [hr_pos.ne']; ring
    rw [hw_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm x dx]
    have hcs : (⟪x, dx⟫) ^ 2 ≤ r ^ 2 * ‖dx‖ ^ 2 := by
      have h := abs_real_inner_le_norm x dx
      have hsq : |⟪x, dx⟫| ^ 2 ≤ (r * ‖dx‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs, mul_pow] using hsq
    have hnonneg : 0 ≤ ‖dx‖ ^ 2 - r⁻¹ * (r⁻¹ * ⟪x, dx⟫) * ⟪x, dx⟫ := by
      have hr2 : 0 < r ^ 2 := pow_pos hr_pos 2
      have h1 : r⁻¹ * (r⁻¹ * ⟪x, dx⟫) * ⟪x, dx⟫ = ⟪x, dx⟫ ^ 2 / r ^ 2 := by field_simp [hr_pos.ne']
      rw [h1, sub_nonneg, div_le_iff₀ hr2]; linarith
    have har : 0 ≤ a * r⁻¹ := mul_nonneg ha_pos.le (inv_nonneg.mpr hr_pos.le)
    nlinarith
  have hcs_w : ⟪dx, w⟫ ≤ ‖dx‖ * ‖w‖ := real_inner_le_norm dx w
  by_cases hdx : ‖dx‖ = 0
  · rw [hdx, mul_zero]; exact norm_nonneg _
  · have hdxp : 0 < ‖dx‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdx)
    nlinarith

/-- Global monotonicity lower bound on the 2D radial-polar map `u ↦ lam(‖u‖) • rotAngle2D φ (-u/‖u‖)`
on `{29/32 ≤ ‖u‖ ≤ 15/16}`. -/
private lemma r2b_09b_prodFst_mono_lower {φ c_Lam : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    {x₁ x₂ : Euc 2}
    (h1a : 29 / 32 ≤ ‖x₁‖) (h1b : ‖x₁‖ ≤ 15 / 16)
    (h2a : 29 / 32 ≤ ‖x₂‖) (h2b : ‖x₂‖ ≤ 15 / 16) :
    c_Lam * Real.smoothTransition (1 / 2) * ‖x₁ - x₂‖ ≤
      ‖childA_lam c_Lam ‖x₁‖ • rotAngle2D φ (-(‖x₁‖⁻¹ • x₁)) -
        childA_lam c_Lam ‖x₂‖ • rotAngle2D φ (-(‖x₂‖⁻¹ • x₂))‖ := by
  set c_min : ℝ := c_Lam * Real.smoothTransition (1 / 2)
  have hst0 : 0 < Real.smoothTransition (1 / 2) := Real.smoothTransition.pos_of_pos (by norm_num)
  have hst1 : Real.smoothTransition (1 / 2) ≤ 1 := Real.smoothTransition.le_one _
  have hcmin0 : 0 < c_min := mul_pos hc0 hst0
  have hcmin_le : c_min ≤ 1 / 2 := by nlinarith
  set r₁ := ‖x₁‖
  set r₂ := ‖x₂‖
  have hr1p : 0 < r₁ := by linarith
  have hr2p : 0 < r₂ := by linarith
  set f₁ := childA_lam c_Lam r₁
  set f₂ := childA_lam c_Lam r₂
  have hf1_ge : c_min * r₁ ≤ f₁ := by
    have := (childA_lam_bounds hc0 h1a (by linarith)).1; nlinarith
  have hf2_ge : c_min * r₂ ≤ f₂ := by
    have := (childA_lam_bounds hc0 h2a (by linarith)).1; nlinarith
  have hdiff_ge : c_min * (r₁ - r₂) ^ 2 ≤ (f₁ - f₂) * (r₁ - r₂) := by
    let g : ℝ → ℝ := fun s => childA_lam c_Lam s - c_min * s
    have hg_mono : MonotoneOn g (Set.Icc (29 / 32 : ℝ) (15 / 16)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (((contDiff_childA_lam c_Lam).continuous.sub (continuous_const.mul continuous_id)).continuousOn)
        (fun s _ => (((contDiff_childA_lam c_Lam).differentiable (by simp) s).sub
          ((differentiable_const _).mul differentiable_id s)).differentiableWithinAt)
        fun s hs => ?_
      have hs_hi : s ≤ 15 / 16 := (interior_Icc (a := (29 / 32 : ℝ)) (b := 15 / 16) ▸ hs).2.le
      have hdg : HasDerivAt g (deriv (childA_lam c_Lam) s - c_min) s := by
        have h1 := ((contDiff_childA_lam c_Lam).differentiable (by simp) s).hasDerivAt
        have h2 : HasDerivAt (fun t : ℝ => c_min * t) c_min s := by
          simpa using (hasDerivAt_id s).const_mul c_min
        exact h1.sub h2
      rw [hdg.deriv]
      linarith [r2b_09b_deriv_lam_ge_on_le_15_16 hc0 hs_hi]
    rcases le_total r₁ r₂ with hle | hle
    · have := hg_mono ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ hle
      dsimp only [g] at this; nlinarith
    · have := hg_mono ⟨h2a, h2b⟩ ⟨h1a, h1b⟩ hle
      dsimp only [g] at this; nlinarith
  set d := childA_lam c_Lam r₁ • rotAngle2D φ (-(r₁⁻¹ • x₁)) -
      childA_lam c_Lam r₂ • rotAngle2D φ (-(r₂⁻¹ • x₂))
  have hd_eq : d = r2b_09b_rotCLM (φ + Real.pi) ((f₁ * r₁⁻¹) • x₁ - (f₂ * r₂⁻¹) • x₂) := by
    dsimp only [d, r2b_09b_rotCLM]
    rw [← r2b_09b_rotAngle2D_pi_add, ← r2b_09b_rotAngle2D_pi_add, ← r2b_09b_rotAngle2D_smul,
      ← r2b_09b_rotAngle2D_smul, smul_smul, smul_smul]
    ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
  rw [hd_eq, r2b_09b_rotCLM_norm]
  set w := (f₁ * r₁⁻¹) • x₁ - (f₂ * r₂⁻¹) • x₂
  have hinner_ge : c_min * ‖x₁ - x₂‖ ^ 2 ≤ ⟪w, x₁ - x₂⟫ := by
    have hnorm_sub : ‖x₁ - x₂‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * ⟪x₁, x₂⟫ := by
      rw [norm_sub_sq_real]; ring
    have hw_in : ⟪w, x₁ - x₂⟫ = f₁ * r₁ + f₂ * r₂ - (f₁ * r₁⁻¹ + f₂ * r₂⁻¹) * ⟪x₁, x₂⟫ := by
      dsimp only [w]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x₁ x₂]
      change f₁ * r₁⁻¹ * r₁ ^ 2 - f₁ * r₁⁻¹ * ⟪x₁, x₂⟫ -
        (f₂ * r₂⁻¹ * ⟪x₁, x₂⟫ - f₂ * r₂⁻¹ * r₂ ^ 2) = _
      field_simp [hr1p.ne', hr2p.ne']; ring
    have hcs : ⟪x₁, x₂⟫ ≤ r₁ * r₂ := real_inner_le_norm x₁ x₂
    have h1m : 0 ≤ r₁ * r₂ - ⟪x₁, x₂⟫ := by linarith
    have hcoef : 2 * c_min ≤ f₁ * r₁⁻¹ + f₂ * r₂⁻¹ := by
      have h1 : c_min ≤ f₁ * r₁⁻¹ := (le_mul_inv_iff₀ hr1p).mpr hf1_ge
      have h2 : c_min ≤ f₂ * r₂⁻¹ := (le_mul_inv_iff₀ hr2p).mpr hf2_ge
      linarith
    have hmul : 2 * c_min * (r₁ * r₂ - ⟪x₁, x₂⟫) ≤ (f₁ * r₁⁻¹ + f₂ * r₂⁻¹) * (r₁ * r₂ - ⟪x₁, x₂⟫) :=
      mul_le_mul_of_nonneg_right hcoef h1m
    have halg : (f₁ * r₁⁻¹ + f₂ * r₂⁻¹) * (r₁ * r₂) = f₁ * r₂ + f₂ * r₁ := by
      field_simp [hr1p.ne', hr2p.ne']
    rw [hw_in, hnorm_sub]
    nlinarith
  have hcs_w : ⟪w, x₁ - x₂⟫ ≤ ‖w‖ * ‖x₁ - x₂‖ := real_inner_le_norm w (x₁ - x₂)
  by_cases h0 : ‖x₁ - x₂‖ = 0
  · rw [h0, mul_zero]; exact norm_nonneg _
  · have hp : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- `ε_t1`-independent reference map `Φ₀(x, w) = (lam(‖x‖) • rotAngle2D φ (-x/‖x‖), w)`. -/
private def r2b_09b_Phi0 (φ c_Lam : ℝ) (q : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (childA_lam c_Lam ‖euc4FstCLM q‖ • rotAngle2D φ (-(‖euc4FstCLM q‖⁻¹ • euc4FstCLM q)),
     euc4SndCLM q)

/-- `ε_t1`-independent flat collar pullback `H_flat(x, w) = tr.H_inv (s2bCollarOutPt (!isB) θ'(x) w t_c)`. -/
private def r2b_09b_Hflat
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (φ t_c : ℝ) (q : Euc4) : Euc4 :=
  tr.H_inv (s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖euc4FstCLM q‖⁻¹ • euc4FstCLM q))) (euc4SndCLM q) t_c)

/-- `ε_t1`-independent straightened map `Φ_str(x, w)`. -/
private def r2b_09b_PhiStr
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (φ t_c c_Lam : ℝ) (q : Euc4) : Euc4 :=
  let h := r2b_09b_Hflat tr φ t_c q
  let e := euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM q‖ • euc4FstCLM h, euc4SndCLM h)
  (1 - r2b_09b_betaStr ‖euc4FstCLM q‖) • e + r2b_09b_betaStr ‖euc4FstCLM q‖ • r2b_09b_Phi0 φ c_Lam q

set_option maxHeartbeats 600000 in
omit [SecondCountableTopology M] in
/-- Key `ε_t1`-independent `fderiv` perturbation estimate for `Φ_str - Φ₀`:
`‖fderiv (Φ_str - Φ₀) q v‖ ≤ (129 * M_ST + 10) * η * ‖v‖` on `3/4 ≤ ‖x‖ ≤ 15/16`. -/
private lemma r2b_09b_fderiv_PhiStr_sub_Phi0_le
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {φ t_c c_Lam M_ST η : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (hM_ge : 1 ≤ M_ST) (hM_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_ST)
    (hη0 : 0 < η)
    {q : Euc4} (hr0 : 3 / 4 ≤ ‖euc4FstCLM q‖) (hr1 : ‖euc4FstCLM q‖ ≤ 15 / 16)
    (hV : s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖euc4FstCLM q‖⁻¹ • euc4FstCLM q))) (euc4SndCLM q) t_c ∈ tr.V_col)
    (hC0 : ‖r2b_09b_Hflat tr φ t_c q -
      euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM q‖⁻¹ • euc4FstCLM q)), euc4SndCLM q)‖ < η)
    (hC1 : ‖fderiv ℝ (fun q' : Euc4 =>
      tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q') (euc4SndCLM q') t_c) -
        euc2ProdToEuc4 (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q', euc4SndCLM q'))
      (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM q‖⁻¹ • euc4FstCLM q)), euc4SndCLM q))‖ < η)
    (v : Euc4) :
    DifferentiableAt ℝ (fun q' => r2b_09b_PhiStr tr φ t_c c_Lam q' - r2b_09b_Phi0 φ c_Lam q') q ∧
    ‖fderiv ℝ (fun q' => r2b_09b_PhiStr tr φ t_c c_Lam q' - r2b_09b_Phi0 φ c_Lam q') q v‖ ≤
      (129 * M_ST + 10) * η * ‖v‖ := by
  set x := euc4FstCLM q
  set w := euc4SndCLM q
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  set θ' : Euc 2 := rotAngle2D φ (-(‖x‖⁻¹ • x))
  have hθ'_n : ‖θ'‖ = 1 := by
    dsimp only [θ']; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
  set q0 : Euc4 := euc2ProdToEuc4 (θ', w)
  let T : Euc4 → Euc4 := fun q' =>
    euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q')), euc4SndCLM q')
  let D_H : Euc4 → Euc4 := fun q' =>
    tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q') (euc4SndCLM q') t_c) -
      euc2ProdToEuc4 (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q', euc4SndCLM q')
  let D_flat : Euc4 → Euc4 := fun q' => r2b_09b_Hflat tr φ t_c q' - T q'
  have hT_cd : ContDiffAt ℝ ∞ T q := by
    have hn : ContDiffAt ℝ ∞ (fun q' : Euc4 => ‖euc4FstCLM q'‖) q :=
      (r2b_09b_contDiffAt_norm_euc2 hx_ne).comp q euc4FstCLM.contDiff.contDiffAt
    have hu : ContDiffAt ℝ ∞ (fun q' : Euc4 => -(‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q')) q :=
      ((hn.inv hx_pos.ne').smul euc4FstCLM.contDiff.contDiffAt).neg
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp q
      (((r2b_09b_rotCLM_contDiff φ).contDiffAt.comp q hu).prodMk euc4SndCLM.contDiff.contDiffAt)
  have hDH_cd : ContDiffAt ℝ ∞ D_H q0 := by
    have hq0f : euc4FstCLM q0 = θ' := r2b_09b_fst_euc2Prod θ' w
    have hq0s : euc4SndCLM q0 = w := r2b_09b_snd_euc2Prod θ' w
    have hθ_ne : θ' ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ'_n]; norm_num)
    have hn : ContDiffAt ℝ ∞ (fun q' : Euc4 => ‖euc4FstCLM q'‖) q0 :=
      (r2b_09b_contDiffAt_norm_euc2 (by rw [hq0f]; exact hθ_ne)).comp q0 euc4FstCLM.contDiff.contDiffAt
    have hu : ContDiffAt ℝ ∞ (fun q' : Euc4 => ‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q') q0 :=
      (hn.inv (by rw [hq0f, hθ'_n]; norm_num)).smul euc4FstCLM.contDiff.contDiffAt
    have hout : ContDiffAt ℝ ∞ (fun q' : Euc4 =>
        s2bCollarOutPt (!isB) (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q') (euc4SndCLM q') t_c) q0 := by
      have hEq : (fun q' : Euc4 =>
          s2bCollarOutPt (!isB) (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q') (euc4SndCLM q') t_c) =
          (fun p : (Euc 2 × Euc 2) × ℝ => s2bCollarOutPt (!isB) p.1.1 p.1.2 p.2) ∘
            (fun q' : Euc4 => ((‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q', euc4SndCLM q'), t_c)) := rfl
      rw [hEq]
      exact (s2b_contDiff_collarOutPt (!isB)).contDiffAt.comp q0
        ((hu.prodMk euc4SndCLM.contDiff.contDiffAt).prodMk contDiffAt_const)
    have hmem : s2bCollarOutPt (!isB) (‖euc4FstCLM q0‖⁻¹ • euc4FstCLM q0) (euc4SndCLM q0) t_c ∈ tr.V_col := by
      rw [hq0f, hq0s, hθ'_n, inv_one, one_smul]; exact hV
    exact ((tr.hHinv_cd.contDiffAt (tr.hV_open.mem_nhds hmem)).comp q0 hout).sub
      (contDiff_euc2ProdToEuc4.contDiffAt.comp q0 (hu.prodMk euc4SndCLM.contDiff.contDiffAt))
  have hDflat_eq : D_flat =ᶠ[𝓝 q] D_H ∘ T := by
    have hopen : IsOpen {q' : Euc4 | 0 < ‖euc4FstCLM q'‖} :=
      isOpen_lt continuous_const euc4FstCLM.continuous.norm
    filter_upwards [hopen.mem_nhds hx_pos] with q' hq'
    dsimp only [D_flat, D_H, T, r2b_09b_Hflat, Function.comp_apply]
    rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
    have h1 : ‖rotAngle2D φ (-(‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q'))‖ = 1 := by
      rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hq', inv_mul_cancel₀ hq'.ne']
    rw [h1, inv_one, one_smul]
  have hDflat_cd : ContDiffAt ℝ ∞ D_flat q :=
    (hDH_cd.comp q hT_cd).congr_of_eventuallyEq hDflat_eq
  have hDflat_diff : DifferentiableAt ℝ D_flat q := hDflat_cd.differentiableAt (by simp)
  have hT_fd : ‖fderiv ℝ T q v‖ ≤ 5 * ‖v‖ := by
    have hf_eq : euc4FstCLM ∘ T =
        (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) ∘ euc4FstCLM := by
      funext q'; exact r2b_09b_fst_euc2Prod _ _
    have hs_eq : euc4SndCLM ∘ T = euc4SndCLM := by
      funext q'; exact r2b_09b_snd_euc2Prod _ _
    have hTf : euc4FstCLM (fderiv ℝ T q v) =
        fderiv ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x (euc4FstCLM v) := by
      have h1 := euc4FstCLM.hasFDerivAt.comp q (hT_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hf_eq] at h1
      have hrot_d : DifferentiableAt ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x := by
        have hu : ContDiffAt ℝ ∞ (fun u : Euc 2 => -(‖u‖⁻¹ • u)) x :=
          (((r2b_09b_contDiffAt_norm_euc2 hx_ne).inv hx_pos.ne').smul contDiffAt_id).neg
        exact ((r2b_09b_rotCLM_contDiff φ).contDiffAt.comp x hu).differentiableAt (by simp)
      have h2 := hrot_d.hasFDerivAt.comp q euc4FstCLM.hasFDerivAt
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h1.unique h2)
    have hTs : euc4SndCLM (fderiv ℝ T q v) = euc4SndCLM v := by
      have h1 := euc4SndCLM.hasFDerivAt.comp q (hT_cd.differentiableAt (by simp)).hasFDerivAt
      rw [hs_eq] at h1
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (h1.unique euc4SndCLM.hasFDerivAt)
    calc ‖fderiv ℝ T q v‖
        ≤ ‖euc4FstCLM (fderiv ℝ T q v)‖ + ‖euc4SndCLM (fderiv ℝ T q v)‖ :=
          r2b_09b_norm_le_fst_add_snd _
      _ ≤ 4 * ‖euc4FstCLM v‖ + ‖euc4SndCLM v‖ := by
          rw [hTf, hTs]; linarith [r2b_09b_unitRot_fderiv_norm_le (φ := φ) hr0 (euc4FstCLM v)]
      _ ≤ 5 * ‖v‖ := by linarith [r2b_09b_norm_fst_le v, r2b_09b_norm_snd_le v]
  have hDflat_fd : ‖fderiv ℝ D_flat q v‖ ≤ 5 * η * ‖v‖ := by
    rw [hDflat_eq.fderiv_eq,
      fderiv_comp q (hDH_cd.differentiableAt (by simp)) (hT_cd.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply]
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ D_H q0) (fderiv ℝ T q v)
    have h2 : ‖fderiv ℝ D_H q0‖ * ‖fderiv ℝ T q v‖ ≤ η * (5 * ‖v‖) :=
      mul_le_mul hC1.le hT_fd (norm_nonneg _) hη0.le
    linarith
  let lam_f : Euc4 → ℝ := fun q' => childA_lam c_Lam ‖euc4FstCLM q'‖
  let Delta : Euc4 → Euc4 := fun q' =>
    euc2ProdToEuc4 (lam_f q' • euc4FstCLM (D_flat q'), euc4SndCLM (D_flat q'))
  have hEq_sub : (fun q' => r2b_09b_PhiStr tr φ t_c c_Lam q' - r2b_09b_Phi0 φ c_Lam q') =
      fun q' => (1 - r2b_09b_betaStr ‖euc4FstCLM q'‖) • Delta q' := by
    funext q'
    unfold r2b_09b_PhiStr r2b_09b_Phi0
    ext i; fin_cases i <;>
      simp [Delta, D_flat, T, lam_f, euc2ProdToEuc4, mkEuc4, euc4FstCLM, euc4SndCLM,
        euc4ToEuc2Prod, mkEuc2] <;> ring
  rw [hEq_sub]
  have hn_fd : HasFDerivAt (fun q' : Euc4 => ‖euc4FstCLM q'‖)
      ((‖x‖⁻¹ • innerSL ℝ x).comp euc4FstCLM) q :=
    (r2b_09b_hasFDerivAt_norm_euc2 hx_ne).comp q euc4FstCLM.hasFDerivAt
  have hn_val : |(‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)| ≤ ‖v‖ := by
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hx_pos]
    have hcs := abs_real_inner_le_norm x (euc4FstCLM v)
    have h1 : ‖x‖⁻¹ * |⟪x, euc4FstCLM v⟫| ≤ ‖x‖⁻¹ * (‖x‖ * ‖euc4FstCLM v‖) :=
      mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hx_pos.le)
    rw [inv_mul_cancel_left₀ hx_pos.ne'] at h1
    exact h1.trans (r2b_09b_norm_fst_le v)
  have hlam_b : 0 ≤ lam_f q ∧ lam_f q ≤ 1 := by
    have hm : Monotone (childA_lam c_Lam) :=
      monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
        fun s => deriv_childA_lam_nonneg hc0 s
    have h2 : childA_lam c_Lam (3 / 4) ≤ lam_f q := hm hr0
    have h3 : lam_f q ≤ childA_lam c_Lam 1 := hm (by linarith)
    rw [childA_lam_eq_one (by norm_num)] at h3
    rw [childA_lam_linear (by norm_num)] at h2
    exact ⟨by nlinarith, h3⟩
  have hlam_fd : HasFDerivAt lam_f ((deriv (childA_lam c_Lam) ‖x‖) • ((‖x‖⁻¹ • innerSL ℝ x).comp euc4FstCLM)) q :=
    show HasFDerivAt (childA_lam c_Lam ∘ fun q' : Euc4 => ‖euc4FstCLM q'‖) _ q from
      (((contDiff_childA_lam c_Lam).differentiable (by simp) ‖x‖).hasDerivAt).comp_hasFDerivAt q hn_fd
  have hbeta_fd : HasFDerivAt (fun q' : Euc4 => 1 - r2b_09b_betaStr ‖euc4FstCLM q'‖)
      ((-(deriv r2b_09b_betaStr ‖x‖)) • ((‖x‖⁻¹ • innerSL ℝ x).comp euc4FstCLM)) q := by
    have h1 := ((contDiff_r2b_09b_betaStr.differentiable (by simp) ‖x‖).hasDerivAt).comp_hasFDerivAt q hn_fd
    have h2 := (hasFDerivAt_const (1 : ℝ) q).sub h1
    have hL : (0 : Euc4 →L[ℝ] ℝ) - deriv r2b_09b_betaStr ‖x‖ • ((‖x‖⁻¹ • innerSL ℝ x).comp euc4FstCLM) =
        (-(deriv r2b_09b_betaStr ‖x‖)) • ((‖x‖⁻¹ • innerSL ℝ x).comp euc4FstCLM) := by
      ext u; simp
    rwa [hL] at h2
  have hFst_fd : HasFDerivAt (fun q' => lam_f q' • euc4FstCLM (D_flat q'))
      (lam_f q • (euc4FstCLM.comp (fderiv ℝ D_flat q)) +
        ((deriv (childA_lam c_Lam) ‖x‖) • ((‖x‖⁻¹ • innerSL ℝ x).comp euc4FstCLM)).smulRight (euc4FstCLM (D_flat q))) q :=
    hlam_fd.smul (euc4FstCLM.hasFDerivAt.comp q hDflat_diff.hasFDerivAt)
  have hSnd_fd : HasFDerivAt (fun q' => euc4SndCLM (D_flat q'))
      (euc4SndCLM.comp (fderiv ℝ D_flat q)) q :=
    euc4SndCLM.hasFDerivAt.comp q hDflat_diff.hasFDerivAt
  have hDelta_fd : HasFDerivAt Delta
      (euc2ProdToEuc4CLM.comp
        ((lam_f q • (euc4FstCLM.comp (fderiv ℝ D_flat q)) +
          ((deriv (childA_lam c_Lam) ‖x‖) • ((‖x‖⁻¹ • innerSL ℝ x).comp euc4FstCLM)).smulRight (euc4FstCLM (D_flat q))).prod
          (euc4SndCLM.comp (fderiv ℝ D_flat q)))) q :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp q (hFst_fd.prodMk hSnd_fd)
  have hFull_fd : HasFDerivAt (fun q' => (1 - r2b_09b_betaStr ‖euc4FstCLM q'‖) • Delta q') _ q :=
    hbeta_fd.smul hDelta_fd
  refine ⟨hFull_fd.differentiableAt, ?_⟩
  rw [hFull_fd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_eq_mul]
  have hDelta_norm : ‖Delta q‖ ≤ η := by
    have hsq : ‖Delta q‖ ^ 2 ≤ ‖D_flat q‖ ^ 2 := by
      rw [r2b_09b_norm_sq_euc4 (Delta q), r2b_09b_norm_sq_euc4 (D_flat q)]
      dsimp only [Delta]; rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, norm_smul,
        Real.norm_of_nonneg hlam_b.1]
      have hlam2 : lam_f q ^ 2 ≤ 1 := by nlinarith [hlam_b.1, hlam_b.2]
      nlinarith [sq_nonneg ‖euc4FstCLM (D_flat q)‖]
    have hDf : ‖D_flat q‖ < η := hC0
    nlinarith [norm_nonneg (Delta q), norm_nonneg (D_flat q)]
  have hbeta_b := r2b_09b_betaStr_bounds ‖x‖
  have h1mb : |1 - r2b_09b_betaStr ‖x‖| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [hbeta_b.2])]; linarith [hbeta_b.1]
  have hdbeta_le : |deriv r2b_09b_betaStr ‖x‖| ≤ 128 * M_ST := by
    rw [r2b_09b_deriv_betaStr_eq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    linarith [hM_bd (128 * (59 / 64 - ‖x‖))]
  have hdlam_le := r2b_09b_abs_deriv_lam_le hc0 hc_le hM_ge hM_bd hr1
  have hterm1 : ‖(1 - r2b_09b_betaStr ‖x‖) • euc2ProdToEuc4CLM
      (lam_f q • euc4FstCLM (fderiv ℝ D_flat q v) +
        (deriv (childA_lam c_Lam) ‖x‖ * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • euc4FstCLM (D_flat q),
       euc4SndCLM (fderiv ℝ D_flat q v))‖ ≤ (M_ST + 10) * η * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hvec : ‖euc2ProdToEuc4CLM
        (lam_f q • euc4FstCLM (fderiv ℝ D_flat q v) +
          (deriv (childA_lam c_Lam) ‖x‖ * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • euc4FstCLM (D_flat q),
         euc4SndCLM (fderiv ℝ D_flat q v))‖ ≤ (M_ST + 10) * η * ‖v‖ := by
      calc ‖euc2ProdToEuc4CLM _‖
          ≤ ‖lam_f q • euc4FstCLM (fderiv ℝ D_flat q v) +
              (deriv (childA_lam c_Lam) ‖x‖ * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • euc4FstCLM (D_flat q)‖ +
            ‖euc4SndCLM (fderiv ℝ D_flat q v)‖ := by
            have := r2b_09b_norm_le_fst_add_snd (euc2ProdToEuc4
              (lam_f q • euc4FstCLM (fderiv ℝ D_flat q v) +
                (deriv (childA_lam c_Lam) ‖x‖ * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • euc4FstCLM (D_flat q),
               euc4SndCLM (fderiv ℝ D_flat q v)))
            rwa [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod] at this
        _ ≤ (‖lam_f q • euc4FstCLM (fderiv ℝ D_flat q v)‖ +
              ‖(deriv (childA_lam c_Lam) ‖x‖ * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • euc4FstCLM (D_flat q)‖) +
            ‖euc4SndCLM (fderiv ℝ D_flat q v)‖ := by
            linarith [norm_add_le (lam_f q • euc4FstCLM (fderiv ℝ D_flat q v))
              ((deriv (childA_lam c_Lam) ‖x‖ * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • euc4FstCLM (D_flat q))]
        _ ≤ 5 * η * ‖v‖ + M_ST * ‖v‖ * η + 5 * η * ‖v‖ := by
            have ha : ‖lam_f q • euc4FstCLM (fderiv ℝ D_flat q v)‖ ≤ 5 * η * ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg hlam_b.1]
              have h1 : ‖euc4FstCLM (fderiv ℝ D_flat q v)‖ ≤ 5 * η * ‖v‖ :=
                (r2b_09b_norm_fst_le _).trans hDflat_fd
              nlinarith [norm_nonneg (euc4FstCLM (fderiv ℝ D_flat q v))]
            have hb : ‖(deriv (childA_lam c_Lam) ‖x‖ * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) •
                euc4FstCLM (D_flat q)‖ ≤ M_ST * ‖v‖ * η := by
              rw [norm_smul, Real.norm_eq_abs, abs_mul]
              have h1 : |deriv (childA_lam c_Lam) ‖x‖| * |(‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)| ≤ M_ST * ‖v‖ :=
                mul_le_mul hdlam_le hn_val (abs_nonneg _) (by linarith)
              have h2 : ‖euc4FstCLM (D_flat q)‖ ≤ η := (r2b_09b_norm_fst_le _).trans hC0.le
              exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            have hc : ‖euc4SndCLM (fderiv ℝ D_flat q v)‖ ≤ 5 * η * ‖v‖ :=
              (r2b_09b_norm_snd_le _).trans hDflat_fd
            linarith
        _ = (M_ST + 10) * η * ‖v‖ := by ring
    exact (mul_le_mul h1mb hvec (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hterm2 : ‖(-(deriv r2b_09b_betaStr ‖x‖) * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • Delta q‖ ≤
      128 * M_ST * η * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
    have h1 : |deriv r2b_09b_betaStr ‖x‖| * |(‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)| ≤ 128 * M_ST * ‖v‖ :=
      mul_le_mul hdbeta_le hn_val (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1 hDelta_norm (norm_nonneg _) (by positivity)
    linarith
  have htri : ‖(1 - r2b_09b_betaStr ‖x‖) • euc2ProdToEuc4CLM
        (lam_f q • euc4FstCLM (fderiv ℝ D_flat q v) +
          (deriv (childA_lam c_Lam) ‖x‖ * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • euc4FstCLM (D_flat q),
         euc4SndCLM (fderiv ℝ D_flat q v)) +
      (-(deriv r2b_09b_betaStr ‖x‖) * (‖x‖⁻¹ • innerSL ℝ x) (euc4FstCLM v)) • Delta q‖ ≤
      (129 * M_ST + 10) * η * ‖v‖ := by
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (M_ST + 10) * η * ‖v‖ + 128 * M_ST * η * ‖v‖ := add_le_add hterm1 hterm2
      _ = (129 * M_ST + 10) * η * ‖v‖ := by ring
  simpa only [smul_apply, smul_eq_mul] using htri

omit [SecondCountableTopology M] in
/-- Bijectivity of `fderiv ℝ (r2b_09b_PhiStr ...)` on `{29/32 ≤ ‖x‖ < 59/64}` whenever
`(129 * M_ST + 10) * η < c_Lam / 2` (100% independent of `ε_t1`!). -/
private lemma r2b_09b_PhiStr_bij_fderiv
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {φ t_c c_Lam M_ST η : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (hM_ge : 1 ≤ M_ST) (hM_bd : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_ST)
    (hη0 : 0 < η) (hη_sm : (129 * M_ST + 10) * η < c_Lam / 2)
    {q : Euc4} (hr0 : 29 / 32 ≤ ‖euc4FstCLM q‖) (hr1 : ‖euc4FstCLM q‖ < 59 / 64)
    (hV : s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖euc4FstCLM q‖⁻¹ • euc4FstCLM q))) (euc4SndCLM q) t_c ∈ tr.V_col)
    (hC0 : ‖r2b_09b_Hflat tr φ t_c q -
      euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM q‖⁻¹ • euc4FstCLM q)), euc4SndCLM q)‖ < η)
    (hC1 : ‖fderiv ℝ (fun q' : Euc4 =>
      tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q') (euc4SndCLM q') t_c) -
        euc2ProdToEuc4 (‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q', euc4SndCLM q'))
      (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM q‖⁻¹ • euc4FstCLM q)), euc4SndCLM q))‖ < η) :
    DifferentiableAt ℝ (r2b_09b_PhiStr tr φ t_c c_Lam) q ∧
    Function.Bijective (fderiv ℝ (r2b_09b_PhiStr tr φ t_c c_Lam) q) := by
  have hx_pos : 0 < ‖euc4FstCLM q‖ := by linarith
  have hx_ne : euc4FstCLM q ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  have hPhi0_diff : DifferentiableAt ℝ (r2b_09b_Phi0 φ c_Lam) q := by
    have hn : ContDiffAt ℝ ∞ (fun q' : Euc4 => ‖euc4FstCLM q'‖) q :=
      (r2b_09b_contDiffAt_norm_euc2 hx_ne).comp q euc4FstCLM.contDiff.contDiffAt
    have hlam : ContDiffAt ℝ ∞ (fun q' : Euc4 => childA_lam c_Lam ‖euc4FstCLM q'‖) q :=
      (contDiff_childA_lam c_Lam).contDiffAt.comp q hn
    have hu : ContDiffAt ℝ ∞ (fun q' : Euc4 => -(‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q')) q :=
      ((hn.inv hx_pos.ne').smul euc4FstCLM.contDiff.contDiffAt).neg
    have hrot : ContDiffAt ℝ ∞ (fun q' : Euc4 => rotAngle2D φ (-(‖euc4FstCLM q'‖⁻¹ • euc4FstCLM q'))) q :=
      (r2b_09b_rotCLM_contDiff φ).contDiffAt.comp q hu
    exact (contDiff_euc2ProdToEuc4.contDiffAt.comp q
      ((hlam.smul hrot).prodMk euc4SndCLM.contDiff.contDiffAt)).differentiableAt (by simp)
  have hSub_diff := (r2b_09b_fderiv_PhiStr_sub_Phi0_le tr hc0 hc_le hM_ge hM_bd hη0
    (by linarith) (by linarith) hV hC0 hC1 0).1
  have hPhiStr_diff : DifferentiableAt ℝ (r2b_09b_PhiStr tr φ t_c c_Lam) q := by
    have hEq : r2b_09b_PhiStr tr φ t_c c_Lam =
        (fun q' => r2b_09b_PhiStr tr φ t_c c_Lam q' - r2b_09b_Phi0 φ c_Lam q') + r2b_09b_Phi0 φ c_Lam := by
      funext q'; simp
    rw [hEq]; exact hSub_diff.add hPhi0_diff
  refine ⟨hPhiStr_diff, ?_⟩
  -- Lower bound `c_Lam * ‖v‖ ≤ ‖fderiv Phi0 q v‖`.
  have hPhi0_low : ∀ v : Euc4, c_Lam * ‖v‖ ≤ ‖fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v‖ := by
    intro v
    have hf_eq : euc4FstCLM ∘ r2b_09b_Phi0 φ c_Lam =
        (fun u : Euc 2 => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) ∘ euc4FstCLM := by
      funext q'; exact r2b_09b_fst_euc2Prod _ _
    have hs_eq : euc4SndCLM ∘ r2b_09b_Phi0 φ c_Lam = euc4SndCLM := by
      funext q'; exact r2b_09b_snd_euc2Prod _ _
    have h1f : euc4FstCLM (fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v) =
        fderiv ℝ (fun u : Euc 2 => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u)))
          (euc4FstCLM q) (euc4FstCLM v) := by
      have ha := euc4FstCLM.hasFDerivAt.comp q hPhi0_diff.hasFDerivAt
      rw [hf_eq] at ha
      have hg_d : DifferentiableAt ℝ (fun u : Euc 2 => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u)))
          (euc4FstCLM q) := by
        have hn := r2b_09b_contDiffAt_norm_euc2 hx_ne
        have hu := ((hn.inv hx_pos.ne').smul contDiffAt_id).neg
        exact (((contDiff_childA_lam c_Lam).contDiffAt.comp _ hn).smul
          ((r2b_09b_rotCLM_contDiff φ).contDiffAt.comp _ hu)).differentiableAt (by simp)
      have hb := hg_d.hasFDerivAt.comp q euc4FstCLM.hasFDerivAt
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (ha.unique hb)
    have h1s : euc4SndCLM (fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v) = euc4SndCLM v := by
      have ha := euc4SndCLM.hasFDerivAt.comp q hPhi0_diff.hasFDerivAt
      rw [hs_eq] at ha
      exact congrArg (fun L : Euc4 →L[ℝ] Euc 2 => L v) (ha.unique euc4SndCLM.hasFDerivAt)
    have hlow_f := r2b_09b_prodFst_fderiv_lower (φ := φ) hc0 hc_le hr0 hr1 (euc4FstCLM v)
    have hsq1 : (c_Lam * ‖euc4FstCLM v‖) ^ 2 ≤ ‖euc4FstCLM (fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v)‖ ^ 2 := by
      rw [h1f]; exact pow_le_pow_left₀ (by positivity) hlow_f 2
    have hsq2 : (c_Lam * ‖euc4SndCLM v‖) ^ 2 ≤ ‖euc4SndCLM (fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v)‖ ^ 2 := by
      rw [h1s, mul_pow]
      have hc2 : c_Lam ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖euc4SndCLM v‖]
    have hsqv := r2b_09b_norm_sq_euc4 v
    have hsqL := r2b_09b_norm_sq_euc4 (fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v)
    have hsq_all : (c_Lam * ‖v‖) ^ 2 ≤ ‖fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v‖ ^ 2 := by
      rw [mul_pow, hsqv, hsqL]
      rw [mul_pow] at hsq1 hsq2
      linarith
    nlinarith [norm_nonneg v, norm_nonneg (fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v)]
  have hinj : Function.Injective (fderiv ℝ (r2b_09b_PhiStr tr φ t_c c_Lam) q) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsub_le := (r2b_09b_fderiv_PhiStr_sub_Phi0_le tr hc0 hc_le hM_ge hM_bd hη0
      (by linarith) (by linarith) hV hC0 hC1 v).2
    have hfd_sub : fderiv ℝ (fun q' => r2b_09b_PhiStr tr φ t_c c_Lam q' - r2b_09b_Phi0 φ c_Lam q') q v =
        fderiv ℝ (r2b_09b_PhiStr tr φ t_c c_Lam) q v - fderiv ℝ (r2b_09b_Phi0 φ c_Lam) q v := by
      have h := hPhiStr_diff.hasFDerivAt.sub hPhi0_diff.hasFDerivAt
      exact congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) h.fderiv
    rw [hfd_sub, hv, zero_sub, norm_neg] at hsub_le
    have hlow := hPhi0_low v
    by_contra hv_ne
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    nlinarith
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end StraightEntryImmersion

/-! ## Section 3: Outer `ρ_v`-Telescoping Compactness & Master Theorem (`r2b_09b_exists_straightened_entry`) -/

section CoreInjectivityAndMaster

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 600000 in
omit [SecondCountableTopology M] in
/-- Compactness bundle on `tr : S2BCollarTransition` for the 3-term `ρ_v`-telescoping injectivity
argument on `{59/64 ≤ ‖x‖ ≤ 1}` (100% independent of `ε_s, ε_t0, ε_t1`!). -/
private lemma r2b_09b_rhoV_compact_bounds
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB)) :
    ∃ (δ_tel m_s C_t : ℝ),
      0 < δ_tel ∧ δ_tel ≤ 1 / 8 ∧ 0 < m_s ∧ 1 ≤ C_t ∧
      ∀ {s t : ℝ} {θ w : Euc 2},
        |s - 1| < δ_tel → |t| < δ_tel → 1 - δ_tel < ‖θ‖ → ‖θ‖ < 1 + δ_tel → ‖w‖ ≤ 7 / 8 →
        let H_t : ℝ → Euc 2 → Euc 2 → Euc4 := fun t' θ' w' =>
          tr.H_inv (s2bCollarOutPt (!isB) (‖θ'‖⁻¹ • θ') w' t')
        let F_rho : ℝ → ℝ → Euc 2 → Euc 2 → ℝ := fun s' t' θ' w' =>
          let p := H_t t' θ' w'
          ‖torusThickInvV (tr.H (euc2ProdToEuc4 (s' • euc4FstCLM p, euc4SndCLM p)))‖ ^ 2 - 1
        s2bCollarOutPt (!isB) (‖θ‖⁻¹ • θ) w t ∈ tr.V_col ∧
        euc2ProdToEuc4 (s • euc4FstCLM (H_t t θ w), euc4SndCLM (H_t t θ w)) ∈ tr.W_col ∧
        DifferentiableAt ℝ (fun s' => F_rho s' t θ w) s ∧
        deriv (fun s' => F_rho s' t θ w) s ≤ -m_s ∧
        DifferentiableAt ℝ (fun t' => F_rho s t' θ w) t ∧
        1 ≤ deriv (fun t' => F_rho s t' θ w) t ∧
        DifferentiableAt ℝ (fun t' => euc4FstCLM (H_t t' θ w)) t ∧
        ‖deriv (fun t' => euc4FstCLM (H_t t' θ w)) t‖ ≤ C_t ∧
        DifferentiableAt ℝ (fun θ' => F_rho s t θ' w) θ ∧
        ‖fderiv ℝ (fun θ' => F_rho s t θ' w) θ‖ ≤ min (m_s / 64) (1 / (64 * C_t)) ∧
        DifferentiableAt ℝ (fun θ' => euc4FstCLM (H_t t θ' w) - ‖θ'‖⁻¹ • θ') θ ∧
        ‖fderiv ℝ (fun θ' => euc4FstCLM (H_t t θ' w) - ‖θ'‖⁻¹ • θ') θ‖ ≤ 1 / 4 := by
  let X := (ℝ × ℝ) × (Euc 2 × Euc 2)
  let K_0 : Set X :=
    (({(1 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)) ×ˢ
      (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) (7 / 8))
  have hK0_comp : IsCompact K_0 :=
    (isCompact_singleton.prod isCompact_singleton).prod
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) (7 / 8)))
  let p_base : X := ((1, 0), (torusBaseE0, 0))
  have hpbase_K0 : p_base ∈ K_0 :=
    ⟨⟨rfl, rfl⟩, ⟨mem_sphere_zero_iff_norm.mpr norm_torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_zero]; norm_num)⟩⟩
  let H_X : X → Euc4 := fun p =>
    tr.H_inv (s2bCollarOutPt (!isB) (‖p.2.1‖⁻¹ • p.2.1) p.2.2 p.1.2)
  let S_X : X → Euc4 := fun p =>
    euc2ProdToEuc4 (p.1.1 • euc4FstCLM (H_X p), euc4SndCLM (H_X p))
  let ρ_v : Euc4 → ℝ := fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1
  let F_X : X → ℝ := fun p => ρ_v (S_X p)
  let U_X : X → Euc 2 := fun p => euc4FstCLM (H_X p)
  let G_X : X → Euc 2 := fun p => U_X p - ‖p.2.1‖⁻¹ • p.2.1
  let Q_dom : Set X := {p : X | 1 / 2 < ‖p.2.1‖ ∧ ‖p.2.1‖ < 3 / 2 ∧ ‖p.2.2‖ < 1}
  have hQdom_open : IsOpen Q_dom :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd).norm).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hOut_cd : ContDiffOn ℝ ∞ (fun p : X =>
      s2bCollarOutPt (!isB) (‖p.2.1‖⁻¹ • p.2.1) p.2.2 p.1.2) Q_dom := by
    have hθ_ne : ∀ p ∈ Q_dom, p.2.1 ≠ 0 := fun p hp => norm_pos_iff.mp (by linarith [hp.1])
    have hn : ContDiffOn ℝ ∞ (fun p : X => ‖p.2.1‖) Q_dom := fun p hp =>
      ((r2b_09b_contDiffAt_norm_euc2 (hθ_ne p hp)).comp p
        (contDiff_fst.comp contDiff_snd).contDiffAt).contDiffWithinAt
    have hu : ContDiffOn ℝ ∞ (fun p : X => ‖p.2.1‖⁻¹ • p.2.1) Q_dom :=
      (hn.inv fun p hp => by linarith [hp.1]).smul (contDiff_fst.comp contDiff_snd).contDiffOn
    have hEq : (fun p : X => s2bCollarOutPt (!isB) (‖p.2.1‖⁻¹ • p.2.1) p.2.2 p.1.2) =
        (fun q : (Euc 2 × Euc 2) × ℝ => s2bCollarOutPt (!isB) q.1.1 q.1.2 q.2) ∘
          (fun p : X => ((‖p.2.1‖⁻¹ • p.2.1, p.2.2), p.1.2)) := rfl
    rw [hEq]
    exact (s2b_contDiff_collarOutPt (!isB)).comp_contDiffOn
      ((hu.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn).prodMk
        (contDiff_snd.comp contDiff_fst).contDiffOn)
  let U_1 : Set X := Q_dom ∩ (fun p : X => s2bCollarOutPt (!isB) (‖p.2.1‖⁻¹ • p.2.1) p.2.2 p.1.2) ⁻¹' tr.V_col
  have hU1_open : IsOpen U_1 := hOut_cd.continuousOn.isOpen_inter_preimage hQdom_open tr.hV_open
  have hHX_cd : ContDiffOn ℝ ∞ H_X U_1 :=
    tr.hHinv_cd.comp (hOut_cd.mono inter_subset_left) fun _ hp => hp.2
  have hSX_cd : ContDiffOn ℝ ∞ S_X U_1 :=
    contDiff_euc2ProdToEuc4.comp_contDiffOn
      (((contDiff_fst.comp contDiff_fst).contDiffOn.smul (euc4FstCLM.contDiff.comp_contDiffOn hHX_cd)).prodMk
        (euc4SndCLM.contDiff.comp_contDiffOn hHX_cd))
  let U_0 : Set X := U_1 ∩ S_X ⁻¹' tr.W_col
  have hU0_open : IsOpen U_0 := hSX_cd.continuousOn.isOpen_inter_preimage hU1_open tr.hW_open
  have hρv_cd : ContDiffOn ℝ ∞ ρ_v tr.W_col :=
    (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
        tr.hH_cd fun _ hu => tr.hV_sub_dom (tr.hH_mapsTo hu))).sub contDiffOn_const
  have hFX_cd : ContDiffOn ℝ ∞ F_X U_0 := hρv_cd.comp (hSX_cd.mono inter_subset_left) fun _ hp => hp.2
  have hUX_cd : ContDiffOn ℝ ∞ U_X U_0 := euc4FstCLM.contDiff.comp_contDiffOn (hHX_cd.mono inter_subset_left)
  have hGX_cd : ContDiffOn ℝ ∞ G_X U_0 := by
    have hn : ContDiffOn ℝ ∞ (fun p : X => ‖p.2.1‖) U_0 := fun p hp =>
      ((r2b_09b_contDiffAt_norm_euc2 (norm_pos_iff.mp (by change 0 < ‖p.2.1‖; linarith [hp.1.1.1]))).comp p
        (contDiff_fst.comp contDiff_snd).contDiffAt).contDiffWithinAt
    exact hUX_cd.sub ((hn.inv fun p hp => by linarith [hp.1.1.1]).smul (contDiff_fst.comp contDiff_snd).contDiffOn)
  -- `K_0 ⊆ U_0` and exact values of `H_X`, `S_X` on `{t = 0}` / `K_0`.
  have hHX_zero : ∀ θ w : Euc 2, 1 / 2 < ‖θ‖ → ‖θ‖ < 3 / 2 → ‖w‖ < 1 →
      s2bCollarOutPt (!isB) (‖θ‖⁻¹ • θ) w 0 ∈ tr.V_col ∧
      H_X ((1, 0), (θ, w)) = euc2ProdToEuc4 (‖θ‖⁻¹ • θ, w) := by
    intro θ w hθ0 _ hw1
    have hθp : 0 < ‖θ‖ := by linarith
    have hun : ‖‖θ‖⁻¹ • θ‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθp, inv_mul_cancel₀ hθp.ne']
    let p_att : attachingRegion :=
      ⟨(⟨‖θ‖⁻¹ • θ, mem_closedBall_zero_iff.mpr hun.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw1.le⟩),
        mem_sphere_zero_iff_norm.mpr hun⟩
    have h0eq : s2bCollarOutPt (!isB) (‖θ‖⁻¹ • θ) w 0 =
        if !isB then torusBasisBMap p_att else torusBasisAMap p_att :=
      s2bCollarOutPt_zero (!isB) p_att
    have hV : s2bCollarOutPt (!isB) (‖θ‖⁻¹ • θ) w 0 ∈ tr.V_col := by rw [h0eq]; exact tr.hBdy_sub p_att
    refine ⟨hV, ?_⟩
    change tr.H_inv (s2bCollarOutPt (!isB) (‖θ‖⁻¹ • θ) w 0) = handleToEuc4 p_att.1
    rw [h0eq, ← tr.hH_att p_att]
    exact tr.hH_left _ (tr.hAtt_sub ⟨by rw [handleToEuc4, r2b_09b_fst_euc2Prod]; exact hun,
      by rw [handleToEuc4, r2b_09b_snd_euc2Prod]; exact hw1.le⟩)
  have hK0_sub_U0 : K_0 ⊆ U_0 := by
    intro p hp
    have hs1 : p.1.1 = 1 := hp.1.1
    have ht0 : p.1.2 = 0 := hp.1.2
    have hθ1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.1
    have hw7 : ‖p.2.2‖ ≤ 7 / 8 := mem_closedBall_zero_iff.mp hp.2.2
    obtain ⟨hV, hH⟩ := hHX_zero p.2.1 p.2.2 (by linarith) (by linarith) (by linarith)
    refine ⟨⟨⟨by linarith, by linarith, by linarith⟩, by simpa [ht0] using hV⟩, ?_⟩
    have hHp : H_X p = euc2ProdToEuc4 (p.2.1, p.2.2) := by
      have hp1 : H_X p = H_X ((1, 0), (p.2.1, p.2.2)) := by
        dsimp only [H_X]; rw [ht0]
      rw [hp1, hH, hθ1, inv_one, one_smul]
    change euc2ProdToEuc4 (p.1.1 • euc4FstCLM (H_X p), euc4SndCLM (H_X p)) ∈ tr.W_col
    rw [hs1, one_smul, hHp, r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
    exact tr.hAtt_sub ⟨by rw [r2b_09b_fst_euc2Prod, hθ1], by rw [r2b_09b_snd_euc2Prod]; linarith⟩
  -- Define continuous partial-derivative diagnostics on `U_0`.
  let ι_s : ℝ →L[ℝ] X := (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Euc 2 × Euc 2)).comp
    (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let ι_t : ℝ →L[ℝ] X := (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Euc 2 × Euc 2)).comp
    (ContinuousLinearMap.inr ℝ ℝ ℝ)
  let ι_θ : Euc 2 →L[ℝ] X := (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Euc 2 × Euc 2)).comp
    (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
  let d_s : X → ℝ := fun p => fderiv ℝ F_X p (ι_s 1)
  let d_t : X → ℝ := fun p => fderiv ℝ F_X p (ι_t 1)
  let d_ut : X → ℝ := fun p => ‖fderiv ℝ U_X p (ι_t 1)‖
  let d_θ : X → ℝ := fun p => ‖(fderiv ℝ F_X p).comp ι_θ‖
  let d_uθ : X → ℝ := fun p => ‖(fderiv ℝ G_X p).comp ι_θ‖
  have hds_c : ContinuousOn d_s U_0 :=
    (hFX_cd.continuousOn_fderiv_of_isOpen hU0_open (by simp)).clm_apply continuousOn_const
  have hdt_c : ContinuousOn d_t U_0 :=
    (hFX_cd.continuousOn_fderiv_of_isOpen hU0_open (by simp)).clm_apply continuousOn_const
  have hdut_c : ContinuousOn d_ut U_0 :=
    ((hUX_cd.continuousOn_fderiv_of_isOpen hU0_open (by simp)).clm_apply continuousOn_const).norm
  have hdθ_c : ContinuousOn d_θ U_0 :=
    (((ContinuousLinearMap.compL ℝ (Euc 2) X ℝ).flip ι_θ).continuous.comp_continuousOn
      (hFX_cd.continuousOn_fderiv_of_isOpen hU0_open (by simp))).norm
  have hduθ_c : ContinuousOn d_uθ U_0 :=
    (((ContinuousLinearMap.compL ℝ (Euc 2) X (Euc 2)).flip ι_θ).continuous.comp_continuousOn
      (hGX_cd.continuousOn_fderiv_of_isOpen hU0_open (by simp))).norm
  -- Evaluate `d_s < 0`, `d_t = 2`, `d_θ = 0`, `d_uθ = 0` at every `p ∈ K_0`.
  have hK0_vals : ∀ p ∈ K_0, d_s p < 0 ∧ d_t p = 2 ∧ d_θ p = 0 ∧ d_uθ p = 0 := by
    intro p hp
    have hs1 : p.1.1 = 1 := hp.1.1
    have ht0 : p.1.2 = 0 := hp.1.2
    have hθ1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2.1
    have hw7 : ‖p.2.2‖ ≤ 7 / 8 := mem_closedBall_zero_iff.mp hp.2.2
    have hpU0 : p ∈ U_0 := hK0_sub_U0 hp
    have hHp : H_X p = euc2ProdToEuc4 (p.2.1, p.2.2) := by
      obtain ⟨_, hH⟩ := hHX_zero p.2.1 p.2.2 (by linarith) (by linarith) (by linarith)
      have hp1 : H_X p = H_X ((1, 0), (p.2.1, p.2.2)) := by dsimp only [H_X]; rw [ht0]
      rw [hp1, hH, hθ1, inv_one, one_smul]
    have hFX_d : DifferentiableAt ℝ F_X p := (hFX_cd.contDiffAt (hU0_open.mem_nhds hpU0)).differentiableAt (by simp)
    have hGX_d : DifferentiableAt ℝ G_X p := (hGX_cd.contDiffAt (hU0_open.mem_nhds hpU0)).differentiableAt (by simp)
    -- (1) `d_s p < 0` from `tr.hRad_neg`.
    have hds_neg : d_s p < 0 := by
      let γ : ℝ → X := fun s' => ((s', p.1.2), p.2)
      have hγ0 : γ 1 = p := by ext <;> simp [γ, hs1]
      have hγd : HasDerivAt γ (ι_s 1) 1 := by
        have h1 : HasDerivAt (fun s' : ℝ => (s', p.1.2)) (1, (0 : ℝ)) 1 :=
          (hasDerivAt_id 1).prodMk (hasDerivAt_const 1 p.1.2)
        exact h1.prodMk (hasDerivAt_const 1 p.2)
      have hd1 : HasDerivAt (F_X ∘ γ) (d_s p) 1 := by
        have hfd : HasFDerivAt F_X (fderiv ℝ F_X p) (γ 1) := by rw [hγ0]; exact hFX_d.hasFDerivAt
        exact hfd.comp_hasDerivAt 1 hγd
      have hEq : F_X ∘ γ = fun s' => ρ_v (euc2ProdToEuc4 (s' • p.2.1, p.2.2)) := by
        funext s'
        change ρ_v (euc2ProdToEuc4 (s' • euc4FstCLM (H_X ((s', p.1.2), p.2)),
          euc4SndCLM (H_X ((s', p.1.2), p.2)))) = _
        have hHe : H_X ((s', p.1.2), p.2) = H_X p := rfl
        rw [hHe, hHp, r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
      have hlin_d : HasDerivAt (fun s' : ℝ => euc2ProdToEuc4 (s' • p.2.1, p.2.2))
          (euc2ProdToEuc4 (p.2.1, 0)) 1 := by
        have h1 : HasDerivAt (fun s' : ℝ => s' • p.2.1) p.2.1 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const p.2.1
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 1 (h1.prodMk (hasDerivAt_const 1 p.2.2))
      have hq_att : euc2ProdToEuc4 (p.2.1, p.2.2) ∈ s2bAttachingCompact :=
        ⟨by rw [r2b_09b_fst_euc2Prod, hθ1], by rw [r2b_09b_snd_euc2Prod]; linarith⟩
      have hd2 : HasDerivAt (fun s' : ℝ => ρ_v (euc2ProdToEuc4 (s' • p.2.1, p.2.2)))
          (fderiv ℝ ρ_v (euc2ProdToEuc4 (p.2.1, p.2.2)) (euc2ProdToEuc4 (p.2.1, 0))) (1 : ℝ) := by
        have hρd := (hρv_cd.contDiffAt (tr.hW_open.mem_nhds (tr.hAtt_sub hq_att))).differentiableAt (by simp)
        have hfd : HasFDerivAt ρ_v (fderiv ℝ ρ_v (euc2ProdToEuc4 (p.2.1, p.2.2)))
            (euc2ProdToEuc4 ((1 : ℝ) • p.2.1, p.2.2)) := by rw [one_smul]; exact hρd.hasFDerivAt
        exact show HasDerivAt (ρ_v ∘ fun s' : ℝ => euc2ProdToEuc4 (s' • p.2.1, p.2.2)) _ (1 : ℝ) from
          hfd.comp_hasDerivAt (1 : ℝ) hlin_d
      rw [hEq] at hd1
      rw [hd1.unique hd2]
      have hrad := tr.hRad_neg (euc2ProdToEuc4 (p.2.1, p.2.2)) hq_att
      rwa [r2b_09b_fst_euc2Prod] at hrad
    -- (2) `d_t p = 2` since `F_X ((1, t'), p.2) = (1 + t')^2 - 1` near `t' = 0`.
    have hdt_eq : d_t p = 2 := by
      let γ : ℝ → X := fun t' => ((1, t'), p.2)
      have hγ0 : γ 0 = p := by ext <;> simp [γ, hs1, ht0]
      have hγd : HasDerivAt γ (ι_t 1) 0 := by
        have h1 : HasDerivAt (fun t' : ℝ => ((1 : ℝ), t')) ((0 : ℝ), (1 : ℝ)) 0 :=
          (hasDerivAt_const 0 (1 : ℝ)).prodMk (hasDerivAt_id 0)
        exact h1.prodMk (hasDerivAt_const 0 p.2)
      have hd1 : HasDerivAt (F_X ∘ γ) (d_t p) 0 := by
        have hfd : HasFDerivAt F_X (fderiv ℝ F_X p) (γ 0) := by rw [hγ0]; exact hFX_d.hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hγd
      have hcontγ : Continuous γ := (continuous_const.prodMk continuous_id).prodMk continuous_const
      have hev : (F_X ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun t' => (1 + t') ^ 2 - 1 := by
        have hopen_t : IsOpen (γ ⁻¹' U_0 ∩ {t' : ℝ | -1 / 2 < t' ∧ t' < 1 / 2}) :=
          (hU0_open.preimage hcontγ).inter
            ((isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_id continuous_const))
        filter_upwards [hopen_t.mem_nhds ⟨by rw [mem_preimage, hγ0]; exact hpU0, by norm_num, by norm_num⟩] with t' ht'
        have hV : s2bCollarOutPt (!isB) (‖p.2.1‖⁻¹ • p.2.1) p.2.2 t' ∈ tr.V_col := ht'.1.1.2
        change ρ_v (euc2ProdToEuc4 ((1 : ℝ) • euc4FstCLM (H_X (γ t')), euc4SndCLM (H_X (γ t')))) = _
        rw [one_smul, r2b_09b_euc2Prod_fst_snd]
        dsimp only [ρ_v, H_X, γ]
        rw [tr.hH_right _ hV]
        have hdom : euc2ProdToEuc4 ((1 + t') • (‖p.2.1‖⁻¹ • p.2.1), p.2.2) ∈ childA_polarOutDom := by
          refine ⟨?_, ?_, ?_⟩
          · rw [r2b_09b_fst_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith [ht'.2.1]), hθ1,
              inv_one, one_smul, hθ1, mul_one]; linarith [ht'.2.1]
          · rw [r2b_09b_fst_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith [ht'.2.1]), hθ1,
              inv_one, one_smul, hθ1, mul_one]; linarith [ht'.2.2]
          · rw [r2b_09b_snd_euc2Prod]; linarith
        have hpol : s2bCollarOutPt (!isB) (‖p.2.1‖⁻¹ • p.2.1) p.2.2 t' =
            childA_polarOut isB (euc2ProdToEuc4 ((1 + t') • (‖p.2.1‖⁻¹ • p.2.1), p.2.2)) := by
          unfold childA_polarOut
          rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
          have h1t : 0 < 1 + t' := by linarith [ht'.2.1]
          have hn : ‖(1 + t') • (‖p.2.1‖⁻¹ • p.2.1)‖ = 1 + t' := by
            rw [norm_smul, Real.norm_of_nonneg h1t.le, hθ1, inv_one, one_smul, hθ1, mul_one]
          rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
        rw [hpol, childA_polarOut_norm_torusThickInvV isB hdom, r2b_09b_fst_euc2Prod,
          norm_smul, Real.norm_of_nonneg (by linarith [ht'.2.1]), hθ1, inv_one, one_smul, hθ1, mul_one]
      have hd2 : HasDerivAt (fun t' : ℝ => (1 + t') ^ 2 - 1) 2 0 := by
        have h := (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow 2).sub_const (1 : ℝ)
        rwa [show ((2 : ℕ) : ℝ) * (1 + id (0 : ℝ)) ^ (2 - 1) * 1 = 2 by norm_num] at h
      exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    -- (3) `d_θ p = 0` since `F_X ((1, 0), (θ', p.2.2)) = 0` near `θ' = p.2.1`.
    have hdθ_zero : d_θ p = 0 := by
      dsimp only [d_θ]
      rw [norm_eq_zero]
      ext v
      have hcomp_eq : (fderiv ℝ F_X p).comp ι_θ = fderiv ℝ (fun θ' : Euc 2 => F_X ((1, 0), (θ', p.2.2))) p.2.1 := by
        let jθ : Euc 2 → X := fun θ' => ((1, 0), (θ', p.2.2))
        have hj0 : jθ p.2.1 = p := by ext <;> simp [jθ, hs1, ht0]
        have hjd : HasFDerivAt jθ ι_θ p.2.1 := by
          have h1 : HasFDerivAt (fun θ' : Euc 2 => (θ', p.2.2))
              (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) p.2.1 :=
            (hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1)
          have h2 : HasFDerivAt jθ ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Euc 2 × Euc 2)).comp
              (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) p.2.1 :=
            (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p.2.1).prodMk h1
          exact h2
        have hfd : HasFDerivAt F_X (fderiv ℝ F_X p) (jθ p.2.1) := by rw [hj0]; exact hFX_d.hasFDerivAt
        exact (hfd.comp p.2.1 hjd).fderiv.symm
      rw [hcomp_eq]
      have hev : (fun θ' : Euc 2 => F_X ((1, 0), (θ', p.2.2))) =ᶠ[𝓝 p.2.1] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {θ' : Euc 2 | 1 / 2 < ‖θ'‖ ∧ ‖θ'‖ < 3 / 2} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with θ' hθ'
        obtain ⟨hV, hH⟩ := hHX_zero θ' p.2.2 hθ'.1 hθ'.2 (by linarith)
        change ρ_v (euc2ProdToEuc4 ((1 : ℝ) • euc4FstCLM (H_X ((1, 0), (θ', p.2.2))),
          euc4SndCLM (H_X ((1, 0), (θ', p.2.2))))) = 0
        rw [one_smul, r2b_09b_euc2Prod_fst_snd]
        dsimp only [ρ_v, H_X]
        rw [tr.hH_right _ hV]
        have hθp : 0 < ‖θ'‖ := by linarith [hθ'.1]
        have hun : ‖‖θ'‖⁻¹ • θ'‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθp, inv_mul_cancel₀ hθp.ne']
        have hdom : euc2ProdToEuc4 (‖θ'‖⁻¹ • θ', p.2.2) ∈ childA_polarOutDom :=
          ⟨by rw [r2b_09b_fst_euc2Prod, hun]; norm_num,
           by rw [r2b_09b_fst_euc2Prod, hun]; norm_num,
           by rw [r2b_09b_snd_euc2Prod]; linarith⟩
        have hpol : s2bCollarOutPt (!isB) (‖θ'‖⁻¹ • θ') p.2.2 0 =
            childA_polarOut isB (euc2ProdToEuc4 (‖θ'‖⁻¹ • θ', p.2.2)) := by
          unfold childA_polarOut
          rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, hun, inv_one, one_smul, sub_self]
        rw [hpol, childA_polarOut_norm_torusThickInvV isB hdom, r2b_09b_fst_euc2Prod, hun]; norm_num
      rw [hev.fderiv_eq]; simp
    -- (4) `d_uθ p = 0` since `G_X ((1, 0), (θ', p.2.2)) = 0` near `θ' = p.2.1`.
    have hduθ_zero : d_uθ p = 0 := by
      dsimp only [d_uθ]
      rw [norm_eq_zero]
      ext v
      have hcomp_eq : (fderiv ℝ G_X p).comp ι_θ = fderiv ℝ (fun θ' : Euc 2 => G_X ((1, 0), (θ', p.2.2))) p.2.1 := by
        let jθ : Euc 2 → X := fun θ' => ((1, 0), (θ', p.2.2))
        have hj0 : jθ p.2.1 = p := by ext <;> simp [jθ, hs1, ht0]
        have hjd : HasFDerivAt jθ ι_θ p.2.1 := by
          have h1 : HasFDerivAt (fun θ' : Euc 2 => (θ', p.2.2))
              (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) p.2.1 :=
            (hasFDerivAt_id p.2.1).prodMk (hasFDerivAt_const p.2.2 p.2.1)
          have h2 : HasFDerivAt jθ ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Euc 2 × Euc 2)).comp
              (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) p.2.1 :=
            (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p.2.1).prodMk h1
          exact h2
        have hfd : HasFDerivAt G_X (fderiv ℝ G_X p) (jθ p.2.1) := by rw [hj0]; exact hGX_d.hasFDerivAt
        exact (hfd.comp p.2.1 hjd).fderiv.symm
      rw [hcomp_eq]
      have hev : (fun θ' : Euc 2 => G_X ((1, 0), (θ', p.2.2))) =ᶠ[𝓝 p.2.1] fun _ => (0 : Euc 2) := by
        have hopen : IsOpen {θ' : Euc 2 | 1 / 2 < ‖θ'‖ ∧ ‖θ'‖ < 3 / 2} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with θ' hθ'
        obtain ⟨_, hH⟩ := hHX_zero θ' p.2.2 hθ'.1 hθ'.2 (by linarith)
        dsimp only [G_X, U_X]
        rw [hH, r2b_09b_fst_euc2Prod, sub_self]
      rw [hev.fderiv_eq]; simp
    exact ⟨hds_neg, hdt_eq, hdθ_zero, hduθ_zero⟩
  -- Extract uniform `m_s > 0` and `C_t ≥ 1` on compact `K_0`.
  obtain ⟨p_max, hpmax_K0, hpmax_ge⟩ :=
    hK0_comp.exists_isMaxOn ⟨p_base, hpbase_K0⟩ (hds_c.mono hK0_sub_U0)
  set m_s : ℝ := (-d_s p_max) / 2
  have hms0 : 0 < m_s := by dsimp only [m_s]; linarith [(hK0_vals p_max hpmax_K0).1]
  obtain ⟨M_ut, hMut⟩ := hK0_comp.exists_bound_of_continuousOn (hdut_c.mono hK0_sub_U0)
  set C_t : ℝ := max 1 (M_ut + 1)
  have hCt1 : 1 ≤ C_t := le_max_left _ _
  have hCt0 : 0 < C_t := by linarith
  -- Open neighborhood `U_good ⊆ U_0` of `K_0` where all 5 strict inequalities hold!
  let U_good : Set X :=
    U_0 ∩ {p : X | d_s p < -m_s ∧ 1 < d_t p ∧ d_ut p < C_t ∧
      d_θ p < min (m_s / 64) (1 / (64 * C_t)) ∧ d_uθ p < 1 / 4}
  have hUgood_open : IsOpen U_good := by
    have hEq : U_good =
        (((((U_0 ∩ d_s ⁻¹' {y : ℝ | y < -m_s}) ∩ (U_0 ∩ d_t ⁻¹' {y : ℝ | 1 < y})) ∩
          (U_0 ∩ d_ut ⁻¹' {y : ℝ | y < C_t})) ∩
          (U_0 ∩ d_θ ⁻¹' {y : ℝ | y < min (m_s / 64) (1 / (64 * C_t))})) ∩
          (U_0 ∩ d_uθ ⁻¹' {y : ℝ | y < 1 / 4})) := by
      ext p; simp only [U_good, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
    rw [hEq]
    exact ((((hds_c.isOpen_inter_preimage hU0_open (isOpen_lt continuous_id continuous_const)).inter
      (hdt_c.isOpen_inter_preimage hU0_open (isOpen_lt continuous_const continuous_id))).inter
      (hdut_c.isOpen_inter_preimage hU0_open (isOpen_lt continuous_id continuous_const))).inter
      (hdθ_c.isOpen_inter_preimage hU0_open (isOpen_lt continuous_id continuous_const))).inter
      (hduθ_c.isOpen_inter_preimage hU0_open (isOpen_lt continuous_id continuous_const))
  have hK0_sub_good : K_0 ⊆ U_good := by
    intro p hp
    obtain ⟨_, hdt, hdθ, hduθ⟩ := hK0_vals p hp
    have hds_le : d_s p ≤ d_s p_max := hpmax_ge hp
    have hdut_le : d_ut p ≤ M_ut := by
      have h1 := hMut p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1
    refine ⟨hK0_sub_U0 hp, by dsimp only [m_s]; linarith [(hK0_vals p_max hpmax_K0).1], by linarith,
      lt_of_le_of_lt hdut_le (lt_of_lt_of_le (by linarith) (le_max_right 1 _)),
      ?_, by linarith⟩
    rw [hdθ]; exact lt_min (by positivity) (by positivity)
  obtain ⟨δ_raw, hδraw0, hδraw_sub⟩ := hK0_comp.exists_thickening_subset_open hUgood_open hK0_sub_good
  set δ_tel : ℝ := min (1 / 8) (δ_raw / 2)
  have hδtel0 : 0 < δ_tel := lt_min (by norm_num) (half_pos hδraw0)
  have hδtel8 : δ_tel ≤ 1 / 8 := min_le_left _ _
  refine ⟨δ_tel, m_s, C_t, hδtel0, hδtel8, hms0, hCt1, ?_⟩
  intro s t θ w hs ht hθlo hθhi hw
  have hθp : 0 < ‖θ‖ := by linarith
  have hun : ‖‖θ‖⁻¹ • θ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθp, inv_mul_cancel₀ hθp.ne']
  set p : X := ((s, t), (θ, w))
  set p0 : X := ((1, 0), (‖θ‖⁻¹ • θ, w))
  have hp0_K0 : p0 ∈ K_0 := ⟨⟨rfl, rfl⟩, ⟨mem_sphere_zero_iff_norm.mpr hun, mem_closedBall_zero_iff.mpr hw⟩⟩
  have hdist_lt : dist p p0 < δ_raw := by
    have hθd : dist θ (‖θ‖⁻¹ • θ) < δ_tel := by
      rw [dist_eq_norm]
      have hsub : θ - ‖θ‖⁻¹ • θ = (1 - ‖θ‖⁻¹) • θ := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have heq : |1 - ‖θ‖⁻¹| * ‖θ‖ = |‖θ‖ - 1| := by
        calc |1 - ‖θ‖⁻¹| * ‖θ‖ = |1 - ‖θ‖⁻¹| * |‖θ‖| := by rw [abs_of_pos hθp]
          _ = |(1 - ‖θ‖⁻¹) * ‖θ‖| := (abs_mul _ _).symm
          _ = |‖θ‖ - 1| := by congr 1; field_simp [hθp.ne']
      rw [heq, abs_lt]; constructor <;> linarith
    have h1 : dist (s, t) (1, 0) < δ_tel := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨hs, ht⟩
    have h2 : dist (θ, w) (‖θ‖⁻¹ • θ, w) < δ_tel := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨hθd, hδtel0⟩
    have h3 : dist p p0 < δ_tel := by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨h1, h2⟩
    calc dist p p0 < δ_tel := h3
      _ ≤ δ_raw / 2 := min_le_right _ _
      _ < δ_raw := half_lt_self hδraw0
  have hp_good : p ∈ U_good := hδraw_sub (Metric.mem_thickening_iff.mpr ⟨p0, hp0_K0, hdist_lt⟩)
  have hp_U0 : p ∈ U_0 := hp_good.1
  have hFX_d : DifferentiableAt ℝ F_X p := (hFX_cd.contDiffAt (hU0_open.mem_nhds hp_U0)).differentiableAt (by simp)
  have hUX_d : DifferentiableAt ℝ U_X p := (hUX_cd.contDiffAt (hU0_open.mem_nhds hp_U0)).differentiableAt (by simp)
  have hGX_d : DifferentiableAt ℝ G_X p := (hGX_cd.contDiffAt (hU0_open.mem_nhds hp_U0)).differentiableAt (by simp)
  -- Wire the 5 slice derivatives to `d_s`, `d_t`, `d_ut`, `d_θ`, `d_uθ`.
  have hjs : HasDerivAt (fun s' : ℝ => ((s', t), (θ, w))) (ι_s 1) s :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).prodMk (hasDerivAt_const s (θ, w))
  have hjt : HasDerivAt (fun t' : ℝ => ((s, t'), (θ, w))) (ι_t 1) t :=
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t (θ, w))
  have hjθ : HasFDerivAt (fun θ' : Euc 2 => ((s, t), (θ', w))) ι_θ θ := by
    have h1 : HasFDerivAt (fun θ' : Euc 2 => (θ', w))
        (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) θ :=
      (hasFDerivAt_id θ).prodMk (hasFDerivAt_const w θ)
    have h2 : HasFDerivAt (fun θ' : Euc 2 => ((s, t), (θ', w)))
        ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Euc 2 × Euc 2)).comp
          (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) θ :=
      (hasFDerivAt_const (s, t) θ).prodMk h1
    exact h2
  have hFs := hFX_d.hasFDerivAt.comp_hasDerivAt s hjs
  have hFt := hFX_d.hasFDerivAt.comp_hasDerivAt t hjt
  have hUt := hUX_d.hasFDerivAt.comp_hasDerivAt t hjt
  have hFθ := hFX_d.hasFDerivAt.comp θ hjθ
  have hGθ := hGX_d.hasFDerivAt.comp θ hjθ
  refine ⟨hp_U0.1.2, hp_U0.2,
    hFs.differentiableAt,
    by change deriv (F_X ∘ fun s' : ℝ => ((s', t), (θ, w))) s ≤ -m_s; rw [hFs.deriv]; exact hp_good.2.1.le,
    hFt.differentiableAt,
    by change 1 ≤ deriv (F_X ∘ fun t' : ℝ => ((s, t'), (θ, w))) t; rw [hFt.deriv]; exact hp_good.2.2.1.le,
    hUt.differentiableAt,
    by change ‖deriv (U_X ∘ fun t' : ℝ => ((s, t'), (θ, w))) t‖ ≤ C_t; rw [hUt.deriv]; exact hp_good.2.2.2.1.le,
    hFθ.differentiableAt,
    by change ‖fderiv ℝ (F_X ∘ fun θ' : Euc 2 => ((s, t), (θ', w))) θ‖ ≤ _; rw [hFθ.fderiv]; exact hp_good.2.2.2.2.1.le,
    hGθ.differentiableAt,
    by change ‖fderiv ℝ (G_X ∘ fun θ' : Euc 2 => ((s, t), (θ', w))) θ‖ ≤ 1 / 4; rw [hGθ.fderiv]; exact hp_good.2.2.2.2.2.le⟩

set_option maxHeartbeats 1600000 in
omit [SecondCountableTopology M] in
/-- **Master Straightened Entry & Global 2D Core Injectivity Theorem (`r2b_09b_exists_straightened_entry`)**:
Given ANY opposite-cap collar transition `tr : S2BCollarTransition G V_inj C_opp (!isB)` and
lower collar radius `r_lo ∈ [1/2, 1)`, constructs `c_Lam_max > 0` such that for EVERY
`c_Lam ∈ (0, c_Lam_max]` and `η_ext > 0`, there is `δ_entry > 0` such that for EVERY tight
`S2BShellParams` with `ε_s + 3 * ε_t0 < δ_entry`, the straightened collar entry map
`Q := r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam` satisfies:
1. `ContDiffOn ℝ ∞ Q U_Q` on an open neighborhood of `K_ent = {29/32 ≤ ‖x‖ ≤ 1, ‖y‖ ≤ 1}`,
2. Exact boundary agreement with `G ∘ s2bShellPinched ... ∘ torusBasisAMap` on `attachingRegion`,
3. Exact agreement with `r2b_09b_prodEntryMap` on `{29/32 ≤ ‖x‖ ≤ 117/128}`,
4. **Bijective 4D `fderiv`** everywhere on `K_ent` (ZERO `ε_t1` dependence!),
5. Bounds `r_lo < ‖fst (Q z)‖ < 1`, `‖snd (Q z)‖ < 15/16`, `‖Q z - P₀ z‖ < η_ext`, plus
   own-shell disjointness on `[59/64, 1)` and `‖fst (Q z)‖ ≤ 1 - c_Lam / 64` on `[29/32, 59/64]`,
6. **Global 2D core injectivity** of `u ↦ Q (u, 0)` on `{29/32 ≤ ‖u‖ ≤ 1}` AND strict norm
   separation `childA_lam c_Lam (29/32) < ‖fst (Q (u, 0))‖` for `29/32 < ‖u‖ ≤ 1`! -/
theorem r2b_09b_exists_straightened_entry
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {r_lo : ℝ} (hrlo0 : 1 / 2 ≤ r_lo) (hrlo1 : r_lo < 1) :
    ∃ c_Lam_max : ℝ, 0 < c_Lam_max ∧ c_Lam_max ≤ 1 / 2 ∧
      ∀ {c_Lam η_ext : ℝ}, 0 < c_Lam → c_Lam ≤ c_Lam_max → 0 < η_ext →
        ∃ δ_entry : ℝ, 0 < δ_entry ∧ δ_entry < 1 / 8 ∧
          ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
            S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
            |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
            ε_s + 3 * ε_t0 < δ_entry →
            ∀ (sgn : Bool),
              let Q := r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
              let K_ent : Set Euc4 :=
                {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
              (∃ U_Q : Set Euc4, IsOpen U_Q ∧ K_ent ⊆ U_Q ∧ ContDiffOn ℝ ∞ Q U_Q) ∧
              (∀ p : attachingRegion,
                C_opp.disc.extMap (Q (handleToEuc4 p.1)) =
                  G (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))) ∧
              (∀ z ∈ K_ent, ‖euc4FstCLM z‖ ≤ 117 / 128 →
                Q z = r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z) ∧
              (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ Q z)) ∧
              (∀ z ∈ K_ent,
                r_lo < ‖euc4FstCLM (Q z)‖ ∧ ‖euc4FstCLM (Q z)‖ < 1 ∧ ‖euc4SndCLM (Q z)‖ < 15 / 16 ∧
                ‖Q z - r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ < η_ext ∧
                (‖euc4FstCLM z‖ < 1 →
                  (59 / 64 ≤ ‖euc4FstCLM z‖ →
                    Q z ∈ tr.W_col ∧
                    tr.H (Q z) ∉ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) ∧
                  (‖euc4FstCLM z‖ ≤ 59 / 64 →
                    ‖euc4FstCLM (Q z)‖ ≤ 1 - c_Lam / 64))) ∧
              (Set.InjOn (fun u : Euc 2 => Q (euc2ProdToEuc4 (u, 0)))
                {u : Euc 2 | 29 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) ∧
              (∀ u : Euc 2, 29 / 32 < ‖u‖ → ‖u‖ ≤ 1 →
                childA_lam c_Lam (29 / 32) < ‖euc4FstCLM (Q (euc2ProdToEuc4 (u, 0)))‖) := by
  -- Step 1: Collect uniform constants from `05A1`, `smoothTransition`, and `r2b_09b_rhoV_compact_bounds`.
  obtain ⟨c_Lam_0, _, hc0_pos, hc0_le, _, _, hFree⟩ :=
    childA_exists_collar_entry_free_cLam tr hrlo0 hrlo1
  obtain ⟨M_ST, hMST_ge, hMST_bd⟩ := r2b_09b_smoothTransition_deriv_bound
  obtain ⟨δ_tel, m_s, C_t, hδtel0, hδtel8, hms0, hCt1, hTel⟩ := r2b_09b_rhoV_compact_bounds tr
  set c_Lam_max : ℝ := min c_Lam_0 (min (1 - r_lo) δ_tel)
  have hcMax0 : 0 < c_Lam_max := lt_min hc0_pos (lt_min (by linarith) hδtel0)
  have hcMax_le : c_Lam_max ≤ 1 / 2 := (min_le_left _ _).trans hc0_le
  refine ⟨c_Lam_max, hcMax0, hcMax_le, ?_⟩
  intro c_Lam η_ext hcLam0 hcLam_max hηext0
  have hcLam_c0 : c_Lam ≤ c_Lam_0 := hcLam_max.trans (min_le_left _ _)
  have hcLam_rlo : c_Lam ≤ 1 - r_lo := hcLam_max.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcLam_tel : c_Lam ≤ δ_tel := hcLam_max.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcLam_half : c_Lam ≤ 1 / 2 := hcLam_max.trans hcMax_le
  set st_half : ℝ := Real.smoothTransition (1 / 2)
  have hst0 : 0 < st_half := Real.smoothTransition.pos_of_pos (by norm_num)
  have hst1 : st_half ≤ 1 := Real.smoothTransition.le_one _
  set c_min : ℝ := c_Lam * st_half
  have hcmin0 : 0 < c_min := mul_pos hcLam0 hst0
  set K_lip : ℝ := 129 * M_ST + 10
  have hKlip_pos : 0 < K_lip := by linarith
  set η_c1 : ℝ :=
    min (min η_ext (1 / 16))
      (min (min (c_min / (4 * K_lip)) (c_min / 32))
        (min (c_Lam / 256) (δ_tel / 16)))
  have hηc1_0 : 0 < η_c1 :=
    lt_min (lt_min hηext0 (by norm_num))
      (lt_min (lt_min (div_pos hcmin0 (by positivity)) (by positivity))
        (lt_min (by positivity) (by positivity)))
  have hηc1_ext : η_c1 ≤ η_ext := (min_le_left _ _).trans (min_le_left _ _)
  have hηc1_16 : η_c1 ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hηc1_lip : K_lip * η_c1 ≤ c_min / 4 := by
    have h1 : η_c1 ≤ c_min / (4 * K_lip) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hηc1_cmin : η_c1 ≤ c_min / 32 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηc1_256 : η_c1 ≤ c_Lam / 256 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηc1_tel : η_c1 ≤ δ_tel / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηc1_lip_cLam : K_lip * η_c1 < c_Lam / 2 := by
    have h1 : c_min ≤ c_Lam := by dsimp only [c_min]; nlinarith
    linarith
  obtain ⟨δ_raw, hδraw0, hδraw8, hEnt⟩ := hFree hcLam0 hcLam_c0 hηc1_0
  set δ_entry : ℝ := min δ_raw δ_tel
  have hδent0 : 0 < δ_entry := lt_min hδraw0 hδtel0
  have hδent8 : δ_entry < 1 / 8 := (min_le_left _ _).trans_lt hδraw8
  refine ⟨δ_entry, hδent0, hδent8, ?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hε_lt sgn
  have hε_raw : ε_s + 3 * ε_t0 < δ_raw := hε_lt.trans_le (min_le_left _ _)
  have hε_tel : ε_s + 3 * ε_t0 < δ_tel := hε_lt.trans_le (min_le_right _ _)
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  obtain ⟨⟨U_ent, hUent_open, hKent_Uent, hE_cd⟩, hE_bdy, hE_bij, hE_bounds, hE_disj, hE_flat, hE_dom⟩ :=
    hEnt hp hτ hφ hs hε_raw sgn
  set E := childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
  set P0 := r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam
  set Q := r2b_09b_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
  let K_ent : Set Euc4 :=
    {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  -- Helper: `‖E z - P0 z‖ < η_c1` for ALL `z ∈ K_ent`.
  have hE_sub_P0 : ∀ z ∈ K_ent, ‖E z - P0 z‖ < η_c1 := by
    intro z hz
    have hlam_b := childA_lam_bounds hcLam0 hz.1 hz.2.1
    have hlam_nn : 0 ≤ childA_lam c_Lam ‖euc4FstCLM z‖ := by linarith
    have hC0 := (hE_dom z hz).2.2.1
    set p0 := tr.H_inv (childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z))
    set θ' := rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))
    set w' := childA_wIn τ s ε_t1 sgn (euc4SndCLM z)
    set t_z := childA_tProf ε_s ε_t0 ‖euc4FstCLM z‖ (euc4SndCLM z)
    have hp0_eq : p0 = tr.H_inv (s2bCollarOutPt (!isB) θ' w' t_z) := by
      dsimp only [p0]; congr 1
      unfold childA_polarOut childA_prePolar
      rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
      have h1t : 0 < 1 + t_z := by linarith [(childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hz.2.1 (euc4SndCLM z)).1, hp.hεs0]
      have hxn : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
      have hθn : ‖θ'‖ = 1 := by
        dsimp only [θ']; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
      have hn : ‖(1 + t_z) • θ'‖ = 1 + t_z := by
        rw [norm_smul, Real.norm_of_nonneg h1t.le, hθn, mul_one]
      change s2bCollarOutPt (!isB) (‖(1 + t_z) • θ'‖⁻¹ • ((1 + t_z) • θ')) w' (‖(1 + t_z) • θ'‖ - 1) = _
      rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
    rw [← hp0_eq] at hC0
    have hsq : ‖E z - P0 z‖ ^ 2 ≤ ‖p0 - euc2ProdToEuc4 (θ', w')‖ ^ 2 := by
      rw [r2b_09b_norm_sq_euc4 (E z - P0 z), r2b_09b_norm_sq_euc4 (p0 - euc2ProdToEuc4 (θ', w'))]
      have hf : euc4FstCLM (E z - P0 z) = childA_lam c_Lam ‖euc4FstCLM z‖ • euc4FstCLM (p0 - euc2ProdToEuc4 (θ', w')) := by
        rw [map_sub, map_sub]
        change euc4FstCLM (euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM z‖ • euc4FstCLM p0, euc4SndCLM p0)) -
            euc4FstCLM (euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM z‖ • θ', w')) = _
        rw [r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod, smul_sub]
      have hs' : euc4SndCLM (E z - P0 z) = euc4SndCLM (p0 - euc2ProdToEuc4 (θ', w')) := by
        rw [map_sub, map_sub]
        change euc4SndCLM (euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM z‖ • euc4FstCLM p0, euc4SndCLM p0)) -
            euc4SndCLM (euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM z‖ • θ', w')) = _
        rw [r2b_09b_snd_euc2Prod, r2b_09b_snd_euc2Prod, r2b_09b_snd_euc2Prod]
      rw [hf, hs', norm_smul, Real.norm_of_nonneg hlam_nn]
      have hl2 : childA_lam c_Lam ‖euc4FstCLM z‖ ^ 2 ≤ 1 := by nlinarith [hlam_nn, hlam_b.2]
      nlinarith [sq_nonneg ‖euc4FstCLM (p0 - euc2ProdToEuc4 (θ', w'))‖]
    nlinarith [norm_nonneg (E z - P0 z), norm_nonneg (p0 - euc2ProdToEuc4 (θ', w'))]
  -- Helper: `‖Q z - P0 z‖ < η_c1` for ALL `z ∈ K_ent`.
  have hQ_sub_P0 : ∀ z ∈ K_ent, ‖Q z - P0 z‖ < η_c1 := by
    intro z hz
    have hEq : Q z - P0 z = (1 - r2b_09b_betaStr ‖euc4FstCLM z‖) • (E z - P0 z) := by
      dsimp only [Q, r2b_09b_straightEntryMap]; module
    rw [hEq, norm_smul, Real.norm_eq_abs]
    have hb := r2b_09b_betaStr_bounds ‖euc4FstCLM z‖
    rw [abs_of_nonneg (by linarith [hb.2])]
    have h1 := hE_sub_P0 z hz
    nlinarith [norm_nonneg (E z - P0 z)]
  -- Helper (1): Smoothness on open neighborhood `U_Q := U_ent ∩ childA_entryAnnulus`.
  let U_Q : Set Euc4 := U_ent ∩ childA_entryAnnulus
  have hUQ_open : IsOpen U_Q := hUent_open.inter isOpen_childA_entryAnnulus
  have hKent_UQ : K_ent ⊆ U_Q := fun z hz =>
    ⟨hKent_Uent hz, ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hQ_cd : ContDiffOn ℝ ∞ Q U_Q := by
    have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U_Q := fun z hz =>
      ((r2b_09b_contDiffAt_norm_euc2 (norm_ne_zero_iff.mp (by linarith [hz.2.1]))).comp z
        euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
    have hbeta : ContDiffOn ℝ ∞ (fun z : Euc4 => r2b_09b_betaStr ‖euc4FstCLM z‖) U_Q :=
      contDiff_r2b_09b_betaStr.comp_contDiffOn hnorm
    exact ((contDiffOn_const.sub hbeta).smul (hE_cd.mono inter_subset_left)).add
      (hbeta.smul ((contDiffOn_r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam).mono inter_subset_right))
  refine ⟨⟨U_Q, hUQ_open, hKent_UQ, hQ_cd⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2) Exact boundary agreement on `attachingRegion`.
    intro p
    have hxn : ‖euc4FstCLM (handleToEuc4 p.1)‖ = 1 := by
      rw [handleToEuc4, r2b_09b_fst_euc2Prod]; exact mem_sphere_zero_iff_norm.mp p.2
    have hQeq : Q (handleToEuc4 p.1) = E (handleToEuc4 p.1) :=
      r2b_09b_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (by rw [hxn]; norm_num)
    rw [hQeq]; exact hE_bdy p
  · -- (3) Exact agreement with `P0` on `{29/32 ≤ ‖x‖ ≤ 117/128}`.
    intro z _ hr
    exact r2b_09b_straightEntryMap_eq_prod tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr
  · -- (4) Bijective 4D `fderiv` at EVERY `z ∈ K_ent` (ZERO `ε_t1` dependence!).
    intro z hz
    by_cases h59 : 59 / 64 ≤ ‖euc4FstCLM z‖
    · -- On `‖x‖ ≥ 59/64`, `β ‖x‖ = 0` AND `deriv β ‖x‖ = 0`, so `fderiv Q z = fderiv E z`!
      have hzQ : z ∈ U_Q := hKent_UQ hz
      have hE_d : DifferentiableAt ℝ E z := (hE_cd.contDiffAt (hUent_open.mem_nhds hzQ.1)).differentiableAt (by simp)
      have hP0_d : DifferentiableAt ℝ P0 z :=
        ((contDiffOn_r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam).contDiffAt
          (isOpen_childA_entryAnnulus.mem_nhds hzQ.2)).differentiableAt (by simp)
      have hx_ne : euc4FstCLM z ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
      have hβ_fd : HasFDerivAt (fun z' : Euc4 => r2b_09b_betaStr ‖euc4FstCLM z'‖) (0 : Euc4 →L[ℝ] ℝ) z := by
        have h1 := ((contDiff_r2b_09b_betaStr.differentiable (by simp) ‖euc4FstCLM z‖).hasDerivAt).comp_hasFDerivAt z
          ((r2b_09b_hasFDerivAt_norm_euc2 hx_ne).comp z euc4FstCLM.hasFDerivAt)
        rw [r2b_09b_deriv_betaStr_zero_of_ge h59, zero_smul] at h1
        exact show HasFDerivAt (r2b_09b_betaStr ∘ fun z' : Euc4 => ‖euc4FstCLM z'‖) (0 : Euc4 →L[ℝ] ℝ) z from h1
      have h1mβ_fd : HasFDerivAt (fun z' : Euc4 => 1 - r2b_09b_betaStr ‖euc4FstCLM z'‖) (0 : Euc4 →L[ℝ] ℝ) z := by
        have h := (hasFDerivAt_const (1 : ℝ) z).sub hβ_fd
        rw [sub_self] at h
        exact h
      have hQ_fd : HasFDerivAt Q _ z := (h1mβ_fd.smul hE_d.hasFDerivAt).add (hβ_fd.smul hP0_d.hasFDerivAt)
      have hfd_eq : fderiv ℝ Q z = fderiv ℝ E z := by
        rw [hQ_fd.fderiv, r2b_09b_betaStr_zero h59]
        ext v; simp
      rw [hfd_eq]; exact hE_bij z hz
    · -- On `29/32 ≤ ‖x‖ < 59/64`, factor `Q =ᶠ PhiStr ∘ diag(id, childA_wIn)`!
      push Not at h59
      let Ψ_w : Euc4 → Euc4 := fun z' => euc2ProdToEuc4 (euc4FstCLM z', childA_wIn τ s ε_t1 sgn (euc4SndCLM z'))
      set t_c := ε_s + 3 * ε_t0
      have hΨ_cd : ContDiff ℝ ∞ Ψ_w :=
        contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk ((contDiff_childA_wIn τ s ε_t1 sgn).comp euc4SndCLM.contDiff))
      have hΨ_bij : Function.Bijective (fderiv ℝ Ψ_w z) := by
        have hfd : HasFDerivAt Ψ_w
            (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
              ((fderiv ℝ (childA_wIn τ s ε_t1 sgn) (euc4SndCLM z)).comp euc4SndCLM))) z :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp z (euc4FstCLM.hasFDerivAt.prodMk
            (((contDiff_childA_wIn τ s ε_t1 sgn).differentiable (by simp) _).hasFDerivAt.comp z euc4SndCLM.hasFDerivAt))
        rw [hfd.fderiv]
        have hinj : Function.Injective (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod
            ((fderiv ℝ (childA_wIn τ s ε_t1 sgn) (euc4SndCLM z)).comp euc4SndCLM))) := by
          rw [injective_iff_map_eq_zero]
          intro v hv
          have hf0 : euc4FstCLM v = 0 := by
            have := congrArg euc4FstCLM hv
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, map_zero] at this
            change euc4FstCLM (euc2ProdToEuc4 (euc4FstCLM v, _)) = 0 at this
            rwa [r2b_09b_fst_euc2Prod] at this
          have hs0 : fderiv ℝ (childA_wIn τ s ε_t1 sgn) (euc4SndCLM z) (euc4SndCLM v) = 0 := by
            have := congrArg euc4SndCLM hv
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, map_zero] at this
            change euc4SndCLM (euc2ProdToEuc4 (_, fderiv ℝ (childA_wIn τ s ε_t1 sgn) (euc4SndCLM z) (euc4SndCLM v))) = 0 at this
            rwa [r2b_09b_snd_euc2Prod] at this
          have hvs0 : euc4SndCLM v = 0 :=
            (childA_wIn_bij_fderiv hp.hεt1_pos sgn (by linarith [hz.2.2])).1 (hs0.trans (map_zero _).symm)
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
          change euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) = 0
          rw [hf0, hvs0]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      -- `Q =ᶠ[𝓝 z] r2b_09b_PhiStr tr φ t_c c_Lam ∘ Ψ_w` on `{‖x'‖ < 15/16}`.
      have hQ_eq_comp : Q =ᶠ[𝓝 z] r2b_09b_PhiStr tr φ t_c c_Lam ∘ Ψ_w := by
        have hopen : IsOpen {z' : Euc4 | 0 < ‖euc4FstCLM z'‖ ∧ ‖euc4FstCLM z'‖ < 15 / 16} :=
          (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
            (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
        filter_upwards [hopen.mem_nhds ⟨by linarith [hz.1], by linarith⟩] with z' hz'
        have hflat := childA_entryMap_eq_flat_on_inner tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hz'.2.le
        have hHfl : childA_flatCollarMap tr τ φ s t_c ε_t1 sgn z' = r2b_09b_Hflat tr φ t_c (Ψ_w z') := by
          unfold childA_flatCollarMap childA_polarOut r2b_09b_Hflat
          rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
          have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
          have hθn : ‖rotAngle2D φ (-(‖euc4FstCLM z'‖⁻¹ • euc4FstCLM z'))‖ = 1 := by
            rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hz'.1, inv_mul_cancel₀ hz'.1.ne']
          have hn : ‖(1 + t_c) • rotAngle2D φ (-(‖euc4FstCLM z'‖⁻¹ • euc4FstCLM z'))‖ = 1 + t_c := by
            rw [norm_smul, Real.norm_of_nonneg h1t.le, hθn, mul_one]
          change tr.H_inv (s2bCollarOutPt (!isB) (‖(1 + t_c) • _‖⁻¹ • ((1 + t_c) • _)) _ (‖(1 + t_c) • _‖ - 1)) = _
          rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
        dsimp only [Q, r2b_09b_straightEntryMap, r2b_09b_PhiStr, r2b_09b_Phi0, P0,
          r2b_09b_prodEntryMap, Function.comp_apply]
        rw [hflat, hHfl, r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
      -- Apply `r2b_09b_PhiStr_bij_fderiv` at `q := Ψ_w z`.
      obtain ⟨_, hC0_flat, hC1_flat⟩ := hE_flat z hz (by linarith)
      have hHfl_z : childA_flatCollarMap tr τ φ s t_c ε_t1 sgn z = r2b_09b_Hflat tr φ t_c (Ψ_w z) := by
        unfold childA_flatCollarMap childA_polarOut r2b_09b_Hflat
        rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
        have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
        have hxn : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
        have hθn : ‖rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))‖ = 1 := by
          rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
        have hn : ‖(1 + t_c) • rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))‖ = 1 + t_c := by
          rw [norm_smul, Real.norm_of_nonneg h1t.le, hθn, mul_one]
        change tr.H_inv (s2bCollarOutPt (!isB) (‖(1 + t_c) • _‖⁻¹ • ((1 + t_c) • _)) _ (‖(1 + t_c) • _‖ - 1)) = _
        rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
      have hVz : s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖euc4FstCLM (Ψ_w z)‖⁻¹ • euc4FstCLM (Ψ_w z))))
          (euc4SndCLM (Ψ_w z)) t_c ∈ tr.V_col := by
        rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
        have hdom := (hE_dom z hz).2.1
        have hpol : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z) =
            s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)))
              (childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) t_c := by
          unfold childA_polarOut childA_prePolar
          rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, childA_tProf_const (by linarith)]
          have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
          have hxn : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
          have hθn : ‖rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))‖ = 1 := by
            rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hxn, inv_mul_cancel₀ hxn.ne']
          have hn : ‖(1 + t_c) • rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))‖ = 1 + t_c := by
            rw [norm_smul, Real.norm_of_nonneg h1t.le, hθn, mul_one]
          change s2bCollarOutPt (!isB) (‖(1 + t_c) • _‖⁻¹ • ((1 + t_c) • _)) _ (‖(1 + t_c) • _‖ - 1) = _
          rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
        rwa [← hpol]
      have hPhi_bij := r2b_09b_PhiStr_bij_fderiv tr hcLam0 hcLam_half hMST_ge hMST_bd hηc1_0
        hηc1_lip_cLam (q := Ψ_w z) (by rw [r2b_09b_fst_euc2Prod]; exact hz.1)
        (by rw [r2b_09b_fst_euc2Prod]; exact h59) hVz
        (by rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, ← hHfl_z]; exact hC0_flat)
        (by rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]; exact hC1_flat)
      rw [hQ_eq_comp.fderiv_eq, fderiv_comp z hPhi_bij.1 (hΨ_cd.differentiable (by simp) z)]
      exact hPhi_bij.2.comp hΨ_bij
  · -- (5) Bounds, `η_ext` proximity, own-shell disjointness on `[59/64, 1)`, radial ceiling on `[29/32, 59/64]`.
    intro z hz
    have hQP := hQ_sub_P0 z hz
    have hP0_fst_norm : ‖euc4FstCLM (P0 z)‖ = childA_lam c_Lam ‖euc4FstCLM z‖ := by
      dsimp only [P0, r2b_09b_prodEntryMap]; rw [r2b_09b_fst_euc2Prod, norm_smul]
      have hlam_nn : 0 ≤ childA_lam c_Lam ‖euc4FstCLM z‖ := by linarith [(childA_lam_bounds hcLam0 hz.1 hz.2.1).1]
      have hxn : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
      rw [Real.norm_of_nonneg hlam_nn, norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hxn, inv_mul_cancel₀ hxn.ne', mul_one]
    have hP0_snd_lt : ‖euc4SndCLM (P0 z)‖ < 13 / 16 := by
      dsimp only [P0, r2b_09b_prodEntryMap]; rw [r2b_09b_snd_euc2Prod]
      exact childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hz.2.2
    have hQ_snd_lt : ‖euc4SndCLM (Q z)‖ < 15 / 16 := by
      have h1 : ‖euc4SndCLM (Q z) - euc4SndCLM (P0 z)‖ < η_c1 :=
        (by rw [← map_sub]; exact (r2b_09b_norm_snd_le _).trans_lt hQP)
      have htri := norm_sub_norm_le (euc4SndCLM (Q z)) (euc4SndCLM (P0 z))
      linarith
    have hQ_fst_diff : ‖euc4FstCLM (Q z) - euc4FstCLM (P0 z)‖ < η_c1 := by
      rw [← map_sub]; exact (r2b_09b_norm_fst_le _).trans_lt hQP
    have hQ_fst_bounds : r_lo < ‖euc4FstCLM (Q z)‖ ∧ ‖euc4FstCLM (Q z)‖ < 1 := by
      by_cases h59 : 59 / 64 ≤ ‖euc4FstCLM z‖
      · have hQeq : Q z = E z := r2b_09b_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam h59
        rw [hQeq]
        exact ⟨(hE_bounds z hz).2.1, (hE_bounds z hz).2.2.1⟩
      · push Not at h59
        have hlam_lin := childA_lam_linear (c_Lam := c_Lam) h59.le
        have htri1 := norm_sub_norm_le (euc4FstCLM (P0 z)) (euc4FstCLM (Q z))
        have htri2 := norm_sub_norm_le (euc4FstCLM (Q z)) (euc4FstCLM (P0 z))
        rw [norm_sub_rev] at htri1
        constructor
        · have hlow : r_lo + (3 / 64 : ℝ) * c_Lam ≤ childA_lam c_Lam ‖euc4FstCLM z‖ := by
            rw [hlam_lin]; nlinarith only [hz.1, hcLam_rlo, hcLam0]
          linarith only [hP0_fst_norm, hlow, htri1, hQ_fst_diff, hηc1_256, hcLam0]
        · have hhi : childA_lam c_Lam ‖euc4FstCLM z‖ ≤ 1 - (2 / 64 : ℝ) * c_Lam := by
            rw [hlam_lin]; nlinarith only [h59, hcLam0]
          linarith only [hP0_fst_norm, hhi, htri2, hQ_fst_diff, hηc1_256, hcLam0]
    refine ⟨hQ_fst_bounds.1, hQ_fst_bounds.2, hQ_snd_lt, hQP.trans_le hηc1_ext, fun hlt1 => ⟨?_, ?_⟩⟩
    · intro h59
      have hQeq : Q z = E z := r2b_09b_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam h59
      exact ⟨by rw [hQeq]; exact (hE_bounds z hz).1, by rw [hQeq]; exact hE_disj z hz hlt1⟩
    · intro h59
      have hlam_lin := childA_lam_linear (c_Lam := c_Lam) h59
      have htri := norm_sub_norm_le (euc4FstCLM (Q z)) (euc4FstCLM (P0 z))
      have hhi : childA_lam c_Lam ‖euc4FstCLM z‖ ≤ 1 - (2 / 64 : ℝ) * c_Lam := by
        rw [hlam_lin]; nlinarith only [h59, hcLam0]
      linarith only [hP0_fst_norm, hhi, htri, hQ_fst_diff, hηc1_256, hcLam0]
  · -- (6a) Global 2D core injectivity of `u ↦ Q (u, 0)` on `{29/32 ≤ ‖u‖ ≤ 1}`!
    set w0 : Euc 2 := childA_wIn τ s ε_t1 sgn 0
    have hw0_lt : ‖w0‖ < 13 / 16 :=
      childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn (by rw [norm_zero]; norm_num)
    set t_c := ε_s + 3 * ε_t0
    -- Part A: Injectivity on `[29/32, 15/16]` via monotonicity of `P0_fst` + MVT on `segment ℝ u₁ u₂`.
    have hInj_inner : ∀ u₁ u₂ : Euc 2,
        29 / 32 ≤ ‖u₁‖ → ‖u₁‖ ≤ 15 / 16 → 29 / 32 ≤ ‖u₂‖ → ‖u₂‖ ≤ 15 / 16 →
        Q (euc2ProdToEuc4 (u₁, 0)) = Q (euc2ProdToEuc4 (u₂, 0)) → u₁ = u₂ := by
      intro u₁ u₂ h1a h1b h2a h2b hEq
      by_contra hne
      have hdiff_pos : 0 < ‖u₁ - u₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hz1 : euc2ProdToEuc4 (u₁, 0) ∈ K_ent :=
        ⟨by rw [r2b_09b_fst_euc2Prod]; exact h1a, by rw [r2b_09b_fst_euc2Prod]; linarith,
         by rw [r2b_09b_snd_euc2Prod, norm_zero]; norm_num⟩
      have hz2 : euc2ProdToEuc4 (u₂, 0) ∈ K_ent :=
        ⟨by rw [r2b_09b_fst_euc2Prod]; exact h2a, by rw [r2b_09b_fst_euc2Prod]; linarith,
         by rw [r2b_09b_snd_euc2Prod, norm_zero]; norm_num⟩
      have hmono := r2b_09b_prodFst_mono_lower (φ := φ) hcLam0 hcLam_half h1a h1b h2a h2b
      have hP_eq : euc4FstCLM (P0 (euc2ProdToEuc4 (u₁, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (u₂, 0))) =
          (euc4FstCLM (P0 (euc2ProdToEuc4 (u₁, 0))) - euc4FstCLM (Q (euc2ProdToEuc4 (u₁, 0)))) -
          (euc4FstCLM (P0 (euc2ProdToEuc4 (u₂, 0))) - euc4FstCLM (Q (euc2ProdToEuc4 (u₂, 0)))) := by
        rw [hEq]; abel
      have hP_norm_eq : ‖euc4FstCLM (P0 (euc2ProdToEuc4 (u₁, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (u₂, 0)))‖ =
          ‖childA_lam c_Lam ‖u₁‖ • rotAngle2D φ (-(‖u₁‖⁻¹ • u₁)) -
            childA_lam c_Lam ‖u₂‖ • rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))‖ := by
        dsimp only [P0, r2b_09b_prodEntryMap]
        rw [r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod]
      by_cases hfar : 1 / 8 ≤ ‖u₁ - u₂‖
      · have h1 := (r2b_09b_norm_fst_le _).trans_lt (hQ_sub_P0 _ hz1)
        have h2 := (r2b_09b_norm_fst_le _).trans_lt (hQ_sub_P0 _ hz2)
        rw [map_sub, norm_sub_rev] at h1 h2
        have htri := norm_sub_le
          (euc4FstCLM (P0 (euc2ProdToEuc4 (u₁, 0))) - euc4FstCLM (Q (euc2ProdToEuc4 (u₁, 0))))
          (euc4FstCLM (P0 (euc2ProdToEuc4 (u₂, 0))) - euc4FstCLM (Q (euc2ProdToEuc4 (u₂, 0))))
        rw [← hP_eq, hP_norm_eq] at htri
        have hmul_far : c_min * (1 / 8) ≤ c_min * ‖u₁ - u₂‖ :=
          mul_le_mul_of_nonneg_left hfar hcmin0.le
        linarith only [hmono, hmul_far, htri, h1, h2, hηc1_cmin, hcmin0]
      · push Not at hfar
        -- Segment `segment ℝ u₁ u₂` lies completely in `{3/4 ≤ ‖u‖ ≤ 15/16}`!
        let R_2 : Euc 2 → Euc 2 := fun u =>
          euc4FstCLM (r2b_09b_PhiStr tr φ t_c c_Lam (euc2ProdToEuc4 (u, w0)) -
            r2b_09b_Phi0 φ c_Lam (euc2ProdToEuc4 (u, w0)))
        have hR_eq : ∀ u : Euc 2, 29 / 32 ≤ ‖u‖ → ‖u‖ ≤ 15 / 16 →
            R_2 u = euc4FstCLM (Q (euc2ProdToEuc4 (u, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (u, 0))) := by
          intro u hua hub
          dsimp only [R_2]
          rw [map_sub]
          have hP0_eq : r2b_09b_Phi0 φ c_Lam (euc2ProdToEuc4 (u, w0)) = P0 (euc2ProdToEuc4 (u, 0)) := by
            dsimp only [r2b_09b_Phi0, P0, r2b_09b_prodEntryMap]
            rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
          have hflat := childA_entryMap_eq_flat_on_inner tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
            (z := euc2ProdToEuc4 (u, 0)) (by rw [r2b_09b_fst_euc2Prod]; exact hub)
          have hHfl : childA_flatCollarMap tr τ φ s t_c ε_t1 sgn (euc2ProdToEuc4 (u, 0)) =
              r2b_09b_Hflat tr φ t_c (euc2ProdToEuc4 (u, w0)) := by
            unfold childA_flatCollarMap childA_polarOut r2b_09b_Hflat
            simp only [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
            have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
            have hup : 0 < ‖u‖ := by linarith
            have hθn : ‖rotAngle2D φ (-(‖u‖⁻¹ • u))‖ = 1 := by
              rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hup, inv_mul_cancel₀ hup.ne']
            have hn : ‖(1 + t_c) • rotAngle2D φ (-(‖u‖⁻¹ • u))‖ = 1 + t_c := by
              rw [norm_smul, Real.norm_of_nonneg h1t.le, hθn, mul_one]
            change tr.H_inv (s2bCollarOutPt (!isB) (‖(1 + t_c) • _‖⁻¹ • ((1 + t_c) • _)) _ (‖(1 + t_c) • _‖ - 1)) = _
            rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
          have hQ_eq : r2b_09b_PhiStr tr φ t_c c_Lam (euc2ProdToEuc4 (u, w0)) = Q (euc2ProdToEuc4 (u, 0)) := by
            dsimp only [Q, r2b_09b_straightEntryMap, r2b_09b_PhiStr]
            rw [hflat, hHfl, hP0_eq, r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod]
          rw [hQ_eq, hP0_eq]
        -- Prove `∀ u ∈ segment ℝ u₁ u₂, DifferentiableAt ℝ R_2 u ∧ ‖fderiv ℝ R_2 u‖ ≤ K_lip * η_c1`!
        have hSeg_fd : ∀ u ∈ segment ℝ u₁ u₂, DifferentiableAt ℝ R_2 u ∧ ‖fderiv ℝ R_2 u‖ ≤ K_lip * η_c1 := by
          intro u hu
          rcases hu with ⟨a, b, ha0, hb0, hab1, rfl⟩
          set u' := a • u₁ + b • u₂
          have hu'_lo : 3 / 4 ≤ ‖u'‖ := by
            have hsub : u' - u₁ = b • (u₂ - u₁) := by
              dsimp only [u']; rw [show a = 1 - b by linarith]; module
            have hd : ‖u' - u₁‖ < 1 / 8 := by
              rw [hsub, norm_smul, Real.norm_of_nonneg hb0, norm_sub_rev]
              nlinarith [norm_nonneg (u₁ - u₂)]
            have htri := norm_sub_norm_le u₁ u'
            rw [norm_sub_rev] at htri; linarith
          have hu'_hi : ‖u'‖ ≤ 15 / 16 := by
            calc ‖a • u₁ + b • u₂‖ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
              _ = a * ‖u₁‖ + b * ‖u₂‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0]
              _ ≤ a * (15 / 16) + b * (15 / 16) := by nlinarith
              _ = 15 / 16 := by linarith
          have hu'p : 0 < ‖u'‖ := by linarith
          set u_s : Euc 2 := ((15 / 16 : ℝ) / ‖u'‖) • u'
          have hus_norm : ‖u_s‖ = 15 / 16 := by
            dsimp only [u_s]; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu'p.ne']
          have hus_unit : ‖u_s‖⁻¹ • u_s = ‖u'‖⁻¹ • u' := by
            dsimp only [u_s]; rw [hus_norm, smul_smul]; congr 1; field_simp [hu'p.ne']
          have hzs : euc2ProdToEuc4 (u_s, 0) ∈ K_ent :=
            ⟨by rw [r2b_09b_fst_euc2Prod, hus_norm]; norm_num,
             by rw [r2b_09b_fst_euc2Prod, hus_norm]; norm_num,
             by rw [r2b_09b_snd_euc2Prod, norm_zero]; norm_num⟩
          obtain ⟨_, hC0_s, hC1_s⟩ := hE_flat (euc2ProdToEuc4 (u_s, 0)) hzs (by rw [r2b_09b_fst_euc2Prod, hus_norm])
          have hV_s : s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u'‖⁻¹ • u'))) w0 t_c ∈ tr.V_col := by
            have hdom := (hE_dom (euc2ProdToEuc4 (u_s, 0)) hzs).2.1
            have hpol : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn (euc2ProdToEuc4 (u_s, 0))) =
                s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u'‖⁻¹ • u'))) w0 t_c := by
              unfold childA_polarOut childA_prePolar
              simp only [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
              rw [hus_unit, hus_norm, childA_tProf_const le_rfl]
              have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
              have hθn : ‖rotAngle2D φ (-(‖u'‖⁻¹ • u'))‖ = 1 := by
                rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
                  abs_of_pos hu'p, inv_mul_cancel₀ hu'p.ne']
              have hn : ‖(1 + t_c) • rotAngle2D φ (-(‖u'‖⁻¹ • u'))‖ = 1 + t_c := by
                rw [norm_smul, Real.norm_of_nonneg h1t.le, hθn, mul_one]
              change s2bCollarOutPt (!isB) (‖(1 + t_c) • _‖⁻¹ • ((1 + t_c) • _)) _ (‖(1 + t_c) • _‖ - 1) = _
              rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
            rwa [← hpol]
          have hHfl_s : childA_flatCollarMap tr τ φ s t_c ε_t1 sgn (euc2ProdToEuc4 (u_s, 0)) =
              r2b_09b_Hflat tr φ t_c (euc2ProdToEuc4 (u', w0)) := by
            unfold childA_flatCollarMap childA_polarOut r2b_09b_Hflat
            simp only [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
            rw [hus_unit]
            have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
            have hθn : ‖rotAngle2D φ (-(‖u'‖⁻¹ • u'))‖ = 1 := by
              rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hu'p, inv_mul_cancel₀ hu'p.ne']
            have hn : ‖(1 + t_c) • rotAngle2D φ (-(‖u'‖⁻¹ • u'))‖ = 1 + t_c := by
              rw [norm_smul, Real.norm_of_nonneg h1t.le, hθn, mul_one]
            change tr.H_inv (s2bCollarOutPt (!isB) (‖(1 + t_c) • _‖⁻¹ • ((1 + t_c) • _)) _ (‖(1 + t_c) • _‖ - 1)) = _
            rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
          have hEst := r2b_09b_fderiv_PhiStr_sub_Phi0_le tr hcLam0 hcLam_half hMST_ge hMST_bd hηc1_0
            (q := euc2ProdToEuc4 (u', w0))
            (by rw [r2b_09b_fst_euc2Prod]; exact hu'_lo)
            (by rw [r2b_09b_fst_euc2Prod]; exact hu'_hi)
            (by rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]; exact hV_s)
            (by rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, ← hHfl_s]
                simpa [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, hus_unit] using hC0_s)
            (by rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
                simpa [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, hus_unit] using hC1_s)
          let j2 : Euc 2 → Euc4 := fun u'' => euc2ProdToEuc4 (u'', w0)
          let j2L : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
          have hj2 : HasFDerivAt j2 j2L u' :=
            euc2ProdToEuc4CLM.hasFDerivAt.comp u' ((hasFDerivAt_id u').prodMk (hasFDerivAt_const w0 u'))
          have hR_fd : HasFDerivAt R_2 (euc4FstCLM.comp ((fderiv ℝ (fun q' =>
              r2b_09b_PhiStr tr φ t_c c_Lam q' - r2b_09b_Phi0 φ c_Lam q') (euc2ProdToEuc4 (u', w0))).comp j2L)) u' :=
            (euc4FstCLM.hasFDerivAt.comp (j2 u') (hEst 0).1.hasFDerivAt).comp u' hj2
          refine ⟨hR_fd.differentiableAt, ?_⟩
          rw [hR_fd.fderiv]
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          simp only [ContinuousLinearMap.comp_apply]
          have h1 := (r2b_09b_norm_fst_le _).trans (hEst (j2L v)).2
          have h2 : ‖j2L v‖ = ‖v‖ := by
            change ‖euc2ProdToEuc4 (v, 0)‖ = ‖v‖
            have hsq := r2b_09b_norm_sq_euc4 (euc2ProdToEuc4 (v, 0))
            rw [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, norm_zero] at hsq
            nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (v, 0)), norm_nonneg v]
          rwa [h2] at h1
        have hmvt : ‖R_2 u₁ - R_2 u₂‖ ≤ K_lip * η_c1 * ‖u₁ - u₂‖ :=
          (convex_segment u₁ u₂).norm_image_sub_le_of_norm_fderiv_le
            (fun u hu => (hSeg_fd u hu).1) (fun u hu => (hSeg_fd u hu).2)
            (right_mem_segment ℝ u₁ u₂) (left_mem_segment ℝ u₁ u₂)
        rw [hR_eq u₁ h1a h1b, hR_eq u₂ h2a h2b] at hmvt
        have hEq_mv : (euc4FstCLM (Q (euc2ProdToEuc4 (u₁, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (u₁, 0)))) -
            (euc4FstCLM (Q (euc2ProdToEuc4 (u₂, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (u₂, 0)))) =
            -(euc4FstCLM (P0 (euc2ProdToEuc4 (u₁, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (u₂, 0)))) := by
          rw [hEq]; abel
        rw [hEq_mv, norm_neg, hP_norm_eq] at hmvt
        have hmul_lip : K_lip * η_c1 * ‖u₁ - u₂‖ ≤ (c_min / 4) * ‖u₁ - u₂‖ :=
          mul_le_mul_of_nonneg_right hηc1_lip hdiff_pos.le
        have hpos_gap : 0 < (3 / 4 : ℝ) * c_min * ‖u₁ - u₂‖ := by positivity
        linarith only [hmono, hmvt, hmul_lip, hpos_gap]
    -- Part B: Injectivity on `[59/64, 1]` via our 3-term `ρ_v`-telescoping (`s`, `t`, `θ`)!
    have hInj_outer : ∀ u₁ u₂ : Euc 2,
        59 / 64 ≤ ‖u₁‖ → ‖u₁‖ ≤ 1 → 59 / 64 ≤ ‖u₂‖ → ‖u₂‖ ≤ 1 →
        Q (euc2ProdToEuc4 (u₁, 0)) = Q (euc2ProdToEuc4 (u₂, 0)) → u₁ = u₂ := by
      have hOrdered : ∀ u₁ u₂ : Euc 2,
          59 / 64 ≤ ‖u₁‖ → ‖u₁‖ ≤ ‖u₂‖ → ‖u₂‖ ≤ 1 →
          Q (euc2ProdToEuc4 (u₁, 0)) = Q (euc2ProdToEuc4 (u₂, 0)) → u₁ = u₂ := by
        intro u₁ u₂ h1a h12 h2b hEq
        have hz1 : euc2ProdToEuc4 (u₁, 0) ∈ K_ent :=
          ⟨by rw [r2b_09b_fst_euc2Prod]; linarith, by rw [r2b_09b_fst_euc2Prod]; linarith,
           by rw [r2b_09b_snd_euc2Prod, norm_zero]; norm_num⟩
        have hz2 : euc2ProdToEuc4 (u₂, 0) ∈ K_ent :=
          ⟨by rw [r2b_09b_fst_euc2Prod]; linarith, by rw [r2b_09b_fst_euc2Prod]; exact h2b,
           by rw [r2b_09b_snd_euc2Prod, norm_zero]; norm_num⟩
        have hQ1 : Q (euc2ProdToEuc4 (u₁, 0)) = E (euc2ProdToEuc4 (u₁, 0)) :=
          r2b_09b_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (by rw [r2b_09b_fst_euc2Prod]; exact h1a)
        have hQ2 : Q (euc2ProdToEuc4 (u₂, 0)) = E (euc2ProdToEuc4 (u₂, 0)) :=
          r2b_09b_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (by rw [r2b_09b_fst_euc2Prod]; linarith)
        rw [hQ1, hQ2] at hEq
        set r₁ := ‖u₁‖
        set r₂ := ‖u₂‖
        have hr1p : 0 < r₁ := by linarith
        have hr2p : 0 < r₂ := by linarith
        set θ₁ : Euc 2 := rotAngle2D φ (-(r₁⁻¹ • u₁))
        set θ₂ : Euc 2 := rotAngle2D φ (-(r₂⁻¹ • u₂))
        have hθ1_n : ‖θ₁‖ = 1 := by
          dsimp only [θ₁]; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hr1p, inv_mul_cancel₀ hr1p.ne']
        have hθ2_n : ‖θ₂‖ = 1 := by
          dsimp only [θ₂]; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hr2p, inv_mul_cancel₀ hr2p.ne']
        set s₁ := childA_lam c_Lam r₁
        set s₂ := childA_lam c_Lam r₂
        set t₁ := childA_tProf ε_s ε_t0 r₁ 0
        set t₂ := childA_tProf ε_s ε_t0 r₂ 0
        have hs1_b := childA_lam_bounds hcLam0 (by linarith : (29 / 32 : ℝ) ≤ r₁) (by linarith)
        have hs2_b := childA_lam_bounds hcLam0 (by linarith : (29 / 32 : ℝ) ≤ r₂) h2b
        have hs12 : s₁ ≤ s₂ :=
          (monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
            fun r => deriv_childA_lam_nonneg hcLam0 r) h12
        have ht1_b := childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le (by linarith : r₁ ≤ 1) 0
        have ht2_b := childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le h2b 0
        have ht21 : t₂ ≤ t₁ := by
          have hanti : AntitoneOn (fun r => childA_tProf ε_s ε_t0 r 0) (Set.Icc (29 / 32 : ℝ) 1) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
              (((contDiff_childA_tProf ε_s ε_t0).comp (contDiff_id.prodMk contDiff_const)).continuous.continuousOn)
              (fun r _ => (((contDiff_childA_tProf ε_s ε_t0).comp (contDiff_id.prodMk contDiff_const)).differentiable
                (by simp) r).differentiableWithinAt)
              fun r hr => deriv_childA_tProf_r_nonpos hp.hεt0_pos
                ((interior_Icc (a := (29 / 32 : ℝ)) (b := 1) ▸ hr).2.le) 0
          exact hanti ⟨by linarith, by linarith⟩ ⟨by linarith, h2b⟩ h12
        -- First bound `‖θ₁ - θ₂‖ < δ_tel / 2` from `E(u₁, 0) = E(u₂, 0)` and `C^0` proximity!
        have hθ_close : ‖θ₁ - θ₂‖ < δ_tel / 2 := by
          have hd1 : ‖euc4FstCLM (E (euc2ProdToEuc4 (u₁, 0))) - θ₁‖ < δ_tel / 4 := by
            have ha : ‖euc4FstCLM (E (euc2ProdToEuc4 (u₁, 0))) - s₁ • θ₁‖ < η_c1 := by
              have h := (r2b_09b_norm_fst_le _).trans_lt (hE_sub_P0 _ hz1)
              rw [map_sub] at h
              simpa [P0, r2b_09b_prodEntryMap, r2b_09b_fst_euc2Prod, s₁, θ₁, r₁] using h
            have hb : ‖s₁ • θ₁ - θ₁‖ ≤ c_Lam / 16 := by
              rw [show s₁ • θ₁ - θ₁ = (s₁ - 1) • θ₁ by rw [sub_smul, one_smul], norm_smul,
                Real.norm_eq_abs, abs_of_nonpos (by linarith [hs1_b.2]), hθ1_n, mul_one]
              linarith [hs1_b.1]
            have htri := norm_add_le (euc4FstCLM (E (euc2ProdToEuc4 (u₁, 0))) - s₁ • θ₁) (s₁ • θ₁ - θ₁)
            rw [sub_add_sub_cancel] at htri
            linarith [hcLam_tel, hηc1_tel]
          have hd2 : ‖euc4FstCLM (E (euc2ProdToEuc4 (u₂, 0))) - θ₂‖ < δ_tel / 4 := by
            have ha : ‖euc4FstCLM (E (euc2ProdToEuc4 (u₂, 0))) - s₂ • θ₂‖ < η_c1 := by
              have h := (r2b_09b_norm_fst_le _).trans_lt (hE_sub_P0 _ hz2)
              rw [map_sub] at h
              simpa [P0, r2b_09b_prodEntryMap, r2b_09b_fst_euc2Prod, s₂, θ₂, r₂] using h
            have hb : ‖s₂ • θ₂ - θ₂‖ ≤ c_Lam / 16 := by
              rw [show s₂ • θ₂ - θ₂ = (s₂ - 1) • θ₂ by rw [sub_smul, one_smul], norm_smul,
                Real.norm_eq_abs, abs_of_nonpos (by linarith [hs2_b.2]), hθ2_n, mul_one]
              linarith [hs2_b.1]
            have htri := norm_add_le (euc4FstCLM (E (euc2ProdToEuc4 (u₂, 0))) - s₂ • θ₂) (s₂ • θ₂ - θ₂)
            rw [sub_add_sub_cancel] at htri
            linarith [hcLam_tel, hηc1_tel]
          have htri := norm_sub_le (euc4FstCLM (E (euc2ProdToEuc4 (u₂, 0))) - θ₂)
            (euc4FstCLM (E (euc2ProdToEuc4 (u₁, 0))) - θ₁)
          rw [hEq, sub_sub_sub_cancel_left] at htri
          rw [hEq] at hd1
          linarith only [htri, hd1, hd2]
        -- Every `θ ∈ segment ℝ θ₁ θ₂` satisfies `1 - δ_tel < ‖θ‖ < 1 + δ_tel`!
        have hSeg_θ : ∀ θ ∈ segment ℝ θ₁ θ₂, 1 - δ_tel < ‖θ‖ ∧ ‖θ‖ < 1 + δ_tel := by
          intro θ hθ
          rcases hθ with ⟨a, b, ha0, hb0, hab1, rfl⟩
          have hsub : (a • θ₁ + b • θ₂) - θ₁ = b • (θ₂ - θ₁) := by
            rw [show a = 1 - b by linarith]; module
          have hd : ‖(a • θ₁ + b • θ₂) - θ₁‖ < δ_tel / 2 := by
            rw [hsub, norm_smul, Real.norm_of_nonneg hb0, norm_sub_rev]
            nlinarith [norm_nonneg (θ₁ - θ₂)]
          have h1 := norm_sub_norm_le θ₁ (a • θ₁ + b • θ₂)
          have h2 := norm_sub_norm_le (a • θ₁ + b • θ₂) θ₁
          rw [norm_sub_rev] at h1
          constructor <;> linarith
        -- Identify `E(u_i, 0)` with `(s_i • fst (H_t t_i θ_i w0), snd (H_t t_i θ_i w0))`.
        let H_t : ℝ → Euc 2 → Euc 2 → Euc4 := fun t' θ' w' =>
          tr.H_inv (s2bCollarOutPt (!isB) (‖θ'‖⁻¹ • θ') w' t')
        let F_rho : ℝ → ℝ → Euc 2 → Euc 2 → ℝ := fun s' t' θ' w' =>
          let p := H_t t' θ' w'
          ‖torusThickInvV (tr.H (euc2ProdToEuc4 (s' • euc4FstCLM p, euc4SndCLM p)))‖ ^ 2 - 1
        have hE_repr : ∀ (u : Euc 2) (r : ℝ) (θ : Euc 2) (t : ℝ),
            r = ‖u‖ → 0 < r → θ = rotAngle2D φ (-(r⁻¹ • u)) → ‖θ‖ = 1 → t = childA_tProf ε_s ε_t0 r 0 →
            0 < t →
            E (euc2ProdToEuc4 (u, 0)) =
              euc2ProdToEuc4 (childA_lam c_Lam r • euc4FstCLM (H_t t θ w0), euc4SndCLM (H_t t θ w0)) := by
          intro u r θ t hr hrp hθ hθn ht htp
          dsimp only [E, childA_entryMap, H_t]
          rw [r2b_09b_fst_euc2Prod, ← hr, hθn, inv_one, one_smul]
          have hpol : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn (euc2ProdToEuc4 (u, 0))) =
              s2bCollarOutPt (!isB) θ w0 t := by
            unfold childA_polarOut childA_prePolar
            simp only [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod]
            rw [← hr, ← hθ, ← ht]
            have h1t : 0 < 1 + t := by linarith
            have hn : ‖(1 + t) • θ‖ = 1 + t := by rw [norm_smul, Real.norm_of_nonneg h1t.le, hθn, mul_one]
            change s2bCollarOutPt (!isB) (‖(1 + t) • θ‖⁻¹ • ((1 + t) • θ)) w0 (‖(1 + t) • θ‖ - 1) = _
            rw [hn, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
          rw [hpol]
        have hE1_eq := hE_repr u₁ r₁ θ₁ t₁ rfl hr1p rfl hθ1_n rfl (by linarith [ht1_b.1, hp.hεs0])
        have hE2_eq := hE_repr u₂ r₂ θ₂ t₂ rfl hr2p rfl hθ2_n rfl (by linarith [ht2_b.1, hp.hεs0])
        have hF_eq : F_rho s₁ t₁ θ₁ w0 = F_rho s₂ t₂ θ₂ w0 := by
          dsimp only [F_rho]
          rw [← hE1_eq, ← hE2_eq, hEq]
        have huE_eq : s₁ • euc4FstCLM (H_t t₁ θ₁ w0) = s₂ • euc4FstCLM (H_t t₂ θ₂ w0) := by
          have := congrArg euc4FstCLM hEq
          rw [hE1_eq, hE2_eq, r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod] at this
          exact this
        -- Step A: Bound `‖θ₁ - θ₂‖ ≤ 8 * (s₂ - s₁) + 4 * C_t * (t₁ - t₂)`!
        have hs_abs : ∀ s' ∈ Set.Icc s₁ s₂, |s' - 1| < δ_tel := fun s' hs' => by
          rw [abs_lt]; constructor <;> linarith [hs1_b.1, hs2_b.2, hs'.1, hs'.2, hcLam_tel, hδtel0]
        have ht_abs : ∀ t' ∈ Set.Icc t₂ t₁, |t'| < δ_tel := fun t' ht' => by
          rw [abs_lt]; constructor <;> linarith [ht1_b.2, ht2_b.1, hp.hεs0, hε_tel, ht'.1, ht'.2, hδtel0]
        have hθ_sep : (3 / 4 : ℝ) * ‖θ₁ - θ₂‖ ≤ ‖euc4FstCLM (H_t t₁ θ₁ w0) - euc4FstCLM (H_t t₁ θ₂ w0)‖ := by
          let g : Euc 2 → Euc 2 := fun θ' => euc4FstCLM (H_t t₁ θ' w0) - ‖θ'‖⁻¹ • θ'
          have hg_mv : ‖g θ₁ - g θ₂‖ ≤ (1 / 4 : ℝ) * ‖θ₁ - θ₂‖ :=
            (convex_segment θ₁ θ₂).norm_image_sub_le_of_norm_fderiv_le
              (fun θ' hθ' => (hTel (hs_abs s₁ ⟨le_rfl, hs12⟩) (ht_abs t₁ ⟨ht21, le_rfl⟩)
                (hSeg_θ θ' hθ').1 (hSeg_θ θ' hθ').2 (by linarith)).2.2.2.2.2.2.2.2.2.2.1)
              (fun θ' hθ' => (hTel (hs_abs s₁ ⟨le_rfl, hs12⟩) (ht_abs t₁ ⟨ht21, le_rfl⟩)
                (hSeg_θ θ' hθ').1 (hSeg_θ θ' hθ').2 (by linarith)).2.2.2.2.2.2.2.2.2.2.2)
              (right_mem_segment ℝ θ₁ θ₂) (left_mem_segment ℝ θ₁ θ₂)
          have hg_eq : g θ₁ - g θ₂ = (euc4FstCLM (H_t t₁ θ₁ w0) - euc4FstCLM (H_t t₁ θ₂ w0)) - (θ₁ - θ₂) := by
            dsimp only [g]; rw [hθ1_n, hθ2_n, inv_one, one_smul, one_smul]; abel
          rw [hg_eq, norm_sub_rev] at hg_mv
          have htri := norm_sub_norm_le (θ₁ - θ₂) (euc4FstCLM (H_t t₁ θ₁ w0) - euc4FstCLM (H_t t₁ θ₂ w0))
          linarith only [htri, hg_mv]
        have hHt_t_diff : ‖euc4FstCLM (H_t t₁ θ₂ w0) - euc4FstCLM (H_t t₂ θ₂ w0)‖ ≤ C_t * (t₁ - t₂) := by
          have hmv := (convex_Icc t₂ t₁).norm_image_sub_le_of_norm_deriv_le
            (f := fun t' => euc4FstCLM (H_t t' θ₂ w0))
            (fun t' ht' => (hTel (hs_abs s₂ ⟨hs12, le_rfl⟩) (ht_abs t' ht')
              (by linarith [hθ2_n, hδtel0]) (by linarith [hθ2_n, hδtel0]) (by linarith)).2.2.2.2.2.2.1)
            (fun t' ht' => (hTel (hs_abs s₂ ⟨hs12, le_rfl⟩) (ht_abs t' ht')
              (by linarith [hθ2_n, hδtel0]) (by linarith [hθ2_n, hδtel0]) (by linarith)).2.2.2.2.2.2.2.1)
            ⟨le_rfl, ht21⟩ ⟨ht21, le_rfl⟩
          rwa [Real.norm_of_nonneg (sub_nonneg.mpr ht21)] at hmv
        have hHt2_norm : ‖euc4FstCLM (H_t t₂ θ₂ w0)‖ ≤ 2 := by
          have h1 := (r2b_09b_norm_fst_le _).trans_lt (hE_dom _ hz2).2.2.1
          rw [map_sub, r2b_09b_fst_euc2Prod] at h1
          have htri := norm_sub_norm_le (euc4FstCLM (H_t t₂ θ₂ w0)) θ₂
          have hEq_p : euc4FstCLM (H_t t₂ θ₂ w0) =
              euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) θ₂ w0 t₂)) := by
            dsimp only [H_t]; rw [hθ2_n, inv_one, one_smul]
          have h1' : ‖euc4FstCLM (H_t t₂ θ₂ w0) - θ₂‖ < η_c1 := by
            rw [hEq_p]
            simpa [r2b_09b_fst_euc2Prod, r2b_09b_snd_euc2Prod, θ₂, w0, t₂, r₂] using h1
          linarith only [htri, h1', hθ2_n, hηc1_16]
        have hθ_bound : ‖θ₁ - θ₂‖ ≤ 8 * (s₂ - s₁) + 4 * C_t * (t₁ - t₂) := by
          have halg : s₁ • (euc4FstCLM (H_t t₁ θ₁ w0) - euc4FstCLM (H_t t₁ θ₂ w0)) =
              (s₂ - s₁) • euc4FstCLM (H_t t₂ θ₂ w0) - s₁ • (euc4FstCLM (H_t t₁ θ₂ w0) - euc4FstCLM (H_t t₂ θ₂ w0)) := by
            rw [smul_sub, huE_eq]; module
          have hs1_ge : (1 / 2 : ℝ) ≤ s₁ := by linarith only [hs1_b.1, hcLam_half]
          have hs1_le : s₁ ≤ 1 := hs1_b.2
          have hlhs : (3 / 8 : ℝ) * ‖θ₁ - θ₂‖ ≤ ‖s₁ • (euc4FstCLM (H_t t₁ θ₁ w0) - euc4FstCLM (H_t t₁ θ₂ w0))‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith only [hs1_ge])]
            calc (3 / 8 : ℝ) * ‖θ₁ - θ₂‖ = (1 / 2 : ℝ) * ((3 / 4 : ℝ) * ‖θ₁ - θ₂‖) := by ring
              _ ≤ s₁ * ‖euc4FstCLM (H_t t₁ θ₁ w0) - euc4FstCLM (H_t t₁ θ₂ w0)‖ :=
                mul_le_mul hs1_ge hθ_sep (by positivity) (by linarith only [hs1_ge])
          have hrhs : ‖(s₂ - s₁) • euc4FstCLM (H_t t₂ θ₂ w0) -
              s₁ • (euc4FstCLM (H_t t₁ θ₂ w0) - euc4FstCLM (H_t t₂ θ₂ w0))‖ ≤
              2 * (s₂ - s₁) + C_t * (t₁ - t₂) := by
            have htri := norm_sub_le ((s₂ - s₁) • euc4FstCLM (H_t t₂ θ₂ w0))
              (s₁ • (euc4FstCLM (H_t t₁ θ₂ w0) - euc4FstCLM (H_t t₂ θ₂ w0)))
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs12),
              Real.norm_of_nonneg (by linarith only [hs1_ge])] at htri
            have ha : (s₂ - s₁) * ‖euc4FstCLM (H_t t₂ θ₂ w0)‖ ≤ (s₂ - s₁) * 2 :=
              mul_le_mul_of_nonneg_left hHt2_norm (sub_nonneg.mpr hs12)
            have hb : s₁ * ‖euc4FstCLM (H_t t₁ θ₂ w0) - euc4FstCLM (H_t t₂ θ₂ w0)‖ ≤ 1 * (C_t * (t₁ - t₂)) :=
              mul_le_mul hs1_le hHt_t_diff (norm_nonneg _) zero_le_one
            linarith only [htri, ha, hb]
          rw [halg] at hlhs
          have hCt_t : 0 ≤ C_t * (t₁ - t₂) := mul_nonneg (by linarith only [hCt1]) (sub_nonneg.mpr ht21)
          linarith only [hlhs, hrhs, hs12, hCt_t]
        -- Step B: 3-term `ρ_v` telescoping!
        -- Term 1 (`s₁ ≤ s₂`): `m_s * (s₂ - s₁) ≤ F_rho s₁ t₁ θ₁ w0 - F_rho s₂ t₁ θ₁ w0`.
        have hTerm1 : m_s * (s₂ - s₁) ≤ F_rho s₁ t₁ θ₁ w0 - F_rho s₂ t₁ θ₁ w0 := by
          let gs : ℝ → ℝ := fun s' => F_rho s' t₁ θ₁ w0 + m_s * s'
          have hgs_anti : AntitoneOn gs (Set.Icc s₁ s₂) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂)
              (fun s' hs' => (((hTel (θ := θ₁) (w := w0) (hs_abs s' hs') (ht_abs t₁ ⟨ht21, le_rfl⟩)
                (by linarith only [hθ1_n, hδtel0]) (by linarith only [hθ1_n, hδtel0]) (by linarith only [hw0_lt])).2.2.1).add
                ((differentiable_const m_s).mul differentiable_id s')).continuousAt.continuousWithinAt)
              (fun s' hs' => (((hTel (θ := θ₁) (w := w0) (hs_abs s' (interior_subset hs')) (ht_abs t₁ ⟨ht21, le_rfl⟩)
                (by linarith only [hθ1_n, hδtel0]) (by linarith only [hθ1_n, hδtel0]) (by linarith only [hw0_lt])).2.2.1).add
                ((differentiable_const m_s).mul differentiable_id s')).differentiableWithinAt)
              fun s' hs' => ?_
            have hT := hTel (θ := θ₁) (w := w0) (hs_abs s' (interior_subset hs')) (ht_abs t₁ ⟨ht21, le_rfl⟩)
              (by linarith only [hθ1_n, hδtel0]) (by linarith only [hθ1_n, hδtel0]) (by linarith only [hw0_lt])
            have hd : HasDerivAt gs (deriv (fun u => F_rho u t₁ θ₁ w0) s' + m_s) s' :=
              hT.2.2.1.hasDerivAt.add (by simpa using (hasDerivAt_id s').const_mul m_s)
            rw [hd.deriv]; linarith only [hT.2.2.2.1]
          have := hgs_anti ⟨le_rfl, hs12⟩ ⟨hs12, le_rfl⟩ hs12
          dsimp only [gs] at this; linarith only [this]
        -- Term 2 (`t₂ ≤ t₁`): `t₁ - t₂ ≤ F_rho s₂ t₁ θ₁ w0 - F_rho s₂ t₂ θ₁ w0`.
        have hTerm2 : t₁ - t₂ ≤ F_rho s₂ t₁ θ₁ w0 - F_rho s₂ t₂ θ₁ w0 := by
          let gt : ℝ → ℝ := fun t' => F_rho s₂ t' θ₁ w0 - t'
          have hgt_mono : MonotoneOn gt (Set.Icc t₂ t₁) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc t₂ t₁)
              (fun t' ht' => (((hTel (θ := θ₁) (w := w0) (hs_abs s₂ ⟨hs12, le_rfl⟩) (ht_abs t' ht')
                (by linarith only [hθ1_n, hδtel0]) (by linarith only [hθ1_n, hδtel0]) (by linarith only [hw0_lt])).2.2.2.2.1).sub
                (differentiable_id t')).continuousAt.continuousWithinAt)
              (fun t' ht' => (((hTel (θ := θ₁) (w := w0) (hs_abs s₂ ⟨hs12, le_rfl⟩) (ht_abs t' (interior_subset ht'))
                (by linarith only [hθ1_n, hδtel0]) (by linarith only [hθ1_n, hδtel0]) (by linarith only [hw0_lt])).2.2.2.2.1).sub
                (differentiable_id t')).differentiableWithinAt)
              fun t' ht' => ?_
            have hT := hTel (θ := θ₁) (w := w0) (hs_abs s₂ ⟨hs12, le_rfl⟩) (ht_abs t' (interior_subset ht'))
              (by linarith only [hθ1_n, hδtel0]) (by linarith only [hθ1_n, hδtel0]) (by linarith only [hw0_lt])
            have hd : HasDerivAt gt (deriv (fun u => F_rho s₂ u θ₁ w0) t' - 1) t' :=
              hT.2.2.2.2.1.hasDerivAt.sub (hasDerivAt_id t')
            rw [hd.deriv]; linarith only [hT.2.2.2.2.2.1]
          have := hgt_mono ⟨le_rfl, ht21⟩ ⟨ht21, le_rfl⟩ ht21
          dsimp only [gt] at this; linarith only [this]
        -- Term 3 (`θ₁ → θ₂`): `|F_rho s₂ t₂ θ₁ w0 - F_rho s₂ t₂ θ₂ w0| ≤ ε_θ * ‖θ₁ - θ₂‖`.
        have hTerm3 : |F_rho s₂ t₂ θ₁ w0 - F_rho s₂ t₂ θ₂ w0| ≤
            min (m_s / 64) (1 / (64 * C_t)) * ‖θ₁ - θ₂‖ := by
          have hmv := (convex_segment θ₁ θ₂).norm_image_sub_le_of_norm_fderiv_le
            (f := fun θ' => F_rho s₂ t₂ θ' w0)
            (fun θ' hθ' => (hTel (hs_abs s₂ ⟨hs12, le_rfl⟩) (ht_abs t₂ ⟨le_rfl, ht21⟩)
              (hSeg_θ θ' hθ').1 (hSeg_θ θ' hθ').2 (by linarith)).2.2.2.2.2.2.2.2.1)
            (fun θ' hθ' => (hTel (hs_abs s₂ ⟨hs12, le_rfl⟩) (ht_abs t₂ ⟨le_rfl, ht21⟩)
              (hSeg_θ θ' hθ').1 (hSeg_θ θ' hθ').2 (by linarith)).2.2.2.2.2.2.2.2.2.1)
            (right_mem_segment ℝ θ₁ θ₂) (left_mem_segment ℝ θ₁ θ₂)
          simpa [Real.norm_eq_abs] using hmv
        have hT3_le : |F_rho s₂ t₂ θ₁ w0 - F_rho s₂ t₂ θ₂ w0| ≤
            (m_s / 8) * (s₂ - s₁) + (1 / 16) * (t₁ - t₂) := by
          have h1 : min (m_s / 64) (1 / (64 * C_t)) * (8 * (s₂ - s₁)) ≤ (m_s / 8) * (s₂ - s₁) := by
            have := mul_le_mul_of_nonneg_right (min_le_left (m_s / 64) (1 / (64 * C_t))) (show 0 ≤ 8 * (s₂ - s₁) by linarith only [hs12])
            linarith only [this]
          have h2 : min (m_s / 64) (1 / (64 * C_t)) * (4 * C_t * (t₁ - t₂)) ≤ (1 / 16) * (t₁ - t₂) := by
            have h4nn : 0 ≤ 4 * C_t * (t₁ - t₂) := mul_nonneg (by linarith only [hCt1]) (sub_nonneg.mpr ht21)
            have := mul_le_mul_of_nonneg_right (min_le_right (m_s / 64) (1 / (64 * C_t))) h4nn
            have hsimp : 1 / (64 * C_t) * (4 * C_t * (t₁ - t₂)) = (1 / 16) * (t₁ - t₂) := by
              field_simp [(by linarith only [hCt1] : C_t ≠ 0)]; ring
            linarith only [this, hsimp]
          have hmin_nn : 0 ≤ min (m_s / 64) (1 / (64 * C_t)) := le_min (by positivity) (by positivity)
          have h3 := mul_le_mul_of_nonneg_left hθ_bound hmin_nn
          linarith only [hTerm3, h3, h1, h2]
        -- Combine all three terms to get `s₁ = s₂`, `t₁ = t₂`, `θ₁ = θ₂`, hence `r₁ = r₂` and `u₁ = u₂`!
        have hTel_sum : (F_rho s₁ t₁ θ₁ w0 - F_rho s₂ t₁ θ₁ w0) + (F_rho s₂ t₁ θ₁ w0 - F_rho s₂ t₂ θ₁ w0) +
            (F_rho s₂ t₂ θ₁ w0 - F_rho s₂ t₂ θ₂ w0) = 0 := by linarith only [hF_eq]
        have hComb : (7 / 8 : ℝ) * m_s * (s₂ - s₁) + (15 / 16 : ℝ) * (t₁ - t₂) ≤ 0 :=
          by linarith only [hTerm1, hTerm2, (abs_le.mp hT3_le).1, hTel_sum]
        have hS_nn : 0 ≤ (7 / 8 : ℝ) * m_s * (s₂ - s₁) :=
          mul_nonneg (by linarith only [hms0]) (sub_nonneg.mpr hs12)
        have hT_nn : 0 ≤ (15 / 16 : ℝ) * (t₁ - t₂) := by linarith only [ht21]
        have hs_eq : s₁ = s₂ := by
          have hS0 : (7 / 8 : ℝ) * m_s * (s₂ - s₁) = 0 := by linarith only [hComb, hS_nn, hT_nn]
          have hsub0 : s₂ - s₁ = 0 := (mul_eq_zero.mp hS0).resolve_left (by linarith only [hms0])
          linarith only [hsub0]
        have ht_eq : t₁ = t₂ := by linarith only [hComb, hS_nn, ht21]
        have hθ_eq : θ₁ = θ₂ := by
          have h0 : ‖θ₁ - θ₂‖ ≤ 0 := by rw [hs_eq, ht_eq] at hθ_bound; linarith
          exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
        have hr_eq : r₁ = r₂ := by
          by_contra hne
          have hlt : r₁ < r₂ := lt_of_le_of_ne h12 hne
          by_cases h61 : r₁ < 61 / 64
          · -- `childA_lam` is strictly increasing on `[59/64, min r₂ (61/64)]`!
            set r_mid := min r₂ (61 / 64)
            have hr1_mid : r₁ < r_mid := lt_min hlt h61
            have hmono_lam : StrictMonoOn (childA_lam c_Lam) (Set.Icc r₁ r_mid) :=
              strictMonoOn_of_deriv_pos (convex_Icc _ _)
                (contDiff_childA_lam c_Lam).continuous.continuousOn
                fun r hr => deriv_childA_lam_pos hcLam0
                  ((interior_Icc (a := r₁) (b := r_mid) ▸ hr).2.trans_le (min_le_right _ _))
            have hlt_s : childA_lam c_Lam r₁ < childA_lam c_Lam r_mid :=
              hmono_lam ⟨le_rfl, hr1_mid.le⟩ ⟨hr1_mid.le, le_rfl⟩ hr1_mid
            have hle_s : childA_lam c_Lam r_mid ≤ childA_lam c_Lam r₂ :=
              (monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
                fun r => deriv_childA_lam_nonneg hcLam0 r) (min_le_left _ _)
            linarith
          · -- `61/64 ≤ r₁ < r₂ ≤ 1`, so `childA_tProf · 0` is strictly decreasing on `[r₁, r₂]`!
            push Not at h61
            have hanti_t : StrictAntiOn (fun r => childA_tProf ε_s ε_t0 r 0) (Set.Icc r₁ r₂) :=
              strictAntiOn_of_deriv_neg (convex_Icc _ _)
                (((contDiff_childA_tProf ε_s ε_t0).comp (contDiff_id.prodMk contDiff_const)).continuous.continuousOn)
                fun r hr => deriv_childA_tProf_r_neg hp.hεt0_pos
                  (lt_of_lt_of_le (by linarith : (15 / 16 : ℝ) < r₁)
                    (interior_Icc (a := r₁) (b := r₂) ▸ hr).1.le)
                  ((interior_Icc (a := r₁) (b := r₂) ▸ hr).2.le.trans h2b) 0
            have hlt_t := hanti_t ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
            linarith
        have hneg_eq : -(r₁⁻¹ • u₁) = -(r₂⁻¹ • u₂) := r2b_09b_rotAngle2D_inj φ hθ_eq
        have hunit_eq : r₁⁻¹ • u₁ = r₂⁻¹ • u₂ := neg_inj.mp hneg_eq
        rw [hr_eq] at hunit_eq
        exact smul_right_injective (Euc 2) (inv_ne_zero hr2p.ne') hunit_eq
      intro u₁ u₂ h1a h1b h2a h2b hEq
      rcases le_total ‖u₁‖ ‖u₂‖ with hle | hle
      · exact hOrdered u₁ u₂ h1a hle h2b hEq
      · exact (hOrdered u₂ u₁ h2a hle h1b hEq.symm).symm
    -- Part C: Combine `[29/32, 15/16]` and `[59/64, 1]` using norm separation between `[29/32, 59/64]` and `[15/16, 1]`!
    intro u₁ hu₁ u₂ hu₂ hEq
    have hNormSep : ∀ a b : Euc 2,
        29 / 32 ≤ ‖a‖ → ‖a‖ < 59 / 64 → 15 / 16 < ‖b‖ → ‖b‖ ≤ 1 →
        Q (euc2ProdToEuc4 (a, 0)) = Q (euc2ProdToEuc4 (b, 0)) → False := by
      intro a b ha0 ha1 hb0 hb1 hQeq
      have hza : euc2ProdToEuc4 (a, 0) ∈ K_ent :=
        ⟨by rw [r2b_09b_fst_euc2Prod]; exact ha0, by rw [r2b_09b_fst_euc2Prod]; linarith,
         by rw [r2b_09b_snd_euc2Prod, norm_zero]; norm_num⟩
      have hzb : euc2ProdToEuc4 (b, 0) ∈ K_ent :=
        ⟨by rw [r2b_09b_fst_euc2Prod]; linarith, by rw [r2b_09b_fst_euc2Prod]; exact hb1,
         by rw [r2b_09b_snd_euc2Prod, norm_zero]; norm_num⟩
      have hda : ‖euc4FstCLM (Q (euc2ProdToEuc4 (a, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (a, 0)))‖ < η_c1 := by
        rw [← map_sub]; exact (r2b_09b_norm_fst_le _).trans_lt (hQ_sub_P0 _ hza)
      have hdb : ‖euc4FstCLM (Q (euc2ProdToEuc4 (b, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (b, 0)))‖ < η_c1 := by
        rw [← map_sub]; exact (r2b_09b_norm_fst_le _).trans_lt (hQ_sub_P0 _ hzb)
      have hna : ‖euc4FstCLM (P0 (euc2ProdToEuc4 (a, 0)))‖ = childA_lam c_Lam ‖a‖ := by
        dsimp only [P0, r2b_09b_prodEntryMap]; rw [r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod, norm_smul]
        have hap : 0 < ‖a‖ := by linarith
        rw [Real.norm_of_nonneg (by linarith [(childA_lam_bounds hcLam0 ha0 (by linarith)).1]),
          norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hap,
          inv_mul_cancel₀ hap.ne', mul_one]
      have hnb : ‖euc4FstCLM (P0 (euc2ProdToEuc4 (b, 0)))‖ = childA_lam c_Lam ‖b‖ := by
        dsimp only [P0, r2b_09b_prodEntryMap]; rw [r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod, norm_smul]
        have hbp : 0 < ‖b‖ := by linarith
        rw [Real.norm_of_nonneg (by linarith [(childA_lam_bounds hcLam0 (by linarith) hb1).1]),
          norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hbp,
          inv_mul_cancel₀ hbp.ne', mul_one]
      have hlam_a : childA_lam c_Lam ‖a‖ ≤ 1 - (2 / 64 : ℝ) * c_Lam := by
        rw [childA_lam_linear (c_Lam := c_Lam) ha1.le]; nlinarith only [ha1, hcLam0]
      have hlam_b : 1 - (1 / 64 : ℝ) * c_Lam ≤ childA_lam c_Lam ‖b‖ := by
        have hm : Monotone (childA_lam c_Lam) :=
          monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
            fun r => deriv_childA_lam_nonneg hcLam0 r
        have h1 := hm hb0.le
        have h2 : childA_lam c_Lam (15 / 16) ≥ 1 - (1 / 64 : ℝ) * c_Lam := by
          unfold childA_lam childA_fRamp
          have hst1' := Real.smoothTransition.le_one (32 * (61 / 64 - (15 / 16 : ℝ)))
          nlinarith only [hst1', hcLam0]
        linarith only [h1, h2]
      have hta := norm_sub_norm_le (euc4FstCLM (Q (euc2ProdToEuc4 (a, 0)))) (euc4FstCLM (P0 (euc2ProdToEuc4 (a, 0))))
      have htb := norm_sub_norm_le (euc4FstCLM (P0 (euc2ProdToEuc4 (b, 0)))) (euc4FstCLM (Q (euc2ProdToEuc4 (b, 0))))
      rw [norm_sub_rev] at htb
      rw [hQeq] at hta hda
      linarith only [hta, htb, hda, hdb, hna, hnb, hlam_a, hlam_b, hηc1_256, hcLam0]
    by_cases h1 : ‖u₁‖ ≤ 15 / 16
    · by_cases h2 : ‖u₂‖ ≤ 15 / 16
      · exact hInj_inner u₁ u₂ hu₁.1 h1 hu₂.1 h2 hEq
      · push Not at h2
        by_cases h1_59 : 59 / 64 ≤ ‖u₁‖
        · exact hInj_outer u₁ u₂ h1_59 hu₁.2 (by linarith) hu₂.2 hEq
        · exact (hNormSep u₁ u₂ hu₁.1 (lt_of_not_ge h1_59) h2 hu₂.2 hEq).elim
    · push Not at h1
      by_cases h2_59 : 59 / 64 ≤ ‖u₂‖
      · exact hInj_outer u₁ u₂ (by linarith) hu₁.2 h2_59 hu₂.2 hEq
      · exact (hNormSep u₂ u₁ hu₂.1 (lt_of_not_ge h2_59) h1 hu₁.2 hEq.symm).elim
  · -- (6b) Strict radial norm separation `childA_lam c_Lam (29/32) < ‖fst (Q (u, 0))‖` for `29/32 < ‖u‖ ≤ 1`.
    intro u hu0 hu1
    by_cases h117 : ‖u‖ ≤ 117 / 128
    · have hQu : Q (euc2ProdToEuc4 (u, 0)) = P0 (euc2ProdToEuc4 (u, 0)) :=
        r2b_09b_straightEntryMap_eq_prod tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (by rw [r2b_09b_fst_euc2Prod]; exact h117)
      rw [hQu]
      dsimp only [P0, r2b_09b_prodEntryMap]
      rw [r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod, norm_smul]
      have hup : 0 < ‖u‖ := by linarith
      rw [Real.norm_of_nonneg (by linarith only [(childA_lam_bounds hcLam0 hu0.le hu1).1, hcLam_half]),
        norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hup,
        inv_mul_cancel₀ hup.ne', mul_one, childA_lam_linear (c_Lam := c_Lam) (by norm_num),
        childA_lam_linear (c_Lam := c_Lam) (by linarith only [h117])]
      nlinarith only [hu0, hcLam0]
    · push Not at h117
      have hzu : euc2ProdToEuc4 (u, 0) ∈ K_ent :=
        ⟨by rw [r2b_09b_fst_euc2Prod]; exact hu0.le, by rw [r2b_09b_fst_euc2Prod]; exact hu1,
         by rw [r2b_09b_snd_euc2Prod, norm_zero]; norm_num⟩
      have hd : ‖euc4FstCLM (Q (euc2ProdToEuc4 (u, 0))) - euc4FstCLM (P0 (euc2ProdToEuc4 (u, 0)))‖ < η_c1 := by
        rw [← map_sub]; exact (r2b_09b_norm_fst_le _).trans_lt (hQ_sub_P0 _ hzu)
      have hn : ‖euc4FstCLM (P0 (euc2ProdToEuc4 (u, 0)))‖ = childA_lam c_Lam ‖u‖ := by
        dsimp only [P0, r2b_09b_prodEntryMap]; rw [r2b_09b_fst_euc2Prod, r2b_09b_fst_euc2Prod, norm_smul]
        have hup : 0 < ‖u‖ := by linarith
        rw [Real.norm_of_nonneg (by linarith [(childA_lam_bounds hcLam0 hu0.le hu1).1]),
          norm_rotAngle2D, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hup,
          inv_mul_cancel₀ hup.ne', mul_one]
      have hm : Monotone (childA_lam c_Lam) :=
        monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
          fun r => deriv_childA_lam_nonneg hcLam0 r
      have hge : childA_lam c_Lam (117 / 128) ≤ childA_lam c_Lam ‖u‖ := hm h117.le
      have h117_eq : childA_lam c_Lam (117 / 128) = childA_lam c_Lam (29 / 32) + c_Lam / 128 := by
        rw [childA_lam_linear (c_Lam := c_Lam) (by norm_num), childA_lam_linear (c_Lam := c_Lam) (by norm_num)]; ring
      have htri := norm_sub_norm_le (euc4FstCLM (P0 (euc2ProdToEuc4 (u, 0)))) (euc4FstCLM (Q (euc2ProdToEuc4 (u, 0))))
      rw [norm_sub_rev] at htri
      linarith only [htri, hd, hn, hge, h117_eq, hηc1_256, hcLam0]

end CoreInjectivityAndMaster

#print axioms Poincare4DModern.Core.r2b_09b_fiberMap_bijective_fderiv
#print axioms Poincare4DModern.Core.r2b_09b_exists_straightened_entry

end Poincare4DModern.Core
