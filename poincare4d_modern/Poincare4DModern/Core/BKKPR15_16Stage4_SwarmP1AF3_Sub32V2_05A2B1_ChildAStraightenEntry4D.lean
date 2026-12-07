import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A2A_ChildAH2DAndCCurve4D

/-!
# Frontier #3 `Sub2.5` `ChildA` — Module 05A2B1: Entry Straightening Immersion & Global 2D Core Injectivity
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_05A2B1_ChildAStraightenEntry4D`)

Builds directly on `05A1` (`childA_exists_collar_entry_free_cLam`) and `05A2A`:

1. **Section 1 — Fiber Offset Decomposition (`childA_wInOff`, `childA_fiberMap`) & Smooth Cutoff Bounds**:
   - Factors `childA_wIn τ s ε_t1 sgn y = (8 * τ, 8 * s) + childA_wInOff ε_t1 sgn y` with
     `childA_wInOff ε_t1 sgn 0 = 0`, global `ContDiff ℝ ∞`, norm `< 1`, and bijective 2D `fderiv`
     for all `‖y‖ ≤ 1`.
   - Composes with `childA_A_par` into `childA_fiberMap sgn_y sgn ρ_y ε_t1` matching `A_par ∘ P₀`
     identically on `[27/32, 233/256]`.
2. **Section 2 — Straightened Entry Immersion (`childA_straightEntryMap`) & `ε_t1`-Independent `fderiv` Bijectivity**:
   - Smoothly blends `childA_entryMap` (on `[235/256, 1]`) to the exact product map
     `childA_prodEntryMap` (on `[29/32, 233/256]`) via `childA_betaStr`.
   - Proves bijective 4D `fderiv` at every `z ∈ K_ent` by pushing `dy` through `dw := fderiv childA_wIn y dy`,
     canceling `fderiv childA_wIn` identically (ZERO `ε_t1` dependence!).
3. **Section 3 — Global 2D Core Injectivity on `{29/32 ≤ ‖u‖ ≤ 1}` & Master Theorem (`childA_exists_straightened_entry`)**:
   - Proves exact 2D Euclidean Pythagoras separation on `[29/32, 15/16]` AND `ρ_v` radial-derivative
     telescoping injectivity on `[235/256, 1]` (with strict norm separation between `[29/32, 235/256]`
     and `[15/16, 1]`), yielding global 2D core injectivity on ALL of `{29/32 ≤ ‖u‖ ≤ 1}` AND
     strict separation `childA_lam c_Lam (29/32) < ‖fst (Q (u, 0))‖` for `29/32 < ‖u‖ ≤ 1`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Fiber Offset Decomposition & Elementary Helpers -/

section ChildAFiberAndHelpers

private lemma childA_05a2b1_fst_euc2Prod (a b : Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma childA_05a2b1_snd_euc2Prod (a b : Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma childA_05a2b1_norm_sq_euc4 (z : Euc4) :
    ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma childA_05a2b1_norm_le_fst_add_snd (z : Euc4) :
    ‖z‖ ≤ ‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ := by
  have hsq := childA_05a2b1_norm_sq_euc4 z
  nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]

private lemma childA_05a2b1_norm_fst_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have hsq := childA_05a2b1_norm_sq_euc4 z
  nlinarith [norm_nonneg z, norm_nonneg (euc4FstCLM z), sq_nonneg ‖euc4SndCLM z‖]

private lemma childA_05a2b1_norm_snd_le (z : Euc4) : ‖euc4SndCLM z‖ ≤ ‖z‖ := by
  have hsq := childA_05a2b1_norm_sq_euc4 z
  nlinarith [norm_nonneg z, norm_nonneg (euc4SndCLM z), sq_nonneg ‖euc4FstCLM z‖]

private lemma childA_05a2b1_norm_euc2Prod_ge (a b : Euc 2) :
    (1 / 2 : ℝ) * (‖a‖ + ‖b‖) ≤ ‖euc2ProdToEuc4 (a, b)‖ := by
  have hsq := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4 (a, b))
  rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod] at hsq
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]

private lemma childA_05a2b1_contDiffAt_norm_euc2 {x : Euc 2} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x := by
  have hEq : (fun u : Euc 2 => ‖u‖) = fun u => Real.sqrt (‖u‖ ^ 2) :=
    funext fun u => (Real.sqrt_sq (norm_nonneg u)).symm
  rw [hEq]
  exact (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp x
    s2b_contDiff_norm_sq_euc2'.contDiffAt

private lemma childA_05a2b1_hasFDerivAt_norm_euc2 {x : Euc 2} (hx : x ≠ 0) :
    HasFDerivAt (fun u : Euc 2 => ‖u‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun u : Euc 2 => ‖u‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (fun u : Euc 2 => inner ℝ u u) (innerSL ℝ x + innerSL ℝ x) x := by
      have hid := hasFDerivAt_id (𝕜 := ℝ) x
      have h : HasFDerivAt (fun u : Euc 2 => inner ℝ u u)
          (fderivInnerCLM ℝ (x, x) ∘L ((ContinuousLinearMap.id ℝ (Euc 2)).prod (ContinuousLinearMap.id ℝ (Euc 2)))) x :=
        hid.inner ℝ hid
      have hEqL : fderivInnerCLM ℝ (x, x) ∘L ((ContinuousLinearMap.id ℝ (Euc 2)).prod (ContinuousLinearMap.id ℝ (Euc 2))) =
          innerSL ℝ x + innerSL ℝ x := by
        ext v
        change fderivInnerCLM ℝ (x, x) (v, v) = inner ℝ x v + inner ℝ x v
        rw [fderivInnerCLM_apply, real_inner_comm v x]
      rwa [hEqL] at h
    have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => inner ℝ u u := by
      funext u; rw [real_inner_self_eq_norm_sq]
    rw [hEq]
    have h2L : innerSL ℝ x + innerSL ℝ x = (2 : ℝ) • innerSL ℝ x := by
      ext v; simp [two_smul]
    rwa [h2L] at h1
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (pow_ne_zero 2 hr_pos.ne')
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have hEq : Real.sqrt ∘ (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => ‖u‖ := by
    funext u; exact Real.sqrt_sq (norm_nonneg u)
  rw [hEq, Real.sqrt_sq hr_pos.le] at hcomp
  convert hcomp using 1
  ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; field_simp [hr_pos.ne']

private lemma childA_05a2b1_rotAngle2D_const_contDiff (α : ℝ) :
    ContDiff ℝ ∞ (fun u : Euc 2 => rotAngle2D α u) := by
  have hEq : (fun u : Euc 2 => rotAngle2D α u) = fun u =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos α * u 0 - Real.sin α * u 1
        | ⟨1, _⟩ => Real.sin α * u 0 + Real.cos α * u 1) := by
    funext u; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma childA_05a2b1_rotAngle2D_smul (α c : ℝ) (u : Euc 2) :
    rotAngle2D α (c • u) = c • rotAngle2D α u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma childA_05a2b1_rotAngle2D_add (α β : ℝ) (u : Euc 2) :
    rotAngle2D α (rotAngle2D β u) = rotAngle2D (α + β) u := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma childA_05a2b1_rotAngle2D_neg (α : ℝ) (u : Euc 2) :
    rotAngle2D α (-u) = -rotAngle2D α u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma childA_05a2b1_rotAngle2D_zero (u : Euc 2) : rotAngle2D 0 u = u := by
  ext i; fin_cases i <;> simp [rotAngle2D]

private lemma childA_05a2b1_hasDerivAt_rotAngle2D_at (u : Euc 2) (α : ℝ) :
    HasDerivAt (fun s : ℝ => rotAngle2D s u)
      (WithLp.toLp 2 ![-(rotAngle2D α u) 1, (rotAngle2D α u) 0]) α := by
  have h0 : HasDerivAt (fun s : ℝ => Real.cos s * u 0 - Real.sin s * u 1)
      (-(rotAngle2D α u) 1) α := by
    have ha := (Real.hasDerivAt_cos α).mul_const (u 0)
    have hb := (Real.hasDerivAt_sin α).mul_const (u 1)
    convert ha.sub hb using 1; simp [rotAngle2D]; ring
  have h1 : HasDerivAt (fun s : ℝ => Real.sin s * u 0 + Real.cos s * u 1)
      ((rotAngle2D α u) 0) α := by
    have ha := (Real.hasDerivAt_sin α).mul_const (u 0)
    have hb := (Real.hasDerivAt_cos α).mul_const (u 1)
    convert ha.add hb using 1; simp [rotAngle2D]; ring
  have hpi : HasDerivAt (fun s : ℝ => (fun i : Fin 2 => match i with
      | ⟨0, _⟩ => Real.cos s * u 0 - Real.sin s * u 1
      | ⟨1, _⟩ => Real.sin s * u 0 + Real.cos s * u 1))
      (fun i : Fin 2 => match i with
        | ⟨0, _⟩ => -(rotAngle2D α u) 1
        | ⟨1, _⟩ => (rotAngle2D α u) 0) α := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
  have hEq : (fun s : ℝ => rotAngle2D s u) =
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2) ∘
        fun s : ℝ => (fun i : Fin 2 => match i with
          | ⟨0, _⟩ => Real.cos s * u 0 - Real.sin s * u 1
          | ⟨1, _⟩ => Real.sin s * u 0 + Real.cos s * u 1) := by
    funext s; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  have hcomp := (((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] Euc 2).hasFDerivAt).comp_hasDerivAt α hpi
  convert hcomp using 1
  ext i; fin_cases i <;> simp

private lemma childA_05a2b1_smoothTransition_deriv_bound :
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

/-- Zero-centered fiber offset `w_in(y) - (8 τ, 8 s)`. -/
def childA_wInOff (ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![
    8 * ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * y 1) else -Real.sin ((1 / 8 : ℝ) * y 1)),
    8 * ((1 / 8 : ℝ) * y 0 - (1 / 2 : ℝ) * Real.sin ((1 / 8 : ℝ) * y 0))]

lemma childA_wInOff_zero (ε_t1 : ℝ) (sgn : Bool) :
    childA_wInOff ε_t1 sgn 0 = 0 := by
  unfold childA_wInOff
  cases sgn <;> ext i <;> fin_cases i <;> simp

lemma childA_wIn_eq_add_wInOff (τ s ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) :
    childA_wIn τ s ε_t1 sgn y = WithLp.toLp 2 ![8 * τ, 8 * s] + childA_wInOff ε_t1 sgn y := by
  ext i; fin_cases i
  · change childA_wIn τ s ε_t1 sgn y 0 = (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2) 0 + childA_wInOff ε_t1 sgn y 0
    rw [childA_wIn_apply0]; unfold childA_wInOff
    simp only [Matrix.cons_val_zero]; ring
  · change childA_wIn τ s ε_t1 sgn y 1 = (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2) 1 + childA_wInOff ε_t1 sgn y 1
    rw [childA_wIn_apply1]; unfold childA_wInOff
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring

lemma childA_wInOff_eq_wIn_zero (ε_t1 : ℝ) (sgn : Bool) (y : Euc 2) :
    childA_wInOff ε_t1 sgn y = childA_wIn 0 0 ε_t1 sgn y := by
  rw [childA_wIn_eq_add_wInOff 0 0 ε_t1 sgn y]
  have h0 : (WithLp.toLp 2 ![8 * (0 : ℝ), 8 * (0 : ℝ)] : Euc 2) = 0 := by
    ext i; fin_cases i <;> simp
  rw [h0, zero_add]

lemma childA_wInOff_norm_lt_one {ε_t1 : ℝ} (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024)
    (sgn : Bool) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    ‖childA_wInOff ε_t1 sgn y‖ < 1 := by
  rw [childA_wInOff_eq_wIn_zero]
  exact (childA_wIn_norm_lt_13_16 (by simp) (by simp) hε1 hε1_le sgn hy).trans (by norm_num)

/-- Scaled normal-fiber map in `M_opp` coordinates matching `A_par ∘ childA_wInOff`. -/
def childA_fiberMap (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) (y : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![
    ρ_y * (childA_wInOff ε_t1 sgn y) 0,
    (if sgn_y then -ρ_y else ρ_y) * (childA_wInOff ε_t1 sgn y) 1]

lemma childA_fiberMap_zero (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) :
    childA_fiberMap sgn_y sgn ρ_y ε_t1 0 = 0 := by
  unfold childA_fiberMap
  rw [childA_wInOff_zero]
  ext i; fin_cases i <;> simp

lemma childA_A_par_snd_wIn (sgn_y sgn : Bool) (o_y ρ_y τ s ε_t1 : ℝ) (u y : Euc 2) :
    euc4SndCLM (childA_A_par sgn_y o_y ρ_y (euc2ProdToEuc4 (u, childA_wIn τ s ε_t1 sgn y))) =
      WithLp.toLp 2 ![ρ_y * (8 * τ), o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)] +
        childA_fiberMap sgn_y sgn ρ_y ε_t1 y := by
  unfold childA_A_par childA_fiberMap
  rw [childA_05a2b1_snd_euc2Prod, childA_05a2b1_snd_euc2Prod]
  have hadd := childA_wIn_eq_add_wInOff τ s ε_t1 sgn y
  ext i; fin_cases i
  · change ρ_y * (childA_wIn τ s ε_t1 sgn y) 0 = ρ_y * (8 * τ) + ρ_y * (childA_wInOff ε_t1 sgn y) 0
    rw [hadd]; simp only [PiLp.add_apply, Matrix.cons_val_zero]; ring
  · change o_y + (if sgn_y then -ρ_y else ρ_y) * (childA_wIn τ s ε_t1 sgn y) 1 =
      (o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)) +
        (if sgn_y then -ρ_y else ρ_y) * (childA_wInOff ε_t1 sgn y) 1
    rw [hadd]; simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; ring

private def childA_scaleDiagCLM (sgn_y : Bool) (ρ_y : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![ρ_y * w 0, (if sgn_y then -ρ_y else ρ_y) * w 1]
      map_add' := fun a b => by cases sgn_y <;> ext i <;> fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by cases sgn_y <;> ext i <;> fin_cases i <;> simp <;> ring }

lemma childA_fiberMap_eq_comp (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) :
    childA_fiberMap sgn_y sgn ρ_y ε_t1 =
      childA_scaleDiagCLM sgn_y ρ_y ∘ childA_wIn 0 0 ε_t1 sgn := by
  funext y
  unfold childA_fiberMap
  rw [childA_wInOff_eq_wIn_zero]
  rfl

lemma contDiff_childA_fiberMap (sgn_y sgn : Bool) (ρ_y ε_t1 : ℝ) :
    ContDiff ℝ ∞ (childA_fiberMap sgn_y sgn ρ_y ε_t1) := by
  rw [childA_fiberMap_eq_comp]
  exact (childA_scaleDiagCLM sgn_y ρ_y).contDiff.comp (contDiff_childA_wIn 0 0 ε_t1 sgn)

lemma childA_fiberMap_norm_lt {sgn_y sgn : Bool} {ρ_y ε_t1 : ℝ}
    (hρ0 : 0 < ρ_y) (hε1 : 0 < ε_t1) (hε1_le : ε_t1 ≤ 1 / 1024) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    ‖childA_fiberMap sgn_y sgn ρ_y ε_t1 y‖ < ρ_y := by
  have hsq : ‖childA_fiberMap sgn_y sgn ρ_y ε_t1 y‖ ^ 2 = ρ_y ^ 2 * ‖childA_wInOff ε_t1 sgn y‖ ^ 2 := by
    unfold childA_fiberMap
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    cases sgn_y <;> simp [Real.norm_eq_abs, mul_pow, sq_abs] <;> ring
  have hw := childA_wInOff_norm_lt_one hε1 hε1_le sgn hy
  have hw2 : ‖childA_wInOff ε_t1 sgn y‖ ^ 2 < 1 := by nlinarith [norm_nonneg (childA_wInOff ε_t1 sgn y)]
  have hlt : ρ_y ^ 2 * ‖childA_wInOff ε_t1 sgn y‖ ^ 2 < ρ_y ^ 2 := by nlinarith [pow_pos hρ0 2]
  nlinarith [hsq, hlt, norm_nonneg (childA_fiberMap sgn_y sgn ρ_y ε_t1 y)]

lemma childA_fiberMap_bijective_fderiv {sgn_y sgn : Bool} {ρ_y ε_t1 : ℝ}
    (hρ : ρ_y ≠ 0) (hε1 : 0 < ε_t1) {y : Euc 2} (hy : ‖y‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (childA_fiberMap sgn_y sgn ρ_y ε_t1) y) := by
  rw [childA_fiberMap_eq_comp]
  have hd1 := (childA_scaleDiagCLM sgn_y ρ_y).differentiableAt (x := childA_wIn 0 0 ε_t1 sgn y)
  have hd2 := (contDiff_childA_wIn 0 0 ε_t1 sgn).differentiable (by simp) y
  rw [fderiv_comp y hd1 hd2, (childA_scaleDiagCLM sgn_y ρ_y).fderiv]
  have hL_inj : Function.Injective (childA_scaleDiagCLM sgn_y ρ_y) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h0 : ρ_y * w 0 = 0 := by simpa [childA_scaleDiagCLM] using congrArg (fun v : Euc 2 => v 0) hw
    have h1 : (if sgn_y then -ρ_y else ρ_y) * w 1 = 0 := by
      simpa [childA_scaleDiagCLM] using congrArg (fun v : Euc 2 => v 1) hw
    have hsgn_ne : (if sgn_y then -ρ_y else ρ_y) ≠ 0 := by cases sgn_y <;> simp [hρ]
    ext i; fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left hρ
    · exact (mul_eq_zero.mp h1).resolve_left hsgn_ne
  have hL_bij : Function.Bijective (childA_scaleDiagCLM sgn_y ρ_y) :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  exact hL_bij.comp (childA_wIn_bij_fderiv hε1 sgn (by linarith : ‖y‖ < 4))

end ChildAFiberAndHelpers

/-! ## Section 2: Straightened Entry Map & `ε_t1`-Independent 4D `fderiv` Bijectivity -/

section ChildAStraightEntry

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Smooth straightening blend `β_str : ℝ → ℝ`:
`= 0` on `[235/256, ∞)` (strictly `< 59/64 = 236/256`) and `= 1` on `(-∞, 233/256]`
(strictly containing `29/32 = 232/256`). -/
def childA_betaStr (r : ℝ) : ℝ :=
  Real.smoothTransition (128 * (235 / 256 - r))

lemma contDiff_childA_betaStr : ContDiff ℝ ∞ childA_betaStr :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

lemma childA_betaStr_zero {r : ℝ} (hr : 235 / 256 ≤ r) : childA_betaStr r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma childA_betaStr_one {r : ℝ} (hr : r ≤ 233 / 256) : childA_betaStr r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma childA_betaStr_bounds (r : ℝ) : 0 ≤ childA_betaStr r ∧ childA_betaStr r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma childA_deriv_betaStr_abs_le {M_ST : ℝ}
    (hMST : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_ST) (r : ℝ) :
    |deriv childA_betaStr r| ≤ 128 * M_ST := by
  have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
    (128 * (235 / 256 - r))).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => 128 * (235 / 256 - s)) (-128) r := by
    have ha : HasDerivAt (fun s : ℝ => (235 / 256 : ℝ) - s) (-1) r :=
      (hasDerivAt_id' r).const_sub (235 / 256 : ℝ)
    convert ha.const_mul (128 : ℝ) using 1
    ring
  have hd : HasDerivAt childA_betaStr (deriv Real.smoothTransition (128 * (235 / 256 - r)) * (-128)) r := by
    unfold childA_betaStr
    exact h1.comp r h2
  rw [hd.deriv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
  linarith [hMST (128 * (235 / 256 - r))]

/-- Exact product target map `P₀(x, y) = (childA_lam c_Lam ‖x‖ • rotAngle2D φ (-(‖x‖⁻¹ • x)), childA_wIn ... y)`. -/
def childA_prodEntryMap (τ φ s ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4
    (childA_lam c_Lam ‖euc4FstCLM z‖ • rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
     childA_wIn τ s ε_t1 sgn (euc4SndCLM z))

lemma contDiffOn_childA_prodEntryMap (τ φ s ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) :
    ContDiffOn ℝ ∞ (childA_prodEntryMap τ φ s ε_t1 sgn c_Lam) childA_entryAnnulus := by
  have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) childA_entryAnnulus := fun z hz =>
    ((childA_05a2b1_contDiffAt_norm_euc2 (norm_ne_zero_iff.mp (by linarith [hz.1]))).comp z
      euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hlam : ContDiffOn ℝ ∞ (fun z : Euc4 => childA_lam c_Lam ‖euc4FstCLM z‖) childA_entryAnnulus :=
    (contDiff_childA_lam c_Lam).comp_contDiffOn hnorm
  have hunit : ContDiffOn ℝ ∞ (fun z : Euc4 => -(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)) childA_entryAnnulus :=
    ((hnorm.inv fun z hz => by linarith [hz.1]).smul euc4FstCLM.contDiff.contDiffOn).neg
  have hrot : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)))
      childA_entryAnnulus :=
    (childA_05a2b1_rotAngle2D_const_contDiff φ).comp_contDiffOn hunit
  have hw : ContDiffOn ℝ ∞ (fun z : Euc4 => childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) childA_entryAnnulus :=
    (contDiff_childA_wIn τ s ε_t1 sgn).comp_contDiffOn euc4SndCLM.contDiff.contDiffOn
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hlam.smul hrot).prodMk hw)

/-- Straightened collar entry map `Q_C`: agrees with `childA_entryMap` on `‖x‖ ≥ 235/256` and with
`childA_prodEntryMap` on `‖x‖ ≤ 233/256`. -/
def childA_straightEntryMap
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) (z : Euc4) : Euc4 :=
  (1 - childA_betaStr ‖euc4FstCLM z‖) • childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z +
    childA_betaStr ‖euc4FstCLM z‖ • childA_prodEntryMap τ φ s ε_t1 sgn c_Lam z

omit [SecondCountableTopology M] in
lemma childA_straightEntryMap_eq_entry
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) {z : Euc4}
    (hr : 235 / 256 ≤ ‖euc4FstCLM z‖) :
    childA_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z =
      childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z := by
  unfold childA_straightEntryMap
  rw [childA_betaStr_zero hr, sub_zero, one_smul, zero_smul, add_zero]

omit [SecondCountableTopology M] in
lemma childA_straightEntryMap_eq_prod
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (c_Lam : ℝ) {z : Euc4}
    (hr : ‖euc4FstCLM z‖ ≤ 233 / 256) :
    childA_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z =
      childA_prodEntryMap τ φ s ε_t1 sgn c_Lam z := by
  unfold childA_straightEntryMap
  rw [childA_betaStr_one hr, sub_self, zero_smul, zero_add, one_smul]

/-- Lower bound on `fderiv` of the 2D polar map `x ↦ childA_lam c_Lam ‖x‖ • rotAngle2D φ (-(‖x‖⁻¹ • x))`
on `{29/32 ≤ ‖x‖ ≤ 235/256}`: `c_Lam * ‖dx‖ ≤ ‖D(u_P)(x) dx‖`! -/
private lemma childA_prodFst_fderiv_lower {φ c_Lam : ℝ} (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    {x : Euc 2} (hr0 : 29 / 32 ≤ ‖x‖) (hr1 : ‖x‖ ≤ 235 / 256) (dx : Euc 2) :
    c_Lam * ‖dx‖ ≤ ‖fderiv ℝ (fun u : Euc 2 =>
        childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) x dx‖ := by
  set r : ℝ := ‖x‖
  have hr_pos : 0 < r := by linarith
  set u_P : Euc 2 → Euc 2 := fun u => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))
  have hU_open : IsOpen {u : Euc 2 | 1 / 2 < ‖u‖ ∧ ‖u‖ < 59 / 64} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hxU : x ∈ {u : Euc 2 | 1 / 2 < ‖u‖ ∧ ‖u‖ < 59 / 64} := ⟨by linarith, by linarith⟩
  have huP_diff : DifferentiableAt ℝ u_P x := by
    have hnorm : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x :=
      childA_05a2b1_contDiffAt_norm_euc2 (norm_ne_zero_iff.mp hr_pos.ne')
    have hlam : ContDiffAt ℝ ∞ (fun u : Euc 2 => childA_lam c_Lam ‖u‖) x :=
      (contDiff_childA_lam c_Lam).contDiffAt.comp x hnorm
    have hunit : ContDiffAt ℝ ∞ (fun u : Euc 2 => -(‖u‖⁻¹ • u)) x :=
      ((hnorm.inv hr_pos.ne').smul contDiffAt_id).neg
    exact (hlam.smul ((childA_05a2b1_rotAngle2D_const_contDiff φ).contDiffAt.comp x hunit)).differentiableAt (by simp)
  set L : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ u_P x
  set e_φ : Euc 2 := rotAngle2D φ (-(r⁻¹ • x))
  have heφ_n : ‖e_φ‖ = 1 := by
    dsimp only [e_φ]; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne']
  set e_φp : Euc 2 := WithLp.toLp 2 ![-e_φ 1, e_φ 0]
  have heφp_n : ‖e_φp‖ = 1 := by
    have hsq : ‖e_φp‖ ^ 2 = ‖e_φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [e_φp, Real.norm_eq_abs, sq_abs]; ring
    rw [heφ_n] at hsq; nlinarith [norm_nonneg e_φp]
  have heφ_orth : inner ℝ e_φ e_φp = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e_φp]; ring
  -- Radial curve `γ_r(s) = (1 + s) • x` ⇒ `L x = (c_Lam * r) • e_φ`.
  let γ_r : ℝ → Euc 2 := fun s => (1 + s) • x
  have hγr0 : γ_r 0 = x := by simp [γ_r]
  have hγrd : HasDerivAt γ_r x 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const x
    convert this using 1
    · funext s; rfl
    · simp
  have hLr_d : HasDerivAt (u_P ∘ γ_r) (L x) 0 := by
    have hfd : HasFDerivAt u_P L (γ_r 0) := by rw [hγr0]; exact huP_diff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγrd
  have hcomp_r : (u_P ∘ γ_r) =ᶠ[𝓝 (0 : ℝ)] fun s => (1 - c_Lam * (61 / 64 - (1 + s) * r)) • e_φ := by
    have ho : IsOpen {s : ℝ | 0 < 1 + s ∧ (1 + s) * r < 59 / 64} :=
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
        (isOpen_lt ((continuous_const.add continuous_id).mul continuous_const) continuous_const)
    filter_upwards [ho.mem_nhds ⟨by norm_num, by linarith⟩] with s ⟨hs0, hs1⟩
    have hn : ‖γ_r s‖ = (1 + s) * r := by
      dsimp only [γ_r, r]; rw [norm_smul, Real.norm_of_nonneg hs0.le]
    change childA_lam c_Lam ‖γ_r s‖ • rotAngle2D φ (-(‖γ_r s‖⁻¹ • γ_r s)) = _
    rw [hn, childA_lam_linear hs1.le]
    congr 2
    dsimp only [γ_r]; rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one]
  have hlin_r : HasDerivAt (fun s : ℝ => (1 - c_Lam * (61 / 64 - (1 + s) * r)) • e_φ) ((c_Lam * r) • e_φ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - c_Lam * (61 / 64 - (1 + s) * r)) (c_Lam * r) 0 := by
      have ha : HasDerivAt (fun s : ℝ => (1 + s) * r) r 0 := by
        simpa [one_mul] using ((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).mul_const r
      have hb : HasDerivAt (fun s : ℝ => c_Lam * (61 / 64 - (1 + s) * r)) (c_Lam * (-r)) 0 :=
        (ha.const_sub (61 / 64 : ℝ)).const_mul c_Lam
      have hc := hb.const_sub (1 : ℝ)
      convert hc using 1; ring
    exact h1.smul_const e_φ
  have hLx : L x = (c_Lam * r) • e_φ :=
    (hLr_d.congr_of_eventuallyEq hcomp_r.symm).unique hlin_r
  -- Angular curve `γ_θ(s) = rotAngle2D s x` ⇒ `L x_perp = childA_lam c_Lam r • e_φp`.
  let γ_θ : ℝ → Euc 2 := fun s => rotAngle2D s x
  set x_perp : Euc 2 := WithLp.toLp 2 ![-x 1, x 0]
  have hγθ0 : γ_θ 0 = x := childA_05a2b1_rotAngle2D_zero x
  have hγθd : HasDerivAt γ_θ x_perp 0 := by
    simpa only [childA_05a2b1_rotAngle2D_zero] using childA_05a2b1_hasDerivAt_rotAngle2D_at x 0
  have hLθ_d : HasDerivAt (u_P ∘ γ_θ) (L x_perp) 0 := by
    have hfd : HasFDerivAt u_P L (γ_θ 0) := by rw [hγθ0]; exact huP_diff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγθd
  have hcomp_θ : (u_P ∘ γ_θ) = fun s => childA_lam c_Lam r • rotAngle2D s e_φ := by
    funext s
    have hn : ‖γ_θ s‖ = r := norm_rotAngle2D s x
    change childA_lam c_Lam ‖γ_θ s‖ • rotAngle2D φ (-(‖γ_θ s‖⁻¹ • γ_θ s)) = _
    rw [hn]; congr 1
    dsimp only [γ_θ, e_φ]
    rw [childA_05a2b1_rotAngle2D_neg, childA_05a2b1_rotAngle2D_neg,
      childA_05a2b1_rotAngle2D_smul, childA_05a2b1_rotAngle2D_smul,
      childA_05a2b1_rotAngle2D_add, childA_05a2b1_rotAngle2D_neg,
      childA_05a2b1_rotAngle2D_smul, childA_05a2b1_rotAngle2D_add, add_comm]
  have hrot_θ : HasDerivAt (fun s : ℝ => childA_lam c_Lam r • rotAngle2D s e_φ)
      (childA_lam c_Lam r • e_φp) 0 := by
    have h1 := childA_05a2b1_hasDerivAt_rotAngle2D_at e_φ 0
    rw [childA_05a2b1_rotAngle2D_zero] at h1
    exact h1.const_smul (childA_lam c_Lam r)
  have hLxp : L x_perp = childA_lam c_Lam r • e_φp := by
    rw [hcomp_θ] at hLθ_d; exact hLθ_d.unique hrot_θ
  -- Orthonormal decomposition `dx = a • x + b • x_perp`.
  have hr2 : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    dsimp only [r]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
  set a : ℝ := inner ℝ dx x / r ^ 2
  set b : ℝ := inner ℝ dx x_perp / r ^ 2
  have hdx_eq : dx = a • x + b • x_perp := by
    have hiu : inner ℝ dx x = dx 0 * x 0 + dx 1 * x 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    have hiup : inner ℝ dx x_perp = dx 0 * (-x 1) + dx 1 * x 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [x_perp, mul_comm]
    have hxp0 : x_perp 0 = -x 1 := rfl
    have hxp1 : x_perp 1 = x 0 := rfl
    ext i; fin_cases i
    · change dx 0 = a * x 0 + b * x_perp 0
      dsimp only [a, b]; rw [hiu, hiup, hxp0]; field_simp [hr2_ne]; rw [hr2]; ring
    · change dx 1 = a * x 1 + b * x_perp 1
      dsimp only [a, b]; rw [hiu, hiup, hxp1]; field_simp [hr2_ne]; rw [hr2]; ring
  have hdx_norm : ‖dx‖ ^ 2 = (a * r) ^ 2 + (b * r) ^ 2 := by
    have hxxp : inner ℝ x x_perp = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [x_perp]; ring
    have hxpn : ‖x_perp‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x_perp, Real.norm_eq_abs, hr2]; ring
    conv_lhs => rw [hdx_eq, ← real_inner_self_eq_norm_sq]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hxxp, real_inner_comm x x_perp, hxxp, hxpn]
    ring
  have hLdx : L dx = (a * c_Lam * r) • e_φ + (b * childA_lam c_Lam r) • e_φp := by
    conv_lhs => rw [hdx_eq]
    rw [map_add, map_smul, map_smul, hLx, hLxp, smul_smul, smul_smul]
    congr 1; ring_nf
  have hLdx_sq : ‖L dx‖ ^ 2 = (a * c_Lam * r) ^ 2 + (b * childA_lam c_Lam r) ^ 2 := by
    rw [hLdx, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heφ_orth, real_inner_comm e_φ e_φp,
      heφ_orth, heφ_n, heφp_n]
    ring
  have hlam_ge : c_Lam * r ≤ childA_lam c_Lam r := by
    have hb := (childA_lam_bounds hc0 hr0 (by linarith)).1
    nlinarith
  have hsq_ge : (c_Lam * ‖dx‖) ^ 2 ≤ ‖L dx‖ ^ 2 := by
    rw [mul_pow, hdx_norm, hLdx_sq]
    have h1 : b ^ 2 * (c_Lam * r) ^ 2 ≤ b ^ 2 * childA_lam c_Lam r ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlam_ge 2) (sq_nonneg b)
    nlinarith [h1]
  nlinarith [norm_nonneg (L dx), norm_nonneg dx]

/-- Exact norm bound on `fderiv ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x`: `≤ 4` on `‖x‖ ≥ 29/32`. -/
private lemma childA_unitRot_fderiv_norm_le {φ : ℝ} {x : Euc 2} (hr0 : 29 / 32 ≤ ‖x‖) (dx : Euc 2) :
    ‖fderiv ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x dx‖ ≤ 4 * ‖dx‖ := by
  set r : ℝ := ‖x‖
  have hr_pos : 0 < r := by linarith
  have hnorm_fd := childA_05a2b1_hasFDerivAt_norm_euc2 (norm_ne_zero_iff.mp hr_pos.ne')
  have hinv_fd : HasFDerivAt (fun u : Euc 2 => ‖u‖⁻¹) (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)) x := by
    have := (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt x hnorm_fd
    simpa [Function.comp_def, smul_smul] using this
  have hsmul_fd : HasFDerivAt (fun u : Euc 2 => ‖u‖⁻¹ • u)
      (r⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) +
        (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)).smulRight x) x := by
    have h : HasFDerivAt (fun u : Euc 2 => ‖u‖⁻¹ • u)
        (‖x‖⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) +
          (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)).smulRight x) x :=
      hinv_fd.smul (hasFDerivAt_id x)
    exact h
  let R : Euc 2 →L[ℝ] Euc 2 := LinearMap.toContinuousLinearMap
    { toFun := fun v => rotAngle2D φ (-v)
      map_add' := fun a b => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [rotAngle2D] <;> ring }
  have hR_norm : ∀ v : Euc 2, ‖R v‖ = ‖v‖ := fun v => by
    change ‖rotAngle2D φ (-v)‖ = ‖v‖; rw [norm_rotAngle2D, norm_neg]
  have hfull : HasFDerivAt (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u)))
      (R.comp (r⁻¹ • ContinuousLinearMap.id ℝ (Euc 2) +
        (-(r ^ 2)⁻¹ • (r⁻¹ • innerSL ℝ x)).smulRight x)) x :=
    R.hasFDerivAt.comp x hsmul_fd
  rw [hfull.fderiv, ContinuousLinearMap.comp_apply, hR_norm]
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

omit [SecondCountableTopology M] in
/-- **`ε_t1`-Independent Bijective 4D `fderiv` on the Straightening Zone `[29/32, 235/256]`**:
Cancels `fderiv childA_wIn` by setting `dw := fderiv childA_wIn y dy` and comparing `fderiv P₀`
against `fderiv (Q_C - P₀)`. -/
private lemma childA_straightEntry_bij_fderiv_blend
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {τ φ s ε_s ε_t0 ε_t1 c_Lam η_c1 M_ST : ℝ}
    (hMST : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_ST)
    (hMST1 : 1 ≤ M_ST)
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (hc0 : 0 < c_Lam) (hc_le : c_Lam ≤ 1 / 2)
    (hη_le : η_c1 ≤ c_Lam / (4 * (128 * M_ST + 10)))
    (sgn : Bool) {z : Euc4}
    (hr0 : 29 / 32 ≤ ‖euc4FstCLM z‖) (hr1 : ‖euc4FstCLM z‖ ≤ 235 / 256)
    (hy1 : ‖euc4SndCLM z‖ ≤ 1)
    (hFlat_diff : DifferentiableAt ℝ (fun q : Euc4 =>
      tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) (ε_s + 3 * ε_t0)) -
        euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q))
      (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
        childA_wIn τ s ε_t1 sgn (euc4SndCLM z))))
    (hC0 : ‖childA_flatCollarMap tr τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z -
      euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
        childA_wIn τ s ε_t1 sgn (euc4SndCLM z))‖ < η_c1)
    (hC1 : ‖fderiv ℝ (fun q : Euc4 =>
      tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) (ε_s + 3 * ε_t0)) -
        euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q))
      (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
        childA_wIn τ s ε_t1 sgn (euc4SndCLM z)))‖ < η_c1) :
    Function.Bijective (fderiv ℝ (childA_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam) z) := by
  set x := euc4FstCLM z
  set y := euc4SndCLM z
  set r := ‖x‖
  have hr_pos : 0 < r := by linarith
  have hη0 : 0 < η_c1 := lt_of_le_of_lt (norm_nonneg _) hC0
  set t_c := ε_s + 3 * ε_t0
  let Δ : Euc4 → Euc4 := fun q =>
    tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) t_c) -
      euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q)
  let g : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w)),
      childA_wIn τ s ε_t1 sgn (euc4SndCLM w))
  let P₀ := childA_prodEntryMap τ φ s ε_t1 sgn c_Lam
  let D : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 (childA_lam c_Lam ‖euc4FstCLM w‖ • euc4FstCLM (Δ (g w)), euc4SndCLM (Δ (g w)))
  let R : Euc4 → Euc4 := fun w => (1 - childA_betaStr ‖euc4FstCLM w‖) • D w
  -- Local identity `Q_C = P₀ + R` on `{7/8 < ‖fst w‖ < 15/16}`!
  have hEq_nhd : childA_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam =ᶠ[𝓝 z] fun w => P₀ w + R w := by
    have ho : IsOpen {w : Euc4 | 7 / 8 < ‖euc4FstCLM w‖ ∧ ‖euc4FstCLM w‖ < 15 / 16} :=
      (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
    filter_upwards [ho.mem_nhds ⟨by linarith, by linarith⟩] with w ⟨hw0, hw1⟩
    unfold childA_straightEntryMap
    have hE_eq := childA_entryMap_eq_flat_on_inner tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hw1.le (z := w)
    have hθ_n : ‖rotAngle2D φ (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))‖ = 1 := by
      have hwp : 0 < ‖euc4FstCLM w‖ := by linarith
      rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwp.le),
        inv_mul_cancel₀ hwp.ne']
    have hΔg : Δ (g w) = childA_flatCollarMap tr τ φ s t_c ε_t1 sgn w - g w := by
      dsimp only [Δ, g]
      rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, hθ_n, inv_one, one_smul]
      congr 1
      unfold childA_flatCollarMap childA_polarOut
      rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod]
      have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
      have hnt : ‖(1 + t_c) • rotAngle2D φ (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))‖ = 1 + t_c := by
        rw [norm_smul, Real.norm_of_nonneg h1t.le, hθ_n, mul_one]
      change _ = tr.H_inv (s2bCollarOutPt (!isB)
        (‖(1 + t_c) • rotAngle2D φ (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))‖⁻¹ •
          ((1 + t_c) • rotAngle2D φ (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))))
        (childA_wIn τ s ε_t1 sgn (euc4SndCLM w))
        (‖(1 + t_c) • rotAngle2D φ (-(‖euc4FstCLM w‖⁻¹ • euc4FstCLM w))‖ - 1))
      rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
    have hED : childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam w = P₀ w + D w := by
      rw [hE_eq]
      dsimp only [P₀, childA_prodEntryMap, D]
      rw [hΔg, map_sub, map_sub, childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4] <;> ring
    rw [hED, smul_add, add_assoc]
    dsimp only [R]
    rw [add_comm ((1 - childA_betaStr ‖euc4FstCLM w‖) • D w), ← add_assoc, ← add_smul,
      sub_add_cancel, one_smul]
  rw [hEq_nhd.fderiv_eq]
  -- Differentiability of `P₀`, `g`, `A := Δ ∘ g`, `D`, `R` at `z`.
  have hz_ann : z ∈ childA_entryAnnulus := ⟨by linarith, by linarith, by linarith⟩
  have hP0_diff : DifferentiableAt ℝ P₀ z :=
    ((contDiffOn_childA_prodEntryMap τ φ s ε_t1 sgn c_Lam).contDiffAt
      (isOpen_childA_entryAnnulus.mem_nhds hz_ann)).differentiableAt (by simp)
  have hnorm_fd : HasFDerivAt (fun w : Euc4 => ‖euc4FstCLM w‖)
      ((r⁻¹ • innerSL ℝ x).comp euc4FstCLM) z :=
    (childA_05a2b1_hasFDerivAt_norm_euc2 (norm_ne_zero_iff.mp hr_pos.ne')).comp z euc4FstCLM.hasFDerivAt
  have hlam_d : HasDerivAt (childA_lam c_Lam) c_Lam r := by
    have hev : childA_lam c_Lam =ᶠ[𝓝 r] fun s => 1 - c_Lam * (61 / 64 - s) := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds (show r < 59 / 64 by linarith)] with s hs
      exact childA_lam_linear (le_of_lt hs)
    have hlin : HasDerivAt (fun s : ℝ => 1 - c_Lam * (61 / 64 - s)) c_Lam r := by
      have ha : HasDerivAt (fun s : ℝ => (61 / 64 : ℝ) - s) (-1) r :=
        (hasDerivAt_id' r).const_sub (61 / 64 : ℝ)
      have hb := (ha.const_mul c_Lam).const_sub (1 : ℝ)
      convert hb using 1; ring
    exact hlin.congr_of_eventuallyEq hev
  have hlam_fd : HasFDerivAt (fun w : Euc4 => childA_lam c_Lam ‖euc4FstCLM w‖)
      (c_Lam • ((r⁻¹ • innerSL ℝ x).comp euc4FstCLM)) z :=
    show HasFDerivAt (childA_lam c_Lam ∘ fun w : Euc4 => ‖euc4FstCLM w‖) _ z from
      hlam_d.comp_hasFDerivAt z hnorm_fd
  have hβ_fd : HasFDerivAt (fun w : Euc4 => 1 - childA_betaStr ‖euc4FstCLM w‖)
      ((-deriv childA_betaStr r) • ((r⁻¹ • innerSL ℝ x).comp euc4FstCLM)) z := by
    have h1 := ((contDiff_childA_betaStr.differentiable (by simp) r).hasDerivAt).const_sub (1 : ℝ)
    simpa [Function.comp_def] using h1.comp_hasFDerivAt z hnorm_fd
  have hg1_diff : DifferentiableAt ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x := by
    have hnorm : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x :=
      childA_05a2b1_contDiffAt_norm_euc2 (norm_ne_zero_iff.mp hr_pos.ne')
    exact ((childA_05a2b1_rotAngle2D_const_contDiff φ).contDiffAt.comp x
      ((hnorm.inv hr_pos.ne').smul contDiffAt_id).neg).differentiableAt (by simp)
  have hg2_diff : DifferentiableAt ℝ (childA_wIn τ s ε_t1 sgn) y :=
    (contDiff_childA_wIn τ s ε_t1 sgn).differentiable (by simp) y
  have hg_fd : HasFDerivAt g
      (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x).comp euc4FstCLM).prod
          ((fderiv ℝ (childA_wIn τ s ε_t1 sgn) y).comp euc4SndCLM))) z := by
    have h1 := hg1_diff.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
    have h2 := hg2_diff.hasFDerivAt.comp z euc4SndCLM.hasFDerivAt
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1.prodMk h2)
  have hA_fd : HasFDerivAt (Δ ∘ g) ((fderiv ℝ Δ (g z)).comp (fderiv ℝ g z)) z := by
    rw [hg_fd.fderiv]
    exact hFlat_diff.hasFDerivAt.comp z hg_fd
  have hD_fd : HasFDerivAt D
      (euc2ProdToEuc4CLM.comp
        ((childA_lam c_Lam r • (euc4FstCLM.comp (fderiv ℝ (Δ ∘ g) z)) +
          (c_Lam • ((r⁻¹ • innerSL ℝ x).comp euc4FstCLM)).smulRight (euc4FstCLM (Δ (g z)))).prod
          (euc4SndCLM.comp (fderiv ℝ (Δ ∘ g) z)))) z := by
    have h1 := hlam_fd.smul (euc4FstCLM.hasFDerivAt.comp z hA_fd)
    have h2 := euc4SndCLM.hasFDerivAt.comp z hA_fd
    rw [← hA_fd.fderiv] at h1 h2
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1.prodMk h2)
  have hR_fd : HasFDerivAt R
      ((1 - childA_betaStr r) • fderiv ℝ D z +
        ((-deriv childA_betaStr r) • ((r⁻¹ • innerSL ℝ x).comp euc4FstCLM)).smulRight (D z)) z := by
    have h := hβ_fd.smul hD_fd
    rw [← hD_fd.fderiv] at h
    exact h
  have hP0_fd : HasFDerivAt P₀
      (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ (fun u : Euc 2 => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) x).comp euc4FstCLM).prod
          ((fderiv ℝ (childA_wIn τ s ε_t1 sgn) y).comp euc4SndCLM))) z := by
    have huP_diff : DifferentiableAt ℝ (fun u : Euc 2 => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) x := by
      have hnorm : ContDiffAt ℝ ∞ (fun u : Euc 2 => ‖u‖) x :=
        childA_05a2b1_contDiffAt_norm_euc2 (norm_ne_zero_iff.mp hr_pos.ne')
      exact (((contDiff_childA_lam c_Lam).contDiffAt.comp x hnorm).smul
        ((childA_05a2b1_rotAngle2D_const_contDiff φ).contDiffAt.comp x
          ((hnorm.inv hr_pos.ne').smul contDiffAt_id).neg)).differentiableAt (by simp)
    have h1 := huP_diff.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
    have h2 := hg2_diff.hasFDerivAt.comp z euc4SndCLM.hasFDerivAt
    exact euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1.prodMk h2)
  -- Prove injectivity (hence bijectivity) of `fderiv (P₀ + R) z`!
  have hinj : Function.Injective (fderiv ℝ (fun w => P₀ w + R w) z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hadd_fd : HasFDerivAt (fun w => P₀ w + R w) (fderiv ℝ P₀ z + fderiv ℝ R z) z :=
      hP0_diff.hasFDerivAt.add hR_fd.differentiableAt.hasFDerivAt
    rw [hadd_fd.fderiv, add_apply] at hv
    set dx := euc4FstCLM v
    set dy := euc4SndCLM v
    set dw := fderiv ℝ (childA_wIn τ s ε_t1 sgn) y dy
    -- (1) Lower bound on `‖fderiv P₀ z v‖ ≥ (c_Lam / 2) * (‖dx‖ + ‖dw‖)`.
    have hP0_low : (c_Lam / 2) * (‖dx‖ + ‖dw‖) ≤ ‖fderiv ℝ P₀ z v‖ := by
      rw [hP0_fd.fderiv]
      change (c_Lam / 2) * (‖dx‖ + ‖dw‖) ≤
        ‖euc2ProdToEuc4 (fderiv ℝ (fun u : Euc 2 => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) x dx, dw)‖
      have h1 := childA_05a2b1_norm_euc2Prod_ge
        (fderiv ℝ (fun u : Euc 2 => childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u))) x dx) dw
      have h2 := childA_prodFst_fderiv_lower (φ := φ) hc0 hc_le hr0 hr1 dx
      nlinarith [norm_nonneg dw, norm_nonneg dx]
    -- (2) Upper bound on `‖fderiv R z v‖ ≤ (128 * M_ST + 10) * η_c1 * (‖dx‖ + ‖dw‖)`.
    have hΔz_lt : ‖Δ (g z)‖ < η_c1 := by
      have hθz : ‖rotAngle2D φ (-(r⁻¹ • x))‖ = 1 := by
        rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_cancel₀ hr_pos.ne']
      have hEq : Δ (g z) = childA_flatCollarMap tr τ φ s t_c ε_t1 sgn z - g z := by
        dsimp only [Δ, g]
        rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, hθz, inv_one, one_smul]
        congr 1
        unfold childA_flatCollarMap childA_polarOut
        rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod]
        have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
        have hnt : ‖(1 + t_c) • rotAngle2D φ (-(r⁻¹ • x))‖ = 1 + t_c := by
          rw [norm_smul, Real.norm_of_nonneg h1t.le, hθz, mul_one]
        change _ = tr.H_inv (s2bCollarOutPt (!isB)
          (‖(1 + t_c) • rotAngle2D φ (-(r⁻¹ • x))‖⁻¹ • ((1 + t_c) • rotAngle2D φ (-(r⁻¹ • x))))
          (childA_wIn τ s ε_t1 sgn y)
          (‖(1 + t_c) • rotAngle2D φ (-(r⁻¹ • x))‖ - 1))
        rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
      rw [hEq]; exact hC0
    have hDz_le : ‖D z‖ ≤ η_c1 := by
      dsimp only [D]
      have hlam_b := childA_lam_bounds hc0 hr0 (by linarith)
      have hlam_pos : 0 ≤ childA_lam c_Lam r := by linarith
      have hsq : ‖euc2ProdToEuc4 (childA_lam c_Lam r • euc4FstCLM (Δ (g z)), euc4SndCLM (Δ (g z)))‖ ^ 2 ≤
          ‖Δ (g z)‖ ^ 2 := by
        rw [childA_05a2b1_norm_sq_euc4, childA_05a2b1_norm_sq_euc4 (Δ (g z)),
          childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, norm_smul, Real.norm_of_nonneg hlam_pos]
        have hlam_sq : childA_lam c_Lam r ^ 2 ≤ 1 := by nlinarith only [hlam_pos, hlam_b.2]
        nlinarith only [hlam_sq, sq_nonneg ‖euc4FstCLM (Δ (g z))‖]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (childA_lam c_Lam r • euc4FstCLM (Δ (g z)), euc4SndCLM (Δ (g z)))),
        norm_nonneg (Δ (g z)), hΔz_lt]
    have hgv_le : ‖fderiv ℝ g z v‖ ≤ 4 * ‖dx‖ + ‖dw‖ := by
      rw [hg_fd.fderiv]
      change ‖euc2ProdToEuc4 (fderiv ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x dx, dw)‖ ≤ _
      have h1 := childA_05a2b1_norm_le_fst_add_snd
        (euc2ProdToEuc4 (fderiv ℝ (fun u : Euc 2 => rotAngle2D φ (-(‖u‖⁻¹ • u))) x dx, dw))
      rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod] at h1
      linarith [childA_unitRot_fderiv_norm_le (φ := φ) hr0 dx]
    have hAv_le : ‖fderiv ℝ (Δ ∘ g) z v‖ ≤ η_c1 * (4 * ‖dx‖ + ‖dw‖) := by
      rw [hA_fd.fderiv, ContinuousLinearMap.comp_apply]
      calc ‖fderiv ℝ Δ (g z) (fderiv ℝ g z v)‖
          ≤ ‖fderiv ℝ Δ (g z)‖ * ‖fderiv ℝ g z v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η_c1 * (4 * ‖dx‖ + ‖dw‖) :=
            mul_le_mul hC1.le hgv_le (norm_nonneg _) hη0.le
    have hcs_r : |r⁻¹ * inner ℝ x dx| ≤ ‖dx‖ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      have hcs : |inner ℝ x dx| ≤ r * ‖dx‖ := abs_real_inner_le_norm x dx
      have := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hr_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] at this
    have hDv_le : ‖fderiv ℝ D z v‖ ≤ η_c1 * (9 * ‖dx‖ + 2 * ‖dw‖) := by
      rw [hD_fd.fderiv]
      change ‖euc2ProdToEuc4 (childA_lam c_Lam r • euc4FstCLM (fderiv ℝ (Δ ∘ g) z v) +
          (c_Lam * (r⁻¹ * inner ℝ x dx)) • euc4FstCLM (Δ (g z)),
          euc4SndCLM (fderiv ℝ (Δ ∘ g) z v))‖ ≤ _
      have htri_all := childA_05a2b1_norm_le_fst_add_snd (euc2ProdToEuc4
        (childA_lam c_Lam r • euc4FstCLM (fderiv ℝ (Δ ∘ g) z v) +
          (c_Lam * (r⁻¹ * inner ℝ x dx)) • euc4FstCLM (Δ (g z)),
          euc4SndCLM (fderiv ℝ (Δ ∘ g) z v)))
      rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod] at htri_all
      have hlam_b := childA_lam_bounds hc0 hr0 (by linarith)
      have ha : ‖childA_lam c_Lam r • euc4FstCLM (fderiv ℝ (Δ ∘ g) z v)‖ ≤ ‖fderiv ℝ (Δ ∘ g) z v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [childA_05a2b1_norm_fst_le (fderiv ℝ (Δ ∘ g) z v), norm_nonneg (fderiv ℝ (Δ ∘ g) z v)]
      have hb : ‖(c_Lam * (r⁻¹ * inner ℝ x dx)) • euc4FstCLM (Δ (g z))‖ ≤ η_c1 * ‖dx‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc0]
        have hf := (childA_05a2b1_norm_fst_le (Δ (g z))).trans hΔz_lt.le
        have hmul : c_Lam * |r⁻¹ * inner ℝ x dx| * ‖euc4FstCLM (Δ (g z))‖ ≤
            1 * ‖dx‖ * η_c1 := by
          have hc1 : c_Lam * |r⁻¹ * inner ℝ x dx| ≤ 1 * ‖dx‖ :=
            mul_le_mul (by linarith) hcs_r (abs_nonneg _) zero_le_one
          exact mul_le_mul hc1 hf (norm_nonneg _) (by positivity)
        linarith
      have hc : ‖euc4SndCLM (fderiv ℝ (Δ ∘ g) z v)‖ ≤ ‖fderiv ℝ (Δ ∘ g) z v‖ :=
        childA_05a2b1_norm_snd_le _
      have hfst_tri := norm_add_le (childA_lam c_Lam r • euc4FstCLM (fderiv ℝ (Δ ∘ g) z v))
        ((c_Lam * (r⁻¹ * inner ℝ x dx)) • euc4FstCLM (Δ (g z)))
      linarith
    have hRv_le : ‖fderiv ℝ R z v‖ ≤ (128 * M_ST + 10) * η_c1 * (‖dx‖ + ‖dw‖) := by
      rw [hR_fd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
      have hβb := childA_betaStr_bounds r
      have h1 : ‖(1 - childA_betaStr r) • fderiv ℝ D z v‖ ≤ ‖fderiv ℝ D z v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith [norm_nonneg (fderiv ℝ D z v)]
      have h2 : ‖((-deriv childA_betaStr r) * (r⁻¹ * inner ℝ x dx)) • D z‖ ≤
          128 * M_ST * η_c1 * ‖dx‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
        have hdβ := childA_deriv_betaStr_abs_le hMST r
        have hmul1 : |deriv childA_betaStr r| * |r⁻¹ * inner ℝ x dx| ≤ (128 * M_ST) * ‖dx‖ :=
          mul_le_mul hdβ hcs_r (abs_nonneg _) (by positivity)
        have hmul2 := mul_le_mul hmul1 hDz_le (norm_nonneg _) (by positivity)
        linarith
      have htri := norm_add_le ((1 - childA_betaStr r) • fderiv ℝ D z v)
        (((-deriv childA_betaStr r) * (r⁻¹ * inner ℝ x dx)) • D z)
      have hdw_extra : 0 ≤ (128 * M_ST + 8) * η_c1 * ‖dw‖ := by positivity
      have hdx_extra : 0 ≤ η_c1 * ‖dx‖ := by positivity
      linarith only [htri, h1, hDv_le, h2, hdw_extra, hdx_extra]
    -- (3) Combine `fderiv P₀ z v + fderiv R z v = 0` to get `dx = 0` and `dw = 0`, hence `v = 0`!
    have hnorm_eq : ‖fderiv ℝ P₀ z v‖ = ‖fderiv ℝ R z v‖ := by
      have hneg : fderiv ℝ P₀ z v = -fderiv ℝ R z v := eq_neg_of_add_eq_zero_left hv
      rw [hneg, norm_neg]
    have hcoef : (128 * M_ST + 10) * η_c1 ≤ c_Lam / 4 := by
      have hpos : 0 < 128 * M_ST + 10 := by linarith
      have h := mul_le_mul_of_nonneg_left hη_le hpos.le
      have hsimp : (128 * M_ST + 10) * (c_Lam / (4 * (128 * M_ST + 10))) = c_Lam / 4 := by
        field_simp [hpos.ne']
      linarith
    have hsum0 : ‖dx‖ + ‖dw‖ = 0 := by
      nlinarith [norm_nonneg dx, norm_nonneg dw, hP0_low, hRv_le, hnorm_eq, hcoef]
    have hdx0 : dx = 0 := norm_eq_zero.mp (by linarith [norm_nonneg dx, norm_nonneg dw])
    have hdw0 : dw = 0 := norm_eq_zero.mp (by linarith [norm_nonneg dx, norm_nonneg dw])
    have hdy0 : dy = 0 := (childA_wIn_bij_fderiv hp.hεt1_pos sgn (by linarith : ‖y‖ < 4)).1 (by rw [map_zero]; exact hdw0)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
    change euc2ProdToEuc4 (dx, dy) = 0
    rw [hdx0, hdy0]
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end ChildAStraightEntry

/-! ## Section 3: Global 2D Core Injectivity & Master Straightened Entry Theorem -/

section ChildACoreInjectivity

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Exact unit-vector Pythagoras lower bound: for `0 ≤ L₁ ≤ L₂` and `‖e₁‖ = ‖e₂‖ = 1`,
`(1/2) * (L₂ - L₁) + (1/2) * L₁ * ‖e₂ - e₁‖ ≤ ‖(L₂ - L₁) • e₂ + L₁ • (e₂ - e₁)‖`. -/
private lemma childA_unit_pythagoras {L₁ L₂ : ℝ} (hL1 : 0 ≤ L₁) (hL12 : L₁ ≤ L₂)
    {e₁ e₂ : Euc 2} (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1) :
    (1 / 2 : ℝ) * (L₂ - L₁) + (1 / 2 : ℝ) * L₁ * ‖e₂ - e₁‖ ≤
      ‖(L₂ - L₁) • e₂ + L₁ • (e₂ - e₁)‖ := by
  have hinner : 2 * inner ℝ e₂ (e₂ - e₁) = ‖e₂ - e₁‖ ^ 2 := by
    have h := norm_sub_sq_real e₂ e₁
    rw [he1, he2] at h
    rw [inner_sub_right, real_inner_self_eq_norm_sq, he2]
    linarith
  have hsq : ‖(L₂ - L₁) • e₂ + L₁ • (e₂ - e₁)‖ ^ 2 =
      (L₂ - L₁) ^ 2 + (L₁ * ‖e₂ - e₁‖) ^ 2 + (L₂ - L₁) * L₁ * ‖e₂ - e₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he2,
      real_inner_comm e₂ (e₂ - e₁)]
    have hsub_in : inner ℝ e₂ (e₂ - e₁) = ‖e₂ - e₁‖ ^ 2 / 2 := by linarith
    rw [hsub_in]; ring
  have hcross : 0 ≤ (L₂ - L₁) * L₁ * ‖e₂ - e₁‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ((L₂ - L₁) - L₁ * ‖e₂ - e₁‖), norm_nonneg ((L₂ - L₁) • e₂ + L₁ • (e₂ - e₁)),
    norm_nonneg (e₂ - e₁)]

/-- Arc angle connecting any two unit vectors `e₁, e₂ : Euc 2` with `|α| ≤ 2 * ‖e₂ - e₁‖`. -/
private lemma childA_arc_between_unit {e₁ e₂ : Euc 2} (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1) :
    ∃ α : ℝ, rotAngle2D α e₁ = e₂ ∧ |α| ≤ 2 * ‖e₂ - e₁‖ := by
  set c : ℝ := inner ℝ e₁ e₂
  set s : ℝ := e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0
  have he1sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq e₁; rw [Fin.sum_univ_two, he1] at this
    simpa [Real.norm_eq_abs] using this.symm
  have he2sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq e₂; rw [Fin.sum_univ_two, he2] at this
    simpa [Real.norm_eq_abs] using this.symm
  have hc_eq : c = e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 := by
    dsimp only [c]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hcs2 : c ^ 2 + s ^ 2 = 1 := by
    rw [hc_eq]; dsimp only [s]; nlinarith [he1sq, he2sq]
  have hc_abs : |c| ≤ 1 := by
    have := abs_real_inner_le_norm e₁ e₂; rwa [he1, he2, mul_one] at this
  set θ : ℝ := Real.arccos c
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hcosθ : Real.cos θ = c := Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
  have hsinθ_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  have hsinθ_sq : Real.sin θ ^ 2 = s ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ; rw [hcosθ] at this; linarith
  set α : ℝ := if 0 ≤ s then θ else -θ
  have hcosα : Real.cos α = c := by
    dsimp only [α]; split_ifs <;> simp [Real.cos_neg, hcosθ]
  have hsinα : Real.sin α = s := by
    dsimp only [α]; split_ifs with hs
    · nlinarith
    · push Not at hs; rw [Real.sin_neg]; nlinarith
  have hrot : rotAngle2D α e₁ = e₂ := by
    ext i; fin_cases i
    · change Real.cos α * e₁ 0 - Real.sin α * e₁ 1 = e₂ 0
      rw [hcosα, hsinα, hc_eq]; dsimp only [s]
      calc (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * e₁ 0 - (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * e₁ 1
          = (e₁ 0 ^ 2 + e₁ 1 ^ 2) * e₂ 0 := by ring
        _ = e₂ 0 := by rw [he1sq, one_mul]
    · change Real.sin α * e₁ 0 + Real.cos α * e₁ 1 = e₂ 1
      rw [hcosα, hsinα, hc_eq]; dsimp only [s]
      calc (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * e₁ 0 + (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * e₁ 1
          = (e₁ 0 ^ 2 + e₁ 1 ^ 2) * e₂ 1 := by ring
        _ = e₂ 1 := by rw [he1sq, one_mul]
  have hα_abs : |α| = θ := by
    dsimp only [α]; split_ifs
    · exact abs_of_nonneg hθ0
    · rw [abs_neg]; exact abs_of_nonneg hθ0
  -- Jordan bound: `‖e₂ - e₁‖ = 2 * sin (θ / 2) ≥ 2 * (2 / π) * (θ / 2) ≥ θ / 2`!
  have hdiff_sq : ‖e₂ - e₁‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    have h1 := norm_sub_sq_real e₂ e₁
    rw [he1, he2, real_inner_comm e₁ e₂] at h1
    change ‖e₂ - e₁‖ ^ 2 = 1 ^ 2 - 2 * c + 1 ^ 2 at h1
    have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
    rw [← hcosθ, hhalf] at h1; linarith
  have hsin_half_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hdiff_eq : ‖e₂ - e₁‖ = 2 * Real.sin (θ / 2) := by
    nlinarith [norm_nonneg (e₂ - e₁), hdiff_sq, hsin_half_nn]
  have hjordan : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hhalf_le : θ / 4 ≤ Real.sin (θ / 2) := by
    have h1 : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    nlinarith
  exact ⟨α, hrot, by rw [hα_abs, hdiff_eq]; linarith⟩

/-- Lipschitz bound along the unit circle for any `C^1` map `f : Euc 2 → F` with `‖fderiv f e‖ ≤ K` on `S¹`. -/
private lemma childA_circle_lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euc 2 → F} {K : ℝ} (hK : 0 ≤ K)
    (hdiff : ∀ e : Euc 2, ‖e‖ = 1 → DifferentiableAt ℝ f e)
    (hbound : ∀ e : Euc 2, ‖e‖ = 1 → ‖fderiv ℝ f e‖ ≤ K)
    {e₁ e₂ : Euc 2} (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1) :
    ‖f e₂ - f e₁‖ ≤ 2 * K * ‖e₂ - e₁‖ := by
  obtain ⟨α, hrot, hα_le⟩ := childA_arc_between_unit he1 he2
  let γ : ℝ → F := fun s => f (rotAngle2D s e₁)
  have hγ_d : ∀ s : ℝ, HasDerivAt γ
      (fderiv ℝ f (rotAngle2D s e₁) (WithLp.toLp 2 ![-(rotAngle2D s e₁) 1, (rotAngle2D s e₁) 0])) s := fun s => by
    have hn : ‖rotAngle2D s e₁‖ = 1 := by rw [norm_rotAngle2D, he1]
    exact (hdiff _ hn).hasFDerivAt.comp_hasDerivAt s (childA_05a2b1_hasDerivAt_rotAngle2D_at e₁ s)
  have hγ_norm : ∀ s : ℝ, ‖deriv γ s‖ ≤ K := fun s => by
    rw [(hγ_d s).deriv]
    have hn : ‖rotAngle2D s e₁‖ = 1 := by rw [norm_rotAngle2D, he1]
    have hpn : ‖(WithLp.toLp 2 ![-(rotAngle2D s e₁) 1, (rotAngle2D s e₁) 0] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![-(rotAngle2D s e₁) 1, (rotAngle2D s e₁) 0] : Euc 2)‖ ^ 2 = ‖rotAngle2D s e₁‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]; ring
      rw [hn] at hsq; nlinarith [norm_nonneg (WithLp.toLp 2 ![-(rotAngle2D s e₁) 1, (rotAngle2D s e₁) 0] : Euc 2)]
    calc ‖fderiv ℝ f (rotAngle2D s e₁) (WithLp.toLp 2 ![-(rotAngle2D s e₁) 1, (rotAngle2D s e₁) 0])‖
        ≤ ‖fderiv ℝ f (rotAngle2D s e₁)‖ * ‖(WithLp.toLp 2 ![-(rotAngle2D s e₁) 1, (rotAngle2D s e₁) 0] : Euc 2)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f (rotAngle2D s e₁)‖ := by rw [hpn, mul_one]
      _ ≤ K := hbound _ hn
  have hlip : ‖γ α - γ 0‖ ≤ K * ‖α - 0‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hγ_d s).differentiableAt)
      (fun s _ => hγ_norm s) convex_univ trivial trivial
  have hγ0 : γ 0 = f e₁ := by dsimp only [γ]; rw [childA_05a2b1_rotAngle2D_zero]
  have hγα : γ α = f e₂ := by dsimp only [γ]; rw [hrot]
  rw [hγ0, hγα, sub_zero, Real.norm_eq_abs] at hlip
  calc ‖f e₂ - f e₁‖ ≤ K * |α| := hlip
    _ ≤ K * (2 * ‖e₂ - e₁‖) := mul_le_mul_of_nonneg_left hα_le hK
    _ = 2 * K * ‖e₂ - e₁‖ := by ring

set_option maxHeartbeats 1200000 in
omit [SecondCountableTopology M] in
/-- **Master Straightened Collar Entry Theorem (`childA_exists_straightened_entry`)**:
Combines `05A1.childA_exists_collar_entry_free_cLam`, the `ε_t1`-independent straightening homotopy
`childA_straightEntryMap`, and global 2D core injectivity on `{29/32 ≤ ‖u‖ ≤ 1}`! -/
theorem childA_exists_straightened_entry
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {r_lo : ℝ} (hrlo0 : 1 / 2 ≤ r_lo) (hrlo1 : r_lo < 1) :
    ∃ c_Lam_max : ℝ, 0 < c_Lam_max ∧ c_Lam_max ≤ 1 / 2 ∧
      ∀ {c_Lam η_str : ℝ}, 0 < c_Lam → c_Lam ≤ c_Lam_max → 0 < η_str →
        ∃ δ_entry : ℝ, 0 < δ_entry ∧ δ_entry < 1 / 8 ∧
          ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ},
            S2BShellParams τ φ s ε_s ε_t0 ε_t1 →
            |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 → |s| ≤ 1 / 64 →
            ε_s + 3 * ε_t0 < δ_entry →
            ∀ (sgn : Bool),
              let Q := childA_straightEntryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
              let K_ent : Set Euc4 :=
                {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
              (∃ U_Q : Set Euc4, IsOpen U_Q ∧ K_ent ⊆ U_Q ∧ ContDiffOn ℝ ∞ Q U_Q) ∧
              (∀ p : attachingRegion,
                C_opp.disc.extMap (Q (handleToEuc4 p.1)) =
                  G (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap p))) ∧
              (∀ z ∈ K_ent, 235 / 256 ≤ ‖euc4FstCLM z‖ →
                Q z = childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam z) ∧
              (∀ z ∈ K_ent, ‖euc4FstCLM z‖ ≤ 233 / 256 →
                Q z = childA_prodEntryMap τ φ s ε_t1 sgn c_Lam z) ∧
              (∀ z ∈ K_ent, Function.Bijective (fderiv ℝ Q z)) ∧
              (∀ z ∈ K_ent,
                Q z ∈ tr.W_col ∧
                r_lo < ‖euc4FstCLM (Q z)‖ ∧ ‖euc4FstCLM (Q z)‖ < 1 ∧ ‖euc4SndCLM (Q z)‖ < 15 / 16) ∧
              (∀ z ∈ K_ent, ‖euc4FstCLM z‖ ≤ 235 / 256 →
                ‖Q z - childA_prodEntryMap τ φ s ε_t1 sgn c_Lam z‖ < η_str) ∧
              (∀ z ∈ K_ent, 235 / 256 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 →
                tr.H (Q z) ∉ s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) ∧
              (Set.InjOn (fun u : Euc 2 => Q (euc2ProdToEuc4 (u, 0)))
                {u : Euc 2 | 29 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) ∧
              (∀ u : Euc 2, 29 / 32 < ‖u‖ → ‖u‖ ≤ 1 →
                childA_lam c_Lam (29 / 32) < ‖euc4FstCLM (Q (euc2ProdToEuc4 (u, 0)))‖) := by
  -- Step 1: Extract uniform `c_Lam_max0, δ_W` from `05A1.childA_exists_collar_entry_free_cLam`.
  obtain ⟨c_Lam_max0, δ_W, hcMax0_pos, hcMax0_le, hδW0, hδW_rad, hFree⟩ :=
    childA_exists_collar_entry_free_cLam tr hrlo0 hrlo1
  obtain ⟨M_ST, hMST1, hMST⟩ := childA_05a2b1_smoothTransition_deriv_bound
  -- Step 2: Uniform compact `C^1` bounds for `ρ_v`, `radDir`, and `H_out` around `s2bAttachingCompact`
  -- (depends ONLY on `tr`, ZERO dependence on `ε_s, ε_t0, ε_t1, c_Lam`!).
  let ρ_v : Euc4 → ℝ := fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1
  have hρv_cd : ContDiffOn ℝ ∞ ρ_v tr.W_col :=
    (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
        tr.hH_cd fun _ hu => tr.hV_sub_dom (tr.hH_mapsTo hu))).sub contDiffOn_const
  let radDir : Euc4 → ℝ := fun u => fderiv ℝ ρ_v u (euc2ProdToEuc4 (euc4FstCLM u, 0))
  have hrad_cd : ContDiffOn ℝ ∞ radDir tr.W_col := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ ρ_v) tr.W_col :=
      hρv_cd.fderiv_of_isOpen tr.hW_open (by simp)
    have hdir : ContDiffOn ℝ ∞ (fun u : Euc4 => euc2ProdToEuc4 (euc4FstCLM u, (0 : Euc 2))) tr.W_col :=
      (contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk contDiff_const)).contDiffOn
    exact hfd.clm_apply hdir
  let U_H : Set Euc4 := childA_polarOutDom ∩ childA_polarOut isB ⁻¹' tr.V_col
  have hUH_open : IsOpen U_H :=
    (contDiffOn_childA_polarOut isB).continuousOn.isOpen_inter_preimage isOpen_childA_polarOutDom tr.hV_open
  have hKatt_UH : s2bAttachingCompact ⊆ U_H := fun z hz => by
    refine ⟨⟨by linarith [hz.1], by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
    let p_att : attachingRegion := ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    change childA_polarOut isB z ∈ tr.V_col
    have hEq : childA_polarOut isB z = if !isB then torusBasisBMap p_att else torusBasisAMap p_att := by
      unfold childA_polarOut; rw [hz.1, inv_one, one_smul, sub_self]
      exact s2bCollarOutPt_zero (!isB) p_att
    rw [hEq]; exact tr.hBdy_sub p_att
  obtain ⟨δ_H, hδH0, hδH_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUH_open hKatt_UH
  let H_out : Euc4 → Euc4 := fun q => tr.H_inv (childA_polarOut isB q)
  have hHout_cd : ContDiffOn ℝ ∞ H_out U_H :=
    tr.hHinv_cd.comp ((contDiffOn_childA_polarOut isB).mono inter_subset_left) fun _ hq => hq.2
  -- Compact closed thickening `K_H := {q | 1 ≤ ‖fst q‖ ≤ 1 + δ_H/4, ‖snd q‖ ≤ 1}` ⊆ `U_H`.
  set δ_H4 : ℝ := min (1 / 16) (δ_H / 4)
  have hδH4_pos : 0 < δ_H4 := lt_min (by norm_num) (by linarith)
  let K_H : Set Euc4 := {q : Euc4 | 1 ≤ ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ ≤ 1 + δ_H4 ∧ ‖euc4SndCLM q‖ ≤ 1}
  have hKH_cpt : IsCompact K_H := by
    have hcl : IsClosed K_H :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hsub : K_H ⊆ Metric.closedBall (0 : Euc4) 3 := fun q hq => by
      rw [mem_closedBall_zero_iff]
      have h1 := childA_05a2b1_norm_le_fst_add_snd q
      have h4 : δ_H4 ≤ 1 / 16 := min_le_left _ _
      linarith [hq.2.1, hq.2.2]
    exact (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl hsub
  have hKH_sub_UH : K_H ⊆ U_H := fun q hq => by
    have hqp : 0 < ‖euc4FstCLM q‖ := by linarith [hq.1]
    set q0 : Euc4 := euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q)
    have hq0_att : q0 ∈ s2bAttachingCompact := by
      refine ⟨?_, ?_⟩
      · rw [childA_05a2b1_fst_euc2Prod, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp.le),
          inv_mul_cancel₀ hqp.ne']
      · rw [childA_05a2b1_snd_euc2Prod]; exact hq.2.2
    refine hδH_sub (Metric.mem_thickening_iff.mpr ⟨q0, hq0_att, ?_⟩)
    rw [dist_eq_norm]
    have hsub : q - q0 = euc2ProdToEuc4 ((1 - ‖euc4FstCLM q‖⁻¹) • euc4FstCLM q, 0) := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod q]
      ext i; fin_cases i <;> simp [q0, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2] <;> ring
    have hsq : ‖q - q0‖ = ‖euc4FstCLM q‖ - 1 := by
      rw [hsub]
      have h1 := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4 ((1 - ‖euc4FstCLM q‖⁻¹) • euc4FstCLM q, 0))
      rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, norm_zero, zero_pow two_ne_zero, add_zero] at h1
      have h2 : ‖(1 - ‖euc4FstCLM q‖⁻¹) • euc4FstCLM q‖ = ‖euc4FstCLM q‖ - 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by
          have : ‖euc4FstCLM q‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.1; linarith)]
        rw [sub_mul, one_mul, inv_mul_cancel₀ hqp.ne']
      rw [h2] at h1
      nlinarith only [h1, hq.1, norm_nonneg (euc2ProdToEuc4 ((1 - ‖euc4FstCLM q‖⁻¹) • euc4FstCLM q, (0 : Euc 2)))]
    have h4 : δ_H4 ≤ δ_H / 4 := min_le_right _ _
    linarith [hq.2.1]
  -- Bound `‖fderiv H_out q‖ ≤ M_H` on `K_H`!
  obtain ⟨M_H0, hMH0⟩ := hKH_cpt.exists_bound_of_continuousOn
    ((hHout_cd.continuousOn_fderiv_of_isOpen hUH_open (by simp)).mono hKH_sub_UH)
  set M_H : ℝ := max 1 M_H0
  have hMH1 : 1 ≤ M_H := le_max_left _ _
  -- Hoisted identity `H_out q = q` on `s2bAttachingCompact` (used by both `U_Ψ` and `U_tan`).
  have hH_id : ∀ q ∈ s2bAttachingCompact, H_out q = q := fun q hq => by
    dsimp only [H_out, childA_polarOut]
    rw [hq.1, inv_one, one_smul, sub_self]
    let p_att : attachingRegion := ⟨(⟨euc4FstCLM q, mem_closedBall_zero_iff.mpr hq.1.le⟩,
      ⟨euc4SndCLM q, mem_closedBall_zero_iff.mpr hq.2⟩), mem_sphere_zero_iff_norm.mpr hq.1⟩
    have h0 : s2bCollarOutPt (!isB) (euc4FstCLM q) (euc4SndCLM q) 0 =
        if !isB then torusBasisBMap p_att else torusBasisAMap p_att := s2bCollarOutPt_zero (!isB) p_att
    rw [h0]
    have hinv := tr.hH_left (handleToEuc4 p_att.1) (tr.hAtt_sub (by
      refine ⟨?_, ?_⟩
      · change ‖(p_att.1.1 : Euc 2)‖ = 1; exact mem_sphere_zero_iff_norm.mp p_att.2
      · change ‖(p_att.1.2 : Euc 2)‖ ≤ 1; exact mem_closedBall_zero_iff.mp p_att.1.2.2))
    rw [tr.hH_att p_att] at hinv
    exact hinv.trans (by
      change euc2ProdToEuc4 (euc4FstCLM q, euc4SndCLM q) = q
      exact euc2ProdToEuc4_euc4ToEuc2Prod q)
  -- Tangential derivative bound on `H_out` near `s2bAttachingCompact`: `d_tan q = 0` on `s2bAttachingCompact`!
  let rot90CLM : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (WithLp.toLp 2 ![(0 : ℝ), 1]) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (WithLp.toLp 2 ![(-1 : ℝ), 0])
  have hrot90_apply : ∀ v : Euc 2, rot90CLM v = WithLp.toLp 2 ![-v 1, v 0] := fun v => by
    ext i; fin_cases i <;> simp [rot90CLM]
  let v_tan : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((rot90CLM.comp euc4FstCLM).prod 0)
  let d_tan : Euc4 → ℝ := fun q =>
    ‖euc4FstCLM (fderiv ℝ H_out q (v_tan q)) - rot90CLM (euc4FstCLM q)‖
  have hdtan_cont : ContinuousOn d_tan U_H := by
    have hfd : ContinuousOn (fderiv ℝ H_out) U_H :=
      hHout_cd.continuousOn_fderiv_of_isOpen hUH_open (by simp)
    exact ((euc4FstCLM.continuous.comp_continuousOn (hfd.clm_apply v_tan.continuous.continuousOn)).sub
      (rot90CLM.comp euc4FstCLM).continuous.continuousOn).norm
  let U_tan : Set Euc4 := U_H ∩ d_tan ⁻¹' {t : ℝ | t < 1 / 32}
  have hUtan_open : IsOpen U_tan :=
    hdtan_cont.isOpen_inter_preimage hUH_open (isOpen_lt continuous_id continuous_const)
  have hKatt_Utan : s2bAttachingCompact ⊆ U_tan := fun q hq => by
    refine ⟨hKatt_UH hq, ?_⟩
    change d_tan q < 1 / 32
    let α : ℝ → Euc4 := fun s => euc2ProdToEuc4 (rotAngle2D s (euc4FstCLM q), euc4SndCLM q)
    have hα0 : α 0 = q := by
      dsimp only [α]; rw [childA_05a2b1_rotAngle2D_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod q
    have hα_d : HasDerivAt α (v_tan q) 0 := by
      have h1 := childA_05a2b1_hasDerivAt_rotAngle2D_at (euc4FstCLM q) 0
      rw [childA_05a2b1_rotAngle2D_zero, ← hrot90_apply (euc4FstCLM q)] at h1
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const 0 (euc4SndCLM q)))
    have hHα : ∀ s : ℝ, H_out (α s) = α s := fun s =>
      hH_id (α s) ⟨by dsimp only [α]; rw [childA_05a2b1_fst_euc2Prod, norm_rotAngle2D, hq.1],
        by dsimp only [α]; rw [childA_05a2b1_snd_euc2Prod]; exact hq.2⟩
    have hH_diff : DifferentiableAt ℝ H_out q :=
      (hHout_cd.contDiffAt (hUH_open.mem_nhds (hKatt_UH hq))).differentiableAt (by simp)
    have hH_diff' : HasFDerivAt H_out (fderiv ℝ H_out q) (α 0) := by
      rw [hα0]; exact hH_diff.hasFDerivAt
    have hcomp := hH_diff'.comp_hasDerivAt 0 hα_d
    have hcomp' : HasDerivAt (H_out ∘ α) (v_tan q) 0 := by
      have hfun : H_out ∘ α = α := funext hHα
      rw [hfun]; exact hα_d
    have hfix : fderiv ℝ H_out q (v_tan q) = v_tan q := hcomp.unique hcomp'
    dsimp only [d_tan]
    rw [hfix]
    have hfst_v : euc4FstCLM (v_tan q) = rot90CLM (euc4FstCLM q) := by
      dsimp only [v_tan]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
      exact childA_05a2b1_fst_euc2Prod _ _
    rw [hfst_v, sub_self, norm_zero]; norm_num
  obtain ⟨δ_tan, hδtan0, hδtan_sub⟩ :=
    s2bAttachingCompact_isCompact.exists_thickening_subset_open hUtan_open hKatt_Utan
  -- Compact product `[3/4, 1] × K_H` mapped into `Metric.thickening δ_W s2bAttachingCompact` for small `t` & `s`!
  -- Specifically, since `H_out q = q` on `s2bAttachingCompact`, shrink `δ_H4'` so `(s • fst (H_out q), snd (H_out q)) ∈ thickening (δ_W/2) s2bAttachingCompact`
  -- on `[1 - s_rad, 1] × K_H'`, giving uniform `‖fderiv (fun p => radDir (s • fst (H_out p), snd (H_out p)) / s)‖ ≤ M_ψ`!
  let Ψ_map : ℝ × Euc4 → Euc4 := fun x =>
    euc2ProdToEuc4 (x.1 • euc4FstCLM (H_out x.2), euc4SndCLM (H_out x.2))
  let U_Ψ : Set (ℝ × Euc4) :=
    ({s : ℝ | 1 / 2 < s} ×ˢ U_H) ∩ Ψ_map ⁻¹' (Metric.thickening δ_W s2bAttachingCompact)
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ_map ({s : ℝ | 1 / 2 < s} ×ˢ U_H) := by
    have hH2 : ContDiffOn ℝ ∞ (fun x : ℝ × Euc4 => H_out x.2) ({s : ℝ | 1 / 2 < s} ×ˢ U_H) :=
      hHout_cd.comp contDiffOn_snd (fun _ hx => hx.2)
    exact contDiff_euc2ProdToEuc4.comp_contDiffOn
      ((contDiffOn_fst.smul (euc4FstCLM.contDiff.comp_contDiffOn hH2)).prodMk
        (euc4SndCLM.contDiff.comp_contDiffOn hH2))
  have hUΨ_open : IsOpen U_Ψ :=
    hΨ_cd.continuousOn.isOpen_inter_preimage
      ((isOpen_lt continuous_const continuous_id).prod hUH_open) Metric.isOpen_thickening
  have hKatt_UΨ : ({(1 : ℝ)} ×ˢ s2bAttachingCompact) ⊆ U_Ψ := by
    rintro ⟨s, q⟩ ⟨hs, hq⟩
    simp only [mem_singleton_iff] at hs; subst hs
    refine ⟨⟨by norm_num, hKatt_UH hq⟩, ?_⟩
    change Ψ_map (1, q) ∈ Metric.thickening δ_W s2bAttachingCompact
    dsimp only [Ψ_map]
    rw [one_smul, hH_id q hq]
    change euc2ProdToEuc4 (euc4ToEuc2Prod q) ∈ Metric.thickening δ_W s2bAttachingCompact
    rw [euc2ProdToEuc4_euc4ToEuc2Prod]
    exact Metric.self_subset_thickening hδW0 _ hq
  obtain ⟨δ_Ψ, hδΨ0, hδΨ_sub⟩ :=
    (isCompact_singleton.prod s2bAttachingCompact_isCompact).exists_thickening_subset_open hUΨ_open hKatt_UΨ
  let ψ_rad : ℝ × Euc4 → ℝ := fun x => radDir (Ψ_map x) / x.1
  have hψ_cd : ContDiffOn ℝ ∞ ψ_rad U_Ψ := by
    have hnum : ContDiffOn ℝ ∞ (fun x : ℝ × Euc4 => radDir (Ψ_map x)) U_Ψ :=
      hrad_cd.comp (hΨ_cd.mono inter_subset_left) (fun _ hx => (hδW_rad _ hx.2).1)
    exact hnum.div contDiffOn_fst (fun x hx => by have h1 : (1 / 2 : ℝ) < x.1 := hx.1.1; linarith)
  set δ_S : ℝ := min (min (1 / 32) (δ_tan / 2)) (min (δ_H4 / 2) (δ_Ψ / 4))
  have hδS0 : 0 < δ_S := lt_min (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))
  have hδS_32 : δ_S ≤ 1 / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have hδS_tan : δ_S ≤ δ_tan / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδS_H4 : δ_S ≤ δ_H4 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδS_Ψ : δ_S ≤ δ_Ψ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let K_Ψ : Set (ℝ × Euc4) :=
    Set.Icc (1 - δ_S) 1 ×ˢ {q : Euc4 | 1 ≤ ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ ≤ 1 + δ_S ∧ ‖euc4SndCLM q‖ ≤ 1}
  have hKΨ_cpt : IsCompact K_Ψ := by
    have hcl : IsClosed {q : Euc4 | 1 ≤ ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ ≤ 1 + δ_S ∧ ‖euc4SndCLM q‖ ≤ 1} :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    have hsub : {q : Euc4 | 1 ≤ ‖euc4FstCLM q‖ ∧ ‖euc4FstCLM q‖ ≤ 1 + δ_S ∧ ‖euc4SndCLM q‖ ≤ 1} ⊆ K_H :=
      fun q hq => ⟨hq.1, hq.2.1.trans (by linarith [hδS_H4]), hq.2.2⟩
    exact isCompact_Icc.prod (hKH_cpt.of_isClosed_subset hcl hsub)
  have hKΨ_sub : K_Ψ ⊆ U_Ψ := by
    rintro ⟨s, q⟩ ⟨⟨hs0, hs1⟩, ⟨hq1, hq2, hq3⟩⟩
    have hqp : 0 < ‖euc4FstCLM q‖ := by linarith
    set q0 : Euc4 := euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q)
    have hq0_att : q0 ∈ s2bAttachingCompact := by
      refine ⟨?_, ?_⟩
      · rw [childA_05a2b1_fst_euc2Prod, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp.le),
          inv_mul_cancel₀ hqp.ne']
      · rw [childA_05a2b1_snd_euc2Prod]; exact hq3
    refine hδΨ_sub (Metric.mem_thickening_iff.mpr ⟨(1, q0), ⟨rfl, hq0_att⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [hδS_Ψ]
    · rw [dist_eq_norm]
      have hsub : q - q0 = euc2ProdToEuc4 ((1 - ‖euc4FstCLM q‖⁻¹) • euc4FstCLM q, 0) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod q]
        ext i; fin_cases i <;> simp [q0, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2] <;> ring
      have hsq : ‖q - q0‖ = ‖euc4FstCLM q‖ - 1 := by
        rw [hsub]
        have h1 := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4 ((1 - ‖euc4FstCLM q‖⁻¹) • euc4FstCLM q, 0))
        rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, norm_zero, zero_pow two_ne_zero, add_zero] at h1
        have h2 : ‖(1 - ‖euc4FstCLM q‖⁻¹) • euc4FstCLM q‖ = ‖euc4FstCLM q‖ - 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by
            have : ‖euc4FstCLM q‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1; linarith)]
          rw [sub_mul, one_mul, inv_mul_cancel₀ hqp.ne']
        rw [h2] at h1
        nlinarith only [h1, hq1, norm_nonneg (euc2ProdToEuc4 ((1 - ‖euc4FstCLM q‖⁻¹) • euc4FstCLM q, (0 : Euc 2)))]
      linarith [hδS_Ψ]
  -- Uniform bound `M_ψ ≥ 1` on `‖fderiv ψ_rad x‖` over `K_Ψ`!
  obtain ⟨M_ψ0, hMψ0⟩ := hKΨ_cpt.exists_bound_of_continuousOn
    ((hψ_cd.continuousOn_fderiv_of_isOpen hUΨ_open (by simp)).mono hKΨ_sub)
  set M_ψ : ℝ := max 1 M_ψ0
  have hMψ1 : 1 ≤ M_ψ := le_max_left _ _
  -- Step 3: Choose `c_Lam_max` (independent of `η_str`!) so `c_Lam / 16 ≤ min (δ_W/2) (min ((1-r_lo)/2) δ_S)` and `ρ_v` telescope dominates!
  set c_Lam_max : ℝ :=
    min c_Lam_max0 (min (min (8 * δ_W) (8 * (1 - r_lo))) (min (16 * δ_S) (1 / (32 * M_ψ * M_H))))
  have hcLamMax_pos : 0 < c_Lam_max :=
    lt_min hcMax0_pos (lt_min (lt_min (by positivity) (by linarith)) (lt_min (by positivity) (by positivity)))
  have hcLamMax_le : c_Lam_max ≤ 1 / 2 := (min_le_left _ _).trans hcMax0_le
  refine ⟨c_Lam_max, hcLamMax_pos, hcLamMax_le, ?_⟩
  intro c_Lam η_str hc0 hc_max hηstr0
  have hc_max0 : c_Lam ≤ c_Lam_max0 := hc_max.trans (min_le_left _ _)
  have hc_le : c_Lam ≤ 1 / 2 := hc_max.trans hcLamMax_le
  have hc_δW : c_Lam / 16 ≤ δ_W / 2 := by
    have h := hc_max.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))); linarith
  have hc_rlo : c_Lam / 16 ≤ (1 - r_lo) / 2 := by
    have h := hc_max.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))); linarith
  have hc_δS : c_Lam / 16 ≤ δ_S := by
    have h := hc_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); linarith
  have hc_Mψ : c_Lam * (32 * M_ψ * M_H) ≤ 1 := by
    have h := hc_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpos : 0 < 32 * M_ψ * M_H := by positivity
    have hmul := mul_le_mul_of_nonneg_right h hpos.le
    rwa [one_div_mul_cancel hpos.ne'] at hmul
  -- Step 4: Choose `η_c1` AFTER `c_Lam` and `η_str`!
  -- Compute strict positive gap `g_sep := childA_lam c_Lam (15/16) - childA_lam c_Lam (235/256) > 0`
  -- and positive slope lower bound `c_min := c_Lam * Real.smoothTransition (1/2) > 0` on `[29/32, 15/16]`!
  have hst_half_pos : 0 < Real.smoothTransition (1 / 2 : ℝ) := Real.smoothTransition.pos_of_pos (by norm_num)
  set c_min : ℝ := c_Lam * Real.smoothTransition (1 / 2 : ℝ)
  have hcmin0 : 0 < c_min := mul_pos hc0 hst_half_pos
  set g_sep : ℝ := childA_lam c_Lam (15 / 16) - childA_lam c_Lam (235 / 256)
  have hgap_pos : 0 < g_sep := by
    have hlt : childA_lam c_Lam (235 / 256) < childA_lam c_Lam (15 / 16) := by
      have hsm : StrictMonoOn (childA_lam c_Lam) (Set.Icc (235 / 256 : ℝ) (15 / 16)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_childA_lam c_Lam).continuous.continuousOn
          fun r hr => deriv_childA_lam_pos hc0 (by rw [interior_Icc] at hr; linarith [hr.2])
      exact hsm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    dsimp only [g_sep]; linarith
  set η_c1 : ℝ :=
    min (min (1 / 32) (η_str / 4))
      (min (min (c_Lam / (4 * (128 * M_ST + 10))) (c_Lam / 512))
        (min (min (c_min / (8 * (c_min + 128 * M_ST))) (g_sep / 4))
          (min ((1 - r_lo) / 8) (δ_W / 8))))
  have hηc1_pos : 0 < η_c1 :=
    lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by positivity) (by positivity))
          (lt_min (by linarith) (by positivity))))
  -- Step 5: Call `05A1.childA_exists_collar_entry_free_cLam` at `(c_Lam, η_c1)` and cap `δ_entry ≤ δ_S`!
  obtain ⟨δ_ent0, hδent0_pos, hδent0_8, hEnt0⟩ := hFree hc0 hc_max0 hηc1_pos
  set δ_entry : ℝ := min δ_ent0 δ_S
  have hδent_pos : 0 < δ_entry := lt_min hδent0_pos hδS0
  have hδent_8 : δ_entry < 1 / 8 := (min_le_left _ _).trans_lt hδent0_8
  refine ⟨δ_entry, hδent_pos, hδent_8, ?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp hτ hφ hs hε_lt sgn Q K_ent
  have hε_ent0 : ε_s + 3 * ε_t0 < δ_ent0 := hε_lt.trans_le (min_le_left _ _)
  have hε_δS : ε_s + 3 * ε_t0 < δ_S := hε_lt.trans_le (min_le_right _ _)
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  obtain ⟨⟨U_ent, hUent_open, hKent_sub, hE_cd⟩, hE_bdy, hE_bij, hE_bounds, hE_disj, hE_flat, hE_extra⟩ :=
    hEnt0 hp hτ hφ hs hε_ent0 sgn
  set E := childA_entryMap tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
  set P₀ := childA_prodEntryMap τ φ s ε_t1 sgn c_Lam
  have hη_32 : η_c1 ≤ 1 / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_str : η_c1 ≤ η_str / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_bij : η_c1 ≤ c_Lam / (4 * (128 * M_ST + 10)) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_512 : η_c1 ≤ c_Lam / 512 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη_cmin : η_c1 ≤ c_min / (8 * (c_min + 128 * M_ST)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hη_gap : η_c1 ≤ g_sep / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη_rlo : η_c1 ≤ (1 - r_lo) / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_δW : η_c1 ≤ δ_W / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Key helper: `‖Q z - P₀ z‖ < η_c1` and `‖Q z - E z‖ < η_c1` for `z ∈ K_ent` with `‖fst z‖ ≤ 235/256`.
  have hQP_dist : ∀ z ∈ K_ent, ‖euc4FstCLM z‖ ≤ 235 / 256 →
      ‖Q z - P₀ z‖ < η_c1 ∧ ‖Q z - E z‖ < η_c1 := fun z hz h235 => by
    obtain ⟨hEf, hC0, _⟩ := hE_flat z hz (by linarith)
    have hlam_b := childA_lam_bounds hc0 hz.1 hz.2.1
    have hEP_lt : ‖E z - P₀ z‖ < η_c1 := by
      have hsq : ‖E z - P₀ z‖ ^ 2 ≤
          ‖childA_flatCollarMap tr τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z -
            euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
              childA_wIn τ s ε_t1 sgn (euc4SndCLM z))‖ ^ 2 := by
        rw [childA_05a2b1_norm_sq_euc4, childA_05a2b1_norm_sq_euc4, hEf]
        dsimp only [P₀, childA_prodEntryMap]
        rw [map_sub, map_sub, map_sub, map_sub,
          childA_05a2b1_fst_euc2Prod, childA_05a2b1_fst_euc2Prod,
          childA_05a2b1_snd_euc2Prod, childA_05a2b1_snd_euc2Prod,
          childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, ← smul_sub,
          norm_smul, Real.norm_of_nonneg (by linarith)]
        have hlam_sq : childA_lam c_Lam ‖euc4FstCLM z‖ ^ 2 ≤ 1 := by
          nlinarith only [hlam_b.1, hlam_b.2, hc_le]
        nlinarith only [hlam_sq,
          sq_nonneg ‖euc4FstCLM (childA_flatCollarMap tr τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z) -
            rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))‖]
      nlinarith only [hsq, hC0, norm_nonneg (E z - P₀ z),
        norm_nonneg (childA_flatCollarMap tr τ φ s (ε_s + 3 * ε_t0) ε_t1 sgn z -
          euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
            childA_wIn τ s ε_t1 sgn (euc4SndCLM z)))]
    have hβb := childA_betaStr_bounds ‖euc4FstCLM z‖
    have h1 : Q z - P₀ z = (1 - childA_betaStr ‖euc4FstCLM z‖) • (E z - P₀ z) := by
      dsimp only [Q, childA_straightEntryMap]; module
    have h2 : Q z - E z = childA_betaStr ‖euc4FstCLM z‖ • (P₀ z - E z) := by
      dsimp only [Q, childA_straightEntryMap]; module
    refine ⟨?_, ?_⟩
    · rw [h1, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith only [hβb.1, hβb.2, hEP_lt, norm_nonneg (E z - P₀ z)]
    · rw [h2, norm_smul, Real.norm_of_nonneg hβb.1, norm_sub_rev]
      nlinarith only [hβb.1, hβb.2, hEP_lt, norm_nonneg (E z - P₀ z)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `ContDiffOn ℝ ∞ Q U_Q` on open `U_Q ⊇ K_ent`.
    let U_Q : Set Euc4 := U_ent ∩ childA_entryAnnulus
    have hUQ_open : IsOpen U_Q := hUent_open.inter isOpen_childA_entryAnnulus
    have hK_UQ : K_ent ⊆ U_Q := fun z hz => ⟨hKent_sub hz, ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    have hnorm : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖euc4FstCLM z‖) U_Q := fun z hz =>
      ((childA_05a2b1_contDiffAt_norm_euc2 (norm_ne_zero_iff.mp (by linarith [hz.2.1]))).comp z
        euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
    have hβ_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => childA_betaStr ‖euc4FstCLM z‖) U_Q :=
      contDiff_childA_betaStr.comp_contDiffOn hnorm
    exact ⟨U_Q, hUQ_open, hK_UQ,
      ((contDiffOn_const.sub hβ_cd).smul (hE_cd.mono inter_subset_left)).add
        (hβ_cd.smul ((contDiffOn_childA_prodEntryMap τ φ s ε_t1 sgn c_Lam).mono inter_subset_right))⟩
  · -- (2) Exact boundary agreement on `attachingRegion`.
    intro p
    have hr1 : 235 / 256 ≤ ‖euc4FstCLM (handleToEuc4 p.1)‖ := by
      unfold handleToEuc4
      rw [childA_05a2b1_fst_euc2Prod, mem_sphere_zero_iff_norm.mp p.2]; norm_num
    dsimp only [Q]
    rw [childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr1]
    exact hE_bdy p
  · -- (3) Exact agreement with `E` on `235/256 ≤ ‖x‖`.
    intro z _ hr; exact childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr
  · -- (4) Exact agreement with `P₀` on `‖x‖ ≤ 233/256`.
    intro z _ hr; exact childA_straightEntryMap_eq_prod tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr
  · -- (5) Bijective 4D `fderiv ℝ Q z` at EVERY `z ∈ K_ent`.
    intro z hz
    by_cases h235 : 235 / 256 < ‖euc4FstCLM z‖
    · have hev : Q =ᶠ[𝓝 z] E := by
        filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds h235] with w hw
        exact childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (le_of_lt hw)
      rw [hev.fderiv_eq]; exact hE_bij z hz
    · push Not at h235
      obtain ⟨_, hC0, hC1⟩ := hE_flat z hz (by linarith)
      have hFlat_diff : DifferentiableAt ℝ (fun q : Euc4 =>
          tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) (ε_s + 3 * ε_t0)) -
            euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q))
          (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
            childA_wIn τ s ε_t1 sgn (euc4SndCLM z))) := by
        set q0 := euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
          childA_wIn τ s ε_t1 sgn (euc4SndCLM z))
        set t_c := ε_s + 3 * ε_t0
        have hxn : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
        have hθ_n : ‖rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))‖ = 1 := by
          rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
            inv_mul_cancel₀ hxn.ne']
        have hw_lt : ‖childA_wIn τ s ε_t1 sgn (euc4SndCLM z)‖ < 13 / 16 :=
          childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hz.2.2
        have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
        have hpre_eq : childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z =
            euc2ProdToEuc4 ((1 + t_c) • (‖euc4FstCLM q0‖⁻¹ • euc4FstCLM q0), euc4SndCLM q0) := by
          unfold childA_prePolar; dsimp only [q0]
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, hθ_n, inv_one, one_smul,
            childA_tProf_const (by linarith)]
        have hq0_mem : euc2ProdToEuc4 ((1 + t_c) • (‖euc4FstCLM q0‖⁻¹ • euc4FstCLM q0), euc4SndCLM q0) ∈ U_H := by
          rw [← hpre_eq]; exact ⟨(hE_extra z hz).1, (hE_extra z hz).2.1⟩
        have hf_eq : (fun q : Euc4 =>
            tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) t_c)) =ᶠ[𝓝 q0]
            fun q => H_out (euc2ProdToEuc4 ((1 + t_c) • (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q), euc4SndCLM q)) := by
          filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
            (by dsimp only [q0]; rw [childA_05a2b1_fst_euc2Prod, hθ_n]; norm_num : (1 / 2 : ℝ) < ‖euc4FstCLM q0‖)] with q hq
          dsimp only [H_out, childA_polarOut]
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod]
          have hqp : 0 < ‖euc4FstCLM q‖ := by linarith
          have hun : ‖‖euc4FstCLM q‖⁻¹ • euc4FstCLM q‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp.le), inv_mul_cancel₀ hqp.ne']
          have hnt : ‖(1 + t_c) • (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q)‖ = 1 + t_c := by
            rw [norm_smul, Real.norm_of_nonneg h1t.le, hun, mul_one]
          rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
        have hq0_nz : euc4FstCLM q0 ≠ 0 := by
          rw [← norm_pos_iff]; dsimp only [q0]; rw [childA_05a2b1_fst_euc2Prod, hθ_n]; norm_num
        have hnorm_q0 : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) q0 :=
          (childA_05a2b1_contDiffAt_norm_euc2 hq0_nz).comp q0 euc4FstCLM.contDiff.contDiffAt
        have hunit_q0 : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) q0 :=
          (hnorm_q0.inv (norm_ne_zero_iff.mpr hq0_nz)).smul euc4FstCLM.contDiff.contDiffAt
        have hmap_q0 : ContDiffAt ℝ ∞ (fun q : Euc4 =>
            euc2ProdToEuc4 ((1 + t_c) • (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q), euc4SndCLM q)) q0 :=
          contDiff_euc2ProdToEuc4.contDiffAt.comp q0 ((hunit_q0.const_smul (1 + t_c)).prodMk euc4SndCLM.contDiff.contDiffAt)
        have h1 : ContDiffAt ℝ ∞ (fun q : Euc4 =>
            tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) t_c)) q0 :=
          ((hHout_cd.contDiffAt (hUH_open.mem_nhds hq0_mem)).comp q0 hmap_q0).congr_of_eventuallyEq
            (show _ =ᶠ[𝓝 q0] H_out ∘ _ from hf_eq)
        have h2 : ContDiffAt ℝ ∞ (fun q : Euc4 =>
            euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q)) q0 :=
          contDiff_euc2ProdToEuc4.contDiffAt.comp q0 (hunit_q0.prodMk euc4SndCLM.contDiff.contDiffAt)
        exact (h1.sub h2).differentiableAt (by simp)
      exact childA_straightEntry_bij_fderiv_blend tr hMST hMST1 hp hc0 hc_le hη_bij sgn hz.1 h235 hz.2.2
        hFlat_diff hC0 hC1
  · -- (6) Image bounds `Q z ∈ tr.W_col`, `r_lo < ‖fst (Q z)‖ < 1`, `‖snd (Q z)‖ < 15/16`.
    intro z hz
    by_cases h235 : 235 / 256 ≤ ‖euc4FstCLM z‖
    · dsimp only [Q]
      rw [childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam h235]
      exact hE_bounds z hz
    · push Not at h235
      obtain ⟨hQP, hQE⟩ := hQP_dist z hz h235.le
      have hlam_b := childA_lam_bounds hc0 hz.1 hz.2.1
      have hxn : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
      have hθ_n : ‖rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z))‖ = 1 := by
        rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
          inv_mul_cancel₀ hxn.ne']
      have hP0_fst : ‖euc4FstCLM (P₀ z)‖ = childA_lam c_Lam ‖euc4FstCLM z‖ := by
        dsimp only [P₀, childA_prodEntryMap]
        rw [childA_05a2b1_fst_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith), hθ_n, mul_one]
      have hP0_snd : ‖euc4SndCLM (P₀ z)‖ < 13 / 16 := by
        dsimp only [P₀, childA_prodEntryMap]; rw [childA_05a2b1_snd_euc2Prod]
        exact childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hz.2.2
      have hQ_W : Q z ∈ tr.W_col := by
        -- `Q z` is within `η_c1 ≤ δ_W / 8` of `P₀ z`, and `P₀ z` is within `c_Lam / 16 + η_c1 < δ_W / 2` of `s2bAttachingCompact`!
        have hP0_att : dist (P₀ z) (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
            childA_wIn τ s ε_t1 sgn (euc4SndCLM z))) ≤ c_Lam / 16 := by
          rw [dist_eq_norm]
          have hsub : P₀ z - euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
              childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) =
              euc2ProdToEuc4 ((childA_lam c_Lam ‖euc4FstCLM z‖ - 1) • rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)), 0) := by
            dsimp only [P₀, childA_prodEntryMap]
            ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4] <;> ring
          rw [hsub]
          have hsq := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4
            ((childA_lam c_Lam ‖euc4FstCLM z‖ - 1) • rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)), 0))
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, norm_zero, zero_pow two_ne_zero, add_zero,
            norm_smul, hθ_n, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hsq
          nlinarith only [hsq, hlam_b.1, hlam_b.2,
            norm_nonneg (euc2ProdToEuc4 ((childA_lam c_Lam ‖euc4FstCLM z‖ - 1) •
              rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)), (0 : Euc 2)))]
        have hmem_att : euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
            childA_wIn τ s ε_t1 sgn (euc4SndCLM z)) ∈ s2bAttachingCompact :=
          ⟨by rw [childA_05a2b1_fst_euc2Prod, hθ_n],
           by rw [childA_05a2b1_snd_euc2Prod]; linarith [childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn hz.2.2]⟩
        have hdist_qatt : dist (Q z) (euc2ProdToEuc4 (rotAngle2D φ (-(‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)),
            childA_wIn τ s ε_t1 sgn (euc4SndCLM z))) < δ_W := by
          have hd1 : dist (Q z) (P₀ z) < η_c1 := by rwa [dist_eq_norm]
          exact (dist_triangle _ (P₀ z) _).trans_lt (by linarith [hd1, hP0_att, hη_δW, hc_δW])
        exact (hδW_rad _ (Metric.mem_thickening_iff.mpr ⟨_, hmem_att, hdist_qatt⟩)).1
      have hQ_fst_lo : r_lo < ‖euc4FstCLM (Q z)‖ := by
        have htri := norm_sub_norm_le (euc4FstCLM (P₀ z)) (euc4FstCLM (Q z))
        have hsub : ‖euc4FstCLM (P₀ z) - euc4FstCLM (Q z)‖ < η_c1 := by
          rw [norm_sub_rev, ← map_sub]; exact (childA_05a2b1_norm_fst_le _).trans_lt hQP
        linarith [hP0_fst, hlam_b.1, hη_rlo, hc_rlo]
      have hQ_fst_hi : ‖euc4FstCLM (Q z)‖ < 1 := by
        have hlt1 : childA_lam c_Lam ‖euc4FstCLM z‖ ≤ 1 - c_Lam * (9 / 256) := by
          rw [childA_lam_linear (by linarith)]; nlinarith only [hc0, h235]
        have hsub : ‖euc4FstCLM (Q z) - euc4FstCLM (P₀ z)‖ < η_c1 := by
          rw [← map_sub]; exact (childA_05a2b1_norm_fst_le _).trans_lt hQP
        have htri := norm_sub_norm_le (euc4FstCLM (Q z)) (euc4FstCLM (P₀ z))
        linarith [hP0_fst, hlt1, hη_512]
      have hQ_snd : ‖euc4SndCLM (Q z)‖ < 15 / 16 := by
        have hsub : ‖euc4SndCLM (Q z) - euc4SndCLM (P₀ z)‖ < η_c1 := by
          rw [← map_sub]; exact (childA_05a2b1_norm_snd_le _).trans_lt hQP
        have htri := norm_sub_norm_le (euc4SndCLM (Q z)) (euc4SndCLM (P₀ z))
        linarith [hP0_snd, hη_32]
      exact ⟨hQ_W, hQ_fst_lo, hQ_fst_hi, hQ_snd⟩
  · -- (7) `‖Q z - P₀ z‖ < η_str` on `‖x‖ ≤ 235/256`.
    intro z hz h235
    exact (hQP_dist z hz h235).1.trans_le (by linarith [hη_str])
  · -- (8) Shell disjointness on `235/256 ≤ ‖x‖ < 1`.
    intro z hz h235 hlt1
    dsimp only [Q]
    rw [childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam h235]
    exact hE_disj z hz hlt1
  · -- (9) Global 2D core injectivity `Set.InjOn (fun u => Q (u, 0)) {29/32 ≤ ‖u‖ ≤ 1}`!
    set w₀ : Euc 2 := childA_wIn τ s ε_t1 sgn 0
    have hw₀_lt : ‖w₀‖ < 13 / 16 := childA_wIn_norm_lt_13_16 hτ hs hp.hεt1_pos hεt1_le sgn (by simp)
    have hK_u : ∀ {u : Euc 2}, 29 / 32 ≤ ‖u‖ → ‖u‖ ≤ 1 → euc2ProdToEuc4 (u, 0) ∈ K_ent := fun h0 h1 =>
      ⟨by rw [childA_05a2b1_fst_euc2Prod]; exact h0,
       by rw [childA_05a2b1_fst_euc2Prod]; exact h1,
       by rw [childA_05a2b1_snd_euc2Prod, norm_zero]; norm_num⟩
    -- Sub-proof 9a: Injectivity on `[29/32, 15/16]` (`t = ε_s + 3 ε_t0` constant!).
    have hInj_lo : Set.InjOn (fun u : Euc 2 => Q (euc2ProdToEuc4 (u, 0)))
        {u : Euc 2 | 29 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 15 / 16} := by
      have hWlog : ∀ {u₁ u₂ : Euc 2},
          29 / 32 ≤ ‖u₁‖ → ‖u₁‖ ≤ 15 / 16 → 29 / 32 ≤ ‖u₂‖ → ‖u₂‖ ≤ 15 / 16 →
          ‖u₁‖ ≤ ‖u₂‖ → Q (euc2ProdToEuc4 (u₁, 0)) = Q (euc2ProdToEuc4 (u₂, 0)) → u₁ = u₂ := by
        intro u₁ u₂ h1a h1b h2a h2b h12 hQeq
        set r₁ := ‖u₁‖; set r₂ := ‖u₂‖
        have hr1p : 0 < r₁ := by linarith
        have hr2p : 0 < r₂ := by linarith
        set e₁ : Euc 2 := rotAngle2D φ (-(r₁⁻¹ • u₁))
        set e₂ : Euc 2 := rotAngle2D φ (-(r₂⁻¹ • u₂))
        have he1 : ‖e₁‖ = 1 := by
          dsimp only [e₁]; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1p.le),
            inv_mul_cancel₀ hr1p.ne']
        have he2 : ‖e₂‖ = 1 := by
          dsimp only [e₂]; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2p.le),
            inv_mul_cancel₀ hr2p.ne']
        set L₁ := childA_lam c_Lam r₁; set L₂ := childA_lam c_Lam r₂
        have hL1_b := childA_lam_bounds hc0 h1a (by linarith)
        have hL2_b := childA_lam_bounds hc0 h2a (by linarith)
        -- Lower bound `c_min * (r₂ - r₁) ≤ L₂ - L₁` via MVT on `childA_lam`!
        have hL_diff : c_min * (r₂ - r₁) ≤ L₂ - L₁ := by
          have hderiv_ge : ∀ r ∈ Set.Icc r₁ r₂, c_min ≤ deriv (childA_lam c_Lam) r := fun r hr => by
            have hs : (1 / 64 : ℝ) ≤ 61 / 64 - r := by linarith [hr.2]
            have hd_f : HasDerivAt (fun s => childA_fRamp (61 / 64 - s))
                (deriv childA_fRamp (61 / 64 - r) * (-1)) r := by
              have h1 := (contDiff_childA_fRamp.differentiable (by simp) (61 / 64 - r)).hasDerivAt
              have h2 : HasDerivAt (fun s : ℝ => (61 / 64 : ℝ) - s) (-1) r :=
                (hasDerivAt_id' r).const_sub (61 / 64 : ℝ)
              simpa [Function.comp_def] using h1.comp r h2
            have hd_l : HasDerivAt (childA_lam c_Lam) (c_Lam * deriv childA_fRamp (61 / 64 - r)) r := by
              unfold childA_lam
              have := (hd_f.const_mul c_Lam).const_sub (1 : ℝ)
              convert this using 1; ring
            rw [hd_l.deriv]
            have hf_ge : Real.smoothTransition (1 / 2 : ℝ) ≤ deriv childA_fRamp (61 / 64 - r) := by
              have hd_τ : HasDerivAt (fun t => Real.smoothTransition (32 * t))
                  (deriv Real.smoothTransition (32 * (61 / 64 - r)) * 32) (61 / 64 - r) := by
                have h1 := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
                  (32 * (61 / 64 - r))).hasDerivAt
                have h2 : HasDerivAt (fun t : ℝ => 32 * t) 32 (61 / 64 - r) := by
                  simpa [mul_one] using (hasDerivAt_id' (61 / 64 - r)).const_mul (32 : ℝ)
                simpa [Function.comp_def] using h1.comp (61 / 64 - r) h2
              have hdf : HasDerivAt childA_fRamp
                  (deriv Real.smoothTransition (32 * (61 / 64 - r)) * 32 * (61 / 64 - r) +
                    Real.smoothTransition (32 * (61 / 64 - r)) * 1) (61 / 64 - r) :=
                hd_τ.mul (hasDerivAt_id' _)
              rw [hdf.deriv]
              have hm1 := Real.smoothTransition.monotone (show (1 / 2 : ℝ) ≤ 32 * (61 / 64 - r) by linarith)
              have hd0 : 0 ≤ deriv Real.smoothTransition (32 * (61 / 64 - r)) :=
                Real.smoothTransition.monotone.deriv_nonneg
              nlinarith only [hm1, hd0, hs]
            exact mul_le_mul_of_nonneg_left hf_ge hc0.le
          by_cases hreq : r₁ = r₂
          · dsimp only [L₁, L₂]; rw [hreq]; simp
          · have hlt : r₁ < r₂ := lt_of_le_of_ne h12 hreq
            obtain ⟨c, hcI, hc_eq⟩ := exists_deriv_eq_slope (childA_lam c_Lam) hlt
              (contDiff_childA_lam c_Lam).continuous.continuousOn
              (fun r _ => ((contDiff_childA_lam c_Lam).differentiable (by simp) r).differentiableWithinAt)
            have hge := hderiv_ge c ⟨hcI.1.le, hcI.2.le⟩
            rw [hc_eq, le_div_iff₀ (by linarith : 0 < r₂ - r₁)] at hge
            exact hge
        have hL12 : L₁ ≤ L₂ := by nlinarith only [hL_diff, h12, hcmin0]
        -- Difference of `fst (Q (u, 0))` using `Δ₁(e) := fst (tr.H_inv (s2bCollarOutPt (!isB) e w₀ t_c)) - e`!
        set t_c := ε_s + 3 * ε_t0
        let Δ₁ : Euc 2 → Euc 2 := fun e =>
          euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) (‖e‖⁻¹ • e) w₀ t_c) - euc2ProdToEuc4 (‖e‖⁻¹ • e, w₀))
        have hΔ₁_bound : ∀ e : Euc 2, ‖e‖ = 1 →
            ‖Δ₁ e‖ < η_c1 ∧ DifferentiableAt ℝ Δ₁ e ∧ ‖fderiv ℝ Δ₁ e‖ < η_c1 := fun e he => by
          -- Realize `e = rotAngle2D φ (-(‖u‖⁻¹ • u))` for `u := (29/32) • (-rotAngle2D (-φ) e)`!
          set u_e : Euc 2 := (29 / 32 : ℝ) • (-rotAngle2D (-φ) e)
          have hue_n : ‖u_e‖ = 29 / 32 := by
            dsimp only [u_e]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_neg, norm_rotAngle2D, he, mul_one]
          have hrot_e : rotAngle2D φ (-(‖u_e‖⁻¹ • u_e)) = e := by
            dsimp only [u_e]; rw [hue_n, smul_neg, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
              childA_05a2b1_rotAngle2D_add, add_neg_cancel, childA_05a2b1_rotAngle2D_zero]
          set z_e : Euc4 := euc2ProdToEuc4 (u_e, 0)
          have hze_K : z_e ∈ K_ent := hK_u (by rw [hue_n]) (by rw [hue_n]; norm_num)
          obtain ⟨_, hC0_e, hC1_e⟩ := hE_flat z_e hze_K (by rw [childA_05a2b1_fst_euc2Prod, hue_n]; norm_num)
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, hrot_e] at hC0_e hC1_e
          have hΔ1_val : Δ₁ e = euc4FstCLM (childA_flatCollarMap tr τ φ s t_c ε_t1 sgn z_e - euc2ProdToEuc4 (e, w₀)) := by
            dsimp only [Δ₁, childA_flatCollarMap, childA_polarOut, z_e, w₀]
            rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, childA_05a2b1_fst_euc2Prod,
              childA_05a2b1_snd_euc2Prod, hrot_e, he, inv_one, one_smul]
            have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
            have hnt : ‖(1 + t_c) • e‖ = 1 + t_c := by rw [norm_smul, Real.norm_of_nonneg h1t.le, he, mul_one]
            change euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) e w₀ t_c) - euc2ProdToEuc4 (e, w₀)) =
              euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) (‖(1 + t_c) • e‖⁻¹ • ((1 + t_c) • e)) w₀
                (‖(1 + t_c) • e‖ - 1)) - euc2ProdToEuc4 (e, w₀))
            rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
          have hnorm_lt : ‖Δ₁ e‖ < η_c1 := by
            rw [hΔ1_val]; exact (childA_05a2b1_norm_fst_le _).trans_lt hC0_e
          -- `Δ₁ = euc4FstCLM ∘ Δ_big ∘ (fun e => euc2ProdToEuc4 (e, w₀))`!
          let Δ_big : Euc4 → Euc4 := fun q =>
            tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) t_c) -
              euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q)
          let ι_w0 : Euc 2 → Euc4 := fun v => euc2ProdToEuc4 (v, w₀)
          have hι_fd : HasFDerivAt ι_w0 (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)) e :=
            euc2ProdToEuc4CLM.hasFDerivAt.comp e ((hasFDerivAt_id e).prodMk (hasFDerivAt_const w₀ e))
          have hΔbig_diff : DifferentiableAt ℝ Δ_big (ι_w0 e) := by
            have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
            have hpre_eq : childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn z_e =
                euc2ProdToEuc4 ((1 + t_c) • (‖euc4FstCLM (ι_w0 e)‖⁻¹ • euc4FstCLM (ι_w0 e)), euc4SndCLM (ι_w0 e)) := by
              unfold childA_prePolar; dsimp only [z_e, ι_w0, w₀]
              rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, childA_05a2b1_fst_euc2Prod,
                childA_05a2b1_snd_euc2Prod, hrot_e, he, inv_one, one_smul,
                childA_tProf_const (by rw [hue_n]; norm_num)]
            have hmem : euc2ProdToEuc4 ((1 + t_c) • (‖euc4FstCLM (ι_w0 e)‖⁻¹ • euc4FstCLM (ι_w0 e)), euc4SndCLM (ι_w0 e)) ∈ U_H := by
              rw [← hpre_eq]; exact ⟨(hE_extra z_e hze_K).1, (hE_extra z_e hze_K).2.1⟩
            have hev : (fun q => tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) t_c)) =ᶠ[𝓝 (ι_w0 e)]
                fun q => H_out (euc2ProdToEuc4 ((1 + t_c) • (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q), euc4SndCLM q)) := by
              filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds
                (by dsimp only [ι_w0]; rw [childA_05a2b1_fst_euc2Prod, he]; norm_num : (1 / 2 : ℝ) < ‖euc4FstCLM (ι_w0 e)‖)] with q hq
              dsimp only [H_out, childA_polarOut]
              rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod]
              have hqp : 0 < ‖euc4FstCLM q‖ := by linarith
              have hun : ‖‖euc4FstCLM q‖⁻¹ • euc4FstCLM q‖ = 1 := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqp.le), inv_mul_cancel₀ hqp.ne']
              have hnt : ‖(1 + t_c) • (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q)‖ = 1 + t_c := by
                rw [norm_smul, Real.norm_of_nonneg h1t.le, hun, mul_one]
              rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
            have hq_nz : euc4FstCLM (ι_w0 e) ≠ 0 := by
              rw [← norm_pos_iff]; dsimp only [ι_w0]; rw [childA_05a2b1_fst_euc2Prod, he]; norm_num
            have hnorm_q : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖) (ι_w0 e) :=
              (childA_05a2b1_contDiffAt_norm_euc2 hq_nz).comp (ι_w0 e) euc4FstCLM.contDiff.contDiffAt
            have hunit_q : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (ι_w0 e) :=
              (hnorm_q.inv (norm_ne_zero_iff.mpr hq_nz)).smul euc4FstCLM.contDiff.contDiffAt
            have hmap_q : ContDiffAt ℝ ∞ (fun q : Euc4 =>
                euc2ProdToEuc4 ((1 + t_c) • (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q), euc4SndCLM q)) (ι_w0 e) :=
              contDiff_euc2ProdToEuc4.contDiffAt.comp (ι_w0 e) ((hunit_q.const_smul (1 + t_c)).prodMk euc4SndCLM.contDiff.contDiffAt)
            have h1 : ContDiffAt ℝ ∞ (fun q : Euc4 =>
                tr.H_inv (s2bCollarOutPt (!isB) (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q) (euc4SndCLM q) t_c)) (ι_w0 e) :=
              ((hHout_cd.contDiffAt (hUH_open.mem_nhds hmem)).comp (ι_w0 e) hmap_q).congr_of_eventuallyEq
                (show _ =ᶠ[𝓝 (ι_w0 e)] H_out ∘ _ from hev)
            have h2 : ContDiffAt ℝ ∞ (fun q : Euc4 =>
                euc2ProdToEuc4 (‖euc4FstCLM q‖⁻¹ • euc4FstCLM q, euc4SndCLM q)) (ι_w0 e) :=
              contDiff_euc2ProdToEuc4.contDiffAt.comp (ι_w0 e) (hunit_q.prodMk euc4SndCLM.contDiff.contDiffAt)
            exact (h1.sub h2).differentiableAt (by simp)
          have hΔ1_eq : Δ₁ = euc4FstCLM ∘ Δ_big ∘ ι_w0 := by
            funext v; dsimp only [Δ₁, Δ_big, ι_w0, Function.comp_apply]
            rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod]
          have hcomp_fd : HasFDerivAt Δ₁
              (euc4FstCLM.comp ((fderiv ℝ Δ_big (ι_w0 e)).comp
                (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)))) e := by
            rw [hΔ1_eq]; exact euc4FstCLM.hasFDerivAt.comp e (hΔbig_diff.hasFDerivAt.comp e hι_fd)
          refine ⟨hnorm_lt, hcomp_fd.differentiableAt, ?_⟩
          rw [hcomp_fd.fderiv]
          refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ Δ_big (ι_w0 e))) fun v => ?_) hC1_e
          simp only [ContinuousLinearMap.comp_apply]
          have hιv_n : ‖euc2ProdToEuc4 (v, (0 : Euc 2))‖ = ‖v‖ := by
            have hsq := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4 (v, (0 : Euc 2)))
            rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
            nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (v, (0 : Euc 2))), norm_nonneg v]
          calc ‖euc4FstCLM (fderiv ℝ Δ_big (ι_w0 e) (euc2ProdToEuc4 (v, 0)))‖
              ≤ ‖fderiv ℝ Δ_big (ι_w0 e) (euc2ProdToEuc4 (v, 0))‖ := childA_05a2b1_norm_fst_le _
            _ ≤ ‖fderiv ℝ Δ_big (ι_w0 e)‖ * ‖euc2ProdToEuc4 (v, (0 : Euc 2))‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ Δ_big (ι_w0 e)‖ * ‖v‖ := by rw [hιv_n]
        have hΔ₁_lip : ‖Δ₁ e₂ - Δ₁ e₁‖ ≤ 2 * η_c1 * ‖e₂ - e₁‖ :=
          childA_circle_lipschitz hηc1_pos.le (fun e he => (hΔ₁_bound e he).2.1)
            (fun e he => (hΔ₁_bound e he).2.2.le) he1 he2
        -- Evaluate `fst (Q (u_i, 0)) = L_i • e_i + (L_i * α_i) • Δ₁ e_i`!
        set α₁ := 1 - childA_betaStr r₁; set α₂ := 1 - childA_betaStr r₂
        have hα_lip : |α₂ - α₁| ≤ 128 * M_ST * (r₂ - r₁) := by
          have h1 : ‖childA_betaStr r₂ - childA_betaStr r₁‖ ≤ (128 * M_ST) * ‖r₂ - r₁‖ :=
            Convex.norm_image_sub_le_of_norm_deriv_le
              (fun r _ => contDiff_childA_betaStr.differentiable (by simp) r)
              (fun r _ => Real.norm_eq_abs _ ▸ childA_deriv_betaStr_abs_le hMST r) convex_univ trivial trivial
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] at h1
          have hEq : α₂ - α₁ = -(childA_betaStr r₂ - childA_betaStr r₁) := by dsimp only [α₁, α₂]; ring
          rw [hEq, abs_neg]; exact h1
        have hQ_fst_form : ∀ (u : Euc 2) (ha : 29 / 32 ≤ ‖u‖) (hb : ‖u‖ ≤ 15 / 16),
            euc4FstCLM (Q (euc2ProdToEuc4 (u, 0))) =
              childA_lam c_Lam ‖u‖ • rotAngle2D φ (-(‖u‖⁻¹ • u)) +
                (childA_lam c_Lam ‖u‖ * (1 - childA_betaStr ‖u‖)) • Δ₁ (rotAngle2D φ (-(‖u‖⁻¹ • u))) := by
          intro u ha hb
          have hK := hK_u ha (by linarith)
          obtain ⟨hEf, _, _⟩ := hE_flat _ hK (by rw [childA_05a2b1_fst_euc2Prod]; exact hb)
          dsimp only [E] at hEf
          dsimp only [Q, childA_straightEntryMap]
          rw [map_add, map_smul, map_smul, childA_05a2b1_fst_euc2Prod, hEf, childA_05a2b1_fst_euc2Prod]
          dsimp only [childA_prodEntryMap]
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_fst_euc2Prod]
          have hup : 0 < ‖u‖ := by linarith
          have hun : ‖rotAngle2D φ (-(‖u‖⁻¹ • u))‖ = 1 := by
            rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hup.le),
              inv_mul_cancel₀ hup.ne']
          have hΔeq : euc4FstCLM (childA_flatCollarMap tr τ φ s t_c ε_t1 sgn (euc2ProdToEuc4 (u, 0))) =
              rotAngle2D φ (-(‖u‖⁻¹ • u)) + Δ₁ (rotAngle2D φ (-(‖u‖⁻¹ • u))) := by
            dsimp only [Δ₁, childA_flatCollarMap, childA_polarOut, w₀]
            rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, hun, inv_one, one_smul,
              map_sub, childA_05a2b1_fst_euc2Prod]
            have h1t : 0 < 1 + t_c := by linarith [hp.hεs0, hp.hεt0_pos]
            have hnt : ‖(1 + t_c) • rotAngle2D φ (-(‖u‖⁻¹ • u))‖ = 1 + t_c := by
              rw [norm_smul, Real.norm_of_nonneg h1t.le, hun, mul_one]
            change euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB)
              (‖(1 + t_c) • rotAngle2D φ (-(‖u‖⁻¹ • u))‖⁻¹ • ((1 + t_c) • rotAngle2D φ (-(‖u‖⁻¹ • u))))
              (childA_wIn τ s ε_t1 sgn 0)
              (‖(1 + t_c) • rotAngle2D φ (-(‖u‖⁻¹ • u))‖ - 1))) = _
            rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left,
              childA_05a2b1_fst_euc2Prod]
            abel
          rw [hΔeq]; module
        have hF_eq : euc4FstCLM (Q (euc2ProdToEuc4 (u₁, 0))) = euc4FstCLM (Q (euc2ProdToEuc4 (u₂, 0))) :=
          congrArg euc4FstCLM hQeq
        rw [hQ_fst_form u₁ h1a h1b, hQ_fst_form u₂ h2a h2b] at hF_eq
        have hdiff0 : (L₂ - L₁) • e₂ + L₁ • (e₂ - e₁) =
            -((L₂ * α₂ - L₁ * α₁) • Δ₁ e₂ + (L₁ * α₁) • (Δ₁ e₂ - Δ₁ e₁)) := by
          have hsub := sub_eq_zero.mpr hF_eq.symm
          apply eq_neg_of_add_eq_zero_left
          rw [← hsub]; module
        have hpyth := childA_unit_pythagoras (by linarith : 0 ≤ L₁) hL12 he1 he2
        have hα1_b := childA_betaStr_bounds r₁
        have hα2_b := childA_betaStr_bounds r₂
        have hLα_le : |L₂ * α₂ - L₁ * α₁| ≤ (1 + 128 * M_ST / c_min) * (L₂ - L₁) := by
          have h1 : L₂ * α₂ - L₁ * α₁ = (L₂ - L₁) * α₂ + L₁ * (α₂ - α₁) := by ring
          rw [h1]
          have h2 := abs_add_le ((L₂ - L₁) * α₂) (L₁ * (α₂ - α₁))
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ L₂ - L₁), abs_of_nonneg (by linarith : 0 ≤ α₂),
            abs_of_nonneg (by linarith : 0 ≤ L₁)] at h2
          have h3 : (r₂ - r₁) ≤ (L₂ - L₁) / c_min := (le_div_iff₀ hcmin0).mpr (by linarith)
          have h4 : 128 * M_ST * (r₂ - r₁) ≤ (128 * M_ST / c_min) * (L₂ - L₁) := by
            have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 128 * M_ST)
            linarith [show (128 * M_ST) * ((L₂ - L₁) / c_min) = (128 * M_ST / c_min) * (L₂ - L₁) by ring]
          have hα2_le1 : α₂ ≤ 1 := by dsimp only [α₂]; linarith [hα2_b.1]
          have hL1_nn : 0 ≤ L₁ := by linarith [hL1_b.1, hc_le]
          have hL1_le1 : L₁ ≤ 1 := hL1_b.2
          have h1_part : (L₂ - L₁) * α₂ ≤ (L₂ - L₁) * 1 :=
            mul_le_mul_of_nonneg_left hα2_le1 (sub_nonneg.mpr hL12)
          have h2_part : L₁ * |α₂ - α₁| ≤ 1 * ((128 * M_ST / c_min) * (L₂ - L₁)) :=
            mul_le_mul hL1_le1 (hα_lip.trans h4) (abs_nonneg _) zero_le_one
          linarith only [h2, h1_part, h2_part]
        have hrhs : ‖(L₂ - L₁) • e₂ + L₁ • (e₂ - e₁)‖ ≤
            (1 + 128 * M_ST / c_min) * η_c1 * (L₂ - L₁) + 2 * η_c1 * ‖e₂ - e₁‖ := by
          rw [hdiff0, norm_neg]
          have htri := norm_add_le ((L₂ * α₂ - L₁ * α₁) • Δ₁ e₂) ((L₁ * α₁) • (Δ₁ e₂ - Δ₁ e₁))
          have ha : ‖(L₂ * α₂ - L₁ * α₁) • Δ₁ e₂‖ ≤ (1 + 128 * M_ST / c_min) * η_c1 * (L₂ - L₁) := by
            rw [norm_smul, Real.norm_eq_abs]
            have h := mul_le_mul hLα_le (hΔ₁_bound e₂ he2).1.le (norm_nonneg _) (by positivity)
            linarith [show (1 + 128 * M_ST / c_min) * (L₂ - L₁) * η_c1 = (1 + 128 * M_ST / c_min) * η_c1 * (L₂ - L₁) by ring]
          have hb : ‖(L₁ * α₁) • (Δ₁ e₂ - Δ₁ e₁)‖ ≤ 2 * η_c1 * ‖e₂ - e₁‖ := by
            have hL1_nn : 0 ≤ L₁ := by linarith [hL1_b.1, hc_le]
            have hα1_nn : 0 ≤ α₁ := by dsimp only [α₁]; linarith [hα1_b.2]
            have hα1_le : α₁ ≤ 1 := by dsimp only [α₁]; linarith [hα1_b.1]
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hL1_nn hα1_nn)]
            have hLα1 : L₁ * α₁ ≤ 1 := by nlinarith only [hL1_nn, hL1_b.2, hα1_nn, hα1_le]
            nlinarith only [hLα1, hΔ₁_lip, norm_nonneg (Δ₁ e₂ - Δ₁ e₁), hL1_nn, hα1_nn]
          linarith
        have hcoef1 : (1 + 128 * M_ST / c_min) * η_c1 ≤ 1 / 8 := by
          have hpos : 0 < c_min + 128 * M_ST := by positivity
          have hEq : 1 + 128 * M_ST / c_min = (c_min + 128 * M_ST) / c_min := by
            field_simp [hcmin0.ne']
          rw [hEq]
          have h := mul_le_mul_of_nonneg_left hη_cmin (by positivity : 0 ≤ (c_min + 128 * M_ST) / c_min)
          have hsimp : ((c_min + 128 * M_ST) / c_min) * (c_min / (8 * (c_min + 128 * M_ST))) = 1 / 8 := by
            field_simp [hcmin0.ne', hpos.ne']
          linarith
        have hL1_half : 1 / 2 ≤ L₁ := by linarith [hL1_b.1]
        have hL_zero : L₂ - L₁ = 0 := by nlinarith only [hpyth, hrhs, hcoef1, hη_32, hL1_half, hL12, norm_nonneg (e₂ - e₁)]
        have he_zero : ‖e₂ - e₁‖ = 0 := by nlinarith only [hpyth, hrhs, hcoef1, hη_32, hL1_half, hL12, norm_nonneg (e₂ - e₁)]
        have hr_eq : r₁ = r₂ := by nlinarith only [hL_diff, hL_zero, hcmin0, h12]
        have he_eq : e₁ = e₂ := (sub_eq_zero.mp (norm_eq_zero.mp he_zero)).symm
        have hneg_eq : -(r₁⁻¹ • u₁) = -(r₂⁻¹ • u₂) := by
          have h := congrArg (rotAngle2D (-φ)) he_eq
          dsimp only [e₁, e₂] at h
          rwa [childA_05a2b1_rotAngle2D_add, childA_05a2b1_rotAngle2D_add, neg_add_cancel,
            childA_05a2b1_rotAngle2D_zero, childA_05a2b1_rotAngle2D_zero] at h
        have hsmul_eq : r₁⁻¹ • u₁ = r₁⁻¹ • u₂ := by rw [← hr_eq] at hneg_eq; exact neg_injective hneg_eq
        exact smul_right_injective (Euc 2) (inv_pos.mpr hr1p).ne' hsmul_eq
      intro u₁ hu₁ u₂ hu₂ hEq
      rcases le_total ‖u₁‖ ‖u₂‖ with h | h
      · exact hWlog hu₁.1 hu₁.2 hu₂.1 hu₂.2 h hEq
      · exact (hWlog hu₂.1 hu₂.2 hu₁.1 hu₁.2 h hEq.symm).symm
    -- Sub-proof 9b: Injectivity on `[235/256, 1]` (`Q = E`, via `ρ_v` 3-term telescope + Pythagoras!).
    have hInj_hi : Set.InjOn (fun u : Euc 2 => Q (euc2ProdToEuc4 (u, 0)))
        {u : Euc 2 | 235 / 256 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
      have hWlog : ∀ {u₁ u₂ : Euc 2},
          235 / 256 ≤ ‖u₁‖ → ‖u₁‖ ≤ 1 → 235 / 256 ≤ ‖u₂‖ → ‖u₂‖ ≤ 1 →
          ‖u₁‖ ≤ ‖u₂‖ → Q (euc2ProdToEuc4 (u₁, 0)) = Q (euc2ProdToEuc4 (u₂, 0)) → u₁ = u₂ := by
        intro u₁ u₂ h1a h1b h2a h2b h12 hQeq
        dsimp only [Q] at hQeq
        rw [childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (by rw [childA_05a2b1_fst_euc2Prod]; exact h1a),
          childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam (by rw [childA_05a2b1_fst_euc2Prod]; exact h2a)] at hQeq
        set r₁ := ‖u₁‖; set r₂ := ‖u₂‖
        have hr1p : 0 < r₁ := by linarith
        have hr2p : 0 < r₂ := by linarith
        set e₁ : Euc 2 := rotAngle2D φ (-(r₁⁻¹ • u₁))
        set e₂ : Euc 2 := rotAngle2D φ (-(r₂⁻¹ • u₂))
        have he1 : ‖e₁‖ = 1 := by
          dsimp only [e₁]; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1p.le),
            inv_mul_cancel₀ hr1p.ne']
        have he2 : ‖e₂‖ = 1 := by
          dsimp only [e₂]; rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2p.le),
            inv_mul_cancel₀ hr2p.ne']
        set L₁ := childA_lam c_Lam r₁; set L₂ := childA_lam c_Lam r₂
        set t₁ := childA_tProf ε_s ε_t0 r₁ 0; set t₂ := childA_tProf ε_s ε_t0 r₂ 0
        have hL1_b := childA_lam_bounds hc0 (by linarith) h1b
        have hL2_b := childA_lam_bounds hc0 (by linarith) h2b
        have hL12 : L₁ ≤ L₂ := by
          have hmono : Monotone (childA_lam c_Lam) :=
            monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp)) (fun r => deriv_childA_lam_nonneg hc0 r)
          exact hmono h12
        have ht12 : t₂ ≤ t₁ := by
          have hanti : AntitoneOn (fun r => childA_tProf ε_s ε_t0 r 0) (Set.Icc (0 : ℝ) 1) :=
            antitoneOn_of_deriv_nonpos (convex_Icc _ _)
              ((contDiff_childA_tProf ε_s ε_t0).comp (contDiff_id.prodMk contDiff_const)).continuous.continuousOn
              (fun r _ => (((contDiff_childA_tProf ε_s ε_t0).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r).differentiableWithinAt)
              (fun r hr => deriv_childA_tProf_r_nonpos hp.hεt0_pos (by rw [interior_Icc] at hr; exact hr.2.le) 0)
          exact hanti ⟨by linarith, h1b⟩ ⟨by linarith, h2b⟩ h12
        have ht1_b := childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le h1b 0
        have ht2_b := childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le h2b 0
        have ht1_pos : 0 < t₁ := by linarith [hp.hεs0]
        have ht2_pos : 0 < t₂ := by linarith [hp.hεs0]
        -- Helper: `q(e, t) := euc2ProdToEuc4 ((1 + t) • e, w₀) ∈ K_H` for `‖e‖ = 1` and `0 ≤ t ≤ δ_S`.
        let qOf : Euc 2 → ℝ → Euc4 := fun e t => euc2ProdToEuc4 ((1 + t) • e, w₀)
        have hqOf_KH : ∀ (e : Euc 2) (t : ℝ), ‖e‖ = 1 → 0 ≤ t → t ≤ δ_S → qOf e t ∈ K_H := fun e t he ht0 htS => by
          have hn : ‖(1 + t) • e‖ = 1 + t := by rw [norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one]
          exact ⟨by dsimp only [qOf]; rw [childA_05a2b1_fst_euc2Prod, hn]; linarith,
            by dsimp only [qOf]; rw [childA_05a2b1_fst_euc2Prod, hn]; linarith [hδS_H4],
            by dsimp only [qOf]; rw [childA_05a2b1_snd_euc2Prod]; linarith [hw₀_lt]⟩
        have hqOf_KΨ : ∀ (s : ℝ) (e : Euc 2) (t : ℝ), 1 - δ_S ≤ s → s ≤ 1 → ‖e‖ = 1 → 0 ≤ t → t ≤ δ_S →
            (s, qOf e t) ∈ K_Ψ := fun s e t hs0 hs1 he ht0 htS => by
          have hn : ‖(1 + t) • e‖ = 1 + t := by rw [norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one]
          exact ⟨⟨hs0, hs1⟩,
            by dsimp only [qOf]; rw [childA_05a2b1_fst_euc2Prod, hn]; linarith,
            by dsimp only [qOf]; rw [childA_05a2b1_fst_euc2Prod, hn]; linarith,
            by dsimp only [qOf]; rw [childA_05a2b1_snd_euc2Prod]; linarith [hw₀_lt]⟩
        -- Step 9b.1: Relate `E (u_i, 0)` to `Ψ_map (L_i, qOf e_i t_i)`.
        have hE_eq_Ψ : ∀ (u : Euc 2) (ha : 235 / 256 ≤ ‖u‖) (hb : ‖u‖ ≤ 1),
            E (euc2ProdToEuc4 (u, 0)) =
              Ψ_map (childA_lam c_Lam ‖u‖, qOf (rotAngle2D φ (-(‖u‖⁻¹ • u))) (childA_tProf ε_s ε_t0 ‖u‖ 0)) := by
          intro u ha hb
          dsimp only [E, childA_entryMap, Ψ_map, H_out, qOf, childA_prePolar, w₀]
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod]
        -- Step 9b.2: Pythagoras on `fst (E (u₁, 0)) = fst (E (u₂, 0))` gives `(1/4)(L₂-L₁) + (1/8)‖e₂-e₁‖ ≤ M_H*(t₁-t₂)`!
        have hPyth_bound : (1 / 4 : ℝ) * (L₂ - L₁) + (1 / 8 : ℝ) * ‖e₂ - e₁‖ ≤ M_H * (t₁ - t₂) := by
          have hFst_eq : L₁ • euc4FstCLM (H_out (qOf e₁ t₁)) = L₂ • euc4FstCLM (H_out (qOf e₂ t₂)) := by
            have h := congrArg euc4FstCLM hQeq
            dsimp only [E] at hE_eq_Ψ
            rw [hE_eq_Ψ u₁ h1a h1b, hE_eq_Ψ u₂ h2a h2b] at h
            dsimp only [Ψ_map] at h
            rwa [childA_05a2b1_fst_euc2Prod, childA_05a2b1_fst_euc2Prod] at h
          let Δ₁_t2 : Euc 2 → Euc 2 := fun e => euc4FstCLM (H_out (qOf e t₂)) - e
          have ht2_δS : t₂ ≤ δ_S := ht2_b.2.trans hε_δS.le
          have ht1_δS : t₁ ≤ δ_S := ht1_b.2.trans hε_δS.le
          -- (i) `‖Δ₁_t2 e₂‖ < η_c1 ≤ 1/32` from `hE_extra (u₂, 0)`.
          have hΔ2_le : ‖Δ₁_t2 e₂‖ ≤ 1 / 32 := by
            have hK2 := hK_u (by linarith) h2b
            have hC0_2 := (hE_extra _ hK2).2.2.1
            rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod] at hC0_2
            have hH_eq : H_out (qOf e₂ t₂) = tr.H_inv (s2bCollarOutPt (!isB) e₂ w₀ t₂) := by
              dsimp only [H_out, childA_polarOut, qOf]
              rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod]
              have h1t : 0 < 1 + t₂ := by linarith
              have hnt : ‖(1 + t₂) • e₂‖ = 1 + t₂ := by rw [norm_smul, Real.norm_of_nonneg h1t.le, he2, mul_one]
              rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
            have hΔ_eq : Δ₁_t2 e₂ = euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) e₂ w₀ t₂) - euc2ProdToEuc4 (e₂, w₀)) := by
              dsimp only [Δ₁_t2]; rw [hH_eq, map_sub, childA_05a2b1_fst_euc2Prod]
            rw [hΔ_eq]
            exact ((childA_05a2b1_norm_fst_le _).trans_lt hC0_2).le.trans hη_32
          -- (ii) `‖Δ₁_t2 e₂ - Δ₁_t2 e₁‖ ≤ (1/8) * ‖e₂ - e₁‖` via `U_tan` (`d_tan < 1/32`) along the unit circle arc!
          have hΔ_lip : ‖Δ₁_t2 e₂ - Δ₁_t2 e₁‖ ≤ (1 / 8 : ℝ) * ‖e₂ - e₁‖ := by
            obtain ⟨α, hrot, hα_le⟩ := childA_arc_between_unit he1 he2
            let γ : ℝ → Euc 2 := fun s => Δ₁_t2 (rotAngle2D s e₁)
            have hγ_d : ∀ s : ℝ, HasDerivAt γ
                (euc4FstCLM (fderiv ℝ H_out (qOf (rotAngle2D s e₁) t₂) (v_tan (qOf (rotAngle2D s e₁) t₂))) -
                  rot90CLM (rotAngle2D s e₁)) s := fun s => by
              set es := rotAngle2D s e₁
              have hes : ‖es‖ = 1 := by dsimp only [es]; rw [norm_rotAngle2D, he1]
              have hqKH := hqOf_KH es t₂ hes ht2_pos.le ht2_δS
              have hHdiff : DifferentiableAt ℝ H_out (qOf es t₂) :=
                (hHout_cd.contDiffAt (hUH_open.mem_nhds (hKH_sub_UH hqKH))).differentiableAt (by simp)
              have he_d : HasDerivAt (fun s' => rotAngle2D s' e₁) (rot90CLM es) s := by
                rw [hrot90_apply]; exact childA_05a2b1_hasDerivAt_rotAngle2D_at e₁ s
              have hq_d : HasDerivAt (fun s' => qOf (rotAngle2D s' e₁) t₂) (v_tan (qOf es t₂)) s := by
                have h1 : HasDerivAt (fun s' => (1 + t₂) • rotAngle2D s' e₁) ((1 + t₂) • rot90CLM es) s :=
                  he_d.const_smul (1 + t₂)
                have hv_eq : v_tan (qOf es t₂) = euc2ProdToEuc4 ((1 + t₂) • rot90CLM es, 0) := by
                  dsimp only [v_tan, qOf]
                  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
                    ContinuousLinearMap.comp_apply, zero_apply,
                    childA_05a2b1_fst_euc2Prod, map_smul]; rfl
                rw [hv_eq]
                exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt s (h1.prodMk (hasDerivAt_const s w₀))
              exact (euc4FstCLM.hasFDerivAt.comp_hasDerivAt s (hHdiff.hasFDerivAt.comp_hasDerivAt s hq_d)).sub he_d
            have hγ_norm : ∀ s : ℝ, ‖deriv γ s‖ ≤ 1 / 16 := fun s => by
              rw [(hγ_d s).deriv]
              set es := rotAngle2D s e₁
              have hes : ‖es‖ = 1 := by dsimp only [es]; rw [norm_rotAngle2D, he1]
              have hq_Utan : qOf es t₂ ∈ U_tan := by
                refine hδtan_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (es, w₀),
                  ⟨by rw [childA_05a2b1_fst_euc2Prod, hes], by rw [childA_05a2b1_snd_euc2Prod]; linarith [hw₀_lt]⟩, ?_⟩)
                rw [dist_eq_norm]
                have hsub : qOf es t₂ - euc2ProdToEuc4 (es, w₀) = euc2ProdToEuc4 (t₂ • es, 0) := by
                  dsimp only [qOf]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4] <;> ring
                rw [hsub]
                have hsq := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4 (t₂ • es, 0))
                rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, norm_zero, zero_pow two_ne_zero, add_zero,
                  norm_smul, Real.norm_of_nonneg ht2_pos.le, hes, mul_one] at hsq
                have hnorm_eq : ‖euc2ProdToEuc4 (t₂ • es, (0 : Euc 2))‖ = t₂ := by
                  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (t₂ • es, (0 : Euc 2))), ht2_pos]
                linarith [hδS_tan]
              have hdtan_lt : d_tan (qOf es t₂) < 1 / 32 := hq_Utan.2
              have hrot_n : ‖rot90CLM es‖ = 1 := by
                rw [hrot90_apply]
                have hsq : ‖(WithLp.toLp 2 ![-es 1, es 0] : Euc 2)‖ ^ 2 = ‖es‖ ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
                  simp [Real.norm_eq_abs, sq_abs]; ring
                rw [hes] at hsq; nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![-es 1, es 0] : Euc 2)]
              have hsplit : euc4FstCLM (fderiv ℝ H_out (qOf es t₂) (v_tan (qOf es t₂))) - rot90CLM es =
                  (euc4FstCLM (fderiv ℝ H_out (qOf es t₂) (v_tan (qOf es t₂))) - rot90CLM (euc4FstCLM (qOf es t₂))) +
                  t₂ • rot90CLM es := by
                dsimp only [qOf]; rw [childA_05a2b1_fst_euc2Prod, map_smul]; module
              rw [hsplit]
              have htri := norm_add_le
                (euc4FstCLM (fderiv ℝ H_out (qOf es t₂) (v_tan (qOf es t₂))) - rot90CLM (euc4FstCLM (qOf es t₂)))
                (t₂ • rot90CLM es)
              rw [norm_smul, Real.norm_of_nonneg ht2_pos.le, hrot_n, mul_one] at htri
              change ‖euc4FstCLM (fderiv ℝ H_out (qOf es t₂) (v_tan (qOf es t₂))) -
                rot90CLM (euc4FstCLM (qOf es t₂))‖ < 1 / 32 at hdtan_lt
              linarith [hδS_32]
            have hlip : ‖γ α - γ 0‖ ≤ (1 / 16 : ℝ) * ‖α - 0‖ :=
              Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hγ_d s).differentiableAt)
                (fun s _ => hγ_norm s) convex_univ trivial trivial
            have hγ0 : γ 0 = Δ₁_t2 e₁ := by dsimp only [γ]; rw [childA_05a2b1_rotAngle2D_zero]
            have hγα : γ α = Δ₁_t2 e₂ := by dsimp only [γ]; rw [hrot]
            rw [hγ0, hγα, sub_zero, Real.norm_eq_abs] at hlip
            linarith
          -- (iii) `‖fst (H_out (qOf e₁ t₁)) - fst (H_out (qOf e₁ t₂))‖ ≤ M_H * (t₁ - t₂)` via MVT in `t`!
          have hH_t_lip : ‖euc4FstCLM (H_out (qOf e₁ t₁)) - euc4FstCLM (H_out (qOf e₁ t₂))‖ ≤ M_H * (t₁ - t₂) := by
            let κ : ℝ → Euc4 := fun t => H_out (qOf e₁ t)
            have hκ_d : ∀ t ∈ Set.Icc t₂ t₁,
                HasDerivAt κ (fderiv ℝ H_out (qOf e₁ t) (euc2ProdToEuc4 (e₁, 0))) t := fun t ht => by
              have hqKH := hqOf_KH e₁ t he1 (by linarith [ht.1]) (by linarith [ht.2, ht1_δS])
              have hHdiff : DifferentiableAt ℝ H_out (qOf e₁ t) :=
                (hHout_cd.contDiffAt (hUH_open.mem_nhds (hKH_sub_UH hqKH))).differentiableAt (by simp)
              have hq_d : HasDerivAt (fun t' : ℝ => qOf e₁ t') (euc2ProdToEuc4 (e₁, 0)) t := by
                have h1 : HasDerivAt (fun t' : ℝ => (1 + t') • e₁) e₁ t := by
                  simpa [one_smul] using ((hasDerivAt_id' t).const_add (1 : ℝ)).smul_const e₁
                exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt t (h1.prodMk (hasDerivAt_const t w₀))
              exact hHdiff.hasFDerivAt.comp_hasDerivAt t hq_d
            have hκ_n : ∀ t ∈ Set.Icc t₂ t₁, ‖deriv κ t‖ ≤ M_H := fun t ht => by
              rw [(hκ_d t ht).deriv]
              have hqKH := hqOf_KH e₁ t he1 (by linarith [ht.1]) (by linarith [ht.2, ht1_δS])
              have he1_n : ‖euc2ProdToEuc4 (e₁, (0 : Euc 2))‖ = 1 := by
                have hsq := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4 (e₁, (0 : Euc 2)))
                rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, he1, norm_zero,
                  zero_pow two_ne_zero, add_zero] at hsq
                nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (e₁, (0 : Euc 2)))]
              calc ‖fderiv ℝ H_out (qOf e₁ t) (euc2ProdToEuc4 (e₁, 0))‖
                  ≤ ‖fderiv ℝ H_out (qOf e₁ t)‖ * ‖euc2ProdToEuc4 (e₁, (0 : Euc 2))‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ = ‖fderiv ℝ H_out (qOf e₁ t)‖ := by rw [he1_n, mul_one]
                _ ≤ M_H := (hMH0 _ hqKH).trans (le_max_right _ _)
            have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
              (fun t ht => (hκ_d t ht).differentiableAt) hκ_n (convex_Icc _ _)
              ⟨le_rfl, ht12⟩ ⟨ht12, le_rfl⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht12)] at hlip
            rw [← map_sub]
            exact (childA_05a2b1_norm_fst_le _).trans hlip
          -- (iv) Combine via `childA_unit_pythagoras`!
          have hvec_id : (L₂ - L₁) • e₂ + L₁ • (e₂ - e₁) =
              L₁ • (euc4FstCLM (H_out (qOf e₁ t₁)) - euc4FstCLM (H_out (qOf e₁ t₂))) -
                ((L₂ - L₁) • Δ₁_t2 e₂ + L₁ • (Δ₁_t2 e₂ - Δ₁_t2 e₁)) := by
            have h0 : L₂ • (e₂ + Δ₁_t2 e₂) -
                L₁ • (e₁ + Δ₁_t2 e₁ + (euc4FstCLM (H_out (qOf e₁ t₁)) - euc4FstCLM (H_out (qOf e₁ t₂)))) = 0 := by
              have hL2 : e₂ + Δ₁_t2 e₂ = euc4FstCLM (H_out (qOf e₂ t₂)) := by dsimp only [Δ₁_t2]; abel
              have hL1 : e₁ + Δ₁_t2 e₁ + (euc4FstCLM (H_out (qOf e₁ t₁)) - euc4FstCLM (H_out (qOf e₁ t₂))) =
                  euc4FstCLM (H_out (qOf e₁ t₁)) := by dsimp only [Δ₁_t2]; abel
              rw [hL2, hL1, hFst_eq, sub_self]
            apply sub_eq_zero.mp
            rw [← h0]; module
          have hpyth := childA_unit_pythagoras (by linarith [hL1_b.1] : 0 ≤ L₁) hL12 he1 he2
          have hL1_half : 1 / 2 ≤ L₁ := by linarith [hL1_b.1]
          have hrhs : ‖(L₂ - L₁) • e₂ + L₁ • (e₂ - e₁)‖ ≤
              M_H * (t₁ - t₂) + (1 / 32 : ℝ) * (L₂ - L₁) + (1 / 8 : ℝ) * ‖e₂ - e₁‖ := by
            rw [hvec_id]
            have ht1 := norm_sub_le
              (L₁ • (euc4FstCLM (H_out (qOf e₁ t₁)) - euc4FstCLM (H_out (qOf e₁ t₂))))
              ((L₂ - L₁) • Δ₁_t2 e₂ + L₁ • (Δ₁_t2 e₂ - Δ₁_t2 e₁))
            have ht2 := norm_add_le ((L₂ - L₁) • Δ₁_t2 e₂) (L₁ • (Δ₁_t2 e₂ - Δ₁_t2 e₁))
            have ha : ‖L₁ • (euc4FstCLM (H_out (qOf e₁ t₁)) - euc4FstCLM (H_out (qOf e₁ t₂)))‖ ≤ M_H * (t₁ - t₂) := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              nlinarith only [hH_t_lip, hL1_b.2, hL1_half, norm_nonneg (euc4FstCLM (H_out (qOf e₁ t₁)) - euc4FstCLM (H_out (qOf e₁ t₂)))]
            have hb : ‖(L₂ - L₁) • Δ₁_t2 e₂‖ ≤ (1 / 32 : ℝ) * (L₂ - L₁) := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              nlinarith only [hΔ2_le, hL12]
            have hc : ‖L₁ • (Δ₁_t2 e₂ - Δ₁_t2 e₁)‖ ≤ (1 / 8 : ℝ) * ‖e₂ - e₁‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              nlinarith only [hΔ_lip, hL1_b.2, hL1_half, norm_nonneg (Δ₁_t2 e₂ - Δ₁_t2 e₁)]
            linarith
          nlinarith only [hpyth, hrhs, hL1_half, hL12, norm_nonneg (e₂ - e₁)]
        -- Step 9b.3: `ρ_v` 3-term telescope on `ρ_v (Ψ_map (L₁, qOf e₁ t₁)) = ρ_v (Ψ_map (L₂, qOf e₂ t₂))`!
        let gρ : ℝ → Euc 2 → ℝ → ℝ := fun s e t => ρ_v (Ψ_map (s, qOf e t))
        have hgρ_eq : gρ L₁ e₁ t₁ = gρ L₂ e₂ t₂ := by
          dsimp only [gρ]
          dsimp only [E] at hE_eq_Ψ
          rw [← hE_eq_Ψ u₁ h1a h1b, ← hE_eq_Ψ u₂ h2a h2b, hQeq]
        have hgρ_deriv_s : ∀ (s : ℝ) (e : Euc 2) (t : ℝ), 1 - δ_S ≤ s → s ≤ 1 → ‖e‖ = 1 → 0 ≤ t → t ≤ δ_S →
            HasDerivAt (fun s' => gρ s' e t) (ψ_rad (s, qOf e t)) s := fun s e t hs0 hs1 he ht0 htS => by
          have hm : (s, qOf e t) ∈ U_Ψ := hKΨ_sub (hqOf_KΨ s e t hs0 hs1 he ht0 htS)
          have hlin : HasDerivAt (fun s' : ℝ => Ψ_map (s', qOf e t))
              (euc2ProdToEuc4 (euc4FstCLM (H_out (qOf e t)), 0)) s := by
            have h1 : HasDerivAt (fun s' : ℝ => s' • euc4FstCLM (H_out (qOf e t))) (euc4FstCLM (H_out (qOf e t))) s := by
              have := (hasDerivAt_id s).smul_const (euc4FstCLM (H_out (qOf e t)))
              rwa [one_smul] at this
            exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt s
              (h1.prodMk (hasDerivAt_const s (euc4SndCLM (H_out (qOf e t)))))
          have hρ_diff : DifferentiableAt ℝ ρ_v (Ψ_map (s, qOf e t)) :=
            (hρv_cd.contDiffAt (tr.hW_open.mem_nhds (hδW_rad _ hm.2).1)).differentiableAt (by simp)
          have hcomp := hρ_diff.hasFDerivAt.comp_hasDerivAt s hlin
          have hsp : 0 < s := by linarith [hδS_32]
          have hdir : euc2ProdToEuc4 (euc4FstCLM (Ψ_map (s, qOf e t)), (0 : Euc 2)) =
              s • euc2ProdToEuc4 (euc4FstCLM (H_out (qOf e t)), 0) := by
            dsimp only [Ψ_map]; rw [childA_05a2b1_fst_euc2Prod]
            ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
          have hval : fderiv ℝ ρ_v (Ψ_map (s, qOf e t)) (euc2ProdToEuc4 (euc4FstCLM (H_out (qOf e t)), 0)) =
              ψ_rad (s, qOf e t) := by
            dsimp only [ψ_rad, radDir]
            rw [hdir, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hsp.ne']
          rwa [hval] at hcomp
        have hgρ_at_one : ∀ (e : Euc 2) (t : ℝ), ‖e‖ = 1 → 0 < t → t ≤ δ_S →
            gρ 1 e t = (1 + t) ^ 2 - 1 := fun e t he ht0 htS => by
          dsimp only [gρ, ρ_v, Ψ_map, H_out]
          rw [one_smul]
          change ‖torusThickInvV (tr.H (euc2ProdToEuc4 (euc4ToEuc2Prod (tr.H_inv (childA_polarOut isB (qOf e t))))))‖ ^ 2 - 1 = _
          rw [euc2ProdToEuc4_euc4ToEuc2Prod]
          have hqKH := hqOf_KH e t he ht0.le htS
          have hqUH := hKH_sub_UH hqKH
          rw [tr.hH_right _ hqUH.2, childA_polarOut_norm_torusThickInvV isB hqUH.1]
          dsimp only [qOf]; rw [childA_05a2b1_fst_euc2Prod, norm_smul, Real.norm_of_nonneg (by linarith), he, mul_one]
        -- Term A: `gρ L₁ e₁ t₁ - gρ L₂ e₁ t₁ ≥ 0` (since `ψ_rad < 0` on `K_Ψ`!).
        have hTermA : 0 ≤ gρ L₁ e₁ t₁ - gρ L₂ e₁ t₁ := by
          have hanti : AntitoneOn (fun s => gρ s e₁ t₁) (Set.Icc L₁ L₂) :=
            antitoneOn_of_deriv_nonpos (convex_Icc _ _)
              (fun s hs => (hgρ_deriv_s s e₁ t₁ (by linarith [hs.1, hL1_b.1, hc_δS]) (by linarith [hs.2, hL2_b.2])
                he1 ht1_pos.le (ht1_b.2.trans hε_δS.le)).continuousAt.continuousWithinAt)
              (fun s hs => by
                rw [interior_Icc] at hs
                exact (hgρ_deriv_s s e₁ t₁ (by linarith [hs.1.le, hL1_b.1, hc_δS]) (by linarith [hs.2.le, hL2_b.2])
                  he1 ht1_pos.le (ht1_b.2.trans hε_δS.le)).differentiableAt.differentiableWithinAt)
              (fun s hs => by
                rw [interior_Icc] at hs
                have hm := hKΨ_sub (hqOf_KΨ s e₁ t₁ (by linarith [hs.1, hL1_b.1, hc_δS]) (by linarith [hs.2, hL2_b.2])
                  he1 ht1_pos.le (ht1_b.2.trans hε_δS.le))
                rw [(hgρ_deriv_s s e₁ t₁ (by linarith [hs.1, hL1_b.1, hc_δS]) (by linarith [hs.2, hL2_b.2])
                  he1 ht1_pos.le (ht1_b.2.trans hε_δS.le)).deriv]
                dsimp only [ψ_rad]
                have hs_pos : (1 / 2 : ℝ) < s := hm.1.1
                exact div_nonpos_of_nonpos_of_nonneg (hδW_rad _ hm.2).2.le (by linarith))
          linarith [hanti ⟨le_rfl, hL12⟩ ⟨hL12, le_rfl⟩ hL12]
        -- Term B: `gρ L₂ e₁ t₁ - gρ L₂ e₁ t₂ ≥ (2 - (1 - L₂) * M_ψ) * (t₁ - t₂)`!
        have hTermB : (2 - (1 - L₂) * M_ψ) * (t₁ - t₂) ≤ gρ L₂ e₁ t₁ - gρ L₂ e₁ t₂ := by
          let k : ℝ → ℝ := fun s => gρ s e₁ t₁ - gρ s e₁ t₂
          have hk1 : (2 : ℝ) * (t₁ - t₂) ≤ k 1 := by
            dsimp only [k]; rw [hgρ_at_one e₁ t₁ he1 ht1_pos (ht1_b.2.trans hε_δS.le),
              hgρ_at_one e₁ t₂ he1 ht2_pos (ht2_b.2.trans hε_δS.le)]
            nlinarith only [ht1_pos, ht2_pos, ht12]
          have hk_d : ∀ s ∈ Set.Icc L₂ 1, HasDerivAt k (ψ_rad (s, qOf e₁ t₁) - ψ_rad (s, qOf e₁ t₂)) s := fun s hs =>
            (hgρ_deriv_s s e₁ t₁ (by linarith [hs.1, hL2_b.1, hc_δS]) hs.2 he1 ht1_pos.le (ht1_b.2.trans hε_δS.le)).sub
              (hgρ_deriv_s s e₁ t₂ (by linarith [hs.1, hL2_b.1, hc_δS]) hs.2 he1 ht2_pos.le (ht2_b.2.trans hε_δS.le))
          have hk_bound : ∀ s ∈ Set.Icc L₂ 1, ‖deriv k s‖ ≤ M_ψ * (t₁ - t₂) := fun s hs => by
            rw [(hk_d s hs).deriv, Real.norm_eq_abs]
            let φ_t : ℝ → ℝ := fun t => ψ_rad (s, qOf e₁ t)
            have hφ_d : ∀ t ∈ Set.Icc t₂ t₁, HasDerivAt φ_t
                (fderiv ℝ ψ_rad (s, qOf e₁ t) (0, euc2ProdToEuc4 (e₁, 0))) t := fun t ht => by
              have hm : (s, qOf e₁ t) ∈ U_Ψ := hKΨ_sub (hqOf_KΨ s e₁ t (by linarith [hs.1, hL2_b.1, hc_δS]) hs.2
                he1 (by linarith [ht.1]) (by linarith [ht.2, ht1_b.2, hε_δS]))
              have hdiff := (hψ_cd.contDiffAt (hUΨ_open.mem_nhds hm)).differentiableAt (by simp)
              have hq_d : HasDerivAt (fun t' : ℝ => (s, qOf e₁ t')) (0, euc2ProdToEuc4 (e₁, 0)) t := by
                have h1 : HasDerivAt (fun t' : ℝ => (1 + t') • e₁) e₁ t := by
                  simpa [one_smul] using ((hasDerivAt_id' t).const_add (1 : ℝ)).smul_const e₁
                exact (hasDerivAt_const t s).prodMk (euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt t
                  (h1.prodMk (hasDerivAt_const t w₀)))
              exact hdiff.hasFDerivAt.comp_hasDerivAt t hq_d
            have hlip : ‖φ_t t₁ - φ_t t₂‖ ≤ M_ψ * ‖t₁ - t₂‖ :=
              Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hφ_d t ht).differentiableAt)
                (fun t ht => by
                  rw [(hφ_d t ht).deriv]
                  have hmemK := hqOf_KΨ s e₁ t (by linarith [hs.1, hL2_b.1, hc_δS]) hs.2
                    he1 (by linarith [ht.1]) (by linarith [ht.2, ht1_b.2, hε_δS])
                  have hdir_n : ‖((0 : ℝ), euc2ProdToEuc4 (e₁, (0 : Euc 2)))‖ = 1 := by
                    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
                    have hsq := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4 (e₁, (0 : Euc 2)))
                    rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, he1, norm_zero,
                      zero_pow two_ne_zero, add_zero] at hsq
                    nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (e₁, (0 : Euc 2)))]
                  calc ‖fderiv ℝ ψ_rad (s, qOf e₁ t) (0, euc2ProdToEuc4 (e₁, 0))‖
                      ≤ ‖fderiv ℝ ψ_rad (s, qOf e₁ t)‖ * ‖((0 : ℝ), euc2ProdToEuc4 (e₁, (0 : Euc 2)))‖ :=
                        ContinuousLinearMap.le_opNorm _ _
                    _ = ‖fderiv ℝ ψ_rad (s, qOf e₁ t)‖ := by rw [hdir_n, mul_one]
                    _ ≤ M_ψ := (hMψ0 _ hmemK).trans (le_max_right _ _))
                (convex_Icc _ _) ⟨le_rfl, ht12⟩ ⟨ht12, le_rfl⟩
            simpa only [φ_t, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht12)] using hlip
          have hklip : ‖k 1 - k L₂‖ ≤ (M_ψ * (t₁ - t₂)) * ‖1 - L₂‖ :=
            Convex.norm_image_sub_le_of_norm_deriv_le
              (fun s hs => (hk_d s hs).differentiableAt) hk_bound (convex_Icc _ _)
              ⟨le_rfl, hL2_b.2⟩ ⟨hL2_b.2, le_rfl⟩
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hL2_b.2)] at hklip
          have := (abs_le.mp hklip).2
          change _ ≤ k L₂; linarith
        -- Term C: `|gρ L₂ e₁ t₂ - gρ L₂ e₂ t₂| ≤ (1 - L₂) * (4 * M_ψ) * ‖e₂ - e₁‖`!
        have hTermC : |gρ L₂ e₁ t₂ - gρ L₂ e₂ t₂| ≤ (1 - L₂) * (4 * M_ψ) * ‖e₂ - e₁‖ := by
          let h : ℝ → ℝ := fun s => gρ s e₁ t₂ - gρ s e₂ t₂
          have hh1 : h 1 = 0 := by
            dsimp only [h]; rw [hgρ_at_one e₁ t₂ he1 ht2_pos (ht2_b.2.trans hε_δS.le),
              hgρ_at_one e₂ t₂ he2 ht2_pos (ht2_b.2.trans hε_δS.le), sub_self]
          have hh_d : ∀ s ∈ Set.Icc L₂ 1, HasDerivAt h (ψ_rad (s, qOf e₁ t₂) - ψ_rad (s, qOf e₂ t₂)) s := fun s hs =>
            (hgρ_deriv_s s e₁ t₂ (by linarith [hs.1, hL2_b.1, hc_δS]) hs.2 he1 ht2_pos.le (ht2_b.2.trans hε_δS.le)).sub
              (hgρ_deriv_s s e₂ t₂ (by linarith [hs.1, hL2_b.1, hc_δS]) hs.2 he2 ht2_pos.le (ht2_b.2.trans hε_δS.le))
          have hh_bound : ∀ s ∈ Set.Icc L₂ 1, ‖deriv h s‖ ≤ 4 * M_ψ * ‖e₂ - e₁‖ := fun s hs => by
            rw [(hh_d s hs).deriv, Real.norm_eq_abs, ← abs_neg, neg_sub]
            let fe : Euc 2 → ℝ := fun e => ψ_rad (s, qOf e t₂)
            have hfe : ∀ e : Euc 2, ‖e‖ = 1 → DifferentiableAt ℝ fe e ∧ ‖fderiv ℝ fe e‖ ≤ 2 * M_ψ := fun e he => by
              have hmemK := hqOf_KΨ s e t₂ (by linarith [hs.1, hL2_b.1, hc_δS]) hs.2 he ht2_pos.le (ht2_b.2.trans hε_δS.le)
              have hdiff := (hψ_cd.contDiffAt (hUΨ_open.mem_nhds (hKΨ_sub hmemK))).differentiableAt (by simp)
              let L_q : Euc 2 →L[ℝ] ℝ × Euc4 :=
                (0 : Euc 2 →L[ℝ] ℝ).prod (euc2ProdToEuc4CLM.comp (((1 + t₂) • ContinuousLinearMap.id ℝ (Euc 2)).prod 0))
              have hq_fd : HasFDerivAt (fun e' : Euc 2 => (s, qOf e' t₂)) L_q e :=
                (hasFDerivAt_const s e).prodMk
                  (euc2ProdToEuc4CLM.hasFDerivAt.comp e
                    (((hasFDerivAt_id e).const_smul (1 + t₂)).prodMk (hasFDerivAt_const w₀ e)))
              have hcomp : HasFDerivAt fe ((fderiv ℝ ψ_rad (s, qOf e t₂)).comp L_q) e := by
                simpa only [fe, Function.comp_def] using hdiff.hasFDerivAt.comp e hq_fd
              refine ⟨hcomp.differentiableAt, ?_⟩
              rw [hcomp.fderiv]
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
              rw [ContinuousLinearMap.comp_apply]
              have hLq_n : ‖L_q v‖ ≤ 2 * ‖v‖ := by
                dsimp only [L_q]; rw [ContinuousLinearMap.prod_apply, Prod.norm_def,
                  zero_apply, norm_zero, max_eq_right (norm_nonneg _)]
                change ‖euc2ProdToEuc4 ((1 + t₂) • v, (0 : Euc 2))‖ ≤ 2 * ‖v‖
                have hsq := childA_05a2b1_norm_sq_euc4 (euc2ProdToEuc4 ((1 + t₂) • v, (0 : Euc 2)))
                rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, norm_zero, zero_pow two_ne_zero, add_zero,
                  norm_smul, Real.norm_of_nonneg (by linarith)] at hsq
                have ht2_1 : (1 + t₂) * ‖v‖ ≤ 2 * ‖v‖ :=
                  mul_le_mul_of_nonneg_right (by linarith [ht2_b.2, hε_δS, hδS_32]) (norm_nonneg v)
                have ht2_nn : (0 : ℝ) ≤ (1 + t₂) * ‖v‖ :=
                  mul_nonneg (by linarith [ht2_pos]) (norm_nonneg v)
                nlinarith only [hsq, ht2_1, ht2_nn, norm_nonneg (euc2ProdToEuc4 ((1 + t₂) • v, (0 : Euc 2))), norm_nonneg v]
              calc ‖fderiv ℝ ψ_rad (s, qOf e t₂) (L_q v)‖
                  ≤ ‖fderiv ℝ ψ_rad (s, qOf e t₂)‖ * ‖L_q v‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ M_ψ * (2 * ‖v‖) := mul_le_mul ((hMψ0 _ hmemK).trans (le_max_right _ _)) hLq_n (norm_nonneg _) (by positivity)
                _ = 2 * M_ψ * ‖v‖ := by ring
            have hlip := childA_circle_lipschitz (by positivity : 0 ≤ 2 * M_ψ)
              (fun e he => (hfe e he).1) (fun e he => (hfe e he).2) he1 he2
            rw [Real.norm_eq_abs] at hlip
            linarith
          have hhlip : ‖h L₂ - h 1‖ ≤ (4 * M_ψ * ‖e₂ - e₁‖) * ‖L₂ - 1‖ :=
            Convex.norm_image_sub_le_of_norm_deriv_le
              (fun s hs => (hh_d s hs).differentiableAt) hh_bound (convex_Icc _ _)
              ⟨hL2_b.2, le_rfl⟩ ⟨le_rfl, hL2_b.2⟩
          rw [hh1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hL2_b.2), neg_sub] at hhlip
          change |h L₂| ≤ _; linarith
        -- Combine `0 = TermA + TermB + (gρ L₂ e₁ t₂ - gρ L₂ e₂ t₂)`!
        have htel : (gρ L₁ e₁ t₁ - gρ L₂ e₁ t₁) + (gρ L₂ e₁ t₁ - gρ L₂ e₁ t₂) + (gρ L₂ e₁ t₂ - gρ L₂ e₂ t₂) = 0 := by
          linarith [hgρ_eq]
        have h1L2 : 1 - L₂ ≤ c_Lam / 16 := by linarith [hL2_b.1]
        have h1L2_nn : 0 ≤ 1 - L₂ := sub_nonneg.mpr hL2_b.2
        have hB_ge : (1 : ℝ) * (t₁ - t₂) ≤ gρ L₂ e₁ t₁ - gρ L₂ e₁ t₂ := by
          have hcM : (c_Lam / 16) * M_ψ ≤ 1 := by
            have h1 : c_Lam * M_ψ * 1 ≤ c_Lam * M_ψ * M_H := mul_le_mul_of_nonneg_left hMH1 (by positivity)
            linarith [hc_Mψ]
          have : (1 - L₂) * M_ψ ≤ 1 := by nlinarith only [hcM, h1L2, hMψ1]
          nlinarith only [hTermB, this, ht12]
        have hC_le : |gρ L₂ e₁ t₂ - gρ L₂ e₂ t₂| ≤ (1 / 2 : ℝ) * (t₁ - t₂) := by
          have he_t : ‖e₂ - e₁‖ ≤ 8 * M_H * (t₁ - t₂) := by nlinarith only [hPyth_bound, hL12]
          have hcoef : (1 - L₂) * (4 * M_ψ) * (8 * M_H) ≤ 1 / 2 := by
            have h32 : 0 ≤ 32 * M_ψ * M_H := by positivity
            have h1L2_le : (1 - L₂) * (32 * M_ψ * M_H) ≤ (c_Lam / 16) * (32 * M_ψ * M_H) :=
              mul_le_mul_of_nonneg_right h1L2 h32
            linarith [hc_Mψ, show (1 - L₂) * (4 * M_ψ) * (8 * M_H) = (1 - L₂) * (32 * M_ψ * M_H) by ring,
              show (c_Lam / 16) * (32 * M_ψ * M_H) = c_Lam * (32 * M_ψ * M_H) / 16 by ring]
          have h1 := mul_le_mul_of_nonneg_left he_t (by positivity : 0 ≤ (1 - L₂) * (4 * M_ψ))
          nlinarith only [hTermC, h1, hcoef, ht12]
        have ht_eq : t₁ = t₂ := by
          have := (abs_le.mp hC_le).1
          linarith
        have hPyth0 : (1 / 4 : ℝ) * (L₂ - L₁) + (1 / 8 : ℝ) * ‖e₂ - e₁‖ ≤ 0 := by
          simpa [ht_eq] using hPyth_bound
        have hL_eq : L₁ = L₂ := by linarith only [hPyth0, hL12, norm_nonneg (e₂ - e₁)]
        have he_eq : e₁ = e₂ := by
          have h0 : ‖e₂ - e₁‖ = 0 := by linarith only [hPyth0, hL12, norm_nonneg (e₂ - e₁)]
          exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
        -- Conclude `r₁ = r₂` from `L₁ = L₂ ∧ t₁ = t₂`!
        have hr_eq : r₁ = r₂ := by
          by_contra hne
          have hlt : r₁ < r₂ := lt_of_le_of_ne h12 hne
          by_cases h61 : r₁ < 61 / 64
          · set rm := min r₂ (61 / 64 : ℝ)
            have hltm : r₁ < rm := lt_min hlt h61
            have hsm : StrictMonoOn (childA_lam c_Lam) (Set.Icc r₁ rm) :=
              strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_childA_lam c_Lam).continuous.continuousOn
                fun r hr => deriv_childA_lam_pos hc0 (by rw [interior_Icc] at hr; exact hr.2.trans_le (min_le_right _ _))
            have h1 : L₁ < childA_lam c_Lam rm := hsm ⟨le_rfl, hltm.le⟩ ⟨hltm.le, le_rfl⟩ hltm
            have h2 : childA_lam c_Lam rm ≤ L₂ :=
              monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
                (fun r => deriv_childA_lam_nonneg hc0 r) (min_le_left _ _)
            linarith
          · push Not at h61
            have hanti : StrictAntiOn (fun r => childA_tProf ε_s ε_t0 r 0) (Set.Icc (61 / 64 : ℝ) 1) :=
              strictAntiOn_of_deriv_neg (convex_Icc _ _)
                ((contDiff_childA_tProf ε_s ε_t0).comp (contDiff_id.prodMk contDiff_const)).continuous.continuousOn
                (fun r hr => deriv_childA_tProf_r_neg hp.hεt0_pos (by rw [interior_Icc] at hr; linarith [hr.1])
                  (by rw [interior_Icc] at hr; exact hr.2.le) 0)
            have h1 := hanti ⟨h61, h1b⟩ ⟨by linarith, h2b⟩ hlt
            linarith
        have hneg_eq : -(r₁⁻¹ • u₁) = -(r₂⁻¹ • u₂) := by
          have h := congrArg (rotAngle2D (-φ)) he_eq
          dsimp only [e₁, e₂] at h
          rwa [childA_05a2b1_rotAngle2D_add, childA_05a2b1_rotAngle2D_add, neg_add_cancel,
            childA_05a2b1_rotAngle2D_zero, childA_05a2b1_rotAngle2D_zero] at h
        have hsmul_eq : r₁⁻¹ • u₁ = r₁⁻¹ • u₂ := by rw [← hr_eq] at hneg_eq; exact neg_injective hneg_eq
        exact smul_right_injective (Euc 2) (inv_pos.mpr hr1p).ne' hsmul_eq
      intro u₁ hu₁ u₂ hu₂ hEq
      rcases le_total ‖u₁‖ ‖u₂‖ with h | h
      · exact hWlog hu₁.1 hu₁.2 hu₂.1 hu₂.2 h hEq
      · exact (hWlog hu₂.1 hu₂.2 hu₁.1 hu₁.2 h hEq.symm).symm
    -- Sub-proof 9c: Strict norm separation between `[29/32, 235/256]` and `[15/16, 1]`!
    have hSep_hi : ∀ u₁ u₂ : Euc 2,
        29 / 32 ≤ ‖u₁‖ → ‖u₁‖ ≤ 235 / 256 → 15 / 16 ≤ ‖u₂‖ → ‖u₂‖ ≤ 1 →
        ‖euc4FstCLM (Q (euc2ProdToEuc4 (u₁, 0)))‖ < ‖euc4FstCLM (Q (euc2ProdToEuc4 (u₂, 0)))‖ := by
      intro u₁ u₂ h1a h1b h2a h2b
      have hK1 := hK_u h1a (by linarith)
      have hK2 := hK_u (by linarith) h2b
      have hQP1 := (hQP_dist _ hK1 (by rw [childA_05a2b1_fst_euc2Prod]; exact h1b)).1
      have hup1 : 0 < ‖u₁‖ := by linarith
      have hP1 : ‖euc4FstCLM (P₀ (euc2ProdToEuc4 (u₁, 0)))‖ = childA_lam c_Lam ‖u₁‖ := by
        dsimp only [P₀, childA_prodEntryMap]
        rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_fst_euc2Prod, norm_smul,
          Real.norm_of_nonneg (by linarith [(childA_lam_bounds hc0 h1a (by linarith)).1]),
          norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hup1.le),
          inv_mul_cancel₀ hup1.ne', mul_one]
      have hQ1_le : ‖euc4FstCLM (Q (euc2ProdToEuc4 (u₁, 0)))‖ < childA_lam c_Lam (235 / 256) + η_c1 := by
        have htri := norm_sub_norm_le (euc4FstCLM (Q (euc2ProdToEuc4 (u₁, 0)))) (euc4FstCLM (P₀ (euc2ProdToEuc4 (u₁, 0))))
        have hsub : ‖euc4FstCLM (Q (euc2ProdToEuc4 (u₁, 0))) - euc4FstCLM (P₀ (euc2ProdToEuc4 (u₁, 0)))‖ < η_c1 := by
          rw [← map_sub]; exact (childA_05a2b1_norm_fst_le _).trans_lt hQP1
        have hmono : childA_lam c_Lam ‖u₁‖ ≤ childA_lam c_Lam (235 / 256) :=
          monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
            (fun r => deriv_childA_lam_nonneg hc0 r) h1b
        linarith
      have hQ2_ge : childA_lam c_Lam (15 / 16) - η_c1 < ‖euc4FstCLM (Q (euc2ProdToEuc4 (u₂, 0)))‖ := by
        dsimp only [Q]
        rw [childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
          (by rw [childA_05a2b1_fst_euc2Prod]; linarith)]
        have hup2 : 0 < ‖u₂‖ := by linarith
        have hθ2 : ‖rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))‖ = 1 := by
          rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hup2.le),
            inv_mul_cancel₀ hup2.ne']
        have hC0_2 := (hE_extra _ hK2).2.2.1
        rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod] at hC0_2
        have hEq_p0 : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn (euc2ProdToEuc4 (u₂, 0))) =
            s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))) w₀ (childA_tProf ε_s ε_t0 ‖u₂‖ 0) := by
          unfold childA_polarOut childA_prePolar
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, childA_05a2b1_fst_euc2Prod,
            childA_05a2b1_snd_euc2Prod]
          have ht2 := childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le h2b 0
          have h1t : 0 < 1 + childA_tProf ε_s ε_t0 ‖u₂‖ 0 := by linarith [hp.hεs0, ht2.1]
          have hnt : ‖(1 + childA_tProf ε_s ε_t0 ‖u₂‖ 0) • rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))‖ =
              1 + childA_tProf ε_s ε_t0 ‖u₂‖ 0 := by
            rw [norm_smul, Real.norm_of_nonneg h1t.le, hθ2, mul_one]
          change s2bCollarOutPt (!isB) (‖(1 + childA_tProf ε_s ε_t0 ‖u₂‖ 0) • rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))‖⁻¹ •
            ((1 + childA_tProf ε_s ε_t0 ‖u₂‖ 0) • rotAngle2D φ (-(‖u₂‖⁻¹ • u₂)))) w₀
            (‖(1 + childA_tProf ε_s ε_t0 ‖u₂‖ 0) • rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))‖ - 1) = _
          rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
        dsimp only [E, childA_entryMap]
        rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_fst_euc2Prod, hEq_p0, norm_smul,
          Real.norm_of_nonneg (by linarith [(childA_lam_bounds hc0 (by linarith) h2b).1])]
        have htri := norm_sub_norm_le (rotAngle2D φ (-(‖u₂‖⁻¹ • u₂)))
          (euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))) w₀ (childA_tProf ε_s ε_t0 ‖u₂‖ 0))))
        have hsub : ‖euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))) w₀
            (childA_tProf ε_s ε_t0 ‖u₂‖ 0))) - rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))‖ < η_c1 := by
          have := childA_05a2b1_norm_fst_le
            (tr.H_inv (s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u₂‖⁻¹ • u₂))) w₀
              (childA_tProf ε_s ε_t0 ‖u₂‖ 0)) -
              euc2ProdToEuc4 (rotAngle2D φ (-(‖u₂‖⁻¹ • u₂)), w₀))
          rw [map_sub, childA_05a2b1_fst_euc2Prod] at this; exact this.trans_lt hC0_2
        rw [norm_sub_rev, hθ2] at htri
        have hmono : childA_lam c_Lam (15 / 16) ≤ childA_lam c_Lam ‖u₂‖ :=
          monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
            (fun r => deriv_childA_lam_nonneg hc0 r) h2a
        have hlam_b2 := childA_lam_bounds hc0 (by linarith) h2b
        nlinarith only [htri, hsub, hmono, hlam_b2.1, hlam_b2.2, hc_le, hηc1_pos]
      linarith [hη_gap]
    -- Combine 9a + 9b + 9c!
    intro u₁ hu₁ u₂ hu₂ hEq
    dsimp only at hEq
    by_cases h1 : ‖u₁‖ ≤ 235 / 256
    · by_cases h2 : ‖u₂‖ ≤ 15 / 16
      · exact hInj_lo ⟨hu₁.1, by linarith⟩ ⟨hu₂.1, h2⟩ hEq
      · push Not at h2
        have hlt := hSep_hi u₁ u₂ hu₁.1 h1 h2.le hu₂.2
        rw [hEq] at hlt; exact absurd hlt (lt_irrefl _)
    · push Not at h1
      by_cases h2 : 235 / 256 ≤ ‖u₂‖
      · exact hInj_hi ⟨h1.le, hu₁.2⟩ ⟨h2, hu₂.2⟩ hEq
      · push Not at h2
        by_cases h1_15 : ‖u₁‖ ≤ 15 / 16
        · exact hInj_lo ⟨hu₁.1, h1_15⟩ ⟨hu₂.1, by linarith⟩ hEq
        · push Not at h1_15
          have hlt := hSep_hi u₂ u₁ hu₂.1 h2.le h1_15.le hu₁.2
          rw [hEq] at hlt; exact absurd hlt (lt_irrefl _)
  · -- (10) Strict separation `childA_lam c_Lam (29/32) < ‖fst (Q (u, 0))‖` for `29/32 < ‖u‖ ≤ 1`.
    intro u hu0 hu1
    by_cases h233 : ‖u‖ ≤ 233 / 256
    · dsimp only [Q]
      rw [childA_straightEntryMap_eq_prod tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
        (by rw [childA_05a2b1_fst_euc2Prod]; exact h233)]
      dsimp only [childA_prodEntryMap]
      have hup : 0 < ‖u‖ := by linarith
      rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_fst_euc2Prod, norm_smul,
        Real.norm_of_nonneg (by linarith [(childA_lam_bounds hc0 hu0.le hu1).1]),
        norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hup.le),
        inv_mul_cancel₀ hup.ne', mul_one,
        childA_lam_linear (by norm_num), childA_lam_linear (by linarith)]
      nlinarith only [hc0, hu0]
    · push Not at h233
      have hK : euc2ProdToEuc4 (u, 0) ∈ K_ent :=
        ⟨by rw [childA_05a2b1_fst_euc2Prod]; linarith,
         by rw [childA_05a2b1_fst_euc2Prod]; exact hu1,
         by rw [childA_05a2b1_snd_euc2Prod, norm_zero]; norm_num⟩
      have hlam_ge : childA_lam c_Lam (233 / 256) ≤ childA_lam c_Lam ‖u‖ :=
        monotone_of_deriv_nonneg ((contDiff_childA_lam c_Lam).differentiable (by simp))
          (fun r => deriv_childA_lam_nonneg hc0 r) h233.le
      have hlam_diff : childA_lam c_Lam (233 / 256) = childA_lam c_Lam (29 / 32) + c_Lam / 256 := by
        rw [childA_lam_linear (by norm_num), childA_lam_linear (by norm_num)]; ring
      have hup : 0 < ‖u‖ := by linarith
      have hθ : ‖rotAngle2D φ (-(‖u‖⁻¹ • u))‖ = 1 := by
        rw [norm_rotAngle2D, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hup.le),
          inv_mul_cancel₀ hup.ne']
      by_cases h235 : ‖u‖ ≤ 235 / 256
      · have hQP := (hQP_dist _ hK (by rw [childA_05a2b1_fst_euc2Prod]; exact h235)).1
        have hP : ‖euc4FstCLM (P₀ (euc2ProdToEuc4 (u, 0)))‖ = childA_lam c_Lam ‖u‖ := by
          dsimp only [P₀, childA_prodEntryMap]
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_fst_euc2Prod, norm_smul,
            Real.norm_of_nonneg (by linarith [(childA_lam_bounds hc0 hu0.le hu1).1]), hθ, mul_one]
        have htri := norm_sub_norm_le (euc4FstCLM (P₀ (euc2ProdToEuc4 (u, 0)))) (euc4FstCLM (Q (euc2ProdToEuc4 (u, 0))))
        have hsub : ‖euc4FstCLM (P₀ (euc2ProdToEuc4 (u, 0))) - euc4FstCLM (Q (euc2ProdToEuc4 (u, 0)))‖ < η_c1 := by
          rw [norm_sub_rev, ← map_sub]; exact (childA_05a2b1_norm_fst_le _).trans_lt hQP
        linarith [hη_512]
      · push Not at h235
        dsimp only [Q]
        rw [childA_straightEntryMap_eq_entry tr τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
          (by rw [childA_05a2b1_fst_euc2Prod]; exact h235.le)]
        have hC0 := (hE_extra _ hK).2.2.1
        rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod] at hC0
        have hEq_p0 : childA_polarOut isB (childA_prePolar τ φ s ε_s ε_t0 ε_t1 sgn (euc2ProdToEuc4 (u, 0))) =
            s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u‖⁻¹ • u))) (childA_wIn τ s ε_t1 sgn 0)
              (childA_tProf ε_s ε_t0 ‖u‖ 0) := by
          unfold childA_polarOut childA_prePolar
          rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_snd_euc2Prod, childA_05a2b1_fst_euc2Prod,
            childA_05a2b1_snd_euc2Prod]
          have ht := childA_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le hu1 0
          have h1t : 0 < 1 + childA_tProf ε_s ε_t0 ‖u‖ 0 := by linarith [hp.hεs0, ht.1]
          have hnt : ‖(1 + childA_tProf ε_s ε_t0 ‖u‖ 0) • rotAngle2D φ (-(‖u‖⁻¹ • u))‖ =
              1 + childA_tProf ε_s ε_t0 ‖u‖ 0 := by
            rw [norm_smul, Real.norm_of_nonneg h1t.le, hθ, mul_one]
          change s2bCollarOutPt (!isB) (‖(1 + childA_tProf ε_s ε_t0 ‖u‖ 0) • rotAngle2D φ (-(‖u‖⁻¹ • u))‖⁻¹ •
            ((1 + childA_tProf ε_s ε_t0 ‖u‖ 0) • rotAngle2D φ (-(‖u‖⁻¹ • u)))) (childA_wIn τ s ε_t1 sgn 0)
            (‖(1 + childA_tProf ε_s ε_t0 ‖u‖ 0) • rotAngle2D φ (-(‖u‖⁻¹ • u))‖ - 1) = _
          rw [hnt, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul, add_sub_cancel_left]
        dsimp only [E, childA_entryMap]
        rw [childA_05a2b1_fst_euc2Prod, childA_05a2b1_fst_euc2Prod, hEq_p0, norm_smul,
          Real.norm_of_nonneg (by linarith [(childA_lam_bounds hc0 hu0.le hu1).1])]
        have htri := norm_sub_norm_le (rotAngle2D φ (-(‖u‖⁻¹ • u)))
          (euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u‖⁻¹ • u)))
            (childA_wIn τ s ε_t1 sgn 0) (childA_tProf ε_s ε_t0 ‖u‖ 0))))
        have hsub : ‖euc4FstCLM (tr.H_inv (s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u‖⁻¹ • u)))
            (childA_wIn τ s ε_t1 sgn 0) (childA_tProf ε_s ε_t0 ‖u‖ 0))) -
            rotAngle2D φ (-(‖u‖⁻¹ • u))‖ < η_c1 := by
          have := childA_05a2b1_norm_fst_le
            (tr.H_inv (s2bCollarOutPt (!isB) (rotAngle2D φ (-(‖u‖⁻¹ • u)))
              (childA_wIn τ s ε_t1 sgn 0) (childA_tProf ε_s ε_t0 ‖u‖ 0)) -
              euc2ProdToEuc4 (rotAngle2D φ (-(‖u‖⁻¹ • u)), childA_wIn τ s ε_t1 sgn 0))
          rw [map_sub, childA_05a2b1_fst_euc2Prod] at this; exact this.trans_lt hC0
        rw [norm_sub_rev, hθ] at htri
        have hlam_b := childA_lam_bounds hc0 hu0.le hu1
        nlinarith only [htri, hsub, hlam_ge, hlam_diff, hlam_b.1, hlam_b.2, hc_le, hη_512, hηc1_pos]

end ChildACoreInjectivity

#print axioms childA_fiberMap_bijective_fderiv
#print axioms childA_exists_straightened_entry

end Poincare4DModern.Core
