import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow
import Submission.P4D.Poincare4DModern.Outer.ParallelCancellation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth Morse Handle-Attachment and Handle-Cancellation Geometry

This module formalizes the core smooth Morse handle-attachment and handle-cancellation geometry
(Milnor *Lectures on the h-Cobordism Theorem* §§3, 5; BKKPR §20.1; Freedman–Quinn §7.6):

1. **Part 1 — Standard Morse Quadratic Model & Crossing a Single Index-`k` Critical Point
   (Milnor Theorem 3.2)**:
   - Standard quadratic Morse models `morseModel` on `Euc k × Euc m` and `morseQuad` on `Euc n`,
     handle core `D^k × {0}`, cocore `{0} × D^m`, handle body `HandleBody k m ε`, and Milnor's
     smooth decreasing cutoff `milnorMu ε` yielding the modified Morse function
     `F_μ k m ε (x, y) = -‖x‖² + ‖y‖² - milnorMu ε (‖x‖² + 2‖y‖²)`.
   - `F_μ_le_morseModel`, `F_μ_no_new_critical`, `F_μ_sublevel_contains_core`,
     `gradF_μ_inner_gradMorseModel_pos`.
   - `morse_crossing_diffeo_modified`: normalized negative gradient flow (via
     `SmoothFlow.CompactVectorField`) giving an explicit homeomorphism between `{morseModel ≤ ε}`
     and `{F_μ ≤ -ε}` agreeing with the standard `morseModel` gradient flow on the exterior.
   - `morse_crossing_homeo_handle_zero` & `morse_crossing_homeo_handle`: disjoint 0-handle
     creation for `k = 0`, and explicit handle homeomorphism `handleAddedRegion k m ε ≃ₜ D^k × D^m`
     identifying `S^{k-1} × D^m` with the attaching boundary `{morseModel = -ε}`.

2. **Part 2 — Explicit 5D Cancelling 2/3-Handle Model (`birthDeath5D`)**:
   - Exact critical points `p₂, p₃` and Hessian index classification (`birthDeath5D_hessian_p2`,
     `birthDeath5D_hessian_p3`).
   - Unique connecting gradient trajectory `t ↦ (0, 0, (1 - e^{6t})/(1 + e^{6t}), 0, 0)`.
   - `beltSphereP2_homeo_S2`, `attachingSphereP3_homeo_S2`, and
     `birthDeath5D_unique_middle_intersection`: exact singleton `{0}` transverse intersection of
     the belt and attaching 2-spheres inside `{birthDeath5D 1 = 0}`.
   - `birthDeath5D_cancellation_interpolation`: explicit smooth modification `birthDeath5D_cancelled`
     agreeing with `birthDeath5D 1` outside `closedBall 0 15` (and on `r_⊥² ≥ 200`) with ZERO
     critical points anywhere in `ℝ⁵`.
   - `birthDeath5D_cobordism_product_homeomorph`: normalized gradient flow (via `CompactVectorField 5`)
     giving an explicit product homeomorphism `B × [-250, 250] ≃ₜ W_block` covering `closedBall 0 15`.

3. **Part 3 — Explicit 5D 0/1-Handle and 4/5-Handle Cancellation Models (`birthDeath01_5D`,
   `birthDeath45_5D`)**:
   - Exact critical points, Hessian index classification, compactly supported zero-critical
     cancellation (`birthDeath01_5D_cancellation_interpolation`,
     `birthDeath45_5D_cancellation_interpolation`), and product cobordism homeomorphisms
     (`birthDeath01_5D_cobordism_product_homeomorph`,
     `birthDeath45_5D_cobordism_product_homeomorph`).
-/

set_option autoImplicit false

open Function Metric Set Filter MeasureTheory
open scoped NNReal Topology ContDiff BigOperators

noncomputable section

namespace Poincare4DModern.DiffTop

/-! ## Section 0: Smooth Integral Helpers, Bump Functions, and Euclidean Splittings -/

section Helpers

/-- If `f : ℝ → ℝ` has derivative `f'` everywhere and `f'` is `C^∞`, then `f` is `C^∞`. -/
lemma contDiff_infty_of_hasDerivAt {f f' : ℝ → ℝ}
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : ContDiff ℝ ∞ f') :
    ContDiff ℝ ∞ f := by
  have hdiff : Differentiable ℝ f := fun x => (hderiv x).differentiableAt
  have hderiv_eq : deriv f = f' := funext fun x => (hderiv x).deriv
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ k =>
    have hcast : (((k + 1 : ℕ) : WithTop ℕ∞)) = (k : WithTop ℕ∞) + 1 := by
      push_cast; rfl
    rw [hcast, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h => by simp at h, ?_⟩
    rw [hderiv_eq]
    exact hf'.of_le (by exact_mod_cast le_top)

/-- Fréchet derivative of `x ↦ ‖x‖^2` on a real inner product space `Euc n`. -/
lemma hasFDerivAt_norm_sq_euc {n : ℕ} (x : Euc n) :
    HasFDerivAt (fun z : Euc n => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun z : Euc n => inner ℝ z z)
      (fderivInnerCLM ℝ (x, x) ∘SL (ContinuousLinearMap.id ℝ (Euc n)).prod
        (ContinuousLinearMap.id ℝ (Euc n))) x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have hfun : (fun z : Euc n => ‖z‖ ^ 2) = fun z => inner ℝ z z :=
    funext fun z => (real_inner_self_eq_norm_sq z).symm
  rw [hfun]
  convert h1 using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    smul_eq_mul]
  rw [real_inner_comm v x]
  ring

/-- Derivative of `t ↦ ‖γ t‖^2` along a differentiable curve `γ : ℝ → Euc n`. -/
lemma hasDerivAt_norm_sq_comp {n : ℕ} {γ : ℝ → Euc n} {v : Euc n} {t : ℝ}
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) v) t := by
  have h := (hasFDerivAt_norm_sq_euc (γ t)).comp_hasDerivAt t hγ
  simpa [Function.comp_def, smul_eq_mul] using h

/-- Isometric continuous linear equivalence `(Euc k × Euc m) ≃L[ℝ] Euc (k + m)`. -/
noncomputable def prodEucIso (k m : ℕ) : (Euc k × Euc m) ≃L[ℝ] Euc (k + m) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.addCases (fun a => p.1 a) (fun b => p.2 b))
      invFun := fun z =>
        (WithLp.toLp 2 (fun a : Fin k => z (Fin.castAdd m a)),
         WithLp.toLp 2 (fun b : Fin m => z (Fin.natAdd k b)))
      map_add' := fun p q => by
        ext i
        induction i using Fin.addCases with
        | left a => simp
        | right b => simp
      map_smul' := fun c p => by
        ext i
        induction i using Fin.addCases with
        | left a => simp
        | right b => simp
      left_inv := fun p => by
        ext a
        · simp
        · simp
      right_inv := fun z => by
        ext i
        induction i using Fin.addCases with
        | left a => simp
        | right b => simp }

@[simp]
lemma prodEucIso_apply_castAdd {k m : ℕ} (p : Euc k × Euc m) (a : Fin k) :
    prodEucIso k m p (Fin.castAdd m a) = p.1 a := by
  simp [prodEucIso]

@[simp]
lemma prodEucIso_apply_natAdd {k m : ℕ} (p : Euc k × Euc m) (b : Fin m) :
    prodEucIso k m p (Fin.natAdd k b) = p.2 b := by
  simp [prodEucIso]

@[simp]
lemma prodEucIso_symm_fst_apply {k m : ℕ} (z : Euc (k + m)) (a : Fin k) :
    ((prodEucIso k m).symm z).1 a = z (Fin.castAdd m a) := rfl

@[simp]
lemma prodEucIso_symm_snd_apply {k m : ℕ} (z : Euc (k + m)) (b : Fin m) :
    ((prodEucIso k m).symm z).2 b = z (Fin.natAdd k b) := rfl

lemma prodEucIso_inner {k m : ℕ} (p q : Euc k × Euc m) :
    inner ℝ (prodEucIso k m p) (prodEucIso k m q) =
      inner ℝ p.1 q.1 + inner ℝ p.2 q.2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [prodEucIso_apply_castAdd]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [prodEucIso_apply_natAdd]

lemma prodEucIso_norm_sq {k m : ℕ} (p : Euc k × Euc m) :
    ‖prodEucIso k m p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, prodEucIso_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

lemma prodEucIso_symm_norm_sq {k m : ℕ} (z : Euc (k + m)) :
    ‖((prodEucIso k m).symm z).1‖ ^ 2 + ‖((prodEucIso k m).symm z).2‖ ^ 2 = ‖z‖ ^ 2 := by
  have h := prodEucIso_norm_sq ((prodEucIso k m).symm z)
  simpa using h.symm

/-- Smooth plateau bump on `[0, 1]`, equal to `1` on `[1/8, 7/8]`, strictly positive on `(0, 1)`,
and vanishing outside `(0, 1)`. -/
noncomputable def unitBump (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t) * Real.smoothTransition (8 * (1 - t))

lemma unitBump_contDiff : ContDiff ℝ ∞ unitBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

lemma unitBump_continuous : Continuous unitBump :=
  unitBump_contDiff.continuous

lemma unitBump_nonneg (t : ℝ) : 0 ≤ unitBump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma unitBump_le_one (t : ℝ) : unitBump t ≤ 1 := by
  unfold unitBump
  have h1 := Real.smoothTransition.le_one (8 * t)
  have h2 := Real.smoothTransition.le_one (8 * (1 - t))
  have h2' := Real.smoothTransition.nonneg (8 * (1 - t))
  nlinarith

lemma unitBump_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : unitBump t = 0 := by
  unfold unitBump
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma unitBump_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitBump t = 0 := by
  unfold unitBump
  have h0 : Real.smoothTransition (8 * (1 - t)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h0, mul_zero]

lemma unitBump_one_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (7 / 8)) : unitBump t = 1 := by
  unfold unitBump
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]

lemma unitBump_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < unitBump t :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith [ht.1]))
    (Real.smoothTransition.pos_of_pos (by linarith [ht.2]))

lemma unitBump_integral_ge : (3 / 4 : ℝ) ≤ ∫ t in (0 : ℝ)..1, unitBump t := by
  have hint : ∀ a b : ℝ, IntervalIntegrable unitBump volume a b := fun a b =>
    unitBump_continuous.intervalIntegrable a b
  have h1 : ∫ t in (0 : ℝ)..1, unitBump t =
      (∫ t in (0 : ℝ)..(1 / 8), unitBump t) +
      (∫ t in (1 / 8 : ℝ)..(7 / 8), unitBump t) +
      (∫ t in (7 / 8 : ℝ)..1, unitBump t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have ha : 0 ≤ ∫ t in (0 : ℝ)..(1 / 8), unitBump t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => unitBump_nonneg t
  have hc : 0 ≤ ∫ t in (7 / 8 : ℝ)..1, unitBump t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => unitBump_nonneg t
  have hb : ∫ t in (1 / 8 : ℝ)..(7 / 8), unitBump t = 3 / 4 := by
    have heq : EqOn unitBump (fun _ => (1 : ℝ)) (uIcc (1 / 8 : ℝ) (7 / 8)) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)] at ht
      exact unitBump_one_of_mem_Icc ht
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
    norm_num
  linarith

lemma unitBump_integral_le : ∫ t in (0 : ℝ)..1, unitBump t ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) (by norm_num)
    (unitBump_continuous.intervalIntegrable 0 1)
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 1)
    (fun t _ => unitBump_le_one t)
  simpa using h

/-- Construct a point in `Euc 5` from its five coordinates. -/
def mkEuc5 (a b c d e : ℝ) : Euc 5 :=
  WithLp.toLp 2 ![a, b, c, d, e]

@[simp] lemma mkEuc5_zero (a b c d e : ℝ) : mkEuc5 a b c d e 0 = a := rfl
@[simp] lemma mkEuc5_one (a b c d e : ℝ) : mkEuc5 a b c d e 1 = b := rfl
@[simp] lemma mkEuc5_two (a b c d e : ℝ) : mkEuc5 a b c d e 2 = c := rfl
@[simp] lemma mkEuc5_three (a b c d e : ℝ) : mkEuc5 a b c d e 3 = d := rfl
@[simp] lemma mkEuc5_four (a b c d e : ℝ) : mkEuc5 a b c d e 4 = e := rfl

lemma euc5_ext {x y : Euc 5} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma norm_sq_euc5 (x : Euc 5) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_euc5 (x y : Euc 5) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp [RCLike.inner_apply, mul_comm]

lemma contDiff_mkEuc5 {n : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ f₄ : E → ℝ}
    (h0 : ContDiff ℝ n f₀) (h1 : ContDiff ℝ n f₁) (h2 : ContDiff ℝ n f₂)
    (h3 : ContDiff ℝ n f₃) (h4 : ContDiff ℝ n f₄) :
    ContDiff ℝ n (fun x => mkEuc5 (f₀ x) (f₁ x) (f₂ x) (f₃ x) (f₄ x)) := by
  have hpi : ContDiff ℝ n (fun x => ![f₀ x, f₁ x, f₂ x, f₃ x, f₄ x]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

lemma hasDerivAt_mkEuc5 {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} {f₀' f₁' f₂' f₃' f₄' t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t) (h2 : HasDerivAt f₂ f₂' t)
    (h3 : HasDerivAt f₃ f₃' t) (h4 : HasDerivAt f₄ f₄' t) :
    HasDerivAt (fun s => mkEuc5 (f₀ s) (f₁ s) (f₂ s) (f₃ s) (f₄ s))
      (mkEuc5 f₀' f₁' f₂' f₃' f₄') t := by
  have hpi : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s, f₃ s, f₄ s])
      ![f₀', f₁', f₂', f₃', f₄'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
    t hpi

/-- Smooth scalar plateau equal to `1` on `[a, b]`, vanishing outside `(a - δ, b + δ)`, and taking
values in `[0, 1]` everywhere. -/
noncomputable def plateauBump (a b δ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (a - δ)) / δ) * Real.smoothTransition (((b + δ) - t) / δ)

lemma plateauBump_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (plateauBump a b δ) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const δ))

lemma plateauBump_nonneg (a b δ t : ℝ) : 0 ≤ plateauBump a b δ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma plateauBump_le_one (a b δ t : ℝ) : plateauBump a b δ t ≤ 1 := by
  unfold plateauBump
  have h1 := Real.smoothTransition.le_one ((t - (a - δ)) / δ)
  have h2 := Real.smoothTransition.le_one (((b + δ) - t) / δ)
  have h2' := Real.smoothTransition.nonneg (((b + δ) - t) / δ)
  nlinarith

lemma plateauBump_one_of_mem_Icc {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc a b) :
    plateauBump a b δ t = 1 := by
  unfold plateauBump
  have h1 : 1 ≤ (t - (a - δ)) / δ := by
    rw [one_le_div hδ]; linarith [ht.1]
  have h2 : 1 ≤ ((b + δ) - t) / δ := by
    rw [one_le_div hδ]; linarith [ht.2]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

lemma plateauBump_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ) :
    plateauBump a b δ t = 0 := by
  unfold plateauBump
  have h1 : (t - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

lemma plateauBump_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b + δ ≤ t) :
    plateauBump a b δ t = 0 := by
  unfold plateauBump
  have h2 : ((b + δ) - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

end Helpers

/-! ## Part 1: Standard Morse Quadratic Model & Milnor Handle Attachment (Milnor Thm 3.2) -/

section MorseHandleAttachment

/-- Standard quadratic Morse model on `Euc k × Euc m`: `morseModel k m (x, y) = -‖x‖² + ‖y‖²`. -/
def morseModel (k m : ℕ) (p : Euc k × Euc m) : ℝ :=
  -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

/-- Coordinate form of the standard index-`k` Morse quadratic function on `Euc n`. -/
def morseQuad (k n : ℕ) (x : Euc n) : ℝ :=
  - (∑ i : Fin n with i.1 < k, (x i) ^ 2) + ∑ i : Fin n with k ≤ i.1, (x i) ^ 2

/-- Compatibility between `morseQuad k (k + m)` and `morseModel k m` under `prodEucIso k m`. -/
lemma morseQuad_eq_morseModel (k m : ℕ) (p : Euc k × Euc m) :
    morseQuad k (k + m) (prodEucIso k m p) = morseModel k m p := by
  unfold morseQuad morseModel
  have h1 : ∑ i : Fin (k + m) with i.1 < k, (prodEucIso k m p i) ^ 2 = ‖p.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ heq
      have hval : i₁.1 = i₂.1 := congrArg (Fin.val : Fin k → ℕ) heq
      exact Fin.ext hval
    · intro a _
      refine ⟨Fin.castAdd m a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, by ext; simp⟩
    · intro i hi
      have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
      have hval : prodEucIso k m p i = p.1 ⟨i.1, hlt⟩ := by
        have hi_eq : i = Fin.castAdd m ⟨i.1, hlt⟩ := Fin.ext rfl
        conv_lhs => rw [hi_eq]
        exact prodEucIso_apply_castAdd p ⟨i.1, hlt⟩
      rw [hval]
      simp [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ i : Fin (k + m) with k ≤ i.1, (prodEucIso k m p i) ^ 2 = ‖p.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_bij
      (fun i hi => ⟨i.1 - k, by have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have hge₁ := (Finset.mem_filter.mp hi₁).2
      have hge₂ := (Finset.mem_filter.mp hi₂).2
      have hval : i₁.1 - k = i₂.1 - k := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro b _
      refine ⟨Fin.natAdd k b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        by ext; simp⟩
    · intro i hi
      have hge : k ≤ i.1 := (Finset.mem_filter.mp hi).2
      have hval : prodEucIso k m p i = p.2 ⟨i.1 - k, by omega⟩ := by
        have hi_eq : i = Fin.natAdd k ⟨i.1 - k, by omega⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hi_eq]
        exact prodEucIso_apply_natAdd p ⟨i.1 - k, by omega⟩
      rw [hval]
      simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2]

/-- Standard closed unit `k`-disk `D^k ⊆ Euc k`. -/
def unitDisk (k : ℕ) : Set (Euc k) :=
  Metric.closedBall (0 : Euc k) 1

/-- Standard unit `(k - 1)`-sphere `S^{k-1} ⊆ Euc k`. -/
def unitSphere (k : ℕ) : Set (Euc k) :=
  Metric.sphere (0 : Euc k) 1

/-- Standard `k`-handle core `D^k_ε × {0}`. -/
def handleCore (k m : ℕ) (ε : ℝ) : Set (Euc k × Euc m) :=
  {p | ‖p.1‖ ^ 2 ≤ ε ∧ p.2 = 0}

/-- Standard `k`-handle cocore `{0} × D^m_ε`. -/
def handleCocore (k m : ℕ) (ε : ℝ) : Set (Euc k × Euc m) :=
  {p | p.1 = 0 ∧ ‖p.2‖ ^ 2 ≤ ε}

/-- Standard `k`-handle body `{ (x, y) | ‖x‖² ≤ ε ∧ ‖y‖² ≤ ε }`. -/
def HandleBody (k m : ℕ) (ε : ℝ) : Set (Euc k × Euc m) :=
  {p | ‖p.1‖ ^ 2 ≤ ε ∧ ‖p.2‖ ^ 2 ≤ ε}

/-- Milnor's smooth decreasing cutoff function `μ : ℝ → ℝ`:
`μ(r) = ∫_r^{2ε} (4/5) * unitBump(s / (2ε)) ds`, satisfying `μ(0) ≥ (6/5)ε > ε`,
`μ(r) = 0` for `r ≥ 2ε`, and `-4/5 ≤ μ'(r) ≤ 0` everywhere. -/
noncomputable def milnorMu (ε r : ℝ) : ℝ :=
  ∫ s in r..(2 * ε), (4 / 5 : ℝ) * unitBump (s / (2 * ε))

lemma milnorMu_hasDerivAt {ε : ℝ} (_hε : 0 < ε) (r : ℝ) :
    HasDerivAt (milnorMu ε) (-((4 / 5 : ℝ) * unitBump (r / (2 * ε)))) r := by
  let g : ℝ → ℝ := fun s => (4 / 5 : ℝ) * unitBump (s / (2 * ε))
  have hg_cont : Continuous g :=
    continuous_const.mul (unitBump_continuous.comp (continuous_id.div_const _))
  have hright : HasDerivAt (fun u => ∫ s in (2 * ε)..u, g s) (g r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable _ _)
      (hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hg_cont.continuousAt
  have hneg := hright.neg
  have hfun : milnorMu ε = fun u => -(∫ s in (2 * ε)..u, g s) := by
    funext u
    unfold milnorMu
    rw [intervalIntegral.integral_symm]
  rw [hfun]
  exact hneg

lemma milnorMu_deriv_eq {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    deriv (milnorMu ε) r = -((4 / 5 : ℝ) * unitBump (r / (2 * ε))) :=
  (milnorMu_hasDerivAt hε r).deriv

lemma milnorMu_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (milnorMu ε) := by
  refine contDiff_infty_of_hasDerivAt (milnorMu_hasDerivAt hε) ?_
  exact ((contDiff_const.mul (unitBump_contDiff.comp (contDiff_id.div_const _))).neg)

lemma milnorMu_deriv_ge {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    -(4 / 5 : ℝ) ≤ deriv (milnorMu ε) r := by
  rw [milnorMu_deriv_eq hε]
  have h := unitBump_le_one (r / (2 * ε))
  linarith

lemma milnorMu_deriv_gt_neg_one {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    (-1 : ℝ) < deriv (milnorMu ε) r :=
  lt_of_lt_of_le (by norm_num) (milnorMu_deriv_ge hε r)

lemma milnorMu_deriv_nonpos {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    deriv (milnorMu ε) r ≤ 0 := by
  rw [milnorMu_deriv_eq hε]
  have h := unitBump_nonneg (r / (2 * ε))
  linarith

lemma milnorMu_deriv_neg_of_mem_Ioo {ε r : ℝ} (hε : 0 < ε) (hr : r ∈ Ioo (0 : ℝ) (2 * ε)) :
    deriv (milnorMu ε) r < 0 := by
  rw [milnorMu_deriv_eq hε]
  have hmem : r / (2 * ε) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hr.1 (by linarith), (div_lt_one (by linarith)).mpr hr.2⟩
  have hpos := unitBump_pos_of_mem_Ioo hmem
  linarith

lemma milnorMu_zero_of_ge {ε r : ℝ} (hε : 0 < ε) (hr : 2 * ε ≤ r) :
    milnorMu ε r = 0 := by
  unfold milnorMu
  rw [intervalIntegral.integral_symm]
  have heq : EqOn (fun s => (4 / 5 : ℝ) * unitBump (s / (2 * ε))) (fun _ => 0)
      (uIcc (2 * ε) r) := by
    intro s hs
    rw [Set.uIcc_of_le hr] at hs
    have h1 : 1 ≤ s / (2 * ε) := (one_le_div (by linarith)).mpr hs.1
    simp [unitBump_zero_of_one_le h1]
  rw [intervalIntegral.integral_congr heq]
  simp

lemma milnorMu_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℝ) : 0 ≤ milnorMu ε r := by
  rcases le_or_gt (2 * ε) r with hr | hr
  · rw [milnorMu_zero_of_ge hε hr]
  · unfold milnorMu
    exact intervalIntegral.integral_nonneg hr.le fun s _ =>
      mul_nonneg (by norm_num) (unitBump_nonneg _)

lemma milnorMu_pos_of_lt {ε r : ℝ} (hε : 0 < ε) (hr : r < 2 * ε) : 0 < milnorMu ε r := by
  unfold milnorMu
  have hcont : Continuous (fun s => (4 / 5 : ℝ) * unitBump (s / (2 * ε))) :=
    continuous_const.mul (unitBump_continuous.comp (continuous_id.div_const _))
  refine intervalIntegral.integral_pos hr hcont.continuousOn
    (fun s _ => mul_nonneg (by norm_num) (unitBump_nonneg _)) ?_
  let c : ℝ := (max r 0 + 2 * ε) / 2
  have hc_ge_r : r ≤ c := by
    have : r ≤ max r 0 := le_max_left _ _
    have : max r 0 < 2 * ε := max_lt hr (by linarith)
    dsimp only [c]; linarith
  have hc_pos : 0 < c := by
    have : 0 ≤ max r 0 := le_max_right _ _
    dsimp only [c]; linarith
  have hc_lt : c < 2 * ε := by
    have : max r 0 < 2 * ε := max_lt hr (by linarith)
    dsimp only [c]; linarith
  refine ⟨c, ⟨hc_ge_r, hc_lt.le⟩, ?_⟩
  have hmem : c / (2 * ε) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hc_pos (by linarith), (div_lt_one (by linarith)).mpr hc_lt⟩
  exact mul_pos (by norm_num) (unitBump_pos_of_mem_Ioo hmem)

lemma milnorMu_zero_ge {ε : ℝ} (hε : 0 < ε) : (6 / 5 : ℝ) * ε ≤ milnorMu ε 0 := by
  unfold milnorMu
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div unitBump (by linarith : (2 * ε) ≠ 0)]
  have h0 : (0 : ℝ) / (2 * ε) = 0 := zero_div _
  have h1 : (2 * ε) / (2 * ε) = 1 := div_self (by linarith)
  rw [h0, h1, smul_eq_mul]
  have hge := unitBump_integral_ge
  nlinarith

lemma milnorMu_zero_gt {ε : ℝ} (hε : 0 < ε) : ε < milnorMu ε 0 := by
  linarith [milnorMu_zero_ge hε]

lemma milnorMu_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) : milnorMu ε r ≤ (8 / 5 : ℝ) * ε := by
  have hant : Antitone (milnorMu ε) :=
    antitone_of_deriv_nonpos (fun x => (milnorMu_hasDerivAt hε x).differentiableAt)
      (fun x => milnorMu_deriv_nonpos hε x)
  have h0 : milnorMu ε 0 ≤ (8 / 5 : ℝ) * ε := by
    unfold milnorMu
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div unitBump (by linarith : (2 * ε) ≠ 0)]
    have h0' : (0 : ℝ) / (2 * ε) = 0 := zero_div _
    have h1' : (2 * ε) / (2 * ε) = 1 := div_self (by linarith)
    rw [h0', h1', smul_eq_mul]
    nlinarith [unitBump_integral_le]
  rcases le_or_gt 0 r with hr | hr
  · exact (hant hr).trans h0
  · have hconst : milnorMu ε r = milnorMu ε 0 := by
      unfold milnorMu
      have hint : IntervalIntegrable (fun s => (4 / 5 : ℝ) * unitBump (s / (2 * ε))) volume r 0 :=
        (continuous_const.mul (unitBump_continuous.comp (continuous_id.div_const _))).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun s => (4 / 5 : ℝ) * unitBump (s / (2 * ε))) volume 0 (2 * ε) :=
        (continuous_const.mul (unitBump_continuous.comp (continuous_id.div_const _))).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hint hint2]
      have hz : ∫ s in r..0, (4 / 5 : ℝ) * unitBump (s / (2 * ε)) = 0 := by
        have heq : EqOn (fun s => (4 / 5 : ℝ) * unitBump (s / (2 * ε))) (fun _ => 0) (uIcc r 0) := by
          intro s hs
          rw [Set.uIcc_of_le hr.le] at hs
          have hs0 : s / (2 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 (by linarith)
          simp [unitBump_zero_of_nonpos hs0]
        rw [intervalIntegral.integral_congr heq]
        simp
      rw [hz, zero_add]
    rw [hconst]
    exact h0

lemma milnorMu_lower_linear {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    (6 / 5 : ℝ) * ε - (4 / 5 : ℝ) * r ≤ milnorMu ε r := by
  have hcont : Continuous (fun s => -((4 / 5 : ℝ) * unitBump (s / (2 * ε)))) :=
    (continuous_const.mul (unitBump_continuous.comp (continuous_id.div_const _))).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := r) (f := milnorMu ε)
    (fun s _ => milnorMu_hasDerivAt hε s)
    (hcont.intervalIntegrable 0 r)
  have hmono : -(4 / 5 : ℝ) * r ≤ ∫ s in (0 : ℝ)..r, -((4 / 5 : ℝ) * unitBump (s / (2 * ε))) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hr
      ((continuous_const (y := -(4 / 5 : ℝ))).intervalIntegrable 0 r)
      (hcont.intervalIntegrable 0 r)
      (fun s _ => by have := unitBump_le_one (s / (2 * ε)); linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  linarith [milnorMu_zero_ge hε]

/-- Milnor's modified Morse function
`F_μ k m ε (x, y) = -‖x‖² + ‖y‖² - milnorMu ε (‖x‖² + 2‖y‖²)`. -/
noncomputable def F_μ (k m : ℕ) (ε : ℝ) (p : Euc k × Euc m) : ℝ :=
  morseModel k m p - milnorMu ε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)

/-- Gradient of `morseModel k m` on `Euc k × Euc m`. -/
def gradMorseModel (k m : ℕ) (p : Euc k × Euc m) : Euc k × Euc m :=
  ((-2 : ℝ) • p.1, (2 : ℝ) • p.2)

/-- Gradient of `F_μ k m ε` on `Euc k × Euc m`. -/
noncomputable def gradF_μ (k m : ℕ) (ε : ℝ) (p : Euc k × Euc m) : Euc k × Euc m :=
  let d := deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)
  ((-2 * (1 + d)) • p.1, (2 * (1 - 2 * d)) • p.2)

lemma F_μ_contDiff {k m : ℕ} {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (F_μ k m ε) := by
  unfold F_μ morseModel
  have h1 : ContDiff ℝ ∞ (fun p : Euc k × Euc m => ‖p.1‖ ^ 2) :=
    contDiff_fst.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ (fun p : Euc k × Euc m => ‖p.2‖ ^ 2) :=
    contDiff_snd.norm_sq ℝ
  exact (h1.neg.add h2).sub ((milnorMu_contDiff hε).comp (h1.add (contDiff_const.mul h2)))

lemma hasFDerivAt_morseModel {k m : ℕ} (p : Euc k × Euc m) :
    HasFDerivAt (morseModel k m)
      (((innerSL ℝ (gradMorseModel k m p).1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) +
       ((innerSL ℝ (gradMorseModel k m p).2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m)))) p := by
  have h1 : HasFDerivAt (fun q : Euc k × Euc m => ‖q.1‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) p :=
    (hasFDerivAt_norm_sq_euc p.1).comp p (ContinuousLinearMap.fst ℝ (Euc k) (Euc m)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Euc k × Euc m => ‖q.2‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m))) p :=
    (hasFDerivAt_norm_sq_euc p.2).comp p (ContinuousLinearMap.snd ℝ (Euc k) (Euc m)).hasFDerivAt
  have hcomb : HasFDerivAt (morseModel k m)
      (-(((2 : ℝ) • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) +
       (((2 : ℝ) • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m)))) p :=
    h1.neg.add h2
  convert hcomb using 1
  ext v
  · change inner ℝ ((-2 : ℝ) • p.1) v + inner ℝ ((2 : ℝ) • p.2) 0 =
      -(2 * inner ℝ p.1 v) + 2 * inner ℝ p.2 0
    simp [inner_smul_left]
  · change inner ℝ ((-2 : ℝ) • p.1) 0 + inner ℝ ((2 : ℝ) • p.2) v =
      -(2 * inner ℝ p.1 0) + 2 * inner ℝ p.2 v
    simp [inner_smul_left]

lemma hasFDerivAt_F_μ {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Euc k × Euc m) :
    HasFDerivAt (F_μ k m ε)
      (((innerSL ℝ (gradF_μ k m ε p).1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) +
       ((innerSL ℝ (gradF_μ k m ε p).2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m)))) p := by
  have h1 : HasFDerivAt (fun q : Euc k × Euc m => ‖q.1‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) p :=
    (hasFDerivAt_norm_sq_euc p.1).comp p (ContinuousLinearMap.fst ℝ (Euc k) (Euc m)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Euc k × Euc m => ‖q.2‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m))) p :=
    (hasFDerivAt_norm_sq_euc p.2).comp p (ContinuousLinearMap.snd ℝ (Euc k) (Euc m)).hasFDerivAt
  have hr : HasFDerivAt (fun q : Euc k × Euc m => ‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2)
      ((((2 : ℝ) • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) +
       (2 : ℝ) • (((2 : ℝ) • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m)))) p :=
    h1.add (h2.const_mul 2)
  have hmu : HasFDerivAt (fun q : Euc k × Euc m => milnorMu ε (‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2))
      ((deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)) •
        ((((2 : ℝ) • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) +
         (2 : ℝ) • (((2 : ℝ) • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m))))) p := by
    have hd : HasDerivAt (milnorMu ε) (deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2))
        (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) := by
      rw [milnorMu_deriv_eq hε]
      exact milnorMu_hasDerivAt hε _
    exact hd.comp_hasFDerivAt p hr
  have hcomb : HasFDerivAt (F_μ k m ε)
      ((((innerSL ℝ (gradMorseModel k m p).1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) +
        ((innerSL ℝ (gradMorseModel k m p).2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m)))) -
       ((deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)) •
        ((((2 : ℝ) • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ (Euc k) (Euc m))) +
         (2 : ℝ) • (((2 : ℝ) • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ (Euc k) (Euc m)))))) p :=
    (hasFDerivAt_morseModel p).sub hmu
  convert hcomb using 1
  ext v
  · change inner ℝ (gradF_μ k m ε p).1 v + inner ℝ (gradF_μ k m ε p).2 0 =
      (inner ℝ (gradMorseModel k m p).1 v + inner ℝ (gradMorseModel k m p).2 0) -
      deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) *
        (2 * inner ℝ p.1 v + 2 * (2 * inner ℝ p.2 0))
    simp [gradF_μ, gradMorseModel, inner_smul_left]; ring
  · change inner ℝ (gradF_μ k m ε p).1 0 + inner ℝ (gradF_μ k m ε p).2 v =
      (inner ℝ (gradMorseModel k m p).1 0 + inner ℝ (gradMorseModel k m p).2 v) -
      deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) *
        (2 * inner ℝ p.1 0 + 2 * (2 * inner ℝ p.2 v))
    simp [gradF_μ, gradMorseModel, inner_smul_left]; ring

/-- **Milnor Lemma 1**: `F_μ(x, y) ≤ morseModel(x, y)` everywhere, with equality iff
`‖x‖² + 2‖y‖² ≥ 2ε`. -/
theorem F_μ_le_morseModel {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Euc k × Euc m) :
    F_μ k m ε p ≤ morseModel k m p ∧
      (F_μ k m ε p = morseModel k m p ↔ 2 * ε ≤ ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) := by
  refine ⟨by unfold F_μ; linarith [milnorMu_nonneg hε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)], ?_⟩
  unfold F_μ
  constructor
  · intro heq
    have hz : milnorMu ε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) = 0 := by linarith
    by_contra hlt
    push Not at hlt
    exact (milnorMu_pos_of_lt hε hlt).ne' hz
  · intro hge
    rw [milnorMu_zero_of_ge hε hge, sub_zero]

/-- The `ε`-sublevel of `F_μ` coincides identically with the `ε`-sublevel of `morseModel`. -/
theorem F_μ_sublevel_eps_eq {k m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    {p : Euc k × Euc m | F_μ k m ε p ≤ ε} = {p : Euc k × Euc m | morseModel k m p ≤ ε} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hF
    by_contra hm
    push Not at hm
    have hge : 2 * ε ≤ ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
      unfold morseModel at hm
      nlinarith [sq_nonneg ‖p.1‖]
    have heq : F_μ k m ε p = morseModel k m p := ((F_μ_le_morseModel hε p).2).mpr hge
    linarith
  · intro hm
    exact (F_μ_le_morseModel hε p).1.trans hm

/-- **Milnor Lemma 2**: The ONLY critical point of `F_μ` is the origin `(0, 0)`. -/
theorem F_μ_no_new_critical {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (p : Euc k × Euc m) :
    fderiv ℝ (F_μ k m ε) p = 0 ↔ p = (0, 0) := by
  rw [(hasFDerivAt_F_μ hε p).fderiv]
  set d := deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)
  have hd1 : (1 / 5 : ℝ) ≤ 1 + d := by linarith [milnorMu_deriv_ge hε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)]
  have hd2 : (1 : ℝ) ≤ 1 - 2 * d := by linarith [milnorMu_deriv_nonpos hε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)]
  constructor
  · intro h0
    have h1 : inner ℝ (gradF_μ k m ε p).1 p.1 + inner ℝ (gradF_μ k m ε p).2 0 = 0 :=
      congrArg (fun L => L (p.1, (0 : Euc m))) h0
    have h2 : inner ℝ (gradF_μ k m ε p).1 0 + inner ℝ (gradF_μ k m ε p).2 p.2 = 0 :=
      congrArg (fun L => L ((0 : Euc k), p.2)) h0
    simp only [gradF_μ, inner_zero_right, add_zero, zero_add, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h1 h2
    have hx0 : ‖p.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.1‖]
    have hy0 : ‖p.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.2‖]
    have hx : p.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)
    have hy : p.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
    exact Prod.ext hx hy
  · rintro rfl
    ext v
    · simp [gradF_μ]
    · simp [gradF_μ]

/-- Positive inner product between `∇ F_μ` and `∇ morseModel` everywhere away from `(0, 0)`. -/
theorem gradF_μ_inner_gradMorseModel_pos {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Euc k × Euc m} (hp : p ≠ (0, 0)) :
    0 < inner ℝ (prodEucIso k m (gradF_μ k m ε p)) (prodEucIso k m (gradMorseModel k m p)) := by
  rw [prodEucIso_inner]
  simp only [gradF_μ, gradMorseModel, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  have hd1 : (1 / 5 : ℝ) ≤ 1 + deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) := by
    linarith [milnorMu_deriv_ge hε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)]
  have hd2 : (1 : ℝ) ≤ 1 - 2 * deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) := by
    linarith [milnorMu_deriv_nonpos hε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)]
  have hpos : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hx : p.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]))
    have hy : p.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]))
    exact hp (Prod.ext hx hy)
  nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

/-- The newly added handle region `{p | F_μ p ≤ -ε ∧ -ε ≤ morseModel p ∧ ‖x‖² + 2‖y‖² ≤ 2ε}`. -/
def handleAddedRegion (k m : ℕ) (ε : ℝ) : Set (Euc k × Euc m) :=
  {p | F_μ k m ε p ≤ -ε ∧ -ε ≤ morseModel k m p ∧ ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 ≤ 2 * ε}

/-- **Milnor Lemma 3**: The `(-ε)`-sublevel of `F_μ` contains `(0, 0)` and the entire handle core
`handleCore k m ε`, and decomposes as `{morseModel ≤ -ε} ∪ handleAddedRegion k m ε`. -/
theorem F_μ_sublevel_contains_core {k m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ((0 : Euc k), (0 : Euc m)) ∈ {p | F_μ k m ε p ≤ -ε} ∧
    handleCore k m ε ⊆ {p | F_μ k m ε p ≤ -ε} ∧
    {p : Euc k × Euc m | F_μ k m ε p ≤ -ε} =
      {p | morseModel k m p ≤ -ε} ∪ handleAddedRegion k m ε := by
  have hcore_all : ∀ x : Euc k, F_μ k m ε (x, (0 : Euc m)) ≤ -(6 / 5 : ℝ) * ε := by
    intro x
    unfold F_μ morseModel
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_zero]
    have hlin := milnorMu_lower_linear hε (sq_nonneg ‖x‖)
    nlinarith [sq_nonneg ‖x‖]
  refine ⟨by show F_μ k m ε (0, 0) ≤ -ε; linarith [hcore_all 0], ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨_, hy⟩
    subst hy
    show F_μ k m ε (x, 0) ≤ -ε
    linarith [hcore_all x]
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, handleAddedRegion]
    constructor
    · intro hF
      rcases le_or_gt (morseModel k m p) (-ε) with hm | hm
      · exact Or.inl hm
      · refine Or.inr ⟨hF, hm.le, ?_⟩
        by_contra hgt
        push Not at hgt
        have heq := ((F_μ_le_morseModel hε p).2).mpr hgt.le
        linarith
    · rintro (hm | ⟨hF, _, _⟩)
      · exact (F_μ_le_morseModel hε p).1.trans hm
      · exact hF

/-! ### Normalized Negative Gradient Flow of `F_μ` via `CompactVectorField` -/

/-- Uniform lower bound on `‖y‖²` and `‖∇ F_μ‖²` wherever `F_μ(x, y) ≥ -(115/100)ε`. -/
private lemma F_μ_grad_lower_bound {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Euc k × Euc m} (hp : -(115 / 100 : ℝ) * ε ≤ F_μ k m ε p) :
    ε / 52 ≤ ‖p.2‖ ^ 2 ∧ (1 / 13 : ℝ) * ε ≤ ‖prodEucIso k m (gradF_μ k m ε p)‖ ^ 2 := by
  have hlin := milnorMu_lower_linear hε (r := ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) (by positivity)
  have hF : F_μ k m ε p ≤ -(1 / 5 : ℝ) * ‖p.1‖ ^ 2 + (13 / 5 : ℝ) * ‖p.2‖ ^ 2 - (6 / 5 : ℝ) * ε := by
    unfold F_μ morseModel
    linarith
  have hy : ε / 52 ≤ ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg ‖p.1‖]
  have hgrad : (1 / 13 : ℝ) * ε ≤ ‖prodEucIso k m (gradF_μ k m ε p)‖ ^ 2 := by
    rw [prodEucIso_norm_sq]
    simp only [gradF_μ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hd2 : (1 : ℝ) ≤ 1 - 2 * deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) := by
      linarith [milnorMu_deriv_nonpos hε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)]
    have h4 : (4 : ℝ) ≤ (2 * (1 - 2 * deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2))) ^ 2 := by
      nlinarith
    nlinarith [sq_nonneg (‖p.1‖), sq_nonneg (-2 * (1 + deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)))]
  exact ⟨hy, hgrad⟩

/-- Smooth cutoff `χ(s)` equal to `1` on `[-ε, ε]` and `0` outside `[-(11/10)ε, (11/10)ε]`. -/
private noncomputable def morseTimeCutoff (ε : ℝ) (s : ℝ) : ℝ :=
  plateauBump (-ε) ε (ε / 10) s

/-- Smooth radial spatial cutoff `β(z)` equal to `1` for `‖z‖² ≤ 16ε` and `0` for `‖z‖² ≥ 20ε`. -/
private noncomputable def morseSpaceCutoff (ε : ℝ) {n : ℕ} (z : Euc n) : ℝ :=
  Real.smoothTransition ((20 * ε - ‖z‖ ^ 2) / (4 * ε))

/-- Cutoff normalized negative gradient vector field of `F_μ` on `Euc (k + m)`. -/
private noncomputable def morseFlowVec (k m : ℕ) (ε : ℝ) (z : Euc (k + m)) : Euc (k + m) :=
  let p := (prodEucIso k m).symm z
  let g := prodEucIso k m (gradF_μ k m ε p)
  (-(morseSpaceCutoff ε z * morseTimeCutoff ε (F_μ k m ε p)) / ‖g‖ ^ 2) • g

private lemma morseFlowVec_contDiff {k m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (morseFlowVec k m ε) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let p := (prodEucIso k m).symm z
  have hF_cd : ContDiff ℝ ∞ (fun w : Euc (k + m) => F_μ k m ε ((prodEucIso k m).symm w)) :=
    (F_μ_contDiff hε).comp (prodEucIso k m).symm.toContinuousLinearMap.contDiff
  by_cases hlow : F_μ k m ε p < -(11 / 10 : ℝ) * ε
  · have hopen : IsOpen {w : Euc (k + m) | F_μ k m ε ((prodEucIso k m).symm w) < -(11 / 10 : ℝ) * ε} :=
      isOpen_lt hF_cd.continuous continuous_const
    have hev : morseFlowVec k m ε =ᶠ[𝓝 z] fun _ => (0 : Euc (k + m)) := by
      filter_upwards [hopen.mem_nhds hlow] with w hw
      have hchi : morseTimeCutoff ε (F_μ k m ε ((prodEucIso k m).symm w)) = 0 :=
        plateauBump_zero_of_le (by linarith) (by linarith [hw])
      simp [morseFlowVec, hchi]
    exact (contDiffAt_const (c := (0 : Euc (k + m)))).congr_of_eventuallyEq hev
  · push Not at hlow
    have hgt : -(115 / 100 : ℝ) * ε < F_μ k m ε p := by linarith
    have hbeta : ContDiff ℝ ∞ (morseSpaceCutoff ε (n := k + m)) :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const (4 * ε))
    have hchi : ContDiff ℝ ∞ (fun w : Euc (k + m) => morseTimeCutoff ε (F_μ k m ε ((prodEucIso k m).symm w))) :=
      (plateauBump_contDiff (-ε) ε (ε / 10)).comp hF_cd
    have hg_cd : ContDiff ℝ ∞ (fun w : Euc (k + m) =>
        prodEucIso k m (gradF_μ k m ε ((prodEucIso k m).symm w))) := by
      have hf1 : ContDiff ℝ ∞ (fun w : Euc (k + m) => ((prodEucIso k m).symm w).1) :=
        contDiff_fst.comp (prodEucIso k m).symm.toContinuousLinearMap.contDiff
      have hf2 : ContDiff ℝ ∞ (fun w : Euc (k + m) => ((prodEucIso k m).symm w).2) :=
        contDiff_snd.comp (prodEucIso k m).symm.toContinuousLinearMap.contDiff
      have hr : ContDiff ℝ ∞ (fun w : Euc (k + m) =>
          ‖((prodEucIso k m).symm w).1‖ ^ 2 + 2 * ‖((prodEucIso k m).symm w).2‖ ^ 2) :=
        (hf1.norm_sq ℝ).add (contDiff_const.mul (hf2.norm_sq ℝ))
      have hd : ContDiff ℝ ∞ (fun r : ℝ => deriv (milnorMu ε) r) := by
        have heq : deriv (milnorMu ε) = fun r => -((4 / 5 : ℝ) * unitBump (r / (2 * ε))) :=
          funext (milnorMu_deriv_eq hε)
        rw [heq]
        exact (contDiff_const.mul (unitBump_contDiff.comp (contDiff_id.div_const _))).neg
      have hdc := hd.comp hr
      have hc1 : ContDiff ℝ ∞ (fun w : Euc (k + m) =>
          (-2 * (1 + deriv (milnorMu ε) (‖((prodEucIso k m).symm w).1‖ ^ 2 +
            2 * ‖((prodEucIso k m).symm w).2‖ ^ 2))) • ((prodEucIso k m).symm w).1) :=
        (contDiff_const.mul (contDiff_const.add hdc)).smul hf1
      have hc2 : ContDiff ℝ ∞ (fun w : Euc (k + m) =>
          (2 * (1 - 2 * deriv (milnorMu ε) (‖((prodEucIso k m).symm w).1‖ ^ 2 +
            2 * ‖((prodEucIso k m).symm w).2‖ ^ 2))) • ((prodEucIso k m).symm w).2) :=
        (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hdc))).smul hf2
      exact (prodEucIso k m).toContinuousLinearMap.contDiff.comp (hc1.prodMk hc2)
    have hdenom_ne : ‖prodEucIso k m (gradF_μ k m ε p)‖ ^ 2 ≠ 0 := by
      have hpos := (F_μ_grad_lower_bound hε hgt.le).2
      linarith
    have hnum : ContDiffAt ℝ 1
        (fun w : Euc (k + m) => -(morseSpaceCutoff ε w *
          morseTimeCutoff ε (F_μ k m ε ((prodEucIso k m).symm w)))) z :=
      ((hbeta.mul hchi).neg).contDiffAt.of_le (by exact_mod_cast le_top)
    have hden : ContDiffAt ℝ 1
        (fun w : Euc (k + m) => ‖prodEucIso k m (gradF_μ k m ε ((prodEucIso k m).symm w))‖ ^ 2) z :=
      (hg_cd.norm_sq ℝ).contDiffAt.of_le (by exact_mod_cast le_top)
    exact (hnum.div hden hdenom_ne).smul (hg_cd.contDiffAt.of_le (by exact_mod_cast le_top))

private lemma morseFlowVec_vanish_outside {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : Euc (k + m)} (hz : z ∉ Metric.closedBall (0 : Euc (k + m)) (Real.sqrt (20 * ε))) :
    morseFlowVec k m ε z = 0 := by
  have hgt : Real.sqrt (20 * ε) < ‖z‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hsq : 20 * ε < ‖z‖ ^ 2 := by
    have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 20 * ε)
    nlinarith [Real.sqrt_nonneg (20 * ε)]
  have hb0 : morseSpaceCutoff ε z = 0 := by
    unfold morseSpaceCutoff
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  simp [morseFlowVec, hb0]

private lemma morseFlowVec_norm_le {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Euc (k + m)) :
    ‖morseFlowVec k m ε z‖ ≤ Real.sqrt (13 / ε) := by
  let p := (prodEucIso k m).symm z
  let g := prodEucIso k m (gradF_μ k m ε p)
  by_cases hlow : F_μ k m ε p ≤ -(11 / 10 : ℝ) * ε
  · have hchi : morseTimeCutoff ε (F_μ k m ε p) = 0 :=
      plateauBump_zero_of_le (by linarith) (by linarith)
    simp only [morseFlowVec, p, hchi, mul_zero, neg_zero, zero_div, zero_smul, norm_zero]
    exact Real.sqrt_nonneg _
  · push Not at hlow
    have hge : -(115 / 100 : ℝ) * ε ≤ F_μ k m ε p := by linarith
    have hg_sq : (1 / 13 : ℝ) * ε ≤ ‖g‖ ^ 2 := (F_μ_grad_lower_bound hε hge).2
    have hg_pos : 0 < ‖g‖ := by
      have : 0 < ‖g‖ ^ 2 := by linarith
      nlinarith [norm_nonneg g]
    have hb0 : 0 ≤ morseSpaceCutoff ε z := Real.smoothTransition.nonneg _
    have hb1 : morseSpaceCutoff ε z ≤ 1 := Real.smoothTransition.le_one _
    have hc0 : 0 ≤ morseTimeCutoff ε (F_μ k m ε p) := plateauBump_nonneg _ _ _ _
    have hc1 : morseTimeCutoff ε (F_μ k m ε p) ≤ 1 := plateauBump_le_one _ _ _ _
    have hprod_le : morseSpaceCutoff ε z * morseTimeCutoff ε (F_μ k m ε p) ≤ 1 := by nlinarith
    have hprod_nonneg : 0 ≤ morseSpaceCutoff ε z * morseTimeCutoff ε (F_μ k m ε p) :=
      mul_nonneg hb0 hc0
    change ‖(-(morseSpaceCutoff ε z * morseTimeCutoff ε (F_μ k m ε p)) / ‖g‖ ^ 2) • g‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hprod_nonneg,
      abs_of_nonneg (sq_nonneg ‖g‖)]
    have hdiv : morseSpaceCutoff ε z * morseTimeCutoff ε (F_μ k m ε p) / ‖g‖ ^ 2 * ‖g‖ =
        (morseSpaceCutoff ε z * morseTimeCutoff ε (F_μ k m ε p)) / ‖g‖ := by
      field_simp [hg_pos.ne']
    rw [hdiv]
    have hinv : 1 / ‖g‖ ≤ Real.sqrt (13 / ε) := by
      have hsq1 : (1 / ‖g‖) ^ 2 ≤ (Real.sqrt (13 / ε)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
        have : (13 / ε)⁻¹ = (1 / 13 : ℝ) * ε := by field_simp
        linarith
      nlinarith [Real.sqrt_nonneg (13 / ε), div_nonneg zero_le_one hg_pos.le]
    calc (morseSpaceCutoff ε z * morseTimeCutoff ε (F_μ k m ε p)) / ‖g‖
        ≤ 1 / ‖g‖ := div_le_div_of_nonneg_right hprod_le hg_pos.le
      _ ≤ Real.sqrt (13 / ε) := hinv

/-- The `CompactVectorField (k + m)` generating Milnor's modified gradient flow for `F_μ`. -/
noncomputable def morseCompactVectorField (k m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    CompactVectorField (k + m) :=
  let hLip := exists_lipschitzWith_of_contDiff_vanish_outside
    (morseFlowVec_contDiff (k := k) (m := m) hε)
    (isCompact_closedBall (0 : Euc (k + m)) (Real.sqrt (20 * ε)))
    (fun _ hz => morseFlowVec_vanish_outside hε hz)
  { V := fun _ => morseFlowVec k m ε
    K := Classical.choose hLip
    M := Real.toNNReal (Real.sqrt (13 / ε))
    supp := Metric.closedBall (0 : Euc (k + m)) (Real.sqrt (20 * ε))
    isCompact_supp := isCompact_closedBall _ _
    continuous_time := fun _ => continuous_const
    lipschitz_space := fun _ => Classical.choose_spec hLip
    norm_le := fun _ z => by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      exact morseFlowVec_norm_le hε z
    vanish_outside := fun _ _ hz => morseFlowVec_vanish_outside hε hz }

/-- Derivative of `F_μ` along any integral curve of `morseCompactVectorField`. -/
private lemma hasDerivAt_F_μ_along_flow {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (t₀ t : ℝ)
    (z : Euc (k + m)) :
    HasDerivAt
      (fun τ => F_μ k m ε ((prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow t₀ τ z)))
      (-(morseSpaceCutoff ε ((morseCompactVectorField k m hε).globalFlow t₀ t z) *
        morseTimeCutoff ε (F_μ k m ε ((prodEucIso k m).symm
          ((morseCompactVectorField k m hε).globalFlow t₀ t z))))) t := by
  let VF := morseCompactVectorField k m hε
  let w := VF.globalFlow t₀ t z
  let p := (prodEucIso k m).symm w
  let g := prodEucIso k m (gradF_μ k m ε p)
  have hflow : HasDerivAt (fun τ => VF.globalFlow t₀ τ z) (morseFlowVec k m ε w) t :=
    VF.globalFlow_hasDerivAt t₀ t z
  have hcomp_p : HasDerivAt (fun τ => (prodEucIso k m).symm (VF.globalFlow t₀ τ z))
      ((prodEucIso k m).symm (morseFlowVec k m ε w)) t :=
    (prodEucIso k m).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hflow
  have hF : HasDerivAt (fun τ => F_μ k m ε ((prodEucIso k m).symm (VF.globalFlow t₀ τ z)))
      (inner ℝ (gradF_μ k m ε p).1 ((prodEucIso k m).symm (morseFlowVec k m ε w)).1 +
       inner ℝ (gradF_μ k m ε p).2 ((prodEucIso k m).symm (morseFlowVec k m ε w)).2) t := by
    have h := (hasFDerivAt_F_μ hε p).comp_hasDerivAt t hcomp_p
    simpa [Function.comp_def] using h
  convert hF using 1
  rw [← prodEucIso_inner, ContinuousLinearEquiv.apply_symm_apply]
  change -(morseSpaceCutoff ε w * morseTimeCutoff ε (F_μ k m ε p)) =
    inner ℝ g ((-(morseSpaceCutoff ε w * morseTimeCutoff ε (F_μ k m ε p)) / ‖g‖ ^ 2) • g)
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  by_cases hchi0 : morseTimeCutoff ε (F_μ k m ε p) = 0
  · simp [hchi0]
  · have hge : -(115 / 100 : ℝ) * ε ≤ F_μ k m ε p := by
      by_contra hlt
      push Not at hlt
      exact hchi0 (plateauBump_zero_of_le (by linarith) (by linarith))
    have hg_ne : ‖g‖ ^ 2 ≠ 0 := by linarith [(F_μ_grad_lower_bound hε hge).2]
    have hg_ne' : ‖g‖ ≠ 0 := fun h0 => hg_ne (by simp [h0])
    field_simp [hg_ne']

/-- Auxiliary `C¹` function `φ_C(s) = max(s - 3ε², 0)²` used to prove invariance of hyperbolic
cylinders `‖x‖² * ‖y‖² ≤ C` for `C ≥ 3ε²`. -/
private def hingeSq (c s : ℝ) : ℝ :=
  if s ≤ c then 0 else (s - c) ^ 2

private lemma hasDerivAt_hingeSq (c s : ℝ) :
    HasDerivAt (hingeSq c) (if s ≤ c then 0 else 2 * (s - c)) s := by
  rcases lt_trichotomy s c with hlt | rfl | hgt
  · have hle : s ≤ c := hlt.le
    rw [ite_eq_left hle]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with u hu
    simp [hingeSq, hu.le]
  · simp only [le_refl, ↓reduceIte]
    rw [hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro ε' hε'
    filter_upwards [Metric.ball_mem_nhds s hε'] with u hu
    rw [Metric.mem_ball, Real.dist_eq] at hu
    simp only [hingeSq, le_refl, ↓reduceIte, sub_zero]
    by_cases huc : u ≤ s
    · simp [huc, mul_nonneg hε'.le (abs_nonneg _)]
    · simp only [huc, ↓reduceIte, Real.norm_eq_abs, smul_zero, sub_zero, sq]
      simpa [abs_mul] using mul_le_mul_of_nonneg_right hu.le (abs_nonneg (u - s))
  · have hnot : ¬ s ≤ c := not_le.mpr hgt
    rw [ite_eq_right hnot]
    have h1 : HasDerivAt (fun u : ℝ => (u - c) ^ 2) (2 * (s - c)) s := by
      have h := ((hasDerivAt_id s).sub_const c).fun_pow 2
      simpa [pow_one] using h
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with u hu
    simp [hingeSq, not_le.mpr hu]

/-- Invariance of `‖x‖² * ‖y‖²` above `3ε²` along the flow of `morseCompactVectorField`. -/
private lemma morseFlow_preserves_hyperbolic {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    (t₀ t : ℝ) (z : Euc (k + m)) :
    hingeSq (3 * ε ^ 2)
      (‖((prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow t₀ t z)).1‖ ^ 2 *
       ‖((prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow t₀ t z)).2‖ ^ 2) =
    hingeSq (3 * ε ^ 2)
      (‖((prodEucIso k m).symm z).1‖ ^ 2 * ‖((prodEucIso k m).symm z).2‖ ^ 2) := by
  let VF := morseCompactVectorField k m hε
  let h : ℝ → ℝ := fun τ =>
    ‖((prodEucIso k m).symm (VF.globalFlow t₀ τ z)).1‖ ^ 2 *
    ‖((prodEucIso k m).symm (VF.globalFlow t₀ τ z)).2‖ ^ 2
  have hh_deriv : ∀ τ,
      HasDerivAt (fun s => hingeSq (3 * ε ^ 2) (h s)) 0 τ := by
    intro τ
    let w := VF.globalFlow t₀ τ z
    let p := (prodEucIso k m).symm w
    let v := (prodEucIso k m).symm (morseFlowVec k m ε w)
    have hflow := VF.globalFlow_hasDerivAt t₀ τ z
    have hp1 : HasDerivAt (fun s => ((prodEucIso k m).symm (VF.globalFlow t₀ s z)).1) v.1 τ :=
      ((ContinuousLinearMap.fst ℝ (Euc k) (Euc m)).comp
        (prodEucIso k m).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt τ hflow
    have hp2 : HasDerivAt (fun s => ((prodEucIso k m).symm (VF.globalFlow t₀ s z)).2) v.2 τ :=
      ((ContinuousLinearMap.snd ℝ (Euc k) (Euc m)).comp
        (prodEucIso k m).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt τ hflow
    have hu : HasDerivAt (fun s => ‖((prodEucIso k m).symm (VF.globalFlow t₀ s z)).1‖ ^ 2)
        (2 * inner ℝ p.1 v.1) τ := hasDerivAt_norm_sq_comp hp1
    have hv : HasDerivAt (fun s => ‖((prodEucIso k m).symm (VF.globalFlow t₀ s z)).2‖ ^ 2)
        (2 * inner ℝ p.2 v.2) τ := hasDerivAt_norm_sq_comp hp2
    have hmul : HasDerivAt h
        (2 * inner ℝ p.1 v.1 * ‖p.2‖ ^ 2 + ‖p.1‖ ^ 2 * (2 * inner ℝ p.2 v.2)) τ :=
      hu.mul hv
    have hcomp := (hasDerivAt_hingeSq (3 * ε ^ 2) (h τ)).comp τ hmul
    show HasDerivAt (hingeSq (3 * ε ^ 2) ∘ h) 0 τ
    convert hcomp using 1
    by_cases hle : h τ ≤ 3 * ε ^ 2
    · rw [ite_eq_left hle, zero_mul]
    · rw [ite_eq_right hle]
      push Not at hle
      have hgt2 : 2 * ε < ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
        have hsq : (2 * ε) ^ 2 < (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) ^ 2 := by
          have : 8 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) ≤ (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (‖p.1‖ ^ 2 - 2 * ‖p.2‖ ^ 2)]
          have : 3 * ε ^ 2 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := hle
          nlinarith
        nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
      have hd0 : deriv (milnorMu ε) (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) = 0 := by
        rw [milnorMu_deriv_eq hε]
        have h1 : 1 ≤ (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2) / (2 * ε) :=
          (one_le_div (by linarith)).mpr hgt2.le
        simp [unitBump_zero_of_one_le h1]
      set c := -(morseSpaceCutoff ε w * morseTimeCutoff ε (F_μ k m ε p)) /
        ‖prodEucIso k m (gradF_μ k m ε p)‖ ^ 2
      have hv_eq : v = c • gradF_μ k m ε p := by
        change (prodEucIso k m).symm (c • prodEucIso k m (gradF_μ k m ε p)) = _
        rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
      have hv1 : v.1 = (c * (-2)) • p.1 := by
        rw [hv_eq]
        simp [gradF_μ, hd0, smul_smul]
      have hv2 : v.2 = (c * 2) • p.2 := by
        rw [hv_eq]
        simp [gradF_μ, hd0, smul_smul]
      rw [hv1, hv2, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      ring
  have hconst := is_const_of_deriv_eq_zero
    (fun τ => (hh_deriv τ).differentiableAt) (fun τ => (hh_deriv τ).deriv) t t₀
  simpa [h, VF.globalFlow_self] using hconst

/-- Hyperbolic cylinder `Cyl(k, m, ε) = {(x, y) | ‖x‖² * ‖y‖² ≤ 4ε²}`, which strictly contains
the modification zone `{‖x‖² + 2‖y‖² ≤ 2ε}` and is invariant under `morseCompactVectorField`. -/
def morseCylinder (k m : ℕ) (ε : ℝ) : Set (Euc k × Euc m) :=
  {p | ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2}

lemma morseCylinder_contains_mod_zone {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Euc k × Euc m} (hp : ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 ≤ 2 * ε) :
    p ∈ morseCylinder k m ε := by
  show ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2
  have hu : ‖p.1‖ ^ 2 ≤ 2 * ε := by linarith [sq_nonneg ‖p.2‖]
  have hv : ‖p.2‖ ^ 2 ≤ ε := by linarith [sq_nonneg ‖p.1‖]
  nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

private lemma morseCylinder_slab_norm_sq_le {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Euc k × Euc m} (hcyl : p ∈ morseCylinder k m ε)
    (hlo : -(11 / 10 : ℝ) * ε ≤ F_μ k m ε p) (hhi : F_μ k m ε p ≤ (11 / 10 : ℝ) * ε) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 12 * ε := by
  have hmu0 := milnorMu_nonneg hε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)
  have hmu1 := milnorMu_le hε (‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2)
  have hdiff_lo : -(11 / 10 : ℝ) * ε ≤ -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    unfold F_μ morseModel at hlo; linarith
  have hdiff_hi : -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (27 / 10 : ℝ) * ε := by
    unfold F_μ morseModel at hhi; linarith
  have hu : ‖p.1‖ ^ 2 ≤ 4 * ε := by
    by_contra hgt
    push Not at hgt
    have hv : (29 / 10 : ℝ) * ε < ‖p.2‖ ^ 2 := by linarith
    have hprod : 4 * ε ^ 2 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by nlinarith
    exact not_lt_of_ge hcyl hprod
  have hv : ‖p.2‖ ^ 2 ≤ (67 / 10 : ℝ) * ε := by linarith
  linarith

/-- The cobordism slab `{p ∈ morseCylinder k m ε | -ε ≤ F_μ p ∧ morseModel p ≤ ε}` is compact. -/
theorem isCompact_morseCobordismSlab {k m : ℕ} {ε : ℝ} (hε : 0 < ε) :
    IsCompact {p : Euc k × Euc m | p ∈ morseCylinder k m ε ∧
      -ε ≤ F_μ k m ε p ∧ morseModel k m p ≤ ε} := by
  have hcl : IsClosed {p : Euc k × Euc m | p ∈ morseCylinder k m ε ∧
      -ε ≤ F_μ k m ε p ∧ morseModel k m p ≤ ε} := by
    have h1 : IsClosed (morseCylinder k m ε) :=
      isClosed_le (((continuous_norm.comp continuous_fst).pow 2).mul
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have h2 : IsClosed {p : Euc k × Euc m | -ε ≤ F_μ k m ε p} :=
      isClosed_le continuous_const (F_μ_contDiff hε).continuous
    have h3 : IsClosed {p : Euc k × Euc m | morseModel k m p ≤ ε} :=
      isClosed_le ((((continuous_norm.comp continuous_fst).pow 2).neg).add
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : {p : Euc k × Euc m | p ∈ morseCylinder k m ε ∧
      -ε ≤ F_μ k m ε p ∧ morseModel k m p ≤ ε} ⊆
      Metric.closedBall (0 : Euc k) (Real.sqrt (12 * ε)) ×ˢ
        Metric.closedBall (0 : Euc m) (Real.sqrt (12 * ε)) := by
    rintro p ⟨hcyl, hlo, hhi⟩
    have hFhi : F_μ k m ε p ≤ (11 / 10 : ℝ) * ε :=
      (F_μ_le_morseModel hε p).1.trans (by linarith)
    have hsum := morseCylinder_slab_norm_sq_le hε hcyl (by linarith) hFhi
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖p.1‖ ^ 2 ≤ (Real.sqrt (12 * ε)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith [sq_nonneg ‖p.2‖]
      nlinarith [norm_nonneg p.1, Real.sqrt_nonneg (12 * ε)]
    · rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖p.2‖ ^ 2 ≤ (Real.sqrt (12 * ε)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; linarith [sq_nonneg ‖p.1‖]
      nlinarith [norm_nonneg p.2, Real.sqrt_nonneg (12 * ε)]
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hcl hsub

/-- On `morseCylinder k m ε`, the time-`2ε` flow of `morseCompactVectorField` maps
`{morseModel ≤ ε}` identically onto `{F_μ ≤ -ε}`. -/
private lemma morseFlow_mem_sublevel_iff {k m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : Euc k × Euc m} (hcyl : p ∈ morseCylinder k m ε) :
    F_μ k m ε ((prodEucIso k m).symm
      ((morseCompactVectorField k m hε).globalFlow 0 (2 * ε) (prodEucIso k m p))) ≤ -ε ↔
    morseModel k m p ≤ ε := by
  let z := prodEucIso k m p
  let g : ℝ → ℝ := fun τ =>
    F_μ k m ε ((prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow 0 τ z))
  have hcyl_all : ∀ τ : ℝ,
      (prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow 0 τ z) ∈
        morseCylinder k m ε := by
    intro τ
    have hinv := morseFlow_preserves_hyperbolic hε 0 τ z
    have h0 : ‖((prodEucIso k m).symm z).1‖ ^ 2 * ‖((prodEucIso k m).symm z).2‖ ^ 2 ≤ 4 * ε ^ 2 := by
      simpa only [z, ContinuousLinearEquiv.symm_apply_apply] using
        (show ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2 from hcyl)
    show ‖((prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow 0 τ z)).1‖ ^ 2 *
      ‖((prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow 0 τ z)).2‖ ^ 2 ≤ 4 * ε ^ 2
    by_contra hgt
    push Not at hgt
    have hnot : ¬ (‖((prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow 0 τ z)).1‖ ^ 2 *
        ‖((prodEucIso k m).symm ((morseCompactVectorField k m hε).globalFlow 0 τ z)).2‖ ^ 2 ≤ 3 * ε ^ 2) := by
      nlinarith [sq_pos_of_pos hε]
    unfold hingeSq at hinv
    rw [ite_eq_right hnot] at hinv
    by_cases h0le : ‖((prodEucIso k m).symm z).1‖ ^ 2 * ‖((prodEucIso k m).symm z).2‖ ^ 2 ≤ 3 * ε ^ 2
    · rw [ite_eq_left h0le] at hinv
      nlinarith [sq_pos_of_pos hε]
    · rw [ite_eq_right h0le] at hinv
      nlinarith [sq_pos_of_pos hε]
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g (-(morseTimeCutoff ε (g τ))) τ := by
    intro τ
    have h := hasDerivAt_F_μ_along_flow hε 0 τ z
    convert h using 1
    by_cases hchi0 : morseTimeCutoff ε (g τ) = 0
    · dsimp only [g] at hchi0 ⊢
      rw [hchi0, mul_zero]
    · have hlo : -(11 / 10 : ℝ) * ε ≤ g τ := by
        by_contra hlt; push Not at hlt
        exact hchi0 (plateauBump_zero_of_le (by linarith) (by linarith))
      have hhi : g τ ≤ (11 / 10 : ℝ) * ε := by
        by_contra hgt; push Not at hgt
        exact hchi0 (plateauBump_zero_of_ge (by linarith) (by linarith))
      have hsum := morseCylinder_slab_norm_sq_le hε (hcyl_all τ) hlo hhi
      have hnorm : ‖(morseCompactVectorField k m hε).globalFlow 0 τ z‖ ^ 2 ≤ 12 * ε := by
        rw [← prodEucIso_symm_norm_sq]; exact hsum
      have hb1 : morseSpaceCutoff ε ((morseCompactVectorField k m hε).globalFlow 0 τ z) = 1 := by
        unfold morseSpaceCutoff
        exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
      dsimp only [g]
      rw [hb1, one_mul]
  have hg_diff : Differentiable ℝ g := fun τ => (hg_deriv τ).differentiableAt
  have hg_ant : Antitone g := antitone_of_deriv_nonpos hg_diff fun τ => by
    rw [(hg_deriv τ).deriv]
    unfold morseTimeCutoff
    linarith [plateauBump_nonneg (-ε) ε (ε / 10) (g τ)]
  have hg0 : g 0 = F_μ k m ε p := by simp [g, z]
  constructor
  · intro h2e
    have hge : -(2 * ε) ≤ g (2 * ε) - g 0 := by
      have hcont_cut : Continuous (fun τ => -(morseTimeCutoff ε (g τ))) :=
        ((plateauBump_contDiff (-ε) ε (ε / 10)).continuous.comp hg_diff.continuous).neg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * ε)
        (f := g) (fun τ _ => hg_deriv τ) (hcont_cut.intervalIntegrable _ _)
      rw [← hftc]
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ 2 * ε)
        ((continuous_const (y := (-1 : ℝ))).intervalIntegrable 0 (2 * ε))
        (hcont_cut.intervalIntegrable 0 (2 * ε))
        (fun τ _ => by
          change (-1 : ℝ) ≤ -(plateauBump (-ε) ε (ε / 10) (g τ))
          linarith [plateauBump_le_one (-ε) ε (ε / 10) (g τ)])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hF0 : F_μ k m ε p ≤ ε := by linarith
    have hmem : p ∈ {q | F_μ k m ε q ≤ ε} := hF0
    rw [F_μ_sublevel_eps_eq hε] at hmem
    exact hmem
  · intro hm
    have hF0 : g 0 ≤ ε := by
      rw [hg0]
      exact (F_μ_le_morseModel hε p).1.trans hm
    by_contra hgt
    push Not at hgt
    have hall : ∀ τ ∈ Icc (0 : ℝ) (2 * ε), HasDerivAt g (-1) τ := fun τ hτ => by
      have hlo : -ε ≤ g τ := le_of_lt (lt_of_lt_of_le hgt (hg_ant hτ.2))
      have hhi : g τ ≤ ε := (hg_ant hτ.1).trans hF0
      have h1 : morseTimeCutoff ε (g τ) = 1 := plateauBump_one_of_mem_Icc (by linarith) ⟨hlo, hhi⟩
      simpa [h1] using hg_deriv τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * ε)
      (f := g)
      (fun τ hτ => hall τ (by rwa [Set.uIcc_of_le (by linarith)] at hτ))
      ((continuous_const (y := (-1 : ℝ))).intervalIntegrable 0 (2 * ε))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hftc
    linarith

/-- The 1D autonomous `CompactVectorField 1` for `s'(t) = -morseTimeCutoff ε s`, used to give the
exact closed-form exterior `morseModel` flow outside `morseCylinder k m ε`. -/
private noncomputable def morse1DVectorField {ε : ℝ} (hε : 0 < ε) : CompactVectorField 1 :=
  let v : Euc 1 → Euc 1 := fun x => WithLp.toLp 2 fun _ => -(morseTimeCutoff ε (x 0))
  have hv_cd : ContDiff ℝ 1 v := by
    have h0 : ContDiff ℝ 1 (fun x : Euc 1 => x 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) (0 : Fin 1)).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).contDiff
    have hf : ContDiff ℝ 1 (fun x : Euc 1 => -(morseTimeCutoff ε (x 0))) :=
      (((plateauBump_contDiff (-ε) ε (ε / 10)).of_le (by exact_mod_cast le_top)).comp h0).neg
    have hpi : ContDiff ℝ 1 (fun x : Euc 1 => fun _ : Fin 1 => -(morseTimeCutoff ε (x 0))) := by
      rw [contDiff_pi]; intro _; exact hf
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi
  have hvan : ∀ x ∉ Metric.closedBall (0 : Euc 1) (2 * ε), v x = 0 := by
    intro x hx
    have hgt : 2 * ε < ‖x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have habs : 2 * ε < |x 0| := by
      have hsq : ‖x‖ ^ 2 = (x 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      have hnorm : ‖x‖ = |x 0| := by
        nlinarith [norm_nonneg x, abs_nonneg (x 0), sq_abs (x 0)]
      linarith
    have hchi : morseTimeCutoff ε (x 0) = 0 := by
      rcases le_or_gt 0 (x 0) with h0 | h0
      · rw [abs_of_nonneg h0] at habs
        exact plateauBump_zero_of_ge (by linarith) (by linarith)
      · rw [abs_of_neg h0] at habs
        exact plateauBump_zero_of_le (by linarith) (by linarith)
    ext i
    fin_cases i
    simp [v, hchi]
  let hLip := exists_lipschitzWith_of_contDiff_vanish_outside hv_cd (isCompact_closedBall _ _) hvan
  { V := fun _ => v
    K := Classical.choose hLip
    M := 1
    supp := Metric.closedBall (0 : Euc 1) (2 * ε)
    isCompact_supp := isCompact_closedBall _ _
    continuous_time := fun _ => continuous_const
    lipschitz_space := fun _ => Classical.choose_spec hLip
    norm_le := fun _ x => by
      have hsq : ‖v x‖ ^ 2 = (morseTimeCutoff ε (x 0)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [v, Real.norm_eq_abs, sq_abs]
      have h1 : 0 ≤ morseTimeCutoff ε (x 0) := plateauBump_nonneg _ _ _ _
      have h2 : morseTimeCutoff ε (x 0) ≤ 1 := plateauBump_le_one _ _ _ _
      have hle : ‖v x‖ ≤ 1 := by nlinarith [norm_nonneg (v x)]
      exact_mod_cast hle
    vanish_outside := fun _ _ hx => hvan _ hx }

/-- Scalar flow `ψ t s` of `d/dt s = -morseTimeCutoff ε s`. -/
private noncomputable def morse1DFlow {ε : ℝ} (hε : 0 < ε) (t₀ t s : ℝ) : ℝ :=
  (morse1DVectorField hε).globalFlow t₀ t (WithLp.toLp 2 fun _ => s) 0

private lemma morse1DFlow_self {ε : ℝ} (hε : 0 < ε) (t₀ s : ℝ) :
    morse1DFlow hε t₀ t₀ s = s := by
  simp [morse1DFlow, CompactVectorField.globalFlow_self]

private lemma morse1DFlow_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t₀ t s : ℝ) :
    HasDerivAt (fun τ => morse1DFlow hε t₀ τ s) (-(morseTimeCutoff ε (morse1DFlow hε t₀ t s))) t := by
  have h := (morse1DVectorField hε).globalFlow_hasDerivAt t₀ t (WithLp.toLp 2 fun _ => s)
  exact (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h

private lemma morse1DFlow_continuous {ε : ℝ} (hε : 0 < ε) (t₀ t : ℝ) :
    Continuous (morse1DFlow hε t₀ t) := by
  have h1 : Continuous (fun s : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => s) : Euc 1)) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)
  have h2 : Continuous ((morse1DVectorField hε).flowHomeo t₀ t) :=
    ((morse1DVectorField hε).flowHomeo t₀ t).continuous
  have h3 : Continuous (fun x : Euc 1 => x 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).continuous
  exact h3.comp (h2.comp h1)

private lemma morse1DFlow_inv_left {ε : ℝ} (hε : 0 < ε) (t₀ t s : ℝ) :
    morse1DFlow hε t t₀ (morse1DFlow hε t₀ t s) = s := by
  have heq : (WithLp.toLp 2 fun _ : Fin 1 => morse1DFlow hε t₀ t s) =
      (morse1DVectorField hε).globalFlow t₀ t (WithLp.toLp 2 fun _ => s) := by
    ext i; fin_cases i; rfl
  change (morse1DVectorField hε).globalFlow t t₀
    (WithLp.toLp 2 fun _ : Fin 1 => morse1DFlow hε t₀ t s) 0 = s
  rw [heq, CompactVectorField.globalFlow_inv_left]

private lemma morse1DFlow_le_iff {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    morse1DFlow hε 0 (2 * ε) s ≤ -ε ↔ s ≤ ε := by
  let g : ℝ → ℝ := fun τ => morse1DFlow hε 0 τ s
  have hg_deriv : ∀ τ, HasDerivAt g (-(morseTimeCutoff ε (g τ))) τ := fun τ =>
    morse1DFlow_hasDerivAt hε 0 τ s
  have hg_diff : Differentiable ℝ g := fun τ => (hg_deriv τ).differentiableAt
  have hg_ant : Antitone g := antitone_of_deriv_nonpos hg_diff fun τ => by
    rw [(hg_deriv τ).deriv]; unfold morseTimeCutoff
    linarith [plateauBump_nonneg (-ε) ε (ε / 10) (g τ)]
  have hg0 : g 0 = s := morse1DFlow_self hε 0 s
  constructor
  · intro h2e
    have hcont_cut : Continuous (fun τ => -(morseTimeCutoff ε (g τ))) :=
      ((plateauBump_contDiff (-ε) ε (ε / 10)).continuous.comp hg_diff.continuous).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * ε) (f := g)
      (fun τ _ => hg_deriv τ) (hcont_cut.intervalIntegrable _ _)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : (0 : ℝ) ≤ 2 * ε)
      ((continuous_const (y := (-1 : ℝ))).intervalIntegrable 0 (2 * ε))
      (hcont_cut.intervalIntegrable 0 (2 * ε))
      (fun τ _ => by
        change (-1 : ℝ) ≤ -(plateauBump (-ε) ε (ε / 10) (g τ))
        linarith [plateauBump_le_one (-ε) ε (ε / 10) (g τ)])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  · intro hs
    by_contra hgt
    push Not at hgt
    have hall : ∀ τ ∈ Icc (0 : ℝ) (2 * ε), HasDerivAt g (-1) τ := fun τ hτ => by
      have hlo : -ε ≤ g τ := le_of_lt (lt_of_lt_of_le hgt (hg_ant hτ.2))
      have hhi : g τ ≤ ε := (hg_ant hτ.1).trans (hg0.symm ▸ hs)
      have h1 : morseTimeCutoff ε (g τ) = 1 := plateauBump_one_of_mem_Icc (by linarith) ⟨hlo, hhi⟩
      simpa [h1] using hg_deriv τ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * ε) (f := g)
      (fun τ hτ => hall τ (by rwa [Set.uIcc_of_le (by linarith)] at hτ))
      ((continuous_const (y := (-1 : ℝ))).intervalIntegrable 0 (2 * ε))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hftc
    linarith

/-- Closed-form normalized gradient flow of `morseModel` on the exterior `{‖x‖² * ‖y‖² ≥ 4ε²}`. -/
noncomputable def morseExteriorFlow {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (t₀ t : ℝ)
    (p : Euc k × Euc m) : Euc k × Euc m :=
  let u := ‖p.1‖ ^ 2
  let v := ‖p.2‖ ^ 2
  let c := u * v
  let s := morse1DFlow hε t₀ t (v - u)
  let u' := (-s + Real.sqrt (s ^ 2 + 4 * c)) / 2
  let v' := (s + Real.sqrt (s ^ 2 + 4 * c)) / 2
  (Real.sqrt (u' / u) • p.1, Real.sqrt (v' / v) • p.2)

private lemma morseExteriorFlow_props {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (t₀ t : ℝ)
    {p : Euc k × Euc m} (hp : 0 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) :
    ‖(morseExteriorFlow hε t₀ t p).1‖ ^ 2 * ‖(morseExteriorFlow hε t₀ t p).2‖ ^ 2 =
      ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ∧
    morseModel k m (morseExteriorFlow hε t₀ t p) = morse1DFlow hε t₀ t (morseModel k m p) ∧
    morseExteriorFlow hε t t₀ (morseExteriorFlow hε t₀ t p) = p := by
  set u := ‖p.1‖ ^ 2
  set v := ‖p.2‖ ^ 2
  set c := u * v
  set s := morse1DFlow hε t₀ t (v - u)
  have hu_pos : 0 < u := by
    by_contra hle; push Not at hle
    have : u = 0 := le_antisymm hle (sq_nonneg _)
    dsimp only [c] at hp; rw [this, zero_mul] at hp; exact lt_irrefl _ hp
  have hv_pos : 0 < v := by
    by_contra hle; push Not at hle
    have : v = 0 := le_antisymm hle (sq_nonneg _)
    dsimp only [c] at hp; rw [this, mul_zero] at hp; exact lt_irrefl _ hp
  have hdisc_pos : 0 < s ^ 2 + 4 * c := by positivity
  have hsqrt_gt : |s| < Real.sqrt (s ^ 2 + 4 * c) := by
    have hsq : |s| ^ 2 < (Real.sqrt (s ^ 2 + 4 * c)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hdisc_pos.le]; linarith
    nlinarith [abs_nonneg s, Real.sqrt_nonneg (s ^ 2 + 4 * c)]
  have hu'_pos : 0 < (-s + Real.sqrt (s ^ 2 + 4 * c)) / 2 := by
    have := neg_le_abs s; linarith [le_abs_self s]
  have hv'_pos : 0 < (s + Real.sqrt (s ^ 2 + 4 * c)) / 2 := by
    have := neg_le_abs s; linarith [le_abs_self s]
  set u' := (-s + Real.sqrt (s ^ 2 + 4 * c)) / 2
  set v' := (s + Real.sqrt (s ^ 2 + 4 * c)) / 2
  set q := morseExteriorFlow hε t₀ t p
  have hn1 : ‖q.1‖ ^ 2 = u' := by
    simp only [q, morseExteriorFlow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt (div_nonneg hu'_pos.le hu_pos.le)]
    exact div_mul_cancel₀ u' hu_pos.ne'
  have hn2 : ‖q.2‖ ^ 2 = v' := by
    simp only [q, morseExteriorFlow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Real.sq_sqrt (div_nonneg hv'_pos.le hv_pos.le)]
    exact div_mul_cancel₀ v' hv_pos.ne'
  have hprod : u' * v' = c := by
    have hsq := Real.sq_sqrt hdisc_pos.le
    dsimp only [u', v']
    nlinarith
  have hsub : v' - u' = s := by dsimp only [u', v']; ring
  refine ⟨by rw [hn1, hn2, hprod], ?_, ?_⟩
  · unfold morseModel
    rw [hn1, hn2]
    have hvu : -u + v = v - u := by ring
    have hvu' : -u' + v' = v' - u' := by ring
    rw [hvu', hsub, hvu]
  · change (Real.sqrt (((-(morse1DFlow hε t t₀ (‖q.2‖ ^ 2 - ‖q.1‖ ^ 2)) +
        Real.sqrt ((morse1DFlow hε t t₀ (‖q.2‖ ^ 2 - ‖q.1‖ ^ 2)) ^ 2 +
          4 * (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2))) / 2) / ‖q.1‖ ^ 2) • q.1,
      Real.sqrt (((morse1DFlow hε t t₀ (‖q.2‖ ^ 2 - ‖q.1‖ ^ 2) +
        Real.sqrt ((morse1DFlow hε t t₀ (‖q.2‖ ^ 2 - ‖q.1‖ ^ 2)) ^ 2 +
          4 * (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2))) / 2) / ‖q.2‖ ^ 2) • q.2) = p
    rw [hn1, hn2, hprod, hsub, morse1DFlow_inv_left]
    have hdisc0 : (v - u) ^ 2 + 4 * c = (u + v) ^ 2 := by dsimp only [c]; ring
    have hsqrt0 : Real.sqrt ((v - u) ^ 2 + 4 * c) = u + v := by
      rw [hdisc0, Real.sqrt_sq (by linarith)]
    have hu0 : (-(v - u) + (u + v)) / 2 = u := by ring
    have hv0 : ((v - u) + (u + v)) / 2 = v := by ring
    rw [hsqrt0, hu0, hv0]
    have hm1 : Real.sqrt (u / u') * Real.sqrt (u' / u) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hu_pos.le hu'_pos.le)]
      have : u / u' * (u' / u) = 1 := by field_simp [hu_pos.ne', hu'_pos.ne']
      rw [this, Real.sqrt_one]
    have hm2 : Real.sqrt (v / v') * Real.sqrt (v' / v) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hv_pos.le hv'_pos.le)]
      have : v / v' * (v' / v) = 1 := by field_simp [hv_pos.ne', hv'_pos.ne']
      rw [this, Real.sqrt_one]
    ext1
    · change Real.sqrt (u / u') • (Real.sqrt (u' / u) • p.1) = p.1
      rw [smul_smul, hm1, one_smul]
    · change Real.sqrt (v / v') • (Real.sqrt (v' / v) • p.2) = p.2
      rw [smul_smul, hm2, one_smul]

/-- On the boundary `‖x‖² * ‖y‖² = 4ε²` of `morseCylinder k m ε`, `morseCompactVectorField` agrees
identically with the closed-form exterior `morseModel` flow `morseExteriorFlow`. -/
private lemma morseFlow_eq_exterior_on_bdry {k m : ℕ} {ε : ℝ} (hε : 0 < ε) (t₀ t : ℝ)
    {p : Euc k × Euc m} (hp : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 = 4 * ε ^ 2) :
    (prodEucIso k m).symm
      ((morseCompactVectorField k m hε).globalFlow t₀ t (prodEucIso k m p)) =
      morseExteriorFlow hε t₀ t p := by
  let VF := morseCompactVectorField k m hε
  let γ : ℝ → Euc (k + m) := fun τ => prodEucIso k m (morseExteriorFlow hε t₀ τ p)
  have hc_pos : 0 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by rw [hp]; positivity
  have hu_pos : 0 < ‖p.1‖ ^ 2 := by
    by_contra hle; push Not at hle
    have : ‖p.1‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    rw [this, zero_mul] at hc_pos; exact lt_irrefl _ hc_pos
  have hv_pos : 0 < ‖p.2‖ ^ 2 := by
    by_contra hle; push Not at hle
    have : ‖p.2‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    rw [this, mul_zero] at hc_pos; exact lt_irrefl _ hc_pos
  have hinit : γ t₀ = prodEucIso k m p := by
    dsimp only [γ]
    congr 1
    have h0 := (morseExteriorFlow_props hε t₀ t₀ hc_pos).2.2
    -- Directly evaluate at `t = t₀`
    simp only [morseExteriorFlow, morse1DFlow_self]
    have hdisc0 : (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) ^ 2 + 4 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) =
        (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 2 := by ring
    rw [hdisc0, Real.sqrt_sq (by positivity)]
    have h1 : (-(‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) / 2 = ‖p.1‖ ^ 2 := by ring
    have h2 : ((‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) + (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) / 2 = ‖p.2‖ ^ 2 := by ring
    rw [h1, h2, div_self hu_pos.ne', div_self hv_pos.ne', Real.sqrt_one, one_smul, one_smul]
  have hode : ∀ τ : ℝ, HasDerivAt γ (VF.V τ (γ τ)) τ := by
    intro τ
    set u := ‖p.1‖ ^ 2
    set v := ‖p.2‖ ^ 2
    set c := u * v
    let s : ℝ → ℝ := fun r => morse1DFlow hε t₀ r (v - u)
    let D : ℝ → ℝ := fun r => Real.sqrt ((s r) ^ 2 + 4 * c)
    let u' : ℝ → ℝ := fun r => (-s r + D r) / 2
    let v' : ℝ → ℝ := fun r => (s r + D r) / 2
    have hD_pos : 0 < (s τ) ^ 2 + 4 * c := by positivity
    have hD_sqrt_pos : 0 < D τ := Real.sqrt_pos.mpr hD_pos
    have hsqrt_gt : |s τ| < D τ := by
      have hsq : |s τ| ^ 2 < (D τ) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hD_pos.le]; linarith
      nlinarith [abs_nonneg (s τ), hD_sqrt_pos]
    have hu'_pos : 0 < u' τ := by
      dsimp only [u']; linarith [le_abs_self (s τ), neg_le_abs (s τ)]
    have hv'_pos : 0 < v' τ := by
      dsimp only [v']; linarith [le_abs_self (s τ), neg_le_abs (s τ)]
    have hs_deriv : HasDerivAt s (-(morseTimeCutoff ε (s τ))) τ :=
      morse1DFlow_hasDerivAt hε t₀ τ (v - u)
    have hD_deriv : HasDerivAt D ((s τ * (-(morseTimeCutoff ε (s τ)))) / D τ) τ := by
      have hinner : HasDerivAt (fun r => (s r) ^ 2 + 4 * c)
          (2 * s τ * (-(morseTimeCutoff ε (s τ)))) τ := by
        have h := (hs_deriv.pow 2).add_const (4 * c)
        convert h using 1; ring
      have hsqrt := hinner.sqrt hD_pos.ne'
      convert hsqrt using 1
      dsimp only [D]
      field_simp [hD_sqrt_pos.ne']
    have hu'_deriv : HasDerivAt u' (morseTimeCutoff ε (s τ) * u' τ / D τ) τ := by
      have h := (hs_deriv.neg.add hD_deriv).div_const 2
      convert h using 1
      dsimp only [u']
      field_simp [hD_sqrt_pos.ne']
      ring
    have hv'_deriv : HasDerivAt v' (-(morseTimeCutoff ε (s τ) * v' τ / D τ)) τ := by
      have h := (hs_deriv.add hD_deriv).div_const 2
      convert h using 1
      dsimp only [v']
      field_simp [hD_sqrt_pos.ne']
      ring
    have hα : HasDerivAt (fun r => Real.sqrt (u' r / u))
        ((morseTimeCutoff ε (s τ) / (2 * D τ)) * Real.sqrt (u' τ / u)) τ := by
      have h1 := (hu'_deriv.div_const u).sqrt (div_pos hu'_pos hu_pos).ne'
      convert h1 using 1
      have hsq : Real.sqrt (u' τ / u) ^ 2 = u' τ / u := Real.sq_sqrt (div_pos hu'_pos hu_pos).le
      have hne : Real.sqrt (u' τ / u) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hu'_pos hu_pos)).ne'
      field_simp [hD_sqrt_pos.ne', hu_pos.ne', hne]
      rw [hsq]
      field_simp [hu_pos.ne']
    have hβ : HasDerivAt (fun r => Real.sqrt (v' r / v))
        (-(morseTimeCutoff ε (s τ) / (2 * D τ)) * Real.sqrt (v' τ / v)) τ := by
      have h1 := (hv'_deriv.div_const v).sqrt (div_pos hv'_pos hv_pos).ne'
      convert h1 using 1
      have hsq : Real.sqrt (v' τ / v) ^ 2 = v' τ / v := Real.sq_sqrt (div_pos hv'_pos hv_pos).le
      have hne : Real.sqrt (v' τ / v) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hv'_pos hv_pos)).ne'
      field_simp [hD_sqrt_pos.ne', hv_pos.ne', hne]
      rw [hsq]
      field_simp [hv_pos.ne']
    have hpair : HasDerivAt (fun r => morseExteriorFlow hε t₀ r p)
        (((morseTimeCutoff ε (s τ) / (2 * D τ)) * Real.sqrt (u' τ / u)) • p.1,
         (-(morseTimeCutoff ε (s τ) / (2 * D τ)) * Real.sqrt (v' τ / v)) • p.2) τ :=
      (hα.smul_const p.1).prodMk (hβ.smul_const p.2)
    have hγ_deriv := (prodEucIso k m).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hpair
    show HasDerivAt ((prodEucIso k m).toContinuousLinearMap ∘ fun r => morseExteriorFlow hε t₀ r p)
      (VF.V τ (γ τ)) τ
    convert hγ_deriv using 1
    -- Verify `VF.V τ (γ τ)` equals the exact derivative vector
    let q := morseExteriorFlow hε t₀ τ p
    have hq_props := morseExteriorFlow_props hε t₀ τ hc_pos
    have hq_prod : ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 = 4 * ε ^ 2 := by
      rw [hq_props.1]; exact hp
    have hq_n1 : ‖q.1‖ ^ 2 = u' τ := by
      simp only [q, morseExteriorFlow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [Real.sq_sqrt (div_pos hu'_pos hu_pos).le]
      exact div_mul_cancel₀ _ hu_pos.ne'
    have hq_n2 : ‖q.2‖ ^ 2 = v' τ := by
      simp only [q, morseExteriorFlow, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [Real.sq_sqrt (div_pos hv'_pos hv_pos).le]
      exact div_mul_cancel₀ _ hv_pos.ne'
    have hq_r : 2 * ε < ‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2 := by
      have hsq : (2 * ε) ^ 2 < (‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2) ^ 2 := by
        have : 8 * (‖q.1‖ ^ 2 * ‖q.2‖ ^ 2) ≤ (‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (‖q.1‖ ^ 2 - 2 * ‖q.2‖ ^ 2)]
        rw [hq_prod] at this; nlinarith [sq_pos_of_pos hε]
      nlinarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
    have hmu0 : milnorMu ε (‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2) = 0 := milnorMu_zero_of_ge hε hq_r.le
    have hd0 : deriv (milnorMu ε) (‖q.1‖ ^ 2 + 2 * ‖q.2‖ ^ 2) = 0 := by
      rw [milnorMu_deriv_eq hε]
      simp [unitBump_zero_of_one_le ((one_le_div (by linarith)).mpr hq_r.le)]
    have hFq : F_μ k m ε q = s τ := by
      unfold F_μ
      rw [hmu0, sub_zero, hq_props.2.1]
      unfold morseModel
      have : -u + v = v - u := by ring
      rw [this]
    have hgrad_eq : gradF_μ k m ε q = ((-2 : ℝ) • q.1, (2 : ℝ) • q.2) := by
      simp [gradF_μ, hd0]
    have hgrad_norm : ‖prodEucIso k m (gradF_μ k m ε q)‖ ^ 2 = 4 * D τ := by
      rw [hgrad_eq, prodEucIso_norm_sq]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, hq_n1, hq_n2]
      have hsum : u' τ + v' τ = D τ := by dsimp only [u', v']; ring
      have habs : |(-2 : ℝ)| = 2 := by norm_num
      have habs2 : |(2 : ℝ)| = 2 := by norm_num
      rw [habs, habs2]
      linarith
    change morseFlowVec k m ε (prodEucIso k m q) = _
    simp only [morseFlowVec, ContinuousLinearEquiv.symm_apply_apply, hFq, hgrad_norm]
    by_cases hchi0 : morseTimeCutoff ε (s τ) = 0
    · simp only [hchi0, mul_zero, neg_zero, zero_div, zero_smul, zero_mul]
      exact (map_zero (prodEucIso k m)).symm
    · have hlo : -(11 / 10 : ℝ) * ε ≤ F_μ k m ε q := by
        rw [hFq]
        by_contra hlt; push Not at hlt
        exact hchi0 (plateauBump_zero_of_le (by linarith) (by linarith))
      have hhi : F_μ k m ε q ≤ (11 / 10 : ℝ) * ε := by
        rw [hFq]
        by_contra hgt; push Not at hgt
        exact hchi0 (plateauBump_zero_of_ge (by linarith) (by linarith))
      have hsum := morseCylinder_slab_norm_sq_le hε (by show ‖q.1‖ ^ 2 * ‖q.2‖ ^ 2 ≤ 4 * ε ^ 2; linarith)
        hlo hhi
      have hnorm : ‖prodEucIso k m q‖ ^ 2 ≤ 12 * ε := by rw [prodEucIso_norm_sq]; exact hsum
      have hb1 : morseSpaceCutoff ε (prodEucIso k m q) = 1 := by
        unfold morseSpaceCutoff
        exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
      rw [hb1, one_mul, hgrad_eq, ← map_smul]
      apply congrArg (prodEucIso k m)
      have hq1_eq : q.1 = Real.sqrt (u' τ / u) • p.1 := rfl
      have hq2_eq : q.2 = Real.sqrt (v' τ / v) • p.2 := rfl
      ext1
      · simp only [Prod.smul_fst, hq1_eq, smul_smul]
        congr 1
        field_simp [hD_sqrt_pos.ne']
        ring
      · simp only [Prod.smul_snd, hq2_eq, smul_smul]
        congr 1
        field_simp [hD_sqrt_pos.ne']
        ring
  have huniq := congrFun (VF.globalFlow_unique hinit hode) t
  rw [← huniq]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

/-- **Milnor's Crossing Theorem (`morse_crossing_diffeo_modified`, Milnor Theorem 3.2)**:
For every `k, m : ℕ` and `ε > 0`, the normalized negative gradient flow (built using
`SmoothFlow.CompactVectorField (k + m)` on the compact cobordism region inside `morseCylinder`
and glued smoothly along `∂morseCylinder` to the exact exterior `morseModel` flow) gives an
explicit global homeomorphism `Φ : (Euc k × Euc m) ≃ₜ (Euc k × Euc m)` such that:
1. `Φ '' {p | morseModel k m p ≤ ε} = {p | F_μ k m ε p ≤ -ε}` (and hence an explicit
   homeomorphism `{p | morseModel k m p ≤ ε} ≃ₜ {p | F_μ k m ε p ≤ -ε}`);
2. `Φ` preserves `morseCylinder k m ε` and restricts to a homeomorphism of the compactly cut-off
   sublevels `{p ∈ morseCylinder k m ε | morseModel k m p ≤ ε} ≃ₜ {p ∈ morseCylinder k m ε | F_μ k m ε p ≤ -ε}`;
3. On the exterior `{p | 4ε² ≤ ‖p.1‖² * ‖p.2‖²} ⊆ {p | 2ε ≤ ‖p.1‖² + 2‖p.2‖²}`, `Φ` agrees
   identically with the closed-form normalized gradient flow `morseExteriorFlow` of `morseModel`. -/
theorem morse_crossing_diffeo_modified (k m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : (Euc k × Euc m) ≃ₜ (Euc k × Euc m),
      (∀ p, F_μ k m ε (Φ p) ≤ -ε ↔ morseModel k m p ≤ ε) ∧
      (∀ p, p ∈ morseCylinder k m ε ↔ Φ p ∈ morseCylinder k m ε) ∧
      (∀ p, 4 * ε ^ 2 ≤ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 → Φ p = morseExteriorFlow hε 0 (2 * ε) p) ∧
      Nonempty ({p : Euc k × Euc m | morseModel k m p ≤ ε} ≃ₜ
        {p : Euc k × Euc m | F_μ k m ε p ≤ -ε}) := by
  classical
  let VF := morseCompactVectorField k m hε
  let inFlow : ℝ → ℝ → (Euc k × Euc m) → (Euc k × Euc m) := fun t₀ t p =>
    (prodEucIso k m).symm (VF.globalFlow t₀ t (prodEucIso k m p))
  let mapT : ℝ → ℝ → (Euc k × Euc m) → (Euc k × Euc m) := fun t₀ t p =>
    if ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2 then inFlow t₀ t p else morseExteriorFlow hε t₀ t p
  have hin_cont : ∀ t₀ t, Continuous (inFlow t₀ t) := fun t₀ t =>
    (prodEucIso k m).symm.continuous.comp
      ((VF.flowHomeo t₀ t).continuous.comp (prodEucIso k m).continuous)
  have hout_cont : ∀ t₀ t, ContinuousOn (morseExteriorFlow hε t₀ t)
      {p : Euc k × Euc m | 4 * ε ^ 2 ≤ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2} := by
    intro t₀ t
    let S := {p : Euc k × Euc m | 4 * ε ^ 2 ≤ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2}
    have hu_cont : Continuous (fun p : Euc k × Euc m => ‖p.1‖ ^ 2) :=
      (continuous_norm.comp continuous_fst).pow 2
    have hv_cont : Continuous (fun p : Euc k × Euc m => ‖p.2‖ ^ 2) :=
      (continuous_norm.comp continuous_snd).pow 2
    have hs_cont : Continuous (fun p : Euc k × Euc m => morse1DFlow hε t₀ t (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)) :=
      (morse1DFlow_continuous hε t₀ t).comp (hv_cont.sub hu_cont)
    have hD_cont : Continuous (fun p : Euc k × Euc m =>
        Real.sqrt ((morse1DFlow hε t₀ t (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)) ^ 2 +
          4 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2))) :=
      Real.continuous_sqrt.comp ((hs_cont.pow 2).add (continuous_const.mul (hu_cont.mul hv_cont)))
    have hu_ne : ∀ p ∈ S, ‖p.1‖ ^ 2 ≠ 0 := fun p hp h0 => by
      have : 4 * ε ^ 2 ≤ 0 := by simpa [S, h0] using hp
      nlinarith [sq_pos_of_pos hε]
    have hv_ne : ∀ p ∈ S, ‖p.2‖ ^ 2 ≠ 0 := fun p hp h0 => by
      have : 4 * ε ^ 2 ≤ 0 := by simpa [S, h0] using hp
      nlinarith [sq_pos_of_pos hε]
    have hc1 : ContinuousOn (fun p : Euc k × Euc m =>
        Real.sqrt (((-morse1DFlow hε t₀ t (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) +
          Real.sqrt ((morse1DFlow hε t₀ t (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)) ^ 2 +
            4 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2))) / 2) / ‖p.1‖ ^ 2) • p.1) S :=
      (Real.continuous_sqrt.comp_continuousOn
        ((((hs_cont.neg.add hD_cont).div_const 2).continuousOn).div hu_cont.continuousOn hu_ne)).smul
        continuous_fst.continuousOn
    have hc2 : ContinuousOn (fun p : Euc k × Euc m =>
        Real.sqrt (((morse1DFlow hε t₀ t (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2) +
          Real.sqrt ((morse1DFlow hε t₀ t (‖p.2‖ ^ 2 - ‖p.1‖ ^ 2)) ^ 2 +
            4 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2))) / 2) / ‖p.2‖ ^ 2) • p.2) S :=
      (Real.continuous_sqrt.comp_continuousOn
        ((((hs_cont.add hD_cont).div_const 2).continuousOn).div hv_cont.continuousOn hv_ne)).smul
        continuous_snd.continuousOn
    exact hc1.prodMk hc2
  have hmap_cont : ∀ t₀ t, Continuous (mapT t₀ t) := by
    intro t₀ t
    let C₁ := {p : Euc k × Euc m | ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2}
    let C₂ := {p : Euc k × Euc m | 4 * ε ^ 2 ≤ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2}
    have hC₁ : IsClosed C₁ :=
      isClosed_le (((continuous_norm.comp continuous_fst).pow 2).mul
        ((continuous_norm.comp continuous_snd).pow 2)) continuous_const
    have hC₂ : IsClosed C₂ :=
      isClosed_le continuous_const (((continuous_norm.comp continuous_fst).pow 2).mul
        ((continuous_norm.comp continuous_snd).pow 2))
    have hon₁ : ContinuousOn (mapT t₀ t) C₁ :=
      (hin_cont t₀ t).continuousOn.congr fun p hp => ite_eq_left hp
    have hon₂ : ContinuousOn (mapT t₀ t) C₂ :=
      (hout_cont t₀ t).congr fun p hp => by
        dsimp only [mapT]
        by_cases hle : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2
        · rw [ite_eq_left hle]
          exact morseFlow_eq_exterior_on_bdry hε t₀ t (le_antisymm hle hp)
        · exact ite_eq_right hle
    have hunion : ContinuousOn (mapT t₀ t) (C₁ ∪ C₂) := hon₁.union_of_isClosed hon₂ hC₁ hC₂
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext p; simp only [Set.mem_union, Set.mem_univ, iff_true, C₁, C₂]
      exact le_total (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) (4 * ε ^ 2)
    rw [hcov, continuousOn_univ] at hunion
    exact hunion
  have hcyl_in : ∀ t₀ t p, ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2 →
      ‖(inFlow t₀ t p).1‖ ^ 2 * ‖(inFlow t₀ t p).2‖ ^ 2 ≤ 4 * ε ^ 2 := by
    intro t₀ t p hp
    have hinv := morseFlow_preserves_hyperbolic hε t₀ t (prodEucIso k m p)
    by_contra hgt; push Not at hgt
    have hnot : ¬ (‖(inFlow t₀ t p).1‖ ^ 2 * ‖(inFlow t₀ t p).2‖ ^ 2 ≤ 3 * ε ^ 2) := by
      nlinarith [sq_pos_of_pos hε]
    simp only [inFlow, VF] at hgt hnot
    unfold hingeSq at hinv
    rw [ite_eq_right hnot, ContinuousLinearEquiv.symm_apply_apply] at hinv
    by_cases h0 : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 3 * ε ^ 2
    · rw [ite_eq_left h0] at hinv; nlinarith [sq_pos_of_pos hε]
    · rw [ite_eq_right h0] at hinv; nlinarith [sq_pos_of_pos hε]
  let Φ : (Euc k × Euc m) ≃ₜ (Euc k × Euc m) :=
    { toFun := mapT 0 (2 * ε)
      invFun := mapT (2 * ε) 0
      left_inv := fun p => by
        by_cases hp : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2
        · have hq := hcyl_in 0 (2 * ε) p hp
          simp only [mapT, hp, hq, ↓reduceIte, inFlow, ContinuousLinearEquiv.apply_symm_apply,
            CompactVectorField.globalFlow_inv_left, ContinuousLinearEquiv.symm_apply_apply]
        · push Not at hp
          have hpos : 0 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by linarith [sq_pos_of_pos hε]
          have hprops := morseExteriorFlow_props hε 0 (2 * ε) hpos
          have hq : ¬ (‖(morseExteriorFlow hε 0 (2 * ε) p).1‖ ^ 2 *
              ‖(morseExteriorFlow hε 0 (2 * ε) p).2‖ ^ 2 ≤ 4 * ε ^ 2) := by
            rw [hprops.1]; exact not_le.mpr hp
          simp only [mapT, not_le.mpr hp, hq, ↓reduceIte]
          exact hprops.2.2
      right_inv := fun p => by
        by_cases hp : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2
        · have hq := hcyl_in (2 * ε) 0 p hp
          simp only [mapT, hp, hq, ↓reduceIte, inFlow, ContinuousLinearEquiv.apply_symm_apply,
            CompactVectorField.globalFlow_inv_right, ContinuousLinearEquiv.symm_apply_apply]
        · push Not at hp
          have hpos : 0 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by linarith [sq_pos_of_pos hε]
          have hprops := morseExteriorFlow_props hε (2 * ε) 0 hpos
          have hq : ¬ (‖(morseExteriorFlow hε (2 * ε) 0 p).1‖ ^ 2 *
              ‖(morseExteriorFlow hε (2 * ε) 0 p).2‖ ^ 2 ≤ 4 * ε ^ 2) := by
            rw [hprops.1]; exact not_le.mpr hp
          simp only [mapT, not_le.mpr hp, hq, ↓reduceIte]
          exact hprops.2.2
      continuous_toFun := hmap_cont 0 (2 * ε)
      continuous_invFun := hmap_cont (2 * ε) 0 }
  have hsublevel : ∀ p, F_μ k m ε (Φ p) ≤ -ε ↔ morseModel k m p ≤ ε := by
    intro p
    by_cases hp : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2
    · change F_μ k m ε (mapT 0 (2 * ε) p) ≤ -ε ↔ _
      simp only [mapT, hp, ↓reduceIte, inFlow]
      exact morseFlow_mem_sublevel_iff hε hp
    · push Not at hp
      change F_μ k m ε (mapT 0 (2 * ε) p) ≤ -ε ↔ _
      simp only [mapT, not_le.mpr hp, ↓reduceIte]
      have hpos : 0 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by linarith [sq_pos_of_pos hε]
      have hprops := morseExteriorFlow_props hε 0 (2 * ε) hpos
      have hq_r : 2 * ε ≤ ‖(morseExteriorFlow hε 0 (2 * ε) p).1‖ ^ 2 +
          2 * ‖(morseExteriorFlow hε 0 (2 * ε) p).2‖ ^ 2 := by
        have hsq : (2 * ε) ^ 2 ≤ (‖(morseExteriorFlow hε 0 (2 * ε) p).1‖ ^ 2 +
            2 * ‖(morseExteriorFlow hε 0 (2 * ε) p).2‖ ^ 2) ^ 2 := by
          have h8 : 8 * (‖(morseExteriorFlow hε 0 (2 * ε) p).1‖ ^ 2 *
              ‖(morseExteriorFlow hε 0 (2 * ε) p).2‖ ^ 2) ≤
              (‖(morseExteriorFlow hε 0 (2 * ε) p).1‖ ^ 2 +
                2 * ‖(morseExteriorFlow hε 0 (2 * ε) p).2‖ ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (‖(morseExteriorFlow hε 0 (2 * ε) p).1‖ ^ 2 -
              2 * ‖(morseExteriorFlow hε 0 (2 * ε) p).2‖ ^ 2)]
          rw [hprops.1] at h8; nlinarith [sq_pos_of_pos hε]
        nlinarith [sq_nonneg ‖(morseExteriorFlow hε 0 (2 * ε) p).1‖,
          sq_nonneg ‖(morseExteriorFlow hε 0 (2 * ε) p).2‖]
      rw [((F_μ_le_morseModel hε _).2).mpr hq_r, hprops.2.1]
      exact morse1DFlow_le_iff hε (morseModel k m p)
  have hcyl_iff : ∀ p, p ∈ morseCylinder k m ε ↔ Φ p ∈ morseCylinder k m ε := by
    intro p
    constructor
    · intro hp
      change mapT 0 (2 * ε) p ∈ morseCylinder k m ε
      simp only [mapT, show ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2 from hp, ↓reduceIte]
      exact hcyl_in 0 (2 * ε) p hp
    · intro hFp
      by_contra hp
      have hgt : 4 * ε ^ 2 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := lt_of_not_ge hp
      have hpos : 0 < ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 := by linarith [sq_pos_of_pos hε]
      have hprops := morseExteriorFlow_props hε 0 (2 * ε) hpos
      have hEq : Φ p = morseExteriorFlow hε 0 (2 * ε) p := by
        change mapT 0 (2 * ε) p = _; simp [mapT, not_le.mpr hgt]
      rw [hEq] at hFp
      change ‖(morseExteriorFlow hε 0 (2 * ε) p).1‖ ^ 2 *
        ‖(morseExteriorFlow hε 0 (2 * ε) p).2‖ ^ 2 ≤ 4 * ε ^ 2 at hFp
      rw [hprops.1] at hFp
      linarith
  have hext : ∀ p, 4 * ε ^ 2 ≤ ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 → Φ p = morseExteriorFlow hε 0 (2 * ε) p := by
    intro p hp
    change mapT 0 (2 * ε) p = _
    by_cases hle : ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 4 * ε ^ 2
    · simp only [mapT, hle, ↓reduceIte, inFlow]
      exact morseFlow_eq_exterior_on_bdry hε 0 (2 * ε) (le_antisymm hle hp)
    · simp [mapT, hle]
  let eSub : {p : Euc k × Euc m | morseModel k m p ≤ ε} ≃ₜ
      {p : Euc k × Euc m | F_μ k m ε p ≤ -ε} :=
    { toFun := fun p => ⟨Φ p.1, (hsublevel p.1).mpr p.2⟩
      invFun := fun q => ⟨Φ.symm q.1, (hsublevel (Φ.symm q.1)).mp (by rw [Φ.apply_symm_apply]; exact q.2)⟩
      left_inv := fun p => Subtype.ext (Φ.symm_apply_apply p.1)
      right_inv := fun q => Subtype.ext (Φ.apply_symm_apply q.1)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨Φ, hsublevel, hcyl_iff, hext, ⟨eSub⟩⟩

/-! ### Explicit Handle Homeomorphism (`k = 0` and General `(k, m)`) -/

/-- **0-handle creation (`k = 0`)**: For `k = 0`, `{morseModel 0 m ≤ -ε} = ∅` and
`{morseModel 0 m ≤ ε}` is explicitly homeomorphic to the closed unit `m`-disk `D^m`. -/
theorem morse_crossing_homeo_handle_zero (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    {p : Euc 0 × Euc m | morseModel 0 m p ≤ -ε} = ∅ ∧
    Nonempty ({p : Euc 0 × Euc m | morseModel 0 m p ≤ ε} ≃ₜ unitDisk m) := by
  have hnorm0 : ∀ x : Euc 0, ‖x‖ = 0 := fun x => by
    rw [Subsingleton.elim x 0, norm_zero]
  constructor
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, morseModel, hnorm0 x,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_add]
    linarith [sq_nonneg ‖y‖]
  · refine ⟨{
      toFun := fun p => ⟨(1 / Real.sqrt ε) • p.1.2, by
        rw [unitDisk, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hε))]
        have hp : ‖p.1.2‖ ^ 2 ≤ ε := by
          have := p.2
          simp only [Set.mem_ofPred_eq, morseModel, hnorm0 p.1.1, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, neg_zero, zero_add] at this
          exact this
        have hle : ‖p.1.2‖ ≤ Real.sqrt ε := by
          have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
          nlinarith [norm_nonneg p.1.2, Real.sqrt_nonneg ε]
        rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr hε)]
        exact hle⟩
      invFun := fun y => ⟨(0, Real.sqrt ε • y.1), by
        simp only [Set.mem_ofPred_eq, morseModel, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, neg_zero, zero_add, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg ε), mul_pow, Real.sq_sqrt hε.le]
        have hy : ‖y.1‖ ≤ 1 := by
          have h : y.1 ∈ Metric.closedBall (0 : Euc m) 1 := y.2
          rwa [Metric.mem_closedBall, dist_zero_right] at h
        have hysq : ‖y.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y.1]
        nlinarith⟩
      left_inv := fun p => by
        apply Subtype.ext
        ext1
        · exact Subsingleton.elim _ _
        · simp only [smul_smul]
          have : Real.sqrt ε * (1 / Real.sqrt ε) = 1 :=
            mul_one_div_cancel (Real.sqrt_pos.mpr hε).ne'
          rw [this, one_smul]
      right_inv := fun y => by
        apply Subtype.ext
        simp only [smul_smul]
        have : (1 / Real.sqrt ε) * Real.sqrt ε = 1 :=
          one_div_mul_cancel (Real.sqrt_pos.mpr hε).ne'
        rw [this, one_smul]
      continuous_toFun := by
        have h : Continuous (fun p : {p : Euc 0 × Euc m | morseModel 0 m p ≤ ε} =>
            (1 / Real.sqrt ε) • p.1.2) :=
          (continuous_snd.comp continuous_subtype_val).const_smul (1 / Real.sqrt ε)
        exact h.subtype_mk _
      continuous_invFun := by
        have h : Continuous (fun y : unitDisk m => ((0 : Euc 0), Real.sqrt ε • y.1)) :=
          continuous_const.prodMk (continuous_subtype_val.const_smul (Real.sqrt ε))
        exact h.subtype_mk _ }⟩

/-- Slice function `h_U(v) = (1 - U) v - U ε - milnorMu ε ((U + 2) v + U ε)` along the ray
`u = U (v + ε)`. -/
private noncomputable def handleSliceFn (ε U v : ℝ) : ℝ :=
  (1 - U) * v - U * ε - milnorMu ε ((U + 2) * v + U * ε)

/-- Upper endpoint `v_hi(U) = (2 - U) ε / (U + 2)` where `(U + 2) v + U ε = 2ε`. -/
private noncomputable def handleSliceHi (ε U : ℝ) : ℝ :=
  (2 - U) * ε / (U + 2)

private lemma handleSliceFn_strictMono {ε U : ℝ} (hε : 0 < ε) (hU : U ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (handleSliceFn ε U) (Icc (0 : ℝ) (handleSliceHi ε U)) := by
  have hcont : Continuous (handleSliceFn ε U) :=
    ((continuous_const.mul continuous_id).sub continuous_const).sub
      ((milnorMu_contDiff hε).continuous.comp
        ((continuous_const.mul continuous_id).add continuous_const))
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn ?_
  intro v hv
  rw [interior_Icc] at hv
  have hderiv : HasDerivAt (handleSliceFn ε U)
      ((1 - U) - (U + 2) * deriv (milnorMu ε) ((U + 2) * v + U * ε)) v := by
    have h1 : HasDerivAt (fun w : ℝ => (1 - U) * w - U * ε) (1 - U) v := by
      simpa using ((hasDerivAt_id v).const_mul (1 - U)).sub_const (U * ε)
    have hr : HasDerivAt (fun w : ℝ => (U + 2) * w + U * ε) (U + 2) v := by
      simpa using ((hasDerivAt_id v).const_mul (U + 2)).add_const (U * ε)
    have hmu : HasDerivAt (milnorMu ε) (deriv (milnorMu ε) ((U + 2) * v + U * ε))
        ((U + 2) * v + U * ε) := by
      rw [milnorMu_deriv_eq hε]; exact milnorMu_hasDerivAt hε _
    have hcomp := hmu.comp v hr
    have hfun : handleSliceFn ε U =
        (fun w => (1 - U) * w - U * ε) - milnorMu ε ∘ (fun w => (U + 2) * w + U * ε) := rfl
    rw [hfun]
    convert h1.sub hcomp using 1
    ring
  rw [hderiv.deriv]
  have hr_pos : 0 < (U + 2) * v + U * ε := by
    have : 0 ≤ U * ε := mul_nonneg hU.1 hε.le
    have : 0 < (U + 2) * v := mul_pos (by linarith [hU.1]) hv.1
    linarith
  have hr_lt : (U + 2) * v + U * ε < 2 * ε := by
    have hhi : v < (2 - U) * ε / (U + 2) := hv.2
    have hmul : (U + 2) * v < (2 - U) * ε := by
      rwa [lt_div_iff₀ (by linarith [hU.1] : (0 : ℝ) < U + 2), mul_comm] at hhi
    linarith
  have hd_neg : deriv (milnorMu ε) ((U + 2) * v + U * ε) < 0 :=
    milnorMu_deriv_neg_of_mem_Ioo hε ⟨hr_pos, hr_lt⟩
  nlinarith [hU.1, hU.2]

private lemma exists_unique_handleSliceRoot {ε U : ℝ} (hε : 0 < ε) (hU : U ∈ Icc (0 : ℝ) 1) :
    ∃! v, v ∈ Icc (0 : ℝ) (handleSliceHi ε U) ∧ handleSliceFn ε U v = -ε := by
  have hhi_pos : 0 < handleSliceHi ε U :=
    div_pos (mul_pos (by linarith [hU.2]) hε) (by linarith [hU.1])
  have h0_lt : handleSliceFn ε U 0 < -ε := by
    unfold handleSliceFn
    simp only [mul_zero, zero_sub, zero_add]
    have hlin := milnorMu_lower_linear hε (mul_nonneg hU.1 hε.le)
    nlinarith [hU.1]
  have hhi_ge : -ε ≤ handleSliceFn ε U (handleSliceHi ε U) := by
    unfold handleSliceFn handleSliceHi
    have hr : (U + 2) * ((2 - U) * ε / (U + 2)) + U * ε = 2 * ε := by
      have hne : U + 2 ≠ 0 := by linarith [hU.1]
      field_simp [hne]; ring
    rw [hr, milnorMu_zero_of_ge hε le_rfl, sub_zero]
    have hne : (0 : ℝ) < U + 2 := by linarith [hU.1]
    have h1 : (1 - U) * ((2 - U) * ε / (U + 2)) - U * ε + ε =
        4 * (1 - U) * ε / (U + 2) := by
      field_simp [hne.ne']; ring
    have hpos : 0 ≤ 4 * (1 - U) * ε / (U + 2) :=
      div_nonneg (by nlinarith [hU.2]) hne.le
    linarith
  have hcont : ContinuousOn (handleSliceFn ε U) (Icc (0 : ℝ) (handleSliceHi ε U)) :=
    (((continuous_const.mul continuous_id).sub continuous_const).sub
      ((milnorMu_contDiff hε).continuous.comp
        ((continuous_const.mul continuous_id).add continuous_const))).continuousOn
  have hmem : -ε ∈ Icc (handleSliceFn ε U 0) (handleSliceFn ε U (handleSliceHi ε U)) :=
    ⟨h0_lt.le, hhi_ge⟩
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hhi_pos.le hcont hmem
  refine ⟨v, ⟨hv_mem, hv_eq⟩, ?_⟩
  intro w ⟨hw_mem, hw_eq⟩
  exact (handleSliceFn_strictMono hε hU).injOn hw_mem hv_mem (hw_eq.trans hv_eq.symm)

/-- The positive continuous radial profile `v_*(U)` characterizing the upper boundary `{F_μ = -ε}`
of the added handle region along the ray `‖x‖² = U (‖y‖² + ε)`. -/
private noncomputable def handleRadius (ε : ℝ) (hε : 0 < ε) (U : ℝ) : ℝ :=
  if hU : U ∈ Icc (0 : ℝ) 1 then (exists_unique_handleSliceRoot hε hU).choose else ε / 3

private lemma handleRadius_spec {ε U : ℝ} (hε : 0 < ε) (hU : U ∈ Icc (0 : ℝ) 1) :
    handleRadius ε hε U ∈ Icc (0 : ℝ) (handleSliceHi ε U) ∧
    handleSliceFn ε U (handleRadius ε hε U) = -ε := by
  simp only [handleRadius, hU, ↓reduceDIte]
  exact (exists_unique_handleSliceRoot hε hU).choose_spec.1

private lemma handleRadius_pos {ε U : ℝ} (hε : 0 < ε) (hU : U ∈ Icc (0 : ℝ) 1) :
    0 < handleRadius ε hε U := by
  have hspec := handleRadius_spec hε hU
  rcases eq_or_lt_of_le hspec.1.1 with h0 | hpos
  · exfalso
    have hval := hspec.2
    rw [← h0] at hval
    unfold handleSliceFn at hval
    simp only [mul_zero, zero_sub, zero_add] at hval
    have hlin := milnorMu_lower_linear hε (mul_nonneg hU.1 hε.le)
    nlinarith [hU.1]
  · exact hpos

private lemma handleRadius_continuousOn {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (handleRadius ε hε) (Icc (0 : ℝ) 1) := by
  intro U₀ hU₀
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  set v₀ := handleRadius ε hε U₀
  have hv₀_spec := handleRadius_spec hε hU₀
  have hv₀_pos : 0 < v₀ := handleRadius_pos hε hU₀
  have hjoint : Continuous (fun p : ℝ × ℝ => handleSliceFn ε p.1 p.2) :=
    (((continuous_const.sub continuous_fst).mul continuous_snd).sub
      (continuous_fst.mul continuous_const)).sub
      ((milnorMu_contDiff hε).continuous.comp
        (((continuous_fst.add continuous_const).mul continuous_snd).add
          (continuous_fst.mul continuous_const)))
  -- Lower bound neighborhood: `v₀ - δ' < handleRadius U` for `U` near `U₀`
  let δ' := min (δ / 2) (v₀ / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos hv₀_pos)
  have hlo_mem : v₀ - δ' ∈ Icc (0 : ℝ) (handleSliceHi ε U₀) :=
    ⟨by have := min_le_right (δ / 2) (v₀ / 2); linarith,
     by linarith [hv₀_spec.1.2]⟩
  have hlo_lt : handleSliceFn ε U₀ (v₀ - δ') < -ε := by
    rw [← hv₀_spec.2]
    exact handleSliceFn_strictMono hε hU₀ hlo_mem hv₀_spec.1 (by linarith)
  have hlo_cont : Continuous (fun U : ℝ => handleSliceFn ε U (v₀ - δ')) :=
    hjoint.comp (continuous_id.prodMk continuous_const)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt hlo_cont continuous_const) U₀ hlo_lt
  -- Upper bound neighborhood: `handleRadius U < v₀ + δ/2` for `U` near `U₀`
  have hhi_nbhd : ∃ r₂ > 0, ∀ U ∈ Icc (0 : ℝ) 1, dist U U₀ < r₂ →
      handleRadius ε hε U < v₀ + δ / 2 := by
    by_cases hcase : v₀ + δ / 2 ≤ handleSliceHi ε U₀
    · have hhi_mem : v₀ + δ / 2 ∈ Icc (0 : ℝ) (handleSliceHi ε U₀) :=
        ⟨by linarith, hcase⟩
      have hhi_gt : -ε < handleSliceFn ε U₀ (v₀ + δ / 2) := by
        rw [← hv₀_spec.2]
        exact handleSliceFn_strictMono hε hU₀ hv₀_spec.1 hhi_mem (by linarith)
      have hhi_cont : Continuous (fun U : ℝ => handleSliceFn ε U (v₀ + δ / 2)) :=
        hjoint.comp (continuous_id.prodMk continuous_const)
      obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
        Metric.isOpen_iff.mp (isOpen_lt continuous_const hhi_cont) U₀ hhi_gt
      refine ⟨r₂, hr₂_pos, fun U hU hdist => ?_⟩
      have hgt : -ε < handleSliceFn ε U (v₀ + δ / 2) := hr₂ hdist
      have hspecU := handleRadius_spec hε hU
      by_contra hge
      push Not at hge
      by_cases hle_hi : v₀ + δ / 2 ≤ handleSliceHi ε U
      · have hle_val : handleSliceFn ε U (v₀ + δ / 2) ≤ handleSliceFn ε U (handleRadius ε hε U) :=
          (handleSliceFn_strictMono hε hU).monotoneOn ⟨by linarith, hle_hi⟩ hspecU.1 hge
        linarith [hspecU.2]
      · push Not at hle_hi
        linarith [hspecU.1.2]
    · push Not at hcase
      have hhi_cont : ContinuousOn (handleSliceHi ε) (Icc (0 : ℝ) 1) :=
        ((continuous_const.sub continuous_id).mul continuous_const).continuousOn.div
          (continuous_id.add continuous_const).continuousOn (fun U hU => by linarith [hU.1])
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousWithinAt_iff.mp (hhi_cont U₀ hU₀)
        (v₀ + δ / 2 - handleSliceHi ε U₀) (by linarith)
      refine ⟨r₂, hr₂_pos, fun U hU hdist => ?_⟩
      have hdiff := hr₂ hU hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith [(handleRadius_spec hε hU).1.2]
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hhi_nbhd
  -- Ensure `v₀ - δ' < handleSliceHi ε U` near `U₀` (since `v₀ ≤ handleSliceHi ε U₀`)
  have hhi_cont0 : ContinuousOn (handleSliceHi ε) (Icc (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn (fun U hU => by linarith [hU.1])
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.continuousWithinAt_iff.mp (hhi_cont0 U₀ hU₀) δ' hδ'_pos
  refine ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos, fun U hU hdist => ?_⟩
  have h1 : dist U U₀ < r₁ := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : dist U U₀ < r₂ := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : dist U U₀ < r₃ := lt_of_lt_of_le hdist (min_le_right _ _)
  have hup : handleRadius ε hε U < v₀ + δ / 2 := hr₂ U hU h2
  have hlow : v₀ - δ' < handleRadius ε hε U := by
    have hltU : handleSliceFn ε U (v₀ - δ') < -ε := hr₁ h1
    have hspecU := handleRadius_spec hε hU
    have hhi_diff := hr₃ hU h3
    rw [Real.dist_eq, abs_lt] at hhi_diff
    have hle_hi : v₀ - δ' ≤ handleSliceHi ε U := by linarith [hv₀_spec.1.2]
    by_contra hge
    push Not at hge
    have hle_val : handleSliceFn ε U (handleRadius ε hε U) ≤ handleSliceFn ε U (v₀ - δ') :=
      (handleSliceFn_strictMono hε hU).monotoneOn hspecU.1 ⟨by linarith [hlo_mem.1], hle_hi⟩ hge
    linarith [hspecU.2]
  rw [Real.dist_eq, abs_lt]
  have hδ'_le : δ' ≤ δ / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

/-- **Explicit Handle-Attachment Homeomorphism (`morse_crossing_homeo_handle`)**:
For ALL `k, m : ℕ` (in particular `k ≥ 1, m ≥ 1`) and `ε > 0`, the newly added region
`handleAddedRegion k m ε` is explicitly homeomorphic to `unitDisk k × unitDisk m` (`D^k × D^m`),
identifying:
- the attaching sphere `S^{k-1} × D^m` with `{p ∈ handleAddedRegion k m ε | morseModel k m p = -ε}`;
- the handle core `D^k × {0}` with `handleCore k m ε`;
- the handle cocore `{0} × D^m` with `{p ∈ handleAddedRegion k m ε | p.1 = 0}`;
- the upper boundary `D^k × S^{m-1}` with `{p ∈ handleAddedRegion k m ε | F_μ k m ε p = -ε}`. -/
theorem morse_crossing_homeo_handle (k m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : handleAddedRegion k m ε ≃ₜ (unitDisk k × unitDisk m),
      (∀ p : handleAddedRegion k m ε,
        (e p).1.1 ∈ unitSphere k ↔ morseModel k m p.1 = -ε) ∧
      (∀ p : handleAddedRegion k m ε,
        (e p).2.1 = 0 ↔ p.1 ∈ handleCore k m ε) ∧
      (∀ p : handleAddedRegion k m ε,
        (e p).1.1 = 0 ↔ p.1.1 = 0) ∧
      (∀ p : handleAddedRegion k m ε,
        (e p).2.1 ∈ unitSphere m ↔ F_μ k m ε p.1 = -ε) := by
  let Ufun : Euc k × Euc m → ℝ := fun p => ‖p.1‖ ^ 2 / (‖p.2‖ ^ 2 + ε)
  have hU_mem : ∀ p ∈ handleAddedRegion k m ε, Ufun p ∈ Icc (0 : ℝ) 1 := by
    rintro p ⟨_, hlo, _⟩
    have hden : 0 < ‖p.2‖ ^ 2 + ε := by positivity
    refine ⟨div_nonneg (sq_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
    unfold morseModel at hlo; linarith
  have hslice_eq : ∀ p : Euc k × Euc m,
      handleSliceFn ε (Ufun p) (‖p.2‖ ^ 2) = F_μ k m ε p := by
    intro p
    have hden : (‖p.2‖ ^ 2 + ε) ≠ 0 := by positivity
    have hUeq : Ufun p * (‖p.2‖ ^ 2 + ε) = ‖p.1‖ ^ 2 := div_mul_cancel₀ _ hden
    unfold handleSliceFn F_μ morseModel
    have h1 : (1 - Ufun p) * ‖p.2‖ ^ 2 - Ufun p * ε = -‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      linarith [hUeq]
    have h2 : (Ufun p + 2) * ‖p.2‖ ^ 2 + Ufun p * ε = ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
      linarith [hUeq]
    rw [h1, h2]
  have hv_le_rad : ∀ p ∈ handleAddedRegion k m ε,
      ‖p.2‖ ^ 2 ≤ handleRadius ε hε (Ufun p) := by
    intro p hp
    have hU := hU_mem p hp
    have hden : (‖p.2‖ ^ 2 + ε) ≠ 0 := by positivity
    have hUeq : Ufun p * (‖p.2‖ ^ 2 + ε) = ‖p.1‖ ^ 2 := div_mul_cancel₀ _ hden
    have hv_hi : ‖p.2‖ ^ 2 ≤ handleSliceHi ε (Ufun p) := by
      unfold handleSliceHi
      rw [le_div_iff₀ (by linarith [hU.1] : (0 : ℝ) < Ufun p + 2)]
      linarith [hp.2.2, hUeq]
    have hspec := handleRadius_spec hε hU
    by_contra hgt
    push Not at hgt
    have hlt := handleSliceFn_strictMono hε hU hspec.1 ⟨sq_nonneg _, hv_hi⟩ hgt
    rw [hspec.2, hslice_eq] at hlt
    linarith [hp.1]
  let fwd : handleAddedRegion k m ε → unitDisk k × unitDisk m := fun p =>
    let X : Euc k := (1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1
    let Y : Euc m := (1 / Real.sqrt (handleRadius ε hε (Ufun p.1))) • p.1.2
    (⟨X, by
      rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
      have hden : 0 < ‖p.1.2‖ ^ 2 + ε := by positivity
      have hsq : ‖X‖ ^ 2 = Ufun p.1 := by
        simp only [X, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
          Real.sq_sqrt hden.le, Ufun, div_eq_inv_mul, mul_one]
      have hle : ‖X‖ ^ 2 ≤ 1 := hsq ▸ (hU_mem p.1 p.2).2
      nlinarith [norm_nonneg X]⟩,
     ⟨Y, by
      rw [unitDisk, Metric.mem_closedBall, dist_zero_right]
      have hrad : 0 < handleRadius ε hε (Ufun p.1) := handleRadius_pos hε (hU_mem p.1 p.2)
      have hsq : ‖Y‖ ^ 2 = ‖p.1.2‖ ^ 2 / handleRadius ε hε (Ufun p.1) := by
        simp only [Y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
          Real.sq_sqrt hrad.le, div_eq_inv_mul, mul_one]
      have hle : ‖Y‖ ^ 2 ≤ 1 := by
        rw [hsq, div_le_one hrad]
        exact hv_le_rad p.1 p.2
      nlinarith [norm_nonneg Y]⟩)
  let bwd : unitDisk k × unitDisk m → handleAddedRegion k m ε := fun q =>
    let U := ‖q.1.1‖ ^ 2
    let rU := handleRadius ε hε U
    let v := ‖q.2.1‖ ^ 2 * rU
    let x : Euc k := Real.sqrt (v + ε) • q.1.1
    let y : Euc m := Real.sqrt rU • q.2.1
    ⟨(x, y), by
      have hU : U ∈ Icc (0 : ℝ) 1 := by
        have h1 : ‖q.1.1‖ ≤ 1 := by
          have h : q.1.1 ∈ Metric.closedBall (0 : Euc k) 1 := q.1.2
          rwa [Metric.mem_closedBall, dist_zero_right] at h
        exact ⟨sq_nonneg _, by nlinarith [norm_nonneg q.1.1]⟩
      have hY1 : ‖q.2.1‖ ^ 2 ≤ 1 := by
        have h1 : ‖q.2.1‖ ≤ 1 := by
          have h : q.2.1 ∈ Metric.closedBall (0 : Euc m) 1 := q.2.2
          rwa [Metric.mem_closedBall, dist_zero_right] at h
        nlinarith [norm_nonneg q.2.1]
      have hrad_pos : 0 < rU := handleRadius_pos hε hU
      have hspec := handleRadius_spec hε hU
      have hny : ‖y‖ ^ 2 = v := by
        simp only [y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hrad_pos.le]
        ring
      have hnx : ‖x‖ ^ 2 = U * (v + ε) := by
        simp only [x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          Real.sq_sqrt (by positivity : 0 ≤ v + ε)]
        ring
      have hU_eq : Ufun (x, y) = U := by
        simp only [Ufun, hnx, hny]
        exact mul_div_cancel_right₀ U (by positivity : (v + ε) ≠ 0)
      have hv_le : v ≤ rU := by nlinarith
      have hv_hi : v ≤ handleSliceHi ε U := hv_le.trans hspec.1.2
      refine ⟨?_, ?_, ?_⟩
      · rw [← hslice_eq (x, y), hU_eq, hny, ← hspec.2]
        exact (handleSliceFn_strictMono hε hU).monotoneOn ⟨by positivity, hv_hi⟩ hspec.1 hv_le
      · unfold morseModel
        rw [hnx, hny]
        nlinarith [hU.2, sq_nonneg ‖q.2.1‖]
      · rw [hnx, hny]
        have hhi := (le_div_iff₀ (by linarith [hU.1] : (0 : ℝ) < U + 2)).mp hv_hi
        linarith⟩
  have hfwd_cont : Continuous fwd := by
    have hU_cont : Continuous (fun p : handleAddedRegion k m ε => Ufun p.1) :=
      ((continuous_norm.comp (continuous_fst.comp continuous_subtype_val)).pow 2).div
        (((continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).pow 2).add
          continuous_const)
        (fun p => (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne')
    have hrad_cont : Continuous (fun p : handleAddedRegion k m ε =>
        handleRadius ε hε (Ufun p.1)) :=
      (handleRadius_continuousOn hε).comp_continuous hU_cont (fun p => hU_mem p.1 p.2)
    have hX_cont : Continuous (fun p : handleAddedRegion k m ε =>
        (1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1) :=
      (continuous_const.div
        (Real.continuous_sqrt.comp
          (((continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).pow 2).add
            continuous_const))
        (fun p => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)).ne')).smul
        (continuous_fst.comp continuous_subtype_val)
    have hY_cont : Continuous (fun p : handleAddedRegion k m ε =>
        (1 / Real.sqrt (handleRadius ε hε (Ufun p.1))) • p.1.2) :=
      (continuous_const.div
        (Real.continuous_sqrt.comp hrad_cont)
        (fun p => (Real.sqrt_pos.mpr (handleRadius_pos hε (hU_mem p.1 p.2))).ne')).smul
        (continuous_snd.comp continuous_subtype_val)
    exact (hX_cont.subtype_mk _).prodMk (hY_cont.subtype_mk _)
  have hbwd_cont : Continuous bwd := by
    have hU_cont : Continuous (fun q : unitDisk k × unitDisk m => ‖q.1.1‖ ^ 2) :=
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).pow 2
    have hU_mem' : ∀ q : unitDisk k × unitDisk m, ‖q.1.1‖ ^ 2 ∈ Icc (0 : ℝ) 1 := fun q => by
      have h1 : ‖q.1.1‖ ≤ 1 := by
        have h : q.1.1 ∈ Metric.closedBall (0 : Euc k) 1 := q.1.2
        rwa [Metric.mem_closedBall, dist_zero_right] at h
      exact ⟨sq_nonneg _, by nlinarith [norm_nonneg q.1.1]⟩
    have hrad_cont : Continuous (fun q : unitDisk k × unitDisk m =>
        handleRadius ε hε (‖q.1.1‖ ^ 2)) :=
      (handleRadius_continuousOn hε).comp_continuous hU_cont hU_mem'
    have hv_cont : Continuous (fun q : unitDisk k × unitDisk m =>
        ‖q.2.1‖ ^ 2 * handleRadius ε hε (‖q.1.1‖ ^ 2)) :=
      ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2).mul hrad_cont
    have hx_cont : Continuous (fun q : unitDisk k × unitDisk m =>
        Real.sqrt (‖q.2.1‖ ^ 2 * handleRadius ε hε (‖q.1.1‖ ^ 2) + ε) • q.1.1) :=
      (Real.continuous_sqrt.comp (hv_cont.add continuous_const)).smul
        (continuous_subtype_val.comp continuous_fst)
    have hy_cont : Continuous (fun q : unitDisk k × unitDisk m =>
        Real.sqrt (handleRadius ε hε (‖q.1.1‖ ^ 2)) • q.2.1) :=
      (Real.continuous_sqrt.comp hrad_cont).smul
        (continuous_subtype_val.comp continuous_snd)
    exact (hx_cont.prodMk hy_cont).subtype_mk _
  let e : handleAddedRegion k m ε ≃ₜ (unitDisk k × unitDisk m) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun p => by
        have hden : 0 < ‖p.1.2‖ ^ 2 + ε := by positivity
        have hrad : 0 < handleRadius ε hε (Ufun p.1) := handleRadius_pos hε (hU_mem p.1 p.2)
        have hXsq : ‖(fwd p).1.1‖ ^ 2 = Ufun p.1 := by
          simp only [fwd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
            Real.sq_sqrt hden.le, Ufun, div_eq_inv_mul, mul_one]
        have hYsq : ‖(fwd p).2.1‖ ^ 2 * handleRadius ε hε (Ufun p.1) = ‖p.1.2‖ ^ 2 := by
          simp only [fwd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, one_div, inv_pow,
            Real.sq_sqrt hrad.le]
          field_simp [hrad.ne']
        apply Subtype.ext
        ext1
        · change Real.sqrt (‖(fwd p).2.1‖ ^ 2 * handleRadius ε hε (‖(fwd p).1.1‖ ^ 2) + ε) •
            ((1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1) = p.1.1
          rw [hXsq, hYsq, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hden).ne', one_smul]
        · change Real.sqrt (handleRadius ε hε (‖(fwd p).1.1‖ ^ 2)) •
            ((1 / Real.sqrt (handleRadius ε hε (Ufun p.1))) • p.1.2) = p.1.2
          rw [hXsq, smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hrad).ne', one_smul]
      right_inv := fun q => by
        have hU : ‖q.1.1‖ ^ 2 ∈ Icc (0 : ℝ) 1 := by
          have h1 : ‖q.1.1‖ ≤ 1 := by
            have h : q.1.1 ∈ Metric.closedBall (0 : Euc k) 1 := q.1.2
            rwa [Metric.mem_closedBall, dist_zero_right] at h
          exact ⟨sq_nonneg _, by nlinarith [norm_nonneg q.1.1]⟩
        have hrad : 0 < handleRadius ε hε (‖q.1.1‖ ^ 2) := handleRadius_pos hε hU
        have hny : ‖(bwd q).1.2‖ ^ 2 = ‖q.2.1‖ ^ 2 * handleRadius ε hε (‖q.1.1‖ ^ 2) := by
          simp only [bwd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hrad.le]
          ring
        have hden : 0 < ‖(bwd q).1.2‖ ^ 2 + ε := by positivity
        have hnx : ‖(bwd q).1.1‖ ^ 2 = ‖q.1.1‖ ^ 2 * (‖(bwd q).1.2‖ ^ 2 + ε) := by
          simp only [bwd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [Real.sq_sqrt (by positivity : 0 ≤ ‖q.2.1‖ ^ 2 * handleRadius ε hε (‖q.1.1‖ ^ 2) + ε),
            Real.sq_sqrt hrad.le]
          ring
        have hUeq : Ufun (bwd q).1 = ‖q.1.1‖ ^ 2 := by
          simp only [Ufun, hnx]
          exact mul_div_cancel_right₀ _ hden.ne'
        ext1
        · apply Subtype.ext
          change (1 / Real.sqrt (‖(bwd q).1.2‖ ^ 2 + ε)) •
            (Real.sqrt (‖q.2.1‖ ^ 2 * handleRadius ε hε (‖q.1.1‖ ^ 2) + ε) • q.1.1) = q.1.1
          rw [← hny, smul_smul, one_div_mul_cancel (Real.sqrt_pos.mpr hden).ne', one_smul]
        · apply Subtype.ext
          change (1 / Real.sqrt (handleRadius ε hε (Ufun (bwd q).1))) •
            (Real.sqrt (handleRadius ε hε (‖q.1.1‖ ^ 2)) • q.2.1) = q.2.1
          rw [hUeq, smul_smul, one_div_mul_cancel (Real.sqrt_pos.mpr hrad).ne', one_smul]
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro p
    have hden : 0 < ‖p.1.2‖ ^ 2 + ε := by positivity
    have hsq : ‖(e p).1.1‖ ^ 2 = Ufun p.1 := by
      change ‖(fwd p).1.1‖ ^ 2 = Ufun p.1
      simp only [fwd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt hden.le, Ufun, div_eq_inv_mul, mul_one]
    rw [unitSphere, Metric.mem_sphere, dist_zero_right]
    have h1 : ‖(e p).1.1‖ = 1 ↔ ‖(e p).1.1‖ ^ 2 = 1 :=
      ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [norm_nonneg (e p).1.1]⟩
    rw [h1, hsq, div_eq_one_iff_eq hden.ne']
    unfold morseModel
    constructor <;> intro h <;> linarith
  · intro p
    have hrad : 0 < handleRadius ε hε (Ufun p.1) := handleRadius_pos hε (hU_mem p.1 p.2)
    have hne : (1 / Real.sqrt (handleRadius ε hε (Ufun p.1))) ≠ 0 :=
      (div_pos one_pos (Real.sqrt_pos.mpr hrad)).ne'
    change (1 / Real.sqrt (handleRadius ε hε (Ufun p.1))) • p.1.2 = 0 ↔
      ‖p.1.1‖ ^ 2 ≤ ε ∧ p.1.2 = 0
    rw [smul_eq_zero, or_iff_right hne]
    constructor
    · intro hy0
      refine ⟨?_, hy0⟩
      have hlo := p.2.2.1
      unfold morseModel at hlo
      rw [hy0, norm_zero, zero_pow (by norm_num)] at hlo
      linarith
    · exact fun h => h.2
  · intro p
    have hden : 0 < ‖p.1.2‖ ^ 2 + ε := by positivity
    have hne : (1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) ≠ 0 :=
      (div_pos one_pos (Real.sqrt_pos.mpr hden)).ne'
    change (1 / Real.sqrt (‖p.1.2‖ ^ 2 + ε)) • p.1.1 = 0 ↔ p.1.1 = 0
    rw [smul_eq_zero, or_iff_right hne]
  · intro p
    have hU := hU_mem p.1 p.2
    have hrad : 0 < handleRadius ε hε (Ufun p.1) := handleRadius_pos hε hU
    have hsq : ‖(e p).2.1‖ ^ 2 = ‖p.1.2‖ ^ 2 / handleRadius ε hε (Ufun p.1) := by
      change ‖(fwd p).2.1‖ ^ 2 = _
      simp only [fwd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt hrad.le, div_eq_inv_mul, mul_one]
    rw [unitSphere, Metric.mem_sphere, dist_zero_right]
    have h1 : ‖(e p).2.1‖ = 1 ↔ ‖(e p).2.1‖ ^ 2 = 1 :=
      ⟨fun h => by rw [h]; norm_num, fun h => by nlinarith [norm_nonneg (e p).2.1]⟩
    rw [h1, hsq, div_eq_one_iff_eq hrad.ne']
    have hspec := handleRadius_spec hε hU
    have hden : (‖p.1.2‖ ^ 2 + ε) ≠ 0 := by positivity
    have hUeq : Ufun p.1 * (‖p.1.2‖ ^ 2 + ε) = ‖p.1.1‖ ^ 2 := div_mul_cancel₀ _ hden
    have hv_hi : ‖p.1.2‖ ^ 2 ≤ handleSliceHi ε (Ufun p.1) := by
      unfold handleSliceHi
      rw [le_div_iff₀ (by linarith [hU.1] : (0 : ℝ) < Ufun p.1 + 2)]
      linarith [p.2.2.2, hUeq]
    constructor
    · intro heq
      rw [← hslice_eq p.1, heq, hspec.2]
    · intro hFeq
      rw [← hslice_eq p.1] at hFeq
      exact (handleSliceFn_strictMono hε hU).injOn ⟨sq_nonneg _, hv_hi⟩ hspec.1
        (hFeq.trans hspec.2.symm)

end MorseHandleAttachment

/-! ## Part 2: Explicit 5D Cancelling 2/3-Handle Model (`birthDeath5D`) -/

section BirthDeath5DCancellation

/-- Index-2 critical point `p₂ = (0, 0, 1, 0, 0)` of `birthDeath5D 1`, at critical value `-2`. -/
def birthDeath5D_p2 : Euc 5 := mkEuc5 0 0 1 0 0

/-- Index-3 critical point `p₃ = (0, 0, -1, 0, 0)` of `birthDeath5D 1`, at critical value `+2`. -/
def birthDeath5D_p3 : Euc 5 := mkEuc5 0 0 (-1) 0 0

lemma birthDeath5D_one_p2_val : Outer.birthDeath5D 1 birthDeath5D_p2 = -2 := by
  simp [Outer.birthDeath5D, birthDeath5D_p2]; norm_num

lemma birthDeath5D_one_p3_val : Outer.birthDeath5D 1 birthDeath5D_p3 = 2 := by
  simp [Outer.birthDeath5D, birthDeath5D_p3]; norm_num

/-- `birthDeath5D 1` has EXACTLY two critical points: `p₂` and `p₃`. -/
theorem birthDeath5D_one_critical_iff (x : Euc 5) :
    fderiv ℝ (Outer.birthDeath5D 1) x = 0 ↔ x = birthDeath5D_p2 ∨ x = birthDeath5D_p3 := by
  rw [Outer.birthDeath5D_critical_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rcases sq_eq_one_iff.mp h2 with hpos | hneg
    · left; exact euc5_ext h0 h1 hpos h3 h4
    · right; exact euc5_ext h0 h1 hneg h3 h4
  · rintro (rfl | rfl)
    · refine ⟨rfl, rfl, by simp [birthDeath5D_p2], rfl, rfl⟩
    · refine ⟨rfl, rfl, by simp [birthDeath5D_p3], rfl, rfl⟩

/-- Explicit gradient vector field of `Outer.birthDeath5D c` on `ℝ⁵`. -/
def gradBirthDeath5D (c : ℝ) (x : Euc 5) : Euc 5 :=
  mkEuc5 (-2 * x 0) (-2 * x 1) (3 * x 2 ^ 2 - 3 * c) (2 * x 3) (2 * x 4)

lemma hasFDerivAt_birthDeath5D_grad (c : ℝ) (x : Euc 5) :
    HasFDerivAt (Outer.birthDeath5D c) (innerSL ℝ (gradBirthDeath5D c x)) x := by
  convert Outer.hasFDerivAt_birthDeath5D c x using 1
  ext v
  simp only [innerSL_apply_apply, inner_euc5, gradBirthDeath5D, mkEuc5_zero, mkEuc5_one,
    mkEuc5_two, mkEuc5_three, mkEuc5_four]
  change (-2 * x 0) * v 0 + (-2 * x 1) * v 1 + (3 * x 2 ^ 2 - 3 * c) * v 2 +
      (2 * x 3) * v 3 + (2 * x 4) * v 4 =
    (-2 * x 0) * v 0 + (-2 * x 1) * v 1 + (3 * x 2 ^ 2 - 3 * c) * v 2 +
      (2 * x 3) * v 3 + (2 * x 4) * v 4
  rfl

/-- Diagonal linear operator `v ↦ (d₀ v₀, d₁ v₁, d₂ v₂, d₃ v₃, d₄ v₄)` on `Euc 5`. -/
def diagCLM5 (d₀ d₁ d₂ d₃ d₄ : ℝ) : Euc 5 →L[ℝ] Euc 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => mkEuc5 (d₀ * v 0) (d₁ * v 1) (d₂ * v 2) (d₃ * v 3) (d₄ * v 4)
      map_add' := fun u v => by
        apply euc5_ext <;> simp [mul_add]
      map_smul' := fun r v => by
        apply euc5_ext <;> simp [mul_left_comm] }

@[simp]
lemma diagCLM5_apply (d₀ d₁ d₂ d₃ d₄ : ℝ) (v : Euc 5) :
    diagCLM5 d₀ d₁ d₂ d₃ d₄ v = mkEuc5 (d₀ * v 0) (d₁ * v 1) (d₂ * v 2) (d₃ * v 3) (d₄ * v 4) :=
  rfl

lemma det_diagCLM5 (d₀ d₁ d₂ d₃ d₄ : ℝ) :
    LinearMap.det (diagCLM5 d₀ d₁ d₂ d₃ d₄).toLinearMap = d₀ * d₁ * d₂ * d₃ * d₄ := by
  let b : Module.Basis (Fin 5) ℝ (Euc 5) := (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (diagCLM5 d₀ d₁ d₂ d₃ d₄).toLinearMap =
      Matrix.diagonal ![d₀, d₁, d₂, d₃, d₄] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (diagCLM5 d₀ d₁ d₂ d₃ d₄ (EuclideanSpace.basisFun (Fin 5) ℝ j)) i = _
    rw [diagCLM5_apply, EuclideanSpace.basisFun_apply]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, Matrix.diagonal]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_five]
  simp [mul_assoc]

/-- Hessian of `Outer.birthDeath5D c` at `x ∈ ℝ⁵`, as the Fréchet derivative of its gradient. -/
lemma hasFDerivAt_gradBirthDeath5D (c : ℝ) (x : Euc 5) :
    HasFDerivAt (gradBirthDeath5D c) (diagCLM5 (-2) (-2) (6 * x 2) 2 2) x := by
  let proj : Fin 5 → (Euc 5 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc 5 => z i) (proj i) x :=
    fun i => (proj i).hasFDerivAt
  have h0 : HasFDerivAt (fun z : Euc 5 => -2 * z 0) ((-2 : ℝ) • proj 0) x :=
    (hproj 0).const_mul (-2)
  have h1 : HasFDerivAt (fun z : Euc 5 => -2 * z 1) ((-2 : ℝ) • proj 1) x :=
    (hproj 1).const_mul (-2)
  have h2 : HasFDerivAt (fun z : Euc 5 => 3 * z 2 ^ 2 - 3 * c) ((6 * x 2) • proj 2) x := by
    have ha : HasFDerivAt (fun z : Euc 5 => z 2 ^ 2) ((2 * x 2) • proj 2) x := by
      simpa [pow_one] using (hproj 2).pow 2
    have hb := (ha.const_mul 3).sub_const (3 * c)
    convert hb using 1
    ext v
    change (6 * x 2) * v 2 = 3 * ((2 * x 2) * v 2)
    ring
  have h3 : HasFDerivAt (fun z : Euc 5 => 2 * z 3) ((2 : ℝ) • proj 3) x :=
    (hproj 3).const_mul 2
  have h4 : HasFDerivAt (fun z : Euc 5 => 2 * z 4) ((2 : ℝ) • proj 4) x :=
    (hproj 4).const_mul 2
  have hpi : HasFDerivAt
      (fun z : Euc 5 => ![-2 * z 0, -2 * z 1, 3 * z 2 ^ 2 - 3 * c, 2 * z 3, 2 * z 4])
      (ContinuousLinearMap.pi
        ![(-2 : ℝ) • proj 0, (-2 : ℝ) • proj 1, (6 * x 2) • proj 2,
          (2 : ℝ) • proj 3, (2 : ℝ) • proj 4]) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  have hcomp := (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hfun : gradBirthDeath5D c =
      (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap ∘
        (fun z : Euc 5 => ![-2 * z 0, -2 * z 1, 3 * z 2 ^ 2 - 3 * c, 2 * z 3, 2 * z 4]) := rfl
  rw [hfun]
  convert hcomp using 1
  ext v i
  fin_cases i <;> rfl

/-- **Exact Morse index-2 Hessian classification at `p₂ = (0, 0, 1, 0, 0)`**:
diagonal `(-2, -2, +6, +2, +2)`, determinant `+96 ≠ 0`, negative definite on the 2D subspace
`{v₂ = v₃ = v₄ = 0}`, positive definite on the complementary 3D subspace `{v₀ = v₁ = 0}`. -/
theorem birthDeath5D_hessian_p2 :
    fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p2 = diagCLM5 (-2) (-2) 6 2 2 ∧
    LinearMap.det (fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p2).toLinearMap = 96 ∧
    (∀ v : Euc 5, v 2 = 0 → v 3 = 0 → v 4 = 0 → v ≠ 0 →
      inner ℝ (fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p2 v) v < 0) ∧
    (∀ v : Euc 5, v 0 = 0 → v 1 = 0 → v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p2 v) v) := by
  have hfd : fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p2 = diagCLM5 (-2) (-2) 6 2 2 := by
    have h := (hasFDerivAt_gradBirthDeath5D 1 birthDeath5D_p2).fderiv
    simpa [birthDeath5D_p2] using h
  refine ⟨hfd, ?_, ?_, ?_⟩
  · rw [hfd, det_diagCLM5]; norm_num
  · intro v h2 h3 h4 hne
    rw [hfd, diagCLM5_apply, inner_euc5]
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, h2, h3, h4,
      mul_zero, add_zero]
    have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle; push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hne (euc5_ext hv0 hv1 h2 h3 h4)
    nlinarith
  · intro v h0 h1 hne
    rw [hfd, diagCLM5_apply, inner_euc5]
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, h0, h1,
      mul_zero, zero_add]
    have hpos : 0 < v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 := by
      by_contra hle; push Not at hle
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 4)]
      have hv3 : v 3 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 4)]
      have hv4 : v 4 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 4)]
      exact hne (euc5_ext h0 h1 hv2 hv3 hv4)
    nlinarith [sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 4)]

/-- **Exact Morse index-3 Hessian classification at `p₃ = (0, 0, -1, 0, 0)`**:
diagonal `(-2, -2, -6, +2, +2)`, determinant `-96 ≠ 0`, negative definite on the 3D subspace
`{v₃ = v₄ = 0}`, positive definite on the complementary 2D subspace `{v₀ = v₁ = v₂ = 0}`. -/
theorem birthDeath5D_hessian_p3 :
    fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p3 = diagCLM5 (-2) (-2) (-6) 2 2 ∧
    LinearMap.det (fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p3).toLinearMap = -96 ∧
    (∀ v : Euc 5, v 3 = 0 → v 4 = 0 → v ≠ 0 →
      inner ℝ (fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p3 v) v < 0) ∧
    (∀ v : Euc 5, v 0 = 0 → v 1 = 0 → v 2 = 0 → v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p3 v) v) := by
  have hfd : fderiv ℝ (gradBirthDeath5D 1) birthDeath5D_p3 = diagCLM5 (-2) (-2) (-6) 2 2 := by
    have h := (hasFDerivAt_gradBirthDeath5D 1 birthDeath5D_p3).fderiv
    simpa [birthDeath5D_p3] using h
  refine ⟨hfd, ?_, ?_, ?_⟩
  · rw [hfd, det_diagCLM5]; norm_num
  · intro v h3 h4 hne
    rw [hfd, diagCLM5_apply, inner_euc5]
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, h3, h4,
      mul_zero, add_zero]
    have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      by_contra hle; push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact hne (euc5_ext hv0 hv1 hv2 h3 h4)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · intro v h0 h1 h2 hne
    rw [hfd, diagCLM5_apply, inner_euc5]
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, h0, h1, h2,
      mul_zero, zero_add]
    have hpos : 0 < v 3 ^ 2 + v 4 ^ 2 := by
      by_contra hle; push Not at hle
      have hv3 : v 3 = 0 := by nlinarith [sq_nonneg (v 3), sq_nonneg (v 4)]
      have hv4 : v 4 = 0 := by nlinarith [sq_nonneg (v 3), sq_nonneg (v 4)]
      exact hne (euc5_ext h0 h1 h2 hv3 hv4)
    nlinarith

/-! ### Unique Connecting Gradient Trajectory and Unique Transverse Middle-Level Intersection -/

/-- Explicit connecting gradient trajectory `t ↦ (0, 0, (1 - e^{6t})/(1 + e^{6t}), 0, 0)` from
`p₂` (as `t → -∞`) to `p₃` (as `t → +∞`). -/
def connectingCurve5D (t : ℝ) : Euc 5 :=
  mkEuc5 0 0 ((1 - Real.exp (6 * t)) / (1 + Real.exp (6 * t))) 0 0

private lemma tendsto_mkEuc5 {l : Filter ℝ} {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}
    (h0 : Tendsto f₀ l (𝓝 a₀)) (h1 : Tendsto f₁ l (𝓝 a₁)) (h2 : Tendsto f₂ l (𝓝 a₂))
    (h3 : Tendsto f₃ l (𝓝 a₃)) (h4 : Tendsto f₄ l (𝓝 a₄)) :
    Tendsto (fun t => mkEuc5 (f₀ t) (f₁ t) (f₂ t) (f₃ t) (f₄ t)) l
      (𝓝 (mkEuc5 a₀ a₁ a₂ a₃ a₄)) := by
  have hpi : Tendsto (fun t => ![f₀ t, f₁ t, f₂ t, f₃ t, f₄ t]) l (𝓝 ![a₀, a₁, a₂, a₃, a₄]) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.tendsto _).comp hpi

/-- **Unique Gradient Trajectory Connecting `p₂` to `p₃`**:
`connectingCurve5D` is an explicit gradient trajectory from `p₂` to `p₃` passing through `0`,
its image is the open segment `{(0, 0, y, 0, 0) | y ∈ (-1, 1)}`, and EVERY gradient trajectory
connecting `p₂` at `-∞` to `p₃` at `+∞` lies inside this exact open segment. -/
theorem birthDeath5D_connecting_trajectory :
    (∀ t, HasDerivAt connectingCurve5D (gradBirthDeath5D 1 (connectingCurve5D t)) t) ∧
    connectingCurve5D 0 = 0 ∧
    Tendsto connectingCurve5D atBot (𝓝 birthDeath5D_p2) ∧
    Tendsto connectingCurve5D atTop (𝓝 birthDeath5D_p3) ∧
    Set.range connectingCurve5D =
      {x : Euc 5 | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ∈ Ioo (-1 : ℝ) 1 ∧ x 3 = 0 ∧ x 4 = 0} ∧
    (∀ γ : ℝ → Euc 5,
      (∀ t, HasDerivAt γ (gradBirthDeath5D 1 (γ t)) t) →
      Tendsto γ atBot (𝓝 birthDeath5D_p2) →
      Tendsto γ atTop (𝓝 birthDeath5D_p3) →
      ∀ t, γ t 0 = 0 ∧ γ t 1 = 0 ∧ γ t 2 ∈ Ioo (-1 : ℝ) 1 ∧ γ t 3 = 0 ∧ γ t 4 = 0) := by
  have hderiv : ∀ t, HasDerivAt connectingCurve5D (gradBirthDeath5D 1 (connectingCurve5D t)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (6 * s)) (6 * Real.exp (6 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul 6).exp
    have hnum : HasDerivAt (fun s : ℝ => 1 - Real.exp (6 * s)) (-(6 * Real.exp (6 * t))) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hexp
    have hden : HasDerivAt (fun s : ℝ => 1 + Real.exp (6 * s)) (6 * Real.exp (6 * t)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add hexp
    have hpos : 1 + Real.exp (6 * t) ≠ 0 := by linarith [Real.exp_pos (6 * t)]
    have h2 : HasDerivAt (fun s : ℝ => (1 - Real.exp (6 * s)) / (1 + Real.exp (6 * s)))
        (3 * ((1 - Real.exp (6 * t)) / (1 + Real.exp (6 * t))) ^ 2 - 3 * 1) t := by
      convert hnum.fun_div hden hpos using 1
      field_simp [hpos]
      ring
    have hmk := hasDerivAt_mkEuc5 (hasDerivAt_const t 0) (hasDerivAt_const t 0) h2
      (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    unfold connectingCurve5D
    convert hmk using 1
    apply euc5_ext <;> simp [gradBirthDeath5D]
  have hzero : connectingCurve5D 0 = 0 := by
    apply euc5_ext <;> simp [connectingCurve5D]
  have hbot : Tendsto connectingCurve5D atBot (𝓝 birthDeath5D_p2) := by
    have h6 : Tendsto (fun t : ℝ => 6 * t) atBot atBot :=
      Tendsto.const_mul_atBot (by norm_num) tendsto_id
    have he : Tendsto (fun t : ℝ => Real.exp (6 * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h6
    have h2 : Tendsto (fun t : ℝ => (1 - Real.exp (6 * t)) / (1 + Real.exp (6 * t)))
        atBot (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).sub he).div
        (tendsto_const_nhds (x := (1 : ℝ)).add he) (by norm_num : (1 : ℝ) + 0 ≠ 0)
      rw [show ((1 : ℝ) - 0) / (1 + 0) = 1 by norm_num] at h
      exact h.congr (fun t => Pi.div_apply _ _ t)
    exact tendsto_mkEuc5 tendsto_const_nhds tendsto_const_nhds h2
      tendsto_const_nhds tendsto_const_nhds
  have htop : Tendsto connectingCurve5D atTop (𝓝 birthDeath5D_p3) := by
    have h6 : Tendsto (fun t : ℝ => -(6 * t)) atTop atBot := by
      simpa [neg_mul] using Tendsto.const_mul_atTop_of_neg (by norm_num : (-6 : ℝ) < 0) tendsto_id
    have he : Tendsto (fun t : ℝ => Real.exp (-(6 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h6
    have h2 : Tendsto (fun t : ℝ => (1 - Real.exp (6 * t)) / (1 + Real.exp (6 * t)))
        atTop (𝓝 (-1)) := by
      have heq : (fun t : ℝ => (1 - Real.exp (6 * t)) / (1 + Real.exp (6 * t))) =
          fun t => (Real.exp (-(6 * t)) - 1) / (Real.exp (-(6 * t)) + 1) := by
        funext t
        have hpos : Real.exp (6 * t) ≠ 0 := (Real.exp_pos _).ne'
        have h1 : 1 + Real.exp (6 * t) ≠ 0 := by linarith [Real.exp_pos (6 * t)]
        have h2 : Real.exp (-(6 * t)) + 1 ≠ 0 := by linarith [Real.exp_pos (-(6 * t))]
        rw [Real.exp_neg]
        field_simp [hpos, h1, h2]
      rw [heq]
      have h := (he.sub (tendsto_const_nhds (x := (1 : ℝ)))).div
        (he.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num : (0 : ℝ) + 1 ≠ 0)
      rw [show ((0 : ℝ) - 1) / (0 + 1) = -1 by norm_num] at h
      exact h.congr (fun t => Pi.div_apply _ _ t)
    exact tendsto_mkEuc5 tendsto_const_nhds tendsto_const_nhds h2
      tendsto_const_nhds tendsto_const_nhds
  have hrange : Set.range connectingCurve5D =
      {x : Euc 5 | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ∈ Ioo (-1 : ℝ) 1 ∧ x 3 = 0 ∧ x 4 = 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl⟩
      have he : 0 < Real.exp (6 * t) := Real.exp_pos _
      have hden : 0 < 1 + Real.exp (6 * t) := by linarith
      refine ⟨rfl, rfl, ⟨?_, ?_⟩, rfl, rfl⟩
      · simp only [connectingCurve5D, mkEuc5_two, lt_div_iff₀ hden]; linarith
      · simp only [connectingCurve5D, mkEuc5_two, div_lt_iff₀ hden]; linarith
    · rintro ⟨h0, h1, ⟨hlo, hhi⟩, h3, h4⟩
      have hpos : 0 < (1 - x 2) / (1 + x 2) := div_pos (by linarith) (by linarith)
      refine ⟨Real.log ((1 - x 2) / (1 + x 2)) / 6, ?_⟩
      apply euc5_ext
      · simp [connectingCurve5D, h0]
      · simp [connectingCurve5D, h1]
      · simp only [connectingCurve5D, mkEuc5_two]
        have hmul : 6 * (Real.log ((1 - x 2) / (1 + x 2)) / 6) =
            Real.log ((1 - x 2) / (1 + x 2)) := by ring
        rw [hmul, Real.exp_log hpos]
        have h1x : 1 + x 2 ≠ 0 := by linarith
        field_simp [h1x]
        ring
      · simp [connectingCurve5D, h3]
      · simp [connectingCurve5D, h4]
  have huniq : ∀ γ : ℝ → Euc 5,
      (∀ t, HasDerivAt γ (gradBirthDeath5D 1 (γ t)) t) →
      Tendsto γ atBot (𝓝 birthDeath5D_p2) →
      Tendsto γ atTop (𝓝 birthDeath5D_p3) →
      ∀ t, γ t 0 = 0 ∧ γ t 1 = 0 ∧ γ t 2 ∈ Ioo (-1 : ℝ) 1 ∧ γ t 3 = 0 ∧ γ t 4 = 0 := by
    intro γ hγ hγ_bot hγ_top
    have hcoord_deriv : ∀ (i : Fin 5) t,
        HasDerivAt (fun s => γ s i) (gradBirthDeath5D 1 (γ t) i) t := fun i t =>
      (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hcoord_bot : ∀ i : Fin 5, Tendsto (fun s => γ s i) atBot (𝓝 (birthDeath5D_p2 i)) :=
      fun i => ((EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).continuous.tendsto _).comp hγ_bot
    have hcoord_top : ∀ i : Fin 5, Tendsto (fun s => γ s i) atTop (𝓝 (birthDeath5D_p3 i)) :=
      fun i => ((EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).continuous.tendsto _).comp hγ_top
    have hvan_neg : ∀ (i : Fin 5), (∀ t, HasDerivAt (fun s => γ s i) (-2 * γ t i) t) →
        Tendsto (fun s => γ s i) atBot (𝓝 0) → ∀ t, γ t i = 0 := by
      intro i hd hlim
      have hconst : ∀ t, γ t i * Real.exp (2 * t) = γ 0 i := by
        intro t
        have h0 : ∀ s, HasDerivAt (fun r => γ r i * Real.exp (2 * r)) 0 s := fun s => by
          have he : HasDerivAt (fun r => Real.exp (2 * r)) (2 * Real.exp (2 * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).const_mul 2).exp
          convert (hd s).fun_mul he using 1; ring
        have hc := is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt)
          (fun s => (h0 s).deriv) t 0
        simpa using hc
      have h0eq : γ 0 i = 0 := by
        have hprod : Tendsto (fun s => γ s i * Real.exp (2 * s)) atBot (𝓝 0) := by
          have he : Tendsto (fun s : ℝ => Real.exp (2 * s)) atBot (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (by norm_num) tendsto_id)
          simpa using hlim.mul he
        have hc' : Tendsto (fun _ : ℝ => γ 0 i) atBot (𝓝 0) := by
          simpa [hconst] using hprod
        exact tendsto_nhds_unique tendsto_const_nhds hc'
      intro t
      have h1 := hconst t
      rw [h0eq] at h1
      exact (mul_eq_zero.mp h1).resolve_right (Real.exp_pos _).ne'
    have hvan_pos : ∀ (i : Fin 5), (∀ t, HasDerivAt (fun s => γ s i) (2 * γ t i) t) →
        Tendsto (fun s => γ s i) atTop (𝓝 0) → ∀ t, γ t i = 0 := by
      intro i hd hlim
      have hconst : ∀ t, γ t i * Real.exp (-(2 * t)) = γ 0 i := by
        intro t
        have h0 : ∀ s, HasDerivAt (fun r => γ r i * Real.exp (-(2 * r))) 0 s := fun s => by
          have he : HasDerivAt (fun r => Real.exp (-(2 * r))) (-2 * Real.exp (-(2 * s))) s := by
            simpa [mul_comm, neg_mul] using (((hasDerivAt_id s).const_mul 2).fun_neg).exp
          convert (hd s).fun_mul he using 1; ring
        have hc := is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt)
          (fun s => (h0 s).deriv) t 0
        simpa using hc
      have h0eq : γ 0 i = 0 := by
        have hprod : Tendsto (fun s => γ s i * Real.exp (-(2 * s))) atTop (𝓝 0) := by
          have he : Tendsto (fun s : ℝ => Real.exp (-(2 * s))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (by
              simpa [neg_mul] using Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
          simpa using hlim.mul he
        have hc' : Tendsto (fun _ : ℝ => γ 0 i) atTop (𝓝 0) := by
          simpa [hconst] using hprod
        exact tendsto_nhds_unique tendsto_const_nhds hc'
      intro t
      have h1 := hconst t
      rw [h0eq] at h1
      exact (mul_eq_zero.mp h1).resolve_right (Real.exp_pos _).ne'
    have hx0 : ∀ t, γ t 0 = 0 := hvan_neg 0 (fun t => hcoord_deriv 0 t) (by simpa [birthDeath5D_p2] using hcoord_bot 0)
    have hx1 : ∀ t, γ t 1 = 0 := hvan_neg 1 (fun t => hcoord_deriv 1 t) (by simpa [birthDeath5D_p2] using hcoord_bot 1)
    have hx3 : ∀ t, γ t 3 = 0 := hvan_pos 3 (fun t => hcoord_deriv 3 t) (by simpa [birthDeath5D_p3] using hcoord_top 3)
    have hx4 : ∀ t, γ t 4 = 0 := hvan_pos 4 (fun t => hcoord_deriv 4 t) (by simpa [birthDeath5D_p3] using hcoord_top 4)
    -- Bound `γ t 2 ∈ (-1, 1)` using `hingeSq` monotonicity
    let y : ℝ → ℝ := fun t => γ t 2
    have hy_deriv : ∀ t, HasDerivAt y (3 * y t ^ 2 - 3) t := fun t => by
      simpa [y, gradBirthDeath5D] using hcoord_deriv 2 t
    have hy_bot : Tendsto y atBot (𝓝 1) := by simpa [y, birthDeath5D_p2] using hcoord_bot 2
    have hy_top : Tendsto y atTop (𝓝 (-1)) := by simpa [y, birthDeath5D_p3] using hcoord_top 2
    have hy_le : ∀ t, y t ≤ 1 := by
      have hmono : Monotone (hingeSq 1 ∘ y) := by
        refine monotone_of_deriv_nonneg ?_ ?_
        · exact fun t => ((hasDerivAt_hingeSq 1 (y t)).comp t (hy_deriv t)).differentiableAt
        · intro t
          rw [((hasDerivAt_hingeSq 1 (y t)).comp t (hy_deriv t)).deriv]
          by_cases h : y t ≤ 1
          · rw [ite_eq_left h, zero_mul]
          · rw [ite_eq_right h]; push Not at h
            exact mul_nonneg (by linarith) (by nlinarith)
      have hlim0 : Tendsto (hingeSq 1 ∘ y) atTop (𝓝 0) := by
        have hcont : Continuous (hingeSq 1) :=
          continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hingeSq 1 s).differentiableAt.continuousAt
        have h := (hcont.tendsto (-1)).comp hy_top
        have hz : hingeSq 1 (-1) = 0 := by unfold hingeSq; norm_num
        simpa [hz] using h
      intro t
      have hle0 : (hingeSq 1 ∘ y) t ≤ 0 :=
        ge_of_tendsto hlim0 (Filter.eventually_atTop.mpr ⟨t, fun s hs => hmono hs⟩)
      by_contra hgt; push Not at hgt
      change hingeSq 1 (y t) ≤ 0 at hle0
      unfold hingeSq at hle0
      rw [ite_eq_right (not_le.mpr hgt)] at hle0
      nlinarith
    have hy_ge : ∀ t, -1 ≤ y t := by
      have hant : Antitone (hingeSq 1 ∘ fun s => -y s) := by
        refine antitone_of_deriv_nonpos ?_ ?_
        · exact fun t => ((hasDerivAt_hingeSq 1 (-y t)).comp t (hy_deriv t).fun_neg).differentiableAt
        · intro t
          rw [((hasDerivAt_hingeSq 1 (-y t)).comp t (hy_deriv t).fun_neg).deriv]
          by_cases h : -y t ≤ 1
          · rw [ite_eq_left h, zero_mul]
          · rw [ite_eq_right h]; push Not at h
            exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
      have hlim0 : Tendsto (hingeSq 1 ∘ fun s => -y s) atBot (𝓝 0) := by
        have hcont : Continuous (hingeSq 1) :=
          continuous_iff_continuousAt.mpr fun s => (hasDerivAt_hingeSq 1 s).differentiableAt.continuousAt
        have h := (hcont.tendsto (-1)).comp hy_bot.neg
        have hz : hingeSq 1 (-1) = 0 := by unfold hingeSq; norm_num
        simpa [hz] using h
      intro t
      have hle0 : (hingeSq 1 ∘ fun s => -y s) t ≤ 0 :=
        ge_of_tendsto hlim0 (Filter.eventually_atBot.mpr ⟨t, fun s hs => hant hs⟩)
      by_contra hlt; push Not at hlt
      change hingeSq 1 (-y t) ≤ 0 at hle0
      unfold hingeSq at hle0
      rw [ite_eq_right (by linarith)] at hle0
      nlinarith
    have hy_lt : ∀ t, y t < 1 := by
      intro t₀
      rcases lt_or_eq_of_le (hy_le t₀) with hlt | heq
      · exact hlt
      · exfalso
        have hant : Antitone (fun t => (1 - y t) * Real.exp (-(6 * t))) := by
          refine antitone_of_deriv_nonpos ?_ ?_
          · intro t
            exact (((hasDerivAt_const t (1 : ℝ)).fun_sub (hy_deriv t)).fun_mul
              (((hasDerivAt_id t).const_mul 6).fun_neg.exp)).differentiableAt
          · intro t
            have hd : HasDerivAt (fun s => (1 - y s) * Real.exp (-(6 * s)))
                ((-(3 * y t ^ 2 - 3)) * Real.exp (-(6 * t)) +
                  (1 - y t) * (-6 * Real.exp (-(6 * t)))) t := by
              have he : HasDerivAt (fun s => Real.exp (-(6 * s))) (-6 * Real.exp (-(6 * t))) t := by
                simpa [mul_comm, neg_mul] using (((hasDerivAt_id t).const_mul 6).fun_neg).exp
              simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hy_deriv t)).fun_mul he
            rw [hd.deriv]
            have hfac : -(3 * y t ^ 2 - 3) * Real.exp (-(6 * t)) +
                (1 - y t) * (-6 * Real.exp (-(6 * t))) =
                3 * ((1 - y t) * (y t - 1)) * Real.exp (-(6 * t)) := by ring
            rw [hfac]
            have hprod : (1 - y t) * (y t - 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith [hy_le t]) (by linarith [hy_le t])
            have h3 : 0 < Real.exp (-(6 * t)) := Real.exp_pos _
            nlinarith
        have hconst1 : ∀ t ≥ t₀, y t = 1 := fun t ht => by
          have h1 : (1 - y t) * Real.exp (-(6 * t)) ≤ (1 - y t₀) * Real.exp (-(6 * t₀)) := hant ht
          rw [heq] at h1
          have h2 : 0 ≤ (1 - y t) * Real.exp (-(6 * t)) :=
            mul_nonneg (by linarith [hy_le t]) (Real.exp_pos _).le
          have h3 : (1 - y t) * Real.exp (-(6 * t)) = 0 := by linarith
          have h4 := (mul_eq_zero.mp h3).resolve_right (Real.exp_pos _).ne'
          linarith
        have hev : y =ᶠ[atTop] fun _ => (1 : ℝ) :=
          Filter.eventually_atTop.mpr ⟨t₀, hconst1⟩
        have h1lim : Tendsto y atTop (𝓝 1) := tendsto_const_nhds.congr' hev.symm
        have hcontra := tendsto_nhds_unique hy_top h1lim
        norm_num at hcontra
    have hy_gt : ∀ t, -1 < y t := by
      intro t₀
      rcases lt_or_eq_of_le (hy_ge t₀) with hlt | heq
      · exact hlt
      · exfalso
        have hmono : Monotone (fun t => (y t + 1) * Real.exp (6 * t)) := by
          refine monotone_of_deriv_nonneg ?_ ?_
          · intro t
            exact (((hy_deriv t).add_const 1).fun_mul (((hasDerivAt_id t).const_mul 6).exp)).differentiableAt
          · intro t
            have hd : HasDerivAt (fun s => (y s + 1) * Real.exp (6 * s))
                ((3 * y t ^ 2 - 3) * Real.exp (6 * t) +
                  (y t + 1) * (6 * Real.exp (6 * t))) t := by
              have he : HasDerivAt (fun s => Real.exp (6 * s)) (6 * Real.exp (6 * t)) t := by
                simpa [mul_comm] using ((hasDerivAt_id t).const_mul 6).exp
              exact ((hy_deriv t).add_const 1).fun_mul he
            rw [hd.deriv]
            have hfac : (3 * y t ^ 2 - 3) * Real.exp (6 * t) +
                (y t + 1) * (6 * Real.exp (6 * t)) =
                3 * (y t + 1) ^ 2 * Real.exp (6 * t) := by ring
            rw [hfac]
            positivity
        have hconstm1 : ∀ t ≤ t₀, y t = -1 := fun t ht => by
          have h1 : (y t + 1) * Real.exp (6 * t) ≤ (y t₀ + 1) * Real.exp (6 * t₀) := hmono ht
          rw [← heq] at h1
          have h2 : 0 ≤ (y t + 1) * Real.exp (6 * t) :=
            mul_nonneg (by linarith [hy_ge t]) (Real.exp_pos _).le
          have h3 : (y t + 1) * Real.exp (6 * t) = 0 := by linarith
          have h4 := (mul_eq_zero.mp h3).resolve_right (Real.exp_pos _).ne'
          linarith
        have hev : y =ᶠ[atBot] fun _ => (-1 : ℝ) :=
          Filter.eventually_atBot.mpr ⟨t₀, hconstm1⟩
        have hm1lim : Tendsto y atBot (𝓝 (-1)) := tendsto_const_nhds.congr' hev.symm
        have hcontra := tendsto_nhds_unique hy_bot hm1lim
        norm_num at hcontra
    exact fun t => ⟨hx0 t, hx1 t, ⟨hy_gt t, hy_lt t⟩, hx3 t, hx4 t⟩
  exact ⟨hderiv, hzero, hbot, htop, hrange, huniq⟩

/-- Ascending (belt) 2-sphere of the index-2 critical point `p₂` in the middle level set
`{birthDeath5D 1 = 0}`. -/
def beltSphereP2 : Set (Euc 5) :=
  {x | x 0 = 0 ∧ x 1 = 0 ∧ -1 < x 2 ∧ Outer.birthDeath5D 1 x = 0}

/-- Descending (attaching) 2-sphere of the index-3 critical point `p₃` in the middle level set
`{birthDeath5D 1 = 0}`. -/
def attachingSphereP3 : Set (Euc 5) :=
  {x | x 3 = 0 ∧ x 4 = 0 ∧ x 2 < 1 ∧ Outer.birthDeath5D 1 x = 0}

private lemma norm_sq_euc3 (z : Euc 3) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Explicit smooth homeomorphism `S² ≃ₜ beltSphereP2`. -/
def beltSphereP2_homeo_S2 : Metric.sphere (0 : Euc 3) 1 ≃ₜ beltSphereP2 :=
  let s3 := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let fwd : Metric.sphere (0 : Euc 3) 1 → beltSphereP2 := fun z =>
    let y := (s3 / 2) * (z.1 2 + 1)
    let r := Real.sqrt ((3 / 4 : ℝ) * (s3 + y))
    ⟨mkEuc5 0 0 y (r * z.1 0) (r * z.1 1), by
      have hzsq : z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
        rw [← norm_sq_euc3]
        have h : ‖z.1‖ = 1 := by have hz := z.2; rwa [Metric.mem_sphere, dist_zero_right] at hz
        rw [h]; norm_num
      have hz2_le : z.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 1)]
      have hz2_ge : -1 ≤ z.1 2 := by nlinarith
      have hy_nonneg : 0 ≤ y := mul_nonneg (by positivity) (by linarith)
      have hrad_nonneg : 0 ≤ (3 / 4 : ℝ) * (s3 + y) := by positivity
      have hr_sq : r ^ 2 = (3 / 4 : ℝ) * (s3 + y) := Real.sq_sqrt hrad_nonneg
      refine ⟨rfl, rfl, by simp only [mkEuc5_two]; linarith, ?_⟩
      simp only [Outer.birthDeath5D, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_zero, zero_add,
        mul_one, mul_pow]
      have h01 : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 - z.1 2 ^ 2 := by linarith
      have hfac : r ^ 2 * z.1 0 ^ 2 + r ^ 2 * z.1 1 ^ 2 =
          (3 / 4 : ℝ) * (s3 + y) * (1 - z.1 2 ^ 2) := by rw [← mul_add, h01, hr_sq]
      rw [hfac]
      dsimp only [y]
      have hcalc : (s3 / 2 * (z.1 2 + 1)) ^ 3 - 3 * (s3 / 2 * (z.1 2 + 1)) +
          3 / 4 * (s3 + s3 / 2 * (z.1 2 + 1)) * (1 - z.1 2 ^ 2) =
          (s3 ^ 2 - 3) * (s3 / 8 * (z.1 2 + 1) ^ 3) := by ring
      rw [hcalc, hs3_sq, sub_self, zero_mul]⟩
  let bwd : beltSphereP2 → Metric.sphere (0 : Euc 3) 1 := fun x =>
    let y := x.1 2
    let r := Real.sqrt ((3 / 4 : ℝ) * (s3 + y))
    ⟨WithLp.toLp 2 ![x.1 3 / r, x.1 4 / r, (2 / s3) * y - 1], by
      have hx0 : x.1 0 = 0 := x.2.1
      have hx1 : x.1 1 = 0 := x.2.2.1
      have hxm1 : -1 < y := x.2.2.2.1
      have hfeq : y ^ 3 - 3 * y + (x.1 3 ^ 2 + x.1 4 ^ 2) = 0 := by
        have h := x.2.2.2.2
        simp only [Outer.birthDeath5D, hx0, hx1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, neg_zero, zero_add, mul_one] at h
        exact h
      have hy_nonneg : 0 ≤ y := by
        by_contra hlt; push Not at hlt
        have hpos : 0 < y * (y ^ 2 - 3) := mul_pos_of_neg_of_neg hlt (by nlinarith)
        nlinarith [sq_nonneg (x.1 3), sq_nonneg (x.1 4)]
      have hrad_pos : 0 < (3 / 4 : ℝ) * (s3 + y) := by positivity
      have hr_sq : r ^ 2 = (3 / 4 : ℝ) * (s3 + y) := Real.sq_sqrt hrad_pos.le
      rw [Metric.mem_sphere, dist_zero_right]
      have hnorm_sq : ‖(WithLp.toLp 2 ![x.1 3 / r, x.1 4 / r, (2 / s3) * y - 1] : Euc 3)‖ ^ 2 = 1 := by
        rw [norm_sq_euc3]
        change (x.1 3 / r) ^ 2 + (x.1 4 / r) ^ 2 + ((2 / s3) * y - 1) ^ 2 = 1
        have h34 : x.1 3 ^ 2 + x.1 4 ^ 2 = 3 * y - y ^ 3 := by linarith
        have hsum : (x.1 3 / r) ^ 2 + (x.1 4 / r) ^ 2 = (3 * y - y ^ 3) / ((3 / 4 : ℝ) * (s3 + y)) := by
          rw [div_pow, div_pow, ← add_div, h34, hr_sq]
        rw [hsum]
        have hden1 : s3 + y ≠ 0 := by positivity
        field_simp [hden1, hs3_pos.ne']
        nlinarith [hs3_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x.1 3 / r, x.1 4 / r, (2 / s3) * y - 1] : Euc 3)]⟩
  { toFun := fwd
    invFun := bwd
    left_inv := fun z => by
      have hzsq : z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 = 1 := by
        rw [← norm_sq_euc3]
        have h : ‖z.1‖ = 1 := by have hz := z.2; rwa [Metric.mem_sphere, dist_zero_right] at hz
        rw [h]; norm_num
      have hz2_ge : -1 ≤ z.1 2 := by nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 1)]
      set y := (s3 / 2) * (z.1 2 + 1)
      have hy_nonneg : 0 ≤ y := mul_nonneg (by positivity) (by linarith)
      have hr_ne : Real.sqrt ((3 / 4 : ℝ) * (s3 + y)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      apply Subtype.ext
      ext i
      fin_cases i
      · change Real.sqrt ((3 / 4 : ℝ) * (s3 + y)) * z.1 0 /
          Real.sqrt ((3 / 4 : ℝ) * (s3 + y)) = z.1 0
        exact mul_div_cancel_left₀ _ hr_ne
      · change Real.sqrt ((3 / 4 : ℝ) * (s3 + y)) * z.1 1 /
          Real.sqrt ((3 / 4 : ℝ) * (s3 + y)) = z.1 1
        exact mul_div_cancel_left₀ _ hr_ne
      · change (2 / s3) * y - 1 = z.1 2
        dsimp only [y]; field_simp [hs3_pos.ne']; ring
    right_inv := fun x => by
      have hx0 : x.1 0 = 0 := x.2.1
      have hx1 : x.1 1 = 0 := x.2.2.1
      have hxm1 : -1 < x.1 2 := x.2.2.2.1
      have hfeq : x.1 2 ^ 3 - 3 * x.1 2 + (x.1 3 ^ 2 + x.1 4 ^ 2) = 0 := by
        have h := x.2.2.2.2
        simp only [Outer.birthDeath5D, hx0, hx1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero, neg_zero, zero_add, mul_one] at h
        exact h
      have hy_nonneg : 0 ≤ x.1 2 := by
        by_contra hlt; push Not at hlt
        have hpos : 0 < x.1 2 * (x.1 2 ^ 2 - 3) := mul_pos_of_neg_of_neg hlt (by nlinarith)
        nlinarith [sq_nonneg (x.1 3), sq_nonneg (x.1 4)]
      have hy_back : (s3 / 2) * ((2 / s3) * x.1 2 - 1 + 1) = x.1 2 := by
        field_simp [hs3_pos.ne']; ring
      have hr_ne : Real.sqrt ((3 / 4 : ℝ) * (s3 + x.1 2)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      apply Subtype.ext
      apply euc5_ext
      · exact hx0.symm
      · exact hx1.symm
      · exact hy_back
      · change Real.sqrt ((3 / 4 : ℝ) * (s3 + (s3 / 2) * ((2 / s3) * x.1 2 - 1 + 1))) *
          (x.1 3 / Real.sqrt ((3 / 4 : ℝ) * (s3 + x.1 2))) = x.1 3
        rw [hy_back, mul_div_cancel₀ _ hr_ne]
      · change Real.sqrt ((3 / 4 : ℝ) * (s3 + (s3 / 2) * ((2 / s3) * x.1 2 - 1 + 1))) *
          (x.1 4 / Real.sqrt ((3 / 4 : ℝ) * (s3 + x.1 2))) = x.1 4
        rw [hy_back, mul_div_cancel₀ _ hr_ne]
    continuous_toFun := by
      have hc : ∀ i : Fin 3, Continuous (fun z : Metric.sphere (0 : Euc 3) 1 => z.1 i) := fun i =>
        (EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
      have hy : Continuous (fun z : Metric.sphere (0 : Euc 3) 1 => (s3 / 2) * (z.1 2 + 1)) :=
        continuous_const.mul ((hc 2).add continuous_const)
      have hr : Continuous (fun z : Metric.sphere (0 : Euc 3) 1 =>
          Real.sqrt ((3 / 4 : ℝ) * (s3 + (s3 / 2) * (z.1 2 + 1)))) :=
        Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add hy))
      have hmk : Continuous (fun z : Metric.sphere (0 : Euc 3) 1 =>
          mkEuc5 0 0 ((s3 / 2) * (z.1 2 + 1))
            (Real.sqrt ((3 / 4 : ℝ) * (s3 + (s3 / 2) * (z.1 2 + 1))) * z.1 0)
            (Real.sqrt ((3 / 4 : ℝ) * (s3 + (s3 / 2) * (z.1 2 + 1))) * z.1 1)) :=
        (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp
          (continuous_pi fun i => by
            fin_cases i
            · exact continuous_const
            · exact continuous_const
            · exact hy
            · exact hr.mul (hc 0)
            · exact hr.mul (hc 1))
      exact hmk.subtype_mk _
    continuous_invFun := by
      have hc : ∀ i : Fin 5, Continuous (fun x : beltSphereP2 => x.1 i) := fun i =>
        (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
      have hr_ne : ∀ x : beltSphereP2, Real.sqrt ((3 / 4 : ℝ) * (s3 + x.1 2)) ≠ 0 := fun x => by
        have hpos : 0 < s3 + x.1 2 := by
          have : (1 : ℝ) < s3 := by
            have h1 : (1 : ℝ) ^ 2 < s3 ^ 2 := by rw [hs3_sq]; norm_num
            nlinarith
          linarith [x.2.2.2.1]
        exact (Real.sqrt_pos.mpr (by positivity)).ne'
      have hr : Continuous (fun x : beltSphereP2 => Real.sqrt ((3 / 4 : ℝ) * (s3 + x.1 2))) :=
        Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add (hc 2)))
      have hmk : Continuous (fun x : beltSphereP2 =>
          (WithLp.toLp 2 ![x.1 3 / Real.sqrt ((3 / 4 : ℝ) * (s3 + x.1 2)),
            x.1 4 / Real.sqrt ((3 / 4 : ℝ) * (s3 + x.1 2)), (2 / s3) * x.1 2 - 1] : Euc 3)) :=
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
          (continuous_pi fun i => by
            fin_cases i
            · exact (hc 3).div hr hr_ne
            · exact (hc 4).div hr hr_ne
            · exact (continuous_const.mul (hc 2)).sub continuous_const)
      exact hmk.subtype_mk _ }

/-- Involutive symmetry of `ℝ⁵` swapping `beltSphereP2` and `attachingSphereP3` while negating
`Outer.birthDeath5D 1`. -/
def swapBeltAttaching5D : Euc 5 ≃ₜ Euc 5 :=
  (LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun x => mkEuc5 (x 3) (x 4) (-x 2) (x 0) (x 1)
       invFun := fun x => mkEuc5 (x 3) (x 4) (-x 2) (x 0) (x 1)
       map_add' := fun x y => by
         apply euc5_ext <;> simp
         ring
       map_smul' := fun (r : ℝ) x => by apply euc5_ext <;> simp [PiLp.smul_apply]
       left_inv := fun x => by apply euc5_ext <;> simp
       right_inv := fun x => by apply euc5_ext <;> simp } : Euc 5 ≃ₗ[ℝ] Euc 5)).toHomeomorph

lemma swapBeltAttaching5D_mem_iff (x : Euc 5) :
    swapBeltAttaching5D x ∈ attachingSphereP3 ↔ x ∈ beltSphereP2 := by
  change (x 0 = 0 ∧ x 1 = 0 ∧ -x 2 < 1 ∧
      -(x 3 ^ 2 + x 4 ^ 2) + ((-x 2) ^ 3 - 3 * 1 * (-x 2)) + (x 0 ^ 2 + x 1 ^ 2) = 0) ↔
    (x 0 = 0 ∧ x 1 = 0 ∧ -1 < x 2 ∧
      -(x 0 ^ 2 + x 1 ^ 2) + (x 2 ^ 3 - 3 * 1 * x 2) + (x 3 ^ 2 + x 4 ^ 2) = 0)
  constructor <;> rintro ⟨h0, h1, h2, hf⟩ <;> refine ⟨h0, h1, by linarith, by linarith⟩

/-- Explicit smooth homeomorphism `S² ≃ₜ attachingSphereP3`. -/
def attachingSphereP3_homeo_S2 : Metric.sphere (0 : Euc 3) 1 ≃ₜ attachingSphereP3 :=
  beltSphereP2_homeo_S2.trans
    { toFun := fun x => ⟨swapBeltAttaching5D x.1, (swapBeltAttaching5D_mem_iff x.1).mpr x.2⟩
      invFun := fun y => ⟨swapBeltAttaching5D.symm y.1,
        (swapBeltAttaching5D_mem_iff _).mp (by rw [swapBeltAttaching5D.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (swapBeltAttaching5D.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (swapBeltAttaching5D.apply_symm_apply y.1)
      continuous_toFun := (swapBeltAttaching5D.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (swapBeltAttaching5D.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- Tangent space to `beltSphereP2` at `0` inside `ℝ⁵`: `{v | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0}`. -/
def tangentBeltP2_0 : Submodule ℝ (Euc 5) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c _ hv := ⟨by simp [hv.1], by simp [hv.2.1], by simp [hv.2.2]⟩

/-- Tangent space to `attachingSphereP3` at `0` inside `ℝ⁵`: `{v | v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0}`. -/
def tangentAttachingP3_0 : Submodule ℝ (Euc 5) where
  carrier := {v | v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' c _ hv := ⟨by simp [hv.1], by simp [hv.2.1], by simp [hv.2.2]⟩

/-- **Unique Transverse Middle-Level Intersection (`birthDeath5D_unique_middle_intersection`)**:
In the middle level set `M₀ = {birthDeath5D 1 = 0}`, the belt 2-sphere of `p₂` and the attaching
2-sphere of `p₃` intersect in the EXACT singleton `{0}`, and their tangent spaces at `0`
(`ℝ² × {0}` and `{0} × ℝ²` inside `T₀ M₀ = {v 2 = 0} ≅ ℝ⁴`) are complementary (transverse). -/
theorem birthDeath5D_unique_middle_intersection :
    beltSphereP2 ∩ attachingSphereP3 = {(0 : Euc 5)} ∧
    (∀ v : Euc 5, v ∈ LinearMap.ker (fderiv ℝ (Outer.birthDeath5D 1) 0).toLinearMap ↔ v 2 = 0) ∧
    tangentBeltP2_0 ⊔ tangentAttachingP3_0 =
      LinearMap.ker (fderiv ℝ (Outer.birthDeath5D 1) 0).toLinearMap ∧
    tangentBeltP2_0 ⊓ tangentAttachingP3_0 = ⊥ := by
  have hker : ∀ v : Euc 5,
      v ∈ LinearMap.ker (fderiv ℝ (Outer.birthDeath5D 1) 0).toLinearMap ↔ v 2 = 0 := by
    intro v
    rw [LinearMap.mem_ker, (hasFDerivAt_birthDeath5D_grad 1 0).fderiv]
    change inner ℝ (gradBirthDeath5D 1 0) v = 0 ↔ v 2 = 0
    rw [inner_euc5]
    simp [gradBirthDeath5D]
  refine ⟨?_, hker, ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, beltSphereP2, attachingSphereP3,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0, h1, hlo, hf⟩, ⟨h3, h4, hhi, _⟩⟩
      simp only [Outer.birthDeath5D, h0, h1, h3, h4, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, neg_zero, zero_add, mul_one] at hf
      have hfac : x 2 * (x 2 ^ 2 - 3) = 0 := by linarith
      have hne : x 2 ^ 2 - 3 ≠ 0 := by nlinarith
      have h2 : x 2 = 0 := (mul_eq_zero.mp hfac).resolve_right hne
      exact euc5_ext h0 h1 h2 h3 h4
    · rintro rfl
      refine ⟨⟨rfl, rfl, by norm_num, ?_⟩, ⟨rfl, rfl, by norm_num, ?_⟩⟩ <;>
        simp [Outer.birthDeath5D]
  · ext v
    rw [hker v, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      show (a + b) 2 = 0
      change a 2 + b 2 = 0
      rw [ha.2.2, hb.1, add_zero]
    · intro hv2
      refine ⟨mkEuc5 0 0 0 (v 3) (v 4), ⟨rfl, rfl, rfl⟩,
        mkEuc5 (v 0) (v 1) 0 0 0, ⟨rfl, rfl, rfl⟩, ?_⟩
      apply euc5_ext <;> simp [hv2]
  · ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨h0, h1, h2⟩, ⟨_, h3, h4⟩⟩
      exact euc5_ext h0 h1 h2 h3 h4
    · rintro rfl
      exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-! ### Explicit Compactly Supported Cancellation Function `G` with Zero Critical Points -/

/-- Inner positive bump supported on `(-3/2, 3/2)` and equal to `1` on `[-6/5, 6/5]`. -/
private def cancelBump1 (t : ℝ) : ℝ :=
  Real.smoothTransition ((10 / 3 : ℝ) * (t + 3 / 2)) *
    Real.smoothTransition ((10 / 3 : ℝ) * (3 / 2 - t))

private lemma cancelBump1_contDiff : ContDiff ℝ ∞ cancelBump1 :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma cancelBump1_nonneg (t : ℝ) : 0 ≤ cancelBump1 t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma cancelBump1_le_one (t : ℝ) : cancelBump1 t ≤ 1 := by
  unfold cancelBump1
  have h1 := Real.smoothTransition.le_one ((10 / 3 : ℝ) * (t + 3 / 2))
  have h2 := Real.smoothTransition.le_one ((10 / 3 : ℝ) * (3 / 2 - t))
  have h2' := Real.smoothTransition.nonneg ((10 / 3 : ℝ) * (3 / 2 - t))
  nlinarith

private lemma cancelBump1_zero_of_abs_ge {t : ℝ} (ht : 3 / 2 ≤ |t|) : cancelBump1 t = 0 := by
  unfold cancelBump1
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    have hz : Real.smoothTransition ((10 / 3 : ℝ) * (3 / 2 - t)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, mul_zero]
  · rw [abs_of_neg h0] at ht
    have hz : Real.smoothTransition ((10 / 3 : ℝ) * (t + 3 / 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, zero_mul]

private lemma cancelBump1_one_of_abs_le {t : ℝ} (ht : |t| ≤ 6 / 5) : cancelBump1 t = 1 := by
  rw [abs_le] at ht
  unfold cancelBump1
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]

/-- One-sided smooth bump supported on `(2, 3)` and equal to `1` on `[17/8, 23/8]`. -/
private def cancelSide (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * (t - 2)) * Real.smoothTransition (8 * (3 - t))

private lemma cancelSide_contDiff : ContDiff ℝ ∞ cancelSide :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma cancelSide_nonneg (t : ℝ) : 0 ≤ cancelSide t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma cancelSide_le_one (t : ℝ) : cancelSide t ≤ 1 := by
  unfold cancelSide
  have h1 := Real.smoothTransition.le_one (8 * (t - 2))
  have h2 := Real.smoothTransition.le_one (8 * (3 - t))
  have h2' := Real.smoothTransition.nonneg (8 * (3 - t))
  nlinarith

private lemma cancelSide_zero_of_le_two {t : ℝ} (ht : t ≤ 2) : cancelSide t = 0 := by
  unfold cancelSide
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma cancelSide_zero_of_three_le {t : ℝ} (ht : 3 ≤ t) : cancelSide t = 0 := by
  unfold cancelSide
  have hz : Real.smoothTransition (8 * (3 - t)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [hz, mul_zero]

private lemma cancelSide_one_of_mem {t : ℝ} (ht : t ∈ Icc (17 / 8 : ℝ) (23 / 8)) :
    cancelSide t = 1 := by
  unfold cancelSide
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]

/-- Symmetric compensating bump supported on `(-3, -2) ∪ (2, 3)`. -/
private def cancelBump2 (t : ℝ) : ℝ :=
  cancelSide t + cancelSide (-t)

private lemma cancelBump2_contDiff : ContDiff ℝ ∞ cancelBump2 :=
  cancelSide_contDiff.add (cancelSide_contDiff.comp contDiff_neg)

private lemma cancelBump2_nonneg (t : ℝ) : 0 ≤ cancelBump2 t :=
  add_nonneg (cancelSide_nonneg _) (cancelSide_nonneg _)

private lemma cancelBump2_le_one (t : ℝ) : cancelBump2 t ≤ 1 := by
  unfold cancelBump2
  rcases le_or_gt 0 t with h0 | h0
  · have hz : cancelSide (-t) = 0 := cancelSide_zero_of_le_two (by linarith)
    rw [hz, add_zero]; exact cancelSide_le_one t
  · have hz : cancelSide t = 0 := cancelSide_zero_of_le_two (by linarith)
    rw [hz, zero_add]; exact cancelSide_le_one (-t)

private lemma cancelBump2_zero_of_abs_le_two {t : ℝ} (ht : |t| ≤ 2) : cancelBump2 t = 0 := by
  rw [abs_le] at ht
  unfold cancelBump2
  rw [cancelSide_zero_of_le_two ht.2, cancelSide_zero_of_le_two (by linarith [ht.1]), add_zero]

private lemma cancelBump2_zero_of_three_le_abs {t : ℝ} (ht : 3 ≤ |t|) : cancelBump2 t = 0 := by
  unfold cancelBump2
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    rw [cancelSide_zero_of_three_le ht, cancelSide_zero_of_le_two (by linarith), add_zero]
  · rw [abs_of_neg h0] at ht
    rw [cancelSide_zero_of_le_two (by linarith), cancelSide_zero_of_three_le ht, add_zero]

private def cancelI1 : ℝ := ∫ t in (-3 : ℝ)..3, 4 * cancelBump1 t
private def cancelI2 : ℝ := ∫ t in (-3 : ℝ)..3, cancelBump2 t
private def cancelAlpha : ℝ := cancelI1 / cancelI2

private lemma cancelI1_bounds : 0 ≤ cancelI1 ∧ cancelI1 ≤ 12 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t => 4 * cancelBump1 t) volume a b := fun a b =>
    (continuous_const.mul cancelBump1_contDiff.continuous).intervalIntegrable a b
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
      mul_nonneg (by norm_num) (cancelBump1_nonneg t)
  · unfold cancelI1
    have hsplit : ∫ t in (-3 : ℝ)..3, 4 * cancelBump1 t =
        (∫ t in (-3 : ℝ)..(-3 / 2), 4 * cancelBump1 t) +
        (∫ t in (-3 / 2 : ℝ)..(3 / 2), 4 * cancelBump1 t) +
        (∫ t in (3 / 2 : ℝ)..3, 4 * cancelBump1 t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
        intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have hz1 : ∫ t in (-3 : ℝ)..(-3 / 2), 4 * cancelBump1 t = 0 := by
      have heq : EqOn (fun t => 4 * cancelBump1 t) (fun _ => 0) (uIcc (-3 : ℝ) (-3 / 2)) := by
        intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
        have habs : (3 / 2 : ℝ) ≤ |t| := by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
        simp [cancelBump1_zero_of_abs_ge habs]
      rw [intervalIntegral.integral_congr heq]; simp
    have hz2 : ∫ t in (3 / 2 : ℝ)..3, 4 * cancelBump1 t = 0 := by
      have heq : EqOn (fun t => 4 * cancelBump1 t) (fun _ => 0) (uIcc (3 / 2 : ℝ) 3) := by
        intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
        have habs : (3 / 2 : ℝ) ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
        simp [cancelBump1_zero_of_abs_ge habs]
      rw [intervalIntegral.integral_congr heq]; simp
    have hmid : ∫ t in (-3 / 2 : ℝ)..(3 / 2), 4 * cancelBump1 t ≤ 12 := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-3 / 2 : ℝ) ≤ 3 / 2)
        (hint _ _) ((continuous_const (y := (4 : ℝ))).intervalIntegrable _ _)
        (fun t _ => by linarith [cancelBump1_le_one t])
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    linarith

private lemma cancelI2_ge : (3 / 2 : ℝ) ≤ cancelI2 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable cancelBump2 volume a b := fun a b =>
    cancelBump2_contDiff.continuous.intervalIntegrable a b
  unfold cancelI2
  have hsplit : ∫ t in (-3 : ℝ)..3, cancelBump2 t =
      (∫ t in (-3 : ℝ)..(-23 / 8), cancelBump2 t) +
      (∫ t in (-23 / 8 : ℝ)..(-17 / 8), cancelBump2 t) +
      (∫ t in (-17 / 8 : ℝ)..(17 / 8), cancelBump2 t) +
      (∫ t in (17 / 8 : ℝ)..(23 / 8), cancelBump2 t) +
      (∫ t in (23 / 8 : ℝ)..3, cancelBump2 t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have hnn1 : 0 ≤ ∫ t in (-3 : ℝ)..(-23 / 8), cancelBump2 t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => cancelBump2_nonneg t
  have hnn2 : 0 ≤ ∫ t in (-17 / 8 : ℝ)..(17 / 8), cancelBump2 t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => cancelBump2_nonneg t
  have hnn3 : 0 ≤ ∫ t in (23 / 8 : ℝ)..3, cancelBump2 t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => cancelBump2_nonneg t
  have hleft : ∫ t in (-23 / 8 : ℝ)..(-17 / 8), cancelBump2 t = 3 / 4 := by
    have heq : EqOn cancelBump2 (fun _ => (1 : ℝ)) (uIcc (-23 / 8 : ℝ) (-17 / 8)) := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
      unfold cancelBump2
      rw [cancelSide_zero_of_le_two (by linarith [ht.2]), zero_add,
        cancelSide_one_of_mem ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]; norm_num
  have hright : ∫ t in (17 / 8 : ℝ)..(23 / 8), cancelBump2 t = 3 / 4 := by
    have heq : EqOn cancelBump2 (fun _ => (1 : ℝ)) (uIcc (17 / 8 : ℝ) (23 / 8)) := by
      intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
      unfold cancelBump2
      rw [cancelSide_one_of_mem ht, cancelSide_zero_of_le_two (by linarith [ht.1]), add_zero]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]; norm_num
  linarith

private lemma cancelAlpha_bounds : 0 ≤ cancelAlpha ∧ cancelAlpha ≤ 8 := by
  have hI2_pos : 0 < cancelI2 := by linarith [cancelI2_ge]
  refine ⟨div_nonneg cancelI1_bounds.1 hI2_pos.le, ?_⟩
  rw [cancelAlpha, div_le_iff₀ hI2_pos]
  linarith [cancelI1_bounds.2, cancelI2_ge]

/-- Smooth compactly supported perturbation `Δ(y) = ∫_{-3}^y (4 b₁(t) - α b₂(t)) dt` of the
cubic `y³ - 3y`, vanishing identically for `|y| ≥ 3`, bounded by `|Δ(y)| ≤ 24`, and making
`d/dy (y³ - 3y + Δ(y)) ≥ 1` everywhere! -/
private def cancelDelta (y : ℝ) : ℝ :=
  ∫ t in (-3 : ℝ)..y, (4 * cancelBump1 t - cancelAlpha * cancelBump2 t)

private lemma cancelDelta_hasDerivAt (y : ℝ) :
    HasDerivAt cancelDelta (4 * cancelBump1 y - cancelAlpha * cancelBump2 y) y := by
  have hcont : Continuous (fun t => 4 * cancelBump1 t - cancelAlpha * cancelBump2 t) :=
    (continuous_const.mul cancelBump1_contDiff.continuous).sub
      (continuous_const.mul cancelBump2_contDiff.continuous)
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable _ _)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

private lemma cancelDelta_contDiff : ContDiff ℝ ∞ cancelDelta :=
  contDiff_infty_of_hasDerivAt cancelDelta_hasDerivAt
    ((contDiff_const.mul cancelBump1_contDiff).sub (contDiff_const.mul cancelBump2_contDiff))

private lemma cancelDelta_zero_of_three_le_abs {y : ℝ} (hy : 3 ≤ |y|) : cancelDelta y = 0 := by
  have hcont : Continuous (fun t => 4 * cancelBump1 t - cancelAlpha * cancelBump2 t) :=
    (continuous_const.mul cancelBump1_contDiff.continuous).sub
      (continuous_const.mul cancelBump2_contDiff.continuous)
  have h3 : cancelDelta 3 = 0 := by
    unfold cancelDelta
    have h1 : IntervalIntegrable (fun t => 4 * cancelBump1 t) volume (-3) 3 :=
      (continuous_const.mul cancelBump1_contDiff.continuous).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t => cancelAlpha * cancelBump2 t) volume (-3) 3 :=
      (continuous_const.mul cancelBump2_contDiff.continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul cancelAlpha]
    change cancelI1 - cancelAlpha * cancelI2 = 0
    have hI2_ne : cancelI2 ≠ 0 := by linarith [cancelI2_ge]
    unfold cancelAlpha
    field_simp [hI2_ne]
    ring
  rcases le_or_gt 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy
    unfold cancelDelta
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-3) 3) (hcont.intervalIntegrable 3 y)]
    have h1 : ∫ t in (-3 : ℝ)..3, (4 * cancelBump1 t - cancelAlpha * cancelBump2 t) = 0 := h3
    have h2 : ∫ t in (3 : ℝ)..y, (4 * cancelBump1 t - cancelAlpha * cancelBump2 t) = 0 := by
      have heq : EqOn (fun t => 4 * cancelBump1 t - cancelAlpha * cancelBump2 t) (fun _ => 0)
          (uIcc (3 : ℝ) y) := by
        intro t ht; rw [Set.uIcc_of_le hy] at ht
        have habs : 3 ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
        simp [cancelBump1_zero_of_abs_ge (by linarith : (3 / 2 : ℝ) ≤ |t|),
          cancelBump2_zero_of_three_le_abs habs]
      rw [intervalIntegral.integral_congr heq]; simp
    rw [h1, h2, add_zero]
  · rw [abs_of_neg h0] at hy
    unfold cancelDelta
    rw [intervalIntegral.integral_symm]
    have heq : EqOn (fun t => 4 * cancelBump1 t - cancelAlpha * cancelBump2 t) (fun _ => 0)
        (uIcc y (-3 : ℝ)) := by
      intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
      have habs : 3 ≤ |t| := by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
      simp [cancelBump1_zero_of_abs_ge (by linarith : (3 / 2 : ℝ) ≤ |t|),
        cancelBump2_zero_of_three_le_abs habs]
    rw [intervalIntegral.integral_congr heq]; simp

private lemma cancelDelta_abs_le (y : ℝ) : |cancelDelta y| ≤ 24 := by
  by_cases h3 : 3 ≤ |y|
  · rw [cancelDelta_zero_of_three_le_abs h3, abs_zero]; norm_num
  · push Not at h3
    rw [abs_lt] at h3
    have hcont : Continuous (fun t => 4 * cancelBump1 t - cancelAlpha * cancelBump2 t) :=
      (continuous_const.mul cancelBump1_contDiff.continuous).sub
        (continuous_const.mul cancelBump2_contDiff.continuous)
    have hcont_pos : Continuous (fun t => 4 * cancelBump1 t + cancelAlpha * cancelBump2 t) :=
      (continuous_const.mul cancelBump1_contDiff.continuous).add
        (continuous_const.mul cancelBump2_contDiff.continuous)
    have hle_pos : ∀ t, 4 * cancelBump1 t - cancelAlpha * cancelBump2 t ≤
        4 * cancelBump1 t + cancelAlpha * cancelBump2 t := fun t => by
      linarith [mul_nonneg cancelAlpha_bounds.1 (cancelBump2_nonneg t)]
    have hge_neg : ∀ t, -(4 * cancelBump1 t + cancelAlpha * cancelBump2 t) ≤
        4 * cancelBump1 t - cancelAlpha * cancelBump2 t := fun t => by
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (cancelBump1_nonneg t)]
    have htot : ∫ t in (-3 : ℝ)..3, (4 * cancelBump1 t + cancelAlpha * cancelBump2 t) ≤ 24 := by
      have h1 : IntervalIntegrable (fun t => 4 * cancelBump1 t) volume (-3) 3 :=
        (continuous_const.mul cancelBump1_contDiff.continuous).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun t => cancelAlpha * cancelBump2 t) volume (-3) 3 :=
        (continuous_const.mul cancelBump2_contDiff.continuous).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul cancelAlpha]
      change cancelI1 + cancelAlpha * cancelI2 ≤ 24
      have hI2_ne : cancelI2 ≠ 0 := by linarith [cancelI2_ge]
      have hmul : cancelAlpha * cancelI2 = cancelI1 := by
        unfold cancelAlpha; field_simp [hI2_ne]
      linarith [cancelI1_bounds.2]
    have hsub : ∫ t in (-3 : ℝ)..y, (4 * cancelBump1 t + cancelAlpha * cancelBump2 t) ≤
        ∫ t in (-3 : ℝ)..3, (4 * cancelBump1 t + cancelAlpha * cancelBump2 t) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_pos.intervalIntegrable (-3) y) (hcont_pos.intervalIntegrable y 3)]
      have hnn : 0 ≤ ∫ t in y..3, (4 * cancelBump1 t + cancelAlpha * cancelBump2 t) :=
        intervalIntegral.integral_nonneg h3.2.le fun t _ =>
          add_nonneg (mul_nonneg (by norm_num) (cancelBump1_nonneg t))
            (mul_nonneg cancelAlpha_bounds.1 (cancelBump2_nonneg t))
      linarith
    have hup : cancelDelta y ≤ ∫ t in (-3 : ℝ)..y, (4 * cancelBump1 t + cancelAlpha * cancelBump2 t) :=
      intervalIntegral.integral_mono_on (μ := volume) h3.1.le
        (hcont.intervalIntegrable _ _) (hcont_pos.intervalIntegrable _ _) (fun t _ => hle_pos t)
    have hlo : -(∫ t in (-3 : ℝ)..y, (4 * cancelBump1 t + cancelAlpha * cancelBump2 t)) ≤
        cancelDelta y := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_mono_on (μ := volume) h3.1.le
        (hcont_pos.neg.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) (fun t _ => hge_neg t)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Modified 1D derivative `q(y) = (3y² - 3) + 4 b₁(y) - α b₂(y)` is uniformly `≥ 1`. -/
private lemma cancelQ_ge_one (y : ℝ) :
    1 ≤ (3 * y ^ 2 - 3) + (4 * cancelBump1 y - cancelAlpha * cancelBump2 y) := by
  by_cases h1 : |y| ≤ 6 / 5
  · rw [cancelBump1_one_of_abs_le h1, cancelBump2_zero_of_abs_le_two (by linarith)]
    nlinarith [sq_nonneg y]
  · push Not at h1
    by_cases h2 : |y| ≤ 2
    · rw [cancelBump2_zero_of_abs_le_two h2]
      have hysq : (6 / 5 : ℝ) ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]; nlinarith [abs_nonneg y]
      linarith [cancelBump1_nonneg y]
    · push Not at h2
      have hysq : (2 : ℝ) ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]; nlinarith [abs_nonneg y]
      have hb1 : 0 ≤ cancelBump1 y := cancelBump1_nonneg y
      have hb2 : cancelBump2 y ≤ 1 := cancelBump2_le_one y
      have hα : cancelAlpha ≤ 8 := cancelAlpha_bounds.2
      have hα0 : 0 ≤ cancelAlpha := cancelAlpha_bounds.1
      nlinarith [cancelBump2_nonneg y]

/-- Smooth radial transition `φ(s)` from `0` (for `s ≤ 0`) to `1` (for `s ≥ 200`) with
`0 ≤ φ'(s) ≤ 1 / 150` everywhere. -/
private def cancelPhi (s : ℝ) : ℝ :=
  (1 / (200 * ∫ u in (0 : ℝ)..1, unitBump u)) * ∫ t in (0 : ℝ)..s, unitBump (t / 200)

private lemma cancelPhi_hasDerivAt (s : ℝ) :
    HasDerivAt cancelPhi
      (unitBump (s / 200) / (200 * ∫ u in (0 : ℝ)..1, unitBump u)) s := by
  have hcont : Continuous (fun t : ℝ => unitBump (t / 200)) :=
    unitBump_continuous.comp (continuous_id.div_const 200)
  have hint : HasDerivAt (fun r => ∫ t in (0 : ℝ)..r, unitBump (t / 200)) (unitBump (s / 200)) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable _ _)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter
      hcont.continuousAt
  unfold cancelPhi
  convert hint.const_mul (1 / (200 * ∫ u in (0 : ℝ)..1, unitBump u)) using 1
  ring

private lemma cancelPhi_deriv_eq (s : ℝ) :
    deriv cancelPhi s = unitBump (s / 200) / (200 * ∫ u in (0 : ℝ)..1, unitBump u) :=
  (cancelPhi_hasDerivAt s).deriv

private lemma cancelPhi_contDiff : ContDiff ℝ ∞ cancelPhi :=
  contDiff_infty_of_hasDerivAt cancelPhi_hasDerivAt
    ((unitBump_contDiff.comp (contDiff_id.div_const 200)).div_const _)

private lemma cancelPhi_deriv_bounds (s : ℝ) :
    0 ≤ deriv cancelPhi s ∧ deriv cancelPhi s ≤ 1 / 150 := by
  rw [cancelPhi_deriv_eq]
  have hI : (3 / 4 : ℝ) ≤ ∫ u in (0 : ℝ)..1, unitBump u := unitBump_integral_ge
  have hden_ge : (150 : ℝ) ≤ 200 * ∫ u in (0 : ℝ)..1, unitBump u := by linarith
  have hden_pos : 0 < 200 * ∫ u in (0 : ℝ)..1, unitBump u := by linarith
  refine ⟨div_nonneg (unitBump_nonneg _) hden_pos.le, ?_⟩
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 150)]
  nlinarith [unitBump_le_one (s / 200)]

private lemma cancelPhi_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : cancelPhi s = 0 := by
  unfold cancelPhi
  have hz : ∫ t in (0 : ℝ)..s, unitBump (t / 200) = 0 := by
    rw [intervalIntegral.integral_symm]
    have heq : EqOn (fun t => unitBump (t / 200)) (fun _ => 0) (uIcc s 0) := by
      intro t ht; rw [Set.uIcc_of_le hs] at ht
      exact unitBump_zero_of_nonpos (by linarith [ht.2])
    rw [intervalIntegral.integral_congr heq]; simp
  rw [hz, mul_zero]

private lemma cancelPhi_one_of_ge {s : ℝ} (hs : 200 ≤ s) : cancelPhi s = 1 := by
  unfold cancelPhi
  have hcont : Continuous (fun t : ℝ => unitBump (t / 200)) :=
    unitBump_continuous.comp (continuous_id.div_const 200)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 200) (hcont.intervalIntegrable 200 s)]
  have htail : ∫ t in (200 : ℝ)..s, unitBump (t / 200) = 0 := by
    have heq : EqOn (fun t => unitBump (t / 200)) (fun _ => 0) (uIcc (200 : ℝ) s) := by
      intro t ht; rw [Set.uIcc_of_le hs] at ht
      exact unitBump_zero_of_one_le (by linarith [ht.1])
    rw [intervalIntegral.integral_congr heq]; simp
  rw [htail, add_zero, intervalIntegral.integral_comp_div unitBump (by norm_num : (200 : ℝ) ≠ 0)]
  have h0 : (0 : ℝ) / 200 = 0 := by norm_num
  have h1 : (200 : ℝ) / 200 = 1 := by norm_num
  rw [h0, h1, smul_eq_mul]
  have hI_ne : (∫ u in (0 : ℝ)..1, unitBump u) ≠ 0 := by linarith [unitBump_integral_ge]
  field_simp [hI_ne]

private lemma cancelPhi_bounds (s : ℝ) : 0 ≤ cancelPhi s ∧ cancelPhi s ≤ 1 := by
  have hmono : Monotone cancelPhi :=
    monotone_of_deriv_nonneg (fun r => (cancelPhi_hasDerivAt r).differentiableAt)
      (fun r => (cancelPhi_deriv_bounds r).1)
  constructor
  · rcases le_or_gt s 0 with h | h
    · rw [cancelPhi_zero_of_nonpos h]
    · rw [← cancelPhi_zero_of_nonpos le_rfl]; exact hmono h.le
  · rcases le_or_gt 200 s with h | h
    · rw [cancelPhi_one_of_ge h]
    · rw [← cancelPhi_one_of_ge le_rfl]; exact hmono h.le

private lemma cancelPhi_le_of_le_half {s : ℝ} (hs : s ≤ 1 / 2) : cancelPhi s ≤ 1 / 300 := by
  rcases le_or_gt s 0 with h0 | h0
  · rw [cancelPhi_zero_of_nonpos h0]; norm_num
  · have hd_cont : Continuous (deriv cancelPhi) := by
      rw [show deriv cancelPhi =
        fun r => unitBump (r / 200) / (200 * ∫ u in (0 : ℝ)..1, unitBump u) from
        funext cancelPhi_deriv_eq]
      exact (unitBump_continuous.comp (continuous_id.div_const 200)).div_const _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (f := cancelPhi) (f' := deriv cancelPhi)
      (fun r _ => by rw [cancelPhi_deriv_eq r]; exact cancelPhi_hasDerivAt r)
      (hd_cont.intervalIntegrable 0 s)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) h0.le
      (hd_cont.intervalIntegrable 0 s)
      ((continuous_const (y := (1 / 150 : ℝ))).intervalIntegrable 0 s)
      (fun r _ => (cancelPhi_deriv_bounds r).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h0val : cancelPhi 0 = 0 := cancelPhi_zero_of_nonpos le_rfl
    linarith

/-- Squared transverse distance `r_⊥² = x₀² + x₁² + x₃² + x₄²` in `ℝ⁵`. -/
def rPerpSq5 (x : Euc 5) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 + x 4 ^ 2

lemma rPerpSq5_contDiff : ContDiff ℝ ∞ rPerpSq5 := by
  have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun x : Euc 5 => x i) := fun i =>
    (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).contDiff
  exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 3).pow 2)).add ((hc 4).pow 2)

/-- Explicit smooth compactly supported cancellation modification of `Outer.birthDeath5D 1`:
agrees identically with `Outer.birthDeath5D 1` outside `Metric.closedBall 0 15` (and on
`200 ≤ rPerpSq5 x`), yet has ZERO critical points anywhere in `ℝ⁵`! -/
def birthDeath5D_cancelled (x : Euc 5) : ℝ :=
  Outer.birthDeath5D 1 x + (1 - cancelPhi (rPerpSq5 x)) * cancelDelta (x 2)

/-- Explicit gradient vector field of `birthDeath5D_cancelled` on `ℝ⁵`. -/
def gradBirthDeath5D_cancelled (x : Euc 5) : Euc 5 :=
  let δ := deriv cancelPhi (rPerpSq5 x) * cancelDelta (x 2)
  let qy := (3 * x 2 ^ 2 - 3) +
    (1 - cancelPhi (rPerpSq5 x)) * (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2))
  mkEuc5 (-2 * (1 + δ) * x 0) (-2 * (1 + δ) * x 1) qy (2 * (1 - δ) * x 3) (2 * (1 - δ) * x 4)

lemma hasFDerivAt_birthDeath5D_cancelled (x : Euc 5) :
    HasFDerivAt birthDeath5D_cancelled (innerSL ℝ (gradBirthDeath5D_cancelled x)) x := by
  let proj : Fin 5 → (Euc 5 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc 5 => z i) (proj i) x :=
    fun i => (proj i).hasFDerivAt
  have hr : HasFDerivAt rPerpSq5
      ((2 * x 0) • proj 0 + (2 * x 1) • proj 1 + (2 * x 3) • proj 3 + (2 * x 4) • proj 4) x := by
    have h0 : HasFDerivAt (fun z : Euc 5 => z 0 ^ 2) ((2 * x 0) • proj 0) x := by
      simpa [pow_one] using (hproj 0).pow 2
    have h1 : HasFDerivAt (fun z : Euc 5 => z 1 ^ 2) ((2 * x 1) • proj 1) x := by
      simpa [pow_one] using (hproj 1).pow 2
    have h3 : HasFDerivAt (fun z : Euc 5 => z 3 ^ 2) ((2 * x 3) • proj 3) x := by
      simpa [pow_one] using (hproj 3).pow 2
    have h4 : HasFDerivAt (fun z : Euc 5 => z 4 ^ 2) ((2 * x 4) • proj 4) x := by
      simpa [pow_one] using (hproj 4).pow 2
    exact ((h0.fun_add h1).fun_add h3).fun_add h4
  have hphi : HasFDerivAt (fun z : Euc 5 => 1 - cancelPhi (rPerpSq5 z))
      (-(deriv cancelPhi (rPerpSq5 x) •
        ((2 * x 0) • proj 0 + (2 * x 1) • proj 1 + (2 * x 3) • proj 3 + (2 * x 4) • proj 4))) x := by
    have hd : HasDerivAt cancelPhi (deriv cancelPhi (rPerpSq5 x)) (rPerpSq5 x) := by
      rw [cancelPhi_deriv_eq]; exact cancelPhi_hasDerivAt _
    simpa [Function.comp_def] using (hd.comp_hasFDerivAt x hr).const_sub 1
  have hdel : HasFDerivAt (fun z : Euc 5 => cancelDelta (z 2))
      ((4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)) • proj 2) x := by
    simpa [Function.comp_def] using (cancelDelta_hasDerivAt (x 2)).comp_hasFDerivAt x (hproj 2)
  have hprod := hphi.fun_mul hdel
  have hsum := (hasFDerivAt_birthDeath5D_grad 1 x).fun_add hprod
  unfold birthDeath5D_cancelled
  convert hsum using 1
  ext v
  simp [inner_euc5, gradBirthDeath5D_cancelled, gradBirthDeath5D, proj]
  ring

/-- **5D 2/3-Handle Cancellation Theorem (`birthDeath5D_cancellation_interpolation`)**:
`birthDeath5D_cancelled` is `C^∞`, agrees identically with `Outer.birthDeath5D 1` outside
`Metric.closedBall 0 15` (and on `200 ≤ rPerpSq5 x`), has **ZERO critical points anywhere in `ℝ⁵`**,
and satisfies the uniform gradient lower bound `1 / 2 ≤ ‖gradBirthDeath5D_cancelled x‖`. -/
theorem birthDeath5D_cancellation_interpolation :
    ContDiff ℝ ∞ birthDeath5D_cancelled ∧
    (∀ x : Euc 5, x ∉ Metric.closedBall (0 : Euc 5) 15 →
      birthDeath5D_cancelled x = Outer.birthDeath5D 1 x) ∧
    (∀ x : Euc 5, 200 ≤ rPerpSq5 x →
      birthDeath5D_cancelled x = Outer.birthDeath5D 1 x ∧
      gradBirthDeath5D_cancelled x = gradBirthDeath5D 1 x) ∧
    (∀ x : Euc 5, fderiv ℝ birthDeath5D_cancelled x ≠ 0) ∧
    (∀ x : Euc 5, (1 / 2 : ℝ) ≤ ‖gradBirthDeath5D_cancelled x‖) := by
  have hcd : ContDiff ℝ ∞ birthDeath5D_cancelled := by
    have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun x : Euc 5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).contDiff
    have hbd : ContDiff ℝ ∞ (Outer.birthDeath5D 1) :=
      ((((hc 0).pow 2).add ((hc 1).pow 2)).neg.add
        (((hc 2).pow 3).sub (contDiff_const.mul (hc 2)))).add
        (((hc 3).pow 2).add ((hc 4).pow 2))
    exact hbd.add ((contDiff_const.sub (cancelPhi_contDiff.comp rPerpSq5_contDiff)).mul
      (cancelDelta_contDiff.comp (hc 2)))
  have hball : ∀ x : Euc 5, x ∉ Metric.closedBall (0 : Euc 5) 15 →
      birthDeath5D_cancelled x = Outer.birthDeath5D 1 x := by
    intro x hx
    unfold birthDeath5D_cancelled
    by_cases hy : 3 ≤ |x 2|
    · rw [cancelDelta_zero_of_three_le_abs hy, mul_zero, add_zero]
    · push Not at hy
      have hgt : (15 : ℝ) < ‖x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hsq : (225 : ℝ) < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hx2 : x 2 ^ 2 < 9 := by rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2)]
      have hr : 200 ≤ rPerpSq5 x := by
        have hnorm := norm_sq_euc5 x
        unfold rPerpSq5; linarith
      rw [cancelPhi_one_of_ge hr, sub_self, zero_mul, add_zero]
  have hperp : ∀ x : Euc 5, 200 ≤ rPerpSq5 x →
      birthDeath5D_cancelled x = Outer.birthDeath5D 1 x ∧
      gradBirthDeath5D_cancelled x = gradBirthDeath5D 1 x := by
    intro x hr
    have hphi1 : cancelPhi (rPerpSq5 x) = 1 := cancelPhi_one_of_ge hr
    have hphid : deriv cancelPhi (rPerpSq5 x) = 0 := by
      rw [cancelPhi_deriv_eq, unitBump_zero_of_one_le (by linarith), zero_div]
    refine ⟨by unfold birthDeath5D_cancelled; rw [hphi1, sub_self, zero_mul, add_zero], ?_⟩
    apply euc5_ext <;> simp [gradBirthDeath5D_cancelled, gradBirthDeath5D, hphi1, hphid]
  have hlower : ∀ x : Euc 5, (1 / 2 : ℝ) ≤ ‖gradBirthDeath5D_cancelled x‖ := by
    intro x
    set δ := deriv cancelPhi (rPerpSq5 x) * cancelDelta (x 2)
    have hδ_abs : |δ| ≤ 4 / 25 := by
      rw [abs_mul, abs_of_nonneg (cancelPhi_deriv_bounds (rPerpSq5 x)).1]
      have h1 := (cancelPhi_deriv_bounds (rPerpSq5 x)).2
      have h2 := cancelDelta_abs_le (x 2)
      have h2' := abs_nonneg (cancelDelta (x 2))
      nlinarith
    have hδ_lo : -(4 / 25 : ℝ) ≤ δ := (abs_le.mp hδ_abs).1
    have hδ_hi : δ ≤ 4 / 25 := (abs_le.mp hδ_abs).2
    have hsq_ge : (1 / 4 : ℝ) ≤ ‖gradBirthDeath5D_cancelled x‖ ^ 2 := by
      rw [norm_sq_euc5]
      simp only [gradBirthDeath5D_cancelled, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three,
        mkEuc5_four]
      have hsq1 : (1 : ℝ) ≤ (-2 * (1 + δ)) ^ 2 := by nlinarith
      have hsq2 : (1 : ℝ) ≤ (2 * (1 - δ)) ^ 2 := by nlinarith
      have h0 : x 0 ^ 2 ≤ (-2 * (1 + δ) * x 0) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (x 0)]
      have h1 : x 1 ^ 2 ≤ (-2 * (1 + δ) * x 1) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (x 1)]
      have h3 : x 3 ^ 2 ≤ (2 * (1 - δ) * x 3) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (x 3)]
      have h4 : x 4 ^ 2 ≤ (2 * (1 - δ) * x 4) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (x 4)]
      by_cases hr : 1 / 2 ≤ rPerpSq5 x
      · unfold rPerpSq5 at hr
        nlinarith [sq_nonneg ((3 * x 2 ^ 2 - 3) + (1 - cancelPhi (rPerpSq5 x)) *
          (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)))]
      · push Not at hr
        have hphi_le : cancelPhi (rPerpSq5 x) ≤ 1 / 300 := cancelPhi_le_of_le_half hr.le
        have hphi_nn : 0 ≤ cancelPhi (rPerpSq5 x) := (cancelPhi_bounds _).1
        have hQ : 1 ≤ (3 * x 2 ^ 2 - 3) + (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)) :=
          cancelQ_ge_one (x 2)
        have hcub : (-3 : ℝ) ≤ 3 * x 2 ^ 2 - 3 := by nlinarith [sq_nonneg (x 2)]
        have hconv : (3 * x 2 ^ 2 - 3) + (1 - cancelPhi (rPerpSq5 x)) *
            (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)) =
            (1 - cancelPhi (rPerpSq5 x)) *
              ((3 * x 2 ^ 2 - 3) + (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2))) +
            cancelPhi (rPerpSq5 x) * (3 * x 2 ^ 2 - 3) := by ring
        have hqy : (1 / 2 : ℝ) ≤ (3 * x 2 ^ 2 - 3) + (1 - cancelPhi (rPerpSq5 x)) *
            (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)) := by
          rw [hconv]; nlinarith
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
    nlinarith [norm_nonneg (gradBirthDeath5D_cancelled x)]
  have hnocrit : ∀ x : Euc 5, fderiv ℝ birthDeath5D_cancelled x ≠ 0 := by
    intro x h0
    rw [(hasFDerivAt_birthDeath5D_cancelled x).fderiv] at h0
    have hev := congrArg (fun L => L (gradBirthDeath5D_cancelled x)) h0
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at hev
    nlinarith [hlower x]
  exact ⟨hcd, hball, hperp, hnocrit, hlower⟩

/-! ### General 5D Product-Cobordism Theorem via `CompactVectorField 5` -/

/-- **General 5D Product-Cobordism Homeomorphism Theorem**:
For any `f, G : Euc 5 → ℝ` with `C¹` gradient `g` of `G` satisfying `‖g x‖ ≥ 1/2` everywhere,
agreeing outside `Metric.closedBall 0 15`, and bounded in absolute value by `4000` on
`Metric.closedBall 0 15`, the normalized gradient flow of `G` (cut off cleanly via
`SmoothFlow.CompactVectorField 5` outside `Metric.closedBall 0 32100`) constructs an explicit
cobordism block `W_block` containing `Metric.closedBall 0 15` inside `{-4000 ≤ f ≤ 4000}` together
with a **product homeomorphism `B × [-4000, 4000] ≃ₜ W_block`** whose generating vector field equals
`(1 / ‖g x‖²) • g x` on `Metric.closedBall 0 32100`! -/
theorem cobordism_product_homeomorph_5d
    {f G : Euc 5 → ℝ} {g : Euc 5 → Euc 5}
    (hg_cd : ContDiff ℝ 1 g)
    (hG_fderiv : ∀ x, HasFDerivAt G (innerSL ℝ (g x)) x)
    (hg_lower : ∀ x, (1 / 2 : ℝ) ≤ ‖g x‖)
    (hagree : ∀ x, x ∉ Metric.closedBall (0 : Euc 5) 15 → G x = f x)
    (hbound_G : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |G x| < 4000)
    (hbound_f : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |f x| < 4000) :
    let B : Set (Euc 5) := {x | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧ f x = -4000}
    ∃ (VF : CompactVectorField 5) (W_block : Set (Euc 5))
      (e : (B × Icc (-4000 : ℝ) 4000) ≃ₜ W_block),
      Metric.closedBall (0 : Euc 5) 15 ⊆ W_block ∧
      W_block ⊆ {x : Euc 5 | -4000 ≤ f x ∧ f x ≤ 4000} ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, (e (b, t)).1 = VF.globalFlow 0 (t.1 + 4000) b.1) ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, G (e (b, t)).1 = t.1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, VF.V 0 x = (1 / ‖g x‖ ^ 2) • g x) := by
  intro B
  let cut : Euc 5 → ℝ := fun x =>
    Real.smoothTransition ((32200 ^ 2 - ‖x‖ ^ 2) / (32200 ^ 2 - 32100 ^ 2))
  let vec : Euc 5 → Euc 5 := fun x => (cut x / ‖g x‖ ^ 2) • g x
  have hcut_cd : ContDiff ℝ 1 cut :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.norm_sq ℝ)).div_const _)).of_le (by exact_mod_cast le_top)
  have hg_ne : ∀ x : Euc 5, ‖g x‖ ^ 2 ≠ 0 := fun x => by
    have := hg_lower x; positivity
  have hvec_cd : ContDiff ℝ 1 vec :=
    (hcut_cd.div (hg_cd.norm_sq ℝ) hg_ne).smul hg_cd
  have hvec_van : ∀ x ∉ Metric.closedBall (0 : Euc 5) 32200, vec x = 0 := by
    intro x hx
    have hgt : (32200 : ℝ) < ‖x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hcut0 : cut x = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by norm_num))
    simp [vec, hcut0]
  have hvec_norm : ∀ x : Euc 5, ‖vec x‖ ≤ (2 : ℝ≥0) := by
    intro x
    have hgn : (1 / 2 : ℝ) ≤ ‖g x‖ := hg_lower x
    have hc0 : 0 ≤ cut x := Real.smoothTransition.nonneg _
    have hc1 : cut x ≤ 1 := Real.smoothTransition.le_one _
    have h1 : ‖vec x‖ = cut x / ‖g x‖ := by
      simp only [vec, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hc0,
        abs_of_nonneg (sq_nonneg ‖g x‖)]
      field_simp [show ‖g x‖ ≠ 0 by linarith]
    have hle : ‖vec x‖ ≤ 2 := by
      rw [h1, div_le_iff₀ (by linarith)]
      linarith
    exact_mod_cast hle
  have hLip := exists_lipschitzWith_of_contDiff_vanish_outside hvec_cd
    (isCompact_closedBall (0 : Euc 5) 32200) hvec_van
  let VF : CompactVectorField 5 :=
    { V := fun _ => vec
      K := Classical.choose hLip
      M := 2
      supp := Metric.closedBall (0 : Euc 5) 32200
      isCompact_supp := isCompact_closedBall _ _
      continuous_time := fun _ => continuous_const
      lipschitz_space := fun _ => Classical.choose_spec hLip
      norm_le := fun _ x => hvec_norm x
      vanish_outside := fun _ _ hx => hvec_van _ hx }
  have hcut_one : ∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, cut x = 1 := by
    intro x hx
    have hle : ‖x‖ ≤ 32100 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hsq : ‖x‖ ^ 2 ≤ 32100 ^ 2 := by nlinarith [norm_nonneg x]
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div (by norm_num : (0 : ℝ) < 32200 ^ 2 - 32100 ^ 2)).mpr (by linarith))
  have hV_eq : ∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, VF.V 0 x = (1 / ‖g x‖ ^ 2) • g x := by
    intro x hx
    change (cut x / ‖g x‖ ^ 2) • g x = (1 / ‖g x‖ ^ 2) • g x
    rw [hcut_one x hx]
  have hG_deriv : ∀ t₀ t x,
      HasDerivAt (fun τ => G (VF.globalFlow t₀ τ x)) (cut (VF.globalFlow t₀ t x)) t := by
    intro t₀ t x
    have hflow := VF.globalFlow_hasDerivAt t₀ t x
    have hcomp : HasDerivAt (fun τ => G (VF.globalFlow t₀ τ x))
        (innerSL ℝ (g (VF.globalFlow t₀ t x)) (VF.V t (VF.globalFlow t₀ t x))) t := by
      have h := (hG_fderiv _).comp_hasDerivAt t hflow
      simpa [Function.comp_def] using h
    convert hcomp using 1
    change cut (VF.globalFlow t₀ t x) =
      inner ℝ (g (VF.globalFlow t₀ t x)) (vec (VF.globalFlow t₀ t x))
    simp only [vec, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ (hg_ne (VF.globalFlow t₀ t x))]
  have hG_eq_f_of_ge : ∀ x : Euc 5, 4000 ≤ |G x| → G x = f x := by
    intro x hx
    apply hagree x
    intro hmem
    linarith [hbound_G x hmem]
  have hGf_slab : ∀ x : Euc 5, -4000 ≤ G x → G x ≤ 4000 → -4000 ≤ f x ∧ f x ≤ 4000 := by
    intro x hlo hhi
    by_cases hmem : x ∈ Metric.closedBall (0 : Euc 5) 15
    · have h := abs_lt.mp (hbound_f x hmem)
      exact ⟨h.1.le, h.2.le⟩
    · rw [← hagree x hmem]
      exact ⟨hlo, hhi⟩
  have hG_flow_b : ∀ b : B, ∀ t ∈ Icc (-4000 : ℝ) 4000,
      G (VF.globalFlow 0 (t + 4000) b.1) = t := by
    intro b t ht
    have hGb : G b.1 = -4000 := by
      have hfb : f b.1 = -4000 := b.2.2
      have hnot : b.1 ∉ Metric.closedBall (0 : Euc 5) 15 := fun hm => by
        have h := abs_lt.mp (hbound_f b.1 hm); linarith
      rw [hagree b.1 hnot, hfb]
    have hball_all : ∀ τ ∈ Icc (0 : ℝ) (t + 4000),
        VF.globalFlow 0 τ b.1 ∈ Metric.closedBall (0 : Euc 5) 32100 := by
      intro τ hτ
      rw [Metric.mem_closedBall, dist_zero_right]
      have hb_norm : ‖b.1‖ ≤ 16020 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using b.2.1
      have hstep := VF.globalFlow_norm_sub_time_le 0 0 τ b.1
      rw [VF.globalFlow_self] at hstep
      have habs : |τ - 0| = τ := by rw [sub_zero, abs_of_nonneg hτ.1]
      rw [habs] at hstep
      have htri : ‖VF.globalFlow 0 τ b.1‖ ≤ ‖VF.globalFlow 0 τ b.1 - b.1‖ + ‖b.1‖ := by
        simpa using norm_add_le (VF.globalFlow 0 τ b.1 - b.1) b.1
      have hM : (VF.M : ℝ) = 2 := rfl
      rw [hM] at hstep
      linarith [ht.2, hτ.2]
    have hall : ∀ τ ∈ uIcc (0 : ℝ) (t + 4000),
        HasDerivAt (fun s => G (VF.globalFlow 0 s b.1)) 1 τ := fun τ hτ => by
      rw [Set.uIcc_of_le (by linarith [ht.1])] at hτ
      have h1 := hcut_one _ (hball_all τ hτ)
      simpa [h1] using hG_deriv 0 τ b.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hall
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 (t + 4000))
    rw [intervalIntegral.integral_const, smul_eq_mul, VF.globalFlow_self, hGb] at hftc
    linarith
  let W_block : Set (Euc 5) :=
    (fun p : B × Icc (-4000 : ℝ) 4000 => VF.globalFlow 0 (p.2.1 + 4000) p.1.1) '' Set.univ
  have hW_ball : Metric.closedBall (0 : Euc 5) 15 ⊆ W_block := by
    intro x hx
    have hGx := abs_lt.mp (hbound_G x hx)
    set τ₀ := G x + 4000
    have hτ₀_lo : 0 ≤ τ₀ := by linarith [hGx.1]
    have hτ₀_hi : τ₀ ≤ 8000 := by linarith [hGx.2]
    have hx_norm : ‖x‖ ≤ 15 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hball_back : ∀ τ ∈ Icc (0 : ℝ) τ₀,
        VF.globalFlow τ₀ τ x ∈ Metric.closedBall (0 : Euc 5) 32100 := by
      intro τ hτ
      rw [Metric.mem_closedBall, dist_zero_right]
      have hstep := VF.globalFlow_norm_sub_time_le τ₀ τ₀ τ x
      rw [VF.globalFlow_self] at hstep
      have habs : |τ - τ₀| = τ₀ - τ := by
        rw [abs_of_nonpos (by linarith [hτ.2])]; ring
      rw [habs] at hstep
      have htri : ‖VF.globalFlow τ₀ τ x‖ ≤ ‖VF.globalFlow τ₀ τ x - x‖ + ‖x‖ := by
        simpa using norm_add_le (VF.globalFlow τ₀ τ x - x) x
      have hM : (VF.M : ℝ) = 2 := rfl
      rw [hM] at hstep
      linarith [hτ.1]
    have hall : ∀ τ ∈ uIcc (0 : ℝ) τ₀,
        HasDerivAt (fun s => G (VF.globalFlow τ₀ s x)) 1 τ := fun τ hτ => by
      rw [Set.uIcc_of_le hτ₀_lo] at hτ
      have h1 := hcut_one _ (hball_back τ hτ)
      simpa [h1] using hG_deriv τ₀ τ x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hall
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 τ₀)
    rw [intervalIntegral.integral_const, smul_eq_mul, VF.globalFlow_self] at hftc
    have hG0 : G (VF.globalFlow τ₀ 0 x) = -4000 := by dsimp only [τ₀] at hftc; linarith
    have hf0 : f (VF.globalFlow τ₀ 0 x) = -4000 := by
      rw [← hG_eq_f_of_ge _ (by rw [hG0]; norm_num), hG0]
    have hb_norm : VF.globalFlow τ₀ 0 x ∈ Metric.closedBall (0 : Euc 5) 16020 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hstep := VF.globalFlow_norm_sub_time_le τ₀ τ₀ 0 x
      rw [VF.globalFlow_self] at hstep
      have habs : |(0 : ℝ) - τ₀| = τ₀ := by rw [zero_sub, abs_neg, abs_of_nonneg hτ₀_lo]
      rw [habs] at hstep
      have htri : ‖VF.globalFlow τ₀ 0 x‖ ≤ ‖VF.globalFlow τ₀ 0 x - x‖ + ‖x‖ := by
        simpa using norm_add_le (VF.globalFlow τ₀ 0 x - x) x
      have hM : (VF.M : ℝ) = 2 := rfl
      rw [hM] at hstep
      linarith
    refine ⟨(⟨VF.globalFlow τ₀ 0 x, ⟨hb_norm, hf0⟩⟩, ⟨G x, ⟨hGx.1.le, hGx.2.le⟩⟩), trivial, ?_⟩
    exact VF.globalFlow_inv_right 0 τ₀ x
  have hW_sub : W_block ⊆ {x : Euc 5 | -4000 ≤ f x ∧ f x ≤ 4000} := by
    rintro x ⟨⟨b, t⟩, _, rfl⟩
    have hGt := hG_flow_b b t.1 t.2
    exact hGf_slab _ (hGt.symm ▸ t.2.1) (hGt.symm ▸ t.2.2)
  have hG_cont : Continuous G := (fun x => (hG_fderiv x).differentiableAt.continuousAt) |>
    continuous_iff_continuousAt.mpr
  let e : (B × Icc (-4000 : ℝ) 4000) ≃ₜ W_block :=
    { toFun := fun p => ⟨VF.globalFlow 0 (p.2.1 + 4000) p.1.1, ⟨p, trivial, rfl⟩⟩
      invFun := fun x =>
        (⟨VF.globalFlow (G x.1 + 4000) 0 x.1, by
          rcases x.2 with ⟨⟨b, t⟩, _, hxeq⟩
          have hGt : G x.1 = t.1 := by rw [← hxeq]; exact hG_flow_b b t.1 t.2
          rw [hGt, ← hxeq, VF.globalFlow_inv_left]
          exact b.2⟩,
         ⟨G x.1, by
          rcases x.2 with ⟨⟨b, t⟩, _, hxeq⟩
          have hGt : G x.1 = t.1 := by rw [← hxeq]; exact hG_flow_b b t.1 t.2
          rw [hGt]; exact t.2⟩)
      left_inv := fun ⟨b, t⟩ => by
        have hGt := hG_flow_b b t.1 t.2
        ext1
        · apply Subtype.ext
          change VF.globalFlow (G (VF.globalFlow 0 (t.1 + 4000) b.1) + 4000) 0
            (VF.globalFlow 0 (t.1 + 4000) b.1) = b.1
          rw [hGt, VF.globalFlow_inv_left]
        · exact Subtype.ext hGt
      right_inv := fun x => by
        apply Subtype.ext
        exact VF.globalFlow_inv_right 0 (G x.1 + 4000) x.1
      continuous_toFun :=
        ((VF.globalFlow_continuous 0).comp
          (((continuous_subtype_val.comp continuous_snd).add continuous_const).prodMk
            (continuous_subtype_val.comp continuous_fst))).subtype_mk _
      continuous_invFun := by
        apply Continuous.prodMk
        · apply Continuous.subtype_mk
          exact (VF.globalFlow_continuous_inv 0).comp
            (((hG_cont.comp continuous_subtype_val).add continuous_const).prodMk
              continuous_subtype_val)
        · apply Continuous.subtype_mk
          exact hG_cont.comp continuous_subtype_val }
  exact ⟨VF, W_block, e, hW_ball, hW_sub, fun _ _ => rfl, fun b t => hG_flow_b b t.1 t.2, hV_eq⟩

private lemma cubic_abs_bound_on_ball15 {x : Euc 5} (hx : x ∈ Metric.closedBall (0 : Euc 5) 15) :
    x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ 225 ∧ |x 2 ^ 3 - 3 * x 2| ≤ 3420 := by
  have hle : ‖x‖ ≤ 15 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ 225 := by
    rw [← norm_sq_euc5]; nlinarith [norm_nonneg x]
  have hx2_sq : x 2 ^ 2 ≤ 225 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hx2_abs : |x 2| ≤ 15 := by
    rw [← sq_abs] at hx2_sq; nlinarith [abs_nonneg (x 2)]
  refine ⟨by linarith [sq_nonneg (x 2)], ?_⟩
  have h1 : |x 2 ^ 3 - 3 * x 2| ≤ |x 2 ^ 3| + |3 * x 2| := abs_sub _ _
  have h2 : |x 2 ^ 3| ≤ 3375 := by
    rw [abs_pow]
    have : |x 2| ^ 2 ≤ 225 := by nlinarith [abs_nonneg (x 2)]
    nlinarith [abs_nonneg (x 2)]
  have h3 : |3 * x 2| ≤ 45 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; linarith
  linarith

/-- **5D 2/3-Handle Cancellation Cobordism Product Homeomorphism
(`birthDeath5D_cobordism_product_homeomorph`)**:
Flowing along the normalized gradient vector field of `birthDeath5D_cancelled` (built via
`SmoothFlow.CompactVectorField 5`) yields an explicit cobordism block `W_block` containing the
entire cancelling ball `Metric.closedBall 0 15` (hence both critical points `p₂, p₃`) inside
`{-4000 ≤ birthDeath5D 1 ≤ 4000}`, together with a product homeomorphism
`B × [-4000, 4000] ≃ₜ W_block` whose generating vector field agrees identically with the normalized
gradient vector field of `Outer.birthDeath5D 1` on `{x ∈ closedBall 0 32100 | 200 ≤ rPerpSq5 x}`! -/
theorem birthDeath5D_cobordism_product_homeomorph :
    let B : Set (Euc 5) :=
      {x | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧ Outer.birthDeath5D 1 x = -4000}
    ∃ (VF : CompactVectorField 5) (W_block : Set (Euc 5))
      (e : (B × Icc (-4000 : ℝ) 4000) ≃ₜ W_block),
      Metric.closedBall (0 : Euc 5) 15 ⊆ W_block ∧
      birthDeath5D_p2 ∈ W_block ∧
      birthDeath5D_p3 ∈ W_block ∧
      W_block ⊆ {x : Euc 5 | -4000 ≤ Outer.birthDeath5D 1 x ∧ Outer.birthDeath5D 1 x ≤ 4000} ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, (e (b, t)).1 = VF.globalFlow 0 (t.1 + 4000) b.1) ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, birthDeath5D_cancelled (e (b, t)).1 = t.1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, 200 ≤ rPerpSq5 x →
        VF.V 0 x = (1 / ‖gradBirthDeath5D 1 x‖ ^ 2) • gradBirthDeath5D 1 x) := by
  intro B
  have hcanc := birthDeath5D_cancellation_interpolation
  have hgrad_cd : ContDiff ℝ 1 gradBirthDeath5D_cancelled := by
    have hc : ∀ i : Fin 5, ContDiff ℝ 1 (fun x : Euc 5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).contDiff
    have hr : ContDiff ℝ 1 rPerpSq5 := rPerpSq5_contDiff.of_le (by exact_mod_cast le_top)
    have hphi : ContDiff ℝ 1 (fun x : Euc 5 => cancelPhi (rPerpSq5 x)) :=
      (cancelPhi_contDiff.of_le (by exact_mod_cast le_top)).comp hr
    have hphid : ContDiff ℝ 1 (fun x : Euc 5 => deriv cancelPhi (rPerpSq5 x)) := by
      have heq : deriv cancelPhi =
          fun s => unitBump (s / 200) / (200 * ∫ u in (0 : ℝ)..1, unitBump u) :=
        funext cancelPhi_deriv_eq
      rw [heq]
      exact (((unitBump_contDiff.comp (contDiff_id.div_const 200)).div_const _).of_le
        (by exact_mod_cast le_top)).comp hr
    have hdel : ContDiff ℝ 1 (fun x : Euc 5 => cancelDelta (x 2)) :=
      (cancelDelta_contDiff.of_le (by exact_mod_cast le_top)).comp (hc 2)
    have hδ : ContDiff ℝ 1 (fun x : Euc 5 => deriv cancelPhi (rPerpSq5 x) * cancelDelta (x 2)) :=
      hphid.mul hdel
    have hb1 : ContDiff ℝ 1 (fun x : Euc 5 => cancelBump1 (x 2)) :=
      (cancelBump1_contDiff.of_le (by exact_mod_cast le_top)).comp (hc 2)
    have hb2 : ContDiff ℝ 1 (fun x : Euc 5 => cancelBump2 (x 2)) :=
      (cancelBump2_contDiff.of_le (by exact_mod_cast le_top)).comp (hc 2)
    have hqy : ContDiff ℝ 1 (fun x : Euc 5 =>
        (3 * x 2 ^ 2 - 3) + (1 - cancelPhi (rPerpSq5 x)) *
          (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2))) :=
      ((contDiff_const.mul ((hc 2).pow 2)).sub contDiff_const).add
        ((contDiff_const.sub hphi).mul
          ((contDiff_const.mul hb1).sub (contDiff_const.mul hb2)))
    exact contDiff_mkEuc5
      ((contDiff_const.mul (contDiff_const.add hδ)).mul (hc 0))
      ((contDiff_const.mul (contDiff_const.add hδ)).mul (hc 1))
      hqy
      ((contDiff_const.mul (contDiff_const.sub hδ)).mul (hc 3))
      ((contDiff_const.mul (contDiff_const.sub hδ)).mul (hc 4))
  have hbound_f : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |Outer.birthDeath5D 1 x| < 4000 := by
    intro x hx
    obtain ⟨hp, hc⟩ := cubic_abs_bound_on_ball15 hx
    have hcub := abs_le.mp hc
    rw [abs_lt]
    unfold Outer.birthDeath5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hbound_G : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |birthDeath5D_cancelled x| < 4000 := by
    intro x hx
    obtain ⟨hp, hc⟩ := cubic_abs_bound_on_ball15 hx
    have hcub := abs_le.mp hc
    have hdel := abs_le.mp (cancelDelta_abs_le (x 2))
    have hphi := cancelPhi_bounds (rPerpSq5 x)
    have hmod : |(1 - cancelPhi (rPerpSq5 x)) * cancelDelta (x 2)| ≤ 24 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hphi.2])]
      have h1 : 1 - cancelPhi (rPerpSq5 x) ≤ 1 := by linarith [hphi.1]
      nlinarith [cancelDelta_abs_le (x 2), abs_nonneg (cancelDelta (x 2))]
    have hmod' := abs_le.mp hmod
    rw [abs_lt]
    unfold birthDeath5D_cancelled Outer.birthDeath5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  obtain ⟨VF, W_block, e, hball, hsub, he_eq, hG_eq, hV_eq⟩ :=
    cobordism_product_homeomorph_5d hgrad_cd hasFDerivAt_birthDeath5D_cancelled hcanc.2.2.2.2
      hcanc.2.1 hbound_G hbound_f
  have hp2_mem : birthDeath5D_p2 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p2‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p2]
    nlinarith [norm_nonneg birthDeath5D_p2]
  have hp3_mem : birthDeath5D_p3 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p3‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p3]
    nlinarith [norm_nonneg birthDeath5D_p3]
  refine ⟨VF, W_block, e, hball, hball hp2_mem, hball hp3_mem, hsub, he_eq, hG_eq, ?_⟩
  intro x hx hperp
  rw [hV_eq x hx, (hcanc.2.2.1 x hperp).2]

end BirthDeath5DCancellation

/-! ## Part 3: Explicit 5D 0/1-Handle and 4/5-Handle Cancellation Models -/

section BirthDeath01And45Cancellation

/-- Standard 5D 0/1-handle birth-death Morse family:
`birthDeath01_5D c x = x₀² + x₁² + (x₂³ - 3 c x₂) + x₃² + x₄²`.
For `c = 1`, it has exact critical points `p₀ = (0, 0, 1, 0, 0)` (index 0, value `-2`) and
`p₁ = (0, 0, -1, 0, 0)` (index 1, value `+2`). -/
def birthDeath01_5D (c : ℝ) (x : Euc 5) : ℝ :=
  (x 0 ^ 2 + x 1 ^ 2) + (x 2 ^ 3 - 3 * c * x 2) + (x 3 ^ 2 + x 4 ^ 2)

/-- Explicit gradient vector field of `birthDeath01_5D c`. -/
def gradBirthDeath01_5D (c : ℝ) (x : Euc 5) : Euc 5 :=
  mkEuc5 (2 * x 0) (2 * x 1) (3 * x 2 ^ 2 - 3 * c) (2 * x 3) (2 * x 4)

lemma hasFDerivAt_birthDeath01_5D (c : ℝ) (x : Euc 5) :
    HasFDerivAt (birthDeath01_5D c) (innerSL ℝ (gradBirthDeath01_5D c x)) x := by
  let proj : Fin 5 → (Euc 5 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc 5 => z i) (proj i) x :=
    fun i => (proj i).hasFDerivAt
  have h0 : HasFDerivAt (fun z : Euc 5 => z 0 ^ 2) ((2 * x 0) • proj 0) x := by
    simpa [pow_one] using (hproj 0).pow 2
  have h1 : HasFDerivAt (fun z : Euc 5 => z 1 ^ 2) ((2 * x 1) • proj 1) x := by
    simpa [pow_one] using (hproj 1).pow 2
  have h2a : HasFDerivAt (fun z : Euc 5 => z 2 ^ 3) ((3 * x 2 ^ 2) • proj 2) x := by
    simpa using (hproj 2).pow 3
  have h2b : HasFDerivAt (fun z : Euc 5 => (3 * c) * z 2) ((3 * c) • proj 2) x :=
    (hproj 2).const_mul (3 * c)
  have h3 : HasFDerivAt (fun z : Euc 5 => z 3 ^ 2) ((2 * x 3) • proj 3) x := by
    simpa [pow_one] using (hproj 3).pow 2
  have h4 : HasFDerivAt (fun z : Euc 5 => z 4 ^ 2) ((2 * x 4) • proj 4) x := by
    simpa [pow_one] using (hproj 4).pow 2
  have hcomb := ((h0.fun_add h1).fun_add (h2a.fun_sub h2b)).fun_add (h3.fun_add h4)
  unfold birthDeath01_5D
  convert hcomb using 1
  ext v
  simp only [innerSL_apply_apply, inner_euc5, gradBirthDeath01_5D, mkEuc5_zero, mkEuc5_one,
    mkEuc5_two, mkEuc5_three, mkEuc5_four, proj]
  change (2 * x 0) * v 0 + (2 * x 1) * v 1 + (3 * x 2 ^ 2 - 3 * c) * v 2 +
      (2 * x 3) * v 3 + (2 * x 4) * v 4 =
    ((2 * x 0) * v 0 + (2 * x 1) * v 1 + ((3 * x 2 ^ 2) * v 2 - (3 * c) * v 2)) +
      ((2 * x 3) * v 3 + (2 * x 4) * v 4)
  ring

theorem birthDeath01_5D_critical_iff (c : ℝ) (x : Euc 5) :
    fderiv ℝ (birthDeath01_5D c) x = 0 ↔
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 = c ∧ x 3 = 0 ∧ x 4 = 0 := by
  rw [(hasFDerivAt_birthDeath01_5D c x).fderiv]
  constructor
  · intro h0
    have he := congrArg (fun L => L (gradBirthDeath01_5D c x)) h0
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at he
    rw [norm_sq_euc5] at he
    simp only [gradBirthDeath01_5D, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three,
      mkEuc5_four] at he
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (2 * x 0), sq_nonneg (2 * x 1), sq_nonneg (3 * x 2 ^ 2 - 3 * c),
        sq_nonneg (2 * x 3), sq_nonneg (2 * x 4)]
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext v
    simp only [innerSL_apply_apply, inner_euc5, gradBirthDeath01_5D, mkEuc5_zero, mkEuc5_one,
      mkEuc5_two, mkEuc5_three, mkEuc5_four, zero_apply]
    rw [h0, h1, h2, h3, h4]; ring

lemma hasFDerivAt_gradBirthDeath01_5D (c : ℝ) (x : Euc 5) :
    HasFDerivAt (gradBirthDeath01_5D c) (diagCLM5 2 2 (6 * x 2) 2 2) x := by
  let proj : Fin 5 → (Euc 5 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc 5 => z i) (proj i) x :=
    fun i => (proj i).hasFDerivAt
  have h0 : HasFDerivAt (fun z : Euc 5 => 2 * z 0) ((2 : ℝ) • proj 0) x := (hproj 0).const_mul 2
  have h1 : HasFDerivAt (fun z : Euc 5 => 2 * z 1) ((2 : ℝ) • proj 1) x := (hproj 1).const_mul 2
  have h2 : HasFDerivAt (fun z : Euc 5 => 3 * z 2 ^ 2 - 3 * c) ((6 * x 2) • proj 2) x := by
    have ha : HasFDerivAt (fun z : Euc 5 => z 2 ^ 2) ((2 * x 2) • proj 2) x := by
      simpa [pow_one] using (hproj 2).pow 2
    have hb := (ha.const_mul 3).sub_const (3 * c)
    convert hb using 1
    ext v; change (6 * x 2) * v 2 = 3 * ((2 * x 2) * v 2); ring
  have h3 : HasFDerivAt (fun z : Euc 5 => 2 * z 3) ((2 : ℝ) • proj 3) x := (hproj 3).const_mul 2
  have h4 : HasFDerivAt (fun z : Euc 5 => 2 * z 4) ((2 : ℝ) • proj 4) x := (hproj 4).const_mul 2
  have hpi : HasFDerivAt
      (fun z : Euc 5 => ![2 * z 0, 2 * z 1, 3 * z 2 ^ 2 - 3 * c, 2 * z 3, 2 * z 4])
      (ContinuousLinearMap.pi
        ![(2 : ℝ) • proj 0, (2 : ℝ) • proj 1, (6 * x 2) • proj 2,
          (2 : ℝ) • proj 3, (2 : ℝ) • proj 4]) x := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
  have hcomp := (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hpi
  have hfun : gradBirthDeath01_5D c =
      (EuclideanSpace.equiv (Fin 5) ℝ).symm.toContinuousLinearMap ∘
        (fun z : Euc 5 => ![2 * z 0, 2 * z 1, 3 * z 2 ^ 2 - 3 * c, 2 * z 3, 2 * z 4]) := rfl
  rw [hfun]
  convert hcomp using 1
  ext v i; fin_cases i <;> rfl

/-- **Exact Morse index-0 Hessian at `p₀ = (0, 0, 1, 0, 0)`**:
diagonal `(+2, +2, +6, +2, +2)`, determinant `+96 ≠ 0`, strictly positive definite on all of `ℝ⁵`. -/
theorem birthDeath01_5D_hessian_p0 :
    fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p2 = diagCLM5 2 2 6 2 2 ∧
    LinearMap.det (fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p2).toLinearMap = 96 ∧
    (∀ v : Euc 5, v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p2 v) v) := by
  have hfd : fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p2 = diagCLM5 2 2 6 2 2 := by
    simpa [birthDeath5D_p2] using (hasFDerivAt_gradBirthDeath01_5D 1 birthDeath5D_p2).fderiv
  refine ⟨hfd, by rw [hfd, det_diagCLM5]; norm_num, ?_⟩
  intro v hne
  rw [hfd, diagCLM5_apply, inner_euc5]
  simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four]
  have hpos : 0 < ‖v‖ ^ 2 := by
    have : 0 < ‖v‖ := norm_pos_iff.mpr hne; positivity
  rw [norm_sq_euc5] at hpos
  nlinarith [sq_nonneg (v 2)]

/-- **Exact Morse index-1 Hessian at `p₁ = (0, 0, -1, 0, 0)`**:
diagonal `(+2, +2, -6, +2, +2)`, determinant `-96 ≠ 0`, negative definite on the 1D `x₂`-axis
and positive definite on the complementary 4D hyperplane `{v 2 = 0}`. -/
theorem birthDeath01_5D_hessian_p1 :
    fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p3 = diagCLM5 2 2 (-6) 2 2 ∧
    LinearMap.det (fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p3).toLinearMap = -96 ∧
    (∀ v : Euc 5, v 0 = 0 → v 1 = 0 → v 3 = 0 → v 4 = 0 → v ≠ 0 →
      inner ℝ (fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p3 v) v < 0) ∧
    (∀ v : Euc 5, v 2 = 0 → v ≠ 0 →
      0 < inner ℝ (fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p3 v) v) := by
  have hfd : fderiv ℝ (gradBirthDeath01_5D 1) birthDeath5D_p3 = diagCLM5 2 2 (-6) 2 2 := by
    simpa [birthDeath5D_p3] using (hasFDerivAt_gradBirthDeath01_5D 1 birthDeath5D_p3).fderiv
  refine ⟨hfd, by rw [hfd, det_diagCLM5]; norm_num, ?_, ?_⟩
  · intro v h0 h1 h3 h4 hne
    rw [hfd, diagCLM5_apply, inner_euc5]
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, h0, h1, h3, h4,
      mul_zero, zero_add, add_zero]
    have hv2 : v 2 ≠ 0 := fun h2 => hne (euc5_ext h0 h1 h2 h3 h4)
    nlinarith [sq_pos_of_ne_zero hv2]
  · intro v h2 hne
    rw [hfd, diagCLM5_apply, inner_euc5]
    simp only [mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three, mkEuc5_four, h2,
      mul_zero, add_zero]
    have hpos : 0 < ‖v‖ ^ 2 := by
      have : 0 < ‖v‖ := norm_pos_iff.mpr hne; positivity
    rw [norm_sq_euc5, h2, zero_pow (by norm_num)] at hpos
    linarith

/-- Explicit smooth compactly supported cancellation modification of `birthDeath01_5D 1`. -/
def birthDeath01_5D_cancelled (x : Euc 5) : ℝ :=
  birthDeath01_5D 1 x + (1 - cancelPhi (rPerpSq5 x)) * cancelDelta (x 2)

/-- Explicit gradient vector field of `birthDeath01_5D_cancelled`. -/
def gradBirthDeath01_5D_cancelled (x : Euc 5) : Euc 5 :=
  let δ := deriv cancelPhi (rPerpSq5 x) * cancelDelta (x 2)
  let qy := (3 * x 2 ^ 2 - 3) +
    (1 - cancelPhi (rPerpSq5 x)) * (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2))
  mkEuc5 (2 * (1 - δ) * x 0) (2 * (1 - δ) * x 1) qy (2 * (1 - δ) * x 3) (2 * (1 - δ) * x 4)

lemma hasFDerivAt_birthDeath01_5D_cancelled (x : Euc 5) :
    HasFDerivAt birthDeath01_5D_cancelled (innerSL ℝ (gradBirthDeath01_5D_cancelled x)) x := by
  let proj : Fin 5 → (Euc 5 →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : Euc 5 => z i) (proj i) x :=
    fun i => (proj i).hasFDerivAt
  have hr : HasFDerivAt rPerpSq5
      ((2 * x 0) • proj 0 + (2 * x 1) • proj 1 + (2 * x 3) • proj 3 + (2 * x 4) • proj 4) x := by
    have h0 : HasFDerivAt (fun z : Euc 5 => z 0 ^ 2) ((2 * x 0) • proj 0) x := by
      simpa [pow_one] using (hproj 0).pow 2
    have h1 : HasFDerivAt (fun z : Euc 5 => z 1 ^ 2) ((2 * x 1) • proj 1) x := by
      simpa [pow_one] using (hproj 1).pow 2
    have h3 : HasFDerivAt (fun z : Euc 5 => z 3 ^ 2) ((2 * x 3) • proj 3) x := by
      simpa [pow_one] using (hproj 3).pow 2
    have h4 : HasFDerivAt (fun z : Euc 5 => z 4 ^ 2) ((2 * x 4) • proj 4) x := by
      simpa [pow_one] using (hproj 4).pow 2
    exact ((h0.fun_add h1).fun_add h3).fun_add h4
  have hphi : HasFDerivAt (fun z : Euc 5 => 1 - cancelPhi (rPerpSq5 z))
      (-(deriv cancelPhi (rPerpSq5 x) •
        ((2 * x 0) • proj 0 + (2 * x 1) • proj 1 + (2 * x 3) • proj 3 + (2 * x 4) • proj 4))) x := by
    have hd : HasDerivAt cancelPhi (deriv cancelPhi (rPerpSq5 x)) (rPerpSq5 x) := by
      rw [cancelPhi_deriv_eq]; exact cancelPhi_hasDerivAt _
    simpa [Function.comp_def] using (hd.comp_hasFDerivAt x hr).const_sub 1
  have hdel : HasFDerivAt (fun z : Euc 5 => cancelDelta (z 2))
      ((4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)) • proj 2) x := by
    simpa [Function.comp_def] using (cancelDelta_hasDerivAt (x 2)).comp_hasFDerivAt x (hproj 2)
  have hsum := (hasFDerivAt_birthDeath01_5D 1 x).fun_add (hphi.fun_mul hdel)
  unfold birthDeath01_5D_cancelled
  convert hsum using 1
  ext v
  simp [inner_euc5, gradBirthDeath01_5D_cancelled, gradBirthDeath01_5D, proj]
  ring

/-- **5D 0/1-Handle Cancellation Theorem (`birthDeath01_5D_cancellation_interpolation`)**:
`birthDeath01_5D_cancelled` is `C^∞`, agrees identically with `birthDeath01_5D 1` outside
`Metric.closedBall 0 15` (and on `200 ≤ rPerpSq5 x`), has **ZERO critical points anywhere in `ℝ⁵`**,
and satisfies `1 / 2 ≤ ‖gradBirthDeath01_5D_cancelled x‖` everywhere. -/
theorem birthDeath01_5D_cancellation_interpolation :
    ContDiff ℝ ∞ birthDeath01_5D_cancelled ∧
    (∀ x : Euc 5, x ∉ Metric.closedBall (0 : Euc 5) 15 →
      birthDeath01_5D_cancelled x = birthDeath01_5D 1 x) ∧
    (∀ x : Euc 5, 200 ≤ rPerpSq5 x →
      birthDeath01_5D_cancelled x = birthDeath01_5D 1 x ∧
      gradBirthDeath01_5D_cancelled x = gradBirthDeath01_5D 1 x) ∧
    (∀ x : Euc 5, fderiv ℝ birthDeath01_5D_cancelled x ≠ 0) ∧
    (∀ x : Euc 5, (1 / 2 : ℝ) ≤ ‖gradBirthDeath01_5D_cancelled x‖) := by
  have hcd : ContDiff ℝ ∞ birthDeath01_5D_cancelled := by
    have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun x : Euc 5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).contDiff
    have hbd : ContDiff ℝ ∞ (birthDeath01_5D 1) :=
      ((((hc 0).pow 2).add ((hc 1).pow 2)).add
        (((hc 2).pow 3).sub (contDiff_const.mul (hc 2)))).add
        (((hc 3).pow 2).add ((hc 4).pow 2))
    exact hbd.add ((contDiff_const.sub (cancelPhi_contDiff.comp rPerpSq5_contDiff)).mul
      (cancelDelta_contDiff.comp (hc 2)))
  have hball : ∀ x : Euc 5, x ∉ Metric.closedBall (0 : Euc 5) 15 →
      birthDeath01_5D_cancelled x = birthDeath01_5D 1 x := by
    intro x hx
    unfold birthDeath01_5D_cancelled
    by_cases hy : 3 ≤ |x 2|
    · rw [cancelDelta_zero_of_three_le_abs hy, mul_zero, add_zero]
    · push Not at hy
      have hgt : (15 : ℝ) < ‖x‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hsq : (225 : ℝ) < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hx2 : x 2 ^ 2 < 9 := by rw [← sq_abs (x 2)]; nlinarith [abs_nonneg (x 2)]
      have hr : 200 ≤ rPerpSq5 x := by have hnorm := norm_sq_euc5 x; unfold rPerpSq5; linarith
      rw [cancelPhi_one_of_ge hr, sub_self, zero_mul, add_zero]
  have hperp : ∀ x : Euc 5, 200 ≤ rPerpSq5 x →
      birthDeath01_5D_cancelled x = birthDeath01_5D 1 x ∧
      gradBirthDeath01_5D_cancelled x = gradBirthDeath01_5D 1 x := by
    intro x hr
    have hphi1 : cancelPhi (rPerpSq5 x) = 1 := cancelPhi_one_of_ge hr
    have hphid : deriv cancelPhi (rPerpSq5 x) = 0 := by
      rw [cancelPhi_deriv_eq, unitBump_zero_of_one_le (by linarith), zero_div]
    refine ⟨by unfold birthDeath01_5D_cancelled; rw [hphi1, sub_self, zero_mul, add_zero], ?_⟩
    apply euc5_ext <;> simp [gradBirthDeath01_5D_cancelled, gradBirthDeath01_5D, hphi1, hphid]
  have hlower : ∀ x : Euc 5, (1 / 2 : ℝ) ≤ ‖gradBirthDeath01_5D_cancelled x‖ := by
    intro x
    set δ := deriv cancelPhi (rPerpSq5 x) * cancelDelta (x 2)
    have hδ_abs : |δ| ≤ 4 / 25 := by
      rw [abs_mul, abs_of_nonneg (cancelPhi_deriv_bounds (rPerpSq5 x)).1]
      have h1 := (cancelPhi_deriv_bounds (rPerpSq5 x)).2
      have h2 := cancelDelta_abs_le (x 2)
      have h2' := abs_nonneg (cancelDelta (x 2))
      nlinarith
    have hδ_hi : δ ≤ 4 / 25 := (abs_le.mp hδ_abs).2
    have hsq_ge : (1 / 4 : ℝ) ≤ ‖gradBirthDeath01_5D_cancelled x‖ ^ 2 := by
      rw [norm_sq_euc5]
      simp only [gradBirthDeath01_5D_cancelled, mkEuc5_zero, mkEuc5_one, mkEuc5_two, mkEuc5_three,
        mkEuc5_four]
      have hsq2 : (1 : ℝ) ≤ (2 * (1 - δ)) ^ 2 := by nlinarith
      have h0 : x 0 ^ 2 ≤ (2 * (1 - δ) * x 0) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (x 0)]
      have h1 : x 1 ^ 2 ≤ (2 * (1 - δ) * x 1) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (x 1)]
      have h3 : x 3 ^ 2 ≤ (2 * (1 - δ) * x 3) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (x 3)]
      have h4 : x 4 ^ 2 ≤ (2 * (1 - δ) * x 4) ^ 2 := by
        rw [mul_pow]; nlinarith [sq_nonneg (x 4)]
      by_cases hr : 1 / 2 ≤ rPerpSq5 x
      · unfold rPerpSq5 at hr
        nlinarith [sq_nonneg ((3 * x 2 ^ 2 - 3) + (1 - cancelPhi (rPerpSq5 x)) *
          (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)))]
      · push Not at hr
        have hphi_le : cancelPhi (rPerpSq5 x) ≤ 1 / 300 := cancelPhi_le_of_le_half hr.le
        have hphi_nn : 0 ≤ cancelPhi (rPerpSq5 x) := (cancelPhi_bounds _).1
        have hQ : 1 ≤ (3 * x 2 ^ 2 - 3) + (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)) :=
          cancelQ_ge_one (x 2)
        have hcub : (-3 : ℝ) ≤ 3 * x 2 ^ 2 - 3 := by nlinarith [sq_nonneg (x 2)]
        have hconv : (3 * x 2 ^ 2 - 3) + (1 - cancelPhi (rPerpSq5 x)) *
            (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)) =
            (1 - cancelPhi (rPerpSq5 x)) *
              ((3 * x 2 ^ 2 - 3) + (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2))) +
            cancelPhi (rPerpSq5 x) * (3 * x 2 ^ 2 - 3) := by ring
        have hqy : (1 / 2 : ℝ) ≤ (3 * x 2 ^ 2 - 3) + (1 - cancelPhi (rPerpSq5 x)) *
            (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2)) := by
          rw [hconv]; nlinarith
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
    nlinarith [norm_nonneg (gradBirthDeath01_5D_cancelled x)]
  have hnocrit : ∀ x : Euc 5, fderiv ℝ birthDeath01_5D_cancelled x ≠ 0 := by
    intro x h0
    rw [(hasFDerivAt_birthDeath01_5D_cancelled x).fderiv] at h0
    have hev := congrArg (fun L => L (gradBirthDeath01_5D_cancelled x)) h0
    simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, zero_apply] at hev
    nlinarith [hlower x]
  exact ⟨hcd, hball, hperp, hnocrit, hlower⟩

private lemma gradBirthDeath01_5D_cancelled_contDiff :
    ContDiff ℝ 1 gradBirthDeath01_5D_cancelled := by
  have hc : ∀ i : Fin 5, ContDiff ℝ 1 (fun x : Euc 5 => x i) := fun i =>
    (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).contDiff
  have hr : ContDiff ℝ 1 rPerpSq5 := rPerpSq5_contDiff.of_le (by exact_mod_cast le_top)
  have hphi : ContDiff ℝ 1 (fun x : Euc 5 => cancelPhi (rPerpSq5 x)) :=
    (cancelPhi_contDiff.of_le (by exact_mod_cast le_top)).comp hr
  have hphid : ContDiff ℝ 1 (fun x : Euc 5 => deriv cancelPhi (rPerpSq5 x)) := by
    have heq : deriv cancelPhi =
        fun s => unitBump (s / 200) / (200 * ∫ u in (0 : ℝ)..1, unitBump u) :=
      funext cancelPhi_deriv_eq
    rw [heq]
    exact (((unitBump_contDiff.comp (contDiff_id.div_const 200)).div_const _).of_le
      (by exact_mod_cast le_top)).comp hr
  have hdel : ContDiff ℝ 1 (fun x : Euc 5 => cancelDelta (x 2)) :=
    (cancelDelta_contDiff.of_le (by exact_mod_cast le_top)).comp (hc 2)
  have hδ : ContDiff ℝ 1 (fun x : Euc 5 => deriv cancelPhi (rPerpSq5 x) * cancelDelta (x 2)) :=
    hphid.mul hdel
  have hb1 : ContDiff ℝ 1 (fun x : Euc 5 => cancelBump1 (x 2)) :=
    (cancelBump1_contDiff.of_le (by exact_mod_cast le_top)).comp (hc 2)
  have hb2 : ContDiff ℝ 1 (fun x : Euc 5 => cancelBump2 (x 2)) :=
    (cancelBump2_contDiff.of_le (by exact_mod_cast le_top)).comp (hc 2)
  have hqy : ContDiff ℝ 1 (fun x : Euc 5 =>
      (3 * x 2 ^ 2 - 3) + (1 - cancelPhi (rPerpSq5 x)) *
        (4 * cancelBump1 (x 2) - cancelAlpha * cancelBump2 (x 2))) :=
    ((contDiff_const.mul ((hc 2).pow 2)).sub contDiff_const).add
      ((contDiff_const.sub hphi).mul
        ((contDiff_const.mul hb1).sub (contDiff_const.mul hb2)))
  exact contDiff_mkEuc5
    ((contDiff_const.mul (contDiff_const.sub hδ)).mul (hc 0))
    ((contDiff_const.mul (contDiff_const.sub hδ)).mul (hc 1))
    hqy
    ((contDiff_const.mul (contDiff_const.sub hδ)).mul (hc 3))
    ((contDiff_const.mul (contDiff_const.sub hδ)).mul (hc 4))

/-- **5D 0/1-Handle Cancellation Cobordism Product Homeomorphism**:
Flowing along the normalized gradient of `birthDeath01_5D_cancelled` yields a product
homeomorphism `B₀₁ × [-4000, 4000] ≃ₜ W₀₁_block` containing `Metric.closedBall 0 15` (hence both
critical points `p₀, p₁`) and agreeing with the `birthDeath01_5D 1` gradient field on
`{x ∈ closedBall 0 32100 | 200 ≤ rPerpSq5 x}`. -/
theorem birthDeath01_5D_cobordism_product_homeomorph :
    let B : Set (Euc 5) :=
      {x | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧ birthDeath01_5D 1 x = -4000}
    ∃ (VF : CompactVectorField 5) (W_block : Set (Euc 5))
      (e : (B × Icc (-4000 : ℝ) 4000) ≃ₜ W_block),
      Metric.closedBall (0 : Euc 5) 15 ⊆ W_block ∧
      birthDeath5D_p2 ∈ W_block ∧
      birthDeath5D_p3 ∈ W_block ∧
      W_block ⊆ {x : Euc 5 | -4000 ≤ birthDeath01_5D 1 x ∧ birthDeath01_5D 1 x ≤ 4000} ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, (e (b, t)).1 = VF.globalFlow 0 (t.1 + 4000) b.1) ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, birthDeath01_5D_cancelled (e (b, t)).1 = t.1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, 200 ≤ rPerpSq5 x →
        VF.V 0 x = (1 / ‖gradBirthDeath01_5D 1 x‖ ^ 2) • gradBirthDeath01_5D 1 x) := by
  intro B
  have hcanc := birthDeath01_5D_cancellation_interpolation
  have hbound_f : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |birthDeath01_5D 1 x| < 4000 := by
    intro x hx
    obtain ⟨hp, hc⟩ := cubic_abs_bound_on_ball15 hx
    have hcub := abs_le.mp hc
    rw [abs_lt]
    unfold birthDeath01_5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hbound_G : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |birthDeath01_5D_cancelled x| < 4000 := by
    intro x hx
    obtain ⟨hp, hc⟩ := cubic_abs_bound_on_ball15 hx
    have hcub := abs_le.mp hc
    have hphi := cancelPhi_bounds (rPerpSq5 x)
    have hmod : |(1 - cancelPhi (rPerpSq5 x)) * cancelDelta (x 2)| ≤ 24 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hphi.2])]
      have h1 : 1 - cancelPhi (rPerpSq5 x) ≤ 1 := by linarith [hphi.1]
      nlinarith [cancelDelta_abs_le (x 2), abs_nonneg (cancelDelta (x 2))]
    have hmod' := abs_le.mp hmod
    rw [abs_lt]
    unfold birthDeath01_5D_cancelled birthDeath01_5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  obtain ⟨VF, W_block, e, hball, hsub, he_eq, hG_eq, hV_eq⟩ :=
    cobordism_product_homeomorph_5d gradBirthDeath01_5D_cancelled_contDiff
      hasFDerivAt_birthDeath01_5D_cancelled hcanc.2.2.2.2 hcanc.2.1 hbound_G hbound_f
  have hp0_mem : birthDeath5D_p2 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p2‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p2]
    nlinarith [norm_nonneg birthDeath5D_p2]
  have hp1_mem : birthDeath5D_p3 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p3‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p3]
    nlinarith [norm_nonneg birthDeath5D_p3]
  refine ⟨VF, W_block, e, hball, hball hp0_mem, hball hp1_mem, hsub, he_eq, hG_eq, ?_⟩
  intro x hx hperp
  rw [hV_eq x hx, (hcanc.2.2.1 x hperp).2]

/-! ### Dual 5D 4/5-Handle Cancellation Model (`birthDeath45_5D = -birthDeath01_5D`) -/

/-- Dual 5D 4/5-handle birth-death Morse family `birthDeath45_5D c x = -birthDeath01_5D c x`.
For `c = 1`, it has exact critical points `p₄ = (0, 0, -1, 0, 0)` (index 4, value `-2`) and
`p₅ = (0, 0, 1, 0, 0)` (index 5, value `+2`). -/
def birthDeath45_5D (c : ℝ) (x : Euc 5) : ℝ :=
  -(birthDeath01_5D c x)

/-- Explicit smooth compactly supported cancellation modification of `birthDeath45_5D 1`. -/
def birthDeath45_5D_cancelled (x : Euc 5) : ℝ :=
  -(birthDeath01_5D_cancelled x)

theorem birthDeath45_5D_critical_iff (c : ℝ) (x : Euc 5) :
    fderiv ℝ (birthDeath45_5D c) x = 0 ↔
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 ^ 2 = c ∧ x 3 = 0 ∧ x 4 = 0 := by
  have hfd : fderiv ℝ (birthDeath45_5D c) x = -(fderiv ℝ (birthDeath01_5D c) x) := by
    have h := (hasFDerivAt_birthDeath01_5D c x).fun_neg
    unfold birthDeath45_5D
    rw [h.fderiv, (hasFDerivAt_birthDeath01_5D c x).fderiv]
  rw [hfd, neg_eq_zero]
  exact birthDeath01_5D_critical_iff c x

/-- **Exact Morse index-4 and index-5 Hessian classification for `birthDeath45_5D 1`**:
at `p₄ = (0, 0, -1, 0, 0)`, Hessian diagonal is `(-2, -2, +6, -2, -2)` (index 4);
at `p₅ = (0, 0, 1, 0, 0)`, Hessian diagonal is `(-2, -2, -6, -2, -2)` (index 5). -/
theorem birthDeath45_5D_hessian_p4_p5 :
    fderiv ℝ (fun x => -(gradBirthDeath01_5D 1 x)) birthDeath5D_p3 = diagCLM5 (-2) (-2) 6 (-2) (-2) ∧
    LinearMap.det (fderiv ℝ (fun x => -(gradBirthDeath01_5D 1 x)) birthDeath5D_p3).toLinearMap = 96 ∧
    fderiv ℝ (fun x => -(gradBirthDeath01_5D 1 x)) birthDeath5D_p2 = diagCLM5 (-2) (-2) (-6) (-2) (-2) ∧
    LinearMap.det (fderiv ℝ (fun x => -(gradBirthDeath01_5D 1 x)) birthDeath5D_p2).toLinearMap = -96 := by
  have hneg : ∀ x : Euc 5,
      fderiv ℝ (fun z => -(gradBirthDeath01_5D 1 z)) x = -(diagCLM5 2 2 (6 * x 2) 2 2) := fun x =>
    (hasFDerivAt_gradBirthDeath01_5D 1 x).fun_neg.fderiv
  have hp4 : fderiv ℝ (fun x => -(gradBirthDeath01_5D 1 x)) birthDeath5D_p3 =
      diagCLM5 (-2) (-2) 6 (-2) (-2) := by
    rw [hneg]
    ext v i
    change -(diagCLM5 2 2 (6 * birthDeath5D_p3 2) 2 2 v) i = _
    fin_cases i <;> simp [birthDeath5D_p3]
  have hp5 : fderiv ℝ (fun x => -(gradBirthDeath01_5D 1 x)) birthDeath5D_p2 =
      diagCLM5 (-2) (-2) (-6) (-2) (-2) := by
    rw [hneg]
    ext v i
    change -(diagCLM5 2 2 (6 * birthDeath5D_p2 2) 2 2 v) i = _
    fin_cases i <;> simp [birthDeath5D_p2]
  refine ⟨hp4, by rw [hp4, det_diagCLM5]; norm_num, hp5, by rw [hp5, det_diagCLM5]; norm_num⟩

/-- **5D 4/5-Handle Cancellation Theorem (`birthDeath45_5D_cancellation_interpolation`)**:
By negation of `birthDeath01_5D_cancelled`, `birthDeath45_5D_cancelled` is `C^∞`, agrees identically
with `birthDeath45_5D 1` outside `Metric.closedBall 0 15` (and on `200 ≤ rPerpSq5 x`), and has
**ZERO critical points anywhere in `ℝ⁵`**. -/
theorem birthDeath45_5D_cancellation_interpolation :
    ContDiff ℝ ∞ birthDeath45_5D_cancelled ∧
    (∀ x : Euc 5, x ∉ Metric.closedBall (0 : Euc 5) 15 →
      birthDeath45_5D_cancelled x = birthDeath45_5D 1 x) ∧
    (∀ x : Euc 5, 200 ≤ rPerpSq5 x →
      birthDeath45_5D_cancelled x = birthDeath45_5D 1 x) ∧
    (∀ x : Euc 5, fderiv ℝ birthDeath45_5D_cancelled x ≠ 0) := by
  have hcanc := birthDeath01_5D_cancellation_interpolation
  refine ⟨hcanc.1.neg,
    fun x hx => by unfold birthDeath45_5D_cancelled birthDeath45_5D; rw [hcanc.2.1 x hx],
    fun x hx => by unfold birthDeath45_5D_cancelled birthDeath45_5D; rw [(hcanc.2.2.1 x hx).1],
    fun x h0 => ?_⟩
  have hfd : fderiv ℝ birthDeath45_5D_cancelled x = -(fderiv ℝ birthDeath01_5D_cancelled x) := by
    have h := (hasFDerivAt_birthDeath01_5D_cancelled x).fun_neg
    unfold birthDeath45_5D_cancelled
    rw [h.fderiv, (hasFDerivAt_birthDeath01_5D_cancelled x).fderiv]
  rw [hfd, neg_eq_zero] at h0
  exact hcanc.2.2.2.1 x h0

/-- **5D 4/5-Handle Cancellation Cobordism Product Homeomorphism**:
Flowing along the normalized gradient of `birthDeath45_5D_cancelled` yields a product
homeomorphism `B₄₅ × [-4000, 4000] ≃ₜ W₄₅_block` containing `Metric.closedBall 0 15` (hence both
critical points `p₄, p₅`) and agreeing with the `birthDeath45_5D 1` gradient field on
`{x ∈ closedBall 0 32100 | 200 ≤ rPerpSq5 x}`. -/
theorem birthDeath45_5D_cobordism_product_homeomorph :
    let B : Set (Euc 5) :=
      {x | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧ birthDeath45_5D 1 x = -4000}
    ∃ (VF : CompactVectorField 5) (W_block : Set (Euc 5))
      (e : (B × Icc (-4000 : ℝ) 4000) ≃ₜ W_block),
      Metric.closedBall (0 : Euc 5) 15 ⊆ W_block ∧
      birthDeath5D_p3 ∈ W_block ∧
      birthDeath5D_p2 ∈ W_block ∧
      W_block ⊆ {x : Euc 5 | -4000 ≤ birthDeath45_5D 1 x ∧ birthDeath45_5D 1 x ≤ 4000} ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, (e (b, t)).1 = VF.globalFlow 0 (t.1 + 4000) b.1) ∧
      (∀ b : B, ∀ t : Icc (-4000 : ℝ) 4000, birthDeath45_5D_cancelled (e (b, t)).1 = t.1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 5) 32100, 200 ≤ rPerpSq5 x →
        VF.V 0 x = (1 / ‖-(gradBirthDeath01_5D 1 x)‖ ^ 2) • -(gradBirthDeath01_5D 1 x)) := by
  intro B
  have hcanc := birthDeath01_5D_cancellation_interpolation
  have hG_fderiv : ∀ x, HasFDerivAt birthDeath45_5D_cancelled
      (innerSL ℝ (-(gradBirthDeath01_5D_cancelled x))) x := fun x => by
    have h := (hasFDerivAt_birthDeath01_5D_cancelled x).fun_neg
    unfold birthDeath45_5D_cancelled
    convert h using 1
    ext v; simp
  have hlower : ∀ x : Euc 5, (1 / 2 : ℝ) ≤ ‖-(gradBirthDeath01_5D_cancelled x)‖ := fun x => by
    rw [norm_neg]; exact hcanc.2.2.2.2 x
  have hbound_f : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |birthDeath45_5D 1 x| < 4000 := by
    intro x hx
    unfold birthDeath45_5D
    rw [abs_neg]
    obtain ⟨hp, hc⟩ := cubic_abs_bound_on_ball15 hx
    have hcub := abs_le.mp hc
    rw [abs_lt]
    unfold birthDeath01_5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  have hbound_G : ∀ x ∈ Metric.closedBall (0 : Euc 5) 15, |birthDeath45_5D_cancelled x| < 4000 := by
    intro x hx
    unfold birthDeath45_5D_cancelled
    rw [abs_neg]
    obtain ⟨hp, hc⟩ := cubic_abs_bound_on_ball15 hx
    have hcub := abs_le.mp hc
    have hphi := cancelPhi_bounds (rPerpSq5 x)
    have hmod : |(1 - cancelPhi (rPerpSq5 x)) * cancelDelta (x 2)| ≤ 24 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hphi.2])]
      have h1 : 1 - cancelPhi (rPerpSq5 x) ≤ 1 := by linarith [hphi.1]
      nlinarith [cancelDelta_abs_le (x 2), abs_nonneg (cancelDelta (x 2))]
    have hmod' := abs_le.mp hmod
    rw [abs_lt]
    unfold birthDeath01_5D_cancelled birthDeath01_5D
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4)]
  obtain ⟨VF, W_block, e, hball, hsub, he_eq, hG_eq, hV_eq⟩ :=
    cobordism_product_homeomorph_5d gradBirthDeath01_5D_cancelled_contDiff.neg
      hG_fderiv hlower
      (fun x hx => by unfold birthDeath45_5D_cancelled birthDeath45_5D; rw [hcanc.2.1 x hx])
      hbound_G hbound_f
  have hp4_mem : birthDeath5D_p3 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p3‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p3]
    nlinarith [norm_nonneg birthDeath5D_p3]
  have hp5_mem : birthDeath5D_p2 ∈ Metric.closedBall (0 : Euc 5) 15 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖birthDeath5D_p2‖ ^ 2 = 1 := by rw [norm_sq_euc5]; simp [birthDeath5D_p2]
    nlinarith [norm_nonneg birthDeath5D_p2]
  refine ⟨VF, W_block, e, hball, hball hp4_mem, hball hp5_mem, hsub, he_eq, hG_eq, ?_⟩
  intro x hx hperp
  rw [hV_eq x hx, (hcanc.2.2.1 x hperp).2]

end BirthDeath01And45Cancellation

end Poincare4DModern.DiffTop
