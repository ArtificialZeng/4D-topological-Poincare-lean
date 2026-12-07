import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeCounterCriterion5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D
import Poincare4DModern.Outer.BKKPR20_Step1_A1_WallTrappedSameLevel5D

/-!
# W2-A1 — Concrete Fixed-Wall Chamber Countermodel, Unconditional Refutation of
`W2WallTrappedOneFourTrade5D`, and Non-Vacuity of `W2PreparedLeveledTrade5D`

Per LEAD Decisions 14a, 16, and 17 and S1B's 14:19Z/14:22Z/14:33Z handoff, this module formalizes
the explicit smooth Euclidean radial countermodel on `CappedCylinder (Set.univ : Set Euc4)`:

- `fwR x = √(‖x‖² + 1/100)` (`= a2Euc4Rsm`), `fwU x = 64 (fwR x - 1)`,
- `fwB u = ST(2(u+1)) * ST(2(1-u)) * (1 - (9/10) ST(16(u - 1/16)) ST(24(1/6 - u)))`,
- `fwPsi x = ST(x₀ / fwR x + 1/2)`,
- `fwA t = 1/2 + (3/2) ST(2t - 1/2)`,
- `fwRad (x, t) = fwR x - fwA t * fwB (fwU x) * fwPsi x / 64`,

with Sard-selected regular cuts `c k ∈ (k + 1 - 1/6400, k + 1 + 1/6400)`.

Main exports (zero `sorry`, zero `instance`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `exists_fw_countermodel_source_A1`: concrete prepared `WallTrappedSelfIndexedStructure` on
   `CappedCylinder (Set.univ : Set Euc4)` with two clopen bottom colors merged inside
   `slabWindow S 0 0`.
2. `not_w2WallTrappedOneFourTrade5D_A1 : ¬ W2WallTrappedOneFourTrade5D`: unconditional compiled
   refutation of the fixed-wall trade statement via `w2_not_wallTrappedOneFourTrade_of_euc4_model`.
3. `w2PreparedLeveledTrade5D_input_nonvacuous_A1`: Decision 8/9/17 non-vacuity witness of the
   input type of `W2PreparedLeveledTrade5D` carrying an actual index-1 critical point at level `1`
   (so the witness is genuinely non-pure-2/3).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-! ## Section 1: Explicit Smooth Radial Model Functions -/

section FixedWallFormula

/-- Smooth positive radial base `R(x) = √(‖x‖² + 1 / 100)` on `Euc4`. -/
def fwR (x : Euc4) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + 1 / 100)

/-- Rescaled shell coordinate `u(x) = 64 (R(x) - 1)`. -/
def fwU (x : Euc4) : ℝ :=
  64 * (fwR x - 1)

/-- Smooth radial valley bump `b(u)` supported in `(-1, 1)` with dip `b(1/8) = 1/10`. -/
def fwB (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * (u + 1)) *
    Real.smoothTransition (2 * (1 - u)) *
    (1 - (9 / 10 : ℝ) * Real.smoothTransition (16 * (u - 1 / 16)) *
      Real.smoothTransition (24 * (1 / 6 - u)))

/-- Smooth angular bump `ψ(x) = ST(x₀ / R(x) + 1/2)`. -/
def fwPsi (x : Euc4) : ℝ :=
  Real.smoothTransition (x 0 / fwR x + 1 / 2)

/-- Smooth vertical amplitude `A(t) = 1/2 + (3/2) ST(2t - 1/2)` constant on collars `[0, 1/4]`
and `[3/4, 1]`. -/
def fwA (t : ℝ) : ℝ :=
  1 / 2 + (3 / 2 : ℝ) * Real.smoothTransition (2 * t - 1 / 2)

/-- Unbundled radial function `r(x, t) = R(x) - A(t) b(u(x)) ψ(x) / 64`. -/
def fwRadFun (x : Euc4) (t : ℝ) : ℝ :=
  fwR x - fwA t * fwB (fwU x) * fwPsi x / 64

/-- Prescribed smooth radial function on `CappedCylinder (Set.univ : Set Euc4)`. -/
def fwRad (w : CappedCylinder (Set.univ : Set Euc4)) : ℝ :=
  fwRadFun w.1.1 (w.1.2 : ℝ)

private lemma fwR_ge_one_tenth (x : Euc4) : (1 / 10 : ℝ) ≤ fwR x := by
  unfold fwR
  have h1 : (1 / 10 : ℝ) = Real.sqrt (1 / 100) := by
    rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])

private lemma fwR_pos (x : Euc4) : 0 < fwR x :=
  lt_of_lt_of_le (by norm_num) (fwR_ge_one_tenth x)

private lemma fwR_ge_norm (x : Euc4) : ‖x‖ ≤ fwR x := by
  unfold fwR
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2 + 1 / 100) := Real.sqrt_le_sqrt (by linarith)

private lemma fwR_le_norm_add (x : Euc4) : fwR x ≤ ‖x‖ + 1 / 10 := by
  unfold fwR
  refine Real.sqrt_le_iff.mpr ⟨by linarith [norm_nonneg x], ?_⟩
  nlinarith [norm_nonneg x]

private lemma fwR_sq (x : Euc4) : fwR x ^ 2 = ‖x‖ ^ 2 + 1 / 100 :=
  Real.sq_sqrt (by positivity)

private lemma fwR_eq_of_norm_eq {x y : Euc4} (h : ‖x‖ = ‖y‖) : fwR x = fwR y := by
  simp [fwR, h]

private lemma fwR_zero : fwR (0 : Euc4) = 1 / 10 := by
  unfold fwR
  rw [norm_zero, zero_pow (by norm_num), zero_add,
    show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma fwR_contDiff : ContDiff ℝ ∞ fwR := by
  have hnsq : ContDiff ℝ ∞ (fun x : Euc4 => ‖x‖ ^ 2) := by
    have heq : (fun x : Euc4 => ‖x‖ ^ 2) = fun x => ∑ i : Fin 4, (x i) ^ 2 := by
      funext x
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Euc4 →L[ℝ] ℝ).contDiff.pow 2
  exact (hnsq.add contDiff_const).sqrt fun x => by positivity

private lemma fwU_contDiff : ContDiff ℝ ∞ fwU :=
  contDiff_const.mul (fwR_contDiff.sub contDiff_const)

private lemma fwB_contDiff : ContDiff ℝ ∞ fwB := by
  unfold fwB
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (2 * (u + 1))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (2 * (1 - u))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have h3 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (16 * (u - 1 / 16))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h4 : ContDiff ℝ ∞ (fun u : ℝ => Real.smoothTransition (24 * (1 / 6 - u))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  exact (h1.mul h2).mul (contDiff_const.sub ((contDiff_const.mul h3).mul h4))

private lemma fwPsi_contDiff : ContDiff ℝ ∞ fwPsi := by
  unfold fwPsi
  have hx0 : ContDiff ℝ ∞ (fun x : Euc4 => x 0) :=
    (EuclideanSpace.proj (0 : Fin 4) : Euc4 →L[ℝ] ℝ).contDiff
  exact Real.smoothTransition.contDiff.comp
    ((hx0.div fwR_contDiff fun x => (fwR_pos x).ne').add contDiff_const)

private lemma fwA_contDiff : ContDiff ℝ ∞ fwA := by
  unfold fwA
  exact contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

private lemma fwRadFun_const_t_contDiff (t : ℝ) :
    ContDiff ℝ ∞ (fun x : Euc4 => fwRadFun x t) := by
  unfold fwRadFun
  exact fwR_contDiff.sub
    (((contDiff_const.mul (fwB_contDiff.comp fwU_contDiff)).mul fwPsi_contDiff).div_const 64)

private lemma fw_norm_single_e0 : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 := by simp

private lemma fw_e0_apply (i : Fin 4) :
    (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp

private lemma fwB_bounds (u : ℝ) : 0 ≤ fwB u ∧ fwB u ≤ 1 := by
  unfold fwB
  have h1 := Real.smoothTransition.nonneg (2 * (u + 1))
  have h1' := Real.smoothTransition.le_one (2 * (u + 1))
  have h2 := Real.smoothTransition.nonneg (2 * (1 - u))
  have h2' := Real.smoothTransition.le_one (2 * (1 - u))
  have h3 := Real.smoothTransition.nonneg (16 * (u - 1 / 16))
  have h3' := Real.smoothTransition.le_one (16 * (u - 1 / 16))
  have h4 := Real.smoothTransition.nonneg (24 * (1 / 6 - u))
  have h4' := Real.smoothTransition.le_one (24 * (1 / 6 - u))
  have h34_nn : 0 ≤ Real.smoothTransition (16 * (u - 1 / 16)) *
      Real.smoothTransition (24 * (1 / 6 - u)) := mul_nonneg h3 h4
  have h34_le : Real.smoothTransition (16 * (u - 1 / 16)) *
      Real.smoothTransition (24 * (1 / 6 - u)) ≤ 1 := by nlinarith only [h3, h3', h4, h4']
  have hv_ge : (1 / 10 : ℝ) ≤ 1 - (9 / 10 : ℝ) *
      Real.smoothTransition (16 * (u - 1 / 16)) * Real.smoothTransition (24 * (1 / 6 - u)) := by
    nlinarith only [h34_le]
  have hv_le : 1 - (9 / 10 : ℝ) *
      Real.smoothTransition (16 * (u - 1 / 16)) * Real.smoothTransition (24 * (1 / 6 - u)) ≤ 1 := by
    nlinarith only [h34_nn]
  have h12_nn : 0 ≤ Real.smoothTransition (2 * (u + 1)) * Real.smoothTransition (2 * (1 - u)) :=
    mul_nonneg h1 h2
  have h12_le : Real.smoothTransition (2 * (u + 1)) * Real.smoothTransition (2 * (1 - u)) ≤ 1 := by
    nlinarith only [h1, h1', h2, h2']
  exact ⟨by nlinarith only [h12_nn, hv_ge], by nlinarith only [h12_nn, h12_le, hv_ge, hv_le]⟩

private lemma fwB_zero_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : fwB u = 0 := by
  unfold fwB
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private lemma fwB_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : fwB u = 0 := by
  unfold fwB
  rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (1 - u)) (by linarith)]
  ring

private lemma fwB_ge_one_tenth_of_Icc {u : ℝ} (hlo : -(1 / 2 : ℝ) ≤ u) (hhi : u ≤ 1 / 2) :
    (1 / 10 : ℝ) ≤ fwB u := by
  unfold fwB
  rw [Real.smoothTransition.one_of_one_le (x := 2 * (u + 1)) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 2 * (1 - u)) (by linarith), one_mul, one_mul]
  have h3 := Real.smoothTransition.nonneg (16 * (u - 1 / 16))
  have h3' := Real.smoothTransition.le_one (16 * (u - 1 / 16))
  have h4 := Real.smoothTransition.nonneg (24 * (1 / 6 - u))
  have h4' := Real.smoothTransition.le_one (24 * (1 / 6 - u))
  nlinarith only [h3, h3', h4, h4']

private lemma fwB_eq_one_of_Icc {u : ℝ} (hlo : (1 / 6 : ℝ) ≤ u) (hhi : u ≤ 1 / 2) :
    fwB u = 1 := by
  unfold fwB
  rw [Real.smoothTransition.one_of_one_le (x := 2 * (u + 1)) (by linarith),
    Real.smoothTransition.one_of_one_le (x := 2 * (1 - u)) (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := 24 * (1 / 6 - u)) (by linarith)]
  ring

private lemma fwB_one_eighth : fwB (1 / 8 : ℝ) = 1 / 10 := by
  unfold fwB
  rw [Real.smoothTransition.one_of_one_le (x := 2 * (1 / 8 + 1)) (by norm_num),
    Real.smoothTransition.one_of_one_le (x := 2 * (1 - 1 / 8)) (by norm_num),
    Real.smoothTransition.one_of_one_le (x := 16 * (1 / 8 - 1 / 16)) (by norm_num),
    Real.smoothTransition.one_of_one_le (x := 24 * (1 / 6 - 1 / 8)) (by norm_num)]
  norm_num

private lemma fwB_eq_of_ge_half {u : ℝ} (hu : (1 / 2 : ℝ) ≤ u) :
    fwB u = Real.smoothTransition (2 * (1 - u)) := by
  unfold fwB
  rw [Real.smoothTransition.one_of_one_le (x := 2 * (u + 1)) (by linarith),
    Real.smoothTransition.zero_of_nonpos (x := 24 * (1 / 6 - u)) (by linarith)]
  ring

private lemma fwB_antitone_on_ge_half {u₁ u₂ : ℝ} (h1 : (1 / 2 : ℝ) ≤ u₁) (hle : u₁ ≤ u₂) :
    fwB u₂ ≤ fwB u₁ := by
  rw [fwB_eq_of_ge_half h1, fwB_eq_of_ge_half (h1.trans hle)]
  exact Real.smoothTransition.monotone (by linarith)

private lemma fwPsi_bounds (x : Euc4) : 0 ≤ fwPsi x ∧ fwPsi x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma fwPsi_mono_of_norm_eq {x y : Euc4} (hn : ‖x‖ = ‖y‖) (hx0 : x 0 ≤ y 0) :
    fwPsi x ≤ fwPsi y := by
  unfold fwPsi
  rw [fwR_eq_of_norm_eq hn]
  refine Real.smoothTransition.monotone ?_
  have hdiv : x 0 / fwR y ≤ y 0 / fwR y := div_le_div_of_nonneg_right hx0 (fwR_pos y).le
  linarith

private lemma fwPsi_pos_axis {ρ : ℝ} (hρ : (1 / 2 : ℝ) ≤ ρ) :
    fwPsi (ρ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 1 := by
  unfold fwPsi
  refine Real.smoothTransition.one_of_one_le ?_
  set x : Euc4 := ρ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hx0 : x 0 = ρ := by simp [x]
  have hxn : ‖x‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), fw_norm_single_e0, mul_one]
  have hR_le : fwR x ≤ 2 * ρ := by
    unfold fwR
    rw [hxn]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have hdiv : (1 / 2 : ℝ) ≤ x 0 / fwR x := by
    rw [le_div_iff₀ (fwR_pos x), hx0]
    linarith
  linarith

private lemma fwPsi_neg_axis {ρ : ℝ} (hρ : (1 / 2 : ℝ) ≤ ρ) :
    fwPsi ((-ρ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 := by
  unfold fwPsi
  refine Real.smoothTransition.zero_of_nonpos ?_
  set x : Euc4 := (-ρ) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hx0 : x 0 = -ρ := by simp [x]
  have hxn : ‖x‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), fw_norm_single_e0, mul_one]
  have hR_le : fwR x ≤ 2 * ρ := by
    unfold fwR
    rw [hxn]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have hdiv : x 0 / fwR x ≤ -(1 / 2 : ℝ) := by
    rw [div_le_iff₀ (fwR_pos x), hx0]
    linarith
  linarith

private lemma fwA_bounds (t : ℝ) : (1 / 2 : ℝ) ≤ fwA t ∧ fwA t ≤ 2 := by
  unfold fwA
  have h0 := Real.smoothTransition.nonneg (2 * t - 1 / 2)
  have h1 := Real.smoothTransition.le_one (2 * t - 1 / 2)
  exact ⟨by linarith, by linarith⟩

private lemma fwA_mono : Monotone fwA := by
  intro t₁ t₂ hle
  unfold fwA
  have hm := Real.smoothTransition.monotone (show 2 * t₁ - 1 / 2 ≤ 2 * t₂ - 1 / 2 by linarith)
  linarith

private lemma fwA_eq_half_of_le {t : ℝ} (ht : t ≤ 1 / 4) : fwA t = 1 / 2 := by
  unfold fwA
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private lemma fwA_eq_two_of_ge {t : ℝ} (ht : (3 / 4 : ℝ) ≤ t) : fwA t = 2 := by
  unfold fwA
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private lemma fwRadFun_perturb_bounds (x : Euc4) (t : ℝ) :
    0 ≤ fwA t * fwB (fwU x) * fwPsi x / 64 ∧
      fwA t * fwB (fwU x) * fwPsi x / 64 ≤ 1 / 32 := by
  have hA := fwA_bounds t
  have hB := fwB_bounds (fwU x)
  have hP := fwPsi_bounds x
  have hAB_nn : 0 ≤ fwA t * fwB (fwU x) := mul_nonneg (by linarith [hA.1]) hB.1
  have hAB_le : fwA t * fwB (fwU x) ≤ 2 := by nlinarith only [hA.1, hA.2, hB.1, hB.2]
  have hABP_nn : 0 ≤ fwA t * fwB (fwU x) * fwPsi x := mul_nonneg hAB_nn hP.1
  have hABP_le : fwA t * fwB (fwU x) * fwPsi x ≤ 2 := by nlinarith only [hAB_nn, hAB_le, hP.1, hP.2]
  exact ⟨by linarith, by linarith⟩

private lemma fwRadFun_le_fwR (x : Euc4) (t : ℝ) : fwRadFun x t ≤ fwR x := by
  unfold fwRadFun
  linarith [(fwRadFun_perturb_bounds x t).1]

private lemma fwRadFun_ge_fwR_sub (x : Euc4) (t : ℝ) : fwR x - 1 / 32 ≤ fwRadFun x t := by
  unfold fwRadFun
  linarith [(fwRadFun_perturb_bounds x t).2]

private lemma fwRadFun_antitone_t (x : Euc4) {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    fwRadFun x t₂ ≤ fwRadFun x t₁ := by
  unfold fwRadFun
  have hA := fwA_mono hle
  have hBP : 0 ≤ fwB (fwU x) * fwPsi x := mul_nonneg (fwB_bounds _).1 (fwPsi_bounds _).1
  have hmul : fwA t₁ * (fwB (fwU x) * fwPsi x) ≤ fwA t₂ * (fwB (fwU x) * fwPsi x) :=
    mul_le_mul_of_nonneg_right hA hBP
  linarith

private lemma fwRadFun_le_iff (x : Euc4) (t c : ℝ) :
    fwRadFun x t ≤ c ↔ fwU x - fwA t * fwB (fwU x) * fwPsi x ≤ 64 * (c - 1) := by
  unfold fwRadFun fwU
  constructor <;> intro h <;> linarith

private lemma fwRadFun_eq_fwR_of_gt (x : Euc4) (t : ℝ) (hR : 1 + 1 / 64 ≤ fwR x) :
    fwRadFun x t = fwR x := by
  have hu : (1 : ℝ) ≤ fwU x := by unfold fwU; linarith
  unfold fwRadFun
  rw [fwB_zero_of_one_le hu]
  ring

private lemma fwRadFun_zero (t : ℝ) : fwRadFun (0 : Euc4) t = 1 / 10 := by
  have hu : fwU (0 : Euc4) ≤ -1 := by unfold fwU; rw [fwR_zero]; norm_num
  unfold fwRadFun
  rw [fwB_zero_of_le_neg_one hu, fwR_zero]
  ring

private lemma fwRad_close (w : CappedCylinder (Set.univ : Set Euc4)) :
    |fwRad w - (a2Euc4Wctrl.r w).1| < 1 / 8 := by
  change |fwRadFun w.1.1 (w.1.2 : ℝ) - ‖w.1.1‖| < 1 / 8
  have hge := fwR_ge_norm w.1.1
  have hle := fwR_le_norm_add w.1.1
  have hp := fwRadFun_perturb_bounds w.1.1 (w.1.2 : ℝ)
  rw [abs_lt]
  unfold fwRadFun
  exact ⟨by linarith, by linarith⟩

private lemma fwRad_proper :
    Tendsto fwRad (cocompact (CappedCylinder (Set.univ : Set Euc4))) atTop := by
  have h1 : Tendsto (fun w : CappedCylinder (Set.univ : Set Euc4) => a2Euc4Rsm w - 1 / 32)
      (cocompact (CappedCylinder (Set.univ : Set Euc4))) atTop :=
    a2Euc4Rsm_proper.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono (fun w => ?_) h1
  exact fwRadFun_ge_fwR_sub w.1.1 (w.1.2 : ℝ)

private lemma fwRad_contMDiff_cyl :
    let _ := cappedChartedSpace (isOpen_univ : IsOpen (Set.univ : Set Euc4))
    ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ fwRad := by
  intro _
  have hval : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) ∞
      (Subtype.val : cappedOpen (isOpen_univ : IsOpen (Set.univ : Set Euc4)) → Euc4 × unitInterval) :=
    contMDiff_subtype_val
  have hx : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) (𝓘(ℝ, Euc4)) ∞
      (fun w : CappedCylinder (Set.univ : Set Euc4) => w.1.1) :=
    contMDiff_fst.comp hval
  have ht : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : CappedCylinder (Set.univ : Set Euc4) => (w.1.2 : ℝ)) :=
    contMDiff_cappedHeight_cylinder isOpen_univ
  have hR : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : CappedCylinder (Set.univ : Set Euc4) => fwR w.1.1) :=
    fwR_contDiff.contMDiff.comp hx
  have hA : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : CappedCylinder (Set.univ : Set Euc4) => fwA (w.1.2 : ℝ)) :=
    fwA_contDiff.contMDiff.comp ht
  have hB : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : CappedCylinder (Set.univ : Set Euc4) => fwB (fwU w.1.1)) :=
    (fwB_contDiff.comp fwU_contDiff).contMDiff.comp hx
  have hP : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : CappedCylinder (Set.univ : Set Euc4) => fwPsi w.1.1) :=
    fwPsi_contDiff.contMDiff.comp hx
  have hdiv : ContMDiff ((𝓘(ℝ, Euc4)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : CappedCylinder (Set.univ : Set Euc4) =>
        fwA (w.1.2 : ℝ) * fwB (fwU w.1.1) * fwPsi w.1.1 / 64) :=
    (contDiff_id.div_const (64 : ℝ)).contMDiff.comp ((hA.mul hB).mul hP)
  exact hR.sub hdiv

private lemma fwRad_contMDiff_int :
    ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞
      (fwRad ∘ Subtype.val : CappedInterior (Set.univ : Set Euc4) → ℝ) := by
  let _ := cappedChartedSpace (isOpen_univ : IsOpen (Set.univ : Set Euc4))
  exact fwRad_contMDiff_cyl.comp (contMDiff_cappedInterior_val isOpen_univ)

end FixedWallFormula

/-! ## Section 2: Path-Connectedness Helpers and Spherical Paths in `Euc4` -/

section ChamberPaths

private lemma mem_connectedComponentIn_of_curve {X : Type*} [TopologicalSpace X]
    {K : Set X} {a b : X} (γ : ℝ → X)
    (hcont : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K)
    (h0 : γ 0 = a) (h1 : γ 1 = b) :
    b ∈ connectedComponentIn K a := by
  have hpre : IsPreconnected (γ '' Icc (0 : ℝ) 1) := isPreconnected_Icc.image γ hcont
  have hsub : γ '' Icc (0 : ℝ) 1 ⊆ K := by
    rintro _ ⟨s, hs, rfl⟩
    exact hmem s hs
  have ha : a ∈ γ '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have hb : b ∈ γ '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  exact hpre.subset_connectedComponentIn ha hsub hb

private lemma connectedComponentIn_trans_A1 {X : Type*} [TopologicalSpace X]
    {K : Set X} {a b c : X}
    (hab : b ∈ connectedComponentIn K a) (hbc : c ∈ connectedComponentIn K b) :
    c ∈ connectedComponentIn K a := by
  have heq : connectedComponentIn K b = connectedComponentIn K a :=
    (connectedComponentIn_eq hab).symm
  rwa [heq] at hbc

private lemma connectedComponentIn_symm_A1 {X : Type*} [TopologicalSpace X]
    {K : Set X} {a b : X} (ha : a ∈ K) (hab : b ∈ connectedComponentIn K a) :
    a ∈ connectedComponentIn K b := by
  rw [← connectedComponentIn_eq hab]
  exact mem_connectedComponentIn ha

private lemma mem_connectedComponent_subtype_of_compIn {X : Type*} [TopologicalSpace X]
    {K : Set X} {a b : K} (hab : b.1 ∈ connectedComponentIn K a.1) :
    b ∈ connectedComponent a := by
  let C : Set K := Subtype.val ⁻¹' connectedComponentIn K a.1
  have hC_pre : IsPreconnected C := by
    intro U V hU hV hsub hCU hCV
    rw [isOpen_induced_iff] at hU hV
    obtain ⟨U', hU'_open, rfl⟩ := hU
    obtain ⟨V', hV'_open, rfl⟩ := hV
    have hsub' : connectedComponentIn K a.1 ⊆ U' ∪ V' := by
      intro x hx
      have hxK : x ∈ K := connectedComponentIn_subset K a.1 hx
      exact hsub (show (⟨x, hxK⟩ : K) ∈ C from hx)
    have hneU : (connectedComponentIn K a.1 ∩ U').Nonempty := by
      rcases hCU with ⟨z, hzC, hzU⟩
      exact ⟨z.1, hzC, hzU⟩
    have hneV : (connectedComponentIn K a.1 ∩ V').Nonempty := by
      rcases hCV with ⟨z, hzC, hzV⟩
      exact ⟨z.1, hzC, hzV⟩
    obtain ⟨x, hxC, hxU, hxV⟩ := isPreconnected_connectedComponentIn U' V' hU'_open hV'_open hsub' hneU hneV
    exact ⟨⟨x, connectedComponentIn_subset K a.1 hxC⟩, hxC, hxU, hxV⟩
  have haC : a ∈ C := mem_connectedComponentIn a.2
  have hbC : b ∈ C := hab
  exact hC_pre.subset_connectedComponent haC hbC

/-- Helper constructor for points in `CappedCylinder (Set.univ : Set Euc4)`. -/
private def mkCyl (x : Euc4) (t : unitInterval) : CappedCylinder (Set.univ : Set Euc4) :=
  ⟨(x, t), Or.inr trivial⟩

private lemma continuousOn_mkCyl {γx : ℝ → Euc4} {γt : ℝ → ℝ}
    (hx : Continuous γx) (ht : Continuous γt) :
    ContinuousOn (fun r => mkCyl (γx r) ⟨max 0 (min 1 (γt r)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩) (Icc (0 : ℝ) 1) := by
  have hclamp : Continuous (fun r => max (0 : ℝ) (min 1 (γt r))) :=
    continuous_const.max (continuous_const.min ht)
  exact ((hx.prodMk (hclamp.subtype_mk _)).subtype_mk _).continuousOn

private lemma clamp_eq_self_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    max (0 : ℝ) (min 1 t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Norm squared of `α • e₀ + β • v` for any unit `v ⊥ e₀`. -/
private lemma norm_sq_lin_comb_e0 (α β : ℝ) {v : Euc4} (hv0 : v 0 = 0) (hv1 : ‖v‖ = 1) :
    ‖α • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) + β • v‖ ^ 2 = α ^ 2 + β ^ 2 := by
  have hvsq : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv1, one_pow, Fin.sum_univ_four] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fw_e0_apply,
    Real.norm_eq_abs, sq_abs]
  norm_num [hv0]
  calc α ^ 2 + (β * v 1) ^ 2 + (β * v 2) ^ 2 + (β * v 3) ^ 2
      = α ^ 2 + β ^ 2 * ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by rw [hv0]; ring
    _ = α ^ 2 + β ^ 2 := by rw [hvsq, mul_one]

/-- Spherical geodesic arc in `Euc4` at fixed norm `‖x‖ > 0` from `x` to `(sign * ‖x‖) • e₀`
with monotone first coordinate. -/
private lemma exists_spherical_arc_e0 (x : Euc4) (hx : 0 < ‖x‖) (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    ∃ γ : ℝ → Euc4,
      Continuous γ ∧
      γ 0 = x ∧
      γ 1 = (sg * ‖x‖) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ = ‖x‖) ∧
      (sg = 1 → ∀ s ∈ Icc (0 : ℝ) 1, x 0 ≤ γ s 0) ∧
      (sg = -1 → ∀ s ∈ Icc (0 : ℝ) 1, γ s 0 ≤ x 0) := by
  set e₀ : Euc4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  set e₁ : Euc4 := EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  set ρ : ℝ := ‖x‖
  set x_perp : Euc4 := x - (x 0) • e₀
  have hxp0 : x_perp 0 = 0 := by simp [x_perp, e₀]
  have hpyth : ρ ^ 2 = (x 0) ^ 2 + ‖x_perp‖ ^ 2 := by
    have h1 := EuclideanSpace.norm_sq_eq x
    have h2 := EuclideanSpace.norm_sq_eq x_perp
    rw [Fin.sum_univ_four] at h1 h2
    simp only [x_perp, e₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      fw_e0_apply, Real.norm_eq_abs, sq_abs] at h1 h2
    norm_num at h2
    linarith
  set v : Euc4 := if h : x_perp = 0 then e₁ else ‖x_perp‖⁻¹ • x_perp
  have hv0 : v 0 = 0 := by
    by_cases h : x_perp = 0
    · simp [v, h, e₁]
    · simp [v, h, hxp0]
  have hv1 : ‖v‖ = 1 := by
    by_cases h : x_perp = 0
    · simp [v, h, e₁]
    · simp only [v, h, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  set α₀ : ℝ := x 0 / ρ
  have hα₀_sq : α₀ ^ 2 ≤ 1 := by
    have hsq : (x 0) ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg x_perp]
    rw [show α₀ ^ 2 = (x 0) ^ 2 / ρ ^ 2 by simp [α₀, div_pow]]
    exact (div_le_one (sq_pos_of_pos hx)).mpr hsq
  have hα₀_Icc : -1 ≤ α₀ ∧ α₀ ≤ 1 := abs_le.mp (by
    rw [← sq_le_one_iff_abs_le_one]; exact hα₀_sq)
  let α : ℝ → ℝ := fun s => (1 - s) * α₀ + s * sg
  have hα_Icc : ∀ s ∈ Icc (0 : ℝ) 1, -1 ≤ α s ∧ α s ≤ 1 := by
    intro s ⟨hs0, hs1⟩
    rcases hsg with rfl | rfl
    · exact ⟨by nlinarith [hα₀_Icc.1], by nlinarith [hα₀_Icc.2]⟩
    · exact ⟨by nlinarith [hα₀_Icc.1], by nlinarith [hα₀_Icc.2]⟩
  let γ : ℝ → Euc4 := fun s => ρ • (α s • e₀ + Real.sqrt (1 - (α s) ^ 2) • v)
  have hcont : Continuous γ := by
    have hαc : Continuous α :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hsqc : Continuous (fun s => Real.sqrt (1 - (α s) ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (hαc.pow 2))
    exact ((hαc.smul continuous_const).add (hsqc.smul continuous_const)).const_smul ρ
  have hγ0 : γ 0 = x := by
    have hα0 : α 0 = α₀ := by simp [α]
    have hrad0 : Real.sqrt (1 - α₀ ^ 2) = ‖x_perp‖ / ρ := by
      have hdiff : 1 - α₀ ^ 2 = (‖x_perp‖ / ρ) ^ 2 := by
        have hρne : ρ ≠ 0 := hx.ne'
        dsimp only [α₀]
        field_simp [hρne]
        linarith
      rw [hdiff, Real.sqrt_sq (div_nonneg (norm_nonneg _) hx.le)]
    change ρ • (α 0 • e₀ + Real.sqrt (1 - (α 0) ^ 2) • v) = x
    rw [hα0, hrad0, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx.ne']
    by_cases h : x_perp = 0
    · have hnorm0 : ‖x_perp‖ = 0 := by rw [h, norm_zero]
      rw [hnorm0, zero_smul, add_zero]
      have hx_eq : x - (x 0) • e₀ = 0 := h
      exact (sub_eq_zero.mp hx_eq).symm
    · have hv_eq : ‖x_perp‖ • v = x_perp := by
        simp only [v, h, ↓reduceDIte, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
      rw [hv_eq]
      simp [x_perp]
  have hγ1 : γ 1 = (sg * ρ) • e₀ := by
    have hα1 : α 1 = sg := by simp [α]
    have hsg2 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
    change ρ • (α 1 • e₀ + Real.sqrt (1 - (α 1) ^ 2) • v) = (sg * ρ) • e₀
    rw [hα1, hsg2, sub_self, Real.sqrt_zero, zero_smul, add_zero, smul_smul, mul_comm]
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ‖γ s‖ = ρ := by
    intro s hs
    have hI := hα_Icc s hs
    have h1m : 0 ≤ 1 - (α s) ^ 2 := by nlinarith only [hI.1, hI.2]
    have hunit_sq : ‖α s • e₀ + Real.sqrt (1 - (α s) ^ 2) • v‖ ^ 2 = 1 := by
      rw [norm_sq_lin_comb_e0 _ _ hv0 hv1, Real.sq_sqrt h1m]
      ring
    have hunit : ‖α s • e₀ + Real.sqrt (1 - (α s) ^ 2) • v‖ = 1 := by
      nlinarith only [hunit_sq, norm_nonneg (α s • e₀ + Real.sqrt (1 - (α s) ^ 2) • v)]
    change ‖ρ • (α s • e₀ + Real.sqrt (1 - (α s) ^ 2) • v)‖ = ρ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx, hunit, mul_one]
  have hcoord : ∀ s, γ s 0 = ρ * α s := by
    intro s
    simp [γ, e₀, hv0]
  refine ⟨γ, hcont, hγ0, hγ1, hnorm, ?_, ?_⟩
  · rintro rfl s ⟨hs0, hs1⟩
    rw [hcoord s]
    have hle : α₀ ≤ α s := by dsimp only [α]; nlinarith [hα₀_Icc.2]
    calc x 0 = ρ * α₀ := by dsimp only [α₀]; rw [mul_div_cancel₀ _ hx.ne']
      _ ≤ ρ * α s := mul_le_mul_of_nonneg_left hle hx.le
  · rintro rfl s ⟨hs0, hs1⟩
    rw [hcoord s]
    have hle : α s ≤ α₀ := by dsimp only [α]; nlinarith [hα₀_Icc.1]
    calc ρ * α s ≤ ρ * α₀ := mul_le_mul_of_nonneg_left hle hx.le
      _ = x 0 := by dsimp only [α₀]; rw [mul_div_cancel₀ _ hx.ne']

end ChamberPaths

/-! ## Section 3: Chamber Geometry and Clopen Bottom Separation for Regular Cuts -/

section ChamberGeometry

/-- For any cut `c₀ ∈ (1 - 1/6400, 1 + 1/6400)`, every point of `{w | fwRad w ≤ c₀}` lies in
the same connected component of `{w | fwRad w ≤ c₀}` as `cappedBottom _ 0`. -/
private lemma fw_first_chamber_connected_to_origin {c₀ : ℝ}
    (hc₀_lo : 1 - 1 / 6400 < c₀) (hc₀_hi : c₀ < 1 + 1 / 6400) :
    ∀ w : CappedCylinder (Set.univ : Set Euc4), fwRad w ≤ c₀ →
      cappedBottom (Set.univ : Set Euc4) (0 : Euc4) ∈
        connectedComponentIn {z : CappedCylinder (Set.univ : Set Euc4) | fwRad z ≤ c₀} w := by
  let K : Set (CappedCylinder (Set.univ : Set Euc4)) := {z | fwRad z ≤ c₀}
  let bot0 : CappedCylinder (Set.univ : Set Euc4) := cappedBottom (Set.univ : Set Euc4) (0 : Euc4)
  let top0 : CappedCylinder (Set.univ : Set Euc4) := mkCyl 0 1
  have hσ_lo : -(1 / 100 : ℝ) < 64 * (c₀ - 1) := by linarith
  have hσ_hi : 64 * (c₀ - 1) < 1 / 100 := by linarith
  -- Vertical segment from `(0, 1)` down to `(0, 0)` in `K`.
  have htop0_to_bot0 : bot0 ∈ connectedComponentIn K top0 := by
    let γ : ℝ → CappedCylinder (Set.univ : Set Euc4) := fun s =>
      mkCyl 0 ⟨max 0 (min 1 (1 - s)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    refine mem_connectedComponentIn_of_curve γ
      (continuousOn_mkCyl continuous_const (continuous_const.sub continuous_id))
      (fun s _ => ?_) ?_ ?_
    · change fwRadFun 0 _ ≤ c₀
      rw [fwRadFun_zero]
      linarith
    · apply Subtype.ext; apply Prod.ext; · rfl
      · apply Subtype.ext; simp [γ, top0, mkCyl]
    · apply Subtype.ext; apply Prod.ext; · rfl
      · apply Subtype.ext; simp [γ, bot0, mkCyl, cappedBottom]
  -- Radial contraction at `t = 1` for any `x` with `fwR x ≤ c₀`.
  have hrad_contract : ∀ x : Euc4, fwR x ≤ c₀ →
      bot0 ∈ connectedComponentIn K (mkCyl x 1) := by
    intro x hxR
    have hto_top0 : top0 ∈ connectedComponentIn K (mkCyl x 1) := by
      let γ : ℝ → CappedCylinder (Set.univ : Set Euc4) := fun s =>
        mkCyl ((1 - s) • x) 1
      have hcont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).prodMk continuous_const).subtype_mk _
          |>.continuousOn
      refine mem_connectedComponentIn_of_curve γ hcont (fun s ⟨hs0, hs1⟩ => ?_) ?_ ?_
      · change fwRadFun ((1 - s) • x) 1 ≤ c₀
        have hRle : fwR ((1 - s) • x) ≤ fwR x := by
          unfold fwR
          refine Real.sqrt_le_sqrt ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_pow]
          have hsq : (1 - s) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg ‖x‖]
        exact (fwRadFun_le_fwR _ 1).trans (hRle.trans hxR)
      · apply Subtype.ext; apply Prod.ext; · simp [γ, mkCyl]
        · rfl
      · apply Subtype.ext; apply Prod.ext; · simp [γ, top0, mkCyl]
        · rfl
    exact connectedComponentIn_trans_A1 hto_top0 htop0_to_bot0
  intro w hwK
  -- Step A: vertical lift from `w = (x, t)` to `(x, 1)`.
  have hlift : mkCyl w.1.1 1 ∈ connectedComponentIn K w := by
    let t0 : ℝ := (w.1.2 : ℝ)
    have ht0 : t0 ∈ Icc (0 : ℝ) 1 := w.1.2.2
    let γ : ℝ → CappedCylinder (Set.univ : Set Euc4) := fun s =>
      mkCyl w.1.1 ⟨max 0 (min 1 ((1 - s) * t0 + s)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have ht_Icc : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * t0 + s ∈ Icc (0 : ℝ) 1 := fun s ⟨hs0, hs1⟩ =>
      ⟨by nlinarith [ht0.1], by nlinarith [ht0.2]⟩
    refine mem_connectedComponentIn_of_curve γ
      (continuousOn_mkCyl continuous_const
        (((continuous_const.sub continuous_id).mul continuous_const).add continuous_id))
      (fun s hs => ?_) ?_ ?_
    · change fwRadFun w.1.1 (max 0 (min 1 ((1 - s) * t0 + s))) ≤ c₀
      rw [clamp_eq_self_of_mem (ht_Icc s hs)]
      have hge : t0 ≤ (1 - s) * t0 + s := by nlinarith [hs.1, ht0.2]
      exact (fwRadFun_antitone_t w.1.1 hge).trans hwK
    · apply Subtype.ext; apply Prod.ext; · rfl
      · apply Subtype.ext
        change max 0 (min 1 ((1 - 0) * t0 + 0)) = t0
        rw [sub_zero, one_mul, add_zero, clamp_eq_self_of_mem ht0]
    · apply Subtype.ext; apply Prod.ext; · rfl
      · apply Subtype.ext; simp [γ, mkCyl]
  have hw1 : fwRadFun w.1.1 1 ≤ c₀ :=
    (fwRadFun_antitone_t w.1.1 w.1.2.2.2).trans hwK
  by_cases hRle : fwR w.1.1 ≤ c₀
  · exact connectedComponentIn_trans_A1 hlift (hrad_contract w.1.1 hRle)
  · push Not at hRle
    -- Since `fwRadFun x 1 ≤ c₀ < fwR x`, we must have `fwB (fwU x) ≠ 0`, so `fwU x ∈ (-1, 1)`.
    have hBne : fwB (fwU w.1.1) ≠ 0 := by
      intro hB0
      have heq : fwRadFun w.1.1 1 = fwR w.1.1 := by unfold fwRadFun; rw [hB0]; ring
      linarith
    have hu_gt : -1 < fwU w.1.1 := by
      by_contra hle; push Not at hle; exact hBne (fwB_zero_of_le_neg_one hle)
    have hu_lt : fwU w.1.1 < 1 := by
      by_contra hge; push Not at hge; exact hBne (fwB_zero_of_one_le hge)
    have hR_gt : 1 - 1 / 64 < fwR w.1.1 := by unfold fwU at hu_gt; linarith
    have hρ_gt : (1 / 2 : ℝ) < ‖w.1.1‖ := by
      have hsq : (1 / 2 : ℝ) ^ 2 < ‖w.1.1‖ ^ 2 := by
        have := fwR_sq w.1.1
        nlinarith only [hR_gt, this]
      nlinarith only [hsq, norm_nonneg w.1.1]
    set ρ : ℝ := ‖w.1.1‖
    set e₀ : Euc4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    -- Step B2: spherical arc at fixed norm `ρ` from `(x, 1)` to `(ρ • e₀, 1)`.
    obtain ⟨γ_sph, hγ_cont, hγ0, hγ1, hγ_norm, hγ_x0, _⟩ :=
      exists_spherical_arc_e0 w.1.1 (by linarith) 1 (Or.inl rfl)
    have hto_axis : mkCyl (ρ • e₀) 1 ∈ connectedComponentIn K (mkCyl w.1.1 1) := by
      let Γ : ℝ → CappedCylinder (Set.univ : Set Euc4) := fun s => mkCyl (γ_sph s) 1
      have hΓ_cont : ContinuousOn Γ (Icc (0 : ℝ) 1) :=
        ((hγ_cont.prodMk continuous_const).subtype_mk _).continuousOn
      refine mem_connectedComponentIn_of_curve Γ hΓ_cont (fun s hs => ?_) ?_ ?_
      · change fwRadFun (γ_sph s) 1 ≤ c₀
        have hn : ‖γ_sph s‖ = ‖w.1.1‖ := hγ_norm s hs
        have hR_eq : fwR (γ_sph s) = fwR w.1.1 := fwR_eq_of_norm_eq hn
        have hU_eq : fwU (γ_sph s) = fwU w.1.1 := by unfold fwU; rw [hR_eq]
        have hP_ge : fwPsi w.1.1 ≤ fwPsi (γ_sph s) := fwPsi_mono_of_norm_eq hn.symm (hγ_x0 rfl s hs)
        have hAB_nn : 0 ≤ fwA 1 * fwB (fwU w.1.1) :=
          mul_nonneg (by linarith [(fwA_bounds 1).1]) (fwB_bounds _).1
        have hle_rad : fwRadFun (γ_sph s) 1 ≤ fwRadFun w.1.1 1 := by
          unfold fwRadFun
          rw [hR_eq, hU_eq]
          have hmul : fwA 1 * fwB (fwU w.1.1) * fwPsi w.1.1 ≤
              fwA 1 * fwB (fwU w.1.1) * fwPsi (γ_sph s) :=
            mul_le_mul_of_nonneg_left hP_ge hAB_nn
          linarith
        exact hle_rad.trans hw1
      · apply Subtype.ext; apply Prod.ext; · exact hγ0
        · rfl
      · apply Subtype.ext; apply Prod.ext; · simpa [Γ, mkCyl, ρ, e₀] using hγ1
        · rfl
    have haxis_mem : fwRadFun (ρ • e₀) 1 ≤ c₀ := by
      have h := connectedComponentIn_subset K _ hto_axis
      simpa [K, fwRad, mkCyl] using h
    -- Step B3: radial segment along `+e₀` from `ρ` down to `ρ_c = √(c₀² - 1/100)`.
    set ρ_c : ℝ := Real.sqrt (c₀ ^ 2 - 1 / 100)
    have hρc_nn : 0 ≤ ρ_c := Real.sqrt_nonneg _
    have hρc_sq : ρ_c ^ 2 = c₀ ^ 2 - 1 / 100 := Real.sq_sqrt (by nlinarith only [hc₀_lo])
    have hρc_gt : (1 / 2 : ℝ) < ρ_c := by
      have h1 : (1 / 2 : ℝ) ^ 2 < ρ_c ^ 2 := by nlinarith only [hρc_sq, hc₀_lo]
      nlinarith only [h1, hρc_nn]
    have hρc_lt_ρ : ρ_c < ρ := by
      have hsq : ρ_c ^ 2 < ρ ^ 2 := by
        have := fwR_sq w.1.1
        nlinarith only [hρc_sq, hRle, this, hc₀_lo]
      nlinarith only [hsq, hρc_gt, hρ_gt]
    have haxis_R : ∀ r : ℝ, 0 ≤ r → fwR (r • e₀) = Real.sqrt (r ^ 2 + 1 / 100) := by
      intro r hr
      unfold fwR
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, fw_norm_single_e0, mul_one]
    have hR_ρc : fwR (ρ_c • e₀) = c₀ := by
      rw [haxis_R ρ_c (by linarith), hρc_sq, sub_add_cancel, Real.sqrt_sq (by linarith)]
    have hR_ρ : fwR (ρ • e₀) = fwR w.1.1 := by
      rw [haxis_R ρ (by linarith)]
      rfl
    have haxis_u_le : fwU w.1.1 - 2 * fwB (fwU w.1.1) ≤ 64 * (c₀ - 1) := by
      have h1 := (fwRadFun_le_iff (ρ • e₀) 1 c₀).mp haxis_mem
      rw [fwA_eq_two_of_ge (by norm_num), fwPsi_pos_axis (by linarith), mul_one,
        show fwU (ρ • e₀) = fwU w.1.1 by unfold fwU; rw [hR_ρ]] at h1
      exact h1
    have hto_ρc : mkCyl (ρ_c • e₀) 1 ∈ connectedComponentIn K (mkCyl (ρ • e₀) 1) := by
      let rseg : ℝ → ℝ := fun s => (1 - s) * ρ + s * ρ_c
      let Γ : ℝ → CappedCylinder (Set.univ : Set Euc4) := fun s => mkCyl (rseg s • e₀) 1
      have hΓ_cont : ContinuousOn Γ (Icc (0 : ℝ) 1) := by
        have hr : Continuous rseg :=
          ((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)
        exact ((hr.smul continuous_const).prodMk continuous_const).subtype_mk _ |>.continuousOn
      refine mem_connectedComponentIn_of_curve Γ hΓ_cont (fun s ⟨hs0, hs1⟩ => ?_) ?_ ?_
      · change fwRadFun (rseg s • e₀) 1 ≤ c₀
        have hr_ge : ρ_c ≤ rseg s := by dsimp only [rseg]; nlinarith [hρc_lt_ρ]
        have hr_le : rseg s ≤ ρ := by dsimp only [rseg]; nlinarith [hρc_lt_ρ]
        have hRs_ge : c₀ ≤ fwR (rseg s • e₀) := by
          rw [← hR_ρc, haxis_R ρ_c (by linarith), haxis_R (rseg s) (by linarith)]
          exact Real.sqrt_le_sqrt (by nlinarith only [hr_ge, hρc_gt])
        have hRs_le : fwR (rseg s • e₀) ≤ fwR w.1.1 := by
          rw [← hR_ρ, haxis_R (rseg s) (by linarith), haxis_R ρ (by linarith)]
          exact Real.sqrt_le_sqrt (by nlinarith only [hr_le, hρc_gt, hr_ge])
        set us : ℝ := fwU (rseg s • e₀)
        have hus_ge : 64 * (c₀ - 1) ≤ us := by unfold us fwU; linarith
        have hus_le : us ≤ fwU w.1.1 := by unfold us fwU; linarith
        rw [fwRadFun_le_iff, fwA_eq_two_of_ge (by norm_num),
          fwPsi_pos_axis (by linarith), mul_one]
        change us - 2 * fwB us ≤ 64 * (c₀ - 1)
        by_cases h1 : us ≤ 1 / 6
        · have hb := fwB_ge_one_tenth_of_Icc (u := us) (by linarith) (by linarith)
          linarith
        · push Not at h1
          by_cases h2 : us ≤ 1 / 2
          · rw [fwB_eq_one_of_Icc h1.le h2]
            linarith
          · push Not at h2
            have hb_anti := fwB_antitone_on_ge_half h2.le hus_le
            linarith
      · apply Subtype.ext; apply Prod.ext; · simp [Γ, rseg, mkCyl]
        · rfl
      · apply Subtype.ext; apply Prod.ext; · simp [Γ, rseg, mkCyl]
        · rfl
    exact connectedComponentIn_trans_A1 hlift
      (connectedComponentIn_trans_A1 hto_axis
        (connectedComponentIn_trans_A1 hto_ρc (hrad_contract (ρ_c • e₀) hR_ρc.le)))

/-- Vertical grounding in any chamber `c_lo ≤ fwRad ≤ c_hi` when `1 + 1/64 ≤ c_lo`, where
`fwRad = fwR` is `t`-independent. -/
private lemma fw_chamber_vertical_ground {c_lo c_hi : ℝ} (hlo : 1 + 1 / 64 ≤ c_lo)
    (t_end : unitInterval) (w : CappedCylinder (Set.univ : Set Euc4))
    (hw_lo : c_lo ≤ fwRad w) (hw_hi : fwRad w ≤ c_hi) :
    mkCyl w.1.1 t_end ∈
      connectedComponentIn {z : CappedCylinder (Set.univ : Set Euc4) |
        c_lo ≤ fwRad z ∧ fwRad z ≤ c_hi} w := by
  have hR_ge : 1 + 1 / 64 ≤ fwR w.1.1 :=
    hlo.trans (hw_lo.trans (fwRadFun_le_fwR w.1.1 (w.1.2 : ℝ)))
  have hconst : ∀ τ : ℝ, fwRadFun w.1.1 τ = fwRad w := fun τ => by
    change fwRadFun w.1.1 τ = fwRadFun w.1.1 (w.1.2 : ℝ)
    rw [fwRadFun_eq_fwR_of_gt w.1.1 τ hR_ge, fwRadFun_eq_fwR_of_gt w.1.1 (w.1.2 : ℝ) hR_ge]
  let t0 : ℝ := (w.1.2 : ℝ)
  let t1 : ℝ := (t_end : ℝ)
  have ht_Icc : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * t0 + s * t1 ∈ Icc (0 : ℝ) 1 := fun s ⟨hs0, hs1⟩ =>
    ⟨by nlinarith [w.1.2.2.1, t_end.2.1], by nlinarith [w.1.2.2.2, t_end.2.2]⟩
  let γ : ℝ → CappedCylinder (Set.univ : Set Euc4) := fun s =>
    mkCyl w.1.1 ⟨max 0 (min 1 ((1 - s) * t0 + s * t1)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  refine mem_connectedComponentIn_of_curve γ
    (continuousOn_mkCyl continuous_const
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)))
    (fun s _ => ?_) ?_ ?_
  · change c_lo ≤ fwRadFun w.1.1 _ ∧ fwRadFun w.1.1 _ ≤ c_hi
    rw [hconst]
    exact ⟨hw_lo, hw_hi⟩
  · apply Subtype.ext; apply Prod.ext; · rfl
    · apply Subtype.ext
      change max 0 (min 1 ((1 - 0) * t0 + 0 * t1)) = t0
      rw [sub_zero, one_mul, zero_mul, add_zero, clamp_eq_self_of_mem w.1.2.2]
  · apply Subtype.ext; apply Prod.ext; · rfl
    · apply Subtype.ext
      change max 0 (min 1 ((1 - 1) * t0 + 1 * t1)) = t1
      rw [sub_self, zero_mul, zero_add, one_mul, clamp_eq_self_of_mem t_end.2]

/-- Grounding of the adjacent ascending chamber `c₀ ≤ fwRad ≤ c₁` at the top boundary. -/
private lemma fw_second_chamber_grounded_top {c₀ c₁ : ℝ}
    (hc₁_lo : 2 - 1 / 6400 < c₁)
    (w : CappedCylinder (Set.univ : Set Euc4))
    (hw_lo : c₀ ≤ fwRad w) (hw_hi : fwRad w ≤ c₁) :
    (connectedComponentIn {z : CappedCylinder (Set.univ : Set Euc4) |
        c₀ ≤ fwRad z ∧ fwRad z ≤ c₁} w ∩
      Set.range (cappedTop (Set.univ : Set Euc4))).Nonempty := by
  let K : Set (CappedCylinder (Set.univ : Set Euc4)) := {z | c₀ ≤ fwRad z ∧ fwRad z ≤ c₁}
  have hvert_top : ∀ y : CappedCylinder (Set.univ : Set Euc4),
      y ∈ K → fwB (fwU y.1.1) * fwPsi y.1.1 = 0 →
      (connectedComponentIn K y ∩ Set.range (cappedTop (Set.univ : Set Euc4))).Nonempty := by
    intro y hy hzero
    have hconst : ∀ τ : ℝ, fwRadFun y.1.1 τ = fwRad y := fun τ => by
      change fwRadFun y.1.1 τ = fwRadFun y.1.1 (y.1.2 : ℝ)
      unfold fwRadFun
      have h1 : fwA τ * fwB (fwU y.1.1) * fwPsi y.1.1 = 0 := by
        rw [mul_assoc, hzero, mul_zero]
      have h2 : fwA (y.1.2 : ℝ) * fwB (fwU y.1.1) * fwPsi y.1.1 = 0 := by
        rw [mul_assoc, hzero, mul_zero]
      rw [h1, h2]
    let t0 : ℝ := (y.1.2 : ℝ)
    have ht_Icc : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * t0 + s ∈ Icc (0 : ℝ) 1 := fun s ⟨hs0, hs1⟩ =>
      ⟨by nlinarith [y.1.2.2.1], by nlinarith [y.1.2.2.2]⟩
    let γ : ℝ → CappedCylinder (Set.univ : Set Euc4) := fun s =>
      mkCyl y.1.1 ⟨max 0 (min 1 ((1 - s) * t0 + s)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have hmem : mkCyl y.1.1 1 ∈ connectedComponentIn K y :=
      mem_connectedComponentIn_of_curve γ
        (continuousOn_mkCyl continuous_const
          (((continuous_const.sub continuous_id).mul continuous_const).add continuous_id))
        (fun s _ => by change c₀ ≤ fwRadFun y.1.1 _ ∧ fwRadFun y.1.1 _ ≤ c₁; rw [hconst]; exact hy)
        (by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext
            change max 0 (min 1 ((1 - 0) * t0 + 0)) = t0
            rw [sub_zero, one_mul, add_zero, clamp_eq_self_of_mem y.1.2.2])
        (by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext; simp [γ, mkCyl])
    refine ⟨mkCyl y.1.1 1, hmem, ⟨⟨y.1.1, trivial⟩, ?_⟩⟩
    apply Subtype.ext; apply Prod.ext <;> rfl
  by_cases hBP : fwB (fwU w.1.1) * fwPsi w.1.1 = 0
  · exact hvert_top w ⟨hw_lo, hw_hi⟩ hBP
  · have hBne : fwB (fwU w.1.1) ≠ 0 := fun h => hBP (by rw [h, zero_mul])
    have hu_gt : -1 < fwU w.1.1 := by
      by_contra hle; push Not at hle; exact hBne (fwB_zero_of_le_neg_one hle)
    have hu_lt : fwU w.1.1 < 1 := by
      by_contra hge; push Not at hge; exact hBne (fwB_zero_of_one_le hge)
    have hR_gt : 1 - 1 / 64 < fwR w.1.1 := by unfold fwU at hu_gt; linarith
    have hR_lt : fwR w.1.1 < 1 + 1 / 64 := by unfold fwU at hu_lt; linarith
    have hρ_gt : (1 / 2 : ℝ) < ‖w.1.1‖ := by
      have hsq : (1 / 2 : ℝ) ^ 2 < ‖w.1.1‖ ^ 2 := by
        have := fwR_sq w.1.1
        nlinarith only [hR_gt, this]
      nlinarith only [hsq, norm_nonneg w.1.1]
    set ρ : ℝ := ‖w.1.1‖
    set e₀ : Euc4 := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    obtain ⟨γ_sph, hγ_cont, hγ0, hγ1, hγ_norm, _, hγ_x0⟩ :=
      exists_spherical_arc_e0 w.1.1 (by linarith) (-1) (Or.inr rfl)
    let y_neg : CappedCylinder (Set.univ : Set Euc4) := mkCyl ((-ρ) • e₀) w.1.2
    have hto_neg : y_neg ∈ connectedComponentIn K w := by
      let Γ : ℝ → CappedCylinder (Set.univ : Set Euc4) := fun s => mkCyl (γ_sph s) w.1.2
      have hΓ_cont : ContinuousOn Γ (Icc (0 : ℝ) 1) :=
        ((hγ_cont.prodMk continuous_const).subtype_mk _).continuousOn
      refine mem_connectedComponentIn_of_curve Γ hΓ_cont (fun s hs => ?_) ?_ ?_
      · change c₀ ≤ fwRadFun (γ_sph s) (w.1.2 : ℝ) ∧ fwRadFun (γ_sph s) (w.1.2 : ℝ) ≤ c₁
        have hn : ‖γ_sph s‖ = ‖w.1.1‖ := hγ_norm s hs
        have hR_eq : fwR (γ_sph s) = fwR w.1.1 := fwR_eq_of_norm_eq hn
        have hU_eq : fwU (γ_sph s) = fwU w.1.1 := by unfold fwU; rw [hR_eq]
        have hP_le : fwPsi (γ_sph s) ≤ fwPsi w.1.1 := fwPsi_mono_of_norm_eq hn (hγ_x0 rfl s hs)
        have hAB_nn : 0 ≤ fwA (w.1.2 : ℝ) * fwB (fwU w.1.1) :=
          mul_nonneg (by linarith [(fwA_bounds (w.1.2 : ℝ)).1]) (fwB_bounds _).1
        have hge_w : fwRad w ≤ fwRadFun (γ_sph s) (w.1.2 : ℝ) := by
          change fwRadFun w.1.1 (w.1.2 : ℝ) ≤ fwRadFun (γ_sph s) (w.1.2 : ℝ)
          unfold fwRadFun
          rw [hR_eq, hU_eq]
          have hmul : fwA (w.1.2 : ℝ) * fwB (fwU w.1.1) * fwPsi (γ_sph s) ≤
              fwA (w.1.2 : ℝ) * fwB (fwU w.1.1) * fwPsi w.1.1 :=
            mul_le_mul_of_nonneg_left hP_le hAB_nn
          linarith
        refine ⟨hw_lo.trans hge_w, (fwRadFun_le_fwR _ _).trans ?_⟩
        rw [hR_eq]
        linarith
      · apply Subtype.ext; apply Prod.ext; · exact hγ0
        · rfl
      · apply Subtype.ext; apply Prod.ext
        · simpa [Γ, y_neg, mkCyl, ρ, e₀] using hγ1
        · rfl
    have hy_mem : y_neg ∈ K := connectedComponentIn_subset K w hto_neg
    have hy_zero : fwB (fwU y_neg.1.1) * fwPsi y_neg.1.1 = 0 := by
      change fwB (fwU ((-ρ) • e₀)) * fwPsi ((-ρ) • e₀) = 0
      rw [fwPsi_neg_axis (by linarith), mul_zero]
    obtain ⟨z, hz_comp, hz_top⟩ := hvert_top y_neg hy_mem hy_zero
    exact ⟨z, connectedComponentIn_trans_A1 hto_neg hz_comp, hz_top⟩

/-- Sard selection of regular cuts `c k ∈ (k + 1 - 1/6400, k + 1 + 1/6400)` simultaneously
regular for `fwRad` on the interior, bottom, and top. -/
private lemma exists_fw_regular_cuts :
    ∃ c : ℕ → ℝ,
      (∀ k : ℕ, c k ∈ Set.Ioo ((k : ℝ) + 1 - 1 / 6400) ((k : ℝ) + 1 + 1 / 6400)) ∧
      StrictMono c ∧
      (∀ k : ℕ, c k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4)) ∧
      (∀ k : ℕ, c k + 1 / 4 ≤ c (k + 1)) ∧
      (∀ (k : ℕ) (w : CappedInterior (Set.univ : Set Euc4)), fwRad w.1 = c k →
        ¬ IsCriticalPt 5 (fwRad ∘ Subtype.val) w) ∧
      (∀ (k : ℕ) (x : Euc4), fwRad (cappedBottom (Set.univ : Set Euc4) x) = c k →
        ¬ IsCriticalPt 4 (fwRad ∘ cappedBottom (Set.univ : Set Euc4)) x) ∧
      (∀ (k : ℕ) (u : (⟨Set.univ, isOpen_univ⟩ : TopologicalSpace.Opens Euc4)),
        fwRad (cappedTop (Set.univ : Set Euc4) u) = c k →
        ¬ IsCriticalPt 4
          (fun v : (⟨Set.univ, isOpen_univ⟩ : TopologicalSpace.Opens Euc4) =>
            fwRad (cappedTop (Set.univ : Set Euc4) v)) u) := by
  let g_int : CappedInterior (Set.univ : Set Euc4) → ℝ := fwRad ∘ Subtype.val
  let g_bot : Euc4 → ℝ := fwRad ∘ cappedBottom (Set.univ : Set Euc4)
  let g_top : (⟨Set.univ, isOpen_univ⟩ : TopologicalSpace.Opens Euc4) → ℝ :=
    fun v => fwRad (cappedTop (Set.univ : Set Euc4) v)
  have hg_int : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ g_int := fwRad_contMDiff_int
  have hg_bot : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ g_bot :=
    (fwRadFun_const_t_contDiff 0).contMDiff
  have hg_top : ContMDiff (𝓘(ℝ, Euc4)) 𝓘(ℝ, ℝ) ∞ g_top :=
    (fwRadFun_const_t_contDiff 1).contMDiff.comp contMDiff_subtype_val
  let bad : Set ℝ :=
    (g_int '' {w | IsCriticalPt 5 g_int w}) ∪
    (g_bot '' {x | IsCriticalPt 4 g_bot x}) ∪
    (g_top '' {u | IsCriticalPt 4 g_top u})
  have hbad_zero : volume bad = 0 :=
    measure_union_null
      (measure_union_null
        (volume_criticalValues_manifold_eq_zero hg_int)
        (volume_criticalValues_manifold_eq_zero hg_bot))
      (volume_criticalValues_manifold_eq_zero hg_top)
  have hpick : ∀ k : ℕ,
      ∃ ck ∈ Set.Ioo ((k : ℝ) + 1 - 1 / 6400) ((k : ℝ) + 1 + 1 / 6400), ck ∉ bad := by
    intro k
    have hne : volume (Set.Ioo ((k : ℝ) + 1 - 1 / 6400) ((k : ℝ) + 1 + 1 / 6400)) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero volume (Set.nonempty_Ioo.mpr (by linarith))
    have hnot : ¬ Set.Ioo ((k : ℝ) + 1 - 1 / 6400) ((k : ℝ) + 1 + 1 / 6400) ⊆ bad :=
      fun hsub => hne (measure_mono_null hsub hbad_zero)
    exact Set.not_subset.mp hnot
  choose c hc_Ioo hc_not using hpick
  have hc_step : ∀ k : ℕ, c k + 1 / 4 ≤ c (k + 1) := fun k => by
    have h1 := (hc_Ioo k).2
    have h2 := (hc_Ioo (k + 1)).1
    push_cast at h2
    linarith
  have hc_mono : StrictMono c :=
    strictMono_nat_of_lt_succ fun k => by linarith [hc_step k]
  have hc_std : ∀ k : ℕ, c k ∈ Set.Ioo ((k : ℝ) + 3 / 4) ((k : ℝ) + 5 / 4) := fun k =>
    ⟨by linarith [(hc_Ioo k).1], by linarith [(hc_Ioo k).2]⟩
  refine ⟨c, hc_Ioo, hc_mono, hc_std, hc_step, ?_, ?_, ?_⟩
  · intro k w hw hc; exact hc_not k (Or.inl (Or.inl ⟨w, hc, hw⟩))
  · intro k x hx hc; exact hc_not k (Or.inl (Or.inr ⟨x, hc, hx⟩))
  · intro k u hu hc; exact hc_not k (Or.inr ⟨u, hc, hu⟩)

end ChamberGeometry

/-! ## Section 4: Prepared Source, Unconditional Refutation, and Leveled-Trade Non-Vacuity -/

section MainResults

/-- Concrete prepared `WallTrappedSelfIndexedStructure` on `CappedCylinder (Set.univ : Set Euc4)`
realizing S1B's chamber-merging countermodel: `W2No05`, `W2CapFreeSlabs5D`,
`W2LocalDistinctCriticalHeights5D`, and two clopen bottom colors merged inside `slabWindow S 0 0`. -/
theorem exists_fw_countermodel_source_A1 :
    ∃ (S : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
      (_ : CappedBoundaryCollarData5D S),
      S.Wctrl = a2Euc4Wctrl ∧
      S.r_sm = fwRad ∧
      W2No05 S.toBoundedSpread ∧
      W2CapFreeSlabs5D S ∧
      W2LocalDistinctCriticalHeights5D S ∧
      ∃ (p : CappedInterior (Set.univ : Set Euc4)) (_ : p.1 ∈ slabWindow S 0 0)
        (Q : Set {x : Euc4 // cappedBottom (Set.univ : Set Euc4) x ∈ slabWindow S 0 0}),
        IsClopen Q ∧
        ∃ (x y : {x : Euc4 // cappedBottom (Set.univ : Set Euc4) x ∈ slabWindow S 0 0}),
          x ∈ Q ∧ y ∉ Q ∧
          (⟨cappedBottom (Set.univ : Set Euc4) y.1, y.2⟩ : slabWindow S 0 0) ∈
            connectedComponent (⟨cappedBottom (Set.univ : Set Euc4) x.1, x.2⟩ : slabWindow S 0 0) := by
  obtain ⟨c, hc_Ioo, hc_mono, hc_std, hc_step, hreg_int, hreg_bot, hreg_top⟩ :=
    exists_fw_regular_cuts
  let V₀' : Set (CappedCylinder (Set.univ : Set Euc4)) := {w | (w.1.2 : ℝ) < 1 / 4}
  let V₁' : Set (CappedCylinder (Set.univ : Set Euc4)) := {w | (3 / 4 : ℝ) < (w.1.2 : ℝ)}
  have ht_cont : Continuous (fun w : CappedCylinder (Set.univ : Set Euc4) => (w.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hV₀'_open : IsOpen V₀' := isOpen_Iio.preimage ht_cont
  have hV₁'_open : IsOpen V₁' := isOpen_Ioi.preimage ht_cont
  have hV₀₁'_disj : Disjoint V₀' V₁' := Set.disjoint_left.mpr fun w h0 h1 => by
    change (w.1.2 : ℝ) < 1 / 4 at h0
    change (3 / 4 : ℝ) < (w.1.2 : ℝ) at h1
    linarith
  have hM₀_V₀' : Set.range (cappedBottom (Set.univ : Set Euc4)) ⊆ V₀' := by
    rintro _ ⟨x, rfl⟩; change (0 : ℝ) < 1 / 4; norm_num
  have hM₁_V₁' : Set.range (cappedTop (Set.univ : Set Euc4)) ⊆ V₁' := by
    rintro _ ⟨u, rfl⟩; change (3 / 4 : ℝ) < 1; norm_num
  have hV₁'_sub : V₁' ⊆ {w : CappedCylinder (Set.univ : Set Euc4) | 0 < (w.1.2 : ℝ) ∧ w.1.1 ∈ Set.univ} :=
    fun w hw => ⟨by change (3 / 4 : ℝ) < (w.1.2 : ℝ) at hw; linarith, trivial⟩
  have hr_indep_bot : ∀ w ∈ V₀', fwRad w = fwRad (cappedBottom (Set.univ : Set Euc4) w.1.1) := by
    intro w hw
    change (w.1.2 : ℝ) < 1 / 4 at hw
    change fwRadFun w.1.1 (w.1.2 : ℝ) = fwRadFun w.1.1 0
    unfold fwRadFun
    rw [fwA_eq_half_of_le hw.le, fwA_eq_half_of_le (by norm_num)]
  have hr_indep_top : ∀ w ∈ V₁', ∀ hwU : w.1.1 ∈ (Set.univ : Set Euc4),
      fwRad w = fwRad (cappedTop (Set.univ : Set Euc4) ⟨w.1.1, hwU⟩) := by
    intro w hw _
    change (3 / 4 : ℝ) < (w.1.2 : ℝ) at hw
    change fwRadFun w.1.1 (w.1.2 : ℝ) = fwRadFun w.1.1 1
    unfold fwRadFun
    rw [fwA_eq_two_of_ge hw.le, fwA_eq_two_of_ge (by norm_num)]
  have hc₀ := hc_Ioo 0
  simp only [Nat.cast_zero, zero_add] at hc₀
  have hCF :
      ((∀ w : CappedCylinder (Set.univ : Set Euc4), fwRad w ≤ c 0 →
        (connectedComponentIn {z : CappedCylinder (Set.univ : Set Euc4) | fwRad z ≤ c 0} w ∩
          Set.range (cappedBottom (Set.univ : Set Euc4))).Nonempty) ∧
        (∀ (k : ℕ) (w : CappedCylinder (Set.univ : Set Euc4)), c (2 * k + 1) ≤ fwRad w →
          fwRad w ≤ c (2 * k + 2) →
          (connectedComponentIn {z : CappedCylinder (Set.univ : Set Euc4) |
            c (2 * k + 1) ≤ fwRad z ∧ fwRad z ≤ c (2 * k + 2)} w ∩
            Set.range (cappedBottom (Set.univ : Set Euc4))).Nonempty) ∧
        (∀ (k : ℕ) (w : CappedCylinder (Set.univ : Set Euc4)), c (2 * k) ≤ fwRad w →
          fwRad w ≤ c (2 * k + 1) →
          (connectedComponentIn {z : CappedCylinder (Set.univ : Set Euc4) |
            c (2 * k) ≤ fwRad z ∧ fwRad z ≤ c (2 * k + 1)} w ∩
            Set.range (cappedTop (Set.univ : Set Euc4))).Nonempty)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      exact ⟨cappedBottom (Set.univ : Set Euc4) 0,
        fw_first_chamber_connected_to_origin hc₀.1 hc₀.2 w hw, ⟨0, rfl⟩⟩
    · intro k w hlo hhi
      have hc_lo : 1 + 1 / 64 ≤ c (2 * k + 1) := by
        have hk := (hc_Ioo (2 * k + 1)).1
        have hnat : (2 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show 2 ≤ 2 * k + 1 + 1 by omega)
        linarith
      refine ⟨mkCyl w.1.1 0, fw_chamber_vertical_ground hc_lo 0 w hlo hhi, ⟨w.1.1, ?_⟩⟩
      apply Subtype.ext; apply Prod.ext <;> rfl
    · intro k w hlo hhi
      rcases k with _ | k'
      · have hc₁ := (hc_Ioo 1).1
        simp only [Nat.cast_one] at hc₁
        exact fw_second_chamber_grounded_top (by linarith) w hlo hhi
      · have hc_lo : 1 + 1 / 64 ≤ c (2 * (k' + 1)) := by
          have hk := (hc_Ioo (2 * (k' + 1))).1
          have hnat : (3 : ℝ) ≤ ((2 * (k' + 1) : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show 3 ≤ 2 * (k' + 1) + 1 by omega)
          linarith
        refine ⟨mkCyl w.1.1 1, fw_chamber_vertical_ground hc_lo 1 w hlo hhi, ⟨⟨w.1.1, trivial⟩, ?_⟩⟩
        apply Subtype.ext; apply Prod.ext <;> rfl
  obtain ⟨S, C, hW, hr, hcut, hNo05, hcap, hd⟩ :=
    exists_w2_trade_no05_capFree_wallTrapped_of_radial_5d
      (isOpen_univ : IsOpen (Set.univ : Set Euc4)) a2Euc4EndData a2Euc4Equiv
      a2Euc4Wctrl a2Euc4Delta_le fwRad c (cappedHeight (Set.univ : Set Euc4)) V₀' V₁'
      fwRad_contMDiff_cyl fwRad_contMDiff_int fwRad_close fwRad_proper
      (contMDiff_cappedHeight_cylinder isOpen_univ)
      (contMDiff_cappedHeight_interior (Set.univ : Set Euc4))
      hV₀'_open hV₁'_open hV₀₁'_disj hM₀_V₀' hM₁_V₁' hV₁'_sub
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
      (fun w => w.2) hr_indep_bot hr_indep_top
      hc_mono hc_std hc_step hreg_int hreg_bot hreg_top hCF
  have hslab_eq : slabWindow S 0 0 = {z : CappedCylinder (Set.univ : Set Euc4) | fwRad z ≤ c 0} := by
    ext z
    simp [slabWindow, hr, hcut]
  -- Interior point `p = (0, 1/2)` in `slabWindow S 0 0`.
  let p_int : CappedInterior (Set.univ : Set Euc4) :=
    ⟨mkCyl 0 ⟨1 / 2, by norm_num, by norm_num⟩, by change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num⟩
  have hp_mem : p_int.1 ∈ slabWindow S 0 0 := by
    rw [hslab_eq]
    change fwRadFun 0 (1 / 2) ≤ c 0
    rw [fwRadFun_zero]
    linarith [hc₀.1]
  -- Clopen bottom color `Q = {x | fwU x < 1/8}` avoiding the sphere `fwU x = 1/8`.
  let B0 := {x : Euc4 // cappedBottom (Set.univ : Set Euc4) x ∈ slabWindow S 0 0}
  have hno_eighth : ∀ x : B0, fwU x.1 ≠ 1 / 8 := by
    intro x heq
    have hx_le : fwRadFun x.1 0 ≤ c 0 := by
      have h : fwRad (cappedBottom (Set.univ : Set Euc4) x.1) ≤ c 0 :=
        (Set.ext_iff.mp hslab_eq _).mp x.2
      simpa [fwRad, cappedBottom] using h
    have h1 := (fwRadFun_le_iff x.1 0 (c 0)).mp hx_le
    rw [heq, fwA_eq_half_of_le (by norm_num), fwB_one_eighth] at h1
    have hP := (fwPsi_bounds x.1).2
    linarith [hc₀.2]
  let Q : Set B0 := {x : B0 | fwU x.1 < 1 / 8}
  have hfwU_cont : Continuous (fun x : B0 => fwU x.1) :=
    fwU_contDiff.continuous.comp continuous_subtype_val
  have hQ_open : IsOpen Q := isOpen_Iio.preimage hfwU_cont
  have hQ_eq_le : Q = {x : B0 | fwU x.1 ≤ 1 / 8} := by
    ext x
    constructor
    · intro hlt; exact le_of_lt (show fwU x.1 < 1 / 8 from hlt)
    · intro hle
      exact lt_of_le_of_ne (show fwU x.1 ≤ 1 / 8 from hle) (hno_eighth x)
  have hQ_closed : IsClosed Q := by
    rw [hQ_eq_le]
    exact isClosed_Iic.preimage hfwU_cont
  have hQ_clopen : IsClopen Q := ⟨hQ_closed, hQ_open⟩
  -- Witness `x0 = 0 ∈ Q`.
  have hx0_mem : cappedBottom (Set.univ : Set Euc4) (0 : Euc4) ∈ slabWindow S 0 0 := by
    rw [hslab_eq]
    change fwRadFun 0 0 ≤ c 0
    rw [fwRadFun_zero]
    linarith [hc₀.1]
  let x0 : B0 := ⟨0, hx0_mem⟩
  have hx0_Q : x0 ∈ Q := by
    change fwU 0 < 1 / 8
    unfold fwU
    rw [fwR_zero]
    norm_num
  -- Witness `y0 = ρ_out • e₀ ∉ Q` with `fwU y0 = 1/3`.
  let ρ_out : ℝ := Real.sqrt ((1 + (1 / 3 : ℝ) / 64) ^ 2 - 1 / 100)
  have hρout_nn : 0 ≤ ρ_out := Real.sqrt_nonneg _
  have hρout_sq : ρ_out ^ 2 = (1 + (1 / 3 : ℝ) / 64) ^ 2 - 1 / 100 :=
    Real.sq_sqrt (by norm_num)
  have hρout_gt : (1 / 2 : ℝ) < ρ_out := by
    have h1 : (1 / 2 : ℝ) ^ 2 < ρ_out ^ 2 := by rw [hρout_sq]; norm_num
    nlinarith only [h1, hρout_nn]
  let y_vec : Euc4 := ρ_out • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hy_R : fwR y_vec = 1 + (1 / 3 : ℝ) / 64 := by
    unfold fwR
    have hn : ‖y_vec‖ = ρ_out := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), fw_norm_single_e0, mul_one]
    rw [hn, hρout_sq, sub_add_cancel, Real.sqrt_sq (by norm_num)]
  have hy_U : fwU y_vec = 1 / 3 := by
    unfold fwU
    rw [hy_R]
    ring
  have hy_mem : cappedBottom (Set.univ : Set Euc4) y_vec ∈ slabWindow S 0 0 := by
    rw [hslab_eq]
    change fwRadFun y_vec 0 ≤ c 0
    rw [fwRadFun_le_iff, hy_U, fwA_eq_half_of_le (by norm_num),
      fwB_eq_one_of_Icc (by norm_num) (by norm_num),
      fwPsi_pos_axis (by linarith)]
    linarith [hc₀.1]
  let y0 : B0 := ⟨y_vec, hy_mem⟩
  have hy0_notQ : y0 ∉ Q := by
    change ¬ fwU y_vec < 1 / 8
    rw [hy_U]
    norm_num
  -- Both `x0` and `y0` connect to `cappedBottom _ 0` inside `slabWindow S 0 0`.
  have hjoin_compIn :
      cappedBottom (Set.univ : Set Euc4) y0.1 ∈
        connectedComponentIn (slabWindow S 0 0) (cappedBottom (Set.univ : Set Euc4) x0.1) := by
    change cappedBottom (Set.univ : Set Euc4) y_vec ∈
      connectedComponentIn (slabWindow S 0 0) (cappedBottom (Set.univ : Set Euc4) 0)
    rw [hslab_eq]
    have hy_to_0 :
        cappedBottom (Set.univ : Set Euc4) 0 ∈
          connectedComponentIn {z : CappedCylinder (Set.univ : Set Euc4) | fwRad z ≤ c 0}
            (cappedBottom (Set.univ : Set Euc4) y_vec) :=
      fw_first_chamber_connected_to_origin hc₀.1 hc₀.2 _ ((Set.ext_iff.mp hslab_eq _).mp hy_mem)
    exact connectedComponentIn_symm_A1 ((Set.ext_iff.mp hslab_eq _).mp hy_mem) hy_to_0
  have hjoin :
      (⟨cappedBottom (Set.univ : Set Euc4) y0.1, y0.2⟩ : slabWindow S 0 0) ∈
        connectedComponent
          (⟨cappedBottom (Set.univ : Set Euc4) x0.1, x0.2⟩ : slabWindow S 0 0) :=
    mem_connectedComponent_subtype_of_compIn hjoin_compIn
  exact ⟨S, C, hW, hr, hNo05, hcap, hd, p_int, hp_mem, Q, hQ_clopen, x0, y0, hx0_Q, hy0_notQ, hjoin⟩

/-- **Unconditional compiled refutation of `W2WallTrappedOneFourTrade5D`** (Decision 14a). -/
theorem not_w2WallTrappedOneFourTrade5D_A1 : ¬ W2WallTrappedOneFourTrade5D := by
  obtain ⟨S, C, hW, _, hNo05, hcap, hd, p, hp, Q, hQ, x, y, hx, hy, hjoin⟩ :=
    exists_fw_countermodel_source_A1
  exact w2_not_wallTrappedOneFourTrade_of_euc4_model S C hW hNo05 hcap hd p hp Q hQ x y hx hy hjoin

/-- **Decision 8/9/17 non-vacuity witness of the input type of `W2PreparedLeveledTrade5D`**,
carrying an actual index-1 critical point at level `1` (so the input is genuinely non-pure-2/3
and cannot be discharged trivially by `w2_leveledTrade_of_already_pure23`). -/
theorem w2PreparedLeveledTrade5D_input_nonvacuous_A1 :
    ∃ (S : WallTrappedSelfIndexedStructure (isOpen_univ : IsOpen (Set.univ : Set Euc4))
        a2Euc4EndData a2Euc4Equiv a2Euc4Delta)
      (_ : CappedBoundaryCollarData5D S),
      (∀ t : HalfLine, a2Euc4Delta t ≤ 1 / 8) ∧
      W2No05 S.toBoundedSpread ∧
      W2CapFreeSlabs5D S ∧
      HasControlledEndPaths5D S.toBoundedSpread 1 ∧
      W2SameLevel S.toBoundedSpread ∧
      ∃ p : CappedInterior (Set.univ : Set Euc4),
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧
        (S.critIdx p).1 = 1 ∧
        S.F_self p.1 = 1 := by
  obtain ⟨S₀, C₀, hW₀, _, hNo05₀, hcap₀, _, p_int, hp_mem, Q, hQ, x, y, hx, hy, hjoin⟩ :=
    exists_fw_countermodel_source_A1
  obtain ⟨S, C, hW, hr, hcut, _, hidx, hcrit, hSame⟩ := w2WallTrappedSameLevel5D_A1 S₀ C₀ hNo05₀
  have hNo05 : W2No05 S.toBoundedSpread := by
    intro q hq
    change IsCriticalPt 5 (S.F_self ∘ Subtype.val) q at hq
    change (S.critIdx q).1 ≠ 0 ∧ (S.critIdx q).1 ≠ 5
    rw [hidx]
    exact hNo05₀ q ((hcrit q).mp hq)
  have hcap : W2CapFreeSlabs5D S := by
    unfold W2CapFreeSlabs5D at hcap₀ ⊢
    rw [hr, hcut]
    exact hcap₀
  have hend : HasControlledEndPaths5D S.toBoundedSpread 1 :=
    w2_tradeCounter_euc4_controlledEndPaths S.toBoundedSpread (hW.trans hW₀)
  have hslab_eq : slabWindow S 0 0 = slabWindow S₀ 0 0 := by
    ext z; simp [slabWindow, hr, hcut]
  -- `S` must have an index-1 critical point in `slabWindow S 0 0`, since `Q` merges there.
  have hex_idx1 : ∃ p : CappedInterior (Set.univ : Set Euc4),
      IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ (S.critIdx p).1 = 1 := by
    by_contra hno1
    push Not at hno1
    let Q' : Set {z : Euc4 // cappedBottom (Set.univ : Set Euc4) z ∈ slabWindow S 0 0} :=
      {z | (⟨z.1, hslab_eq ▸ z.2⟩ :
        {z : Euc4 // cappedBottom (Set.univ : Set Euc4) z ∈ slabWindow S₀ 0 0}) ∈ Q}
    let eB : {z : Euc4 // cappedBottom (Set.univ : Set Euc4) z ∈ slabWindow S 0 0} ≃ₜ
        {z : Euc4 // cappedBottom (Set.univ : Set Euc4) z ∈ slabWindow S₀ 0 0} :=
      { toFun := fun z => ⟨z.1, hslab_eq ▸ z.2⟩
        invFun := fun z => ⟨z.1, hslab_eq.symm ▸ z.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have hQ'_clopen : IsClopen Q' :=
      ⟨hQ.1.preimage eB.continuous, hQ.2.preimage eB.continuous⟩
    obtain ⟨E, hE, hE_iff⟩ := w2_wallTrapped_bottom_color_extends_of_no1 S C (n := 0) (R := 0)
      (by simp) p_int (hslab_eq.symm ▸ hp_mem) (fun q hq _ => hno1 q hq) Q' hQ'_clopen
    let eW : slabWindow S₀ 0 0 ≃ₜ slabWindow S 0 0 :=
      { toFun := fun z => ⟨z.1, hslab_eq.symm ▸ z.2⟩
        invFun := fun z => ⟨z.1, hslab_eq ▸ z.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    let E₀ : Set (slabWindow S₀ 0 0) := eW ⁻¹' E
    have hE₀ : IsClopen E₀ := ⟨hE.1.preimage eW.continuous, hE.2.preimage eW.continuous⟩
    have hxE₀ : (⟨cappedBottom (Set.univ : Set Euc4) x.1, x.2⟩ : slabWindow S₀ 0 0) ∈ E₀ :=
      (hE_iff x.1 (hslab_eq.symm ▸ x.2)).mpr hx
    have hyE₀ : (⟨cappedBottom (Set.univ : Set Euc4) y.1, y.2⟩ : slabWindow S₀ 0 0) ∉ E₀ := fun h =>
      hy ((hE_iff y.1 (hslab_eq.symm ▸ y.2)).mp h)
    have hsub : connectedComponent
        (⟨cappedBottom (Set.univ : Set Euc4) x.1, x.2⟩ : slabWindow S₀ 0 0) ⊆ E₀ :=
      hE₀.connectedComponent_subset hxE₀
    exact hyE₀ (hsub hjoin)
  obtain ⟨p, hp_crit, hp_idx1⟩ := hex_idx1
  have hp_val : S.F_self p.1 = 1 := by
    have hs := hSame p hp_crit
    change S.F_self p.1 = ((S.critIdx p).1 : ℝ) at hs
    rw [hp_idx1] at hs
    simpa using hs
  exact ⟨S, C, a2Euc4Delta_le, hNo05, hcap, hend, hSame, p, hp_crit, hp_idx1, hp_val⟩

#print axioms exists_fw_countermodel_source_A1
#print axioms not_w2WallTrappedOneFourTrade5D_A1
#print axioms w2PreparedLeveledTrade5D_input_nonvacuous_A1

end MainResults

end Poincare4DModern.Outer
