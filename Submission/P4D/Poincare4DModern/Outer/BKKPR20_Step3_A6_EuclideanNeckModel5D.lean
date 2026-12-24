import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckPrimitives5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A6 Compiled Replacement for `BKKPR20_Step3_EuclideanNeckModel5D`

Modular, fast-compiling proof of the global pure Euclidean smooth neck blend theorem
`exists_euclidean_neck_blend_4d_A6` with the exact statement of
`exists_euclidean_neck_blend_4d` from `BKKPR20_Step3_EuclideanNeckModel5D.lean`.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Section 1 — Structured Context & Schedules -/

/-- Smooth schedule `β(x) = smoothTransition (2 x + 1/2)`, constant `0` on `x ≤ -1/4`
and constant `1` on `x ≥ 1/4`. -/
def neckBlendBeta_A6 (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x + 1 / 2)

lemma neckBlendBeta_A6_contDiff : ContDiff ℝ ∞ neckBlendBeta_A6 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

lemma neckBlendBeta_A6_eq_zero {x : ℝ} (hx : x ≤ -1 / 4) : neckBlendBeta_A6 x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma neckBlendBeta_A6_eq_one {x : ℝ} (hx : 1 / 4 ≤ x) : neckBlendBeta_A6 x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma neckBlendBeta_A6_bds (x : ℝ) : 0 ≤ neckBlendBeta_A6 x ∧ neckBlendBeta_A6 x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Smooth radial squash fixing `‖w‖ ≤ 21/8` and landing in `‖w‖ < 11/4 < 3`. -/
def neckSqW_A6 : Euc 2 → Euc 2 :=
  radialBallSquash (21 / 8) (11 / 4)

lemma neckSqW_A6_contDiff : ContDiff ℝ ∞ neckSqW_A6 :=
  contDiff_radialBallSquash (by norm_num) (by norm_num)

lemma neckSqW_A6_norm_lt (w : Euc 2) : ‖neckSqW_A6 w‖ < 11 / 4 :=
  mem_ball_zero_iff.mp (radialBallSquash_mem_ball (by norm_num) (by norm_num) w)

lemma neckSqW_A6_eq_self {w : Euc 2} (hw : ‖w‖ ≤ 21 / 8) : neckSqW_A6 w = w :=
  radialBallSquash_eq_self (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mpr hw)

/-- Bundled hypotheses + constructed `GL₂⁺` path and shaft lower bound for the Euclidean neck blend. -/
structure NeckBlendData_A6 where
  r_H : ℝ
  r_box : ℝ
  hrH : 0 < r_H
  hrBox : 0 < r_box
  H₀ : Euc4 → Euc4
  H₁ : Euc4 → Euc4
  hH₀_cd : ContDiffOn ℝ ∞ H₀ (Metric.ball 0 r_H)
  hH₁_cd : ContDiffOn ℝ ∞ H₁ (Metric.ball 0 r_H)
  hH₀_0 : H₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1]
  hH₁_0 : H₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1]
  P₀ : Euc 2 →L[ℝ] Euc 2
  P₁ : Euc 2 →L[ℝ] Euc 2
  hP₀_det : 0 < LinearMap.det P₀.toLinearMap
  hP₁_det : 0 < LinearMap.det P₁.toLinearMap
  Bx₀ : Euc 2
  Bx₁ : Euc 2
  Bt₀ : Euc 2
  Bt₁ : Euc 2
  K₀ : Euc 2 →L[ℝ] Euc 2
  K₁ : Euc 2 →L[ℝ] Euc 2
  a₀ : ℝ
  a₁ : ℝ
  b₀ : ℝ
  b₁ : ℝ
  c₀ : ℝ
  c₁ : ℝ
  ha₀ : 0 < a₀
  ha₁ : 0 < a₁
  hc₀ : 0 < c₀
  hc₁ : 0 < c₁
  hJ₀ : ∀ z : Euc4,
    let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
    let X := P₀ w + x₂ • Bx₀ + t • Bt₀
    fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (X, K₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t])
  hJ₁ : ∀ z : Euc4,
    let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
    let X := P₁ w + x₂ • Bx₁ + t • Bt₁
    fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (X, K₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t])
  lam₀ : ℝ
  lam₁ : ℝ
  hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1
  hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1
  cap₀ : ℝ → Euc 2 → Euc 2
  cap₁ : ℝ → Euc 2 → Euc 2
  hcap₀_cd : ∀ δ > 0, ContDiffOn ℝ ∞ (cap₀ δ) {w : Euc 2 | ‖w‖ < 3}
  hcap₁_cd : ∀ δ > 0, ContDiffOn ℝ ∞ (cap₁ δ) {w : Euc 2 | ‖w‖ < 3}
  hcap₀_rem : ∀ η > 0, ∃ δ_c > 0, ∀ δ, 0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
    ‖cap₀ δ w - δ • blendCapMap lam₀ w‖ ≤ η * δ ∧
    ‖fderiv ℝ (fun u => cap₀ δ u - δ • blendCapMap lam₀ u) w‖ ≤ η * δ
  hcap₁_rem : ∀ η > 0, ∃ δ_c > 0, ∀ δ, 0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
    ‖cap₁ δ w - δ • blendCapMap lam₁ w‖ ≤ η * δ ∧
    ‖fderiv ℝ (fun u => cap₁ δ u - δ • blendCapMap lam₁ u) w‖ ≤ η * δ
  Ppath : ℝ → Euc 2 →L[ℝ] Euc 2
  hPpath_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Ppath p.1 p.2)
  hPpath_0 : ∀ s ≤ 0, Ppath s = P₀
  hPpath_1 : ∀ s ≥ 1, Ppath s = P₁
  hPpath_bij : ∀ s, Function.Bijective (Ppath s)
  c_shaft : ℝ
  hcsh_pos : 0 < c_shaft
  hcsh_le : ∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 5 / 2 →
    c_shaft ≤ ‖Ppath (neckBlendBeta_A6 x₃)
      (blendCapMap ((1 - neckBlendBeta_A6 x₃) * lam₀ + neckBlendBeta_A6 x₃ * lam₁) w)‖

namespace NeckBlendData_A6

def lamPath (D : NeckBlendData_A6) (x : ℝ) : ℝ :=
  (1 - neckBlendBeta_A6 x) * D.lam₀ + neckBlendBeta_A6 x * D.lam₁

def P_x (D : NeckBlendData_A6) (x : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  D.Ppath (neckBlendBeta_A6 x)

def Bx_x (D : NeckBlendData_A6) (x : ℝ) : Euc 2 :=
  (1 - neckBlendBeta_A6 x) • D.Bx₀ + neckBlendBeta_A6 x • D.Bx₁

def K_x (D : NeckBlendData_A6) (x : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
  (1 - neckBlendBeta_A6 x) • D.K₀ + neckBlendBeta_A6 x • D.K₁

def a_x (D : NeckBlendData_A6) (x : ℝ) : ℝ :=
  (1 - neckBlendBeta_A6 x) * D.a₀ + neckBlendBeta_A6 x * D.a₁

def b_x (D : NeckBlendData_A6) (x : ℝ) : ℝ :=
  (1 - neckBlendBeta_A6 x) * D.b₀ + neckBlendBeta_A6 x * D.b₁

def M_B (D : NeckBlendData_A6) : ℝ :=
  1 + ‖D.Bx₀‖ + ‖D.Bx₁‖ + ‖D.Bt₀‖ + ‖D.Bt₁‖

def ε (D : NeckBlendData_A6) : ℝ :=
  min (1 / 16) (D.c_shaft / (32 * D.M_B))

def chi_m (D : NeckBlendData_A6) : ℝ → ℝ := blendBump1D_A6 D.ε (-1) (2 * D.ε)
def chi_p (D : NeckBlendData_A6) : ℝ → ℝ := blendBump1D_A6 D.ε 1 (2 * D.ε)
def chi_mw (D : NeckBlendData_A6) : ℝ → ℝ := blendBump1D_A6 D.ε (-1) (3 * D.ε)
def chi_pw (D : NeckBlendData_A6) : ℝ → ℝ := blendBump1D_A6 D.ε 1 (3 * D.ε)

def γB (D : NeckBlendData_A6) (x : ℝ) : Euc 2 :=
  (D.chi_mw x * (x + 1)) • D.Bt₀ + (D.chi_pw x * (x - 1)) • D.Bt₁

def sqH (D : NeckBlendData_A6) : Euc4 → Euc4 :=
  radialBallSquash4D (D.r_H / 2) (3 * D.r_H / 4)

def H₀g (D : NeckBlendData_A6) : Euc4 → Euc4 := D.H₀ ∘ D.sqH
def H₁g (D : NeckBlendData_A6) : Euc4 → Euc4 := D.H₁ ∘ D.sqH

def B_cyl (D : NeckBlendData_A6) : Set Euc4 :=
  {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 ∧ |z 2| ≤ 2 * D.ε ∧ |z 3| ≤ 1 + 2 * D.ε}

def B_wide (D : NeckBlendData_A6) : Set Euc4 :=
  {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 21 / 8 ∧ |z 2| ≤ 3 * D.ε ∧ |z 3| ≤ 1 + 3 * D.ε}

def Φ_lin (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4) : Euc4 :=
  let w := neckSqW_A6 (euc4ToEuc2Prod z).1
  let x₂ := z 2
  let x₃ := z 3
  let X : Euc 2 := δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w) + x₂ • D.Bx_x x₃ + D.γB x₃)
  let Y : Euc 2 := D.K_x x₃ X +
    WithLp.toLp 2 ![δ * (D.a_x x₃ * x₂), neckHeightReparam δ D.c₀ D.c₁ x₃ + δ * (D.b_x x₃ * x₂)]
  euc2ProdToEuc4 (X, Y)

def E_tot (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4) : Euc4 :=
  D.chi_m (z 3) •
      (D.H₀g (euc2ProdToEuc4 (D.cap₀ δ (neckSqW_A6 (euc4ToEuc2Prod z).1),
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) - D.Φ_lin δ z) +
    D.chi_p (z 3) •
      (D.H₁g (euc2ProdToEuc4 (D.cap₁ δ (neckSqW_A6 (euc4ToEuc2Prod z).1),
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) - D.Φ_lin δ z)

def Φ_final (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4) : Euc4 :=
  D.Φ_lin δ z + D.E_tot δ z

lemma Φ_lin_fst (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (D.Φ_lin δ z)).1 =
      δ • (D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (neckSqW_A6 (euc4ToEuc2Prod z).1)) +
        z 2 • D.Bx_x (z 3) + D.γB (z 3)) := by
  dsimp only [Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma Φ_lin_snd (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4) :
    (euc4ToEuc2Prod (D.Φ_lin δ z)).2 =
      D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1 +
        WithLp.toLp 2 ![δ * (D.a_x (z 3) * z 2),
          neckHeightReparam δ D.c₀ D.c₁ (z 3) + δ * (D.b_x (z 3) * z 2)] := by
  dsimp only [Φ_lin]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma Φ_lin_coord2 (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4) :
    (D.Φ_lin δ z) 2 =
      (D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 0 + δ * (D.a_x (z 3) * z 2) := by
  have h := congrArg (fun v : Euc 2 => v 0) (D.Φ_lin_snd δ z)
  simpa [euc4ToEuc2Prod] using h

lemma Φ_lin_coord3 (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4) :
    (D.Φ_lin δ z) 3 =
      (D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 1 +
        (neckHeightReparam δ D.c₀ D.c₁ (z 3) + δ * (D.b_x (z 3) * z 2)) := by
  have h := congrArg (fun v : Euc 2 => v 1) (D.Φ_lin_snd δ z)
  simpa [euc4ToEuc2Prod] using h

lemma M_B_pos (D : NeckBlendData_A6) : 0 < D.M_B := by
  unfold M_B; positivity

lemma ε_pos (D : NeckBlendData_A6) : 0 < D.ε :=
  lt_min (by norm_num) (div_pos D.hcsh_pos (mul_pos (by norm_num) D.M_B_pos))

lemma ε_le (D : NeckBlendData_A6) : D.ε ≤ 1 / 16 :=
  min_le_left _ _

lemma lamPath_contDiff (D : NeckBlendData_A6) : ContDiff ℝ ∞ D.lamPath :=
  ((contDiff_const.sub neckBlendBeta_A6_contDiff).mul contDiff_const).add
    (neckBlendBeta_A6_contDiff.mul contDiff_const)

lemma lamPath_bds (D : NeckBlendData_A6) (x : ℝ) : 0 ≤ D.lamPath x ∧ D.lamPath x ≤ 1 := by
  have hb := neckBlendBeta_A6_bds x
  unfold lamPath
  constructor <;> nlinarith [D.hlam₀.1, D.hlam₀.2, D.hlam₁.1, D.hlam₁.2]

lemma a_x_ge_min (D : NeckBlendData_A6) (x : ℝ) : min D.a₀ D.a₁ ≤ D.a_x x := by
  have hb := neckBlendBeta_A6_bds x
  have h1 : min D.a₀ D.a₁ ≤ D.a₀ := min_le_left _ _
  have h2 : min D.a₀ D.a₁ ≤ D.a₁ := min_le_right _ _
  unfold a_x; nlinarith

lemma norm_Bx_x_le (D : NeckBlendData_A6) (x : ℝ) : ‖D.Bx_x x‖ ≤ ‖D.Bx₀‖ + ‖D.Bx₁‖ := by
  have hb := neckBlendBeta_A6_bds x
  unfold Bx_x
  calc ‖(1 - neckBlendBeta_A6 x) • D.Bx₀ + neckBlendBeta_A6 x • D.Bx₁‖
      ≤ ‖(1 - neckBlendBeta_A6 x) • D.Bx₀‖ + ‖neckBlendBeta_A6 x • D.Bx₁‖ := norm_add_le _ _
    _ = (1 - neckBlendBeta_A6 x) * ‖D.Bx₀‖ + neckBlendBeta_A6 x * ‖D.Bx₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), abs_of_nonneg hb.1]
    _ ≤ 1 * ‖D.Bx₀‖ + 1 * ‖D.Bx₁‖ := by nlinarith [norm_nonneg D.Bx₀, norm_nonneg D.Bx₁]
    _ = ‖D.Bx₀‖ + ‖D.Bx₁‖ := by ring

lemma γB_contDiff (D : NeckBlendData_A6) : ContDiff ℝ ∞ D.γB :=
  (((blendBump1D_A6_contDiff D.ε (-1) (3 * D.ε)).mul (contDiff_id.add contDiff_const)).smul contDiff_const).add
    (((blendBump1D_A6_contDiff D.ε 1 (3 * D.ε)).mul (contDiff_id.sub contDiff_const)).smul contDiff_const)

lemma norm_γB_le (D : NeckBlendData_A6) (x : ℝ) : ‖D.γB x‖ ≤ 4 * D.ε * (‖D.Bt₀‖ + ‖D.Bt₁‖) := by
  have hε := D.ε_pos
  have h1 : ‖(D.chi_mw x * (x + 1)) • D.Bt₀‖ ≤ 4 * D.ε * ‖D.Bt₀‖ := by
    by_cases hx : 4 * D.ε ≤ |x - (-1)|
    · have hz := blendBump1D_A6_eq_zero hε (by positivity : 0 < 3 * D.ε) (by linarith : 3 * D.ε + D.ε ≤ |x - (-1)|)
      simp [chi_mw, hz]; positivity
    · push Not at hx
      have hnn : 0 ≤ D.chi_mw x := (blendBump1D_A6_bds D.ε (-1) (3 * D.ε) x).1
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      have hle1 : D.chi_mw x ≤ 1 := (blendBump1D_A6_bds D.ε (-1) (3 * D.ε) x).2
      have hsub : |x + 1| < 4 * D.ε := by simpa [sub_neg_eq_add] using hx
      calc D.chi_mw x * |x + 1| * ‖D.Bt₀‖ ≤ 1 * (4 * D.ε) * ‖D.Bt₀‖ := by gcongr
        _ = 4 * D.ε * ‖D.Bt₀‖ := by ring
  have h2 : ‖(D.chi_pw x * (x - 1)) • D.Bt₁‖ ≤ 4 * D.ε * ‖D.Bt₁‖ := by
    by_cases hx : 4 * D.ε ≤ |x - 1|
    · have hz := blendBump1D_A6_eq_zero hε (by positivity : 0 < 3 * D.ε) (by linarith : 3 * D.ε + D.ε ≤ |x - 1|)
      simp [chi_pw, hz]; positivity
    · push Not at hx
      have hnn : 0 ≤ D.chi_pw x := (blendBump1D_A6_bds D.ε 1 (3 * D.ε) x).1
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      have hle1 : D.chi_pw x ≤ 1 := (blendBump1D_A6_bds D.ε 1 (3 * D.ε) x).2
      calc D.chi_pw x * |x - 1| * ‖D.Bt₁‖ ≤ 1 * (4 * D.ε) * ‖D.Bt₁‖ := by gcongr
        _ = 4 * D.ε * ‖D.Bt₁‖ := by ring
  exact (norm_add_le _ _).trans (by linarith)

lemma bx_gamma_small (D : NeckBlendData_A6) (x₂ x₃ : ℝ) (hx₂ : |x₂| ≤ 2 * D.ε) :
    ‖x₂ • D.Bx_x x₃ + D.γB x₃‖ ≤ D.c_shaft / 8 := by
  have hε := D.ε_pos
  have h1 : ‖x₂ • D.Bx_x x₃‖ ≤ 2 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hx₂ (D.norm_Bx_x_le x₃) (norm_nonneg _) (by positivity)
  have h2 := D.norm_γB_le x₃
  have hε_MB : D.ε ≤ D.c_shaft / (32 * D.M_B) := min_le_right _ _
  have h3 : 4 * D.ε * D.M_B ≤ D.c_shaft / 8 := by
    rw [le_div_iff₀ (mul_pos (by norm_num) D.M_B_pos)] at hε_MB; linarith
  calc ‖x₂ • D.Bx_x x₃ + D.γB x₃‖ ≤ ‖x₂ • D.Bx_x x₃‖ + ‖D.γB x₃‖ := norm_add_le _ _
    _ ≤ 2 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) + 4 * D.ε * (‖D.Bt₀‖ + ‖D.Bt₁‖) := add_le_add h1 h2
    _ ≤ 4 * D.ε * D.M_B := by
        unfold M_B
        nlinarith [norm_nonneg D.Bx₀, norm_nonneg D.Bx₁, norm_nonneg D.Bt₀, norm_nonneg D.Bt₁]
    _ ≤ D.c_shaft / 8 := h3

lemma sqH_contDiff (D : NeckBlendData_A6) : ContDiff ℝ ∞ D.sqH :=
  contDiff_radialBallSquash4D (by linarith [D.hrH]) (by linarith [D.hrH])

lemma sqH_mem_ball (D : NeckBlendData_A6) (z : Euc4) : D.sqH z ∈ Metric.ball (0 : Euc4) D.r_H :=
  Metric.ball_subset_ball (by linarith [D.hrH])
    (radialBallSquash4D_mem_ball (by linarith [D.hrH]) (by linarith [D.hrH]) z)

lemma sqH_eq_self (D : NeckBlendData_A6) {z : Euc4} (hz : ‖z‖ ≤ D.r_H / 2) : D.sqH z = z :=
  radialBallSquash4D_eq_self (by linarith [D.hrH]) (by linarith [D.hrH])
    (mem_closedBall_zero_iff.mpr hz)

lemma H₀g_contDiff (D : NeckBlendData_A6) : ContDiff ℝ ∞ D.H₀g :=
  D.hH₀_cd.comp_contDiff D.sqH_contDiff D.sqH_mem_ball

lemma H₁g_contDiff (D : NeckBlendData_A6) : ContDiff ℝ ∞ D.H₁g :=
  D.hH₁_cd.comp_contDiff D.sqH_contDiff D.sqH_mem_ball

lemma B_cyl_convex (D : NeckBlendData_A6) : Convex ℝ D.B_cyl := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · have hlin : (euc4ToEuc2Prod (a • z₁ + b • z₂)).1 =
        a • (euc4ToEuc2Prod z₁).1 + b • (euc4ToEuc2Prod z₂).1 := by
      change (euc4ToEuc2ProdCLE_A6 (a • z₁ + b • z₂)).1 = _
      rw [map_add, map_smul, map_smul]; rfl
    rw [hlin]
    calc ‖a • (euc4ToEuc2Prod z₁).1 + b • (euc4ToEuc2Prod z₂).1‖
        ≤ ‖a • (euc4ToEuc2Prod z₁).1‖ + ‖b • (euc4ToEuc2Prod z₂).1‖ := norm_add_le _ _
      _ = a * ‖(euc4ToEuc2Prod z₁).1‖ + b * ‖(euc4ToEuc2Prod z₂).1‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (5 / 2) + b * (5 / 2) := by nlinarith [hz₁.1, hz₂.1]
      _ = 5 / 2 := by nlinarith
  · change |a * z₁ 2 + b * z₂ 2| ≤ 2 * D.ε
    calc |a * z₁ 2 + b * z₂ 2| ≤ |a * z₁ 2| + |b * z₂ 2| := abs_add_le _ _
      _ = a * |z₁ 2| + b * |z₂ 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (2 * D.ε) + b * (2 * D.ε) := by nlinarith [hz₁.2.1, hz₂.2.1]
      _ = 2 * D.ε := by rw [← add_mul, hab, one_mul]
  · change |a * z₁ 3 + b * z₂ 3| ≤ 1 + 2 * D.ε
    calc |a * z₁ 3 + b * z₂ 3| ≤ |a * z₁ 3| + |b * z₂ 3| := abs_add_le _ _
      _ = a * |z₁ 3| + b * |z₂ 3| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 + 2 * D.ε) + b * (1 + 2 * D.ε) := by nlinarith [hz₁.2.2, hz₂.2.2]
      _ = 1 + 2 * D.ε := by rw [← add_mul, hab, one_mul]

/-! ## Section 2 — Smoothness & Endpoint Taylor Identities -/

lemma Φ_lin_contDiff (D : NeckBlendData_A6) (δ : ℝ) : ContDiff ℝ ∞ (D.Φ_lin δ) := by
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have hbl_cd : ContDiff ℝ ∞ (fun z : Euc4 => blendCapMap (D.lamPath (z 3)) (neckSqW_A6 (euc4ToEuc2Prod z).1)) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    have hlt : ‖neckSqW_A6 (euc4ToEuc2Prod z).1‖ < 3 := lt_trans (neckSqW_A6_norm_lt _) (by norm_num)
    have hg : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => blendCapMap p.1 p.2)
        (D.lamPath (z 3), neckSqW_A6 (euc4ToEuc2Prod z).1) := contDiffAt_blendCapMap hlt
    exact hg.comp (g := fun p : ℝ × Euc 2 => blendCapMap p.1 p.2)
      (f := fun q : Euc4 => (D.lamPath (q 3), neckSqW_A6 (euc4ToEuc2Prod q).1)) z
      ((D.lamPath_contDiff.contDiffAt.comp z hz3.contDiffAt).prodMk
        (neckSqW_A6_contDiff.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff).contDiffAt))
  have hX_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
      δ • (D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (neckSqW_A6 (euc4ToEuc2Prod z).1)) +
        z 2 • D.Bx_x (z 3) + D.γB (z 3))) := by
    have hP : ContDiff ℝ ∞ (fun z : Euc4 =>
        D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (neckSqW_A6 (euc4ToEuc2Prod z).1))) :=
      D.hPpath_cd.comp ((neckBlendBeta_A6_contDiff.comp hz3).prodMk hbl_cd)
    have hBx : ContDiff ℝ ∞ (fun z : Euc4 => z 2 • D.Bx_x (z 3)) :=
      hz2.smul
        (((contDiff_const.sub (neckBlendBeta_A6_contDiff.comp hz3)).smul contDiff_const).add
         ((neckBlendBeta_A6_contDiff.comp hz3).smul contDiff_const))
    exact ((hP.add hBx).add (D.γB_contDiff.comp hz3)).const_smul δ
  have hK_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
      D.K_x (z 3) (δ • (D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (neckSqW_A6 (euc4ToEuc2Prod z).1)) +
        z 2 • D.Bx_x (z 3) + D.γB (z 3)))) := by
    have h1 := ((contDiff_const (c := (1 : ℝ))).sub (neckBlendBeta_A6_contDiff.comp hz3)).smul (D.K₀.contDiff.comp hX_cd)
    have h2 := (neckBlendBeta_A6_contDiff.comp hz3).smul (D.K₁.contDiff.comp hX_cd)
    exact h1.add h2
  have hY2_cd : ContDiff ℝ ∞ (fun z : Euc4 =>
      (WithLp.toLp 2 ![δ * (D.a_x (z 3) * z 2),
        neckHeightReparam δ D.c₀ D.c₁ (z 3) + δ * (D.b_x (z 3) * z 2)] : Euc 2)) := by
    have ha_cd : ContDiff ℝ ∞ (fun z : Euc4 => D.a_x (z 3)) :=
      ((contDiff_const.sub (neckBlendBeta_A6_contDiff.comp hz3)).mul contDiff_const).add
        ((neckBlendBeta_A6_contDiff.comp hz3).mul contDiff_const)
    have hb_cd : ContDiff ℝ ∞ (fun z : Euc4 => D.b_x (z 3)) :=
      ((contDiff_const.sub (neckBlendBeta_A6_contDiff.comp hz3)).mul contDiff_const).add
        ((neckBlendBeta_A6_contDiff.comp hz3).mul contDiff_const)
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr fun i => ?_)
    match i with
    | 0 => exact contDiff_const.mul (ha_cd.mul hz2)
    | 1 => exact ((neckHeightReparam_contDiff δ D.c₀ D.c₁).comp hz3).add (contDiff_const.mul (hb_cd.mul hz2))
  exact euc4ToEuc2ProdCLE_A6.symm.contDiff.comp (hX_cd.prodMk (hK_cd.add hY2_cd))

lemma E_tot_contDiff (D : NeckBlendData_A6) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (D.E_tot δ) := by
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have hcap0_sq : ContDiff ℝ ∞ (fun z : Euc4 => D.cap₀ δ (neckSqW_A6 (euc4ToEuc2Prod z).1)) :=
    (D.hcap₀_cd δ hδ).comp_contDiff (neckSqW_A6_contDiff.comp (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff))
      fun z => lt_trans (neckSqW_A6_norm_lt _) (by norm_num)
  have hcap1_sq : ContDiff ℝ ∞ (fun z : Euc4 => D.cap₁ δ (neckSqW_A6 (euc4ToEuc2Prod z).1)) :=
    (D.hcap₁_cd δ hδ).comp_contDiff (neckSqW_A6_contDiff.comp (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff))
      fun z => lt_trans (neckSqW_A6_norm_lt _) (by norm_num)
  have harg0 : ContDiff ℝ ∞ (fun z : Euc4 =>
      euc2ProdToEuc4 (D.cap₀ δ (neckSqW_A6 (euc4ToEuc2Prod z).1), WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) := by
    have hv : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)] : Euc 2)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
        | 0 => contDiff_const.mul hz2 | 1 => contDiff_const.mul (hz3.add contDiff_const))
    exact euc4ToEuc2ProdCLE_A6.symm.contDiff.comp (hcap0_sq.prodMk hv)
  have harg1 : ContDiff ℝ ∞ (fun z : Euc4 =>
      euc2ProdToEuc4 (D.cap₁ δ (neckSqW_A6 (euc4ToEuc2Prod z).1), WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) := by
    have hv : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)] : Euc 2)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
        | 0 => contDiff_const.mul hz2 | 1 => contDiff_const.mul (hz3.sub contDiff_const))
    exact euc4ToEuc2ProdCLE_A6.symm.contDiff.comp (hcap1_sq.prodMk hv)
  exact (((blendBump1D_A6_contDiff D.ε (-1) (2 * D.ε)).comp hz3).smul
      ((D.H₀g_contDiff.comp harg0).sub (D.Φ_lin_contDiff δ))).add
    (((blendBump1D_A6_contDiff D.ε 1 (2 * D.ε)).comp hz3).smul
      ((D.H₁g_contDiff.comp harg1).sub (D.Φ_lin_contDiff δ)))

lemma Φ_final_contDiff (D : NeckBlendData_A6) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (D.Φ_final δ) :=
  (D.Φ_lin_contDiff δ).add (D.E_tot_contDiff hδ)

lemma Φ_lin_eq_bot (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4)
    (hw : ‖(euc4ToEuc2Prod z).1‖ ≤ 21 / 8) (hz3 : |z 3 + 1| ≤ 3 * D.ε) :
    D.Φ_lin δ z = WithLp.toLp 2 ![0, 0, 0, -1] +
      fderiv ℝ D.H₀ 0 (euc2ProdToEuc4 (δ • blendCapMap D.lam₀ (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) := by
  have hε := D.ε_pos
  have hε_le := D.ε_le
  have hz_le4 : z 3 ≤ -1 / 4 := by have := (abs_le.mp hz3).2; linarith
  have hz_le2 : z 3 ≤ -1 / 2 := by have := (abs_le.mp hz3).2; linarith
  have hβz : neckBlendBeta_A6 (z 3) = 0 := neckBlendBeta_A6_eq_zero hz_le4
  have hχw0 : D.chi_mw (z 3) = 1 :=
    blendBump1D_A6_eq_one hε (by positivity) (by simpa [sub_neg_eq_add] using hz3)
  have hχw1 : D.chi_pw (z 3) = 0 := blendBump1D_A6_eq_zero hε (by positivity) (by
    have := (abs_le.mp hz3).2; rw [abs_of_neg (by linarith)]; linarith)
  have hγ : D.γB (z 3) = (z 3 + 1) • D.Bt₀ := by unfold γB; rw [hχw0, hχw1]; simp
  dsimp only [Φ_lin]
  rw [neckSqW_A6_eq_self hw, D.hJ₀, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hP_eq : D.P_x (z 3) = D.P₀ := by unfold P_x; rw [hβz]; exact D.hPpath_0 0 le_rfl
  have hlam_eq : D.lamPath (z 3) = D.lam₀ := by unfold lamPath; rw [hβz]; ring
  have hBx_eq : D.Bx_x (z 3) = D.Bx₀ := by unfold Bx_x; rw [hβz]; simp
  have hK_eq : D.K_x (z 3) = D.K₀ := by unfold K_x; rw [hβz]; simp
  have ha_eq : D.a_x (z 3) = D.a₀ := by unfold a_x; rw [hβz]; ring
  have hb_eq : D.b_x (z 3) = D.b₀ := by unfold b_x; rw [hβz]; ring
  have hζ_eq : neckHeightReparam δ D.c₀ D.c₁ (z 3) = -1 + δ * D.c₀ * (z 3 + 1) :=
    neckHeightReparam_of_le δ D.c₀ D.c₁ hz_le2
  rw [hP_eq, hlam_eq, hBx_eq, hK_eq, ha_eq, hb_eq, hγ, hζ_eq]
  have hX_eq : δ • (D.P₀ (blendCapMap D.lam₀ (euc4ToEuc2Prod z).1) + z 2 • D.Bx₀ + (z 3 + 1) • D.Bt₀) =
      D.P₀ (δ • blendCapMap D.lam₀ (euc4ToEuc2Prod z).1) + (δ * z 2) • D.Bx₀ + (δ * (z 3 + 1)) • D.Bt₀ := by
    rw [smul_add, smul_add, map_smul, smul_smul, smul_smul]
  have hc2 : (euc2ProdToEuc4 (δ • blendCapMap D.lam₀ (euc4ToEuc2Prod z).1,
      WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) 2 = δ * z 2 := rfl
  have hc3 : (euc2ProdToEuc4 (δ • blendCapMap D.lam₀ (euc4ToEuc2Prod z).1,
      WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) 3 = δ * (z 3 + 1) := rfl
  rw [hc2, hc3, ← hX_eq]
  refine PiLp.ext fun i => match i with
    | 0 => by simp [euc2ProdToEuc4]
    | 1 => by simp [euc2ProdToEuc4]
    | 2 => by simp [euc2ProdToEuc4]; ring
    | 3 => by simp [euc2ProdToEuc4]; ring

lemma Φ_lin_eq_top (D : NeckBlendData_A6) (δ : ℝ) (z : Euc4)
    (hw : ‖(euc4ToEuc2Prod z).1‖ ≤ 21 / 8) (hz3 : |z 3 - 1| ≤ 3 * D.ε) :
    D.Φ_lin δ z = WithLp.toLp 2 ![0, 0, 0, 1] +
      fderiv ℝ D.H₁ 0 (euc2ProdToEuc4 (δ • blendCapMap D.lam₁ (euc4ToEuc2Prod z).1,
        WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) := by
  have hε := D.ε_pos
  have hε_le := D.ε_le
  have hz_ge4 : 1 / 4 ≤ z 3 := by have := (abs_le.mp hz3).1; linarith
  have hz_ge2 : 1 / 2 ≤ z 3 := by have := (abs_le.mp hz3).1; linarith
  have hβz : neckBlendBeta_A6 (z 3) = 1 := neckBlendBeta_A6_eq_one hz_ge4
  have hχw0 : D.chi_mw (z 3) = 0 := blendBump1D_A6_eq_zero hε (by positivity) (by
    have := (abs_le.mp hz3).1; rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith)
  have hχw1 : D.chi_pw (z 3) = 1 := blendBump1D_A6_eq_one hε (by positivity) hz3
  have hγ : D.γB (z 3) = (z 3 - 1) • D.Bt₁ := by unfold γB; rw [hχw0, hχw1]; simp
  dsimp only [Φ_lin]
  rw [neckSqW_A6_eq_self hw, D.hJ₁, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hP_eq : D.P_x (z 3) = D.P₁ := by unfold P_x; rw [hβz]; exact D.hPpath_1 1 le_rfl
  have hlam_eq : D.lamPath (z 3) = D.lam₁ := by unfold lamPath; rw [hβz]; ring
  have hBx_eq : D.Bx_x (z 3) = D.Bx₁ := by unfold Bx_x; rw [hβz]; simp
  have hK_eq : D.K_x (z 3) = D.K₁ := by unfold K_x; rw [hβz]; simp
  have ha_eq : D.a_x (z 3) = D.a₁ := by unfold a_x; rw [hβz]; ring
  have hb_eq : D.b_x (z 3) = D.b₁ := by unfold b_x; rw [hβz]; ring
  have hζ_eq : neckHeightReparam δ D.c₀ D.c₁ (z 3) = 1 + δ * D.c₁ * (z 3 - 1) :=
    neckHeightReparam_of_ge δ D.c₀ D.c₁ hz_ge2
  rw [hP_eq, hlam_eq, hBx_eq, hK_eq, ha_eq, hb_eq, hγ, hζ_eq]
  have hX_eq : δ • (D.P₁ (blendCapMap D.lam₁ (euc4ToEuc2Prod z).1) + z 2 • D.Bx₁ + (z 3 - 1) • D.Bt₁) =
      D.P₁ (δ • blendCapMap D.lam₁ (euc4ToEuc2Prod z).1) + (δ * z 2) • D.Bx₁ + (δ * (z 3 - 1)) • D.Bt₁ := by
    rw [smul_add, smul_add, map_smul, smul_smul, smul_smul]
  have hc2 : (euc2ProdToEuc4 (δ • blendCapMap D.lam₁ (euc4ToEuc2Prod z).1,
      WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) 2 = δ * z 2 := rfl
  have hc3 : (euc2ProdToEuc4 (δ • blendCapMap D.lam₁ (euc4ToEuc2Prod z).1,
      WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) 3 = δ * (z 3 - 1) := rfl
  rw [hc2, hc3, ← hX_eq]
  refine PiLp.ext fun i => match i with
    | 0 => by simp [euc2ProdToEuc4]
    | 1 => by simp [euc2ProdToEuc4]
    | 2 => by simp [euc2ProdToEuc4]; ring
    | 3 => by simp [euc2ProdToEuc4]; ring

/-! ## Section 3 — Uniform Co-Lipschitz & Lipschitz Bounds -/

lemma exists_P_blend_colip (D : NeckBlendData_A6) :
    ∃ c_w > 0, ∀ (x₃ : ℝ) (w₁ w₂ : Euc 2), ‖w₁‖ ≤ 21 / 8 → ‖w₂‖ ≤ 21 / 8 →
      c_w * ‖w₁ - w₂‖ ≤ ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w₁) -
        D.P_x x₃ (blendCapMap (D.lamPath x₃) w₂)‖ := by
  by_contra hno; push Not at hno
  have hseq : ∀ n : ℕ, ∃ (t : ℝ) (w₁ w₂ : Euc 2), t ∈ Set.Icc (0 : ℝ) 1 ∧
      ‖w₁‖ ≤ 21 / 8 ∧ ‖w₂‖ ≤ 21 / 8 ∧ w₁ ≠ w₂ ∧
      ‖D.Ppath t (blendCapMap ((1 - t) * D.lam₀ + t * D.lam₁) w₁) -
       D.Ppath t (blendCapMap ((1 - t) * D.lam₀ + t * D.lam₁) w₂)‖ < (1 / ((n : ℝ) + 1)) * ‖w₁ - w₂‖ := fun n => by
    obtain ⟨x₃, w₁, w₂, hw1, hw2, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
    have hne : w₁ ≠ w₂ := fun h => by subst h; simp at hlt
    exact ⟨neckBlendBeta_A6 x₃, w₁, w₂, neckBlendBeta_A6_bds x₃, hw1, hw2, hne, hlt⟩
  choose t w₁ w₂ ht hw1 hw2 hne hlt using hseq
  let u : ℕ → Euc 2 := fun n => ‖w₁ n - w₂ n‖⁻¹ • (w₁ n - w₂ n)
  have hu_sph : ∀ n, u n ∈ Metric.sphere (0 : Euc 2) 1 := fun n => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))),
      inv_mul_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hne n))).ne']
  let K_seq : Set ((ℝ × Euc 2) × (Euc 2 × Euc 2)) :=
    (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 (21 / 8)) ×ˢ
      (Metric.closedBall 0 (21 / 8) ×ˢ Metric.sphere 0 1)
  have hKseq_cpt : IsCompact K_seq :=
    (isCompact_Icc.prod (isCompact_closedBall 0 (21 / 8))).prod
      ((isCompact_closedBall 0 (21 / 8)).prod (isCompact_sphere 0 1))
  obtain ⟨⟨⟨t₀, a₀⟩, ⟨b₀, u₀⟩⟩, hmem₀, φ, hφ_mono, hφ_tend⟩ :=
    hKseq_cpt.tendsto_subseq (x := fun n => ((t n, w₁ n), (w₂ n, u n)))
      (fun n => ⟨⟨ht n, mem_closedBall_zero_iff.mpr (hw1 n)⟩,
        ⟨mem_closedBall_zero_iff.mpr (hw2 n), hu_sph n⟩⟩)
  have ht_t : Tendsto (t ∘ φ) atTop (𝓝 t₀) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hφ_tend
  have hw1_t : Tendsto (w₁ ∘ φ) atTop (𝓝 a₀) :=
    (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hφ_tend
  have hw2_t : Tendsto (w₂ ∘ φ) atTop (𝓝 b₀) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  have hu_t : Tendsto (u ∘ φ) atTop (𝓝 u₀) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_tend
  let G : ℝ × Euc 2 → Euc 2 := fun p => D.Ppath p.1 (blendCapMap ((1 - p.1) * D.lam₀ + p.1 * D.lam₁) p.2)
  have hG_cd : ∀ p : ℝ × Euc 2, ‖p.2‖ < 3 → ContDiffAt ℝ ∞ G p := fun p hp => by
    have hlam_p : ContDiff ℝ ∞ (fun s : ℝ => (1 - s) * D.lam₀ + s * D.lam₁) :=
      ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
    have hbl : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => blendCapMap ((1 - q.1) * D.lam₀ + q.1 * D.lam₁) q.2) p :=
      (contDiffAt_blendCapMap (lam := (1 - p.1) * D.lam₀ + p.1 * D.lam₁) hp).comp
        (g := fun q : ℝ × Euc 2 => blendCapMap q.1 q.2)
        (f := fun q : ℝ × Euc 2 => ((1 - q.1) * D.lam₀ + q.1 * D.lam₁, q.2)) p
        ((hlam_p.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)
    exact D.hPpath_cd.contDiffAt.comp p (contDiffAt_fst.prodMk hbl)
  have ha0_lt : ‖a₀‖ < 3 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hmem₀.1.2) (by norm_num)
  have hb0_lt : ‖b₀‖ < 3 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hmem₀.2.1) (by norm_num)
  by_cases hab : a₀ = b₀
  · subst hab
    let L₀ : Euc 2 →L[ℝ] Euc 2 := (fderiv ℝ G (t₀, a₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))
    have hL0_inj : Function.Injective L₀ := by
      have hfd_s : fderiv ℝ (fun w : Euc 2 => G (t₀, w)) a₀ = L₀ := by
        have hd := ((hG_cd (t₀, a₀) ha0_lt).differentiableAt (by simp)).hasFDerivAt.comp a₀
          ((hasFDerivAt_const t₀ a₀).prodMk (hasFDerivAt_id a₀))
        exact hd.fderiv
      have hbl_cd : ContDiffAt ℝ ∞ (blendCapMap ((1 - t₀) * D.lam₀ + t₀ * D.lam₁)) a₀ :=
        (contDiffAt_blendCapMap ha0_lt).comp (g := fun q : ℝ × Euc 2 => blendCapMap q.1 q.2)
          (f := fun w : Euc 2 => ((1 - t₀) * D.lam₀ + t₀ * D.lam₁, w)) a₀
          (contDiffAt_const.prodMk contDiffAt_id)
      have hfd_c : fderiv ℝ (fun w : Euc 2 => G (t₀, w)) a₀ =
          (D.Ppath t₀).comp (fderiv ℝ (blendCapMap ((1 - t₀) * D.lam₀ + t₀ * D.lam₁)) a₀) :=
        ((D.Ppath t₀).hasFDerivAt.comp a₀ (hbl_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [← hfd_s, hfd_c]
      have hbl_det := blendCapMap_det_pos (lam := (1 - t₀) * D.lam₀ + t₀ * D.lam₁)
        (by nlinarith [hmem₀.1.1.1, hmem₀.1.1.2, D.hlam₀.1, D.hlam₁.1])
        (by nlinarith [hmem₀.1.1.1, hmem₀.1.1.2, D.hlam₀.2, D.hlam₁.2]) ha0_lt
      have hbl_inj : Function.Injective (fderiv ℝ (blendCapMap ((1 - t₀) * D.lam₀ + t₀ * D.lam₁)) a₀).toLinearMap := by
        apply LinearMap.ker_eq_bot.mp
        by_contra hh
        exact hbl_det.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hh)
      exact (D.hPpath_bij t₀).1.comp hbl_inj
    have hu0_ne : u₀ ≠ 0 := fun h => by
      have hn := mem_sphere_zero_iff_norm.mp hmem₀.2.2; rw [h, norm_zero] at hn; exact zero_ne_one hn
    have hLu0_pos : 0 < ‖L₀ u₀‖ := norm_pos_iff.mpr (fun h => hu0_ne (hL0_inj (h.trans (map_zero L₀).symm)))
    have hstr : HasStrictFDerivAt G (fderiv ℝ G (t₀, a₀)) (t₀, a₀) :=
      (hG_cd (t₀, a₀) ha0_lt).hasStrictFDerivAt_fderiv (by simp)
    have hdiff_tend : Tendsto (fun n => ‖w₁ (φ n) - w₂ (φ n)‖⁻¹ •
        (G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n)))) atTop (𝓝 (L₀ u₀)) := by
      have hp_tend : Tendsto (fun n => ((t (φ n), w₁ (φ n)), (t (φ n), w₂ (φ n))))
          atTop (𝓝 ((t₀, a₀), (t₀, a₀))) :=
        (ht_t.prodMk_nhds hw1_t).prodMk_nhds (ht_t.prodMk_nhds hw2_t)
      have hnorm_p : ∀ n, ‖((t (φ n), w₁ (φ n)) : ℝ × Euc 2) - (t (φ n), w₂ (φ n))‖ = ‖w₁ (φ n) - w₂ (φ n)‖ := fun n => by
        rw [Prod.norm_def]; simp
      have hlin_p : ∀ n, fderiv ℝ G (t₀, a₀) (((t (φ n), w₁ (φ n)) : ℝ × Euc 2) - (t (φ n), w₂ (φ n))) =
          L₀ (w₁ (φ n) - w₂ (φ n)) := fun n => by
        have : ((t (φ n), w₁ (φ n)) : ℝ × Euc 2) - (t (φ n), w₂ (φ n)) =
            ContinuousLinearMap.inr ℝ ℝ (Euc 2) (w₁ (φ n) - w₂ (φ n)) :=
          Prod.ext (sub_self _) rfl
        rw [this]; rfl
      have hrem : Tendsto (fun n => ‖w₁ (φ n) - w₂ (φ n)‖⁻¹ •
          (G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n)) - L₀ (w₁ (φ n) - w₂ (φ n)))) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro r hr
        have hbd := hp_tend.eventually (hstr.isLittleO.bound (half_pos hr))
        filter_upwards [hbd] with n hn
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        have hp_pos : 0 < ‖w₁ (φ n) - w₂ (φ n)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne (φ n)))
        rw [hnorm_p n, hlin_p n] at hn
        have hle : ‖w₁ (φ n) - w₂ (φ n)‖⁻¹ *
            ‖G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n)) - L₀ (w₁ (φ n) - w₂ (φ n))‖ ≤ r / 2 := by
          rw [inv_mul_le_iff₀ hp_pos, mul_comm]; exact hn
        linarith
      have hadd := hrem.add (L₀.continuous.continuousAt.tendsto.comp hu_t)
      rw [zero_add] at hadd
      refine hadd.congr fun n => ?_
      rw [Function.comp_apply]
      change ‖w₁ (φ n) - w₂ (φ n)‖⁻¹ • (G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n)) - L₀ (w₁ (φ n) - w₂ (φ n))) +
          L₀ (‖w₁ (φ n) - w₂ (φ n)‖⁻¹ • (w₁ (φ n) - w₂ (φ n))) = _
      rw [map_smul, smul_sub, sub_add_cancel]
    have hnorm_le0 : Tendsto (fun n => ‖‖w₁ (φ n) - w₂ (φ n)‖⁻¹ •
        (G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n)))‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
      have hp_pos : 0 < ‖w₁ (φ n) - w₂ (φ n)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne (φ n)))
      rw [inv_mul_le_iff₀ hp_pos, mul_comm]; exact (hlt (φ n)).le
    have h0eq : ‖L₀ u₀‖ = 0 := tendsto_nhds_unique hdiff_tend.norm hnorm_le0
    linarith
  · have hG_eq : G (t₀, a₀) = G (t₀, b₀) := by
      have h1 : Tendsto (fun n => ‖G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n))‖) atTop
          (𝓝 ‖G (t₀, a₀) - G (t₀, b₀)‖) :=
        (((hG_cd (t₀, a₀) ha0_lt).continuousAt.tendsto.comp (ht_t.prodMk_nhds hw1_t)).sub
         ((hG_cd (t₀, b₀) hb0_lt).continuousAt.tendsto.comp (ht_t.prodMk_nhds hw2_t))).norm
      have h2 : Tendsto (fun n => ‖G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n))‖) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).mul_const (6 : ℝ))
        calc ‖G (t (φ n), w₁ (φ n)) - G (t (φ n), w₂ (φ n))‖
            ≤ (1 / ((φ n : ℝ) + 1)) * ‖w₁ (φ n) - w₂ (φ n)‖ := (hlt (φ n)).le
          _ ≤ (1 / ((φ n : ℝ) + 1)) * 6 := by
              gcongr
              calc ‖w₁ (φ n) - w₂ (φ n)‖ ≤ ‖w₁ (φ n)‖ + ‖w₂ (φ n)‖ := norm_sub_le _ _
                _ ≤ 21 / 8 + 21 / 8 := add_le_add (hw1 (φ n)) (hw2 (φ n))
                _ ≤ 6 := by norm_num
          _ = (((φ n : ℝ) + 1)⁻¹) * 6 := by rw [one_div]
      exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique h1 h2))
    have hbl_eq := (D.hPpath_bij t₀).1 hG_eq
    exact hab (blendCapMap_injOn
      (by nlinarith [hmem₀.1.1.1, hmem₀.1.1.2, D.hlam₀.1, D.hlam₁.1])
      (by nlinarith [hmem₀.1.1.1, hmem₀.1.1.2, D.hlam₀.2, D.hlam₁.2]) ha0_lt hb0_lt hbl_eq)

def P_blend_fn (D : NeckBlendData_A6) (p : ℝ × Euc 2) : Euc 2 :=
  D.P_x p.1 (blendCapMap (D.lamPath p.1) (neckSqW_A6 p.2))

lemma P_blend_fn_contDiff (D : NeckBlendData_A6) : ContDiff ℝ ∞ D.P_blend_fn := by
  have hbl : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => blendCapMap (D.lamPath p.1) (neckSqW_A6 p.2)) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      (contDiffAt_blendCapMap (lam := D.lamPath p.1) (lt_trans (neckSqW_A6_norm_lt _) (by norm_num))).comp
        (g := fun q : ℝ × Euc 2 => blendCapMap q.1 q.2)
        (f := fun q : ℝ × Euc 2 => (D.lamPath q.1, neckSqW_A6 q.2)) p
        ((D.lamPath_contDiff.contDiffAt.comp p contDiffAt_fst).prodMk
          (neckSqW_A6_contDiff.contDiffAt.comp p contDiffAt_snd))
  exact D.hPpath_cd.comp ((neckBlendBeta_A6_contDiff.comp contDiff_fst).prodMk hbl)

lemma exists_P_blend_val_lip (D : NeckBlendData_A6) :
    ∃ Mv Md : ℝ, 0 ≤ Mv ∧ 0 ≤ Md ∧
      (∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → ‖w‖ ≤ 21 / 8 →
        ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w)‖ ≤ Mv) ∧
      (∀ (x₃ x₃' : ℝ) (w : Euc 2), |x₃| ≤ 2 → |x₃'| ≤ 2 → ‖w‖ ≤ 21 / 8 →
        ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w) - D.P_x x₃' (blendCapMap (D.lamPath x₃') w)‖ ≤
          Md * |x₃ - x₃'|) := by
  have hK2_cpt : IsCompact (Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : Euc 2) (21 / 8)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 (21 / 8))
  have hcd := D.P_blend_fn_contDiff
  obtain ⟨p_v, _, hpv_max⟩ := hK2_cpt.exists_isMaxOn ⟨(0, 0), by norm_num, mem_closedBall_self (by norm_num)⟩
    hcd.continuous.norm.continuousOn
  obtain ⟨p_d, _, hpd_max⟩ := hK2_cpt.exists_isMaxOn ⟨(0, 0), by norm_num, mem_closedBall_self (by norm_num)⟩
    ((hcd.continuous_fderiv (by simp)).norm).continuousOn
  refine ⟨‖D.P_blend_fn p_v‖, ‖fderiv ℝ D.P_blend_fn p_d‖, norm_nonneg _, norm_nonneg _, ?_, ?_⟩
  · intro x₃ w hx₃ hw
    have h := isMaxOn_iff.mp hpv_max (x₃, w) ⟨abs_le.mp hx₃, mem_closedBall_zero_iff.mpr hw⟩
    simpa only [P_blend_fn, neckSqW_A6_eq_self hw] using h
  · intro x₃ x₃' w hx₃ hx₃' hw
    have hconv : Convex ℝ (Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : Euc 2) (21 / 8)) :=
      (convex_Icc (-2 : ℝ) 2).prod (convex_closedBall 0 (21 / 8))
    have hx_mem : ((x₃', w) : ℝ × Euc 2) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : Euc 2) (21 / 8) :=
      ⟨abs_le.mp hx₃', mem_closedBall_zero_iff.mpr hw⟩
    have hy_mem : ((x₃, w) : ℝ × Euc 2) ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : Euc 2) (21 / 8) :=
      ⟨abs_le.mp hx₃, mem_closedBall_zero_iff.mpr hw⟩
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := D.P_blend_fn)
      (fun p _ => hcd.differentiable (by simp) p) (fun p hp => isMaxOn_iff.mp hpd_max p hp) hconv hx_mem hy_mem
    have hdn : ‖((x₃, w) : ℝ × Euc 2) - (x₃', w)‖ = |x₃ - x₃'| := by
      rw [Prod.norm_def]; simp [Real.norm_eq_abs]
    simpa only [P_blend_fn, neckSqW_A6_eq_self hw, hdn] using hmv

lemma exists_γB_lip (D : NeckBlendData_A6) :
    ∃ Cγ > 0, ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → ‖D.γB x - D.γB y‖ ≤ Cγ * |x - y| := by
  have hcd : ContinuousOn (fun t : ℝ => ‖deriv D.γB t‖) (Set.Icc (-2 : ℝ) 2) :=
    ((D.γB_contDiff.continuous_deriv (by simp)).norm).continuousOn
  obtain ⟨t_m, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hcd
  refine ⟨‖deriv D.γB t_m‖ + 1, by positivity, fun x y hx hy => ?_⟩
  simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => D.γB_contDiff.differentiable (by simp) t)
    (fun t ht => (isMaxOn_iff.mp ht_max t ht).trans (by linarith))
    (convex_Icc (-2 : ℝ) 2) (abs_le.mp hy) (abs_le.mp hx)

lemma exists_lip_all (D : NeckBlendData_A6) :
    ∃ L_all : ℝ, 1 ≤ L_all ∧
      (∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → ‖w‖ ≤ 21 / 8 →
        ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w) + (2 * D.ε) • D.Bx_x x₃‖ ≤ L_all ∧
        ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w)‖ ≤ L_all ∧
        ‖D.K_x x₃‖ ≤ L_all ∧ |D.a_x x₃| ≤ L_all ∧ |D.b_x x₃| ≤ L_all) ∧
      (∀ (x₃ x₃' : ℝ) (w : Euc 2), |x₃| ≤ 2 → |x₃'| ≤ 2 → ‖w‖ ≤ 21 / 8 →
        ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w) - D.P_x x₃' (blendCapMap (D.lamPath x₃') w)‖ ≤ L_all * |x₃ - x₃'| ∧
        ‖D.Bx_x x₃ - D.Bx_x x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
        ‖D.γB x₃ - D.γB x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
        ‖D.K_x x₃ - D.K_x x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
        |D.a_x x₃ - D.a_x x₃'| ≤ L_all * |x₃ - x₃'| ∧
        |D.b_x x₃ - D.b_x x₃'| ≤ L_all * |x₃ - x₃'|) := by
  obtain ⟨M_tr, hMtr_pos, hMtr_bd⟩ := exists_bound_deriv_smoothTransition
  have hβ_lip : ∀ x y : ℝ, |neckBlendBeta_A6 x - neckBlendBeta_A6 y| ≤ (2 * M_tr) * |x - y| := fun x y => by
    have hd : ∀ t, ‖deriv neckBlendBeta_A6 t‖ ≤ 2 * M_tr := fun t => by
      have h1 : HasDerivAt neckBlendBeta_A6 (deriv Real.smoothTransition (2 * t + 1 / 2) * 2) t :=
        (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt).comp t
          (((hasDerivAt_id t).const_mul 2).add_const (1 / 2 : ℝ) |>.congr_deriv (by ring))
      rw [h1.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hMtr_bd (2 * t + 1 / 2)]
    simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => neckBlendBeta_A6_contDiff.differentiable (by simp) t)
      (fun t _ => hd t) convex_univ (mem_univ y) (mem_univ x)
  obtain ⟨Cγ, _, hCγ_lip⟩ := D.exists_γB_lip
  obtain ⟨Mv, Md, hMv_nn, _, hMv_bd, hMd_bd⟩ := D.exists_P_blend_val_lip
  set S_val : ℝ := Mv + 2 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) + ‖D.K₀‖ + ‖D.K₁‖ + |D.a₀| + |D.a₁| + |D.b₀| + |D.b₁|
  set S_tr : ℝ := (2 * M_tr) * (‖D.Bx₀‖ + ‖D.Bx₁‖ + ‖D.K₀‖ + ‖D.K₁‖ + |D.a₀| + |D.a₁| + |D.b₀| + |D.b₁| + 1)
  set L_all : ℝ := max 1 (max S_val (max Md (max Cγ S_tr)))
  have hL1 : 1 ≤ L_all := le_max_left _ _
  have hL_val : S_val ≤ L_all := (le_max_left _ _).trans (le_max_right _ _)
  have hL_Md : Md ≤ L_all := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hL_Cγ : Cγ ≤ L_all := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hL_tr : S_tr ≤ L_all := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hε := D.ε_pos
  have h2εB_nn : 0 ≤ 2 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) := by positivity
  refine ⟨L_all, hL1, ?_, ?_⟩
  · intro x₃ w hx₃ hw
    have hFp_le : ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w)‖ ≤ Mv := hMv_bd x₃ w hx₃ hw
    have hK_le : ‖D.K_x x₃‖ ≤ ‖D.K₀‖ + ‖D.K₁‖ := by
      have hb := neckBlendBeta_A6_bds x₃
      unfold K_x
      calc ‖(1 - neckBlendBeta_A6 x₃) • D.K₀ + neckBlendBeta_A6 x₃ • D.K₁‖
          ≤ ‖(1 - neckBlendBeta_A6 x₃) • D.K₀‖ + ‖neckBlendBeta_A6 x₃ • D.K₁‖ := norm_add_le _ _
        _ = (1 - neckBlendBeta_A6 x₃) * ‖D.K₀‖ + neckBlendBeta_A6 x₃ * ‖D.K₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith), abs_of_nonneg hb.1]
        _ ≤ ‖D.K₀‖ + ‖D.K₁‖ := by nlinarith [norm_nonneg D.K₀, norm_nonneg D.K₁]
    have ha_le : |D.a_x x₃| ≤ |D.a₀| + |D.a₁| := by
      have hb := neckBlendBeta_A6_bds x₃
      unfold a_x
      calc |(1 - neckBlendBeta_A6 x₃) * D.a₀ + neckBlendBeta_A6 x₃ * D.a₁|
          ≤ (1 - neckBlendBeta_A6 x₃) * |D.a₀| + neckBlendBeta_A6 x₃ * |D.a₁| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb.1])
        _ ≤ |D.a₀| + |D.a₁| := by nlinarith [abs_nonneg D.a₀, abs_nonneg D.a₁]
    have hb_le : |D.b_x x₃| ≤ |D.b₀| + |D.b₁| := by
      have hb := neckBlendBeta_A6_bds x₃
      unfold b_x
      calc |(1 - neckBlendBeta_A6 x₃) * D.b₀ + neckBlendBeta_A6 x₃ * D.b₁|
          ≤ (1 - neckBlendBeta_A6 x₃) * |D.b₀| + neckBlendBeta_A6 x₃ * |D.b₁| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb.1])
        _ ≤ |D.b₀| + |D.b₁| := by nlinarith [abs_nonneg D.b₀, abs_nonneg D.b₁]
    have hBx2 : ‖(2 * D.ε) • D.Bx_x x₃‖ ≤ 2 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (D.norm_Bx_x_le x₃) (by positivity)
    have hS : S_val = Mv + 2 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) + ‖D.K₀‖ + ‖D.K₁‖ + |D.a₀| + |D.a₁| + |D.b₀| + |D.b₁| := rfl
    have hK0 := norm_nonneg D.K₀; have hK1 := norm_nonneg D.K₁
    have ha0 := abs_nonneg D.a₀; have ha1 := abs_nonneg D.a₁
    have hb0 := abs_nonneg D.b₀; have hb1 := abs_nonneg D.b₁
    refine ⟨(norm_add_le _ _).trans (by linarith only [hFp_le, hBx2, hL_val, hS, hK0, hK1, ha0, ha1, hb0, hb1]),
      by linarith only [hFp_le, h2εB_nn, hL_val, hS, hK0, hK1, ha0, ha1, hb0, hb1],
      by linarith only [hK_le, hMv_nn, h2εB_nn, hL_val, hS, ha0, ha1, hb0, hb1],
      by linarith only [ha_le, hMv_nn, h2εB_nn, hL_val, hS, hK0, hK1, hb0, hb1],
      by linarith only [hb_le, hMv_nn, h2εB_nn, hL_val, hS, hK0, hK1, ha0, ha1]⟩
  · intro x₃ x₃' w hx₃ hx₃' hw
    have hP_l := hMd_bd x₃ x₃' w hx₃ hx₃' hw
    have hβd := hβ_lip x₃ x₃'
    have hBx_l : ‖D.Bx_x x₃ - D.Bx_x x₃'‖ ≤ (2 * M_tr * (‖D.Bx₀‖ + ‖D.Bx₁‖)) * |x₃ - x₃'| := by
      have hsub : D.Bx_x x₃ - D.Bx_x x₃' = (neckBlendBeta_A6 x₃ - neckBlendBeta_A6 x₃') • (D.Bx₁ - D.Bx₀) := by
        unfold Bx_x; module
      rw [hsub, norm_smul, Real.norm_eq_abs]
      calc |neckBlendBeta_A6 x₃ - neckBlendBeta_A6 x₃'| * ‖D.Bx₁ - D.Bx₀‖
          ≤ (2 * M_tr * |x₃ - x₃'|) * (‖D.Bx₀‖ + ‖D.Bx₁‖) := by
            gcongr; exact (norm_sub_le D.Bx₁ D.Bx₀).trans (by linarith)
        _ = 2 * M_tr * (‖D.Bx₀‖ + ‖D.Bx₁‖) * |x₃ - x₃'| := by ring
    have hK_l : ‖D.K_x x₃ - D.K_x x₃'‖ ≤ (2 * M_tr * (‖D.K₀‖ + ‖D.K₁‖)) * |x₃ - x₃'| := by
      have hsub : D.K_x x₃ - D.K_x x₃' = (neckBlendBeta_A6 x₃ - neckBlendBeta_A6 x₃') • (D.K₁ - D.K₀) := by
        unfold K_x; module
      rw [hsub, norm_smul, Real.norm_eq_abs]
      calc |neckBlendBeta_A6 x₃ - neckBlendBeta_A6 x₃'| * ‖D.K₁ - D.K₀‖
          ≤ (2 * M_tr * |x₃ - x₃'|) * (‖D.K₀‖ + ‖D.K₁‖) := by
            gcongr; exact (norm_sub_le D.K₁ D.K₀).trans (by linarith)
        _ = 2 * M_tr * (‖D.K₀‖ + ‖D.K₁‖) * |x₃ - x₃'| := by ring
    have ha_l : |D.a_x x₃ - D.a_x x₃'| ≤ (2 * M_tr * (|D.a₀| + |D.a₁|)) * |x₃ - x₃'| := by
      have hsub : D.a_x x₃ - D.a_x x₃' = (neckBlendBeta_A6 x₃ - neckBlendBeta_A6 x₃') * (D.a₁ - D.a₀) := by
        unfold a_x; ring
      rw [hsub, abs_mul]
      calc |neckBlendBeta_A6 x₃ - neckBlendBeta_A6 x₃'| * |D.a₁ - D.a₀|
          ≤ (2 * M_tr * |x₃ - x₃'|) * (|D.a₀| + |D.a₁|) := by
            gcongr; exact (abs_sub D.a₁ D.a₀).trans (by linarith)
        _ = 2 * M_tr * (|D.a₀| + |D.a₁|) * |x₃ - x₃'| := by ring
    have hb_l : |D.b_x x₃ - D.b_x x₃'| ≤ (2 * M_tr * (|D.b₀| + |D.b₁|)) * |x₃ - x₃'| := by
      have hsub : D.b_x x₃ - D.b_x x₃' = (neckBlendBeta_A6 x₃ - neckBlendBeta_A6 x₃') * (D.b₁ - D.b₀) := by
        unfold b_x; ring
      rw [hsub, abs_mul]
      calc |neckBlendBeta_A6 x₃ - neckBlendBeta_A6 x₃'| * |D.b₁ - D.b₀|
          ≤ (2 * M_tr * |x₃ - x₃'|) * (|D.b₀| + |D.b₁|) := by
            gcongr; exact (abs_sub D.b₁ D.b₀).trans (by linarith)
        _ = 2 * M_tr * (|D.b₀| + |D.b₁|) * |x₃ - x₃'| := by ring
    have hnn := abs_nonneg (x₃ - x₃')
    have h2M : 0 ≤ 2 * M_tr := by linarith
    have hSt : S_tr = (2 * M_tr) * (‖D.Bx₀‖ + ‖D.Bx₁‖ + ‖D.K₀‖ + ‖D.K₁‖ + |D.a₀| + |D.a₁| + |D.b₀| + |D.b₁| + 1) := rfl
    have hBx_le : 2 * M_tr * (‖D.Bx₀‖ + ‖D.Bx₁‖) ≤ L_all :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg D.K₀, norm_nonneg D.K₁, abs_nonneg D.a₀, abs_nonneg D.a₁, abs_nonneg D.b₀, abs_nonneg D.b₁]) h2M).trans (hSt ▸ hL_tr)
    have hK_le' : 2 * M_tr * (‖D.K₀‖ + ‖D.K₁‖) ≤ L_all :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg D.Bx₀, norm_nonneg D.Bx₁, abs_nonneg D.a₀, abs_nonneg D.a₁, abs_nonneg D.b₀, abs_nonneg D.b₁]) h2M).trans (hSt ▸ hL_tr)
    have ha_le' : 2 * M_tr * (|D.a₀| + |D.a₁|) ≤ L_all :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg D.Bx₀, norm_nonneg D.Bx₁, norm_nonneg D.K₀, norm_nonneg D.K₁, abs_nonneg D.b₀, abs_nonneg D.b₁]) h2M).trans (hSt ▸ hL_tr)
    have hb_le' : 2 * M_tr * (|D.b₀| + |D.b₁|) ≤ L_all :=
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg D.Bx₀, norm_nonneg D.Bx₁, norm_nonneg D.K₀, norm_nonneg D.K₁, abs_nonneg D.a₀, abs_nonneg D.a₁]) h2M).trans (hSt ▸ hL_tr)
    refine ⟨hP_l.trans (mul_le_mul_of_nonneg_right hL_Md hnn),
      hBx_l.trans (mul_le_mul_of_nonneg_right hBx_le hnn),
      (hCγ_lip x₃ x₃' hx₃ hx₃').trans (mul_le_mul_of_nonneg_right hL_Cγ hnn),
      hK_l.trans (mul_le_mul_of_nonneg_right hK_le' hnn),
      ha_l.trans (mul_le_mul_of_nonneg_right ha_le' hnn),
      hb_l.trans (mul_le_mul_of_nonneg_right hb_le' hnn)⟩

/-! ## Section 4 — Uniform Co-Lipschitz Bound for `Φ_lin δ` on `B_wide` -/

lemma neckHeightReparam_diff_lower_all {δ c₀ c₁ : ℝ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hδ_sm : δ * (c₀ + c₁) ≤ 1 / 2)
    (x₃ x₃' : ℝ) :
    δ * min c₀ c₁ * |x₃ - x₃'| ≤
      |neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃'| := by
  have hmono := strictMono_neckHeightReparam hδ hc₀ hc₁ hδ_sm
  have hmn : ∀ s : ℝ, δ * min c₀ c₁ ≤ deriv (neckHeightReparam δ c₀ c₁) s := fun s => by
    have h := (deriv_neckHeightReparam_ge hδ hc₀ hc₁ hδ_sm s).1
    rwa [mul_min_of_nonneg _ _ hδ.le]
  have hstep : ∀ a b : ℝ, a ≤ b →
      δ * min c₀ c₁ * (b - a) ≤ neckHeightReparam δ c₀ c₁ b - neckHeightReparam δ c₀ c₁ a := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨ξ, _, hmv⟩ := exists_deriv_eq_slope (neckHeightReparam δ c₀ c₁) hlt
        (neckHeightReparam_contDiff δ c₀ c₁).continuous.continuousOn
        (fun t _ => ((neckHeightReparam_contDiff δ c₀ c₁).differentiable (by simp) t).differentiableWithinAt)
      have hba : 0 < b - a := by linarith
      have hmv' : deriv (neckHeightReparam δ c₀ c₁) ξ * (b - a) =
          neckHeightReparam δ c₀ c₁ b - neckHeightReparam δ c₀ c₁ a := (eq_div_iff hba.ne').mp hmv
      rw [← hmv']; exact mul_le_mul_of_nonneg_right (hmn ξ) hba.le
  rcases le_total x₃ x₃' with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr (hmono.monotone hle))]
    have h := hstep x₃ x₃' hle; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hle))]
    exact hstep x₃' x₃ hle

lemma neckHeightReparam_diff_lower_mid {δ c₀ c₁ m₀ : ℝ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hδ_sm : δ * (c₀ + c₁) ≤ 1 / 2)
    (hm₀_pos : 0 < m₀) (hm₀_bd : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), m₀ ≤ deriv Real.smoothTransition x)
    {x₃ x₃' : ℝ} (hx3 : |x₃| ≤ 2) (hx3' : |x₃'| ≤ 2)
    (hconst : ¬ ((x₃ ≤ -1 / 4 ∧ x₃' ≤ -1 / 4) ∨ (1 / 4 ≤ x₃ ∧ 1 / 4 ≤ x₃'))) :
    (m₀ / 32) * |x₃ - x₃'| ≤
      |neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃'| := by
  have hmono := strictMono_neckHeightReparam hδ hc₀ hc₁ hδ_sm
  have hζ_mid_lb : ∀ a b : ℝ, a ≤ b → -3 / 8 ≤ a → b ≤ 3 / 8 →
      m₀ * (b - a) ≤ neckHeightReparam δ c₀ c₁ b - neckHeightReparam δ c₀ c₁ a := fun a b hab ha hb => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (neckHeightReparam δ c₀ c₁) hlt
        (neckHeightReparam_contDiff δ c₀ c₁).continuous.continuousOn
        (fun t _ => ((neckHeightReparam_contDiff δ c₀ c₁).differentiable (by simp) t).differentiableWithinAt)
      have hξ_in : ξ ∈ Set.Icc (-3 / 8 : ℝ) (3 / 8) := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      have hd_ge := (deriv_neckHeightReparam_ge hδ hc₀ hc₁ hδ_sm ξ).2 hξ_in
      have hm_ge := hm₀_bd (ξ + 1 / 2) ⟨by linarith [hξ_in.1], by linarith [hξ_in.2]⟩
      have hba : 0 < b - a := by linarith
      have hmv' : deriv (neckHeightReparam δ c₀ c₁) ξ * (b - a) =
          neckHeightReparam δ c₀ c₁ b - neckHeightReparam δ c₀ c₁ a := (eq_div_iff hba.ne').mp hmv
      rw [← hmv']; exact mul_le_mul_of_nonneg_right (hm_ge.trans hd_ge) hba.le
  set lo := min x₃ x₃'; set hi := max x₃ x₃'
  have hlo_hi : lo ≤ hi := min_le_max
  have hdiff_eq : |x₃ - x₃'| = hi - lo := by
    rcases le_total x₃ x₃' with h | h
    · simp [lo, hi, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    · simp [lo, hi, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hζ_eq : |neckHeightReparam δ c₀ c₁ x₃ - neckHeightReparam δ c₀ c₁ x₃'| =
      neckHeightReparam δ c₀ c₁ hi - neckHeightReparam δ c₀ c₁ lo := by
    rcases le_total x₃ x₃' with h | h
    · simp [lo, hi, min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr (hmono.monotone h))]
    · simp [lo, hi, min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (hmono.monotone h))]
  rw [hdiff_eq, hζ_eq]
  have hhi_lo_le : hi - lo ≤ 4 := by
    have h1 : -2 ≤ lo := le_min (abs_le.mp hx3).1 (abs_le.mp hx3').1
    have h2 : hi ≤ 2 := max_le (abs_le.mp hx3).2 (abs_le.mp hx3').2
    linarith
  have hnot_lo : ¬ (hi ≤ -1 / 4) := fun h =>
    hconst (Or.inl ⟨(le_max_left x₃ x₃').trans h, (le_max_right x₃ x₃').trans h⟩)
  have hnot_hi : ¬ (1 / 4 ≤ lo) := fun h =>
    hconst (Or.inr ⟨h.trans (min_le_left x₃ x₃'), h.trans (min_le_right x₃ x₃')⟩)
  push Not at hnot_lo hnot_hi
  by_cases hlo_in : -3 / 8 ≤ lo
  · by_cases hhi_in : hi ≤ 3 / 8
    · exact (by nlinarith : (m₀ / 32) * (hi - lo) ≤ m₀ * (hi - lo)).trans (hζ_mid_lb lo hi hlo_hi hlo_in hhi_in)
    · push Not at hhi_in
      have h1 := hζ_mid_lb lo (3 / 8) (by linarith) hlo_in le_rfl
      have h2 : neckHeightReparam δ c₀ c₁ (3 / 8) ≤ neckHeightReparam δ c₀ c₁ hi := hmono.monotone hhi_in.le
      nlinarith
  · push Not at hlo_in
    have h1 := hζ_mid_lb (-3 / 8) (min hi (3 / 8)) (le_min (by linarith) (by norm_num)) le_rfl (min_le_right _ _)
    have h2 : neckHeightReparam δ c₀ c₁ lo ≤ neckHeightReparam δ c₀ c₁ (-3 / 8) := hmono.monotone hlo_in.le
    have h3 : neckHeightReparam δ c₀ c₁ (min hi (3 / 8)) ≤ neckHeightReparam δ c₀ c₁ hi := hmono.monotone (min_le_left _ _)
    have hlen : 1 / 8 ≤ min hi (3 / 8) - (-3 / 8) := by
      rcases le_total hi (3 / 8) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    nlinarith

lemma exists_Φ_lin_colip (D : NeckBlendData_A6)
    {c_w L_all m₀ : ℝ} (hc_w_pos : 0 < c_w) (hLall_ge1 : 1 ≤ L_all) (hm₀_pos : 0 < m₀)
    (hm₀_bd : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), m₀ ≤ deriv Real.smoothTransition x)
    (hPbl_cl : ∀ (x₃ : ℝ) (w₁ w₂ : Euc 2), ‖w₁‖ ≤ 21 / 8 → ‖w₂‖ ≤ 21 / 8 →
      c_w * ‖w₁ - w₂‖ ≤ ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w₁) -
        D.P_x x₃ (blendCapMap (D.lamPath x₃) w₂)‖)
    (hLall_val : ∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → ‖w‖ ≤ 21 / 8 →
      ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w) + (2 * D.ε) • D.Bx_x x₃‖ ≤ L_all ∧
      ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w)‖ ≤ L_all ∧
      ‖D.K_x x₃‖ ≤ L_all ∧ |D.a_x x₃| ≤ L_all ∧ |D.b_x x₃| ≤ L_all)
    (hLall_lip : ∀ (x₃ x₃' : ℝ) (w : Euc 2), |x₃| ≤ 2 → |x₃'| ≤ 2 → ‖w‖ ≤ 21 / 8 →
      ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w) - D.P_x x₃' (blendCapMap (D.lamPath x₃') w)‖ ≤ L_all * |x₃ - x₃'| ∧
      ‖D.Bx_x x₃ - D.Bx_x x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
      ‖D.γB x₃ - D.γB x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
      ‖D.K_x x₃ - D.K_x x₃'‖ ≤ L_all * |x₃ - x₃'| ∧
      |D.a_x x₃ - D.a_x x₃'| ≤ L_all * |x₃ - x₃'| ∧
      |D.b_x x₃ - D.b_x x₃'| ≤ L_all * |x₃ - x₃'|) :
    ∃ c_lin > 0, ∃ δ_lin > 0, ∀ δ, 0 < δ → δ ≤ δ_lin →
      ∀ z₁ ∈ D.B_wide, ∀ z₂ ∈ D.B_wide, c_lin * δ * ‖z₁ - z₂‖ ≤ ‖D.Φ_lin δ z₁ - D.Φ_lin δ z₂‖ := by
  have hε := D.ε_pos
  have hε_le := D.ε_le
  have hMB_pos := D.M_B_pos
  let a_min := min D.a₀ D.a₁
  let c_min := min D.c₀ D.c₁
  have hamin_pos : 0 < a_min := lt_min D.ha₀ D.ha₁
  have hcmin_pos : 0 < c_min := lt_min D.hc₀ D.hc₁
  let M_X : ℝ := L_all + D.M_B + 1
  let M_a2 : ℝ := (L_all * M_X + L_all * (3 * D.ε)) / a_min
  let M_y1 : ℝ := L_all * M_X + L_all * M_a2 + L_all * (3 * D.ε)
  have hM_y1_pos : 0 < M_y1 := by positivity
  let δ_lin : ℝ := min (1 / (2 * (D.c₀ + D.c₁))) (min (m₀ / (64 * (M_y1 + 1))) 1)
  have hδlin_pos : 0 < δ_lin :=
    lt_min (div_pos one_pos (mul_pos (by norm_num) (add_pos D.hc₀ D.hc₁)))
      (lt_min (div_pos hm₀_pos (by positivity)) one_pos)
  let K_3 : ℝ := max (64 / m₀) (2 / c_min)
  have hK3_pos : 0 < K_3 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_3 : ℝ := (1 + L_all) * (1 + L_all / a_min) * K_3
  let C_2 : ℝ := (1 + L_all) / a_min + M_a2 * C_3
  let C_w : ℝ := (1 + (2 * L_all + 3 * D.ε * L_all) * C_3 + D.M_B * C_2) / c_w
  let c_lin : ℝ := 1 / (4 * (C_w + C_2 + C_3 + 1))
  refine ⟨c_lin, by positivity, δ_lin, hδlin_pos, fun δ hδ hδ_le z₁ hz₁ z₂ hz₂ => ?_⟩
  have hδ_le1 : δ ≤ 1 := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_sm : δ * (D.c₀ + D.c₁) ≤ 1 / 2 := by
    have : δ ≤ 1 / (2 * (D.c₀ + D.c₁)) := hδ_le.trans (min_le_left _ _)
    rw [le_div_iff₀ (mul_pos (by norm_num) (add_pos D.hc₀ D.hc₁))] at this; linarith
  set w₁ := (euc4ToEuc2Prod z₁).1; set w₂ := (euc4ToEuc2Prod z₂).1
  set x₂ := z₁ 2; set x₂' := z₂ 2; set x₃ := z₁ 3; set x₃' := z₂ 3
  have hx3_2 : |x₃| ≤ 2 := hz₁.2.2.trans (by linarith)
  have hx3'_2 : |x₃'| ≤ 2 := hz₂.2.2.trans (by linarith)
  set X₁ := (euc4ToEuc2Prod (D.Φ_lin δ z₁)).1; set X₂ := (euc4ToEuc2Prod (D.Φ_lin δ z₂)).1
  set Y₁ := (euc4ToEuc2Prod (D.Φ_lin δ z₁)).2; set Y₂ := (euc4ToEuc2Prod (D.Φ_lin δ z₂)).2
  set Dist := ‖D.Φ_lin δ z₁ - D.Φ_lin δ z₂‖
  have hDX : ‖X₁ - X₂‖ ≤ Dist := by
    have h : (euc4ToEuc2Prod (D.Φ_lin δ z₁ - D.Φ_lin δ z₂)).1 = X₁ - X₂ := by
      change (euc4ToEuc2ProdCLE_A6 (D.Φ_lin δ z₁ - D.Φ_lin δ z₂)).1 = _
      rw [map_sub]; rfl
    rw [← h]; exact norm_euc4PrjL_A6_le _
  have hDY : ‖Y₁ - Y₂‖ ≤ Dist := by
    have h : (euc4ToEuc2Prod (D.Φ_lin δ z₁ - D.Φ_lin δ z₂)).2 = Y₁ - Y₂ := by
      change (euc4ToEuc2ProdCLE_A6 (D.Φ_lin δ z₁ - D.Φ_lin δ z₂)).2 = _
      rw [map_sub]; rfl
    rw [← h]; exact norm_euc4PrjR_A6_le _
  have hX1_bd : ‖X₁‖ ≤ δ * M_X := by
    have h1 : X₁ = δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w₁) + x₂ • D.Bx_x x₃ + D.γB x₃) := by
      rw [show X₁ = (euc4ToEuc2Prod (D.Φ_lin δ z₁)).1 from rfl, D.Φ_lin_fst, neckSqW_A6_eq_self hz₁.1]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    have hval := (hLall_val x₃ w₁ hx3_2 hz₁.1).2.1
    have hBx : ‖x₂ • D.Bx_x x₃‖ ≤ 3 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hz₁.2.1 (D.norm_Bx_x_le x₃) (norm_nonneg _) (by positivity)
    have hγ := D.norm_γB_le x₃
    have h4ε : 4 * D.ε ≤ 1 := by linarith
    calc ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w₁) + x₂ • D.Bx_x x₃ + D.γB x₃‖
        ≤ ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w₁)‖ + ‖x₂ • D.Bx_x x₃‖ + ‖D.γB x₃‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ L_all + 3 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) + 4 * D.ε * (‖D.Bt₀‖ + ‖D.Bt₁‖) := by linarith
      _ ≤ M_X := by dsimp only [M_X, M_B]; nlinarith [norm_nonneg D.Bx₀, norm_nonneg D.Bx₁, norm_nonneg D.Bt₀, norm_nonneg D.Bt₁]
  let U : Euc 2 := (Y₁ - D.K_x x₃ X₁) - (Y₂ - D.K_x x₃' X₂)
  have hU_eq : U = WithLp.toLp 2 ![δ * (D.a_x x₃ * x₂ - D.a_x x₃' * x₂'),
      (neckHeightReparam δ D.c₀ D.c₁ x₃ - neckHeightReparam δ D.c₀ D.c₁ x₃') + δ * (D.b_x x₃ * x₂ - D.b_x x₃' * x₂')] := by
    have hY1_eq : Y₁ - D.K_x x₃ X₁ =
        WithLp.toLp 2 ![δ * (D.a_x x₃ * x₂), neckHeightReparam δ D.c₀ D.c₁ x₃ + δ * (D.b_x x₃ * x₂)] := by
      dsimp only [Y₁, X₁]; rw [D.Φ_lin_snd, add_sub_cancel_left]
    have hY2_eq : Y₂ - D.K_x x₃' X₂ =
        WithLp.toLp 2 ![δ * (D.a_x x₃' * x₂'), neckHeightReparam δ D.c₀ D.c₁ x₃' + δ * (D.b_x x₃' * x₂')] := by
      dsimp only [Y₂, X₂]; rw [D.Φ_lin_snd, add_sub_cancel_left]
    dsimp only [U]; rw [hY1_eq, hY2_eq]
    refine PiLp.ext fun i => match i with | 0 => by simp; ring | 1 => by simp; ring
  have hU_bd : ‖U‖ ≤ (1 + L_all) * Dist + δ * L_all * M_X * |x₃ - x₃'| := by
    have hrew : U = (Y₁ - Y₂) - D.K_x x₃' (X₁ - X₂) - (D.K_x x₃ - D.K_x x₃') X₁ := by
      dsimp only [U]; rw [map_sub, sub_apply]; abel
    rw [hrew]
    have hK' := (hLall_val x₃' w₂ hx3'_2 hz₂.1).2.2.1
    have hKl := (hLall_lip x₃ x₃' w₁ hx3_2 hx3'_2 hz₁.1).2.2.2.1
    calc ‖(Y₁ - Y₂) - D.K_x x₃' (X₁ - X₂) - (D.K_x x₃ - D.K_x x₃') X₁‖
        ≤ ‖Y₁ - Y₂‖ + ‖D.K_x x₃' (X₁ - X₂)‖ + ‖(D.K_x x₃ - D.K_x x₃') X₁‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ Dist + ‖D.K_x x₃'‖ * ‖X₁ - X₂‖ + ‖D.K_x x₃ - D.K_x x₃'‖ * ‖X₁‖ := by
          gcongr; exact (D.K_x x₃').le_opNorm _; exact (D.K_x x₃ - D.K_x x₃').le_opNorm _
      _ ≤ Dist + L_all * Dist + (L_all * |x₃ - x₃'|) * (δ * M_X) := by gcongr
      _ = (1 + L_all) * Dist + δ * L_all * M_X * |x₃ - x₃'| := by ring
  have hx2_bd : δ * |x₂ - x₂'| ≤ ((1 + L_all) / a_min) * Dist + δ * M_a2 * |x₃ - x₃'| := by
    have hU0 : |U 0| ≤ ‖U‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U (0 : Fin 2)
    have h0eq : U 0 = δ * (D.a_x x₃ * (x₂ - x₂') + (D.a_x x₃ - D.a_x x₃') * x₂') := by
      rw [hU_eq]; change δ * (D.a_x x₃ * x₂ - D.a_x x₃' * x₂') = _; ring
    have ha_lo : a_min ≤ D.a_x x₃ := D.a_x_ge_min x₃
    have ha_lip := (hLall_lip x₃ x₃' w₁ hx3_2 hx3'_2 hz₁.1).2.2.2.2.1
    have htri : δ * a_min * |x₂ - x₂'| ≤ |U 0| + δ * L_all * (3 * D.ε) * |x₃ - x₃'| := by
      have h1 : δ * D.a_x x₃ * |x₂ - x₂'| = |δ * (D.a_x x₃ * (x₂ - x₂'))| := by
        rw [abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (lt_of_lt_of_le hamin_pos ha_lo)]; ring
      have h2 : |δ * (D.a_x x₃ * (x₂ - x₂'))| ≤ |U 0| + |δ * ((D.a_x x₃ - D.a_x x₃') * x₂')| := by
        have : δ * (D.a_x x₃ * (x₂ - x₂')) = U 0 - δ * ((D.a_x x₃ - D.a_x x₃') * x₂') := by rw [h0eq]; ring
        rw [this]; exact abs_sub _ _
      have h3 : |δ * ((D.a_x x₃ - D.a_x x₃') * x₂')| ≤ δ * L_all * (3 * D.ε) * |x₃ - x₃'| := by
        rw [abs_mul, abs_mul, abs_of_pos hδ]
        calc δ * (|D.a_x x₃ - D.a_x x₃'| * |x₂'|) ≤ δ * ((L_all * |x₃ - x₃'|) * (3 * D.ε)) := by
              gcongr; exact hz₂.2.1
          _ = δ * L_all * (3 * D.ε) * |x₃ - x₃'| := by ring
      have hda : δ * a_min * |x₂ - x₂'| ≤ δ * D.a_x x₃ * |x₂ - x₂'| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_lo hδ.le) (abs_nonneg _)
      linarith
    have htot : δ * a_min * |x₂ - x₂'| ≤ (1 + L_all) * Dist + δ * (L_all * M_X + L_all * (3 * D.ε)) * |x₃ - x₃'| := by
      linarith
    calc δ * |x₂ - x₂'| = (δ * a_min * |x₂ - x₂'|) / a_min := by field_simp [hamin_pos.ne']
      _ ≤ ((1 + L_all) * Dist + δ * (L_all * M_X + L_all * (3 * D.ε)) * |x₃ - x₃'|) / a_min :=
          div_le_div_of_nonneg_right htot hamin_pos.le
      _ = ((1 + L_all) / a_min) * Dist + δ * M_a2 * |x₃ - x₃'| := by dsimp only [M_a2]; ring
  have hU1_bd : |neckHeightReparam δ D.c₀ D.c₁ x₃ - neckHeightReparam δ D.c₀ D.c₁ x₃'| ≤
      (1 + L_all) * (1 + L_all / a_min) * Dist +
      (if (x₃ ≤ -1 / 4 ∧ x₃' ≤ -1 / 4) ∨ (1 / 4 ≤ x₃ ∧ 1 / 4 ≤ x₃') then 0 else δ * M_y1 * |x₃ - x₃'|) := by
    split_ifs with hconst
    · have hβeq : neckBlendBeta_A6 x₃ = neckBlendBeta_A6 x₃' := by
        rcases hconst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [neckBlendBeta_A6_eq_zero h1, neckBlendBeta_A6_eq_zero h2]
        · rw [neckBlendBeta_A6_eq_one h1, neckBlendBeta_A6_eq_one h2]
      have hKeq : D.K_x x₃ = D.K_x x₃' := by unfold K_x; rw [hβeq]
      have haeq : D.a_x x₃ = D.a_x x₃' := by unfold a_x; rw [hβeq]
      have hbeq : D.b_x x₃ = D.b_x x₃' := by unfold b_x; rw [hβeq]
      have hU_c : ‖U‖ ≤ (1 + L_all) * Dist := by
        have hrew : U = (Y₁ - Y₂) - D.K_x x₃' (X₁ - X₂) := by dsimp only [U]; rw [hKeq, map_sub]; abel
        rw [hrew]
        have hK' := (hLall_val x₃' w₂ hx3'_2 hz₂.1).2.2.1
        calc ‖(Y₁ - Y₂) - D.K_x x₃' (X₁ - X₂)‖ ≤ ‖Y₁ - Y₂‖ + ‖D.K_x x₃' (X₁ - X₂)‖ := norm_sub_le _ _
          _ ≤ Dist + ‖D.K_x x₃'‖ * ‖X₁ - X₂‖ := by gcongr; exact (D.K_x x₃').le_opNorm _
          _ ≤ Dist + L_all * Dist := by gcongr
          _ = (1 + L_all) * Dist := by ring
      have hU0 : |U 0| ≤ (1 + L_all) * Dist :=
        (show |U 0| ≤ ‖U‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U (0 : Fin 2)).trans hU_c
      have hU1 : |U 1| ≤ (1 + L_all) * Dist :=
        (show |U 1| ≤ ‖U‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U (1 : Fin 2)).trans hU_c
      have hx2_c : δ * |x₂ - x₂'| ≤ ((1 + L_all) / a_min) * Dist := by
        have h0e : U 0 = δ * D.a_x x₃ * (x₂ - x₂') := by
          rw [hU_eq, haeq]; change δ * (D.a_x x₃' * x₂ - D.a_x x₃' * x₂') = _; ring
        have ha_lo := D.a_x_ge_min x₃
        rw [h0e, abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (lt_of_lt_of_le hamin_pos ha_lo)] at hU0
        have hda : δ * a_min * |x₂ - x₂'| ≤ δ * D.a_x x₃ * |x₂ - x₂'| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_lo hδ.le) (abs_nonneg _)
        have h1 : δ * a_min * |x₂ - x₂'| ≤ (1 + L_all) * Dist := hda.trans hU0
        calc δ * |x₂ - x₂'| = (δ * a_min * |x₂ - x₂'|) / a_min := by field_simp [hamin_pos.ne']
          _ ≤ ((1 + L_all) * Dist) / a_min := div_le_div_of_nonneg_right h1 hamin_pos.le
          _ = ((1 + L_all) / a_min) * Dist := by ring
      have h1e : neckHeightReparam δ D.c₀ D.c₁ x₃ - neckHeightReparam δ D.c₀ D.c₁ x₃' =
          U 1 - δ * D.b_x x₃ * (x₂ - x₂') := by
        rw [hU_eq, hbeq]
        change _ = ((neckHeightReparam δ D.c₀ D.c₁ x₃ - neckHeightReparam δ D.c₀ D.c₁ x₃') +
          δ * (D.b_x x₃' * x₂ - D.b_x x₃' * x₂')) - δ * D.b_x x₃' * (x₂ - x₂')
        ring
      rw [h1e, add_zero]
      have hb_le := (hLall_val x₃ w₁ hx3_2 hz₁.1).2.2.2.2
      calc |U 1 - δ * D.b_x x₃ * (x₂ - x₂')| ≤ |U 1| + |δ * D.b_x x₃ * (x₂ - x₂')| := abs_sub _ _
        _ = |U 1| + |D.b_x x₃| * (δ * |x₂ - x₂'|) := by rw [abs_mul, abs_mul, abs_of_pos hδ]; ring
        _ ≤ (1 + L_all) * Dist + L_all * (((1 + L_all) / a_min) * Dist) := by gcongr
        _ = (1 + L_all) * (1 + L_all / a_min) * Dist := by ring
    · have hU1 : |U 1| ≤ ‖U‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U (1 : Fin 2)
      have h1e : neckHeightReparam δ D.c₀ D.c₁ x₃ - neckHeightReparam δ D.c₀ D.c₁ x₃' =
          U 1 - δ * (D.b_x x₃ * (x₂ - x₂')) - δ * ((D.b_x x₃ - D.b_x x₃') * x₂') := by
        rw [hU_eq]
        change _ = ((neckHeightReparam δ D.c₀ D.c₁ x₃ - neckHeightReparam δ D.c₀ D.c₁ x₃') +
          δ * (D.b_x x₃ * x₂ - D.b_x x₃' * x₂')) - δ * (D.b_x x₃ * (x₂ - x₂')) - δ * ((D.b_x x₃ - D.b_x x₃') * x₂')
        ring
      have hb_le := (hLall_val x₃ w₁ hx3_2 hz₁.1).2.2.2.2
      have hb_lip := (hLall_lip x₃ x₃' w₁ hx3_2 hx3'_2 hz₁.1).2.2.2.2.2
      rw [h1e]
      calc |U 1 - δ * (D.b_x x₃ * (x₂ - x₂')) - δ * ((D.b_x x₃ - D.b_x x₃') * x₂')|
          ≤ |U 1| + |δ * (D.b_x x₃ * (x₂ - x₂'))| + |δ * ((D.b_x x₃ - D.b_x x₃') * x₂')| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ = |U 1| + |D.b_x x₃| * (δ * |x₂ - x₂'|) + δ * (|D.b_x x₃ - D.b_x x₃'| * |x₂'|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hδ]; ring
        _ ≤ ((1 + L_all) * Dist + δ * L_all * M_X * |x₃ - x₃'|) +
            L_all * (((1 + L_all) / a_min) * Dist + δ * M_a2 * |x₃ - x₃'|) +
            δ * ((L_all * |x₃ - x₃'|) * (3 * D.ε)) := by
            gcongr; exact hU1.trans hU_bd; exact hz₂.2.1
        _ = (1 + L_all) * (1 + L_all / a_min) * Dist + δ * M_y1 * |x₃ - x₃'| := by dsimp only [M_y1]; ring
  have hx3_bd : δ * |x₃ - x₃'| ≤ C_3 * Dist := by
    by_cases hconst : (x₃ ≤ -1 / 4 ∧ x₃' ≤ -1 / 4) ∨ (1 / 4 ≤ x₃ ∧ 1 / 4 ≤ x₃')
    · simp only [hconst, ↓reduceIte, add_zero] at hU1_bd
      have hζ_lb_all := neckHeightReparam_diff_lower_all hδ D.hc₀ D.hc₁ hδ_sm x₃ x₃'
      have hK3_c : 2 / c_min ≤ K_3 := le_max_right _ _
      calc δ * |x₃ - x₃'| = (δ * c_min * |x₃ - x₃'|) / c_min := by field_simp [hcmin_pos.ne']
        _ ≤ ((1 + L_all) * (1 + L_all / a_min) * Dist) / c_min :=
            div_le_div_of_nonneg_right (hζ_lb_all.trans hU1_bd) hcmin_pos.le
        _ ≤ C_3 * Dist := by
            dsimp only [C_3]
            have h1 : (1 + L_all) * (1 + L_all / a_min) * Dist / c_min =
                (1 + L_all) * (1 + L_all / a_min) * (1 / c_min) * Dist := by ring
            rw [h1]
            have h1c : 1 / c_min ≤ K_3 :=
              (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hcmin_pos.le).trans hK3_c
            gcongr
    · simp only [hconst, ↓reduceIte] at hU1_bd
      have hbig := neckHeightReparam_diff_lower_mid hδ D.hc₀ D.hc₁ hδ_sm hm₀_pos hm₀_bd hx3_2 hx3'_2 hconst
      have hδ_my : δ * M_y1 ≤ m₀ / 64 := by
        have h1 : δ ≤ m₀ / (64 * (M_y1 + 1)) := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        rw [le_div_iff₀ (by positivity)] at h1; nlinarith
      have hstep : (m₀ / 64) * |x₃ - x₃'| ≤ (1 + L_all) * (1 + L_all / a_min) * Dist := by
        nlinarith [abs_nonneg (x₃ - x₃')]
      have hK3_m : 64 / m₀ ≤ K_3 := le_max_left _ _
      have h3_unsc : |x₃ - x₃'| ≤ C_3 * Dist := by
        calc |x₃ - x₃'| = ((m₀ / 64) * |x₃ - x₃'|) * (64 / m₀) := by field_simp [hm₀_pos.ne']
          _ ≤ ((1 + L_all) * (1 + L_all / a_min) * Dist) * (64 / m₀) := by gcongr
          _ = (1 + L_all) * (1 + L_all / a_min) * (64 / m₀) * Dist := by ring
          _ ≤ C_3 * Dist := by dsimp only [C_3]; gcongr
      calc δ * |x₃ - x₃'| ≤ 1 * |x₃ - x₃'| := by gcongr
        _ = |x₃ - x₃'| := one_mul _
        _ ≤ C_3 * Dist := h3_unsc
  have hx2_fin : δ * |x₂ - x₂'| ≤ C_2 * Dist := by
    calc δ * |x₂ - x₂'| ≤ ((1 + L_all) / a_min) * Dist + M_a2 * (δ * |x₃ - x₃'|) := by linarith
      _ ≤ ((1 + L_all) / a_min) * Dist + M_a2 * (C_3 * Dist) := by gcongr
      _ = C_2 * Dist := by dsimp only [C_2]; ring
  have hw_fin : δ * ‖w₁ - w₂‖ ≤ C_w * Dist := by
    have hX1_e : X₁ = δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w₁) + x₂ • D.Bx_x x₃ + D.γB x₃) := by
      rw [show X₁ = (euc4ToEuc2Prod (D.Φ_lin δ z₁)).1 from rfl, D.Φ_lin_fst, neckSqW_A6_eq_self hz₁.1]
    have hX2_e : X₂ = δ • (D.P_x x₃' (blendCapMap (D.lamPath x₃') w₂) + x₂' • D.Bx_x x₃' + D.γB x₃') := by
      rw [show X₂ = (euc4ToEuc2Prod (D.Φ_lin δ z₂)).1 from rfl, D.Φ_lin_fst, neckSqW_A6_eq_self hz₂.1]
    have hdiff : δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w₁) - D.P_x x₃ (blendCapMap (D.lamPath x₃) w₂)) =
        (X₁ - X₂) - δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w₂) - D.P_x x₃' (blendCapMap (D.lamPath x₃') w₂)) -
        δ • ((x₂ - x₂') • D.Bx_x x₃) - δ • (x₂' • (D.Bx_x x₃ - D.Bx_x x₃')) - δ • (D.γB x₃ - D.γB x₃') := by
      rw [hX1_e, hX2_e]; module
    have hlip2 := hLall_lip x₃ x₃' w₂ hx3_2 hx3'_2 hz₂.1
    have hnorm_le : δ * (c_w * ‖w₁ - w₂‖) ≤
        Dist + δ * L_all * |x₃ - x₃'| + δ * D.M_B * |x₂ - x₂'| + δ * (3 * D.ε * L_all) * |x₃ - x₃'| + δ * L_all * |x₃ - x₃'| := by
      have h1 : δ * (c_w * ‖w₁ - w₂‖) ≤ ‖δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w₁) -
          D.P_x x₃ (blendCapMap (D.lamPath x₃) w₂))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        exact mul_le_mul_of_nonneg_left (hPbl_cl x₃ w₁ w₂ hz₁.1 hz₂.1) hδ.le
      rw [hdiff] at h1
      have htri : ‖(X₁ - X₂) - δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w₂) - D.P_x x₃' (blendCapMap (D.lamPath x₃') w₂)) -
            δ • ((x₂ - x₂') • D.Bx_x x₃) - δ • (x₂' • (D.Bx_x x₃ - D.Bx_x x₃')) - δ • (D.γB x₃ - D.γB x₃')‖ ≤
          ‖X₁ - X₂‖ +
            ‖δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w₂) - D.P_x x₃' (blendCapMap (D.lamPath x₃') w₂))‖ +
            ‖δ • ((x₂ - x₂') • D.Bx_x x₃)‖ +
            ‖δ • (x₂' • (D.Bx_x x₃ - D.Bx_x x₃'))‖ +
            ‖δ • (D.γB x₃ - D.γB x₃')‖ :=
        (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl)
      have ht1 : ‖δ • (D.P_x x₃ (blendCapMap (D.lamPath x₃) w₂) - D.P_x x₃' (blendCapMap (D.lamPath x₃') w₂))‖ ≤
          δ * L_all * |x₃ - x₃'| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        calc δ * _ ≤ δ * (L_all * |x₃ - x₃'|) := by gcongr; exact hlip2.1
          _ = _ := by ring
      have ht2 : ‖δ • ((x₂ - x₂') • D.Bx_x x₃)‖ ≤ δ * D.M_B * |x₂ - x₂'| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
        have hBxM : ‖D.Bx_x x₃‖ ≤ D.M_B :=
          (D.norm_Bx_x_le x₃).trans (by unfold M_B; linarith [norm_nonneg D.Bt₀, norm_nonneg D.Bt₁])
        calc δ * (|x₂ - x₂'| * ‖D.Bx_x x₃‖) ≤ δ * (|x₂ - x₂'| * D.M_B) := by gcongr
          _ = δ * D.M_B * |x₂ - x₂'| := by ring
      have ht3 : ‖δ • (x₂' • (D.Bx_x x₃ - D.Bx_x x₃'))‖ ≤ δ * (3 * D.ε * L_all) * |x₃ - x₃'| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
        calc δ * (|x₂'| * ‖D.Bx_x x₃ - D.Bx_x x₃'‖) ≤ δ * ((3 * D.ε) * (L_all * |x₃ - x₃'|)) := by
              gcongr; exact hz₂.2.1; exact hlip2.2.1
          _ = δ * (3 * D.ε * L_all) * |x₃ - x₃'| := by ring
      have ht4 : ‖δ • (D.γB x₃ - D.γB x₃')‖ ≤ δ * L_all * |x₃ - x₃'| := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        calc δ * _ ≤ δ * (L_all * |x₃ - x₃'|) := by gcongr; exact hlip2.2.2.1
          _ = _ := by ring
      linarith
    calc δ * ‖w₁ - w₂‖ = (δ * (c_w * ‖w₁ - w₂‖)) / c_w := by field_simp [hc_w_pos.ne']
      _ ≤ (Dist + (2 * L_all + 3 * D.ε * L_all) * (δ * |x₃ - x₃'|) + D.M_B * (δ * |x₂ - x₂'|)) / c_w :=
          div_le_div_of_nonneg_right (by linarith) hc_w_pos.le
      _ ≤ (Dist + (2 * L_all + 3 * D.ε * L_all) * (C_3 * Dist) + D.M_B * (C_2 * Dist)) / c_w := by gcongr
      _ = C_w * Dist := by dsimp only [C_w]; ring
  have hz_sum : ‖z₁ - z₂‖ ≤ ‖w₁ - w₂‖ + |x₂ - x₂'| + |x₃ - x₃'| := by
    have hsq : ‖z₁ - z₂‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 + |x₂ - x₂'| ^ 2 + |x₃ - x₃'| ^ 2 := by
      have h1 := norm_sq_euc4_split_A6 (z₁ - z₂)
      have hwsub : (euc4ToEuc2Prod (z₁ - z₂)).1 = w₁ - w₂ := by
        change (euc4ToEuc2ProdCLE_A6 (z₁ - z₂)).1 = _; rw [map_sub]; rfl
      rw [hwsub, PiLp.sub_apply, PiLp.sub_apply, ← sq_abs (x₂ - x₂'), ← sq_abs (x₃ - x₃')] at h1
      exact h1
    nlinarith only [hsq, norm_nonneg (z₁ - z₂), norm_nonneg (w₁ - w₂), abs_nonneg (x₂ - x₂'), abs_nonneg (x₃ - x₃')]
  have hδz : δ * ‖z₁ - z₂‖ ≤ (C_w + C_2 + C_3 + 1) * Dist := by
    have hDist_nn : 0 ≤ Dist := norm_nonneg _
    calc δ * ‖z₁ - z₂‖ ≤ δ * (‖w₁ - w₂‖ + |x₂ - x₂'| + |x₃ - x₃'|) := mul_le_mul_of_nonneg_left hz_sum hδ.le
      _ = δ * ‖w₁ - w₂‖ + δ * |x₂ - x₂'| + δ * |x₃ - x₃'| := by ring
      _ ≤ C_w * Dist + C_2 * Dist + C_3 * Dist := by linarith only [hw_fin, hx2_fin, hx3_bd]
      _ ≤ (C_w + C_2 + C_3 + 1) * Dist := by linarith only [hDist_nn]
  have hc_pos : 0 < C_w + C_2 + C_3 + 1 := by positivity
  calc c_lin * δ * ‖z₁ - z₂‖ = (1 / (4 * (C_w + C_2 + C_3 + 1))) * (δ * ‖z₁ - z₂‖) := by dsimp only [c_lin]; ring
    _ ≤ (1 / (4 * (C_w + C_2 + C_3 + 1))) * ((C_w + C_2 + C_3 + 1) * Dist) := by gcongr
    _ = Dist / 4 := by field_simp [hc_pos.ne']
    _ ≤ Dist := by linarith only [norm_nonneg (D.Φ_lin δ z₁ - D.Φ_lin δ z₂)]

/-! ## Section 5 — Single-Endpoint and Total `o(δ)` `C¹` Remainder Estimates -/

lemma end_A_bounds (D : NeckBlendData_A6)
    {η₂ M_bl δ : ℝ} (hη₂_pos : 0 < η₂) (hη₂_le1 : η₂ ≤ 1) (hMbl_pos : 0 < M_bl) (hδ : 0 < δ)
    (z : Euc4) (hz : z ∈ D.B_cyl) (s_end : ℝ) (hs_abs : |s_end| = 1)
    (lam_e : ℝ) (cap_e : Euc 2 → Euc 2)
    (hcap_cd : ContDiffOn ℝ ∞ cap_e {w : Euc 2 | ‖w‖ < 3})
    (hcap_e : ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖cap_e w - δ • blendCapMap lam_e w‖ ≤ η₂ * δ ∧
      ‖fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) w‖ ≤ η₂ * δ)
    (hbl_val : ‖blendCapMap lam_e (euc4ToEuc2Prod z).1‖ ≤ M_bl)
    (hbl_fd : ‖fderiv ℝ (fun w => blendCapMap lam_e (neckSqW_A6 w)) (euc4ToEuc2Prod z).1‖ ≤ M_bl) :
    let A : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4 (cap_e (neckSqW_A6 (euc4ToEuc2Prod q).1), WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)])
    let A_lin : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4 (δ • blendCapMap lam_e (neckSqW_A6 (euc4ToEuc2Prod q).1),
        WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)])
    ‖A z‖ ≤ δ * (2 * M_bl + 16) ∧
    ContDiffAt ℝ ∞ A z ∧
    DifferentiableAt ℝ A_lin z ∧
    ‖A z - A_lin z‖ ≤ η₂ * δ ∧
    ‖fderiv ℝ (fun q => A q - A_lin q) z‖ ≤ η₂ * δ ∧
    ‖fderiv ℝ A z‖ ≤ (2 * M_bl + 16) * δ := by
  intro A A_lin
  have hε := D.ε_pos
  have hε_le := D.ε_le
  have hw_52 : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 := hz.1
  have hw_lt21 : ‖(euc4ToEuc2Prod z).1‖ < 21 / 8 := lt_of_le_of_lt hw_52 (by norm_num)
  have hAz_norm : ‖A z‖ ≤ δ * (2 * M_bl + 16) := by
    have hc_e := (hcap_e _ hw_52).1
    have hcap_n : ‖cap_e (euc4ToEuc2Prod z).1‖ ≤ (M_bl + 1) * δ := by
      have h1 : ‖δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ ≤ δ * M_bl := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left hbl_val hδ.le
      calc ‖cap_e (euc4ToEuc2Prod z).1‖
          = ‖(cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1) +
              δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ := by abel_nf
        _ ≤ ‖cap_e (euc4ToEuc2Prod z).1 - δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ +
            ‖δ • blendCapMap lam_e (euc4ToEuc2Prod z).1‖ := norm_add_le _ _
        _ ≤ η₂ * δ + δ * M_bl := add_le_add hc_e h1
        _ ≤ 1 * δ + δ * M_bl := by nlinarith
        _ = (M_bl + 1) * δ := by ring
    have hns : ‖A z‖ ^ 2 = ‖cap_e (euc4ToEuc2Prod z).1‖ ^ 2 + (δ * z 2) ^ 2 + (δ * (z 3 - s_end)) ^ 2 := by
      dsimp only [A]; rw [neckSqW_A6_eq_self (hw_52.trans (by norm_num))]
      rw [norm_sq_euc4_split_A6, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hz2_b : |z 2| ≤ 1 := hz.2.1.trans (by linarith)
    have hz3_b : |z 3 - s_end| ≤ 3 := by
      calc |z 3 - s_end| ≤ |z 3| + |s_end| := abs_sub _ _
        _ ≤ (1 + 2 * D.ε) + 1 := by rw [hs_abs]; linarith [hz.2.2]
        _ ≤ 3 := by linarith
    have hsq2 : |z 2| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (z 2)]
    have hsq3 : |z 3 - s_end| ^ 2 ≤ 9 := by nlinarith [abs_nonneg (z 3 - s_end)]
    have h1 : (δ * z 2) ^ 2 ≤ (1 * δ) ^ 2 := by
      rw [mul_pow, ← sq_abs (z 2)]; nlinarith [sq_nonneg δ]
    have h2 : (δ * (z 3 - s_end)) ^ 2 ≤ (3 * δ) ^ 2 := by
      rw [mul_pow, ← sq_abs (z 3 - s_end)]; nlinarith [sq_nonneg δ]
    nlinarith [norm_nonneg (A z), norm_nonneg (cap_e (euc4ToEuc2Prod z).1)]
  have hpair2_cd : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)] : Euc 2)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
      | 0 => contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff (n := ∞))
      | 1 => contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff (n := ∞)).sub contDiff_const))
  have hcap_comp_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => cap_e (neckSqW_A6 (euc4ToEuc2Prod q).1)) z :=
    (hcap_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (lt_trans (neckSqW_A6_norm_lt _) (by norm_num)))).comp z
      (neckSqW_A6_contDiff.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff).contDiffAt)
  have hA_cd : ContDiffAt ℝ ∞ A z :=
    euc4ToEuc2ProdCLE_A6.symm.contDiff.contDiffAt.comp z (hcap_comp_cd.prodMk hpair2_cd.contDiffAt)
  have hA_d : DifferentiableAt ℝ A z := hA_cd.differentiableAt (by simp)
  have hAlin_d : DifferentiableAt ℝ A_lin z := by
    have hbl_at : ContDiffAt ℝ ∞ (fun q : Euc4 => blendCapMap lam_e (neckSqW_A6 (euc4ToEuc2Prod q).1)) z :=
      (contDiffAt_blendCapMap (lam := lam_e) (lt_trans (neckSqW_A6_norm_lt _) (by norm_num))).comp
        (g := fun p : ℝ × Euc 2 => blendCapMap p.1 p.2)
        (f := fun q : Euc4 => (lam_e, neckSqW_A6 (euc4ToEuc2Prod q).1)) z
        (contDiffAt_const.prodMk
          (neckSqW_A6_contDiff.contDiffAt.comp z (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff).contDiffAt))
    exact (euc4ToEuc2ProdCLE_A6.symm.contDiff.contDiffAt.comp z
      ((hbl_at.const_smul δ).prodMk hpair2_cd.contDiffAt)).differentiableAt (by simp)
  have hAdiff_ev : (fun q => A q - A_lin q) =ᶠ[𝓝 z]
      fun q => euc4IncL_A6 (cap_e (euc4PrjL_A6 q) - δ • blendCapMap lam_e (euc4PrjL_A6 q)) := by
    have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 21 / 8} :=
      isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ToEuc2ProdCLE_A6.continuous)) continuous_const
    filter_upwards [hO.mem_nhds hw_lt21] with q hq
    dsimp only [A, A_lin]; rw [neckSqW_A6_eq_self hq.le, euc4IncL_A6_apply, euc4PrjL_A6_apply]
    refine PiLp.ext fun i => match i with
      | 0 => by simp [euc2ProdToEuc4]
      | 1 => by simp [euc2ProdToEuc4]
      | 2 => by simp [euc2ProdToEuc4]
      | 3 => by simp [euc2ProdToEuc4]
  have hAdiff_n : ‖A z - A_lin z‖ ≤ η₂ * δ := by
    rw [hAdiff_ev.eq_of_nhds, norm_euc4IncL_A6_eq, euc4PrjL_A6_apply]
    exact (hcap_e _ hw_52).1
  have hAdiff_fd : ‖fderiv ℝ (fun q => A q - A_lin q) z‖ ≤ η₂ * δ := by
    rw [hAdiff_ev.fderiv_eq]
    have hdiff_g : DifferentiableAt ℝ (fun u : Euc 2 => cap_e u - δ • blendCapMap lam_e u) (euc4PrjL_A6 z) := by
      rw [euc4PrjL_A6_apply]
      have h1 := (hcap_cd.contDiffAt ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (lt_of_le_of_lt hw_52 (by norm_num)))).differentiableAt (by simp)
      have h2 := ((contDiffAt_blendCapMap (lam := lam_e) (lt_of_le_of_lt hw_52 (by norm_num))).comp
        (g := fun p : ℝ × Euc 2 => blendCapMap p.1 p.2)
        (f := fun u : Euc 2 => (lam_e, u)) (euc4ToEuc2Prod z).1
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      exact h1.sub (h2.const_smul δ)
    have hcomp := euc4IncL_A6.hasFDerivAt.comp z (hdiff_g.hasFDerivAt.comp z euc4PrjL_A6.hasFDerivAt)
    have hfeq : fderiv ℝ (fun q : Euc4 => euc4IncL_A6 (cap_e (euc4PrjL_A6 q) - δ • blendCapMap lam_e (euc4PrjL_A6 q))) z =
        euc4IncL_A6.comp ((fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1).comp euc4PrjL_A6) := by
      rw [← euc4PrjL_A6_apply z]; exact hcomp.fderiv
    rw [hfeq]
    calc ‖euc4IncL_A6.comp ((fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1).comp euc4PrjL_A6)‖
        ≤ ‖euc4IncL_A6‖ * ‖(fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1).comp euc4PrjL_A6‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) (euc4ToEuc2Prod z).1‖ * ‖euc4PrjL_A6‖) :=
          mul_le_mul opNorm_euc4IncL_A6_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((η₂ * δ) * 1) := by gcongr; exact (hcap_e _ hw_52).2; exact opNorm_euc4PrjL_A6_le
      _ = η₂ * δ := by ring
  have hAlin_fd : ‖fderiv ℝ A_lin z‖ ≤ (M_bl + 2) * δ := by
    have hbl_diff : DifferentiableAt ℝ (fun w => blendCapMap lam_e (neckSqW_A6 w)) (euc4PrjL_A6 z) := by
      rw [euc4PrjL_A6_apply]
      exact ((contDiffAt_blendCapMap (lam := lam_e) (lt_trans (neckSqW_A6_norm_lt _) (by norm_num))).comp
        (g := fun p : ℝ × Euc 2 => blendCapMap p.1 p.2)
        (f := fun w : Euc 2 => (lam_e, neckSqW_A6 w)) (euc4ToEuc2Prod z).1
        (contDiffAt_const.prodMk neckSqW_A6_contDiff.contDiffAt)).differentiableAt (by simp)
    have hAlin_eq : A_lin = fun q =>
        euc4IncL_A6 (δ • blendCapMap lam_e (neckSqW_A6 (euc4PrjL_A6 q))) +
          δ • (euc4IncR_A6.comp euc4PrjR_A6) q - WithLp.toLp 2 ![0, 0, 0, δ * s_end] := by
      funext q; refine PiLp.ext fun i => match i with
        | 0 => by simp [A_lin, euc4IncL_A6, euc4IncR_A6, euc4PrjL_A6, euc4PrjR_A6, euc4ToEuc2ProdCLE_A6, euc4ToEuc2Prod, euc2ProdToEuc4]
        | 1 => by simp [A_lin, euc4IncL_A6, euc4IncR_A6, euc4PrjL_A6, euc4PrjR_A6, euc4ToEuc2ProdCLE_A6, euc4ToEuc2Prod, euc2ProdToEuc4]
        | 2 => by simp [A_lin, euc4IncL_A6, euc4IncR_A6, euc4PrjL_A6, euc4PrjR_A6, euc4ToEuc2ProdCLE_A6, euc4ToEuc2Prod, euc2ProdToEuc4]
        | 3 => by simp [A_lin, euc4IncL_A6, euc4IncR_A6, euc4PrjL_A6, euc4PrjR_A6, euc4ToEuc2ProdCLE_A6, euc4ToEuc2Prod, euc2ProdToEuc4]; ring
    have h1 := euc4IncL_A6.hasFDerivAt.comp z ((hbl_diff.hasFDerivAt.const_smul δ).comp z euc4PrjL_A6.hasFDerivAt)
    have h2 := (δ • (euc4IncR_A6.comp euc4PrjR_A6)).hasFDerivAt (x := z)
    have h3 := (h1.add h2).sub (hasFDerivAt_const (WithLp.toLp 2 ![(0 : ℝ), 0, 0, δ * s_end] : Euc4) z)
    have hfeq : fderiv ℝ A_lin z =
        (euc4IncL_A6.comp ((δ • fderiv ℝ (fun w => blendCapMap lam_e (neckSqW_A6 w)) (euc4ToEuc2Prod z).1).comp euc4PrjL_A6)) +
          δ • (euc4IncR_A6.comp euc4PrjR_A6) - 0 := by
      rw [hAlin_eq, ← euc4PrjL_A6_apply z]; exact h3.fderiv
    rw [hfeq, sub_zero]
    calc ‖euc4IncL_A6.comp ((δ • fderiv ℝ (fun w => blendCapMap lam_e (neckSqW_A6 w)) (euc4ToEuc2Prod z).1).comp euc4PrjL_A6) +
            δ • (euc4IncR_A6.comp euc4PrjR_A6)‖
        ≤ ‖euc4IncL_A6.comp ((δ • fderiv ℝ (fun w => blendCapMap lam_e (neckSqW_A6 w)) (euc4ToEuc2Prod z).1).comp euc4PrjL_A6)‖ +
          ‖δ • (euc4IncR_A6.comp euc4PrjR_A6)‖ := norm_add_le _ _
      _ ≤ ‖euc4IncL_A6‖ * (‖δ • fderiv ℝ (fun w => blendCapMap lam_e (neckSqW_A6 w)) (euc4ToEuc2Prod z).1‖ * ‖euc4PrjL_A6‖) +
          δ * ‖euc4IncR_A6.comp euc4PrjR_A6‖ := by
          gcongr
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      _ ≤ 1 * ((δ * M_bl) * 1) + δ * 1 := by
          gcongr
          · exact opNorm_euc4IncL_A6_le
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]; exact mul_le_mul_of_nonneg_left hbl_fd hδ.le
          · exact opNorm_euc4PrjL_A6_le
          · exact opNorm_euc4IncR_comp_prjR_A6_le
      _ ≤ (M_bl + 2) * δ := by linarith
  have hA_fd : ‖fderiv ℝ A z‖ ≤ (2 * M_bl + 16) * δ := by
    have hsub_fd : fderiv ℝ (fun q => A q - A_lin q) z = fderiv ℝ A z - fderiv ℝ A_lin z :=
      (hA_d.hasFDerivAt.sub hAlin_d.hasFDerivAt).fderiv
    have hadd : fderiv ℝ A z = fderiv ℝ (fun q => A q - A_lin q) z + fderiv ℝ A_lin z := by
      rw [hsub_fd, sub_add_cancel]
    rw [hadd]
    exact (norm_add_le _ _).trans (by nlinarith)
  exact ⟨hAz_norm, hA_cd, hAlin_d, hAdiff_n, hAdiff_fd, hA_fd⟩

lemma end_remainder_small (D : NeckBlendData_A6)
    {η M_bl M_χ M_H r_rem δ : ℝ} (hη : 0 < η) (hMbl_pos : 0 < M_bl)
    (hMχ_ge1 : 1 ≤ M_χ) (hMH_pos : 0 < M_H) (hrrem_pos : 0 < r_rem) (hrrem_le : r_rem ≤ D.r_H / 2)
    (hδ : 0 < δ)
    (hδr : δ * (2 * M_bl + 16) < r_rem)
    (z : Euc4) (hz : z ∈ D.B_cyl)
    (s_end : ℝ) (H_e : Euc4 → Euc4) (H_eg : Euc4 → Euc4)
    (hHe_cd : ContDiffOn ℝ ∞ H_e (Metric.ball 0 D.r_H))
    (hHeg_eq : H_eg = H_e ∘ D.sqH)
    (hHe_0 : H_e 0 = WithLp.toLp 2 ![0, 0, 0, s_end])
    (hHe_fd : ∀ u : Euc4, ‖u‖ ≤ r_rem →
      ‖fderiv ℝ H_e u - fderiv ℝ H_e 0‖ ≤ η / (8 * M_χ * (2 * M_bl + 16)))
    (lam_e : ℝ) (cap_e : Euc 2 → Euc 2)
    (hcap_cd : ContDiffOn ℝ ∞ cap_e {w : Euc 2 | ‖w‖ < 3})
    (hcap_e : ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖cap_e w - δ • blendCapMap lam_e w‖ ≤ min 1 (η / (8 * M_χ * M_H)) * δ ∧
      ‖fderiv ℝ (fun u => cap_e u - δ • blendCapMap lam_e u) w‖ ≤ min 1 (η / (8 * M_χ * M_H)) * δ)
    (hbl_val : ‖blendCapMap lam_e (euc4ToEuc2Prod z).1‖ ≤ M_bl)
    (hbl_fd : ‖fderiv ℝ (fun w => blendCapMap lam_e (neckSqW_A6 w)) (euc4ToEuc2Prod z).1‖ ≤ M_bl)
    (hH_op : ‖fderiv ℝ H_e 0‖ ≤ M_H)
    (hΦlin_end : ∀ q : Euc4, ‖(euc4ToEuc2Prod q).1‖ ≤ 21 / 8 → |q 3 - s_end| ≤ 3 * D.ε →
      D.Φ_lin δ q = WithLp.toLp 2 ![0, 0, 0, s_end] +
        fderiv ℝ H_e 0 (euc2ProdToEuc4 (δ • blendCapMap lam_e (euc4ToEuc2Prod q).1,
          WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)])))
    (hχ_d : |deriv (blendBump1D_A6 D.ε s_end (2 * D.ε)) (z 3)| ≤ M_χ)
    (hs_abs : |s_end| = 1) :
    let A : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4 (cap_e (neckSqW_A6 (euc4ToEuc2Prod q).1), WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)])
    let term : Euc4 → Euc4 := fun q => blendBump1D_A6 D.ε s_end (2 * D.ε) (q 3) • (H_eg (A q) - D.Φ_lin δ q)
    ‖A z‖ ≤ r_rem ∧ ‖term z‖ ≤ (η / 2) * δ ∧ ‖fderiv ℝ term z‖ ≤ (η / 2) * δ := by
  intro A term
  have hε := D.ε_pos
  have hMχ_pos : 0 < M_χ := by linarith
  let C_A : ℝ := 2 * M_bl + 16
  let η₁ : ℝ := η / (8 * M_χ * C_A)
  let η₂ : ℝ := min 1 (η / (8 * M_χ * M_H))
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₂_pos : 0 < η₂ := lt_min one_pos (by positivity)
  have hw_lt21 : ‖(euc4ToEuc2Prod z).1‖ < 21 / 8 := lt_of_le_of_lt hz.1 (by norm_num)
  let A_lin : Euc4 → Euc4 := fun q =>
    euc2ProdToEuc4 (δ • blendCapMap lam_e (neckSqW_A6 (euc4ToEuc2Prod q).1),
      WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)])
  obtain ⟨hAz_norm, hA_cd, hAlin_d, hAdiff_n, hAdiff_fd, hA_fd⟩ :=
    D.end_A_bounds hη₂_pos (min_le_left _ _) hMbl_pos hδ z hz s_end hs_abs lam_e cap_e hcap_cd hcap_e hbl_val hbl_fd
  have hA_d : DifferentiableAt ℝ A z := hA_cd.differentiableAt (by simp)
  have hAz_r : ‖A z‖ ≤ r_rem := hAz_norm.trans hδr.le
  refine ⟨hAz_r, ?_⟩
  have hR_d : DifferentiableAt ℝ (fun q => H_eg (A q) - D.Φ_lin δ q) z := by
    have hHeg_d : DifferentiableAt ℝ H_eg (A z) := by
      rw [hHeg_eq]; exact (hHe_cd.comp_contDiff D.sqH_contDiff D.sqH_mem_ball).differentiable (by simp) (A z)
    exact (hHeg_d.comp z hA_d).sub ((D.Φ_lin_contDiff δ).differentiable (by simp) z)
  by_cases hfar : 3 * D.ε < |z 3 - s_end|
  · have hev0 : term =ᶠ[𝓝 z] fun _ => (0 : Euc4) := by
      have hO : IsOpen {q : Euc4 | 3 * D.ε < |q 3 - s_end|} :=
        isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.sub continuous_const).abs)
      filter_upwards [hO.mem_nhds hfar] with q hq
      dsimp only [term]
      rw [blendBump1D_A6_eq_zero hε (by positivity : 0 < 2 * D.ε) (by linarith : 2 * D.ε + D.ε ≤ |q 3 - s_end|),
        zero_smul]
    rw [hev0.eq_of_nhds, norm_zero, hev0.fderiv_eq, (hasFDerivAt_const (0 : Euc4) z).fderiv, norm_zero]
    exact ⟨by positivity, by positivity⟩
  · push Not at hfar
    by_cases hbdry : |z 3 - s_end| = 3 * D.ε
    · have hb0 : blendBump1D_A6 D.ε s_end (2 * D.ε) (z 3) = 0 :=
        blendBump1D_A6_eq_zero hε (by positivity) (by linarith)
      have hdb0 : deriv (blendBump1D_A6 D.ε s_end (2 * D.ε)) (z 3) = 0 :=
        blendBump1D_A6_deriv_eq_zero_at_outer hε (by positivity) (by linarith)
      have hterm0 : term z = 0 := by dsimp only [term]; rw [hb0, zero_smul]
      have hχ_fd : HasFDerivAt (fun q : Euc4 => blendBump1D_A6 D.ε s_end (2 * D.ε) (q 3)) (0 : Euc4 →L[ℝ] ℝ) z := by
        have h := HasDerivAt.comp_hasFDerivAt (h₂ := blendBump1D_A6 D.ε s_end (2 * D.ε))
          (f := fun q : Euc4 => q 3) z
          ((blendBump1D_A6_contDiff D.ε s_end (2 * D.ε)).differentiable (by simp) (z 3)).hasDerivAt
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
        rw [hdb0, zero_smul] at h
        exact h
      have hterm_fd : fderiv ℝ term z = 0 := by
        have h := hχ_fd.smul hR_d.hasFDerivAt
        have hfeq : fderiv ℝ term z =
            blendBump1D_A6 D.ε s_end (2 * D.ε) (z 3) • fderiv ℝ (fun q => H_eg (A q) - D.Φ_lin δ q) z +
              (0 : Euc4 →L[ℝ] ℝ).smulRight (H_eg (A z) - D.Φ_lin δ z) := h.fderiv
        rw [hfeq, hb0, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero]
      rw [hterm0, norm_zero, hterm_fd, norm_zero]
      exact ⟨by positivity, by positivity⟩
    · have hlt3 : |z 3 - s_end| < 3 * D.ε := lt_of_le_of_ne hfar hbdry
      let G_e : Euc4 → Euc4 := fun u => H_e u - H_e 0 - fderiv ℝ H_e 0 u
      have hGe_cd : ContDiffOn ℝ ∞ G_e (Metric.ball 0 D.r_H) :=
        (hHe_cd.sub contDiffOn_const).sub (fderiv ℝ H_e 0).contDiff.contDiffOn
      have hGe_0 : G_e 0 = 0 := by dsimp only [G_e]; simp
      have hGe_fd : ∀ u : Euc4, ‖u‖ ≤ r_rem → ‖fderiv ℝ G_e u‖ ≤ η₁ := fun u hu => by
        have hu_ball : u ∈ Metric.ball (0 : Euc4) D.r_H :=
          mem_ball_zero_iff.mpr (lt_of_le_of_lt (hu.trans hrrem_le) (by linarith [D.hrH]))
        have h1 : HasFDerivAt H_e (fderiv ℝ H_e u) u :=
          ((hHe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu_ball)).differentiableAt (by simp)).hasFDerivAt
        have h2 := (h1.sub (hasFDerivAt_const (H_e 0) u)).sub (fderiv ℝ H_e 0).hasFDerivAt
        have h2eq : fderiv ℝ G_e u = fderiv ℝ H_e u - 0 - fderiv ℝ H_e 0 := h2.fderiv
        rw [h2eq, sub_zero]; exact hHe_fd u hu
      have hGe_val : ‖G_e (A z)‖ ≤ η₁ * ‖A z‖ := by
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := G_e)
          (fun u hu => (hGe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
            (mem_ball_zero_iff.mpr (lt_of_le_of_lt ((mem_closedBall_zero_iff.mp hu).trans hrrem_le) (by linarith [D.hrH]))))).differentiableAt (by simp))
          (fun u hu => hGe_fd u (mem_closedBall_zero_iff.mp hu))
          (convex_closedBall (0 : Euc4) r_rem) (mem_closedBall_self hrrem_pos.le) (mem_closedBall_zero_iff.mpr hAz_r)
        simpa only [hGe_0, sub_zero] using hmv
      have hR_ev : (fun q => H_eg (A q) - D.Φ_lin δ q) =ᶠ[𝓝 z]
          fun q => G_e (A q) + fderiv ℝ H_e 0 (A q - A_lin q) := by
        have hO1 : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 21 / 8} :=
          isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ToEuc2ProdCLE_A6.continuous)) continuous_const
        have hO2 : IsOpen {q : Euc4 | |q 3 - s_end| < 3 * D.ε} :=
          isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.sub continuous_const).abs) continuous_const
        have hO3 : ∀ᶠ q in 𝓝 z, ‖A q‖ < D.r_H / 2 :=
          (hA_cd.continuousAt.norm).preimage_mem_nhds
            (isOpen_Iio.mem_nhds (lt_of_le_of_lt hAz_norm (lt_of_lt_of_le hδr hrrem_le)))
        have halg : ∀ u v : Euc4, H_e u - (H_e 0 + fderiv ℝ H_e 0 v) = G_e u + fderiv ℝ H_e 0 (u - v) := fun u v => by
          dsimp only [G_e]; rw [map_sub]; abel
        filter_upwards [hO1.mem_nhds hw_lt21, hO2.mem_nhds hlt3, hO3] with q hq1 hq2 hq3
        rw [hHeg_eq, Function.comp_apply, D.sqH_eq_self hq3.le, hΦlin_end q hq1.le hq2.le]
        have hAl_q : euc2ProdToEuc4 (δ • blendCapMap lam_e (euc4ToEuc2Prod q).1,
            WithLp.toLp 2 ![δ * q 2, δ * (q 3 - s_end)]) = A_lin q := by
          dsimp only [A_lin]; rw [neckSqW_A6_eq_self hq1.le]
        rw [hAl_q, ← hHe_0]
        exact halg (A q) (A_lin q)
      have hRz_bd : ‖H_eg (A z) - D.Φ_lin δ z‖ ≤ (η / (4 * M_χ)) * δ := by
        rw [hR_ev.eq_of_nhds]
        have h1 : ‖G_e (A z)‖ ≤ η₁ * (δ * C_A) := hGe_val.trans (mul_le_mul_of_nonneg_left hAz_norm hη₁_pos.le)
        have h2 : ‖fderiv ℝ H_e 0 (A z - A_lin z)‖ ≤ M_H * (η₂ * δ) :=
          ((fderiv ℝ H_e 0).le_opNorm _).trans (mul_le_mul hH_op hAdiff_n (norm_nonneg _) hMH_pos.le)
        have hη1_e : η₁ * (δ * C_A) = (η / (8 * M_χ)) * δ := by
          dsimp only [η₁]; field_simp [hMχ_pos.ne', (show (0 : ℝ) < C_A by positivity).ne']
        have hη2_e : M_H * (η₂ * δ) ≤ (η / (8 * M_χ)) * δ := by
          have hle : η₂ ≤ η / (8 * M_χ * M_H) := min_le_right _ _
          calc M_H * (η₂ * δ) ≤ M_H * ((η / (8 * M_χ * M_H)) * δ) := by gcongr
            _ = (η / (8 * M_χ)) * δ := by field_simp [hMχ_pos.ne', hMH_pos.ne']
        have hhalf : (η / (8 * M_χ)) * δ + (η / (8 * M_χ)) * δ = (η / (4 * M_χ)) * δ := by
          field_simp [hMχ_pos.ne']; ring
        exact (norm_add_le _ _).trans (by linarith only [h1, h2, hη1_e, hη2_e, hhalf])
      have hR_fd_bd : ‖fderiv ℝ (fun q => H_eg (A q) - D.Φ_lin δ q) z‖ ≤ (η / (4 * M_χ)) * δ := by
        rw [hR_ev.fderiv_eq]
        have hGe_d : DifferentiableAt ℝ G_e (A z) :=
          (hGe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
            (mem_ball_zero_iff.mpr (lt_of_le_of_lt (hAz_r.trans hrrem_le) (by linarith [D.hrH]))))).differentiableAt (by simp)
        have hfd_tot := (hGe_d.hasFDerivAt.comp z hA_d.hasFDerivAt).add
          ((fderiv ℝ H_e 0).hasFDerivAt.comp z (hA_d.sub hAlin_d).hasFDerivAt)
        have hfeq : fderiv ℝ (fun q => G_e (A q) + fderiv ℝ H_e 0 (A q - A_lin q)) z =
            (fderiv ℝ G_e (A z)).comp (fderiv ℝ A z) +
              (fderiv ℝ H_e 0).comp (fderiv ℝ (fun q => A q - A_lin q) z) := hfd_tot.fderiv
        rw [hfeq]
        have h1 : ‖(fderiv ℝ G_e (A z)).comp (fderiv ℝ A z)‖ ≤ η₁ * (C_A * δ) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hGe_fd (A z) hAz_r) hA_fd (norm_nonneg _) hη₁_pos.le)
        have h2 : ‖(fderiv ℝ H_e 0).comp (fderiv ℝ (fun q => A q - A_lin q) z)‖ ≤ M_H * (η₂ * δ) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hH_op hAdiff_fd (norm_nonneg _) hMH_pos.le)
        have hη1_e : η₁ * (C_A * δ) = (η / (8 * M_χ)) * δ := by
          dsimp only [η₁]; field_simp [hMχ_pos.ne', (show (0 : ℝ) < C_A by positivity).ne']
        have hη2_e : M_H * (η₂ * δ) ≤ (η / (8 * M_χ)) * δ := by
          have hle : η₂ ≤ η / (8 * M_χ * M_H) := min_le_right _ _
          calc M_H * (η₂ * δ) ≤ M_H * ((η / (8 * M_χ * M_H)) * δ) := by gcongr
            _ = (η / (8 * M_χ)) * δ := by field_simp [hMχ_pos.ne', hMH_pos.ne']
        have hhalf : (η / (8 * M_χ)) * δ + (η / (8 * M_χ)) * δ = (η / (4 * M_χ)) * δ := by
          field_simp [hMχ_pos.ne']; ring
        exact (norm_add_le _ _).trans (by linarith only [h1, h2, hη1_e, hη2_e, hhalf])
      have hb_bds := blendBump1D_A6_bds D.ε s_end (2 * D.ε) (z 3)
      constructor
      · dsimp only [term]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb_bds.1]
        calc blendBump1D_A6 D.ε s_end (2 * D.ε) (z 3) * ‖H_eg (A z) - D.Φ_lin δ z‖
            ≤ 1 * ((η / (4 * M_χ)) * δ) := mul_le_mul hb_bds.2 hRz_bd (norm_nonneg _) zero_le_one
          _ ≤ (η / 2) * δ := by
              have : η / (4 * M_χ) ≤ η / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
              nlinarith
      · have hχ_fd : HasFDerivAt (fun q : Euc4 => blendBump1D_A6 D.ε s_end (2 * D.ε) (q 3))
            (deriv (blendBump1D_A6 D.ε s_end (2 * D.ε)) (z 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z :=
          HasDerivAt.comp_hasFDerivAt (h₂ := blendBump1D_A6 D.ε s_end (2 * D.ε))
            (f := fun q : Euc4 => q 3) z
            ((blendBump1D_A6_contDiff D.ε s_end (2 * D.ε)).differentiable (by simp) (z 3)).hasDerivAt
            (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
        have hfd_t := hχ_fd.smul hR_d.hasFDerivAt
        have hfeq : fderiv ℝ term z =
            blendBump1D_A6 D.ε s_end (2 * D.ε) (z 3) • fderiv ℝ (fun q => H_eg (A q) - D.Φ_lin δ q) z +
              (deriv (blendBump1D_A6 D.ε s_end (2 * D.ε)) (z 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight
                (H_eg (A z) - D.Φ_lin δ z) := hfd_t.fderiv
        rw [hfeq]
        have h1 : ‖(deriv (blendBump1D_A6 D.ε s_end (2 * D.ε)) (z 3) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight
            (H_eg (A z) - D.Φ_lin δ z)‖ ≤ M_χ * ((η / (4 * M_χ)) * δ) := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
          change ‖(deriv (blendBump1D_A6 D.ε s_end (2 * D.ε)) (z 3) * v 3) • (H_eg (A z) - D.Φ_lin δ z)‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          have hv3 : |v 3| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (3 : Fin 4)
          calc |deriv (blendBump1D_A6 D.ε s_end (2 * D.ε)) (z 3)| * |v 3| * ‖H_eg (A z) - D.Φ_lin δ z‖
              ≤ M_χ * ‖v‖ * ((η / (4 * M_χ)) * δ) := by gcongr
            _ = M_χ * ((η / (4 * M_χ)) * δ) * ‖v‖ := by ring
        have h2 : ‖blendBump1D_A6 D.ε s_end (2 * D.ε) (z 3) •
            fderiv ℝ (fun q => H_eg (A q) - D.Φ_lin δ q) z‖ ≤ 1 * ((η / (4 * M_χ)) * δ) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb_bds.1]
          exact mul_le_mul hb_bds.2 hR_fd_bd (norm_nonneg _) zero_le_one
        have hsum_e : M_χ * ((η / (4 * M_χ)) * δ) + 1 * ((η / (4 * M_χ)) * δ) ≤ (η / 2) * δ := by
          have hA1 : M_χ * ((η / (4 * M_χ)) * δ) = (η / 4) * δ := by field_simp [hMχ_pos.ne']
          have hA2 : 1 * ((η / (4 * M_χ)) * δ) ≤ (η / 4) * δ := by
            have : η / (4 * M_χ) ≤ η / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            nlinarith
          linarith
        exact (norm_add_le _ _).trans (by linarith)

lemma exists_Etot_small (D : NeckBlendData_A6) :
    ∀ η > 0, ∃ δ_e > 0, ∀ δ, 0 < δ → δ ≤ δ_e → ∀ z ∈ D.B_cyl,
      ‖D.E_tot δ z‖ ≤ η * δ ∧ ‖fderiv ℝ (D.E_tot δ) z‖ ≤ η * δ ∧
      ‖euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])‖ ≤ D.r_H / 2 ∧
      ‖euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])‖ ≤ D.r_H / 2 := by
  intro η hη
  have hε := D.ε_pos
  have hε_le := D.ε_le
  have hbl0_cd : ContDiff ℝ ∞ (fun w : Euc 2 => blendCapMap D.lam₀ (neckSqW_A6 w)) :=
    contDiff_iff_contDiffAt.mpr fun w =>
      (contDiffAt_blendCapMap (lam := D.lam₀) (lt_trans (neckSqW_A6_norm_lt w) (by norm_num))).comp
        (g := fun p : ℝ × Euc 2 => blendCapMap p.1 p.2) (f := fun u : Euc 2 => (D.lam₀, neckSqW_A6 u)) w
        (contDiffAt_const.prodMk neckSqW_A6_contDiff.contDiffAt)
  have hbl1_cd : ContDiff ℝ ∞ (fun w : Euc 2 => blendCapMap D.lam₁ (neckSqW_A6 w)) :=
    contDiff_iff_contDiffAt.mpr fun w =>
      (contDiffAt_blendCapMap (lam := D.lam₁) (lt_trans (neckSqW_A6_norm_lt w) (by norm_num))).comp
        (g := fun p : ℝ × Euc 2 => blendCapMap p.1 p.2) (f := fun u : Euc 2 => (D.lam₁, neckSqW_A6 u)) w
        (contDiffAt_const.prodMk neckSqW_A6_contDiff.contDiffAt)
  obtain ⟨w0v, _, hw0v⟩ := (isCompact_closedBall (0 : Euc 2) (5 / 2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hbl0_cd.continuous.norm.continuousOn
  obtain ⟨w0d, _, hw0d⟩ := (isCompact_closedBall (0 : Euc 2) (5 / 2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ (hbl0_cd.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨w1v, _, hw1v⟩ := (isCompact_closedBall (0 : Euc 2) (5 / 2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hbl1_cd.continuous.norm.continuousOn
  obtain ⟨w1d, _, hw1d⟩ := (isCompact_closedBall (0 : Euc 2) (5 / 2)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ (hbl1_cd.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨t0d, _, ht0d⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨0, by norm_num⟩ (((blendBump1D_A6_contDiff D.ε (-1) (2 * D.ε)).continuous_deriv (by simp)).norm).continuousOn
  obtain ⟨t1d, _, ht1d⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_isMaxOn
    ⟨0, by norm_num⟩ (((blendBump1D_A6_contDiff D.ε 1 (2 * D.ε)).continuous_deriv (by simp)).norm).continuousOn
  let M_bl : ℝ := 1 + ‖blendCapMap D.lam₀ (neckSqW_A6 w0v)‖ +
    ‖fderiv ℝ (fun w => blendCapMap D.lam₀ (neckSqW_A6 w)) w0d‖ +
    ‖blendCapMap D.lam₁ (neckSqW_A6 w1v)‖ +
    ‖fderiv ℝ (fun w => blendCapMap D.lam₁ (neckSqW_A6 w)) w1d‖
  let M_χ : ℝ := 1 + ‖deriv D.chi_m t0d‖ + ‖deriv D.chi_p t1d‖
  let M_H : ℝ := 1 + ‖fderiv ℝ D.H₀ 0‖ + ‖fderiv ℝ D.H₁ 0‖
  have hMbl_pos : 0 < M_bl := by positivity
  have hMχ_ge1 : 1 ≤ M_χ := by
    dsimp only [M_χ]; linarith [norm_nonneg (deriv D.chi_m t0d), norm_nonneg (deriv D.chi_p t1d)]
  have hMχ_pos : 0 < M_χ := by linarith
  have hMH_pos : 0 < M_H := by positivity
  let C_A : ℝ := 2 * M_bl + 16
  let η₁ : ℝ := η / (8 * M_χ * C_A)
  let η₂ : ℝ := min 1 (η / (8 * M_χ * M_H))
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₂_pos : 0 < η₂ := lt_min one_pos (by positivity)
  have hH0_fdc : ContinuousAt (fderiv ℝ D.H₀) 0 :=
    (D.hH₀_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self D.hrH))).continuousAt_fderiv (by simp)
  have hH1_fdc : ContinuousAt (fderiv ℝ D.H₁) 0 :=
    (D.hH₁_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self D.hrH))).continuousAt_fderiv (by simp)
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp
    (hH0_fdc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη₁_pos)))
  obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp
    (hH1_fdc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη₁_pos)))
  let r_rem : ℝ := min (min (r0 / 2) (r1 / 2)) (D.r_H / 2)
  have hrrem_pos : 0 < r_rem := lt_min (lt_min (half_pos hr0_pos) (half_pos hr1_pos)) (by linarith [D.hrH])
  have hrrem_le : r_rem ≤ D.r_H / 2 := min_le_right _ _
  obtain ⟨δ_c0, hδc0_pos, hcap0_e⟩ := D.hcap₀_rem η₂ hη₂_pos
  obtain ⟨δ_c1, hδc1_pos, hcap1_e⟩ := D.hcap₁_rem η₂ hη₂_pos
  let δ_e : ℝ := min (min δ_c0 δ_c1) (r_rem / (C_A + 1))
  refine ⟨δ_e, lt_min (lt_min hδc0_pos hδc1_pos) (by positivity), fun δ hδ hδ_le z hz => ?_⟩
  have hδ0 : δ ≤ δ_c0 := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ δ_c1 := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδr : δ * C_A < r_rem := by
    have h1 : δ ≤ r_rem / (C_A + 1) := hδ_le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hw_52 : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 := hz.1
  have hE0 := D.end_remainder_small hη hMbl_pos hMχ_ge1 hMH_pos hrrem_pos hrrem_le hδ hδr z hz
    (-1) D.H₀ D.H₀g D.hH₀_cd rfl D.hH₀_0
    (fun u hu => by
      have h := Metric.mem_ball.mp (hr0_sub (mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (hu.trans ((min_le_left _ _).trans (min_le_left _ _))) (half_lt_self hr0_pos))))
      rw [dist_eq_norm] at h; exact h.le)
    D.lam₀ (D.cap₀ δ) (D.hcap₀_cd δ hδ) (hcap0_e δ hδ hδ0)
    (by
      have h := isMaxOn_iff.mp hw0v (euc4ToEuc2Prod z).1 (mem_closedBall_zero_iff.mpr hw_52)
      rw [neckSqW_A6_eq_self (hw_52.trans (by norm_num))] at h
      dsimp only [M_bl]
      linarith [norm_nonneg (fderiv ℝ (fun w => blendCapMap D.lam₀ (neckSqW_A6 w)) w0d),
        norm_nonneg (blendCapMap D.lam₁ (neckSqW_A6 w1v)),
        norm_nonneg (fderiv ℝ (fun w => blendCapMap D.lam₁ (neckSqW_A6 w)) w1d)])
    (by
      have h := isMaxOn_iff.mp hw0d (euc4ToEuc2Prod z).1 (mem_closedBall_zero_iff.mpr hw_52)
      dsimp only [M_bl]
      linarith [norm_nonneg (blendCapMap D.lam₀ (neckSqW_A6 w0v)),
        norm_nonneg (blendCapMap D.lam₁ (neckSqW_A6 w1v)),
        norm_nonneg (fderiv ℝ (fun w => blendCapMap D.lam₁ (neckSqW_A6 w)) w1d)])
    (by dsimp only [M_H]; linarith [norm_nonneg (fderiv ℝ D.H₁ 0)])
    (fun q hq1 hq2 => by simpa [sub_neg_eq_add] using D.Φ_lin_eq_bot δ q hq1 (by simpa [sub_neg_eq_add] using hq2))
    (by
      have h := isMaxOn_iff.mp ht0d (z 3) (abs_le.mp (hz.2.2.trans (by linarith)))
      rw [Real.norm_eq_abs] at h
      dsimp only [M_χ, chi_m] at h ⊢
      linarith [norm_nonneg (deriv D.chi_p t1d)])
    (by norm_num)
  have hE1 := D.end_remainder_small hη hMbl_pos hMχ_ge1 hMH_pos hrrem_pos hrrem_le hδ hδr z hz
    1 D.H₁ D.H₁g D.hH₁_cd rfl D.hH₁_0
    (fun u hu => by
      have h := Metric.mem_ball.mp (hr1_sub (mem_ball_zero_iff.mpr
        (lt_of_le_of_lt (hu.trans ((min_le_left _ _).trans (min_le_right _ _))) (half_lt_self hr1_pos))))
      rw [dist_eq_norm] at h; exact h.le)
    D.lam₁ (D.cap₁ δ) (D.hcap₁_cd δ hδ) (hcap1_e δ hδ hδ1)
    (by
      have h := isMaxOn_iff.mp hw1v (euc4ToEuc2Prod z).1 (mem_closedBall_zero_iff.mpr hw_52)
      rw [neckSqW_A6_eq_self (hw_52.trans (by norm_num))] at h
      dsimp only [M_bl]
      linarith [norm_nonneg (blendCapMap D.lam₀ (neckSqW_A6 w0v)),
        norm_nonneg (fderiv ℝ (fun w => blendCapMap D.lam₀ (neckSqW_A6 w)) w0d),
        norm_nonneg (fderiv ℝ (fun w => blendCapMap D.lam₁ (neckSqW_A6 w)) w1d)])
    (by
      have h := isMaxOn_iff.mp hw1d (euc4ToEuc2Prod z).1 (mem_closedBall_zero_iff.mpr hw_52)
      dsimp only [M_bl]
      linarith [norm_nonneg (blendCapMap D.lam₀ (neckSqW_A6 w0v)),
        norm_nonneg (fderiv ℝ (fun w => blendCapMap D.lam₀ (neckSqW_A6 w)) w0d),
        norm_nonneg (blendCapMap D.lam₁ (neckSqW_A6 w1v))])
    (by dsimp only [M_H]; linarith [norm_nonneg (fderiv ℝ D.H₀ 0)])
    (fun q hq1 hq2 => D.Φ_lin_eq_top δ q hq1 hq2)
    (by
      have h := isMaxOn_iff.mp ht1d (z 3) (abs_le.mp (hz.2.2.trans (by linarith)))
      rw [Real.norm_eq_abs] at h
      dsimp only [M_χ, chi_p] at h ⊢
      linarith [norm_nonneg (deriv D.chi_m t0d)])
    (by norm_num)
  have hterm0_cd : ContDiff ℝ ∞ (fun q : Euc4 =>
      D.chi_m (q 3) • (D.H₀g (euc2ProdToEuc4 (D.cap₀ δ (neckSqW_A6 (euc4ToEuc2Prod q).1),
        WithLp.toLp 2 ![δ * q 2, δ * (q 3 + 1)])) - D.Φ_lin δ q)) := by
    have hz2 : ContDiff ℝ ∞ (fun q : Euc4 => q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    have hz3 : ContDiff ℝ ∞ (fun q : Euc4 => q 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    have hcap0_sq : ContDiff ℝ ∞ (fun q : Euc4 => D.cap₀ δ (neckSqW_A6 (euc4ToEuc2Prod q).1)) :=
      (D.hcap₀_cd δ hδ).comp_contDiff (neckSqW_A6_contDiff.comp (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff))
        fun q => lt_trans (neckSqW_A6_norm_lt _) (by norm_num)
    have hv : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 + 1)] : Euc 2)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
        | 0 => contDiff_const.mul hz2 | 1 => contDiff_const.mul (hz3.add contDiff_const))
    exact ((blendBump1D_A6_contDiff D.ε (-1) (2 * D.ε)).comp hz3).smul
      ((D.H₀g_contDiff.comp (euc4ToEuc2ProdCLE_A6.symm.contDiff.comp (hcap0_sq.prodMk hv))).sub (D.Φ_lin_contDiff δ))
  have hterm1_cd : ContDiff ℝ ∞ (fun q : Euc4 =>
      D.chi_p (q 3) • (D.H₁g (euc2ProdToEuc4 (D.cap₁ δ (neckSqW_A6 (euc4ToEuc2Prod q).1),
        WithLp.toLp 2 ![δ * q 2, δ * (q 3 - 1)])) - D.Φ_lin δ q)) := by
    have hz2 : ContDiff ℝ ∞ (fun q : Euc4 => q 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    have hz3 : ContDiff ℝ ∞ (fun q : Euc4 => q 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    have hcap1_sq : ContDiff ℝ ∞ (fun q : Euc4 => D.cap₁ δ (neckSqW_A6 (euc4ToEuc2Prod q).1)) :=
      (D.hcap₁_cd δ hδ).comp_contDiff (neckSqW_A6_contDiff.comp (contDiff_fst.comp euc4ToEuc2ProdCLE_A6.contDiff))
        fun q => lt_trans (neckSqW_A6_norm_lt _) (by norm_num)
    have hv : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![δ * q 2, δ * (q 3 - 1)] : Euc 2)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => match i with
        | 0 => contDiff_const.mul hz2 | 1 => contDiff_const.mul (hz3.sub contDiff_const))
    exact ((blendBump1D_A6_contDiff D.ε 1 (2 * D.ε)).comp hz3).smul
      ((D.H₁g_contDiff.comp (euc4ToEuc2ProdCLE_A6.symm.contDiff.comp (hcap1_sq.prodMk hv))).sub (D.Φ_lin_contDiff δ))
  have hE0_val : ‖D.chi_m (z 3) • (D.H₀g (euc2ProdToEuc4 (D.cap₀ δ (neckSqW_A6 (euc4ToEuc2Prod z).1),
      WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])) - D.Φ_lin δ z)‖ ≤ (η / 2) * δ := by
    simpa [chi_m, sub_neg_eq_add] using hE0.2.1
  have hE0_fd : ‖fderiv ℝ (fun q => D.chi_m (q 3) • (D.H₀g (euc2ProdToEuc4 (D.cap₀ δ (neckSqW_A6 (euc4ToEuc2Prod q).1),
      WithLp.toLp 2 ![δ * q 2, δ * (q 3 + 1)])) - D.Φ_lin δ q)) z‖ ≤ (η / 2) * δ := by
    simpa [chi_m, sub_neg_eq_add] using hE0.2.2
  have hE1_val : ‖D.chi_p (z 3) • (D.H₁g (euc2ProdToEuc4 (D.cap₁ δ (neckSqW_A6 (euc4ToEuc2Prod z).1),
      WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])) - D.Φ_lin δ z)‖ ≤ (η / 2) * δ := by
    simpa [chi_p] using hE1.2.1
  have hE1_fd : ‖fderiv ℝ (fun q => D.chi_p (q 3) • (D.H₁g (euc2ProdToEuc4 (D.cap₁ δ (neckSqW_A6 (euc4ToEuc2Prod q).1),
      WithLp.toLp 2 ![δ * q 2, δ * (q 3 - 1)])) - D.Φ_lin δ q)) z‖ ≤ (η / 2) * δ := by
    simpa [chi_p] using hE1.2.2
  have hE0_arg : ‖euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)])‖ ≤ r_rem := by
    simpa [sub_neg_eq_add, neckSqW_A6_eq_self (hw_52.trans (by norm_num))] using hE0.1
  have hE1_arg : ‖euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)])‖ ≤ r_rem := by
    simpa [neckSqW_A6_eq_self (hw_52.trans (by norm_num))] using hE1.1
  have hfd_add : fderiv ℝ (D.E_tot δ) z =
      fderiv ℝ (fun q => D.chi_m (q 3) • (D.H₀g (euc2ProdToEuc4 (D.cap₀ δ (neckSqW_A6 (euc4ToEuc2Prod q).1),
        WithLp.toLp 2 ![δ * q 2, δ * (q 3 + 1)])) - D.Φ_lin δ q)) z +
      fderiv ℝ (fun q => D.chi_p (q 3) • (D.H₁g (euc2ProdToEuc4 (D.cap₁ δ (neckSqW_A6 (euc4ToEuc2Prod q).1),
        WithLp.toLp 2 ![δ * q 2, δ * (q 3 - 1)])) - D.Φ_lin δ q)) z :=
    fderiv_add (hterm0_cd.differentiable (by simp) z) (hterm1_cd.differentiable (by simp) z)
  refine ⟨(norm_add_le _ _).trans (by linarith only [hE0_val, hE1_val]),
    by rw [hfd_add]; exact (norm_add_le _ _).trans (by linarith only [hE0_fd, hE1_fd]),
    hE0_arg.trans hrrem_le, hE1_arg.trans hrrem_le⟩

/-! ## Section 6 — Main Assembly on `NeckBlendData_A6` -/

lemma Φ_final_fderiv_bijective (D : NeckBlendData_A6)
    {c_lin δ : ℝ} (hclin_pos : 0 < c_lin) (hδ : 0 < δ)
    (hΦlin_cl : ∀ z₁ ∈ D.B_wide, ∀ z₂ ∈ D.B_wide, c_lin * δ * ‖z₁ - z₂‖ ≤ ‖D.Φ_lin δ z₁ - D.Φ_lin δ z₂‖)
    {z : Euc4} (hz : z ∈ D.B_cyl) (hE_fd : ‖fderiv ℝ (D.E_tot δ) z‖ ≤ (c_lin / 4) * δ) :
    Function.Bijective (fderiv ℝ (D.Φ_final δ) z) := by
  have hε_pos := D.ε_pos
  have hEtot_cd : ContDiff ℝ ∞ (D.E_tot δ) := D.E_tot_contDiff hδ
  have hDlin_lb : ∀ v : Euc4, c_lin * δ * ‖v‖ ≤ ‖fderiv ℝ (D.Φ_lin δ) z v‖ := fun v => by
    have hfd := ((D.Φ_lin_contDiff δ).differentiable (by simp) z).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => D.Φ_lin δ (z + t • v)) (fderiv ℝ (D.Φ_lin δ) z v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have hfd' : HasFDerivAt (D.Φ_lin δ) (fderiv ℝ (D.Φ_lin δ) z) (z + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hfd
      exact hfd'.comp_hasDerivAt (0 : ℝ) h1
    have htend : Tendsto (fun t : ℝ => ‖t⁻¹ • (D.Φ_lin δ (z + t • v) - D.Φ_lin δ z)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖fderiv ℝ (D.Φ_lin δ) z v‖) :=
      ((hasDerivAt_iff_tendsto_slope.mp hline).mono_left
        (nhdsWithin_mono 0 fun t ht => ne_of_gt (mem_Ioi.mp ht))).norm.congr fun t => by
          simp [slope_def_module]
    have hev_in : ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ D.B_wide := by
      have hopen : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 21 / 8 ∧ |q 2| < 3 * D.ε ∧ |q 3| < 1 + 3 * D.ε} :=
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ToEuc2ProdCLE_A6.continuous)) continuous_const).inter
          ((isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs) continuous_const).inter
           (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs) continuous_const))
      have hcont : ContinuousAt (fun t : ℝ => z + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have h0 : z + (0 : ℝ) • v ∈ {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 21 / 8 ∧ |q 2| < 3 * D.ε ∧ |q 3| < 1 + 3 * D.ε} := by
        rw [zero_smul, add_zero]; exact ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2]⟩
      filter_upwards [nhdsWithin_le_nhds (hcont.preimage_mem_nhds (hopen.mem_nhds h0))] with t ht
      exact ⟨ht.1.le, ht.2.1.le, ht.2.2.le⟩
    refine ge_of_tendsto htend ?_
    filter_upwards [hev_in, self_mem_nhdsWithin] with t ht ht_pos
    have hz_w : z ∈ D.B_wide := ⟨hz.1.trans (by norm_num), hz.2.1.trans (by linarith), hz.2.2.trans (by linarith)⟩
    have hcl := hΦlin_cl (z + t • v) ht z hz_w
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hcl
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos, le_inv_mul_iff₀ ht_pos]
    linarith
  have hinj : Function.Injective (fderiv ℝ (D.Φ_final δ) z) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hfd_add : fderiv ℝ (D.Φ_final δ) z = fderiv ℝ (D.Φ_lin δ) z + fderiv ℝ (D.E_tot δ) z :=
      fderiv_add ((D.Φ_lin_contDiff δ).differentiable (by simp) z) (hEtot_cd.differentiable (by simp) z)
    rw [hfd_add, add_apply] at hv
    have heq_n : ‖fderiv ℝ (D.Φ_lin δ) z v‖ = ‖fderiv ℝ (D.E_tot δ) z v‖ := by
      rw [eq_neg_of_add_eq_zero_left hv, norm_neg]
    have hE_v : ‖fderiv ℝ (D.E_tot δ) z v‖ ≤ (c_lin / 4) * δ * ‖v‖ :=
      ((fderiv ℝ (D.E_tot δ) z).le_opNorm v).trans (mul_le_mul_of_nonneg_right hE_fd (norm_nonneg v))
    have hcd : 0 < c_lin * δ := mul_pos hclin_pos hδ
    have h0 : ‖v‖ = 0 := by nlinarith [hDlin_lb v, norm_nonneg v]
    exact norm_eq_zero.mp h0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma Φ_final_box_bound (D : NeckBlendData_A6)
    {L_all η_fin δ : ℝ} (hLall_ge1 : 1 ≤ L_all) (hδ : 0 < δ)
    (hδ_sm : δ * (D.c₀ + D.c₁) ≤ 1 / 2)
    (hδ_box : δ * (1 + (L_all + D.M_B + 1) * (1 + L_all) + L_all * (2 * D.ε) + D.c₀ + D.c₁ + η_fin) ≤ D.r_box / 4)
    (hLall_val : ∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → ‖w‖ ≤ 21 / 8 →
      ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w) + (2 * D.ε) • D.Bx_x x₃‖ ≤ L_all ∧
      ‖D.P_x x₃ (blendCapMap (D.lamPath x₃) w)‖ ≤ L_all ∧
      ‖D.K_x x₃‖ ≤ L_all ∧ |D.a_x x₃| ≤ L_all ∧ |D.b_x x₃| ≤ L_all)
    {z : Euc4} (hz : z ∈ D.B_cyl) (hE_z : ‖D.E_tot δ z‖ ≤ η_fin * δ) :
    ‖(euc4ToEuc2Prod (D.Φ_final δ z)).1‖ < D.r_box ∧
    |(D.Φ_final δ z) 2| < D.r_box ∧
    |(D.Φ_final δ z) 3| < 1 + D.r_box := by
  have hε_pos := D.ε_pos
  have hε_le := D.ε_le
  have hMB_pos := D.M_B_pos
  set M_box : ℝ := 1 + (L_all + D.M_B + 1) * (1 + L_all) + L_all * (2 * D.ε) + D.c₀ + D.c₁ + η_fin
  have hx3_2 : |z 3| ≤ 2 := hz.2.2.trans (by linarith)
  have hw21 : ‖(euc4ToEuc2Prod z).1‖ ≤ 21 / 8 := hz.1.trans (by norm_num)
  have hval_all := hLall_val (z 3) (euc4ToEuc2Prod z).1 hx3_2 hw21
  have hX_lin : ‖(euc4ToEuc2Prod (D.Φ_lin δ z)).1‖ ≤ δ * (L_all + D.M_B + 1) := by
    have h1 : (euc4ToEuc2Prod (D.Φ_lin δ z)).1 =
        δ • (D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (euc4ToEuc2Prod z).1) + z 2 • D.Bx_x (z 3) + D.γB (z 3)) := by
      rw [D.Φ_lin_fst, neckSqW_A6_eq_self hw21]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    have hBx : ‖z 2 • D.Bx_x (z 3)‖ ≤ 2 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hz.2.1 (D.norm_Bx_x_le (z 3)) (norm_nonneg _) (by positivity)
    have hγ := D.norm_γB_le (z 3)
    have h4ε : 4 * D.ε ≤ 1 := by linarith
    calc ‖D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (euc4ToEuc2Prod z).1) + z 2 • D.Bx_x (z 3) + D.γB (z 3)‖
        ≤ ‖D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (euc4ToEuc2Prod z).1)‖ + ‖z 2 • D.Bx_x (z 3)‖ + ‖D.γB (z 3)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ L_all + 2 * D.ε * (‖D.Bx₀‖ + ‖D.Bx₁‖) + 4 * D.ε * (‖D.Bt₀‖ + ‖D.Bt₁‖) := by linarith [hval_all.2.1]
      _ ≤ L_all + D.M_B + 1 := by
          unfold M_B; nlinarith [norm_nonneg D.Bx₀, norm_nonneg D.Bx₁, norm_nonneg D.Bt₀, norm_nonneg D.Bt₁]
  have hK_le : ‖D.K_x (z 3)‖ ≤ L_all := hval_all.2.2.1
  have ha_le : |D.a_x (z 3)| ≤ L_all := hval_all.2.2.2.1
  have hb_le : |D.b_x (z 3)| ≤ L_all := hval_all.2.2.2.2
  have hY0_lin : |(D.Φ_lin δ z) 2| ≤ δ * (L_all * (L_all + D.M_B + 1) + L_all * (2 * D.ε)) := by
    rw [D.Φ_lin_coord2]
    have hK0 : |(D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 0| ≤ L_all * (δ * (L_all + D.M_B + 1)) := by
      calc |(D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 0|
          ≤ ‖D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) (0 : Fin 2)
        _ ≤ ‖D.K_x (z 3)‖ * ‖(euc4ToEuc2Prod (D.Φ_lin δ z)).1‖ := (D.K_x (z 3)).le_opNorm _
        _ ≤ L_all * (δ * (L_all + D.M_B + 1)) := by gcongr
    have ha0' : |δ * (D.a_x (z 3) * z 2)| ≤ δ * (L_all * (2 * D.ε)) := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]; gcongr; exact hz.2.1
    exact (abs_add_le _ _).trans (by linarith)
  have hζ_bd : |neckHeightReparam δ D.c₀ D.c₁ (z 3)| ≤ 1 + δ * (D.c₀ + D.c₁) := by
    have hmono := strictMono_neckHeightReparam hδ D.hc₀ D.hc₁ hδ_sm
    have hlo : neckHeightReparam δ D.c₀ D.c₁ (-1 - 2 * D.ε) ≤ neckHeightReparam δ D.c₀ D.c₁ (z 3) :=
      hmono.monotone (by linarith [(abs_le.mp hz.2.2).1])
    have hhi : neckHeightReparam δ D.c₀ D.c₁ (z 3) ≤ neckHeightReparam δ D.c₀ D.c₁ (1 + 2 * D.ε) :=
      hmono.monotone (by linarith [(abs_le.mp hz.2.2).2])
    rw [neckHeightReparam_of_le δ D.c₀ D.c₁ (x := -1 - 2 * D.ε) (by linarith)] at hlo
    rw [neckHeightReparam_of_ge δ D.c₀ D.c₁ (x := 1 + 2 * D.ε) (by linarith)] at hhi
    have h2ε_le1 : 2 * D.ε ≤ 1 := by linarith
    have hc0_le : δ * D.c₀ * (2 * D.ε) ≤ δ * D.c₀ := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left h2ε_le1 (mul_pos hδ D.hc₀).le
    have hc1_le : δ * D.c₁ * (2 * D.ε) ≤ δ * D.c₁ := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left h2ε_le1 (mul_pos hδ D.hc₁).le
    exact abs_le.mpr ⟨by nlinarith [D.hc₀, D.hc₁, hδ], by nlinarith [D.hc₀, D.hc₁, hδ]⟩
  have hY1_lin : |(D.Φ_lin δ z) 3| ≤ 1 + δ * (D.c₀ + D.c₁ + L_all * (L_all + D.M_B + 1) + L_all * (2 * D.ε)) := by
    rw [D.Φ_lin_coord3]
    have hK1 : |(D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 1| ≤ L_all * (δ * (L_all + D.M_B + 1)) := by
      calc |(D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 1|
          ≤ ‖D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) (1 : Fin 2)
        _ ≤ ‖D.K_x (z 3)‖ * ‖(euc4ToEuc2Prod (D.Φ_lin δ z)).1‖ := (D.K_x (z 3)).le_opNorm _
        _ ≤ L_all * (δ * (L_all + D.M_B + 1)) := by gcongr
    have hb0' : |δ * (D.b_x (z 3) * z 2)| ≤ δ * (L_all * (2 * D.ε)) := by
      rw [abs_mul, abs_mul, abs_of_pos hδ]; gcongr; exact hz.2.1
    have hA := abs_add_le ((D.K_x (z 3) (euc4ToEuc2Prod (D.Φ_lin δ z)).1) 1)
      (neckHeightReparam δ D.c₀ D.c₁ (z 3) + δ * (D.b_x (z 3) * z 2))
    have hB := abs_add_le (neckHeightReparam δ D.c₀ D.c₁ (z 3)) (δ * (D.b_x (z 3) * z 2))
    linarith
  have hE_X : ‖(euc4ToEuc2Prod (D.E_tot δ z)).1‖ ≤ η_fin * δ := (norm_euc4PrjL_A6_le _).trans hE_z
  have hE_2 : |(D.E_tot δ z) 2| ≤ η_fin * δ :=
    (show |(D.E_tot δ z) 2| ≤ ‖D.E_tot δ z‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (D.E_tot δ z) (2 : Fin 4)).trans hE_z
  have hE_3 : |(D.E_tot δ z) 3| ≤ η_fin * δ :=
    (show |(D.E_tot δ z) 3| ≤ ‖D.E_tot δ z‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (D.E_tot δ z) (3 : Fin 4)).trans hE_z
  have hM1 : L_all + D.M_B + 1 + η_fin ≤ M_box := by
    have h0 : 0 ≤ (L_all + D.M_B + 1) * L_all := by positivity
    have h2 : 0 ≤ L_all * (2 * D.ε) := by positivity
    dsimp only [M_box]; linarith [D.hc₀, D.hc₁]
  have hM2 : L_all * (L_all + D.M_B + 1) + L_all * (2 * D.ε) + η_fin ≤ M_box := by
    have h0 : 0 ≤ L_all + D.M_B + 1 := by positivity
    dsimp only [M_box]; linarith [D.hc₀, D.hc₁]
  have hM3 : D.c₀ + D.c₁ + L_all * (L_all + D.M_B + 1) + L_all * (2 * D.ε) + η_fin ≤ M_box := by
    have h0 : 0 ≤ L_all + D.M_B + 1 := by positivity
    dsimp only [M_box]; linarith
  unfold Φ_final
  refine ⟨?_, ?_, ?_⟩
  · have hadd : (euc4ToEuc2Prod (D.Φ_lin δ z + D.E_tot δ z)).1 =
        (euc4ToEuc2Prod (D.Φ_lin δ z)).1 + (euc4ToEuc2Prod (D.E_tot δ z)).1 := by
      ext i; fin_cases i <;> rfl
    rw [hadd]
    calc ‖(euc4ToEuc2Prod (D.Φ_lin δ z)).1 + (euc4ToEuc2Prod (D.E_tot δ z)).1‖
        ≤ ‖(euc4ToEuc2Prod (D.Φ_lin δ z)).1‖ + ‖(euc4ToEuc2Prod (D.E_tot δ z)).1‖ := norm_add_le _ _
      _ ≤ δ * (L_all + D.M_B + 1) + η_fin * δ := add_le_add hX_lin hE_X
      _ = δ * (L_all + D.M_B + 1 + η_fin) := by ring
      _ ≤ δ * M_box := mul_le_mul_of_nonneg_left hM1 hδ.le
      _ < D.r_box := by linarith [D.hrBox]
  · change |(D.Φ_lin δ z) 2 + (D.E_tot δ z) 2| < D.r_box
    calc |(D.Φ_lin δ z) 2 + (D.E_tot δ z) 2| ≤ |(D.Φ_lin δ z) 2| + |(D.E_tot δ z) 2| := abs_add_le _ _
      _ ≤ δ * (L_all * (L_all + D.M_B + 1) + L_all * (2 * D.ε)) + η_fin * δ := add_le_add hY0_lin hE_2
      _ = δ * (L_all * (L_all + D.M_B + 1) + L_all * (2 * D.ε) + η_fin) := by ring
      _ ≤ δ * M_box := mul_le_mul_of_nonneg_left hM2 hδ.le
      _ < D.r_box := by linarith [D.hrBox]
  · change |(D.Φ_lin δ z) 3 + (D.E_tot δ z) 3| < 1 + D.r_box
    calc |(D.Φ_lin δ z) 3 + (D.E_tot δ z) 3| ≤ |(D.Φ_lin δ z) 3| + |(D.E_tot δ z) 3| := abs_add_le _ _
      _ ≤ 1 + δ * (D.c₀ + D.c₁ + L_all * (L_all + D.M_B + 1) + L_all * (2 * D.ε)) + η_fin * δ := add_le_add hY1_lin hE_3
      _ = 1 + δ * (D.c₀ + D.c₁ + L_all * (L_all + D.M_B + 1) + L_all * (2 * D.ε) + η_fin) := by ring
      _ ≤ 1 + δ * M_box := add_le_add le_rfl (mul_le_mul_of_nonneg_left hM3 hδ.le)
      _ < 1 + D.r_box := by linarith [D.hrBox]

lemma Φ_final_shaft_nonzero (D : NeckBlendData_A6)
    {δ : ℝ} (hδ : 0 < δ) {z : Euc4} (hw_lo : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hz : z ∈ D.B_cyl)
    (hE_z : ‖D.E_tot δ z‖ ≤ (D.c_shaft / 8) * δ) :
    (euc4ToEuc2Prod (D.Φ_final δ z)).1 ≠ 0 := by
  have hε_le := D.ε_le
  have hP_ge : D.c_shaft ≤ ‖D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (euc4ToEuc2Prod z).1)‖ :=
    D.hcsh_le (z 3) (euc4ToEuc2Prod z).1 (hz.2.2.trans (by linarith)) hw_lo hz.1
  have hX_lin_ge : (7 / 8) * D.c_shaft * δ ≤ ‖(euc4ToEuc2Prod (D.Φ_lin δ z)).1‖ := by
    have h1 : (euc4ToEuc2Prod (D.Φ_lin δ z)).1 =
        δ • (D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (euc4ToEuc2Prod z).1) +
          (z 2 • D.Bx_x (z 3) + D.γB (z 3))) := by
      rw [D.Φ_lin_fst, neckSqW_A6_eq_self (hz.1.trans (by norm_num)), add_assoc]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have htri : ‖D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (euc4ToEuc2Prod z).1)‖ -
        ‖z 2 • D.Bx_x (z 3) + D.γB (z 3)‖ ≤
        ‖D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (euc4ToEuc2Prod z).1) +
          (z 2 • D.Bx_x (z 3) + D.γB (z 3))‖ := by
      have := norm_add_le
        (D.P_x (z 3) (blendCapMap (D.lamPath (z 3)) (euc4ToEuc2Prod z).1) + (z 2 • D.Bx_x (z 3) + D.γB (z 3)))
        (-(z 2 • D.Bx_x (z 3) + D.γB (z 3)))
      rw [add_neg_cancel_right, norm_neg] at this; linarith
    have hsm := D.bx_gamma_small (z 2) (z 3) hz.2.1
    nlinarith
  have hE_X : ‖(euc4ToEuc2Prod (D.E_tot δ z)).1‖ ≤ (D.c_shaft / 8) * δ := (norm_euc4PrjL_A6_le _).trans hE_z
  unfold Φ_final
  intro h0
  have hadd : (euc4ToEuc2Prod (D.Φ_lin δ z + D.E_tot δ z)).1 =
      (euc4ToEuc2Prod (D.Φ_lin δ z)).1 + (euc4ToEuc2Prod (D.E_tot δ z)).1 := by
    ext i; fin_cases i <;> rfl
  rw [hadd] at h0
  have heq : ‖(euc4ToEuc2Prod (D.Φ_lin δ z)).1‖ = ‖(euc4ToEuc2Prod (D.E_tot δ z)).1‖ := by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  nlinarith [D.hcsh_pos]

lemma exists_blend_of_data (D : NeckBlendData_A6) :
    ∃ (ε δ₀ : ℝ), 0 < ε ∧ ε ≤ 1 / 16 ∧ 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ →
        ∃ Φ : Euc4 → Euc4,
          ContDiff ℝ ∞ Φ ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3 + 1| ≤ 2 * ε →
            Φ z = D.H₀ (euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3 - 1| ≤ 2 * ε →
            Φ z = D.H₁ (euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
          Set.InjOn Φ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 ∧ |z 2| ≤ 2 * ε ∧ |z 3| ≤ 1 + 2 * ε} ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            Function.Bijective (fderiv ℝ Φ z)) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            ‖(euc4ToEuc2Prod (Φ z)).1‖ < D.r_box ∧ |(Φ z) 2| < D.r_box ∧ |(Φ z) 3| < 1 + D.r_box) ∧
          (∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            (euc4ToEuc2Prod (Φ z)).1 ≠ 0) := by
  have hε_pos := D.ε_pos
  have hε_le := D.ε_le
  have hMB_pos := D.M_B_pos
  obtain ⟨m₀, hm₀_pos, hm₀_bd⟩ := exists_pos_lower_bound_deriv_smoothTransition_A6
    (a := 1 / 8) (b := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c_w, hc_w_pos, hPbl_cl⟩ := D.exists_P_blend_colip
  obtain ⟨L_all, hLall_ge1, hLall_val, hLall_lip⟩ := D.exists_lip_all
  obtain ⟨c_lin, hclin_pos, δ_lin, hδlin_pos, hΦlin_cl⟩ :=
    D.exists_Φ_lin_colip hc_w_pos hLall_ge1 hm₀_pos hm₀_bd hPbl_cl hLall_val hLall_lip
  let η_fin : ℝ := min (c_lin / 4) (min (D.c_shaft / 8) (D.r_box / 4))
  have hηfin_pos : 0 < η_fin := lt_min (by positivity) (lt_min (div_pos D.hcsh_pos (by norm_num)) (div_pos D.hrBox (by norm_num)))
  obtain ⟨δ_e, hδe_pos, hE_bd⟩ := D.exists_Etot_small η_fin hηfin_pos
  let M_box : ℝ := 1 + (L_all + D.M_B + 1) * (1 + L_all) + L_all * (2 * D.ε) + D.c₀ + D.c₁ + η_fin
  have hMbox_pos : 0 < M_box := by
    have := D.hc₀; have := D.hc₁; positivity
  let δ₀ : ℝ := min (min δ_lin δ_e) (min (D.r_box / (4 * M_box)) (1 / (2 * (D.c₀ + D.c₁))))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min hδlin_pos hδe_pos)
      (lt_min (div_pos D.hrBox (by positivity)) (div_pos one_pos (mul_pos (by norm_num) (add_pos D.hc₀ D.hc₁))))
  refine ⟨D.ε, δ₀, hε_pos, hε_le, hδ₀_pos, fun δ hδ hδ_le => ?_⟩
  have hδ_lin : δ ≤ δ_lin := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_e : δ ≤ δ_e := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_box : δ * M_box ≤ D.r_box / 4 := by
    have h1 : δ ≤ D.r_box / (4 * M_box) := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδ_sm : δ * (D.c₀ + D.c₁) ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (D.c₀ + D.c₁)) := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (mul_pos (by norm_num) (add_pos D.hc₀ D.hc₁))] at h1; linarith
  have hEtot_cd : ContDiff ℝ ∞ (D.E_tot δ) := D.E_tot_contDiff hδ
  refine ⟨D.Φ_final δ, D.Φ_final_contDiff hδ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hw hz2 hz3
    have hz_in : z ∈ D.B_cyl := ⟨hw, hz2, by
      have h := abs_le.mp hz3; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hχ0 : D.chi_m (z 3) = 1 :=
      blendBump1D_A6_eq_one hε_pos (by positivity) (by simpa [sub_neg_eq_add] using hz3)
    have hχ1 : D.chi_p (z 3) = 0 := blendBump1D_A6_eq_zero hε_pos (by positivity) (by
      have := (abs_le.mp hz3).2; rw [abs_of_neg (by linarith)]; linarith)
    unfold Φ_final E_tot
    rw [hχ0, hχ1, one_smul, zero_smul, add_zero, add_sub_cancel, neckSqW_A6_eq_self (hw.trans (by norm_num))]
    exact congrArg D.H₀ (D.sqH_eq_self (hE_bd δ hδ hδ_e z hz_in).2.2.1)
  · intro z hw hz2 hz3
    have hz_in : z ∈ D.B_cyl := ⟨hw, hz2, by
      have h := abs_le.mp hz3; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hχ0 : D.chi_m (z 3) = 0 := blendBump1D_A6_eq_zero hε_pos (by positivity) (by
      have := (abs_le.mp hz3).1; rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith)
    have hχ1 : D.chi_p (z 3) = 1 := blendBump1D_A6_eq_one hε_pos (by positivity) hz3
    unfold Φ_final E_tot
    rw [hχ0, hχ1, zero_smul, one_smul, zero_add, add_sub_cancel, neckSqW_A6_eq_self (hw.trans (by norm_num))]
    exact congrArg D.H₁ (D.sqH_eq_self (hE_bd δ hδ hδ_e z hz_in).2.2.2)
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hlin := hΦlin_cl δ hδ hδ_lin z₁
      ⟨hz₁.1.trans (by norm_num), hz₁.2.1.trans (by linarith), hz₁.2.2.trans (by linarith)⟩
      z₂ ⟨hz₂.1.trans (by norm_num), hz₂.2.1.trans (by linarith), hz₂.2.2.trans (by linarith)⟩
    have hE_mv : ‖D.E_tot δ z₁ - D.E_tot δ z₂‖ ≤ (c_lin / 4) * δ * ‖z₁ - z₂‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (f := D.E_tot δ)
        (fun z _ => hEtot_cd.differentiable (by simp) z)
        (fun z hz => (hE_bd δ hδ hδ_e z hz).2.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le))
        D.B_cyl_convex hz₂ hz₁
    have hsub0 : (D.Φ_lin δ z₁ - D.Φ_lin δ z₂) + (D.E_tot δ z₁ - D.E_tot δ z₂) = 0 := by
      have : D.Φ_final δ z₁ - D.Φ_final δ z₂ = 0 := sub_eq_zero.mpr hEq
      unfold Φ_final at this; rw [← this]; abel
    have heq_n : ‖D.Φ_lin δ z₁ - D.Φ_lin δ z₂‖ = ‖D.E_tot δ z₁ - D.E_tot δ z₂‖ := by
      rw [eq_neg_of_add_eq_zero_left hsub0, norm_neg]
    have hcd : 0 < c_lin * δ := mul_pos hclin_pos hδ
    have h0 : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro z hw hz2 hz3
    exact D.Φ_final_fderiv_bijective hclin_pos hδ (hΦlin_cl δ hδ hδ_lin) ⟨hw, hz2, hz3⟩
      ((hE_bd δ hδ hδ_e z ⟨hw, hz2, hz3⟩).2.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le))
  · intro z hw hz2 hz3
    exact D.Φ_final_box_bound hLall_ge1 hδ hδ_sm hδ_box hLall_val ⟨hw, hz2, hz3⟩
      (hE_bd δ hδ hδ_e z ⟨hw, hz2, hz3⟩).1
  · intro z hw_lo hw_hi hz2 hz3
    exact D.Φ_final_shaft_nonzero hδ hw_lo ⟨hw_hi, hz2, hz3⟩
      ((hE_bd δ hδ hδ_e z ⟨hw_hi, hz2, hz3⟩).1.trans
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hδ.le))

end NeckBlendData_A6

/-! ## Section 7 — Shaft Lower Bound & Public Global Blend Theorem -/

private lemma exists_shaft_lower_bound_A6
    (Ppath : ℝ → Euc 2 →L[ℝ] Euc 2)
    (hPpath_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Ppath p.1 p.2))
    (hPpath_bij : ∀ s, Function.Bijective (Ppath s))
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1) :
    ∃ c_shaft > 0, ∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 5 / 2 →
      c_shaft ≤ ‖Ppath (neckBlendBeta_A6 x₃)
        (blendCapMap ((1 - neckBlendBeta_A6 x₃) * lam₀ + neckBlendBeta_A6 x₃ * lam₁) w)‖ := by
  let lamP : ℝ → ℝ := fun x => (1 - neckBlendBeta_A6 x) * lam₀ + neckBlendBeta_A6 x * lam₁
  have hlamP_cd : ContDiff ℝ ∞ lamP :=
    ((contDiff_const.sub neckBlendBeta_A6_contDiff).mul contDiff_const).add
      (neckBlendBeta_A6_contDiff.mul contDiff_const)
  have hlamP_bds : ∀ x, 0 ≤ lamP x ∧ lamP x ≤ 1 := fun x => by
    have hb := neckBlendBeta_A6_bds x; dsimp only [lamP]; constructor <;> nlinarith
  let K_sh : Set (ℝ × Euc 2) := Set.Icc (-2 : ℝ) 2 ×ˢ {w : Euc 2 | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 2}
  have hKsh_cpt : IsCompact K_sh := isCompact_Icc.prod
    (Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (Metric.isBounded_closedBall.subset fun _ hw => mem_closedBall_zero_iff.mpr hw.2))
  have hPφ_cont : ContinuousOn (fun p : ℝ × Euc 2 => ‖Ppath (neckBlendBeta_A6 p.1) (blendCapMap (lamP p.1) p.2)‖) K_sh := by
    intro p hp
    have hw3 : ‖p.2‖ < 3 := by linarith [hp.2.2]
    have hblend_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => blendCapMap (lamP q.1) q.2) p :=
      (contDiffAt_blendCapMap (lam := lamP p.1) hw3).comp
        (g := fun q : ℝ × Euc 2 => blendCapMap q.1 q.2)
        (f := fun q : ℝ × Euc 2 => (lamP q.1, q.2)) p
        ((hlamP_cd.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)
    exact ((hPpath_cd.contDiffAt.comp p ((neckBlendBeta_A6_contDiff.contDiffAt.comp p contDiffAt_fst).prodMk hblend_cd)).continuousAt.norm).continuousWithinAt
  have hPφ_pos : ∀ p ∈ K_sh, 0 < ‖Ppath (neckBlendBeta_A6 p.1) (blendCapMap (lamP p.1) p.2)‖ := fun p hp => by
    rw [norm_pos_iff]
    intro h0
    have hφ0 : blendCapMap (lamP p.1) p.2 = 0 := (hPpath_bij (neckBlendBeta_A6 p.1)).1 (h0.trans (map_zero _).symm)
    have hbl_0 : blendCapMap (lamP p.1) 0 = 0 := smul_zero _
    have hweq : p.2 = 0 := blendCapMap_injOn (hlamP_bds p.1).1 (hlamP_bds p.1).2
      (by change ‖p.2‖ < 3; linarith [hp.2.2]) (by change ‖(0 : Euc 2)‖ < 3; norm_num) (hφ0.trans hbl_0.symm)
    have : (1 / 2 : ℝ) ≤ 0 := by simpa [hweq] using hp.2.1
    linarith
  have hne_K : K_sh.Nonempty := by
    refine ⟨(0, WithLp.toLp 2 ![(1 : ℝ), 0]), ⟨by norm_num, by norm_num⟩, ?_⟩
    have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p_sh, hp_sh_in, hp_sh_min⟩ := hKsh_cpt.exists_isMinOn hne_K hPφ_cont
  refine ⟨‖Ppath (neckBlendBeta_A6 p_sh.1) (blendCapMap (lamP p_sh.1) p_sh.2)‖,
    hPφ_pos p_sh hp_sh_in, fun x₃ w hx₃ hw_lo hw_hi => ?_⟩
  exact isMinOn_iff.mp hp_sh_min (x₃, w) ⟨abs_le.mp hx₃, hw_lo, hw_hi⟩

/-- **Pure Euclidean Smooth Neck Blend Theorem (`exists_euclidean_neck_blend_4d_A6`)**:
Compiled replacement with the exact statement of `exists_euclidean_neck_blend_4d` in
`BKKPR20_Step3_EuclideanNeckModel5D.lean`. -/
theorem exists_euclidean_neck_blend_4d_A6
    {r_H r_box : ℝ} (hrH : 0 < r_H) (hrBox : 0 < r_box)
    (H₀ H₁ : Euc4 → Euc4)
    (hH₀_cd : ContDiffOn ℝ ∞ H₀ (Metric.ball 0 r_H))
    (hH₁_cd : ContDiffOn ℝ ∞ H₁ (Metric.ball 0 r_H))
    (hH₀_0 : H₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1])
    (hH₁_0 : H₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1])
    (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (hP₀_det : 0 < LinearMap.det P₀.toLinearMap) (hP₁_det : 0 < LinearMap.det P₁.toLinearMap)
    (Bx₀ Bx₁ Bt₀ Bt₁ : Euc 2)
    (K₀ K₁ : Euc 2 →L[ℝ] Euc 2)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hJ₀ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (X, K₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t]))
    (hJ₁ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (X, K₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t]))
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1)
    (cap₀ cap₁ : ℝ → Euc 2 → Euc 2)
    (hcap₀_cd : ∀ δ > 0, ContDiffOn ℝ ∞ (cap₀ δ) {w : Euc 2 | ‖w‖ < 3})
    (hcap₁_cd : ∀ δ > 0, ContDiffOn ℝ ∞ (cap₁ δ) {w : Euc 2 | ‖w‖ < 3})
    (hcap₀_rem : ∀ η > 0, ∃ δ_c > 0, ∀ δ, 0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖cap₀ δ w - δ • blendCapMap lam₀ w‖ ≤ η * δ ∧
      ‖fderiv ℝ (fun u => cap₀ δ u - δ • blendCapMap lam₀ u) w‖ ≤ η * δ)
    (hcap₁_rem : ∀ η > 0, ∃ δ_c > 0, ∀ δ, 0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5 / 2 →
      ‖cap₁ δ w - δ • blendCapMap lam₁ w‖ ≤ η * δ ∧
      ‖fderiv ℝ (fun u => cap₁ δ u - δ • blendCapMap lam₁ u) w‖ ≤ η * δ) :
    ∃ (ε δ₀ : ℝ), 0 < ε ∧ ε ≤ 1 / 16 ∧ 0 < δ₀ ∧
      ∀ δ, 0 < δ → δ ≤ δ₀ →
        ∃ Φ : Euc4 → Euc4,
          ContDiff ℝ ∞ Φ ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3 + 1| ≤ 2 * ε →
            Φ z = H₀ (euc2ProdToEuc4 (cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3 - 1| ≤ 2 * ε →
            Φ z = H₁ (euc2ProdToEuc4 (cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
          Set.InjOn Φ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 ∧ |z 2| ≤ 2 * ε ∧ |z 3| ≤ 1 + 2 * ε} ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            Function.Bijective (fderiv ℝ Φ z)) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            ‖(euc4ToEuc2Prod (Φ z)).1‖ < r_box ∧ |(Φ z) 2| < r_box ∧ |(Φ z) 3| < 1 + r_box) ∧
          (∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * ε → |z 3| ≤ 1 + 2 * ε →
            (euc4ToEuc2Prod (Φ z)).1 ≠ 0) := by
  classical
  obtain ⟨Ppath, hPpath_cd, hPpath_0, hPpath_1, hPpath_bij⟩ :=
    exists_gl2Pos_smoothPath_A6 P₀ P₁ hP₀_det hP₁_det
  obtain ⟨c_shaft, hcsh_pos, hcsh_le⟩ :=
    exists_shaft_lower_bound_A6 Ppath hPpath_cd hPpath_bij hlam₀ hlam₁
  let D : NeckBlendData_A6 :=
    { r_H := r_H, r_box := r_box, hrH := hrH, hrBox := hrBox
      H₀ := H₀, H₁ := H₁, hH₀_cd := hH₀_cd, hH₁_cd := hH₁_cd, hH₀_0 := hH₀_0, hH₁_0 := hH₁_0
      P₀ := P₀, P₁ := P₁, hP₀_det := hP₀_det, hP₁_det := hP₁_det
      Bx₀ := Bx₀, Bx₁ := Bx₁, Bt₀ := Bt₀, Bt₁ := Bt₁
      K₀ := K₀, K₁ := K₁
      a₀ := a₀, a₁ := a₁, b₀ := b₀, b₁ := b₁, c₀ := c₀, c₁ := c₁
      ha₀ := ha₀, ha₁ := ha₁, hc₀ := hc₀, hc₁ := hc₁
      hJ₀ := hJ₀, hJ₁ := hJ₁
      lam₀ := lam₀, lam₁ := lam₁, hlam₀ := hlam₀, hlam₁ := hlam₁
      cap₀ := cap₀, cap₁ := cap₁, hcap₀_cd := hcap₀_cd, hcap₁_cd := hcap₁_cd
      hcap₀_rem := hcap₀_rem, hcap₁_rem := hcap₁_rem
      Ppath := Ppath, hPpath_cd := hPpath_cd, hPpath_0 := hPpath_0, hPpath_1 := hPpath_1,
      hPpath_bij := hPpath_bij, c_shaft := c_shaft, hcsh_pos := hcsh_pos, hcsh_le := hcsh_le }
  exact D.exists_blend_of_data

end Poincare4DModern.Outer
