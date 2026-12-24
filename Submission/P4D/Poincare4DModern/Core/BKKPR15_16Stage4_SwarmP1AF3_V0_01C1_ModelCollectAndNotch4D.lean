import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01A_ChartPushAndNeckSep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub3.1` V2 — Model 2D Finite Collector & 4D Horizontal Notch-Push
(`BKKPR15_16Stage4_SwarmP1AF3_V0_01C1_ModelCollectAndNotch4D`)

Pure Euclidean (`Euc 2` / `Euc4`) diffeomorphism building blocks for the obstruction-free V2
second sphere factory (`P1AExtraSub3_1_SecondSphereFactoryV2_V2`):

1. **Compactly supported flow-step & iterate combinators**:
   - `v0Bump1D`, `v0BumpBox1D`: smooth `[0, 1]` ramp and plateau cutoffs.
   - `v0_exists_compact_step_diffeo`: upgrades `z ↦ z + c • V z` (`V` `C^∞`, supported in `ball 0 R`)
     to a global `SmoothEucDiffeo n` for all `0 ≤ c ≤ c₀` via `banachContractionDiffeoEuc`.
   - `v0_diffeo_iterate`: `N`-fold `SmoothEucDiffeo n` composition.
2. **2D finite-set collector (`exists_v0_2d_collect_diffeo`, `exists_v0_2d_collect_finset`)**:
   - Given any finite `F ⊆ Metric.ball (0 : Euc 2) (1 / 2)`, builds `ψ_2D : SmoothEucDiffeo 2`
     supported inside `Metric.ball 0 (1 / 2)` (fixing `{‖u‖ ≥ 1 / 2}` pointwise and preserving
     `ClosedD2`) that maps ALL of `F` into `Metric.ball (WithLp.toLp 2 ![3 / 8, 0]) (1 / 64)`.
3. **Universal 4D horizontal notch-push (`exists_v0_4d_notch_push_diffeo`)**:
   - Builds a universal `φ_2 : SmoothEucDiffeo 4` on `(u, w)`-space `Euc4`, fixing `w`, `u 1`,
     `{‖u‖ ≥ 15 / 16}`, `{|u 1| ≥ 1 / 12}`, `{u 0 ≤ 3 / 16}`, and `{‖w‖ ≥ 3 / 4}` pointwise,
     preserving `ClosedD2 × ClosedD2`, and pushing EVERY `(u, w)` with `u 0 ≤ 13 / 16`,
     `|u 1| ≤ 1 / 16`, `‖w‖ ≤ 5 / 8` strictly left to `u' 0 < 5 / 16` (100% outside
     `v0ModelNotchSet := {u | 5 / 16 ≤ u 0 ∧ |u 1| ≤ 1 / 16}`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Smooth Cutoffs & Compactly Supported Flow-Step Combinators -/

section V0CompactFlowCombinators

/-- Smooth monotone ramp from `0` (on `t ≤ a`) to `1` (on `t ≥ b`) for `a < b`. -/
def v0Bump1D (a b : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

lemma contDiff_v0Bump1D (a b : ℝ) : ContDiff ℝ ∞ (v0Bump1D a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))

lemma v0Bump1D_bounds (a b t : ℝ) : 0 ≤ v0Bump1D a b t ∧ v0Bump1D a b t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma v0Bump1D_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : v0Bump1D a b t = 0 := by
  unfold v0Bump1D
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma v0Bump1D_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : v0Bump1D a b t = 1 := by
  unfold v0Bump1D
  have h1 : 1 ≤ (t - a) / (b - a) := (one_le_div (by linarith)).mpr (by linarith)
  exact Real.smoothTransition.one_of_one_le h1

/-- Smooth plateau equal to `1` on `[b, c]` and `0` outside `(a, d)` for `a < b ≤ c < d`. -/
def v0BumpBox1D (a b c d : ℝ) (t : ℝ) : ℝ :=
  v0Bump1D a b t * (1 - v0Bump1D c d t)

lemma contDiff_v0BumpBox1D (a b c d : ℝ) : ContDiff ℝ ∞ (v0BumpBox1D a b c d) :=
  (contDiff_v0Bump1D a b).mul (contDiff_const.sub (contDiff_v0Bump1D c d))

lemma v0BumpBox1D_bounds (a b c d t : ℝ) :
    0 ≤ v0BumpBox1D a b c d t ∧ v0BumpBox1D a b c d t ≤ 1 := by
  have h1 := v0Bump1D_bounds a b t
  have h2 := v0Bump1D_bounds c d t
  unfold v0BumpBox1D
  exact ⟨mul_nonneg h1.1 (by linarith), by nlinarith⟩

lemma v0BumpBox1D_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (hb : b ≤ t) (hc : t ≤ c) : v0BumpBox1D a b c d t = 1 := by
  unfold v0BumpBox1D
  rw [v0Bump1D_one hab hb, v0Bump1D_zero hcd hc]; ring

lemma v0BumpBox1D_zero_left {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) :
    v0BumpBox1D a b c d t = 0 := by
  unfold v0BumpBox1D
  rw [v0Bump1D_zero hab ht, zero_mul]

lemma v0BumpBox1D_zero_right {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) :
    v0BumpBox1D a b c d t = 0 := by
  unfold v0BumpBox1D
  rw [v0Bump1D_one hcd ht]; ring

lemma contDiff_norm_sq_euc (n : ℕ) : ContDiff ℝ ∞ (fun z : Euc n => ‖z‖ ^ 2) := by
  have heq : (fun z : Euc n => ‖z‖ ^ 2) = fun z => ∑ i : Fin n, (z i) ^ 2 := by
    funext z; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2

/-- Any `C^∞` vector field `V : Euc n → Euc n` vanishing outside `ball 0 R` (`R > 0`) generates
a global `SmoothEucDiffeo n` `z ↦ z + c • V z` for all sufficiently small `c ≥ 0`. -/
lemma v0_exists_compact_step_diffeo {n : ℕ} (V : Euc n → Euc n)
    (hV_cd : ContDiff ℝ ∞ V) {R : ℝ} (hR : 0 < R) (hV_zero : ∀ z : Euc n, R ≤ ‖z‖ → V z = 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 ≤ c → c ≤ c₀ →
      ∃ ψ : SmoothEucDiffeo n, ∀ z : Euc n, ψ.toEquiv z = z + c • V z := by
  have hcont : Continuous (fun z : Euc n => ‖fderiv ℝ V z‖) :=
    (hV_cd.continuous_fderiv (by simp)).norm
  obtain ⟨zmax, -, hzmax⟩ :=
    (isCompact_closedBall (0 : Euc n) R).exists_isMaxOn
      (nonempty_closedBall.mpr hR.le) hcont.continuousOn
  let L : ℝ := max 1 ‖fderiv ℝ V zmax‖
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ z : Euc n, ‖fderiv ℝ V z‖ ≤ L := fun z => by
    by_cases hz : ‖z‖ ≤ R
    · exact (hzmax (mem_closedBall_zero_iff.mpr hz)).trans (le_max_right _ _)
    · have hev : V =ᶠ[𝓝 z] fun _ => (0 : Euc n) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hz)]
          with w hw
        exact hV_zero w hw.le
      rw [hev.fderiv_eq, fderiv_fun_const]; simp [hL_pos.le]
  refine ⟨1 / (2 * L), by positivity, fun c hc0 hcle => ?_⟩
  have hcL : c * L ≤ 1 / 2 := by
    have h2 : 0 < 2 * L := by positivity
    have h3 := (le_div_iff₀ h2).mp hcle
    linarith
  have hpert_bd (z : Euc n) : ‖fderiv ℝ (fun w => c • V w) z‖ ≤ 1 / 2 := by
    have hd : DifferentiableAt ℝ V z := (hV_cd.differentiable (by simp)) z
    rw [fderiv_fun_const_smul hd, norm_smul, Real.norm_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_left (hbound z) hc0).trans hcL
  refine ⟨banachContractionDiffeoEuc (fun w => c • V w) (hV_cd.const_smul c) hpert_bd, fun z => rfl⟩

/-- `N`-fold iteration of a `SmoothEucDiffeo n`. -/
def v0_diffeo_iterate {n : ℕ} (ψ : SmoothEucDiffeo n) : ℕ → SmoothEucDiffeo n
  | 0 => SmoothEucDiffeo.refl n
  | k + 1 => (v0_diffeo_iterate ψ k).trans ψ

lemma v0_diffeo_iterate_apply {n : ℕ} (ψ : SmoothEucDiffeo n) (N : ℕ) (z : Euc n) :
    (v0_diffeo_iterate ψ N).toEquiv z = (ψ.toEquiv)^[N] z := by
  induction N with
  | zero => rfl
  | succ k ih =>
    change ψ.toEquiv ((v0_diffeo_iterate ψ k).toEquiv z) = (ψ.toEquiv)^[k + 1] z
    rw [ih, Function.iterate_succ_apply']

lemma v0_diffeo_iterate_fix {n : ℕ} (ψ : SmoothEucDiffeo n) (N : ℕ) {z : Euc n}
    (hz : ψ.toEquiv z = z) : (v0_diffeo_iterate ψ N).toEquiv z = z := by
  rw [v0_diffeo_iterate_apply]
  exact Function.iterate_fixed hz N

end V0CompactFlowCombinators

/-! ## Section 2: 2D Finite-Set Collector Inside `Metric.ball (0 : Euc 2) (1 / 2)` -/

section V02DFiniteCollector

/-- Given `0 ≤ r_F < 1 / 2`, builds `ψ_2D : SmoothEucDiffeo 2` supported inside
`Metric.ball (0 : Euc 2) (1 / 2)` (fixing `{‖u‖ ≥ 1 / 2}` pointwise and preserving `ClosedD2`)
mapping `Metric.closedBall (0 : Euc 2) r_F` into `Metric.ball (WithLp.toLp 2 ![3 / 8, 0]) (1 / 64)`. -/
theorem exists_v0_2d_collect_diffeo {r_F : ℝ} (hr0 : 0 ≤ r_F) (hr1 : r_F < 1 / 2) :
    ∃ ψ_2D : SmoothEucDiffeo 2,
      (∀ u : Euc 2, 1 / 2 ≤ ‖u‖ → ψ_2D.toEquiv u = u) ∧
      (∀ u : Euc 2, ‖u‖ ≤ 1 → ‖ψ_2D.toEquiv u‖ ≤ 1) ∧
      (∀ u : Euc 2, ‖u‖ ≤ r_F →
        ψ_2D.toEquiv u ∈ Metric.ball (WithLp.toLp 2 ![(3 / 8 : ℝ), 0]) (1 / 64)) := by
  -- Step A: Radial contraction inside `ball 0 (1 / 2)` shrinking `closedBall 0 r_F` into `ball 0 (1 / 64)`.
  let r_mid : ℝ := (r_F + 1 / 2) / 2
  have hrm_gt : r_F < r_mid := by dsimp only [r_mid]; linarith
  have hrm_lt : r_mid < 1 / 2 := by dsimp only [r_mid]; linarith
  have hrm_sq_lt : r_mid ^ 2 < 1 / 4 := by nlinarith
  let V_rad : Euc 2 → Euc 2 := fun u =>
    (-(1 - v0Bump1D (r_mid ^ 2) (1 / 4) (‖u‖ ^ 2))) • u
  have hVrad_cd : ContDiff ℝ ∞ V_rad :=
    ((contDiff_const.sub ((contDiff_v0Bump1D _ _).comp (contDiff_norm_sq_euc 2))).neg).smul contDiff_id
  have hVrad_zero : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → V_rad u = 0 := fun u hu => by
    have hsq : (1 / 4 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith
    dsimp only [V_rad]
    rw [v0Bump1D_one hrm_sq_lt hsq, sub_self, neg_zero, zero_smul]
  obtain ⟨c₁₀, hc₁₀_pos, hmk₁⟩ := v0_exists_compact_step_diffeo V_rad hVrad_cd (by norm_num : (0 : ℝ) < 1 / 2) hVrad_zero
  let c₁ : ℝ := min c₁₀ (1 / 2)
  have hc₁_pos : 0 < c₁ := lt_min hc₁₀_pos (by norm_num)
  have hc₁_le1 : c₁ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨φ_rad1, hφ_rad1⟩ := hmk₁ c₁ hc₁_pos.le (min_le_left _ _)
  have hrad1_le : ∀ u : Euc 2, ‖φ_rad1.toEquiv u‖ ≤ ‖u‖ := fun u => by
    rw [hφ_rad1 u]
    have hb := v0Bump1D_bounds (r_mid ^ 2) (1 / 4) (‖u‖ ^ 2)
    have hcoeff : u + c₁ • V_rad u = (1 - c₁ * (1 - v0Bump1D (r_mid ^ 2) (1 / 4) (‖u‖ ^ 2))) • u := by
      dsimp only [V_rad]
      calc u + c₁ • (-(1 - v0Bump1D (r_mid ^ 2) (1 / 4) (‖u‖ ^ 2))) • u
          = (1 : ℝ) • u + (c₁ * -(1 - v0Bump1D (r_mid ^ 2) (1 / 4) (‖u‖ ^ 2))) • u := by
            rw [one_smul, smul_smul]
        _ = (1 + c₁ * -(1 - v0Bump1D (r_mid ^ 2) (1 / 4) (‖u‖ ^ 2))) • u := (add_smul _ _ _).symm
        _ = (1 - c₁ * (1 - v0Bump1D (r_mid ^ 2) (1 / 4) (‖u‖ ^ 2))) • u := by congr 1; ring
    rw [hcoeff, norm_smul, Real.norm_of_nonneg (by nlinarith)]
    exact mul_le_of_le_one_left (norm_nonneg u) (by nlinarith)
  have hrad1_shrink : ∀ u : Euc 2, ‖u‖ ≤ r_mid → φ_rad1.toEquiv u = (1 - c₁) • u := fun u hu => by
    rw [hφ_rad1 u]
    have hsq : ‖u‖ ^ 2 ≤ r_mid ^ 2 := by nlinarith [norm_nonneg u]
    dsimp only [V_rad]
    rw [v0Bump1D_zero hrm_sq_lt hsq, sub_zero, neg_smul, smul_neg, sub_smul, one_smul, sub_eq_add_neg]
  obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 64 by norm_num)
    (show (1 - c₁ : ℝ) < 1 by linarith)
  let ψ_rad : SmoothEucDiffeo 2 := v0_diffeo_iterate φ_rad1 N₁
  have hψrad_fix : ∀ u : Euc 2, 1 / 2 ≤ ‖u‖ → ψ_rad.toEquiv u = u := fun u hu =>
    v0_diffeo_iterate_fix φ_rad1 N₁ (by rw [hφ_rad1 u, hVrad_zero u hu, smul_zero, add_zero])
  have hψrad_norm_le : ∀ u : Euc 2, ‖ψ_rad.toEquiv u‖ ≤ ‖u‖ := fun u => by
    have hiter : ∀ k : ℕ, ‖(φ_rad1.toEquiv)^[k] u‖ ≤ ‖u‖ := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ m ih => rw [Function.iterate_succ_apply']; exact (hrad1_le _).trans ih
    rw [v0_diffeo_iterate_apply]
    exact hiter N₁
  have hψrad_shrink : ∀ u : Euc 2, ‖u‖ ≤ r_F → ‖ψ_rad.toEquiv u‖ < 1 / 64 := fun u hu => by
    have hpow : ∀ k : ℕ, (φ_rad1.toEquiv)^[k] u = (1 - c₁) ^ k • u := fun k => by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        have hnm : ‖(1 - c₁) ^ m • u‖ ≤ r_mid := by
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) m)]
          have hp : (1 - c₁) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          nlinarith [norm_nonneg u]
        rw [hrad1_shrink _ hnm, smul_smul, pow_succ']
    rw [v0_diffeo_iterate_apply, hpow N₁, norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) N₁)]
    have hrF_le1 : r_F ≤ 1 := by linarith
    have h1 : (1 - c₁) ^ N₁ * ‖u‖ ≤ (1 - c₁) ^ N₁ * 1 :=
      mul_le_mul_of_nonneg_left (hu.trans hrF_le1) (pow_nonneg (by linarith) N₁)
    linarith
  -- Step B: Horizontal translation supported in `ball 0 (1 / 2)` carrying `ball 0 (1 / 64)`
  -- rigidly to `ball (3 / 8, 0) (1 / 64)`.
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let V_tr : Euc 2 → Euc 2 := fun u =>
    (v0BumpBox1D (-(1 / 16)) (-(1 / 32)) (13 / 32) (7 / 16) (u 0) *
     v0BumpBox1D (-(1 / 16)) (-(1 / 32)) (1 / 32) (1 / 16) (u 1)) • e0
  have hVtr_cd : ContDiff ℝ ∞ V_tr :=
    (((contDiff_v0BumpBox1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
      ((contDiff_v0BumpBox1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).smul contDiff_const
  have hVtr_zero : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → V_tr u = 0 := fun u hu => by
    have hsq : u 0 ^ 2 + u 1 ^ 2 ≥ 1 / 4 := by
      have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      nlinarith
    have hor : u 0 ≤ -(1 / 16) ∨ 7 / 16 ≤ u 0 ∨ u 1 ≤ -(1 / 16) ∨ 1 / 16 ≤ u 1 := by
      by_contra h
      push Not at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      nlinarith
    dsimp only [V_tr]
    rcases hor with h1 | h2 | h3 | h4
    · rw [v0BumpBox1D_zero_left (by norm_num) h1, zero_mul, zero_smul]
    · rw [v0BumpBox1D_zero_right (by norm_num) h2, zero_mul, zero_smul]
    · rw [v0BumpBox1D_zero_left (by norm_num) h3, mul_zero, zero_smul]
    · rw [v0BumpBox1D_zero_right (by norm_num) h4, mul_zero, zero_smul]
  obtain ⟨c₂₀, hc₂₀_pos, hmk₂⟩ := v0_exists_compact_step_diffeo V_tr hVtr_cd (by norm_num : (0 : ℝ) < 1 / 2) hVtr_zero
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((3 / 8 : ℝ) / c₂₀)
  have hN₂_pos : 0 < N₂ := by
    by_contra h0; push Not at h0
    have hEq : N₂ = 0 := Nat.eq_zero_of_le_zero h0
    rw [hEq, Nat.cast_zero] at hN₂
    have : (0 : ℝ) < (3 / 8 : ℝ) / c₂₀ := by positivity
    linarith
  let c₂ : ℝ := (3 / 8 : ℝ) / (N₂ : ℝ)
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_le : c₂ ≤ c₂₀ := by
    dsimp only [c₂]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN₂_pos)]
    have h1 := (div_lt_iff₀ hc₂₀_pos).mp hN₂
    linarith
  obtain ⟨φ_tr1, hφ_tr1⟩ := hmk₂ c₂ hc₂_pos.le hc₂_le
  let ψ_tr : SmoothEucDiffeo 2 := v0_diffeo_iterate φ_tr1 N₂
  have hψtr_fix : ∀ u : Euc 2, 1 / 2 ≤ ‖u‖ → ψ_tr.toEquiv u = u := fun u hu =>
    v0_diffeo_iterate_fix φ_tr1 N₂ (by rw [hφ_tr1 u, hVtr_zero u hu, smul_zero, add_zero])
  have hψtr_norm_le1 : ∀ u : Euc 2, ‖u‖ ≤ 1 → ‖ψ_tr.toEquiv u‖ ≤ 1 := fun u hu => by
    by_cases hhalf : 1 / 2 ≤ ‖u‖
    · rw [hψtr_fix u hhalf]; exact hu
    · push Not at hhalf
      by_contra hgt; push Not at hgt
      have hpre := hψtr_fix (ψ_tr.toEquiv u) (by linarith)
      have hEq := ψ_tr.toEquiv.injective hpre
      rw [hEq] at hgt
      linarith
  have hψtr_shift : ∀ u : Euc 2, ‖u‖ < 1 / 64 →
      ψ_tr.toEquiv u = u + WithLp.toLp 2 ![(3 / 8 : ℝ), 0] := fun u hu => by
    have hu0 : |u 0| < 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu
    have hu1 : |u 1| < 1 / 64 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu
    have hstep : ∀ k : ℕ, k ≤ N₂ → (φ_tr1.toEquiv)^[k] u = u + ((k : ℝ) * c₂) • e0 := fun k hk => by
      induction k with
      | zero => simp
      | succ m ih =>
        have hm : m ≤ N₂ := Nat.le_of_succ_le hk
        rw [Function.iterate_succ_apply', ih hm, hφ_tr1]
        set um : Euc 2 := u + ((m : ℝ) * c₂) • e0
        have hm_le : (m : ℝ) * c₂ ≤ 3 / 8 := by
          dsimp only [c₂]
          have h1 : (m : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hm
          rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hN₂_pos)]
          nlinarith
        have hum0_lo : -(1 / 32 : ℝ) ≤ um 0 := by
          have : um 0 = u 0 + (m : ℝ) * c₂ := by simp [um, e0]
          rw [this]; linarith [(abs_lt.mp hu0).1, mul_nonneg (Nat.cast_nonneg m) hc₂_pos.le]
        have hum0_hi : um 0 ≤ 13 / 32 := by
          have : um 0 = u 0 + (m : ℝ) * c₂ := by simp [um, e0]
          rw [this]; linarith [(abs_lt.mp hu0).2]
        have hum1_lo : -(1 / 32 : ℝ) ≤ um 1 := by
          have : um 1 = u 1 := by simp [um, e0]
          rw [this]; linarith [(abs_lt.mp hu1).1]
        have hum1_hi : um 1 ≤ 1 / 32 := by
          have : um 1 = u 1 := by simp [um, e0]
          rw [this]; linarith [(abs_lt.mp hu1).2]
        have hVeq : V_tr um = e0 := by
          dsimp only [V_tr]
          rw [v0BumpBox1D_one (by norm_num) (by norm_num) hum0_lo hum0_hi,
            v0BumpBox1D_one (by norm_num) (by norm_num) hum1_lo hum1_hi, mul_one, one_smul]
        rw [hVeq]; dsimp only [um]; rw [add_assoc, ← add_smul, Nat.cast_succ, add_mul, one_mul]
    rw [v0_diffeo_iterate_apply, hstep N₂ le_rfl]
    have hNc : (N₂ : ℝ) * c₂ = 3 / 8 := mul_div_cancel₀ _ (Nat.cast_pos.mpr hN₂_pos).ne'
    rw [hNc]
    ext i; fin_cases i <;> simp [e0]
  refine ⟨ψ_rad.trans ψ_tr, ?_, ?_, ?_⟩
  · intro u hu
    change ψ_tr.toEquiv (ψ_rad.toEquiv u) = u
    rw [hψrad_fix u hu, hψtr_fix u hu]
  · intro u hu
    change ‖ψ_tr.toEquiv (ψ_rad.toEquiv u)‖ ≤ 1
    exact hψtr_norm_le1 _ ((hψrad_norm_le u).trans hu)
  · intro u hu
    change ψ_tr.toEquiv (ψ_rad.toEquiv u) ∈ Metric.ball (WithLp.toLp 2 ![(3 / 8 : ℝ), 0]) (1 / 64)
    have hlt := hψrad_shrink u hu
    rw [hψtr_shift _ hlt, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact hlt

/-- Finite-set version of `exists_v0_2d_collect_diffeo`: collects ANY finite subset
`F ⊆ Metric.ball (0 : Euc 2) (1 / 2)` into `Metric.ball (WithLp.toLp 2 ![3 / 8, 0]) (1 / 64)`
by a `SmoothEucDiffeo 2` fixing `{‖u‖ ≥ 1 / 2}` pointwise. -/
theorem exists_v0_2d_collect_finset {F : Set (Euc 2)} (hF_fin : F.Finite)
    (hF_sub : F ⊆ Metric.ball (0 : Euc 2) (1 / 2)) :
    ∃ ψ_2D : SmoothEucDiffeo 2,
      (∀ u : Euc 2, 1 / 2 ≤ ‖u‖ → ψ_2D.toEquiv u = u) ∧
      (∀ u : Euc 2, ‖u‖ ≤ 1 → ‖ψ_2D.toEquiv u‖ ≤ 1) ∧
      (∀ u ∈ F, ψ_2D.toEquiv u ∈ Metric.ball (WithLp.toLp 2 ![(3 / 8 : ℝ), 0]) (1 / 64)) := by
  by_cases hne : F.Nonempty
  · obtain ⟨umax, humax_mem, humax⟩ := hF_fin.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
    have hlt : ‖umax‖ < 1 / 2 := mem_ball_zero_iff.mp (hF_sub humax_mem)
    obtain ⟨ψ, hfix, h1, hcol⟩ := exists_v0_2d_collect_diffeo (norm_nonneg umax) hlt
    exact ⟨ψ, hfix, h1, fun u hu => hcol u (humax hu)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨SmoothEucDiffeo.refl 2, fun _ _ => rfl, fun _ hu => hu, fun _ hu => by simp [hne] at hu⟩

end V02DFiniteCollector

/-! ## Section 3: Universal 4D Horizontal Notch-Push on `(u, w)`-Space `Euc4` -/

section V04DNotchPush

/-- The universal fixed notch in `ClosedD2` containing `Metric.ball (3 / 8, 0) (1 / 64)`. -/
def v0ModelNotchSet : Set (Euc 2) :=
  {u : Euc 2 | (5 / 16 : ℝ) ≤ u 0 ∧ |u 1| ≤ 1 / 16}

lemma v0_ball_3_8_subset_notch :
    Metric.closedBall (WithLp.toLp 2 ![(3 / 8 : ℝ), 0]) (1 / 32) ⊆ v0ModelNotchSet := by
  intro u hu
  rw [Metric.mem_closedBall, dist_eq_norm] at hu
  have h0 : |u 0 - 3 / 8| ≤ 1 / 32 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - WithLp.toLp 2 ![(3 / 8 : ℝ), 0]) 0).trans hu
    simpa using this
  have h1 : |u 1| ≤ 1 / 32 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - WithLp.toLp 2 ![(3 / 8 : ℝ), 0]) 1).trans hu
    simpa using this
  exact ⟨by linarith [(abs_le.mp h0).1], by linarith⟩

/-- **Universal 4D horizontal `(u, w)` notch-push (`exists_v0_4d_notch_push_diffeo`)**:
builds `φ_2 : SmoothEucDiffeo 4` supported in `{3 / 16 < u 0 < 7 / 8, |u 1| < 1 / 12, ‖w‖ < 3 / 4}`
fixing `w`, `u 1`, `{‖u‖ ≥ 15 / 16}`, `{|u 1| ≥ 1 / 12}`, `{u 0 ≤ 3 / 16}`, and `{‖w‖ ≥ 3 / 4}`
pointwise, preserving `ClosedD2` in `u`, and pushing EVERY `(u, w)` with `u 0 ≤ 13 / 16`,
`|u 1| ≤ 1 / 16`, `‖w‖ ≤ 5 / 8` strictly out of `v0ModelNotchSet` (`(φ_2 z) 0 < 5 / 16`). -/
theorem exists_v0_4d_notch_push_diffeo :
    ∃ φ_2 : SmoothEucDiffeo 4,
      (∀ z : Euc4, euc4SndCLM (φ_2.toEquiv z) = euc4SndCLM z) ∧
      (∀ z : Euc4, (φ_2.toEquiv z) 1 = z 1) ∧
      (∀ z : Euc4, (φ_2.toEquiv z) 0 ≤ z 0) ∧
      (∀ z : Euc4, ‖euc4FstCLM z‖ ≤ 1 → ‖euc4FstCLM (φ_2.toEquiv z)‖ ≤ 1) ∧
      (∀ z : Euc4, (15 / 16 : ℝ) ≤ ‖euc4FstCLM z‖ → φ_2.toEquiv z = z) ∧
      (∀ z : Euc4, (1 / 12 : ℝ) ≤ |z 1| → φ_2.toEquiv z = z) ∧
      (∀ z : Euc4, z 0 ≤ 3 / 16 → φ_2.toEquiv z = z) ∧
      (∀ z : Euc4, (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖ → φ_2.toEquiv z = z) ∧
      (∀ z : Euc4, z 0 ≤ 13 / 16 → |z 1| ≤ 1 / 16 → ‖euc4SndCLM z‖ ≤ 5 / 8 →
        (φ_2.toEquiv z) 0 < 5 / 16) := by
  let e0 : Euc4 := WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]
  let χ : Euc4 → ℝ := fun z =>
    v0BumpBox1D (3 / 16) (1 / 4) (13 / 16) (7 / 8) (z 0) *
    v0BumpBox1D (-(1 / 12)) (-(1 / 16)) (1 / 16) (1 / 12) (z 1) *
    (1 - v0Bump1D ((5 / 8 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (‖euc4SndCLM z‖ ^ 2))
  let V : Euc4 → Euc4 := fun z => (-(χ z)) • e0
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have h0 : ContDiff ℝ ∞ (fun z : Euc4 => v0BumpBox1D (3 / 16) (1 / 4) (13 / 16) (7 / 8) (z 0)) :=
      (contDiff_v0BumpBox1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have h1 : ContDiff ℝ ∞ (fun z : Euc4 => v0BumpBox1D (-(1 / 12)) (-(1 / 16)) (1 / 16) (1 / 12) (z 1)) :=
      (contDiff_v0BumpBox1D _ _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have h2 : ContDiff ℝ ∞ (fun z : Euc4 => 1 - v0Bump1D ((5 / 8 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (‖euc4SndCLM z‖ ^ 2)) :=
      contDiff_const.sub ((contDiff_v0Bump1D _ _).comp ((contDiff_norm_sq_euc 2).comp euc4SndCLM.contDiff))
    exact (h0.mul h1).mul h2
  have hV_cd : ContDiff ℝ ∞ V := hχ_cd.neg.smul contDiff_const
  have hχ_bounds : ∀ z : Euc4, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => by
    have b0 := v0BumpBox1D_bounds (3 / 16) (1 / 4) (13 / 16) (7 / 8) (z 0)
    have b1 := v0BumpBox1D_bounds (-(1 / 12)) (-(1 / 16)) (1 / 16) (1 / 12) (z 1)
    have b2 := v0Bump1D_bounds ((5 / 8 : ℝ) ^ 2) ((3 / 4 : ℝ) ^ 2) (‖euc4SndCLM z‖ ^ 2)
    dsimp only [χ]
    have h01 : 0 ≤ v0BumpBox1D (3 / 16) (1 / 4) (13 / 16) (7 / 8) (z 0) *
        v0BumpBox1D (-(1 / 12)) (-(1 / 16)) (1 / 16) (1 / 12) (z 1) := mul_nonneg b0.1 b1.1
    have h01' : v0BumpBox1D (3 / 16) (1 / 4) (13 / 16) (7 / 8) (z 0) *
        v0BumpBox1D (-(1 / 12)) (-(1 / 16)) (1 / 16) (1 / 12) (z 1) ≤ 1 := by nlinarith
    exact ⟨mul_nonneg h01 (by linarith), by nlinarith⟩
  have hV_zero_u0 : ∀ z : Euc4, z 0 ≤ 3 / 16 → V z = 0 := fun z hz => by
    dsimp only [V, χ]
    rw [v0BumpBox1D_zero_left (by norm_num : (3 / 16 : ℝ) < 1 / 4) hz, zero_mul, zero_mul, neg_zero, zero_smul]
  have hV_zero_u0_hi : ∀ z : Euc4, (7 / 8 : ℝ) ≤ z 0 → V z = 0 := fun z hz => by
    dsimp only [V, χ]
    rw [v0BumpBox1D_zero_right (by norm_num : (13 / 16 : ℝ) < 7 / 8) hz, zero_mul, zero_mul, neg_zero, zero_smul]
  have hV_zero_u1 : ∀ z : Euc4, (1 / 12 : ℝ) ≤ |z 1| → V z = 0 := fun z hz => by
    dsimp only [V, χ]
    rcases le_abs.mp hz with hpos | hneg
    · rw [v0BumpBox1D_zero_right (by norm_num : (1 / 16 : ℝ) < 1 / 12) hpos, mul_zero, zero_mul, neg_zero, zero_smul]
    · rw [v0BumpBox1D_zero_left (by norm_num : -(1 / 12 : ℝ) < -(1 / 16)) (by linarith), mul_zero, zero_mul, neg_zero, zero_smul]
  have hV_zero_w : ∀ z : Euc4, (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖ → V z = 0 := fun z hz => by
    have hsq : (3 / 4 : ℝ) ^ 2 ≤ ‖euc4SndCLM z‖ ^ 2 := by nlinarith
    dsimp only [V, χ]
    rw [v0Bump1D_one (by norm_num : ((5 / 8 : ℝ) ^ 2) < (3 / 4 : ℝ) ^ 2) hsq, sub_self, mul_zero, neg_zero, zero_smul]
  have hV_zero_uNorm : ∀ z : Euc4, (15 / 16 : ℝ) ≤ ‖euc4FstCLM z‖ → V z = 0 := fun z hz => by
    by_cases h1 : (1 / 12 : ℝ) ≤ |z 1|
    · exact hV_zero_u1 z h1
    · by_cases h0 : z 0 ≤ 3 / 16
      · exact hV_zero_u0 z h0
      · push Not at h1 h0
        have hsq : z 0 ^ 2 + z 1 ^ 2 ≥ (15 / 16 : ℝ) ^ 2 := by
          have h := EuclideanSpace.norm_sq_eq (euc4FstCLM z); rw [Fin.sum_univ_two] at h
          have hf0 : (euc4FstCLM z) 0 = z 0 := rfl
          have hf1 : (euc4FstCLM z) 1 = z 1 := rfl
          rw [hf0, hf1] at h
          simp only [Real.norm_eq_abs, sq_abs] at h
          nlinarith
        have hhi : (7 / 8 : ℝ) ≤ z 0 := by
          have h1sq : z 1 ^ 2 < (1 / 12 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
          nlinarith
        exact hV_zero_u0_hi z hhi
  have hV_zero_R : ∀ z : Euc4, (2 : ℝ) ≤ ‖z‖ → V z = 0 := fun z hz => by
    have hsq := v0_euc4_norm_sq_split z
    by_cases hu : (15 / 16 : ℝ) ≤ ‖euc4FstCLM z‖
    · exact hV_zero_uNorm z hu
    · push Not at hu
      have hw : (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖ := by
        nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
      exact hV_zero_w z hw
  obtain ⟨c₀, hc₀_pos, hmk⟩ := v0_exists_compact_step_diffeo V hV_cd (by norm_num : (0 : ℝ) < 2) hV_zero_R
  let c : ℝ := min c₀ (1 / 32)
  have hc_pos : 0 < c := lt_min hc₀_pos (by norm_num)
  have hc_le : c ≤ 1 / 32 := min_le_right _ _
  obtain ⟨ψ, hψ⟩ := hmk c hc_pos.le (min_le_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt ((13 / 16 - 9 / 32 : ℝ) / c)
  let φ_2 : SmoothEucDiffeo 4 := v0_diffeo_iterate ψ N
  have hψ_snd : ∀ z : Euc4, euc4SndCLM (ψ.toEquiv z) = euc4SndCLM z := fun z => by
    rw [hψ z]; ext i; fin_cases i <;> simp [V, e0, euc4SndCLM, euc4ToEuc2Prod]
  have hψ_1 : ∀ z : Euc4, (ψ.toEquiv z) 1 = z 1 := fun z => by
    rw [hψ z]; simp [V, e0]
  have hψ_0 : ∀ z : Euc4, (ψ.toEquiv z) 0 = z 0 - c * χ z := fun z => by
    rw [hψ z]; simp [V, e0]; ring
  have hψ_0_le : ∀ z : Euc4, (ψ.toEquiv z) 0 ≤ z 0 := fun z => by
    rw [hψ_0]; nlinarith [(hχ_bounds z).1]
  have hψ_uNorm : ∀ z : Euc4, ‖euc4FstCLM (ψ.toEquiv z)‖ ≤ ‖euc4FstCLM z‖ := fun z => by
    by_cases h0 : z 0 ≤ 3 / 16
    · rw [hψ z, hV_zero_u0 z h0, smul_zero, add_zero]
    · push Not at h0
      have hlo : (0 : ℝ) ≤ (ψ.toEquiv z) 0 := by rw [hψ_0]; nlinarith [(hχ_bounds z).2]
      have hhi : (ψ.toEquiv z) 0 ≤ z 0 := hψ_0_le z
      have hsq : ‖euc4FstCLM (ψ.toEquiv z)‖ ^ 2 ≤ ‖euc4FstCLM z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        have hf0 : (euc4FstCLM (ψ.toEquiv z)) 0 = (ψ.toEquiv z) 0 := rfl
        have hf1 : (euc4FstCLM (ψ.toEquiv z)) 1 = (ψ.toEquiv z) 1 := rfl
        have hz0 : (euc4FstCLM z) 0 = z 0 := rfl
        have hz1 : (euc4FstCLM z) 1 = z 1 := rfl
        rw [hf0, hf1, hz0, hz1, hψ_1]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [norm_nonneg (euc4FstCLM (ψ.toEquiv z)), norm_nonneg (euc4FstCLM z)]
  have hIter_snd : ∀ k (z : Euc4), euc4SndCLM ((ψ.toEquiv)^[k] z) = euc4SndCLM z := fun k z => by
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hψ_snd, ih]
  have hIter_1 : ∀ k (z : Euc4), ((ψ.toEquiv)^[k] z) 1 = z 1 := fun k z => by
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', hψ_1, ih]
  have hIter_0_le : ∀ k (z : Euc4), ((ψ.toEquiv)^[k] z) 0 ≤ z 0 := fun k z => by
    induction k with
    | zero => exact le_rfl
    | succ m ih => rw [Function.iterate_succ_apply']; exact (hψ_0_le _).trans ih
  have hIter_uNorm : ∀ k (z : Euc4), ‖euc4FstCLM ((ψ.toEquiv)^[k] z)‖ ≤ ‖euc4FstCLM z‖ := fun k z => by
    induction k with
    | zero => exact le_rfl
    | succ m ih => rw [Function.iterate_succ_apply']; exact (hψ_uNorm _).trans ih
  refine ⟨φ_2, fun z => by rw [v0_diffeo_iterate_apply]; exact hIter_snd N z,
    fun z => by rw [v0_diffeo_iterate_apply]; exact hIter_1 N z,
    fun z => by rw [v0_diffeo_iterate_apply]; exact hIter_0_le N z,
    fun z hz => by rw [v0_diffeo_iterate_apply]; exact (hIter_uNorm N z).trans hz,
    fun z hz => v0_diffeo_iterate_fix ψ N (by rw [hψ z, hV_zero_uNorm z hz, smul_zero, add_zero]),
    fun z hz => v0_diffeo_iterate_fix ψ N (by rw [hψ z, hV_zero_u1 z hz, smul_zero, add_zero]),
    fun z hz => v0_diffeo_iterate_fix ψ N (by rw [hψ z, hV_zero_u0 z hz, smul_zero, add_zero]),
    fun z hz => v0_diffeo_iterate_fix ψ N (by rw [hψ z, hV_zero_w z hz, smul_zero, add_zero]),
    fun z hz0 hz1 hzw => ?_⟩
  rw [v0_diffeo_iterate_apply]
  by_contra hge; push Not at hge
  have hstep : ∀ k : ℕ, k ≤ N → ((ψ.toEquiv)^[k] z) 0 = z 0 - (k : ℝ) * c := fun k hk => by
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ N := Nat.le_of_succ_le hk
      rw [Function.iterate_succ_apply', hψ_0]
      set zm : Euc4 := (ψ.toEquiv)^[m] z
      have hzm_lo : (1 / 4 : ℝ) ≤ zm 0 := by
        have hN_le : ((ψ.toEquiv)^[N] z) 0 ≤ zm 0 := by
          have heq : (ψ.toEquiv)^[N] z = (ψ.toEquiv)^[N - m] zm := by
            dsimp only [zm]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
          rw [heq]; exact hIter_0_le (N - m) zm
        linarith
      have hzm_hi : zm 0 ≤ 13 / 16 := (hIter_0_le m z).trans hz0
      have hzm1 : |zm 1| ≤ 1 / 16 := by rwa [hIter_1 m z]
      have hzmw : ‖euc4SndCLM zm‖ ≤ 5 / 8 := by rwa [hIter_snd m z]
      have hχ1 : χ zm = 1 := by
        dsimp only [χ]
        rw [v0BumpBox1D_one (by norm_num) (by norm_num) hzm_lo hzm_hi,
          v0BumpBox1D_one (by norm_num) (by norm_num) (abs_le.mp hzm1).1 (abs_le.mp hzm1).2,
          v0Bump1D_zero (by norm_num : ((5 / 8 : ℝ) ^ 2) < (3 / 4 : ℝ) ^ 2)
            (by nlinarith [norm_nonneg (euc4SndCLM zm)])]
        ring
      rw [hχ1, mul_one, ih hm, Nat.cast_succ]; ring
  have hfinal := hstep N le_rfl
  have hNc : (13 / 16 - 9 / 32 : ℝ) < (N : ℝ) * c := (div_lt_iff₀ hc_pos).mp hN
  linarith

end V04DNotchPush

#print axioms v0_exists_compact_step_diffeo
#print axioms exists_v0_2d_collect_diffeo
#print axioms exists_v0_2d_collect_finset
#print axioms exists_v0_4d_notch_push_diffeo

end Poincare4DModern.Core
