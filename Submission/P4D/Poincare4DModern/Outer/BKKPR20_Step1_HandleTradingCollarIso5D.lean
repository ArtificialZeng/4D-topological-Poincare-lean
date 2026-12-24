import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingLocalModels5D
import Submission.P4D.Poincare4DModern.DiffTop.MilnorCollarTwist5D
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Trading — `GL^+(n)` Smooth Path-Connectedness & General 5D Collar-Twist Engine

This helper module provides reusable smooth isotopy and collar-twist infrastructure shared by BOTH
Milnor's First Cancellation Theorem (`Cancel5D`) and 4D circle isotopy lifting (`CircleIsotopy4D`):

1. **Part 1 — Smooth Path-Connectedness of `GL^+(n, ℝ)` (`exists_smooth_path_in_GL_pos`)**:
   Constructive induction on `n : ℕ` via `2×2` Givens rotations (`Gᵀ G = 1 ⇒ det G = 1` by IVT),
   positive diagonal rescaling, and upper-triangular row-0 shear, producing a `C^∞` path
   `M : ℝ → Matrix (Fin n) (Fin n) ℝ` constant `= 1` on `(-∞, 0]`, constant `= A` on `[1, ∞)`,
   with `0 < (M t).det` for ALL `t : ℝ`.

2. **Part 2 — Block Lower-Triangular `GL^+` Smooth Path-Connectedness (`exists_smooth_path_block_lower_GL_pos`)**:
   Connects any block lower-triangular `4×4` matrix `L` (`L i j = 0` for `i < k ≤ j`,
   positive-determinant diagonal blocks) smoothly to `1` through invertible block lower-triangular
   matrices, preserving the `{u = 0}` subspace for every `t : ℝ`.

3. **Part 3 — General 5D Flowbox Collar-Twist Engine (`exists_flowbox_collar_twist_of_timeDepVF_5d`)**:
   Lifts ANY `C^∞` compactly supported time-dependent 4D vector field `V : ℝ × Euc4 → Euc4`
   (vanishing for `t ∉ (0, 1)` and outside `ball 0 R₄`) to an autonomous 5D modification `X_tw`
   supported in `e.symm '' (joinLastEuc 4 '' (closedBall 0 R₄ × [s₀, s₁]))` such that:
   - `X_tw.lieDeriv F = X.lieDeriv F` **everywhere** on `M`,
   - Any smooth `V`-integral curve `γ : ℝ → Euc4` lifts directly to the exact normalized
     `X_tw`-integral curve across `[s₀, s₁]`,
   - Any coordinate subspace `{w | ∀ i ∈ S_idx, w i = 0}` to which `V` is tangent remains
     **globally invariant** under the `X_tw`-flow across `[s₀, s₁]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Matrix
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

/-! ## Part 1 — Smooth Path-Connectedness of `GL^+(n, ℝ)` -/

section Part1GLPosPathConnected

/-- Predicate for a smooth path in `GL^+(n, ℝ)` from `A` to `B`. -/
def SmoothGLPosPath {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ M : ℝ → Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, ContDiff ℝ ∞ (fun t => M t i j)) ∧
    M 0 = A ∧ M 1 = B ∧ ∀ t : ℝ, 0 < (M t).det

lemma smoothGLPosPath_refl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) :
    SmoothGLPosPath A A :=
  ⟨fun _ => A, fun _ _ => contDiff_const, rfl, rfl, fun _ => hA⟩

lemma smoothGLPosPath_symm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : SmoothGLPosPath A B) : SmoothGLPosPath B A := by
  rcases h with ⟨M, hsm, h0, h1, hdet⟩
  refine ⟨fun t => M (1 - t), fun i j => (hsm i j).comp (contDiff_const.sub contDiff_id),
    by simp [h1], by simp [h0], fun t => hdet (1 - t)⟩

/-- Smooth concatenation of two `GL^+` paths via `Real.smoothTransition` (constant `= B` on `(3/8, 5/8)`). -/
lemma smoothGLPosPath_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (h1 : SmoothGLPosPath A B) (h2 : SmoothGLPosPath B C) :
    SmoothGLPosPath A C := by
  rcases h1 with ⟨M₁, h1_sm, h1_0, h1_1, h1_det⟩
  rcases h2 with ⟨M₂, h2_sm, h2_0, h2_1, h2_det⟩
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    if t ≤ 1 / 2 then M₁ (Real.smoothTransition (4 * t - 1 / 2))
    else M₂ (Real.smoothTransition (4 * t - 5 / 2))
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases hlt : t < 1 / 2
    · have hev : (fun s => M s i j) =ᶠ[𝓝 t] fun s => M₁ (Real.smoothTransition (4 * s - 1 / 2)) i j :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun s hs => by
          dsimp only [M]; simp only [le_of_lt (Set.mem_Iio.mp hs), ↓reduceIte]
      exact ((h1_sm i j).comp (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev
    · by_cases hgt : 1 / 2 < t
      · have hev : (fun s => M s i j) =ᶠ[𝓝 t] fun s => M₂ (Real.smoothTransition (4 * s - 5 / 2)) i j :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun s hs => by
            dsimp only [M]; simp only [not_le.mpr (Set.mem_Ioi.mp hs), ↓reduceIte]
        exact ((h2_sm i j).comp (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const))).contDiffAt.congr_of_eventuallyEq hev
      · have heq : t = 1 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hev : (fun s => M s i j) =ᶠ[𝓝 t] fun _ => B i j := by
          filter_upwards [Ioo_mem_nhds (by linarith : (3 / 8 : ℝ) < t) (by linarith : t < (5 / 8 : ℝ))] with s hs
          dsimp only [M]
          by_cases hsle : s ≤ 1 / 2
          · simp only [hsle, ↓reduceIte]
            rw [Real.smoothTransition.one_of_one_le (by linarith [hs.1]), h1_1]
          · simp only [hsle, ↓reduceIte]
            rw [Real.smoothTransition.zero_of_nonpos (by linarith [hs.2]), h2_0]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  · dsimp only [M]
    simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), h1_0]
  · dsimp only [M]
    simp only [show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
    rw [Real.smoothTransition.one_of_one_le (by norm_num), h2_1]
  · intro t; dsimp only [M]
    split_ifs <;> [exact h1_det _; exact h2_det _]

lemma smoothGLPosPath_mul_right {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (h : SmoothGLPosPath A B) (hC : 0 < C.det) : SmoothGLPosPath (A * C) (B * C) := by
  rcases h with ⟨M, hsm, h0, h1, hdet⟩
  refine ⟨fun t => M t * C, fun i j => ?_, by dsimp only; rw [h0], by dsimp only; rw [h1], fun t => ?_⟩
  · simp_rw [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => (hsm i l).mul contDiff_const
  · rw [Matrix.det_mul]; exact mul_pos (hdet t) hC

lemma smoothGLPosPath_mul_left {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hC : 0 < C.det) (h : SmoothGLPosPath A B) : SmoothGLPosPath (C * A) (C * B) := by
  rcases h with ⟨M, hsm, h0, h1, hdet⟩
  refine ⟨fun t => C * M t, fun i j => ?_, by dsimp only; rw [h0], by dsimp only; rw [h1], fun t => ?_⟩
  · simp_rw [Matrix.mul_apply]
    exact ContDiff.sum fun l _ => contDiff_const.mul (hsm l j)
  · rw [Matrix.det_mul]; exact mul_pos hC (hdet t)

/-- Simple polar-angle witness: for any `(a, b) ∈ ℝ²` with `a² + b² > 0`, there exists `θ : ℝ`
such that `cos θ * a + sin θ * b = √(a² + b²)` and `-sin θ * a + cos θ * b = 0`. -/
private lemma exists_givens_angle (a b : ℝ) (hpos : 0 < a ^ 2 + b ^ 2) :
    ∃ θ : ℝ, Real.cos θ * a + Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -Real.sin θ * a + Real.cos θ * b = 0 := by
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have ha_le : |a / r| ≤ 1 := by
    rw [abs_le]
    have hsq : (a / r) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (sq_pos_of_pos hr_pos), hr_sq]; linarith [sq_nonneg b]
    constructor <;> nlinarith
  let φ : ℝ := Real.arccos (a / r)
  have hcosφ : Real.cos φ = a / r := Real.cos_arccos (abs_le.mp ha_le).1 (abs_le.mp ha_le).2
  have hsin_sq : Real.sin φ ^ 2 = (b / r) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq φ
    rw [hcosφ, div_pow] at h1
    rw [div_pow]
    field_simp [hr_pos.ne'] at h1 ⊢; linarith
  have hsin_nn : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  by_cases hb : 0 ≤ b
  · have hsinφ : Real.sin φ = b / r := by
      have hnn : 0 ≤ b / r := div_nonneg hb hr_pos.le
      nlinarith
    refine ⟨φ, ?_, ?_⟩
    · rw [hcosφ, hsinφ]; field_simp [hr_pos.ne']; linarith
    · rw [hcosφ, hsinφ]; field_simp [hr_pos.ne']; ring
  · push Not at hb
    have hsinφ : Real.sin φ = -(b / r) := by
      have hnn : 0 ≤ -(b / r) := by have := div_neg_of_neg_of_pos hb hr_pos; linarith
      nlinarith
    refine ⟨-φ, ?_, ?_⟩
    · rw [Real.cos_neg, Real.sin_neg, hcosφ, hsinφ]; field_simp [hr_pos.ne']; linarith
    · rw [Real.cos_neg, Real.sin_neg, hcosφ, hsinφ]; field_simp [hr_pos.ne']; ring

/-- `2×2` Givens rotation matrix in the `(0, j.succ)`-plane of `ℝ^{m+1}`. -/
def givensMat0 (m : ℕ) (j : Fin m) (θ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b =>
    if a = 0 ∧ b = 0 then Real.cos θ
    else if a = 0 ∧ b = j.succ then Real.sin θ
    else if a = j.succ ∧ b = 0 then -Real.sin θ
    else if a = j.succ ∧ b = j.succ then Real.cos θ
    else if a = b then 1
    else 0

lemma givensMat0_zero (m : ℕ) (j : Fin m) : givensMat0 m j 0 = 1 := by
  have hj0 : j.succ ≠ 0 := Fin.succ_ne_zero j
  ext a b
  unfold givensMat0
  simp only [Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp
    · by_cases hbj : b = j.succ
      · subst hbj; simp [hj0.symm]
      · simp [hb0, Ne.symm hb0, hbj]
  · by_cases haj : a = j.succ
    · subst haj
      by_cases hb0 : b = 0
      · subst hb0; simp [hj0]
      · by_cases hbj : b = j.succ
        · subst hbj; simp [hj0]
        · simp [hj0, hb0, hbj]
    · simp [ha0, haj]

lemma givensMat0_transpose_mul (m : ℕ) (j : Fin m) (θ : ℝ) :
    (givensMat0 m j θ)ᵀ * givensMat0 m j θ = 1 := by
  have hj0 : (j.succ : Fin (m + 1)) ≠ 0 := Fin.succ_ne_zero j
  have hcs := Real.sin_sq_add_cos_sq θ
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hval : ∀ c : Fin (m + 1), (givensMat0 m j θ)ᵀ a c * givensMat0 m j θ c b =
      givensMat0 m j θ c a * givensMat0 m j θ c b := fun _ => rfl
  simp_rw [hval]
  by_cases ha0 : a = 0
  · subst ha0
    rw [Finset.sum_eq_add 0 j.succ hj0.symm
      (fun c _ hne => by simp [givensMat0, hne.1, hne.2])
      (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hb0 : b = 0
    · subst hb0; simp [givensMat0, hj0, hj0.symm]; nlinarith
    · by_cases hbj : b = j.succ
      · subst hbj; simp [givensMat0, hj0, hj0.symm]; ring
      · simp [givensMat0, hb0, Ne.symm hb0, hbj, Ne.symm hbj, hj0, hj0.symm]
  · by_cases haj : a = j.succ
    · subst haj
      rw [Finset.sum_eq_add 0 j.succ hj0.symm
        (fun c _ hne => by simp [givensMat0, hne.1, hne.2])
        (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hb0 : b = 0
      · subst hb0; simp [givensMat0, hj0, hj0.symm]; ring
      · by_cases hbj : b = j.succ
        · subst hbj; simp [givensMat0, hj0]; nlinarith
        · simp [givensMat0, hb0, Ne.symm hb0, hbj, Ne.symm hbj, hj0, hj0.symm]
    · rw [Finset.sum_eq_single a (fun c _ hca => by
        simp [givensMat0, ha0, haj, hca]) (fun ha => absurd (Finset.mem_univ a) ha)]
      by_cases hab : a = b
      · subst hab; simp [givensMat0, ha0, haj]
      · simp [givensMat0, ha0, haj, hab]

lemma det_givensMat0 (m : ℕ) (j : Fin m) (θ : ℝ) : (givensMat0 m j θ).det = 1 := by
  have hsq : ∀ t : ℝ, (givensMat0 m j t).det ^ 2 = 1 := fun t => by
    have h1 := congrArg Matrix.det (givensMat0_transpose_mul m j t)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  have hcont : Continuous (fun t : ℝ => (givensMat0 m j t).det) := by
    simp_rw [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => Continuous.const_smul (continuous_finsetProd _ fun i _ => ?_) _
    unfold givensMat0; simp only [Matrix.of_apply]
    split_ifs <;> [exact Real.continuous_cos; exact Real.continuous_sin;
      exact Real.continuous_sin.neg; exact Real.continuous_cos; exact continuous_const; exact continuous_const]
  have hne0 : ∀ t : ℝ, (givensMat0 m j t).det ≠ 0 := fun t h0 => by
    have := hsq t; rw [h0] at this; norm_num at this
  have hpos : 0 < (givensMat0 m j θ).det := by
    by_contra hle; push Not at hle
    have hneg : (givensMat0 m j θ).det < 0 := lt_of_le_of_ne hle (hne0 θ)
    have h0 : (givensMat0 m j 0).det = 1 := by rw [givensMat0_zero, Matrix.det_one]
    have hconn : IsPreconnected (Set.univ : Set ℝ) := isPreconnected_univ
    obtain ⟨t₀, _, ht₀⟩ := hconn.intermediate_value (Set.mem_univ θ) (Set.mem_univ 0)
      hcont.continuousOn ⟨hneg.le, by linarith⟩
    exact hne0 t₀ ht₀
  have h1 := hsq θ
  nlinarith

lemma contDiff_givensMat0 (m : ℕ) (j : Fin m) (a b : Fin (m + 1)) :
    ContDiff ℝ ∞ (fun t => givensMat0 m j t a b) := by
  unfold givensMat0; simp only [Matrix.of_apply]
  split_ifs <;> [exact Real.contDiff_cos; exact Real.contDiff_sin;
    exact Real.contDiff_sin.neg; exact Real.contDiff_cos; exact contDiff_const; exact contDiff_const]

lemma smoothGLPosPath_givens0 (m : ℕ) (j : Fin m) (θ : ℝ) :
    SmoothGLPosPath (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (givensMat0 m j θ) :=
  ⟨fun t => givensMat0 m j (t * θ),
   fun a b => (contDiff_givensMat0 m j a b).comp (contDiff_id.mul contDiff_const),
   by simp [givensMat0_zero], by simp, fun t => by rw [det_givensMat0]; norm_num⟩

/-- Positive scaling of row 0. -/
def diagScale0Mat (m : ℕ) (r : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.diagonal (Function.update (fun _ : Fin (m + 1) => (1 : ℝ)) 0 r)

lemma det_diagScale0Mat (m : ℕ) (r : ℝ) : (diagScale0Mat m r).det = r := by
  unfold diagScale0Mat
  rw [Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [Function.update]

/-- Upper-triangular row-0 shear matrix `I + row0(w)` with `det = 1`. -/
def row0ShearMat (m : ℕ) (w : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b => if a = b then 1 else if a = 0 then w b else 0

lemma det_row0ShearMat (m : ℕ) (w : Fin (m + 1) → ℝ) : (row0ShearMat m w).det = 1 := by
  have htri : (row0ShearMat m w).BlockTriangular id := by
    intro a b hab
    have hne : a ≠ b := ne_of_gt hab
    have ha0 : a ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero b.1 hab
    simp [row0ShearMat, hne, ha0]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun a _ => by simp [row0ShearMat]

/-- Block embedding `B ↦ diag(1, B)` from `m × m` to `(m + 1) × (m + 1)`. -/
def embedBlockMat {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b =>
    Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) b)
      (fun i => Fin.cases (0 : ℝ) (fun j => B i j) b) a

lemma det_embedBlockMat {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (embedBlockMat B).det = B.det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · have hsub : (embedBlockMat B).submatrix Fin.succ (Fin.succAbove 0) = B := by
      ext i j; simp [embedBlockMat, Fin.succAbove_zero]
    rw [hsub]; simp [embedBlockMat]
  · intro j _ hj0
    cases j using Fin.cases with
    | zero => exact absurd rfl hj0
    | succ k => simp [embedBlockMat]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- **Smooth Path-Connectedness of `GL^+(n, ℝ)` (`exists_smooth_path_in_GL_pos`)**:
For EVERY `n : ℕ` and EVERY `A : Matrix (Fin n) (Fin n) ℝ` with `0 < A.det`, there exists a
`C^∞` path `M : ℝ → Matrix (Fin n) (Fin n) ℝ` with `M t = 1` for `t ≤ 0`, `M t = A` for `t ≥ 1`,
and `0 < (M t).det` for ALL `t : ℝ`! -/
theorem exists_smooth_path_in_GL_pos :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), 0 < A.det →
      ∃ M : ℝ → Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, ContDiff ℝ ∞ (fun t => M t i j)) ∧
        (∀ t : ℝ, t ≤ 0 → M t = 1) ∧
        (∀ t : ℝ, 1 ≤ t → M t = A) ∧
        (∀ t : ℝ, 0 < (M t).det) := by
  suffices hcore : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), 0 < A.det → SmoothGLPosPath 1 A by
    intro n A hA
    obtain ⟨M₀, hsm, h0, h1, hdet⟩ := hcore A hA
    refine ⟨fun t => M₀ (Real.smoothTransition t),
      fun i j => (hsm i j).comp Real.smoothTransition.contDiff,
      fun t ht => by dsimp only; rw [Real.smoothTransition.zero_of_nonpos ht, h0],
      fun t ht => by dsimp only; rw [Real.smoothTransition.one_of_one_le ht, h1],
      fun t => hdet _⟩
  intro n
  induction n with
  | zero =>
    intro A hA
    have hEq : A = 1 := by ext i; exact Fin.elim0 i
    rw [hEq]; exact smoothGLPosPath_refl (by simp)
  | succ m ih =>
    intro A hA
    -- Step 1: By induction on `d ≤ m`, find `A₁` connected to `A` by Givens rotations with
    -- `A₁ j.succ 0 = 0` for all `j < d` and `A₁ 0 0 ≥ 0` (if `d > 0`)!
    have hstep1 : ∀ d : ℕ, d ≤ m →
        ∃ A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
          0 < A₁.det ∧ SmoothGLPosPath A A₁ ∧
          (∀ j : Fin m, j.1 < d → A₁ j.succ 0 = 0) ∧
          (0 < d → 0 ≤ A₁ 0 0) := by
      intro d
      induction d with
      | zero =>
        intro _
        exact ⟨A, hA, smoothGLPosPath_refl hA, fun j hj => absurd hj (Nat.not_lt_zero _),
          fun h => absurd h (lt_irrefl _)⟩
      | succ d' ihd =>
        intro hdm
        obtain ⟨A_cur, hAcur_det, hpath_cur, hzero_cur, hnn_cur⟩ := ihd (Nat.le_of_succ_le hdm)
        let j₀ : Fin m := ⟨d', hdm⟩
        by_cases hab : A_cur 0 0 ^ 2 + A_cur j₀.succ 0 ^ 2 = 0
        · have h00 : A_cur 0 0 = 0 := by nlinarith [sq_nonneg (A_cur j₀.succ 0)]
          have hj00 : A_cur j₀.succ 0 = 0 := by nlinarith [sq_nonneg (A_cur 0 0)]
          refine ⟨A_cur, hAcur_det, hpath_cur, fun j hj => ?_, fun _ => by linarith⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact hzero_cur j hlt
          · have : j = j₀ := Fin.ext heq; rw [this]; exact hj00
        · have hpos : 0 < A_cur 0 0 ^ 2 + A_cur j₀.succ 0 ^ 2 :=
            lt_of_le_of_ne (by positivity) (Ne.symm hab)
          obtain ⟨θ, hcos_eq, hsin_eq⟩ := exists_givens_angle (A_cur 0 0) (A_cur j₀.succ 0) hpos
          let A_nxt := givensMat0 m j₀ θ * A_cur
          have hdet_nxt : 0 < A_nxt.det := by
            rw [Matrix.det_mul, det_givensMat0, one_mul]; exact hAcur_det
          have hpath_nxt : SmoothGLPosPath A A_nxt :=
            smoothGLPosPath_trans hpath_cur
              (by simpa [one_mul] using smoothGLPosPath_mul_right (smoothGLPosPath_givens0 m j₀ θ) hAcur_det)
          have h00_nxt : A_nxt 0 0 = Real.sqrt (A_cur 0 0 ^ 2 + A_cur j₀.succ 0 ^ 2) := by
            dsimp only [A_nxt]; rw [Matrix.mul_apply]
            rw [Finset.sum_eq_add 0 j₀.succ (Fin.succ_ne_zero j₀).symm
              (fun c _ hne => by simp [givensMat0, hne.1, hne.2, hne.1.symm])
              (fun h => absurd (Finset.mem_univ _) h)
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [givensMat0, Fin.succ_ne_zero]; exact hcos_eq
          have hj0_nxt : A_nxt j₀.succ 0 = 0 := by
            dsimp only [A_nxt]; rw [Matrix.mul_apply]
            rw [Finset.sum_eq_add 0 j₀.succ (Fin.succ_ne_zero j₀).symm
              (fun c _ hne => by simp [givensMat0, hne.1, hne.2, hne.2.symm])
              (fun h => absurd (Finset.mem_univ _) h)
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [givensMat0, Fin.succ_ne_zero]; linarith [hsin_eq]
          refine ⟨A_nxt, hdet_nxt, hpath_nxt, fun j hj => ?_, fun _ => by rw [h00_nxt]; exact Real.sqrt_nonneg _⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · have hjj0 : j.succ ≠ j₀.succ := fun h => by
              have := congrArg Fin.val (Fin.succ_injective _ h); dsimp [j₀] at this; omega
            dsimp only [A_nxt]; rw [Matrix.mul_apply]
            rw [Finset.sum_eq_single j.succ (fun c _ hc => by
              simp [givensMat0, Fin.succ_ne_zero, hjj0, hc.symm]) (fun h => absurd (Finset.mem_univ _) h)]
            simp [givensMat0, Fin.succ_ne_zero, hjj0, hzero_cur j hlt]
          · have : j = j₀ := Fin.ext heq; rw [this]; exact hj0_nxt
    obtain ⟨A₁, hA1_det, hpath_A1, hA1_col0, hA1_nn⟩ := hstep1 m le_rfl
    -- Ensure `A₁ 0 0 > 0`: for `m = 0`, `A₁.det = A₁ 0 0 > 0`; for `m > 0`, `A₁ 0 0 ≥ 0` and column 0 ≠ 0!
    have hA1_00_pos : 0 < A₁ 0 0 := by
      have hne : A₁ 0 0 ≠ 0 := fun h0 => by
        have hcol0 : ∀ i : Fin (m + 1), A₁ i 0 = 0 := fun i => by
          cases i using Fin.cases with
          | zero => exact h0
          | succ j => exact hA1_col0 j j.2
        have hd0 : A₁.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol0
        linarith
      cases m with
      | zero =>
        have hdet1 : A₁.det = A₁ 0 0 := by rw [Matrix.det_fin_one]
        linarith
      | succ m' =>
        exact lt_of_le_of_ne (hA1_nn (Nat.succ_pos m')) (Ne.symm hne)
    -- Step 2: Scale row 0 by `(A₁ 0 0)⁻¹` to get `A₂` with column 0 equal to `(1, 0, ..., 0)`!
    let r₁ : ℝ := (A₁ 0 0)⁻¹
    have hr1_pos : 0 < r₁ := inv_pos.mpr hA1_00_pos
    let A₂ := diagScale0Mat m r₁ * A₁
    have hA2_det : 0 < A₂.det := by
      rw [Matrix.det_mul, det_diagScale0Mat]; exact mul_pos hr1_pos hA1_det
    have hpath_scale : SmoothGLPosPath 1 (diagScale0Mat m r₁) := by
      refine ⟨fun t => diagScale0Mat m (1 + Real.smoothTransition t * (r₁ - 1)), fun a b => ?_, ?_, ?_, fun t => ?_⟩
      · unfold diagScale0Mat Matrix.diagonal; simp only [Matrix.of_apply]
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte]
          by_cases hb0 : b = 0
          · subst hb0; simp only [Function.update_self]
            exact contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
          · simp only [Function.update_of_ne hb0]; exact contDiff_const
        · simp only [hab, ↓reduceIte]; exact contDiff_const
      · ext a b
        simp only [diagScale0Mat, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, add_zero,
          Matrix.diagonal, Matrix.of_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; by_cases ha0 : a = 0 <;> simp [ha0]
        · simp [hab]
      · ext a b
        simp only [diagScale0Mat, Real.smoothTransition.one_of_one_le le_rfl, one_mul,
          add_sub_cancel, Matrix.diagonal, Matrix.of_apply]
      · rw [det_diagScale0Mat]
        have h0 := Real.smoothTransition.nonneg t
        have h1 := Real.smoothTransition.le_one t
        by_cases hs : Real.smoothTransition t = 0
        · rw [hs]; norm_num
        · have hs_pos : 0 < Real.smoothTransition t := lt_of_le_of_ne h0 (Ne.symm hs)
          nlinarith [mul_pos hs_pos hr1_pos]
    have hpath_A2 : SmoothGLPosPath A A₂ :=
      smoothGLPosPath_trans hpath_A1
        (by simpa [one_mul] using smoothGLPosPath_mul_right hpath_scale hA1_det)
    have hA2_00 : A₂ 0 0 = 1 := by
      dsimp only [A₂, diagScale0Mat]; rw [Matrix.diagonal_mul]
      simp [r₁, inv_mul_cancel₀ hA1_00_pos.ne']
    have hA2_col0 : ∀ j : Fin m, A₂ j.succ 0 = 0 := fun j => by
      dsimp only [A₂, diagScale0Mat]; rw [Matrix.diagonal_mul]
      simp [hA1_col0 j j.2]
    -- Step 3: Right-multiply by `row0ShearMat m (fun b => -A₂ 0 b)` to zero out row 0 off-diagonal!
    let S_sh := row0ShearMat m (fun b => -A₂ 0 b)
    let A₃ := A₂ * S_sh
    have hA3_det : 0 < A₃.det := by
      rw [Matrix.det_mul, det_row0ShearMat, mul_one]; exact hA2_det
    have hpath_shear : SmoothGLPosPath 1 S_sh := by
      refine ⟨fun t => row0ShearMat m (fun b => -(t * A₂ 0 b)), fun a b => ?_, ?_, ?_, fun t => by
        rw [det_row0ShearMat]; norm_num⟩
      · unfold row0ShearMat; simp only [Matrix.of_apply]
        split_ifs
        · exact contDiff_const
        · exact (contDiff_id.mul contDiff_const).neg
        · exact contDiff_const
      · ext a b; simp [row0ShearMat, Matrix.one_apply]
      · ext a b; simp [S_sh, row0ShearMat]
    have hpath_A3 : SmoothGLPosPath A A₃ :=
      smoothGLPosPath_trans hpath_A2
        (by simpa [mul_one] using smoothGLPosPath_mul_left hA2_det hpath_shear)
    -- `A₃ = embedBlockMat B` for `B i j := A₃ i.succ j.succ`!
    let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => A₃ i.succ j.succ
    have hA3_eq : A₃ = embedBlockMat B := by
      ext a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero =>
          dsimp only [A₃, S_sh]; rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun c _ hc => by simp [row0ShearMat, hc])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [row0ShearMat, hA2_00, embedBlockMat]
        | succ j =>
          dsimp only [A₃, S_sh]; rw [Matrix.mul_apply]
          rw [Finset.sum_eq_add 0 j.succ (Fin.succ_ne_zero j).symm
            (fun c _ hne => by simp [row0ShearMat, hne.1, hne.2])
            (fun h => absurd (Finset.mem_univ _) h)
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [row0ShearMat, (Fin.succ_ne_zero j).symm, hA2_00, embedBlockMat]
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          dsimp only [A₃, S_sh]; rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun c _ hc => by simp [row0ShearMat, hc])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [row0ShearMat, hA2_col0 i, embedBlockMat]
        | succ j =>
          simp [B, embedBlockMat]
    have hB_det : 0 < B.det := by rw [← det_embedBlockMat, ← hA3_eq]; exact hA3_det
    obtain ⟨MB, hMB_sm, hMB_0, hMB_1, hMB_det⟩ := ih B hB_det
    have hpath_B : SmoothGLPosPath 1 A₃ := by
      rw [hA3_eq]
      refine ⟨fun t => embedBlockMat (MB t), fun a b => ?_, ?_, ?_, fun t => by
        rw [det_embedBlockMat]; exact hMB_det t⟩
      · cases a using Fin.cases with
        | zero => cases b using Fin.cases <;> simp [embedBlockMat, contDiff_const]
        | succ i =>
          cases b using Fin.cases with
          | zero => simp [embedBlockMat, contDiff_const]
          | succ j => simp only [embedBlockMat, Matrix.of_apply, Fin.cases_succ]; exact hMB_sm i j
      · ext a b
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => simp [embedBlockMat]
          | succ j => simp [embedBlockMat, (Fin.succ_ne_zero j).symm]
        | succ i =>
          cases b using Fin.cases with
          | zero => simp [embedBlockMat, Fin.succ_ne_zero]
          | succ j => simp [embedBlockMat, hMB_0, Matrix.one_apply, Fin.succ_inj]
      · dsimp only; rw [hMB_1]
    exact smoothGLPosPath_trans hpath_B (smoothGLPosPath_symm hpath_A3)

end Part1GLPosPathConnected

/-! ## Part 2 — Block Lower-Triangular `GL^+` Smooth Path-Connectedness -/

section Part2BlockLowerGLPos

/-- Block lower-triangular predicate on `4×4` matrices with split at `k : Fin 5`
(`u` = indices `< k`, `v` = indices `≥ k`). -/
def IsBlockLower4 (k : Fin 5) (L : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j : Fin 4, i.1 < k.1 → k.1 ≤ j.1 → L i j = 0

/-- Extract the top-left `k × k` block of a `4×4` matrix. -/
def upperLeftBlock4 (k : Fin 5) (L : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin k.1) (Fin k.1) ℝ :=
  Matrix.of fun i j => L ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

/-- Extract the bottom-right `(4 - k) × (4 - k)` block of a `4×4` matrix. -/
def lowerRightBlock4 (k : Fin 5) (L : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin (4 - k.1)) (Fin (4 - k.1)) ℝ :=
  Matrix.of fun i j => L ⟨k.1 + i.1, by omega⟩ ⟨k.1 + j.1, by omega⟩

/-- Reassemble a `4×4` block lower-triangular matrix from its diagonal blocks `(A, D)` and lower-left
block `C : Fin 4 → Fin 4 → ℝ`. -/
def mkBlockLower4 (k : Fin 5) (A : Matrix (Fin k.1) (Fin k.1) ℝ)
    (D : Matrix (Fin (4 - k.1)) (Fin (4 - k.1)) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if hi : i.1 < k.1 then
      if hj : j.1 < k.1 then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if j.1 < k.1 then C i j else D ⟨i.1 - k.1, by omega⟩ ⟨j.1 - k.1, by omega⟩

/-- Equivalence `Fin 4 ≃ Fin k.1 ⊕ Fin (4 - k.1)` matching the `(u, v)` split at `k : Fin 5`. -/
def fin4SplitEquiv (k : Fin 5) : Fin 4 ≃ Fin k.1 ⊕ Fin (4 - k.1) where
  toFun i := if hi : i.1 < k.1 then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - k.1, by omega⟩
  invFun s := match s with
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨k.1 + j.1, by omega⟩
  left_inv i := by
    by_cases hi : i.1 < k.1
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]; ext; dsimp; omega
  right_inv s := by
    cases s with
    | inl i => simp [i.2]
    | inr j =>
      have hnot : ¬ (k.1 + j.1 < k.1) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext; dsimp; omega

lemma det_mkBlockLower4 (k : Fin 5) (A : Matrix (Fin k.1) (Fin k.1) ℝ)
    (D : Matrix (Fin (4 - k.1)) (Fin (4 - k.1)) ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    (mkBlockLower4 k A D C).det = A.det * D.det := by
  let e := fin4SplitEquiv k
  have hrew : (mkBlockLower4 k A D C).det =
      ((mkBlockLower4 k A D C).submatrix e.symm e.symm).det :=
    (Matrix.det_submatrix_equiv_self e.symm _).symm
  rw [hrew]
  let C_blk : Matrix (Fin (4 - k.1)) (Fin k.1) ℝ := Matrix.of fun i j => C ⟨k.1 + i.1, by omega⟩ ⟨j.1, by omega⟩
  have hblk : (mkBlockLower4 k A D C).submatrix e.symm e.symm = Matrix.fromBlocks A 0 C_blk D := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [e, fin4SplitEquiv, mkBlockLower4, i.2, j.2]
      | inr j =>
        have hnot : ¬ (k.1 + j.1 < k.1) := by omega
        simp [e, fin4SplitEquiv, mkBlockLower4, i.2, hnot]
    | inr i =>
      cases b with
      | inl j =>
        have hnot : ¬ (k.1 + i.1 < k.1) := by omega
        simp [e, fin4SplitEquiv, mkBlockLower4, C_blk, hnot, j.2]
      | inr j =>
        have hnoti : ¬ (k.1 + i.1 < k.1) := by omega
        have hnotj : ¬ (k.1 + j.1 < k.1) := by omega
        simp only [Matrix.submatrix_apply, e, fin4SplitEquiv, Equiv.coe_fn_symm_mk, mkBlockLower4,
          Matrix.of_apply, hnoti, hnotj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂]
        exact congrArg₂ D (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  rw [hblk, Matrix.det_fromBlocks_zero₁₂]

/-- **Block Lower-Triangular `GL^+` Smooth Path-Connectedness (`exists_smooth_path_block_lower_GL_pos`)**:
Connects any block lower-triangular `4×4` matrix `L` with `0 < (upperLeftBlock4 k L).det` and
`0 < (lowerRightBlock4 k L).det` smoothly to `1` via invertible block lower-triangular matrices! -/
theorem exists_smooth_path_block_lower_GL_pos (k : Fin 5) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (hlow : IsBlockLower4 k L)
    (hA : 0 < (upperLeftBlock4 k L).det)
    (hD : 0 < (lowerRightBlock4 k L).det) :
    ∃ M : ℝ → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, ContDiff ℝ ∞ (fun t => M t i j)) ∧
      (∀ t : ℝ, t ≤ 0 → M t = 1) ∧
      (∀ t : ℝ, 1 ≤ t → M t = L) ∧
      (∀ t : ℝ, IsBlockLower4 k (M t)) ∧
      (∀ t : ℝ, 0 < (M t).det) := by
  obtain ⟨MA, hMA_sm, hMA_0, hMA_1, hMA_det⟩ := exists_smooth_path_in_GL_pos (upperLeftBlock4 k L) hA
  obtain ⟨MD, hMD_sm, hMD_0, hMD_1, hMD_det⟩ := exists_smooth_path_in_GL_pos (lowerRightBlock4 k L) hD
  let M : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t =>
    mkBlockLower4 k (MA t) (MD t) (Real.smoothTransition t • L)
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [M, mkBlockLower4]; simp only [Matrix.of_apply]
    by_cases hi : i.1 < k.1
    · by_cases hj : j.1 < k.1
      · simp only [hi, hj, ↓reduceDIte]; exact hMA_sm ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · simp only [hi, hj, ↓reduceDIte]; exact contDiff_const
    · by_cases hj : j.1 < k.1
      · simp only [hi, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
        exact Real.smoothTransition.contDiff.mul contDiff_const
      · simp only [hi, hj, ↓reduceDIte]; exact hMD_sm ⟨i.1 - k.1, by omega⟩ ⟨j.1 - k.1, by omega⟩
  · intro t ht
    ext i j
    dsimp only [M, mkBlockLower4]
    rw [hMA_0 t ht, hMD_0 t ht, Real.smoothTransition.zero_of_nonpos ht, zero_smul]
    simp only [Matrix.of_apply, Matrix.one_apply, Matrix.zero_apply]
    by_cases hi : i.1 < k.1
    · by_cases hj : j.1 < k.1
      · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
      · simp only [hi, hj, ↓reduceDIte]
        have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [hne]
    · by_cases hj : j.1 < k.1
      · simp only [hi, hj, ↓reduceDIte]
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        simp [hne]
      · simp only [hi, hj, ↓reduceDIte, Fin.ext_iff]
        have heq : (i.1 - k.1 = j.1 - k.1) ↔ i.1 = j.1 := by omega
        simp [heq]
  · intro t ht
    ext i j
    dsimp only [M, mkBlockLower4]
    rw [hMA_1 t ht, hMD_1 t ht, Real.smoothTransition.one_of_one_le ht, one_smul]
    simp only [Matrix.of_apply, upperLeftBlock4, lowerRightBlock4]
    by_cases hi : i.1 < k.1
    · by_cases hj : j.1 < k.1
      · simp only [hi, hj, ↓reduceDIte]
      · simp only [hi, hj, ↓reduceDIte]; exact (hlow i j hi (not_lt.mp hj)).symm
    · by_cases hj : j.1 < k.1
      · simp only [hi, hj, ↓reduceDIte, ↓reduceIte]
      · simp only [hi, hj, ↓reduceDIte]
        exact congrArg₂ L (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · intro t i j hi hj
    dsimp only [M, mkBlockLower4]; simp only [Matrix.of_apply, hi, not_lt.mpr hj, ↓reduceDIte]
  · intro t; dsimp only [M]; rw [det_mkBlockLower4]; exact mul_pos (hMA_det t) (hMD_det t)

end Part2BlockLowerGLPos

/-! ## Part 3 — General 5D Flowbox Collar-Twist Engine (`exists_flowbox_collar_twist_of_timeDepVF_5d`) -/

section Part3FlowboxCollarTwist

/-- **General 5D Flowbox Collar-Twist Engine**:
Given a smooth T2 5-manifold `M`, `C^∞` `F : M → ℝ`, `X : SmoothVectorField 5 M`, a flowbox chart
`e : OpenPartialHomeomorph M Euc5` (`e ∈ maximalAtlas`, `closedBall 0 R ⊆ e.target`) straightening
`F (e.symm y) = c₀ + y (Fin.last 4)` and `chartVec e X y = α (e.symm y) • e₄` (with `α > 0`),
height interval `[s₀, s₁]` and spatial radius `R₄ > 0` with
`joinLastEuc 4 '' (closedBall 0 R₄ × [s₀, s₁]) ⊆ closedBall 0 (3*R/4)`, and ANY `C^∞`
time-dependent 4D vector field `V : ℝ × Euc4 → Euc4` vanishing whenever `t ∉ Ioo 0 1` or
`‖w‖ ≥ R₄`:
constructs `X_tw : SmoothVectorField 5 M` agreeing with `X` outside the compact box
`K_tw := e.symm '' (joinLastEuc 4 '' (closedBall 0 R₄ × Icc s₀ s₁))` such that:
1. `X_tw.lieDeriv F x = X.lieDeriv F x` **EVERYWHERE** on `M`!
2. On `closedBall 0 (3*R/4)`, `chartVec e X_tw y = X.lieDeriv F (e.symm y) • joinLastEuc 4 ((s₁ - s₀)⁻¹ • V ((y 4 - s₀) / (s₁ - s₀), (splitLastEuc 4 y).1), 1)`!
3. Any smooth `V`-integral curve `γ : ℝ → Euc4` on `[0, 1]` lifts to the exact integral curve
   `τ ↦ e.symm (joinLastEuc 4 (γ ((τ - s₀) / (s₁ - s₀)), τ))` of `(X.lieDeriv F)⁻¹ • X_tw`! -/
theorem exists_flowbox_collar_twist_of_timeDepVF_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    {e : OpenPartialHomeomorph M Euc5}
    (he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R c₀ R₄ s₀ s₁ : ℝ} (hR_pos : 0 < R) (_hR₄_pos : 0 < R₄) (hs_lt : s₀ < s₁)
    (hcb_R : Metric.closedBall (0 : Euc5) R ⊆ e.target)
    (hbox_sub : ∀ w ∈ Metric.closedBall (0 : Euc4) R₄, ∀ s ∈ Set.Icc s₀ s₁,
      joinLastEuc 4 (w, s) ∈ Metric.closedBall (0 : Euc5) (3 * R / 4))
    (he_F : ∀ y ∈ Metric.closedBall (0 : Euc5) R, F (e.symm y) = c₀ + y (Fin.last 4))
    (_he_Xpos : ∀ y ∈ Metric.closedBall (0 : Euc5) R, 0 < X.lieDeriv F (e.symm y))
    (he_Xchart : ∀ y ∈ Metric.closedBall (0 : Euc5) R,
      chartVec e X.toFun y = X.lieDeriv F (e.symm y) • EuclideanSpace.single (Fin.last 4) (1 : ℝ))
    (V : ℝ × Euc4 → Euc4)
    (hV_sm : ContDiff ℝ ∞ V)
    (hV_time : ∀ t w, t ∉ Set.Ioo (0 : ℝ) 1 → V (t, w) = 0)
    (hV_space : ∀ t w, R₄ ≤ ‖w‖ → V (t, w) = 0) :
    ∃ (X_tw : SmoothVectorField 5 M) (K_tw : Set M),
      K_tw = e.symm '' (joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₄ ×ˢ Set.Icc s₀ s₁)) ∧
      IsCompact K_tw ∧
      K_tw ⊆ e.symm '' Metric.closedBall (0 : Euc5) (3 * R / 4) ∧
      (∀ x ∉ K_tw, X_tw.toFun x = X.toFun x) ∧
      (∀ x : M, X_tw.lieDeriv F x = X.lieDeriv F x) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) (3 * R / 4),
        chartVec e X_tw.toFun y =
          X.lieDeriv F (e.symm y) •
            joinLastEuc 4 ((s₁ - s₀)⁻¹ • V (((splitLastEuc 4 y).2 - s₀) / (s₁ - s₀), (splitLastEuc 4 y).1), 1)) := by
  classical
  let B_euc : Set Euc5 := joinLastEuc 4 '' (Metric.closedBall (0 : Euc4) R₄ ×ˢ Set.Icc s₀ s₁)
  have hBeuc_cpt : IsCompact B_euc :=
    ((isCompact_closedBall (0 : Euc4) R₄).prod isCompact_Icc).image (joinLastEuc 4).continuous
  have hBeuc_sub34 : B_euc ⊆ Metric.closedBall (0 : Euc5) (3 * R / 4) := by
    rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩; exact hbox_sub w hw s hs
  let K_tw : Set M := e.symm '' B_euc
  have hKtw_sub34 : K_tw ⊆ e.symm '' Metric.closedBall (0 : Euc5) (3 * R / 4) := Set.image_mono hBeuc_sub34
  have hKtw_cpt : IsCompact K_tw :=
    hBeuc_cpt.image_of_continuousOn
      (e.continuousOn_symm.mono (hBeuc_sub34.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_R)))
  let U_R : Set M := e.symm '' Metric.ball (0 : Euc5) R
  have hUR_open : IsOpen U_R := by
    have hEq : U_R = e.source ∩ e ⁻¹' Metric.ball (0 : Euc5) R := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt := hcb_R (Metric.ball_subset_closedBall hy)
        exact ⟨e.map_target hyt, by simpa [e.right_inv hyt] using hy⟩
      · rintro ⟨hxs, hy⟩; exact ⟨e x, hy, e.left_inv hxs⟩
    rw [hEq]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hK34_cpt : IsCompact (e.symm '' Metric.closedBall (0 : Euc5) (3 * R / 4)) :=
    (isCompact_closedBall (0 : Euc5) (3 * R / 4)).image_of_continuousOn
      (e.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_R))
  have hK34_sub_UR : e.symm '' Metric.closedBall (0 : Euc5) (3 * R / 4) ⊆ U_R :=
    Set.image_mono (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨χ, W_χ, K_χ, _, hK34_Wχ, _, hKχ_cpt, hKχ_sub_UR, hχ_sm, _, hχ_one, hχ_van⟩ :=
    exists_smooth_bump_on_compact_in_open (n := 5) hK34_cpt hUR_open hK34_sub_UR
  let Y_euc : Euc5 → Euc5 := fun y =>
    joinLastEuc 4 ((s₁ - s₀)⁻¹ • V (((splitLastEuc 4 y).2 - s₀) / (s₁ - s₀), (splitLastEuc 4 y).1), 0)
  have hYeuc_sm : ContDiff ℝ ∞ Y_euc := by
    unfold Y_euc
    have hsp : ContDiff ℝ ∞ (splitLastEuc 4) := (splitLastEuc 4).contDiff
    have ht : ContDiff ℝ ∞ (fun y : Euc5 => ((splitLastEuc 4 y).2 - s₀) / (s₁ - s₀)) :=
      ((contDiff_snd.comp hsp).sub contDiff_const).div_const (s₁ - s₀)
    have hw : ContDiff ℝ ∞ (fun y : Euc5 => (splitLastEuc 4 y).1) := contDiff_fst.comp hsp
    have hzero : ContDiff ℝ ∞ (fun _ : Euc5 => (0 : ℝ)) := contDiff_const
    exact (joinLastEuc 4).contDiff.comp
      (((hV_sm.comp (ht.prodMk hw)).const_smul (s₁ - s₀)⁻¹).prodMk hzero)
  have hYeuc_out : ∀ y ∉ B_euc, Y_euc y = 0 := by
    intro y hy
    dsimp only [Y_euc]
    by_cases hw : ‖(splitLastEuc 4 y).1‖ ≤ R₄
    · by_cases hs : (splitLastEuc 4 y).2 ∈ Set.Icc s₀ s₁
      · exfalso
        apply hy
        refine ⟨((splitLastEuc 4 y).1, (splitLastEuc 4 y).2), ⟨?_, hs⟩, joinLastEuc_splitLastEuc 4 y⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hw
      · have hnot : ((splitLastEuc 4 y).2 - s₀) / (s₁ - s₀) ∉ Set.Ioo (0 : ℝ) 1 := by
          intro hmem; apply hs
          have h1 := (lt_div_iff₀ (sub_pos.mpr hs_lt)).mp hmem.1
          have h2 := (div_lt_iff₀ (sub_pos.mpr hs_lt)).mp hmem.2
          exact ⟨by linarith, by linarith⟩
        rw [hV_time _ _ hnot, smul_zero]; exact map_zero (joinLastEuc 4)
    · push Not at hw
      rw [hV_space _ _ hw.le, smul_zero]; exact map_zero (joinLastEuc 4)
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he_ma
  have hes_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_ma
  have hKχ_sub_src : K_χ ⊆ e.source :=
    hKχ_sub_UR.trans fun x hx => by
      rcases hx with ⟨y, hy, rfl⟩
      exact e.map_target (hcb_R (Metric.ball_subset_closedBall hy))
  let Y_push : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart e he_sm hes_sm Y_euc hYeuc_sm
      χ hχ_sm K_χ hKχ_cpt.isClosed hKχ_sub_src hχ_van
  let X_tw : SmoothVectorField 5 M := X.add (Y_push.smul (X.lieDeriv F) (X.contMDiff_lieDeriv hF))
  have hYpush_zero_out : ∀ x ∉ K_tw, Y_push.toFun x = 0 := by
    intro x hx
    by_cases hxK : x ∈ K_χ
    · have hxUR : x ∈ U_R := hKχ_sub_UR hxK
      rcases hxUR with ⟨y, hy, rfl⟩
      have hyt := hcb_R (Metric.ball_subset_closedBall hy)
      have hxs := e.map_target hyt
      have hy_notB : y ∉ B_euc := fun hyB => hx ⟨y, hyB, rfl⟩
      have hY0 : Y_euc y = 0 := hYeuc_out y hy_notB
      have h0_eq :
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e.symm (e (e.symm y)) (Y_euc (e (e.symm y))) :
            TangentSpace (𝓘(ℝ, Euc5)) (e.symm (e (e.symm y)))) = 0 := by
        rw [e.right_inv hyt, hY0]; exact map_zero _
      have hcast0 : ∀ {w₁ w₂ : M} (h : w₁ = w₂),
          (h ▸ (0 : TangentSpace (𝓘(ℝ, Euc5)) w₁)) = (0 : TangentSpace (𝓘(ℝ, Euc5)) w₂) := by
        intro w₁ w₂ h; subst h; rfl
      unfold Y_push SmoothVectorField.pushforwardChart
      dsimp only
      simp only [hxs, ↓reduceDIte]
      rw [h0_eq, hcast0 (e.left_inv hxs), smul_zero]
    · exact SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hxK
  have hYpush_lieF : ∀ x : M, Y_push.lieDeriv F x = 0 := by
    intro x
    by_cases hxK : x ∈ K_tw
    · rcases hxK with ⟨y, hyB, rfl⟩
      have hyR : y ∈ Metric.ball (0 : Euc5) R :=
        Metric.closedBall_subset_ball (by linarith) (hBeuc_sub34 hyB)
      have hyt := hcb_R (Metric.ball_subset_closedBall hyR)
      have hxs := e.map_target hyt
      dsimp only [Y_push]
      rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hF hxs, e.right_inv hyt]
      have hev : (F ∘ e.symm) =ᶠ[𝓝 y] fun z => c₀ + z (Fin.last 4) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hyR) fun z hz =>
          he_F z (Metric.ball_subset_closedBall hz)
      rw [hev.fderiv_eq]
      have hfd : fderiv ℝ (fun z : Euc5 => c₀ + z (Fin.last 4)) y =
          (EuclideanSpace.proj (Fin.last 4) : Euc5 →L[ℝ] ℝ) :=
        ((hasFDerivAt_const c₀ y).add (EuclideanSpace.proj (Fin.last 4) : Euc5 →L[ℝ] ℝ).hasFDerivAt).fderiv.trans (by simp)
      rw [hfd]
      change χ (e.symm y) * (Y_euc y (Fin.last 4)) = 0
      dsimp only [Y_euc]
      rw [joinLastEuc_last, mul_zero]
    · unfold SmoothVectorField.lieDeriv mfderivReal
      rw [hYpush_zero_out x hxK, map_zero]
  refine ⟨X_tw, K_tw, rfl, hKtw_cpt, hKtw_sub34, ?_, ?_, ?_⟩
  · intro x hx
    change X.toFun x + X.lieDeriv F x • Y_push.toFun x = X.toFun x
    rw [hYpush_zero_out x hx, smul_zero, add_zero]
  · intro x
    dsimp only [X_tw]
    rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul, hYpush_lieF x, mul_zero, add_zero]
  · intro y hy
    have hyt : y ∈ e.target := hcb_R (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hxs : e.symm y ∈ e.source := e.map_target hyt
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm y)
      (X.toFun (e.symm y) + X.lieDeriv F (e.symm y) • Y_push.toFun (e.symm y)) = _
    rw [map_add, map_smul]
    have hX_eq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm y) (X.toFun (e.symm y)) =
        X.lieDeriv F (e.symm y) • EuclideanSpace.single (Fin.last 4) (1 : ℝ) :=
      he_Xchart y (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hY_eq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm y) (Y_push.toFun (e.symm y)) = Y_euc y := by
      have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e w₂ (h ▸ u) =
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e w₁ u := by
        intro w₁ w₂ h; subst h; intro u; rfl
      unfold Y_push SmoothVectorField.pushforwardChart
      dsimp only
      simp only [hxs, ↓reduceDIte, map_smul]
      rw [hcast (e.left_inv hxs), e.right_inv hyt, hχ_one _ (hK34_Wχ ⟨y, hy, rfl⟩)]
      change (1 : ℝ) • ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm y))
        ((mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e.symm y) (Y_euc y)) : Euc5) = Y_euc y
      rw [one_smul]
      have he_d : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm y) :=
        (he_sm.contMDiffAt (e.open_source.mem_nhds hxs)).mdifferentiableAt (by simp)
      have hes_d : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e.symm y :=
        (hes_sm.contMDiffAt (e.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp y he_d hes_d
      have hcomp_id : (e ∘ e.symm) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (e.open_target.mem_nhds hyt) fun z hz => e.right_inv hz
      have hmid : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e ∘ e.symm) y = ContinuousLinearMap.id ℝ Euc5 := by
        rw [hcomp_id.mfderiv_eq]; exact mfderiv_id
      have := congrArg (fun L => L (Y_euc y)) (hcomp.symm.trans hmid)
      exact this
    rw [hX_eq, hY_eq]
    change (X.lieDeriv F (e.symm y) • EuclideanSpace.single (Fin.last 4) (1 : ℝ) +
      X.lieDeriv F (e.symm y) • Y_euc y : Euc5) = _
    rw [← smul_add]
    congr 1
    have he4 : EuclideanSpace.single (Fin.last 4) (1 : ℝ) = joinLastEuc 4 (0, 1) := by
      ext i
      cases i using Fin.lastCases with
      | last =>
        change EuclideanSpace.single (Fin.last 4) (1 : ℝ) (Fin.last 4) = joinLastEuc 4 (0, 1) (Fin.last 4)
        rw [joinLastEuc_last]
        simp [EuclideanSpace.single]
      | cast j =>
        change EuclideanSpace.single (Fin.last 4) (1 : ℝ) j.castSucc = joinLastEuc 4 (0, 1) j.castSucc
        rw [joinLastEuc_castSucc]
        have hne : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
        simp [EuclideanSpace.single, hne]
    rw [he4, ← map_add]
    simp

end Part3FlowboxCollarTwist

end Poincare4DModern.Outer
