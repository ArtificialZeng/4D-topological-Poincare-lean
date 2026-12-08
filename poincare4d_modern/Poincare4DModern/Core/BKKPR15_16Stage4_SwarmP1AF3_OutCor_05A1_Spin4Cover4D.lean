import Poincare4DModern.Core.TwoScaleProp16Interface4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05A1`: Elementary `Spin(4) = S³ × S³ → SO(4)` Double Cover & Spin-Parity
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A1_Spin4Cover4D`)

Self-contained elementary formalization of the double cover `Spin(4) = S³ × S³ → SO(4)` on
`Matrix (Fin 4) (Fin 4) ℝ`, with zero Mathlib Lie-group dependencies:
1. Quaternion algebra on `Euc4` (`outCorQuatMul`, `outCorQuatConj`) and the group homomorphism
   `outCorSpin4Mat : OutCorSpin4 → Matrix (Fin 4) (Fin 4) ℝ` into `SO(4)`.
2. Exact 2-to-1 fiber (`outCorSpin4Mat_eq_iff`: `p = q ∨ p = -q`) and global surjectivity onto
   `SO(4)` (`outCorSpin4Mat_surj_SO4`).
3. Explicit 4-term algebraic local inverse (`outCorSpin4AL`, `outCorSpin4AR`, `outCorSpin4LocalInv`)
   on `{A | ∀ i, ‖col A i - eᵢ‖ < 1/4}`, unique continuous path lifting on connected domains, and
   free-homotopy invariance of the spin-parity sign `OutCorSpinLoopEven` on loops in `SO(4)`.
4. Continuous 4D Gram-Schmidt retraction `outCorGramSchmidt4 : GL⁺(4, ℝ) → SO(4)`, showing that
   every loop extending continuously to `ClosedD2 → GL(4, ℝ)` is spin-even (`outCor_gl4_disk_spinEven`),
   whereas any degree-1 normal-plane rotation `t ↦ diag(I₂, R(s(t)))` (`s(0) = 0, s(1) = 2π`) is
   spin-odd (`outCor_spin4_diagNormalRot_not_even`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Classical BigOperators

/-! ## Section 1: Quaternion Algebra on `Euc4` & `Spin(4) → SO(4)` -/

/-- Standard basis vector `eᵢ` in `Euc4`. -/
def outCorE4 (i : Fin 4) : Euc4 :=
  WithLp.toLp 2 (fun j : Fin 4 => if j = i then (1 : ℝ) else 0)

/-- Quaternion multiplication on `Euc4` (`1 = e₀, i = e₁, j = e₂, k = e₃`). -/
def outCorQuatMul (a b : Euc4) : Euc4 :=
  WithLp.toLp 2 ![
    a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

/-- Quaternion conjugation on `Euc4`. -/
def outCorQuatConj (a : Euc4) : Euc4 :=
  WithLp.toLp 2 ![a 0, -a 1, -a 2, -a 3]

lemma outCorEuc4_norm_sq (a : Euc4) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs]

lemma outCorE4_norm (i : Fin 4) : ‖outCorE4 i‖ = 1 := by
  have h : ‖outCorE4 i‖ ^ 2 = 1 := by
    rw [outCorEuc4_norm_sq]
    fin_cases i <;> norm_num [outCorE4]
  nlinarith [norm_nonneg (outCorE4 i)]

lemma outCorQuatMul_assoc (a b c : Euc4) :
    outCorQuatMul (outCorQuatMul a b) c = outCorQuatMul a (outCorQuatMul b c) := by
  ext i; fin_cases i <;> simp [outCorQuatMul] <;> ring

lemma outCorQuatMul_one_left (a : Euc4) : outCorQuatMul (outCorE4 0) a = a := by
  ext i; fin_cases i <;> simp [outCorQuatMul, outCorE4]

lemma outCorQuatMul_one_right (a : Euc4) : outCorQuatMul a (outCorE4 0) = a := by
  ext i; fin_cases i <;> simp [outCorQuatMul, outCorE4]

lemma outCorQuatConj_conj (a : Euc4) : outCorQuatConj (outCorQuatConj a) = a := by
  ext i; fin_cases i <;> simp [outCorQuatConj]

lemma outCorQuatConj_mul (a b : Euc4) :
    outCorQuatConj (outCorQuatMul a b) = outCorQuatMul (outCorQuatConj b) (outCorQuatConj a) := by
  ext i; fin_cases i <;> simp [outCorQuatMul, outCorQuatConj] <;> ring

lemma outCorQuatMul_conj_self (a : Euc4) :
    outCorQuatMul a (outCorQuatConj a) = (‖a‖ ^ 2) • outCorE4 0 := by
  ext i; rw [outCorEuc4_norm_sq]; fin_cases i <;> simp [outCorQuatMul, outCorQuatConj, outCorE4] <;> ring

lemma outCorQuatConj_mul_self (a : Euc4) :
    outCorQuatMul (outCorQuatConj a) a = (‖a‖ ^ 2) • outCorE4 0 := by
  ext i; rw [outCorEuc4_norm_sq]; fin_cases i <;> simp [outCorQuatMul, outCorQuatConj, outCorE4] <;> ring

lemma norm_outCorQuatMul (a b : Euc4) : ‖outCorQuatMul a b‖ = ‖a‖ * ‖b‖ := by
  have hsq : ‖outCorQuatMul a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, outCorEuc4_norm_sq, outCorEuc4_norm_sq, outCorEuc4_norm_sq]
    simp [outCorQuatMul]; ring
  nlinarith [norm_nonneg (outCorQuatMul a b), mul_nonneg (norm_nonneg a) (norm_nonneg b)]

lemma norm_outCorQuatConj (a : Euc4) : ‖outCorQuatConj a‖ = ‖a‖ := by
  have hsq : ‖outCorQuatConj a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [outCorEuc4_norm_sq, outCorEuc4_norm_sq]; simp [outCorQuatConj]
  nlinarith [norm_nonneg (outCorQuatConj a), norm_nonneg a]

lemma outCorQuatMul_smul_left (c : ℝ) (a b : Euc4) :
    outCorQuatMul (c • a) b = c • outCorQuatMul a b := by
  ext i; fin_cases i <;> simp [outCorQuatMul] <;> ring

lemma outCorQuatMul_smul_right (c : ℝ) (a b : Euc4) :
    outCorQuatMul a (c • b) = c • outCorQuatMul a b := by
  ext i; fin_cases i <;> simp [outCorQuatMul] <;> ring

lemma outCorQuatMul_neg_left (a b : Euc4) :
    outCorQuatMul (-a) b = -outCorQuatMul a b := by
  ext i; fin_cases i <;> simp [outCorQuatMul] <;> ring

lemma outCorQuatMul_neg_right (a b : Euc4) :
    outCorQuatMul a (-b) = -outCorQuatMul a b := by
  ext i; fin_cases i <;> simp [outCorQuatMul] <;> ring

lemma outCorQuatConj_smul (c : ℝ) (a : Euc4) :
    outCorQuatConj (c • a) = c • outCorQuatConj a := by
  ext i; fin_cases i <;> simp [outCorQuatConj]

lemma outCorQuatConj_neg (a : Euc4) : outCorQuatConj (-a) = -outCorQuatConj a := by
  ext i; fin_cases i <;> simp [outCorQuatConj]

lemma outCorQuatMul_add_left (a b c : Euc4) :
    outCorQuatMul (a + b) c = outCorQuatMul a c + outCorQuatMul b c := by
  ext i; fin_cases i <;> simp [outCorQuatMul] <;> ring

lemma outCorQuatMul_add_right (a b c : Euc4) :
    outCorQuatMul a (b + c) = outCorQuatMul a b + outCorQuatMul a c := by
  ext i; fin_cases i <;> simp [outCorQuatMul] <;> ring

lemma continuous_outCorQuatMul : Continuous (fun p : Euc4 × Euc4 => outCorQuatMul p.1 p.2) := by
  have hcoord (k : Fin 4) : Continuous (fun p : Euc4 × Euc4 => p.1 k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_fst
  have hcoord2 (k : Fin 4) : Continuous (fun p : Euc4 × Euc4 => p.2 k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  have hpi : Continuous (fun p : Euc4 × Euc4 => fun i : Fin 4 => (outCorQuatMul p.1 p.2) i) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> dsimp only [outCorQuatMul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi

lemma continuous_outCorQuatConj : Continuous outCorQuatConj := by
  have hpi : Continuous (fun a : Euc4 => fun i : Fin 4 => (outCorQuatConj a) i) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> dsimp only [outCorQuatConj, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi

/-- Unit quaternion `S³ ⊂ Euc4`. -/
abbrev OutCorUnitQuat := {q : Euc4 // ‖q‖ = 1}

/-- `Spin(4) = S³ × S³`. -/
abbrev OutCorSpin4 := OutCorUnitQuat × OutCorUnitQuat

def outCorSpin4One : OutCorSpin4 :=
  (⟨outCorE4 0, outCorE4_norm 0⟩, ⟨outCorE4 0, outCorE4_norm 0⟩)

def outCorSpin4Mul (p q : OutCorSpin4) : OutCorSpin4 :=
  (⟨outCorQuatMul p.1.1 q.1.1, by rw [norm_outCorQuatMul, p.1.2, q.1.2, mul_one]⟩,
   ⟨outCorQuatMul p.2.1 q.2.1, by rw [norm_outCorQuatMul, p.2.2, q.2.2, mul_one]⟩)

def outCorSpin4Inv (p : OutCorSpin4) : OutCorSpin4 :=
  (⟨outCorQuatConj p.1.1, by rw [norm_outCorQuatConj, p.1.2]⟩,
   ⟨outCorQuatConj p.2.1, by rw [norm_outCorQuatConj, p.2.2]⟩)

def outCorSpin4Neg (p : OutCorSpin4) : OutCorSpin4 :=
  (⟨-p.1.1, by rw [norm_neg, p.1.2]⟩, ⟨-p.2.1, by rw [norm_neg, p.2.2]⟩)

lemma outCorSpin4Mul_assoc (p q r : OutCorSpin4) :
    outCorSpin4Mul (outCorSpin4Mul p q) r = outCorSpin4Mul p (outCorSpin4Mul q r) := by
  ext i <;> simp [outCorSpin4Mul, outCorQuatMul_assoc]

lemma outCorSpin4Mul_one_right (p : OutCorSpin4) : outCorSpin4Mul p outCorSpin4One = p := by
  ext i <;> simp [outCorSpin4Mul, outCorSpin4One, outCorQuatMul_one_right]

lemma outCorSpin4Inv_mul (p : OutCorSpin4) : outCorSpin4Mul (outCorSpin4Inv p) p = outCorSpin4One := by
  ext i <;> simp [outCorSpin4Mul, outCorSpin4Inv, outCorSpin4One, outCorQuatConj_mul_self, p.1.2, p.2.2]

lemma outCorSpin4Mul_neg_left (p q : OutCorSpin4) :
    outCorSpin4Mul (outCorSpin4Neg p) q = outCorSpin4Neg (outCorSpin4Mul p q) := by
  ext i <;> simp [outCorSpin4Mul, outCorSpin4Neg, outCorQuatMul_neg_left]

lemma continuous_outCorSpin4Mul :
    Continuous (fun x : OutCorSpin4 × OutCorSpin4 => outCorSpin4Mul x.1 x.2) := by
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk ?_ _
    exact continuous_outCorQuatMul.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  · refine Continuous.subtype_mk ?_ _
    exact continuous_outCorQuatMul.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- Matrix of left quaternion multiplication `x ↦ q * x`. -/
def outCorQuatLeftMat (q : Euc4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (outCorQuatMul q (outCorE4 j)) i

/-- Matrix of right conjugate quaternion multiplication `x ↦ x * \bar{q}`. -/
def outCorQuatRightConjMat (q : Euc4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (outCorQuatMul (outCorE4 j) (outCorQuatConj q)) i

/-- The double-cover homomorphism `Spin(4) → SO(4)` sending `(q_L, q_R)` to `x ↦ q_L * x * \bar{q_R}`. -/
def outCorSpin4Mat (p : OutCorSpin4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (outCorQuatMul p.1.1 (outCorQuatMul (outCorE4 j) (outCorQuatConj p.2.1))) i

/-- `SO(4)` predicate on `Matrix (Fin 4) (Fin 4) ℝ`. -/
def OutCorIsSO4 (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  A.transpose * A = 1 ∧ A.det = 1

lemma outCorSpin4Mat_mulVec (p : OutCorSpin4) (x : Euc4) :
    WithLp.toLp 2 ((outCorSpin4Mat p).mulVec x.ofLp) =
      outCorQuatMul p.1.1 (outCorQuatMul x (outCorQuatConj p.2.1)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, outCorSpin4Mat, outCorQuatMul,
    outCorQuatConj, outCorE4]
  fin_cases i <;> simp <;> ring

lemma outCorSpin4Mat_eq_left_mul_right (p : OutCorSpin4) :
    outCorSpin4Mat p = outCorQuatLeftMat p.1.1 * outCorQuatRightConjMat p.2.1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, outCorSpin4Mat, outCorQuatLeftMat,
    outCorQuatRightConjMat, outCorQuatMul, outCorQuatConj, outCorE4]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma outCorSpin4Mat_one : outCorSpin4Mat outCorSpin4One = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outCorSpin4Mat, outCorSpin4One, outCorQuatMul, outCorQuatConj, outCorE4]

lemma outCorSpin4Mat_mul (p q : OutCorSpin4) :
    outCorSpin4Mat (outCorSpin4Mul p q) = outCorSpin4Mat p * outCorSpin4Mat q := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, outCorSpin4Mat, outCorSpin4Mul, outCorQuatMul,
    outCorQuatConj, outCorE4]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma outCorSpin4Mat_neg (p : OutCorSpin4) : outCorSpin4Mat (outCorSpin4Neg p) = outCorSpin4Mat p := by
  ext i j
  simp [outCorSpin4Mat, outCorSpin4Neg, outCorQuatConj_neg, outCorQuatMul_neg_left, outCorQuatMul_neg_right]

lemma outCorSpin4Mat_inv (p : OutCorSpin4) :
    outCorSpin4Mat (outCorSpin4Inv p) = (outCorSpin4Mat p).transpose := by
  ext i j
  simp only [Matrix.transpose_apply, outCorSpin4Mat, outCorSpin4Inv, outCorQuatMul, outCorQuatConj, outCorE4]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma outCor_det_fin4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
        A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
        A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

lemma outCorSpin4Mat_isSO4 (p : OutCorSpin4) : OutCorIsSO4 (outCorSpin4Mat p) := by
  constructor
  · rw [← outCorSpin4Mat_inv, ← outCorSpin4Mat_mul, outCorSpin4Inv_mul, outCorSpin4Mat_one]
  · rw [outCorSpin4Mat_eq_left_mul_right, Matrix.det_mul]
    have hL : (outCorQuatLeftMat p.1.1).det = 1 := by
      have hn : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 + p.1.1 2 ^ 2 + p.1.1 3 ^ 2 = 1 := by
        rw [← outCorEuc4_norm_sq, p.1.2]; norm_num
      rw [outCor_det_fin4]
      simp [outCorQuatLeftMat, outCorQuatMul, outCorE4]
      have hpoly : (p.1.1 0 ^ 2 + p.1.1 1 ^ 2 + p.1.1 2 ^ 2 + p.1.1 3 ^ 2) ^ 2 = 1 := by rw [hn]; norm_num
      linear_combination hpoly
    have hR : (outCorQuatRightConjMat p.2.1).det = 1 := by
      have hn : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 + p.2.1 2 ^ 2 + p.2.1 3 ^ 2 = 1 := by
        rw [← outCorEuc4_norm_sq, p.2.2]; norm_num
      rw [outCor_det_fin4]
      simp [outCorQuatRightConjMat, outCorQuatMul, outCorQuatConj, outCorE4]
      have hpoly : (p.2.1 0 ^ 2 + p.2.1 1 ^ 2 + p.2.1 2 ^ 2 + p.2.1 3 ^ 2) ^ 2 = 1 := by rw [hn]; norm_num
      linear_combination hpoly
    rw [hL, hR, mul_one]

/-- Exact 2-to-1 fiber of `Spin(4) → SO(4)`. -/
theorem outCorSpin4Mat_eq_iff (p q : OutCorSpin4) :
    outCorSpin4Mat p = outCorSpin4Mat q ↔ p = q ∨ p = outCorSpin4Neg q := by
  constructor
  · intro h
    let r := outCorSpin4Mul (outCorSpin4Inv q) p
    have hr : outCorSpin4Mat r = 1 := by
      rw [outCorSpin4Mat_mul, h, ← outCorSpin4Mat_mul, outCorSpin4Inv_mul, outCorSpin4Mat_one]
    have h0 : outCorQuatMul r.1.1 (outCorQuatConj r.2.1) = outCorE4 0 := by
      have hv := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => WithLp.toLp 2 (M.mulVec (outCorE4 0).ofLp)) hr
      rw [outCorSpin4Mat_mulVec, outCorQuatMul_one_left, Matrix.one_mulVec] at hv
      exact hv
    have hr_eq : r.1.1 = r.2.1 := by
      have := congrArg (fun x => outCorQuatMul x r.2.1) h0
      rw [outCorQuatMul_assoc, outCorQuatConj_mul_self, r.2.2, one_pow, one_smul,
        outCorQuatMul_one_right, outCorQuatMul_one_left] at this
      exact this
    have hcomm (k : Fin 4) : outCorQuatMul r.1.1 (outCorE4 k) = outCorQuatMul (outCorE4 k) r.1.1 := by
      have hv := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => WithLp.toLp 2 (M.mulVec (outCorE4 k).ofLp)) hr
      rw [outCorSpin4Mat_mulVec, Matrix.one_mulVec, ← hr_eq] at hv
      have := congrArg (fun x => outCorQuatMul x r.1.1) hv
      rw [outCorQuatMul_assoc, outCorQuatMul_assoc, outCorQuatConj_mul_self, r.1.2, one_pow,
        one_smul, outCorQuatMul_one_right] at this
      exact this
    have h1 : r.1.1 1 = 0 := by
      have := congrArg (fun x : Euc4 => x 3) (hcomm 2)
      simp [outCorQuatMul, outCorE4] at this; linarith
    have h2 : r.1.1 2 = 0 := by
      have := congrArg (fun x : Euc4 => x 3) (hcomm 1)
      simp [outCorQuatMul, outCorE4] at this; linarith
    have h3 : r.1.1 3 = 0 := by
      have := congrArg (fun x : Euc4 => x 2) (hcomm 1)
      simp [outCorQuatMul, outCorE4] at this; linarith
    have h0sq : r.1.1 0 ^ 2 = 1 := by
      have hn := outCorEuc4_norm_sq r.1.1
      rw [r.1.2, h1, h2, h3] at hn; linarith
    have hr_cases : r = outCorSpin4One ∨ r = outCorSpin4Neg outCorSpin4One := by
      rcases sq_eq_one_iff.mp h0sq with hpos | hneg
      · left; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · ext i; fin_cases i <;> simp [outCorSpin4One, outCorE4, hpos, h1, h2, h3]
        · rw [← hr_eq]; ext i; fin_cases i <;> simp [outCorSpin4One, outCorE4, hpos, h1, h2, h3]
      · right; refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · ext i; fin_cases i <;> simp [outCorSpin4Neg, outCorSpin4One, outCorE4, hneg, h1, h2, h3]
        · rw [← hr_eq]; ext i; fin_cases i <;> simp [outCorSpin4Neg, outCorSpin4One, outCorE4, hneg, h1, h2, h3]
    have hp_eq : p = outCorSpin4Mul q r := by
      dsimp only [r]
      rw [← outCorSpin4Mul_assoc]
      have hqi : outCorSpin4Mul q (outCorSpin4Inv q) = outCorSpin4One := by
        ext i <;> simp [outCorSpin4Mul, outCorSpin4Inv, outCorSpin4One, outCorQuatMul_conj_self, q.1.2, q.2.2]
      rw [hqi]
      ext i <;> simp [outCorSpin4Mul, outCorSpin4One, outCorQuatMul_one_left]
    rcases hr_cases with r1 | rm1
    · left; rw [hp_eq, r1, outCorSpin4Mul_one_right]
    · right; rw [hp_eq, rm1]; ext i <;> simp [outCorSpin4Mul, outCorSpin4Neg, outCorSpin4One,
        outCorQuatMul_neg_right, outCorQuatMul_one_right]
  · rintro (rfl | rfl)
    · rfl
    · exact outCorSpin4Mat_neg q

lemma outCorIsSO4_mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : OutCorIsSO4 A) (hB : OutCorIsSO4 B) :
    OutCorIsSO4 (A * B) := by
  refine ⟨?_, by rw [Matrix.det_mul, hA.2, hB.2, mul_one]⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.transpose, hA.1, Matrix.one_mul, hB.1]

/-- Column `j` of a `4 × 4` matrix as a vector in `Euc4`. -/
def outCorMatCol (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) : Euc4 :=
  WithLp.toLp 2 (fun i => A i j)

lemma outCorIsSO4_col_inner {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : OutCorIsSO4 A) (j k : Fin 4) :
    ∑ i : Fin 4, A i j * A i k = if j = k then 1 else 0 := by
  have h := congrFun (congrFun hA.1 j) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

lemma outCorIsSO4_col_norm {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : OutCorIsSO4 A) (j : Fin 4) :
    ‖outCorMatCol A j‖ = 1 := by
  have hsq : ‖outCorMatCol A j‖ ^ 2 = 1 := by
    rw [outCorEuc4_norm_sq]
    have h := outCorIsSO4_col_inner hA j j
    simp only [↓reduceIte, Fin.sum_univ_four] at h
    simpa [outCorMatCol, sq] using h
  nlinarith [norm_nonneg (outCorMatCol A j)]

/-- Global surjectivity of `Spin(4) = S³ × S³ → SO(4)` (purely algebraic, zero trig). -/
theorem outCorSpin4Mat_surj_SO4 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : OutCorIsSO4 A) :
    ∃ p : OutCorSpin4, outCorSpin4Mat p = A := by
  let u : OutCorUnitQuat := ⟨outCorMatCol A 0, outCorIsSO4_col_norm hA 0⟩
  let p_u : OutCorSpin4 := (u, ⟨outCorE4 0, outCorE4_norm 0⟩)
  let A₁ := outCorSpin4Mat (outCorSpin4Inv p_u) * A
  have hA₁ : OutCorIsSO4 A₁ := outCorIsSO4_mul (outCorSpin4Mat_isSO4 _) hA
  have hA₁_col0 : outCorMatCol A₁ 0 = outCorE4 0 := by
    have hmul : WithLp.toLp 2 (A₁.mulVec (outCorE4 0).ofLp) =
        outCorQuatMul (outCorQuatConj u.1) (outCorMatCol A 0) := by
      dsimp only [A₁]
      rw [← Matrix.mulVec_mulVec, outCorSpin4Mat_mulVec]
      have hcol : WithLp.toLp 2 (A.mulVec (outCorE4 0).ofLp) = outCorMatCol A 0 := by
        ext i; simp [Matrix.mulVec, dotProduct, outCorE4, outCorMatCol]
      rw [hcol]
      change outCorQuatMul (outCorQuatConj u.1)
        (outCorQuatMul (outCorMatCol A 0) (outCorQuatConj (outCorQuatConj (outCorE4 0)))) = _
      rw [outCorQuatConj_conj, outCorQuatMul_one_right]
    have hcol1 : WithLp.toLp 2 (A₁.mulVec (outCorE4 0).ofLp) = outCorMatCol A₁ 0 := by
      ext i; simp [Matrix.mulVec, dotProduct, outCorE4, outCorMatCol]
    rw [← hcol1, hmul]
    change outCorQuatMul (outCorQuatConj u.1) u.1 = outCorE4 0
    rw [outCorQuatConj_mul_self, u.2]; simp
  have hA₁_row0 (j : Fin 4) (hj : j ≠ 0) : A₁ 0 j = 0 := by
    have h := outCorIsSO4_col_inner hA₁ 0 j
    simp only [hj.symm, ↓reduceIte, Fin.sum_univ_four] at h
    have c0 : A₁ 0 0 = 1 := congrArg (fun v : Euc4 => v 0) hA₁_col0
    have c1 : A₁ 1 0 = 0 := congrArg (fun v : Euc4 => v 1) hA₁_col0
    have c2 : A₁ 2 0 = 0 := congrArg (fun v : Euc4 => v 2) hA₁_col0
    have c3 : A₁ 3 0 = 0 := congrArg (fun v : Euc4 => v 3) hA₁_col0
    rw [c0, c1, c2, c3] at h; linarith
  let w₁ : Euc4 := outCorMatCol A₁ 1
  have hw₁_0 : w₁ 0 = 0 := hA₁_row0 1 (by decide)
  have hw₁_norm : ‖w₁‖ = 1 := outCorIsSO4_col_norm hA₁ 1
  have hw₁_sq : w₁ 1 ^ 2 + w₁ 2 ^ 2 + w₁ 3 ^ 2 = 1 := by
    have h := outCorEuc4_norm_sq w₁; rw [hw₁_norm, hw₁_0] at h; norm_num at h; linarith
  have hEx_n1 : ∃ n₁ : OutCorUnitQuat,
      outCorQuatMul n₁.1 (outCorQuatMul (outCorE4 1) (outCorQuatConj n₁.1)) = w₁ := by
    by_cases hneg : w₁ 1 = -1
    · have h23 : w₁ 2 = 0 ∧ w₁ 3 = 0 := by
        have h0 : w₁ 2 ^ 2 + w₁ 3 ^ 2 = 0 := by rw [hneg] at hw₁_sq; linarith
        exact ⟨by nlinarith [sq_nonneg (w₁ 2), sq_nonneg (w₁ 3)], by nlinarith [sq_nonneg (w₁ 2), sq_nonneg (w₁ 3)]⟩
      refine ⟨⟨outCorE4 2, outCorE4_norm 2⟩, ?_⟩
      ext i; fin_cases i <;> simp [outCorQuatMul, outCorQuatConj, outCorE4, hw₁_0, hneg, h23.1, h23.2]
    · have hpos : 0 < 2 * (1 + w₁ 1) := by
        have hle : w₁ 1 ≥ -1 := by nlinarith
        have hgt : -1 < w₁ 1 := lt_of_le_of_ne hle (Ne.symm hneg)
        linarith
      let s := Real.sqrt (2 * (1 + w₁ 1))
      have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
      have hs2 : s ^ 2 = 2 * (1 + w₁ 1) := Real.sq_sqrt hpos.le
      let n : Euc4 := s⁻¹ • (w₁ + outCorE4 1)
      have hn_norm : ‖n‖ = 1 := by
        have hsq : ‖n‖ ^ 2 = 1 := by
          rw [outCorEuc4_norm_sq]
          simp [n, outCorE4, hw₁_0]
          field_simp [hs0.ne']
          linear_combination hw₁_sq - hs2
        nlinarith [norm_nonneg n]
      refine ⟨⟨n, hn_norm⟩, ?_⟩
      ext i; fin_cases i <;>
        simp [outCorQuatMul, outCorQuatConj, outCorE4, n, hw₁_0] <;>
        field_simp [hs0.ne']
      · ring
      · linear_combination -hw₁_sq - w₁ 1 * hs2
      · linear_combination -w₁ 2 * hs2
      · linear_combination -w₁ 3 * hs2
  obtain ⟨n₁, hn₁⟩ := hEx_n1
  let p_n1 : OutCorSpin4 := (n₁, n₁)
  let A₂ := outCorSpin4Mat (outCorSpin4Inv p_n1) * A₁
  have hA₂ : OutCorIsSO4 A₂ := outCorIsSO4_mul (outCorSpin4Mat_isSO4 _) hA₁
  have hA₂_col0 : outCorMatCol A₂ 0 = outCorE4 0 := by
    have hmul : WithLp.toLp 2 (A₂.mulVec (outCorE4 0).ofLp) = outCorE4 0 := by
      dsimp only [A₂]
      rw [← Matrix.mulVec_mulVec, outCorSpin4Mat_mulVec]
      have hc : WithLp.toLp 2 (A₁.mulVec (outCorE4 0).ofLp) = outCorE4 0 := by
        have h1 : WithLp.toLp 2 (A₁.mulVec (outCorE4 0).ofLp) = outCorMatCol A₁ 0 := by
          ext i; simp [Matrix.mulVec, dotProduct, outCorE4, outCorMatCol]
        exact h1.trans hA₁_col0
      rw [hc, outCorQuatMul_one_left]
      change outCorQuatMul (outCorQuatConj n₁.1) (outCorQuatConj (outCorQuatConj n₁.1)) = outCorE4 0
      rw [outCorQuatConj_conj, outCorQuatConj_mul_self, n₁.2]; simp
    rw [← hmul]; ext i; simp [Matrix.mulVec, dotProduct, outCorE4, outCorMatCol]
  have hA₂_col1 : outCorMatCol A₂ 1 = outCorE4 1 := by
    have hmul : WithLp.toLp 2 (A₂.mulVec (outCorE4 1).ofLp) = outCorE4 1 := by
      dsimp only [A₂]
      rw [← Matrix.mulVec_mulVec, outCorSpin4Mat_mulVec]
      have hc : WithLp.toLp 2 (A₁.mulVec (outCorE4 1).ofLp) = w₁ := by
        ext i; simp [Matrix.mulVec, dotProduct, outCorE4, outCorMatCol, w₁]
      rw [hc, ← hn₁]
      change outCorQuatMul (outCorQuatConj n₁.1)
        (outCorQuatMul (outCorQuatMul n₁.1 (outCorQuatMul (outCorE4 1) (outCorQuatConj n₁.1)))
          (outCorQuatConj (outCorQuatConj n₁.1))) = outCorE4 1
      rw [outCorQuatConj_conj, ← outCorQuatMul_assoc (outCorQuatConj n₁.1),
        ← outCorQuatMul_assoc (outCorQuatConj n₁.1), outCorQuatConj_mul_self, n₁.2, one_pow,
        one_smul, outCorQuatMul_one_left, outCorQuatMul_assoc, outCorQuatConj_mul_self, n₁.2,
        one_pow, one_smul, outCorQuatMul_one_right]
    rw [← hmul]; ext i; simp [Matrix.mulVec, dotProduct, outCorE4, outCorMatCol]
  have h0k (k : Fin 4) (hk : k ≠ 0) : A₂ 0 k = 0 := by
    have h := outCorIsSO4_col_inner hA₂ 0 k
    simp only [hk.symm, ↓reduceIte, Fin.sum_univ_four] at h
    have c0 : A₂ 0 0 = 1 := congrArg (fun v : Euc4 => v 0) hA₂_col0
    have c1 : A₂ 1 0 = 0 := congrArg (fun v : Euc4 => v 1) hA₂_col0
    have c2 : A₂ 2 0 = 0 := congrArg (fun v : Euc4 => v 2) hA₂_col0
    have c3 : A₂ 3 0 = 0 := congrArg (fun v : Euc4 => v 3) hA₂_col0
    rw [c0, c1, c2, c3] at h; linarith
  have h1k (k : Fin 4) (hk : k ≠ 1) : A₂ 1 k = 0 := by
    have h := outCorIsSO4_col_inner hA₂ 1 k
    simp only [hk.symm, ↓reduceIte, Fin.sum_univ_four] at h
    have c0 : A₂ 0 1 = 0 := congrArg (fun v : Euc4 => v 0) hA₂_col1
    have c1 : A₂ 1 1 = 1 := congrArg (fun v : Euc4 => v 1) hA₂_col1
    have c2 : A₂ 2 1 = 0 := congrArg (fun v : Euc4 => v 2) hA₂_col1
    have c3 : A₂ 3 1 = 0 := congrArg (fun v : Euc4 => v 3) hA₂_col1
    rw [c0, c1, c2, c3] at h; linarith
  let c := A₂ 2 2
  let s := A₂ 3 2
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := outCorIsSO4_col_inner hA₂ 2 2
    simp only [↓reduceIte, Fin.sum_univ_four, h0k 2 (by decide), h1k 2 (by decide)] at h
    dsimp only [c, s]; nlinarith
  have h33 : A₂ 2 3 ^ 2 + A₂ 3 3 ^ 2 = 1 := by
    have h := outCorIsSO4_col_inner hA₂ 3 3
    simp only [↓reduceIte, Fin.sum_univ_four, h0k 3 (by decide), h1k 3 (by decide)] at h
    nlinarith
  have h23 : c * A₂ 2 3 + s * A₂ 3 3 = 0 := by
    have h := outCorIsSO4_col_inner hA₂ 2 3
    simp only [show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, Fin.sum_univ_four,
      h0k 2 (by decide), h1k 2 (by decide), h0k 3 (by decide), h1k 3 (by decide)] at h
    dsimp only [c, s]; linarith
  have hdet2 : c * A₂ 3 3 - s * A₂ 2 3 = 1 := by
    have hd := hA₂.2
    rw [outCor_det_fin4] at hd
    have e00 : A₂ 0 0 = 1 := congrArg (fun v : Euc4 => v 0) hA₂_col0
    have e10 : A₂ 1 0 = 0 := congrArg (fun v : Euc4 => v 1) hA₂_col0
    have e20 : A₂ 2 0 = 0 := congrArg (fun v : Euc4 => v 2) hA₂_col0
    have e30 : A₂ 3 0 = 0 := congrArg (fun v : Euc4 => v 3) hA₂_col0
    have e01 : A₂ 0 1 = 0 := congrArg (fun v : Euc4 => v 0) hA₂_col1
    have e11 : A₂ 1 1 = 1 := congrArg (fun v : Euc4 => v 1) hA₂_col1
    have e21 : A₂ 2 1 = 0 := congrArg (fun v : Euc4 => v 2) hA₂_col1
    have e31 : A₂ 3 1 = 0 := congrArg (fun v : Euc4 => v 3) hA₂_col1
    rw [e00, e10, e20, e30, e01, e11, e21, e31, h0k 2 (by decide), h1k 2 (by decide),
      h0k 3 (by decide), h1k 3 (by decide)] at hd
    dsimp only [c, s]; linarith
  have hA23 : A₂ 2 3 = -s := by linear_combination c * h23 - s * hdet2 - A₂ 2 3 * hcs
  have hA33 : A₂ 3 3 = c := by linear_combination s * h23 + c * hdet2 - A₂ 3 3 * hcs
  have hEx_q2 : ∃ q₂ : OutCorUnitQuat, outCorSpin4Mat (q₂, q₂) = A₂ := by
    have hmake (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hc_eq : a ^ 2 - b ^ 2 = c) (hs_eq : 2 * a * b = s) :
        ∃ q₂ : OutCorUnitQuat, outCorSpin4Mat (q₂, q₂) = A₂ := by
      let v : Euc4 := WithLp.toLp 2 ![a, b, 0, 0]
      have hv : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by rw [outCorEuc4_norm_sq]; simp [v]; linarith
        nlinarith [norm_nonneg v]
      refine ⟨⟨v, hv⟩, ?_⟩
      ext i j
      have e00 : A₂ 0 0 = 1 := congrArg (fun v : Euc4 => v 0) hA₂_col0
      have e10 : A₂ 1 0 = 0 := congrArg (fun v : Euc4 => v 1) hA₂_col0
      have e20 : A₂ 2 0 = 0 := congrArg (fun v : Euc4 => v 2) hA₂_col0
      have e30 : A₂ 3 0 = 0 := congrArg (fun v : Euc4 => v 3) hA₂_col0
      have e01 : A₂ 0 1 = 0 := congrArg (fun v : Euc4 => v 0) hA₂_col1
      have e11 : A₂ 1 1 = 1 := congrArg (fun v : Euc4 => v 1) hA₂_col1
      have e21 : A₂ 2 1 = 0 := congrArg (fun v : Euc4 => v 2) hA₂_col1
      have e31 : A₂ 3 1 = 0 := congrArg (fun v : Euc4 => v 3) hA₂_col1
      have h02 : A₂ 0 2 = 0 := h0k 2 (by decide)
      have h12 : A₂ 1 2 = 0 := h1k 2 (by decide)
      have h03 : A₂ 0 3 = 0 := h0k 3 (by decide)
      have h13 : A₂ 1 3 = 0 := h1k 3 (by decide)
      dsimp only [c, s] at hc_eq hs_eq hA23 hA33
      fin_cases i <;> fin_cases j <;>
        simp [outCorSpin4Mat, outCorQuatMul, outCorQuatConj, outCorE4, v,
          e00, e10, e20, e30, e01, e11, e21, e31, h02, h12, h03, h13, hA23, hA33] <;>
        (first | linear_combination hab | linear_combination hc_eq | linear_combination hs_eq |
          linear_combination -hs_eq | ring)
    by_cases hc1 : c = -1
    · exact hmake 0 1 (by norm_num) (by linarith) (by nlinarith)
    · have hpos : 0 < 2 * (1 + c) := by
        have hle : -1 ≤ c := by nlinarith
        linarith [lt_of_le_of_ne hle (Ne.symm hc1)]
      let d := Real.sqrt (2 * (1 + c))
      have hd0 : 0 < d := Real.sqrt_pos.mpr hpos
      have hd2 : d ^ 2 = 2 * (1 + c) := Real.sq_sqrt hpos.le
      refine hmake ((1 + c) / d) (s / d) ?_ ?_ ?_ <;> field_simp [hd0.ne']
      · linear_combination hcs - hd2
      · linear_combination -hcs - c * hd2
      · linear_combination -s * hd2
  obtain ⟨q₂, hq₂⟩ := hEx_q2
  refine ⟨outCorSpin4Mul p_u (outCorSpin4Mul p_n1 (q₂, q₂)), ?_⟩
  rw [outCorSpin4Mat_mul, outCorSpin4Mat_mul, hq₂]
  dsimp only [A₂, A₁]
  have hleft (q : OutCorSpin4) : outCorSpin4Mat q * outCorSpin4Mat (outCorSpin4Inv q) = 1 := by
    rw [← outCorSpin4Mat_mul]
    have hqi : outCorSpin4Mul q (outCorSpin4Inv q) = outCorSpin4One := by
      ext i <;> simp [outCorSpin4Mul, outCorSpin4Inv, outCorSpin4One, outCorQuatMul_conj_self, q.1.2, q.2.2]
    rw [hqi, outCorSpin4Mat_one]
  rw [← Matrix.mul_assoc (outCorSpin4Mat p_n1), hleft p_n1, Matrix.one_mul,
    ← Matrix.mul_assoc (outCorSpin4Mat p_u), hleft p_u, Matrix.one_mul]


#print axioms outCorSpin4Mat_isSO4
#print axioms outCorSpin4Mat_eq_iff
#print axioms outCorSpin4Mat_surj_SO4

end Poincare4DModern.Core
