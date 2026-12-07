import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Basic

/-!
# Pillar 1B Direct V2 Audit — Elementary `π₁(SO(4)) = ℤ/2` & Odd Normal-Twist Obstruction
(`OAI_SwarmP1BDirectV2_Audit_02_SO4Parity4D`)

Self-contained, zero-sorry proof (via the explicit unit-quaternion 2-sheeted covering
`S³ × S³ → SO(4)` and discrete 2D grid lifting) that for ANY continuous angle map
`α : ℝ → ℝ` with `α 0 = 0` and `α 1 = 2 * π * m` (`Odd m`), and ANY continuous matrix map
`A : Euc2 → Matrix (Fin 4) (Fin 4) ℝ` on the closed unit disk `closedBall 0 1` with `det (A u) ≠ 0`:

  **the odd-twisted loop `s ↦ A (cos (2πs), sin (2πs)) * rot23 (α s)` admits NO continuous
  extension `B : closedBall 0 1 → GL(4, ℝ)`!**

Used in `OAI_SwarmP1BDirectV2_Audit_03_IntermediateAudit4D` to formally refute fixed-`Φ`
`P1BDirectV2Step2Sub2_Level7BalancedCaps` and `P1BDirectV2Step2Sub2_CapsFromRim` on `Euc4`
under odd Stage-6 `swarmNormalGauge` twists.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter Matrix
open scoped BigOperators Real

section QuaternionDoubleCover

/-- Raw quaternion type `ℝ⁴ = Fin 4 → ℝ` (`0 ↦ 1, 1 ↦ i, 2 ↦ j, 3 ↦ k`). -/
abbrev Q4 := Fin 4 → ℝ

def qOne : Q4 := ![1, 0, 0, 0]

def qConj (p : Q4) : Q4 := ![p 0, -p 1, -p 2, -p 3]

def qMul (p q : Q4) : Q4 :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

def qDot (p q : Q4) : ℝ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3

def qNormSq (p : Q4) : ℝ := qDot p p

def qIsUnit (p : Q4) : Prop := qNormSq p = 1

lemma qDot_comm (p q : Q4) : qDot p q = qDot q p := by unfold qDot; ring
lemma qDot_neg_right (p q : Q4) : qDot p (-q) = -qDot p q := by unfold qDot; simp; ring
lemma qDot_sub_self (p q : Q4) : qNormSq (p - q) = qNormSq p + qNormSq q - 2 * qDot p q := by
  unfold qNormSq qDot; simp; ring

lemma qDot_sq_le (p q : Q4) : (qDot p q) ^ 2 ≤ qNormSq p * qNormSq q := by
  simp only [qNormSq, qDot]
  nlinarith [sq_nonneg (p 0 * q 1 - p 1 * q 0), sq_nonneg (p 0 * q 2 - p 2 * q 0),
    sq_nonneg (p 0 * q 3 - p 3 * q 0), sq_nonneg (p 1 * q 2 - p 2 * q 1),
    sq_nonneg (p 1 * q 3 - p 3 * q 1), sq_nonneg (p 2 * q 3 - p 3 * q 2)]

lemma qNormSq_nonneg (p : Q4) : 0 ≤ qNormSq p := by
  simp only [qNormSq, qDot]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]

lemma qNormSq_neg (p : Q4) : qNormSq (-p) = qNormSq p := by
  unfold qNormSq qDot; simp

lemma qNormSq_conj (p : Q4) : qNormSq (qConj p) = qNormSq p := by
  unfold qNormSq qDot qConj; simp

lemma qNormSq_one : qNormSq qOne = 1 := by
  unfold qNormSq qDot qOne; norm_num

lemma qNormSq_mul (p q : Q4) : qNormSq (qMul p q) = qNormSq p * qNormSq q := by
  unfold qNormSq qDot qMul; simp; ring

lemma qMul_assoc (a b c : Q4) : qMul (qMul a b) c = qMul a (qMul b c) := by
  ext i; fin_cases i <;> simp [qMul] <;> ring

lemma qMul_one (p : Q4) : qMul p qOne = p := by
  ext i; fin_cases i <;> simp [qMul, qOne]

lemma qOne_mul (p : Q4) : qMul qOne p = p := by
  ext i; fin_cases i <;> simp [qMul, qOne]

lemma qMul_neg_left (p q : Q4) : qMul (-p) q = -qMul p q := by
  ext i; fin_cases i <;> simp [qMul] <;> ring

lemma qMul_neg_right (p q : Q4) : qMul p (-q) = -qMul p q := by
  ext i; fin_cases i <;> simp [qMul] <;> ring

lemma qConj_mul (p q : Q4) : qConj (qMul p q) = qMul (qConj q) (qConj p) := by
  ext i; fin_cases i <;> simp [qConj, qMul] <;> ring

lemma qConj_one : qConj qOne = qOne := by
  ext i; fin_cases i <;> simp [qConj, qOne]

lemma qMul_conj_self {p : Q4} (hp : qIsUnit p) : qMul p (qConj p) = qOne := by
  have h : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 = 1 := hp
  ext i; fin_cases i <;> simp [qMul, qConj, qOne] <;> linarith

lemma qConj_mul_self {p : Q4} (hp : qIsUnit p) : qMul (qConj p) p = qOne := by
  have h : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 = 1 := hp
  ext i; fin_cases i <;> simp [qMul, qConj, qOne] <;> linarith

lemma qMul_conj_fst (p q : Q4) : qMul (qConj p) q 0 = qDot p q := by
  simp [qMul, qConj, qDot]

/-- Standard 4×4 matrix of `x ↦ p * x * q̄`. -/
def qMat (p q : Q4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => qMul (qMul p (Pi.single j 1)) (qConj q) i

lemma qMat_mulVec (p q x : Q4) : (qMat p q).mulVec x = qMul (qMul p x) (qConj q) := by
  ext i
  fin_cases i <;> simp [qMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, qMul, qConj] <;> ring

lemma qMat_mul (p₁ q₁ p₂ q₂ : Q4) :
    qMat p₁ q₁ * qMat p₂ q₂ = qMat (qMul p₁ p₂) (qMul q₁ q₂) := by
  ext i j
  have h : ((qMat p₁ q₁ * qMat p₂ q₂).mulVec (Pi.single j 1)) i =
      ((qMat (qMul p₁ p₂) (qMul q₁ q₂)).mulVec (Pi.single j 1)) i := by
    rw [← Matrix.mulVec_mulVec, qMat_mulVec, qMat_mulVec, qMat_mulVec, qConj_mul]
    simp only [qMul_assoc]
  simpa [Matrix.mulVec_single, mul_one] using h

lemma qMat_one : qMat qOne qOne = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qMat, qMul, qConj, qOne]

lemma qMat_neg (p q : Q4) : qMat (-p) (-q) = qMat p q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qMat, qMul, qConj] <;> ring

lemma qMat_transpose (p q : Q4) : (qMat p q)ᵀ = qMat (qConj p) (qConj q) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qMat, qMul, qConj] <;> ring

lemma qMat_trace (p q : Q4) : Matrix.trace (qMat p q) = 4 * (p 0 * q 0) := by
  simp [Matrix.trace, Fin.sum_univ_four, qMat, qMul, qConj]; ring

/-- Frobenius squared distance between 4×4 matrices. -/
def matFrobSq (A B : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (A i j - B i j) ^ 2

lemma matFrobSq_comm (A B : Matrix (Fin 4) (Fin 4) ℝ) : matFrobSq A B = matFrobSq B A := by
  unfold matFrobSq; congr 1; ext i; congr 1; ext j; ring

lemma matFrobSq_eq_trace {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    matFrobSq A B = 8 - 2 * Matrix.trace (Aᵀ * B) := by
  have hAA : ∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 2 = 4 := by
    have ht : Matrix.trace (Aᵀ * A) = 4 := by rw [hA]; simp [Matrix.trace]
    rw [← ht]; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hBB : ∑ i : Fin 4, ∑ j : Fin 4, (B i j) ^ 2 = 4 := by
    have ht : Matrix.trace (Bᵀ * B) = 4 := by rw [hB]; simp [Matrix.trace]
    rw [← ht]; simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hAB : ∑ i : Fin 4, ∑ j : Fin 4, A i j * B i j = Matrix.trace (Aᵀ * B) := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hexp : matFrobSq A B = (∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 2) +
      (∑ i : Fin 4, ∑ j : Fin 4, (B i j) ^ 2) - 2 * (∑ i : Fin 4, ∑ j : Fin 4, A i j * B i j) := by
    unfold matFrobSq; simp [Fin.sum_univ_four]; ring
  linarith

lemma qMat_orth {p q : Q4} (hp : qIsUnit p) (hq : qIsUnit q) :
    (qMat p q)ᵀ * qMat p q = 1 := by
  rw [qMat_transpose, qMat_mul, qConj_mul_self hp, qConj_mul_self hq, qMat_one]

lemma qMat_frobSq {p q p' q' : Q4} (hp : qIsUnit p) (hq : qIsUnit q)
    (hp' : qIsUnit p') (hq' : qIsUnit q') :
    matFrobSq (qMat p q) (qMat p' q') = 8 - 8 * (qDot p p' * qDot q q') := by
  rw [matFrobSq_eq_trace (qMat_orth hp hq) (qMat_orth hp' hq'),
    qMat_transpose, qMat_mul, qMat_trace, qMul_conj_fst, qMul_conj_fst]
  ring

/-- Kernel of `qMat : S³ × S³ → SO(4)` is exactly `{(1, 1), (-1, -1)}`. -/
lemma qMat_eq_iff {p q p' q' : Q4} (hp : qIsUnit p) (hq : qIsUnit q)
    (hp' : qIsUnit p') (hq' : qIsUnit q') :
    qMat p q = qMat p' q' ↔ (p' = p ∧ q' = q) ∨ (p' = -p ∧ q' = -q) := by
  constructor
  · intro hEq
    have h0 : matFrobSq (qMat p q) (qMat p' q') = 0 := by rw [hEq]; simp [matFrobSq]
    rw [qMat_frobSq hp hq hp' hq'] at h0
    have hprod : qDot p p' * qDot q q' = 1 := by linarith
    have hdp : (qDot p p') ^ 2 ≤ 1 := by have := qDot_sq_le p p'; rw [hp, hp', mul_one] at this; exact this
    have hdq : (qDot q q') ^ 2 ≤ 1 := by have := qDot_sq_le q q'; rw [hq, hq', mul_one] at this; exact this
    have hdp1 : qDot p p' = 1 ∨ qDot p p' = -1 := by
      have : (qDot p p') ^ 2 = 1 := by nlinarith [sq_nonneg (qDot p p'), sq_nonneg (qDot q q')]
      exact sq_eq_one_iff.mp this
    rcases hdp1 with h1 | h1
    · left
      have hq1 : qDot q q' = 1 := by nlinarith
      have hnp : qNormSq (p' - p) = 0 := by rw [qDot_sub_self, hp', hp, qDot_comm, h1]; ring
      have hnq : qNormSq (q' - q) = 0 := by rw [qDot_sub_self, hq', hq, qDot_comm, hq1]; ring
      have hz : ∀ v : Q4, qNormSq v = 0 → v = 0 := fun v hv => by
        simp only [qNormSq, qDot] at hv
        ext i; fin_cases i <;>
          (simp; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)])
      exact ⟨sub_eq_zero.mp (hz _ hnp), sub_eq_zero.mp (hz _ hnq)⟩
    · right
      have hq1 : qDot q q' = -1 := by nlinarith
      have hnp : qNormSq (p' - (-p)) = 0 := by
        rw [qDot_sub_self, hp', qNormSq_neg, hp, qDot_neg_right, qDot_comm, h1]; ring
      have hnq : qNormSq (q' - (-q)) = 0 := by
        rw [qDot_sub_self, hq', qNormSq_neg, hq, qDot_neg_right, qDot_comm, hq1]; ring
      have hz : ∀ v : Q4, qNormSq v = 0 → v = 0 := fun v hv => by
        simp only [qNormSq, qDot] at hv
        ext i; fin_cases i <;>
          (simp; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)])
      exact ⟨sub_eq_zero.mp (hz _ hnp), sub_eq_zero.mp (hz _ hnq)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (qMat_neg p q).symm

/-- Predicate `M ∈ SO(4)`. -/
def isSO4 (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  Mᵀ * M = 1 ∧ M.det = 1

private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
        M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
        M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
        M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]; ring

lemma qMat_det_one {p q : Q4} (hp : qIsUnit p) (hq : qIsUnit q) : (qMat p q).det = 1 := by
  have hp' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by simpa [qIsUnit, qNormSq, qDot, sq] using hp
  have hq' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by simpa [qIsUnit, qNormSq, qDot, sq] using hq
  -- Factor `qMat p q = qMat p 1 * qMat 1 q` and compute each 4×4 determinant directly!
  have hfac : qMat p q = qMat p qOne * qMat qOne q := by
    rw [qMat_mul, qMul_one, qOne_mul]
  have hdL : (qMat p qOne).det = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) ^ 2 := by
    simp [det_fin4, qMat, qMul, qConj, qOne]; ring
  have hdR : (qMat qOne q).det = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 := by
    simp [det_fin4, qMat, qMul, qConj, qOne]; ring
  rw [hfac, Matrix.det_mul, hdL, hdR, hp', hq']; norm_num

lemma isSO4_of_qMat {p q : Q4} (hp : qIsUnit p) (hq : qIsUnit q) : isSO4 (qMat p q) :=
  ⟨qMat_orth hp hq, qMat_det_one hp hq⟩

/-- **Surjectivity of `S³ × S³ → SO(4)`** via Shepperd's explicit trace formula on `SO(3)`. -/
private lemma qMat_surj_SO3 {R : Matrix (Fin 4) (Fin 4) ℝ} (hSO : isSO4 R)
    (hcol0 : ∀ i : Fin 4, R i 0 = if i = 0 then 1 else 0) :
    ∃ u : Q4, qIsUnit u ∧ qMat u u = R := by
  have hRT : R * Rᵀ = 1 := mul_eq_one_comm.mp hSO.1
  have hrow0 : ∀ j : Fin 4, R 0 j = if j = 0 then 1 else 0 := by
    intro j
    have h := congrFun (congrFun hSO.1 0) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      hcol0, one_apply] at h
    simpa [eq_comm] using h
  set a11 := R 1 1; set a12 := R 1 2; set a13 := R 1 3
  set a21 := R 2 1; set a22 := R 2 2; set a23 := R 2 3
  set a31 := R 3 1; set a32 := R 3 2; set a33 := R 3 3
  -- Extract `Rᵀ R = I`, `R Rᵀ = I`, and `det R = 1` on the 3×3 block.
  have c11 : a11^2 + a21^2 + a31^2 = 1 := by
    have := congrFun (congrFun hSO.1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_four, hrow0] at this; linarith [sq a11, sq a21, sq a31]
  have c22 : a12^2 + a22^2 + a32^2 = 1 := by
    have := congrFun (congrFun hSO.1 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four, hrow0] at this; linarith [sq a12, sq a22, sq a32]
  have c33 : a13^2 + a23^2 + a33^2 = 1 := by
    have := congrFun (congrFun hSO.1 3) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, hrow0] at this; linarith [sq a13, sq a23, sq a33]
  have c12 : a11*a12 + a21*a22 + a31*a32 = 0 := by
    have := congrFun (congrFun hSO.1 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four, hrow0] at this; exact this
  have c13 : a11*a13 + a21*a23 + a31*a33 = 0 := by
    have := congrFun (congrFun hSO.1 1) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, hrow0] at this; exact this
  have c23 : a12*a13 + a22*a23 + a32*a33 = 0 := by
    have := congrFun (congrFun hSO.1 2) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, hrow0] at this; exact this
  have r11 : a11^2 + a12^2 + a13^2 = 1 := by
    have := congrFun (congrFun hRT 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_four, hcol0] at this; linarith [sq a11, sq a12, sq a13]
  have r22 : a21^2 + a22^2 + a23^2 = 1 := by
    have := congrFun (congrFun hRT 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four, hcol0] at this; linarith [sq a21, sq a22, sq a23]
  have r33 : a31^2 + a32^2 + a33^2 = 1 := by
    have := congrFun (congrFun hRT 3) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, hcol0] at this; linarith [sq a31, sq a32, sq a33]
  have r12 : a11*a21 + a12*a22 + a13*a23 = 0 := by
    have := congrFun (congrFun hRT 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_four, hcol0] at this; exact this
  have r13 : a11*a31 + a12*a32 + a13*a33 = 0 := by
    have := congrFun (congrFun hRT 1) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, hcol0] at this; exact this
  have r23 : a21*a31 + a22*a32 + a23*a33 = 0 := by
    have := congrFun (congrFun hRT 2) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four, hcol0] at this; exact this
  have hdet : a11*(a22*a33 - a23*a32) - a12*(a21*a33 - a23*a31) + a13*(a21*a32 - a22*a31) = 1 := by
    have := hSO.2
    rw [det_fin4] at this
    simp only [hcol0, hrow0, ite_true, ite_false, Fin.isValue, Fin.reduceEq, zero_mul, sub_zero,
      add_zero, one_mul] at this
    exact this
  -- Cofactor identities `R = cof(R)` from `R⁻¹ = Rᵀ` and `det R = 1`:
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![a11, a12, a13], ![a21, a22, a23], ![a31, a32, a33]]
  have hM3_det : M3.det = 1 := by
    rw [Matrix.det_fin_three]; simp [M3]; linarith
  have hM3_adj : M3.adjugate = M3ᵀ := by
    have hmul : M3 * M3ᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M3, Matrix.mul_apply, Fin.sum_univ_three] <;>
        first
        | linear_combination r11
        | linear_combination r22
        | linear_combination r33
        | linear_combination r12
        | linear_combination r13
        | linear_combination r23
    have h1 : M3.adjugate = M3.adjugate * (M3 * M3ᵀ) := by rw [hmul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hM3_det, one_smul, Matrix.one_mul] at h1
    exact h1
  have cof11 : a22*a33 - a23*a32 = a11 := by
    have := congrFun (congrFun hM3_adj 0) 0; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  have cof12 : a23*a31 - a21*a33 = a12 := by
    have := congrFun (congrFun hM3_adj 1) 0; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  have cof13 : a21*a32 - a22*a31 = a13 := by
    have := congrFun (congrFun hM3_adj 2) 0; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  have cof21 : a13*a32 - a12*a33 = a21 := by
    have := congrFun (congrFun hM3_adj 0) 1; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  have cof22 : a11*a33 - a13*a31 = a22 := by
    have := congrFun (congrFun hM3_adj 1) 1; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  have cof23 : a12*a31 - a11*a32 = a23 := by
    have := congrFun (congrFun hM3_adj 2) 1; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  have cof31 : a12*a23 - a13*a22 = a31 := by
    have := congrFun (congrFun hM3_adj 0) 2; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  have cof32 : a13*a21 - a11*a23 = a32 := by
    have := congrFun (congrFun hM3_adj 1) 2; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  have cof33 : a11*a22 - a12*a21 = a33 := by
    have := congrFun (congrFun hM3_adj 2) 2; rw [Matrix.adjugate_fin_three] at this; simp [M3] at this; linarith
  -- Cayley / Shepperd helper: normalize any vector `v` with `qNormSq v = 4 * t` (`t > 0`).
  have mk_of (v : Q4) (t : ℝ) (ht : 0 < t)
      (hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 4 * t)
      (h11 : v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 = 4 * t * a11)
      (h22 : v 0 ^ 2 - v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2 = 4 * t * a22)
      (h33 : v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 + v 3 ^ 2 = 4 * t * a33)
      (h12 : 2 * (v 1 * v 2 - v 0 * v 3) = 4 * t * a12)
      (h21 : 2 * (v 1 * v 2 + v 0 * v 3) = 4 * t * a21)
      (h13 : 2 * (v 1 * v 3 + v 0 * v 2) = 4 * t * a13)
      (h31 : 2 * (v 1 * v 3 - v 0 * v 2) = 4 * t * a31)
      (h23 : 2 * (v 2 * v 3 - v 0 * v 1) = 4 * t * a23)
      (h32 : 2 * (v 2 * v 3 + v 0 * v 1) = 4 * t * a32) :
      ∃ u : Q4, qIsUnit u ∧ qMat u u = R := by
    let s : ℝ := Real.sqrt (4 * t)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 4 * t := Real.sq_sqrt (by linarith)
    let u : Q4 := fun i => v i / s
    have hu : qIsUnit u := by
      show u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 = 1
      dsimp only [u]; field_simp [hs_pos.ne']; linarith [hs_sq, hnorm]
    refine ⟨u, hu, ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · simp [qMat, qMul, qConj, u, hcol0]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination hnorm
    · simp [qMat, qMul, qConj, u, hrow0]; ring
    · simp [qMat, qMul, qConj, u, hrow0]; ring
    · simp [qMat, qMul, qConj, u, hrow0]; ring
    · simp [qMat, qMul, qConj, u, hcol0]; ring
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h11
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h12
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h13
    · simp [qMat, qMul, qConj, u, hcol0]; ring
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h21
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h22
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h23
    · simp [qMat, qMul, qConj, u, hcol0]; ring
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h31
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h32
    · simp [qMat, qMul, qConj, u]; field_simp [hs_pos.ne']; rw [hs_sq]; linear_combination h33
  set t0 := 1 + a11 + a22 + a33
  set t1 := 1 + a11 - a22 - a33
  set t2 := 1 - a11 + a22 - a33
  set t3 := 1 - a11 - a22 + a33
  have hsum : t0 + t1 + t2 + t3 = 4 := by dsimp [t0, t1, t2, t3]; ring
  by_cases h0 : 0 < t0
  · refine mk_of ![t0, a32 - a23, a13 - a31, a21 - a12] t0 h0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp [t0]; linear_combination c11 + c22 + c33 + 2 * cof11 + 2 * cof22 + 2 * cof33
    · dsimp [t0]; linear_combination -c11 + c22 + c33 - 2 * r11 + 2 * cof11 - 2 * cof22 - 2 * cof33
    · dsimp [t0]; linear_combination c11 - c22 + c33 - 2 * r22 - 2 * cof11 + 2 * cof22 - 2 * cof33
    · dsimp [t0]; linear_combination -c11 - c22 - 3 * c33 + 2 * r11 + 2 * r22 - 2 * cof11 - 2 * cof22 + 2 * cof33
    · dsimp [t0]; linear_combination -2 * c12 - 2 * r12 + 2 * cof12 + 2 * cof21
    · dsimp [t0]; linear_combination -2 * c12 - 2 * r12 + 2 * cof12 + 2 * cof21
    · dsimp [t0]; linear_combination -2 * c13 - 2 * r13 + 2 * cof13 + 2 * cof31
    · dsimp [t0]; linear_combination -2 * c13 - 2 * r13 + 2 * cof13 + 2 * cof31
    · dsimp [t0]; linear_combination -2 * c23 - 2 * r23 + 2 * cof23 + 2 * cof32
    · dsimp [t0]; linear_combination -2 * c23 - 2 * r23 + 2 * cof23 + 2 * cof32
  · by_cases h1 : 0 < t1
    · refine mk_of ![a32 - a23, t1, a12 + a21, a13 + a31] t1 h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp [t1]; linear_combination c11 + c22 + c33 + 2 * cof11 - 2 * cof22 - 2 * cof33
      · dsimp [t1]; linear_combination -c11 + c22 + c33 - 2 * r11 + 2 * cof11 + 2 * cof22 + 2 * cof33
      · dsimp [t1]; linear_combination -c11 + c22 - c33 + 2 * r22 + 2 * cof11 + 2 * cof22 - 2 * cof33
      · dsimp [t1]; linear_combination c11 + c22 + 3 * c33 - 2 * r11 - 2 * r22 + 2 * cof11 - 2 * cof22 + 2 * cof33
      · dsimp [t1]; linear_combination -2 * c12 + 2 * r12 + 2 * cof12 - 2 * cof21
      · dsimp [t1]; linear_combination 2 * c12 - 2 * r12 - 2 * cof12 + 2 * cof21
      · dsimp [t1]; linear_combination -2 * c13 + 2 * r13 + 2 * cof13 - 2 * cof31
      · dsimp [t1]; linear_combination 2 * c13 - 2 * r13 - 2 * cof13 + 2 * cof31
      · dsimp [t1]; linear_combination 2 * c23 + 2 * r23 + 2 * cof23 + 2 * cof32
      · dsimp [t1]; linear_combination 2 * c23 + 2 * r23 + 2 * cof23 + 2 * cof32
    · by_cases h2 : 0 < t2
      · refine mk_of ![a13 - a31, a12 + a21, t2, a23 + a32] t2 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · dsimp [t2]; linear_combination c11 + c22 + c33 - 2 * cof11 + 2 * cof22 - 2 * cof33
        · dsimp [t2]; linear_combination c11 - c22 - c33 + 2 * r11 + 2 * cof11 + 2 * cof22 - 2 * cof33
        · dsimp [t2]; linear_combination c11 - c22 + c33 - 2 * r22 + 2 * cof11 + 2 * cof22 + 2 * cof33
        · dsimp [t2]; linear_combination c11 + c22 + 3 * c33 - 2 * r11 - 2 * r22 - 2 * cof11 + 2 * cof22 + 2 * cof33
        · dsimp [t2]; linear_combination 2 * c12 - 2 * r12 + 2 * cof12 - 2 * cof21
        · dsimp [t2]; linear_combination -2 * c12 + 2 * r12 - 2 * cof12 + 2 * cof21
        · dsimp [t2]; linear_combination 2 * c13 + 2 * r13 + 2 * cof13 + 2 * cof31
        · dsimp [t2]; linear_combination 2 * c13 + 2 * r13 + 2 * cof13 + 2 * cof31
        · dsimp [t2]; linear_combination -2 * c23 + 2 * r23 + 2 * cof23 - 2 * cof32
        · dsimp [t2]; linear_combination 2 * c23 - 2 * r23 - 2 * cof23 + 2 * cof32
      · have h3 : 0 < t3 := by linarith
        refine mk_of ![a21 - a12, a13 + a31, a23 + a32, t3] t3 h3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · dsimp [t3]; linear_combination c11 + c22 + c33 - 2 * cof11 - 2 * cof22 + 2 * cof33
        · dsimp [t3]; linear_combination c11 - c22 - c33 + 2 * r11 + 2 * cof11 - 2 * cof22 + 2 * cof33
        · dsimp [t3]; linear_combination -c11 + c22 - c33 + 2 * r22 - 2 * cof11 + 2 * cof22 + 2 * cof33
        · dsimp [t3]; linear_combination -c11 - c22 - 3 * c33 + 2 * r11 + 2 * r22 + 2 * cof11 + 2 * cof22 + 2 * cof33
        · dsimp [t3]; linear_combination 2 * c12 + 2 * r12 + 2 * cof12 + 2 * cof21
        · dsimp [t3]; linear_combination 2 * c12 + 2 * r12 + 2 * cof12 + 2 * cof21
        · dsimp [t3]; linear_combination 2 * c13 - 2 * r13 + 2 * cof13 - 2 * cof31
        · dsimp [t3]; linear_combination -2 * c13 + 2 * r13 - 2 * cof13 + 2 * cof31
        · dsimp [t3]; linear_combination 2 * c23 - 2 * r23 + 2 * cof23 - 2 * cof32
        · dsimp [t3]; linear_combination -2 * c23 + 2 * r23 - 2 * cof23 + 2 * cof32

/-- **Surjectivity of `qMat : S³ × S³ → SO(4)`**. -/
theorem qMat_surj_SO4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hSO : isSO4 M) :
    ∃ p q : Q4, qIsUnit p ∧ qIsUnit q ∧ qMat p q = M := by
  let p₀ : Q4 := fun i => M i 0
  have hp₀ : qIsUnit p₀ := by
    have h := congrFun (congrFun hSO.1 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, one_apply_eq] at h
    exact h
  let R : Matrix (Fin 4) (Fin 4) ℝ := qMat (qConj p₀) qOne * M
  have hSO_p : isSO4 (qMat (qConj p₀) qOne) := isSO4_of_qMat (by rw [qIsUnit, qNormSq_conj]; exact hp₀) qNormSq_one
  have hR_SO : isSO4 R := by
    refine ⟨?_, by rw [Matrix.det_mul, hSO_p.2, hSO.2, mul_one]⟩
    calc Rᵀ * R = Mᵀ * ((qMat (qConj p₀) qOne)ᵀ * qMat (qConj p₀) qOne) * M := by
            simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ * 1 * M := by rw [hSO_p.1]
      _ = 1 := by rw [Matrix.mul_one, hSO.1]
  have hcol0 : ∀ i : Fin 4, R i 0 = if i = 0 then 1 else 0 := by
    intro i
    have hv : (R.mulVec qOne) i = qOne i := by
      show ((qMat (qConj p₀) qOne * M).mulVec (Pi.single 0 1)) i = qOne i
      rw [← Matrix.mulVec_mulVec]
      have hM0 : M.mulVec (Pi.single 0 1) = p₀ := by
        ext j; simp [p₀, Matrix.mulVec_single]
      rw [hM0, qMat_mulVec, qConj_one, qMul_one, qConj_mul_self hp₀]
    have hl : (R.mulVec qOne) i = R i 0 := by
      simp [qOne, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hl] at hv; rw [hv]; fin_cases i <;> simp [qOne]
  obtain ⟨u, hu, hRu⟩ := qMat_surj_SO3 hR_SO hcol0
  refine ⟨qMul p₀ u, u, ?_, hu, ?_⟩
  · show qNormSq (qMul p₀ u) = 1; rw [qNormSq_mul, hp₀, hu, mul_one]
  · have hmul : qMat p₀ qOne * R = M := by
      show qMat p₀ qOne * (qMat (qConj p₀) qOne * M) = M
      rw [← Matrix.mul_assoc, qMat_mul, qMul_conj_self hp₀, qMul_one, qMat_one, Matrix.one_mul]
    rw [← hmul, ← hRu, qMat_mul, qOne_mul]

/-- Unique nearby lift step in `S³ × S³`: if `matFrobSq (qMat p q) M' < 1`, there is a unique
lift `(p', q')` of `M'` with `qDot p p' > 0`, and it satisfies `qDot p p' > 7/8` (and `qDot q q' > 7/8`). -/
lemma qMat_unique_near_lift {p q : Q4} {M' : Matrix (Fin 4) (Fin 4) ℝ}
    (hp : qIsUnit p) (hq : qIsUnit q) (hM' : isSO4 M')
    (hdist : matFrobSq (qMat p q) M' < 1) :
    ∃! pq' : Q4 × Q4,
      qIsUnit pq'.1 ∧ qIsUnit pq'.2 ∧ qMat pq'.1 pq'.2 = M' ∧ 0 < qDot p pq'.1 := by
  obtain ⟨p', q', hp', hq', hEq⟩ := qMat_surj_SO4 hM'
  rw [← hEq, qMat_frobSq hp hq hp' hq'] at hdist
  have hprod : (7 : ℝ) / 8 < qDot p p' * qDot q q' := by linarith
  have hne : qDot p p' ≠ 0 := by intro h0; rw [h0, zero_mul] at hprod; linarith
  have hex : ∃ a b : Q4, qIsUnit a ∧ qIsUnit b ∧ qMat a b = M' ∧ 0 < qDot p a := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-p', -q', by rwa [qIsUnit, qNormSq_neg], by rwa [qIsUnit, qNormSq_neg],
        by rw [qMat_neg, hEq], by rw [qDot_neg_right]; linarith⟩
    · exact ⟨p', q', hp', hq', hEq, hgt⟩
  obtain ⟨a, b, ha, hb, hab, hpos⟩ := hex
  refine ⟨(a, b), ⟨ha, hb, hab, hpos⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd, hcd, hcpos⟩
  have he := (qMat_eq_iff ha hb hc hd).mp (hab.trans hcd.symm)
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [qDot_neg_right] at hcpos; linarith

lemma qMat_near_lift_dot_gt {p q p' q' : Q4}
    (hp : qIsUnit p) (hq : qIsUnit q) (hp' : qIsUnit p') (hq' : qIsUnit q')
    (hdist : matFrobSq (qMat p q) (qMat p' q') < 1 / 2) (hpos : 0 < qDot p p') :
    (15 : ℝ) / 16 < qDot p p' := by
  rw [qMat_frobSq hp hq hp' hq'] at hdist
  have hprod : (15 : ℝ) / 16 < qDot p p' * qDot q q' := by linarith
  have hdq : qDot q q' ≤ 1 := by
    have := qDot_sq_le q q'; rw [hq, hq', mul_one] at this; nlinarith
  nlinarith

/-- Triangle-inequality helper in `ℝ⁴`: `‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖`. -/
private lemma qNorm_sub_le (a b c : Q4) :
    Real.sqrt (qNormSq (a - c)) ≤ Real.sqrt (qNormSq (a - b)) + Real.sqrt (qNormSq (b - c)) := by
  have h1 : 0 ≤ Real.sqrt (qNormSq (a - b)) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (qNormSq (b - c)) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt (qNormSq (a - b)) + Real.sqrt (qNormSq (b - c)))]
  apply Real.sqrt_le_sqrt
  have hcs := qDot_sq_le (a - b) (b - c)
  have hprod : qDot (a - b) (b - c) ≤ Real.sqrt (qNormSq (a - b)) * Real.sqrt (qNormSq (b - c)) := by
    rw [← Real.sqrt_mul (qNormSq_nonneg _)]
    exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  have hsplit : qNormSq (a - c) = qNormSq (a - b) + qNormSq (b - c) + 2 * qDot (a - b) (b - c) := by
    unfold qNormSq qDot; simp; ring
  rw [add_sq, Real.sq_sqrt (qNormSq_nonneg _), Real.sq_sqrt (qNormSq_nonneg _)]
  linarith

/-- **Sub-square commutativity** of discrete `S³ × S³` lifting when all 4 edges have `matFrobSq < 1/2`! -/
lemma qMat_square_commutes {a b c d d' : Q4 × Q4}
    (ha : qIsUnit a.1 ∧ qIsUnit a.2) (hb : qIsUnit b.1 ∧ qIsUnit b.2)
    (hc : qIsUnit c.1 ∧ qIsUnit c.2) (hd : qIsUnit d.1 ∧ qIsUnit d.2)
    (hd' : qIsUnit d'.1 ∧ qIsUnit d'.2)
    (hSame : qMat d.1 d.2 = qMat d'.1 d'.2)
    (hab : matFrobSq (qMat a.1 a.2) (qMat b.1 b.2) < 1 / 2) (hab_p : 0 < qDot a.1 b.1)
    (hac : matFrobSq (qMat a.1 a.2) (qMat c.1 c.2) < 1 / 2) (hac_p : 0 < qDot a.1 c.1)
    (hbd : matFrobSq (qMat b.1 b.2) (qMat d.1 d.2) < 1 / 2) (hbd_p : 0 < qDot b.1 d.1)
    (hcd' : matFrobSq (qMat c.1 c.2) (qMat d'.1 d'.2) < 1 / 2) (hcd'_p : 0 < qDot c.1 d'.1) :
    d = d' := by
  have step_norm : ∀ {x y : Q4 × Q4}, qIsUnit x.1 ∧ qIsUnit x.2 → qIsUnit y.1 ∧ qIsUnit y.2 →
      matFrobSq (qMat x.1 x.2) (qMat y.1 y.2) < 1 / 2 → 0 < qDot x.1 y.1 →
      Real.sqrt (qNormSq (x.1 - y.1)) < 1 / 2 := by
    intro x y hx hy hfr hpos
    have hgt := qMat_near_lift_dot_gt hx.1 hx.2 hy.1 hy.2 hfr hpos
    have hsq : qNormSq (x.1 - y.1) < (1 / 2 : ℝ) ^ 2 := by
      rw [qDot_sub_self, hx.1, hy.1]; linarith
    have : Real.sqrt (qNormSq (x.1 - y.1)) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (qNormSq_nonneg _) hsq
    simpa using this
  have h1 := step_norm ha hb hab hab_p
  have h2 := step_norm ha hc hac hac_p
  have h3 := step_norm hb hd hbd hbd_p
  have h4 := step_norm hc hd' hcd' hcd'_p
  have hrev1 : Real.sqrt (qNormSq (d.1 - b.1)) < 1 / 2 := by
    rwa [show d.1 - b.1 = -(b.1 - d.1) by abel, qNormSq_neg]
  have hrev2 : Real.sqrt (qNormSq (b.1 - a.1)) < 1 / 2 := by
    rwa [show b.1 - a.1 = -(a.1 - b.1) by abel, qNormSq_neg]
  have htot : Real.sqrt (qNormSq (d.1 - d'.1)) < 2 := by
    have t1 := qNorm_sub_le d.1 b.1 a.1
    have t2 := qNorm_sub_le d.1 a.1 c.1
    have t3 := qNorm_sub_le d.1 c.1 d'.1
    linarith
  rcases (qMat_eq_iff hd.1 hd.2 hd'.1 hd'.2).mp hSame with ⟨h1e, h2e⟩ | ⟨h1e, h2e⟩
  · exact Prod.ext h1e.symm h2e.symm
  · have h2eq : Real.sqrt (qNormSq (d.1 - d'.1)) = 2 := by
      rw [h1e, sub_neg_eq_add]
      have : qNormSq (d.1 + d.1) = 4 := by
        have h1 : d.1 0 * d.1 0 + d.1 1 * d.1 1 + d.1 2 * d.1 2 + d.1 3 * d.1 3 = 1 := hd.1
        simp only [qNormSq, qDot, Pi.add_apply]; linarith
      rw [this, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith

/-- Existence and uniqueness of a discrete lift in `S³ × S³` along any path `M : Fin (N + 1) → SO(4)`
with adjacent `matFrobSq < 1/2`. -/
lemma qMat_path_lift_exists {N : ℕ} (M : Fin (N + 1) → Matrix (Fin 4) (Fin 4) ℝ)
    (hSO : ∀ i, isSO4 (M i))
    (hstep : ∀ i : Fin N, matFrobSq (M i.castSucc) (M i.succ) < 1 / 2)
    (L₀ : Q4 × Q4) (hL₀ : qIsUnit L₀.1 ∧ qIsUnit L₀.2 ∧ qMat L₀.1 L₀.2 = M 0) :
    ∃ L : Fin (N + 1) → Q4 × Q4,
      L 0 = L₀ ∧
      (∀ i, qIsUnit (L i).1 ∧ qIsUnit (L i).2 ∧ qMat (L i).1 (L i).2 = M i) ∧
      (∀ i : Fin N, 0 < qDot (L i.castSucc).1 (L i.succ).1) := by
  induction N with
  | zero =>
    refine ⟨fun _ => L₀, rfl, fun i => by fin_cases i; exact hL₀, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨Lprev, h0, hok, hdot⟩ :=
      ih (fun i => M i.castSucc) (fun i => hSO i.castSucc) (fun i => hstep i.castSucc) hL₀
    let last := Lprev ⟨n, Nat.lt_succ_self n⟩
    have hlast := hok ⟨n, Nat.lt_succ_self n⟩
    have hfr : matFrobSq (qMat last.1 last.2) (M ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) < 1 := by
      rw [hlast.2.2]
      exact (hstep ⟨n, Nat.lt_succ_self n⟩).trans (by norm_num)
    obtain ⟨nxt, hnxt, -⟩ := qMat_unique_near_lift hlast.1 hlast.2.1 (hSO _) hfr
    let L : Fin (n + 2) → Q4 × Q4 := fun i =>
      if h : i.1 ≤ n then Lprev ⟨i.1, Nat.lt_succ_of_le h⟩ else nxt
    refine ⟨L, by simp [L, h0], fun i => ?_, fun i => ?_⟩
    · dsimp only [L]; split_ifs with h
      · exact hok ⟨i.1, Nat.lt_succ_of_le h⟩
      · have hi : i = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.lt_of_not_ge h))
        subst hi; exact ⟨hnxt.1, hnxt.2.1, hnxt.2.2.1⟩
    · dsimp only [L]
      have hle1 : i.castSucc.1 ≤ n := by simp [Fin.val_castSucc]; exact Nat.lt_succ_iff.mp i.2
      simp only [hle1, dite_true]
      by_cases hle2 : i.succ.1 ≤ n
      · simp only [hle2, dite_true]
        have hlt : i.1 < n := by simp [Fin.val_succ] at hle2; omega
        exact hdot ⟨i.1, hlt⟩
      · simp only [hle2, dite_false]
        have hi : i.1 = n := by simp [Fin.val_succ] at hle2; have := i.2; omega
        change 0 < qDot (Lprev ⟨i.1, Nat.lt_succ_of_le hle1⟩).1 nxt.1
        have heq : (⟨i.1, Nat.lt_succ_of_le hle1⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        rw [heq]; exact hnxt.2.2.2

/-- Uniqueness of discrete lifts in `S³ × S³`. -/
lemma qMat_path_lift_unique {N : ℕ} {M : Fin (N + 1) → Matrix (Fin 4) (Fin 4) ℝ}
    {L₁ L₂ : Fin (N + 1) → Q4 × Q4}
    (h0 : L₁ 0 = L₂ 0)
    (hok₁ : ∀ i, qIsUnit (L₁ i).1 ∧ qIsUnit (L₁ i).2 ∧ qMat (L₁ i).1 (L₁ i).2 = M i)
    (hok₂ : ∀ i, qIsUnit (L₂ i).1 ∧ qIsUnit (L₂ i).2 ∧ qMat (L₂ i).1 (L₂ i).2 = M i)
    (hd₁ : ∀ i : Fin N, 0 < qDot (L₁ i.castSucc).1 (L₁ i.succ).1)
    (hd₂ : ∀ i : Fin N, 0 < qDot (L₂ i.castSucc).1 (L₂ i.succ).1) :
    ∀ i, L₁ i = L₂ i := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact h0
  | succ m ih =>
    have hprev : L₁ ⟨m, by omega⟩ = L₂ ⟨m, by omega⟩ := ih (by omega)
    let j : Fin N := ⟨m, by omega⟩
    have hm1 := hok₁ j.succ
    have hm2 := hok₂ j.succ
    rcases (qMat_eq_iff hm1.1 hm1.2.1 hm2.1 hm2.2.1).mp (hm1.2.2.trans hm2.2.2.symm) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1.symm h2.symm
    · have hp1 := hd₁ j
      have hp2 := hd₂ j
      have : L₁ j.castSucc = L₂ j.castSucc := hprev
      rw [← this, h1, qDot_neg_right] at hp2
      linarith

/-- Discrete lift along the boundary of any `N × N` grid in `SO(4)` with edge `matFrobSq < 1/2`:
lifting bottom-then-right equals lifting left-then-top! -/
lemma qMat_grid_lift_closed {R C : ℕ}
    (G : Fin (R + 1) → Fin (C + 1) → Matrix (Fin 4) (Fin 4) ℝ)
    (hSO : ∀ r c, isSO4 (G r c))
    (hH : ∀ r (c : Fin C), matFrobSq (G r c.castSucc) (G r c.succ) < 1 / 2)
    (hV : ∀ (r : Fin R) c, matFrobSq (G r.castSucc c) (G r.succ c) < 1 / 2)
    (L₀ : Q4 × Q4) (hL₀ : qIsUnit L₀.1 ∧ qIsUnit L₀.2 ∧ qMat L₀.1 L₀.2 = G 0 0) :
    ∃ L : Fin (R + 1) → Fin (C + 1) → Q4 × Q4,
      L 0 0 = L₀ ∧
      (∀ r c, qIsUnit (L r c).1 ∧ qIsUnit (L r c).2 ∧ qMat (L r c).1 (L r c).2 = G r c) ∧
      (∀ r (c : Fin C), 0 < qDot (L r c.castSucc).1 (L r c.succ).1) ∧
      (∀ (r : Fin R) c, 0 < qDot (L r.castSucc c).1 (L r.succ c).1) := by
  -- Lift the left column `c = 0` vertically, then each row horizontally!
  obtain ⟨Lcol, hcol0, hcol_ok, hcol_dot⟩ :=
    qMat_path_lift_exists (fun r => G r 0) (fun r => hSO r 0) (fun r => hV r 0) L₀ hL₀
  choose Lrow hrow0 hrow_ok hrow_dot using fun r =>
    qMat_path_lift_exists (fun c => G r c) (fun c => hSO r c) (fun c => hH r c)
      (Lcol r) (hcol_ok r)
  refine ⟨Lrow, by rw [hrow0, hcol0], hrow_ok, hrow_dot, ?_⟩
  intro r ⟨c, hc⟩
  induction c with
  | zero =>
    show 0 < qDot (Lrow r.castSucc 0).1 (Lrow r.succ 0).1
    rw [hrow0, hrow0]; exact hcol_dot r
  | succ m ih =>
    let j : Fin C := ⟨m, by omega⟩
    have hv_prev : 0 < qDot (Lrow r.castSucc j.castSucc).1 (Lrow r.succ j.castSucc).1 := ih (by omega)
    have hfr_v : matFrobSq (qMat (Lrow r.castSucc j.succ).1 (Lrow r.castSucc j.succ).2)
        (G r.succ j.succ) < 1 := by
      rw [(hrow_ok r.castSucc j.succ).2.2]; exact (hV r j.succ).trans (by norm_num)
    obtain ⟨d', hd', -⟩ := qMat_unique_near_lift
      (hrow_ok r.castSucc j.succ).1 (hrow_ok r.castSucc j.succ).2.1 (hSO r.succ j.succ) hfr_v
    have hcomm : Lrow r.succ j.succ = d' :=
      qMat_square_commutes
        ⟨(hrow_ok r.castSucc j.castSucc).1, (hrow_ok r.castSucc j.castSucc).2.1⟩
        ⟨(hrow_ok r.succ j.castSucc).1, (hrow_ok r.succ j.castSucc).2.1⟩
        ⟨(hrow_ok r.castSucc j.succ).1, (hrow_ok r.castSucc j.succ).2.1⟩
        ⟨(hrow_ok r.succ j.succ).1, (hrow_ok r.succ j.succ).2.1⟩
        ⟨hd'.1, hd'.2.1⟩
        ((hrow_ok r.succ j.succ).2.2.trans hd'.2.2.1.symm)
        (by rw [(hrow_ok _ _).2.2, (hrow_ok _ _).2.2]; exact hV r j.castSucc) hv_prev
        (by rw [(hrow_ok _ _).2.2, (hrow_ok _ _).2.2]; exact hH r.castSucc j) (hrow_dot r.castSucc j)
        (by rw [(hrow_ok _ _).2.2, (hrow_ok _ _).2.2]; exact hH r.succ j) (hrow_dot r.succ j)
        (by rw [(hrow_ok _ _).2.2, hd'.2.2.1]; exact hV r j.succ) hd'.2.2.2
    show 0 < qDot (Lrow r.castSucc j.succ).1 (Lrow r.succ j.succ).1
    rw [hcomm]; exact hd'.2.2.2

/-- Rotation in the `(2, 3)` normal plane `diag(I₂, R(θ))`. -/
def rot23Mat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, Real.cos θ, -Real.sin θ],
    ![0, 0, Real.sin θ, Real.cos θ]]

/-- Explicit unit-quaternion lift `c(θ) = (cos(θ/2), sin(θ/2), 0, 0)` of `rot23Mat θ`! -/
def rot23Quat (θ : ℝ) : Q4 := ![Real.cos (θ / 2), Real.sin (θ / 2), 0, 0]

lemma rot23Quat_unit (θ : ℝ) : qIsUnit (rot23Quat θ) := by
  unfold qIsUnit qNormSq qDot rot23Quat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

lemma qMat_rot23Quat (θ : ℝ) : qMat (rot23Quat θ) (rot23Quat θ) = rot23Mat θ := by
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
  have h1 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qMat, qMul, qConj, rot23Quat, rot23Mat] <;>
    nlinarith [hc, hs, h1]

lemma rot23Mat_isSO4 (θ : ℝ) : isSO4 (rot23Mat θ) := by
  rw [← qMat_rot23Quat θ]; exact isSO4_of_qMat (rot23Quat_unit θ) (rot23Quat_unit θ)

lemma rot23Quat_zero : rot23Quat 0 = qOne := by
  ext i; fin_cases i <;> simp [rot23Quat, qOne]

lemma rot23Quat_odd_two_pi {m : ℤ} (hm : Odd m) :
    rot23Quat (2 * Real.pi * (m : ℝ)) = -qOne := by
  obtain ⟨k, rfl⟩ := hm
  have harg : 2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ) / 2 = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have hc : Real.cos (2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ) / 2) = -1 := by
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  have hs : Real.sin (2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ) / 2) = 0 := by
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi]
  push_cast at hc hs
  ext i; fin_cases i
  · show Real.cos _ = -1; push_cast; exact hc
  · show Real.sin _ = -(0 : ℝ); rw [neg_zero]; push_cast; exact hs
  · simp [rot23Quat, qOne]
  · simp [rot23Quat, qOne]

private lemma continuous_matEntry (i j : Fin 4) :
    Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma so4_grid_contradiction {N : ℕ} (hNpos : 0 < N)
    (G : Fin (N + 1) → Fin (N + 1) → Matrix (Fin 4) (Fin 4) ℝ)
    (hSO : ∀ r s, isSO4 (G r s))
    (hH_e : ∀ r (s : Fin N), matFrobSq (G r s.castSucc) (G r s.succ) < 1 / 2)
    (hV_e : ∀ (r : Fin N) s, matFrobSq (G r.castSucc s) (G r.succ s) < 1 / 2)
    (hbot : ∀ s, G 0 s = G 0 0)
    (hcol_same : ∀ r, G r ⟨N, Nat.lt_succ_self N⟩ = G r 0)
    (α : ℝ → ℝ) {m : ℤ} (hm : Odd m) (hα0 : α 0 = 0) (hα1 : α 1 = 2 * Real.pi * (m : ℝ))
    (htop : ∀ s : Fin (N + 1), G ⟨N, Nat.lt_succ_self N⟩ s = rot23Mat (α ((s.1 : ℝ) / N)))
    (hα_step : ∀ s : Fin N, |α ((s.castSucc.1 : ℝ) / N) - α ((s.succ.1 : ℝ) / N)| < Real.pi / 2) :
    False := by
  obtain ⟨p₀, q₀, hp₀, hq₀, hEq₀⟩ := qMat_surj_SO4 (hSO 0 0)
  obtain ⟨Lg, hLg0, hLg_ok, hLg_H, hLg_V⟩ :=
    qMat_grid_lift_closed G hSO hH_e hV_e (p₀, q₀) ⟨hp₀, hq₀, hEq₀⟩
  have hbot_eq : ∀ s, Lg 0 s = (p₀, q₀) :=
    qMat_path_lift_unique hLg0 (hLg_ok 0)
      (fun s => ⟨hp₀, hq₀, hEq₀.trans (hbot s).symm⟩)
      (hLg_H 0) (fun _ => by rw [show qDot p₀ p₀ = 1 from hp₀]; norm_num)
  have htop_closed : Lg ⟨N, Nat.lt_succ_self N⟩ ⟨N, Nat.lt_succ_self N⟩ =
      Lg ⟨N, Nat.lt_succ_self N⟩ 0 :=
    qMat_path_lift_unique (by rw [hbot_eq, hbot_eq])
      (fun r => ⟨(hLg_ok r _).1, (hLg_ok r _).2.1, (hLg_ok r _).2.2.trans (hcol_same r)⟩)
      (fun r => hLg_ok r 0) (fun r => hLg_V r _) (fun r => hLg_V r 0) ⟨N, Nat.lt_succ_self N⟩
  let L_exp : Fin (N + 1) → Q4 × Q4 := fun s => (rot23Quat (α ((s.1 : ℝ) / N)), rot23Quat (α ((s.1 : ℝ) / N)))
  have hLexp_ok : ∀ s, qIsUnit (L_exp s).1 ∧ qIsUnit (L_exp s).2 ∧
      qMat (L_exp s).1 (L_exp s).2 = G ⟨N, Nat.lt_succ_self N⟩ s := fun s =>
    ⟨rot23Quat_unit _, rot23Quat_unit _, (qMat_rot23Quat _).trans (htop s).symm⟩
  have hLexp_dot : ∀ s : Fin N, 0 < qDot (L_exp s.castSucc).1 (L_exp s.succ).1 := by
    intro s
    have hcos : qDot (rot23Quat (α ((s.castSucc.1 : ℝ) / N))) (rot23Quat (α ((s.succ.1 : ℝ) / N))) =
        Real.cos ((α ((s.castSucc.1 : ℝ) / N) - α ((s.succ.1 : ℝ) / N)) / 2) := by
      unfold qDot rot23Quat
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
      rw [show (α ((s.castSucc.1 : ℝ) / N) - α ((s.succ.1 : ℝ) / N)) / 2 =
          α ((s.castSucc.1 : ℝ) / N) / 2 - α ((s.succ.1 : ℝ) / N) / 2 by ring, Real.cos_sub]
    change 0 < qDot (rot23Quat (α ((s.castSucc.1 : ℝ) / N))) (rot23Quat (α ((s.succ.1 : ℝ) / N)))
    rw [hcos]
    apply Real.cos_pos_of_mem_Ioo
    have := abs_lt.mp (hα_step s)
    exact ⟨by linarith, by linarith⟩
  have hLexp_closed : L_exp ⟨N, Nat.lt_succ_self N⟩ = L_exp 0 := by
    have htop0 := hLg_ok ⟨N, Nat.lt_succ_self N⟩ 0
    have hE0 := hLexp_ok 0
    rcases (qMat_eq_iff htop0.1 htop0.2.1 hE0.1 hE0.2.1).mp (htop0.2.2.trans hE0.2.2.symm) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hall := qMat_path_lift_unique (Prod.ext h1 h2)
        hLexp_ok (hLg_ok ⟨N, Nat.lt_succ_self N⟩) hLexp_dot (hLg_H ⟨N, Nat.lt_succ_self N⟩)
      rw [hall _, hall 0, htop_closed]
    · let Lneg : Fin (N + 1) → Q4 × Q4 :=
        fun s => (-(Lg ⟨N, Nat.lt_succ_self N⟩ s).1, -(Lg ⟨N, Nat.lt_succ_self N⟩ s).2)
      have hall := qMat_path_lift_unique (L₁ := L_exp) (L₂ := Lneg) (Prod.ext h1 h2)
        hLexp_ok (fun s => ⟨by show qNormSq (-(Lg _ s).1) = 1; rw [qNormSq_neg]; exact (hLg_ok _ s).1,
          by show qNormSq (-(Lg _ s).2) = 1; rw [qNormSq_neg]; exact (hLg_ok _ s).2.1,
          by show qMat (-(Lg _ s).1) (-(Lg _ s).2) = _; rw [qMat_neg]; exact (hLg_ok _ s).2.2⟩)
        hLexp_dot (fun s => by
          show 0 < qDot (-(Lg _ s.castSucc).1) (-(Lg _ s.succ).1)
          rw [qDot_neg_right, qDot_comm, qDot_neg_right, neg_neg, qDot_comm]
          exact hLg_H _ s)
      rw [hall _, hall 0]
      show (-(Lg ⟨N, _⟩ ⟨N, _⟩).1, -(Lg ⟨N, _⟩ ⟨N, _⟩).2) = (-(Lg ⟨N, _⟩ 0).1, -(Lg ⟨N, _⟩ 0).2)
      rw [htop_closed]
  have h0eq : (L_exp ⟨N, Nat.lt_succ_self N⟩).1 0 = (L_exp 0).1 0 :=
    congrArg (fun x : Q4 × Q4 => x.1 0) hLexp_closed
  have hL : (L_exp ⟨N, Nat.lt_succ_self N⟩).1 0 = -1 := by
    change rot23Quat (α ((N : ℝ) / N)) 0 = -1
    rw [div_self (Nat.cast_ne_zero.mpr hNpos.ne'), hα1, rot23Quat_odd_two_pi hm]
    simp [qOne]
  have hR : (L_exp 0).1 0 = 1 := by
    change rot23Quat (α (((0 : Fin (N + 1)).1 : ℝ) / N)) 0 = 1
    rw [Fin.val_zero, Nat.cast_zero, zero_div, hα0, rot23Quat_zero]
    simp [qOne]
  linarith

private lemma so4_mat_unif_mesh
    (K : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    ∃ dK > 0, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, dist p q < dK →
      matFrobSq (K p.1 p.2) (K q.1 q.2) < 1 / 2 := by
  have hent : ∀ i j : Fin 4, ∃ d > 0, ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, dist p q < d →
      |K p.1 p.2 i j - K q.1 q.2 i j| < 1 / 8 := by
    intro i j
    have hcij := (continuous_matEntry i j).comp_continuousOn hK_c
    exact Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcij) (1 / 8) (by norm_num)
  choose d_ij hd_pos hd_bd using hent
  refine ⟨(Finset.univ : Finset (Fin 4 × Fin 4)).inf' Finset.univ_nonempty (fun p => d_ij p.1 p.2),
    (Finset.lt_inf'_iff _).mpr fun p _ => hd_pos p.1 p.2, ?_⟩
  intro p hp q hq hdpq
  unfold matFrobSq
  have hterm : ∀ i j : Fin 4, (K p.1 p.2 i j - K q.1 q.2 i j) ^ 2 < 1 / 64 := by
    intro i j
    have hle := Finset.inf'_le (f := fun x : Fin 4 × Fin 4 => d_ij x.1 x.2) (Finset.mem_univ (i, j))
    nlinarith [abs_lt.mp (hd_bd i j p hp q hq (hdpq.trans_le hle))]
  have hsum : ∀ i : Fin 4, ∑ j : Fin 4, (K p.1 p.2 i j - K q.1 q.2 i j) ^ 2 < 1 / 16 := by
    intro i; simp only [Fin.sum_univ_four]; linarith [hterm i 0, hterm i 1, hterm i 2, hterm i 3]
  simp only [Fin.sum_univ_four] at hsum ⊢
  linarith [hsum 0, hsum 1, hsum 2, hsum 3]

private lemma so4_single_odd_rot23_false
    (K : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hK_SO : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, isSO4 (K r s))
    (hK_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1, K 0 s = K 0 0)
    (hK_per : ∀ r ∈ Set.Icc (0 : ℝ) 1, K r 1 = K r 0)
    (α : ℝ → ℝ) (hα_c : ContinuousOn α (Set.Icc 0 1))
    {m : ℤ} (hm : Odd m) (hα0 : α 0 = 0) (hα1 : α 1 = 2 * Real.pi * (m : ℝ))
    (hK_top : ∀ s ∈ Set.Icc (0 : ℝ) 1, K 1 s = rot23Mat (α s)) :
    False := by
  obtain ⟨dK, hdK0, hfr_bd⟩ := so4_mat_unif_mesh K hK_c
  obtain ⟨δ, hδ0, hδ_bd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hα_c) (Real.pi / 2) (by positivity)
  obtain ⟨d, hd0, hd_dK, hd_δ⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ dK ∧ d ≤ δ :=
    ⟨min dK δ, lt_min hdK0 hδ0, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
  have hNpos : 0 < N := by
    by_contra h0; push Not at h0
    have : N = 0 := Nat.eq_zero_of_le_zero h0
    subst this; simp at hN; linarith [div_pos zero_lt_one hd0]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hinv_lt : (1 : ℝ) / N < d := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hd0] at hN; linarith
  obtain ⟨t, ht_eq⟩ : ∃ t : Fin (N + 1) → ℝ, ∀ k : Fin (N + 1), t k = (k.1 : ℝ) / N :=
    ⟨fun k => (k.1 : ℝ) / N, fun _ => rfl⟩
  have ht0 : t 0 = 0 := by rw [ht_eq, Fin.val_zero, Nat.cast_zero, zero_div]
  have htN : t ⟨N, Nat.lt_succ_self N⟩ = 1 := by rw [ht_eq]; exact div_self hNne
  have hmemI : ∀ k : Fin (N + 1), t k ∈ Set.Icc (0 : ℝ) 1 := fun k => by
    rw [ht_eq]
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN0.le,
      (div_le_one hN0).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩
  have hstep_dist : ∀ k : Fin N, |t k.castSucc - t k.succ| < d := fun k => by
    rw [ht_eq, ht_eq]
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hsub : ((k.castSucc.1 : ℝ) / N) - ((k.succ.1 : ℝ) / N) = -(1 / (N : ℝ)) := by
      simp [Fin.val_castSucc, Fin.val_succ]; ring
    rw [hsub, abs_neg, abs_of_pos (div_pos zero_lt_one hN0)]; exact hinv_lt
  have hG_bot : ∀ s : Fin (N + 1), K (t 0) (t s) = K (t 0) (t 0) := fun s => by
    rw [ht0]; exact hK_bot (t s) (hmemI s)
  have hG_col : ∀ r : Fin (N + 1), K (t r) (t ⟨N, Nat.lt_succ_self N⟩) = K (t r) (t 0) := fun r => by
    rw [htN, ht0]; exact hK_per (t r) (hmemI r)
  have hG_top : ∀ s : Fin (N + 1),
      K (t ⟨N, Nat.lt_succ_self N⟩) (t s) = rot23Mat (α ((s.1 : ℝ) / N)) := fun s => by
    rw [htN, ← ht_eq s]; exact hK_top (t s) (hmemI s)
  have hα_step : ∀ s : Fin N,
      |α ((s.castSucc.1 : ℝ) / N) - α ((s.succ.1 : ℝ) / N)| < Real.pi / 2 := fun s => by
    rw [← ht_eq s.castSucc, ← ht_eq s.succ, ← Real.dist_eq]
    exact hδ_bd (t s.castSucc) (hmemI s.castSucc) (t s.succ) (hmemI s.succ)
      (by rw [Real.dist_eq]; exact (hstep_dist s).trans_le hd_δ)
  exact so4_grid_contradiction hNpos (fun r s => K (t r) (t s))
    (fun r s => hK_SO (t r) (hmemI r) (t s) (hmemI s))
    (fun r s => hfr_bd (t r, t s.castSucc) ⟨hmemI r, hmemI s.castSucc⟩
      (t r, t s.succ) ⟨hmemI r, hmemI s.succ⟩ (by
        rw [Prod.dist_eq]
        exact max_lt (by rw [dist_self]; exact hdK0)
          (by rw [Real.dist_eq]; exact (hstep_dist s).trans_le hd_dK)))
    (fun r s => hfr_bd (t r.castSucc, t s) ⟨hmemI r.castSucc, hmemI s⟩
      (t r.succ, t s) ⟨hmemI r.succ, hmemI s⟩ (by
        rw [Prod.dist_eq]
        exact max_lt (by rw [Real.dist_eq]; exact (hstep_dist r).trans_le hd_dK)
          (by rw [dist_self]; exact hdK0)))
    hG_bot hG_col α hm hα0 hα1 hG_top hα_step

/-- **Pure `SO(4)` Parity Theorem (`audit_so4_odd_rot23_not_nullhomotopic`)**:
If `Q : [0,1] → SO(4)` is nullhomotopic as a loop (`H₁` on `[0,1]²`) and `α : ℝ → ℝ` is continuous
with `α 0 = 0` and `α 1 = 2πm` (`Odd m`), then `s ↦ Q s * rot23Mat (α s)` CANNOT be nullhomotopic
in `SO(4)`! -/
theorem audit_so4_odd_rot23_not_nullhomotopic
    (H₁ H₂ : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hH₁_c : ContinuousOn (fun p : ℝ × ℝ => H₁ p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hH₁_SO : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, isSO4 (H₁ r s))
    (hH₁_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1, H₁ 0 s = H₁ 0 0)
    (hH₁_per : ∀ r ∈ Set.Icc (0 : ℝ) 1, H₁ r 1 = H₁ r 0)
    (hH₂_c : ContinuousOn (fun p : ℝ × ℝ => H₂ p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hH₂_SO : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, isSO4 (H₂ r s))
    (hH₂_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1, H₂ 0 s = H₂ 0 0)
    (hH₂_per : ∀ r ∈ Set.Icc (0 : ℝ) 1, H₂ r 1 = H₂ r 0)
    (α : ℝ → ℝ) (hα_c : ContinuousOn α (Set.Icc 0 1))
    {m : ℤ} (hm : Odd m) (hα0 : α 0 = 0) (hα1 : α 1 = 2 * Real.pi * (m : ℝ))
    (hTop : ∀ s ∈ Set.Icc (0 : ℝ) 1, H₂ 1 s = H₁ 1 s * rot23Mat (α s)) :
    False := by
  refine so4_single_odd_rot23_false (fun r s => (H₁ r s)ᵀ * H₂ r s) ?_ ?_ ?_ ?_ α hα_c hm hα0 hα1 ?_
  · refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have heq : (fun p : ℝ × ℝ => ((H₁ p.1 p.2)ᵀ * H₂ p.1 p.2) i j) =
        fun p => ∑ t : Fin 4, H₁ p.1 p.2 t i * H₂ p.1 p.2 t j := by
      ext p; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    exact continuousOn_finsetSum _ fun t _ =>
      ((continuous_matEntry t i).comp_continuousOn hH₁_c).mul
        ((continuous_matEntry t j).comp_continuousOn hH₂_c)
  · intro r hr s hs
    have h1 := hH₁_SO r hr s hs
    have h2 := hH₂_SO r hr s hs
    have h1T : H₁ r s * (H₁ r s)ᵀ = 1 := mul_eq_one_comm.mp h1.1
    refine ⟨?_, by rw [Matrix.det_mul, Matrix.det_transpose, h1.2, h2.2, mul_one]⟩
    calc ((H₁ r s)ᵀ * H₂ r s)ᵀ * ((H₁ r s)ᵀ * H₂ r s)
        = (H₂ r s)ᵀ * (H₁ r s * (H₁ r s)ᵀ) * H₂ r s := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (H₂ r s)ᵀ * 1 * H₂ r s := by rw [h1T]
      _ = 1 := by rw [Matrix.mul_one, h2.1]
  · intro s hs; rw [hH₁_bot s hs, hH₂_bot s hs]
  · intro r hr; rw [hH₁_per r hr, hH₂_per r hr]
  · intro s hs
    rw [hTop s hs, ← Matrix.mul_assoc, (hH₁_SO 1 ⟨zero_le_one, le_rfl⟩ s hs).1, Matrix.one_mul]

end QuaternionDoubleCover

section GramSchmidtGL4

/-- Standard 4D Euclidean Gram-Schmidt orthonormalization on columns of `M : Matrix (Fin 4) (Fin 4) ℝ`,
producing `Q ∈ SO(4)` whenever `M.det > 0`, continuously on `{M | M.det > 0}`! -/
def gsCol0 (M : Matrix (Fin 4) (Fin 4) ℝ) : Q4 := fun i => M i 0
def gsQ0 (M : Matrix (Fin 4) (Fin 4) ℝ) : Q4 :=
  fun i => gsCol0 M i / Real.sqrt (qNormSq (gsCol0 M))

def gsCol1 (M : Matrix (Fin 4) (Fin 4) ℝ) : Q4 :=
  fun i => M i 1 - qDot (fun j => M j 1) (gsQ0 M) * gsQ0 M i
def gsQ1 (M : Matrix (Fin 4) (Fin 4) ℝ) : Q4 :=
  fun i => gsCol1 M i / Real.sqrt (qNormSq (gsCol1 M))

def gsCol2 (M : Matrix (Fin 4) (Fin 4) ℝ) : Q4 :=
  fun i => M i 2 - qDot (fun j => M j 2) (gsQ0 M) * gsQ0 M i
                 - qDot (fun j => M j 2) (gsQ1 M) * gsQ1 M i
def gsQ2 (M : Matrix (Fin 4) (Fin 4) ℝ) : Q4 :=
  fun i => gsCol2 M i / Real.sqrt (qNormSq (gsCol2 M))

def gsCol3 (M : Matrix (Fin 4) (Fin 4) ℝ) : Q4 :=
  fun i => M i 3 - qDot (fun j => M j 3) (gsQ0 M) * gsQ0 M i
                 - qDot (fun j => M j 3) (gsQ1 M) * gsQ1 M i
                 - qDot (fun j => M j 3) (gsQ2 M) * gsQ2 M i
def gsQ3 (M : Matrix (Fin 4) (Fin 4) ℝ) : Q4 :=
  fun i => gsCol3 M i / Real.sqrt (qNormSq (gsCol3 M))

def gsMat (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => match j with
    | 0 => gsQ0 M i
    | 1 => gsQ1 M i
    | 2 => gsQ2 M i
    | 3 => gsQ3 M i

private lemma qNormSq_pos_of_ne_zero {v : Q4} (hv : v ≠ 0) : 0 < qNormSq v := by
  refine lt_of_le_of_ne (qNormSq_nonneg v) (fun h0 => hv ?_)
  ext i; fin_cases i <;>
    (simp only [qNormSq, qDot] at h0; simp; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1),
      sq_nonneg (v 2), sq_nonneg (v 3)])

private lemma gs_cols_pos {M : Matrix (Fin 4) (Fin 4) ℝ} (hdet : M.det ≠ 0) :
    0 < qNormSq (gsCol0 M) ∧ 0 < qNormSq (gsCol1 M) ∧
    0 < qNormSq (gsCol2 M) ∧ 0 < qNormSq (gsCol3 M) := by
  have hlin : LinearIndependent ℝ (fun j : Fin 4 => fun i : Fin 4 => M i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : M.mulVec c = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc i
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec c := (Matrix.one_mulVec c).symm
        _ = (M⁻¹ * M).mulVec c := by rw [hinv]
        _ = M⁻¹.mulVec (M.mulVec c) := (Matrix.mulVec_mulVec c M⁻¹ M).symm
        _ = M⁻¹.mulVec 0 := by rw [hmul]
        _ = 0 := Matrix.mulVec_zero _
    intro i; exact congrFun hc0 i
  have h0 : gsCol0 M ≠ 0 := hlin.ne_zero 0
  have hn0 : 0 < qNormSq (gsCol0 M) := qNormSq_pos_of_ne_zero h0
  have hs0 : 0 < Real.sqrt (qNormSq (gsCol0 M)) := Real.sqrt_pos.mpr hn0
  have h1 : gsCol1 M ≠ 0 := by
    intro heq
    let c0 := -(qDot (fun j => M j 1) (gsQ0 M) / Real.sqrt (qNormSq (gsCol0 M)))
    have hdep : ∑ j : Fin 4, (![c0, 1, 0, 0] j) • (fun i => M i j) = 0 := by
      ext i; simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, zero_mul, add_zero]
      have hi := congrFun heq i
      simp only [gsCol1, gsQ0, gsCol0, Pi.zero_apply] at hi
      dsimp only [c0]; field_simp [hs0.ne'] at hi ⊢; linarith
    have := Fintype.linearIndependent_iff.mp hlin ![c0, 1, 0, 0] hdep 1
    simp at this
  have hn1 : 0 < qNormSq (gsCol1 M) := qNormSq_pos_of_ne_zero h1
  have hs1 : 0 < Real.sqrt (qNormSq (gsCol1 M)) := Real.sqrt_pos.mpr hn1
  have h2 : gsCol2 M ≠ 0 := by
    intro heq
    let α1 := qDot (fun j => M j 2) (gsQ1 M) / Real.sqrt (qNormSq (gsCol1 M))
    let α0 := qDot (fun j => M j 2) (gsQ0 M) / Real.sqrt (qNormSq (gsCol0 M))
    let β0 := qDot (fun j => M j 1) (gsQ0 M) / Real.sqrt (qNormSq (gsCol0 M))
    have hdep : ∑ j : Fin 4, (![α1 * β0 - α0, -α1, 1, 0] j) • (fun i => M i j) = 0 := by
      ext i; simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, zero_mul, add_zero]
      have hi := congrFun heq i
      simp only [gsCol2, gsQ1, gsCol1, gsQ0, gsCol0, Pi.zero_apply] at hi
      dsimp only [α1, α0, β0]; field_simp [hs0.ne', hs1.ne'] at hi ⊢; linarith
    have := Fintype.linearIndependent_iff.mp hlin ![α1 * β0 - α0, -α1, 1, 0] hdep 2
    simp at this
  have hn2 : 0 < qNormSq (gsCol2 M) := qNormSq_pos_of_ne_zero h2
  have hs2 : 0 < Real.sqrt (qNormSq (gsCol2 M)) := Real.sqrt_pos.mpr hn2
  have h3 : gsCol3 M ≠ 0 := by
    intro heq
    let γ2 := qDot (fun j => M j 3) (gsQ2 M) / Real.sqrt (qNormSq (gsCol2 M))
    let γ1 := qDot (fun j => M j 3) (gsQ1 M) / Real.sqrt (qNormSq (gsCol1 M))
    let γ0 := qDot (fun j => M j 3) (gsQ0 M) / Real.sqrt (qNormSq (gsCol0 M))
    let α1 := qDot (fun j => M j 2) (gsQ1 M) / Real.sqrt (qNormSq (gsCol1 M))
    let α0 := qDot (fun j => M j 2) (gsQ0 M) / Real.sqrt (qNormSq (gsCol0 M))
    let β0 := qDot (fun j => M j 1) (gsQ0 M) / Real.sqrt (qNormSq (gsCol0 M))
    let c2 := -γ2
    let c1 := γ2 * α1 - γ1
    let c0 := -(γ2 * (α1 * β0 - α0)) + γ1 * β0 - γ0
    have hdep : ∑ j : Fin 4, (![c0, c1, c2, 1] j) • (fun i => M i j) = 0 := by
      ext i; simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
      have hi := congrFun heq i
      simp only [gsCol3, gsQ2, gsCol2, gsQ1, gsCol1, gsQ0, gsCol0, Pi.zero_apply] at hi
      dsimp only [c0, c1, c2, γ2, γ1, γ0, α1, α0, β0]
      field_simp [hs0.ne', hs1.ne', hs2.ne'] at hi ⊢; ring_nf at hi ⊢; linarith
    have := Fintype.linearIndependent_iff.mp hlin ![c0, c1, c2, 1] hdep 3
    simp at this
  exact ⟨hn0, hn1, hn2, qNormSq_pos_of_ne_zero h3⟩

private lemma qDot_div_self {v : Q4} (hv : 0 < qNormSq v) :
    qDot (fun i => v i / Real.sqrt (qNormSq v)) (fun i => v i / Real.sqrt (qNormSq v)) = 1 := by
  have hs : 0 < Real.sqrt (qNormSq v) := Real.sqrt_pos.mpr hv
  have hsq : Real.sqrt (qNormSq v) ^ 2 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 :=
    Real.sq_sqrt hv.le
  unfold qDot; field_simp [hs.ne']; linarith

private lemma qDot_div_left {v w : Q4} {s : ℝ} (hs : s ≠ 0) (hd : qDot v w = 0) :
    qDot (fun i => v i / s) w = 0 := by
  unfold qDot at hd ⊢; field_simp [hs]; linarith

lemma gsMat_isSO4 {M : Matrix (Fin 4) (Fin 4) ℝ} (hdet : 0 < M.det) : isSO4 (gsMat M) := by
  obtain ⟨hn0, hn1, hn2, hn3⟩ := gs_cols_pos hdet.ne'
  set s0 := Real.sqrt (qNormSq (gsCol0 M))
  set s1 := Real.sqrt (qNormSq (gsCol1 M))
  set s2 := Real.sqrt (qNormSq (gsCol2 M))
  set s3 := Real.sqrt (qNormSq (gsCol3 M))
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr hn0
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr hn1
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr hn2
  have hs3 : 0 < s3 := Real.sqrt_pos.mpr hn3
  have nq0 : qDot (gsQ0 M) (gsQ0 M) = 1 := qDot_div_self hn0
  have d10 : qDot (gsCol1 M) (gsQ0 M) = 0 := by
    have : qDot (gsCol1 M) (gsQ0 M) =
        qDot (fun j => M j 1) (gsQ0 M) - qDot (fun j => M j 1) (gsQ0 M) * qDot (gsQ0 M) (gsQ0 M) := by
      unfold gsCol1; unfold qDot; ring
    rw [this, nq0]; ring
  have o01 : qDot (gsQ0 M) (gsQ1 M) = 0 := by rw [qDot_comm]; unfold gsQ1; exact qDot_div_left hs1.ne' d10
  have nq1 : qDot (gsQ1 M) (gsQ1 M) = 1 := qDot_div_self hn1
  have d20 : qDot (gsCol2 M) (gsQ0 M) = 0 := by
    have : qDot (gsCol2 M) (gsQ0 M) =
        qDot (fun j => M j 2) (gsQ0 M) - qDot (fun j => M j 2) (gsQ0 M) * qDot (gsQ0 M) (gsQ0 M)
        - qDot (fun j => M j 2) (gsQ1 M) * qDot (gsQ1 M) (gsQ0 M) := by
      unfold gsCol2; unfold qDot; ring
    rw [this, nq0, qDot_comm (gsQ1 M), o01]; ring
  have d21 : qDot (gsCol2 M) (gsQ1 M) = 0 := by
    have : qDot (gsCol2 M) (gsQ1 M) =
        qDot (fun j => M j 2) (gsQ1 M) - qDot (fun j => M j 2) (gsQ0 M) * qDot (gsQ0 M) (gsQ1 M)
        - qDot (fun j => M j 2) (gsQ1 M) * qDot (gsQ1 M) (gsQ1 M) := by
      unfold gsCol2; unfold qDot; ring
    rw [this, o01, nq1]; ring
  have o02 : qDot (gsQ0 M) (gsQ2 M) = 0 := by rw [qDot_comm]; unfold gsQ2; exact qDot_div_left hs2.ne' d20
  have o12 : qDot (gsQ1 M) (gsQ2 M) = 0 := by rw [qDot_comm]; unfold gsQ2; exact qDot_div_left hs2.ne' d21
  have nq2 : qDot (gsQ2 M) (gsQ2 M) = 1 := qDot_div_self hn2
  have d30 : qDot (gsCol3 M) (gsQ0 M) = 0 := by
    have : qDot (gsCol3 M) (gsQ0 M) =
        qDot (fun j => M j 3) (gsQ0 M) - qDot (fun j => M j 3) (gsQ0 M) * qDot (gsQ0 M) (gsQ0 M)
        - qDot (fun j => M j 3) (gsQ1 M) * qDot (gsQ1 M) (gsQ0 M)
        - qDot (fun j => M j 3) (gsQ2 M) * qDot (gsQ2 M) (gsQ0 M) := by
      unfold gsCol3; unfold qDot; ring
    rw [this, nq0, qDot_comm (gsQ1 M), o01, qDot_comm (gsQ2 M), o02]; ring
  have d31 : qDot (gsCol3 M) (gsQ1 M) = 0 := by
    have : qDot (gsCol3 M) (gsQ1 M) =
        qDot (fun j => M j 3) (gsQ1 M) - qDot (fun j => M j 3) (gsQ0 M) * qDot (gsQ0 M) (gsQ1 M)
        - qDot (fun j => M j 3) (gsQ1 M) * qDot (gsQ1 M) (gsQ1 M)
        - qDot (fun j => M j 3) (gsQ2 M) * qDot (gsQ2 M) (gsQ1 M) := by
      unfold gsCol3; unfold qDot; ring
    rw [this, o01, nq1, qDot_comm (gsQ2 M), o12]; ring
  have d32 : qDot (gsCol3 M) (gsQ2 M) = 0 := by
    have : qDot (gsCol3 M) (gsQ2 M) =
        qDot (fun j => M j 3) (gsQ2 M) - qDot (fun j => M j 3) (gsQ0 M) * qDot (gsQ0 M) (gsQ2 M)
        - qDot (fun j => M j 3) (gsQ1 M) * qDot (gsQ1 M) (gsQ2 M)
        - qDot (fun j => M j 3) (gsQ2 M) * qDot (gsQ2 M) (gsQ2 M) := by
      unfold gsCol3; unfold qDot; ring
    rw [this, o02, o12, nq2]; ring
  have o03 : qDot (gsQ0 M) (gsQ3 M) = 0 := by rw [qDot_comm]; unfold gsQ3; exact qDot_div_left hs3.ne' d30
  have o13 : qDot (gsQ1 M) (gsQ3 M) = 0 := by rw [qDot_comm]; unfold gsQ3; exact qDot_div_left hs3.ne' d31
  have o23 : qDot (gsQ2 M) (gsQ3 M) = 0 := by rw [qDot_comm]; unfold gsQ3; exact qDot_div_left hs3.ne' d32
  have nq3 : qDot (gsQ3 M) (gsQ3 M) = 1 := qDot_div_self hn3
  have horth : (gsMat M)ᵀ * gsMat M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [gsMat, Matrix.mul_apply, Fin.sum_univ_four]; change qDot _ _ = _)
    · exact nq0
    · exact o01
    · exact o02
    · exact o03
    · exact (qDot_comm _ _).trans o01
    · exact nq1
    · exact o12
    · exact o13
    · exact (qDot_comm _ _).trans o02
    · exact (qDot_comm _ _).trans o12
    · exact nq2
    · exact o23
    · exact (qDot_comm _ _).trans o03
    · exact (qDot_comm _ _).trans o13
    · exact (qDot_comm _ _).trans o23
    · exact nq3
  let Rmat : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![s0, qDot (fun j => M j 1) (gsQ0 M), qDot (fun j => M j 2) (gsQ0 M), qDot (fun j => M j 3) (gsQ0 M)],
      ![0,  s1,                              qDot (fun j => M j 2) (gsQ1 M), qDot (fun j => M j 3) (gsQ1 M)],
      ![0,  0,                               s2,                              qDot (fun j => M j 3) (gsQ2 M)],
      ![0,  0,                               0,                               s3]]
  have hQR : M = gsMat M * Rmat := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases j
    · simp [gsMat, Rmat]
      show M i 0 = gsCol0 M i / s0 * s0; rw [div_mul_cancel₀ _ hs0.ne']; rfl
    · simp [gsMat, Rmat]
      show M i 1 = gsQ0 M i * qDot (fun j => M j 1) (gsQ0 M) + gsCol1 M i / s1 * s1
      rw [div_mul_cancel₀ _ hs1.ne']; unfold gsCol1; ring
    · simp [gsMat, Rmat]
      show M i 2 = gsQ0 M i * qDot (fun j => M j 2) (gsQ0 M) +
        gsQ1 M i * qDot (fun j => M j 2) (gsQ1 M) + gsCol2 M i / s2 * s2
      rw [div_mul_cancel₀ _ hs2.ne']; unfold gsCol2; ring
    · simp [gsMat, Rmat]
      show M i 3 = gsQ0 M i * qDot (fun j => M j 3) (gsQ0 M) +
        gsQ1 M i * qDot (fun j => M j 3) (gsQ1 M) +
        gsQ2 M i * qDot (fun j => M j 3) (gsQ2 M) + gsCol3 M i / s3 * s3
      rw [div_mul_cancel₀ _ hs3.ne']; unfold gsCol3; ring
  have hdetR : Rmat.det = s0 * s1 * s2 * s3 := by
    rw [det_fin4]; simp [Rmat]; ring
  have hdetR_pos : 0 < Rmat.det := by rw [hdetR]; positivity
  have hdetQ_sq : (gsMat M).det ^ 2 = 1 := by
    have := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; nlinarith
  have hdetQ_pos : 0 < (gsMat M).det := by
    have hM := congrArg Matrix.det hQR
    rw [Matrix.det_mul] at hM; nlinarith
  exact ⟨horth, by nlinarith [sq_eq_one_iff.mp hdetQ_sq]⟩

lemma gsMat_rot23 (θ : ℝ) : gsMat (rot23Mat θ) = rot23Mat θ := by
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hn0 : qNormSq (gsCol0 (rot23Mat θ)) = 1 := by simp [qNormSq, qDot, gsCol0, rot23Mat]
  have hq0 : gsQ0 (rot23Mat θ) = ![1, 0, 0, 0] := by
    ext i; unfold gsQ0; rw [hn0, Real.sqrt_one, div_one]; fin_cases i <;> simp [gsCol0, rot23Mat]
  have hd10 : qDot (fun j => rot23Mat θ j 1) (gsQ0 (rot23Mat θ)) = 0 := by
    rw [hq0]; simp [qDot, rot23Mat]
  have hc1 : gsCol1 (rot23Mat θ) = ![0, 1, 0, 0] := by
    ext i; unfold gsCol1; rw [hd10]; fin_cases i <;> simp [rot23Mat]
  have hn1 : qNormSq (gsCol1 (rot23Mat θ)) = 1 := by rw [hc1]; simp [qNormSq, qDot]
  have hq1 : gsQ1 (rot23Mat θ) = ![0, 1, 0, 0] := by
    ext i; unfold gsQ1; rw [hn1, Real.sqrt_one, div_one, hc1]
  have hd20 : qDot (fun j => rot23Mat θ j 2) (gsQ0 (rot23Mat θ)) = 0 := by
    rw [hq0]; simp [qDot, rot23Mat]
  have hd21 : qDot (fun j => rot23Mat θ j 2) (gsQ1 (rot23Mat θ)) = 0 := by
    rw [hq1]; simp [qDot, rot23Mat]
  have hc2 : gsCol2 (rot23Mat θ) = ![0, 0, Real.cos θ, Real.sin θ] := by
    ext i; unfold gsCol2; rw [hd20, hd21]; fin_cases i <;> simp [rot23Mat]
  have hn2 : qNormSq (gsCol2 (rot23Mat θ)) = 1 := by
    rw [hc2]; simp [qNormSq, qDot]; linear_combination h1
  have hq2 : gsQ2 (rot23Mat θ) = ![0, 0, Real.cos θ, Real.sin θ] := by
    ext i; unfold gsQ2; rw [hn2, Real.sqrt_one, div_one, hc2]
  have hd30 : qDot (fun j => rot23Mat θ j 3) (gsQ0 (rot23Mat θ)) = 0 := by
    rw [hq0]; simp [qDot, rot23Mat]
  have hd31 : qDot (fun j => rot23Mat θ j 3) (gsQ1 (rot23Mat θ)) = 0 := by
    rw [hq1]; simp [qDot, rot23Mat]
  have hd32 : qDot (fun j => rot23Mat θ j 3) (gsQ2 (rot23Mat θ)) = 0 := by
    rw [hq2]; simp [qDot, rot23Mat]; ring
  have hc3 : gsCol3 (rot23Mat θ) = ![0, 0, -Real.sin θ, Real.cos θ] := by
    ext i; unfold gsCol3; rw [hd30, hd31, hd32]; fin_cases i <;> simp [rot23Mat]
  have hn3 : qNormSq (gsCol3 (rot23Mat θ)) = 1 := by
    rw [hc3]; simp [qNormSq, qDot]; linear_combination h1
  have hq3 : gsQ3 (rot23Mat θ) = ![0, 0, -Real.sin θ, Real.cos θ] := by
    ext i; unfold gsQ3; rw [hn3, Real.sqrt_one, div_one, hc3]
  ext i j; fin_cases j
  · simp only [gsMat, Matrix.of_apply, hq0]; fin_cases i <;> simp [rot23Mat]
  · simp only [gsMat, Matrix.of_apply, hq1]; fin_cases i <;> simp [rot23Mat]
  · simp only [gsMat, Matrix.of_apply, hq2]; fin_cases i <;> simp [rot23Mat]
  · simp only [gsMat, Matrix.of_apply, hq3]; fin_cases i <;> simp [rot23Mat]

lemma gsMat_continuousOn :
    ContinuousOn gsMat {M : Matrix (Fin 4) (Fin 4) ℝ | M.det ≠ 0} := by
  have hent : ∀ i j : Fin 4, ContinuousOn (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j)
      {M | M.det ≠ 0} := fun i j => ((continuous_apply j).comp (continuous_apply i)).continuousOn
  have hdot : ∀ (u v : Matrix (Fin 4) (Fin 4) ℝ → Q4),
      (∀ i, ContinuousOn (fun M => u M i) {M | M.det ≠ 0}) →
      (∀ i, ContinuousOn (fun M => v M i) {M | M.det ≠ 0}) →
      ContinuousOn (fun M => qDot (u M) (v M)) {M | M.det ≠ 0} := fun u v hu hv =>
    ((((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))).add ((hu 3).mul (hv 3))
  have hnorm : ∀ (u : Matrix (Fin 4) (Fin 4) ℝ → Q4),
      (∀ i, ContinuousOn (fun M => u M i) {M | M.det ≠ 0}) →
      ContinuousOn (fun M => Real.sqrt (qNormSq (u M))) {M | M.det ≠ 0} := fun u hu =>
    Real.continuous_sqrt.comp_continuousOn (hdot u u hu hu)
  have hc0 : ∀ i, ContinuousOn (fun M => gsCol0 M i) {M | M.det ≠ 0} := fun i => hent i 0
  have hq0 : ∀ i, ContinuousOn (fun M => gsQ0 M i) {M | M.det ≠ 0} := fun i =>
    (hc0 i).div (hnorm gsCol0 hc0) fun M hM => (Real.sqrt_pos.mpr (gs_cols_pos hM).1).ne'
  have hc1 : ∀ i, ContinuousOn (fun M => gsCol1 M i) {M | M.det ≠ 0} := fun i =>
    (hent i 1).sub ((hdot (fun M j => M j 1) gsQ0 (fun j => hent j 1) hq0).mul (hq0 i))
  have hq1 : ∀ i, ContinuousOn (fun M => gsQ1 M i) {M | M.det ≠ 0} := fun i =>
    (hc1 i).div (hnorm gsCol1 hc1) fun M hM => (Real.sqrt_pos.mpr (gs_cols_pos hM).2.1).ne'
  have hc2 : ∀ i, ContinuousOn (fun M => gsCol2 M i) {M | M.det ≠ 0} := fun i =>
    ((hent i 2).sub ((hdot (fun M j => M j 2) gsQ0 (fun j => hent j 2) hq0).mul (hq0 i))).sub
      ((hdot (fun M j => M j 2) gsQ1 (fun j => hent j 2) hq1).mul (hq1 i))
  have hq2 : ∀ i, ContinuousOn (fun M => gsQ2 M i) {M | M.det ≠ 0} := fun i =>
    (hc2 i).div (hnorm gsCol2 hc2) fun M hM => (Real.sqrt_pos.mpr (gs_cols_pos hM).2.2.1).ne'
  have hc3 : ∀ i, ContinuousOn (fun M => gsCol3 M i) {M | M.det ≠ 0} := fun i =>
    (((hent i 3).sub ((hdot (fun M j => M j 3) gsQ0 (fun j => hent j 3) hq0).mul (hq0 i))).sub
      ((hdot (fun M j => M j 3) gsQ1 (fun j => hent j 3) hq1).mul (hq1 i))).sub
      ((hdot (fun M j => M j 3) gsQ2 (fun j => hent j 3) hq2).mul (hq2 i))
  have hq3 : ∀ i, ContinuousOn (fun M => gsQ3 M i) {M | M.det ≠ 0} := fun i =>
    (hc3 i).div (hnorm gsCol3 hc3) fun M hM => (Real.sqrt_pos.mpr (gs_cols_pos hM).2.2.2).ne'
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases j <;> simp only [gsMat, Matrix.of_apply]
  · exact hq0 i
  · exact hq1 i
  · exact hq2 i
  · exact hq3 i

/-- **Main `GL(4, ℝ)` Odd Normal-Twist Non-Extension Theorem (`audit_gl4_odd_rot23_no_disk_extension`)**:
No pair of continuous maps `A₁, A₂ : [0,1]² → GL(4, ℝ)` (constant on bottom `r = 0`, periodic in
`s ∈ [0,1]`) can satisfy `A₂ 1 s = A₁ 1 s * rot23Mat (α s)` where `α : [0,1] → ℝ` is continuous
with `α 0 = 0` and `α 1 = 2πm` for ANY odd integer `m : ℤ`! -/
theorem audit_gl4_odd_rot23_no_disk_extension
    (A₁ A₂ : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ)
    (hA₁_c : ContinuousOn (fun p : ℝ × ℝ => A₁ p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hA₁_inv : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, (A₁ r s).det ≠ 0)
    (hA₁_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1, A₁ 0 s = A₁ 0 0)
    (hA₁_per : ∀ r ∈ Set.Icc (0 : ℝ) 1, A₁ r 1 = A₁ r 0)
    (hA₂_c : ContinuousOn (fun p : ℝ × ℝ => A₂ p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hA₂_inv : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, (A₂ r s).det ≠ 0)
    (hA₂_bot : ∀ s ∈ Set.Icc (0 : ℝ) 1, A₂ 0 s = A₂ 0 0)
    (hA₂_per : ∀ r ∈ Set.Icc (0 : ℝ) 1, A₂ r 1 = A₂ r 0)
    (α : ℝ → ℝ) (hα_c : ContinuousOn α (Set.Icc 0 1))
    {m : ℤ} (hm : Odd m) (hα0 : α 0 = 0) (hα1 : α 1 = 2 * Real.pi * (m : ℝ))
    (hTop : ∀ s ∈ Set.Icc (0 : ℝ) 1, A₂ 1 s = A₁ 1 s * rot23Mat (α s)) :
    False := by
  let S : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  -- `K r s = (A₁ r s)⁻¹ * A₂ r s` using explicit adjugate/det formula for effortless continuity!
  let K : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun r s => ((A₁ r s).det)⁻¹ • (A₁ r s).adjugate * A₂ r s
  have hK_eq : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      K r s = (A₁ r s)⁻¹ * A₂ r s := fun r hr s hs => by
    simp [K, Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℝ → ℝ) := by
    have : (Matrix.det : Matrix (Fin 4) (Fin 4) ℝ → ℝ) = fun M =>
        M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
          M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
        M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
          M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
        M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
          M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
        M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
          M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := funext det_fin4
    rw [this]; fun_prop
  have hK_c : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) S := by
    have hdet_c : ContinuousOn (fun p : ℝ × ℝ => (A₁ p.1 p.2).det) S :=
      hdet_cont.comp_continuousOn hA₁_c
    have hinv_c : ContinuousOn (fun p : ℝ × ℝ => ((A₁ p.1 p.2).det)⁻¹) S :=
      hdet_c.inv₀ fun p hp => hA₁_inv p.1 hp.1 p.2 hp.2
    have hadj_cont : Continuous (Matrix.adjugate : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ) :=
      continuous_pi fun i => continuous_pi fun j => by
        have hfn : (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.adjugate i j) =
            fun M => (M.updateRow j (Pi.single i 1)).det := by
          ext M; exact Matrix.adjugate_apply M i j
        rw [hfn]
        refine hdet_cont.comp (continuous_pi fun a => continuous_pi fun b => ?_)
        by_cases h : a = j
        · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
        · simp only [Matrix.updateRow_ne h]; exact continuous_matEntry a b
    have hadj_c : ContinuousOn (fun p : ℝ × ℝ => (A₁ p.1 p.2).adjugate) S :=
      hadj_cont.comp_continuousOn hA₁_c
    exact (hinv_c.smul hadj_c).mul hA₂_c
  have hK_det_ne : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, (K r s).det ≠ 0 := by
    intro r hr s hs
    rw [hK_eq r hr s hs, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_ne_zero (inv_ne_zero (hA₁_inv r hr s hs)) (hA₂_inv r hr s hs)
  have hK_top : ∀ s ∈ Set.Icc (0 : ℝ) 1, K 1 s = rot23Mat (α s) := by
    intro s hs
    have h1 := hA₁_inv 1 ⟨zero_le_one, le_rfl⟩ s hs
    rw [hK_eq 1 ⟨zero_le_one, le_rfl⟩ s hs, hTop s hs, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h1), Matrix.one_mul]
  have hK_det_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (K r s).det := by
    -- By IVT on the path-connected square `S`, since `det (K 1 0) = det (rot23Mat 0) = 1 > 0`!
    intro r hr s hs
    have h10 : (K 1 0).det = 1 := by
      rw [hK_top 0 ⟨le_rfl, zero_le_one⟩]; exact (rot23Mat_isSO4 _).2
    by_contra hle; push Not at hle
    have hlt : (K r s).det < 0 := lt_of_le_of_ne hle (hK_det_ne r hr s hs)
    let γ : ℝ → ℝ × ℝ := fun t => ((1 - t) * r + t * 1, (1 - t) * s + t * 0)
    have hγ_S : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht =>
      ⟨⟨by nlinarith [ht.1, ht.2, hr.1], by nlinarith [ht.1, ht.2, hr.2]⟩,
       ⟨by nlinarith [ht.1, ht.2, hs.1], by nlinarith [ht.1, ht.2, hs.2]⟩⟩
    have hf_c : ContinuousOn (fun t => (K (γ t).1 (γ t).2).det) (Set.Icc 0 1) :=
      hdet_cont.comp_continuousOn
        (hK_c.comp (by fun_prop : Continuous γ).continuousOn hγ_S)
    have h0mem : (0 : ℝ) ∈ Set.Icc ((K (γ 0).1 (γ 0).2).det) ((K (γ 1).1 (γ 1).2).det) := by
      simp only [γ, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, h10]
      exact ⟨hlt.le, zero_le_one⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hf_c h0mem
    exact hK_det_ne (γ t).1 (hγ_S t ht).1 (γ t).2 (hγ_S t ht).2 htz
  refine audit_so4_odd_rot23_not_nullhomotopic
    (fun _ _ => 1) (fun r s => gsMat (K r s))
    continuousOn_const
    (fun _ _ _ _ => ⟨by simp, by simp⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (gsMat_continuousOn.comp hK_c fun p hp => hK_det_ne p.1 hp.1 p.2 hp.2)
    (fun r hr s hs => gsMat_isSO4 (hK_det_pos r hr s hs))
    (fun s hs => by simp [K, hA₁_bot s hs, hA₂_bot s hs])
    (fun r hr => by simp [K, hA₁_per r hr, hA₂_per r hr])
    α hα_c hm hα0 hα1
    (fun s hs => by rw [Matrix.one_mul, hK_top s hs, gsMat_rot23])

end GramSchmidtGL4

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.qMat_surj_SO4
#print axioms Poincare4DModern.Core.audit_so4_odd_rot23_not_nullhomotopic
#print axioms Poincare4DModern.Core.audit_gl4_odd_rot23_no_disk_extension
