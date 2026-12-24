import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SlabConnectivityAndPasting5D
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleElimination5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Rebinning, finite elementary operations and the exact blockwise matrix action
for the two geometric rounds of Step 2. The indices are kept in the original
fine grading for slab control; only the matrix computation uses the coarse grading. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Algebra

open Matrix

/-- Transposition of an elementary operation exchanges the source and target
of a transvection, and preserves a coordinate sign reversal. -/
def ElemUnitStep.transposeStep {n : ℕ} : ElemUnitStep n → ElemUnitStep n
  | .slide a b hab pos => .slide b a hab.symm pos
  | .neg k => .neg k

lemma ElemUnitStep.toMatrix_transposeStep {n : ℕ} (s : ElemUnitStep n) :
    s.transposeStep.toMatrix = s.toMatrixᵀ := by
  cases s with
  | slide a b hab pos =>
    ext i j
    simp only [transposeStep, toMatrix, Matrix.transpose_apply, Matrix.transvection,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases h1 : i = b <;> by_cases h2 : j = a <;>
      by_cases h3 : i = j <;> simp [h1, h2, h3, eq_comm, and_comm]
  | neg k =>
    ext i j
    by_cases hij : i = j
    · subst j
      simp [transposeStep, toMatrix, Matrix.diagonal_apply]
    · simp [transposeStep, toMatrix, Matrix.diagonal_apply, hij, Ne.symm hij]

/-- The transpose of the product reverses the list and transposes each step. -/
def ElemUnitStep.transposeSteps {n : ℕ} (L : List (ElemUnitStep n)) : List (ElemUnitStep n) :=
  L.reverse.map transposeStep

lemma ElemUnitStep.prod_transposeSteps {n : ℕ} (L : List (ElemUnitStep n)) :
    ((ElemUnitStep.transposeSteps L).map toMatrix).prod = (L.map toMatrix).prodᵀ := by
  induction L with
  | nil => simp [transposeSteps]
  | cons s L ih =>
    unfold transposeSteps
    rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append]
    change (((ElemUnitStep.transposeSteps L).map toMatrix).prod) * (s.transposeStep.toMatrix * 1) =
      (s.toMatrix * (L.map toMatrix).prod)ᵀ
    rw [ih, mul_one, toMatrix_transposeStep, Matrix.transpose_mul]

end Poincare4DModern.Algebra

namespace Poincare4DModern.Outer

open Poincare4DModern.Core Poincare4DModern.Algebra
open Matrix
open scoped BigOperators

/-- Ranks of the even/odd blocks for the target operation G. -/
abbrev step2GRank (b : ℕ → ℕ) (k : ℕ) : ℕ := b (2 * k) + b (2 * k + 1)

/-- Ranks of the zero block and shifted pair blocks for source operation F.
The label 0 denotes the singleton degree 0, and label k+1 denotes degrees
2k+1 and 2k+2. -/
abbrev step2FRank (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | k + 1 => a (2 * k + 1) + a (2 * k + 2)

abbrev step2GSigmaEquiv (b : ℕ → ℕ) :
    (Σ k : ℕ, Fin (step2GRank b k)) ≃ (Σ n : ℕ, Fin (b n)) := sigmaGEquiv b

/-- A natural-number-indexed version of the zero/shifted block decomposition. -/
def step2FSigmaEquiv (a : ℕ → ℕ) :
    (Σ k : ℕ, Fin (step2FRank a k)) ≃ (Σ n : ℕ, Fin (a n)) where
  toFun
    | ⟨0, i⟩ => (sigmaFEquiv a).symm (Sum.inl i)
    | ⟨k + 1, q⟩ => (sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩)
  invFun x :=
    match sigmaFEquiv a x with
    | Sum.inl i => ⟨0, i⟩
    | Sum.inr ⟨k, q⟩ => ⟨k + 1, q⟩
  left_inv
    | ⟨0, i⟩ => by
      change (match sigmaFEquiv a ((sigmaFEquiv a).symm (Sum.inl i)) with
        | Sum.inl j => (⟨0, j⟩ : Σ k : ℕ, Fin (step2FRank a k))
        | Sum.inr ⟨k, j⟩ => ⟨k + 1, j⟩) = ⟨0, i⟩
      rw [Equiv.apply_symm_apply]
    | ⟨k + 1, q⟩ => by
      change (match sigmaFEquiv a ((sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩)) with
        | Sum.inl j => (⟨0, j⟩ : Σ k : ℕ, Fin (step2FRank a k))
        | Sum.inr ⟨k, j⟩ => ⟨k + 1, j⟩) = ⟨k + 1, q⟩
      rw [Equiv.apply_symm_apply]
  right_inv x := by
    cases h : sigmaFEquiv a x with
    | inl i =>
      have hx : (sigmaFEquiv a).symm (Sum.inl i) = x := by
        simpa [h] using (sigmaFEquiv a).symm_apply_apply x
      simpa [h] using hx
    | inr p =>
      rcases p with ⟨k, q⟩
      have hx : (sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩) = x := by
        simpa [h] using (sigmaFEquiv a).symm_apply_apply x
      simpa [h] using hx

lemma step2FSigmaEquiv_zero (a : ℕ → ℕ) (r : Fin (a 0)) :
    step2FSigmaEquiv a ⟨0, r⟩ = ⟨0, r⟩ := rfl

lemma step2FSigmaEquiv_succ (a : ℕ → ℕ) (k : ℕ)
    (r : Fin (a (2 * k + 1) + a (2 * k + 2))) :
    step2FSigmaEquiv a ⟨k + 1, r⟩ = (sigmaFEquiv a).symm (Sum.inr ⟨k, r⟩) := rfl

lemma step2FSigmaEquiv_fst_bounds (a : ℕ → ℕ) (k : ℕ) (r : Fin (step2FRank a k)) :
    2 * k - 1 ≤ (step2FSigmaEquiv a ⟨k, r⟩).1 ∧
      (step2FSigmaEquiv a ⟨k, r⟩).1 ≤ 2 * k := by
  cases k with
  | zero =>
    change (0 : ℕ) ≤ 0 ∧ 0 ≤ 0
    simp
  | succ k =>
    change 2 * (k + 1) - 1 ≤ ((sigmaFEquiv a).symm (Sum.inr ⟨k, r⟩)).1 ∧
      ((sigmaFEquiv a).symm (Sum.inr ⟨k, r⟩)).1 ≤ 2 * (k + 1)
    dsimp only [sigmaFEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
    split <;> dsimp <;> omega

/-- Transport the G blocks from the coarse matrix grading to the original handle labels. -/
def step2GOriginalEquiv (D : ℕ) (hD : 0 < D) (c : ℕ → ℕ) :
    (Σ k : ℕ, Fin (step2GRank (rebinRank D c) k)) ≃ (Σ n : ℕ, Fin (c n)) :=
  (step2GSigmaEquiv (rebinRank D c)).trans (rebinSigmaEquiv D hD c)

/-- Transport the F blocks from the coarse matrix grading to the original handle labels. -/
def step2FOriginalEquiv (D : ℕ) (hD : 0 < D) (c : ℕ → ℕ) :
    (Σ k : ℕ, Fin (step2FRank (rebinRank D c) k)) ≃ (Σ n : ℕ, Fin (c n)) :=
  (step2FSigmaEquiv (rebinRank D c)).trans (rebinSigmaEquiv D hD c)

lemma step2GOriginalEquiv_fst_bounds (D : ℕ) (hD : 0 < D) (c : ℕ → ℕ)
    (k : ℕ) (r : Fin (step2GRank (rebinRank D c) k)) :
    (2 * k) * D ≤ (step2GOriginalEquiv D hD c ⟨k, r⟩).1 ∧
      (step2GOriginalEquiv D hD c ⟨k, r⟩).1 < (2 * k + 2) * D := by
  let p := step2GSigmaEquiv (rebinRank D c) ⟨k, r⟩
  have hp := sigmaGEquiv_fst_bounds (rebinRank D c) k r
  have hlo : 2 * k ≤ p.1 := by
    rcases hp with h | h <;> change 2 * k ≤ (sigmaGEquiv (rebinRank D c) ⟨k, r⟩).1 <;> omega
  have hhi : p.1 + 1 ≤ 2 * k + 2 := by
    rcases hp with h | h <;> change (sigmaGEquiv (rebinRank D c) ⟨k, r⟩).1 + 1 ≤ 2 * k + 2 <;> omega
  have hFine := rebinSigmaEquiv_fst_bounds D hD c p.1 p.2
  change (2 * k) * D ≤ (rebinSigmaEquiv D hD c p).1 ∧
    (rebinSigmaEquiv D hD c p).1 < (2 * k + 2) * D
  exact ⟨(Nat.mul_le_mul_right D hlo).trans hFine.1,
    hFine.2.trans_le (Nat.mul_le_mul_right D hhi)⟩

lemma step2FOriginalEquiv_fst_bounds (D : ℕ) (hD : 0 < D) (c : ℕ → ℕ)
    (k : ℕ) (r : Fin (step2FRank (rebinRank D c) k)) :
    (2 * k - 1) * D ≤ (step2FOriginalEquiv D hD c ⟨k, r⟩).1 ∧
      (step2FOriginalEquiv D hD c ⟨k, r⟩).1 < (2 * k + 1) * D := by
  let p := step2FSigmaEquiv (rebinRank D c) ⟨k, r⟩
  have hp := step2FSigmaEquiv_fst_bounds (rebinRank D c) k r
  have hlo : 2 * k - 1 ≤ p.1 := hp.1
  have hhi : p.1 + 1 ≤ 2 * k + 1 := Nat.add_le_add_right hp.2 1
  have hFine := rebinSigmaEquiv_fst_bounds D hD c p.1 p.2
  change (2 * k - 1) * D ≤ (rebinSigmaEquiv D hD c p).1 ∧
    (rebinSigmaEquiv D hD c p).1 < (2 * k + 1) * D
  exact ⟨(Nat.mul_le_mul_right D hlo).trans hFine.1,
    hFine.2.trans_le (Nat.mul_le_mul_right D hhi)⟩

lemma step2GOriginalEquiv_radius (D : ℕ) (hD : 0 < D) (c : ℕ → ℕ)
    (k : ℕ) (r : Fin (step2GRank (rebinRank D c) k)) :
    |((step2GOriginalEquiv D hD c ⟨k, r⟩).1 : ℝ) - (2 * (k : ℝ) * D)| ≤ 2 * D := by
  obtain ⟨hlo, hhi⟩ := step2GOriginalEquiv_fst_bounds D hD c k r
  have hL : (2 * (k : ℝ) * D) ≤ ((step2GOriginalEquiv D hD c ⟨k, r⟩).1 : ℝ) := by
    exact_mod_cast hlo
  have hH : ((step2GOriginalEquiv D hD c ⟨k, r⟩).1 : ℝ) < (2 * (k : ℝ) + 2) * D := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) D]

lemma step2FOriginalEquiv_radius (D : ℕ) (hD : 0 < D) (c : ℕ → ℕ)
    (k : ℕ) (r : Fin (step2FRank (rebinRank D c) k)) :
    |((step2FOriginalEquiv D hD c ⟨k, r⟩).1 : ℝ) - (2 * (k : ℝ) * D)| ≤ 2 * D := by
  obtain ⟨hlo, hhi⟩ := step2FOriginalEquiv_fst_bounds D hD c k r
  have hL : (2 * (k : ℝ) - 1) * D ≤ ((step2FOriginalEquiv D hD c ⟨k, r⟩).1 : ℝ) := by
    cases k with
    | zero =>
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) D,
        Nat.cast_nonneg (α := ℝ) (step2FOriginalEquiv D hD c ⟨0, r⟩).1]
    | succ k =>
      have h1 : 1 ≤ 2 * (k + 1) := by omega
      have hcast : (((2 * (k + 1) - 1) * D : ℕ) : ℝ) ≤
          ((step2FOriginalEquiv D hD c ⟨k + 1, r⟩).1 : ℝ) := by exact_mod_cast hlo
      rw [Nat.cast_mul, Nat.cast_sub h1] at hcast
      push_cast at hcast ⊢
      exact hcast
  have hH : ((step2FOriginalEquiv D hD c ⟨k, r⟩).1 : ℝ) < (2 * (k : ℝ) + 1) * D := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) D]

/-- For each G block choose the reversed and transposed unit-step list.
The geometric iteration updates a row vector by right multiplication, while
U acts on the target of the linear map. Hence the right product is Uᵀ. -/
theorem exists_step2GBlockLists {b : ℕ → ℕ} (U : BlockElementaryG b) :
    ∃ ops : ∀ k : ℕ, List (ElemUnitStep (step2GRank b k)),
      (∀ k, ((ops k).map ElemUnitStep.toMatrix).prod =
        (LinearMap.toMatrix' (U.blockEquiv k).toLinearMap)ᵀ) ∧
      ∀ {a : ℕ → ℕ} (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b)
        (x : Σ n : ℕ, Fin (a n)) (k : ℕ) (r : Fin (step2GRank b k)),
        pairingMatrixEntry (U.toLinearEquiv.toLinearMap.comp L) x
            (step2GSigmaEquiv b ⟨k, r⟩) =
          ∑ q : Fin (step2GRank b k),
            pairingMatrixEntry L x (step2GSigmaEquiv b ⟨k, q⟩) *
              ((ops k).map ElemUnitStep.toMatrix).prod q r := by
  classical
  choose Lk hk hact using U.exists_elemUnitStep_list
  let ops : ∀ k : ℕ, List (ElemUnitStep (step2GRank b k)) := fun k => ElemUnitStep.transposeSteps (Lk k)
  have hprod : ∀ k, ((ops k).map ElemUnitStep.toMatrix).prod =
      (LinearMap.toMatrix' (U.blockEquiv k).toLinearMap)ᵀ := by
    intro k
    change ((ElemUnitStep.transposeSteps (Lk k)).map ElemUnitStep.toMatrix).prod = _
    rw [ElemUnitStep.prod_transposeSteps, ← hk k]
  refine ⟨ops, hprod, ?_⟩
  intro a L x k r
  rw [pairingMatrixEntry_comp_blockG, hprod k]
  exact Finset.sum_congr rfl fun q _ => by rw [Matrix.transpose_apply, mul_comm]

/-- For each F block choose the direct list of elementary steps.  In the
dual lower-half iteration the belt index is the moving sphere index; the
row update is therefore right multiplication by V, not by Vᵀ. -/
theorem exists_step2FBlockLists {a : ℕ → ℕ} (V : BlockElementaryF a) :
    ∃ ops : ∀ k : ℕ, List (ElemUnitStep (step2FRank a k)),
      (((ops 0).map ElemUnitStep.toMatrix).prod =
        LinearMap.toMatrix' V.zeroEquiv.toLinearMap) ∧
      (∀ k, ((ops (k + 1)).map ElemUnitStep.toMatrix).prod =
        LinearMap.toMatrix' (V.stepEquiv k).toLinearMap) ∧
      ∀ {b : ℕ → ℕ} (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b)
        (y : Σ m : ℕ, Fin (b m)) (k : ℕ) (r : Fin (step2FRank a k)),
        pairingMatrixEntry (L.comp V.toLinearEquiv.toLinearMap)
            (step2FSigmaEquiv a ⟨k, r⟩) y =
          ∑ q : Fin (step2FRank a k),
            pairingMatrixEntry L (step2FSigmaEquiv a ⟨k, q⟩) y *
              ((ops k).map ElemUnitStep.toMatrix).prod q r := by
  classical
  obtain ⟨L₀, h0, _⟩ := V.exists_zero_elemUnitStep_list
  choose Lk hk hact using V.exists_step_elemUnitStep_list
  let ops : ∀ k : ℕ, List (ElemUnitStep (step2FRank a k))
    | 0 => L₀
    | k + 1 => Lk k
  have h0' : ((ops 0).map ElemUnitStep.toMatrix).prod =
      LinearMap.toMatrix' V.zeroEquiv.toLinearMap := h0.symm
  have hk' : ∀ k, ((ops (k + 1)).map ElemUnitStep.toMatrix).prod =
      LinearMap.toMatrix' (V.stepEquiv k).toLinearMap := fun k => (hk k).symm
  refine ⟨ops, h0', hk', ?_⟩
  intro b L y k r
  cases k with
  | zero =>
    rw [h0']
    change pairingMatrixEntry (L.comp V.toLinearEquiv.toLinearMap) ⟨0, r⟩ y =
      ∑ q : Fin (a 0), pairingMatrixEntry L ⟨0, q⟩ y *
        LinearMap.toMatrix' V.zeroEquiv.toLinearMap q r
    rw [pairingMatrixEntry_comp_blockF_zero]
    exact Finset.sum_congr rfl fun q _ => by rw [Matrix.transpose_apply, mul_comm]
  | succ k =>
    rw [hk']
    change pairingMatrixEntry (L.comp V.toLinearEquiv.toLinearMap)
      ((sigmaFEquiv a).symm (Sum.inr ⟨k, r⟩)) y =
      ∑ q : Fin (a (2 * k + 1) + a (2 * k + 2)),
        pairingMatrixEntry L ((sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩)) y *
          LinearMap.toMatrix' (V.stepEquiv k).toLinearMap q r
    rw [pairingMatrixEntry_comp_blockF_step]
    exact Finset.sum_congr rfl fun q _ => by rw [Matrix.transpose_apply, mul_comm]

#print axioms ElemUnitStep.prod_transposeSteps
#print axioms step2GOriginalEquiv_radius
#print axioms step2FOriginalEquiv_radius
#print axioms exists_step2GBlockLists
#print axioms exists_step2FBlockLists

end Poincare4DModern.Outer
