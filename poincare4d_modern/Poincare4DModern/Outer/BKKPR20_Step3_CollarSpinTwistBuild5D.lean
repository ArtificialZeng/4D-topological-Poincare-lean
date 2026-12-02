import Poincare4DModern.Outer.BKKPR20_Step3_SpinParityAndCollarTwist5D

/-!
# BKKPR Ch. 20 Step 3 — `SO(5)` Gram–Schmidt Collar Spin Parity & Explicit Smooth Collar Twist
(BKKPR §11.1, §15.2.3, and Ch. 20 pp. 304–307)

Built directly atop `BKKPR20_Step3_SpinParityAndCollarTwist5D` (`SmoothStableFrame5D`,
`IsSmoothStablyParallelizable4D`, `Sp(2) → SO(5)`, `spinSignSO5Loop`), this module provides:

1. **Part 3 — Explicit `SO(5)` Gram–Schmidt (`gs5`), `spinSignSO5Loop_gs5_mul`, & Collar Spin Parity**:
   - `gs5 : Matrix (Fin 5) (Fin 5) ℝ → Matrix (Fin 5) (Fin 5) ℝ` with `IsSO5 (gs5 A)` for `0 < A.det`,
     `gs5 Q = Q` on `SO(5)`, `gs5 (A * U) = gs5 A` for upper-triangular positive-diagonal `U`,
     `ContinuousOn gs5 {A | 0 < A.det}`, and the master multiplicativity theorem
     **`spinSignSO5Loop_gs5_mul`**.
   - `collarFrameSO5 F φ : ℝ → Matrix (Fin 5) (Fin 5) ℝ` and
     **`isSpinCompatibleWhitneyCollar_of_spinSign_true`**: on any smooth stably parallelizable
     4-manifold `M`, `spinSignSO5Loop (collarFrameSO5 F φ) = true` implies
     `IsSpinCompatibleWhitneyCollar φ` unconditionally!
   - **`even_normalEuler_of_stablyParallelizable_4d`**: every smooth immersed 2-sphere on a stably
     parallelizable 4-manifold has even normal Euler winding number!
2. **Part 4 — Explicit Smooth Self-Embedding Collar Twist `whitneyCollarTwist`**:
   - Compresses `x₁` toward `2 - 2 x₀²` by `s(x₀) ∈ [1/6, 1]` on `{|x₀| ≤ 1/32, x₁ > 3/2}`,
     scales `(x₂, x₃) ↦ (x₂/16, x₃/16)`, and rotates `(s(x₀)(x₁ - (2 - 2 x₀²)), x₃/16)` by
     `2π β(x₀)` on `{|x₀| ≤ 1/64, x₁ > 3/2}`.
   - Maps `whitneyModelOuterThickOpen` smoothly and injectively into itself, maps
     `whitneyModelOuterCollar` into itself, preserves sheets `A` and `B` identically, fixes
     `Sheet A ∩ Sheet B` pointwise, has Jacobian determinant `s(x₀)/256 > 0`, and **flips**
     `spinSignSO5Loop (collarFrameSO5 F (φ ∘ whitneyCollarTwist)) = !(spinSignSO5Loop (collarFrameSO5 F φ))`!
   - **`exists_spinCompatible_outerCollarSystem_4d`**: unconditionally upgrades ANY
     `SmoothOuterCollarSystem` on a stably parallelizable 4-manifold to one satisfying
     `∀ k, IsSpinCompatibleWhitneyCollar (C'.φ k)`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace Matrix Matrix.Norms.Operator

/-! ## Part 3 — Explicit `5 × 5` Gram–Schmidt (`gs5`), `spinSignSO5Loop_gs5_mul`, & Collar Spin Parity -/

section GramSchmidt5AndCollarSpinParity

/-- Extract column `j : Fin 5` of a `5 × 5` matrix as a vector in `Euc 5`. -/
def mat5Col (A : Matrix (Fin 5) (Fin 5) ℝ) (j : Fin 5) : Euc 5 :=
  WithLp.toLp 2 (fun i => A i j)

/-- Assemble a `5 × 5` matrix from 5 column vectors in `Euc 5`. -/
def ofCols5 (v : Fin 5 → Euc 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => v j i

lemma mat5Col_ofCols5 (v : Fin 5 → Euc 5) (j : Fin 5) : mat5Col (ofCols5 v) j = v j := by
  ext i; rfl

lemma ofCols5_mat5Col (A : Matrix (Fin 5) (Fin 5) ℝ) : ofCols5 (mat5Col A) = A := by
  ext i j; rfl

lemma inner_mat5Col (A B : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    ⟪mat5Col A i, mat5Col B j⟫ = (Aᵀ * B) i j := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, mat5Col, Matrix.transpose_apply]
  exact mul_comm _ _

lemma mat5Col_mul (A B : Matrix (Fin 5) (Fin 5) ℝ) (j : Fin 5) :
    mat5Col (A * B) j = ∑ k : Fin 5, B k j • mat5Col A k := by
  ext i
  simp only [mat5Col, Matrix.mul_apply, PiLp.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma mat5Col_linearIndependent_of_det_ne_zero {A : Matrix (Fin 5) (Fin 5) ℝ} (hdet : A.det ≠ 0) :
    LinearIndependent ℝ (mat5Col A) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : A.mulVec c = 0 := by
    ext i
    have hi := congrArg (fun v : Euc 5 => v i) hc
    simp only [PiLp.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mat5Col] at hi
    rw [Matrix.mulVec, dotProduct]
    simpa only [mul_comm] using hi
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hzero : c = 0 := by
    have h1 := congrArg (fun v => A⁻¹.mulVec v) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  intro i; rw [hzero]; rfl

/-- Explicit 5-column Gram–Schmidt orthogonalization `gs5Vec : Matrix (Fin 5) (Fin 5) ℝ → Fin 5 → Euc 5`. -/
def gs5Vec (A : Matrix (Fin 5) (Fin 5) ℝ) : Fin 5 → Euc 5 :=
  let w0 := mat5Col A 0
  let u0 := ‖w0‖⁻¹ • w0
  let w1 := mat5Col A 1 - ⟪u0, mat5Col A 1⟫ • u0
  let u1 := ‖w1‖⁻¹ • w1
  let w2 := mat5Col A 2 - ⟪u0, mat5Col A 2⟫ • u0 - ⟪u1, mat5Col A 2⟫ • u1
  let u2 := ‖w2‖⁻¹ • w2
  let w3 := mat5Col A 3 - ⟪u0, mat5Col A 3⟫ • u0 - ⟪u1, mat5Col A 3⟫ • u1 - ⟪u2, mat5Col A 3⟫ • u2
  let u3 := ‖w3‖⁻¹ • w3
  let w4 := mat5Col A 4 - ⟪u0, mat5Col A 4⟫ • u0 - ⟪u1, mat5Col A 4⟫ • u1 -
            ⟪u2, mat5Col A 4⟫ • u2 - ⟪u3, mat5Col A 4⟫ • u3
  let u4 := ‖w4‖⁻¹ • w4
  fun j => match j with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4

/-- Explicit `5 × 5` Gram–Schmidt matrix `gs5 A ∈ SO(5)` for every `A` with `0 < A.det`. -/
def gs5 (A : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  ofCols5 (gs5Vec A)

/-- Core Gram–Schmidt invariants on `{A | A.det ≠ 0}`: nonvanishing orthogonal residuals,
orthonormal columns, strictly upper-triangular positive-diagonal `R = (gs5 A)ᵀ * A`, and `A = gs5 A * R`! -/
lemma gs5_qr_props {A : Matrix (Fin 5) (Fin 5) ℝ} (hdet : A.det ≠ 0) :
    let Q := gs5 A
    let R := Qᵀ * A
    Qᵀ * Q = 1 ∧
    A = Q * R ∧
    (∀ i j : Fin 5, j < i → R i j = 0) ∧
    (∀ i : Fin 5, 0 < R i i) := by
  have hli := mat5Col_linearIndependent_of_det_ne_zero hdet
  have hcomb_ne : ∀ (k : Fin 5) (c : Fin 5 → ℝ), c k = 1 → (∀ j : Fin 5, k < j → c j = 0) →
      ∑ j : Fin 5, c j • mat5Col A j ≠ 0 := fun k c hck _ h0 => by
    have := Fintype.linearIndependent_iff.mp hli c h0 k
    linarith
  set a0 := mat5Col A 0; set a1 := mat5Col A 1; set a2 := mat5Col A 2
  set a3 := mat5Col A 3; set a4 := mat5Col A 4
  set w0 := a0; set u0 := ‖w0‖⁻¹ • w0
  set w1 := a1 - ⟪u0, a1⟫ • u0; set u1 := ‖w1‖⁻¹ • w1
  set w2 := a2 - ⟪u0, a2⟫ • u0 - ⟪u1, a2⟫ • u1; set u2 := ‖w2‖⁻¹ • w2
  set w3 := a3 - ⟪u0, a3⟫ • u0 - ⟪u1, a3⟫ • u1 - ⟪u2, a3⟫ • u2; set u3 := ‖w3‖⁻¹ • w3
  set w4 := a4 - ⟪u0, a4⟫ • u0 - ⟪u1, a4⟫ • u1 - ⟪u2, a4⟫ • u2 - ⟪u3, a4⟫ • u3; set u4 := ‖w4‖⁻¹ • w4
  -- Step 0: `w0 ≠ 0`, `‖u0‖ = 1`
  have hw0_ne : w0 ≠ 0 := by
    have h := hcomb_ne 0 ![1, 0, 0, 0, 0] rfl (fun j hj => by fin_cases j <;> simp_all)
    simpa [Fin.sum_univ_five, w0, a0] using h
  have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0_ne
  have hu0_n : ‖u0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw0_pos), inv_mul_cancel₀ hw0_pos.ne']
  have hu0_i : ⟪u0, u0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu0_n, one_pow]
  -- Step 1: `w1 ≠ 0`, `‖u1‖ = 1`, `⟪u0, u1⟫ = 0`
  have hw1_ne : w1 ≠ 0 := by
    have h := hcomb_ne 1 ![-⟪u0, a1⟫ * ‖w0‖⁻¹, 1, 0, 0, 0] rfl (fun j hj => by fin_cases j <;> simp_all)
    have hEq : w1 = ∑ j : Fin 5, (![-⟪u0, a1⟫ * ‖w0‖⁻¹, 1, 0, 0, 0] : Fin 5 → ℝ) j • mat5Col A j := by
      simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, one_smul, w1, u0, w0, a0, a1]
      rw [smul_smul, neg_mul, neg_smul]; abel
    rwa [hEq]
  have hw1_pos : 0 < ‖w1‖ := norm_pos_iff.mpr hw1_ne
  have hu1_n : ‖u1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw1_pos), inv_mul_cancel₀ hw1_pos.ne']
  have hu1_i : ⟪u1, u1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1_n, one_pow]
  have hw1_o0 : ⟪u0, w1⟫ = 0 := by
    dsimp only [w1]; rw [inner_sub_right, inner_smul_right, hu0_i, mul_one, sub_self]
  have hu01 : ⟪u0, u1⟫ = 0 := by dsimp only [u1]; rw [inner_smul_right, hw1_o0, mul_zero]
  have hu10 : ⟪u1, u0⟫ = 0 := by rw [real_inner_comm]; exact hu01
  -- Step 2: `w2 ≠ 0`, `‖u2‖ = 1`, `⟪u0, u2⟫ = ⟪u1, u2⟫ = 0`
  have hw2_ne : w2 ≠ 0 := by
    intro h0
    have ha2_span : a2 = ⟪u0, a2⟫ • u0 + ⟪u1, a2⟫ • u1 := by
      have : a2 - ⟪u0, a2⟫ • u0 - ⟪u1, a2⟫ • u1 = 0 := h0
      calc a2 = (a2 - ⟪u0, a2⟫ • u0 - ⟪u1, a2⟫ • u1) + (⟪u0, a2⟫ • u0 + ⟪u1, a2⟫ • u1) := by abel
        _ = ⟪u0, a2⟫ • u0 + ⟪u1, a2⟫ • u1 := by rw [this, zero_add]
    let c0 : ℝ := -(⟪u0, a2⟫ * ‖w0‖⁻¹ - ⟪u1, a2⟫ * ‖w1‖⁻¹ * ⟪u0, a1⟫ * ‖w0‖⁻¹)
    let c1 : ℝ := -(⟪u1, a2⟫ * ‖w1‖⁻¹)
    have h := hcomb_ne 2 ![c0, c1, 1, 0, 0] rfl (fun j hj => by fin_cases j <;> simp_all)
    apply h
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      zero_smul, add_zero, one_smul]
    change c0 • a0 + c1 • a1 + a2 = 0
    rw [ha2_span]; dsimp only [u1, w1, u0, w0, c0, c1]; module
  have hw2_pos : 0 < ‖w2‖ := norm_pos_iff.mpr hw2_ne
  have hu2_n : ‖u2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw2_pos), inv_mul_cancel₀ hw2_pos.ne']
  have hu2_i : ⟪u2, u2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu2_n, one_pow]
  have hw2_o0 : ⟪u0, w2⟫ = 0 := by
    dsimp only [w2]; rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hu0_i, hu01]; ring
  have hw2_o1 : ⟪u1, w2⟫ = 0 := by
    dsimp only [w2]; rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hu10, hu1_i]; ring
  have hu02 : ⟪u0, u2⟫ = 0 := by dsimp only [u2]; rw [inner_smul_right, hw2_o0, mul_zero]
  have hu20 : ⟪u2, u0⟫ = 0 := by rw [real_inner_comm]; exact hu02
  have hu12 : ⟪u1, u2⟫ = 0 := by dsimp only [u2]; rw [inner_smul_right, hw2_o1, mul_zero]
  have hu21 : ⟪u2, u1⟫ = 0 := by rw [real_inner_comm]; exact hu12
  -- Step 3: `w3 ≠ 0`, `‖u3‖ = 1`, orthogonal to `u0, u1, u2`
  have hw3_ne : w3 ≠ 0 := by
    intro h0
    have hsp : ∀ v ∈ Submodule.span ℝ {a0, a1, a2}, v ∈ Submodule.span ℝ {a0, a1, a2} := fun _ h => h
    have hu0_sp : u0 ∈ Submodule.span ℝ {a0, a1, a2} :=
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hu1_sp : u1 ∈ Submodule.span ℝ {a0, a1, a2} :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hu0_sp))
    have hu2_sp : u2 ∈ Submodule.span ℝ {a0, a1, a2} :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hu0_sp))
        (Submodule.smul_mem _ _ hu1_sp))
    have ha3_eq : a3 = ⟪u0, a3⟫ • u0 + ⟪u1, a3⟫ • u1 + ⟪u2, a3⟫ • u2 := by
      have : a3 - ⟪u0, a3⟫ • u0 - ⟪u1, a3⟫ • u1 - ⟪u2, a3⟫ • u2 = 0 := h0
      calc a3 = (a3 - ⟪u0, a3⟫ • u0 - ⟪u1, a3⟫ • u1 - ⟪u2, a3⟫ • u2) +
            (⟪u0, a3⟫ • u0 + ⟪u1, a3⟫ • u1 + ⟪u2, a3⟫ • u2) := by abel
        _ = ⟪u0, a3⟫ • u0 + ⟪u1, a3⟫ • u1 + ⟪u2, a3⟫ • u2 := by rw [this, zero_add]
    have ha3_sp : a3 ∈ Submodule.span ℝ {a0, a1, a2} := by
      rw [ha3_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hu0_sp) (Submodule.smul_mem _ _ hu1_sp))
        (Submodule.smul_mem _ _ hu2_sp)
    have hmem : mat5Col A 3 ∈ Submodule.span ℝ (mat5Col A '' ({(0 : Fin 5), 1, 2})) := by
      convert ha3_sp using 2; ext x; simp [a0, a1, a2]
    have hnot := (linearIndependent_iff_notMem_span.mp hli) (3 : Fin 5)
    exact hnot (Submodule.span_mono (Set.image_subset _ (by intro j hj; simp at hj ⊢; rcases hj with rfl | rfl | rfl <;> decide)) hmem)
  have hw3_pos : 0 < ‖w3‖ := norm_pos_iff.mpr hw3_ne
  have hu3_n : ‖u3‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw3_pos), inv_mul_cancel₀ hw3_pos.ne']
  have hu3_i : ⟪u3, u3⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu3_n, one_pow]
  have hw3_o0 : ⟪u0, w3⟫ = 0 := by
    dsimp only [w3]; rw [inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, hu0_i, hu01, hu02]; ring
  have hw3_o1 : ⟪u1, w3⟫ = 0 := by
    dsimp only [w3]; rw [inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, hu10, hu1_i, hu12]; ring
  have hw3_o2 : ⟪u2, w3⟫ = 0 := by
    dsimp only [w3]; rw [inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, hu20, hu21, hu2_i]; ring
  have hu03 : ⟪u0, u3⟫ = 0 := by dsimp only [u3]; rw [inner_smul_right, hw3_o0, mul_zero]
  have hu30 : ⟪u3, u0⟫ = 0 := by rw [real_inner_comm]; exact hu03
  have hu13 : ⟪u1, u3⟫ = 0 := by dsimp only [u3]; rw [inner_smul_right, hw3_o1, mul_zero]
  have hu31 : ⟪u3, u1⟫ = 0 := by rw [real_inner_comm]; exact hu13
  have hu23 : ⟪u2, u3⟫ = 0 := by dsimp only [u3]; rw [inner_smul_right, hw3_o2, mul_zero]
  have hu32 : ⟪u3, u2⟫ = 0 := by rw [real_inner_comm]; exact hu23
  -- Step 4: `w4 ≠ 0`, `‖u4‖ = 1`, orthogonal to `u0, u1, u2, u3`
  have hw4_ne : w4 ≠ 0 := by
    intro h0
    have hu0_sp : u0 ∈ Submodule.span ℝ {a0, a1, a2, a3} :=
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hu1_sp : u1 ∈ Submodule.span ℝ {a0, a1, a2, a3} :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hu0_sp))
    have hu2_sp : u2 ∈ Submodule.span ℝ {a0, a1, a2, a3} :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hu0_sp))
        (Submodule.smul_mem _ _ hu1_sp))
    have hu3_sp : u3 ∈ Submodule.span ℝ {a0, a1, a2, a3} :=
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _ hu0_sp))
        (Submodule.smul_mem _ _ hu1_sp)) (Submodule.smul_mem _ _ hu2_sp))
    have ha4_eq : a4 = ⟪u0, a4⟫ • u0 + ⟪u1, a4⟫ • u1 + ⟪u2, a4⟫ • u2 + ⟪u3, a4⟫ • u3 := by
      have : a4 - ⟪u0, a4⟫ • u0 - ⟪u1, a4⟫ • u1 - ⟪u2, a4⟫ • u2 - ⟪u3, a4⟫ • u3 = 0 := h0
      calc a4 = (a4 - ⟪u0, a4⟫ • u0 - ⟪u1, a4⟫ • u1 - ⟪u2, a4⟫ • u2 - ⟪u3, a4⟫ • u3) +
            (⟪u0, a4⟫ • u0 + ⟪u1, a4⟫ • u1 + ⟪u2, a4⟫ • u2 + ⟪u3, a4⟫ • u3) := by abel
        _ = ⟪u0, a4⟫ • u0 + ⟪u1, a4⟫ • u1 + ⟪u2, a4⟫ • u2 + ⟪u3, a4⟫ • u3 := by rw [this, zero_add]
    have ha4_sp : a4 ∈ Submodule.span ℝ {a0, a1, a2, a3} := by
      rw [ha4_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hu0_sp) (Submodule.smul_mem _ _ hu1_sp))
        (Submodule.smul_mem _ _ hu2_sp)) (Submodule.smul_mem _ _ hu3_sp)
    have hmem : mat5Col A 4 ∈ Submodule.span ℝ (mat5Col A '' ({(0 : Fin 5), 1, 2, 3})) := by
      convert ha4_sp using 2; ext x; simp [a0, a1, a2, a3]
    have hnot := (linearIndependent_iff_notMem_span.mp hli) (4 : Fin 5)
    exact hnot (Submodule.span_mono (Set.image_subset _ (by intro j hj; simp at hj ⊢; rcases hj with rfl | rfl | rfl | rfl <;> decide)) hmem)
  have hw4_pos : 0 < ‖w4‖ := norm_pos_iff.mpr hw4_ne
  have hu4_n : ‖u4‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw4_pos), inv_mul_cancel₀ hw4_pos.ne']
  have hu4_i : ⟪u4, u4⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu4_n, one_pow]
  have hw4_o0 : ⟪u0, w4⟫ = 0 := by
    dsimp only [w4]; rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hu0_i, hu01, hu02, hu03]; ring
  have hw4_o1 : ⟪u1, w4⟫ = 0 := by
    dsimp only [w4]; rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hu10, hu1_i, hu12, hu13]; ring
  have hw4_o2 : ⟪u2, w4⟫ = 0 := by
    dsimp only [w4]; rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hu20, hu21, hu2_i, hu23]; ring
  have hw4_o3 : ⟪u3, w4⟫ = 0 := by
    dsimp only [w4]; rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hu30, hu31, hu32, hu3_i]; ring
  have hu04 : ⟪u0, u4⟫ = 0 := by dsimp only [u4]; rw [inner_smul_right, hw4_o0, mul_zero]
  have hu40 : ⟪u4, u0⟫ = 0 := by rw [real_inner_comm]; exact hu04
  have hu14 : ⟪u1, u4⟫ = 0 := by dsimp only [u4]; rw [inner_smul_right, hw4_o1, mul_zero]
  have hu41 : ⟪u4, u1⟫ = 0 := by rw [real_inner_comm]; exact hu14
  have hu24 : ⟪u2, u4⟫ = 0 := by dsimp only [u4]; rw [inner_smul_right, hw4_o2, mul_zero]
  have hu42 : ⟪u4, u2⟫ = 0 := by rw [real_inner_comm]; exact hu24
  have hu34 : ⟪u3, u4⟫ = 0 := by dsimp only [u4]; rw [inner_smul_right, hw4_o3, mul_zero]
  have hu43 : ⟪u4, u3⟫ = 0 := by rw [real_inner_comm]; exact hu34
  -- Assemble `Qᵀ * Q = 1`!
  have hQ_orth : (gs5 A)ᵀ * gs5 A = 1 := by
    ext i j
    rw [← inner_mat5Col, Matrix.one_apply]
    change ⟪gs5Vec A i, gs5Vec A j⟫ = _
    fin_cases i <;> fin_cases j <;>
      simp only [gs5Vec, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        hu0_i, hu1_i, hu2_i, hu3_i, hu4_i,
        hu01, hu10, hu02, hu20, hu03, hu30, hu04, hu40,
        hu12, hu21, hu13, hu31, hu14, hu41,
        hu23, hu32, hu24, hu42, hu34, hu43]
  have hA_eq : A = gs5 A * ((gs5 A)ᵀ * A) := by
    rw [← Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp hQ_orth, Matrix.one_mul]
  -- Express `a0..a4` in the `u0..u4` basis!
  have ha0_u : a0 = ‖w0‖ • u0 := by dsimp only [u0, w0]; rw [smul_smul, mul_inv_cancel₀ hw0_pos.ne', one_smul]
  have ha1_u : a1 = ⟪u0, a1⟫ • u0 + ‖w1‖ • u1 := by
    have h1 : ‖w1‖ • u1 = w1 := by dsimp only [u1]; rw [smul_smul, mul_inv_cancel₀ hw1_pos.ne', one_smul]
    rw [h1]; dsimp only [w1]; abel
  have ha2_u : a2 = ⟪u0, a2⟫ • u0 + ⟪u1, a2⟫ • u1 + ‖w2‖ • u2 := by
    have h2 : ‖w2‖ • u2 = w2 := by dsimp only [u2]; rw [smul_smul, mul_inv_cancel₀ hw2_pos.ne', one_smul]
    rw [h2]; dsimp only [w2]; abel
  have ha3_u : a3 = ⟪u0, a3⟫ • u0 + ⟪u1, a3⟫ • u1 + ⟪u2, a3⟫ • u2 + ‖w3‖ • u3 := by
    have h3 : ‖w3‖ • u3 = w3 := by dsimp only [u3]; rw [smul_smul, mul_inv_cancel₀ hw3_pos.ne', one_smul]
    rw [h3]; dsimp only [w3]; abel
  have ha4_u : a4 = ⟪u0, a4⟫ • u0 + ⟪u1, a4⟫ • u1 + ⟪u2, a4⟫ • u2 + ⟪u3, a4⟫ • u3 + ‖w4‖ • u4 := by
    have h4 : ‖w4‖ • u4 = w4 := by dsimp only [u4]; rw [smul_smul, mul_inv_cancel₀ hw4_pos.ne', one_smul]
    rw [h4]; dsimp only [w4]; abel
  refine ⟨hQ_orth, hA_eq, ?_, ?_⟩
  · intro i j hij
    rw [← inner_mat5Col]
    change ⟪gs5Vec A i, mat5Col A j⟫ = 0
    fin_cases i <;> fin_cases j <;> (try omega)
    · change ⟪u1, a0⟫ = 0; rw [ha0_u, inner_smul_right, hu10, mul_zero]
    · change ⟪u2, a0⟫ = 0; rw [ha0_u, inner_smul_right, hu20, mul_zero]
    · change ⟪u2, a1⟫ = 0; rw [ha1_u, inner_add_right, inner_smul_right, inner_smul_right, hu20, hu21]; ring
    · change ⟪u3, a0⟫ = 0; rw [ha0_u, inner_smul_right, hu30, mul_zero]
    · change ⟪u3, a1⟫ = 0; rw [ha1_u, inner_add_right, inner_smul_right, inner_smul_right, hu30, hu31]; ring
    · change ⟪u3, a2⟫ = 0; rw [ha2_u, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hu30, hu31, hu32]; ring
    · change ⟪u4, a0⟫ = 0; rw [ha0_u, inner_smul_right, hu40, mul_zero]
    · change ⟪u4, a1⟫ = 0; rw [ha1_u, inner_add_right, inner_smul_right, inner_smul_right, hu40, hu41]; ring
    · change ⟪u4, a2⟫ = 0; rw [ha2_u, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hu40, hu41, hu42]; ring
    · change ⟪u4, a3⟫ = 0; rw [ha3_u, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hu40, hu41, hu42, hu43]; ring
  · intro i
    rw [← inner_mat5Col]
    change 0 < ⟪gs5Vec A i, mat5Col A i⟫
    fin_cases i
    · change 0 < ⟪u0, a0⟫; rw [ha0_u, inner_smul_right, hu0_i, mul_one]; exact hw0_pos
    · change 0 < ⟪u1, a1⟫; rw [ha1_u, inner_add_right, inner_smul_right, inner_smul_right, hu10, hu1_i]; linarith
    · change 0 < ⟪u2, a2⟫; rw [ha2_u, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hu20, hu21, hu2_i]; linarith
    · change 0 < ⟪u3, a3⟫; rw [ha3_u, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hu30, hu31, hu32, hu3_i]; linarith
    · change 0 < ⟪u4, a4⟫; rw [ha4_u, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hu40, hu41, hu42, hu43, hu4_i]; linarith

lemma det_of_upperTriangular5 {U : Matrix (Fin 5) (Fin 5) ℝ}
    (hU_up : ∀ i j : Fin 5, j < i → U i j = 0) :
    U.det = ∏ i : Fin 5, U i i := by
  exact Matrix.det_of_upperTriangular (fun {i j} hij => hU_up i j hij)

lemma isSO5_gs5 {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : 0 < A.det) : IsSO5 (gs5 A) := by
  obtain ⟨hQ_orth, hA_eq, hR_up, hR_pos⟩ := gs5_qr_props hA.ne'
  refine ⟨hQ_orth, ?_⟩
  have hR_det : 0 < ((gs5 A)ᵀ * A).det := by
    rw [det_of_upperTriangular5 hR_up]
    exact Finset.prod_pos fun i _ => hR_pos i
  have hpm : (gs5 A).det = 1 ∨ (gs5 A).det = -1 := by
    have h := congrArg Matrix.det hQ_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact sq_eq_one_iff.mp (by nlinarith)
  have hdet_eq : A.det = (gs5 A).det * ((gs5 A)ᵀ * A).det := by
    conv_lhs => rw [hA_eq]; rw [Matrix.det_mul]
  rcases hpm with h1 | hm1
  · exact h1
  · exfalso; rw [hm1] at hdet_eq; nlinarith

/-- Uniqueness of QR decomposition: for `Q ∈ SO(5)` and upper-triangular positive-diagonal `V`,
`gs5 (Q * V) = Q` identically! -/
lemma gs5_eq_of_QR {Q V : Matrix (Fin 5) (Fin 5) ℝ} (hQ : IsSO5 Q)
    (hV_up : ∀ i j : Fin 5, j < i → V i j = 0) (hV_pos : ∀ i : Fin 5, 0 < V i i) :
    gs5 (Q * V) = Q := by
  have hq_o : ∀ i j : Fin 5, ⟪mat5Col Q i, mat5Col Q j⟫ = if i = j then 1 else 0 := fun i j => by
    rw [inner_mat5Col, hQ.1, Matrix.one_apply]
  have hq_n : ∀ i : Fin 5, ‖mat5Col Q i‖ = 1 := fun i => by
    have h := hq_o i i; rw [if_pos rfl, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (mat5Col Q i)]
  have hcol : ∀ j : Fin 5, mat5Col (Q * V) j = ∑ k ∈ Finset.Iic j, V k j • mat5Col Q k := fun j => by
    rw [mat5Col_mul]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have hlt : j < k := lt_of_not_ge (by simpa using hk)
    rw [hV_up k j hlt, zero_smul]
  have hc0 : mat5Col (Q * V) 0 = V 0 0 • mat5Col Q 0 := by
    rw [hcol 0]; simp
  have hc1 : mat5Col (Q * V) 1 = V 0 1 • mat5Col Q 0 + V 1 1 • mat5Col Q 1 := by
    rw [hcol 1]; rw [show Finset.Iic (1 : Fin 5) = {0, 1} by decide]
    rw [Finset.sum_pair (by decide)]
  have hc2 : mat5Col (Q * V) 2 = V 0 2 • mat5Col Q 0 + V 1 2 • mat5Col Q 1 + V 2 2 • mat5Col Q 2 := by
    rw [hcol 2]; rw [show Finset.Iic (2 : Fin 5) = {0, 1, 2} by decide]
    simp [Finset.sum_insert, add_assoc]
  have hc3 : mat5Col (Q * V) 3 = V 0 3 • mat5Col Q 0 + V 1 3 • mat5Col Q 1 + V 2 3 • mat5Col Q 2 + V 3 3 • mat5Col Q 3 := by
    rw [hcol 3]; rw [show Finset.Iic (3 : Fin 5) = {0, 1, 2, 3} by decide]
    simp [Finset.sum_insert, add_assoc]
  have hc4 : mat5Col (Q * V) 4 = V 0 4 • mat5Col Q 0 + V 1 4 • mat5Col Q 1 + V 2 4 • mat5Col Q 2 + V 3 4 • mat5Col Q 3 + V 4 4 • mat5Col Q 4 := by
    rw [hcol 4]; rw [show Finset.Iic (4 : Fin 5) = {0, 1, 2, 3, 4} by decide]
    simp [Finset.sum_insert, add_assoc]
  have hnorm_smul : ∀ (c : ℝ) (i : Fin 5), 0 < c → ‖c • mat5Col Q i‖⁻¹ • (c • mat5Col Q i) = mat5Col Q i :=
    fun c i hc => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hq_n i, mul_one, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hu0 : gs5Vec (Q * V) 0 = mat5Col Q 0 := by
    change ‖mat5Col (Q * V) 0‖⁻¹ • mat5Col (Q * V) 0 = mat5Col Q 0
    rw [hc0]; exact hnorm_smul _ 0 (hV_pos 0)
  have hu1 : gs5Vec (Q * V) 1 = mat5Col Q 1 := by
    change ‖mat5Col (Q * V) 1 - ⟪gs5Vec (Q * V) 0, mat5Col (Q * V) 1⟫ • gs5Vec (Q * V) 0‖⁻¹ •
      (mat5Col (Q * V) 1 - ⟪gs5Vec (Q * V) 0, mat5Col (Q * V) 1⟫ • gs5Vec (Q * V) 0) = mat5Col Q 1
    rw [hu0, hc1]
    have hi0 : ⟪mat5Col Q 0, V 0 1 • mat5Col Q 0 + V 1 1 • mat5Col Q 1⟫ = V 0 1 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right, hq_o 0 0, hq_o 0 1]; simp
    rw [hi0, add_sub_cancel_left]; exact hnorm_smul _ 1 (hV_pos 1)
  have hu2 : gs5Vec (Q * V) 2 = mat5Col Q 2 := by
    change ‖mat5Col (Q * V) 2 - ⟪gs5Vec (Q * V) 0, mat5Col (Q * V) 2⟫ • gs5Vec (Q * V) 0 -
      ⟪gs5Vec (Q * V) 1, mat5Col (Q * V) 2⟫ • gs5Vec (Q * V) 1‖⁻¹ • _ = mat5Col Q 2
    rw [hu0, hu1, hc2]
    have hi0 : ⟪mat5Col Q 0, V 0 2 • mat5Col Q 0 + V 1 2 • mat5Col Q 1 + V 2 2 • mat5Col Q 2⟫ = V 0 2 := by
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 0 0, hq_o 0 1, hq_o 0 2]; simp
    have hi1 : ⟪mat5Col Q 1, V 0 2 • mat5Col Q 0 + V 1 2 • mat5Col Q 1 + V 2 2 • mat5Col Q 2⟫ = V 1 2 := by
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 1 0, hq_o 1 1, hq_o 1 2]; simp
    rw [hi0, hi1]
    have hsub : V 0 2 • mat5Col Q 0 + V 1 2 • mat5Col Q 1 + V 2 2 • mat5Col Q 2 -
        V 0 2 • mat5Col Q 0 - V 1 2 • mat5Col Q 1 = V 2 2 • mat5Col Q 2 := by abel
    rw [hsub]; exact hnorm_smul _ 2 (hV_pos 2)
  have hu3 : gs5Vec (Q * V) 3 = mat5Col Q 3 := by
    change ‖mat5Col (Q * V) 3 - ⟪gs5Vec (Q * V) 0, mat5Col (Q * V) 3⟫ • gs5Vec (Q * V) 0 -
      ⟪gs5Vec (Q * V) 1, mat5Col (Q * V) 3⟫ • gs5Vec (Q * V) 1 -
      ⟪gs5Vec (Q * V) 2, mat5Col (Q * V) 3⟫ • gs5Vec (Q * V) 2‖⁻¹ • _ = mat5Col Q 3
    rw [hu0, hu1, hu2, hc3]
    have hi0 : ⟪mat5Col Q 0, V 0 3 • mat5Col Q 0 + V 1 3 • mat5Col Q 1 + V 2 3 • mat5Col Q 2 + V 3 3 • mat5Col Q 3⟫ = V 0 3 := by
      rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 0 0, hq_o 0 1, hq_o 0 2, hq_o 0 3]; simp
    have hi1 : ⟪mat5Col Q 1, V 0 3 • mat5Col Q 0 + V 1 3 • mat5Col Q 1 + V 2 3 • mat5Col Q 2 + V 3 3 • mat5Col Q 3⟫ = V 1 3 := by
      rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 1 0, hq_o 1 1, hq_o 1 2, hq_o 1 3]; simp
    have hi2 : ⟪mat5Col Q 2, V 0 3 • mat5Col Q 0 + V 1 3 • mat5Col Q 1 + V 2 3 • mat5Col Q 2 + V 3 3 • mat5Col Q 3⟫ = V 2 3 := by
      rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 2 0, hq_o 2 1, hq_o 2 2, hq_o 2 3]; simp
    rw [hi0, hi1, hi2]
    have hsub : V 0 3 • mat5Col Q 0 + V 1 3 • mat5Col Q 1 + V 2 3 • mat5Col Q 2 + V 3 3 • mat5Col Q 3 -
        V 0 3 • mat5Col Q 0 - V 1 3 • mat5Col Q 1 - V 2 3 • mat5Col Q 2 = V 3 3 • mat5Col Q 3 := by abel
    rw [hsub]; exact hnorm_smul _ 3 (hV_pos 3)
  have hu4 : gs5Vec (Q * V) 4 = mat5Col Q 4 := by
    change ‖mat5Col (Q * V) 4 - ⟪gs5Vec (Q * V) 0, mat5Col (Q * V) 4⟫ • gs5Vec (Q * V) 0 -
      ⟪gs5Vec (Q * V) 1, mat5Col (Q * V) 4⟫ • gs5Vec (Q * V) 1 -
      ⟪gs5Vec (Q * V) 2, mat5Col (Q * V) 4⟫ • gs5Vec (Q * V) 2 -
      ⟪gs5Vec (Q * V) 3, mat5Col (Q * V) 4⟫ • gs5Vec (Q * V) 3‖⁻¹ • _ = mat5Col Q 4
    rw [hu0, hu1, hu2, hu3, hc4]
    have hi0 : ⟪mat5Col Q 0, V 0 4 • mat5Col Q 0 + V 1 4 • mat5Col Q 1 + V 2 4 • mat5Col Q 2 + V 3 4 • mat5Col Q 3 + V 4 4 • mat5Col Q 4⟫ = V 0 4 := by
      rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 0 0, hq_o 0 1, hq_o 0 2, hq_o 0 3, hq_o 0 4]; simp
    have hi1 : ⟪mat5Col Q 1, V 0 4 • mat5Col Q 0 + V 1 4 • mat5Col Q 1 + V 2 4 • mat5Col Q 2 + V 3 4 • mat5Col Q 3 + V 4 4 • mat5Col Q 4⟫ = V 1 4 := by
      rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 1 0, hq_o 1 1, hq_o 1 2, hq_o 1 3, hq_o 1 4]; simp
    have hi2 : ⟪mat5Col Q 2, V 0 4 • mat5Col Q 0 + V 1 4 • mat5Col Q 1 + V 2 4 • mat5Col Q 2 + V 3 4 • mat5Col Q 3 + V 4 4 • mat5Col Q 4⟫ = V 2 4 := by
      rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 2 0, hq_o 2 1, hq_o 2 2, hq_o 2 3, hq_o 2 4]; simp
    have hi3 : ⟪mat5Col Q 3, V 0 4 • mat5Col Q 0 + V 1 4 • mat5Col Q 1 + V 2 4 • mat5Col Q 2 + V 3 4 • mat5Col Q 3 + V 4 4 • mat5Col Q 4⟫ = V 3 4 := by
      rw [inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        hq_o 3 0, hq_o 3 1, hq_o 3 2, hq_o 3 3, hq_o 3 4]; simp
    rw [hi0, hi1, hi2, hi3]
    have hsub : V 0 4 • mat5Col Q 0 + V 1 4 • mat5Col Q 1 + V 2 4 • mat5Col Q 2 + V 3 4 • mat5Col Q 3 + V 4 4 • mat5Col Q 4 -
        V 0 4 • mat5Col Q 0 - V 1 4 • mat5Col Q 1 - V 2 4 • mat5Col Q 2 - V 3 4 • mat5Col Q 3 = V 4 4 • mat5Col Q 4 := by abel
    rw [hsub]; exact hnorm_smul _ 4 (hV_pos 4)
  ext i j
  change gs5Vec (Q * V) j i = Q i j
  fin_cases j
  · exact congrArg (fun v : Euc 5 => v i) hu0
  · exact congrArg (fun v : Euc 5 => v i) hu1
  · exact congrArg (fun v : Euc 5 => v i) hu2
  · exact congrArg (fun v : Euc 5 => v i) hu3
  · exact congrArg (fun v : Euc 5 => v i) hu4

lemma gs5_eq_self_of_isSO5 {Q : Matrix (Fin 5) (Fin 5) ℝ} (hQ : IsSO5 Q) : gs5 Q = Q := by
  have h := gs5_eq_of_QR hQ (V := 1) (fun i j hij => Matrix.one_apply_ne hij.ne') (fun i => by simp)
  simpa using h

lemma gs5_mul_upper {A U : Matrix (Fin 5) (Fin 5) ℝ} (hA : 0 < A.det)
    (hU_up : ∀ i j : Fin 5, j < i → U i j = 0) (hU_pos : ∀ i : Fin 5, 0 < U i i) :
    gs5 (A * U) = gs5 A := by
  obtain ⟨_, hA_eq, hR_up, hR_pos⟩ := gs5_qr_props hA.ne'
  have hQ : IsSO5 (gs5 A) := isSO5_gs5 hA
  set R := (gs5 A)ᵀ * A
  have hRU_up : ∀ i j : Fin 5, j < i → (R * U) i j = 0 := fun i j hij => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [hR_up i k hki, zero_mul]
    · rw [hU_up k j (lt_of_lt_of_le hij (le_of_not_gt hki)), mul_zero]
  have hRU_pos : ∀ i : Fin 5, 0 < (R * U) i i := fun i => by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · exact mul_pos (hR_pos i) (hU_pos i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hR_up i k hlt, zero_mul]
      · rw [hU_up k i hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  calc gs5 (A * U) = gs5 ((gs5 A * R) * U) := by conv_lhs => rw [hA_eq]
    _ = gs5 (gs5 A * (R * U)) := by rw [Matrix.mul_assoc]
    _ = gs5 A := gs5_eq_of_QR hQ hRU_up hRU_pos

lemma continuousOn_gs5 : ContinuousOn gs5 {A : Matrix (Fin 5) (Fin 5) ℝ | A.det ≠ 0} := by
  let S : Set (Matrix (Fin 5) (Fin 5) ℝ) := {A | A.det ≠ 0}
  have hcol_c : ∀ j : Fin 5, ContinuousOn (fun A => mat5Col A j) S := fun j =>
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply_apply i j)).continuousOn
  have hnorm_inv : ∀ {f : Matrix (Fin 5) (Fin 5) ℝ → Euc 5},
      ContinuousOn f S → (∀ A ∈ S, f A ≠ 0) →
      ContinuousOn (fun A => ‖f A‖⁻¹ • f A) S := fun hf hne =>
    ((hf.norm.inv₀ fun A hA => (norm_pos_iff.mpr (hne A hA)).ne').smul hf)
  have hne_res : ∀ A ∈ S,
      let w0 := mat5Col A 0
      let u0 := ‖w0‖⁻¹ • w0
      let w1 := mat5Col A 1 - ⟪u0, mat5Col A 1⟫ • u0
      let u1 := ‖w1‖⁻¹ • w1
      let w2 := mat5Col A 2 - ⟪u0, mat5Col A 2⟫ • u0 - ⟪u1, mat5Col A 2⟫ • u1
      let u2 := ‖w2‖⁻¹ • w2
      let w3 := mat5Col A 3 - ⟪u0, mat5Col A 3⟫ • u0 - ⟪u1, mat5Col A 3⟫ • u1 - ⟪u2, mat5Col A 3⟫ • u2
      let u3 := ‖w3‖⁻¹ • w3
      let w4 := mat5Col A 4 - ⟪u0, mat5Col A 4⟫ • u0 - ⟪u1, mat5Col A 4⟫ • u1 -
                ⟪u2, mat5Col A 4⟫ • u2 - ⟪u3, mat5Col A 4⟫ • u3
      w0 ≠ 0 ∧ w1 ≠ 0 ∧ w2 ≠ 0 ∧ w3 ≠ 0 ∧ w4 ≠ 0 := by
    intro A hA
    obtain ⟨hQ_orth, _, _, hR_pos⟩ := gs5_qr_props hA
    have hdiag_ne : ∀ j : Fin 5, gs5Vec A j ≠ 0 := fun j h0 => by
      have h1 := congrFun (congrFun hQ_orth j) j
      rw [← inner_mat5Col, Matrix.one_apply_eq] at h1
      change ⟪gs5Vec A j, gs5Vec A j⟫ = 1 at h1
      rw [h0, inner_zero_left] at h1; norm_num at h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; apply hdiag_ne 0; change ‖mat5Col A 0‖⁻¹ • mat5Col A 0 = 0; rw [h0, smul_zero]
    · intro h0; apply hdiag_ne 1; change ‖_‖⁻¹ • _ = 0; rw [h0, smul_zero]
    · intro h0; apply hdiag_ne 2; change ‖_‖⁻¹ • _ = 0; rw [h0, smul_zero]
    · intro h0; apply hdiag_ne 3; change ‖_‖⁻¹ • _ = 0; rw [h0, smul_zero]
    · intro h0; apply hdiag_ne 4; change ‖_‖⁻¹ • _ = 0; rw [h0, smul_zero]
  have hu0_c : ContinuousOn (fun A => gs5Vec A 0) S :=
    hnorm_inv (hcol_c 0) fun A hA => (hne_res A hA).1
  have hw1_c : ContinuousOn (fun A => mat5Col A 1 - ⟪gs5Vec A 0, mat5Col A 1⟫ • gs5Vec A 0) S :=
    (hcol_c 1).sub ((hu0_c.inner (hcol_c 1)).smul hu0_c)
  have hu1_c : ContinuousOn (fun A => gs5Vec A 1) S :=
    hnorm_inv hw1_c fun A hA => (hne_res A hA).2.1
  have hw2_c : ContinuousOn (fun A => mat5Col A 2 - ⟪gs5Vec A 0, mat5Col A 2⟫ • gs5Vec A 0 -
      ⟪gs5Vec A 1, mat5Col A 2⟫ • gs5Vec A 1) S :=
    ((hcol_c 2).sub ((hu0_c.inner (hcol_c 2)).smul hu0_c)).sub ((hu1_c.inner (hcol_c 2)).smul hu1_c)
  have hu2_c : ContinuousOn (fun A => gs5Vec A 2) S :=
    hnorm_inv hw2_c fun A hA => (hne_res A hA).2.2.1
  have hw3_c : ContinuousOn (fun A => mat5Col A 3 - ⟪gs5Vec A 0, mat5Col A 3⟫ • gs5Vec A 0 -
      ⟪gs5Vec A 1, mat5Col A 3⟫ • gs5Vec A 1 - ⟪gs5Vec A 2, mat5Col A 3⟫ • gs5Vec A 2) S :=
    (((hcol_c 3).sub ((hu0_c.inner (hcol_c 3)).smul hu0_c)).sub ((hu1_c.inner (hcol_c 3)).smul hu1_c)).sub
      ((hu2_c.inner (hcol_c 3)).smul hu2_c)
  have hu3_c : ContinuousOn (fun A => gs5Vec A 3) S :=
    hnorm_inv hw3_c fun A hA => (hne_res A hA).2.2.2.1
  have hw4_c : ContinuousOn (fun A => mat5Col A 4 - ⟪gs5Vec A 0, mat5Col A 4⟫ • gs5Vec A 0 -
      ⟪gs5Vec A 1, mat5Col A 4⟫ • gs5Vec A 1 - ⟪gs5Vec A 2, mat5Col A 4⟫ • gs5Vec A 2 -
      ⟪gs5Vec A 3, mat5Col A 4⟫ • gs5Vec A 3) S :=
    ((((hcol_c 4).sub ((hu0_c.inner (hcol_c 4)).smul hu0_c)).sub ((hu1_c.inner (hcol_c 4)).smul hu1_c)).sub
      ((hu2_c.inner (hcol_c 4)).smul hu2_c)).sub ((hu3_c.inner (hcol_c 4)).smul hu3_c)
  have hu4_c : ContinuousOn (fun A => gs5Vec A 4) S :=
    hnorm_inv hw4_c fun A hA => (hne_res A hA).2.2.2.2
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  have hj : ContinuousOn (fun A => gs5Vec A j) S := by
    fin_cases j
    · exact hu0_c
    · exact hu1_c
    · exact hu2_c
    · exact hu3_c
    · exact hu4_c
  exact (PiLp.continuous_apply 2 _ i).comp_continuousOn hj

/-- **Master `GL⁺(5)` Multiplicativity of `spinSignSO5Loop ∘ gs5`**:
for ANY continuous loops `A, B : ℝ → GL⁺(5)` (`0 < det` on `[0, 1]`, periodic at `0, 1`),
`spinSignSO5Loop (fun t => gs5 (A t * B t)) = (spinSignSO5Loop (fun t => gs5 (A t)) == spinSignSO5Loop (fun t => gs5 (B t)))`! -/
theorem spinSignSO5Loop_gs5_mul
    {A B : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    (hAc : ContinuousOn A (Set.Icc (0 : ℝ) 1)) (hAdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (A t).det)
    (hAl : A 1 = A 0)
    (hBc : ContinuousOn B (Set.Icc (0 : ℝ) 1)) (hBdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (B t).det)
    (hBl : B 1 = B 0) :
    spinSignSO5Loop (fun t => gs5 (A (max 0 (min 1 t)) * B (max 0 (min 1 t)))) =
      (spinSignSO5Loop (fun t => gs5 (A (max 0 (min 1 t)))) ==
       spinSignSO5Loop (fun t => gs5 (B (max 0 (min 1 t))))) := by
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_m : ∀ t, cl t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let A' : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => A (cl t)
  let B' : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => B (cl t)
  have hA'c : Continuous A' := hAc.comp_continuous hcl_c hcl_m
  have hB'c : Continuous B' := hBc.comp_continuous hcl_c hcl_m
  have hA'd : ∀ t, 0 < (A' t).det := fun t => hAdet (cl t) (hcl_m t)
  have hB'd : ∀ t, 0 < (B' t).det := fun t => hBdet (cl t) (hcl_m t)
  have hQA_c : Continuous (fun t => gs5 (A' t)) :=
    continuousOn_gs5.comp_continuous hA'c fun t => (hA'd t).ne'
  have hQB_c : Continuous (fun t => gs5 (B' t)) :=
    continuousOn_gs5.comp_continuous hB'c fun t => (hB'd t).ne'
  have hmat_mul_c : ∀ {X : Type*} [TopologicalSpace X] {f g : X → Matrix (Fin 5) (Fin 5) ℝ},
      Continuous f → Continuous g → Continuous (fun x => f x * g x) := fun {X _ f g} hf hg => by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hEq : (fun x => (f x * g x) i j) = fun x => ∑ k : Fin 5, f x i k * g x k j := by funext x; simp [Matrix.mul_apply]
    rw [hEq]; exact continuous_finset_sum _ fun k _ =>
      ((continuous_apply_apply i k).comp hf).mul ((continuous_apply_apply k j).comp hg)
  have htr_c : ∀ {X : Type*} [TopologicalSpace X] {f : X → Matrix (Fin 5) (Fin 5) ℝ},
      Continuous f → Continuous (fun x => (f x)ᵀ) := fun {X _ f} hf =>
    continuous_pi fun i => continuous_pi fun j => (continuous_apply_apply j i).comp hf
  -- Upper-triangular factor `U_A(t) := (gs5 (A' t))ᵀ * A' t` and straight-line homotopy `U_s(t) = (1 - cl s) • 1 + cl s • U_A(t)`!
  let UA : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => (gs5 (A' t))ᵀ * A' t
  have hUA_c : Continuous UA := hmat_mul_c (htr_c hQA_c) hA'c
  let M : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p =>
    gs5 (A' p.2) * ((1 - cl p.1) • (1 : Matrix (Fin 5) (Fin 5) ℝ) + cl p.1 • UA p.2) * gs5 (B' p.2)
  have hM_c : Continuous M := by
    have hmid : Continuous (fun p : ℝ × ℝ => (1 - cl p.1) • (1 : Matrix (Fin 5) (Fin 5) ℝ) + cl p.1 • UA p.2) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have h1 : Continuous (fun p : ℝ × ℝ => (1 - cl p.1) * (1 : Matrix (Fin 5) (Fin 5) ℝ) i j + cl p.1 * UA p.2 i j) :=
        ((continuous_const.sub (hcl_c.comp continuous_fst)).mul continuous_const).add
          ((hcl_c.comp continuous_fst).mul ((continuous_apply_apply i j).comp (hUA_c.comp continuous_snd)))
      exact h1
    exact hmat_mul_c (hmat_mul_c (hQA_c.comp continuous_snd) hmid) (hQB_c.comp continuous_snd)
  have hM_det : ∀ p : ℝ × ℝ, 0 < (M p).det := fun p => by
    obtain ⟨_, _, hR_up, hR_pos⟩ := gs5_qr_props (hA'd p.2).ne'
    have hQA_so := isSO5_gs5 (hA'd p.2)
    have hQB_so := isSO5_gs5 (hB'd p.2)
    let Us := (1 - cl p.1) • (1 : Matrix (Fin 5) (Fin 5) ℝ) + cl p.1 • UA p.2
    have hUs_up : ∀ i j : Fin 5, j < i → Us i j = 0 := fun i j hij => by
      simp only [Us, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij.ne',
        mul_zero, zero_add, UA, hR_up i j hij]
    have hUs_pos : ∀ i : Fin 5, 0 < Us i i := fun i => by
      simp only [Us, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
      have hs0 := (hcl_m p.1).1; have hs1 := (hcl_m p.1).2
      have hRi : 0 < UA p.2 i i := hR_pos i
      by_cases h0 : cl p.1 = 0
      · rw [h0]; norm_num
      · have hpos : 0 < cl p.1 := lt_of_le_of_ne hs0 (Ne.symm h0)
        nlinarith
    have hUs_det : 0 < Us.det := by
      rw [det_of_upperTriangular5 hUs_up]; exact Finset.prod_pos fun i _ => hUs_pos i
    dsimp only [M]; rw [Matrix.det_mul, Matrix.det_mul, hQA_so.2, hQB_so.2]; linarith
  let H : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p => gs5 (M p)
  have hH_c : Continuous H := continuousOn_gs5.comp_continuous hM_c fun p => (hM_det p).ne'
  have hH_so5 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (H (s, t)) := fun s _ t _ =>
    isSO5_gs5 (hM_det (s, t))
  have hcl0 : cl 0 = 0 := by simp [cl]
  have hcl1 : cl 1 = 1 := by simp [cl]
  have hA'l : A' 1 = A' 0 := by dsimp only [A']; rw [hcl1, hcl0, hAl]
  have hB'l : B' 1 = B' 0 := by dsimp only [B']; rw [hcl1, hcl0, hBl]
  have hH_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := fun s _ => by
    dsimp only [H, M, UA]; rw [hA'l, hB'l]
  have hinv := spinSignSO5Loop_homotopy_invariant hH_c hH_so5 hH_loop
  -- At `s = 0`: `H (0, t) = gs5 (gs5 (A' t) * gs5 (B' t)) = gs5 (A' t) * gs5 (B' t)`!
  have hH0 : (fun t => H (0, t)) = fun t => gs5 (A' t) * gs5 (B' t) := by
    funext t
    have hM0 : M (0, t) = gs5 (A' t) * gs5 (B' t) := by
      dsimp only [M]; rw [hcl0]; simp
    dsimp only [H]; rw [hM0]
    exact gs5_eq_self_of_isSO5 (isSO5_mul (isSO5_gs5 (hA'd t)) (isSO5_gs5 (hB'd t)))
  -- At `s = 1`: `H (1, t) = gs5 (A' t * gs5 (B' t)) = gs5 (A' t * B' t)`!
  have hH1 : (fun t => H (1, t)) = fun t => gs5 (A' t * B' t) := by
    funext t
    obtain ⟨_, hA_eq, _, _⟩ := gs5_qr_props (hA'd t).ne'
    obtain ⟨_, hB_eq, hRB_up, hRB_pos⟩ := gs5_qr_props (hB'd t).ne'
    have hM1 : M (1, t) = A' t * gs5 (B' t) := by
      dsimp only [M, UA]; rw [hcl1]; simp only [sub_self, zero_smul, zero_add, one_smul]
      rw [← hA_eq]
    dsimp only [H]; rw [hM1]
    have hdet_AB : 0 < (A' t * gs5 (B' t)).det := by
      rw [Matrix.det_mul, (isSO5_gs5 (hB'd t)).2, mul_one]; exact hA'd t
    have h := gs5_mul_upper hdet_AB hRB_up hRB_pos
    rw [Matrix.mul_assoc, ← hB_eq] at h
    exact h.symm
  rw [hH0, hH1] at hinv
  rw [← hinv]
  exact spinSignSO5Loop_mul hQA_c (fun t _ => isSO5_gs5 (hA'd t)) (by rw [hA'l])
    hQB_c (fun t _ => isSO5_gs5 (hB'd t)) (by rw [hB'l])

/-- **Chart-Independent Pushforward of `CompactSubmanifoldTube` Tangent Vectors into `Euc 5`**:
for `p ∈ T.U₁` and `v : Euc T.N`, projects `v` via `D(e ∘ T.π)(T.Φ p)` into `T_p M` and applies
the stable 5-frame `F` (with `0` in the 5th coordinate)! -/
def SmoothStableFrame5D.ambientToEuc5
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    (p : M) (v : Euc T.N) : Euc 5 :=
  let e := chartAt Euc4 p
  let w : Euc4 := fderiv ℝ (e ∘ T.π) (T.Φ p) v
  F.frame e (IsManifold.chart_mem_maximalAtlas _) p (WithLp.toLp 2 ![w 0, w 1, w 2, w 3, (0 : ℝ)])

lemma SmoothStableFrame5D.ambientToEuc5_eq_of_chart
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {p : M} (hp : p ∈ T.U₁)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hsrc : p ∈ e.source) (v : Euc T.N) :
    F.ambientToEuc5 T p v =
      let w : Euc4 := fderiv ℝ (e ∘ T.π) (T.Φ p) v
      F.frame e he p (WithLp.toLp 2 ![w 0, w 1, w 2, w 3, (0 : ℝ)]) := by
  let e₀ := chartAt Euc4 p
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc₀ : p ∈ e₀.source := mem_chart_source Euc4 p
  have hΦW : T.Φ p ∈ T.W := T.Φ_U₁_subset_W ⟨p, hp, rfl⟩
  have hπ_at : ContMDiffAt (𝓘(ℝ, Euc T.N)) (𝓘(ℝ, Euc4)) ∞ T.π (T.Φ p) :=
    T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds hΦW)
  have hπΦ : T.π (T.Φ p) = p := T.π_comp_Φ p hp
  have h1 : DifferentiableAt ℝ (e₀ ∘ T.π) (T.Φ p) := by
    have he₀' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (T.π (T.Φ p)) := by
      rw [hπΦ]; exact contMDiffAt_of_mem_maximalAtlas he₀ hsrc₀
    exact (contMDiffAt_iff_contDiffAt.mp (he₀'.comp (T.Φ p) hπ_at)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (e ∘ e₀.symm) (e₀ (T.π (T.Φ p))) := by
    rw [hπΦ]
    have he0s : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt (e₀.open_target.mem_nhds (e₀.map_source hsrc₀))
    have he' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (e₀.symm (e₀ p)) := by
      rw [e₀.left_inv hsrc₀]; exact contMDiffAt_of_mem_maximalAtlas he hsrc
    exact (contMDiffAt_iff_contDiffAt.mp (he'.comp _ he0s)).differentiableAt (by simp)
  have hev : ((e ∘ e₀.symm) ∘ (e₀ ∘ T.π)) =ᶠ[𝓝 (T.Φ p)] (e ∘ T.π) := by
    filter_upwards [hπ_at.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds (hπΦ ▸ hsrc₀))] with z hz
    simp only [Function.comp_apply, e₀.left_inv hz]
  have hc := (h2.hasFDerivAt.comp (T.Φ p) h1.hasFDerivAt).fderiv
  rw [hev.fderiv_eq, hπΦ] at hc
  have hcomp : fderiv ℝ (e ∘ T.π) (T.Φ p) v =
      fderiv ℝ (e ∘ e₀.symm) (e₀ p) (fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v) := by
    have := congrArg (fun L : Euc T.N →L[ℝ] Euc4 => L v) hc.symm
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply] using this
  have hcompat := congrArg (fun L : Euc 5 →L[ℝ] Euc 5 =>
    L (WithLp.toLp 2 ![fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v 0, fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v 1,
      fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v 2, fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v 3, (0 : ℝ)]))
    (F.compat e₀ he₀ e he p ⟨hsrc₀, hsrc⟩)
  dsimp only [SmoothStableFrame5D.ambientToEuc5]
  rw [← hcompat, ContinuousLinearMap.comp_apply]
  congr 1
  have h4eq : (WithLp.toLp 2 ![fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v 0, fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v 1,
      fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v 2, fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v 3] : Euc4) =
      fderiv ℝ (e₀ ∘ T.π) (T.Φ p) v := by ext i; fin_cases i <;> rfl
  ext i; fin_cases i <;>
    (simp only [block41CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, h4eq, hcomp])

lemma SmoothStableFrame5D.ambientToEuc5_add
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    (p : M) (v₁ v₂ : Euc T.N) :
    F.ambientToEuc5 T p (v₁ + v₂) = F.ambientToEuc5 T p v₁ + F.ambientToEuc5 T p v₂ := by
  dsimp only [SmoothStableFrame5D.ambientToEuc5]
  rw [← map_add]; congr 1; ext i; fin_cases i <;> simp

lemma SmoothStableFrame5D.ambientToEuc5_smul
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    (p : M) (c : ℝ) (v : Euc T.N) :
    F.ambientToEuc5 T p (c • v) = c • F.ambientToEuc5 T p v := by
  dsimp only [SmoothStableFrame5D.ambientToEuc5]
  rw [← map_smul]; congr 1; ext i; fin_cases i <;> simp

/-- Exact pullback of `fderiv ℝ (T.Φ ∘ h) u a` under `F.ambientToEuc5`: recovers `F.frame` on
`fderiv ℝ (e ∘ h) u a`! -/
lemma SmoothStableFrame5D.ambientToEuc5_fderiv_comp
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {d : ℕ} {h : Euc d → M} {u : Euc d}
    (hh : ContMDiffAt (𝓘(ℝ, Euc d)) (𝓘(ℝ, Euc4)) ∞ h u)
    (hu : h u ∈ T.U₁) (a : Euc d) :
    F.ambientToEuc5 T (h u) (fderiv ℝ (T.Φ ∘ h) u a) =
      let e := chartAt Euc4 (h u)
      let w : Euc4 := fderiv ℝ (e ∘ h) u a
      F.frame e (IsManifold.chart_mem_maximalAtlas _) (h u) (WithLp.toLp 2 ![w 0, w 1, w 2, w 3, (0 : ℝ)]) := by
  let e := chartAt Euc4 (h u)
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc : h u ∈ e.source := mem_chart_source Euc4 (h u)
  have hΦW : T.Φ (h u) ∈ T.W := T.Φ_U₁_subset_W ⟨h u, hu, rfl⟩
  have hπ_at : ContMDiffAt (𝓘(ℝ, Euc T.N)) (𝓘(ℝ, Euc4)) ∞ T.π (T.Φ (h u)) :=
    T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds hΦW)
  have h1 : DifferentiableAt ℝ (T.Φ ∘ h) u :=
    (contMDiffAt_iff_contDiffAt.mp (T.contMDiff_Φ.contMDiffAt.comp u hh)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (e ∘ T.π) (T.Φ (h u)) := by
    have he' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (T.π (T.Φ (h u))) := by
      rw [T.π_comp_Φ (h u) hu]; exact contMDiffAt_of_mem_maximalAtlas he hsrc
    exact (contMDiffAt_iff_contDiffAt.mp (he'.comp _ hπ_at)).differentiableAt (by simp)
  have hev : ((e ∘ T.π) ∘ (T.Φ ∘ h)) =ᶠ[𝓝 u] (e ∘ h) := by
    filter_upwards [hh.continuousAt.preimage_mem_nhds (T.isOpen_U₁.mem_nhds hu)] with y hy
    simp only [Function.comp_apply, T.π_comp_Φ (h y) hy]
  have hc := (h2.hasFDerivAt.comp u h1.hasFDerivAt).fderiv
  rw [hev.fderiv_eq] at hc
  have hfd : fderiv ℝ (e ∘ T.π) (T.Φ (h u)) (fderiv ℝ (T.Φ ∘ h) u a) = fderiv ℝ (e ∘ h) u a := by
    have := congrArg (fun L : Euc d →L[ℝ] Euc4 => L a) hc.symm
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply] using this
  dsimp only [SmoothStableFrame5D.ambientToEuc5]
  rw [hfd]

/-- Continuity of `u ↦ F.ambientToEuc5 T (g u) (ξ u)` on any set `s` where `g` maps into `T.U₁`
and `g, ξ` are continuous! -/
lemma SmoothStableFrame5D.continuousOn_ambientToEuc5
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {K : Set M} (T : CompactSubmanifoldTube 4 M K)
    {X : Type*} [TopologicalSpace X] {s : Set X} {g : X → M} {ξ : X → Euc T.N}
    (hg_c : ContinuousOn g s) (hg_U1 : ∀ x ∈ s, g x ∈ T.U₁) (hξ_c : ContinuousOn ξ s) :
    ContinuousOn (fun x => F.ambientToEuc5 T (g x) (ξ x)) s := by
  intro x hx
  let p := g x
  let e := chartAt Euc4 p
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc : p ∈ e.source := mem_chart_source Euc4 p
  let V : Set M := T.U₁ ∩ e.source
  have hV_open : IsOpen V := T.isOpen_U₁.inter e.open_source
  have hpV : p ∈ V := ⟨hg_U1 x hx, hsrc⟩
  -- Smoothness of `z ↦ fderiv ℝ (e ∘ T.π) z` on the open set `W' := T.W ∩ T.π ⁻¹' e.source`!
  let W' : Set (Euc T.N) := T.W ∩ T.π ⁻¹' e.source
  have hW'_open : IsOpen W' :=
    T.contMDiffOn_π.continuousOn.isOpen_inter_preimage T.isOpen_W e.open_source
  have hΦp_W' : T.Φ p ∈ W' := ⟨T.Φ_U₁_subset_W ⟨p, hg_U1 x hx, rfl⟩, by
    change T.π (T.Φ p) ∈ e.source; rw [T.π_comp_Φ p (hg_U1 x hx)]; exact hsrc⟩
  have heπ_cd : ContDiffOn ℝ ∞ (e ∘ T.π) W' :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas he).comp (T.contMDiffOn_π.mono Set.inter_subset_left) fun _ hz => hz.2)
  have hfd_c : ContinuousOn (fderiv ℝ (e ∘ T.π)) W' :=
    (heπ_cd.fderiv_of_isOpen hW'_open (by simp)).continuousOn
  -- Continuity of `q ↦ F.frame e he q` on `e.source`!
  have hF_c : ContinuousOn (fun q => F.frame e he q) e.source := by
    have h1 : ContinuousOn (fun q => F.frame e he (e.symm (e q))) e.source :=
      (F.contDiffOn_frame e he).continuousOn.comp e.continuousOn (fun _ hq => e.map_source hq)
    exact h1.congr fun q hq => by rw [e.left_inv hq]
  -- Pull back to `x` via `s ∩ g ⁻¹' V`!
  have hnhds : g ⁻¹' V ∈ 𝓝[s] x :=
    hg_c.continuousWithinAt hx (hV_open.mem_nhds hpV)
  have hFg_c : ContinuousWithinAt (fun y => F.frame e he (g y)) s x :=
    (hF_c.continuousAt (e.open_source.mem_nhds hsrc)).comp_continuousWithinAt (hg_c.continuousWithinAt hx)
  have hw_c : ContinuousWithinAt (fun y => fderiv ℝ (e ∘ T.π) (T.Φ (g y)) (ξ y)) s x := by
    have h1 : ContinuousWithinAt (fun y => fderiv ℝ (e ∘ T.π) (T.Φ (g y))) s x :=
      (hfd_c.continuousAt (hW'_open.mem_nhds hΦp_W')).comp_continuousWithinAt
        (T.contMDiff_Φ.continuous.continuousAt.comp_continuousWithinAt (hg_c.continuousWithinAt hx))
    exact h1.clm_apply (hξ_c.continuousWithinAt hx)
  let ι4 : Euc4 →L[ℝ] Euc 5 :=
    ({ toFun := fun w => WithLp.toLp 2 ![w 0, w 1, w 2, w 3, (0 : ℝ)]
       map_add' := fun a b => by ext i; fin_cases i <;> simp
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc4 →ₗ[ℝ] Euc 5).toContinuousLinearMap
  have hloc_c : ContinuousWithinAt (fun y => F.frame e he (g y) (ι4 (fderiv ℝ (e ∘ T.π) (T.Φ (g y)) (ξ y)))) s x :=
    hFg_c.clm_apply (ι4.continuous.continuousAt.comp_continuousWithinAt hw_c)
  refine hloc_c.congr_of_eventuallyEq ?_ (F.ambientToEuc5_eq_of_chart T (hg_U1 x hx) he hsrc (ξ x))
  filter_upwards [hnhds] with y hy
  exact F.ambientToEuc5_eq_of_chart T hy.1 he hy.2 (ξ y)

/-- Chart-independent 5th stable basis vector `F.stableVec p ∈ Euc 5`! -/
def SmoothStableFrame5D.stableVec
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) (p : M) : Euc 5 :=
  F.frame (chartAt Euc4 p) (IsManifold.chart_mem_maximalAtlas _) p (EuclideanSpace.single 4 (1 : ℝ))

lemma SmoothStableFrame5D.stableVec_eq_of_chart
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {p : M}
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hsrc : p ∈ e.source) :
    F.stableVec p = F.frame e he p (EuclideanSpace.single 4 (1 : ℝ)) := by
  let e₀ := chartAt Euc4 p
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc₀ : p ∈ e₀.source := mem_chart_source Euc4 p
  have hcompat := congrArg (fun L : Euc 5 →L[ℝ] Euc 5 => L (EuclideanSpace.single 4 (1 : ℝ)))
    (F.compat e₀ he₀ e he p ⟨hsrc₀, hsrc⟩)
  have hfix : block41CLM (fderiv ℝ (e ∘ e₀.symm) (e₀ p)) (EuclideanSpace.single 4 (1 : ℝ)) =
      EuclideanSpace.single 4 (1 : ℝ) := by
    have h0 : (WithLp.toLp 2 ![(EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0,
        (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 1,
        (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 2,
        (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 3] : Euc4) = 0 := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    ext i; fin_cases i
    · change (fderiv ℝ (e ∘ e₀.symm) (e₀ p) _) 0 = _; rw [h0, map_zero]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    · change (fderiv ℝ (e ∘ e₀.symm) (e₀ p) _) 1 = _; rw [h0, map_zero]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    · change (fderiv ℝ (e ∘ e₀.symm) (e₀ p) _) 2 = _; rw [h0, map_zero]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    · change (fderiv ℝ (e ∘ e₀.symm) (e₀ p) _) 3 = _; rw [h0, map_zero]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    · rfl
  dsimp only [SmoothStableFrame5D.stableVec]
  rw [← hcompat, ContinuousLinearMap.comp_apply, hfix]

lemma SmoothStableFrame5D.continuous_stableVec
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) : Continuous F.stableVec := by
  rw [continuous_iff_continuousAt]
  intro p
  let e := chartAt Euc4 p
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc : p ∈ e.source := mem_chart_source Euc4 p
  have hF_c : ContinuousOn (fun q => F.frame e he q (EuclideanSpace.single 4 (1 : ℝ))) e.source := by
    have h1 : ContinuousOn (fun q => F.frame e he (e.symm (e q)) (EuclideanSpace.single 4 (1 : ℝ))) e.source :=
      ((F.contDiffOn_frame e he).continuousOn.clm_apply continuousOn_const).comp e.continuousOn
        fun _ hq => e.map_source hq
    exact h1.congr fun q hq => by rw [e.left_inv hq]
  refine (hF_c.continuousAt (e.open_source.mem_nhds hsrc)).congr ?_
  filter_upwards [e.open_source.mem_nhds hsrc] with q hq
  exact (F.stableVec_eq_of_chart he hq).symm

/-- `fderiv (e ∘ T.π)(T.Φ p)` is injective on `im(T.P_tan p)` (the tangent space of `T.Φ(M)` at `p ∈ T.U₁`)! -/
lemma fderiv_chart_pi_injective_on_Ptan
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : CompactSubmanifoldTube 4 M K) {p : M} (hp : p ∈ T.U₁)
    {v : Euc T.N} (hv_tan : T.P_tan p v = v)
    (h0 : fderiv ℝ (chartAt Euc4 p ∘ T.π) (T.Φ p) v = 0) : v = 0 := by
  let e := chartAt Euc4 p
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hsrc : p ∈ e.source := mem_chart_source Euc4 p
  have hU0 : p ∈ T.U₀ := T.U₁_subset_U₀ hp
  have hPt := T.P_tan_eq_chart p hU0 e he hsrc
  have himm := T.immersion_Φ p hU0 e he hsrc
  -- Since `T.P_tan p v = v`, `v ∈ range (fderiv ℝ (T.Φ ∘ e.symm) (e p))`!
  have hv_mem : v ∈ LinearMap.range (fderiv ℝ (T.Φ ∘ e.symm) (e p)).toLinearMap := by
    rw [← hv_tan, hPt]
    exact orthoProjOfInj_mem_range (fderiv ℝ (T.Φ ∘ e.symm) (e p)) himm v
  rcases hv_mem with ⟨w, hw⟩
  -- Chain rule: `(e ∘ T.π) ∘ (T.Φ ∘ e.symm) = id` near `e p`!
  have hΦW : T.Φ p ∈ T.W := T.Φ_U₁_subset_W ⟨p, hp, rfl⟩
  have hπ_at : ContMDiffAt (𝓘(ℝ, Euc T.N)) (𝓘(ℝ, Euc4)) ∞ T.π (T.Φ p) :=
    T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds hΦW)
  have h1 : DifferentiableAt ℝ (T.Φ ∘ e.symm) (e p) := by
    have hes : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc))
    exact (contMDiffAt_iff_contDiffAt.mp (T.contMDiff_Φ.contMDiffAt.comp (e p) hes)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (e ∘ T.π) (T.Φ (e.symm (e p))) := by
    rw [e.left_inv hsrc]
    have he' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (T.π (T.Φ p)) := by
      rw [T.π_comp_Φ p hp]; exact contMDiffAt_of_mem_maximalAtlas he hsrc
    exact (contMDiffAt_iff_contDiffAt.mp (he'.comp _ hπ_at)).differentiableAt (by simp)
  have hev : ((e ∘ T.π) ∘ (T.Φ ∘ e.symm)) =ᶠ[𝓝 (e p)] id := by
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' T.U₁) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target T.isOpen_U₁
    have hmem : e p ∈ e.target ∩ e.symm ⁻¹' T.U₁ :=
      ⟨e.map_source hsrc, by simpa [e.left_inv hsrc] using hp⟩
    filter_upwards [hopen.mem_nhds hmem] with y hy
    simp only [Function.comp_apply, id_eq, T.π_comp_Φ (e.symm y) hy.2, e.right_inv hy.1]
  have hc := (h2.hasFDerivAt.comp (e p) h1.hasFDerivAt).fderiv
  rw [hev.fderiv_eq, fderiv_id, e.left_inv hsrc] at hc
  have hw0 : w = 0 := by
    have hlw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hlw
    change fderiv ℝ (e ∘ T.π) (T.Φ p) (fderiv ℝ (T.Φ ∘ e.symm) (e p) w) = w at hlw
    rw [hw, h0] at hlw; exact hlw.symm
  rw [← hw, hw0, map_zero]

/-- Raw collar 5-frame matrix `rawCollarMat5 F φ x` with columns `(∂₀φ, ∂₁φ, e₅, ∂₂φ, ∂₃φ)`! -/
def rawCollarMat5
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) (φ : Euc4 → M) (x : Euc4) : Matrix (Fin 5) (Fin 5) ℝ :=
  let L := F.pullbackCLM φ x
  ofCols5 ![L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1),
            L (EuclideanSpace.single 4 1), L (EuclideanSpace.single 2 1),
            L (EuclideanSpace.single 3 1)]

/-- Sign `±1` normalizing `det (rawCollarMat5 F φ x₀) > 0` at `x₀ = whitneyInnerCoreEuc4 (127/128, 0)`. -/
def collarOrientSign
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) (φ : Euc4 → M) : ℝ :=
  if 0 < (rawCollarMat5 F φ (whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit 0))).det then 1 else -1

/-- Positively oriented raw collar 5-frame matrix `posCollarMat5 F φ x` with columns
`(∂₀φ, ∂₁φ, sgn • e₅, ∂₂φ, ∂₃φ)`! -/
def posCollarMat5
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) (φ : Euc4 → M) (x : Euc4) : Matrix (Fin 5) (Fin 5) ℝ :=
  let L := F.pullbackCLM φ x
  let sgn := collarOrientSign F φ
  ofCols5 ![L (EuclideanSpace.single 0 1), L (EuclideanSpace.single 1 1),
            sgn • L (EuclideanSpace.single 4 1), L (EuclideanSpace.single 2 1),
            L (EuclideanSpace.single 3 1)]

/-- **Intrinsic `SO(5)` Collar Framing Loop (`collarFrameSO5 F φ`)**:
Gram–Schmidt orthonormalization of `posCollarMat5 F φ` along the inner collar circle
`t ↦ whitneyInnerCoreEuc4 ((127/128) • euc2Unit (2π t))` (`t ∈ [0, 1]`). Depends ONLY on `(F, φ)`! -/
def collarFrameSO5
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) (φ : Euc4 → M) (t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  gs5 (posCollarMat5 F φ (whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t))))

lemma rawCollarMat5_det_ne_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {φ : Euc4 → M} {x : Euc4}
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x)) :
    (rawCollarMat5 F φ x).det ≠ 0 := by
  have hLbij : Function.Bijective (F.pullbackCLM φ x) := F.bijective_pullbackCLM hbij
  intro hdet0
  -- If `det = 0`, there is a nonzero `c : Fin 5 → ℝ` with `(rawCollarMat5 F φ x).mulVec c = 0`!
  have hnot : ¬ LinearIndependent ℝ (mat5Col (rawCollarMat5 F φ x)) := by
    intro hli
    have hinj : Function.Injective (Matrix.toLin' (rawCollarMat5 F φ x)) := by
      rw [LinearMap.ker_eq_bot.mp ?_]
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hsum : ∑ j : Fin 5, c j • mat5Col (rawCollarMat5 F φ x) j = 0 := by
        ext i
        have hi := congrFun hc i
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        simp only [PiLp.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mat5Col]
        simpa only [mul_comm] using hi
      ext j; exact Fintype.linearIndependent_iff.mp hli c hsum j
    have hunit : IsUnit (rawCollarMat5 F φ x).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((LinearMap.isUnit_iff_isUnit_toMatrix' _).mpr ?_)
    · exact hunit.ne_zero hdet0
    · exact isUnit_iff_bijective.mpr ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  apply hnot
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hv : F.pullbackCLM φ x (WithLp.toLp 2 ![c 0, c 1, c 3, c 4, c 2]) = 0 := by
    have hdec : (WithLp.toLp 2 ![c 0, c 1, c 3, c 4, c 2] : Euc 5) =
        c 0 • EuclideanSpace.single 0 1 + c 1 • EuclideanSpace.single 1 1 +
        c 2 • EuclideanSpace.single 4 1 + c 3 • EuclideanSpace.single 2 1 +
        c 4 • EuclideanSpace.single 3 1 := by
      ext i; fin_cases i <;>
        simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    rw [hdec, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul]
    simpa only [Fin.sum_univ_five, rawCollarMat5, mat5Col_ofCols5, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] using hc
  have hz : (WithLp.toLp 2 ![c 0, c 1, c 3, c 4, c 2] : Euc 5) = 0 := by
    apply hLbij.1; rw [hv, map_zero]
  intro i; fin_cases i
  · exact congrArg (fun v : Euc 5 => v 0) hz
  · exact congrArg (fun v : Euc 5 => v 1) hz
  · exact congrArg (fun v : Euc 5 => v 4) hz
  · exact congrArg (fun v : Euc 5 => v 2) hz
  · exact congrArg (fun v : Euc 5 => v 3) hz

lemma posCollarMat5_eq_mul_diag
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) (φ : Euc4 → M) (x : Euc4) :
    posCollarMat5 F φ x = rawCollarMat5 F φ x * Matrix.diagonal ![1, 1, collarOrientSign F φ, 1, 1] := by
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases j <;>
    simp [posCollarMat5, rawCollarMat5, ofCols5, PiLp.smul_apply, smul_eq_mul, mul_comm]

lemma posCollarMat5_det_pos_at_base
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {φ : Euc4 → M}
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (φ (whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit 0))) ∘ φ)
      (whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit 0)))) :
    0 < (posCollarMat5 F φ (whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit 0))).det := by
  rw [posCollarMat5_eq_mul_diag, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one]
  have hne := rawCollarMat5_det_ne_zero F hbij
  unfold collarOrientSign
  split_ifs with hpos
  · linarith
  · have hneg : (rawCollarMat5 F φ (whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit 0))).det < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) hne
    linarith

lemma posCollarMat5_continuousOn
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {φ : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ U) :
    ContinuousOn (posCollarMat5 F φ) U := by
  have hpb := (F.contDiffOn_pullbackCLM hU hφ_sm).continuousOn
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases j <;>
    (simp only [posCollarMat5, ofCols5, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons];
     first
     | exact (PiLp.continuous_apply 2 _ i).comp_continuousOn (hpb.clm_apply continuousOn_const)
     | exact continuousOn_const.mul ((PiLp.continuous_apply 2 _ i).comp_continuousOn (hpb.clm_apply continuousOn_const)))

lemma posCollarMat5_det_pos_on_circle
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen)
    (hφ_bij : ∀ x ∈ whitneyModelOuterThickOpen, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x))
    (t : ℝ) :
    0 < (posCollarMat5 F φ (whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t)))).det := by
  let c : ℝ → Euc4 := fun τ => whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * τ))
  have hc_mem : ∀ τ : ℝ, c τ ∈ whitneyModelOuterThickOpen := fun τ => by
    refine whitneyInnerCoreEuc4_mem_outerThickOpen ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, euc2Unit_norm]; norm_num
    · rw [norm_smul, Real.norm_eq_abs, euc2Unit_norm]; norm_num
  have hc_c : Continuous c :=
    contDiff_whitneyInnerCoreEuc4.continuous.comp
      (continuous_const.smul (contDiff_euc2Unit.continuous.comp (continuous_const.mul continuous_id)))
  have hdet_c : Continuous (fun τ => (posCollarMat5 F φ (c τ)).det) :=
    Continuous.matrix_det ((posCollarMat5_continuousOn F isOpen_whitneyModelOuterThickOpen hφ_sm).comp_continuous hc_c hc_mem)
  have hdet_ne : ∀ τ : ℝ, (posCollarMat5 F φ (c τ)).det ≠ 0 := fun τ => by
    rw [posCollarMat5_eq_mul_diag, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one]
    have h1 := rawCollarMat5_det_ne_zero F (hφ_bij (c τ) (hc_mem τ))
    have h2 : collarOrientSign F φ ≠ 0 := by unfold collarOrientSign; split_ifs <;> norm_num
    exact mul_ne_zero h1 h2
  have h0 : 0 < (posCollarMat5 F φ (c 0)).det := by
    have hce : c 0 = whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit 0) := by simp [c]
    rw [hce]; exact posCollarMat5_det_pos_at_base F (hφ_bij _ (by simpa [hce] using hc_mem 0))
  by_contra hle
  have hneg : (posCollarMat5 F φ (c t)).det < 0 := lt_of_le_of_ne (le_of_not_gt hle) (hdet_ne t)
  rcases le_total 0 t with h0t | ht0
  · obtain ⟨τ, _, hτ0⟩ := intermediate_value_Icc' h0t hdet_c.continuousOn
      (show (0 : ℝ) ∈ Set.Icc ((posCollarMat5 F φ (c t)).det) ((posCollarMat5 F φ (c 0)).det) by constructor <;> linarith)
    exact hdet_ne τ hτ0
  · obtain ⟨τ, _, hτ0⟩ := intermediate_value_Icc ht0 hdet_c.continuousOn
      (show (0 : ℝ) ∈ Set.Icc ((posCollarMat5 F φ (c t)).det) ((posCollarMat5 F φ (c 0)).det) by constructor <;> linarith)
    exact hdet_ne τ hτ0

/-- **Unconditional Spin-Compatibility Criterion (`isSpinCompatibleWhitneyCollar_of_spinSign_true`)**:
On ANY smooth stably parallelizable 4-manifold `(M, F)` and smooth open collar `φ`,
if `spinSignSO5Loop (collarFrameSO5 F φ) = true`, then `IsSpinCompatibleWhitneyCollar φ` holds
UNCONDITIONALLY for EVERY `CompactSubmanifoldTube T`, EVERY immersion `g`, and EVERY normal 2-frame `(ν₀, ν₁)`! -/
theorem isSpinCompatibleWhitneyCollar_of_spinSign_true
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen)
    (hφ_bij : ∀ x ∈ whitneyModelOuterThickOpen, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x))
    (hspin : spinSignSO5Loop (collarFrameSO5 F φ) = true) :
    IsSpinCompatibleWhitneyCollar φ := by
  intro K_tube T g U₁ R_ext hU₁ hR1 hRle hcl_sub hg_sm hg_imm hg_eq hg_U1
    ν₀ ν₁ hν₀_sm hν₁_sm hν_props hdet_pos
  -- Step 1: Assemble the `SO(2)` collar transition loop `q` and check `C¹`, unit-norm, `2π`-periodic!
  let q : ℝ → Euc 2 := fun τ =>
    WithLp.toLp 2 ![⟪ν₀ ((127 / 128 : ℝ) • euc2Unit τ), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit τ)⟫,
                    ⟪ν₁ ((127 / 128 : ℝ) • euc2Unit τ), collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit τ)⟫]
  have hcol := collarGSNormal_props T hφ_sm hφ_bij hR1 hRle
    (fun u h1 h2 => T.U₁_subset_U₀ (hg_U1 u (mem_closedBall_zero_iff.mpr h2.le)))
    (fun u h1 h2 => hg_eq u h1.le h2.le)
  rcases hcol with ⟨hw0_sm, hw1_sm, hμ0_sm, hμ1_sm, hcol_pt⟩
  let A_col : Set (Euc 2) := {u | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_ext}
  have hA_open : IsOpen A_col :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hc_A : ∀ τ : ℝ, ((127 / 128 : ℝ) • euc2Unit τ) ∈ A_col := fun τ => by
    rw [Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs, euc2Unit_norm]; constructor <;> linarith
  have hc_ball : ∀ τ : ℝ, ((127 / 128 : ℝ) • euc2Unit τ) ∈ Metric.ball (0 : Euc 2) R_ext := fun τ => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, euc2Unit_norm]; linarith
  have hq_cd : ContDiff ℝ 1 q := by
    have hcirc : ContDiff ℝ ∞ (fun τ : ℝ => (127 / 128 : ℝ) • euc2Unit τ) :=
      contDiff_const.smul contDiff_euc2Unit
    have hν0_c : ContDiff ℝ ∞ (fun τ => ν₀ ((127 / 128 : ℝ) • euc2Unit τ)) :=
      hν₀_sm.comp_contDiff hcirc hc_ball
    have hν1_c : ContDiff ℝ ∞ (fun τ => ν₁ ((127 / 128 : ℝ) • euc2Unit τ)) :=
      hν₁_sm.comp_contDiff hcirc hc_ball
    have hμ0_c : ContDiff ℝ ∞ (fun τ => collarGSNormal0 T g φ ((127 / 128 : ℝ) • euc2Unit τ)) :=
      hμ0_sm.comp_contDiff hcirc hc_A
    have hq_inf : ContDiff ℝ ∞ q := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact hν0_c.inner ℝ hμ0_c
      · exact hν1_c.inner ℝ hμ0_c
    exact hq_inf.of_le (by simp)
  -- Express `μ₀, μ₁` as exact `SO(2)` rotation of `(ν₀, ν₁)` on `A_col`!
  have hμ_rot : ∀ u ∈ A_col,
      collarGSNormal0 T g φ u = ⟪ν₀ u, collarGSNormal0 T g φ u⟫ • ν₀ u + ⟪ν₁ u, collarGSNormal0 T g φ u⟫ • ν₁ u ∧
      collarGSNormal1 T g φ u = (-⟪ν₁ u, collarGSNormal0 T g φ u⟫) • ν₀ u + ⟪ν₀ u, collarGSNormal0 T g φ u⟫ • ν₁ u ∧
      ⟪ν₀ u, collarGSNormal0 T g φ u⟫ ^ 2 + ⟪ν₁ u, collarGSNormal0 T g φ u⟫ ^ 2 = 1 := by
    intro u hu
    have hu_b : u ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr hu.2
    obtain ⟨hν0_n, hν1_n, hν01, hν0_t, hν1_t, hν_o⟩ := hν_props u hu_b
    obtain ⟨_, _, _, _, _, hμ0_n, hμ1_n, hμ01, hμ0_t, hμ1_t, hμ_o⟩ := hcol_pt u hu
    -- Both `(ν₀, ν₁)` and `(μ₀, μ₁)` are orthonormal bases of the 2D normal fiber at `g u`!
    -- Show every normal vector `v` (`T.P_tan (g u) v = v`, `⟪df h, v⟫ = 0`) equals `⟪ν₀, v⟫ ν₀ + ⟪ν₁, v⟫ ν₁`!
    have hspan_norm : ∀ v : Euc T.N, T.P_tan (g u) v = v → (∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u h, v⟫ = 0) →
        v = ⟪ν₀ u, v⟫ • ν₀ u + ⟪ν₁ u, v⟫ • ν₁ u := by
      intro v hv_t hv_o
      let r_v := v - ⟪ν₀ u, v⟫ • ν₀ u - ⟪ν₁ u, v⟫ • ν₁ u
      have hr_t : T.P_tan (g u) r_v = r_v := by
        dsimp only [r_v]; simp only [map_sub, map_smul, hv_t, hν0_t, hν1_t]
      have hr_o : ∀ h : Euc 2, ⟪fderiv ℝ (T.Φ ∘ g) u h, r_v⟫ = 0 := fun h => by
        dsimp only [r_v]; rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          hv_o h, (hν_o h).1, (hν_o h).2]; ring
      have hr_0 : ⟪ν₀ u, r_v⟫ = 0 := by
        dsimp only [r_v]; rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, hν0_n, hν01]; ring
      have hr_1 : ⟪ν₁ u, r_v⟫ = 0 := by
        dsimp only [r_v]; rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
          real_inner_comm (ν₁ u) (ν₀ u), hν01, real_inner_self_eq_norm_sq, hν1_n]; ring
      -- If `r_v ≠ 0`, then `(df e₀, df e₁, ν₀, ν₁, r_v)` are 5 linearly independent vectors in the 4D space `im(P_tan)`!
      have hr_zero : r_v = 0 := by
        by_contra hne
        let e := chartAt Euc4 (g u)
        let L := fderiv ℝ (e ∘ T.π) (T.Φ (g u))
        have hg_u1 : g u ∈ T.U₁ := hg_U1 u (mem_closedBall_zero_iff.mpr hu.2.le)
        have hli5 : LinearIndependent ℝ ![L (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1)),
            L (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1)), L (ν₀ u), L (ν₁ u), L r_v] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum_L : L (c 0 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1) +
              c 1 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1) +
              c 2 • ν₀ u + c 3 • ν₁ u + c 4 • r_v) = 0 := by
            simp only [map_add, map_smul]
            simpa only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] using hc
          -- `df e₀, df e₁` also lie in `im(T.P_tan (g u))`!
          have hdf_t : ∀ a : Euc 2, T.P_tan (g u) (fderiv ℝ (T.Φ ∘ g) u a) = fderiv ℝ (T.Φ ∘ g) u a := fun a => by
            have he_m := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
            have hsrc := mem_chart_source Euc4 (g u)
            rw [T.P_tan_eq_chart (g u) (T.U₁_subset_U₀ hg_u1) e he_m hsrc]
            have h1 : DifferentiableAt ℝ (e ∘ g) u :=
              (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he_m hsrc).comp u
                (hg_sm.contMDiffAt (hU₁.mem_nhds (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le)))))).differentiableAt (by simp)
            have h2 : DifferentiableAt ℝ (T.Φ ∘ e.symm) (e (g u)) := by
              have hes : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (g u)) :=
                (contMDiffOn_symm_of_mem_maximalAtlas he_m).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc))
              exact (contMDiffAt_iff_contDiffAt.mp (T.contMDiff_Φ.contMDiffAt.comp _ hes)).differentiableAt (by simp)
            have hev : ((T.Φ ∘ e.symm) ∘ (e ∘ g)) =ᶠ[𝓝 u] (T.Φ ∘ g) := by
              filter_upwards [(hg_sm.contMDiffAt (hU₁.mem_nhds (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le)))).continuousAt.preimage_mem_nhds
                (e.open_source.mem_nhds hsrc)] with y hy
              simp only [Function.comp_apply, e.left_inv hy]
            have hch := (h2.hasFDerivAt.comp u h1.hasFDerivAt).fderiv
            rw [hev.fderiv_eq] at hch
            have hfe : fderiv ℝ (T.Φ ∘ g) u a = fderiv ℝ (T.Φ ∘ e.symm) (e (g u)) (fderiv ℝ (e ∘ g) u a) := by
              simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply] using
                congrArg (fun M : Euc 2 →L[ℝ] Euc T.N => M a) hch.symm
            rw [hfe]
            exact orthoProjOfInj_apply_self _ (T.immersion_Φ (g u) (T.U₁_subset_U₀ hg_u1) e he_m hsrc) _
          have htan : T.P_tan (g u) (c 0 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1) +
              c 1 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1) +
              c 2 • ν₀ u + c 3 • ν₁ u + c 4 • r_v) = _ := by
            simp only [map_add, map_smul, hdf_t, hν0_t, hν1_t, hr_t]
          have hcomb0 := fderiv_chart_pi_injective_on_Ptan T hg_u1 htan hsum_L
          have hc4 : c 4 = 0 := by
            have h := congrArg (fun z => ⟪z, r_v⟫) hcomb0
            rw [inner_zero_left, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
              inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left] at h
            simp only [RCLike.conj_to_real, hr_o, hr_0, hr_1, mul_zero, add_zero, zero_add,
              real_inner_self_eq_norm_sq] at h
            exact (mul_eq_zero.mp h).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
          have hc2 : c 2 = 0 := by
            have h := congrArg (fun z => ⟪z, ν₀ u⟫) hcomb0
            rw [hc4, zero_smul, add_zero, inner_zero_left, inner_add_left, inner_add_left, inner_add_left,
              inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left] at h
            simp only [RCLike.conj_to_real, (hν_o _).1, real_inner_comm (ν₁ u) (ν₀ u), hν01,
              real_inner_self_eq_norm_sq, hν0_n] at h
            linarith
          have hc3 : c 3 = 0 := by
            have h := congrArg (fun z => ⟪z, ν₁ u⟫) hcomb0
            rw [hc4, zero_smul, add_zero, hc2, zero_smul, add_zero, inner_zero_left, inner_add_left, inner_add_left,
              inner_smul_left, inner_smul_left, inner_smul_left] at h
            simp only [RCLike.conj_to_real, (hν_o _).2, real_inner_self_eq_norm_sq, hν1_n] at h
            linarith
          rw [hc4, zero_smul, add_zero, hc3, zero_smul, add_zero, hc2, zero_smul, add_zero,
            ← map_smul, ← map_smul, ← map_add] at hcomb0
          have hcomb_L := congrArg L hcomb0
          rw [map_zero] at hcomb_L
          have hfd_eq : L (fderiv ℝ (T.Φ ∘ g) u (c 0 • EuclideanSpace.single 0 1 + c 1 • EuclideanSpace.single 1 1)) =
              fderiv ℝ (e ∘ g) u (c 0 • EuclideanSpace.single 0 1 + c 1 • EuclideanSpace.single 1 1) := by
            have h1 : DifferentiableAt ℝ (T.Φ ∘ g) u :=
              (contMDiffAt_iff_contDiffAt.mp (T.contMDiff_Φ.contMDiffAt.comp u
                (hg_sm.contMDiffAt (hU₁.mem_nhds (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le)))))).differentiableAt (by simp)
            have hΦW : T.Φ (g u) ∈ T.W := T.Φ_U₁_subset_W ⟨g u, hg_u1, rfl⟩
            have hπ_at : ContMDiffAt (𝓘(ℝ, Euc T.N)) (𝓘(ℝ, Euc4)) ∞ T.π (T.Φ (g u)) :=
              T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds hΦW)
            have he_m := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
            have h2 : DifferentiableAt ℝ (e ∘ T.π) (T.Φ (g u)) := by
              have he' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (T.π (T.Φ (g u))) := by
                rw [T.π_comp_Φ (g u) hg_u1]; exact contMDiffAt_of_mem_maximalAtlas he_m (mem_chart_source Euc4 (g u))
              exact (contMDiffAt_iff_contDiffAt.mp (he'.comp _ hπ_at)).differentiableAt (by simp)
            have hev : ((e ∘ T.π) ∘ (T.Φ ∘ g)) =ᶠ[𝓝 u] (e ∘ g) := by
              filter_upwards [(hg_sm.contMDiffAt (hU₁.mem_nhds (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le)))).continuousAt.preimage_mem_nhds
                (T.isOpen_U₁.mem_nhds hg_u1)] with y hy
              simp only [Function.comp_apply, T.π_comp_Φ (g y) hy]
            have hch := (h2.hasFDerivAt.comp u h1.hasFDerivAt).fderiv
            rw [hev.fderiv_eq] at hch
            simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply] using
              congrArg (fun M : Euc 2 →L[ℝ] Euc4 => M _) hch.symm
          rw [hfd_eq] at hcomb_L
          have himm_g := hg_imm u (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le))
          have hv20 : c 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + c 1 • EuclideanSpace.single 1 1 = 0 := by
            apply himm_g; rw [hcomb_L, map_zero]
          have hc0 : c 0 = 0 := by
            have := congrArg (fun w : Euc 2 => w 0) hv20
            simpa [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] using this
          have hc1 : c 1 = 0 := by
            have := congrArg (fun w : Euc 2 => w 1) hv20
            simpa [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] using this
          intro i; fin_cases i <;> assumption
        have hcard := hli5.fintype_card_le_finrank
        rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
        omega
      dsimp only [r_v] at hr_zero
      calc v = (v - ⟪ν₀ u, v⟫ • ν₀ u - ⟪ν₁ u, v⟫ • ν₁ u) + (⟪ν₀ u, v⟫ • ν₀ u + ⟪ν₁ u, v⟫ • ν₁ u) := by abel
        _ = ⟪ν₀ u, v⟫ • ν₀ u + ⟪ν₁ u, v⟫ • ν₁ u := by rw [hr_zero, zero_add]
    have hμ0_e := hspan_norm (collarGSNormal0 T g φ u) hμ0_t hμ_o
    have hμ1_e := hspan_norm (collarGSNormal1 T g φ u) hμ1_t (fun h => (hμ_o h).2)
    set c0 := ⟪ν₀ u, collarGSNormal0 T g φ u⟫
    set s0 := ⟪ν₁ u, collarGSNormal0 T g φ u⟫
    set c1 := ⟪ν₀ u, collarGSNormal1 T g φ u⟫
    set s1 := ⟪ν₁ u, collarGSNormal1 T g φ u⟫
    have hcs0 : c0 ^ 2 + s0 ^ 2 = 1 := by
      have h := congrArg (fun v => ⟪v, v⟫) hμ0_e
      rw [real_inner_self_eq_norm_sq, hμ0_n, one_pow, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hν0_n, hν1_n,
        hν01, real_inner_comm (ν₁ u) (ν₀ u), hν01] at h
      linarith
    have horth01 : c0 * c1 + s0 * s1 = 0 := by
      have h : ⟪collarGSNormal0 T g φ u, collarGSNormal1 T g φ u⟫ = c0 * c1 + s0 * s1 := by
        conv_lhs => rw [hμ0_e, hμ1_e]
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hν0_n, hν1_n,
          hν01, real_inner_comm (ν₁ u) (ν₀ u), hν01]; ring
      linarith [hμ01]
    have hdet1 : c0 * s1 - s0 * c1 = 1 := hdet_pos u hu.1 hu.2
    have hc1_eq : c1 = -s0 := by nlinarith [hcs0, horth01, hdet1]
    have hs1_eq : s1 = c0 := by nlinarith [hcs0, horth01, hdet1]
    refine ⟨hμ0_e, ?_, hcs0⟩
    rw [hμ1_e, hc1_eq, hs1_eq]
  have hq_unit : ∀ τ, q τ 0 ^ 2 + q τ 1 ^ 2 = 1 := fun τ => (hμ_rot _ (hc_A τ)).2.2
  have hq_per : q (2 * Real.pi) = q 0 := by
    have h2pi : euc2Unit (2 * Real.pi) = euc2Unit 0 := by
      ext i; fin_cases i <;> simp [euc2Unit]
    dsimp only [q]; rw [h2pi]
  -- Pick `θ₀` with `q 0 = euc2Unit θ₀`!
  have hθ₀_ex : ∃ θ₀ : ℝ, q 0 = euc2Unit θ₀ := by
    have hq0 := hq_unit 0
    have hc_le : |q 0 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q 0 1)]
    let α := Real.arccos (q 0 0)
    have hcos : Real.cos α = q 0 0 := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
    have hsin_sq : Real.sin α ^ 2 = q 0 1 ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq α]
    have hsin_nn : 0 ≤ Real.sin α := Real.sin_arccos (q 0 0) ▸ Real.sqrt_nonneg _
    by_cases h1 : 0 ≤ q 0 1
    · refine ⟨α, ?_⟩; ext i; fin_cases i
      · exact hcos.symm
      · change q 0 1 = Real.sin α; nlinarith
    · push Not at h1
      refine ⟨-α, ?_⟩; ext i; fin_cases i
      · change q 0 0 = Real.cos (-α); rw [Real.cos_neg, hcos]
      · change q 0 1 = Real.sin (-α); rw [Real.sin_neg]; nlinarith
  obtain ⟨θ₀, hθ₀⟩ := hθ₀_ex
  refine ⟨θ₀, hθ₀, (spin4_rot23_closed_lift_iff_even hq_cd hq_unit hq_per hθ₀).mpr ?_⟩
  -- Step 2: Build the global disc 5-frame `A_D : closedBall 0 (127/128) → GL⁺(5)`!
  let sgn := collarOrientSign F φ
  let A_D : Euc 2 → Matrix (Fin 5) (Fin 5) ℝ := fun u =>
    ofCols5 ![
      F.ambientToEuc5 T (g u) (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1)),
      F.ambientToEuc5 T (g u) (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1)),
      sgn • F.stableVec (g u),
      F.ambientToEuc5 T (g u) (ν₀ u),
      F.ambientToEuc5 T (g u) (ν₁ u)]
  let B_col : Euc 2 → Matrix (Fin 5) (Fin 5) ℝ := fun u =>
    ofCols5 ![
      F.ambientToEuc5 T (g u) (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1)),
      F.ambientToEuc5 T (g u) (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1)),
      sgn • F.stableVec (g u),
      F.ambientToEuc5 T (g u) (collarGSNormal0 T g φ u),
      F.ambientToEuc5 T (g u) (collarGSNormal1 T g φ u)]
  let R_q : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t =>
    Matrix.of ![
      ![(1 : ℝ), 0, 0, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, q (2 * Real.pi * t) 0, -q (2 * Real.pi * t) 1],
      ![0, 0, 0, q (2 * Real.pi * t) 1, q (2 * Real.pi * t) 0]]
  -- On the circle `u = (127/128) • euc2Unit (2π t)`:
  -- (a) `B_col u = A_D u * R_q t`!
  have hB_eq_AD_R : ∀ t : ℝ, B_col ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t)) =
      A_D ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t)) * R_q t := by
    intro t
    set u := (127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t)
    obtain ⟨hμ0_e, hμ1_e, _⟩ := hμ_rot u (hc_A (2 * Real.pi * t))
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases j <;>
      (simp only [B_col, A_D, R_q, ofCols5, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, mul_one, add_zero, zero_add];
       try (rw [hμ0_e, F.ambientToEuc5_add, F.ambientToEuc5_smul, F.ambientToEuc5_smul];
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q, WithLp.ofLp_toLp,
              Matrix.cons_val_zero, Matrix.cons_val_one]; ring);
       try (rw [hμ1_e, F.ambientToEuc5_add, F.ambientToEuc5_smul, F.ambientToEuc5_smul];
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, q, WithLp.ofLp_toLp,
              Matrix.cons_val_zero, Matrix.cons_val_one]; ring))
  -- (b) `posCollarMat5 F φ (whitneyInnerCoreEuc4 u) = B_col u * V_up u` for upper-triangular positive-diagonal `V_up u`!
  have hpos_eq_B_V : ∀ u ∈ A_col,
      ∃ V : Matrix (Fin 5) (Fin 5) ℝ,
        (∀ i j : Fin 5, j < i → V i j = 0) ∧
        (∀ i : Fin 5, 0 < V i i) ∧
        posCollarMat5 F φ (whitneyInnerCoreEuc4 u) = B_col u * V := by
    intro u hu
    have hu_b : u ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr hu.2
    have hgu_U1 : g u ∈ T.U₁ := hg_U1 u (mem_closedBall_zero_iff.mpr hu.2.le)
    have hgu_eq : g u = φ (whitneyInnerCoreEuc4 u) := hg_eq u hu.1.le hu.2.le
    obtain ⟨_, hw0_t, hw1_t, hp0_pos, hq1_pos, hμ0_n, hμ1_n, hμ01, hμ0_t, hμ1_t, hμ_o⟩ := hcol_pt u hu
    -- Express `collarDerivW0 T φ u` and `collarDerivW1 T φ u` as `(tangent part) + a₀₀ μ₀` and `(tangent part) + a₀₁ μ₀ + a₁₁ μ₁`!
    -- Wait: by `manNormalProj_specs`, for any `w` with `T.P_tan (g u) w = w`, `w - manNormalProj T g u w ∈ range (fderiv (T.Φ ∘ g) u)`!
    have htan_part : ∀ w : Euc T.N, T.P_tan (g u) w = w →
        ∃ a0 a1 : ℝ, w = a0 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1) +
          a1 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1) + manNormalProj T g u w := by
      intro w hw_t
      have hsub := (manNormalProj_specs T (hg_sm.contMDiffAt (hU₁.mem_nhds (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le))))
        (hg_imm u (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le))) (T.U₁_subset_U₀ hgu_U1) w).2.2.2.1
      -- Actually `w - manNormalProj T g u w` equals `⟪manTan0, w⟫ manTan0 + ⟪manTan1, w⟫ manTan1` where `manTan0, manTan1` span `range (fderiv (T.Φ ∘ g) u)`!
      -- Use `manNormalProj` directly: `w - manNormalProj T g u w = ⟪manTan0, w⟫ manTan0 + ⟪manTan1, w⟫ manTan1`!
      have hfd_inj : Function.Injective (fderiv ℝ (T.Φ ∘ g) u) := by
        intro a b hab
        have h1 := congrArg (fderiv ℝ (chartAt Euc4 (g u) ∘ T.π) (T.Φ (g u))) hab
        have hca : ∀ v : Euc 2, fderiv ℝ (chartAt Euc4 (g u) ∘ T.π) (T.Φ (g u)) (fderiv ℝ (T.Φ ∘ g) u v) =
            fderiv ℝ (chartAt Euc4 (g u) ∘ g) u v := fun v => by
          have h1' : DifferentiableAt ℝ (T.Φ ∘ g) u :=
            (contMDiffAt_iff_contDiffAt.mp (T.contMDiff_Φ.contMDiffAt.comp u
              (hg_sm.contMDiffAt (hU₁.mem_nhds (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le)))))).differentiableAt (by simp)
          have hπ_at : ContMDiffAt (𝓘(ℝ, Euc T.N)) (𝓘(ℝ, Euc4)) ∞ T.π (T.Φ (g u)) :=
            T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds (T.Φ_U₁_subset_W ⟨g u, hgu_U1, rfl⟩))
          have he_m := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
          have h2' : DifferentiableAt ℝ (chartAt Euc4 (g u) ∘ T.π) (T.Φ (g u)) := by
            have he' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (g u)) (T.π (T.Φ (g u))) := by
              rw [T.π_comp_Φ (g u) hgu_U1]; exact contMDiffAt_of_mem_maximalAtlas he_m (mem_chart_source Euc4 (g u))
            exact (contMDiffAt_iff_contDiffAt.mp (he'.comp _ hπ_at)).differentiableAt (by simp)
          have hev : ((chartAt Euc4 (g u) ∘ T.π) ∘ (T.Φ ∘ g)) =ᶠ[𝓝 u] (chartAt Euc4 (g u) ∘ g) := by
            filter_upwards [(hg_sm.contMDiffAt (hU₁.mem_nhds (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le)))).continuousAt.preimage_mem_nhds
              (T.isOpen_U₁.mem_nhds hgu_U1)] with y hy
            simp only [Function.comp_apply, T.π_comp_Φ (g y) hy]
          have hch := (h2'.hasFDerivAt.comp u h1'.hasFDerivAt).fderiv
          rw [hev.fderiv_eq] at hch
          simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply] using
            congrArg (fun M : Euc 2 →L[ℝ] Euc4 => M v) hch.symm
        rw [hca a, hca b] at h1
        exact hg_imm u (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le)) h1
      have hmt0_mem : manTan0 (T.Φ ∘ g) u ∈ LinearMap.range (fderiv ℝ (T.Φ ∘ g) u).toLinearMap := by
        unfold manTan0; exact Submodule.smul_mem _ _ ⟨EuclideanSpace.single 0 1, rfl⟩
      have hmt1_mem : manTan1 (T.Φ ∘ g) u ∈ LinearMap.range (fderiv ℝ (T.Φ ∘ g) u).toLinearMap := by
        unfold manTan1
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ⟨EuclideanSpace.single 1 1, rfl⟩ (Submodule.smul_mem _ _ hmt0_mem))
      have hdiff_mem : w - manNormalProj T g u w ∈ LinearMap.range (fderiv ℝ (T.Φ ∘ g) u).toLinearMap := by
        have hdef : w - manNormalProj T g u w =
            ⟪manTan0 (T.Φ ∘ g) u, w⟫ • manTan0 (T.Φ ∘ g) u + ⟪manTan1 (T.Φ ∘ g) u, w⟫ • manTan1 (T.Φ ∘ g) u := by
          unfold manNormalProj; rw [hw_t]; abel
        rw [hdef]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmt0_mem) (Submodule.smul_mem _ _ hmt1_mem)
      rcases hdiff_mem with ⟨a, ha⟩
      refine ⟨a 0, a 1, ?_⟩
      have ha_dec : a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 := by
        ext k; fin_cases k <;> simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      have ha' : a 0 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1) +
          a 1 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1) = w - manNormalProj T g u w := by
        rw [← map_smul, ← map_smul, ← map_add, ← ha_dec]; exact ha
      rw [ha']; abel
    obtain ⟨c00, c10, hw0_dec⟩ := htan_part (collarDerivW0 T φ u) hw0_t
    obtain ⟨c01, c11, hw1_dec⟩ := htan_part (collarDerivW1 T φ u) hw1_t
    set p0 := manNormalProj T g u (collarDerivW0 T φ u)
    set p1 := manNormalProj T g u (collarDerivW1 T φ u)
    set μ0 := collarGSNormal0 T g φ u
    set q1 := p1 - ⟪μ0, p1⟫ • μ0
    set μ1 := collarGSNormal1 T g φ u
    have hp0_eq : p0 = ‖p0‖ • μ0 := by
      change p0 = ‖p0‖ • (‖p0‖⁻¹ • p0)
      rw [smul_smul, mul_inv_cancel₀ hp0_pos.ne', one_smul]
    have hp1_eq : p1 = ⟪μ0, p1⟫ • μ0 + ‖q1‖ • μ1 := by
      have hq : ‖q1‖ • μ1 = q1 := by
        change ‖q1‖ • (‖q1‖⁻¹ • q1) = q1
        rw [smul_smul, mul_inv_cancel₀ hq1_pos.ne', one_smul]
      rw [hq]; dsimp only [q1]; abel
    -- Now relate `F.pullbackCLM φ (whitneyInnerCoreEuc4 u)` columns to `F.ambientToEuc5 T (g u)`!
    have hcore_col : ∀ j : Fin 2,
        F.ambientToEuc5 T (g u) (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single j 1)) =
          (1 / 8 : ℝ) • F.pullbackCLM φ (whitneyInnerCoreEuc4 u) (EuclideanSpace.single j.castSucc 1) := by
      intro j
      rw [F.ambientToEuc5_fderiv_comp T (hg_sm.contMDiffAt (hU₁.mem_nhds (hcl_sub (mem_closedBall_zero_iff.mpr hu.2.le)))) hgu_U1]
      have hev : g =ᶠ[𝓝 u] fun y => φ (whitneyInnerCoreEuc4 y) := by
        filter_upwards [hA_open.mem_nhds hu] with y hy; exact hg_eq y hy.1.le hy.2.le
      have hev2 : (chartAt Euc4 (g u) ∘ g) =ᶠ[𝓝 u] (chartAt Euc4 (g u) ∘ φ) ∘ whitneyInnerCoreEuc4 := by
        filter_upwards [hev] with y hy; simp only [Function.comp_apply, hy]
      have h1 : DifferentiableAt ℝ (chartAt Euc4 (g u) ∘ φ) (whitneyInnerCoreEuc4 u) := by
        have he_m := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g u)
        have hsrc := mem_chart_source Euc4 (g u)
        have hmem := whitneyInnerCoreEuc4_mem_outerThickOpen (u := u) (by linarith [hu.1]) (by linarith [hu.2])
        have hφ_at := hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hmem)
        have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (g u)) (φ (whitneyInnerCoreEuc4 u)) := by
          rw [← hgu_eq]; exact contMDiffAt_of_mem_maximalAtlas he_m hsrc
        exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp _ hφ_at)).differentiableAt (by simp)
      have hcore_fd : HasFDerivAt whitneyInnerCoreEuc4
          ({ toFun := fun v => WithLp.toLp 2 ![(1 / 8 : ℝ) * v 0, (1 / 8 : ℝ) * v 1, 0, 0]
             map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
             map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } : Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap u := by
        let Lc : Euc 2 →L[ℝ] Euc4 :=
          ({ toFun := fun v => WithLp.toLp 2 ![(1 / 8 : ℝ) * v 0, (1 / 8 : ℝ) * v 1, 0, 0]
             map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
             map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } : Euc 2 →ₗ[ℝ] Euc4).toContinuousLinearMap
        have hEq : whitneyInnerCoreEuc4 = fun v => WithLp.toLp 2 ![(0 : ℝ), 3 / 2, 0, 0] + Lc v := by
          funext v; ext i; fin_cases i <;> simp [whitneyInnerCoreEuc4, Lc]
        rw [hEq]; simpa using (hasFDerivAt_const _ u).add Lc.hasFDerivAt
      have hch := (h1.hasFDerivAt.comp u hcore_fd).fderiv
      rw [← hev2.fderiv_eq] at hch
      have hfd_val : fderiv ℝ (chartAt Euc4 (g u) ∘ g) u (EuclideanSpace.single j 1) =
          (1 / 8 : ℝ) • fderiv ℝ (chartAt Euc4 (g u) ∘ φ) (whitneyInnerCoreEuc4 u)
            (EuclideanSpace.single j.castSucc 1) := by
        have hv := congrArg (fun M : Euc 2 →L[ℝ] Euc4 => M (EuclideanSpace.single j 1)) hch
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk] at hv
        rw [← hv, ← map_smul]; congr 1
        ext k; fin_cases j <;> fin_cases k <;> simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      rw [hfd_val]
      -- Match with `F.pullbackCLM φ (whitneyInnerCoreEuc4 u)`!
      dsimp only [SmoothStableFrame5D.pullbackCLM]
      rw [← hgu_eq, ContinuousLinearMap.comp_apply, ← map_smul]
      congr 1; ext k; fin_cases j <;> fin_cases k <;>
        (simp only [block41CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
          EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          mul_zero, zero_mul, mul_one];
         try (congr 2; ext l; fin_cases l <;> simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
    have hnorm_col : ∀ j : Fin 2,
        F.ambientToEuc5 T (g u) (if j = 0 then collarDerivW0 T φ u else collarDerivW1 T φ u) =
          F.pullbackCLM φ (whitneyInnerCoreEuc4 u) (EuclideanSpace.single (if j = 0 then 2 else 3) 1) := by
      intro j
      let emb : Euc4 → M := fun z => φ (whitneyInnerExt z)
      let z0 : Euc4 := euc2ProdToEuc4 (u, (0 : Euc 2))
      have hz0_eq : whitneyInnerExt z0 = whitneyInnerCoreEuc4 u := whitneyInnerExt_core u
      have hemb_z0 : emb z0 = g u := by dsimp only [emb]; rw [hz0_eq, hgu_eq]
      have hmem_ext : whitneyInnerExt z0 ∈ whitneyModelOuterThickOpen := by
        rw [hz0_eq]; exact whitneyInnerCoreEuc4_mem_outerThickOpen (by linarith [hu.1]) (by linarith [hu.2])
      have hemb_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ emb z0 :=
        (hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hmem_ext)).comp z0
          contDiff_whitneyInnerExt.contMDiff.contMDiffAt
      have hfd_w : (if j = 0 then collarDerivW0 T φ u else collarDerivW1 T φ u) =
          fderiv ℝ (T.Φ ∘ emb) z0 (EuclideanSpace.single (if j = 0 then 2 else 3) 1) := by
        fin_cases j <;> rfl
      rw [hfd_w, ← hemb_z0, F.ambientToEuc5_fderiv_comp T hemb_at (hemb_z0.symm ▸ hgu_U1)]
      -- Compute `fderiv (e ∘ emb) z0 e_{2/3} = fderiv (e ∘ φ) (whitneyInnerCoreEuc4 u) e_{2/3}`!
      have h1 : DifferentiableAt ℝ (chartAt Euc4 (emb z0) ∘ φ) (whitneyInnerExt z0) := by
        have he_m := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (emb z0)
        have hsrc := mem_chart_source Euc4 (emb z0)
        have hφ_at := hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hmem_ext)
        exact (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he_m hsrc).comp _ hφ_at)).differentiableAt (by simp)
      let Le : Euc4 →L[ℝ] Euc4 :=
        ({ toFun := fun v => WithLp.toLp 2 ![(1 / 8 : ℝ) * v 0, (1 / 8 : ℝ) * v 1, v 2, v 3]
           map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
           map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring } : Euc4 →ₗ[ℝ] Euc4).toContinuousLinearMap
      have hext_fd : HasFDerivAt whitneyInnerExt Le z0 := by
        have hEq : whitneyInnerExt = fun v => WithLp.toLp 2 ![(0 : ℝ), 3 / 2, 0, 0] + Le v := by
          funext v; ext i; fin_cases i <;> simp [whitneyInnerExt, Le]
        rw [hEq]; simpa using (hasFDerivAt_const _ z0).add Le.hasFDerivAt
      have hch := (h1.hasFDerivAt.comp z0 hext_fd).fderiv
      have hfd_val : fderiv ℝ (chartAt Euc4 (emb z0) ∘ emb) z0 (EuclideanSpace.single (if j = 0 then 2 else 3) 1) =
          fderiv ℝ (chartAt Euc4 (emb z0) ∘ φ) (whitneyInnerCoreEuc4 u)
            (EuclideanSpace.single (if j = 0 then 2 else 3) 1) := by
        have hv := congrArg (fun M : Euc4 →L[ℝ] Euc4 => M (EuclideanSpace.single (if j = 0 then 2 else 3) 1)) hch
        simp only [ContinuousLinearMap.comp_apply] at hv
        rw [← hv, hz0_eq]; congr 1
        ext k; fin_cases j <;> fin_cases k <;> simp [Le, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      rw [hfd_val]
      dsimp only [SmoothStableFrame5D.pullbackCLM]
      rw [show φ (whitneyInnerCoreEuc4 u) = emb z0 by rw [← hz0_eq]; rfl, ContinuousLinearMap.comp_apply]
      congr 1; ext k; fin_cases j <;> fin_cases k <;>
        (simp only [block41CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
          EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte];
         try (congr 2; ext l; fin_cases l <;> simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
    -- Build the explicit upper-triangular positive-diagonal `V : Matrix (Fin 5) (Fin 5) ℝ`!
    let V : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
      ![(8 : ℝ), 0, 0, c00, c01],
      ![0, 8, 0, c10, c11],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, ‖p0‖, ⟪μ0, p1⟫],
      ![0, 0, 0, 0, ‖q1‖]]
    refine ⟨V, fun i j hij => by fin_cases i <;> fin_cases j <;> (try omega) <;> rfl,
      fun i => by fin_cases i <;> simp [V, hp0_pos, hq1_pos], ?_⟩
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    have h4_eq : F.pullbackCLM φ (whitneyInnerCoreEuc4 u) (EuclideanSpace.single 4 1) = F.stableVec (g u) := by
      dsimp only [SmoothStableFrame5D.pullbackCLM, SmoothStableFrame5D.stableVec]
      rw [← hgu_eq, ContinuousLinearMap.comp_apply]
      congr 1
      have h0 : (WithLp.toLp 2 ![(EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0,
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 1,
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 2,
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 3] : Euc4) = 0 := by
        ext k; fin_cases k <;> simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      ext k; fin_cases k
      · change (fderiv ℝ _ _ _) 0 = _; rw [h0, map_zero]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · change (fderiv ℝ _ _ _) 1 = _; rw [h0, map_zero]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · change (fderiv ℝ _ _ _) 2 = _; rw [h0, map_zero]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · change (fderiv ℝ _ _ _) 3 = _; rw [h0, map_zero]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · rfl
    fin_cases j
    · simp only [posCollarMat5, B_col, V, ofCols5, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, zero_add]
      rw [hcore_col 0]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [posCollarMat5, B_col, V, ofCols5, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, zero_add]
      rw [hcore_col 1]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [posCollarMat5, B_col, V, ofCols5, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, mul_one, add_zero, zero_add, h4_eq]
    · simp only [posCollarMat5, B_col, V, ofCols5, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, zero_add]
      have hw := congrArg (fun v : Euc 5 => v i) (hnorm_col 0)
      simp only [↓reduceIte] at hw
      rw [← hw, hw0_dec, hp0_eq, F.ambientToEuc5_add, F.ambientToEuc5_add,
        F.ambientToEuc5_smul, F.ambientToEuc5_smul, F.ambientToEuc5_smul]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, μ0]; ring
    · simp only [posCollarMat5, B_col, V, ofCols5, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, zero_add]
      have hw := congrArg (fun v : Euc 5 => v i) (hnorm_col 1)
      simp only [Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, ↓reduceIte] at hw
      rw [← hw, hw1_dec, hp1_eq, F.ambientToEuc5_add, F.ambientToEuc5_add, F.ambientToEuc5_add,
        F.ambientToEuc5_smul, F.ambientToEuc5_smul, F.ambientToEuc5_smul, F.ambientToEuc5_smul]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, μ0, μ1]; ring
  -- Step 3: Prove `A_D` is continuous and `0 < (A_D u).det` on ALL of `closedBall 0 (127/128)`!
  have hAD_c : ContinuousOn A_D (Metric.closedBall (0 : Euc 2) (127 / 128)) := by
    have hsub_ball : Metric.closedBall (0 : Euc 2) (127 / 128) ⊆ Metric.ball (0 : Euc 2) R_ext := fun u hu => by
      rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hu; linarith
    have hsub_U1 : Metric.closedBall (0 : Euc 2) (127 / 128) ⊆ U₁ := fun u hu =>
      hcl_sub (mem_closedBall_zero_iff.mpr (le_trans (mem_closedBall_zero_iff.mp hu) (by linarith)))
    have hg_c : ContinuousOn g (Metric.closedBall (0 : Euc 2) (127 / 128)) :=
      (hg_sm.mono hsub_U1).continuousOn
    have hg_U1' : ∀ u ∈ Metric.closedBall (0 : Euc 2) (127 / 128), g u ∈ T.U₁ := fun u hu =>
      hg_U1 u (mem_closedBall_zero_iff.mpr (le_trans (mem_closedBall_zero_iff.mp hu) (by linarith)))
    have hΦg_fd : ContinuousOn (fderiv ℝ (T.Φ ∘ g)) (Metric.closedBall (0 : Euc 2) (127 / 128)) := by
      have hcd : ContDiffOn ℝ ∞ (T.Φ ∘ g) U₁ :=
        contMDiffOn_iff_contDiffOn.mp (T.contMDiff_Φ.comp_contMDiffOn hg_sm)
      exact ((hcd.fderiv_of_isOpen hU₁ (by simp)).continuousOn).mono hsub_U1
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    fin_cases j
    · exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
        (F.continuousOn_ambientToEuc5 T hg_c hg_U1' (hΦg_fd.clm_apply continuousOn_const))
    · exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
        (F.continuousOn_ambientToEuc5 T hg_c hg_U1' (hΦg_fd.clm_apply continuousOn_const))
    · exact continuousOn_const.mul ((PiLp.continuous_apply 2 _ i).comp_continuousOn
        (F.continuous_stableVec.comp_continuousOn hg_c))
    · exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
        (F.continuousOn_ambientToEuc5 T hg_c hg_U1' (hν₀_sm.continuousOn.mono hsub_ball))
    · exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
        (F.continuousOn_ambientToEuc5 T hg_c hg_U1' (hν₁_sm.continuousOn.mono hsub_ball))
  have hAD_det_ne : ∀ u ∈ Metric.closedBall (0 : Euc 2) (127 / 128), (A_D u).det ≠ 0 := by
    intro u hu
    have hu_b : u ∈ Metric.ball (0 : Euc 2) R_ext := mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hu])
    have hu_U1 : u ∈ U₁ := hcl_sub (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hu]))
    have hgu_U1 : g u ∈ T.U₁ := hg_U1 u (mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hu]))
    obtain ⟨hν0_n, hν1_n, hν01, hν0_t, hν1_t, hν_o⟩ := hν_props u hu_b
    -- Show the 5 columns of `A_D u` are linearly independent!
    have hli : LinearIndependent ℝ (mat5Col (A_D u)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let e := chartAt Euc4 (g u)
      have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
      have hsrc : g u ∈ e.source := mem_chart_source Euc4 (g u)
      let L_amb := fderiv ℝ (e ∘ T.π) (T.Φ (g u))
      let v_comb : Euc T.N :=
        c 0 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1) +
        c 1 • fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1) +
        c 3 • ν₀ u + c 4 • ν₁ u
      have hF_zero : F.frame e he (g u) (WithLp.toLp 2 ![L_amb v_comb 0, L_amb v_comb 1,
          L_amb v_comb 2, L_amb v_comb 3, c 2 * sgn]) = 0 := by
        have hEq : WithLp.toLp 2 ![L_amb v_comb 0, L_amb v_comb 1, L_amb v_comb 2, L_amb v_comb 3, c 2 * sgn] =
            c 0 • WithLp.toLp 2 ![L_amb (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1)) 0,
              L_amb (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1)) 1,
              L_amb (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1)) 2,
              L_amb (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 0 1)) 3, 0] +
            c 1 • WithLp.toLp 2 ![L_amb (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1)) 0,
              L_amb (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1)) 1,
              L_amb (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1)) 2,
              L_amb (fderiv ℝ (T.Φ ∘ g) u (EuclideanSpace.single 1 1)) 3, 0] +
            (c 2 * sgn) • EuclideanSpace.single 4 1 +
            c 3 • WithLp.toLp 2 ![L_amb (ν₀ u) 0, L_amb (ν₀ u) 1, L_amb (ν₀ u) 2, L_amb (ν₀ u) 3, 0] +
            c 4 • WithLp.toLp 2 ![L_amb (ν₁ u) 0, L_amb (ν₁ u) 1, L_amb (ν₁ u) 2, L_amb (ν₁ u) 3, 0] := by
          ext k; fin_cases k <;>
            simp [v_comb, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] <;> ring
        rw [hEq, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul]
        simpa only [Fin.sum_univ_five, A_D, mat5Col_ofCols5, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
          SmoothStableFrame5D.ambientToEuc5, SmoothStableFrame5D.stableVec, smul_smul] using hc
      have hvec0 : (WithLp.toLp 2 ![L_amb v_comb 0, L_amb v_comb 1, L_amb v_comb 2, L_amb v_comb 3, c 2 * sgn] : Euc 5) = 0 := by
        apply (F.bijective_frame e he (g u) hsrc).1; rw [hF_zero, map_zero]
      have hc2 : c 2 = 0 := by
        have h4 := congrArg (fun z : Euc 5 => z 4) hvec0
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, PiLp.zero_apply] at h4
        have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn, collarOrientSign]; split_ifs <;> norm_num
        exact (mul_eq_zero.mp h4).resolve_right hsgn_ne
      have hLv0 : L_amb v_comb = 0 := by
        ext k; fin_cases k
        · exact congrArg (fun z : Euc 5 => z 0) hvec0
        · exact congrArg (fun z : Euc 5 => z 1) hvec0
        · exact congrArg (fun z : Euc 5 => z 2) hvec0
        · exact congrArg (fun z : Euc 5 => z 3) hvec0
      -- `v_comb ∈ im(T.P_tan (g u))`, so `L_amb v_comb = 0 ⇒ v_comb = 0`!
      have hdf_t : ∀ a : Euc 2, T.P_tan (g u) (fderiv ℝ (T.Φ ∘ g) u a) = fderiv ℝ (T.Φ ∘ g) u a := fun a => by
        rw [T.P_tan_eq_chart (g u) (T.U₁_subset_U₀ hgu_U1) e he hsrc]
        have h1 : DifferentiableAt ℝ (e ∘ g) u :=
          (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he hsrc).comp u
            (hg_sm.contMDiffAt (hU₁.mem_nhds hu_U1)))).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (T.Φ ∘ e.symm) (e (g u)) := by
          have hes : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (g u)) :=
            (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc))
          exact (contMDiffAt_iff_contDiffAt.mp (T.contMDiff_Φ.contMDiffAt.comp _ hes)).differentiableAt (by simp)
        have hev : ((T.Φ ∘ e.symm) ∘ (e ∘ g)) =ᶠ[𝓝 u] (T.Φ ∘ g) := by
          filter_upwards [(hg_sm.contMDiffAt (hU₁.mem_nhds hu_U1)).continuousAt.preimage_mem_nhds
            (e.open_source.mem_nhds hsrc)] with y hy
          simp only [Function.comp_apply, e.left_inv hy]
        have hch := (h2.hasFDerivAt.comp u h1.hasFDerivAt).fderiv
        rw [hev.fderiv_eq] at hch
        have hfe : fderiv ℝ (T.Φ ∘ g) u a = fderiv ℝ (T.Φ ∘ e.symm) (e (g u)) (fderiv ℝ (e ∘ g) u a) := by
          simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply] using
            congrArg (fun M : Euc 2 →L[ℝ] Euc T.N => M a) hch.symm
        rw [hfe]
        exact orthoProjOfInj_apply_self _ (T.immersion_Φ (g u) (T.U₁_subset_U₀ hgu_U1) e he hsrc) _
      have hv_tan : T.P_tan (g u) v_comb = v_comb := by
        dsimp only [v_comb]; simp only [map_add, map_smul, hdf_t, hν0_t, hν1_t]
      have hv0 := fderiv_chart_pi_injective_on_Ptan T hgu_U1 hv_tan hLv0
      have hc3 : c 3 = 0 := by
        have h := congrArg (fun z => ⟪z, ν₀ u⟫) hv0
        dsimp only [v_comb] at h
        rw [inner_zero_left, inner_add_left, inner_add_left, inner_add_left,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left] at h
        simp only [RCLike.conj_to_real, (hν_o _).1, real_inner_comm (ν₁ u) (ν₀ u), hν01,
          real_inner_self_eq_norm_sq, hν0_n] at h; linarith
      have hc4 : c 4 = 0 := by
        have h := congrArg (fun z => ⟪z, ν₁ u⟫) hv0
        dsimp only [v_comb] at h
        rw [hc3, zero_smul, add_zero, inner_zero_left, inner_add_left, inner_add_left,
          inner_smul_left, inner_smul_left, inner_smul_left] at h
        simp only [RCLike.conj_to_real, (hν_o _).2, real_inner_self_eq_norm_sq, hν1_n] at h; linarith
      dsimp only [v_comb] at hv0
      rw [hc4, zero_smul, add_zero, hc3, zero_smul, add_zero, ← map_smul, ← map_smul, ← map_add] at hv0
      have hLv_g := congrArg L_amb hv0
      rw [map_zero] at hLv_g
      have hca : L_amb (fderiv ℝ (T.Φ ∘ g) u (c 0 • EuclideanSpace.single 0 1 + c 1 • EuclideanSpace.single 1 1)) =
          fderiv ℝ (e ∘ g) u (c 0 • EuclideanSpace.single 0 1 + c 1 • EuclideanSpace.single 1 1) := by
        have h1 : DifferentiableAt ℝ (T.Φ ∘ g) u :=
          (contMDiffAt_iff_contDiffAt.mp (T.contMDiff_Φ.contMDiffAt.comp u (hg_sm.contMDiffAt (hU₁.mem_nhds hu_U1)))).differentiableAt (by simp)
        have hπ_at : ContMDiffAt (𝓘(ℝ, Euc T.N)) (𝓘(ℝ, Euc4)) ∞ T.π (T.Φ (g u)) :=
          T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds (T.Φ_U₁_subset_W ⟨g u, hgu_U1, rfl⟩))
        have h2 : DifferentiableAt ℝ (e ∘ T.π) (T.Φ (g u)) := by
          have he' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (T.π (T.Φ (g u))) := by
            rw [T.π_comp_Φ (g u) hgu_U1]; exact contMDiffAt_of_mem_maximalAtlas he hsrc
          exact (contMDiffAt_iff_contDiffAt.mp (he'.comp _ hπ_at)).differentiableAt (by simp)
        have hev : ((e ∘ T.π) ∘ (T.Φ ∘ g)) =ᶠ[𝓝 u] (e ∘ g) := by
          filter_upwards [(hg_sm.contMDiffAt (hU₁.mem_nhds hu_U1)).continuousAt.preimage_mem_nhds
            (T.isOpen_U₁.mem_nhds hgu_U1)] with y hy
          simp only [Function.comp_apply, T.π_comp_Φ (g y) hy]
        have hch := (h2.hasFDerivAt.comp u h1.hasFDerivAt).fderiv
        rw [hev.fderiv_eq] at hch
        simpa only [ContinuousLinearMap.comp_apply, Function.comp_apply] using
          congrArg (fun M : Euc 2 →L[ℝ] Euc4 => M _) hch.symm
      rw [hca] at hLv_g
      have hv20 : c 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + c 1 • EuclideanSpace.single 1 1 = 0 := by
        apply hg_imm u hu_U1; rw [hLv_g, map_zero]
      have hc0 : c 0 = 0 := by
        have := congrArg (fun w : Euc 2 => w 0) hv20
        simpa [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] using this
      have hc1 : c 1 = 0 := by
        have := congrArg (fun w : Euc 2 => w 1) hv20
        simpa [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply] using this
      intro i; fin_cases i <;> assumption
    -- Linearly independent columns in `Fin 5 → Euc 5` ⇒ `det ≠ 0`!
    have hinj : Function.Injective (Matrix.toLin' (A_D u)) := by
      rw [LinearMap.ker_eq_bot.mp (Submodule.eq_bot_iff.mpr fun c hc => by
        rw [LinearMap.mem_ker] at hc
        have hsum : ∑ j : Fin 5, c j • mat5Col (A_D u) j = 0 := by
          ext i; have hi := congrFun hc i
          simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
          simp only [PiLp.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, mat5Col]
          simpa only [mul_comm] using hi
        ext j; exact Fintype.linearIndependent_iff.mp hli c hsum j)]
    have hunit : IsUnit (A_D u).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        ((LinearMap.isUnit_iff_isUnit_toMatrix' _).mpr
          (isUnit_iff_bijective.mpr ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩))
    exact hunit.ne_zero
  have hRq_so5 : ∀ t : ℝ, IsSO5 (R_q t) := fun t => by
    have hq1 := hq_unit (2 * Real.pi * t)
    have hα_ex : ∃ α : ℝ, q (2 * Real.pi * t) = euc2Unit α := by
      have hc_le : |q (2 * Real.pi * t) 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q (2 * Real.pi * t) 1)]
      let α := Real.arccos (q (2 * Real.pi * t) 0)
      have hcos : Real.cos α = q (2 * Real.pi * t) 0 := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
      have hsin_sq : Real.sin α ^ 2 = q (2 * Real.pi * t) 1 ^ 2 := by nlinarith [Real.cos_sq_add_sin_sq α]
      have hsin_nn : 0 ≤ Real.sin α := Real.sin_arccos _ ▸ Real.sqrt_nonneg _
      by_cases h1 : 0 ≤ q (2 * Real.pi * t) 1
      · refine ⟨α, ?_⟩; ext i; fin_cases i
        · exact hcos.symm
        · change q (2 * Real.pi * t) 1 = Real.sin α; nlinarith
      · push Not at h1
        refine ⟨-α, ?_⟩; ext i; fin_cases i
        · change q (2 * Real.pi * t) 0 = Real.cos (-α); rw [Real.cos_neg, hcos]
        · change q (2 * Real.pi * t) 1 = Real.sin (-α); rw [Real.sin_neg]; nlinarith
    obtain ⟨α, hα⟩ := hα_ex
    have hEq : R_q t = so5Rot34 α := by
      have h0 : q (2 * Real.pi * t) 0 = Real.cos α := congrArg (fun v : Euc 2 => v 0) hα
      have h1 : q (2 * Real.pi * t) 1 = Real.sin α := congrArg (fun v : Euc 2 => v 1) hα
      ext i j; fin_cases i <;> fin_cases j <;> simp [R_q, so5Rot34, h0, h1]
    rw [hEq, ← sp2ToMat5_sp2Rot34]; exact isSO5_sp2ToMat5 (isSp2_sp2Rot34 α)
  -- Check `0 < (A_D u₀).det` at `u₀ = (127/128) • euc2Unit 0`, hence `0 < (A_D u).det` on the whole connected closedBall!
  have hAD_det_pos : ∀ u ∈ Metric.closedBall (0 : Euc 2) (127 / 128), 0 < (A_D u).det := by
    let u₀ : Euc 2 := (127 / 128 : ℝ) • euc2Unit 0
    have hu₀_mem : u₀ ∈ Metric.closedBall (0 : Euc 2) (127 / 128) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, euc2Unit_norm]; norm_num
    have hu₀_pos : 0 < (A_D u₀).det := by
      obtain ⟨V, hV_up, hV_pos, hV_eq⟩ := hpos_eq_B_V u₀ (hc_A 0)
      have hB0 : B_col u₀ = A_D u₀ * R_q 0 := by simpa [u₀] using hB_eq_AD_R 0
      have hpos0 : 0 < (posCollarMat5 F φ (whitneyInnerCoreEuc4 u₀)).det := by
        simpa [u₀] using posCollarMat5_det_pos_on_circle F hφ_sm hφ_bij 0
      have hV_det : 0 < V.det := by rw [det_of_upperTriangular5 hV_up]; exact Finset.prod_pos fun i _ => hV_pos i
      rw [hV_eq, hB0, Matrix.det_mul, Matrix.det_mul, (hRq_so5 0).2, mul_one] at hpos0
      nlinarith
    intro u hu
    -- Straight-line path `γ(s) = (1 - s) • u₀ + s • u` stays in `closedBall 0 (127/128)`!
    let γ : ℝ → Euc 2 := fun s => (1 - s) • u₀ + s • u
    have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall (0 : Euc 2) (127 / 128) := fun s ⟨hs0, hs1⟩ => by
      rw [mem_closedBall_zero_iff]
      calc ‖(1 - s) • u₀ + s • u‖ ≤ ‖(1 - s) • u₀‖ + ‖s • u‖ := norm_add_le _ _
        _ = (1 - s) * ‖u₀‖ + s * ‖u‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
        _ ≤ (1 - s) * (127 / 128) + s * (127 / 128) := by
            nlinarith [mem_closedBall_zero_iff.mp hu₀_mem, mem_closedBall_zero_iff.mp hu]
        _ = 127 / 128 := by ring
    have hγ_c : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    have hdet_c : ContinuousOn (fun s => (A_D (γ s)).det) (Set.Icc 0 1) :=
      Continuous.comp_continuousOn (Continuous.matrix_det continuous_id) (hAD_c.comp hγ_c.continuousOn hγ_mem)
    by_contra hle
    have hneg : (A_D (γ 1)).det < 0 := by
      have h1 : γ 1 = u := by simp [γ]
      rw [h1]; exact lt_of_le_of_ne (le_of_not_gt hle) (hAD_det_ne u hu)
    have h0' : 0 < (A_D (γ 0)).det := by have h0 : γ 0 = u₀ := by simp [γ]; rwa [h0]
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hdet_c
      (show (0 : ℝ) ∈ Set.Icc ((A_D (γ 1)).det) ((A_D (γ 0)).det) by constructor <;> linarith)
    exact hAD_det_ne (γ s) (hγ_mem s hs) hs0
  -- Step 4: Combine `spinSignSO5Loop_gs5_mul` + `spinSignSO5Loop_of_disk_ext` + `spinSignSO5Loop_so5Rot34_of_unitLoop`!
  rw [← spinSignSO5Loop_so5Rot34_of_unitLoop hq_cd hq_unit hq_per]
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl_m : ∀ t, cl t ∈ Set.Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, cl t = t := fun t ⟨ht0, ht1⟩ => by
    dsimp only [cl]; rw [min_eq_right ht1, max_eq_right ht0]
  have hcirc_c : Continuous (fun t : ℝ => (127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t)) :=
    continuous_const.smul (contDiff_euc2Unit.continuous.comp (continuous_const.mul continuous_id))
  have hcirc_m : ∀ t : ℝ, (127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t) ∈ Metric.closedBall (0 : Euc 2) (127 / 128) := fun t => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, euc2Unit_norm]; norm_num
  have hADt_c : Continuous (fun t : ℝ => A_D ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t))) :=
    hAD_c.comp_continuous hcirc_c hcirc_m
  have hRq_c : Continuous R_q := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have hqc : Continuous (fun t => q (2 * Real.pi * t)) := hq_cd.continuous.comp (continuous_const.mul continuous_id)
    fin_cases i <;> fin_cases j <;>
      (simp only [R_q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons];
       first | exact continuous_const | exact ((PiLp.continuous_apply 2 _ _).comp hqc) | exact ((PiLp.continuous_apply 2 _ _).comp hqc).neg)
  have hmul := spinSignSO5Loop_gs5_mul
    (A := fun t => A_D ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t)))
    (B := R_q)
    hADt_c.continuousOn (fun t _ => hAD_det_pos _ (hcirc_m t))
    (by have h2p : euc2Unit (2 * Real.pi * 1) = euc2Unit (2 * Real.pi * 0) := by ext i; fin_cases i <;> simp [euc2Unit]
        rw [h2p])
    hRq_c.continuousOn (fun t _ => by rw [(hRq_so5 t).2]; norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [R_q, hq_per])
  -- Helper: `spinSignSO5Loop α = spinSignSO5Loop (α ∘ cl)`!
  have hcl_loop : ∀ {α : ℝ → Matrix (Fin 5) (Fin 5) ℝ}, Continuous α →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (α t)) → α 1 = α 0 →
      spinSignSO5Loop (fun t => α (cl t)) = spinSignSO5Loop α := fun {α} hαc hαs hαl => by
    let H : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p => α (cl p.2)
    have hEq : ∀ t ∈ Set.Icc (0 : ℝ) 1, α (cl t) = α t := fun t ht => by rw [hcl_eq t ht]
    -- Even direct: `spinSignSO5Loop_homotopy_invariant` on `(s, t) ↦ α ((1 - s) * cl t + s * t)`!
    let G : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p => α ((1 - p.1) * cl p.2 + p.1 * p.2)
    have hGc : Continuous G := hαc.comp (((continuous_const.sub continuous_fst).mul
      ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_snd)).add
      (continuous_fst.mul continuous_snd))
    have hGs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (G (s, t)) := fun s _ t ht => by
      dsimp only [G]; rw [hcl_eq t ht, show (1 - s) * t + s * t = t by ring]; exact hαs t ht
    have hGl : ∀ s ∈ Set.Icc (0 : ℝ) 1, G (s, 1) = G (s, 0) := fun s _ => by
      dsimp only [G]; rw [hcl_eq 1 ⟨zero_le_one, le_rfl⟩, hcl_eq 0 ⟨le_rfl, zero_le_one⟩]
      simpa [show (1 - s) * 1 + s * 1 = 1 by ring, show (1 - s) * 0 + s * 0 = 0 by ring] using hαl
    have hinv := spinSignSO5Loop_homotopy_invariant hGc hGs hGl
    simpa only [G, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using hinv
  -- (1) `gs5 (A_D (c t) * R_q t) = collarFrameSO5 F φ t`!
  have hlhs_eq : (fun t => gs5 (A_D ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * cl t)) * R_q (cl t))) =
      fun t => collarFrameSO5 F φ (cl t) := by
    funext t
    rw [← hB_eq_AD_R (cl t)]
    obtain ⟨V, hV_up, hV_pos, hV_eq⟩ := hpos_eq_B_V _ (hc_A (2 * Real.pi * cl t))
    have hB_det : 0 < (B_col ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * cl t))).det := by
      rw [hB_eq_AD_R (cl t), Matrix.det_mul, (hRq_so5 (cl t)).2, mul_one]
      exact hAD_det_pos _ (hcirc_m (cl t))
    dsimp only [collarFrameSO5]; rw [hV_eq, gs5_mul_upper hB_det hV_up hV_pos]
  -- (2) `spinSignSO5Loop (fun t => gs5 (A_D (c (cl t)))) = true` by `spinSignSO5Loop_of_disk_ext`!
  have hAD_true : spinSignSO5Loop (fun t => gs5 (A_D ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * cl t)))) = true := by
    have hgsAD_c : Continuous (fun t => gs5 (A_D ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t)))) :=
      continuousOn_gs5.comp_continuous hADt_c fun t => (hAD_det_pos _ (hcirc_m t)).ne'
    have hcl1 := hcl_loop hgsAD_c (fun t _ => isSO5_gs5 (hAD_det_pos _ (hcirc_m t)))
      (by have h2p : euc2Unit (2 * Real.pi * 1) = euc2Unit (2 * Real.pi * 0) := by ext i; fin_cases i <;> simp [euc2Unit]
          rw [h2p])
    rw [hcl1]
    exact spinSignSO5Loop_of_disk_ext (A := fun u => gs5 (A_D u)) (r := 127 / 128) (by norm_num)
      (continuousOn_gs5.comp hAD_c fun u hu => (hAD_det_pos u hu).ne')
      (fun u hu => isSO5_gs5 (hAD_det_pos u hu))
  -- (3) `gs5 (R_q (cl t)) = R_q (cl t)` and `spinSignSO5Loop (R_q ∘ cl) = spinSignSO5Loop R_q`!
  have hR_eq : (fun t => gs5 (R_q (cl t))) = fun t => R_q (cl t) := by
    funext t; exact gs5_eq_self_of_isSO5 (hRq_so5 (cl t))
  have hR_cl : spinSignSO5Loop (fun t => R_q (cl t)) = spinSignSO5Loop R_q :=
    hcl_loop hRq_c (fun t _ => hRq_so5 t) (by ext i j; fin_cases i <;> fin_cases j <;> simp [R_q, hq_per])
  have hcol_cl : spinSignSO5Loop (fun t => collarFrameSO5 F φ (cl t)) = spinSignSO5Loop (collarFrameSO5 F φ) := by
    have hc_col : Continuous (collarFrameSO5 F φ) := by
      have hpc : Continuous (fun t => posCollarMat5 F φ (whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t)))) :=
        (posCollarMat5_continuousOn F isOpen_whitneyModelOuterThickOpen hφ_sm).comp_continuous
          (contDiff_whitneyInnerCoreEuc4.continuous.comp hcirc_c)
          (fun t => whitneyInnerCoreEuc4_mem_outerThickOpen
            (by rw [norm_smul, Real.norm_eq_abs, euc2Unit_norm]; norm_num)
            (by rw [norm_smul, Real.norm_eq_abs, euc2Unit_norm]; norm_num))
      exact continuousOn_gs5.comp_continuous hpc fun t => (posCollarMat5_det_pos_on_circle F hφ_sm hφ_bij t).ne'
    exact hcl_loop hc_col (fun t _ => isSO5_gs5 (posCollarMat5_det_pos_on_circle F hφ_sm hφ_bij t))
      (by dsimp only [collarFrameSO5]
          have h2p : euc2Unit (2 * Real.pi * 1) = euc2Unit (2 * Real.pi * 0) := by ext i; fin_cases i <;> simp [euc2Unit]
          rw [h2p])
  rw [hlhs_eq, hcol_cl, hspin, hAD_true, hR_eq, hR_cl] at hmul
  simpa using hmul.symm

end GramSchmidt5AndCollarSpinParity

/-! ## Part 4 — Explicit Smooth Self-Embedding Collar Twist `whitneyCollarTwist` & Unconditional Spin-Compatible Collars -/

section WhitneyCollarTwist4D

/-- Smooth bump `twistBump : ℝ → ℝ` equal to `1` on `|x₀| ≤ 1/64` and `0` on `|x₀| ≥ 1/32`. -/
def twistBump (x0 : ℝ) : ℝ :=
  Real.smoothTransition ((4 - 4096 * x0 ^ 2) / 3)

lemma contDiff_twistBump : ContDiff ℝ ∞ twistBump := by
  unfold twistBump
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const 3)

lemma twistBump_bounds (x0 : ℝ) : 0 ≤ twistBump x0 ∧ twistBump x0 ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma twistBump_eq_one_of_abs_le {x0 : ℝ} (h : |x0| ≤ 1 / 64) : twistBump x0 = 1 := by
  unfold twistBump
  have hsq : x0 ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x0]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma twistBump_eq_zero_of_abs_ge {x0 : ℝ} (h : 1 / 32 ≤ |x0|) : twistBump x0 = 0 := by
  unfold twistBump
  have hsq : (1 / 32 : ℝ) ^ 2 ≤ x0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x0]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Smooth vertical compression factor `twistScale x₀ ∈ [1/6, 1]` (`= 1/6` on `|x₀| ≤ 1/64`, `= 1` on `|x₀| ≥ 1/32`). -/
def twistScale (x0 : ℝ) : ℝ :=
  1 - (5 / 6 : ℝ) * twistBump x0

lemma contDiff_twistScale : ContDiff ℝ ∞ twistScale :=
  contDiff_const.sub (contDiff_const.mul contDiff_twistBump)

lemma twistScale_bounds (x0 : ℝ) : 1 / 6 ≤ twistScale x0 ∧ twistScale x0 ≤ 1 := by
  obtain ⟨h0, h1⟩ := twistBump_bounds x0
  unfold twistScale; constructor <;> linarith

lemma twistScale_pos (x0 : ℝ) : 0 < twistScale x0 := by linarith [(twistScale_bounds x0).1]

lemma twistScale_eq_sixth_of_abs_le {x0 : ℝ} (h : |x0| ≤ 1 / 64) : twistScale x0 = 1 / 6 := by
  unfold twistScale; rw [twistBump_eq_one_of_abs_le h]; ring

lemma twistScale_eq_one_of_abs_ge {x0 : ℝ} (h : 1 / 32 ≤ |x0|) : twistScale x0 = 1 := by
  unfold twistScale; rw [twistBump_eq_zero_of_abs_ge h]; ring

/-- Smooth twist angle `twistAngle x₀ ∈ [0, 2π]` (`= 0` for `x₀ ≤ -1/64`, `= 2π` for `x₀ ≥ 1/64`). -/
def twistAngle (x0 : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition (32 * x0 + 1 / 2)

lemma contDiff_twistAngle : ContDiff ℝ ∞ twistAngle := by
  unfold twistAngle
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))

lemma twistAngle_eq_zero_of_le {x0 : ℝ} (h : x0 ≤ -1 / 64) : twistAngle x0 = 0 := by
  unfold twistAngle; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma twistAngle_eq_two_pi_of_ge {x0 : ℝ} (h : 1 / 64 ≤ x0) : twistAngle x0 = 2 * Real.pi := by
  unfold twistAngle; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma cos_twistAngle_of_abs_ge {x0 : ℝ} (h : 1 / 64 ≤ |x0|) : Real.cos (twistAngle x0) = 1 := by
  rcases le_abs.mp h with hpos | hneg
  · rw [twistAngle_eq_two_pi_of_ge hpos, Real.cos_two_pi]
  · rw [twistAngle_eq_zero_of_le (by linarith), Real.cos_zero]

lemma sin_twistAngle_of_abs_ge {x0 : ℝ} (h : 1 / 64 ≤ |x0|) : Real.sin (twistAngle x0) = 0 := by
  rcases le_abs.mp h with hpos | hneg
  · rw [twistAngle_eq_two_pi_of_ge hpos, Real.sin_two_pi]
  · rw [twistAngle_eq_zero_of_le (by linarith), Real.sin_zero]

/-- Smooth top-half collar twist formula `whitneyCollarTwistTop : Euc4 → Euc4` rotating
`(twistScale x₀ * (x₁ - (2 - 2 x₀²)), x₃ / 16)` by `twistAngle x₀` while scaling `x₂ ↦ x₂ / 16`! -/
def whitneyCollarTwistTop (x : Euc4) : Euc4 :=
  let a := 2 - 2 * x 0 ^ 2
  let u1 := twistScale (x 0) * (x 1 - a)
  let u3 := x 3 / 16
  let θ := twistAngle (x 0)
  WithLp.toLp 2 ![x 0, a + Real.cos θ * u1 - Real.sin θ * u3, x 2 / 16, Real.sin θ * u1 + Real.cos θ * u3]

/-- Linear normal-scaling map `whitneyCollarScaleLin (x₀, x₁, x₂, x₃) = (x₀, x₁, x₂/16, x₃/16)`. -/
def whitneyCollarScaleLin (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![x 0, x 1, x 2 / 16, x 3 / 16]

/-- **Explicit Smooth Self-Embedding Whitney Collar Twist (`whitneyCollarTwist`)**:
equals `whitneyCollarTwistTop` on `{x₁ > 3/2}` and `whitneyCollarScaleLin` on `{x₁ ≤ 3/2}`!
On `whitneyModelOuterThickOpen ∩ {|x₀| ≤ 1/32}`, `x₁` never crosses `3/2`, and on `|x₀| ≥ 1/32`
both formulas coincide identically, so `whitneyCollarTwist` is `C^∞` on all of `whitneyModelOuterThickOpen`! -/
def whitneyCollarTwist (x : Euc4) : Euc4 :=
  if 3 / 2 < x 1 then whitneyCollarTwistTop x else whitneyCollarScaleLin x

lemma whitneyCollarTwistTop_eq_scaleLin_of_abs_ge {x : Euc4} (h : 1 / 32 ≤ |x 0|) :
    whitneyCollarTwistTop x = whitneyCollarScaleLin x := by
  have h16 : (1 / 64 : ℝ) ≤ |x 0| := by linarith
  have hs := twistScale_eq_one_of_abs_ge h
  have hc := cos_twistAngle_of_abs_ge h16
  have hsn := sin_twistAngle_of_abs_ge h16
  ext i; fin_cases i <;>
    simp [whitneyCollarTwistTop, whitneyCollarScaleLin, hs, hc, hsn]

lemma whitneyCollarTwist_eq_scaleLin_of_abs_ge {x : Euc4} (h : 1 / 32 ≤ |x 0|) :
    whitneyCollarTwist x = whitneyCollarScaleLin x := by
  unfold whitneyCollarTwist; split_ifs
  · exact whitneyCollarTwistTop_eq_scaleLin_of_abs_ge h
  · rfl

lemma contDiff_whitneyCollarTwistTop : ContDiff ℝ ∞ whitneyCollarTwistTop := by
  have hp : ∀ j : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have ha : ContDiff ℝ ∞ (fun x : Euc4 => (2 : ℝ) - 2 * x 0 ^ 2) :=
    contDiff_const.sub (contDiff_const.mul ((hp 0).pow 2))
  have hs : ContDiff ℝ ∞ (fun x : Euc4 => twistScale (x 0)) := contDiff_twistScale.comp (hp 0)
  have hu1 : ContDiff ℝ ∞ (fun x : Euc4 => twistScale (x 0) * (x 1 - (2 - 2 * x 0 ^ 2))) :=
    hs.mul ((hp 1).sub ha)
  have hu3 : ContDiff ℝ ∞ (fun x : Euc4 => x 3 / 16) := (hp 3).div_const 16
  have hθ : ContDiff ℝ ∞ (fun x : Euc4 => twistAngle (x 0)) := contDiff_twistAngle.comp (hp 0)
  have hcos : ContDiff ℝ ∞ (fun x : Euc4 => Real.cos (twistAngle (x 0))) := Real.contDiff_cos.comp hθ
  have hsin : ContDiff ℝ ∞ (fun x : Euc4 => Real.sin (twistAngle (x 0))) := Real.contDiff_sin.comp hθ
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hp 0
  · exact (ha.add (hcos.mul hu1)).sub (hsin.mul hu3)
  · exact (hp 2).div_const 16
  · exact (hsin.mul hu1).add (hcos.mul hu3)

lemma contDiff_whitneyCollarScaleLin : ContDiff ℝ ∞ whitneyCollarScaleLin := by
  have hp : ∀ j : Fin 4, ContDiff ℝ ∞ (fun x : Euc4 => x j) := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact (hp 2).div_const 16
  · exact (hp 3).div_const 16

/-- Quantitative geometric bounds on `whitneyModelOuterThickOpen ∩ {|x₀| ≤ 1/32}`:
`x₁` is strictly separated from `3/2`, and on the top half `x₁ - 3/2 ∈ (1/10, 387/256)`. -/
lemma whitneyModelOuterThickOpen_strip_bounds {x : Euc4} (hx : x ∈ whitneyModelOuterThickOpen) :
    x 2 ^ 2 + x 3 ^ 2 < (1 + 1 / 64 : ℝ) ^ 2 ∧
    (57 / 1024 : ℝ) ^ 2 < x 0 ^ 2 + (x 1 - 3 / 2) ^ 2 ∧
    (|x 0| ≤ 1 / 32 → x 1 ≠ 3 / 2) ∧
    (|x 0| ≤ 1 / 32 → 3 / 2 < x 1 → 1 / 10 < x 1 - 3 / 2 ∧ x 1 - 3 / 2 < 387 / 256) := by
  rcases hx with ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
  have hy_s : |y 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hy
  have hy_23 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) < 1 + 1 / 64 := lt_of_le_of_lt (le_max_right _ _) hy
  have h23 : y 1 ^ 2 + y 2 ^ 2 < (1 + 1 / 64 : ℝ) ^ 2 := by
    have hnn : 0 ≤ y 1 ^ 2 + y 2 ^ 2 := by positivity
    rw [← Real.sq_sqrt hnn]; nlinarith [Real.sqrt_nonneg (y 1 ^ 2 + y 2 ^ 2)]
  have hθ_sq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  set r := whitneyCollarRad θ (y 0)
  have hro := whitneyROut_bounds θ
  have hr_lo_gen : (57 / 1024 : ℝ) < r := by
    have hs := (abs_lt.mp hy_s).1
    dsimp only [r, whitneyCollarRad]; nlinarith [hro.1, hro.2]
  have hrad_sq : (whitneyCollarTubeParam (θ, y) 0) ^ 2 + (whitneyCollarTubeParam (θ, y) 1 - 3 / 2) ^ 2 = r ^ 2 := by
    simp only [whitneyCollarTubeParam, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
    nlinarith [hθ_sq]
  have hrad_gt : (57 / 1024 : ℝ) ^ 2 < (whitneyCollarTubeParam (θ, y) 0) ^ 2 + (whitneyCollarTubeParam (θ, y) 1 - 3 / 2) ^ 2 := by
    rw [hrad_sq]; nlinarith
  refine ⟨by simpa [whitneyCollarTubeParam] using h23, hrad_gt, ?_, ?_⟩
  · intro hx0 h32
    have hx0_sq : (whitneyCollarTubeParam (θ, y) 0) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (whitneyCollarTubeParam (θ, y) 0)]
    rw [h32, sub_self, zero_pow two_ne_zero, add_zero] at hrad_gt
    nlinarith
  · intro hx0 hgt
    have hx0_sq : (whitneyCollarTubeParam (θ, y) 0) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (whitneyCollarTubeParam (θ, y) 0)]
    have h1_gt47 : (47 / 1024 : ℝ) < whitneyCollarTubeParam (θ, y) 1 - 3 / 2 := by
      nlinarith
    have hsin_gt_cos : |θ.1 0| < θ.1 1 := by
      have h0 : |r * θ.1 0| ≤ 1 / 32 := by simpa [whitneyCollarTubeParam] using hx0
      have h1 : (47 / 1024 : ℝ) < r * θ.1 1 := by simpa [whitneyCollarTubeParam] using h1_gt47
      rw [abs_mul, abs_of_pos (by linarith)] at h0
      nlinarith
    have hsin_pos : 0 < θ.1 1 := lt_of_le_of_lt (abs_nonneg _) hsin_gt_cos
    have hsin_sq : 1 / 2 < θ.1 1 ^ 2 := by
      have hlt : θ.1 0 ^ 2 < θ.1 1 ^ 2 := by rw [← sq_abs (θ.1 0)]; nlinarith [abs_nonneg (θ.1 0)]
      linarith
    have hgauge_eq : whitneyRecGauge θ = θ.1 1 / (3 / 2) := by
      unfold whitneyRecGauge
      have hm1 : -(θ.1 1) / (9 / 2) ≤ θ.1 1 / (3 / 2) := by linarith
      have hm2 : |θ.1 0| / (3 / 2) ≤ θ.1 1 / (3 / 2) := by linarith
      rw [max_eq_left hm1, max_eq_right hm2]
    have hro_eq : whitneyROut θ = (3 / 2) / θ.1 1 := by
      unfold whitneyROut; rw [hgauge_eq]; field_simp [hsin_pos.ne']
    have hro_le : whitneyROut θ ≤ 9 / 4 := by
      rw [hro_eq, div_le_iff₀ hsin_pos]; nlinarith
    have hr_lo_top : (111 / 1024 : ℝ) < r := by
      have hs := (abs_lt.mp hy_s).1
      dsimp only [r, whitneyCollarRad]; nlinarith [hro.1, hro_le]
    have h1_gt10 : (1 / 10 : ℝ) < whitneyCollarTubeParam (θ, y) 1 - 3 / 2 := by
      have hsq : (whitneyCollarTubeParam (θ, y) 1 - 3 / 2) ^ 2 = r ^ 2 - (whitneyCollarTubeParam (θ, y) 0) ^ 2 := by linarith
      nlinarith
    have hr_hi : r < (129 / 128 : ℝ) * whitneyROut θ := by
      have hs := (abs_lt.mp hy_s).2
      dsimp only [r, whitneyCollarRad]; nlinarith [hro.1]
    have h1_lt : whitneyCollarTubeParam (θ, y) 1 - 3 / 2 < 387 / 256 := by
      change r * θ.1 1 < 387 / 256
      have hmul : whitneyROut θ * θ.1 1 = 3 / 2 := by rw [hro_eq]; field_simp [hsin_pos.ne']
      nlinarith
    exact ⟨h1_gt10, h1_lt⟩

/-- **Exact Polar Invariance of `whitneyCollarTwist`**: maps `whitneyModelOuterThickOpen` INTO itself
and preserves `{x₁ > 3/2}`! -/
lemma whitneyCollarTwist_mapsTo_thickOpen {x : Euc4} (hx : x ∈ whitneyModelOuterThickOpen) :
    whitneyCollarTwist x ∈ whitneyModelOuterThickOpen ∧
    (3 / 2 < (whitneyCollarTwist x) 1 ↔ 3 / 2 < x 1) := by
  obtain ⟨h23_x, _, _, htop_x⟩ := whitneyModelOuterThickOpen_strip_bounds hx
  -- Helper: scaling `(x₂, x₃) ↦ (x₂/16, x₃/16)` preserves `whitneyModelOuterThickOpen`!
  have hlin_mem : whitneyCollarScaleLin x ∈ whitneyModelOuterThickOpen := by
    rcases hx with ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
    refine ⟨(θ, WithLp.toLp 2 ![y 0, y 1 / 16, y 2 / 16]), ⟨trivial, ?_⟩, ?_⟩
    · have hy_s : |y 0| < 1 + 1 / 64 := lt_of_le_of_lt (le_max_left _ _) hy
      have hy_23 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) < 1 + 1 / 64 := lt_of_le_of_lt (le_max_right _ _) hy
      show max |y 0| (Real.sqrt ((y 1 / 16) ^ 2 + (y 2 / 16) ^ 2)) < 1 + 1 / 64
      refine max_lt hy_s ?_
      have hle : (y 1 / 16) ^ 2 + (y 2 / 16) ^ 2 ≤ y 1 ^ 2 + y 2 ^ 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
      exact lt_of_le_of_lt (Real.sqrt_le_sqrt hle) hy_23
    · ext i; fin_cases i <;> rfl
  by_cases hgt : 3 / 2 < x 1
  · by_cases h32 : 1 / 32 ≤ |x 0|
    · rw [whitneyCollarTwist_eq_scaleLin_of_abs_ge h32]
      exact ⟨hlin_mem, by simp [whitneyCollarScaleLin, hgt]⟩
    · push Not at h32
      have hx0_le : |x 0| ≤ 1 / 32 := h32.le
      obtain ⟨h1_lo, h1_hi⟩ := htop_x hx0_le hgt
      have htw_eq : whitneyCollarTwist x = whitneyCollarTwistTop x := by unfold whitneyCollarTwist; rw [if_pos hgt]
      rw [htw_eq]
      set a := 2 - 2 * x 0 ^ 2
      have ha_lo : 199 / 100 < a := by
        have hsq : x 0 ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
        dsimp only [a]; linarith
      have ha_hi : a ≤ 2 := by dsimp only [a]; nlinarith [sq_nonneg (x 0)]
      by_cases h64 : 1 / 64 ≤ |x 0|
      · -- Case B: `1/64 ≤ |x₀| < 1/32`, pure vertical convex interpolation toward `a(x₀)`!
        have hc := cos_twistAngle_of_abs_ge h64
        have hsn := sin_twistAngle_of_abs_ge h64
        set y := whitneyCollarTwistTop x
        have hy0 : y 0 = x 0 := rfl
        have hy1 : y 1 = a + twistScale (x 0) * (x 1 - a) := by
          simp [y, whitneyCollarTwistTop, a, hc, hsn]
        have hy2 : y 2 = x 2 / 16 := rfl
        have hy3 : y 3 = x 3 / 16 := by simp [y, whitneyCollarTwistTop, hc, hsn]
        obtain ⟨hs_lo, hs_hi⟩ := twistScale_bounds (x 0)
        have hy1_gt : 1 / 10 < y 1 - 3 / 2 := by
          have : y 1 - 3 / 2 = (1 - twistScale (x 0)) * (a - 3 / 2) + twistScale (x 0) * (x 1 - 3 / 2) := by
            rw [hy1]; ring
          nlinarith
        have hy1_lt_top : y 1 - 3 / 2 < 387 / 256 := by
          have : y 1 - 3 / 2 = (1 - twistScale (x 0)) * (a - 3 / 2) + twistScale (x 0) * (x 1 - 3 / 2) := by
            rw [hy1]; ring
          nlinarith
        have hy_gt32 : 3 / 2 < y 1 := by linarith
        refine ⟨?_, by simp [hgt, hy_gt32]⟩
        -- Apply `mem_whitneyModelOuterThickOpen_of_polar`!
        -- First extract exact polar coordinates of `x`!
        rcases hx with ⟨⟨θx, yx⟩, ⟨_, hyx⟩, hx_eq⟩
        have hyx_s := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hyx)
        set rx := whitneyCollarRad θx (yx 0)
        have hrx_pos : 0 < rx := whitneyCollarRad_pos hyx_s.1.le
        have hx0_e : x 0 = rx * θx.1 0 := by rw [← hx_eq]; rfl
        have hx1_e : x 1 - 3 / 2 = rx * θx.1 1 := by
          have := congrArg (fun v : Euc4 => v 1) hx_eq; simp [whitneyCollarTubeParam] at this; linarith
        have hθx_sq : θx.1 0 ^ 2 + θx.1 1 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θx)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h
        have hrx_sq : rx ^ 2 = x 0 ^ 2 + (x 1 - 3 / 2) ^ 2 := by rw [hx0_e, hx1_e]; nlinarith
        have hsinx_gt : |θx.1 0| < θx.1 1 := by
          have h0 : |rx * θx.1 0| ≤ 1 / 32 := by rwa [← hx0_e]
          rw [abs_mul, abs_of_pos hrx_pos] at h0; nlinarith
        have hrox_eq : whitneyROut θx = (3 / 2) / θx.1 1 := by
          have hsin_pos : 0 < θx.1 1 := lt_of_le_of_lt (abs_nonneg _) hsinx_gt
          have hg : whitneyRecGauge θx = θx.1 1 / (3 / 2) := by
            unfold whitneyRecGauge; rw [max_eq_left (by linarith), max_eq_right (by linarith)]
          unfold whitneyROut; rw [hg]; field_simp [hsin_pos.ne']
        have hrox_eq' : whitneyROut θx = (3 / 2) * rx / (x 1 - 3 / 2) := by
          rw [hrox_eq, hx1_e]; field_simp [hrx_pos.ne', (show θx.1 1 ≠ 0 by linarith [abs_nonneg (θx.1 0)])]
        set ry := Real.sqrt (y 0 ^ 2 + (y 1 - 3 / 2) ^ 2)
        have hry_sq : ry ^ 2 = x 0 ^ 2 + (y 1 - 3 / 2) ^ 2 := by rw [hy0]; exact Real.sq_sqrt (by positivity)
        have hry_ge : y 1 - 3 / 2 ≤ ry := by
          have : (y 1 - 3 / 2) ^ 2 ≤ ry ^ 2 := by nlinarith [sq_nonneg (x 0)]
          nlinarith [Real.sqrt_nonneg (y 0 ^ 2 + (y 1 - 3 / 2) ^ 2)]
        have hry_pos : 0 < ry := by linarith
        refine mem_whitneyModelOuterThickOpen_of_polar (by linarith) ?_ ?_ ?_
        · rw [hy2, hy3]; nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
        · -- Lower radial bound: `whitneyCollarRad θy (-(1 + 1/64)) < ry`!
          intro θy hθ0 hθ1
          have hθy_sin : |θy.1 0| < θy.1 1 := by
            have h0 : |ry * θy.1 0| ≤ 1 / 32 := by rw [← hθ0, hy0]; exact hx0_le
            rw [abs_mul, abs_of_pos hry_pos] at h0; nlinarith
          have hθy_sin_pos : 0 < θy.1 1 := lt_of_le_of_lt (abs_nonneg _) hθy_sin
          have hroy_eq : whitneyROut θy = (3 / 2) * ry / (y 1 - 3 / 2) := by
            have hg : whitneyRecGauge θy = θy.1 1 / (3 / 2) := by
              unfold whitneyRecGauge; rw [max_eq_left (by linarith), max_eq_right (by linarith)]
            unfold whitneyROut; rw [hg, ← hθ1]; field_simp [hry_pos.ne', hθy_sin_pos.ne']
          by_cases hxa : a ≤ x 1
          · -- `y₁ ≥ a > 1.99 ⇒ ry ≥ 0.49 > 1/8 > whitneyCollarRad θy (-(1 + 1/64))`!
            have hy1_ge_a : a ≤ y 1 := by rw [hy1]; nlinarith
            unfold whitneyCollarRad; have hro_b := whitneyROut_bounds θy; nlinarith
          · -- `x₁ < a ⇒ x₁ ≤ y₁` and we proved `128 * (ry - rx) ≥ (3/2) * (rx/(x₁-3/2) - ry/(y₁-3/2))`!
            push Not at hxa
            have hle_y1 : x 1 ≤ y 1 := by rw [hy1]; nlinarith
            set h1 := x 1 - 3 / 2; set h2 := y 1 - 3 / 2
            have hh12 : h1 ≤ h2 := by linarith
            have hrx_ge : h1 ≤ rx := by nlinarith [sq_nonneg (x 0)]
            have hrx_gt_lo : whitneyCollarRad θx (-(1 + 1 / 64)) < rx := by
              dsimp only [rx, whitneyCollarRad]; have hro_x := whitneyROut_bounds θx; nlinarith
            -- Suffices `rx - ry ≤ (1/128) * (whitneyROut θy - whitneyROut θx)`, i.e. `128*(ry - rx) ≥ whitneyROut θx - whitneyROut θy`!
            have hkey : whitneyROut θx - whitneyROut θy ≤ 128 * (ry - rx) := by
              rw [hrox_eq', hroy_eq]
              have hdiff_r : ry - rx = (h2 - h1) * (h2 + h1) / (ry + rx) := by
                have hpos : 0 < ry + rx := by linarith
                rw [eq_div_iff hpos.ne']; nlinarith
              have hdiff_ro : (3 / 2) * rx / h1 - (3 / 2) * ry / h2 =
                  (3 / 2) * x 0 ^ 2 * (h2 - h1) * (h2 + h1) / (h1 * h2 * (rx * h2 + ry * h1)) := by
                have hden1 : h1 ≠ 0 := by linarith
                have hden2 : h2 ≠ 0 := by linarith
                have hden3 : rx * h2 + ry * h1 ≠ 0 := by nlinarith
                rw [eq_div_iff (by positivity)]
                have hsq_id : (rx * h2) ^ 2 - (ry * h1) ^ 2 = x 0 ^ 2 * (h2 - h1) * (h2 + h1) := by
                  nlinarith [hrx_sq, hry_sq]
                field_simp [hden1, hden2]; linarith [hsq_id]
              rw [hdiff_r, hdiff_ro]
              have hnum_nn : 0 ≤ (h2 - h1) * (h2 + h1) := by nlinarith
              have hden_ge : h1 ^ 3 * (ry + rx) ≤ h1 * h2 * (rx * h2 + ry * h1) := by
                have h1' : h1 * (ry + rx) ≤ rx * h2 + ry * h1 := by nlinarith
                have h2' : h1 ^ 2 ≤ h1 * h2 := by nlinarith
                nlinarith [mul_le_mul h2' h1' (by positivity) (by positivity)]
              have hmargin : (3 / 2 : ℝ) * x 0 ^ 2 ≤ 128 * h1 ^ 3 := by
                have hx0_sq : x 0 ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
                have h1_cub : (1 / 10 : ℝ) ^ 3 < h1 ^ 3 := by nlinarith
                nlinarith
              have hden_pos : 0 < h1 * h2 * (rx * h2 + ry * h1) := by positivity
              have hrsum_pos : 0 < ry + rx := by linarith
              rw [div_le_iff₀ hden_pos, mul_div_assoc', le_div_iff₀ hrsum_pos]
              have hstep1 : (3 / 2) * x 0 ^ 2 * (h2 - h1) * (h2 + h1) * (ry + rx) ≤
                  128 * h1 ^ 3 * (h2 - h1) * (h2 + h1) * (ry + rx) := by nlinarith
              have hstep2 : 128 * h1 ^ 3 * (h2 - h1) * (h2 + h1) * (ry + rx) =
                  128 * ((h2 - h1) * (h2 + h1)) * (h1 ^ 3 * (ry + rx)) := by ring
              have hstep3 : 128 * ((h2 - h1) * (h2 + h1)) * (h1 ^ 3 * (ry + rx)) ≤
                  128 * ((h2 - h1) * (h2 + h1)) * (h1 * h2 * (rx * h2 + ry * h1)) := by nlinarith
              linarith
            unfold whitneyCollarRad at hrx_gt_lo ⊢; linarith
        · -- Upper radial bound: `ry < whitneyCollarRad θy (1 + 1/64)`!
          intro θy hθ0 hθ1
          have hθy_sin : |θy.1 0| < θy.1 1 := by
            have h0 : |ry * θy.1 0| ≤ 1 / 32 := by rw [← hθ0, hy0]; exact hx0_le
            rw [abs_mul, abs_of_pos hry_pos] at h0; nlinarith
          have hθy_sin_pos : 0 < θy.1 1 := lt_of_le_of_lt (abs_nonneg _) hθy_sin
          have hroy_eq : whitneyROut θy = (3 / 2) / θy.1 1 := by
            have hg : whitneyRecGauge θy = θy.1 1 / (3 / 2) := by
              unfold whitneyRecGauge; rw [max_eq_left (by linarith), max_eq_right (by linarith)]
            unfold whitneyROut; rw [hg]; field_simp [hθy_sin_pos.ne']
          by_cases hxa : x 1 ≤ a
          · -- `y₁ ≤ a ≤ 2 ⇒ y₁ - 3/2 ≤ 1/2 ⇒ ry < 1 < 3/2 ≤ whitneyROut θy`!
            have hy1_le_a : y 1 ≤ a := by rw [hy1]; nlinarith
            have hry_lt1 : ry < 1 := by nlinarith [sq_nonneg (x 0)]
            unfold whitneyCollarRad; have hro_b := whitneyROut_bounds θy; nlinarith
          · -- `a < x₁ ⇒ y₁ ≤ x₁` AND `θy.1 1 ≤ θx.1 1`!
            push Not at hxa
            have hy1_le_x1 : y 1 ≤ x 1 := by rw [hy1]; nlinarith
            have hrx_lt_hi : rx < whitneyCollarRad θx (1 + 1 / 64) := by
              dsimp only [rx, whitneyCollarRad]; have hro_x := whitneyROut_bounds θx; nlinarith
            have hsin_le : θy.1 1 ≤ θx.1 1 := by
              -- `h2 ≤ h1 ⇒ h2 / √(x₀² + h2²) ≤ h1 / √(x₀² + h1²)`!
              have h1 : θy.1 1 = (y 1 - 3 / 2) / ry := by rw [eq_div_iff hry_pos.ne']; linarith [hθ1]
              have h2 : θx.1 1 = (x 1 - 3 / 2) / rx := by rw [eq_div_iff hrx_pos.ne']; linarith [hx1_e]
              rw [h1, h2, div_le_div_iff₀ hry_pos hrx_pos]
              have hsq : ((y 1 - 3 / 2) * rx) ^ 2 ≤ ((x 1 - 3 / 2) * ry) ^ 2 := by
                have h : ((x 1 - 3 / 2) * ry) ^ 2 - ((y 1 - 3 / 2) * rx) ^ 2 =
                    x 0 ^ 2 * ((x 1 - 3 / 2) ^ 2 - (y 1 - 3 / 2) ^ 2) := by nlinarith [hrx_sq, hry_sq]
                have hnn : 0 ≤ (x 1 - 3 / 2) ^ 2 - (y 1 - 3 / 2) ^ 2 := by nlinarith
                nlinarith [sq_nonneg (x 0)]
              nlinarith
            -- Multiply `ry < (129/128) * (3/2)/θy.1 1 - 1/1024` by `θy.1 1`!
            have hx_ineq : x 1 - 3 / 2 + (1 / 1024 : ℝ) * θx.1 1 < 387 / 256 := by
              unfold whitneyCollarRad at hrx_lt_hi
              have h1 : rx * θx.1 1 < ((129 / 128 : ℝ) * whitneyROut θx - 1 / 1024) * θx.1 1 := by
                have hsinx_pos : 0 < θx.1 1 := lt_of_le_of_lt (abs_nonneg _) hsinx_gt
                nlinarith
              have hro_mul : whitneyROut θx * θx.1 1 = 3 / 2 := by
                rw [hrox_eq]; field_simp [(lt_of_le_of_lt (abs_nonneg _) hsinx_gt).ne']
              linarith [hx1_e, h1, hro_mul]
            have hy_ineq : y 1 - 3 / 2 + (1 / 1024 : ℝ) * θy.1 1 < 387 / 256 := by linarith
            have hro_mul_y : whitneyROut θy * θy.1 1 = 3 / 2 := by rw [hroy_eq]; field_simp [hθy_sin_pos.ne']
            unfold whitneyCollarRad
            nlinarith [hθ1, hy_ineq, hro_mul_y, hθy_sin_pos]
      · -- Case C: `|x₀| < 1/64`, `twistScale = 1/6`, `√(u₁² + u₃²) < 1/5`, so `y ∈ whitneyModelOuterCollar ⊆ whitneyModelOuterThickOpen`!
        push Not at h64
        have hs6 : twistScale (x 0) = 1 / 6 := twistScale_eq_sixth_of_abs_le h64.le
        set u1 := (1 / 6 : ℝ) * (x 1 - a)
        set u3 := x 3 / 16
        have hu1_abs : |u1| < 1 / 5 := by
          dsimp only [u1]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_lt]
          constructor <;> linarith
        have hu3_abs : |u3| < 1 / 15 := by
          have hx3_sq : x 3 ^ 2 < (1 + 1 / 64 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 2)]
          have hx3_abs : |x 3| < 1 + 1 / 64 := by
            rw [← sq_abs] at hx3_sq; nlinarith [abs_nonneg (x 3)]
          dsimp only [u3]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
        have hrot_sq : (Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3) ^ 2 +
            (Real.sin (twistAngle (x 0)) * u1 + Real.cos (twistAngle (x 0)) * u3) ^ 2 = u1 ^ 2 + u3 ^ 2 := by
          have hcs := Real.cos_sq_add_sin_sq (twistAngle (x 0))
          nlinarith [sq_nonneg u1, sq_nonneg u3]
        have hu_sq : u1 ^ 2 + u3 ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          have h1 : u1 ^ 2 < (1 / 5 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u1]
          have h3 : u3 ^ 2 < (1 / 15 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u3]
          linarith
        have hdy1_abs : |Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3| < 1 / 4 := by
          have hsq : (Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
            nlinarith [sq_nonneg (Real.sin (twistAngle (x 0)) * u1 + Real.cos (twistAngle (x 0)) * u3)]
          rw [← sq_abs] at hsq; nlinarith [abs_nonneg (Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3)]
        set y := whitneyCollarTwistTop x
        have hy1_lo : 7 / 4 < y 1 := by
          have h := (abs_lt.mp hdy1_abs).1
          change 7 / 4 < a + Real.cos (twistAngle (x 0)) * (twistScale (x 0) * (x 1 - a)) -
            Real.sin (twistAngle (x 0)) * (x 3 / 16)
          rw [hs6]; linarith
        have hy1_hi : y 1 < 9 / 4 := by
          have h := (abs_lt.mp hdy1_abs).2
          change a + Real.cos (twistAngle (x 0)) * (twistScale (x 0) * (x 1 - a)) -
            Real.sin (twistAngle (x 0)) * (x 3 / 16) < 9 / 4
          rw [hs6]; linarith
        have hy23 : y 2 ^ 2 + y 3 ^ 2 ≤ 1 := by
          have hx2_sq : x 2 ^ 2 < (1 + 1 / 64 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
          have hy3_sq : y 3 ^ 2 < (1 / 4 : ℝ) ^ 2 := by
            change (Real.sin (twistAngle (x 0)) * (twistScale (x 0) * (x 1 - a)) +
              Real.cos (twistAngle (x 0)) * (x 3 / 16)) ^ 2 < (1 / 4 : ℝ) ^ 2
            rw [hs6]; nlinarith [sq_nonneg (Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3)]
          change (x 2 / 16) ^ 2 + y 3 ^ 2 ≤ 1; nlinarith
        have hy_col : y ∈ whitneyModelOuterCollar := by
          refine ⟨⟨?_, ?_, hy23⟩, ?_⟩
          · change |x 0| ≤ 3 / 2; linarith
          · rw [abs_le]; constructor <;> linarith
          · nlinarith [sq_nonneg (y 0)]
        exact ⟨whitneyModelOuterCollar_subset_outerThickOpen' hy_col, by simp [hgt, show 3 / 2 < y 1 by linarith]⟩
  · -- Bottom half `x 1 ≤ 3/2`: `whitneyCollarTwist x = whitneyCollarScaleLin x`!
    have htw_eq : whitneyCollarTwist x = whitneyCollarScaleLin x := by unfold whitneyCollarTwist; rw [if_neg hgt]
    rw [htw_eq]
    exact ⟨hlin_mem, by simp [whitneyCollarScaleLin, hgt]⟩

/-- `whitneyCollarTwist` maps `whitneyModelOuterCollar` INTO `whitneyModelOuterCollar`! -/
lemma whitneyCollarTwist_mapsTo_collar {x : Euc4} (hx : x ∈ whitneyModelOuterCollar) :
    whitneyCollarTwist x ∈ whitneyModelOuterCollar := by
  have hx_th : x ∈ whitneyModelOuterThickOpen := whitneyModelOuterCollar_subset_outerThickOpen' hx
  obtain ⟨⟨hx0_b, hx1_b, hx23_b⟩, hx_r⟩ := hx
  by_cases hgt : 3 / 2 < x 1
  · by_cases h32 : 1 / 32 ≤ |x 0|
    · rw [whitneyCollarTwist_eq_scaleLin_of_abs_ge h32]
      exact ⟨⟨hx0_b, hx1_b, by change (x 2 / 16) ^ 2 + (x 3 / 16) ^ 2 ≤ 1; nlinarith⟩, hx_r⟩
    · push Not at h32
      have htw_eq : whitneyCollarTwist x = whitneyCollarTwistTop x := by unfold whitneyCollarTwist; rw [if_pos hgt]
      rw [htw_eq]
      set a := 2 - 2 * x 0 ^ 2
      have ha_lo : 199 / 100 < a := by
        have hsq : x 0 ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
        dsimp only [a]; linarith
      have ha_hi : a ≤ 2 := by dsimp only [a]; nlinarith [sq_nonneg (x 0)]
      by_cases h64 : 1 / 64 ≤ |x 0|
      · have hc := cos_twistAngle_of_abs_ge h64
        have hsn := sin_twistAngle_of_abs_ge h64
        obtain ⟨hs_lo, hs_hi⟩ := twistScale_bounds (x 0)
        have hy1 : (whitneyCollarTwistTop x) 1 = (1 - twistScale (x 0)) * a + twistScale (x 0) * x 1 := by
          simp [whitneyCollarTwistTop, a, hc, hsn]; ring
        refine ⟨⟨hx0_b, ?_, ?_⟩, ?_⟩
        · rw [hy1, abs_le]; have hx1_le := (abs_le.mp hx1_b).2; constructor <;> nlinarith
        · change (x 2 / 16) ^ 2 + (Real.sin (twistAngle (x 0)) * _ + Real.cos (twistAngle (x 0)) * (x 3 / 16)) ^ 2 ≤ 1
          rw [hc, hsn]; nlinarith
        · change x 0 ^ 2 + ((whitneyCollarTwistTop x) 1 - 3 / 2) ^ 2 ≥ (1 / 8 : ℝ) ^ 2
          rw [hy1]
          have h1 : (1 - twistScale (x 0)) * a + twistScale (x 0) * x 1 - 3 / 2 =
              (1 - twistScale (x 0)) * (a - 3 / 2) + twistScale (x 0) * (x 1 - 3 / 2) := by ring
          rw [h1]
          by_cases hle : x 1 ≤ a
          · have : x 1 - 3 / 2 ≤ (1 - twistScale (x 0)) * (a - 3 / 2) + twistScale (x 0) * (x 1 - 3 / 2) := by nlinarith
            nlinarith
          · have : a - 3 / 2 ≤ (1 - twistScale (x 0)) * (a - 3 / 2) + twistScale (x 0) * (x 1 - 3 / 2) := by nlinarith
            nlinarith [sq_nonneg (x 0)]
      · push Not at h64
        have hs6 : twistScale (x 0) = 1 / 6 := twistScale_eq_sixth_of_abs_le h64.le
        obtain ⟨_, _, _, htop_x⟩ := whitneyModelOuterThickOpen_strip_bounds hx_th
        obtain ⟨h1_lo, h1_hi⟩ := htop_x h32.le hgt
        set u1 := (1 / 6 : ℝ) * (x 1 - a); set u3 := x 3 / 16
        have hu1_sq : u1 ^ 2 < (1 / 5 : ℝ) ^ 2 := by
          have : |u1| < 1 / 5 := by
            dsimp only [u1]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_lt]
            constructor <;> linarith
          rw [← sq_abs]; nlinarith [abs_nonneg u1]
        have hu3_sq : u3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
          have : x 3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 2)]
          dsimp only [u3]; nlinarith
        have hrot_sq : (Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3) ^ 2 +
            (Real.sin (twistAngle (x 0)) * u1 + Real.cos (twistAngle (x 0)) * u3) ^ 2 = u1 ^ 2 + u3 ^ 2 := by
          have hcs := Real.cos_sq_add_sin_sq (twistAngle (x 0))
          nlinarith [sq_nonneg u1, sq_nonneg u3]
        have hdy1_sq : (Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (Real.sin (twistAngle (x 0)) * u1 + Real.cos (twistAngle (x 0)) * u3)]
        have hdy1_abs : |Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3| < 1 / 4 := by
          rw [← sq_abs] at hdy1_sq; nlinarith [abs_nonneg (Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3)]
        have hy1_lo : 7 / 4 < (whitneyCollarTwistTop x) 1 := by
          have h := (abs_lt.mp hdy1_abs).1
          change 7 / 4 < a + Real.cos (twistAngle (x 0)) * (twistScale (x 0) * (x 1 - a)) - Real.sin (twistAngle (x 0)) * (x 3 / 16)
          rw [hs6]; linarith
        have hy1_hi : (whitneyCollarTwistTop x) 1 < 9 / 4 := by
          have h := (abs_lt.mp hdy1_abs).2
          change a + Real.cos (twistAngle (x 0)) * (twistScale (x 0) * (x 1 - a)) - Real.sin (twistAngle (x 0)) * (x 3 / 16) < 9 / 4
          rw [hs6]; linarith
        refine ⟨⟨hx0_b, by rw [abs_le]; constructor <;> linarith, ?_⟩, by nlinarith [sq_nonneg (x 0)]⟩
        have hx2_sq : x 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 3)]
        have hy3_sq : (whitneyCollarTwistTop x 3) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          change (Real.sin (twistAngle (x 0)) * (twistScale (x 0) * (x 1 - a)) + Real.cos (twistAngle (x 0)) * (x 3 / 16)) ^ 2 < (1 / 4 : ℝ) ^ 2
          rw [hs6]; nlinarith [sq_nonneg (Real.cos (twistAngle (x 0)) * u1 - Real.sin (twistAngle (x 0)) * u3)]
        change (x 2 / 16) ^ 2 + (whitneyCollarTwistTop x 3) ^ 2 ≤ 1; nlinarith
  · have htw_eq : whitneyCollarTwist x = whitneyCollarScaleLin x := by unfold whitneyCollarTwist; rw [if_neg hgt]
    rw [htw_eq]
    exact ⟨⟨hx0_b, hx1_b, by change (x 2 / 16) ^ 2 + (x 3 / 16) ^ 2 ≤ 1; nlinarith⟩, hx_r⟩

/-- Exact sheet preservation & pointwise fixing of `Sheet A ∩ Sheet B`! -/
lemma whitneyCollarTwist_sheets {x : Euc4} (hx : x ∈ whitneyModelOuterThickOpen) :
    (((whitneyCollarTwist x) 1 = 2 - 2 * (whitneyCollarTwist x) 0 ^ 2 ∧ (whitneyCollarTwist x) 3 = 0) ↔
      (x 1 = 2 - 2 * x 0 ^ 2 ∧ x 3 = 0)) ∧
    (((whitneyCollarTwist x) 1 = 1 ∧ (whitneyCollarTwist x) 2 = 0) ↔ (x 1 = 1 ∧ x 2 = 0)) ∧
    (x 1 = 1 → x 2 = 0 → x 3 = 0 → whitneyCollarTwist x = x) := by
  have hgt_iff := (whitneyCollarTwist_mapsTo_thickOpen hx).2
  have h0 : (whitneyCollarTwist x) 0 = x 0 := by unfold whitneyCollarTwist; split_ifs <;> rfl
  have h2 : (whitneyCollarTwist x) 2 = x 2 / 16 := by unfold whitneyCollarTwist; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · by_cases hgt : 3 / 2 < x 1
    · have htw : whitneyCollarTwist x = whitneyCollarTwistTop x := by unfold whitneyCollarTwist; rw [if_pos hgt]
      rw [htw, show (whitneyCollarTwistTop x) 0 = x 0 from rfl]
      set a := 2 - 2 * x 0 ^ 2
      set u1 := twistScale (x 0) * (x 1 - a)
      set u3 := x 3 / 16
      set θ := twistAngle (x 0)
      have hsq : (Real.cos θ * u1 - Real.sin θ * u3) ^ 2 + (Real.sin θ * u1 + Real.cos θ * u3) ^ 2 = u1 ^ 2 + u3 ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq θ; nlinarith [sq_nonneg u1, sq_nonneg u3]
      constructor
      · rintro ⟨h1, h3⟩
        have h1' : Real.cos θ * u1 - Real.sin θ * u3 = 0 := by
          change a + Real.cos θ * u1 - Real.sin θ * u3 = a at h1; linarith
        have h3' : Real.sin θ * u1 + Real.cos θ * u3 = 0 := h3
        rw [h1', h3'] at hsq
        have hu1_0 : u1 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u3]
        have hu3_0 : u3 = 0 := by nlinarith [sq_nonneg u1, sq_nonneg u3]
        have hx1 : x 1 - a = 0 := (mul_eq_zero.mp hu1_0).resolve_left (twistScale_pos (x 0)).ne'
        exact ⟨by linarith, by dsimp only [u3] at hu3_0; linarith⟩
      · rintro ⟨h1, h3⟩
        have hu1_0 : u1 = 0 := by dsimp only [u1]; rw [h1, sub_self, mul_zero]
        have hu3_0 : u3 = 0 := by dsimp only [u3]; rw [h3, zero_div]
        constructor
        · change a + Real.cos θ * u1 - Real.sin θ * u3 = a; rw [hu1_0, hu3_0]; ring
        · change Real.sin θ * u1 + Real.cos θ * u3 = 0; rw [hu1_0, hu3_0]; ring
    · have htw : whitneyCollarTwist x = whitneyCollarScaleLin x := by unfold whitneyCollarTwist; rw [if_neg hgt]
      rw [htw]; simp [whitneyCollarScaleLin]
  · constructor
    · rintro ⟨h1, h2'⟩
      have hle : ¬ 3 / 2 < x 1 := by intro h; linarith [hgt_iff.mpr h]
      have htw : whitneyCollarTwist x = whitneyCollarScaleLin x := by unfold whitneyCollarTwist; rw [if_neg hle]
      rw [htw] at h1 h2'
      exact ⟨h1, by change x 2 / 16 = 0 at h2'; linarith⟩
    · rintro ⟨h1, h2'⟩
      have hle : ¬ 3 / 2 < x 1 := by linarith
      have htw : whitneyCollarTwist x = whitneyCollarScaleLin x := by unfold whitneyCollarTwist; rw [if_neg hle]
      rw [htw]; exact ⟨h1, by change x 2 / 16 = 0; rw [h2', zero_div]⟩
  · intro h1 h2' h3
    have hle : ¬ 3 / 2 < x 1 := by linarith
    have htw : whitneyCollarTwist x = whitneyCollarScaleLin x := by unfold whitneyCollarTwist; rw [if_neg hle]
    rw [htw]; ext i; fin_cases i <;> simp [whitneyCollarScaleLin, h2', h3]

/-- Smoothness, injectivity, bijective `fderiv`, and `IsOpenEmbedding` of `whitneyCollarTwist` on `whitneyModelOuterThickOpen`! -/
lemma whitneyCollarTwist_smooth_open_embedding :
    ContDiffOn ℝ ∞ whitneyCollarTwist whitneyModelOuterThickOpen ∧
    Set.InjOn whitneyCollarTwist whitneyModelOuterThickOpen ∧
    (∀ x ∈ whitneyModelOuterThickOpen, Function.Bijective (fderiv ℝ whitneyCollarTwist x)) ∧
    Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => whitneyCollarTwist x.1) := by
  have hsm : ContDiffOn ℝ ∞ whitneyCollarTwist whitneyModelOuterThickOpen := by
    intro x hx
    by_cases hgt : 3 / 2 < x 1
    · have hev : whitneyCollarTwist =ᶠ[𝓝 x] whitneyCollarTwistTop := by
        filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).mem_nhds hgt] with y hy
        unfold whitneyCollarTwist; rw [if_pos hy]
      exact (contDiff_whitneyCollarTwistTop.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
    · by_cases hlt : x 1 < 3 / 2
      · have hev : whitneyCollarTwist =ᶠ[𝓝 x] whitneyCollarScaleLin := by
          filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const).mem_nhds hlt] with y hy
          unfold whitneyCollarTwist; rw [if_neg (not_lt.mpr hy.le)]
        exact (contDiff_whitneyCollarScaleLin.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
      · have h32 : x 1 = 3 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hx0_gt : 1 / 32 < |x 0| := by
          by_contra hle; exact (whitneyModelOuterThickOpen_strip_bounds hx).2.2.1 (not_lt.mp hle) h32
        have hev : whitneyCollarTwist =ᶠ[𝓝 x] whitneyCollarScaleLin := by
          filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0).abs).mem_nhds hx0_gt] with y hy
          exact whitneyCollarTwist_eq_scaleLin_of_abs_ge hy.le
        exact (contDiff_whitneyCollarScaleLin.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  have hinj : Set.InjOn whitneyCollarTwist whitneyModelOuterThickOpen := by
    intro x hx y hy hEq
    have hx_gt := (whitneyCollarTwist_mapsTo_thickOpen hx).2
    have hy_gt := (whitneyCollarTwist_mapsTo_thickOpen hy).2
    have h0 : x 0 = y 0 := by
      have := congrArg (fun v : Euc4 => v 0) hEq
      have hx0 : (whitneyCollarTwist x) 0 = x 0 := by unfold whitneyCollarTwist; split_ifs <;> rfl
      have hy0 : (whitneyCollarTwist y) 0 = y 0 := by unfold whitneyCollarTwist; split_ifs <;> rfl
      linarith
    have h2 : x 2 = y 2 := by
      have := congrArg (fun v : Euc4 => v 2) hEq
      have hx2 : (whitneyCollarTwist x) 2 = x 2 / 16 := by unfold whitneyCollarTwist; split_ifs <;> rfl
      have hy2 : (whitneyCollarTwist y) 2 = y 2 / 16 := by unfold whitneyCollarTwist; split_ifs <;> rfl
      linarith
    have hiff : 3 / 2 < x 1 ↔ 3 / 2 < y 1 := by rw [← hx_gt, hEq, hy_gt]
    by_cases hgt : 3 / 2 < x 1
    · have hgt' : 3 / 2 < y 1 := hiff.mp hgt
      have htwx : whitneyCollarTwist x = whitneyCollarTwistTop x := by unfold whitneyCollarTwist; rw [if_pos hgt]
      have htwy : whitneyCollarTwist y = whitneyCollarTwistTop y := by unfold whitneyCollarTwist; rw [if_pos hgt']
      rw [htwx, htwy] at hEq
      have h1 := congrArg (fun v : Euc4 => v 1) hEq
      have h3 := congrArg (fun v : Euc4 => v 3) hEq
      simp only [whitneyCollarTwistTop, h0, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] at h1 h3
      set θ := twistAngle (y 0); set a := 2 - 2 * y 0 ^ 2; set s := twistScale (y 0)
      have hcs := Real.cos_sq_add_sin_sq θ
      have hu1 : s * (x 1 - a) = s * (y 1 - a) := by nlinarith [h1, h3, hcs]
      have hu3 : x 3 / 16 = y 3 / 16 := by nlinarith [h1, h3, hcs]
      have hx1 : x 1 = y 1 := by
        have := mul_left_cancel₀ (twistScale_pos (y 0)).ne' hu1; linarith
      have hx3 : x 3 = y 3 := by linarith
      ext i; fin_cases i <;> assumption
    · have hgt' : ¬ 3 / 2 < y 1 := fun h => hgt (hiff.mpr h)
      have htwx : whitneyCollarTwist x = whitneyCollarScaleLin x := by unfold whitneyCollarTwist; rw [if_neg hgt]
      have htwy : whitneyCollarTwist y = whitneyCollarScaleLin y := by unfold whitneyCollarTwist; rw [if_neg hgt']
      rw [htwx, htwy] at hEq
      have h1 : x 1 = y 1 := congrArg (fun v : Euc4 => v 1) hEq
      have h3 : x 3 = y 3 := by have := congrArg (fun v : Euc4 => v 3) hEq; change x 3 / 16 = y 3 / 16 at this; linarith
      ext i; fin_cases i <;> assumption
  -- Bijectivity of `fderiv ℝ whitneyCollarTwist x`: explicit Jacobian!
  have hbij_lin : ∀ x : Euc4, Function.Bijective (fderiv ℝ whitneyCollarScaleLin x) := fun x => by
    let L : Euc4 →L[ℝ] Euc4 :=
      ({ toFun := whitneyCollarScaleLin
         map_add' := fun a b => by ext i; fin_cases i <;> simp [whitneyCollarScaleLin] <;> ring
         map_smul' := fun c a => by ext i; fin_cases i <;> simp [whitneyCollarScaleLin] <;> ring } :
        Euc4 →ₗ[ℝ] Euc4).toContinuousLinearMap
    rw [show fderiv ℝ whitneyCollarScaleLin x = L from L.hasFDerivAt.fderiv]
    refine ⟨fun a b hab => ?_, fun y => ⟨WithLp.toLp 2 ![y 0, y 1, 16 * y 2, 16 * y 3], ?_⟩⟩
    · ext i; fin_cases i
      · exact congrArg (fun v : Euc4 => v 0) hab
      · exact congrArg (fun v : Euc4 => v 1) hab
      · have := congrArg (fun v : Euc4 => v 2) hab; change a 2 / 16 = b 2 / 16 at this; linarith
      · have := congrArg (fun v : Euc4 => v 3) hab; change a 3 / 16 = b 3 / 16 at this; linarith
    · ext i; fin_cases i <;> simp [L, whitneyCollarScaleLin]
  have hbij_top : ∀ x : Euc4, Function.Bijective (fderiv ℝ whitneyCollarTwistTop x) := fun x => by
    have hinj_fd : Function.Injective (fderiv ℝ whitneyCollarTwistTop x).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hdiff := contDiff_whitneyCollarTwistTop.differentiable (by simp) x
      have hdir : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => whitneyCollarTwistTop (x + t • v) i)
          ((fderiv ℝ whitneyCollarTwistTop x v) i) 0 := fun i => by
        have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
        simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hdiff.hasFDerivAt).comp_hasDerivAt 0 hline
      have hv0 : v 0 = 0 := by
        have h1 : HasDerivAt (fun t : ℝ => whitneyCollarTwistTop (x + t • v) 0) (v 0) 0 := by
          have hEq : (fun t : ℝ => whitneyCollarTwistTop (x + t • v) 0) = fun t => x 0 + t * v 0 := by
            funext t; simp [whitneyCollarTwistTop]
          rw [hEq]; simpa using (hasDerivAt_const (0 : ℝ) (x 0)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v 0))
        have := (hdir 0).unique h1; rw [hv] at this; exact this.symm
      have hv2 : v 2 = 0 := by
        have h1 : HasDerivAt (fun t : ℝ => whitneyCollarTwistTop (x + t • v) 2) (v 2 / 16) 0 := by
          have hEq : (fun t : ℝ => whitneyCollarTwistTop (x + t • v) 2) = fun t => x 2 / 16 + t * (v 2 / 16) := by
            funext t; simp [whitneyCollarTwistTop]; ring
          rw [hEq]; simpa using (hasDerivAt_const (0 : ℝ) (x 2 / 16)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v 2 / 16))
        have := (hdir 2).unique h1; rw [hv] at this; change 0 = v 2 / 16 at this; linarith
      set θ := twistAngle (x 0); set s := twistScale (x 0)
      have hv1_eq : Real.cos θ * (s * v 1) - Real.sin θ * (v 3 / 16) = 0 := by
        have h1 : HasDerivAt (fun t : ℝ => whitneyCollarTwistTop (x + t • v) 1)
            (Real.cos θ * (s * v 1) - Real.sin θ * (v 3 / 16)) 0 := by
          have hEq : (fun t : ℝ => whitneyCollarTwistTop (x + t • v) 1) =
              fun t => whitneyCollarTwistTop x 1 + t * (Real.cos θ * (s * v 1) - Real.sin θ * (v 3 / 16)) := by
            funext t; simp [whitneyCollarTwistTop, hv0, θ, s]; ring
          rw [hEq]; simpa using (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)
        have := (hdir 1).unique h1; rw [hv] at this; exact this.symm
      have hv3_eq : Real.sin θ * (s * v 1) + Real.cos θ * (v 3 / 16) = 0 := by
        have h1 : HasDerivAt (fun t : ℝ => whitneyCollarTwistTop (x + t • v) 3)
            (Real.sin θ * (s * v 1) + Real.cos θ * (v 3 / 16)) 0 := by
          have hEq : (fun t : ℝ => whitneyCollarTwistTop (x + t • v) 3) =
              fun t => whitneyCollarTwistTop x 3 + t * (Real.sin θ * (s * v 1) + Real.cos θ * (v 3 / 16)) := by
            funext t; simp [whitneyCollarTwistTop, hv0, θ, s]; ring
          rw [hEq]; simpa using (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)
        have := (hdir 3).unique h1; rw [hv] at this; exact this.symm
      have hcs := Real.cos_sq_add_sin_sq θ
      have hsv1 : s * v 1 = 0 := by nlinarith [hv1_eq, hv3_eq, hcs]
      have hv3 : v 3 = 0 := by nlinarith [hv1_eq, hv3_eq, hcs]
      have hv1 : v 1 = 0 := (mul_eq_zero.mp hsv1).resolve_left (twistScale_pos (x 0)).ne'
      ext i; fin_cases i <;> assumption
    exact ⟨hinj_fd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_fd⟩
  have hbij : ∀ x ∈ whitneyModelOuterThickOpen, Function.Bijective (fderiv ℝ whitneyCollarTwist x) := by
    intro x hx
    by_cases hgt : 3 / 2 < x 1
    · have hev : whitneyCollarTwist =ᶠ[𝓝 x] whitneyCollarTwistTop := by
        filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).mem_nhds hgt] with y hy
        unfold whitneyCollarTwist; rw [if_pos hy]
      rw [hev.fderiv_eq]; exact hbij_top x
    · by_cases hlt : x 1 < 3 / 2
      · have hev : whitneyCollarTwist =ᶠ[𝓝 x] whitneyCollarScaleLin := by
          filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const).mem_nhds hlt] with y hy
          unfold whitneyCollarTwist; rw [if_neg (not_lt.mpr hy.le)]
        rw [hev.fderiv_eq]; exact hbij_lin x
      · have h32 : x 1 = 3 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hx0_gt : 1 / 32 < |x 0| := by
          by_contra hle; exact (whitneyModelOuterThickOpen_strip_bounds hx).2.2.1 (not_lt.mp hle) h32
        have hev : whitneyCollarTwist =ᶠ[𝓝 x] whitneyCollarScaleLin := by
          filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0).abs).mem_nhds hx0_gt] with y hy
          exact whitneyCollarTwist_eq_scaleLin_of_abs_ge hy.le
        rw [hev.fderiv_eq]; exact hbij_lin x
  -- Open embedding via IFT at every `x ∈ whitneyModelOuterThickOpen`!
  have hoe : Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => whitneyCollarTwist x.1) := by
    have hcont : Continuous (fun x : whitneyModelOuterThickOpen => whitneyCollarTwist x.1) :=
      hsm.continuousOn.restrict
    have hinj' : Function.Injective (fun x : whitneyModelOuterThickOpen => whitneyCollarTwist x.1) :=
      fun a b hab => Subtype.ext (hinj a.2 b.2 hab)
    have hopen_map : IsOpenMap (fun x : whitneyModelOuterThickOpen => whitneyCollarTwist x.1) := by
      intro U hU
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨x, hxU, rfl⟩
      have hcdAt : ContDiffAt ℝ ∞ whitneyCollarTwist x.1 :=
        hsm.contDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds x.2)
      let eL : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ whitneyCollarTwist x.1).toLinearMap (hbij x.1 x.2)).toContinuousLinearEquiv
      have hfd : HasFDerivAt whitneyCollarTwist (eL : Euc4 →L[ℝ] Euc4) x.1 :=
        (hcdAt.differentiableAt (by simp)).hasFDerivAt
      let ph := hcdAt.toOpenPartialHomeomorph whitneyCollarTwist hfd (by simp)
      have hx_src : x.1 ∈ ph.source := hcdAt.mem_toOpenPartialHomeomorph_source hfd (by simp)
      obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hU
      have hxV : x.1 ∈ V ∩ whitneyModelOuterThickOpen ∩ ph.source := ⟨⟨by
        have : x ∈ (Subtype.val ⁻¹' V : Set whitneyModelOuterThickOpen) := by rwa [hV_eq]
        exact this, x.2⟩, hx_src⟩
      have hW_open : IsOpen (ph.target ∩ ph.symm ⁻¹' (V ∩ whitneyModelOuterThickOpen ∩ ph.source)) :=
        ph.continuousOn_symm.isOpen_inter_preimage ph.open_target
          ((hV_open.inter isOpen_whitneyModelOuterThickOpen).inter ph.open_source)
      have hy_W : whitneyCollarTwist x.1 ∈ ph.target ∩ ph.symm ⁻¹' (V ∩ whitneyModelOuterThickOpen ∩ ph.source) :=
        ⟨ph.map_source hx_src, by
          change ph.symm (ph x.1) ∈ _
          rw [ph.left_inv hx_src]; exact hxV⟩
      refine Filter.mem_of_superset (hW_open.mem_nhds hy_W) fun z hz => ?_
      have hmem_U : (⟨ph.symm z, hz.2.1.2⟩ : whitneyModelOuterThickOpen) ∈ U := by
        rw [← hV_eq]; exact hz.2.1.1
      refine ⟨⟨ph.symm z, hz.2.1.2⟩, hmem_U, ?_⟩
      exact ph.right_inv hz.1
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj' hopen_map
  exact ⟨hsm, hinj, hbij, hoe⟩

/-- **Exact Spin-Parity Flip of `whitneyCollarTwist` (`spinSignSO5Loop_collarFrameSO5_twist`)**:
precomposing any smooth outer Whitney collar `φ` with `whitneyCollarTwist` FLIPS `spinSignSO5Loop (collarFrameSO5 F φ)`! -/
theorem spinSignSO5Loop_collarFrameSO5_twist
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : SmoothStableFrame5D M) {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen)
    (hφ_bij : ∀ x ∈ whitneyModelOuterThickOpen, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x)) :
    spinSignSO5Loop (collarFrameSO5 F (φ ∘ whitneyCollarTwist)) =
      !(spinSignSO5Loop (collarFrameSO5 F φ)) := by
  obtain ⟨htw_sm, _, htw_bij, _⟩ := whitneyCollarTwist_smooth_open_embedding
  let c : ℝ → Euc4 := fun t => whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit (2 * Real.pi * t))
  have hc_c : Continuous c :=
    contDiff_whitneyInnerCoreEuc4.continuous.comp
      (continuous_const.smul (contDiff_euc2Unit.continuous.comp (continuous_const.mul continuous_id)))
  have hc_mem : ∀ t : ℝ, c t ∈ whitneyModelOuterThickOpen := fun t =>
    whitneyInnerCoreEuc4_mem_outerThickOpen
      (by rw [norm_smul, Real.norm_eq_abs, euc2Unit_norm]; norm_num)
      (by rw [norm_smul, Real.norm_eq_abs, euc2Unit_norm]; norm_num)
  -- Step 1: Globally continuous homotopy `τ_hom (s, t)` in `whitneyModelOuterThickOpen` from `c t` to `whitneyCollarTwist (c t)`!
  let τ_hom : ℝ × ℝ → Euc4 := fun p =>
    let s := max 0 (min 1 p.1)
    let x := c p.2
    if 3 / 2 < x 1 then
      let a := 2 - 2 * x 0 ^ 2
      let sc := 1 - s * (5 / 6 : ℝ) * twistBump (x 0)
      let θ := twistAngle (x 0)
      let u1 := sc * (x 1 - a)
      WithLp.toLp 2 ![x 0, a + ((1 - s) + s * Real.cos θ) * u1, 0, s * Real.sin θ * u1]
    else x
  have hτhom_mem : ∀ p : ℝ × ℝ, τ_hom p ∈ whitneyModelOuterThickOpen := by
    intro p
    set s := max 0 (min 1 p.1); set x := c p.2
    have hs0 : 0 ≤ s := le_max_left _ _; have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
    by_cases hgt : 3 / 2 < x 1
    · have hτ : τ_hom p = WithLp.toLp 2 ![x 0, (2 - 2 * x 0 ^ 2) +
          ((1 - s) + s * Real.cos (twistAngle (x 0))) * ((1 - s * (5 / 6) * twistBump (x 0)) * (x 1 - (2 - 2 * x 0 ^ 2))),
          0, s * Real.sin (twistAngle (x 0)) * ((1 - s * (5 / 6) * twistBump (x 0)) * (x 1 - (2 - 2 * x 0 ^ 2)))] := by
        dsimp only [τ_hom]; rw [if_pos hgt]
      rw [hτ]
      have hx_rad : x 0 ^ 2 + (x 1 - 3 / 2) ^ 2 = (127 / 1024 : ℝ) ^ 2 := by
        have hsq : euc2Unit (2 * Real.pi * p.2) 0 ^ 2 + euc2Unit (2 * Real.pi * p.2) 1 ^ 2 = 1 := by
          simp [euc2Unit, Real.cos_sq_add_sin_sq]
        simp only [x, c, whitneyInnerCoreEuc4, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]; nlinarith
      have hx0_le : |x 0| ≤ 127 / 1024 := by
        have : x 0 ^ 2 ≤ (127 / 1024 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 1 - 3 / 2)]
        rw [← sq_abs] at this; nlinarith [abs_nonneg (x 0)]
      have hx1_hi : x 1 - 3 / 2 ≤ 127 / 1024 := by nlinarith [sq_nonneg (x 0)]
      set a := 2 - 2 * x 0 ^ 2
      have ha_lo : 196 / 100 < a := by
        have hsq : x 0 ^ 2 ≤ (127 / 1024 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
        dsimp only [a]; linarith
      have ha_hi : a ≤ 2 := by dsimp only [a]; nlinarith [sq_nonneg (x 0)]
      set sc := 1 - s * (5 / 6 : ℝ) * twistBump (x 0)
      have hsc_b : 1 / 6 ≤ sc ∧ sc ≤ 1 := by
        obtain ⟨hb0, hb1⟩ := twistBump_bounds (x 0); dsimp only [sc]; constructor <;> nlinarith
      set θ := twistAngle (x 0)
      set y1 := a + ((1 - s) + s * Real.cos θ) * (sc * (x 1 - a))
      set y3 := s * Real.sin θ * (sc * (x 1 - a))
      have hcoef_le : (1 - s) + s * Real.cos θ ≤ 1 := by nlinarith [Real.cos_le_one θ]
      have hcoef_ge : -1 ≤ (1 - s) + s * Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
      have hy1_ge : x 1 ≤ y1 := by dsimp only [y1]; nlinarith
      have hy1_le : y1 ≤ 5 / 2 := by dsimp only [y1]; nlinarith
      have hy3_sq : y3 ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        have hs_sq : (s * Real.sin θ) ^ 2 ≤ 1 := by rw [mul_pow]; nlinarith [Real.sin_sq_le_one θ]
        have hu_sq : (sc * (x 1 - a)) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith
        dsimp only [y3]; rw [mul_pow]; nlinarith [sq_nonneg (sc * (x 1 - a))]
      have hry_ge : (127 / 1024 : ℝ) ≤ Real.sqrt (x 0 ^ 2 + (y1 - 3 / 2) ^ 2) := by
        have : (127 / 1024 : ℝ) ^ 2 ≤ x 0 ^ 2 + (y1 - 3 / 2) ^ 2 := by nlinarith [hx_rad]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 127 / 1024)]; exact Real.sqrt_le_sqrt this
      have hry_le : Real.sqrt (x 0 ^ 2 + (y1 - 3 / 2) ^ 2) < 5 / 4 := by
        have hsq : x 0 ^ 2 + (y1 - 3 / 2) ^ 2 < (5 / 4 : ℝ) ^ 2 := by
          have : x 0 ^ 2 ≤ (127 / 1024 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0)]
          nlinarith
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]; exact Real.sqrt_lt_sqrt (by positivity) hsq
      refine mem_whitneyModelOuterThickOpen_of_polar (by simp; linarith) (by simp; nlinarith) ?_ ?_
      · intro φ' _ _; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        unfold whitneyCollarRad; have hro := whitneyROut_bounds φ'; nlinarith
      · intro φ' _ _; simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        unfold whitneyCollarRad; have hro := whitneyROut_bounds φ'; nlinarith
    · dsimp only [τ_hom]; rw [if_neg hgt]; exact hc_mem p.2
  have hτhom_c : Continuous τ_hom := by
    rw [continuous_iff_continuousAt]
    intro p
    let τ_top : ℝ × ℝ → Euc4 := fun q =>
      let s := max 0 (min 1 q.1); let x := c q.2
      let a := 2 - 2 * x 0 ^ 2; let sc := 1 - s * (5 / 6 : ℝ) * twistBump (x 0)
      let θ := twistAngle (x 0); let u1 := sc * (x 1 - a)
      WithLp.toLp 2 ![x 0, a + ((1 - s) + s * Real.cos θ) * u1, 0, s * Real.sin θ * u1]
    have htop_c : Continuous τ_top := by
      have hs_c : Continuous (fun q : ℝ × ℝ => max 0 (min 1 q.1)) :=
        continuous_const.max (continuous_const.min continuous_fst)
      have hx0_c : Continuous (fun q : ℝ × ℝ => (c q.2) 0) := (PiLp.continuous_apply 2 _ 0).comp (hc_c.comp continuous_snd)
      have hx1_c : Continuous (fun q : ℝ × ℝ => (c q.2) 1) := (PiLp.continuous_apply 2 _ 1).comp (hc_c.comp continuous_snd)
      have ha_c : Continuous (fun q : ℝ × ℝ => 2 - 2 * (c q.2) 0 ^ 2) :=
        continuous_const.sub (continuous_const.mul (hx0_c.pow 2))
      have hb_c : Continuous (fun q : ℝ × ℝ => twistBump ((c q.2) 0)) := contDiff_twistBump.continuous.comp hx0_c
      have hsc_c : Continuous (fun q : ℝ × ℝ => 1 - max 0 (min 1 q.1) * (5 / 6 : ℝ) * twistBump ((c q.2) 0)) :=
        continuous_const.sub ((hs_c.mul continuous_const).mul hb_c)
      have hθ_c : Continuous (fun q : ℝ × ℝ => twistAngle ((c q.2) 0)) := contDiff_twistAngle.continuous.comp hx0_c
      have hu1_c : Continuous (fun q : ℝ × ℝ => (1 - max 0 (min 1 q.1) * (5 / 6 : ℝ) * twistBump ((c q.2) 0)) *
          ((c q.2) 1 - (2 - 2 * (c q.2) 0 ^ 2))) := hsc_c.mul (hx1_c.sub ha_c)
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hx0_c
      · exact ha_c.add (((continuous_const.sub hs_c).add (hs_c.mul (Real.continuous_cos.comp hθ_c))).mul hu1_c)
      · exact continuous_const
      · exact (hs_c.mul (Real.continuous_sin.comp hθ_c)).mul hu1_c
    by_cases hgt : 3 / 2 < (c p.2) 1
    · refine htop_c.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).comp (hc_c.comp continuous_snd))).mem_nhds hgt] with q hq
      dsimp only [τ_hom, τ_top]; rw [if_pos hq]
    · by_cases hlt : (c p.2) 1 < 3 / 2
      · refine (hc_c.comp continuous_snd).continuousAt.congr ?_
        filter_upwards [(isOpen_lt ((PiLp.continuous_apply 2 _ 1).comp (hc_c.comp continuous_snd)) continuous_const).mem_nhds hlt] with q hq
        dsimp only [τ_hom]; rw [if_neg (not_lt.mpr hq.le)]
      · have h32 : (c p.2) 1 = 3 / 2 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hx0_gt : 1 / 32 < |(c p.2) 0| := by
          by_contra hle; exact (whitneyModelOuterThickOpen_strip_bounds (hc_mem p.2)).2.2.1 (not_lt.mp hle) h32
        refine (hc_c.comp continuous_snd).continuousAt.congr ?_
        filter_upwards [(isOpen_lt continuous_const (((PiLp.continuous_apply 2 _ 0).comp (hc_c.comp continuous_snd)).abs)).mem_nhds hx0_gt] with q hq
        dsimp only [τ_hom]; split_ifs with hq1
        · have htb := twistBump_eq_zero_of_abs_ge hq.le
          have hc1 := cos_twistAngle_of_abs_ge (by linarith : (1 / 64 : ℝ) ≤ |(c q.2) 0|)
          have hs0 := sin_twistAngle_of_abs_ge (by linarith : (1 / 64 : ℝ) ≤ |(c q.2) 0|)
          ext i; fin_cases i <;> simp [htb, hc1, hs0, c, whitneyInnerCoreEuc4]
        · rfl
  have hτhom_0 : ∀ t : ℝ, τ_hom (0, t) = c t := fun t => by
    dsimp only [τ_hom]; split_ifs <;> (ext i; fin_cases i <;> simp [c, whitneyInnerCoreEuc4])
  have hτhom_1 : ∀ t : ℝ, τ_hom (1, t) = whitneyCollarTwist (c t) := fun t => by
    dsimp only [τ_hom, whitneyCollarTwist]; split_ifs with hgt
    · ext i; fin_cases i <;> simp [whitneyCollarTwistTop, twistScale, c, whitneyInnerCoreEuc4]
    · ext i; fin_cases i <;> simp [whitneyCollarScaleLin, c, whitneyInnerCoreEuc4]
  -- Step 2: Explicit `5 × 5` reordered differential matrix `M_τ(t)` of `whitneyCollarTwist` along `c t`!
  let πIdx : Fin 5 → Fin 5 := ![0, 1, 4, 2, 3]
  let M_τ : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t =>
    Matrix.of fun i j => block41CLM (fderiv ℝ whitneyCollarTwist (c t)) (EuclideanSpace.single (πIdx j) 1) (πIdx i)
  -- Compute `fderiv ℝ whitneyCollarTwist (c t)` explicitly on each basis vector `e_1, e_2, e_3`!
  let φ_ang : ℝ → ℝ := fun t => if 3 / 2 < (c t) 1 then twistAngle ((c t) 0) else 0
  let s_sc : ℝ → ℝ := fun t => if 3 / 2 < (c t) 1 then twistScale ((c t) 0) else 1
  have hM_entries : ∀ t : ℝ,
      M_τ t 0 0 = 1 ∧ M_τ t 2 0 = 0 ∧ M_τ t 3 0 = 0 ∧
      (∀ i : Fin 5, M_τ t i 1 = if i = 1 then s_sc t * Real.cos (φ_ang t) else if i = 4 then s_sc t * Real.sin (φ_ang t) else 0) ∧
      (∀ i : Fin 5, M_τ t i 2 = if i = 2 then 1 else 0) ∧
      (∀ i : Fin 5, M_τ t i 3 = if i = 3 then 1 / 16 else 0) ∧
      (∀ i : Fin 5, M_τ t i 4 = if i = 1 then -(1 / 16) * Real.sin (φ_ang t) else if i = 4 then (1 / 16) * Real.cos (φ_ang t) else 0) := by
    intro t
    have hfd_col : ∀ (j : Fin 4) (v : Euc4),
        HasDerivAt (fun h : ℝ => whitneyCollarTwist (c t + h • EuclideanSpace.single j 1)) v 0 →
        fderiv ℝ whitneyCollarTwist (c t) (EuclideanSpace.single j 1) = v := fun j v hv => by
      have hdiff := (htw_sm.contDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds (hc_mem t))).differentiableAt (by simp)
      have hline : HasDerivAt (fun h : ℝ => c t + h • EuclideanSpace.single j 1) (EuclideanSpace.single j 1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (c t)).add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1))
      exact (hdiff.hasFDerivAt.comp_hasDerivAt 0 hline).unique hv
    -- Evaluate `fderiv` on `e₁, e₂, e₃` and coordinate `0, 2` of `e₀` by cases on `3/2 < (c t) 1`!
    have hfd_eq_lin : ¬ 3 / 2 < (c t) 1 → ∀ j : Fin 4,
        fderiv ℝ whitneyCollarTwist (c t) (EuclideanSpace.single j 1) = whitneyCollarScaleLin (EuclideanSpace.single j 1) := by
      intro hng j
      have hev : whitneyCollarTwist =ᶠ[𝓝 (c t)] whitneyCollarScaleLin := by
        by_cases hlt : (c t) 1 < 3 / 2
        · filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const).mem_nhds hlt] with y hy
          unfold whitneyCollarTwist; rw [if_neg (not_lt.mpr hy.le)]
        · have h32 : (c t) 1 = 3 / 2 := le_antisymm (not_lt.mp hng) (not_lt.mp hlt)
          have hx0_gt : 1 / 32 < |(c t) 0| := by
            by_contra hle; exact (whitneyModelOuterThickOpen_strip_bounds (hc_mem t)).2.2.1 (not_lt.mp hle) h32
          filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0).abs).mem_nhds hx0_gt] with y hy
          exact whitneyCollarTwist_eq_scaleLin_of_abs_ge hy.le
      rw [hev.fderiv_eq]
      let L : Euc4 →L[ℝ] Euc4 :=
        ({ toFun := whitneyCollarScaleLin
           map_add' := fun a b => by ext i; fin_cases i <;> simp [whitneyCollarScaleLin] <;> ring
           map_smul' := fun c a => by ext i; fin_cases i <;> simp [whitneyCollarScaleLin] <;> ring } :
          Euc4 →ₗ[ℝ] Euc4).toContinuousLinearMap
      rw [show fderiv ℝ whitneyCollarScaleLin (c t) = L from L.hasFDerivAt.fderiv]; rfl
    have hfd_top : 3 / 2 < (c t) 1 →
        (fderiv ℝ whitneyCollarTwist (c t) (EuclideanSpace.single 0 1)) 0 = 1 ∧
        (fderiv ℝ whitneyCollarTwist (c t) (EuclideanSpace.single 0 1)) 2 = 0 ∧
        fderiv ℝ whitneyCollarTwist (c t) (EuclideanSpace.single 1 1) =
          WithLp.toLp 2 ![0, twistScale ((c t) 0) * Real.cos (twistAngle ((c t) 0)), 0,
            twistScale ((c t) 0) * Real.sin (twistAngle ((c t) 0))] ∧
        fderiv ℝ whitneyCollarTwist (c t) (EuclideanSpace.single 2 1) = WithLp.toLp 2 ![0, 0, 1 / 16, 0] ∧
        fderiv ℝ whitneyCollarTwist (c t) (EuclideanSpace.single 3 1) =
          WithLp.toLp 2 ![0, -(1 / 16) * Real.sin (twistAngle ((c t) 0)), 0,
            (1 / 16) * Real.cos (twistAngle ((c t) 0))] := by
      intro hgt
      have hev : whitneyCollarTwist =ᶠ[𝓝 (c t)] whitneyCollarTwistTop := by
        filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).mem_nhds hgt] with y hy
        unfold whitneyCollarTwist; rw [if_pos hy]
      rw [hev.fderiv_eq]
      have hdiff := contDiff_whitneyCollarTwistTop.differentiable (by simp) (c t)
      have hdir_i : ∀ (j i : Fin 4) (val : ℝ),
          HasDerivAt (fun h : ℝ => whitneyCollarTwistTop (c t + h • EuclideanSpace.single j 1) i) val 0 →
          (fderiv ℝ whitneyCollarTwistTop (c t) (EuclideanSpace.single j 1)) i = val := fun j i val hv => by
        have hline : HasDerivAt (fun h : ℝ => c t + h • EuclideanSpace.single j 1) (EuclideanSpace.single j 1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (c t)).add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1))
        exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (c t) hdiff.hasFDerivAt).comp_hasDerivAt 0 hline).unique hv
      have hlin_d : ∀ (a b : ℝ), HasDerivAt (fun h : ℝ => a + h * b) b 0 := fun a b => by
        simpa using (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact hdir_i 0 0 1 ((hlin_d ((c t) 0) 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
          simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
      · exact hdir_i 0 2 0 ((hasDerivAt_const (0 : ℝ) ((c t) 2 / 16)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
          simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
      · ext i; fin_cases i
        · exact hdir_i 1 0 0 ((hasDerivAt_const (0 : ℝ) ((c t) 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
        · exact hdir_i 1 1 _ ((hlin_d (whitneyCollarTwistTop (c t) 1) _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]; ring))
        · exact hdir_i 1 2 0 ((hasDerivAt_const (0 : ℝ) ((c t) 2 / 16)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
        · exact hdir_i 1 3 _ ((hlin_d (whitneyCollarTwistTop (c t) 3) _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]; ring))
      · ext i; fin_cases i
        · exact hdir_i 2 0 0 ((hasDerivAt_const (0 : ℝ) ((c t) 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
        · exact hdir_i 2 1 0 ((hasDerivAt_const (0 : ℝ) (whitneyCollarTwistTop (c t) 1)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
        · exact hdir_i 2 2 (1 / 16) ((hlin_d ((c t) 2 / 16) (1 / 16)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]; ring))
        · exact hdir_i 2 3 0 ((hasDerivAt_const (0 : ℝ) (whitneyCollarTwistTop (c t) 3)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
      · ext i; fin_cases i
        · exact hdir_i 3 0 0 ((hasDerivAt_const (0 : ℝ) ((c t) 0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
        · exact hdir_i 3 1 _ ((hlin_d (whitneyCollarTwistTop (c t) 1) _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]; ring))
        · exact hdir_i 3 2 0 ((hasDerivAt_const (0 : ℝ) ((c t) 2 / 16)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]))
        · exact hdir_i 3 3 _ ((hlin_d (whitneyCollarTwistTop (c t) 3) _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => by
            simp [whitneyCollarTwistTop, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]; ring))
    -- Helper: `block41CLM L (e_j)` for `j < 4` vs `j = 4`!
    have h41_e : ∀ (L : Euc4 →L[ℝ] Euc4) (j : Fin 4),
        (WithLp.toLp 2 ![(EuclideanSpace.single j.castSucc (1 : ℝ) : Euc 5) 0,
          (EuclideanSpace.single j.castSucc (1 : ℝ) : Euc 5) 1,
          (EuclideanSpace.single j.castSucc (1 : ℝ) : Euc 5) 2,
          (EuclideanSpace.single j.castSucc (1 : ℝ) : Euc 5) 3] : Euc4) = EuclideanSpace.single j 1 := fun L j => by
      ext k; fin_cases j <;> fin_cases k <;> simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    have h41_4 : ∀ (L : Euc4 →L[ℝ] Euc4),
        (WithLp.toLp 2 ![(EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 0,
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 1,
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 2,
          (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) 3] : Euc4) = 0 := fun L => by
      ext k; fin_cases k <;> simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
    by_cases hgt : 3 / 2 < (c t) 1
    · obtain ⟨h00, h02, he1, he2, he3⟩ := hfd_top hgt
      have hφt : φ_ang t = twistAngle ((c t) 0) := if_pos hgt
      have hst : s_sc t = twistScale ((c t) 0) := if_pos hgt
      refine ⟨?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · change (block41CLM _ (EuclideanSpace.single (0 : Fin 4).castSucc 1)) (0 : Fin 4).castSucc = 1
        rw [block41CLM_apply_lt4, h41_e, h00]
      · change (block41CLM _ (EuclideanSpace.single 0 1)) 4 = 0
        rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · change (block41CLM _ (EuclideanSpace.single (0 : Fin 4).castSucc 1)) (2 : Fin 4).castSucc = 0
        rw [block41CLM_apply_lt4, h41_e, h02]
      · rw [hφt, hst]; fin_cases i
        · change (block41CLM _ (EuclideanSpace.single (1 : Fin 4).castSucc 1)) (0 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, he1]; rfl
        · change (block41CLM _ (EuclideanSpace.single (1 : Fin 4).castSucc 1)) (1 : Fin 4).castSucc = _
          rw [block41CLM_apply_lt4, h41_e, he1]; rfl
        · change (block41CLM _ (EuclideanSpace.single 1 1)) 4 = 0
          rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (1 : Fin 4).castSucc 1)) (2 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, he1]; rfl
        · change (block41CLM _ (EuclideanSpace.single (1 : Fin 4).castSucc 1)) (3 : Fin 4).castSucc = _
          rw [block41CLM_apply_lt4, h41_e, he1]; rfl
      · fin_cases i
        · change (block41CLM _ (EuclideanSpace.single 4 1)) (0 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_4, map_zero]; rfl
        · change (block41CLM _ (EuclideanSpace.single 4 1)) (1 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_4, map_zero]; rfl
        · change (block41CLM _ (EuclideanSpace.single 4 1)) 4 = 1
          rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single 4 1)) (2 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_4, map_zero]; rfl
        · change (block41CLM _ (EuclideanSpace.single 4 1)) (3 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_4, map_zero]; rfl
      · fin_cases i
        · change (block41CLM _ (EuclideanSpace.single (2 : Fin 4).castSucc 1)) (0 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, he2]; rfl
        · change (block41CLM _ (EuclideanSpace.single (2 : Fin 4).castSucc 1)) (1 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, he2]; rfl
        · change (block41CLM _ (EuclideanSpace.single 2 1)) 4 = 0
          rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (2 : Fin 4).castSucc 1)) (2 : Fin 4).castSucc = 1 / 16
          rw [block41CLM_apply_lt4, h41_e, he2]; rfl
        · change (block41CLM _ (EuclideanSpace.single (2 : Fin 4).castSucc 1)) (3 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, he2]; rfl
      · rw [hφt]; fin_cases i
        · change (block41CLM _ (EuclideanSpace.single (3 : Fin 4).castSucc 1)) (0 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, he3]; rfl
        · change (block41CLM _ (EuclideanSpace.single (3 : Fin 4).castSucc 1)) (1 : Fin 4).castSucc = _
          rw [block41CLM_apply_lt4, h41_e, he3]; rfl
        · change (block41CLM _ (EuclideanSpace.single 3 1)) 4 = 0
          rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (3 : Fin 4).castSucc 1)) (2 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, he3]; rfl
        · change (block41CLM _ (EuclideanSpace.single (3 : Fin 4).castSucc 1)) (3 : Fin 4).castSucc = _
          rw [block41CLM_apply_lt4, h41_e, he3]; rfl
    · have hφt : φ_ang t = 0 := if_neg hgt
      have hst : s_sc t = 1 := if_neg hgt
      have hl := hfd_eq_lin hgt
      refine ⟨?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · change (block41CLM _ (EuclideanSpace.single (0 : Fin 4).castSucc 1)) (0 : Fin 4).castSucc = 1
        rw [block41CLM_apply_lt4, h41_e, hl 0]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · change (block41CLM _ (EuclideanSpace.single 0 1)) 4 = 0
        rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · change (block41CLM _ (EuclideanSpace.single (0 : Fin 4).castSucc 1)) (2 : Fin 4).castSucc = 0
        rw [block41CLM_apply_lt4, h41_e, hl 0]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · rw [hφt, hst, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]; fin_cases i
        · change (block41CLM _ (EuclideanSpace.single (1 : Fin 4).castSucc 1)) (0 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 1]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (1 : Fin 4).castSucc 1)) (1 : Fin 4).castSucc = 1
          rw [block41CLM_apply_lt4, h41_e, hl 1]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single 1 1)) 4 = 0
          rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (1 : Fin 4).castSucc 1)) (2 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 1]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (1 : Fin 4).castSucc 1)) (3 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 1]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · fin_cases i
        · change (block41CLM _ (EuclideanSpace.single 4 1)) (0 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_4, map_zero]; rfl
        · change (block41CLM _ (EuclideanSpace.single 4 1)) (1 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_4, map_zero]; rfl
        · change (block41CLM _ (EuclideanSpace.single 4 1)) 4 = 1
          rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single 4 1)) (2 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_4, map_zero]; rfl
        · change (block41CLM _ (EuclideanSpace.single 4 1)) (3 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_4, map_zero]; rfl
      · fin_cases i
        · change (block41CLM _ (EuclideanSpace.single (2 : Fin 4).castSucc 1)) (0 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 2]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (2 : Fin 4).castSucc 1)) (1 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 2]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single 2 1)) 4 = 0
          rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (2 : Fin 4).castSucc 1)) (2 : Fin 4).castSucc = 1 / 16
          rw [block41CLM_apply_lt4, h41_e, hl 2]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (2 : Fin 4).castSucc 1)) (3 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 2]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
      · rw [hφt, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]; fin_cases i
        · change (block41CLM _ (EuclideanSpace.single (3 : Fin 4).castSucc 1)) (0 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 3]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (3 : Fin 4).castSucc 1)) (1 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 3]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single 3 1)) 4 = 0
          rw [block41CLM_apply_4]; simp [EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (3 : Fin 4).castSucc 1)) (2 : Fin 4).castSucc = 0
          rw [block41CLM_apply_lt4, h41_e, hl 3]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
        · change (block41CLM _ (EuclideanSpace.single (3 : Fin 4).castSucc 1)) (3 : Fin 4).castSucc = 1 / 16
          rw [block41CLM_apply_lt4, h41_e, hl 3]; simp [whitneyCollarScaleLin, EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply]
  -- Helper: determinant of ANY matrix of the block form of `M_τ(t)` with parameters `(α, γ, a, b, d, θ)`!
  have hdet_blk : ∀ (α γ a b d θ : ℝ),
      (Matrix.of ![
        ![(1 : ℝ), 0, 0, 0, 0],
        ![α, a * Real.cos θ, 0, 0, -b * Real.sin θ],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, d, 0],
        ![γ, a * Real.sin θ, 0, 0, b * Real.cos θ]] : Matrix (Fin 5) (Fin 5) ℝ).det = a * b * d := by
    intro α γ a b d θ
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Fin.val_zero, pow_zero, one_mul, zero_mul, add_zero]
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, one_mul, zero_mul, add_zero, zero_add]
    have hcs := Real.cos_sq_add_sin_sq θ
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.lt_iff_val_lt_val]
    norm_num; nlinarith
  have hM_form : ∀ t : ℝ, M_τ t = Matrix.of ![
      ![(1 : ℝ), 0, 0, 0, 0],
      ![M_τ t 1 0, s_sc t * Real.cos (φ_ang t), 0, 0, -(1 / 16) * Real.sin (φ_ang t)],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1 / 16, 0],
      ![M_τ t 4 0, s_sc t * Real.sin (φ_ang t), 0, 0, (1 / 16) * Real.cos (φ_ang t)]] := fun t => by
    obtain ⟨h00, h20, h30, hc1, hc2, hc3, hc4⟩ := hM_entries t
    ext i j; fin_cases j
    · fin_cases i <;> simp [h00, h20, h30]
    · fin_cases i <;> simp [hc1]
    · fin_cases i <;> simp [hc2]
    · fin_cases i <;> simp [hc3]
    · fin_cases i <;> simp [hc4]
  have hM_det_pos : ∀ t : ℝ, 0 < (M_τ t).det := fun t => by
    rw [hM_form t, hdet_blk]
    have hs : 0 < s_sc t := by dsimp only [s_sc]; split_ifs; exact twistScale_pos _; norm_num
    positivity
  -- Step 3: Exact factorization `posCollarMat5 F (φ ∘ τ) (c t) = posCollarMat5 F φ (τ (c t)) * M_τ t`!
  have hpb_comp : ∀ t : ℝ, F.pullbackCLM (φ ∘ whitneyCollarTwist) (c t) =
      (F.pullbackCLM φ (whitneyCollarTwist (c t))).comp (block41CLM (fderiv ℝ whitneyCollarTwist (c t))) := by
    intro t
    have htw_mem : whitneyCollarTwist (c t) ∈ whitneyModelOuterThickOpen := (whitneyCollarTwist_mapsTo_thickOpen (hc_mem t)).1
    let e := chartAt Euc4 (φ (whitneyCollarTwist (c t)))
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
    have hsrc : φ (whitneyCollarTwist (c t)) ∈ e.source := mem_chart_source Euc4 _
    have h1 : DifferentiableAt ℝ whitneyCollarTwist (c t) :=
      (htw_sm.contDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds (hc_mem t))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (e ∘ φ) (whitneyCollarTwist (c t)) :=
      (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he hsrc).comp _
        (hφ_sm.contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds htw_mem)))).differentiableAt (by simp)
    have hch := (h2.hasFDerivAt.comp (c t) h1.hasFDerivAt).fderiv
    dsimp only [SmoothStableFrame5D.pullbackCLM]
    change (F.frame e he (φ (whitneyCollarTwist (c t)))).comp
      (block41CLM (fderiv ℝ ((e ∘ φ) ∘ whitneyCollarTwist) (c t))) = _
    rw [hch.symm, block41CLM_comp, ContinuousLinearMap.comp_assoc]
  have hraw_mul : ∀ t : ℝ, rawCollarMat5 F (φ ∘ whitneyCollarTwist) (c t) =
      rawCollarMat5 F φ (whitneyCollarTwist (c t)) * M_τ t := by
    intro t
    ext i j
    rw [Matrix.mul_apply]
    have hcol : rawCollarMat5 F (φ ∘ whitneyCollarTwist) (c t) i j =
        (F.pullbackCLM φ (whitneyCollarTwist (c t))
          (block41CLM (fderiv ℝ whitneyCollarTwist (c t)) (EuclideanSpace.single (πIdx j) 1))) i := by
      have h1 : rawCollarMat5 F (φ ∘ whitneyCollarTwist) (c t) i j =
          (F.pullbackCLM (φ ∘ whitneyCollarTwist) (c t) (EuclideanSpace.single (πIdx j) 1)) i := by
        fin_cases j <;> rfl
      rw [h1, hpb_comp t, ContinuousLinearMap.comp_apply]
    rw [hcol]
    set v := block41CLM (fderiv ℝ whitneyCollarTwist (c t)) (EuclideanSpace.single (πIdx j) 1)
    have hv_dec : v = ∑ k : Fin 5, v (πIdx k) • EuclideanSpace.single (πIdx k) 1 := by
      ext l; simp only [PiLp.sum_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_five, πIdx,
        EuclideanSpace.single, PiLp.toLp_apply, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      fin_cases l <;> simp
    conv_lhs => rw [hv_dec, map_sum]
    simp only [PiLp.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hraw_k : rawCollarMat5 F φ (whitneyCollarTwist (c t)) i k =
        (F.pullbackCLM φ (whitneyCollarTwist (c t)) (EuclideanSpace.single (πIdx k) 1)) i := by
      fin_cases k <;> rfl
    rw [hraw_k]; change v (πIdx k) * _ = _ * v (πIdx k); exact mul_comm _ _
  have hsgn_eq : collarOrientSign F (φ ∘ whitneyCollarTwist) = collarOrientSign F φ := by
    have hc0 : c 0 = whitneyInnerCoreEuc4 ((127 / 128 : ℝ) • euc2Unit 0) := by simp [c]
    have htw0 : whitneyCollarTwist (c 0) = c 0 := by
      have h0 : (c 0) 0 = 127 / 1024 := by simp [c, whitneyInnerCoreEuc4, euc2Unit]; norm_num
      have h1 : (c 0) 1 = 3 / 2 := by simp [c, whitneyInnerCoreEuc4, euc2Unit]
      have hge : 1 / 32 ≤ |(c 0) 0| := by rw [h0]; norm_num
      rw [whitneyCollarTwist_eq_scaleLin_of_abs_ge hge]
      ext i; fin_cases i <;> simp [whitneyCollarScaleLin, c, whitneyInnerCoreEuc4]
    have hdet0 := congrArg Matrix.det (hraw_mul 0)
    rw [htw0, Matrix.det_mul] at hdet0
    have hM0_pos : 0 < (M_τ 0).det := hM_det_pos 0
    unfold collarOrientSign; rw [← hc0, hdet0]
    by_cases h : 0 < (rawCollarMat5 F φ (c 0)).det
    · rw [if_pos (mul_pos h hM0_pos), if_pos h]
    · rw [if_neg (fun hm => h (pos_of_mul_pos_left hm hM0_pos.le)), if_neg h]
  have hpos_mul : ∀ t : ℝ, posCollarMat5 F (φ ∘ whitneyCollarTwist) (c t) =
      posCollarMat5 F φ (whitneyCollarTwist (c t)) * M_τ t := fun t => by
    have hcomm : Matrix.diagonal ![1, 1, collarOrientSign F φ, 1, 1] * M_τ t =
        M_τ t * Matrix.diagonal ![1, 1, collarOrientSign F φ, 1, 1] := by
      rw [hM_form t]; ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp
    rw [posCollarMat5_eq_mul_diag, hsgn_eq, hraw_mul t, Matrix.mul_assoc, ← hcomm,
      ← Matrix.mul_assoc, ← posCollarMat5_eq_mul_diag]
  -- Step 4: Apply `spinSignSO5Loop_gs5_mul` + homotopy `τ_hom`!
  have hM_c : Continuous M_τ := by
    have hfd_c : Continuous (fun t => fderiv ℝ whitneyCollarTwist (c t)) :=
      ((htw_sm.fderiv_of_isOpen isOpen_whitneyModelOuterThickOpen (by simp)).continuousOn).comp_continuous hc_c hc_mem
    have h41_c : Continuous (fun t => block41CLM (fderiv ℝ whitneyCollarTwist (c t))) :=
      (contDiffOn_block41CLM (s := Set.univ) (f := id) contDiffOn_id).continuousOn.comp_continuous hfd_c (fun _ => trivial)
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (PiLp.continuous_apply 2 _ (πIdx i)).comp (h41_c.clm_apply continuous_const)
  have hc_per : c 1 = c 0 := by
    have h2p : euc2Unit (2 * Real.pi * 1) = euc2Unit (2 * Real.pi * 0) := by ext i; fin_cases i <;> simp [euc2Unit]
    dsimp only [c]; rw [h2p]
  have hpos_det_hom : ∀ p : ℝ × ℝ, 0 < (posCollarMat5 F φ (τ_hom p)).det := by
    have hdet_c : Continuous (fun p : ℝ × ℝ => (posCollarMat5 F φ (τ_hom p)).det) :=
      Continuous.matrix_det ((posCollarMat5_continuousOn F isOpen_whitneyModelOuterThickOpen hφ_sm).comp_continuous hτhom_c hτhom_mem)
    have hdet_ne : ∀ p : ℝ × ℝ, (posCollarMat5 F φ (τ_hom p)).det ≠ 0 := fun p => by
      rw [posCollarMat5_eq_mul_diag, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_five]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, one_mul, mul_one]
      exact mul_ne_zero (rawCollarMat5_det_ne_zero F (hφ_bij _ (hτhom_mem p)))
        (by unfold collarOrientSign; split_ifs <;> norm_num)
    intro p
    have h0 : 0 < (posCollarMat5 F φ (τ_hom (0, p.2))).det := by
      rw [hτhom_0 p.2]; exact posCollarMat5_det_pos_on_circle F hφ_sm hφ_bij p.2
    by_contra hle
    have hneg : (posCollarMat5 F φ (τ_hom (p.1, p.2))).det < 0 := lt_of_le_of_ne (le_of_not_gt hle) (hdet_ne p)
    have hc1 : Continuous (fun s => (posCollarMat5 F φ (τ_hom (s, p.2))).det) :=
      hdet_c.comp (continuous_id.prodMk continuous_const)
    rcases le_total 0 p.1 with h0p | hp0
    · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc' h0p hc1.continuousOn
        (show (0 : ℝ) ∈ Set.Icc ((posCollarMat5 F φ (τ_hom (p.1, p.2))).det) ((posCollarMat5 F φ (τ_hom (0, p.2))).det) by constructor <;> linarith)
      exact hdet_ne (s, p.2) hs0
    · obtain ⟨s, _, hs0⟩ := intermediate_value_Icc hp0 hc1.continuousOn
        (show (0 : ℝ) ∈ Set.Icc ((posCollarMat5 F φ (τ_hom (p.1, p.2))).det) ((posCollarMat5 F φ (τ_hom (0, p.2))).det) by constructor <;> linarith)
      exact hdet_ne (s, p.2) hs0
  have hhom_inv : spinSignSO5Loop (fun t => gs5 (posCollarMat5 F φ (whitneyCollarTwist (c t)))) =
      spinSignSO5Loop (collarFrameSO5 F φ) := by
    let H : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p => gs5 (posCollarMat5 F φ (τ_hom p))
    have hHc : Continuous H :=
      continuousOn_gs5.comp_continuous
        ((posCollarMat5_continuousOn F isOpen_whitneyModelOuterThickOpen hφ_sm).comp_continuous hτhom_c hτhom_mem)
        fun p => (hpos_det_hom p).ne'
    have hHs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (H (s, t)) := fun s _ t _ =>
      isSO5_gs5 (hpos_det_hom (s, t))
    have hHl : ∀ s ∈ Set.Icc (0 : ℝ) 1, H (s, 1) = H (s, 0) := fun s _ => by
      have hτ10 : τ_hom (s, 1) = τ_hom (s, 0) := by dsimp only [τ_hom]; rw [hc_per]
      dsimp only [H]; rw [hτ10]
    have hinv := spinSignSO5Loop_homotopy_invariant hHc hHs hHl
    have h0 : (fun t => H (0, t)) = collarFrameSO5 F φ := by funext t; dsimp only [H, collarFrameSO5]; rw [hτhom_0 t]
    have h1 : (fun t => H (1, t)) = fun t => gs5 (posCollarMat5 F φ (whitneyCollarTwist (c t))) := by
      funext t; dsimp only [H]; rw [hτhom_1 t]
    rw [h0, h1] at hinv; exact hinv.symm
  -- Helper: `spinSignSO5Loop (α ∘ cl) = spinSignSO5Loop α`!
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, cl t = t := fun t ⟨h0, h1⟩ => by
    dsimp only [cl]; rw [min_eq_right h1, max_eq_right h0]
  have hcl_loop : ∀ {α : ℝ → Matrix (Fin 5) (Fin 5) ℝ}, Continuous α →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (α t)) → α 1 = α 0 →
      spinSignSO5Loop (fun t => α (cl t)) = spinSignSO5Loop α := fun {α} hαc hαs hαl => by
    let G : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p => α ((1 - p.1) * cl p.2 + p.1 * p.2)
    have hGc : Continuous G := hαc.comp (((continuous_const.sub continuous_fst).mul
      ((continuous_const.max (continuous_const.min continuous_id)).comp continuous_snd)).add
      (continuous_fst.mul continuous_snd))
    have hGs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO5 (G (s, t)) := fun s _ t ht => by
      dsimp only [G]; rw [hcl_eq t ht, show (1 - s) * t + s * t = t by ring]; exact hαs t ht
    have hGl : ∀ s ∈ Set.Icc (0 : ℝ) 1, G (s, 1) = G (s, 0) := fun s _ => by
      dsimp only [G]; rw [hcl_eq 1 ⟨zero_le_one, le_rfl⟩, hcl_eq 0 ⟨le_rfl, zero_le_one⟩]
      simpa [show (1 - s) * 1 + s * 1 = 1 by ring, show (1 - s) * 0 + s * 0 = 0 by ring] using hαl
    simpa only [G, sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using
      spinSignSO5Loop_homotopy_invariant hGc hGs hGl
  have hmul := spinSignSO5Loop_gs5_mul
    (A := fun t => posCollarMat5 F φ (whitneyCollarTwist (c t)))
    (B := M_τ)
    ((posCollarMat5_continuousOn F isOpen_whitneyModelOuterThickOpen hφ_sm).comp_continuous
      (htw_sm.continuousOn.comp_continuous hc_c hc_mem) fun t => (whitneyCollarTwist_mapsTo_thickOpen (hc_mem t)).1).continuousOn
    (fun t _ => by rw [← hτhom_1 t]; exact hpos_det_hom (1, t))
    (by rw [hc_per])
    hM_c.continuousOn (fun t _ => hM_det_pos t) (by dsimp only [M_τ]; rw [hc_per])
  have h1_eq : (fun t => gs5 (posCollarMat5 F φ (whitneyCollarTwist (c (cl t))) * M_τ (cl t))) =
      fun t => collarFrameSO5 F (φ ∘ whitneyCollarTwist) (cl t) := by
    funext t; dsimp only [collarFrameSO5]; rw [← hpos_mul (cl t)]
  have hcl_lhs : spinSignSO5Loop (fun t => collarFrameSO5 F (φ ∘ whitneyCollarTwist) (cl t)) =
      spinSignSO5Loop (collarFrameSO5 F (φ ∘ whitneyCollarTwist)) := by
    have hpc : Continuous (fun t => posCollarMat5 F (φ ∘ whitneyCollarTwist) (c t)) := by
      have hcomp_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ whitneyCollarTwist) whitneyModelOuterThickOpen :=
        hφ_sm.comp htw_sm.contMDiffOn fun _ hx => (whitneyCollarTwist_mapsTo_thickOpen hx).1
      exact (posCollarMat5_continuousOn F isOpen_whitneyModelOuterThickOpen hcomp_sm).comp_continuous hc_c hc_mem
    have hdetp : ∀ t : ℝ, 0 < (posCollarMat5 F (φ ∘ whitneyCollarTwist) (c t)).det := fun t => by
      rw [hpos_mul t, Matrix.det_mul, ← hτhom_1 t]; exact mul_pos (hpos_det_hom (1, t)) (hM_det_pos t)
    exact hcl_loop (continuousOn_gs5.comp_continuous hpc fun t => (hdetp t).ne')
      (fun t _ => isSO5_gs5 (hdetp t)) (by dsimp only [collarFrameSO5]; rw [hc_per])
  have hcl_A : spinSignSO5Loop (fun t => gs5 (posCollarMat5 F φ (whitneyCollarTwist (c (cl t))))) =
      spinSignSO5Loop (fun t => gs5 (posCollarMat5 F φ (whitneyCollarTwist (c t)))) := by
    have hpc : Continuous (fun t => posCollarMat5 F φ (whitneyCollarTwist (c t))) :=
      (posCollarMat5_continuousOn F isOpen_whitneyModelOuterThickOpen hφ_sm).comp_continuous
        (htw_sm.continuousOn.comp_continuous hc_c hc_mem) fun t => (whitneyCollarTwist_mapsTo_thickOpen (hc_mem t)).1
    exact hcl_loop (continuousOn_gs5.comp_continuous hpc fun t => by rw [← hτhom_1 t]; exact (hpos_det_hom (1, t)).ne')
      (fun t _ => isSO5_gs5 (by rw [← hτhom_1 t]; exact hpos_det_hom (1, t))) (by rw [hc_per])
  have hcl_M : spinSignSO5Loop (fun t => gs5 (M_τ (cl t))) = spinSignSO5Loop (fun t => gs5 (M_τ t)) :=
    hcl_loop (continuousOn_gs5.comp_continuous hM_c fun t => (hM_det_pos t).ne')
      (fun t _ => isSO5_gs5 (hM_det_pos t)) (by dsimp only [M_τ]; rw [hc_per])
  rw [h1_eq, hcl_lhs, hcl_A, hcl_M, hhom_inv] at hmul
  -- Step 5: Compute `spinSignSO5Loop (fun t => gs5 (M_τ t)) = false`!
  have hM_false : spinSignSO5Loop (fun t => gs5 (M_τ t)) = false := by
    -- Smooth angle `ψ_rot : ℝ → ℝ` on ALL of `ℝ`: `2π` on `τ ≤ 0`, `twistAngle ((127/1024) cos τ)` on `0 ≤ τ ≤ π`, `0` on `τ ≥ π`!
    let ψ_rot : ℝ → ℝ := fun τ =>
      if τ ≤ 0 then 2 * Real.pi
      else if τ ≤ Real.pi then twistAngle ((127 / 1024 : ℝ) * Real.cos τ)
      else 0
    have hψ_cd : ContDiff ℝ ∞ ψ_rot := by
      rw [contDiff_iff_contDiffAt]
      intro τ
      by_cases hlt0 : τ < 1 / 4
      · have hev : ψ_rot =ᶠ[𝓝 τ] fun _ => 2 * Real.pi := by
          filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt0] with x hx
          dsimp only [ψ_rot]; split_ifs with h1 h2
          · rfl
          · have hcos_ge : 1 / 2 ≤ Real.cos x := by
              have h1' : 0 ≤ x := by linarith
              have h2' : x ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
              have := Real.cos_le_cos_of_nonneg_of_le_pi h1' (by linarith [Real.pi_gt_three]) h2'
              rw [Real.cos_pi_div_three] at this; exact this
            exact twistAngle_eq_two_pi_of_ge (by linarith)
          · linarith [Real.pi_gt_three]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · by_cases hgtpi : Real.pi - 1 / 4 < τ
        · have hev : ψ_rot =ᶠ[𝓝 τ] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgtpi] with x hx
            dsimp only [ψ_rot]; split_ifs with h1 h2
            · linarith [Real.pi_gt_three]
            · have hcos_le : Real.cos x ≤ -(1 / 2) := by
                have h1' : 2 * Real.pi / 3 ≤ x := by linarith [Real.pi_gt_three, Real.pi_lt_four]
                have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_gt_three]) h2 h1'
                have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
                  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
                linarith
              exact twistAngle_eq_zero_of_le (by linarith)
            · rfl
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have h0lt : 0 < τ := by linarith
          have hltpi : τ < Real.pi := by linarith
          have hev : ψ_rot =ᶠ[𝓝 τ] fun x => twistAngle ((127 / 1024 : ℝ) * Real.cos x) := by
            filter_upwards [((isOpen_lt continuous_const continuous_id).inter
              (isOpen_lt continuous_id continuous_const)).mem_nhds ⟨h0lt, hltpi⟩] with x ⟨hx0, hxpi⟩
            dsimp only [ψ_rot]; rw [if_neg (not_le.mpr hx0), if_pos hxpi.le]
          exact (contDiff_twistAngle.comp (contDiff_const.mul Real.contDiff_cos)).contDiffAt.congr_of_eventuallyEq hev
    -- Check `cos (ψ_rot (2π t)) = cos (φ_ang t)` and `sin (ψ_rot (2π t)) = sin (φ_ang t)` for all `t ∈ [0, 1]`!
    have hcs_match : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.cos (ψ_rot (2 * Real.pi * t)) = Real.cos (φ_ang t) ∧
        Real.sin (ψ_rot (2 * Real.pi * t)) = Real.sin (φ_ang t) := by
      intro t ⟨ht0, ht1⟩
      have hx0 : (c t) 0 = (127 / 1024 : ℝ) * Real.cos (2 * Real.pi * t) := by
        simp [c, whitneyInnerCoreEuc4, euc2Unit]; ring
      have hx1 : (c t) 1 = 3 / 2 + (127 / 1024 : ℝ) * Real.sin (2 * Real.pi * t) := by
        simp [c, whitneyInnerCoreEuc4, euc2Unit]; ring
      by_cases h0 : t = 0
      · subst h0; simp [ψ_rot, φ_ang, hx1]
      · have ht_pos : 0 < 2 * Real.pi * t := by nlinarith [Real.pi_pos, lt_of_le_of_ne ht0 (Ne.symm h0)]
        by_cases hhalf : 2 * Real.pi * t < Real.pi
        · have hsin_pos : 0 < Real.sin (2 * Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi ht_pos hhalf
          have hgt : 3 / 2 < (c t) 1 := by rw [hx1]; linarith
          have hφ : φ_ang t = twistAngle ((127 / 1024 : ℝ) * Real.cos (2 * Real.pi * t)) := by
            dsimp only [φ_ang]; rw [if_pos hgt, hx0]
          have hψ : ψ_rot (2 * Real.pi * t) = twistAngle ((127 / 1024 : ℝ) * Real.cos (2 * Real.pi * t)) := by
            dsimp only [ψ_rot]; rw [if_neg (not_le.mpr ht_pos), if_pos hhalf.le]
          rw [hφ, hψ]; exact ⟨rfl, rfl⟩
        · push Not at hhalf
          have hsin_np : Real.sin (2 * Real.pi * t) ≤ 0 :=
            Real.sin_nonpos_of_nonneg_of_le_pi (by linarith) (by nlinarith [Real.pi_pos]) |> fun h => by
              simpa [Real.sin_sub_pi] using h
          have hng : ¬ 3 / 2 < (c t) 1 := by rw [hx1]; linarith
          have hφ : φ_ang t = 0 := if_neg hng
          rw [hφ, Real.cos_zero, Real.sin_zero]
          by_cases hpi : 2 * Real.pi * t = Real.pi
          · rw [hpi]; dsimp only [ψ_rot]; rw [if_neg (not_le.mpr Real.pi_pos), if_pos le_rfl, Real.cos_pi]
            have h0' := twistAngle_eq_zero_of_le (show (127 / 1024 : ℝ) * (-1) ≤ -1 / 64 by norm_num)
            rw [h0']; simp
          · have hgtpi : Real.pi < 2 * Real.pi * t := lt_of_le_of_ne hhalf (Ne.symm hpi)
            dsimp only [ψ_rot]; rw [if_neg (not_le.mpr ht_pos), if_neg (not_le.mpr hgtpi)]; simp
    -- Linear homotopy `H_M (λ, t) := gs5 (M_hom (λ, t))` from `rot14 (ψ_rot (2π t))` (at `λ = 0`) to `gs5 (M_τ t)` (at `λ = 1`)!
    let M_hom : ℝ × ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun p =>
      let lam := max 0 (min 1 p.1)
      let t := cl p.2
      let a := (1 - lam) + lam * s_sc t
      let b := (1 - lam) + lam * (1 / 16 : ℝ)
      let θ := ψ_rot (2 * Real.pi * t)
      Matrix.of ![
        ![(1 : ℝ), 0, 0, 0, 0],
        ![lam * M_τ t 1 0, a * Real.cos θ, 0, 0, -b * Real.sin θ],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, b, 0],
        ![lam * M_τ t 4 0, a * Real.sin θ, 0, 0, b * Real.cos θ]]
    have hMhom_c : Continuous M_hom := by
      have hlam_c : Continuous (fun p : ℝ × ℝ => max 0 (min 1 p.1)) :=
        continuous_const.max (continuous_const.min continuous_fst)
      have hcl_c : Continuous (fun p : ℝ × ℝ => cl p.2) :=
        (continuous_const.max (continuous_const.min continuous_id)).comp continuous_snd
      have hθ_c : Continuous (fun p : ℝ × ℝ => ψ_rot (2 * Real.pi * cl p.2)) :=
        hψ_cd.continuous.comp (continuous_const.mul hcl_c)
      have hsc_c : Continuous (fun p : ℝ × ℝ => s_sc (cl p.2)) := by
        -- `s_sc t = M_τ t 1 1 * cos θ + M_τ t 4 1 * sin θ`!
        have hEq : (fun p : ℝ × ℝ => s_sc (cl p.2)) =
            fun p => M_τ (cl p.2) 1 1 * Real.cos (ψ_rot (2 * Real.pi * cl p.2)) +
                     M_τ (cl p.2) 4 1 * Real.sin (ψ_rot (2 * Real.pi * cl p.2)) := by
          funext p
          have hm := hcs_match (cl p.2) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
          rw [hm.1, hm.2, hM_form (cl p.2)]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
          have hcs := Real.cos_sq_add_sin_sq (φ_ang (cl p.2))
          nlinarith
        rw [hEq]
        exact (((continuous_apply_apply 1 1).comp (hM_c.comp hcl_c)).mul (Real.continuous_cos.comp hθ_c)).add
          (((continuous_apply_apply 4 1).comp (hM_c.comp hcl_c)).mul (Real.continuous_sin.comp hθ_c))
      have ha_c : Continuous (fun p : ℝ × ℝ => (1 - max 0 (min 1 p.1)) + max 0 (min 1 p.1) * s_sc (cl p.2)) :=
        (continuous_const.sub hlam_c).add (hlam_c.mul hsc_c)
      have hb_c : Continuous (fun p : ℝ × ℝ => (1 - max 0 (min 1 p.1)) + max 0 (min 1 p.1) * (1 / 16 : ℝ)) :=
        (continuous_const.sub hlam_c).add (hlam_c.mul continuous_const)
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;>
        (simp only [M_hom, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons];
         first
         | exact continuous_const
         | exact hlam_c.mul ((continuous_apply_apply _ _).comp (hM_c.comp hcl_c))
         | exact ha_c.mul (Real.continuous_cos.comp hθ_c)
         | exact ha_c.mul (Real.continuous_sin.comp hθ_c)
         | exact hb_c.neg.mul (Real.continuous_sin.comp hθ_c)
         | exact hb_c.mul (Real.continuous_cos.comp hθ_c)
         | exact hb_c)
    have hMhom_det : ∀ p : ℝ × ℝ, 0 < (M_hom p).det := fun p => by
      dsimp only [M_hom]; rw [hdet_blk]
      have hlam0 : 0 ≤ max 0 (min 1 p.1) := le_max_left _ _
      have hlam1 : max 0 (min 1 p.1) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hs : 1 / 6 ≤ s_sc (cl p.2) := by
        dsimp only [s_sc]; split_ifs; exact (twistScale_bounds _).1; norm_num
      have ha : 0 < (1 - max 0 (min 1 p.1)) + max 0 (min 1 p.1) * s_sc (cl p.2) := by nlinarith
      have hb : 0 < (1 - max 0 (min 1 p.1)) + max 0 (min 1 p.1) * (1 / 16 : ℝ) := by nlinarith
      positivity
    have hMhom_loop : ∀ s ∈ Set.Icc (0 : ℝ) 1, M_hom (s, 1) = M_hom (s, 0) := fun s _ => by
      have hcl1 : cl 1 = 1 := by simp [cl]
      have hcl0 : cl 0 = 0 := by simp [cl]
      have hψ1 : ψ_rot (2 * Real.pi * 1) = 0 := by
        dsimp only [ψ_rot]; rw [if_neg (by linarith [Real.pi_pos]), if_neg (by linarith [Real.pi_pos])]
      have hψ0 : ψ_rot (2 * Real.pi * 0) = 2 * Real.pi := by dsimp only [ψ_rot]; simp
      have hs1 : s_sc 1 = 1 := by
        have h1 : (c 1) 1 = 3 / 2 := by simp [c, whitneyInnerCoreEuc4, euc2Unit]
        dsimp only [s_sc]; rw [if_neg (by linarith)]
      have hs0 : s_sc 0 = 1 := by
        have h0 : (c 0) 1 = 3 / 2 := by simp [c, whitneyInnerCoreEuc4, euc2Unit]
        dsimp only [s_sc]; rw [if_neg (by linarith)]
      have hM10 : M_τ 1 = M_τ 0 := by dsimp only [M_τ]; rw [hc_per]
      dsimp only [M_hom]; rw [hcl1, hcl0, hψ1, hψ0, hs1, hs0, hM10]
      simp
    have hinv_M := spinSignSO5Loop_homotopy_invariant
      (H := fun p => gs5 (M_hom p))
      (continuousOn_gs5.comp_continuous hMhom_c fun p => (hMhom_det p).ne')
      (fun s _ t _ => isSO5_gs5 (hMhom_det (s, t)))
      (fun s hs => by rw [hMhom_loop s hs])
    -- At `s = 1`: `gs5 (M_hom (1, t)) = gs5 (M_τ (cl t))`!
    have hM1 : (fun t => gs5 (M_hom (1, t))) = fun t => gs5 (M_τ (cl t)) := by
      funext t; congr 1
      have hm := hcs_match (cl t) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      dsimp only [M_hom]
      rw [show max (0 : ℝ) (min 1 1) = 1 by norm_num, hm.1, hm.2, hM_form (cl t)]
      simp
    -- At `s = 0`: `M_hom (0, t) = Q_13 * so5Rot34 (ψ_rot (2π cl t)) * Q_13ᵀ` (already `SO(5)`!)
    let Q13 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
      ![(-1 : ℝ), 0, 0, 0, 0],
      ![0, 0, 0, 1, 0],
      ![0, 0, 1, 0, 0],
      ![0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1]]
    have hQ13_so5 : IsSO5 Q13 := by
      refine ⟨?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Q13, Matrix.mul_apply, Fin.sum_univ_five]
      · rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
        simp only [Q13, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
          Fin.val_zero, pow_zero, one_mul, zero_mul, add_zero]
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one,
          pow_zero, pow_one, one_mul, zero_mul, add_zero, zero_add]
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Fin.succAbove, Fin.lt_iff_val_lt_val]
        norm_num
    have hM0_conj : ∀ t : ℝ, M_hom (0, t) = Q13 * so5Rot34 (ψ_rot (2 * Real.pi * cl t)) * Q13ᵀ := fun t => by
      dsimp only [M_hom]; rw [show max (0 : ℝ) (min 1 0) = 0 by norm_num]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q13, so5Rot34, Matrix.mul_apply, Fin.sum_univ_five]
    have hM0_gs : (fun t => gs5 (M_hom (0, t))) = fun t => Q13 * so5Rot34 (ψ_rot (2 * Real.pi * cl t)) * Q13ᵀ := by
      funext t; rw [hM0_conj t]
      exact gs5_eq_self_of_isSO5 (isSO5_mul (isSO5_mul hQ13_so5
        (by rw [← sp2ToMat5_sp2Rot34]; exact isSO5_sp2ToMat5 (isSp2_sp2Rot34 _))) (isSO5_transpose hQ13_so5))
    rw [hM1, hcl_M, hM0_gs] at hinv_M
    rw [← hinv_M]
    -- Conjugation by constant `Q13 ∈ SO(5)` preserves `spinSignSO5Loop`!
    let Rψ : ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun t => so5Rot34 (ψ_rot (2 * Real.pi * t))
    have hRψ_c : Continuous Rψ := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      have hψt : Continuous (fun t => ψ_rot (2 * Real.pi * t)) := hψ_cd.continuous.comp (continuous_const.mul continuous_id)
      fin_cases i <;> fin_cases j <;>
        (simp only [Rψ, so5Rot34, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons];
         first | exact continuous_const | exact Real.continuous_cos.comp hψt | exact Real.continuous_sin.comp hψt
           | exact (Real.continuous_sin.comp hψt).neg)
    have hRψ_so5 : ∀ t : ℝ, IsSO5 (Rψ t) := fun t => by
      dsimp only [Rψ]; rw [← sp2ToMat5_sp2Rot34]; exact isSO5_sp2ToMat5 (isSp2_sp2Rot34 _)
    have hRψ_loop : Rψ 1 = Rψ 0 := by
      have h1 : ψ_rot (2 * Real.pi * 1) = 0 := by
        dsimp only [ψ_rot]; rw [if_neg (by linarith [Real.pi_pos]), if_neg (by linarith [Real.pi_pos])]
      have h0 : ψ_rot (2 * Real.pi * 0) = 2 * Real.pi := by dsimp only [ψ_rot]; simp
      dsimp only [Rψ]; rw [h1, h0]; ext i j; fin_cases i <;> fin_cases j <;> simp [so5Rot34]
    have hconj_eq : spinSignSO5Loop (fun t => Q13 * Rψ (cl t) * Q13ᵀ) = spinSignSO5Loop Rψ := by
      have hRcl_c : Continuous (fun t => Rψ (cl t)) := hRψ_c.comp (continuous_const.max (continuous_const.min continuous_id))
      have hRcl_l : Rψ (cl 1) = Rψ (cl 0) := by simp [cl, hRψ_loop]
      have hQR_c : Continuous (fun t => Q13 * Rψ (cl t)) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hEq : (fun t => (Q13 * Rψ (cl t)) i j) = fun t => ∑ k : Fin 5, Q13 i k * Rψ (cl t) k j := by
          funext t; simp [Matrix.mul_apply]
        rw [hEq]; exact continuous_finset_sum _ fun k _ => continuous_const.mul ((continuous_apply_apply k j).comp hRcl_c)
      rw [spinSignSO5Loop_mul hQR_c (fun t _ => isSO5_mul hQ13_so5 (hRψ_so5 (cl t))) (by rw [hRcl_l])
            continuous_const (fun _ _ => isSO5_transpose hQ13_so5) rfl,
          spinSignSO5Loop_mul continuous_const (fun _ _ => hQ13_so5) rfl
            hRcl_c (fun t _ => hRψ_so5 (cl t)) hRcl_l,
          spinSignSO5Loop_const hQ13_so5, spinSignSO5Loop_const (isSO5_transpose hQ13_so5),
          hcl_loop hRψ_c (fun t _ => hRψ_so5 t) hRψ_loop]
      cases spinSignSO5Loop Rψ <;> rfl
    rw [hconj_eq]
    -- Finally compute `windingInt (fun τ => euc2Unit (ψ_rot τ)) = -1`!
    let qψ : ℝ → Euc 2 := fun τ => euc2Unit (ψ_rot τ)
    have hqψ_cd : ContDiff ℝ 1 qψ := (contDiff_euc2Unit.comp hψ_cd).of_le (by simp)
    have hqψ_u : ∀ τ, qψ τ 0 ^ 2 + qψ τ 1 ^ 2 = 1 := fun τ => by
      simp [qψ, euc2Unit, Real.cos_sq_add_sin_sq]
    have hqψ_p : qψ (2 * Real.pi) = qψ 0 := by
      have h1 : ψ_rot (2 * Real.pi) = 0 := by
        dsimp only [ψ_rot]; rw [if_neg (by linarith [Real.pi_pos]), if_neg (by linarith [Real.pi_pos])]
      have h0 : ψ_rot 0 = 2 * Real.pi := by dsimp only [ψ_rot]; simp
      dsimp only [qψ]; rw [h1, h0]; ext i; fin_cases i <;> simp [euc2Unit]
    have hiff := spinSignSO5Loop_so5Rot34_of_unitLoop hqψ_cd hqψ_u hqψ_p
    have hRψ_eq : Rψ = fun t => Matrix.of ![
        ![(1 : ℝ), 0, 0, 0, 0],
        ![0, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, qψ (2 * Real.pi * t) 0, -qψ (2 * Real.pi * t) 1],
        ![0, 0, 0, qψ (2 * Real.pi * t) 1, qψ (2 * Real.pi * t) 0]] := by
      funext t; ext i j; fin_cases i <;> fin_cases j <;> simp [Rψ, so5Rot34, qψ, euc2Unit]
    rw [hRψ_eq, Bool.eq_false_iff, hiff]
    -- Prove `windingInt qψ = -1` via FTC on `angVel qψ τ = deriv ψ_rot τ`!
    have hwind_eq : windingInt qψ = -1 := by
      have hang : ∀ τ : ℝ, angVel qψ τ = deriv ψ_rot τ := fun τ => by
        have hd_ψ : HasDerivAt ψ_rot (deriv ψ_rot τ) τ := (hψ_cd.differentiable (by simp) τ).hasDerivAt
        have hd_c : HasDerivAt (fun x => qψ x 0) (-Real.sin (ψ_rot τ) * deriv ψ_rot τ) τ := by
          simpa [qψ, euc2Unit] using hd_ψ.cos
        have hd_s : HasDerivAt (fun x => qψ x 1) (Real.cos (ψ_rot τ) * deriv ψ_rot τ) τ := by
          simpa [qψ, euc2Unit] using hd_ψ.sin
        have hd_q : HasDerivAt qψ (WithLp.toLp 2 ![-Real.sin (ψ_rot τ) * deriv ψ_rot τ, Real.cos (ψ_rot τ) * deriv ψ_rot τ]) τ := by
          have hpi : HasDerivAt (fun x => ![qψ x 0, qψ x 1]) ![-Real.sin (ψ_rot τ) * deriv ψ_rot τ, Real.cos (ψ_rot τ) * deriv ψ_rot τ] τ :=
            hasDerivAt_pi.mpr fun i => match i with | 0 => hd_c | 1 => hd_s
          simpa [qψ] using (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt τ hpi
        unfold angVel
        rw [hd_q.deriv]
        simp only [qψ, euc2Unit, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcs := Real.cos_sq_add_sin_sq (ψ_rot τ)
        nlinarith
      have hcast := windingInt_cast_eq hqψ_cd hqψ_u hqψ_p
      have hint : ∫ τ in (0 : ℝ)..(2 * Real.pi), angVel qψ τ = -2 * Real.pi := by
        simp_rw [hang]
        rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (hψ_cd.differentiable (by simp) x).hasDerivAt)
          ((hψ_cd.deriv' (m := ∞)).continuous.intervalIntegrable 0 (2 * Real.pi))]
        have h1 : ψ_rot (2 * Real.pi) = 0 := by
          dsimp only [ψ_rot]; rw [if_neg (by linarith [Real.pi_pos]), if_neg (by linarith [Real.pi_pos])]
        have h0 : ψ_rot 0 = 2 * Real.pi := by dsimp only [ψ_rot]; simp
        rw [h1, h0]; ring
      unfold windingReal at hcast
      rw [hint] at hcast
      have hreal : (windingInt qψ : ℝ) = (-1 : ℤ) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        rw [← hcast]; push_cast; field_simp [hpi]
      exact_mod_cast hreal
    rw [hwind_eq]; decide
  rw [hM_false] at hmul
  cases spinSignSO5Loop (collarFrameSO5 F φ) <;> simpa using hmul

/-- **Unconditional Upgrade to Spin-Compatible Outer Whitney Collars (`exists_spinCompatible_outerCollarSystem_4d`)**:
Given ANY `SmoothOuterCollarSystem C` on a smooth stably parallelizable 4-manifold `M`
(`IsSmoothStablyParallelizable4D M`), replaces each `C.φ k` with `C.φ k` (if its intrinsic `SO(5)`
spin parity is `true`) or `C.φ k ∘ whitneyCollarTwist` (if `false`), yielding a
`SmoothOuterCollarSystem C'` with:
1. `∀ k, IsSpinCompatibleWhitneyCollar (C'.φ k)` UNCONDITIONALLY!
2. `∀ k, C'.φ k '' whitneyModelOuterThickOpen ⊆ C.φ k '' whitneyModelOuterThickOpen`
   and `C'.φ k '' whitneyModelOuterCollar ⊆ C.φ k '' whitneyModelOuterCollar`!
3. Same `belt`, `att`, `perm`, `p`, `pairX`, `pairY`, and all control/disjointness bounds preserved! -/
theorem exists_spinCompatible_outerCollarSystem_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (hSP : IsSmoothStablyParallelizable4D M)
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY) :
    ∃ C' : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY,
      (∀ k : χ, IsSpinCompatibleWhitneyCollar (C'.φ k)) ∧
      (∀ k : χ, C'.φ k '' whitneyModelOuterThickOpen ⊆ C.φ k '' whitneyModelOuterThickOpen) ∧
      (∀ k : χ, C'.φ k '' whitneyModelOuterCollar ⊆ C.φ k '' whitneyModelOuterCollar) := by
  classical
  obtain ⟨F⟩ := hSP
  obtain ⟨htw_sm, htw_inj, htw_bij, htw_oe⟩ := whitneyCollarTwist_smooth_open_embedding
  let φ' : χ → Euc4 → M := fun k =>
    if spinSignSO5Loop (collarFrameSO5 F (C.φ k)) = true then C.φ k
    else C.φ k ∘ whitneyCollarTwist
  have hsub_th : ∀ k : χ, φ' k '' whitneyModelOuterThickOpen ⊆ C.φ k '' whitneyModelOuterThickOpen := by
    intro k; dsimp only [φ']; split_ifs
    · exact Subset.rfl
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨whitneyCollarTwist x, (whitneyCollarTwist_mapsTo_thickOpen hx).1, rfl⟩
  have hsub_col : ∀ k : χ, φ' k '' whitneyModelOuterCollar ⊆ C.φ k '' whitneyModelOuterCollar := by
    intro k; dsimp only [φ']; split_ifs
    · exact Subset.rfl
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨whitneyCollarTwist x, whitneyCollarTwist_mapsTo_collar hx, rfl⟩
  have hφ'_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ' k) whitneyModelOuterThickOpen := by
    intro k; dsimp only [φ']; split_ifs
    · exact C.φ_sm k
    · exact (C.φ_sm k).comp htw_sm.contMDiffOn fun _ hx => (whitneyCollarTwist_mapsTo_thickOpen hx).1
  have hφ'_open : ∀ k, Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ' k x.1) := by
    intro k; dsimp only [φ']; split_ifs
    · exact C.φ_open k
    · let g : whitneyModelOuterThickOpen → whitneyModelOuterThickOpen :=
        fun x => ⟨whitneyCollarTwist x.1, (whitneyCollarTwist_mapsTo_thickOpen x.2).1⟩
      have hg_oe : Topology.IsOpenEmbedding g := by
        refine ⟨htw_oe.isEmbedding.codRestrict whitneyModelOuterThickOpen _, ?_⟩
        have hsub : Subtype.val '' Set.range g = Set.range (fun x : whitneyModelOuterThickOpen => whitneyCollarTwist x.1) := by
          ext y; constructor
          · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
          · rintro ⟨x, rfl⟩; exact ⟨g x, ⟨x, rfl⟩, rfl⟩
        exact isOpen_whitneyModelOuterThickOpen.isOpenEmbedding_subtypeVal.isEmbedding.isOpen_iff.mpr
          ⟨Subtype.val '' Set.range g, hsub ▸ htw_oe.isOpen_range,
            by ext x; simp only [mem_preimage, mem_image, Subtype.val_inj, exists_eq_right]⟩
      exact (C.φ_open k).comp hg_oe
  have hφ'_bij : ∀ k, ∀ x ∈ whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (φ' k x) ∘ φ' k) x) := by
    intro k x hx; dsimp only [φ']; split_ifs
    · exact C.φ_bij k x hx
    · have htwx := (whitneyCollarTwist_mapsTo_thickOpen hx).1
      let e := chartAt Euc4 (C.φ k (whitneyCollarTwist x))
      have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
      have hsrc : C.φ k (whitneyCollarTwist x) ∈ e.source := mem_chart_source Euc4 _
      have h1 : DifferentiableAt ℝ whitneyCollarTwist x :=
        (htw_sm.contDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hx)).differentiableAt (by simp)
      have h2 : DifferentiableAt ℝ (e ∘ C.φ k) (whitneyCollarTwist x) :=
        (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he hsrc).comp _
          ((C.φ_sm k).contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds htwx)))).differentiableAt (by simp)
      have hch := (h2.hasFDerivAt.comp x h1.hasFDerivAt).fderiv
      change Function.Bijective (fderiv ℝ ((e ∘ C.φ k) ∘ whitneyCollarTwist) x)
      rw [← hch]
      exact (C.φ_bij k (whitneyCollarTwist x) htwx).comp (htw_bij x hx)
  let C' : SmoothOuterCollarSystem r δ_det ι₁ ι₂ χ belt att perm p pairX pairY :=
    { φ := φ'
      φ_sm := hφ'_sm
      φ_open := hφ'_open
      φ_bij := hφ'_bij
      φ_pw := fun k₁ k₂ hne => (C.φ_pw hne).mono (hsub_th k₁) (hsub_th k₂)
      φ_lf := C.φ_lf.subset hsub_th
      φ_small := fun k => (C.φ_small k).mono (hsub_th k)
      φ_disj_p := fun k => (C.φ_disj_p k).mono_left (hsub_col k)
      φ_A_thick := fun k => by
        dsimp only [φ']; split_ifs
        · exact C.φ_A_thick k
        · ext m; constructor
          · rintro ⟨hmA, x, hx, rfl⟩
            have htwx := (whitneyCollarTwist_mapsTo_thickOpen hx).1
            have hmem : C.φ k (whitneyCollarTwist x) ∈ Set.range (att (pairY k)).core ∩ (C.φ k '' whitneyModelOuterThickOpen) :=
              ⟨hmA, whitneyCollarTwist x, htwx, rfl⟩
            rw [C.φ_A_thick k] at hmem
            rcases hmem with ⟨z, ⟨hz_th, hzA⟩, hzEq⟩
            have hz_eq : z = whitneyCollarTwist x :=
              congrArg Subtype.val ((C.φ_open k).inj (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
                C.φ k (⟨whitneyCollarTwist x, htwx⟩ : whitneyModelOuterThickOpen).1 from hzEq))
            rw [hz_eq] at hzA
            exact ⟨x, ⟨hx, (whitneyCollarTwist_sheets hx).1.mp hzA⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
            have htwx := (whitneyCollarTwist_mapsTo_thickOpen hx).1
            have htwA := (whitneyCollarTwist_sheets hx).1.mpr hxA
            have hmem : C.φ k (whitneyCollarTwist x) ∈ C.φ k '' {y ∈ whitneyModelOuterThickOpen | y 1 = 2 - 2 * y 0 ^ 2 ∧ y 3 = 0} :=
              ⟨whitneyCollarTwist x, ⟨htwx, htwA⟩, rfl⟩
            rw [← C.φ_A_thick k] at hmem
            exact ⟨hmem.1, x, hx, rfl⟩
      φ_B_thick := fun k => by
        dsimp only [φ']; split_ifs
        · exact C.φ_B_thick k
        · ext m; constructor
          · rintro ⟨hmB, x, hx, rfl⟩
            have htwx := (whitneyCollarTwist_mapsTo_thickOpen hx).1
            have hmem : C.φ k (whitneyCollarTwist x) ∈ Set.range (belt (pairX k)).core ∩ (C.φ k '' whitneyModelOuterThickOpen) :=
              ⟨hmB, whitneyCollarTwist x, htwx, rfl⟩
            rw [C.φ_B_thick k] at hmem
            rcases hmem with ⟨z, ⟨hz_th, hzB⟩, hzEq⟩
            have hz_eq : z = whitneyCollarTwist x :=
              congrArg Subtype.val ((C.φ_open k).inj (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
                C.φ k (⟨whitneyCollarTwist x, htwx⟩ : whitneyModelOuterThickOpen).1 from hzEq))
            rw [hz_eq] at hzB
            exact ⟨x, ⟨hx, (whitneyCollarTwist_sheets hx).2.1.mp hzB⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hxB⟩, rfl⟩
            have htwx := (whitneyCollarTwist_mapsTo_thickOpen hx).1
            have htwB := (whitneyCollarTwist_sheets hx).2.1.mpr hxB
            have hmem : C.φ k (whitneyCollarTwist x) ∈ C.φ k '' {y ∈ whitneyModelOuterThickOpen | y 1 = 1 ∧ y 2 = 0} :=
              ⟨whitneyCollarTwist x, ⟨htwx, htwB⟩, rfl⟩
            rw [← C.φ_B_thick k] at hmem
            exact ⟨hmem.1, x, hx, rfl⟩
      φ_otherA_thick := fun k y hy => (C.φ_otherA_thick k y hy).mono_right (hsub_th k)
      φ_otherB_thick := fun k x hx => (C.φ_otherB_thick k x hx).mono_right (hsub_th k)
      excess_cover := fun x y m hm hnot => by
        obtain ⟨k, hkx, hky, z, hz_col, rfl⟩ := C.excess_cover x y m hm hnot
        refine ⟨k, hkx, hky, z, hz_col, ?_⟩
        -- Since `C.φ k z ∈ A ∩ B`, `z ∈ Sheet A ∩ Sheet B`, so `z 1 = 1, z 2 = 0, z 3 = 0`, hence `whitneyCollarTwist z = z`!
        have hz_th := whitneyModelOuterCollar_subset_outerThickOpen' hz_col
        have hA : C.φ k z ∈ C.φ k '' {w ∈ whitneyModelOuterThickOpen | w 1 = 2 - 2 * w 0 ^ 2 ∧ w 3 = 0} := by
          rw [← C.φ_A_thick k]; exact ⟨hkx ▸ hky ▸ hm.1, z, hz_th, rfl⟩
        have hB : C.φ k z ∈ C.φ k '' {w ∈ whitneyModelOuterThickOpen | w 1 = 1 ∧ w 2 = 0} := by
          rw [← C.φ_B_thick k]; exact ⟨hkx ▸ hm.2, z, hz_th, rfl⟩
        rcases hA with ⟨zA, ⟨hzA_th, _, hzA3⟩, hzA_eq⟩
        rcases hB with ⟨zB, ⟨hzB_th, hzB1, hzB2⟩, hzB_eq⟩
        have hzA_z : zA = z := congrArg Subtype.val ((C.φ_open k).inj (show C.φ k (⟨zA, hzA_th⟩ : whitneyModelOuterThickOpen).1 =
          C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 from hzA_eq))
        have hzB_z : zB = z := congrArg Subtype.val ((C.φ_open k).inj (show C.φ k (⟨zB, hzB_th⟩ : whitneyModelOuterThickOpen).1 =
          C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 from hzB_eq))
        have hfix : whitneyCollarTwist z = z :=
          (whitneyCollarTwist_sheets hz_th).2.2 (hzB_z ▸ hzB1) (hzB_z ▸ hzB2) (hzA_z ▸ hzA3)
        dsimp only [φ']; split_ifs
        · rfl
        · simp [hfix] }
  refine ⟨C', fun k => ?_, hsub_th, hsub_col⟩
  refine isSpinCompatibleWhitneyCollar_of_spinSign_true F (hφ'_sm k) (hφ'_bij k) ?_
  dsimp only [C', φ']
  split_ifs with hs
  · exact hs
  · rw [spinSignSO5Loop_collarFrameSO5_twist F (C.φ_sm k) (C.φ_bij k)]
    cases h : spinSignSO5Loop (collarFrameSO5 F (C.φ k))
    · rfl
    · exact absurd h hs

end WhitneyCollarTwist4D

end Poincare4DModern.Outer

