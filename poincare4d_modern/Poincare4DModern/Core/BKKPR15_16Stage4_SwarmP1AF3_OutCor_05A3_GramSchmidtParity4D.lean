import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A2_Spin4LiftParity4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05A3`: 4D Gram-Schmidt Retraction & `GL(4, ℝ)` Spin-Parity
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A3_GramSchmidtParity4D`)

Builds on `OutCor_05A2_Spin4LiftParity4D`:
1. Explicit 4D Gram-Schmidt retraction `outCorGramSchmidt4 : GL⁺(4, ℝ) → SO(4)` together with its
   linear `QR`-to-`Q` homotopy `outCorQRHomotopy`.
2. Determinant-sign-invariant spin-parity `OutCorGL4LoopEven` on ALL continuous `GL(4, ℝ)` loops,
   with free-homotopy invariance (`outCorGL4LoopEven_homotopy`), full multiplicative product rule
   across all determinant signs (`outCorGL4LoopEven_mul`), and disk extension spin-evenness
   (`outCorGL4LoopEven_of_disk`).
3. Proof that every degree-1 normal-plane rotation `t ↦ diag(I₂, R(s(t)))` (`s(0) = 0, s(1) = 2π`)
   is spin-odd (`outCor_spin4_diagNormalRot_not_even`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Classical BigOperators

/-- Explicit 4D Gram-Schmidt orthonormalization on `Matrix (Fin 4) (Fin 4) ℝ`. -/
def outCorGramSchmidt4 (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c0 := outCorMatCol A 0
  let u0 := ‖c0‖⁻¹ • c0
  let c1 := outCorMatCol A 1
  let v1 := c1 - inner ℝ c1 u0 • u0
  let u1 := ‖v1‖⁻¹ • v1
  let c2 := outCorMatCol A 2
  let v2 := c2 - inner ℝ c2 u0 • u0 - inner ℝ c2 u1 • u1
  let u2 := ‖v2‖⁻¹ • v2
  let c3 := outCorMatCol A 3
  let v3 := c3 - inner ℝ c3 u0 • u0 - inner ℝ c3 u1 • u1 - inner ℝ c3 u2 • u2
  let u3 := ‖v3‖⁻¹ • v3
  fun i j => match j with | 0 => u0 i | 1 => u1 i | 2 => u2 i | 3 => u3 i

/-- Explicit upper-triangular `R` factor in `A = outCorGramSchmidt4 A * R` (`det > 0`). -/
def outCorGramSchmidtR (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c0 := outCorMatCol A 0
  let u0 := ‖c0‖⁻¹ • c0
  let c1 := outCorMatCol A 1
  let v1 := c1 - inner ℝ c1 u0 • u0
  let u1 := ‖v1‖⁻¹ • v1
  let c2 := outCorMatCol A 2
  let v2 := c2 - inner ℝ c2 u0 • u0 - inner ℝ c2 u1 • u1
  let u2 := ‖v2‖⁻¹ • v2
  let c3 := outCorMatCol A 3
  let v3 := c3 - inner ℝ c3 u0 • u0 - inner ℝ c3 u1 • u1 - inner ℝ c3 u2 • u2
  ![![‖c0‖, inner ℝ c1 u0, inner ℝ c2 u0, inner ℝ c3 u0],
    ![0,    ‖v1‖,          inner ℝ c2 u1, inner ℝ c3 u1],
    ![0,    0,             ‖v2‖,          inner ℝ c3 u2],
    ![0,    0,             0,             ‖v3‖]]

private lemma outCor_det_upperTri4 {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h21 : M 2 1 = 0) (h31 : M 3 1 = 0) (h32 : M 3 2 = 0) :
    M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 := by
  rw [outCor_det_fin4, h10, h20, h30, h21, h31, h32]; ring

private lemma outCorGramSchmidt4_aux {A : Matrix (Fin 4) (Fin 4) ℝ} (hdet : 0 < A.det) :
    let c0 := outCorMatCol A 0
    let u0 := ‖c0‖⁻¹ • c0
    let c1 := outCorMatCol A 1
    let v1 := c1 - inner ℝ c1 u0 • u0
    let u1 := ‖v1‖⁻¹ • v1
    let c2 := outCorMatCol A 2
    let v2 := c2 - inner ℝ c2 u0 • u0 - inner ℝ c2 u1 • u1
    let u2 := ‖v2‖⁻¹ • v2
    let c3 := outCorMatCol A 3
    let v3 := c3 - inner ℝ c3 u0 • u0 - inner ℝ c3 u1 • u1 - inner ℝ c3 u2 • u2
    0 < ‖c0‖ ∧ 0 < ‖v1‖ ∧ 0 < ‖v2‖ ∧ 0 < ‖v3‖ ∧
      OutCorIsSO4 (outCorGramSchmidt4 A) ∧ A = outCorGramSchmidt4 A * outCorGramSchmidtR A := by
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  have hker (w : Fin 4 → ℝ) (hw : A.mulVec w = 0) : w = 0 := by
    have := congrArg (fun v => (↑hunit.unit⁻¹ : Matrix (Fin 4) (Fin 4) ℝ).mulVec v) hw
    rw [Matrix.mulVec_mulVec, hunit.val_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hcomb (a0 a1 a2 a3 : ℝ)
      (h : a0 • outCorMatCol A 0 + a1 • outCorMatCol A 1 + a2 • outCorMatCol A 2 + a3 • outCorMatCol A 3 = 0) :
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    have hmv : A.mulVec ![a0, a1, a2, a3] = 0 := by
      ext i; have hi := congrArg (fun v : Euc4 => v i) h
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, outCorMatCol, mul_comm] using hi
    have hz := hker _ hmv
    exact ⟨congrFun hz 0, congrFun hz 1, congrFun hz 2, congrFun hz 3⟩
  let c0 := outCorMatCol A 0
  have hc0 : 0 < ‖c0‖ := norm_pos_iff.mpr fun h => by
    have := (hcomb 1 0 0 0 (by simp [c0, h])).1; norm_num at this
  let u0 := ‖c0‖⁻¹ • c0
  have hu0 : ‖u0‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc0.le), inv_mul_cancel₀ hc0.ne']
  let c1 := outCorMatCol A 1
  let v1 := c1 - inner ℝ c1 u0 • u0
  have hv1 : 0 < ‖v1‖ := norm_pos_iff.mpr fun h => by
    have hlin : (-(inner ℝ c1 u0 * ‖c0‖⁻¹)) • c0 + (1 : ℝ) • c1 + (0 : ℝ) • outCorMatCol A 2 +
        (0 : ℝ) • outCorMatCol A 3 = 0 := by
      have : v1 = 0 := h; dsimp only [v1, u0] at this; rw [smul_smul] at this
      rw [zero_smul, zero_smul, add_zero, add_zero, one_smul, neg_smul, add_comm, ← sub_eq_add_neg]; exact this
    have := (hcomb _ 1 0 0 hlin).2.1; norm_num at this
  let u1 := ‖v1‖⁻¹ • v1
  have hu1 : ‖u1‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv1.le), inv_mul_cancel₀ hv1.ne']
  have h10 : inner ℝ u1 u0 = 0 := by
    dsimp only [u1, v1]; rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu0]; simp
  let c2 := outCorMatCol A 2
  let v2 := c2 - inner ℝ c2 u0 • u0 - inner ℝ c2 u1 • u1
  have hv2 : 0 < ‖v2‖ := norm_pos_iff.mpr fun h => by
    let α1 := inner ℝ c2 u1 * ‖v1‖⁻¹
    let α0 := inner ℝ c2 u0 * ‖c0‖⁻¹ - α1 * (inner ℝ c1 u0 * ‖c0‖⁻¹)
    have hlin : (-α0) • c0 + (-α1) • c1 + (1 : ℝ) • c2 + (0 : ℝ) • outCorMatCol A 3 = 0 := by
      have h0 : v2 = 0 := h; dsimp only [v2, u1, v1, u0] at h0
      ext i; have hi := congrArg (fun v : Euc4 => v i) h0
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, α0, α1] at hi ⊢; linarith
    have := (hcomb _ _ 1 0 hlin).2.2.1; norm_num at this
  let u2 := ‖v2‖⁻¹ • v2
  have hu2 : ‖u2‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv2.le), inv_mul_cancel₀ hv2.ne']
  have h01 : inner ℝ u0 u1 = 0 := by rw [real_inner_comm, h10]
  have h20 : inner ℝ u2 u0 = 0 := by
    dsimp only [u2, v2]
    simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu0, h10]; ring
  have h02 : inner ℝ u0 u2 = 0 := by rw [real_inner_comm, h20]
  have h21 : inner ℝ u2 u1 = 0 := by
    dsimp only [u2, v2]
    simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu1, h01]; ring
  have h12 : inner ℝ u1 u2 = 0 := by rw [real_inner_comm, h21]
  let c3 := outCorMatCol A 3
  let v3 := c3 - inner ℝ c3 u0 • u0 - inner ℝ c3 u1 • u1 - inner ℝ c3 u2 • u2
  have hv3 : 0 < ‖v3‖ := norm_pos_iff.mpr fun h => by
    let β2 := inner ℝ c3 u2 * ‖v2‖⁻¹
    let β1 := (inner ℝ c3 u1 - β2 * inner ℝ c2 u1) * ‖v1‖⁻¹
    let β0 := (inner ℝ c3 u0 - β2 * inner ℝ c2 u0 - β1 * inner ℝ c1 u0) * ‖c0‖⁻¹
    have hlin : (-β0) • c0 + (-β1) • c1 + (-β2) • c2 + (1 : ℝ) • c3 = 0 := by
      have h0 : v3 = 0 := h; dsimp only [v3, u2, v2, u1, v1, u0] at h0
      ext i; have hi := congrArg (fun v : Euc4 => v i) h0
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, β0, β1, β2] at hi ⊢; linarith
    have := (hcomb _ _ _ 1 hlin).2.2.2; norm_num at this
  let u3 := ‖v3‖⁻¹ • v3
  have hu3 : ‖u3‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv3.le), inv_mul_cancel₀ hv3.ne']
  have h30 : inner ℝ u3 u0 = 0 := by
    dsimp only [u3, v3]
    simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu0, h10, h20]; ring
  have h03 : inner ℝ u0 u3 = 0 := by rw [real_inner_comm, h30]
  have h31 : inner ℝ u3 u1 = 0 := by
    dsimp only [u3, v3]
    simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu1, h01, h21]; ring
  have h13 : inner ℝ u1 u3 = 0 := by rw [real_inner_comm, h31]
  have h32 : inner ℝ u3 u2 = 0 := by
    dsimp only [u3, v3]
    simp only [inner_smul_left, inner_sub_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu2, h02, h12]; ring
  have h23 : inner ℝ u2 u3 = 0 := by rw [real_inner_comm, h32]
  have hQ0 (i : Fin 4) : outCorGramSchmidt4 A i 0 = u0 i := rfl
  have hQ1 (i : Fin 4) : outCorGramSchmidt4 A i 1 = u1 i := rfl
  have hQ2 (i : Fin 4) : outCorGramSchmidt4 A i 2 = u2 i := rfl
  have hQ3 (i : Fin 4) : outCorGramSchmidt4 A i 3 = u3 i := rfl
  let col : Fin 4 → Euc4 := ![u0, u1, u2, u3]
  have hQcol (j i : Fin 4) : outCorGramSchmidt4 A i j = col j i := by fin_cases j <;> rfl
  have hQtQ : (outCorGramSchmidt4 A).transpose * outCorGramSchmidt4 A = 1 := by
    ext j k
    have hdot (x y : Euc4) : ∑ i : Fin 4, x i * y i = inner ℝ x y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]; simp [mul_comm]
    rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply, hQcol, hdot]
    fin_cases j <;> fin_cases k <;>
      simp [col, hu0, hu1, hu2, hu3, h10, h01, h20, h02, h21, h12, h30, h03, h31, h13, h32, h23]
  have hQR : A = outCorGramSchmidt4 A * outCorGramSchmidtR A := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four, hQ0, hQ1, hQ2, hQ3]
    fin_cases j
    · change c0 i = _; simp only [outCorGramSchmidtR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change c0 i = (‖c0‖⁻¹ * c0 i) * ‖c0‖ + _ * 0 + _ * 0 + _ * 0
      field_simp [hc0.ne']; ring
    · change c1 i = _; simp only [outCorGramSchmidtR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change c1 i = u0 i * inner ℝ c1 u0 + (‖v1‖⁻¹ * (c1 i - inner ℝ c1 u0 * u0 i)) * ‖v1‖ + _ * 0 + _ * 0
      field_simp [hv1.ne']; ring
    · change c2 i = _; simp only [outCorGramSchmidtR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change c2 i = u0 i * inner ℝ c2 u0 + u1 i * inner ℝ c2 u1 +
        (‖v2‖⁻¹ * (c2 i - inner ℝ c2 u0 * u0 i - inner ℝ c2 u1 * u1 i)) * ‖v2‖ + _ * 0
      field_simp [hv2.ne']; ring
    · change c3 i = _; simp only [outCorGramSchmidtR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change c3 i = u0 i * inner ℝ c3 u0 + u1 i * inner ℝ c3 u1 + u2 i * inner ℝ c3 u2 +
        (‖v3‖⁻¹ * (c3 i - inner ℝ c3 u0 * u0 i - inner ℝ c3 u1 * u1 i - inner ℝ c3 u2 * u2 i)) * ‖v3‖
      field_simp [hv3.ne']; ring
  have hRdet : (outCorGramSchmidtR A).det = ‖c0‖ * ‖v1‖ * ‖v2‖ * ‖v3‖ :=
    outCor_det_upperTri4 rfl rfl rfl rfl rfl rfl
  have hRpos : 0 < (outCorGramSchmidtR A).det := by rw [hRdet]; positivity
  have hQsq : (outCorGramSchmidt4 A).det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQtQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; nlinarith
  have hAdet : A.det = (outCorGramSchmidt4 A).det * (outCorGramSchmidtR A).det := by rw [← Matrix.det_mul, ← hQR]
  refine ⟨hc0, hv1, hv2, hv3, ⟨hQtQ, ?_⟩, hQR⟩
  rcases sq_eq_one_iff.mp hQsq with h1 | hm1
  · exact h1
  · exfalso; rw [hm1] at hAdet; nlinarith

lemma outCorGramSchmidt4_isSO4 {A : Matrix (Fin 4) (Fin 4) ℝ} (hdet : 0 < A.det) :
    OutCorIsSO4 (outCorGramSchmidt4 A) :=
  (outCorGramSchmidt4_aux hdet).2.2.2.2.1

lemma outCorGramSchmidt4_continuous_comp {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 4) (Fin 4) ℝ} (hf : Continuous f) (hdet : ∀ x, 0 < (f x).det) :
    Continuous (fun x => outCorGramSchmidt4 (f x)) := by
  have hc (j : Fin 4) : Continuous (fun x => outCorMatCol (f x) j) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => (continuous_apply j).comp ((continuous_apply i).comp hf))
  have hpos (x : X) := outCorGramSchmidt4_aux (hdet x)
  have hu0 := ((hc 0).norm.inv₀ fun x => (hpos x).1.ne').smul (hc 0)
  have hv1 := (hc 1).sub ((Continuous.inner (𝕜 := ℝ) (hc 1) hu0).smul hu0)
  have hu1 := (hv1.norm.inv₀ fun x => (hpos x).2.1.ne').smul hv1
  have hv2 := ((hc 2).sub ((Continuous.inner (𝕜 := ℝ) (hc 2) hu0).smul hu0)).sub
    ((Continuous.inner (𝕜 := ℝ) (hc 2) hu1).smul hu1)
  have hu2 := (hv2.norm.inv₀ fun x => (hpos x).2.2.1.ne').smul hv2
  have hv3 := (((hc 3).sub ((Continuous.inner (𝕜 := ℝ) (hc 3) hu0).smul hu0)).sub
    ((Continuous.inner (𝕜 := ℝ) (hc 3) hu1).smul hu1)).sub
    ((Continuous.inner (𝕜 := ℝ) (hc 3) hu2).smul hu2)
  have hu3 := (hv3.norm.inv₀ fun x => (hpos x).2.2.2.1.ne').smul hv3
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases j
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu0
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu1
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu2
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu3

lemma outCorGramSchmidt4_mul_SO4 {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : OutCorIsSO4 A) (_hB : 0 < B.det) :
    outCorGramSchmidt4 (A * B) = A * outCorGramSchmidt4 B := by
  let mulA (x : Euc4) : Euc4 := WithLp.toLp 2 (A.mulVec x.ofLp)
  have hcol (M : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
      outCorMatCol (A * M) j = mulA (outCorMatCol M j) := by
    ext i; simp [mulA, outCorMatCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hlin (x y : Euc4) (c : ℝ) : mulA (x - c • y) = mulA x - c • mulA y := by
    ext i; simp [mulA, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hsmul (x : Euc4) (c : ℝ) : mulA (c • x) = c • mulA x := by
    ext i; simp [mulA, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hinner (x y : Euc4) : inner ℝ (mulA x) (mulA y) = inner ℝ x y := by
    have hdot (u v : Euc4) : inner ℝ u v = ∑ i : Fin 4, u i * v i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]; simp [mul_comm]
    rw [hdot, hdot]; simp only [mulA, Matrix.mulVec, dotProduct]
    calc ∑ i : Fin 4, (∑ j : Fin 4, A i j * x j) * (∑ k : Fin 4, A i k * y k)
        = ∑ j : Fin 4, ∑ k : Fin 4, (∑ i : Fin 4, A i j * A i k) * (x j * y k) := by
          simp only [Fin.sum_univ_four]; ring
      _ = ∑ j : Fin 4, ∑ k : Fin 4, (if j = k then (1 : ℝ) else 0) * (x j * y k) := by
          congr 1; ext j; congr 1; ext k; rw [outCorIsSO4_col_inner hA j k]
      _ = ∑ i : Fin 4, x i * y i := by simp
  have hnorm (x : Euc4) : ‖mulA x‖ = ‖x‖ := by
    have hsq : ‖mulA x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
    nlinarith [norm_nonneg (mulA x), norm_nonneg x]
  let c0 := outCorMatCol B 0; let u0 := ‖c0‖⁻¹ • c0
  let c1 := outCorMatCol B 1; let v1 := c1 - inner ℝ c1 u0 • u0; let u1 := ‖v1‖⁻¹ • v1
  let c2 := outCorMatCol B 2; let v2 := c2 - inner ℝ c2 u0 • u0 - inner ℝ c2 u1 • u1; let u2 := ‖v2‖⁻¹ • v2
  let c3 := outCorMatCol B 3; let v3 := c3 - inner ℝ c3 u0 • u0 - inner ℝ c3 u1 • u1 - inner ℝ c3 u2 • u2; let u3 := ‖v3‖⁻¹ • v3
  let d0 := outCorMatCol (A * B) 0; let w0 := ‖d0‖⁻¹ • d0
  let d1 := outCorMatCol (A * B) 1; let y1 := d1 - inner ℝ d1 w0 • w0; let w1 := ‖y1‖⁻¹ • y1
  let d2 := outCorMatCol (A * B) 2; let y2 := d2 - inner ℝ d2 w0 • w0 - inner ℝ d2 w1 • w1; let w2 := ‖y2‖⁻¹ • y2
  let d3 := outCorMatCol (A * B) 3; let y3 := d3 - inner ℝ d3 w0 • w0 - inner ℝ d3 w1 • w1 - inner ℝ d3 w2 • w2; let w3 := ‖y3‖⁻¹ • y3
  have hw0 : w0 = mulA u0 := by dsimp only [w0, d0, u0]; rw [hcol B 0, hnorm, hsmul]
  have hy1 : y1 = mulA v1 := by dsimp only [y1, d1, v1]; rw [hw0, hcol B 1, hinner, ← hlin]
  have hw1 : w1 = mulA u1 := by dsimp only [w1, u1]; rw [hy1, hnorm, hsmul]
  have hy2 : y2 = mulA v2 := by dsimp only [y2, d2, v2]; rw [hw0, hw1, hcol B 2, hinner, hinner, ← hlin, ← hlin]
  have hw2 : w2 = mulA u2 := by dsimp only [w2, u2]; rw [hy2, hnorm, hsmul]
  have hy3 : y3 = mulA v3 := by
    dsimp only [y3, d3, v3]; rw [hw0, hw1, hw2, hcol B 3, hinner, hinner, hinner, ← hlin, ← hlin, ← hlin]
  have hw3 : w3 = mulA u3 := by dsimp only [w3, u3]; rw [hy3, hnorm, hsmul]
  ext i j
  change (outCorMatCol (outCorGramSchmidt4 (A * B)) j) i = (outCorMatCol (A * outCorGramSchmidt4 B) j) i
  rw [hcol]
  fin_cases j
  · exact congrArg (fun v : Euc4 => v i) hw0
  · exact congrArg (fun v : Euc4 => v i) hw1
  · exact congrArg (fun v : Euc4 => v i) hw2
  · exact congrArg (fun v : Euc4 => v i) hw3

lemma outCorGramSchmidt4_eq_self {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : OutCorIsSO4 A) :
    outCorGramSchmidt4 A = A := by
  have h1 : outCorGramSchmidt4 (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
    have he (j : Fin 4) : outCorMatCol (1 : Matrix (Fin 4) (Fin 4) ℝ) j = outCorE4 j := by
      ext i; simp [outCorMatCol, outCorE4, Matrix.one_apply]
    have hin (j k : Fin 4) : inner ℝ (outCorE4 j) (outCorE4 k) = if j = k then 1 else 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      fin_cases j <;> fin_cases k <;> simp [outCorE4]
    ext i j
    fin_cases j <;>
      (simp only [outCorGramSchmidt4, he, outCorE4_norm, hin, inv_one, one_smul, zero_smul, sub_zero,
        ↓reduceIte, Fin.reduceEq]; simp [outCorE4, Matrix.one_apply])
  have := outCorGramSchmidt4_mul_SO4 hA (by rw [Matrix.det_one]; exact one_pos)
  rw [Matrix.mul_one, h1, Matrix.mul_one] at this
  exact this

/-- Linear homotopy `(1 - s) • A + s • Q` inside `GL⁺(4, ℝ)` from `A` to `outCorGramSchmidt4 A`. -/
lemma outCorQRHomotopy_det_pos {A : Matrix (Fin 4) (Fin 4) ℝ} (hdet : 0 < A.det) (s : unitInterval) :
    0 < ((1 - (s : ℝ)) • A + (s : ℝ) • outCorGramSchmidt4 A).det := by
  have haux := outCorGramSchmidt4_aux hdet
  have hfac : (1 - (s : ℝ)) • A + (s : ℝ) • outCorGramSchmidt4 A =
      outCorGramSchmidt4 A * ((1 - (s : ℝ)) • outCorGramSchmidtR A + (s : ℝ) • 1) := by
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, ← haux.2.2.2.2.2]
  have hz {i j : Fin 4} (hR : outCorGramSchmidtR A i j = 0) (hne : i ≠ j) :
      ((1 - (s : ℝ)) • outCorGramSchmidtR A + (s : ℝ) • 1) i j = 0 := by
    simp [hR, hne]
  rw [hfac, Matrix.det_mul, haux.2.2.2.2.1.2, one_mul,
    outCor_det_upperTri4 (hz rfl (by decide)) (hz rfl (by decide)) (hz rfl (by decide))
      (hz rfl (by decide)) (hz rfl (by decide)) (hz rfl (by decide))]
  have hpos (d : ℝ) (hd : 0 < d) : 0 < (1 - (s : ℝ)) * d + (s : ℝ) := by
    by_cases h0 : (s : ℝ) = 0
    · rw [h0]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [s.2.2]) hd.le) (lt_of_le_of_ne s.2.1 (Ne.symm h0))
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
  exact mul_pos (mul_pos (mul_pos (hpos _ haux.1) (hpos _ haux.2.1)) (hpos _ haux.2.2.1)) (hpos _ haux.2.2.2.1)

/-! ## `GL(4, ℝ)` Spin-Parity Across Both Determinant Signs -/

/-- Orthogonal reflection `diag(-1, 1, 1, 1)` (`det = -1`, `R₀² = 1`). -/
def outCorRefl0 : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

lemma outCorRefl0_mul_self : outCorRefl0 * outCorRefl0 = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [outCorRefl0]

lemma outCorRefl0_det : outCorRefl0.det = -1 := by
  rw [outCor_det_fin4]; simp [outCorRefl0]

lemma outCorRefl0_conj_spin4 (p : OutCorSpin4) :
    outCorRefl0 * outCorSpin4Mat p * outCorRefl0 = outCorSpin4Mat (p.2, p.1) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    (simp [outCorRefl0, outCorSpin4Mat, outCorQuatMul, outCorQuatConj, outCorE4]; ring)

lemma outCorSpinLoopEven_conj_refl0 {γ : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
    (hγ : Continuous γ) (hSO : ∀ t, OutCorIsSO4 (γ t)) :
    OutCorSpinLoopEven (fun t => outCorRefl0 * γ t * outCorRefl0) ↔ OutCorSpinLoopEven γ := by
  obtain ⟨p₀, hp₀⟩ := outCorSpin4Mat_surj_SO4 (hSO 0)
  obtain ⟨α, hαc, _, hαp⟩ := outCorSpin4_pathLift_exists hγ hSO p₀ hp₀
  let β (t : unitInterval) : OutCorSpin4 := ((α t).2, (α t).1)
  have hβc : Continuous β := (continuous_snd.comp hαc).prodMk (continuous_fst.comp hαc)
  have hβp (t : unitInterval) : outCorSpin4Mat (β t) = outCorRefl0 * γ t * outCorRefl0 := by
    rw [← outCorRefl0_conj_spin4, hαp t]
  rw [outCorSpinLoopEven_iff_any_lift hβc hβp, outCorSpinLoopEven_iff_any_lift hαc hαp]
  exact ⟨fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
    fun h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩

/-- Align a nowhere-singular `GL(4, ℝ)` path into `GL⁺(4, ℝ)` using `outCorRefl0` if `det(A 0) ≤ 0`. -/
def outCorAlignDet (A : unitInterval → Matrix (Fin 4) (Fin 4) ℝ) (t : unitInterval) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  if 0 < (A 0).det then A t else A t * outCorRefl0

lemma outCor_det_const_sign {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {f : X → Matrix (Fin 4) (Fin 4) ℝ} (hf : Continuous f) (hdet : ∀ x, (f x).det ≠ 0) (x₀ x : X) :
    0 < (f x₀).det ↔ 0 < (f x).det := by
  have hd : Continuous (fun y => (f y).det) := by
    have heq : (fun y => (f y).det) = fun y => Matrix.det (f y) := rfl
    exact Continuous.matrix_det hf
  let S : Set X := {y | 0 < (f y).det}
  have hS_op : IsOpen S := isOpen_lt continuous_const hd
  have hSc_op : IsOpen Sᶜ := by
    have : Sᶜ = {y | (f y).det < 0} := by
      ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h (hdet y), le_of_lt⟩
    rw [this]; exact isOpen_lt hd continuous_const
  change x₀ ∈ S ↔ x ∈ S
  rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hSc_op, hS_op⟩ with h0 | h0 <;> rw [h0] <;> simp

lemma outCorAlignDet_det_pos {A : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Continuous A) (hdet : ∀ t, (A t).det ≠ 0) (t : unitInterval) :
    0 < (outCorAlignDet A t).det := by
  unfold outCorAlignDet
  by_cases h0 : 0 < (A 0).det
  · simp only [h0, ↓reduceIte]; exact (outCor_det_const_sign hA hdet 0 t).mp h0
  · simp only [h0, ↓reduceIte, Matrix.det_mul, outCorRefl0_det]
    have hlt : (A t).det < 0 := lt_of_le_of_ne (not_lt.mp fun hp => h0 ((outCor_det_const_sign hA hdet 0 t).mpr hp)) (hdet t)
    linarith

/-- Spin-parity predicate on ANY continuous `GL(4, ℝ)` loop (invariant under sign of `det`). -/
def OutCorGL4LoopEven (A : unitInterval → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  OutCorSpinLoopEven (fun t => outCorGramSchmidt4 (outCorAlignDet A t))

/-- Free-homotopy invariance of `OutCorGL4LoopEven` in `GL(4, ℝ)`. -/
theorem outCorGL4LoopEven_homotopy {H : unitInterval × unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
    (hH : Continuous H) (hdet : ∀ q, (H q).det ≠ 0)
    (hloop : ∀ s : unitInterval, H (s, 1) = H (s, 0)) :
    OutCorGL4LoopEven (fun t => H (0, t)) ↔ OutCorGL4LoopEven (fun t => H (1, t)) := by
  have hsign (s : unitInterval) : 0 < (H (s, 0)).det ↔ 0 < (H (0, 0)).det :=
    (outCor_det_const_sign hH hdet (0, 0) (s, 0)).symm
  let H' (q : unitInterval × unitInterval) : Matrix (Fin 4) (Fin 4) ℝ :=
    if 0 < (H (0, 0)).det then H q else H q * outCorRefl0
  have hH'c : Continuous H' := by
    by_cases h0 : 0 < (H (0, 0)).det
    · simpa [H', h0] using hH
    · simpa [H', h0] using hH.matrix_mul continuous_const
  have hH'det (q : unitInterval × unitInterval) : 0 < (H' q).det := by
    by_cases h0 : 0 < (H (0, 0)).det
    · simpa [H', h0] using (outCor_det_const_sign hH hdet (0, 0) q).mp h0
    · simp only [H', h0, ↓reduceIte, Matrix.det_mul, outCorRefl0_det]
      have hlt : (H q).det < 0 := lt_of_le_of_ne (not_lt.mp fun hp => h0 ((outCor_det_const_sign hH hdet (0, 0) q).mpr hp)) (hdet q)
      linarith
  have h0eq (t : unitInterval) : outCorAlignDet (fun u => H (0, u)) t = H' (0, t) := rfl
  have h1eq (t : unitInterval) : outCorAlignDet (fun u => H (1, u)) t = H' (1, t) := by
    unfold outCorAlignDet; simp only [H', hsign 1]
  unfold OutCorGL4LoopEven
  simp only [h0eq, h1eq]
  exact outCorSpinLoopEven_homotopy
    (outCorGramSchmidt4_continuous_comp hH'c hH'det)
    (fun q => outCorGramSchmidt4_isSO4 (hH'det q))
    (fun s => by dsimp only [H']; by_cases h0 : 0 < (H (0, 0)).det <;> simp [h0, hloop s])

/-- Multiplicative product rule for `OutCorGL4LoopEven` on ALL continuous `GL(4, ℝ)` loops! -/
theorem outCorGL4LoopEven_mul {A B : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : Continuous A) (hAdet : ∀ t, (A t).det ≠ 0) (hlA : A 1 = A 0)
    (hB : Continuous B) (hBdet : ∀ t, (B t).det ≠ 0) (hlB : B 1 = B 0) :
    OutCorGL4LoopEven (fun t => A t * B t) ↔ (OutCorGL4LoopEven A ↔ OutCorGL4LoopEven B) := by
  have hpos_mul {P Q : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
      (hP : Continuous P) (hPd : ∀ t, 0 < (P t).det) (hlP : P 1 = P 0)
      (hQ : Continuous Q) (hQd : ∀ t, 0 < (Q t).det) (hlQ : Q 1 = Q 0) :
      OutCorGL4LoopEven (fun t => P t * Q t) ↔ (OutCorGL4LoopEven P ↔ OutCorGL4LoopEven Q) := by
    let QP (t : unitInterval) := outCorGramSchmidt4 (P t)
    let QQ (t : unitInterval) := outCorGramSchmidt4 (Q t)
    have hQPc : Continuous QP := outCorGramSchmidt4_continuous_comp hP hPd
    have hQQc : Continuous QQ := outCorGramSchmidt4_continuous_comp hQ hQd
    let H (q : unitInterval × unitInterval) : Matrix (Fin 4) (Fin 4) ℝ :=
      ((1 - (q.1 : ℝ)) • P q.2 + (q.1 : ℝ) • QP q.2) *
      ((1 - (q.1 : ℝ)) • Q q.2 + (q.1 : ℝ) • QQ q.2)
    have hHc : Continuous H :=
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hP.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hQPc.comp continuous_snd))).matrix_mul
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hQ.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hQQc.comp continuous_snd)))
    have hHd (q : unitInterval × unitInterval) : (H q).det ≠ 0 := by
      dsimp only [H]; rw [Matrix.det_mul]
      exact mul_ne_zero (outCorQRHomotopy_det_pos (hPd q.2) q.1).ne' (outCorQRHomotopy_det_pos (hQd q.2) q.1).ne'
    have hHl (s : unitInterval) : H (s, 1) = H (s, 0) := by
      dsimp only [H, QP, QQ]; rw [hlP, hlQ]
    have hhom := outCorGL4LoopEven_homotopy hHc hHd hHl
    have hH0 : (fun t => H (0, t)) = fun t => P t * Q t := by funext t; simp [H]
    have hH1 : (fun t => H (1, t)) = fun t => QP t * QQ t := by funext t; simp [H]
    rw [hH0, hH1] at hhom
    rw [hhom]
    have hQP_SO (t) : OutCorIsSO4 (QP t) := outCorGramSchmidt4_isSO4 (hPd t)
    have hQQ_SO (t) : OutCorIsSO4 (QQ t) := outCorGramSchmidt4_isSO4 (hQd t)
    have h1 : OutCorGL4LoopEven (fun t => QP t * QQ t) = OutCorSpinLoopEven (fun t => QP t * QQ t) := by
      unfold OutCorGL4LoopEven outCorAlignDet
      have hd0 : 0 < (QP 0 * QQ 0).det := by rw [Matrix.det_mul, (hQP_SO 0).2, (hQQ_SO 0).2]; norm_num
      simp only [hd0, ↓reduceIte]
      congr 1; funext t; exact outCorGramSchmidt4_eq_self (outCorIsSO4_mul (hQP_SO t) (hQQ_SO t))
    have h2 : OutCorGL4LoopEven P = OutCorSpinLoopEven QP := by
      unfold OutCorGL4LoopEven outCorAlignDet; simp only [hPd 0, ↓reduceIte]; rfl
    have h3 : OutCorGL4LoopEven Q = OutCorSpinLoopEven QQ := by
      unfold OutCorGL4LoopEven outCorAlignDet; simp only [hQd 0, ↓reduceIte]; rfl
    rw [h1, h2, h3]
    exact outCorSpinLoopEven_mul hQPc hQP_SO (by dsimp only [QP]; rw [hlP])
      hQQc hQQ_SO (by dsimp only [QQ]; rw [hlQ])
  have hconj {Q : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
      (hQ : Continuous Q) (hQd : ∀ t, 0 < (Q t).det) (hlQ : Q 1 = Q 0) :
      OutCorGL4LoopEven (fun t => outCorRefl0 * Q t * outCorRefl0) ↔ OutCorGL4LoopEven Q := by
    let QQ (t : unitInterval) := outCorGramSchmidt4 (Q t)
    have hQQc : Continuous QQ := outCorGramSchmidt4_continuous_comp hQ hQd
    let H (q : unitInterval × unitInterval) : Matrix (Fin 4) (Fin 4) ℝ :=
      outCorRefl0 * ((1 - (q.1 : ℝ)) • Q q.2 + (q.1 : ℝ) • QQ q.2) * outCorRefl0
    have hHc : Continuous H :=
      (continuous_const.matrix_mul
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hQ.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul (hQQc.comp continuous_snd)))).matrix_mul continuous_const
    have hHd (q : unitInterval × unitInterval) : (H q).det ≠ 0 := by
      dsimp only [H]; rw [Matrix.det_mul, Matrix.det_mul, outCorRefl0_det]
      intro h0; dsimp only [QQ] at h0; linarith [outCorQRHomotopy_det_pos (hQd q.2) q.1]
    have hhom := outCorGL4LoopEven_homotopy hHc hHd (fun s => by dsimp only [H, QQ]; rw [hlQ])
    have hH0 : (fun t => H (0, t)) = fun t => outCorRefl0 * Q t * outCorRefl0 := by funext t; simp [H]
    have hH1 : (fun t => H (1, t)) = fun t => outCorRefl0 * QQ t * outCorRefl0 := by funext t; simp [H]
    rw [hH0, hH1] at hhom; rw [hhom]
    have hQQ_SO (t) : OutCorIsSO4 (QQ t) := outCorGramSchmidt4_isSO4 (hQd t)
    have hSOc (t) : OutCorIsSO4 (outCorRefl0 * QQ t * outCorRefl0) := by
      obtain ⟨p, hp⟩ := outCorSpin4Mat_surj_SO4 (hQQ_SO t)
      rw [← hp, outCorRefl0_conj_spin4]; exact outCorSpin4Mat_isSO4 _
    have h1 : OutCorGL4LoopEven (fun t => outCorRefl0 * QQ t * outCorRefl0) =
        OutCorSpinLoopEven (fun t => outCorRefl0 * QQ t * outCorRefl0) := by
      unfold OutCorGL4LoopEven outCorAlignDet
      have hd0 : 0 < (outCorRefl0 * QQ 0 * outCorRefl0).det := by rw [(hSOc 0).2]; exact one_pos
      simp only [hd0, ↓reduceIte]
      congr 1; funext t; exact outCorGramSchmidt4_eq_self (hSOc t)
    have h2 : OutCorGL4LoopEven Q = OutCorSpinLoopEven QQ := by
      unfold OutCorGL4LoopEven outCorAlignDet; simp only [hQd 0, ↓reduceIte]; rfl
    rw [h1, h2]
    exact outCorSpinLoopEven_conj_refl0 hQQc hQQ_SO
  have hP := outCorAlignDet_det_pos hA hAdet
  have hQ := outCorAlignDet_det_pos hB hBdet
  have hPc : Continuous (outCorAlignDet A) := by
    unfold outCorAlignDet; by_cases h : 0 < (A 0).det <;> simp [h]; exact hA; exact hA.matrix_mul continuous_const
  have hQc : Continuous (outCorAlignDet B) := by
    unfold outCorAlignDet; by_cases h : 0 < (B 0).det <;> simp [h]; exact hB; exact hB.matrix_mul continuous_const
  have hlP : outCorAlignDet A 1 = outCorAlignDet A 0 := by unfold outCorAlignDet; by_cases h : 0 < (A 0).det <;> simp [h, hlA]
  have hlQ : outCorAlignDet B 1 = outCorAlignDet B 0 := by unfold outCorAlignDet; by_cases h : 0 < (B 0).det <;> simp [h, hlB]
  have hAlignEq {C D : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
      (hD0 : 0 < (D 0).det) (heq : outCorAlignDet C = D) :
      OutCorGL4LoopEven C = OutCorGL4LoopEven D := by
    unfold OutCorGL4LoopEven; rw [heq]; congr 1; funext t; congr 1
    change D t = if 0 < (D 0).det then D t else D t * outCorRefl0
    simp only [hD0, ↓reduceIte]
  rw [hAlignEq (hP 0) rfl, hAlignEq (hQ 0) rfl]
  by_cases ha : 0 < (A 0).det
  · have hAB : outCorAlignDet (fun t => A t * B t) = fun t => outCorAlignDet A t * outCorAlignDet B t := by
      by_cases hb : 0 < (B 0).det
      · funext t; simp [outCorAlignDet, ha, hb, Matrix.det_mul, mul_pos ha hb]
      · have hAB0 : ¬ (0 < (A 0 * B 0).det) := by
          rw [Matrix.det_mul]; have := lt_of_le_of_ne (not_lt.mp hb) (hBdet 0); nlinarith
        funext t; simp only [outCorAlignDet, ha, hb, hAB0, ↓reduceIte, Matrix.mul_assoc]
    rw [hAlignEq (by rw [Matrix.det_mul]; exact mul_pos (hP 0) (hQ 0)) hAB]
    exact hpos_mul hPc hP hlP hQc hQ hlQ
  · have hBc : Continuous (fun t => outCorRefl0 * outCorAlignDet B t * outCorRefl0) :=
      (continuous_const.matrix_mul hQc).matrix_mul continuous_const
    have hBd (t : unitInterval) : 0 < (outCorRefl0 * outCorAlignDet B t * outCorRefl0).det := by
      rw [Matrix.det_mul, Matrix.det_mul, outCorRefl0_det]; linarith [hQ t]
    have hAB : outCorAlignDet (fun t => A t * B t) =
        fun t => outCorAlignDet A t * (outCorRefl0 * outCorAlignDet B t * outCorRefl0) := by
      have ha' := lt_of_le_of_ne (not_lt.mp ha) (hAdet 0)
      by_cases hb : 0 < (B 0).det
      · have hAB0 : ¬ (0 < (A 0 * B 0).det) := by rw [Matrix.det_mul]; nlinarith
        funext t; simp only [outCorAlignDet, ha, hb, hAB0, ↓reduceIte, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc outCorRefl0 outCorRefl0, outCorRefl0_mul_self, Matrix.one_mul]
      · have hb' := lt_of_le_of_ne (not_lt.mp hb) (hBdet 0)
        have hAB0 : 0 < (A 0 * B 0).det := by rw [Matrix.det_mul]; nlinarith
        funext t; simp only [outCorAlignDet, ha, hb, hAB0, ↓reduceIte, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc outCorRefl0 outCorRefl0, outCorRefl0_mul_self, Matrix.one_mul, Matrix.mul_one]
    rw [hAlignEq (by rw [Matrix.det_mul]; exact mul_pos (hP 0) (hBd 0)) hAB,
      hpos_mul hPc hP hlP hBc hBd (by simp [hlQ]), hconj hQc hQ hlQ]

/-- Every `GL(4, ℝ)` loop that extends continuously over `ClosedD2` is spin-even (`OutCorGL4LoopEven`)! -/
theorem outCorGL4LoopEven_of_disk {F : ClosedD2 → Matrix (Fin 4) (Fin 4) ℝ}
    (hF : Continuous F) (hdet : ∀ u, (F u).det ≠ 0) :
    OutCorGL4LoopEven (fun t : unitInterval =>
      F ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Euc 2)]⟩) := by
  let γD (s t : unitInterval) : ClosedD2 :=
    ⟨(s : ℝ) • WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)], by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
      have h1 : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Euc 2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : Euc 2)]
      rw [h1, mul_one]; exact s.2.2⟩
  have hγD : Continuous (fun q : unitInterval × unitInterval => γD q.1 q.2) :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
        · exact Real.continuous_sin.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))) _
  have hhom := outCorGL4LoopEven_homotopy (hF.comp hγD) (fun q => hdet _) (fun s =>
    congrArg F (Subtype.ext (by ext i; fin_cases i <;> simp [γD, Real.cos_two_pi, Real.sin_two_pi])))
  have h0 : OutCorGL4LoopEven (fun t => F (γD 0 t)) := by
    have hconst : (fun t => outCorGramSchmidt4 (outCorAlignDet (fun u => F (γD 0 u)) t)) =
        fun _ => outCorGramSchmidt4 (outCorAlignDet (fun u => F (γD 0 u)) 0) := by
      funext t; congr 1; unfold outCorAlignDet; dsimp only
      rw [show γD 0 t = γD 0 0 from Subtype.ext (by ext i; simp [γD])]
    unfold OutCorGL4LoopEven; rw [hconst]
    obtain ⟨p₀, hp₀⟩ := outCorSpin4Mat_surj_SO4 (outCorGramSchmidt4_isSO4 (outCorAlignDet_det_pos
      (hF.comp (hγD.comp (continuous_const.prodMk continuous_id))) (fun _ => hdet _) 0))
    exact ⟨fun _ => p₀, continuous_const, fun _ => hp₀, rfl⟩
  simpa [γD] using hhom.mp h0

#print axioms outCorGramSchmidt4_isSO4
#print axioms outCorGL4LoopEven_homotopy
#print axioms outCorGL4LoopEven_mul
#print axioms outCorGL4LoopEven_of_disk

end Poincare4DModern.Core
