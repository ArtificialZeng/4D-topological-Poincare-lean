import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleDETInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# 4D Smooth Tubular Blending & Transverse Double-Point Product Charts (`OAI_A8_TubularBlending4D`)

Pure `Poincare4DModern` smooth differential topology primitives for helper lane W2-A8:
1. `exists_smooth_path_gl2_pos`: explicit `C^∞` path in `GL⁺(2, ℝ)` via 2D Gram–Schmidt
   (`R(s · θ) ∘ U(s)`), connecting `I₂` to any positive-determinant `A : Euc2 →L[ℝ] Euc2`.
2. `det_blockUpper_euc4`: determinant of a block-upper-triangular 4×4 linear map fixing
   `Euc2 × {0}` pointwise equals the determinant of its 2×2 normal block.
3. `exists_tubular_blend_standard_euc4`: 2-step `C^∞` tubular blending normalizing any local
   framed immersion `H(u, w)` with `H(u, 0) = (u, 0)` near `u = 0` into `(u, euc2SignCLE s w)`
   while keeping the core `w = 0` identically fixed and staying unchanged outside a small ball.
4. `DoublePointProductChart4D` and `exists_doublePoint_productChart_4D`: local transverse
   product chart `χ` around a transverse double point of a smooth map `Euc2 → M`, carrying
   the two sheets onto `u ↦ (u, 0)` and `v ↦ (0, v)` with exact orientation sign equal to
   `manifoldTransverseSign4D`.

Zero `sorry`, zero non-standard axioms.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology Manifold ContDiff BigOperators

/-! ## Section 1 — 2D/4D Linear Equivalences, Determinants & Smooth `GL⁺(2, ℝ)` Path -/

/-- Standard basis `e₀, e₁` of `Euc2 = EuclideanSpace ℝ (Fin 2)`. -/
def euc2BasisFun (i : Fin 2) : Euc2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ) i

/-- On finite-dimensional `Euc n`, bijectivity of a continuous linear endomorphism is equivalent
to nonvanishing determinant. -/
lemma bijective_iff_det_ne_zero_A8 {n : ℕ} (L : DiffTop.Euc n →L[ℝ] DiffTop.Euc n) :
    Function.Bijective L ↔ LinearMap.det L.toLinearMap ≠ 0 := by
  rw [det_ne_zero_iff_range_eq_top, LinearMap.range_eq_top]
  exact ⟨fun h => h.2, fun hs => ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hs, hs⟩⟩

/-- Standard basis `e₀, e₁, e₂, e₃` of `Euc4 = EuclideanSpace ℝ (Fin 4)`. -/
def euc4BasisFun (i : Fin 4) : Euc4 :=
  (EuclideanSpace.basisFun (Fin 4) ℝ) i

/-- Continuous linear equivalence `Euc2 × Euc2 ≃L[ℝ] Euc4` matching `euc2ProdToEuc4`. -/
def euc2ProdToEuc4CLE_A8 : (Euc2 × Euc2) ≃L[ℝ] Euc4 where
  toFun := euc2ProdToEuc4
  invFun := euc4ToEuc2Prod
  left_inv := euc4ToEuc2Prod_euc2ProdToEuc4
  right_inv := euc2ProdToEuc4_euc4ToEuc2Prod
  map_add' p q := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  map_smul' r p := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  continuous_toFun := continuous_euc2ProdToEuc4
  continuous_invFun := continuous_euc4ToEuc2Prod

@[simp] lemma euc2ProdToEuc4CLE_A8_apply (p : Euc2 × Euc2) :
    euc2ProdToEuc4CLE_A8 p = euc2ProdToEuc4 p := rfl

@[simp] lemma euc2ProdToEuc4CLE_A8_symm_apply (x : Euc4) :
    euc2ProdToEuc4CLE_A8.symm x = euc4ToEuc2Prod x := rfl

/-- Coordinate swap `(u, w) ↦ (w, u)` on `Euc4` (`det = (-1)^(2·2) = +1`). -/
def euc4SwapCLE_A8 : Euc4 ≃L[ℝ] Euc4 where
  toFun x := euc2ProdToEuc4 ((euc4ToEuc2Prod x).2, (euc4ToEuc2Prod x).1)
  invFun x := euc2ProdToEuc4 ((euc4ToEuc2Prod x).2, (euc4ToEuc2Prod x).1)
  left_inv x := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  right_inv x := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  map_add' x y := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  map_smul' r x := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  continuous_toFun := continuous_euc2ProdToEuc4.comp
    ((continuous_snd.comp continuous_euc4ToEuc2Prod).prodMk (continuous_fst.comp continuous_euc4ToEuc2Prod))
  continuous_invFun := continuous_euc2ProdToEuc4.comp
    ((continuous_snd.comp continuous_euc4ToEuc2Prod).prodMk (continuous_fst.comp continuous_euc4ToEuc2Prod))

@[simp] lemma euc4SwapCLE_A8_prod (u w : Euc2) :
    euc4SwapCLE_A8 (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (w, u) := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

@[simp] lemma euc4SwapCLE_A8_symm : euc4SwapCLE_A8.symm = euc4SwapCLE_A8 := rfl

lemma det_euc4SwapCLE_A8 :
    LinearMap.det euc4SwapCLE_A8.toContinuousLinearMap.toLinearMap = 1 := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b4, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, LinearMap.toMatrix_apply, b4,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
    ContinuousLinearEquiv.coe_coe]
  norm_num [euc4SwapCLE_A8, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4, mkEuc2,
    Fin.succAbove, Fin.lt_def]

/-- Orientation-reversing reflection `(x, y) ↦ (x, -y)` on `Euc2`. -/
def euc2ConjCLE_A8 : Euc2 ≃L[ℝ] Euc2 where
  toFun u := mkEuc2 (u 0) (-(u 1))
  invFun u := mkEuc2 (u 0) (-(u 1))
  left_inv u := by apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2]
  right_inv u := by apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2]
  map_add' u v := by
    apply PiLp.ext; intro i; fin_cases i
    · simp [mkEuc2]
    · simp [mkEuc2, add_comm]
  map_smul' r u := by apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2]
  continuous_toFun := by
    have h : Continuous (fun u : Euc2 => ![u 0, -(u 1)]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).neg
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h
  continuous_invFun := by
    have h : Continuous (fun u : Euc2 => ![u 0, -(u 1)]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
      · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).neg
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

/-- Canonical signed linear involution on `Euc2`: `id` for `true`, `(x, y) ↦ (x, -y)` for `false`. -/
def euc2SignCLE_A8 (s : Bool) : Euc2 ≃L[ℝ] Euc2 :=
  if s then ContinuousLinearEquiv.refl ℝ Euc2 else euc2ConjCLE_A8

@[simp] lemma euc2SignCLE_A8_invol (s : Bool) (u : Euc2) :
    euc2SignCLE_A8 s (euc2SignCLE_A8 s u) = u := by
  cases s
  · exact euc2ConjCLE_A8.left_inv u
  · rfl

lemma euc2SignCLE_A8_norm (s : Bool) (u : Euc2) : ‖euc2SignCLE_A8 s u‖ = ‖u‖ := by
  cases s
  · simp only [euc2SignCLE_A8, Bool.false_eq_true, ↓reduceIte]
    have hsq : ‖euc2ConjCLE_A8 u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, euc2ConjCLE_A8, mkEuc2]
    nlinarith [norm_nonneg (euc2ConjCLE_A8 u), norm_nonneg u]
  · rfl

/-- Explicit 2×2 determinant formula on `Euc2`. -/
lemma det_euc2_clm_A8 (A : Euc2 →L[ℝ] Euc2) :
    LinearMap.det A.toLinearMap =
      A (euc2BasisFun 0) 0 * A (euc2BasisFun 1) 1 - A (euc2BasisFun 1) 0 * A (euc2BasisFun 0) 1 := by
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, b2, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, euc2BasisFun]

lemma det_euc2SignCLE_A8 (s : Bool) :
    LinearMap.det (euc2SignCLE_A8 s).toContinuousLinearMap.toLinearMap = if s then 1 else -1 := by
  rw [det_euc2_clm_A8]
  cases s <;>
    simp [euc2SignCLE_A8, euc2ConjCLE_A8, euc2BasisFun, EuclideanSpace.basisFun_apply, mkEuc2]

/-- Normal 2×2 block `w ↦ (L (0, w)).2` of a 4×4 linear map `L : Euc4 →L[ℝ] Euc4`. -/
def normalBlock4D_A8 (L : Euc4 →L[ℝ] Euc4) : Euc2 →L[ℝ] Euc2 :=
  (ContinuousLinearMap.snd ℝ Euc2 Euc2).comp
    (euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap.comp
      (L.comp (euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2))))

@[simp] lemma normalBlock4D_A8_apply (L : Euc4 →L[ℝ] Euc4) (w : Euc2) :
    normalBlock4D_A8 L w = (euc4ToEuc2Prod (L (euc2ProdToEuc4 (0, w)))).2 := rfl

/-- Determinant of a block-upper-triangular 4×4 map `L` fixing `Euc2 × {0}` pointwise equals the
determinant of its 2×2 normal block `normalBlock4D_A8 L`. -/
lemma det_blockUpper_euc4_A8 (L : Euc4 →L[ℝ] Euc4)
    (hfix : ∀ u : Euc2, L (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) :
    LinearMap.det L.toLinearMap = LinearMap.det (normalBlock4D_A8 L).toLinearMap := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h0 : L (b4 0) = b4 0 := by
    have heq : b4 0 = euc2ProdToEuc4 (euc2BasisFun 0, 0) := by
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
    rw [heq, hfix]
  have h1 : L (b4 1) = b4 1 := by
    have heq : b4 1 = euc2ProdToEuc4 (euc2BasisFun 1, 0) := by
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
    rw [heq, hfix]
  have h2 : b4 2 = euc2ProdToEuc4 (0, euc2BasisFun 0) := by
    apply PiLp.ext; intro i; fin_cases i <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have h3 : b4 3 = euc2ProdToEuc4 (0, euc2BasisFun 1) := by
    apply PiLp.ext; intro i; fin_cases i <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  let M : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix b4 b4 L.toLinearMap
  have hM_apply : ∀ i j : Fin 4, M i j = (L (b4 j)) i := fun i j => by
    simp [M, LinearMap.toMatrix_apply, b4, EuclideanSpace.basisFun_repr]
  have hbi : ∀ i j : Fin 4, (b4 j) i = if i = j then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [b4, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hcol0 : ∀ i : Fin 4, M i 0 = if i = 0 then 1 else 0 := fun i => by
    rw [hM_apply, h0, hbi]
  have hcol1 : ∀ i : Fin 4, M i 1 = if i = 1 then 1 else 0 := fun i => by
    rw [hM_apply, h1, hbi]
  rw [← LinearMap.det_toMatrix b4, det_euc2_clm_A8]
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  have h00 : M 0 0 = 1 := by simp [hcol0]
  have h10 : M 1 0 = 0 := by simp [hcol0]
  have h20 : M 2 0 = 0 := by simp [hcol0]
  have h30 : M 3 0 = 0 := by simp [hcol0]
  have h01 : M 0 1 = 0 := by simp [hcol1]
  have h11 : M 1 1 = 1 := by simp [hcol1]
  have h21 : M 2 1 = 0 := by simp [hcol1]
  have h31 : M 3 1 = 0 := by simp [hcol1]
  have hF : (Fin.succ (0 : Fin 3) = (1 : Fin 4)) ∧ (Fin.succ (1 : Fin 3) = (2 : Fin 4)) ∧
      (Fin.succ (2 : Fin 3) = (3 : Fin 4)) ∧
      (Fin.castSucc (0 : Fin 3) = (0 : Fin 4)) ∧ (Fin.castSucc (1 : Fin 3) = (1 : Fin 4)) ∧
      (Fin.castSucc (2 : Fin 3) = (2 : Fin 4)) := by decide
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.lt_irrefl, Nat.zero_lt_one, Nat.one_lt_two, show (0 : ℕ) < 2 by decide,
    show ¬(1 < 0) by decide, show ¬(2 < 0) by decide, show ¬(2 < 1) by decide,
    ↓reduceIte, hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
  simp [hM_apply, h0, h1, hbi, normalBlock4D_A8_apply, ← h2, ← h3, euc4ToEuc2Prod, mkEuc2]

/-- Helper: construct a `2×2` `ContinuousLinearMap` on `Euc2` from its 4 matrix entries
`((m00, m01), (m10, m11))` (row-major: `u ↦ (m00 u₀ + m01 u₁, m10 u₀ + m11 u₁)`). -/
def mat2CLM_A8 (m00 m01 m10 m11 : ℝ) : Euc2 →L[ℝ] Euc2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => mkEuc2 (m00 * u 0 + m01 * u 1) (m10 * u 0 + m11 * u 1)
      map_add' := fun u v => by
        apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2] <;> ring
      map_smul' := fun r u => by
        apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2] <;> ring }

lemma mat2CLM_A8_apply (m00 m01 m10 m11 : ℝ) (u : Euc2) :
    mat2CLM_A8 m00 m01 m10 m11 u = mkEuc2 (m00 * u 0 + m01 * u 1) (m10 * u 0 + m11 * u 1) := rfl

lemma det_mat2CLM_A8 (m00 m01 m10 m11 : ℝ) :
    LinearMap.det (mat2CLM_A8 m00 m01 m10 m11).toLinearMap = m00 * m11 - m01 * m10 := by
  rw [det_euc2_clm_A8]
  simp [mat2CLM_A8_apply, euc2BasisFun, EuclideanSpace.basisFun_apply, mkEuc2]

/-- **Explicit `C^∞` path in `GL⁺(2, ℝ)` via 2D Gram–Schmidt**:
Given any `A : Euc2 →L[ℝ] Euc2` with `0 < det A`, constructs a smooth family `P : ℝ → (Euc2 →L[ℝ] Euc2)`
with `P t = id` for `t ≤ 0`, `P t = A` for `t ≥ 1`, and `0 < det (P t)` for ALL `t : ℝ`. -/
theorem exists_smooth_path_gl2_pos (A : Euc2 →L[ℝ] Euc2)
    (hdet : 0 < LinearMap.det A.toLinearMap) :
    ∃ P : ℝ → (Euc2 →L[ℝ] Euc2),
      ContDiff ℝ ∞ (fun p : ℝ × Euc2 => P p.1 p.2) ∧
      (∀ t ≤ 0, P t = ContinuousLinearMap.id ℝ Euc2) ∧
      (∀ t ≥ 1, P t = A) ∧
      (∀ t, 0 < LinearMap.det (P t).toLinearMap) := by
  set a : ℝ := A (euc2BasisFun 0) 0
  set c : ℝ := A (euc2BasisFun 0) 1
  set b : ℝ := A (euc2BasisFun 1) 0
  set d : ℝ := A (euc2BasisFun 1) 1
  have hadbc : 0 < a * d - b * c := by
    rw [det_euc2_clm_A8] at hdet; exact hdet
  have hac_pos : 0 < a ^ 2 + c ^ 2 := by
    by_contra hle; push Not at hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg c]
    rw [ha0, hc0] at hadbc; norm_num at hadbc
  set r : ℝ := Real.sqrt (a ^ 2 + c ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hac_pos
  have hr_sq : r ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt hac_pos.le
  -- `z₀ = a + c * I ≠ 0`, `θ = Complex.arg z₀` satisfies `cos θ = a / r`, `sin θ = c / r`!
  set z₀ : ℂ := Complex.equivRealProdCLM.symm (a, c)
  have hz₀_re : z₀.re = a := rfl
  have hz₀_im : z₀.im = c := rfl
  have hz₀_norm : ‖z₀‖ = r := by
    have hns : Complex.normSq z₀ = a ^ 2 + c ^ 2 := by
      rw [Complex.normSq_apply, hz₀_re, hz₀_im]; ring
    rw [← Real.sqrt_sq (norm_nonneg z₀), ← Complex.normSq_eq_norm_sq, hns]
  have hz₀_ne : z₀ ≠ 0 := by intro h; rw [h, norm_zero] at hz₀_norm; linarith
  set θ : ℝ := Complex.arg z₀
  have hcosθ : Real.cos θ = a / r := by
    rw [Complex.cos_arg hz₀_ne, hz₀_re, hz₀_norm]
  have hsinθ : Real.sin θ = c / r := by
    rw [Complex.sin_arg, hz₀_im, hz₀_norm]
  set α : ℝ := (a * b + c * d) / r
  set β : ℝ := (a * d - b * c) / r
  have hβ_pos : 0 < β := div_pos hadbc hr_pos
  -- Upper-triangular path `U(s) = [[(1-s)+s*r, s*α], [0, (1-s)+s*β]]` and rotation `R(s*θ)`:
  let s : ℝ → ℝ := Real.smoothTransition
  let u00 : ℝ → ℝ := fun t => (1 - s t) + s t * r
  let u01 : ℝ → ℝ := fun t => s t * α
  let u11 : ℝ → ℝ := fun t => (1 - s t) + s t * β
  let m00 : ℝ → ℝ := fun t => Real.cos (s t * θ) * u00 t
  let m01 : ℝ → ℝ := fun t => Real.cos (s t * θ) * u01 t - Real.sin (s t * θ) * u11 t
  let m10 : ℝ → ℝ := fun t => Real.sin (s t * θ) * u00 t
  let m11 : ℝ → ℝ := fun t => Real.sin (s t * θ) * u01 t + Real.cos (s t * θ) * u11 t
  let P : ℝ → (Euc2 →L[ℝ] Euc2) := fun t => mat2CLM_A8 (m00 t) (m01 t) (m10 t) (m11 t)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · -- `ContDiff ℝ ∞ (fun p : ℝ × Euc2 => P p.1 p.2)`
    have hs_cd : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
    have hcos_cd : ContDiff ℝ ∞ (fun t => Real.cos (s t * θ)) :=
      Real.contDiff_cos.comp (hs_cd.mul contDiff_const)
    have hsin_cd : ContDiff ℝ ∞ (fun t => Real.sin (s t * θ)) :=
      Real.contDiff_sin.comp (hs_cd.mul contDiff_const)
    have hu00_cd : ContDiff ℝ ∞ u00 := (contDiff_const.sub hs_cd).add (hs_cd.mul contDiff_const)
    have hu01_cd : ContDiff ℝ ∞ u01 := hs_cd.mul contDiff_const
    have hu11_cd : ContDiff ℝ ∞ u11 := (contDiff_const.sub hs_cd).add (hs_cd.mul contDiff_const)
    have hm00_cd : ContDiff ℝ ∞ m00 := hcos_cd.mul hu00_cd
    have hm01_cd : ContDiff ℝ ∞ m01 := (hcos_cd.mul hu01_cd).sub (hsin_cd.mul hu11_cd)
    have hm10_cd : ContDiff ℝ ∞ m10 := hsin_cd.mul hu00_cd
    have hm11_cd : ContDiff ℝ ∞ m11 := (hsin_cd.mul hu01_cd).add (hcos_cd.mul hu11_cd)
    have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fun i : Fin 2 =>
        ![m00 p.1 * p.2 0 + m01 p.1 * p.2 1, m10 p.1 * p.2 0 + m11 p.1 * p.2 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact ((hm00_cd.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).add
          ((hm01_cd.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
      · exact ((hm10_cd.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)).add
          ((hm11_cd.comp contDiff_fst).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  · -- `t ≤ 0 → P t = id`
    intro t ht
    have hs0 : s t = 0 := Real.smoothTransition.zero_of_nonpos ht
    apply ContinuousLinearMap.ext; intro u
    apply PiLp.ext; intro i
    fin_cases i <;> simp [P, mat2CLM_A8_apply, m00, m01, m10, m11, u00, u01, u11, hs0, mkEuc2]
  · -- `t ≥ 1 → P t = A`
    intro t ht
    have hs1 : s t = 1 := Real.smoothTransition.one_of_one_le ht
    have hm00_1 : m00 t = a := by
      simp only [m00, u00, hs1, one_mul, sub_self, zero_add, hcosθ]
      field_simp [hr_pos.ne']
    have hm10_1 : m10 t = c := by
      simp only [m10, u00, hs1, one_mul, sub_self, zero_add, hsinθ]
      field_simp [hr_pos.ne']
    have hm01_1 : m01 t = b := by
      simp only [m01, u01, u11, hs1, one_mul, sub_self, zero_add, hcosθ, hsinθ, α, β]
      field_simp [hr_pos.ne']
      rw [hr_sq]; ring
    have hm11_1 : m11 t = d := by
      simp only [m11, u01, u11, hs1, one_mul, sub_self, zero_add, hcosθ, hsinθ, α, β]
      field_simp [hr_pos.ne']
      rw [hr_sq]; ring
    apply ContinuousLinearMap.ext; intro u
    have hu_decomp : u = u 0 • euc2BasisFun 0 + u 1 • euc2BasisFun 1 := by
      apply PiLp.ext; intro i; fin_cases i <;>
        simp [euc2BasisFun, EuclideanSpace.basisFun_apply]
    conv_rhs => rw [hu_decomp, map_add, map_smul, map_smul]
    apply PiLp.ext; intro i
    fin_cases i
    · simp only [P, mat2CLM_A8_apply, hm00_1, hm01_1, mkEuc2, PiLp.toLp_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change a * u 0 + b * u 1 = u 0 * a + u 1 * b; ring
    · simp only [P, mat2CLM_A8_apply, hm10_1, hm11_1, mkEuc2, PiLp.toLp_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change c * u 0 + d * u 1 = u 0 * c + u 1 * d; ring
  · -- `∀ t, 0 < det (P t)`
    intro t
    dsimp only [P]
    rw [det_mat2CLM_A8]
    have hcs : Real.cos (s t * θ) ^ 2 + Real.sin (s t * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hdet_eq : m00 t * m11 t - m01 t * m10 t = u00 t * u11 t := by
      dsimp only [m00, m01, m10, m11]
      linear_combination (u00 t * u11 t) * hcs
    rw [hdet_eq]
    have hs0 : 0 ≤ s t := Real.smoothTransition.nonneg t
    have hs1 : s t ≤ 1 := Real.smoothTransition.le_one t
    have hu00_pos : 0 < u00 t := by
      dsimp only [u00]
      by_cases h0 : s t = 0
      · rw [h0]; norm_num
      · have hpos : 0 < s t := lt_of_le_of_ne hs0 (Ne.symm h0)
        nlinarith
    have hu11_pos : 0 < u11 t := by
      dsimp only [u11]
      by_cases h0 : s t = 0
      · rw [h0]; norm_num
      · have hpos : 0 < s t := lt_of_le_of_ne hs0 (Ne.symm h0)
        nlinarith
    exact mul_pos hu00_pos hu11_pos

/-! ## Section 2 — Standard 4D Block-Upper-Triangular Tubular Blending -/

/-- **2-Step Block-Upper-Triangular Tubular Blending Lemma (`exists_tubular_blend_standard_euc4`)**:
Given a `C^∞` map `H` on `ball 0 r₀ ×ˢ ball 0 ε₀ ⊆ Euc4` with `H (u, 0) = (u, 0)`, bijective
derivative along `w = 0`, and normal-block determinant sign matching `s : Bool`, produces
`0 < r₁ < r₀`, `0 < ε₁ ≤ ε₀`, and `H_new : Euc4 → Euc4` such that:
- `H_new` is `C^∞` on `ball 0 r₀ ×ˢ ball 0 ε₁` and stays inside `ball 0 r_box ×ˢ ball 0 r_box`
  whenever `H` does (for any given target box radius `r_box` with `r₀ ≤ r_box`),
- `H_new (u, 0) = (u, 0)` for all `u ∈ ball 0 r₀` (core identically fixed!),
- `H_new (u, w) = (u, euc2SignCLE_A8 s w)` for `‖u‖ ≤ r₁ / 8`,
- `H_new (u, w) = H (u, w)` for `7 * r₁ / 8 ≤ ‖u‖`,
- `Function.Bijective (fderiv ℝ H_new (u, 0))` for all `u ∈ ball 0 r₀`. -/
theorem exists_tubular_blend_standard_euc4
    {H : Euc4 → Euc4} {r₀ ε₀ r_box : ℝ} {s : Bool}
    (hr₀ : 0 < r₀) (hε₀ : 0 < ε₀) (hr_box : r₀ ≤ r_box)
    (hH_cd : ContDiffOn ℝ ∞ H (euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀)))
    (hH_core : ∀ u ∈ ball (0 : Euc2) r₀, H (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0))
    (hH_bij : ∀ u ∈ ball (0 : Euc2) r₀, Function.Bijective (fderiv ℝ H (euc2ProdToEuc4 (u, 0))))
    (hH_box : ∀ u ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₀,
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).1 ∈ ball (0 : Euc2) r_box ∧
      (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).2 ∈ ball (0 : Euc2) r_box)
    (hH_sign : 0 < (if s then (1 : ℝ) else -1) * LinearMap.det (fderiv ℝ H 0).toLinearMap) :
    ∃ (r₁ ε₁ : ℝ) (H_new : Euc4 → Euc4),
      0 < r₁ ∧ r₁ < r₀ ∧ 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      ContDiffOn ℝ ∞ H_new (euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₁)) ∧
      (∀ u ∈ ball (0 : Euc2) r₀, H_new (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) ∧
      (∀ u w, ‖u‖ ≤ r₁ / 8 → H_new (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (u, euc2SignCLE_A8 s w)) ∧
      (∀ u w, 7 * r₁ / 8 ≤ ‖u‖ → H_new (euc2ProdToEuc4 (u, w)) = H (euc2ProdToEuc4 (u, w))) ∧
      (∀ u ∈ ball (0 : Euc2) r₀, Function.Bijective (fderiv ℝ H_new (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u ∈ ball (0 : Euc2) r₀, ∀ w ∈ ball (0 : Euc2) ε₁,
        (euc4ToEuc2Prod (H_new (euc2ProdToEuc4 (u, w)))).1 ∈ ball (0 : Euc2) r_box ∧
        (euc4ToEuc2Prod (H_new (euc2ProdToEuc4 (u, w)))).2 ∈ ball (0 : Euc2) r_box) := by
  let U_dom : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀)
  have hU_open : IsOpen U_dom := by
    have heq : U_dom = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₀) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq]
    exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  have h0_mem : (0 : Euc4) ∈ U_dom :=
    ⟨(0, 0), ⟨mem_ball_self hr₀, mem_ball_self hε₀⟩, by apply PiLp.ext; intro i; fin_cases i <;> rfl⟩
  have h0_eq : euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2)) = (0 : Euc4) := by
    apply PiLp.ext; intro i; fin_cases i <;> rfl
  -- Block upper triangularity along `w = 0`:
  have hH_fix_d : ∀ u ∈ ball (0 : Euc2) r₀, ∀ v : Euc2,
      fderiv ℝ H (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (v, 0) := by
    intro u hu v
    let incl : Euc2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
    have hcomp : (H ∘ incl) =ᶠ[𝓝 u] incl :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun x hx => hH_core x hx
    have hH_diff : DifferentiableAt ℝ H (incl u) :=
      (hH_cd.contDiffAt (hU_open.mem_nhds ⟨(u, 0), ⟨hu, mem_ball_self hε₀⟩, rfl⟩)).differentiableAt (by simp)
    have hfd := (hH_diff.hasFDerivAt.comp u incl.hasFDerivAt).congr_of_eventuallyEq hcomp.symm
    have heq := hfd.fderiv.symm.trans incl.fderiv
    exact congrArg (fun L : Euc2 →L[ℝ] Euc4 => L v) heq
  -- Define normal block `A(u) = normalBlock4D_A8 (fderiv ℝ H (u, 0))`
  let A : Euc2 → (Euc2 →L[ℝ] Euc2) := fun u => normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))
  have hA_det : ∀ u ∈ ball (0 : Euc2) r₀,
      LinearMap.det (A u).toLinearMap = LinearMap.det (fderiv ℝ H (euc2ProdToEuc4 (u, 0))).toLinearMap :=
    fun u hu => (det_blockUpper_euc4_A8 _ (hH_fix_d u hu)).symm
  -- Continuity of `u ↦ A u` on `ball 0 r₀`:
  have hA_cont : ContinuousOn A (ball (0 : Euc2) r₀) := by
    have hfd_cont : ContinuousOn (fderiv ℝ H) U_dom := hH_cd.continuousOn_fderiv_of_isOpen hU_open (by simp)
    have h1 : ContinuousOn (fun u : Euc2 => fderiv ℝ H (euc2ProdToEuc4 (u, 0))) (ball (0 : Euc2) r₀) :=
      hfd_cont.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun u hu => ⟨(u, 0), ⟨hu, mem_ball_self hε₀⟩, rfl⟩
    let L1 : Euc4 →L[ℝ] Euc2 := (ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap
    let L2 : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)
    have hcomp_cont : Continuous (fun M : Euc4 →L[ℝ] Euc4 => L1.comp (M.comp L2)) :=
      (ContinuousLinearMap.compL ℝ Euc2 Euc4 Euc2 L1).continuous.comp
        ((ContinuousLinearMap.compL ℝ Euc2 Euc4 Euc4).flip L2).continuous
    exact hcomp_cont.comp_continuousOn h1
  -- `det (A 0)` has sign matching `s`:
  have hA0_sign : 0 < (if s then (1 : ℝ) else -1) * LinearMap.det (A 0).toLinearMap := by
    rw [hA_det 0 (mem_ball_self hr₀), h0_eq]; exact hH_sign
  have hA0_det_ne : LinearMap.det (A 0).toLinearMap ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hA0_sign; exact lt_irrefl 0 hA0_sign
  -- Choose `r₁ ∈ (0, r₀)` so that for all `u ∈ closedBall 0 r₁` and `t ∈ [0, 1]`,
  -- `det (t • A u + (1 - t) • A 0) ≠ 0`!
  have hr₁_ex : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < r₀ ∧
      ∀ u ∈ ball (0 : Euc2) r₀, ‖u‖ ≤ r₁ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        LinearMap.det (t • A u + (1 - t) • A 0).toLinearMap ≠ 0 := by
    let Φ_det : ℝ × Euc2 → ℝ := fun p => LinearMap.det (p.1 • A p.2 + (1 - p.1) • A 0).toLinearMap
    have hΦ_cont : ContinuousOn Φ_det (Icc (0 : ℝ) 1 ×ˢ ball (0 : Euc2) r₀) := by
      have hlin : ContinuousOn (fun p : ℝ × Euc2 => p.1 • A p.2 + (1 - p.1) • A 0)
          (Icc (0 : ℝ) 1 ×ˢ ball (0 : Euc2) r₀) :=
        (continuousOn_fst.smul (hA_cont.comp continuousOn_snd fun _ hp => (by exact hp.2))).add
          ((continuousOn_const.sub continuousOn_fst).smul continuousOn_const)
      have hdet_cont : Continuous (fun M : Euc2 →L[ℝ] Euc2 => LinearMap.det M.toLinearMap) := by
        have heq : (fun M : Euc2 →L[ℝ] Euc2 => LinearMap.det M.toLinearMap) =
            fun M => M (euc2BasisFun 0) 0 * M (euc2BasisFun 1) 1 -
              M (euc2BasisFun 1) 0 * M (euc2BasisFun 0) 1 := funext det_euc2_clm_A8
        rw [heq]
        exact (((PiLp.continuous_apply 2 _ 0).comp (ContinuousLinearMap.apply ℝ Euc2 (euc2BasisFun 0)).continuous).mul
            ((PiLp.continuous_apply 2 _ 1).comp (ContinuousLinearMap.apply ℝ Euc2 (euc2BasisFun 1)).continuous)).sub
          (((PiLp.continuous_apply 2 _ 0).comp (ContinuousLinearMap.apply ℝ Euc2 (euc2BasisFun 1)).continuous).mul
            ((PiLp.continuous_apply 2 _ 1).comp (ContinuousLinearMap.apply ℝ Euc2 (euc2BasisFun 0)).continuous))
      exact hdet_cont.comp_continuousOn hlin
    -- On `Icc 0 1 × {0}`, `Φ_det (t, 0) = det (A 0) ≠ 0`:
    have htube : ∀ t ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) 1, |t' - t| < δ →
        ∀ u ∈ ball (0 : Euc2) r₀, ‖u‖ < δ → Φ_det (t', u) ≠ 0 := by
      intro t ht
      have hne0 : Φ_det (t, 0) ≠ 0 := by
        dsimp only [Φ_det]
        rw [← add_smul, add_sub_cancel, one_smul]
        exact hA0_det_ne
      have hcont_at : ContinuousWithinAt Φ_det (Icc (0 : ℝ) 1 ×ˢ ball (0 : Euc2) r₀) (t, 0) :=
        hΦ_cont (t, 0) ⟨ht, mem_ball_self hr₀⟩
      have hev := hcont_at.eventually (isOpen_ne.mem_nhds hne0)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      refine ⟨δ, hδ_pos, fun t' ht' hdt u hu hdu => ?_⟩
      apply hδ (?_ : dist (t', u) (t, 0) < δ) ⟨ht', hu⟩
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hdt, by simpa [dist_zero_right] using hdu⟩
    -- Compactness of `Icc 0 1` gives a single uniform `r₁`:
    choose δ hδ_pos hδ_prop using htube
    have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ t : Icc (0 : ℝ) 1, Metric.ball t.1 (δ t.1 t.2) := fun t ht =>
      mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hδ_pos t ht)⟩
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Icc (0 : ℝ) 1 => Metric.ball t.1 (δ t.1 t.2))
      (fun _ => isOpen_ball) hcov
    let r₁ : ℝ := min (r₀ / 2) (F.inf' (by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := hF (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      simp [hempty] at h0) (fun t => δ t.1 t.2) / 2)
    have hr₁_pos : 0 < r₁ := by
      refine lt_min (half_pos hr₀) (half_pos ?_)
      rw [Finset.lt_inf'_iff]
      intro t _; exact hδ_pos t.1 t.2
    have hr₁_lt : r₁ < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
    refine ⟨r₁, hr₁_pos, hr₁_lt, fun u hu hle t ht0 ht1 => ?_⟩
    have ht_cov := hF ⟨ht0, ht1⟩
    rw [mem_iUnion₂] at ht_cov
    obtain ⟨t₀, ht₀F, hdt⟩ := ht_cov
    have hdu : ‖u‖ < δ t₀.1 t₀.2 := by
      have hinf : F.inf' _ (fun t => δ t.1 t.2) ≤ δ t₀.1 t₀.2 := Finset.inf'_le _ ht₀F
      have h1 : r₁ ≤ F.inf' _ (fun t => δ t.1 t.2) / 2 := min_le_right _ _
      linarith [hδ_pos t₀.1 t₀.2]
    exact hδ_prop t₀.1 t₀.2 t ⟨ht0, ht1⟩ (by simpa [Real.dist_eq] using hdt) u hu hdu
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_det⟩ := hr₁_ex
  -- Build smooth `GL⁺(2, ℝ)` path `P` from `I₂` to `euc2SignCLE_A8 s ∘ A 0` and set `Q(t) = euc2SignCLE_A8 s ∘ P(t)`:
  let J := euc2SignCLE_A8 s
  have hJA0_det : 0 < LinearMap.det (J.toContinuousLinearMap.comp (A 0)).toLinearMap := by
    change 0 < LinearMap.det (J.toContinuousLinearMap.toLinearMap.comp (A 0).toLinearMap)
    rw [LinearMap.det_comp, det_euc2SignCLE_A8]
    exact hA0_sign
  obtain ⟨P, hP_cd, hP_0, hP_1, hP_det⟩ := exists_smooth_path_gl2_pos (J.toContinuousLinearMap.comp (A 0)) hJA0_det
  let Q : ℝ → (Euc2 →L[ℝ] Euc2) := fun t => J.toContinuousLinearMap.comp (P t)
  have hQ_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => Q p.1 p.2) :=
    J.contDiff.comp hP_cd
  have hQ_0 : ∀ t ≤ 0, Q t = J.toContinuousLinearMap := fun t ht => by
    dsimp only [Q]; rw [hP_0 t ht, ContinuousLinearMap.comp_id]
  have hQ_1 : ∀ t ≥ 1, Q t = A 0 := fun t ht => by
    dsimp only [Q]; rw [hP_1 t ht]
    ext w; simp [J]
  have hQ_det_ne : ∀ t, LinearMap.det (Q t).toLinearMap ≠ 0 := fun t => by
    dsimp only [Q]
    change LinearMap.det (J.toContinuousLinearMap.toLinearMap.comp (P t).toLinearMap) ≠ 0
    rw [LinearMap.det_comp, det_euc2SignCLE_A8]
    have hsign_ne : (if s then (1 : ℝ) else -1) ≠ 0 := by cases s <;> norm_num
    exact mul_ne_zero hsign_ne (hP_det t).ne'
  -- Choose uniform operator-norm bound `M_Q` for `Q(t)` on `t ∈ [0, 1]` so `‖Q(t) w‖ < r_box` for `‖w‖ < ε₁`:
  have hQ_bound : ∃ M_Q : ℝ, 1 ≤ M_Q ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc2, ‖Q t w‖ ≤ M_Q * ‖w‖ := by
    have hcont : Continuous (fun t : ℝ => ‖Q t (euc2BasisFun 0)‖ + ‖Q t (euc2BasisFun 1)‖) :=
      ((hQ_cd.continuous.comp (continuous_id.prodMk continuous_const)).norm).add
        ((hQ_cd.continuous.comp (continuous_id.prodMk continuous_const)).norm)
    obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont.continuousOn
    let M₀ := max 1 (‖Q t_max (euc2BasisFun 0)‖ + ‖Q t_max (euc2BasisFun 1)‖)
    refine ⟨M₀, le_max_left _ _, fun t ht w => ?_⟩
    have hw_decomp : w = w 0 • euc2BasisFun 0 + w 1 • euc2BasisFun 1 := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [euc2BasisFun, EuclideanSpace.basisFun_apply]
    have h0 : |w 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
    have h1 : |w 1| ≤ ‖w‖ := PiLp.norm_apply_le w 1
    calc ‖Q t w‖ = ‖w 0 • Q t (euc2BasisFun 0) + w 1 • Q t (euc2BasisFun 1)‖ := by
          conv_lhs => rw [hw_decomp, map_add, map_smul, map_smul]
      _ ≤ ‖w 0 • Q t (euc2BasisFun 0)‖ + ‖w 1 • Q t (euc2BasisFun 1)‖ := norm_add_le _ _
      _ = |w 0| * ‖Q t (euc2BasisFun 0)‖ + |w 1| * ‖Q t (euc2BasisFun 1)‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖w‖ * ‖Q t (euc2BasisFun 0)‖ + ‖w‖ * ‖Q t (euc2BasisFun 1)‖ := by
          gcongr
      _ = (‖Q t (euc2BasisFun 0)‖ + ‖Q t (euc2BasisFun 1)‖) * ‖w‖ := by ring
      _ ≤ M₀ * ‖w‖ := mul_le_mul_of_nonneg_right
          ((hmax ht).trans (le_max_right _ _)) (norm_nonneg w)
  obtain ⟨M_Q, hMQ_ge, hMQ⟩ := hQ_bound
  let ε₁ : ℝ := min ε₀ (r_box / (2 * M_Q))
  have hε₁_pos : 0 < ε₁ := lt_min hε₀ (div_pos (lt_of_lt_of_le hr₀ hr_box) (by linarith))
  have hε₁_le : ε₁ ≤ ε₀ := min_le_left _ _
  -- Two disjoint radial cutoffs using `‖u‖²`:
  -- `ρ₂(u)` transitions `0 → 1` on `[r₁/8, 3 r₁/8]` (`0` for `‖u‖ ≤ r₁/8`, `1` for `‖u‖ ≥ 3 r₁/8`);
  -- `ρ₁(u)` transitions `0 → 1` on `[5 r₁/8, 7 r₁/8]` (`0` for `‖u‖ ≤ 5 r₁/8`, `1` for `‖u‖ ≥ 7 r₁/8`).
  let a₂ : ℝ := (r₁ / 8) ^ 2
  let b₂ : ℝ := (3 * r₁ / 8) ^ 2
  let a₁ : ℝ := (5 * r₁ / 8) ^ 2
  let b₁ : ℝ := (7 * r₁ / 8) ^ 2
  have hd₂ : 0 < b₂ - a₂ := by dsimp only [a₂, b₂]; nlinarith
  have hd₁ : 0 < b₁ - a₁ := by dsimp only [a₁, b₁]; nlinarith
  let nsq : Euc2 → ℝ := fun u => u 0 ^ 2 + u 1 ^ 2
  have hnsq_eq : ∀ u : Euc2, nsq u = ‖u‖ ^ 2 := fun u => by
    rw [EuclideanSpace.norm_sq_eq]; simp [nsq, Fin.sum_univ_two]
  have hnsq_cd : ContDiff ℝ ∞ nsq :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  let ρ₂ : Euc2 → ℝ := fun u => Real.smoothTransition ((nsq u - a₂) / (b₂ - a₂))
  let ρ₁ : Euc2 → ℝ := fun u => Real.smoothTransition ((nsq u - a₁) / (b₁ - a₁))
  have hρ₂_cd : ContDiff ℝ ∞ ρ₂ :=
    Real.smoothTransition.contDiff.comp ((hnsq_cd.sub contDiff_const).div_const (b₂ - a₂))
  have hρ₁_cd : ContDiff ℝ ∞ ρ₁ :=
    Real.smoothTransition.contDiff.comp ((hnsq_cd.sub contDiff_const).div_const (b₁ - a₁))
  have hρ₂_zero : ∀ u : Euc2, ‖u‖ ≤ r₁ / 8 → ρ₂ u = 0 := fun u hu => by
    apply Real.smoothTransition.zero_of_nonpos
    rw [hnsq_eq]; exact div_nonpos_of_nonpos_of_nonneg (by dsimp only [a₂]; nlinarith [norm_nonneg u]) hd₂.le
  have hρ₂_one : ∀ u : Euc2, 3 * r₁ / 8 ≤ ‖u‖ → ρ₂ u = 1 := fun u hu => by
    apply Real.smoothTransition.one_of_one_le
    rw [hnsq_eq, one_le_div hd₂]; dsimp only [a₂, b₂]; nlinarith [norm_nonneg u]
  have hρ₁_zero : ∀ u : Euc2, ‖u‖ ≤ 5 * r₁ / 8 → ρ₁ u = 0 := fun u hu => by
    apply Real.smoothTransition.zero_of_nonpos
    rw [hnsq_eq]; exact div_nonpos_of_nonpos_of_nonneg (by dsimp only [a₁]; nlinarith [norm_nonneg u]) hd₁.le
  have hρ₁_one : ∀ u : Euc2, 7 * r₁ / 8 ≤ ‖u‖ → ρ₁ u = 1 := fun u hu => by
    apply Real.smoothTransition.one_of_one_le
    rw [hnsq_eq, one_le_div hd₁]; dsimp only [a₁, b₁]; nlinarith [norm_nonneg u]
  -- Define `H_inner`, `H_outer`, and `H_new`:
  let H_inner : Euc4 → Euc4 := fun x =>
    let p := euc4ToEuc2Prod x
    euc2ProdToEuc4 (p.1, Q (ρ₂ p.1) p.2)
  let H_outer : Euc4 → Euc4 := fun x =>
    let p := euc4ToEuc2Prod x
    ρ₁ p.1 • H x + (1 - ρ₁ p.1) • euc2ProdToEuc4 (p.1, A 0 p.2)
  let H_new : Euc4 → Euc4 := fun x =>
    if ‖(euc4ToEuc2Prod x).1‖ < r₁ / 2 then H_inner x else H_outer x
  -- Agreement on the overlap annulus `3 r₁ / 8 ≤ ‖u‖ ≤ 5 r₁ / 8`:
  have hoverlap : ∀ x : Euc4, 3 * r₁ / 8 ≤ ‖(euc4ToEuc2Prod x).1‖ → ‖(euc4ToEuc2Prod x).1‖ ≤ 5 * r₁ / 8 →
      H_inner x = H_outer x := fun x hlo hhi => by
    dsimp only [H_inner, H_outer]
    rw [hρ₂_one _ hlo, hQ_1 1 le_rfl, hρ₁_zero _ hhi]
    simp
  have hH_new_eq_inner : ∀ x : Euc4, ‖(euc4ToEuc2Prod x).1‖ < 5 * r₁ / 8 → H_new x = H_inner x := fun x hx => by
    dsimp only [H_new]
    split_ifs with hlt
    · rfl
    · push Not at hlt
      exact (hoverlap x (by linarith) hx.le).symm
  have hH_new_eq_outer : ∀ x : Euc4, 3 * r₁ / 8 < ‖(euc4ToEuc2Prod x).1‖ → H_new x = H_outer x := fun x hx => by
    dsimp only [H_new]
    split_ifs with hlt
    · exact hoverlap x hx.le (by linarith)
    · rfl
  let U₁ : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₁)
  have hU₁_sub : U₁ ⊆ U_dom := by
    rintro x ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨p, ⟨hp1, ball_subset_ball hε₁_le hp2⟩, rfl⟩
  have hU₁_open : IsOpen U₁ := by
    have heq : U₁ = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) r₀ ×ˢ ball (0 : Euc2) ε₁) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq]
    exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  -- Smoothness of `H_inner` globally and `H_outer` on `U₁`:
  have hH_inner_cd : ContDiff ℝ ∞ H_inner := by
    unfold H_inner
    have hp1 : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).1) :=
      contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff
    have hp2 : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2) :=
      contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff
    exact euc2ProdToEuc4CLE_A8.contDiff.comp (hp1.prodMk (hQ_cd.comp ((hρ₂_cd.comp hp1).prodMk hp2)))
  have hH_outer_cd : ContDiffOn ℝ ∞ H_outer U₁ := by
    unfold H_outer
    have hp1 : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).1) :=
      contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff
    have hp2 : ContDiff ℝ ∞ (fun x : Euc4 => (euc4ToEuc2Prod x).2) :=
      contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff
    have hlin : ContDiff ℝ ∞ (fun x : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, A 0 (euc4ToEuc2Prod x).2)) :=
      euc2ProdToEuc4CLE_A8.contDiff.comp (hp1.prodMk ((A 0).contDiff.comp hp2))
    exact ((hρ₁_cd.comp hp1).contDiffOn.smul (hH_cd.mono hU₁_sub)).add
      ((contDiff_const.sub (hρ₁_cd.comp hp1)).contDiffOn.smul hlin.contDiffOn)
  refine ⟨r₁, ε₁, H_new, hr₁_pos, hr₁_lt, hε₁_pos, hε₁_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `ContDiffOn ℝ ∞ H_new U₁`
    rw [hU₁_open.contDiffOn_iff]
    intro x hx
    by_cases hlt : ‖(euc4ToEuc2Prod x).1‖ < 5 * r₁ / 8
    · have hop : IsOpen {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 5 * r₁ / 8} :=
        isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const
      exact hH_inner_cd.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hop.mem_nhds hlt) fun y hy => hH_new_eq_inner y hy)
    · push Not at hlt
      have hgt : 3 * r₁ / 8 < ‖(euc4ToEuc2Prod x).1‖ := by linarith
      have hop : IsOpen {y : Euc4 | 3 * r₁ / 8 < ‖(euc4ToEuc2Prod y).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))
      exact (hH_outer_cd.contDiffAt (hU₁_open.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hop.mem_nhds hgt) fun y hy => hH_new_eq_outer y hy)
  · -- 2. Fixes core `w = 0`:
    intro u hu
    dsimp only [H_new, H_inner, H_outer]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, map_zero, hH_core u hu]
    split_ifs
    · rfl
    · rw [← add_smul, add_sub_cancel, one_smul]
  · -- 3. Equals `(u, J w)` for `‖u‖ ≤ r₁ / 8`:
    intro u w hu
    rw [hH_new_eq_inner _ (by simp; linarith)]
    dsimp only [H_inner]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hρ₂_zero u hu, hQ_0 0 le_rfl]
    rfl
  · -- 4. Equals `H` for `7 * r₁ / 8 ≤ ‖u‖`:
    intro u w hu
    rw [hH_new_eq_outer _ (by simp; linarith)]
    dsimp only [H_outer]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hρ₁_one u hu, sub_self, one_smul, zero_smul, add_zero]
  · -- 5. Bijective `fderiv` on `w = 0`:
    intro u hu
    have hcore_new : ∀ v ∈ ball (0 : Euc2) r₀, H_new (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (v, 0) := by
      intro v hv
      dsimp only [H_new, H_inner, H_outer]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, map_zero, hH_core v hv]
      split_ifs
      · rfl
      · rw [← add_smul, add_sub_cancel, one_smul]
    -- Show `det (fderiv ℝ H_new (u, 0)) ≠ 0`, which gives bijectivity on finite-dim `Euc4`!
    rw [bijective_iff_det_ne_zero_A8]
    by_cases hlt : ‖u‖ < 5 * r₁ / 8
    · -- On `‖u‖ < 5 r₁ / 8`, `H_new =ᶠ H_inner` near `(u, 0)`:
      have hop : IsOpen {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 5 * r₁ / 8} :=
        isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const
      have hev : H_new =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] H_inner :=
        Filter.eventually_of_mem (hop.mem_nhds (by simpa using hlt)) fun y hy => hH_new_eq_inner y hy
      rw [hev.fderiv_eq]
      -- Compute `fderiv ℝ H_inner (u, 0)`: fixes `(v, 0)` and sends `(0, w)` to `(0, Q (ρ₂ u) w)`!
      have hfix_in : ∀ v : Euc2, fderiv ℝ H_inner (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (v, 0)) =
          euc2ProdToEuc4 (v, 0) := by
        intro v
        let incl : Euc2 →L[ℝ] Euc4 :=
          euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
        have hcomp : H_inner ∘ incl = incl := funext fun x => by simp [H_inner, incl]
        have hfd := ((hH_inner_cd.differentiable (by simp) (incl u)).hasFDerivAt.comp u incl.hasFDerivAt)
        rw [hcomp] at hfd
        exact congrArg (fun L : Euc2 →L[ℝ] Euc4 => L v) (hfd.fderiv.symm.trans incl.fderiv)
      have hnorm_in : normalBlock4D_A8 (fderiv ℝ H_inner (euc2ProdToEuc4 (u, 0))) = Q (ρ₂ u) := by
        ext w i
        let slice : Euc2 → Euc4 := fun w' => euc2ProdToEuc4 (u, w')
        have hslice_fd : HasFDerivAt slice
            (euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)) 0 := by
          have h1 : HasFDerivAt (fun w' : Euc2 => (u, w')) (ContinuousLinearMap.inr ℝ Euc2 Euc2) 0 :=
            (hasFDerivAt_const u 0).prodMk (hasFDerivAt_id 0)
          exact euc2ProdToEuc4CLE_A8.hasFDerivAt.comp 0 h1
        have hcomp_eq : (H_inner ∘ slice) = fun w' : Euc2 => euc2ProdToEuc4 (u, Q (ρ₂ u) w') :=
          funext fun w' => by simp [H_inner, slice]
        have hcomp_fd := (hH_inner_cd.differentiable (by simp) (slice 0)).hasFDerivAt.comp 0 hslice_fd
        rw [hcomp_eq] at hcomp_fd
        have hlin_fd : HasFDerivAt (fun w' : Euc2 => euc2ProdToEuc4 (u, Q (ρ₂ u) w'))
            (euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
              ((ContinuousLinearMap.inr ℝ Euc2 Euc2).comp (Q (ρ₂ u)))) 0 := by
          have h1 : HasFDerivAt (fun w' : Euc2 => (u, Q (ρ₂ u) w'))
              ((ContinuousLinearMap.inr ℝ Euc2 Euc2).comp (Q (ρ₂ u))) 0 :=
            (hasFDerivAt_const u 0).prodMk (Q (ρ₂ u)).hasFDerivAt
          exact euc2ProdToEuc4CLE_A8.hasFDerivAt.comp 0 h1
        have heq := hcomp_fd.unique hlin_fd
        have hw_eq := congrArg (fun L : Euc2 →L[ℝ] Euc4 => (euc4ToEuc2Prod (L w)).2 i) heq
        simpa [normalBlock4D_A8_apply, slice] using hw_eq
      rw [det_blockUpper_euc4_A8 _ hfix_in, hnorm_in]
      exact hQ_det_ne (ρ₂ u)
    · -- On `5 r₁ / 8 ≤ ‖u‖`, `H_new =ᶠ H_outer` near `(u, 0)`:
      push Not at hlt
      have hgt : 3 * r₁ / 8 < ‖u‖ := by linarith
      have hop : IsOpen {y : Euc4 | 3 * r₁ / 8 < ‖(euc4ToEuc2Prod y).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))
      have hev : H_new =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] H_outer :=
        Filter.eventually_of_mem (hop.mem_nhds (by simpa using hgt)) fun y hy => hH_new_eq_outer y hy
      rw [hev.fderiv_eq]
      -- Compute `fderiv ℝ H_outer (u, 0)` directly using product rule where `H (u, 0) = (u, 0)` kills `dρ₁`!
      let L_lin : Euc4 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
          (((ContinuousLinearMap.id ℝ Euc2).prodMap (A 0)).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
      have hL_lin_apply : ∀ x : Euc4, L_lin x = euc2ProdToEuc4 ((euc4ToEuc2Prod x).1, A 0 (euc4ToEuc2Prod x).2) :=
        fun _ => rfl
      have hH_diff_u : DifferentiableAt ℝ H (euc2ProdToEuc4 (u, 0)) :=
        (hH_cd.contDiffAt (hU_open.mem_nhds ⟨(u, 0), ⟨hu, mem_ball_self hε₀⟩, rfl⟩)).differentiableAt (by simp)
      have hρ_diff_u : DifferentiableAt ℝ (fun x : Euc4 => ρ₁ (euc4ToEuc2Prod x).1) (euc2ProdToEuc4 (u, 0)) :=
        (hρ₁_cd.comp (contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff)).differentiable (by simp) _
      have h1_fd := hρ_diff_u.hasFDerivAt.smul hH_diff_u.hasFDerivAt
      have h2_fd := ((hasFDerivAt_const (1 : ℝ) (euc2ProdToEuc4 (u, 0))).sub hρ_diff_u.hasFDerivAt).smul
        L_lin.hasFDerivAt
      have hsum_fd := h1_fd.add h2_fd
      have hOuter_fd : fderiv ℝ H_outer (euc2ProdToEuc4 (u, 0)) =
          ρ₁ u • fderiv ℝ H (euc2ProdToEuc4 (u, 0)) + (1 - ρ₁ u) • L_lin := by
        have hsum_eq : H_outer =
            ((fun x : Euc4 => ρ₁ (euc4ToEuc2Prod x).1) • H +
              ((fun _ : Euc4 => (1 : ℝ)) - fun x : Euc4 => ρ₁ (euc4ToEuc2Prod x).1) • (L_lin : Euc4 → Euc4)) := rfl
        rw [hsum_eq, hsum_fd.fderiv]
        apply ContinuousLinearMap.ext; intro v
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
          Pi.sub_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hH_core u hu, hL_lin_apply,
          map_zero, zero_sub]
        module
      rw [hOuter_fd]
      have hfix_out : ∀ v : Euc2,
          (ρ₁ u • fderiv ℝ H (euc2ProdToEuc4 (u, 0)) + (1 - ρ₁ u) • L_lin) (euc2ProdToEuc4 (v, 0)) =
            euc2ProdToEuc4 (v, 0) := fun v => by
        simp only [add_apply, smul_apply,
          hH_fix_d u hu v, hL_lin_apply, euc4ToEuc2Prod_euc2ProdToEuc4, map_zero]
        rw [← add_smul, add_sub_cancel, one_smul]
      rw [det_blockUpper_euc4_A8 _ hfix_out]
      have hnb_eq : normalBlock4D_A8 (ρ₁ u • fderiv ℝ H (euc2ProdToEuc4 (u, 0)) + (1 - ρ₁ u) • L_lin) =
          ρ₁ u • A u + (1 - ρ₁ u) • A 0 := by
        ext w i
        fin_cases i <;>
          simp [normalBlock4D_A8_apply, hL_lin_apply, A, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4, mkEuc2]
      rw [hnb_eq]
      by_cases hu_le : ‖u‖ ≤ r₁
      · exact hr₁_det u hu hu_le (ρ₁ u) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      · push Not at hu_le
        rw [hρ₁_one u (by linarith), one_smul, sub_self, zero_smul, add_zero, hA_det u hu]
        exact (bijective_iff_det_ne_zero_A8 _).mp (hH_bij u hu)
  · -- 6. Box containment `H_new (u, w) ∈ ball 0 r_box ×ˢ ball 0 r_box`:
    intro u hu w hw
    have hu_box : u ∈ ball (0 : Euc2) r_box := ball_subset_ball hr_box hu
    have hw_lt : ‖w‖ < r_box / (2 * M_Q) := lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (min_le_right _ _)
    have hQw_box : ∀ t ∈ Icc (0 : ℝ) 1, Q t w ∈ ball (0 : Euc2) r_box := fun t ht => by
      rw [mem_ball_zero_iff]
      calc ‖Q t w‖ ≤ M_Q * ‖w‖ := hMQ t ht w
        _ < M_Q * (r_box / (2 * M_Q)) := mul_lt_mul_of_pos_left hw_lt (by linarith)
        _ = r_box / 2 := by field_simp [(by linarith : (0 : ℝ) < M_Q).ne']
        _ < r_box := half_lt_self (lt_of_lt_of_le hr₀ hr_box)
    have hA0w_box : A 0 w ∈ ball (0 : Euc2) r_box := by
      rw [← hQ_1 1 le_rfl]; exact hQw_box 1 ⟨zero_le_one, le_rfl⟩
    dsimp only [H_new]
    split_ifs with hlt
    · dsimp only [H_inner]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨hu_box, hQw_box (ρ₂ u) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
    · dsimp only [H_outer]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hH_b := hH_box u hu w (ball_subset_ball hε₁_le hw)
      have hlin : euc4ToEuc2Prod (ρ₁ u • H (euc2ProdToEuc4 (u, w)) +
            (1 - ρ₁ u) • euc2ProdToEuc4 (u, A 0 w)) =
          (ρ₁ u • (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).1 + (1 - ρ₁ u) • u,
           ρ₁ u • (euc4ToEuc2Prod (H (euc2ProdToEuc4 (u, w)))).2 + (1 - ρ₁ u) • A 0 w) := by
        apply Prod.ext <;> (apply PiLp.ext; intro i; fin_cases i <;>
          simp [euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc4, mkEuc2])
      rw [hlin]
      have ht0 : 0 ≤ ρ₁ u := Real.smoothTransition.nonneg _
      have ht1 : 0 ≤ 1 - ρ₁ u := sub_nonneg.mpr (Real.smoothTransition.le_one _)
      have hsum : ρ₁ u + (1 - ρ₁ u) = 1 := add_sub_cancel _ _
      exact ⟨(convex_ball (0 : Euc2) r_box) hH_b.1 hu_box ht0 ht1 hsum,
             (convex_ball (0 : Euc2) r_box) hH_b.2 hA0w_box ht0 ht1 hsum⟩

/-! ## Section 3 — Transverse Double-Point Product Chart `DoublePointProductChart4D` -/

/-- A local smooth product chart `χ : U_dom → V ⊆ M` around a transverse double point
`p = α a = β b` carrying sheet 1 (`a + u`) onto `(u, 0)` and sheet 2 (`b + v`) onto `(0, v)`. -/
structure DoublePointProductChart4D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (α β : Euc2 → M) (a b : Euc2) where
  r_dom : ℝ
  hr_dom : 0 < r_dom
  χ : Euc4 → M
  χ_inv : M → Euc4
  V : Set M
  isOpen_V : IsOpen V
  mem_V : α a ∈ V
  mapsTo_χ : MapsTo χ (euc2ProdToEuc4 '' (ball (0 : Euc2) r_dom ×ˢ ball (0 : Euc2) r_dom)) V
  mapsTo_inv : MapsTo χ_inv V (euc2ProdToEuc4 '' (ball (0 : Euc2) r_dom ×ˢ ball (0 : Euc2) r_dom))
  left_inv : ∀ x ∈ euc2ProdToEuc4 '' (ball (0 : Euc2) r_dom ×ˢ ball (0 : Euc2) r_dom), χ_inv (χ x) = x
  right_inv : ∀ y ∈ V, χ (χ_inv y) = y
  contMDiffOn_χ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ χ
    (euc2ProdToEuc4 '' (ball (0 : Euc2) r_dom ×ˢ ball (0 : Euc2) r_dom))
  contMDiffOn_inv : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ χ_inv V
  sheet1 : ∀ u ∈ ball (0 : Euc2) r_dom, χ (euc2ProdToEuc4 (u, 0)) = α (a + u)
  sheet2 : ∀ v ∈ ball (0 : Euc2) r_dom, χ (euc2ProdToEuc4 (0, v)) = β (b + v)
  orientSign_eq :
    let e := chartAt Euc4 (α a)
    orient.chartSign e (α a) *
      (if 0 < LinearMap.det (fderiv ℝ (e ∘ χ) 0).toLinearMap then (1 : ℤ) else -1) =
    manifoldTransverseSign4D orient α β a b

/-- Construct a `DoublePointProductChart4D` at any transverse intersection `α a = β b` of two
`C^∞` maps `α, β : Euc2 → M` via `HasStrictFDerivAt.toOpenPartialHomeomorph`! -/
theorem exists_doublePoint_productChart_4D
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc2 → M} {a b : Euc2}
    (hα : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α)
    (hβ : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β)
    (heq : α a = β b)
    (htransv : IsManifoldTransverseAt 4 α β a b) :
    Nonempty (DoublePointProductChart4D orient α β a b) := by
  let p := α a
  let e := chartAt Euc4 p
  have hp_src : p ∈ e.source := mem_chart_source Euc4 p
  have hα_cd : ContDiffAt ℝ ∞ (e ∘ α) a := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ α) a :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
        (e.open_source.mem_nhds hp_src)).comp a hα.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hβ_cd : ContDiffAt ℝ ∞ (e ∘ β) b := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ β) b :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
        (e.open_source.mem_nhds (heq ▸ hp_src))).comp b hβ.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp hmd
  -- Product sum map `P(u, v) = e(α(a + u)) + e(β(b + v)) - e(p)` on `Euc4`:
  let P : Euc4 → Euc4 := fun z =>
    let uv := euc4ToEuc2Prod z
    e (α (a + uv.1)) + e (β (b + uv.2)) - e p
  have hP0 : P 0 = e p := by
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (apply PiLp.ext; intro i; fin_cases i <;> rfl)
    simp [P, h0, ← heq, p]
  -- Open neighborhood `U_P` of `0` on which `P` is `ContDiffOn ℝ ∞`:
  let U_P : Set Euc4 := {z : Euc4 | α (a + (euc4ToEuc2Prod z).1) ∈ e.source ∧ β (b + (euc4ToEuc2Prod z).2) ∈ e.source}
  have hU_P_open : IsOpen U_P :=
    (e.open_source.preimage (hα.continuous.comp (continuous_const.add
      (continuous_fst.comp continuous_euc4ToEuc2Prod)))).inter
    (e.open_source.preimage (hβ.continuous.comp (continuous_const.add
      (continuous_snd.comp continuous_euc4ToEuc2Prod))))
  have h0_UP : (0 : Euc4) ∈ U_P := by
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (apply PiLp.ext; intro i; fin_cases i <;> rfl)
    exact ⟨by simpa [h0] using hp_src, by simpa [h0, ← heq, p] using hp_src⟩
  have hP_on : ContDiffOn ℝ ∞ P U_P := by
    have hα_on : ContDiffOn ℝ ∞ (e ∘ α) (α ⁻¹' e.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).comp hα.contMDiffOn (fun _ hx => hx))
    have hβ_on : ContDiffOn ℝ ∞ (e ∘ β) (β ⁻¹' e.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).comp hβ.contMDiffOn (fun _ hx => hx))
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (e ∘ α) (a + (euc4ToEuc2Prod z).1)) U_P :=
      hα_on.comp (contDiff_const.add (contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff)).contDiffOn
        fun _ hz => hz.1
    have h2 : ContDiffOn ℝ ∞ (fun z : Euc4 => (e ∘ β) (b + (euc4ToEuc2Prod z).2)) U_P :=
      hβ_on.comp (contDiff_const.add (contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff)).contDiffOn
        fun _ hz => hz.2
    exact (h1.add h2).sub contDiffOn_const
  have hP_cd : ContDiffAt ℝ ∞ P 0 := hP_on.contDiffAt (hU_P_open.mem_nhds h0_UP)
  -- Derivative of `P` at `0` IS `transverseDiffMap (2+2=4) (e ∘ α) (e ∘ β) a b`!
  let L_tr : Euc4 →L[ℝ] Euc4 := transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ α) (e ∘ β) a b
  have hP_fd : HasFDerivAt P L_tr 0 := by
    have h1 : HasFDerivAt (fun z : Euc4 => (e ∘ α) (a + (euc4ToEuc2Prod z).1))
        ((fderiv ℝ (e ∘ α) a).comp (projLeft (show 2 + 2 = 4 by norm_num))) 0 := by
      have hfun : (fun z : Euc4 => a + (euc4ToEuc2Prod z).1) =
          (fun z => a + projLeft (show 2 + 2 = 4 by norm_num) z) :=
        funext fun z => by congr 1; apply PiLp.ext; intro i; fin_cases i <;> rfl
      have hlin : HasFDerivAt (fun z : Euc4 => a + (euc4ToEuc2Prod z).1)
          (projLeft (show 2 + 2 = 4 by norm_num)) 0 := by
        rw [hfun]
        exact ((hasFDerivAt_const a (0 : Euc4)).add (projLeft (show 2 + 2 = 4 by norm_num)).hasFDerivAt).congr_fderiv
          (by simp)
      have ha0 : a + (euc4ToEuc2Prod (0 : Euc4)).1 = a := by
        have : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by apply PiLp.ext; intro i; fin_cases i <;> rfl
        rw [this, add_zero]
      have hcomp := (ha0 ▸ (hα_cd.differentiableAt (by simp)).hasFDerivAt).comp 0 hlin
      exact hcomp.congr_fderiv (by rw [ha0])
    have h2 : HasFDerivAt (fun z : Euc4 => (e ∘ β) (b + (euc4ToEuc2Prod z).2))
        ((fderiv ℝ (e ∘ β) b).comp (projRight (show 2 + 2 = 4 by norm_num))) 0 := by
      have hfun : (fun z : Euc4 => b + (euc4ToEuc2Prod z).2) =
          (fun z => b + projRight (show 2 + 2 = 4 by norm_num) z) :=
        funext fun z => by congr 1; apply PiLp.ext; intro i; fin_cases i <;> rfl
      have hlin : HasFDerivAt (fun z : Euc4 => b + (euc4ToEuc2Prod z).2)
          (projRight (show 2 + 2 = 4 by norm_num)) 0 := by
        rw [hfun]
        exact ((hasFDerivAt_const b (0 : Euc4)).add (projRight (show 2 + 2 = 4 by norm_num)).hasFDerivAt).congr_fderiv
          (by simp)
      have hb0 : b + (euc4ToEuc2Prod (0 : Euc4)).2 = b := by
        have : (euc4ToEuc2Prod (0 : Euc4)).2 = 0 := by apply PiLp.ext; intro i; fin_cases i <;> rfl
        rw [this, add_zero]
      have hcomp := (hb0 ▸ (hβ_cd.differentiableAt (by simp)).hasFDerivAt).comp 0 hlin
      exact hcomp.congr_fderiv (by rw [hb0])
    exact ((h1.add h2).sub_const (e p))
  -- `L_tr` is invertible by `htransv`!
  have hL_det_ne : LinearMap.det L_tr.toLinearMap ≠ 0 := by
    rw [transverseDiffMap_det_ne_zero_iff]
    exact htransv heq
  have hL_bij : Function.Bijective L_tr := (bijective_iff_det_ne_zero_A8 L_tr).mpr hL_det_ne
  let L_equiv : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective L_tr.toLinearMap hL_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P (L_equiv : Euc4 →L[ℝ] Euc4) 0 := by
    have hs := hP_cd.hasStrictFDerivAt_fderiv (by simp)
    rw [hP_fd.fderiv] at hs
    exact hs
  let φ := hP_strict.toOpenPartialHomeomorph P
  have h0_φ : (0 : Euc4) ∈ φ.source := hP_strict.mem_toOpenPartialHomeomorph_source
  -- Openness of `{z ∈ U_P | det (fderiv ℝ P z) ≠ 0}` gives `ContDiffAt ℝ ∞ φ.symm (P z)` on a ball around `0`!
  have hdet_P_cont : ContinuousOn (fun z : Euc4 => LinearMap.det (fderiv ℝ P z).toLinearMap) U_P := by
    have hfd_cont : ContinuousOn (fderiv ℝ P) U_P := hP_on.continuousOn_fderiv_of_isOpen hU_P_open (by simp)
    let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    have hdet_c : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
      have heq' : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
          fun L => Matrix.det (LinearMap.toMatrix b4 b4 L.toLinearMap) :=
        funext fun L => (LinearMap.det_toMatrix b4 L.toLinearMap).symm
      rw [heq']
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have hcont_ij : Continuous (fun L : Euc4 →L[ℝ] Euc4 => (L (euc4BasisFun j)) i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
          (ContinuousLinearMap.apply ℝ Euc4 (euc4BasisFun j)).continuous
      simpa only [LinearMap.toMatrix_apply, b4, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        ContinuousLinearMap.coe_coe, euc4BasisFun] using hcont_ij
    exact hdet_c.comp_continuousOn hfd_cont
  have hdet_P_nhds : {z : Euc4 | z ∈ U_P ∧ LinearMap.det (fderiv ℝ P z).toLinearMap ≠ 0} ∈ 𝓝 (0 : Euc4) := by
    have h0_ne : LinearMap.det (fderiv ℝ P 0).toLinearMap ≠ 0 := by rw [hP_fd.fderiv]; exact hL_det_ne
    have hev := (hdet_P_cont.continuousAt (hU_P_open.mem_nhds h0_UP)).eventually (isOpen_ne.mem_nhds h0_ne)
    exact Filter.inter_mem (hU_P_open.mem_nhds h0_UP) hev
  have hnhds_z : {z : Euc4 | z ∈ φ.source ∧ P z ∈ e.target ∧ z ∈ U_P ∧
      LinearMap.det (fderiv ℝ P z).toLinearMap ≠ 0} ∈ 𝓝 (0 : Euc4) :=
    Filter.inter_mem (φ.open_source.mem_nhds h0_φ)
      (Filter.inter_mem
        (hP_cd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (hP0 ▸ e.map_source hp_src)))
        hdet_P_nhds)
  rw [Metric.mem_nhds_iff] at hnhds_z
  obtain ⟨r_a, hr_a, hball_z⟩ := hnhds_z
  have hα_src_nhds : {u : Euc2 | α (a + u) ∈ e.source} ∈ 𝓝 (0 : Euc2) :=
    (hα.continuous.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (by simpa using hp_src))
  have hβ_src_nhds : {v : Euc2 | β (b + v) ∈ e.source} ∈ 𝓝 (0 : Euc2) :=
    (hβ.continuous.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (by simpa [← heq, p] using hp_src))
  obtain ⟨r_b, hr_b, hball_α⟩ := Metric.mem_nhds_iff.mp hα_src_nhds
  obtain ⟨r_c, hr_c, hball_β⟩ := Metric.mem_nhds_iff.mp hβ_src_nhds
  let r_dom : ℝ := min (r_a / 2) (min r_b r_c)
  have hr_dom : 0 < r_dom := lt_min (half_pos hr_a) (lt_min hr_b hr_c)
  let U_box : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) r_dom ×ˢ ball (0 : Euc2) r_dom)
  have hU_box_open : IsOpen U_box := by
    have heq' : U_box = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) r_dom ×ˢ ball (0 : Euc2) r_dom) := by
      ext x; constructor
      · rintro ⟨q, hq, rfl⟩; simpa using hq
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq']
    exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  have hU_box_sub_ball : U_box ⊆ Metric.ball (0 : Euc4) r_a := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [mem_ball_zero_iff] at hu hv ⊢
    have hu' : ‖u‖ < r_a / 2 := lt_of_lt_of_le hu (min_le_left _ _)
    have hv' : ‖v‖ < r_a / 2 := lt_of_lt_of_le hv (min_le_left _ _)
    have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]
  let χ : Euc4 → M := fun z => e.symm (P z)
  let χ_inv : M → Euc4 := fun y => φ.symm (e y)
  let V : Set M := χ '' U_box
  have hP_img_open : IsOpen (P '' U_box) := by
    have heq' : P '' U_box = φ '' U_box := rfl
    rw [heq']
    exact φ.isOpen_image_of_subset_source hU_box_open (fun z hz => (hball_z (hU_box_sub_ball hz)).1)
  have hP_img_sub : P '' U_box ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩; exact (hball_z (hU_box_sub_ball hz)).2.1
  have hV_open : IsOpen V := by
    have heq' : V = e.symm '' (P '' U_box) := (image_comp e.symm P U_box)
    rw [heq']
    exact e.symm.isOpen_image_of_subset_source hP_img_open hP_img_sub
  have h0_box : (0 : Euc4) ∈ U_box :=
    ⟨(0, 0), ⟨mem_ball_self hr_dom, mem_ball_self hr_dom⟩, by apply PiLp.ext; intro i; fin_cases i <;> rfl⟩
  refine ⟨{
    r_dom := r_dom
    hr_dom := hr_dom
    χ := χ
    χ_inv := χ_inv
    V := V
    isOpen_V := hV_open
    mem_V := ⟨0, h0_box, by simp [χ, hP0, e.left_inv hp_src, p]⟩
    mapsTo_χ := fun z hz => ⟨z, hz, rfl⟩
    mapsTo_inv := by
      rintro _ ⟨z, hz, rfl⟩
      have hprop := hball_z (hU_box_sub_ball hz)
      have hinv : χ_inv (χ z) = z := by
        dsimp only [χ_inv, χ]
        rw [e.right_inv hprop.2.1]
        exact φ.left_inv hprop.1
      rw [hinv]; exact hz
    left_inv := fun z hz => by
      have hprop := hball_z (hU_box_sub_ball hz)
      dsimp only [χ_inv, χ]
      rw [e.right_inv hprop.2.1]
      exact φ.left_inv hprop.1
    right_inv := by
      rintro _ ⟨z, hz, rfl⟩
      have hprop := hball_z (hU_box_sub_ball hz)
      dsimp only [χ_inv, χ]
      rw [e.right_inv hprop.2.1]
      change e.symm (P (φ.symm (φ z))) = e.symm (P z)
      rw [φ.left_inv hprop.1]
    contMDiffOn_χ := by
      have hP_box : ContDiffOn ℝ ∞ P U_box :=
        hP_on.mono fun z hz => (hball_z (hU_box_sub_ball hz)).2.2.1
      exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p)).comp hP_box.contMDiffOn
        fun z hz => (hball_z (hU_box_sub_ball hz)).2.1
    contMDiffOn_inv := by
      have hV_sub_src : V ⊆ e.source := by
        rintro _ ⟨z, hz, rfl⟩
        exact e.map_target (hball_z (hU_box_sub_ball hz)).2.1
      have hφ_on : ContDiffOn ℝ ∞ φ.symm (P '' U_box) := by
        rw [hP_img_open.contDiffOn_iff]
        rintro _ ⟨z, hz, rfl⟩
        have hprop := hball_z (hU_box_sub_ball hz)
        have hz_tgt : P z ∈ φ.target := φ.map_source hprop.1
        have hsymm_eq : φ.symm (P z) = z := φ.left_inv hprop.1
        have hz_cd : ContDiffAt ℝ ∞ (φ : Euc4 → Euc4) (φ.symm (P z)) := by
          rw [hsymm_eq]; exact hP_on.contDiffAt (hU_P_open.mem_nhds hprop.2.2.1)
        have hbij_z : Function.Bijective (fderiv ℝ P z) :=
          (bijective_iff_det_ne_zero_A8 _).mpr hprop.2.2.2
        let Lz : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ P z).toLinearMap hbij_z).toContinuousLinearEquiv
        have hz_fd : HasFDerivAt (φ : Euc4 → Euc4) (Lz : Euc4 →L[ℝ] Euc4) (φ.symm (P z)) := by
          rw [hsymm_eq]
          exact ((hP_on.contDiffAt (hU_P_open.mem_nhds hprop.2.2.1)).differentiableAt (by simp)).hasFDerivAt
        exact φ.contDiffAt_symm hz_tgt hz_fd hz_cd
      refine hφ_on.contMDiffOn.comp ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).mono hV_sub_src) ?_
      rintro _ ⟨z, hz, rfl⟩
      have hprop := hball_z (hU_box_sub_ball hz)
      show e (χ z) ∈ P '' U_box
      rw [show e (χ z) = P z from e.right_inv hprop.2.1]
      exact ⟨z, hz, rfl⟩
    sheet1 := fun u hu => by
      have hu_b : u ∈ ball (0 : Euc2) r_b :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu
      have hsrc : α (a + u) ∈ e.source := hball_α hu_b
      dsimp only [χ, P]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_zero, ← heq, add_sub_cancel_right, e.left_inv hsrc]
    sheet2 := fun v hv => by
      have hv_c : v ∈ ball (0 : Euc2) r_c :=
        ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hv
      have hsrc : β (b + v) ∈ e.source := hball_β hv_c
      dsimp only [χ, P]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_zero, add_sub_cancel_left, e.left_inv hsrc]
    orientSign_eq := by
      have hev : (e ∘ χ) =ᶠ[𝓝 (0 : Euc4)] P :=
        Filter.eventually_of_mem (hU_box_open.mem_nhds h0_box) fun z hz =>
          e.right_inv (hball_z (hU_box_sub_ball hz)).2.1
      dsimp only
      rw [hev.fderiv_eq, hP_fd.fderiv]
      dsimp only [manifoldTransverseSign4D, transverseSign]
      congr 1
      change (if 0 < LinearMap.det L_tr.toLinearMap then (1 : ℤ) else -1) =
        if 0 < LinearMap.det L_tr.toLinearMap then 1
        else if LinearMap.det L_tr.toLinearMap < 0 then -1 else 0
      rcases lt_or_gt_of_ne hL_det_ne with hneg | hpos
      · simp [not_lt.mpr hneg.le, hneg]
      · simp [hpos]
  }⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_smooth_path_gl2_pos
#print axioms Poincare4DModern.Core.det_blockUpper_euc4_A8
#print axioms Poincare4DModern.Core.exists_tubular_blend_standard_euc4
#print axioms Poincare4DModern.Core.exists_doublePoint_productChart_4D
