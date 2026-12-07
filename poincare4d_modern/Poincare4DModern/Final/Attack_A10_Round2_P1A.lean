import Poincare4DModern.Core.BKKPR15_16_A4_PreparedObstruction4D
import Poincare4DModern.Core.BKKPR15_16_A3_V3FixedBaseObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4V3FineInput4D
import Poincare4DModern.Core.BKKPR15_16UnconditionalProp16_1And16_2
import Poincare4DModern.Outer.BKKPR20_Step34_CliffordDualsAndDET5D

/-!
# W2-A10 Round 2 Attack — Group 3 (P1A Stage 3/4 Residuals)

Independent compiled refutation of P1A's Round-2 prompt-listed Whitney completion residual
`P1AWhitneyCompletionHyp_fineTorus` (and `P1AWhitneyCompletionHyp_prepared`), together with
the compiled collar-clearance and scale obstructions on `P1AStage4TorusAttachments_v3`.

All exported theorems use strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Final

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section A10P1ARefutation

private abbrev a10R : ℝ := 20

private lemma a10R_pos : (0 : ℝ) < a10R := by norm_num

private lemma coord_abs_le_one_d2 (u : ClosedD2) (k : Fin 2) : |(u : Euc 2) k| ≤ 1 := by
  have h1 : ‖(u : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 u
  have hsq := EuclideanSpace.norm_sq_eq (u : Euc 2)
  rw [Fin.sum_univ_two] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hk : (u : Euc 2) k ^ 2 ≤ 1 := by
    fin_cases k
    · change (u : Euc 2) 0 ^ 2 ≤ 1
      nlinarith [h1, norm_nonneg (u : Euc 2), sq_nonneg ((u : Euc 2) 0), sq_nonneg ((u : Euc 2) 1)]
    · change (u : Euc 2) 1 ^ 2 ≤ 1
      nlinarith [h1, norm_nonneg (u : Euc 2), sq_nonneg ((u : Euc 2) 0), sq_nonneg ((u : Euc 2) 1)]
  rw [← sq_abs] at hk
  nlinarith [abs_nonneg ((u : Euc 2) k)]

private lemma coord_abs_le_one_s2 (y : SphereS2) (k : Fin 3) : |y.1 k| ≤ 1 := by
  have hsq : ‖y.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp y.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hk : y.1 k ^ 2 ≤ 1 := by
    fin_cases k
    · change y.1 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1), sq_nonneg (y.1 2)]
    · change y.1 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1), sq_nonneg (y.1 2)]
    · change y.1 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1), sq_nonneg (y.1 2)]
  rw [← sq_abs] at hk
  nlinarith [abs_nonneg (y.1 k)]

/-! ### Part 1 — Standard Orientation & Determinant Helpers on `Euc4` -/

private def a10Sign0 : ℤ :=
  (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) 0

private lemma a10Sign0_eq_pm_one : a10Sign0 = 1 ∨ a10Sign0 = -1 :=
  (Outer.SmoothOrientation.euclidean 4).chartSign_eq_pm_one
    (OpenPartialHomeomorph.refl Euc4) (IsManifold.chart_mem_maximalAtlas (0 : Euc4)) 0 trivial

private def a10OrientEuc4 : SmoothOrientation4D Euc4 where
  chartSign e p := a10Sign0 * (Outer.SmoothOrientation.euclidean 4).chartSign e p
  chartSign_eq_pm_one e he p hp := by
    rcases a10Sign0_eq_pm_one with h0 | h0 <;>
      rcases (Outer.SmoothOrientation.euclidean 4).chartSign_eq_pm_one e he p hp with h1 | h1 <;>
      simp [h0, h1]
  chartSign_compat e₁ he₁ e₂ he₂ p hp₁ hp₂ := by
    rw [(Outer.SmoothOrientation.euclidean 4).chartSign_compat e₁ he₁ e₂ he₂ p hp₁ hp₂]; ring
  chartSign_locallyConstant e he p hp := by
    filter_upwards [(Outer.SmoothOrientation.euclidean 4).chartSign_locallyConstant e he p hp] with q hq
    exact congrArg (a10Sign0 * ·) hq

private lemma a10OrientEuc4_chartAt_eq_one (p : Euc4) :
    a10OrientEuc4.chartSign (chartAt Euc4 p) p = 1 := by
  have hlc : IsLocallyConstant (fun q : Euc4 =>
      (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) q) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    exact (Outer.SmoothOrientation.euclidean 4).chartSign_locallyConstant
      (OpenPartialHomeomorph.refl Euc4) (IsManifold.chart_mem_maximalAtlas (0 : Euc4)) q trivial
  have hconst : (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) p =
      a10Sign0 := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ p) (mem_univ 0)
  change a10Sign0 *
      (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) p = 1
  rw [hconst]
  rcases a10Sign0_eq_pm_one with h | h <;> simp [h]

private lemma a10_det_eq_matrix_det (L : Euc4 →L[ℝ] Euc4) :
    LinearMap.det L.toLinearMap =
      Matrix.det (fun i j : Fin 4 => (L (EuclideanSpace.single j (1 : ℝ))) i) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1

private lemma a10_projLeft_apply (h : 2 + 2 = 4) (z : Euc4) (a : Fin 2) :
    projLeft h z a = z (Fin.cast h (Fin.castAdd 2 a)) := rfl

private lemma a10_projRight_apply (h : 2 + 2 = 4) (z : Euc4) (b : Fin 2) :
    projRight h z b = z (Fin.cast h (Fin.natAdd 2 b)) := rfl

private lemma a10_hasFDerivAt_bentDiffeoEuc4 (p : Euc4) :
    HasFDerivAt bentDiffeoEuc4
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) +
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)])) p := by
  let c : Fin 4 → (Euc4 →L[ℝ] ℝ) := fun k => EuclideanSpace.proj (𝕜 := ℝ) k
  have heq : bentDiffeoEuc4 = fun z : Euc4 =>
      WithLp.toLp 2 (fun k : Fin 4 => ![z 0, z 1, z 2 + z 1 ^ 2 - 1 / 4, z 3 + z 0] k) := by
    funext z; ext k; fin_cases k <;> simp [bentDiffeoEuc4] <;> ring
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · exact (c 0).hasFDerivAt
  · exact (c 1).hasFDerivAt
  · have h1 := (c 2).hasFDerivAt (x := p)
    have h2 := ((c 1).hasFDerivAt (x := p)).pow 2
    have h3 := (h1.add h2).sub (hasFDerivAt_const (1 / 4 : ℝ) p)
    have hder : c 2 + ((2 : ℕ) • (p 1) ^ (2 - 1)) • c 1 - 0 = c 2 + (2 * p 1) • c 1 := by
      ext w; simp [c]
    exact hder ▸ h3
  · exact (c 3).hasFDerivAt.add (c 0).hasFDerivAt

private lemma a10_det_fderiv_bentDiffeoEuc4 (p : Euc4) :
    LinearMap.det (fderiv ℝ bentDiffeoEuc4 p).toLinearMap = 1 := by
  rw [(a10_hasFDerivAt_bentDiffeoEuc4 p).fderiv, a10_det_eq_matrix_det]
  have hm : (fun i j : Fin 4 =>
      (((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4) +
              (2 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4),
            EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) +
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)]))
        (EuclideanSpace.single j (1 : ℝ))) i) =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 2 * p 1, 1, 0;
         1, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private lemma a10_transverseDiffMap_comp_diffeo (φ : Euc4 → Euc4) (hφ : ContDiff ℝ ∞ φ)
    (α β : Euc 2 → Euc4) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (x y : Euc 2)
    (heq : α x = β y) :
    transverseDiffMap (show 2 + 2 = 4 by norm_num) (φ ∘ α) (φ ∘ β) x y =
      (fderiv ℝ φ (α x)).comp (transverseDiffMap (show 2 + 2 = 4 by norm_num) α β x y) := by
  have hdφ : DifferentiableAt ℝ φ (α x) := hφ.differentiable (by simp) (α x)
  have hdφ' : DifferentiableAt ℝ φ (β y) := heq ▸ hdφ
  have hdα : DifferentiableAt ℝ α x := hα.differentiable (by simp) x
  have hdβ : DifferentiableAt ℝ β y := hβ.differentiable (by simp) y
  ext w
  simp only [transverseDiffMap, ContinuousLinearMap.comp_apply, add_apply,
    fderiv_comp x hdφ hdα, fderiv_comp y hdφ' hdβ, heq]
  rw [map_add]

/-! ### Part 2 — Standard Round Framed Dual 2-Spheres `a10Dual0`, `a10Dual1` -/

private def a10Dual0Ext (p : Euc 3 × Euc 2) : Euc4 :=
  let r : ℝ := 1 + (1 / 64 : ℝ) * p.2 0
  WithLp.toLp 2 ![3 / 2 - r * p.1 2, (1 / 64 : ℝ) * p.2 1,
    (1 / 8 : ℝ) * r * p.1 0, (1 / 8 : ℝ) * r * p.1 1]

private lemma a10_contDiff_dual0Ext : ContDiff ℝ ∞ a10Dual0Ext := by
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hv : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hr : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => 1 + (1 / 64 : ℝ) * p.2 0) :=
    contDiff_const.add (contDiff_const.mul (hv 0))
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const.sub (hr.mul (hx 2))
  · exact contDiff_const.mul (hv 1)
  · exact (contDiff_const.mul hr).mul (hx 0)
  · exact (contDiff_const.mul hr).mul (hx 1)

private lemma a10_dual0Ext_injective_on_prod :
    Function.Injective (fun p : SphereS2 × ClosedD2 => a10Dual0Ext (p.1.1, p.2.1)) := by
  rintro ⟨y₁, v₁⟩ ⟨y₂, v₂⟩ hEq
  have h0 : 3 / 2 - (1 + (1 / 64 : ℝ) * v₁.1 0) * y₁.1 2 =
      3 / 2 - (1 + (1 / 64 : ℝ) * v₂.1 0) * y₂.1 2 := by
    simpa [a10Dual0Ext] using congrArg (fun w : Euc4 => w 0) hEq
  have h1 : (1 / 64 : ℝ) * v₁.1 1 = (1 / 64 : ℝ) * v₂.1 1 := by
    simpa [a10Dual0Ext] using congrArg (fun w : Euc4 => w 1) hEq
  have h2 : (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v₁.1 0) * y₁.1 0 =
      (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v₂.1 0) * y₂.1 0 := by
    simpa [a10Dual0Ext] using congrArg (fun w : Euc4 => w 2) hEq
  have h3 : (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v₁.1 0) * y₁.1 1 =
      (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v₂.1 0) * y₂.1 1 := by
    simpa [a10Dual0Ext] using congrArg (fun w : Euc4 => w 3) hEq
  set r₁ : ℝ := 1 + (1 / 64 : ℝ) * v₁.1 0
  set r₂ : ℝ := 1 + (1 / 64 : ℝ) * v₂.1 0
  have hr₁_pos : 0 < r₁ := by
    have := (abs_le.mp (coord_abs_le_one_d2 v₁ 0)).1; dsimp [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by
    have := (abs_le.mp (coord_abs_le_one_d2 v₂ 0)).1; dsimp [r₂]; linarith
  have hy1_sq : y₁.1 0 ^ 2 + y₁.1 1 ^ 2 + y₁.1 2 ^ 2 = 1 := sphereS2_norm_sq_coords y₁
  have hy2_sq : y₂.1 0 ^ 2 + y₂.1 1 ^ 2 + y₂.1 2 ^ 2 = 1 := sphereS2_norm_sq_coords y₂
  have hc0 : r₁ * y₁.1 0 = r₂ * y₂.1 0 := by linarith
  have hc1 : r₁ * y₁.1 1 = r₂ * y₂.1 1 := by linarith
  have hc2 : r₁ * y₁.1 2 = r₂ * y₂.1 2 := by linarith
  have hsum1 : (r₁ * y₁.1 0) ^ 2 + (r₁ * y₁.1 1) ^ 2 + (r₁ * y₁.1 2) ^ 2 = r₁ ^ 2 := by
    calc (r₁ * y₁.1 0) ^ 2 + (r₁ * y₁.1 1) ^ 2 + (r₁ * y₁.1 2) ^ 2
        = r₁ ^ 2 * (y₁.1 0 ^ 2 + y₁.1 1 ^ 2 + y₁.1 2 ^ 2) := by ring
      _ = r₁ ^ 2 := by rw [hy1_sq, mul_one]
  have hsum2 : (r₂ * y₂.1 0) ^ 2 + (r₂ * y₂.1 1) ^ 2 + (r₂ * y₂.1 2) ^ 2 = r₂ ^ 2 := by
    calc (r₂ * y₂.1 0) ^ 2 + (r₂ * y₂.1 1) ^ 2 + (r₂ * y₂.1 2) ^ 2
        = r₂ ^ 2 * (y₂.1 0 ^ 2 + y₂.1 1 ^ 2 + y₂.1 2 ^ 2) := by ring
      _ = r₂ ^ 2 := by rw [hy2_sq, mul_one]
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by rw [← hsum1, ← hsum2, hc0, hc1, hc2]
  have hr_eq : r₁ = r₂ := by nlinarith
  have hv0 : v₁.1 0 = v₂.1 0 := by dsimp [r₁, r₂] at hr_eq; linarith
  have hv1 : v₁.1 1 = v₂.1 1 := by linarith
  have hy0 : y₁.1 0 = y₂.1 0 := mul_left_cancel₀ hr₁_pos.ne' (hc0.trans (by rw [hr_eq]))
  have hy1 : y₁.1 1 = y₂.1 1 := mul_left_cancel₀ hr₁_pos.ne' (hc1.trans (by rw [hr_eq]))
  have hy2 : y₁.1 2 = y₂.1 2 := mul_left_cancel₀ hr₁_pos.ne' (hc2.trans (by rw [hr_eq]))
  exact Prod.ext (Subtype.ext (by ext k; fin_cases k <;> assumption))
    (Subtype.ext (by ext k; fin_cases k <;> assumption))

private def a10Dual0 : CInfFramedSphere Euc4 (∅ : Set Euc4) where
  framing := ⟨fun p => a10Dual0Ext (p.1.1, p.2.1),
    a10_contDiff_dual0Ext.continuous.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)⟩
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    a10_dual0Ext_injective_on_prod h⟩
  extMap := a10Dual0Ext
  contMDiff_extMap := a10_contDiff_dual0Ext.contMDiff
  extMap_eq _ _ := rfl

private def a10Dual1 : CInfFramedSphere Euc4 (∅ : Set Euc4) where
  framing := ⟨fun p => bentDiffeoEuc4 (a10Dual0.framing p),
    contDiff_bentDiffeoEuc4.continuous.comp a10Dual0.framing.continuous⟩
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    a10_dual0Ext_injective_on_prod (bentDiffeoEuc4_injective h)⟩
  extMap p := bentDiffeoEuc4 (a10Dual0Ext p)
  contMDiff_extMap := (contDiff_bentDiffeoEuc4.comp a10_contDiff_dual0Ext).contMDiff
  extMap_eq _ _ := rfl

private def a10Dual : Fin 2 → CInfFramedSphere Euc4 (∅ : Set Euc4)
  | ⟨0, _⟩ => a10Dual0
  | ⟨1, _⟩ => a10Dual1

private lemma a10Dual0_core_eq (y : SphereS2) :
    a10Dual0.core y = WithLp.toLp 2 ![3 / 2 - y.1 2, (0 : ℝ), (1 / 8 : ℝ) * y.1 0, (1 / 8 : ℝ) * y.1 1] := by
  ext k; fin_cases k <;> simp [a10Dual0, FramedImmersedSphere.core, a10Dual0Ext]

private lemma a10Dual1_core_eq (y : SphereS2) :
    a10Dual1.core y = bentDiffeoEuc4 (a10Dual0.core y) := rfl

private lemma a10Dual_core_injective (i : Fin 2) : Function.Injective (a10Dual i).core := by
  intro x y hEq
  have h0 : a10Dual0.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
      a10Dual0.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    fin_cases i
    · exact hEq
    · exact bentDiffeoEuc4_injective hEq
  exact congrArg Prod.fst (a10_dual0Ext_injective_on_prod h0)

private lemma a10Dual0_bijective_fderiv (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (a10Dual0.framing (x, v)) ∘ sphereLocalFramedMap4D a10Dual0 x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  have hch : chartAt Euc4 (a10Dual0.framing (x, v)) ∘ sphereLocalFramedMap4D a10Dual0 x =
      sphereLocalFramedMap4D a10Dual0 x := rfl
  rw [hch]
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hF_cd : ContDiff ℝ ∞ (sphereLocalFramedMap4D a10Dual0 x) :=
    a10_contDiff_dual0Ext.comp
      ((hσ_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  let yOfW (w : Euc4) : Euc 3 := WithLp.toLp 2 ![8 * w 2, 8 * w 3, 3 / 2 - w 0]
  let rOfW (w : Euc4) : ℝ := ‖yOfW w‖
  let sOfW (w : Euc4) : Euc 3 := (rOfW w)⁻¹ • yOfW w
  let invF (w : Euc4) : Euc4 :=
    let s := sOfW w
    let u : Euc 2 :=
      if 0 ≤ x.1 2 then WithLp.toLp 2 ![s 0 / (1 + s 2), s 1 / (1 + s 2)]
      else WithLp.toLp 2 ![s 0 / (1 - s 2), -(s 1 / (1 - s 2))]
    euc2ProdToEuc4 (u, WithLp.toLp 2 ![64 * (rOfW w - 1), 64 * w 1])
  let w₀ : Euc4 := sphereLocalFramedMap4D a10Dual0 x z₀
  have hσ_x : sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
    unfold sphereLocalParam4D sphereLocalCoord4D
    split_ifs with hx
    · exact sphereS2HemispherePlus_uPlus (by linarith)
    · exact sphereS2HemisphereMinusOriented_uMinus (by linarith)
  have hr₀_pos : 0 < 1 + (1 / 64 : ℝ) * v.1 0 := by
    have := (abs_le.mp (coord_abs_le_one_d2 v 0)).1; linarith
  have hyOfW_eq : ∀ z : Euc4, 0 < 1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0 →
      yOfW (sphereLocalFramedMap4D a10Dual0 x z) =
        (1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0) • sphereLocalParam4D x (euc4ToEuc2Prod z).1 :=
    fun z _ => by
      ext k; fin_cases k <;> simp [yOfW, sphereLocalFramedMap4D, a10Dual0, a10Dual0Ext] <;> ring
  have hσ_norm : ∀ u : Euc 2, ‖sphereLocalParam4D x u‖ = 1 := fun u => by
    unfold sphereLocalParam4D; split_ifs
    · exact mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere u)
    · exact mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinusOriented_mem_sphere u)
  have hrOfW_eq : ∀ z : Euc4, 0 < 1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0 →
      rOfW (sphereLocalFramedMap4D a10Dual0 x z) = 1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0 := by
    intro z hpos
    dsimp [rOfW]
    rw [hyOfW_eq z hpos, norm_smul, hσ_norm, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  have hsOfW_eq : ∀ z : Euc4, 0 < 1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0 →
      sOfW (sphereLocalFramedMap4D a10Dual0 x z) = sphereLocalParam4D x (euc4ToEuc2Prod z).1 := by
    intro z hpos
    dsimp [sOfW]
    rw [hrOfW_eq z hpos, hyOfW_eq z hpos, inv_smul_smul₀ hpos.ne']
  have hinv_left : ∀ᶠ z in 𝓝 z₀, invF (sphereLocalFramedMap4D a10Dual0 x z) = z := by
    have hopen : IsOpen {z : Euc4 | 0 < 1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous))))
    have hz₀_mem : z₀ ∈ {z : Euc4 | 0 < 1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0} := by
      change 0 < 1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).2 0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hr₀_pos
    filter_upwards [hopen.mem_nhds hz₀_mem] with z hz
    dsimp [invF]
    rw [hsOfW_eq z hz, hrOfW_eq z hz]
    have hu_eq : (if 0 ≤ x.1 2 then
          WithLp.toLp 2 ![sphereLocalParam4D x (euc4ToEuc2Prod z).1 0 /
              (1 + sphereLocalParam4D x (euc4ToEuc2Prod z).1 2),
            sphereLocalParam4D x (euc4ToEuc2Prod z).1 1 /
              (1 + sphereLocalParam4D x (euc4ToEuc2Prod z).1 2)]
        else
          WithLp.toLp 2 ![sphereLocalParam4D x (euc4ToEuc2Prod z).1 0 /
              (1 - sphereLocalParam4D x (euc4ToEuc2Prod z).1 2),
            -(sphereLocalParam4D x (euc4ToEuc2Prod z).1 1 /
              (1 - sphereLocalParam4D x (euc4ToEuc2Prod z).1 2))]) =
        (euc4ToEuc2Prod z).1 := by
      split_ifs with hx
      · have hσp : sphereLocalParam4D x (euc4ToEuc2Prod z).1 =
            sphereS2HemispherePlus (euc4ToEuc2Prod z).1 := by simp [sphereLocalParam4D, hx]
        simpa [hσp, sphereUPlus] using sphereUPlus_sphereS2HemispherePlus (euc4ToEuc2Prod z).1
      · have hσm : sphereLocalParam4D x (euc4ToEuc2Prod z).1 =
            sphereS2HemisphereMinusOriented (euc4ToEuc2Prod z).1 := by simp [sphereLocalParam4D, hx]
        simpa [hσm, sphereUMinus] using sphereUMinus_sphereS2HemisphereMinusOriented (euc4ToEuc2Prod z).1
    rw [hu_eq]
    have hv_eq : (WithLp.toLp 2 ![64 * (1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0 - 1),
        64 * (sphereLocalFramedMap4D a10Dual0 x z) 1] : Euc 2) = (euc4ToEuc2Prod z).2 := by
      ext k; fin_cases k
      · change 64 * (1 + (1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 0 - 1) = (euc4ToEuc2Prod z).2 0; ring
      · change 64 * ((1 / 64 : ℝ) * (euc4ToEuc2Prod z).2 1) = (euc4ToEuc2Prod z).2 1; ring
    rw [hv_eq, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hy_cd : ContDiff ℝ ∞ yOfW :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff)
  have hy₀_ne : yOfW w₀ ≠ 0 := by
    have h1 : yOfW w₀ = (1 + (1 / 64 : ℝ) * v.1 0) • x.1 := by
      have hz0 : (euc4ToEuc2Prod z₀) = (sphereLocalCoord4D x, v.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
      have := hyOfW_eq z₀ (by rw [hz0]; exact hr₀_pos)
      simpa [w₀, hz0, hσ_x] using this
    rw [h1]
    exact smul_ne_zero hr₀_pos.ne' (fun h0 => by
      have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      rw [h0, norm_zero] at hn; norm_num at hn)
  have hr_diff : DifferentiableAt ℝ rOfW w₀ :=
    DifferentiableAt.norm ℝ (hy_cd.differentiable (by simp) w₀) hy₀_ne
  have hr₀_ne : rOfW w₀ ≠ 0 := norm_ne_zero_iff.mpr hy₀_ne
  have hs_diff : DifferentiableAt ℝ sOfW w₀ :=
    (hr_diff.inv hr₀_ne).smul (hy_cd.differentiable (by simp) w₀)
  have hs₀_eq : sOfW w₀ = x.1 := by
    have hz0 : (euc4ToEuc2Prod z₀) = (sphereLocalCoord4D x, v.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
    have := hsOfW_eq z₀ (by rw [hz0]; exact hr₀_pos)
    simpa [w₀, hz0, hσ_x] using this
  have hinv_diff : DifferentiableAt ℝ invF w₀ := by
    have hsc0 : DifferentiableAt ℝ (fun w : Euc4 => sOfW w 0) w₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt.comp w₀ hs_diff
    have hsc1 : DifferentiableAt ℝ (fun w : Euc4 => sOfW w 1) w₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt.comp w₀ hs_diff
    have hsc2 : DifferentiableAt ℝ (fun w : Euc4 => sOfW w 2) w₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp w₀ hs_diff
    have hu_diff : DifferentiableAt ℝ (fun w =>
        if 0 ≤ x.1 2 then WithLp.toLp 2 ![sOfW w 0 / (1 + sOfW w 2), sOfW w 1 / (1 + sOfW w 2)]
        else WithLp.toLp 2 ![sOfW w 0 / (1 - sOfW w 2), -(sOfW w 1 / (1 - sOfW w 2))]) w₀ := by
      split_ifs with hx
      · have hden : 1 + sOfW w₀ 2 ≠ 0 := by rw [hs₀_eq]; linarith
        have hinv : DifferentiableAt ℝ (fun w : Euc4 => (1 + sOfW w 2)⁻¹) w₀ :=
          ((hasDerivAt_inv hden).differentiableAt).comp w₀ ((differentiableAt_const (1 : ℝ)).fun_add hsc2)
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp w₀
          (differentiableAt_pi.mpr fun k => ?_)
        fin_cases k
        · have heq : (fun w : Euc4 => sOfW w 0 / (1 + sOfW w 2)) =
              (fun w : Euc4 => sOfW w 0 * (1 + sOfW w 2)⁻¹) := funext fun _ => div_eq_mul_inv _ _
          change DifferentiableAt ℝ (fun w => sOfW w 0 / (1 + sOfW w 2)) w₀
          rw [heq]; exact hsc0.fun_mul hinv
        · have heq : (fun w : Euc4 => sOfW w 1 / (1 + sOfW w 2)) =
              (fun w : Euc4 => sOfW w 1 * (1 + sOfW w 2)⁻¹) := funext fun _ => div_eq_mul_inv _ _
          change DifferentiableAt ℝ (fun w => sOfW w 1 / (1 + sOfW w 2)) w₀
          rw [heq]; exact hsc1.fun_mul hinv
      · have hden : 1 - sOfW w₀ 2 ≠ 0 := by rw [hs₀_eq]; linarith
        have hinv : DifferentiableAt ℝ (fun w : Euc4 => (1 - sOfW w 2)⁻¹) w₀ :=
          ((hasDerivAt_inv hden).differentiableAt).comp w₀ ((differentiableAt_const (1 : ℝ)).fun_sub hsc2)
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp w₀
          (differentiableAt_pi.mpr fun k => ?_)
        fin_cases k
        · have heq : (fun w : Euc4 => sOfW w 0 / (1 - sOfW w 2)) =
              (fun w : Euc4 => sOfW w 0 * (1 - sOfW w 2)⁻¹) := funext fun _ => div_eq_mul_inv _ _
          change DifferentiableAt ℝ (fun w => sOfW w 0 / (1 - sOfW w 2)) w₀
          rw [heq]; exact hsc0.fun_mul hinv
        · have heq : (fun w : Euc4 => -(sOfW w 1 / (1 - sOfW w 2))) =
              (fun w : Euc4 => -(sOfW w 1 * (1 - sOfW w 2)⁻¹)) := funext fun _ => by rw [div_eq_mul_inv]
          change DifferentiableAt ℝ (fun w => -(sOfW w 1 / (1 - sOfW w 2))) w₀
          rw [heq]; exact (hsc1.fun_mul hinv).fun_neg
    have hv_diff : DifferentiableAt ℝ (fun w : Euc4 =>
        (WithLp.toLp 2 ![64 * (rOfW w - 1), 64 * w 1] : Euc 2)) w₀ := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp w₀
        (differentiableAt_pi.mpr fun k => ?_)
      fin_cases k
      · exact (hr_diff.sub (differentiableAt_const (1 : ℝ))).const_mul 64
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt.const_mul 64
    exact (contDiff_euc2ProdToEuc4.differentiable (by simp) _).comp w₀ (hu_diff.prodMk hv_diff)
  have hcomp_id : (fderiv ℝ invF w₀).comp (fderiv ℝ (sphereLocalFramedMap4D a10Dual0 x) z₀) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have h1 := (hinv_diff.hasFDerivAt.comp z₀
      ((hF_cd.differentiable (by simp) z₀).hasFDerivAt)).fderiv
    have h2 : fderiv ℝ (invF ∘ sphereLocalFramedMap4D a10Dual0 x) z₀ = fderiv ℝ id z₀ :=
      Filter.EventuallyEq.fderiv_eq hinv_left
    rw [fderiv_id] at h2
    exact h1.symm.trans h2
  have hinj : Function.Injective (fderiv ℝ (sphereLocalFramedMap4D a10Dual0 x) z₀) := by
    intro a b hab
    have := congrArg (fderiv ℝ invF w₀) hab
    have ha : (fderiv ℝ invF w₀) ((fderiv ℝ (sphereLocalFramedMap4D a10Dual0 x) z₀) a) = a := by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp_id
    have hb : (fderiv ℝ invF w₀) ((fderiv ℝ (sphereLocalFramedMap4D a10Dual0 x) z₀) b) = b := by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp_id
    exact ha.symm.trans (this.trans hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma a10Dual_bijective_fderiv (i : Fin 2) (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((a10Dual i).framing (x, v)) ∘ sphereLocalFramedMap4D (a10Dual i) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  fin_cases i
  · exact a10Dual0_bijective_fderiv x v
  · change Function.Bijective
      (fderiv ℝ (bentDiffeoEuc4 ∘ sphereLocalFramedMap4D a10Dual0 x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
    have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinusOriented
    have hF0_diff : DifferentiableAt ℝ (sphereLocalFramedMap4D a10Dual0 x) z₀ :=
      (a10_contDiff_dual0Ext.comp
        ((hσ_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
          (contDiff_snd.comp contDiff_euc4ToEuc2Prod))).differentiable (by simp) z₀
    have hB_diff : DifferentiableAt ℝ bentDiffeoEuc4 (sphereLocalFramedMap4D a10Dual0 x z₀) :=
      contDiff_bentDiffeoEuc4.differentiable (by simp) _
    rw [fderiv_comp z₀ hB_diff hF0_diff]
    exact (fderiv_bentDiffeoEuc4_bijective _).comp (a10Dual0_bijective_fderiv x v)

/-! ### Part 3 — Exact Intersections, Disjointness & Ball Containment -/

private lemma a10_witnessDisc_subset_ball20 (i : Fin 2) :
    Set.range (witnessDisc i).framing ⊆ Metric.closedBall (0 : Euc4) a10R := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hu0 := abs_le.mp (coord_abs_le_one_d2 p.1 0)
  have hu1 := abs_le.mp (coord_abs_le_one_d2 p.1 1)
  have hv0 := abs_le.mp (coord_abs_le_one_d2 p.2 0)
  have hv1 := abs_le.mp (coord_abs_le_one_d2 p.2 1)
  have hu0_sq : (p.1 : Euc 2) 0 ^ 2 ≤ 1 := by nlinarith only [hu0.1, hu0.2]
  have hu1_sq : (p.1 : Euc 2) 1 ^ 2 ≤ 1 := by nlinarith only [hu1.1, hu1.2]
  have hv0_sq : (p.2 : Euc 2) 0 ^ 2 ≤ 1 := by nlinarith only [hv0.1, hv0.2]
  have hv1_sq : (p.2 : Euc 2) 1 ^ 2 ≤ 1 := by nlinarith only [hv1.1, hv1.2]
  fin_cases i
  · change ‖witnessDisc0.framing p‖ ≤ a10R
    have hsq : ‖witnessDisc0.framing p‖ ^ 2 ≤ a10R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0 : witnessDisc0.framing p 0 = (p.1 : Euc 2) 0 := by
        simp [witnessDisc0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
      have h1 : witnessDisc0.framing p 1 = (p.1 : Euc 2) 1 := by
        simp [witnessDisc0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
      have h2 : witnessDisc0.framing p 2 = (1 / 16 : ℝ) * (p.2 : Euc 2) 0 := by
        simp [witnessDisc0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
      have h3 : witnessDisc0.framing p 3 = (1 / 16 : ℝ) * (p.2 : Euc 2) 1 := by
        simp [witnessDisc0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2, h3, a10R]
      nlinarith only [hu0_sq, hu1_sq, hv0_sq, hv1_sq]
    nlinarith only [hsq, norm_nonneg (witnessDisc0.framing p), a10R_pos]
  · change ‖witnessDisc1.framing p‖ ≤ a10R
    have hsq : ‖witnessDisc1.framing p‖ ^ 2 ≤ a10R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0 : witnessDisc1.framing p 0 = (p.1 : Euc 2) 0 := by
        simp [witnessDisc1, bentDiffeoEuc4, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
      have h1 : witnessDisc1.framing p 1 = (p.1 : Euc 2) 1 := by
        simp [witnessDisc1, bentDiffeoEuc4, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
      have h2 : witnessDisc1.framing p 2 = (p.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0 := by
        simp [witnessDisc1, bentDiffeoEuc4, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
      have h3 : witnessDisc1.framing p 3 = (p.1 : Euc 2) 0 + (1 / 16 : ℝ) * (p.2 : Euc 2) 1 := by
        simp [witnessDisc1, bentDiffeoEuc4, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
      have hb2 : -2 ≤ (p.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0 ∧
          (p.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0 ≤ 2 := by
        constructor <;> nlinarith only [hu1_sq, sq_nonneg ((p.1 : Euc 2) 1), hv0.1, hv0.2]
      have hb3 : -2 ≤ (p.1 : Euc 2) 0 + (1 / 16 : ℝ) * (p.2 : Euc 2) 1 ∧
          (p.1 : Euc 2) 0 + (1 / 16 : ℝ) * (p.2 : Euc 2) 1 ≤ 2 := by
        constructor <;> linarith [hu0.1, hu0.2, hv1.1, hv1.2]
      have hsq2 : ((p.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0) ^ 2 ≤ 4 := by
        nlinarith only [hb2.1, hb2.2]
      have hsq3 : ((p.1 : Euc 2) 0 + (1 / 16 : ℝ) * (p.2 : Euc 2) 1) ^ 2 ≤ 4 := by
        nlinarith only [hb3.1, hb3.2]
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2, h3, a10R]
      linarith
    nlinarith only [hsq, norm_nonneg (witnessDisc1.framing p), a10R_pos]

private lemma a10Dual_subset_ball20 (i : Fin 2) :
    Set.range (a10Dual i).framing ⊆ Metric.closedBall (0 : Euc4) a10R := by
  rintro _ ⟨⟨y, v⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hy0 := abs_le.mp (coord_abs_le_one_s2 y 0)
  have hy1 := abs_le.mp (coord_abs_le_one_s2 y 1)
  have hy2 := abs_le.mp (coord_abs_le_one_s2 y 2)
  have hv0 := abs_le.mp (coord_abs_le_one_d2 v 0)
  have hv1 := abs_le.mp (coord_abs_le_one_d2 v 1)
  have hc0 : -3 ≤ (a10Dual0.framing (y, v)) 0 ∧ (a10Dual0.framing (y, v)) 0 ≤ 3 := by
    change -3 ≤ 3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2 ∧
      3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2 ≤ 3
    constructor <;> nlinarith
  have hc1 : -1 ≤ (a10Dual0.framing (y, v)) 1 ∧ (a10Dual0.framing (y, v)) 1 ≤ 1 := by
    change -1 ≤ (1 / 64 : ℝ) * v.1 1 ∧ (1 / 64 : ℝ) * v.1 1 ≤ 1
    constructor <;> linarith
  have hc2 : -1 ≤ (a10Dual0.framing (y, v)) 2 ∧ (a10Dual0.framing (y, v)) 2 ≤ 1 := by
    change -1 ≤ (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v.1 0) * y.1 0 ∧
      (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v.1 0) * y.1 0 ≤ 1
    constructor <;> nlinarith
  have hc3 : -1 ≤ (a10Dual0.framing (y, v)) 3 ∧ (a10Dual0.framing (y, v)) 3 ≤ 1 := by
    change -1 ≤ (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v.1 0) * y.1 1 ∧
      (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v.1 0) * y.1 1 ≤ 1
    constructor <;> nlinarith
  fin_cases i
  · change ‖a10Dual0.framing (y, v)‖ ≤ a10R
    have hsq : ‖a10Dual0.framing (y, v)‖ ^ 2 ≤ a10R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp [a10R]; nlinarith
    nlinarith [norm_nonneg (a10Dual0.framing (y, v)), a10R_pos]
  · change ‖a10Dual1.framing (y, v)‖ ≤ a10R
    have hsq : ‖a10Dual1.framing (y, v)‖ ^ 2 ≤ a10R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0sq : (a10Dual0.framing (y, v) 0) ^ 2 ≤ 9 := by nlinarith only [hc0.1, hc0.2]
      have h1sq : (a10Dual0.framing (y, v) 1) ^ 2 ≤ 1 := by nlinarith only [hc1.1, hc1.2]
      have hb2 : -2 ≤ a10Dual0.framing (y, v) 1 ^ 2 - 1 / 4 + a10Dual0.framing (y, v) 2 ∧
          a10Dual0.framing (y, v) 1 ^ 2 - 1 / 4 + a10Dual0.framing (y, v) 2 ≤ 2 := by
        constructor <;> nlinarith only [h1sq, sq_nonneg (a10Dual0.framing (y, v) 1), hc2.1, hc2.2]
      have hb3 : -4 ≤ a10Dual0.framing (y, v) 0 + a10Dual0.framing (y, v) 3 ∧
          a10Dual0.framing (y, v) 0 + a10Dual0.framing (y, v) 3 ≤ 4 := by
        constructor <;> linarith [hc0.1, hc0.2, hc3.1, hc3.2]
      have h2sq : (a10Dual0.framing (y, v) 1 ^ 2 - 1 / 4 + a10Dual0.framing (y, v) 2) ^ 2 ≤ 4 := by
        nlinarith only [hb2.1, hb2.2]
      have h3sq : (a10Dual0.framing (y, v) 0 + a10Dual0.framing (y, v) 3) ^ 2 ≤ 16 := by
        nlinarith only [hb3.1, hb3.2]
      have h0 : a10Dual1.framing (y, v) 0 = a10Dual0.framing (y, v) 0 := by simp [a10Dual1, bentDiffeoEuc4]
      have h1 : a10Dual1.framing (y, v) 1 = a10Dual0.framing (y, v) 1 := by simp [a10Dual1, bentDiffeoEuc4]
      have h2 : a10Dual1.framing (y, v) 2 = a10Dual0.framing (y, v) 1 ^ 2 - 1 / 4 + a10Dual0.framing (y, v) 2 := by
        simp [a10Dual1, bentDiffeoEuc4]
      have h3 : a10Dual1.framing (y, v) 3 = a10Dual0.framing (y, v) 0 + a10Dual0.framing (y, v) 3 := by
        simp [a10Dual1, bentDiffeoEuc4]
      simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2, h3, a10R]
      linarith
    nlinarith only [hsq, norm_nonneg (a10Dual1.framing (y, v)), a10R_pos]

private lemma a10_witnessDisc_disjoint_bdy_ne (i j : Fin 2) (hij : i ≠ j) :
    Disjoint (Set.range (witnessDisc i).framing) (Set.range (witnessBoundary j).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have hq' : (witnessDisc i).framing p = (witnessBoundary j).map q := hq.symm
  have hp0 := abs_le.mp (coord_abs_le_one_d2 p.2 0)
  have hp1 := abs_le.mp (coord_abs_le_one_d2 p.2 1)
  have hq0 := abs_le.mp (coord_abs_le_one_d2 q.1.2 0)
  have hq1 := abs_le.mp (coord_abs_le_one_d2 q.1.2 1)
  have hq_norm1 : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
    have h1 : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have h2 : (1 / 16 : ℝ) * (p.2 : Euc 2) 0 =
        (q.1.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 := by
      simpa [witnessDisc, witnessDisc0, witnessBoundary, witnessBoundary1,
        scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 2) hq'
    have h3 : (1 / 16 : ℝ) * (p.2 : Euc 2) 1 =
        (q.1.1 : Euc 2) 0 + (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessDisc, witnessDisc0, witnessBoundary, witnessBoundary1,
        scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 3) hq'
    have hq0_sq : (q.1.1 : Euc 2) 0 ^ 2 ≤ 1 / 64 := by nlinarith
    have hq1_sq : (q.1.1 : Euc 2) 1 ^ 2 ≤ 3 / 8 := by linarith
    linarith
  · have h0 : (p.1 : Euc 2) 0 = (q.1.1 : Euc 2) 0 := by
      simpa [witnessDisc, witnessDisc1, witnessBoundary, witnessBoundary0,
        scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 0) hq'
    have h1 : (p.1 : Euc 2) 1 = (q.1.1 : Euc 2) 1 := by
      simpa [witnessDisc, witnessDisc1, witnessBoundary, witnessBoundary0,
        scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 1) hq'
    have h2 : (p.1 : Euc 2) 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * (p.2 : Euc 2) 0 =
        (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 := by
      simpa [witnessDisc, witnessDisc1, witnessBoundary, witnessBoundary0,
        scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 2) hq'
    have h3 : (p.1 : Euc 2) 0 + (1 / 16 : ℝ) * (p.2 : Euc 2) 1 =
        (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
      simpa [witnessDisc, witnessDisc1, witnessBoundary, witnessBoundary0,
        scaleNorm16CLE, bentDiffeoEuc4, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun v : Euc4 => v 3) hq'
    rw [h0] at h3; rw [h1] at h2
    have hq0_sq : (q.1.1 : Euc 2) 0 ^ 2 ≤ 1 / 64 := by nlinarith
    have hq1_sq : (q.1.1 : Euc 2) 1 ^ 2 ≤ 3 / 8 := by linarith
    linarith
  · exact hij rfl

private lemma a10_witnessDisc_int_disjoint_bdy (i : Fin 2) :
    Disjoint ((witnessDisc i).framing '' handleInterior) (Set.range (witnessBoundary i).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
  have hpeq : p = q.1 := by
    fin_cases i
    · exact isEmbedding_handleToEuc4.injective (scaleNorm16CLE.injective hq.symm)
    · exact isEmbedding_handleToEuc4.injective (scaleNorm16CLE.injective (bentDiffeoEuc4_injective hq.symm))
  have hlt : ‖(p.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp.1
  have heq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpeq] at hlt; linarith

private lemma a10Dual0_framing_bounds (y : SphereS2) (v : ClosedD2) :
    31 / 64 ≤ (a10Dual0.framing (y, v)) 0 ∧ |(a10Dual0.framing (y, v)) 3| ≤ 65 / 512 := by
  have hy1 := abs_le.mp (coord_abs_le_one_s2 y 1)
  have hy2 := abs_le.mp (coord_abs_le_one_s2 y 2)
  have hv0 := abs_le.mp (coord_abs_le_one_d2 v 0)
  constructor
  · change 31 / 64 ≤ 3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2; nlinarith
  · rw [abs_le]
    change -(65 / 512) ≤ (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v.1 0) * y.1 1 ∧
      (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v.1 0) * y.1 1 ≤ 65 / 512
    constructor <;> nlinarith

private lemma a10Dual0_disjoint_witnessBoundary0 :
    Disjoint (Set.range a10Dual0.framing) (Set.range witnessBoundary0.map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨q, hq⟩
  have hq' : a10Dual0.framing (y, v) = witnessBoundary0.map q := hq.symm
  have h0 : 3 / 2 - (1 + (1 / 64 : ℝ) * v.1 0) * y.1 2 = (q.1.1 : Euc 2) 0 := by
    simpa [a10Dual0, a10Dual0Ext, witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4] using
      congrArg (fun w : Euc4 => w 0) hq'
  have h1 : (1 / 64 : ℝ) * v.1 1 = (q.1.1 : Euc 2) 1 := by
    simpa [a10Dual0, a10Dual0Ext, witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4] using
      congrArg (fun w : Euc4 => w 1) hq'
  have h2 : (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v.1 0) * y.1 0 = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 0 := by
    simpa [a10Dual0, a10Dual0Ext, witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4] using
      congrArg (fun w : Euc4 => w 2) hq'
  have h3 : (1 / 8 : ℝ) * (1 + (1 / 64 : ℝ) * v.1 0) * y.1 1 = (1 / 16 : ℝ) * (q.1.2 : Euc 2) 1 := by
    simpa [a10Dual0, a10Dual0Ext, witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4] using
      congrArg (fun w : Euc4 => w 3) hq'
  have hv0 := abs_le.mp (coord_abs_le_one_d2 v 0)
  have hv1 := abs_le.mp (coord_abs_le_one_d2 v 1)
  have hy2_b := abs_le.mp (coord_abs_le_one_s2 y 2)
  have hq_norm1 : (q.1.1 : Euc 2) 0 ^ 2 + (q.1.1 : Euc 2) 1 ^ 2 = 1 := by
    have hn : ‖(q.1.1 : Euc 2)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hq2_le : (q.1.2 : Euc 2) 0 ^ 2 + (q.1.2 : Euc 2) 1 ^ 2 ≤ 1 := by
    have hn : ‖(q.1.2 : Euc 2)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_le_one_of_closedD2 q.1.2, norm_nonneg (q.1.2 : Euc 2)]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simpa [Real.norm_eq_abs, sq_abs] using hn
  have hy_sq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := sphereS2_norm_sq_coords y
  set r : ℝ := 1 + (1 / 64 : ℝ) * v.1 0
  have hr_lo : 63 / 64 ≤ r := by dsimp [r]; linarith
  have hr_hi : r ≤ 65 / 64 := by dsimp [r]; linarith
  have h2' : r * y.1 0 = (1 / 2 : ℝ) * (q.1.2 : Euc 2) 0 := by linarith
  have h3' : r * y.1 1 = (1 / 2 : ℝ) * (q.1.2 : Euc 2) 1 := by linarith
  have hprod : r ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2) ≤ 1 / 4 := by
    have he : r ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2) = (r * y.1 0) ^ 2 + (r * y.1 1) ^ 2 := by ring
    rw [he, h2', h3']; nlinarith
  have hy01_le : y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 / 3 := by
    have hr2 : (63 / 64 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith only [hr_lo]
    have hnn : 0 ≤ y.1 0 ^ 2 + y.1 1 ^ 2 := by positivity
    have hmul : (63 / 64 : ℝ) ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2) ≤ 1 / 4 :=
      le_trans (mul_le_mul_of_nonneg_right hr2 hnn) hprod
    linarith
  have hy2_sq : 2 / 3 ≤ y.1 2 ^ 2 := by linarith only [hy_sq, hy01_le]
  have hq0_sq : 49 / 64 ≤ (q.1.1 : Euc 2) 0 ^ 2 := by
    have hq1_sq : (q.1.1 : Euc 2) 1 ^ 2 ≤ 1 / 4096 := by
      rw [← h1]; nlinarith only [hv1.1, hv1.2]
    linarith only [hq_norm1, hq1_sq]
  have h0' : 3 / 2 - r * y.1 2 = (q.1.1 : Euc 2) 0 := h0
  have hq0_pos : 0 < (q.1.1 : Euc 2) 0 := by
    have hry : r * y.1 2 ≤ 65 / 64 := by nlinarith only [hr_lo, hr_hi, hy2_b.1, hy2_b.2]
    linarith only [h0', hry]
  have hq0_ge : 7 / 8 ≤ (q.1.1 : Euc 2) 0 := by nlinarith only [hq0_sq, hq0_pos]
  have hq0_le : (q.1.1 : Euc 2) 0 ≤ 1 := by nlinarith only [hq_norm1, sq_nonneg ((q.1.1 : Euc 2) 1)]
  rcases le_or_gt 0 (y.1 2) with hy2_nn | hy2_neg
  · have hy2_ge : 4 / 5 ≤ y.1 2 := by nlinarith only [hy2_sq, hy2_nn]
    have hry : (63 / 64 : ℝ) * (4 / 5) ≤ r * y.1 2 := by nlinarith only [hr_lo, hy2_ge]
    linarith only [h0', hq0_ge, hry]
  · have hy2_le : y.1 2 ≤ -(4 / 5) := by nlinarith only [hy2_sq, hy2_neg]
    have hry : r * y.1 2 ≤ (63 / 64 : ℝ) * (-(4 / 5)) := by nlinarith only [hr_lo, hy2_le]
    linarith only [h0', hq0_le, hry]

private lemma a10Dual0_disjoint_witnessDisc1_framing :
    Disjoint (Set.range a10Dual0.framing) (Set.range witnessDisc1.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨p, hp⟩
  have h0 := congrArg (fun w : Euc4 => w 0) hp
  have h3 := congrArg (fun w : Euc4 => w 3) hp
  have hb := a10Dual0_framing_bounds y v
  have hb3 := abs_le.mp hb.2
  have hp1 := abs_le.mp (coord_abs_le_one_d2 p.2 1)
  have hdiff : (witnessDisc1.framing p) 3 - (witnessDisc1.framing p) 0 = (1 / 16 : ℝ) * (p.2 : Euc 2) 1 := by
    simp [witnessDisc1, bentDiffeoEuc4, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
  linarith

private lemma a10Dual1_disjoint_witnessDisc0_framing :
    Disjoint (Set.range a10Dual1.framing) (Set.range witnessDisc0.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨y, v⟩, rfl⟩ ⟨p, hp⟩
  have h3 := congrArg (fun w : Euc4 => w 3) hp
  have hb := a10Dual0_framing_bounds y v
  have hb3 := abs_le.mp hb.2
  have hp1 := abs_le.mp (coord_abs_le_one_d2 p.2 1)
  have h1 : (a10Dual1.framing (y, v)) 3 = (a10Dual0.framing (y, v)) 3 + (a10Dual0.framing (y, v)) 0 := by
    simp [a10Dual1, bentDiffeoEuc4]; ring
  have h2 : (witnessDisc0.framing p) 3 = (1 / 16 : ℝ) * (p.2 : Euc 2) 1 := by
    simp [witnessDisc0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4]
  linarith

private lemma a10Dual0_disjoint_a10Dual1_framing :
    Disjoint (Set.range a10Dual0.framing) (Set.range a10Dual1.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨y₁, v₁⟩, rfl⟩ ⟨⟨y₂, v₂⟩, hEq⟩
  have h3 := congrArg (fun w : Euc4 => w 3) hEq
  have hb1 := abs_le.mp (a10Dual0_framing_bounds y₁ v₁).2
  have hb2 := a10Dual0_framing_bounds y₂ v₂
  have hb2_3 := abs_le.mp hb2.2
  have h1 : (a10Dual1.framing (y₂, v₂)) 3 = (a10Dual0.framing (y₂, v₂)) 3 + (a10Dual0.framing (y₂, v₂)) 0 := by
    simp [a10Dual1, bentDiffeoEuc4]; ring
  linarith

private lemma a10Dual_disjoint_bdy (i j : Fin 2) :
    Disjoint (Set.range (a10Dual i).framing) (Set.range (witnessBoundary j).map) := by
  have hbdy_sub : ∀ k : Fin 2, Set.range (witnessBoundary k).map ⊆ Set.range (witnessDisc k).framing := by
    rintro k _ ⟨q, rfl⟩; exact ⟨q.1, (witnessDisc k).agrees_boundary q⟩
  fin_cases i <;> fin_cases j
  · exact a10Dual0_disjoint_witnessBoundary0
  · exact a10Dual0_disjoint_witnessDisc1_framing.mono_right (hbdy_sub 1)
  · exact a10Dual1_disjoint_witnessDisc0_framing.mono_right (hbdy_sub 0)
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h0 : a10Dual0.framing p = witnessBoundary0.map q := bentDiffeoEuc4_injective hq.symm
    exact Set.disjoint_left.mp a10Dual0_disjoint_witnessBoundary0 ⟨p, rfl⟩ ⟨q, h0.symm⟩

private lemma a10_disc0_inter_dual0_unique (u : ClosedD2) (y : SphereS2) :
    witnessDisc0.core u = a10Dual0.core y ↔ u = witnessHitD2 ∧ y = northPoleS2 := by
  constructor
  · intro hEq
    rw [witnessDisc0_core_eq, a10Dual0_core_eq] at hEq
    have h0 : (u : Euc 2) 0 = 3 / 2 - y.1 2 := by
      simpa [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => w 0) hEq
    have h1 : (u : Euc 2) 1 = 0 := by
      simpa [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] using
        congrArg (fun w : Euc4 => w 1) hEq
    have hy0 : y.1 0 = 0 := by
      have := congrArg (fun w : Euc4 => w 2) hEq
      simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] at this; exact this
    have hy1 : y.1 1 = 0 := by
      have := congrArg (fun w : Euc4 => w 3) hEq
      simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4, euc2ProdToEuc4] at this; exact this
    have hsq := sphereS2_norm_sq_coords y
    have hfac : (y.1 2 - 1) * (y.1 2 + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with hp | hn
    · have hy2 : y.1 2 = 1 := by linarith
      exact ⟨Subtype.ext (by ext k; fin_cases k <;> simp [witnessHitD2] <;> linarith),
        Subtype.ext (by ext k; fin_cases k <;> simp [northPoleS2, hy0, hy1, hy2])⟩
    · have hy2 : y.1 2 = -1 := by linarith
      have hu0 := (abs_le.mp (coord_abs_le_one_d2 u 0)).2
      linarith
  · rintro ⟨rfl, rfl⟩
    rw [witnessDisc0_core_eq, a10Dual0_core_eq]
    ext k; fin_cases k <;>
      simp [modelFlatDiscEuc4, FramedImmersedDisc.core, handleToEuc4,
        euc2ProdToEuc4, witnessHitD2, northPoleS2]
    norm_num

private lemma a10_disc1_inter_dual1_unique (u : ClosedD2) (y : SphereS2) :
    witnessDisc1.core u = a10Dual1.core y ↔ u = witnessHitD2 ∧ y = northPoleS2 := by
  have h1 : witnessDisc1.core u = bentDiffeoEuc4 (witnessDisc0.core u) := by
    rw [witnessDisc1_core_eq, witnessDisc0_core_eq]; rfl
  rw [h1, a10Dual1_core_eq, bentDiffeoEuc4_injective.eq_iff]
  exact a10_disc0_inter_dual0_unique u y

/-! ### Part 4 — Exact Orientation Signs & Transverse Charts -/

private lemma a10_hasFDerivAt_disc0_core (u : Euc 2) :
    HasFDerivAt (discCoreMap4D witnessDisc0)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2), 0, 0])) u := by
  have heq : discCoreMap4D witnessDisc0 = fun z : Euc 2 =>
      WithLp.toLp 2 (fun k : Fin 4 => ![z 0, z 1, (0 : ℝ), 0] k) := by
    funext z; ext k; fin_cases k <;> simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  · exact hasFDerivAt_const 0 u
  · exact hasFDerivAt_const 0 u

private lemma a10_hasFDerivAt_dual0_core_north :
    HasFDerivAt (sphereLocalCoreMap4D a10Dual0 northPoleS2)
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![0, 0,
            (1 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
            (1 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])) (0 : Euc 2) := by
  let c0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let c1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hden_f : HasFDerivAt (fun u : Euc 2 => (1 : ℝ) + u 0 ^ 2 + u 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) (0 : Euc 2) := by
    have h0 := (c0.hasFDerivAt (x := (0 : Euc 2))).pow 2
    have h1 := (c1.hasFDerivAt (x := (0 : Euc 2))).pow 2
    have hsum := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add h0).add h1
    have hder : (0 : Euc 2 →L[ℝ] ℝ) + ((2 : ℕ) • c0 0 ^ (2 - 1)) • c0 + ((2 : ℕ) • c1 0 ^ (2 - 1)) • c1 = 0 := by
      ext w; simp [c0, c1]
    exact hder ▸ hsum
  have hden0 : (1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2 = 1 := by simp
  have hinv_den : HasFDerivAt (fun u : Euc 2 => ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹)
      (0 : Euc 2 →L[ℝ] ℝ) (0 : Euc 2) := by
    have hinv := (hasDerivAt_inv (by rw [hden0]; norm_num)).comp_hasFDerivAt (0 : Euc 2) hden_f
    have hder : (-(((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2) ^ 2)⁻¹) • (0 : Euc 2 →L[ℝ] ℝ) = 0 := by
      ext w; simp
    exact hder ▸ hinv
  have heq : sphereLocalCoreMap4D a10Dual0 northPoleS2 = fun u : Euc 2 =>
      WithLp.toLp 2 (fun k : Fin 4 =>
        ![3 / 2 - (1 - u 0 ^ 2 - u 1 ^ 2) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹,
          (0 : ℝ),
          (1 / 8 : ℝ) * ((2 * u 0) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹),
          (1 / 8 : ℝ) * ((2 * u 1) * ((1 : ℝ) + u 0 ^ 2 + u 1 ^ 2)⁻¹)] k) := by
    funext u; ext k; fin_cases k <;>
      simp [sphereLocalCoreMap4D, sphereLocalParam4D, northPoleS2, a10Dual0, a10Dual0Ext,
        sphereS2HemispherePlus, stereoDenom, div_eq_mul_inv]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp (0 : Euc 2)
    (hasFDerivAt_pi.mpr fun k => ?_)
  fin_cases k
  · have hnum : HasFDerivAt (fun u : Euc 2 => (1 : ℝ) - u 0 ^ 2 - u 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) (0 : Euc 2) := by
      have h0 := (c0.hasFDerivAt (x := (0 : Euc 2))).pow 2
      have h1 := (c1.hasFDerivAt (x := (0 : Euc 2))).pow 2
      have hsub := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub h0).sub h1
      have hder : (0 : Euc 2 →L[ℝ] ℝ) - ((2 : ℕ) • c0 0 ^ (2 - 1)) • c0 - ((2 : ℕ) • c1 0 ^ (2 - 1)) • c1 = 0 := by
        ext w; simp [c0, c1]
      exact hder ▸ hsub
    have hmul := hnum.mul hinv_den
    have hsub := (hasFDerivAt_const (3 / 2 : ℝ) (0 : Euc 2)).sub hmul
    have hder : (0 : Euc 2 →L[ℝ] ℝ) -
        (((1 : ℝ) - (0 : Euc 2) 0 ^ 2 - (0 : Euc 2) 1 ^ 2) • (0 : Euc 2 →L[ℝ] ℝ) +
          ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • (0 : Euc 2 →L[ℝ] ℝ)) = 0 := by
      ext w; simp
    exact hder ▸ hsub
  · exact hasFDerivAt_const (0 : ℝ) (0 : Euc 2)
  · have hnum : HasFDerivAt (fun u : Euc 2 => 2 * u 0) ((2 : ℝ) • c0) (0 : Euc 2) :=
      c0.hasFDerivAt.const_mul 2
    have hmul := (hnum.mul hinv_den).const_mul (1 / 8 : ℝ)
    have hder : (1 / 8 : ℝ) •
        ((2 * (0 : Euc 2) 0) • (0 : Euc 2 →L[ℝ] ℝ) +
          ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • ((2 : ℝ) • c0)) =
        (1 / 4 : ℝ) • c0 := by
      ext w; simp [c0]; ring
    exact hder ▸ hmul
  · have hnum : HasFDerivAt (fun u : Euc 2 => 2 * u 1) ((2 : ℝ) • c1) (0 : Euc 2) :=
      c1.hasFDerivAt.const_mul 2
    have hmul := (hnum.mul hinv_den).const_mul (1 / 8 : ℝ)
    have hder : (1 / 8 : ℝ) •
        ((2 * (0 : Euc 2) 1) • (0 : Euc 2 →L[ℝ] ℝ) +
          ((1 : ℝ) + (0 : Euc 2) 0 ^ 2 + (0 : Euc 2) 1 ^ 2)⁻¹ • ((2 : ℝ) • c1)) =
        (1 / 4 : ℝ) • c1 := by
      ext w; simp [c1]; ring
    exact hder ▸ hmul

private lemma a10_disc0_dual0_det_eq :
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D a10Dual0 northPoleS2)
      witnessHitD2.1 (sphereLocalCoord4D northPoleS2)).toLinearMap = 1 / 16 := by
  have hsc : sphereLocalCoord4D northPoleS2 = 0 := by
    ext k; fin_cases k <;> simp [sphereLocalCoord4D, northPoleS2]
  rw [hsc, a10_det_eq_matrix_det]
  have hf0 := (a10_hasFDerivAt_disc0_core witnessHitD2.1).fderiv
  have hg0 := a10_hasFDerivAt_dual0_core_north.fderiv
  have hm : (fun i j : Fin 4 =>
      ((transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D a10Dual0 northPoleS2)
        witnessHitD2.1 0) (EuclideanSpace.single j (1 : ℝ))) i) =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, 1 / 4, 0;
         0, 0, 0, 1 / 4] := by
    ext i j
    simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, hf0, hg0]
    fin_cases i <;> fin_cases j <;>
      simp [a10_projLeft_apply, a10_projRight_apply, EuclideanSpace.single]
  rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num

private lemma a10_disc_dual_sign_eq_one (i : Fin 2) :
    manifoldTransverseSign4D a10OrientEuc4
      (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a10Dual i) northPoleS2)
      witnessHitD2.1 (sphereLocalCoord4D northPoleS2) = 1 := by
  unfold manifoldTransverseSign4D; dsimp only
  rw [a10OrientEuc4_chartAt_eq_one, one_mul]
  change transverseSign (show 2 + 2 = 4 by norm_num)
    (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a10Dual i) northPoleS2)
    witnessHitD2.1 (sphereLocalCoord4D northPoleS2) = 1
  unfold transverseSign
  fin_cases i
  · change (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D a10Dual0 northPoleS2)
        witnessHitD2.1 (sphereLocalCoord4D northPoleS2)).toLinearMap;
      if 0 < d then 1 else if d < 0 then -1 else 0) = 1
    rw [a10_disc0_dual0_det_eq]; norm_num
  · have hα_cd : ContDiff ℝ ∞ (discCoreMap4D witnessDisc0) :=
      scaleNorm16CLE.contDiff.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const))
    have hβ_cd : ContDiff ℝ ∞ (sphereLocalCoreMap4D a10Dual0 northPoleS2) := by
      have hnp : sphereLocalCoreMap4D a10Dual0 northPoleS2 =
          fun u => a10Dual0Ext (sphereS2HemispherePlus u, 0) := by
        funext u; simp [sphereLocalCoreMap4D, sphereLocalParam4D, northPoleS2, a10Dual0]
      rw [hnp]
      exact a10_contDiff_dual0Ext.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const)
    have hEq0 : discCoreMap4D witnessDisc0 witnessHitD2.1 =
        sphereLocalCoreMap4D a10Dual0 northPoleS2 (sphereLocalCoord4D northPoleS2) := by
      have hsc : sphereLocalCoord4D northPoleS2 = 0 := by
        ext k; fin_cases k <;> simp [sphereLocalCoord4D, northPoleS2]
      rw [hsc]
      ext k; fin_cases k <;>
        simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4, witnessHitD2,
          sphereLocalCoreMap4D, sphereLocalParam4D, northPoleS2, a10Dual0, a10Dual0Ext,
          sphereS2HemispherePlus, stereoDenom]
      norm_num
    have hcomp := a10_transverseDiffMap_comp_diffeo bentDiffeoEuc4 contDiff_bentDiffeoEuc4
      (discCoreMap4D witnessDisc0) (sphereLocalCoreMap4D a10Dual0 northPoleS2)
      hα_cd hβ_cd witnessHitD2.1 (sphereLocalCoord4D northPoleS2) hEq0
    change (let d := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (bentDiffeoEuc4 ∘ discCoreMap4D witnessDisc0)
        (bentDiffeoEuc4 ∘ sphereLocalCoreMap4D a10Dual0 northPoleS2)
        witnessHitD2.1 (sphereLocalCoord4D northPoleS2)).toLinearMap;
      if 0 < d then 1 else if d < 0 then -1 else 0) = 1
    rw [hcomp]
    have hdet : LinearMap.det ((fderiv ℝ bentDiffeoEuc4 (discCoreMap4D witnessDisc0 witnessHitD2.1)).comp
        (transverseDiffMap (show 2 + 2 = 4 by norm_num) (discCoreMap4D witnessDisc0)
          (sphereLocalCoreMap4D a10Dual0 northPoleS2) witnessHitD2.1
          (sphereLocalCoord4D northPoleS2))).toLinearMap = 1 / 16 := by
      change LinearMap.det ((fderiv ℝ bentDiffeoEuc4 (discCoreMap4D witnessDisc0 witnessHitD2.1)).toLinearMap.comp
          (transverseDiffMap (show 2 + 2 = 4 by norm_num) (discCoreMap4D witnessDisc0)
            (sphereLocalCoreMap4D a10Dual0 northPoleS2) witnessHitD2.1
            (sphereLocalCoord4D northPoleS2)).toLinearMap) = 1 / 16
      rw [LinearMap.det_comp, a10_det_fderiv_bentDiffeoEuc4,
        a10_disc0_dual0_det_eq, one_mul]
    rw [hdet]; norm_num

private lemma a10_disc0_disc1_det_at (u : Euc 2) :
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) u u).toLinearMap = -(2 * u 1) := by
  have hf0 := (a10_hasFDerivAt_disc0_core u).fderiv
  have hf1_eq : discCoreMap4D witnessDisc1 = bentDiffeoEuc4 ∘ discCoreMap4D witnessDisc0 := rfl
  have hf1 : fderiv ℝ (discCoreMap4D witnessDisc1) u =
      (fderiv ℝ bentDiffeoEuc4 (discCoreMap4D witnessDisc0 u)).comp
        (fderiv ℝ (discCoreMap4D witnessDisc0) u) := by
    rw [hf1_eq]
    exact fderiv_comp u (contDiff_bentDiffeoEuc4.differentiable (by simp) _)
      ((a10_hasFDerivAt_disc0_core u).differentiableAt)
  have hB := (a10_hasFDerivAt_bentDiffeoEuc4 (discCoreMap4D witnessDisc0 u)).fderiv
  have hu1 : discCoreMap4D witnessDisc0 u 1 = u 1 := by
    simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4]
  rw [a10_det_eq_matrix_det]
  have hm : (fun i j : Fin 4 =>
      ((transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) u u)
        (EuclideanSpace.single j (1 : ℝ))) i) =
      !![1, 0, 1, 0;
         0, 1, 0, 1;
         0, 0, 0, 2 * u 1;
         0, 0, 1, 0] := by
    ext i j
    simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, hf1, hf0, hB, hu1]
    fin_cases i <;> fin_cases j <;>
      simp [a10_projLeft_apply, a10_projRight_apply, EuclideanSpace.single]
  rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private lemma a10_disc1_disc0_det_at (u : Euc 2) :
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) u u).toLinearMap = -(2 * u 1) := by
  have hf0 := (a10_hasFDerivAt_disc0_core u).fderiv
  have hf1_eq : discCoreMap4D witnessDisc1 = bentDiffeoEuc4 ∘ discCoreMap4D witnessDisc0 := rfl
  have hf1 : fderiv ℝ (discCoreMap4D witnessDisc1) u =
      (fderiv ℝ bentDiffeoEuc4 (discCoreMap4D witnessDisc0 u)).comp
        (fderiv ℝ (discCoreMap4D witnessDisc0) u) := by
    rw [hf1_eq]
    exact fderiv_comp u (contDiff_bentDiffeoEuc4.differentiable (by simp) _)
      ((a10_hasFDerivAt_disc0_core u).differentiableAt)
  have hB := (a10_hasFDerivAt_bentDiffeoEuc4 (discCoreMap4D witnessDisc0 u)).fderiv
  have hu1 : discCoreMap4D witnessDisc0 u 1 = u 1 := by
    simp [discCoreMap4D, witnessDisc0, scaleNorm16CLE, euc2ProdToEuc4]
  rw [a10_det_eq_matrix_det]
  have hm : (fun i j : Fin 4 =>
      ((transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) u u)
        (EuclideanSpace.single j (1 : ℝ))) i) =
      !![1, 0, 1, 0;
         0, 1, 0, 1;
         0, 2 * u 1, 0, 0;
         1, 0, 0, 0] := by
    ext i j
    simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply, hf1, hf0, hB, hu1]
    fin_cases i <;> fin_cases j <;>
      simp [a10_projLeft_apply, a10_projRight_apply, EuclideanSpace.single]
  rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

private lemma a10_disc0_disc1_signs :
    manifoldTransverseSign4D a10OrientEuc4 (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1)
        xPosEuc4.1 xPosEuc4.1 = 1 ∧
    manifoldTransverseSign4D a10OrientEuc4 (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1)
        xNegEuc4.1 xNegEuc4.1 = -1 ∧
    manifoldTransverseSign4D a10OrientEuc4 (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0)
        xPosEuc4.1 xPosEuc4.1 = 1 ∧
    manifoldTransverseSign4D a10OrientEuc4 (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0)
        xNegEuc4.1 xNegEuc4.1 = -1 := by
  have hxpos1 : xPosEuc4.1 1 = -(1 / 2 : ℝ) := by simp [xPosEuc4]; ring
  have hxneg1 : xNegEuc4.1 1 = 1 / 2 := by simp [xNegEuc4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold manifoldTransverseSign4D; dsimp only
    rw [a10OrientEuc4_chartAt_eq_one, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) xPosEuc4.1 xPosEuc4.1 = 1
    unfold transverseSign; rw [a10_disc0_disc1_det_at, hxpos1]; norm_num
  · unfold manifoldTransverseSign4D; dsimp only
    rw [a10OrientEuc4_chartAt_eq_one, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc0) (discCoreMap4D witnessDisc1) xNegEuc4.1 xNegEuc4.1 = -1
    unfold transverseSign; rw [a10_disc0_disc1_det_at, hxneg1]; norm_num
  · unfold manifoldTransverseSign4D; dsimp only
    rw [a10OrientEuc4_chartAt_eq_one, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) xPosEuc4.1 xPosEuc4.1 = 1
    unfold transverseSign; rw [a10_disc1_disc0_det_at, hxpos1]; norm_num
  · unfold manifoldTransverseSign4D; dsimp only
    rw [a10OrientEuc4_chartAt_eq_one, one_mul]
    change transverseSign (show 2 + 2 = 4 by norm_num)
      (discCoreMap4D witnessDisc1) (discCoreMap4D witnessDisc0) xNegEuc4.1 xNegEuc4.1 = -1
    unfold transverseSign; rw [a10_disc1_disc0_det_at, hxneg1]; norm_num

private lemma a10_exists_diagChart (δ : ControlRadius) (i : Fin 2) :
    Nonempty (SmoothTransverseChart (shellControlAt a10R) δ
      ((∅ : Set Euc4) ∪ ⋃ l : Fin 2, Set.range (witnessBoundary l).map)
      (Set.range (witnessDisc i).core) (Set.range (a10Dual i).core)
      ((witnessDisc i).core witnessHitD2)) := by
  have hK_cl : IsClosed ((∅ : Set Euc4) ∪ ⋃ l : Fin 2, Set.range (witnessBoundary l).map) := by
    rw [empty_union]
    have hcptAtt : CompactSpace attachingRegion := by
      have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
        isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hsub.isCompact
    exact isClosed_iUnion_of_finite fun l =>
      (isCompact_range (witnessBoundary l).isEmbedding.continuous).isClosed
  have hf_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (witnessDisc i)) OpenD2 :=
    ((witnessDisc i).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (sphereLocalCoreMap4D (a10Dual i) northPoleS2) OpenD2 := by
    have hnp : sphereLocalCoreMap4D (a10Dual i) northPoleS2 =
        fun u => (a10Dual i).extMap (sphereS2HemispherePlus u, 0) := by
      funext u; simp [sphereLocalCoreMap4D, sphereLocalParam4D, northPoleS2]
    rw [hnp]
    exact ((a10Dual i).contMDiff_extMap.comp
      (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff).contMDiffOn
  have hEq_pt : discCoreMap4D (witnessDisc i) witnessHitD2.1 =
      sphereLocalCoreMap4D (a10Dual i) northPoleS2 0 := by
    have h1 : discCoreMap4D (witnessDisc i) witnessHitD2.1 = (witnessDisc i).core witnessHitD2 :=
      (witnessDisc i).extMap_eq (witnessHitD2, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h2 : sphereLocalCoreMap4D (a10Dual i) northPoleS2 0 = (a10Dual i).core northPoleS2 := by
      have hsp : sphereLocalParam4D northPoleS2 0 = northPoleS2.1 := by
        ext k; fin_cases k <;>
          simp [sphereLocalParam4D, northPoleS2, sphereS2HemispherePlus, stereoDenom]
      change (a10Dual i).extMap (sphereLocalParam4D northPoleS2 0, 0) = _
      rw [hsp]; exact (a10Dual i).extMap_eq northPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩
    rw [h1, h2]
    fin_cases i
    · exact (a10_disc0_inter_dual0_unique _ _).mpr ⟨rfl, rfl⟩
    · exact (a10_disc1_inter_dual1_unique _ _).mpr ⟨rfl, rfl⟩
  have hnot_K : discCoreMap4D (witnessDisc i) witnessHitD2.1 ∉
      (∅ : Set Euc4) ∪ ⋃ l : Fin 2, Set.range (witnessBoundary l).map := by
    rw [empty_union, mem_iUnion]
    rintro ⟨l, hl⟩
    have hmem : discCoreMap4D (witnessDisc i) witnessHitD2.1 ∈ Set.range (a10Dual i).framing := by
      rw [hEq_pt]
      have hsp : sphereLocalParam4D northPoleS2 0 = northPoleS2.1 := by
        ext k; fin_cases k <;>
          simp [sphereLocalParam4D, northPoleS2, sphereS2HemispherePlus, stereoDenom]
      refine ⟨(northPoleS2, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
      rw [← (a10Dual i).extMap_eq northPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩]
      change (a10Dual i).extMap (northPoleS2.1, 0) = (a10Dual i).extMap (sphereLocalParam4D northPoleS2 0, 0)
      rw [hsp]
    exact Set.disjoint_left.mp (a10Dual_disjoint_bdy i l) hmem hl
  have htrans : IsManifoldTransverseAt 4
      (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a10Dual i) northPoleS2)
      witnessHitD2.1 0 := by
    have hsc : sphereLocalCoord4D northPoleS2 = 0 := by
      ext k; fin_cases k <;> simp [sphereLocalCoord4D, northPoleS2]
    have hsign := a10_disc_dual_sign_eq_one i
    rw [hsc] at hsign
    unfold manifoldTransverseSign4D at hsign; dsimp only at hsign
    rw [a10OrientEuc4_chartAt_eq_one, one_mul] at hsign
    intro _
    have hne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a10Dual i) northPoleS2)
        witnessHitD2.1 0).toLinearMap ≠ 0 := by
      intro h0
      have : transverseSign (show 2 + 2 = 4 by norm_num)
          (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a10Dual i) northPoleS2)
          witnessHitD2.1 0 = 0 := by unfold transverseSign; simp [h0]
      change transverseSign (show 2 + 2 = 4 by norm_num)
          (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a10Dual i) northPoleS2)
          witnessHitD2.1 0 = 1 at hsign
      omega
    exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) _ _ _ _).mp hne
  obtain ⟨T⟩ := exists_smoothTransverseChart_of_manifold_transverse
    (continuous_shellControlAt a10R) δ hK_cl Metric.isOpen_ball Metric.isOpen_ball
    hf_sm hg_sm witnessHitD2_mem_openD2 (Metric.mem_ball_self zero_lt_one) hEq_pt hnot_K htrans
  have hA_sub : discCoreMap4D (witnessDisc i) '' OpenD2 ⊆ Set.range (witnessDisc i).core := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, Metric.ball_subset_closedBall hu⟩,
      ((witnessDisc i).extMap_eq (⟨u, Metric.ball_subset_closedBall hu⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  have hB_sub : sphereLocalCoreMap4D (a10Dual i) northPoleS2 '' OpenD2 ⊆
      Set.range (a10Dual i).core := by
    rintro _ ⟨u, _, rfl⟩
    have hsp : sphereLocalParam4D northPoleS2 u = sphereS2HemispherePlus u := by
      simp [sphereLocalParam4D, northPoleS2]
    refine ⟨⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩, ?_⟩
    change (a10Dual i).framing (⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩) = sphereLocalCoreMap4D (a10Dual i) northPoleS2 u
    rw [← (a10Dual i).extMap_eq ⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩
        ⟨0, mem_closedBall_self zero_le_one⟩]
    change (a10Dual i).extMap (sphereS2HemispherePlus u, 0) =
      (a10Dual i).extMap (sphereLocalParam4D northPoleS2 u, 0)
    rw [hsp]
  exact ⟨{
    chart := T.chart
    center_eq := by
      rw [T.center_eq]
      exact (witnessDisc i).extMap_eq (witnessHitD2, ⟨0, mem_closedBall_self zero_le_one⟩)
    scale_four := T.scale_four
    imgBall_small := T.imgBall_small
    planeA_subset := T.planeA_subset.trans hA_sub
    planeB_subset := T.planeB_subset.trans hB_sub }⟩

/-! ### Part 5 — Universal Two-Scale Complement `1`-Connectedness (`one_connected_compl_all`) -/

private def a10BdyTube0 (ρ : ℝ) (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) : Euc4 :=
  WithLp.toLp 2 ![(1 + ρ * p.2.1 0) * p.1.1 0, (1 + ρ * p.2.1 0) * p.1.1 1,
    (1 / 16 : ℝ) * p.2.1 1, (1 / 16 : ℝ) * p.2.1 2]

private def a10BdyTube (ρ : ℝ) : Fin 2 → BoundaryS1 × Outer.Q3Open (1 + 1 / 64) → Euc4
  | ⟨0, _⟩ => a10BdyTube0 ρ
  | ⟨1, _⟩ => fun p => bentDiffeoEuc4 (a10BdyTube0 ρ p)

private lemma a10_q3_bounds {w : Euc 3} {R : ℝ} (hw : Outer.q3Gauge w < R) :
    |w 0| < R ∧ w 1 ^ 2 + w 2 ^ 2 < R ^ 2 := by
  have h0 : |w 0| < R := lt_of_le_of_lt (le_max_left _ _) hw
  have h12 : Real.sqrt (w 1 ^ 2 + w 2 ^ 2) < R := lt_of_le_of_lt (le_max_right _ _) hw
  have hsq : w 1 ^ 2 + w 2 ^ 2 < R ^ 2 := by
    have hnn : 0 ≤ w 1 ^ 2 + w 2 ^ 2 := by positivity
    have := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (w 1 ^ 2 + w 2 ^ 2)]
  exact ⟨h0, hsq⟩

private lemma a10_isOpenEmbedding_bdyTube0 {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 16) :
    Topology.IsOpenEmbedding (a10BdyTube0 ρ) := by
  let U : Set Euc4 :=
    {x : Euc4 | |((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - 1) / ρ)| < 1 + 1 / 64 ∧
      Real.sqrt ((16 * x 2) ^ 2 + (16 * x 3) ^ 2) < 1 + 1 / 64}
  have hU_open : IsOpen U := by
    have hc : ∀ k : Fin 4, Continuous (fun x : Euc4 => x k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    refine IsOpen.inter ?_ ?_
    · exact isOpen_lt
        ((((((hc 0).pow 2).add ((hc 1).pow 2)).sqrt.sub continuous_const).div_const ρ).abs)
        continuous_const
    · exact isOpen_lt
        ((((continuous_const.mul (hc 2)).pow 2).add ((continuous_const.mul (hc 3)).pow 2)).sqrt)
        continuous_const
  have hU_pos : ∀ x ∈ U, 0 < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := fun x hx => by
    have habs := abs_lt.mp hx.1
    have hmul : -(1 + 1 / 64 : ℝ) * ρ < Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - 1 := by
      have := (lt_div_iff₀ hρ_pos).mp habs.1; linarith
    nlinarith
  let invFun : U → BoundaryS1 × Outer.Q3Open (1 + 1 / 64) := fun x =>
    let rad := Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2)
    (⟨WithLp.toLp 2 ![x.1 0 / rad, x.1 1 / rad], by
      rw [BoundaryS1, mem_sphere_zero_iff_norm]
      have hrp : 0 < rad := hU_pos x.1 x.2
      have hsq : ‖(WithLp.toLp 2 ![x.1 0 / rad, x.1 1 / rad] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hrad_sq : rad ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hrp.ne']; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x.1 0 / rad, x.1 1 / rad] : Euc 2)]⟩,
     ⟨WithLp.toLp 2 ![(rad - 1) / ρ, 16 * x.1 2, 16 * x.1 3], by
      change Outer.q3Gauge _ < 1 + 1 / 64
      unfold Outer.q3Gauge
      exact max_lt x.2.1 x.2.2⟩)
  have hcont_to : Continuous (a10BdyTube0 ρ) := by
    have hc1 : ∀ k : Fin 2, Continuous (fun p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) => p.1.1 k) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have hc2 : ∀ k : Fin 3, Continuous (fun p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) => p.2.1 k) :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_subtype_val.comp continuous_snd)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun k => ?_)
    fin_cases k
    · exact (continuous_const.add (continuous_const.mul (hc2 0))).mul (hc1 0)
    · exact (continuous_const.add (continuous_const.mul (hc2 0))).mul (hc1 1)
    · exact continuous_const.mul (hc2 1)
    · exact continuous_const.mul (hc2 2)
  have hmaps : ∀ p, a10BdyTube0 ρ p ∈ U := fun p => by
    have hb := a10_q3_bounds p.2.2
    have hrad_pos : 0 < 1 + ρ * p.2.1 0 := by have := (abs_lt.mp hb.1).1; nlinarith
    have hθsq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
      have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hrad_eq : Real.sqrt ((a10BdyTube0 ρ p 0) ^ 2 + (a10BdyTube0 ρ p 1) ^ 2) = 1 + ρ * p.2.1 0 := by
      have h1 : (a10BdyTube0 ρ p 0) ^ 2 + (a10BdyTube0 ρ p 1) ^ 2 = (1 + ρ * p.2.1 0) ^ 2 := by
        simp only [a10BdyTube0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
      rw [h1, Real.sqrt_sq hrad_pos.le]
    refine ⟨?_, ?_⟩
    · rw [hrad_eq]
      have hsimpl : (1 + ρ * p.2.1 0 - 1) / ρ = p.2.1 0 := by field_simp [hρ_pos.ne']; ring
      rw [hsimpl]; exact hb.1
    · have h2 : 16 * a10BdyTube0 ρ p 2 = p.2.1 1 := by simp [a10BdyTube0]
      have h3 : 16 * a10BdyTube0 ρ p 3 = p.2.1 2 := by simp [a10BdyTube0]
      rw [h2, h3]; exact lt_of_le_of_lt (le_max_right _ _) p.2.2
  have hcont_inv : Continuous invFun := by
    have hx : ∀ k : Fin 4, Continuous (fun x : U => x.1 k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
    have hrad : Continuous (fun x : U => Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2)) :=
      (((hx 0).pow 2).add ((hx 1).pow 2)).sqrt
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun k => ?_)) _
      fin_cases k
      · exact (hx 0).div hrad (fun x => (hU_pos x.1 x.2).ne')
      · exact (hx 1).div hrad (fun x => (hU_pos x.1 x.2).ne')
    · refine Continuous.subtype_mk ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun k => ?_)) _
      fin_cases k
      · exact (hrad.sub continuous_const).div_const ρ
      · exact continuous_const.mul (hx 2)
      · exact continuous_const.mul (hx 3)
  let h : (BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) ≃ₜ U :=
    { toFun := fun p => ⟨a10BdyTube0 ρ p, hmaps p⟩
      invFun := invFun
      left_inv := fun p => by
        have hb := a10_q3_bounds p.2.2
        have hrad_pos : 0 < 1 + ρ * p.2.1 0 := by have := (abs_lt.mp hb.1).1; nlinarith
        have hθsq : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 := by
          have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
          simpa [Real.norm_eq_abs, sq_abs] using hn
        have hrad_eq : Real.sqrt ((a10BdyTube0 ρ p 0) ^ 2 + (a10BdyTube0 ρ p 1) ^ 2) = 1 + ρ * p.2.1 0 := by
          have h1 : (a10BdyTube0 ρ p 0) ^ 2 + (a10BdyTube0 ρ p 1) ^ 2 = (1 + ρ * p.2.1 0) ^ 2 := by
            simp only [a10BdyTube0, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
          rw [h1, Real.sqrt_sq hrad_pos.le]
        apply Prod.ext
        · apply Subtype.ext; ext k; fin_cases k
          · change a10BdyTube0 ρ p 0 / Real.sqrt (a10BdyTube0 ρ p 0 ^ 2 + a10BdyTube0 ρ p 1 ^ 2) = p.1.1 0
            rw [hrad_eq]; change (1 + ρ * p.2.1 0) * p.1.1 0 / (1 + ρ * p.2.1 0) = p.1.1 0
            field_simp [hrad_pos.ne']
          · change a10BdyTube0 ρ p 1 / Real.sqrt (a10BdyTube0 ρ p 0 ^ 2 + a10BdyTube0 ρ p 1 ^ 2) = p.1.1 1
            rw [hrad_eq]; change (1 + ρ * p.2.1 0) * p.1.1 1 / (1 + ρ * p.2.1 0) = p.1.1 1
            field_simp [hrad_pos.ne']
        · apply Subtype.ext; ext k; fin_cases k
          · change (Real.sqrt (a10BdyTube0 ρ p 0 ^ 2 + a10BdyTube0 ρ p 1 ^ 2) - 1) / ρ = p.2.1 0
            rw [hrad_eq]; field_simp [hρ_pos.ne']; ring
          · change 16 * ((1 / 16 : ℝ) * p.2.1 1) = p.2.1 1; ring
          · change 16 * ((1 / 16 : ℝ) * p.2.1 2) = p.2.1 2; ring
      right_inv := fun x => by
        apply Subtype.ext
        have hrp : 0 < Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := hU_pos x.1 x.2
        ext k; fin_cases k
        · change (1 + ρ * ((Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) - 1) / ρ)) *
              (x.1 0 / Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2)) = x.1 0
          field_simp [hρ_pos.ne', hrp.ne']; ring
        · change (1 + ρ * ((Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) - 1) / ρ)) *
              (x.1 1 / Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2)) = x.1 1
          field_simp [hρ_pos.ne', hrp.ne']; ring
        · change (1 / 16 : ℝ) * (16 * x.1 2) = x.1 2; ring
        · change (1 / 16 : ℝ) * (16 * x.1 3) = x.1 3; ring
      continuous_toFun := hcont_to.subtype_mk _
      continuous_invFun := hcont_inv }
  exact hU_open.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

private lemma a10_isOpenEmbedding_bdyTube {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 16) (k : Fin 2) :
    Topology.IsOpenEmbedding (a10BdyTube ρ k) := by
  fin_cases k
  · exact a10_isOpenEmbedding_bdyTube0 hρ_pos hρ_le
  · let hB : Euc4 ≃ₜ Euc4 :=
      { toFun := bentDiffeoEuc4
        invFun := bentDiffeoInvEuc4
        left_inv := bentDiffeoInvEuc4_left
        right_inv := bentDiffeoInvEuc4_right
        continuous_toFun := contDiff_bentDiffeoEuc4.continuous
        continuous_invFun := contDiff_bentDiffeoInvEuc4.continuous }
    exact hB.isOpenEmbedding.comp (a10_isOpenEmbedding_bdyTube0 hρ_pos hρ_le)

private lemma a10_bdyTube_pw {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 16) :
    Pairwise (Disjoint on fun k : Fin 2 => Set.range (a10BdyTube ρ k)) := by
  have h01 : Disjoint (Set.range (a10BdyTube0 ρ)) (Set.range (fun p => bentDiffeoEuc4 (a10BdyTube0 ρ p))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hq' : a10BdyTube0 ρ p = bentDiffeoEuc4 (a10BdyTube0 ρ q) := hq.symm
    have hpb := a10_q3_bounds p.2.2
    have hqb := a10_q3_bounds q.2.2
    have h2 : (1 / 16 : ℝ) * p.2.1 1 =
        ((1 + ρ * q.2.1 0) * q.1.1 1) ^ 2 - 1 / 4 + (1 / 16 : ℝ) * q.2.1 1 := by
      simpa [a10BdyTube0, bentDiffeoEuc4] using congrArg (fun w : Euc4 => w 2) hq'
    have h3 : (1 / 16 : ℝ) * p.2.1 2 =
        (1 + ρ * q.2.1 0) * q.1.1 0 + (1 / 16 : ℝ) * q.2.1 2 := by
      simpa [a10BdyTube0, bentDiffeoEuc4] using congrArg (fun w : Euc4 => w 3) hq'
    have hp1 : |p.2.1 1| ≤ 2 := by nlinarith [sq_nonneg (p.2.1 2), sq_abs (p.2.1 1), abs_nonneg (p.2.1 1)]
    have hp2 : |p.2.1 2| ≤ 2 := by nlinarith [sq_nonneg (p.2.1 1), sq_abs (p.2.1 2), abs_nonneg (p.2.1 2)]
    have hq1 : |q.2.1 1| ≤ 2 := by nlinarith [sq_nonneg (q.2.1 2), sq_abs (q.2.1 1), abs_nonneg (q.2.1 1)]
    have hq2 : |q.2.1 2| ≤ 2 := by nlinarith [sq_nonneg (q.2.1 1), sq_abs (q.2.1 2), abs_nonneg (q.2.1 2)]
    set s : ℝ := 1 + ρ * q.2.1 0
    have hs_lo : 7 / 8 ≤ s := by have := (abs_lt.mp hqb.1).1; dsimp [s]; nlinarith
    have hq_sq : q.1.1 0 ^ 2 + q.1.1 1 ^ 2 = 1 := by
      have hn : ‖q.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp q.1.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hp1_le := abs_le.mp hp1; have hp2_le := abs_le.mp hp2
    have hq1_le := abs_le.mp hq1; have hq2_le := abs_le.mp hq2
    have ha0 : |s * q.1.1 0| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> linarith [h3, hp2_le.1, hp2_le.2, hq2_le.1, hq2_le.2]
    have hrad0 : (s * q.1.1 0) ^ 2 ≤ 1 / 16 := by
      have ha0' := abs_le.mp ha0; nlinarith only [ha0'.1, ha0'.2]
    have hrad1 : (s * q.1.1 1) ^ 2 ≤ 1 / 2 := by
      linarith [h2, hp1_le.1, hp1_le.2, hq1_le.1, hq1_le.2]
    have htot : (s * q.1.1 0) ^ 2 + (s * q.1.1 1) ^ 2 = s ^ 2 := by
      calc (s * q.1.1 0) ^ 2 + (s * q.1.1 1) ^ 2 = s ^ 2 * (q.1.1 0 ^ 2 + q.1.1 1 ^ 2) := by ring
        _ = s ^ 2 := by rw [hq_sq, mul_one]
    have hs2 : 49 / 64 ≤ s ^ 2 := by nlinarith only [hs_lo]
    linarith only [hrad0, hrad1, htot, hs2]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h01
  · exact h01.symm
  · exact False.elim (hij rfl)

private lemma a10_bdyTube_subset_ball20 {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 16) (k : Fin 2) :
    Set.range (a10BdyTube ρ k) ⊆ Metric.closedBall (0 : Euc4) a10R := by
  rintro _ ⟨p, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hpb := a10_q3_bounds p.2.2
  have hrad : |1 + ρ * p.2.1 0| ≤ 2 := by
    have := abs_lt.mp hpb.1; rw [abs_le]; constructor <;> nlinarith
  have hθ0 : |p.1.1 0| ≤ 1 := by
    have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    nlinarith [sq_nonneg (p.1.1 1), sq_abs (p.1.1 0), abs_nonneg (p.1.1 0)]
  have hθ1 : |p.1.1 1| ≤ 1 := by
    have hn : ‖p.1.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp p.1.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    nlinarith [sq_nonneg (p.1.1 0), sq_abs (p.1.1 1), abs_nonneg (p.1.1 1)]
  have hp1 : |p.2.1 1| ≤ 2 := by nlinarith [sq_nonneg (p.2.1 2), sq_abs (p.2.1 1), abs_nonneg (p.2.1 1)]
  have hp2 : |p.2.1 2| ≤ 2 := by nlinarith [sq_nonneg (p.2.1 1), sq_abs (p.2.1 2), abs_nonneg (p.2.1 2)]
  have hc0 : |a10BdyTube0 ρ p 0| ≤ 2 := by
    change |(1 + ρ * p.2.1 0) * p.1.1 0| ≤ 2; rw [abs_mul]; nlinarith [abs_nonneg (p.1.1 0)]
  have hc1 : |a10BdyTube0 ρ p 1| ≤ 2 := by
    change |(1 + ρ * p.2.1 0) * p.1.1 1| ≤ 2; rw [abs_mul]; nlinarith [abs_nonneg (p.1.1 1)]
  have hc2 : |a10BdyTube0 ρ p 2| ≤ 1 := by
    change |(1 / 16 : ℝ) * p.2.1 1| ≤ 1; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have hc3 : |a10BdyTube0 ρ p 3| ≤ 1 := by
    change |(1 / 16 : ℝ) * p.2.1 2| ≤ 1; rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  have h0 := abs_le.mp hc0; have h1 := abs_le.mp hc1
  have h2 := abs_le.mp hc2; have h3 := abs_le.mp hc3
  fin_cases k
  · change ‖a10BdyTube0 ρ p‖ ≤ a10R
    have hsq : ‖a10BdyTube0 ρ p‖ ^ 2 ≤ a10R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]; dsimp [a10R]; nlinarith
    nlinarith [norm_nonneg (a10BdyTube0 ρ p), a10R_pos]
  · change ‖bentDiffeoEuc4 (a10BdyTube0 ρ p)‖ ≤ a10R
    have hsq : ‖bentDiffeoEuc4 (a10BdyTube0 ρ p)‖ ^ 2 ≤ a10R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0sq : a10BdyTube0 ρ p 0 ^ 2 ≤ 4 := by nlinarith only [h0.1, h0.2]
      have h1sq : a10BdyTube0 ρ p 1 ^ 2 ≤ 4 := by nlinarith only [h1.1, h1.2]
      have hb2 : -2 ≤ a10BdyTube0 ρ p 1 ^ 2 - 1 / 4 + a10BdyTube0 ρ p 2 ∧
          a10BdyTube0 ρ p 1 ^ 2 - 1 / 4 + a10BdyTube0 ρ p 2 ≤ 5 := by
        constructor <;> nlinarith only [h1sq, sq_nonneg (a10BdyTube0 ρ p 1), h2.1, h2.2]
      have hb3 : -3 ≤ a10BdyTube0 ρ p 0 + a10BdyTube0 ρ p 3 ∧
          a10BdyTube0 ρ p 0 + a10BdyTube0 ρ p 3 ≤ 3 := by
        constructor <;> linarith [h0.1, h0.2, h3.1, h3.2]
      have h2sq : (a10BdyTube0 ρ p 1 ^ 2 - 1 / 4 + a10BdyTube0 ρ p 2) ^ 2 ≤ 25 := by
        nlinarith only [hb2.1, hb2.2]
      have h3sq : (a10BdyTube0 ρ p 0 + a10BdyTube0 ρ p 3) ^ 2 ≤ 9 := by
        nlinarith only [hb3.1, hb3.2]
      have hc0' : bentDiffeoEuc4 (a10BdyTube0 ρ p) 0 = a10BdyTube0 ρ p 0 := by simp [bentDiffeoEuc4]
      have hc1' : bentDiffeoEuc4 (a10BdyTube0 ρ p) 1 = a10BdyTube0 ρ p 1 := by simp [bentDiffeoEuc4]
      have hc2' : bentDiffeoEuc4 (a10BdyTube0 ρ p) 2 = a10BdyTube0 ρ p 1 ^ 2 - 1 / 4 + a10BdyTube0 ρ p 2 := by
        simp [bentDiffeoEuc4]
      have hc3' : bentDiffeoEuc4 (a10BdyTube0 ρ p) 3 = a10BdyTube0 ρ p 0 + a10BdyTube0 ρ p 3 := by
        simp [bentDiffeoEuc4]
      simp only [Real.norm_eq_abs, sq_abs, hc0', hc1', hc2', hc3', a10R]
      linarith
    nlinarith only [hsq, norm_nonneg (bentDiffeoEuc4 (a10BdyTube0 ρ p)), a10R_pos]

private lemma a10_one_connected_compl_all (ρ : ControlRadius) :
    IsDeltaEtaOneConnected
      (fun x : {y : Euc4 // y ∉ (∅ : Set Euc4) ∪ ⋃ i : Fin 2, Set.range (witnessBoundary i).map} =>
        shellControlAt a10R x.1)
      (chainControlRadius ρ 2 (by omega)) ρ := by
  let B : Set Euc4 := (∅ : Set Euc4) ∪ ⋃ i : Fin 2, Set.range (witnessBoundary i).map
  intro γ hγ_small
  let γM : C(BoundaryS1, Euc4) := ⟨fun z => (γ z).1, continuous_subtype_val.comp γ.continuous⟩
  have hγM_small : HasControlDiameter (shellControlAt a10R) (chainControlRadius ρ 2 (by omega))
      (Set.range γM) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hγ_small (γ x) ⟨x, rfl⟩ (γ y) ⟨y, rfl⟩
  obtain ⟨D₀, hD₀_bdy, hD₀_small⟩ :=
    isDeltaOneConnected_shellControlAt a10R a10R_pos (chainControlRadius ρ 2 (by omega)) γM hγM_small
  have hcptAtt : CompactSpace attachingRegion := by
    have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hsub.isCompact
  have hcptS1 : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hB_cpt : IsCompact B := by
    dsimp [B]; rw [empty_union]
    exact isCompact_iUnion fun i => isCompact_range (witnessBoundary i).isEmbedding.continuous
  have hγM_cpt : IsCompact (Set.range γM) := isCompact_range γM.continuous
  have hγM_disj_B : Disjoint (Set.range γM) B := by
    rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hzB; exact (γ z).2 hzB
  obtain ⟨d_gap, hd_gap_pos, hd_gap⟩ : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ Set.range γM, ∀ b ∈ B, d ≤ dist y b := by
    by_cases hBne : B.Nonempty
    · have hneS1 : (Set.range γM).Nonempty := ⟨γM basePointS1, basePointS1, rfl⟩
      obtain ⟨⟨y0, b0⟩, ⟨hy0, hb0⟩, hmin⟩ :=
        (hγM_cpt.prod hB_cpt).exists_isMinOn (hneS1.prod hBne) continuous_dist.continuousOn
      have hne_pt : y0 ≠ b0 := fun h => Set.disjoint_left.mp hγM_disj_B hy0 (h ▸ hb0)
      exact ⟨dist y0 b0, dist_pos.mpr hne_pt, fun y hy b hb => isMinOn_iff.mp hmin (y, b) ⟨hy, hb⟩⟩
    · exact ⟨1, zero_lt_one, fun _ _ b hb => False.elim (hBne ⟨b, hb⟩)⟩
  let ρt : ℝ := min (1 / 16) (d_gap / 16)
  have hρt_pos : 0 < ρt := lt_min (by norm_num) (by positivity)
  have hρt_le : ρt ≤ 1 / 16 := min_le_left _ _
  let Core : Fin 2 → Set Euc4 := fun k =>
    a10BdyTube ρt k '' {p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64) | Outer.q3Gauge p.2.1 ≤ 1}
  have hB_sub_Core : B ⊆ ⋃ k : Fin 2, Core k := by
    rintro x (hx | hx)
    · exact False.elim hx
    · rcases mem_iUnion.mp hx with ⟨i, q, rfl⟩
      let θ : BoundaryS1 := ⟨q.1.1, q.2⟩
      have hv_norm : Real.sqrt ((q.1.2 : Euc 2) 0 ^ 2 + (q.1.2 : Euc 2) 1 ^ 2) ≤ 1 := by
        have h1 := norm_le_one_of_closedD2 q.1.2
        have hsq := EuclideanSpace.norm_sq_eq (q.1.2 : Euc 2)
        rw [Fin.sum_univ_two] at hsq
        simp only [Real.norm_eq_abs, sq_abs] at hsq
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]; exact h1
      let y : Outer.Q3Open (1 + 1 / 64) :=
        ⟨WithLp.toLp 2 ![(0 : ℝ), (q.1.2 : Euc 2) 0, (q.1.2 : Euc 2) 1], by
          change Outer.q3Gauge _ < 1 + 1 / 64
          unfold Outer.q3Gauge
          exact max_lt (by norm_num) (lt_of_le_of_lt hv_norm (by norm_num))⟩
      have hy_le : Outer.q3Gauge y.1 ≤ 1 := by
        unfold Outer.q3Gauge
        exact max_le (by simp [y]) (by simpa [y] using hv_norm)
      refine mem_iUnion.mpr ⟨i, (θ, y), hy_le, ?_⟩
      fin_cases i
      · ext k; fin_cases k <;>
          simp [a10BdyTube, a10BdyTube0, witnessBoundary, witnessBoundary0,
            scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4, θ, y]
      · change bentDiffeoEuc4 (a10BdyTube0 ρt (θ, y)) = witnessBoundary1.map q
        congr 1; ext k; fin_cases k <;>
          simp [a10BdyTube0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4, θ, y]
  have hD₀_bdy_disj : Disjoint (Set.range (fun z : BoundaryS1 => D₀ (boundaryS1ToD2 z)))
      (⋃ k : Fin 2, Core k) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hmem
    change D₀ (boundaryS1ToD2 z) ∈ ⋃ k : Fin 2, Core k at hmem
    rw [hD₀_bdy z] at hmem
    rcases mem_iUnion.mp hmem with ⟨k, ⟨θ, y⟩, hy_le, hEq⟩
    have hy0 : |y.1 0| ≤ 1 := (le_max_left _ _).trans hy_le
    have hy12 : Real.sqrt (y.1 1 ^ 2 + y.1 2 ^ 2) ≤ 1 := (le_max_right _ _).trans hy_le
    have hv_mem : (WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2) ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2)‖ ^ 2 = y.1 1 ^ 2 + y.1 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
      have hle1 : y.1 1 ^ 2 + y.1 2 ^ 2 ≤ 1 := by
        have := Real.sq_sqrt (by positivity : 0 ≤ y.1 1 ^ 2 + y.1 2 ^ 2)
        nlinarith [Real.sqrt_nonneg (y.1 1 ^ 2 + y.1 2 ^ 2)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![y.1 1, y.1 2] : Euc 2)]
    let q : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨WithLp.toLp 2 ![y.1 1, y.1 2], hv_mem⟩), θ.2⟩
    have hdist_ge : d_gap ≤ dist (γM z) ((witnessBoundary k).map q) :=
      hd_gap (γM z) ⟨z, rfl⟩ _ (Or.inr (mem_iUnion.mpr ⟨k, q, rfl⟩))
    have hθsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have hn : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hθ0 : |θ.1 0| ≤ 1 := by nlinarith [sq_nonneg (θ.1 1), sq_abs (θ.1 0), abs_nonneg (θ.1 0)]
    have hθ1 : |θ.1 1| ≤ 1 := by nlinarith [sq_nonneg (θ.1 0), sq_abs (θ.1 1), abs_nonneg (θ.1 1)]
    have hdist_le : dist (a10BdyTube ρt k (θ, y)) ((witnessBoundary k).map q) ≤ 8 * ρt := by
      rw [dist_eq_norm]
      have h0_eq : a10BdyTube0 ρt (θ, y) - witnessBoundary0.map q =
          WithLp.toLp 2 ![ρt * y.1 0 * θ.1 0, ρt * y.1 0 * θ.1 1, 0, 0] := by
        ext m; fin_cases m <;>
          simp [a10BdyTube0, witnessBoundary0, scaleNorm16CLE, handleToEuc4, euc2ProdToEuc4, q, boundaryS1ToD2] <;>
          ring
      have hy0_b := abs_le.mp hy0
      have hy2 : y.1 0 ^ 2 ≤ 1 := by nlinarith only [hy0_b.1, hy0_b.2]
      have hθ0_b := abs_le.mp hθ0
      have hθ1_b := abs_le.mp hθ1
      have hθ02 : θ.1 0 ^ 2 ≤ 1 := by nlinarith only [hθ0_b.1, hθ0_b.2]
      have hθ12 : θ.1 1 ^ 2 ≤ 1 := by nlinarith only [hθ1_b.1, hθ1_b.2]
      fin_cases k
      · change ‖a10BdyTube0 ρt (θ, y) - witnessBoundary0.map q‖ ≤ 8 * ρt
        have hsq : ‖a10BdyTube0 ρt (θ, y) - witnessBoundary0.map q‖ ^ 2 ≤ (8 * ρt) ^ 2 := by
          rw [h0_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          have hsum : (ρt * y.1 0 * θ.1 0) ^ 2 + (ρt * y.1 0 * θ.1 1) ^ 2 + 0 ^ 2 + 0 ^ 2 =
              ρt ^ 2 * y.1 0 ^ 2 * (θ.1 0 ^ 2 + θ.1 1 ^ 2) := by ring
          rw [hsum, hθsq, mul_one]
          nlinarith only [hy2, sq_nonneg ρt]
        nlinarith only [hsq, norm_nonneg (a10BdyTube0 ρt (θ, y) - witnessBoundary0.map q), hρt_pos]
      · change ‖bentDiffeoEuc4 (a10BdyTube0 ρt (θ, y)) - witnessBoundary1.map q‖ ≤ 8 * ρt
        have h1_eq : bentDiffeoEuc4 (a10BdyTube0 ρt (θ, y)) - witnessBoundary1.map q =
            WithLp.toLp 2 ![ρt * y.1 0 * θ.1 0, ρt * y.1 0 * θ.1 1,
              ρt * y.1 0 * (2 + ρt * y.1 0) * θ.1 1 ^ 2, ρt * y.1 0 * θ.1 0] := by
          ext m; fin_cases m <;>
            simp [bentDiffeoEuc4, a10BdyTube0, witnessBoundary1, scaleNorm16CLE,
              handleToEuc4, euc2ProdToEuc4, q, boundaryS1ToD2] <;> ring
        have hsq : ‖bentDiffeoEuc4 (a10BdyTube0 ρt (θ, y)) - witnessBoundary1.map q‖ ^ 2 ≤ (8 * ρt) ^ 2 := by
          rw [h1_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          have h2p_b : 1 ≤ 2 + ρt * y.1 0 ∧ 2 + ρt * y.1 0 ≤ 3 := by
            constructor <;> nlinarith only [hy0_b.1, hy0_b.2, hρt_pos, hρt_le]
          have h2p : (2 + ρt * y.1 0) ^ 2 ≤ 9 := by nlinarith only [h2p_b.1, h2p_b.2]
          have hθ14 : θ.1 1 ^ 4 ≤ 1 := by nlinarith only [hθ12, sq_nonneg (θ.1 1)]
          have hy_θ0 : y.1 0 ^ 2 * θ.1 0 ^ 2 ≤ 1 :=
            le_trans (mul_le_mul hy2 hθ02 (sq_nonneg _) zero_le_one) (by norm_num)
          have hy_θ1 : y.1 0 ^ 2 * θ.1 1 ^ 2 ≤ 1 :=
            le_trans (mul_le_mul hy2 hθ12 (sq_nonneg _) zero_le_one) (by norm_num)
          have h1sq : (ρt * y.1 0 * θ.1 0) ^ 2 ≤ ρt ^ 2 := by
            have he : (ρt * y.1 0 * θ.1 0) ^ 2 = ρt ^ 2 * (y.1 0 ^ 2 * θ.1 0 ^ 2) := by ring
            rw [he]; exact le_trans (mul_le_mul_of_nonneg_left hy_θ0 (sq_nonneg ρt)) (by linarith)
          have h2sq : (ρt * y.1 0 * θ.1 1) ^ 2 ≤ ρt ^ 2 := by
            have he : (ρt * y.1 0 * θ.1 1) ^ 2 = ρt ^ 2 * (y.1 0 ^ 2 * θ.1 1 ^ 2) := by ring
            rw [he]; exact le_trans (mul_le_mul_of_nonneg_left hy_θ1 (sq_nonneg ρt)) (by linarith)
          have h3sq : (ρt * y.1 0 * (2 + ρt * y.1 0) * θ.1 1 ^ 2) ^ 2 ≤ 9 * ρt ^ 2 := by
            have he : (ρt * y.1 0 * (2 + ρt * y.1 0) * θ.1 1 ^ 2) ^ 2 =
                ρt ^ 2 * (y.1 0 ^ 2 * ((2 + ρt * y.1 0) ^ 2 * θ.1 1 ^ 4)) := by ring
            rw [he]
            have hp1 : (2 + ρt * y.1 0) ^ 2 * θ.1 1 ^ 4 ≤ 9 :=
              le_trans (mul_le_mul h2p hθ14 (by positivity) (by norm_num)) (by norm_num)
            have hp2 : y.1 0 ^ 2 * ((2 + ρt * y.1 0) ^ 2 * θ.1 1 ^ 4) ≤ 9 :=
              le_trans (mul_le_mul hy2 hp1 (by positivity) zero_le_one) (by norm_num)
            have hp3 := mul_le_mul_of_nonneg_left hp2 (sq_nonneg ρt)
            linarith only [hp3]
          linarith only [h1sq, h2sq, h3sq, sq_nonneg ρt]
        nlinarith only [hsq, norm_nonneg (bentDiffeoEuc4 (a10BdyTube0 ρt (θ, y)) - witnessBoundary1.map q), hρt_pos]
    rw [← hEq] at hdist_ge
    have hρt_d : ρt ≤ d_gap / 16 := min_le_right _ _
    linarith
  obtain ⟨D₁, hD₁_disj, hD₁_bdy, hD₁_move⟩ :=
    Outer.exists_disc_avoid_codim3_circleTubes_4d (a10BdyTube ρt)
      (a10_isOpenEmbedding_bdyTube hρt_pos hρt_le) (a10_bdyTube_pw hρt_pos hρt_le)
      (locallyFinite_of_finite _) D₀ hD₀_bdy_disj
  have hD₁_avoid : ∀ u : ClosedD2, D₁ u ∉ B := fun u hu =>
    Set.disjoint_left.mp hD₁_disj ⟨u, rfl⟩ (hB_sub_Core hu)
  have hr_eq : ∀ u : ClosedD2, shellControlAt a10R (D₁ u) = shellControlAt a10R (D₀ u) := fun u => by
    rcases hD₁_move u with heq | ⟨k, h0, h1⟩
    · rw [heq]
    · have hm0 := a10_bdyTube_subset_ball20 hρt_pos hρt_le k h0
      have hm1 := a10_bdyTube_subset_ball20 hρt_pos hρt_le k h1
      rw [shellControlAt_eq_zero_of_norm_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hm1),
        shellControlAt_eq_zero_of_norm_le (by simpa [Metric.mem_closedBall, dist_zero_right] using hm0)]
  refine ⟨⟨fun u => ⟨D₁ u, hD₁_avoid u⟩, D₁.continuous.subtype_mk _⟩,
    fun z => Subtype.ext ((hD₁_bdy z).trans (hD₀_bdy z)), ?_⟩
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  change dist (shellControlAt a10R (D₁ u)) (shellControlAt a10R (D₁ v)) < ρ (shellControlAt a10R (D₁ u))
  rw [hr_eq u, hr_eq v]
  exact (hD₀_small (D₀ u) ⟨u, rfl⟩ (D₀ v) ⟨v, rfl⟩).trans_le (chainControlRadius_le_self ρ (by omega) _)

/-! ### Part 6 — Assemble `TwoScaleGenuineSmoothCInfDETInput` & `Stage3CassonGeometricData` -/

set_option maxHeartbeats 800000 in
private def a10DETInput (δ : ControlRadius) :
    TwoScaleGenuineSmoothCInfDETInput (shellControlAt a10R) δ (∅ : Set Euc4) (Fin 2) where
  K_closed := ∅
  isClosed_K_closed := isClosed_empty
  K_closed_subset := Subset.rfl
  orient := a10OrientEuc4
  proper_r := proper_shellControlAt a10R
  continuous_r := continuous_shellControlAt a10R
  boundary := witnessBoundary
  isClosed_K_union_bdy := by
    rw [empty_union]
    have hcptAtt : CompactSpace attachingRegion := by
      have hsub : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
        isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hsub.isCompact
    exact isClosed_iUnion_of_finite fun l =>
      (isCompact_range (witnessBoundary l).isEmbedding.continuous).isClosed
  pairwise_disjoint_boundary := witnessBoundary_pairwise_disjoint
  one_connected_all := fun ρ _ =>
    isDeltaEtaOneConnected_mono (isDeltaOneConnected_shellControlAt a10R a10R_pos
      (chainControlRadius ρ 2 (by omega))) (fun _ => le_rfl) (fun t => chainControlRadius_le_self ρ (by omega) t)
  one_connected_compl_all := fun ρ _ => a10_one_connected_compl_all ρ
  discCInf := witnessDisc
  disc_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ (a10_witnessDisc_subset_ball20 i)
  disc_bijective_fderiv := fun i p => witnessDisc_bijective_fderiv i (handleToEuc4 p)
  disc_dp_open := fun i x y hne hEq => False.elim (hne (by
    fin_cases i
    · exact witnessDisc0_core_injective hEq
    · exact witnessDisc1_core_injective hEq))
  disc_finite_dp := fun i => Set.finite_empty.subset (by
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    exact False.elim (hne (by
      fin_cases i
      · exact witnessDisc0_core_injective hEq
      · exact witnessDisc1_core_injective hEq)))
  disc_disjoint_bdy_ne := a10_witnessDisc_disjoint_bdy_ne
  disc_int_disjoint_bdy := a10_witnessDisc_int_disjoint_bdy
  dualCInf := a10Dual
  dual_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ (a10Dual_subset_ball20 i)
  dual_disjoint_bdy := a10Dual_disjoint_bdy
  dual_bijective_fderiv := a10Dual_bijective_fderiv
  locally_finite := locallyFinite_of_finite _
  diag_dual := fun i =>
    { points := {p : ClosedD2 × SphereS2 | (witnessDisc i).core p.1 = (a10Dual i).core p.2}
      finite := ({(witnessHitD2, northPoleS2)} : Set (ClosedD2 × SphereS2)).toFinite.subset (by
        rintro ⟨u, y⟩ huy
        fin_cases i
        · rcases (a10_disc0_inter_dual0_unique u y).mp huy with ⟨rfl, rfl⟩; rfl
        · rcases (a10_disc1_inter_dual1_unique u y).mp huy with ⟨rfl, rfl⟩; rfl)
      eq_coincidence := rfl
      sign := fun _ => true
      distinguished := ⟨(witnessHitD2, northPoleS2), by
        fin_cases i
        · exact (a10_disc0_inter_dual0_unique _ _).mpr ⟨rfl, rfl⟩
        · exact (a10_disc1_inter_dual1_unique _ _).mpr ⟨rfl, rfl⟩⟩
      distinguished_pos := rfl
      restInvolution := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        fin_cases i
        · rcases (a10_disc0_inter_dual0_unique u y).mp huy with ⟨rfl, rfl⟩; rfl
        · rcases (a10_disc1_inter_dual1_unique u y).mp huy with ⟨rfl, rfl⟩; rfl)
      rest_involutive := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        fin_cases i
        · rcases (a10_disc0_inter_dual0_unique u y).mp huy with ⟨rfl, rfl⟩; rfl
        · rcases (a10_disc1_inter_dual1_unique u y).mp huy with ⟨rfl, rfl⟩; rfl)
      rest_no_fixed := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        fin_cases i
        · rcases (a10_disc0_inter_dual0_unique u y).mp huy with ⟨rfl, rfl⟩; rfl
        · rcases (a10_disc1_inter_dual1_unique u y).mp huy with ⟨rfl, rfl⟩; rfl)
      rest_opposite_sign := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        fin_cases i
        · rcases (a10_disc0_inter_dual0_unique u y).mp huy with ⟨rfl, rfl⟩; rfl
        · rcases (a10_disc1_inter_dual1_unique u y).mp huy with ⟨rfl, rfl⟩; rfl)
      rest_whitney := fun p => False.elim (by
        apply p.2; apply Subtype.ext; rcases p with ⟨⟨⟨u, y⟩, huy⟩, _⟩
        fin_cases i
        · rcases (a10_disc0_inter_dual0_unique u y).mp huy with ⟨rfl, rfl⟩; rfl
        · rcases (a10_disc1_inter_dual1_unique u y).mp huy with ⟨rfl, rfl⟩; rfl) }
  off_diag_trivial := fun i j hij => signedDeltaAlgebraicallyTrivial_of_disjoint (by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact a10Dual1_disjoint_witnessDisc0_framing.symm.mono
        (witnessDisc0.range_core_subset) (a10Dual1.range_core_subset)
    · exact a10Dual0_disjoint_witnessDisc1_framing.symm.mono
        (witnessDisc1.range_core_subset) (a10Dual0.range_core_subset)
    · exact False.elim (hij rfl))
  dual_off_diag_trivial := fun i j hij => signedDeltaAlgebraicallyTrivial_of_disjoint (by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact a10Dual0_disjoint_a10Dual1_framing.mono
        (a10Dual0.range_core_subset) (a10Dual1.range_core_subset)
    · exact a10Dual0_disjoint_a10Dual1_framing.symm.mono
        (a10Dual1.range_core_subset) (a10Dual0.range_core_subset)
    · exact False.elim (hij rfl))
  dual_self_trivial := fun i =>
    { finite_self := Set.finite_empty.subset (by
        rintro ⟨x, y⟩ ⟨hne, hEq⟩; exact False.elim (hne (a10Dual_core_injective i hEq)))
      sign := fun p => False.elim (p.2.1 (a10Dual_core_injective i p.2.2))
      inv := fun p => False.elim (p.2.1 (a10Dual_core_injective i p.2.2))
      involutive := fun p => False.elim (p.2.1 (a10Dual_core_injective i p.2.2))
      no_fixed := fun p => False.elim (p.2.1 (a10Dual_core_injective i p.2.2))
      opposite_sign := fun p => False.elim (p.2.1 (a10Dual_core_injective i p.2.2))
      controlled_whitney := fun p => False.elim (p.2.1 (a10Dual_core_injective i p.2.2)) }
  diag_sign_eq := fun i p => by
    rcases p with ⟨⟨u, y⟩, huy⟩
    have hp : u = witnessHitD2 ∧ y = northPoleS2 := by
      fin_cases i
      · exact (a10_disc0_inter_dual0_unique u y).mp huy
      · exact (a10_disc1_inter_dual1_unique u y).mp huy
    rcases hp with ⟨rfl, rfl⟩
    change signToInt true = manifoldTransverseSign4D a10OrientEuc4
      (discCoreMap4D (witnessDisc i)) (sphereLocalCoreMap4D (a10Dual i) northPoleS2)
      witnessHitD2.1 (sphereLocalCoord4D northPoleS2)
    rw [a10_disc_dual_sign_eq_one i]; rfl
  off_diag_sign_eq := fun _ _ _ p => False.elim p.2
  dual_off_diag_sign_eq := fun _ _ _ p => False.elim p.2
  dual_self_sign_eq := fun i p => False.elim (p.2.1 (a10Dual_core_injective i p.2.2))
  diag_charts := fun i p =>
    let hp1 : p.1.1 = witnessHitD2 := by
      rcases p with ⟨⟨u, y⟩, huy⟩
      fin_cases i
      · exact ((a10_disc0_inter_dual0_unique u y).mp huy).1
      · exact ((a10_disc1_inter_dual1_unique u y).mp huy).1
    let T := Classical.choice (a10_exists_diagChart δ i)
    { chart := T.chart
      center_eq := by rw [T.center_eq, hp1]
      scale_four := T.scale_four
      imgBall_small := T.imgBall_small
      planeA_subset := T.planeA_subset
      planeB_subset := T.planeB_subset }
  off_diag_charts := fun _ _ _ p => False.elim p.2
  dual_off_diag_charts := fun _ _ _ p => False.elim p.2
  dual_self_charts := fun i p => False.elim (p.2.1 (a10Dual_core_injective i p.2.2))

set_option maxHeartbeats 800000 in
private def a10CassonData (δ_geom δ_casson : ControlRadius) :
    Stage3CassonGeometricData (a10DETInput δ_geom) δ_casson where
  F := witnessDisc
  G := a10Dual
  F_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ_casson (a10_witnessDisc_subset_ball20 i)
  G_small := fun i => hasControlDiameter_shellControlAt_of_subset_closedBall δ_casson (a10Dual_subset_ball20 i)
  FG_lf := locallyFinite_of_finite _
  F_int_disj_bdy := a10_witnessDisc_int_disjoint_bdy
  F_disj_bdy_ne := a10_witnessDisc_disjoint_bdy_ne
  G_disj_bdy := a10Dual_disjoint_bdy
  F_bij := fun i p => witnessDisc_bijective_fderiv i (handleToEuc4 p)
  G_bij := a10Dual_bijective_fderiv
  F_dp_open := fun i x y hne hEq => False.elim (hne (by
    fin_cases i
    · exact witnessDisc0_core_injective hEq
    · exact witnessDisc1_core_injective hEq))
  diag := fun i => ⟨witnessHitD2, northPoleS2, by
    fin_cases i
    · exact (a10_disc0_inter_dual0_unique _ _).mpr ⟨rfl, rfl⟩
    · exact (a10_disc1_inter_dual1_unique _ _).mpr ⟨rfl, rfl⟩⟩
  diag_unique := fun i x₁ x₂ u₁ u₂ h1 h2 => by
    fin_cases i
    · rcases (a10_disc0_inter_dual0_unique x₁ u₁).mp h1 with ⟨rfl, rfl⟩
      rcases (a10_disc0_inter_dual0_unique x₂ u₂).mp h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rcases (a10_disc1_inter_dual1_unique x₁ u₁).mp h1 with ⟨rfl, rfl⟩
      rcases (a10_disc1_inter_dual1_unique x₂ u₂).mp h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  off_diag := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact a10Dual1_disjoint_witnessDisc0_framing.symm.mono
        witnessDisc0.range_core_subset a10Dual1.range_core_subset
    · exact a10Dual0_disjoint_witnessDisc1_framing.symm.mono
        witnessDisc1.range_core_subset a10Dual0.range_core_subset
    · exact False.elim (hij rfl)
  FG_transv := fun i j x u hEq => by
    fin_cases i <;> fin_cases j
    · rcases (a10_disc0_inter_dual0_unique x u).mp hEq with ⟨rfl, rfl⟩
      change manifoldTransverseSign4D a10OrientEuc4 (discCoreMap4D (witnessDisc 0))
        (sphereLocalCoreMap4D (a10Dual 0) northPoleS2) witnessHitD2.1 (sphereLocalCoord4D northPoleS2) ≠ 0
      rw [a10_disc_dual_sign_eq_one 0]; norm_num
    · exact False.elim (Set.disjoint_left.mp
        (a10Dual1_disjoint_witnessDisc0_framing.symm.mono witnessDisc0.range_core_subset a10Dual1.range_core_subset)
        ⟨x, rfl⟩ ⟨u, hEq.symm⟩)
    · exact False.elim (Set.disjoint_left.mp
        (a10Dual0_disjoint_witnessDisc1_framing.symm.mono witnessDisc1.range_core_subset a10Dual0.range_core_subset)
        ⟨x, rfl⟩ ⟨u, hEq.symm⟩)
    · rcases (a10_disc1_inter_dual1_unique x u).mp hEq with ⟨rfl, rfl⟩
      change manifoldTransverseSign4D a10OrientEuc4 (discCoreMap4D (witnessDisc 1))
        (sphereLocalCoreMap4D (a10Dual 1) northPoleS2) witnessHitD2.1 (sphereLocalCoord4D northPoleS2) ≠ 0
      rw [a10_disc_dual_sign_eq_one 1]; norm_num
  FF_ne_balanced := fun i j hij => by
    have hpair : ∀ (sgn : ClosedD2 × ClosedD2 → ℤ),
        sgn (xPosEuc4, xPosEuc4) = 1 → sgn (xNegEuc4, xNegEuc4) = -1 →
        IsAlgebraicallyBalanced
          ({(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} : Set (ClosedD2 × ClosedD2)) sgn := by
      intro sgn hpos hneg
      refine ⟨Set.toFinite _, ?_, ⟨?_⟩⟩
      · rintro p (rfl | rfl)
        · exact Or.inl hpos
        · exact Or.inr hneg
      · exact
          { toFun := fun _ => ⟨(xNegEuc4, xNegEuc4), Or.inr rfl, hneg⟩
            invFun := fun _ => ⟨(xPosEuc4, xPosEuc4), Or.inl rfl, hpos⟩
            left_inv := fun ⟨p, hp, hs⟩ => by
              apply Subtype.ext
              rcases hp with rfl | rfl
              · rfl
              · rw [hneg] at hs; norm_num at hs
            right_inv := fun ⟨p, hp, hs⟩ => by
              apply Subtype.ext
              rcases hp with rfl | rfl
              · rw [hpos] at hs; norm_num at hs
              · rfl }
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · have hset : {p : ClosedD2 × ClosedD2 | (witnessDisc 0).core p.1 = (witnessDisc 1).core p.2} =
          {(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} := by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        exact witnessDisc0_inter_witnessDisc1_exact x y
      change IsAlgebraicallyBalanced {p : ClosedD2 × ClosedD2 | (witnessDisc 0).core p.1 = (witnessDisc 1).core p.2} _
      rw [hset]
      exact hpair _ a10_disc0_disc1_signs.1 a10_disc0_disc1_signs.2.1
    · have hset : {p : ClosedD2 × ClosedD2 | (witnessDisc 1).core p.1 = (witnessDisc 0).core p.2} =
          {(xPosEuc4, xPosEuc4), (xNegEuc4, xNegEuc4)} := by
        ext ⟨x, y⟩
        constructor
        · intro h
          rcases (witnessDisc0_inter_witnessDisc1_exact y x).mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ((witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)).symm
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ((witnessDisc0_inter_witnessDisc1_exact xNegEuc4 xNegEuc4).mpr (Or.inr ⟨rfl, rfl⟩)).symm
      change IsAlgebraicallyBalanced {p : ClosedD2 × ClosedD2 | (witnessDisc 1).core p.1 = (witnessDisc 0).core p.2} _
      rw [hset]
      exact hpair _ a10_disc0_disc1_signs.2.2.1 a10_disc0_disc1_signs.2.2.2
    · exact False.elim (hij rfl)
  FF_self_balanced := fun i => by
    have hemp : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (witnessDisc i).core p.1 = (witnessDisc i).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hne hEq; exact hne (by fin_cases i; exact witnessDisc0_core_injective hEq; exact witnessDisc1_core_injective hEq)
    change IsAlgebraicallyBalanced {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (witnessDisc i).core p.1 = (witnessDisc i).core p.2} _
    rw [hemp]; exact IsAlgebraicallyBalanced.empty _
  GG_ne_balanced := fun i j hij => by
    have hemp : {p : SphereS2 × SphereS2 | (a10Dual i).core p.1 = (a10Dual j).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hEq
      have hdisj := a10Dual0_disjoint_a10Dual1_framing.mono a10Dual0.range_core_subset a10Dual1.range_core_subset
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact Set.disjoint_left.mp hdisj ⟨x, rfl⟩ ⟨y, hEq.symm⟩
      · exact Set.disjoint_left.mp hdisj ⟨y, rfl⟩ ⟨x, hEq⟩
      · exact hij rfl
    rw [hemp]; exact IsAlgebraicallyBalanced.empty _
  GG_self_balanced := fun i => by
    have hemp : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (a10Dual i).core p.1 = (a10Dual i).core p.2} = ∅ := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hne hEq; exact hne (a10Dual_core_injective i hEq)
    rw [hemp]; exact IsAlgebraicallyBalanced.empty _
  no_triple := fun a b c hab hac hbc hEq_ab hEq_ac => by
    have hhit_ne_dp : ∀ x : ClosedD2, x = xPosEuc4 ∨ x = xNegEuc4 → x ≠ witnessHitD2 := fun x hx hEq => by
      rcases hx with rfl | rfl
      · have := congrArg (fun u : ClosedD2 => (u : Euc 2) 0) hEq; simp [xPosEuc4, witnessHitD2] at this
      · have := congrArg (fun u : ClosedD2 => (u : Euc 2) 0) hEq; simp [xNegEuc4, witnessHitD2] at this
    have hF0_ne_G1 : ∀ u y, witnessDisc0.core u ≠ a10Dual1.core y := fun u y h =>
      Set.disjoint_left.mp (a10Dual1_disjoint_witnessDisc0_framing.symm.mono
        witnessDisc0.range_core_subset a10Dual1.range_core_subset) ⟨u, rfl⟩ ⟨y, h.symm⟩
    have hF1_ne_G0 : ∀ u y, witnessDisc1.core u ≠ a10Dual0.core y := fun u y h =>
      Set.disjoint_left.mp (a10Dual0_disjoint_witnessDisc1_framing.symm.mono
        witnessDisc1.range_core_subset a10Dual0.range_core_subset) ⟨u, rfl⟩ ⟨y, h.symm⟩
    have hG0_ne_G1 : ∀ y₁ y₂, a10Dual0.core y₁ ≠ a10Dual1.core y₂ := fun y₁ y₂ h =>
      Set.disjoint_left.mp (a10Dual0_disjoint_a10Dual1_framing.mono
        a10Dual0.range_core_subset a10Dual1.range_core_subset) ⟨y₁, rfl⟩ ⟨y₂, h.symm⟩
    have hF0F1_G0 : ∀ u₀ u₁ y₀, witnessDisc0.core u₀ = witnessDisc1.core u₁ →
        witnessDisc0.core u₀ ≠ a10Dual0.core y₀ := fun u₀ u₁ y₀ h01 h0g => by
      have hhit := ((a10_disc0_inter_dual0_unique u₀ y₀).mp h0g).1
      rcases (witnessDisc0_inter_witnessDisc1_exact u₀ u₁).mp h01 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hhit_ne_dp xPosEuc4 (Or.inl rfl) hhit
      · exact hhit_ne_dp xNegEuc4 (Or.inr rfl) hhit
    have hF0F1_G1 : ∀ u₀ u₁ y₁, witnessDisc0.core u₀ = witnessDisc1.core u₁ →
        witnessDisc0.core u₀ ≠ a10Dual1.core y₁ := fun u₀ _ y₁ _ => hF0_ne_G1 u₀ y₁
    rcases a with ⟨ia, xa⟩ | ⟨ia, ya⟩ <;> rcases b with ⟨ib, xb⟩ | ⟨ib, yb⟩ <;>
      rcases c with ⟨ic, xc⟩ | ⟨ic, yc⟩ <;>
      simp only [sheetCore] at hEq_ab hEq_ac <;>
      fin_cases ia <;> fin_cases ib <;> fin_cases ic
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ab)))
    · exact hac (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ac)))
    · exact hbc (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective (hEq_ab.symm.trans hEq_ac))))
    · exact hbc (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective (hEq_ab.symm.trans hEq_ac))))
    · exact hac (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ac)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ab)))
    · exact hF0F1_G0 xa xb yc hEq_ab hEq_ac
    · exact hF0F1_G1 xa xb yc hEq_ab hEq_ac
    · exact hF1_ne_G0 xa yc hEq_ac
    · exact hF0F1_G1 xb xa yc hEq_ab.symm (hEq_ab.symm.trans hEq_ac)
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ab)))
    · exact hab (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ab)))
    · exact hac (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective hEq_ac)))
    · exact hF0F1_G0 xa xc yb hEq_ac hEq_ab
    · exact hF0_ne_G1 xa yb hEq_ab
    · exact hF0_ne_G1 xa yb hEq_ab
    · exact hF1_ne_G0 xa yb hEq_ab
    · exact hF1_ne_G0 xa yb hEq_ab
    · exact hF0F1_G1 xc xa yb hEq_ac.symm (hEq_ac.symm.trans hEq_ab)
    · exact hac (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective hEq_ac)))
    · exact hbc (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 0 (hEq_ab.symm.trans hEq_ac))))
    · exact hG0_ne_G1 yb yc (hEq_ab.symm.trans hEq_ac)
    · exact hF0_ne_G1 xa yb hEq_ab
    · exact hF0_ne_G1 xa yb hEq_ab
    · exact hF1_ne_G0 xa yb hEq_ab
    · exact hF1_ne_G0 xa yb hEq_ab
    · exact hG0_ne_G1 yc yb (hEq_ac.symm.trans hEq_ab)
    · exact hbc (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 1 (hEq_ab.symm.trans hEq_ac))))
    · exact hbc (congrArg Sum.inl (Prod.ext rfl (witnessDisc0_core_injective (hEq_ab.symm.trans hEq_ac))))
    · exact hF0F1_G0 xb xc ya (hEq_ab.symm.trans hEq_ac) hEq_ab.symm
    · exact hF1_ne_G0 xb ya hEq_ab.symm
    · exact hF1_ne_G0 xb ya hEq_ab.symm
    · exact hF0_ne_G1 xb ya hEq_ab.symm
    · exact hF0_ne_G1 xb ya hEq_ab.symm
    · exact hF0F1_G1 xc xb ya (hEq_ac.symm.trans hEq_ab) hEq_ac.symm
    · exact hbc (congrArg Sum.inl (Prod.ext rfl (witnessDisc1_core_injective (hEq_ab.symm.trans hEq_ac))))
    · exact hac (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 0 hEq_ac)))
    · exact hG0_ne_G1 ya yc hEq_ac
    · exact hF1_ne_G0 xb ya hEq_ab.symm
    · exact hF1_ne_G0 xb ya hEq_ab.symm
    · exact hF0_ne_G1 xb ya hEq_ab.symm
    · exact hF0_ne_G1 xb ya hEq_ab.symm
    · exact hG0_ne_G1 yc ya hEq_ac.symm
    · exact hac (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 1 hEq_ac)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 0 hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 0 hEq_ab)))
    · exact hG0_ne_G1 ya yb hEq_ab
    · exact hG0_ne_G1 ya yb hEq_ab
    · exact hG0_ne_G1 yb ya hEq_ab.symm
    · exact hG0_ne_G1 yb ya hEq_ab.symm
    · exact hab (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 1 hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 1 hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 0 hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 0 hEq_ab)))
    · exact hG0_ne_G1 ya yb hEq_ab
    · exact hG0_ne_G1 ya yb hEq_ab
    · exact hG0_ne_G1 yb ya hEq_ab.symm
    · exact hG0_ne_G1 yb ya hEq_ab.symm
    · exact hab (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 1 hEq_ab)))
    · exact hab (congrArg Sum.inr (Prod.ext rfl (a10Dual_core_injective 1 hEq_ab)))

end A10P1ARefutation

/-! ### Part 7 — Exported Refutation & Obstruction Theorems -/

/-- **DEFECT 1 (Compiled Refutation)**: `P1AWhitneyCompletionHyp_fineTorus` is **FALSE** as typed. -/
theorem p1aWhitneyCompletionHyp_fineTorus_false_A10 :
    ¬ P1AWhitneyCompletionHyp_fineTorus := by
  intro hW
  let η : ControlRadius := constControlRadius 1 one_pos
  let P := a10DETInput (p1aPreparedGeometricRadius η)
  let A := a10CassonData (p1aPreparedGeometricRadius η) (p1aPreparedCassonRadius η)
  obtain ⟨Q, hF_eq, _⟩ := hW η P A
  have hdisj := preparedStage3Output_disjoint_distinct_disc_cores Q (by decide : (0 : Fin 2) ≠ 1)
  have h0 : (Q.S.F' 0).core xPosEuc4 = (witnessDisc 0).core xPosEuc4 :=
    congrArg (fun f : C(ClosedD2, Euc4) => f xPosEuc4) (hF_eq 0)
  have h1 : (Q.S.F' 1).core xPosEuc4 = (witnessDisc 1).core xPosEuc4 :=
    congrArg (fun f : C(ClosedD2, Euc4) => f xPosEuc4) (hF_eq 1)
  have hhit : (witnessDisc 0).core xPosEuc4 = (witnessDisc 1).core xPosEuc4 :=
    (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)
  exact Set.disjoint_left.mp hdisj ⟨xPosEuc4, h0⟩ ⟨xPosEuc4, h1.trans hhit.symm⟩

/-- **Corollary**: The earlier `P1AWhitneyCompletionHyp_prepared` is likewise **FALSE** as typed. -/
theorem p1aWhitneyCompletionHyp_prepared_false_A10 :
    ¬ P1AWhitneyCompletionHyp_prepared := by
  intro hW
  let η : ControlRadius := constControlRadius 1 one_pos
  let P := a10DETInput (p1aGeometricRadius η)
  let A := a10CassonData (p1aGeometricRadius η) (p1aCassonRadius η)
  obtain ⟨Q, hF_eq, _⟩ := hW η P A
  have hdisj := preparedStage3Output_disjoint_distinct_disc_cores Q (by decide : (0 : Fin 2) ≠ 1)
  have h0 : (Q.S.F' 0).core xPosEuc4 = (witnessDisc 0).core xPosEuc4 :=
    congrArg (fun f : C(ClosedD2, Euc4) => f xPosEuc4) (hF_eq 0)
  have h1 : (Q.S.F' 1).core xPosEuc4 = (witnessDisc 1).core xPosEuc4 :=
    congrArg (fun f : C(ClosedD2, Euc4) => f xPosEuc4) (hF_eq 1)
  have hhit : (witnessDisc 0).core xPosEuc4 = (witnessDisc 1).core xPosEuc4 :=
    (witnessDisc0_inter_witnessDisc1_exact xPosEuc4 xPosEuc4).mpr (Or.inl ⟨rfl, rfl⟩)
  exact Set.disjoint_left.mp hdisj ⟨xPosEuc4, h0⟩ ⟨xPosEuc4, h1.trans hhit.symm⟩

/-- **DEFECT 2 (Compiled Obstruction Summary for `P1AStage4TorusAttachments_v3`)**:
Any inhabitant of `P1AStage4TorusAttachments_v3` forces uncertified own/foreign collar clearance
on every retained Whitney core, while the `p1aFineStage3Radius` scale ladder fails the Stage 4
meridional-piping budget. -/
theorem p1aStage4TorusAttachments_v3_obstructions_A10 :
    (∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
      (Q : P1APreparedStage3Output η_fill P)
      (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
      (a : Q.S.κ → ℝ) (_ha : ∀ k, Q.BandReady k (a k)),
      P1AStage4TorusAttachments_v3 →
      let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
      ∃ (δ : ∀ k : Q.S.κ, (C k).Sizes),
        (∀ k (x : ClosedD2), (∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖) →
          ‖(x : Euc 2)‖ < 1 →
          (Q.S.whitney k).core x ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
        (∀ k l, k ≠ l → ∀ (x : ClosedD2),
          (∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(x : Euc 2) - (C k).u j‖) →
          (Q.S.whitney k).core x ∉ Set.range (Q.S.outerCollar l).collarMap)) ∧
    (∀ (η_fill : ControlRadius) (t : HalfLine),
      ¬ (p1aFineStage3Radius η_fill t ≤
          chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 5 (by omega) t)) := by
  refine ⟨?_, p1aFineStage3Radius_not_le_stage4PipingBudget_A3⟩
  intro η_fill M _ _ _ _ r K ι P Q hCross hAway a ha hV3
  exact stage4_v3_requires_collar_clearance_A3 hV3 Q hCross hAway a ha

#print axioms Poincare4DModern.Final.p1aWhitneyCompletionHyp_fineTorus_false_A10
#print axioms Poincare4DModern.Final.p1aWhitneyCompletionHyp_prepared_false_A10
#print axioms Poincare4DModern.Final.p1aStage4TorusAttachments_v3_obstructions_A10

end Poincare4DModern.Final
