import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_Attack_DualDisj_Winding4D

/-!
# AGY #58 — `Fin 3` Linking Casson Model (Part 1: Framed Discs, Dual Spheres, & Regularity)

Constructs the concrete 4D smooth framed disc/dual-sphere triple `(atkDisc, atkDual)` on `Euc4`
with control radius `shellControlAt 250`:
- `i = 0, 1`: `witnessDisc0`, `witnessDisc1` (intersecting transversely at `{xPosEuc4, xNegEuc4}`
  with signs `+1, -1`) and round dual 2-spheres `atkDual0`, `atkDual1`.
- `i = 2`: linking dual 2-sphere `atkDual2` (`{x₁ = 1/4, x₀² + (x₂ + 100)² + x₃² = (999/10)²}`)
  with exact core range `{x | swarmW12LinkMap x = 0}`, pierced once transversely at its south pole
  `(0, 1/4, -1999/10, 0)` by the flat dual disc `atkDisc2`.

All declarations use strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

abbrev atkR : ℝ := 250

lemma atkR_pos : (0 : ℝ) < atkR := by norm_num

lemma atk_coord_abs_le_one_d2 (u : ClosedD2) (k : Fin 2) : |(u : Euc 2) k| ≤ 1 := by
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

lemma atk_coord_abs_le_one_s2 (y : SphereS2) (k : Fin 3) : |y.1 k| ≤ 1 := by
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

/-! ## Section 1: Standard Orientation & Determinant Helpers on `Euc4` -/

private def atkSign0 : ℤ :=
  (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) 0

private lemma atkSign0_eq_pm_one : atkSign0 = 1 ∨ atkSign0 = -1 :=
  (Outer.SmoothOrientation.euclidean 4).chartSign_eq_pm_one
    (OpenPartialHomeomorph.refl Euc4) (IsManifold.chart_mem_maximalAtlas (0 : Euc4)) 0 trivial

def atkOrientEuc4 : SmoothOrientation4D Euc4 where
  chartSign e p := atkSign0 * (Outer.SmoothOrientation.euclidean 4).chartSign e p
  chartSign_eq_pm_one e he p hp := by
    rcases atkSign0_eq_pm_one with h0 | h0 <;>
      rcases (Outer.SmoothOrientation.euclidean 4).chartSign_eq_pm_one e he p hp with h1 | h1 <;>
      simp [h0, h1]
  chartSign_compat e₁ he₁ e₂ he₂ p hp₁ hp₂ := by
    rw [(Outer.SmoothOrientation.euclidean 4).chartSign_compat e₁ he₁ e₂ he₂ p hp₁ hp₂]; ring
  chartSign_locallyConstant e he p hp := by
    filter_upwards [(Outer.SmoothOrientation.euclidean 4).chartSign_locallyConstant e he p hp] with q hq
    exact congrArg (atkSign0 * ·) hq

lemma atkOrientEuc4_chartAt_eq_one (p : Euc4) :
    atkOrientEuc4.chartSign (chartAt Euc4 p) p = 1 := by
  have hlc : IsLocallyConstant (fun q : Euc4 =>
      (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) q) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q
    exact (Outer.SmoothOrientation.euclidean 4).chartSign_locallyConstant
      (OpenPartialHomeomorph.refl Euc4) (IsManifold.chart_mem_maximalAtlas (0 : Euc4)) q trivial
  have hconst : (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) p =
      atkSign0 := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ p) (mem_univ 0)
  change atkSign0 *
      (Outer.SmoothOrientation.euclidean 4).chartSign (OpenPartialHomeomorph.refl Euc4) p = 1
  rw [hconst]
  rcases atkSign0_eq_pm_one with h | h <;> simp [h]

lemma atk_det_eq_matrix_det (L : Euc4 →L[ℝ] Euc4) :
    LinearMap.det L.toLinearMap =
      Matrix.det (fun i j : Fin 4 => (L (EuclideanSpace.single j (1 : ℝ))) i) := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1

lemma atk_hasFDerivAt_bentDiffeoEuc4 (p : Euc4) :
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

lemma atk_det_fderiv_bentDiffeoEuc4 (p : Euc4) :
    LinearMap.det (fderiv ℝ bentDiffeoEuc4 p).toLinearMap = 1 := by
  rw [(atk_hasFDerivAt_bentDiffeoEuc4 p).fderiv, atk_det_eq_matrix_det]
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
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 2 * p 1, 1, 0; 1, 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hm, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

lemma atk_transverseDiffMap_comp_diffeo (φ : Euc4 → Euc4) (hφ : ContDiff ℝ ∞ φ)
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

/-! ## Section 2: Unified Smooth Round Framed 2-Sphere Builder -/

/-- Standard framed round 2-sphere in `Euc4` with normal thickness `ρ ∈ (0, 1/64]`. -/
def atkStdSphereExt (ρ : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  let r : ℝ := 1 + ρ * p.2 0
  WithLp.toLp 2 ![r * p.1 0, ρ * p.2 1, r * p.1 2, r * p.1 1]

lemma atk_contDiff_stdSphereExt (ρ : ℝ) : ContDiff ℝ ∞ (atkStdSphereExt ρ) := by
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hv : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hr : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => 1 + ρ * p.2 0) :=
    contDiff_const.add (contDiff_const.mul (hv 0))
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hr.mul (hx 0)
  · exact contDiff_const.mul (hv 1)
  · exact hr.mul (hx 2)
  · exact hr.mul (hx 1)

lemma atk_stdSphereExt_injective {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 64) :
    Function.Injective (fun p : SphereS2 × ClosedD2 => atkStdSphereExt ρ (p.1.1, p.2.1)) := by
  rintro ⟨y₁, v₁⟩ ⟨y₂, v₂⟩ hEq
  have h0 : (1 + ρ * v₁.1 0) * y₁.1 0 = (1 + ρ * v₂.1 0) * y₂.1 0 := by
    simpa [atkStdSphereExt] using congrArg (fun w : Euc4 => w 0) hEq
  have h1 : ρ * v₁.1 1 = ρ * v₂.1 1 := by
    simpa [atkStdSphereExt] using congrArg (fun w : Euc4 => w 1) hEq
  have h2 : (1 + ρ * v₁.1 0) * y₁.1 2 = (1 + ρ * v₂.1 0) * y₂.1 2 := by
    simpa [atkStdSphereExt] using congrArg (fun w : Euc4 => w 2) hEq
  have h3 : (1 + ρ * v₁.1 0) * y₁.1 1 = (1 + ρ * v₂.1 0) * y₂.1 1 := by
    simpa [atkStdSphereExt] using congrArg (fun w : Euc4 => w 3) hEq
  set r₁ : ℝ := 1 + ρ * v₁.1 0
  set r₂ : ℝ := 1 + ρ * v₂.1 0
  have hr₁_pos : 0 < r₁ := by
    have := (abs_le.mp (atk_coord_abs_le_one_d2 v₁ 0)).1; dsimp [r₁]; nlinarith
  have hr₂_pos : 0 < r₂ := by
    have := (abs_le.mp (atk_coord_abs_le_one_d2 v₂ 0)).1; dsimp [r₂]; nlinarith
  have hy1_sq := sphereS2_norm_sq_coords y₁
  have hy2_sq := sphereS2_norm_sq_coords y₂
  have hsum1 : (r₁ * y₁.1 0) ^ 2 + (r₁ * y₁.1 1) ^ 2 + (r₁ * y₁.1 2) ^ 2 = r₁ ^ 2 := by
    calc _ = r₁ ^ 2 * (y₁.1 0 ^ 2 + y₁.1 1 ^ 2 + y₁.1 2 ^ 2) := by ring
      _ = r₁ ^ 2 := by rw [hy1_sq, mul_one]
  have hsum2 : (r₂ * y₂.1 0) ^ 2 + (r₂ * y₂.1 1) ^ 2 + (r₂ * y₂.1 2) ^ 2 = r₂ ^ 2 := by
    calc _ = r₂ ^ 2 * (y₂.1 0 ^ 2 + y₂.1 1 ^ 2 + y₂.1 2 ^ 2) := by ring
      _ = r₂ ^ 2 := by rw [hy2_sq, mul_one]
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by rw [← hsum1, ← hsum2, h0, h3, h2]
  have hr_eq : r₁ = r₂ := by nlinarith
  have hv0 : v₁.1 0 = v₂.1 0 := mul_left_cancel₀ hρ.ne' (by dsimp [r₁, r₂] at hr_eq; linarith)
  have hv1 : v₁.1 1 = v₂.1 1 := mul_left_cancel₀ hρ.ne' h1
  have hy0 : y₁.1 0 = y₂.1 0 := mul_left_cancel₀ hr₁_pos.ne' (h0.trans (by rw [hr_eq]))
  have hy1 : y₁.1 1 = y₂.1 1 := mul_left_cancel₀ hr₁_pos.ne' (h3.trans (by rw [hr_eq]))
  have hy2 : y₁.1 2 = y₂.1 2 := mul_left_cancel₀ hr₁_pos.ne' (h2.trans (by rw [hr_eq]))
  exact Prod.ext (Subtype.ext (by ext k; fin_cases k <;> assumption))
    (Subtype.ext (by ext k; fin_cases k <;> assumption))

def atkStdSphere (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 64) : CInfFramedSphere Euc4 (∅ : Set Euc4) where
  framing := ⟨fun p => atkStdSphereExt ρ (p.1.1, p.2.1),
    (atk_contDiff_stdSphereExt ρ).continuous.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)⟩
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    atk_stdSphereExt_injective hρ hρ1 h⟩
  extMap := atkStdSphereExt ρ
  contMDiff_extMap := (atk_contDiff_stdSphereExt ρ).contMDiff
  extMap_eq _ _ := rfl

lemma atk_stdSphere_bijective_fderiv {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 64)
    (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hF_cd : ContDiff ℝ ∞ (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x) :=
    (atk_contDiff_stdSphereExt ρ).comp
      ((hσ_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  let yOfW (w : Euc4) : Euc 3 := WithLp.toLp 2 ![w 0, w 3, w 2]
  let rOfW (w : Euc4) : ℝ := ‖yOfW w‖
  let sOfW (w : Euc4) : Euc 3 := (rOfW w)⁻¹ • yOfW w
  let invF (w : Euc4) : Euc4 :=
    let s := sOfW w
    let u : Euc 2 :=
      if 0 ≤ x.1 2 then WithLp.toLp 2 ![s 0 / (1 + s 2), s 1 / (1 + s 2)]
      else WithLp.toLp 2 ![s 0 / (1 - s 2), -(s 1 / (1 - s 2))]
    euc2ProdToEuc4 (u, WithLp.toLp 2 ![(rOfW w - 1) / ρ, w 1 / ρ])
  let w₀ : Euc4 := sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x z₀
  have hσ_x : sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 := by
    unfold sphereLocalParam4D sphereLocalCoord4D
    split_ifs with hx
    · exact sphereS2HemispherePlus_uPlus (by linarith)
    · exact sphereS2HemisphereMinusOriented_uMinus (by linarith)
  have hr₀_pos : 0 < 1 + ρ * v.1 0 := by
    have := (abs_le.mp (atk_coord_abs_le_one_d2 v 0)).1; nlinarith
  have hyOfW_eq : ∀ z : Euc4, 0 < 1 + ρ * (euc4ToEuc2Prod z).2 0 →
      yOfW (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x z) =
        (1 + ρ * (euc4ToEuc2Prod z).2 0) • sphereLocalParam4D x (euc4ToEuc2Prod z).1 :=
    fun z _ => by
      ext k; fin_cases k <;> simp [yOfW, sphereLocalFramedMap4D, atkStdSphere, atkStdSphereExt]
  have hσ_norm : ∀ u : Euc 2, ‖sphereLocalParam4D x u‖ = 1 := fun u => by
    unfold sphereLocalParam4D; split_ifs
    · exact mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere u)
    · exact mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinusOriented_mem_sphere u)
  have hrOfW_eq : ∀ z : Euc4, 0 < 1 + ρ * (euc4ToEuc2Prod z).2 0 →
      rOfW (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x z) =
        1 + ρ * (euc4ToEuc2Prod z).2 0 := by
    intro z hpos; dsimp [rOfW]
    rw [hyOfW_eq z hpos, norm_smul, hσ_norm, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  have hsOfW_eq : ∀ z : Euc4, 0 < 1 + ρ * (euc4ToEuc2Prod z).2 0 →
      sOfW (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x z) =
        sphereLocalParam4D x (euc4ToEuc2Prod z).1 := by
    intro z hpos; dsimp [sOfW]
    rw [hrOfW_eq z hpos, hyOfW_eq z hpos, inv_smul_smul₀ hpos.ne']
  have hinv_left : ∀ᶠ z in 𝓝 z₀, invF (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x z) = z := by
    have hopen : IsOpen {z : Euc4 | 0 < 1 + ρ * (euc4ToEuc2Prod z).2 0} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous))))
    have hz₀_mem : z₀ ∈ {z : Euc4 | 0 < 1 + ρ * (euc4ToEuc2Prod z).2 0} := by
      change 0 < 1 + ρ * (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))).2 0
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
    have hv_eq : (WithLp.toLp 2 ![(1 + ρ * (euc4ToEuc2Prod z).2 0 - 1) / ρ,
        (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x z) 1 / ρ] : Euc 2) =
        (euc4ToEuc2Prod z).2 := by
      ext k; fin_cases k
      · change (1 + ρ * (euc4ToEuc2Prod z).2 0 - 1) / ρ = (euc4ToEuc2Prod z).2 0
        field_simp [hρ.ne']; ring
      · change (ρ * (euc4ToEuc2Prod z).2 1) / ρ = (euc4ToEuc2Prod z).2 1
        field_simp [hρ.ne']
    rw [hv_eq, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hy_cd : ContDiff ℝ ∞ yOfW :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)
  have hy₀_ne : yOfW w₀ ≠ 0 := by
    have h1 : yOfW w₀ = (1 + ρ * v.1 0) • x.1 := by
      have hz0 : euc4ToEuc2Prod z₀ = (sphereLocalCoord4D x, v.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
      have := hyOfW_eq z₀ (by rw [hz0]; exact hr₀_pos)
      simpa [w₀, hz0, hσ_x] using this
    rw [h1]
    exact smul_ne_zero hr₀_pos.ne' (fun h0 => by
      have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      rw [h0, norm_zero] at hn; norm_num at hn)
  have hr_diff : DifferentiableAt ℝ rOfW w₀ :=
    DifferentiableAt.norm ℝ (hy_cd.differentiable (by simp) w₀) hy₀_ne
  have hs_diff : DifferentiableAt ℝ sOfW w₀ :=
    (hr_diff.inv (norm_ne_zero_iff.mpr hy₀_ne)).smul (hy_cd.differentiable (by simp) w₀)
  have hs₀_eq : sOfW w₀ = x.1 := by
    have hz0 : euc4ToEuc2Prod z₀ = (sphereLocalCoord4D x, v.1) := euc4ToEuc2Prod_euc2ProdToEuc4 _
    have := hsOfW_eq z₀ (by rw [hz0]; exact hr₀_pos)
    simpa [w₀, hz0, hσ_x] using this
  have hinv_diff : DifferentiableAt ℝ invF w₀ := by
    have hsc : ∀ k : Fin 3, DifferentiableAt ℝ (fun w : Euc4 => sOfW w k) w₀ := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp w₀ hs_diff
    have hu_diff : DifferentiableAt ℝ (fun w =>
        if 0 ≤ x.1 2 then WithLp.toLp 2 ![sOfW w 0 / (1 + sOfW w 2), sOfW w 1 / (1 + sOfW w 2)]
        else WithLp.toLp 2 ![sOfW w 0 / (1 - sOfW w 2), -(sOfW w 1 / (1 - sOfW w 2))]) w₀ := by
      split_ifs with hx
      · have hden : 1 + sOfW w₀ 2 ≠ 0 := by rw [hs₀_eq]; linarith
        have hinv : DifferentiableAt ℝ (fun w : Euc4 => (1 + sOfW w 2)⁻¹) w₀ :=
          ((hasDerivAt_inv hden).differentiableAt).comp w₀ ((differentiableAt_const (1 : ℝ)).fun_add (hsc 2))
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp w₀
          (differentiableAt_pi.mpr fun k => ?_)
        fin_cases k
        · exact ((hsc 0).fun_mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
        · exact ((hsc 1).fun_mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
      · have hden : 1 - sOfW w₀ 2 ≠ 0 := by rw [hs₀_eq]; linarith
        have hinv : DifferentiableAt ℝ (fun w : Euc4 => (1 - sOfW w 2)⁻¹) w₀ :=
          ((hasDerivAt_inv hden).differentiableAt).comp w₀ ((differentiableAt_const (1 : ℝ)).fun_sub (hsc 2))
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp w₀
          (differentiableAt_pi.mpr fun k => ?_)
        fin_cases k
        · exact ((hsc 0).fun_mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
        · exact ((hsc 1).fun_mul hinv).fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
            change -(sOfW w 1 / (1 - sOfW w 2)) = -(sOfW w 1 * (1 - sOfW w 2)⁻¹)
            rw [div_eq_mul_inv])
    have hv_diff : DifferentiableAt ℝ (fun w : Euc4 =>
        (WithLp.toLp 2 ![(rOfW w - 1) / ρ, w 1 / ρ] : Euc 2)) w₀ := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp w₀
        (differentiableAt_pi.mpr fun k => ?_)
      fin_cases k
      · change DifferentiableAt ℝ (fun w => (rOfW w - 1) / ρ) w₀
        exact ((hr_diff.fun_sub (differentiableAt_const (1 : ℝ))).fun_mul
          (differentiableAt_const ρ⁻¹)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
      · change DifferentiableAt ℝ (fun w => w 1 / ρ) w₀
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt.fun_mul
          (differentiableAt_const ρ⁻¹)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
    exact (contDiff_euc2ProdToEuc4.differentiable (by simp) _).comp w₀ (hu_diff.prodMk hv_diff)
  have hcomp_id : (fderiv ℝ invF w₀).comp (fderiv ℝ (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x) z₀) =
      ContinuousLinearMap.id ℝ Euc4 := by
    have h1 := (hinv_diff.hasFDerivAt.comp z₀ ((hF_cd.differentiable (by simp) z₀).hasFDerivAt)).fderiv
    have h2 : fderiv ℝ (invF ∘ sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x) z₀ = fderiv ℝ id z₀ :=
      Filter.EventuallyEq.fderiv_eq hinv_left
    rw [fderiv_id] at h2
    exact h1.symm.trans h2
  have hinj : Function.Injective (fderiv ℝ (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x) z₀) := by
    intro a b hab
    have h1 := congrArg (fderiv ℝ invF w₀) hab
    have ha : (fderiv ℝ invF w₀) ((fderiv ℝ (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x) z₀) a) = a := by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp_id
    have hb : (fderiv ℝ invF w₀) ((fderiv ℝ (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x) z₀) b) = b := by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp_id
    exact ha.symm.trans (h1.trans hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-! ## Section 3: The `Fin 3` Framed Discs & Dual 2-Spheres -/

/-- Affine diffeomorphism mapping `atkStdSphere (1/64)` to `atkDual0`. -/
def atkAffDual0 (w : Euc4) : Euc4 :=
  WithLp.toLp 2 ![3 / 2 - w 2, w 1, (1 / 8 : ℝ) * w 0, (1 / 8 : ℝ) * w 3]

def atkAffDual0Inv (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![8 * x 2, x 1, 3 / 2 - x 0, 8 * x 3]

/-- Affine diffeomorphism mapping `atkStdSphere (1/32768)` to the linking 2-sphere `atkDual2`. -/
def atkAffDual2 (w : Euc4) : Euc4 :=
  WithLp.toLp 2 ![(999 / 10 : ℝ) * w 0, 1 / 4 + w 1, -100 + (999 / 10 : ℝ) * w 2, (999 / 10 : ℝ) * w 3]

def atkAffDual2Inv (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![(10 / 999 : ℝ) * x 0, x 1 - 1 / 4, (10 / 999 : ℝ) * (x 2 + 100), (10 / 999 : ℝ) * x 3]

/-- Affine diffeomorphism for the flat dual disc `atkDisc2` piercing `atkDual2` at its south pole. -/
def atkAffDisc2 (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![(1 / 64 : ℝ) * z 2, 1 / 4 - (1 / 8 : ℝ) * z 0, -1999 / 10 + (1 / 8 : ℝ) * z 1,
    (1 / 64 : ℝ) * z 3]

def atkAffDisc2Inv (x : Euc4) : Euc4 :=
  WithLp.toLp 2 ![8 * (1 / 4 - x 1), 8 * (x 2 + 1999 / 10), 64 * x 0, 64 * x 3]

lemma atk_contDiff_affDual0 : ContDiff ℝ ∞ atkAffDual0 := by
  have hc : ∀ k : Fin 4, ContDiff ℝ ∞ (fun w : Euc4 => w k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const.sub (hc 2)
  · exact hc 1
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.mul (hc 3)

lemma atk_contDiff_affDual0Inv : ContDiff ℝ ∞ atkAffDual0Inv := by
  have hc : ∀ k : Fin 4, ContDiff ℝ ∞ (fun w : Euc4 => w k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const.mul (hc 2)
  · exact hc 1
  · exact contDiff_const.sub (hc 0)
  · exact contDiff_const.mul (hc 3)

lemma atk_affDual0_left_inv (w : Euc4) : atkAffDual0Inv (atkAffDual0 w) = w := by
  ext k; fin_cases k <;> simp [atkAffDual0, atkAffDual0Inv]

lemma atk_contDiff_affDual2 : ContDiff ℝ ∞ atkAffDual2 := by
  have hc : ∀ k : Fin 4, ContDiff ℝ ∞ (fun w : Euc4 => w k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.add (hc 1)
  · exact contDiff_const.add (contDiff_const.mul (hc 2))
  · exact contDiff_const.mul (hc 3)

lemma atk_contDiff_affDual2Inv : ContDiff ℝ ∞ atkAffDual2Inv := by
  have hc : ∀ k : Fin 4, ContDiff ℝ ∞ (fun w : Euc4 => w k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const.mul (hc 0)
  · exact (hc 1).sub contDiff_const
  · exact contDiff_const.mul ((hc 2).add contDiff_const)
  · exact contDiff_const.mul (hc 3)

lemma atk_affDual2_left_inv (w : Euc4) : atkAffDual2Inv (atkAffDual2 w) = w := by
  ext k; fin_cases k <;> simp [atkAffDual2, atkAffDual2Inv] <;> ring

lemma atk_contDiff_affDisc2 : ContDiff ℝ ∞ atkAffDisc2 := by
  have hc : ∀ k : Fin 4, ContDiff ℝ ∞ (fun w : Euc4 => w k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const.mul (hc 2)
  · exact contDiff_const.sub (contDiff_const.mul (hc 0))
  · exact contDiff_const.add (contDiff_const.mul (hc 1))
  · exact contDiff_const.mul (hc 3)

lemma atk_contDiff_affDisc2Inv : ContDiff ℝ ∞ atkAffDisc2Inv := by
  have hc : ∀ k : Fin 4, ContDiff ℝ ∞ (fun w : Euc4 => w k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const.mul (contDiff_const.sub (hc 1))
  · exact contDiff_const.mul ((hc 2).add contDiff_const)
  · exact contDiff_const.mul (hc 0)
  · exact contDiff_const.mul (hc 3)

lemma atk_affDisc2_left_inv (w : Euc4) : atkAffDisc2Inv (atkAffDisc2 w) = w := by
  ext k; fin_cases k <;> simp [atkAffDisc2, atkAffDisc2Inv]; ring

lemma atk_affDisc2_right_inv (x : Euc4) : atkAffDisc2 (atkAffDisc2Inv x) = x := by
  ext k; fin_cases k <;> simp [atkAffDisc2, atkAffDisc2Inv]; ring

private lemma atk_bijective_fderiv_of_left_inv {f g : Euc4 → Euc4} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hinv : ∀ z, g (f z) = z) (z : Euc4) :
    Function.Bijective (fderiv ℝ f z) := by
  have hcomp : (fderiv ℝ g (f z)).comp (fderiv ℝ f z) = ContinuousLinearMap.id ℝ Euc4 := by
    have h1 := ((hg.differentiable (by simp) (f z)).hasFDerivAt.comp z
      (hf.differentiable (by simp) z).hasFDerivAt).fderiv
    have h2 : g ∘ f = id := funext hinv
    rw [h2, fderiv_id] at h1
    exact h1.symm
  have hinj : Function.Injective (fderiv ℝ f z) := fun a b hab => by
    have h1 := congrArg (fderiv ℝ g (f z)) hab
    have ha : (fderiv ℝ g (f z)) (fderiv ℝ f z a) = a := by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb : (fderiv ℝ g (f z)) (fderiv ℝ f z b) = b := by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    exact ha.symm.trans (h1.trans hb)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

def atkBoundary2 : FramedDiskBoundary Euc4 (∅ : Set Euc4) where
  map p := atkAffDisc2 (handleToEuc4 p.1)
  isEmbedding := by
    let hE : Euc4 ≃ₜ Euc4 :=
      { toFun := atkAffDisc2, invFun := atkAffDisc2Inv
        left_inv := atk_affDisc2_left_inv, right_inv := atk_affDisc2_right_inv
        continuous_toFun := atk_contDiff_affDisc2.continuous
        continuous_invFun := atk_contDiff_affDisc2Inv.continuous }
    exact hE.isEmbedding.comp (isEmbedding_handleToEuc4.comp Topology.IsEmbedding.subtypeVal)
  disjoint_obstacle := disjoint_empty _

def atkDisc2 : CInfFramedDisc atkBoundary2 where
  framing := ⟨fun p => atkAffDisc2 (handleToEuc4 p),
    atk_contDiff_affDisc2.continuous.comp isEmbedding_handleToEuc4.continuous⟩
  agrees_boundary _ := rfl
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    isEmbedding_handleToEuc4.injective (Function.LeftInverse.injective atk_affDisc2_left_inv h)⟩
  extMap := atkAffDisc2
  contMDiff_extMap := atk_contDiff_affDisc2.contMDiff
  extMap_eq _ := rfl

def atkBoundary : Fin 3 → FramedDiskBoundary Euc4 (∅ : Set Euc4)
  | ⟨0, _⟩ => witnessBoundary0
  | ⟨1, _⟩ => witnessBoundary1
  | ⟨2, _⟩ => atkBoundary2

def atkDisc : ∀ i : Fin 3, CInfFramedDisc (atkBoundary i)
  | ⟨0, _⟩ => witnessDisc0
  | ⟨1, _⟩ => witnessDisc1
  | ⟨2, _⟩ => atkDisc2

def atkDual0 : CInfFramedSphere Euc4 (∅ : Set Euc4) :=
  let S := atkStdSphere (1 / 64) (by norm_num) le_rfl
  { framing := ⟨fun p => atkAffDual0 (S.framing p), atk_contDiff_affDual0.continuous.comp S.framing.continuous⟩
    disjoint_K := disjoint_empty _
    locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
      atk_stdSphereExt_injective (by norm_num) le_rfl (Function.LeftInverse.injective atk_affDual0_left_inv h)⟩
    extMap := fun p => atkAffDual0 (S.extMap p)
    contMDiff_extMap := (atk_contDiff_affDual0.comp (atk_contDiff_stdSphereExt _)).contMDiff
    extMap_eq _ _ := rfl }

def atkDual1 : CInfFramedSphere Euc4 (∅ : Set Euc4) where
  framing := ⟨fun p => bentDiffeoEuc4 (atkDual0.framing p),
    contDiff_bentDiffeoEuc4.continuous.comp atkDual0.framing.continuous⟩
  disjoint_K := disjoint_empty _
  locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
    atk_stdSphereExt_injective (by norm_num) le_rfl
      (Function.LeftInverse.injective atk_affDual0_left_inv (bentDiffeoEuc4_injective h))⟩
  extMap p := bentDiffeoEuc4 (atkDual0.extMap p)
  contMDiff_extMap := (contDiff_bentDiffeoEuc4.comp
    (atk_contDiff_affDual0.comp (atk_contDiff_stdSphereExt _))).contMDiff
  extMap_eq _ _ := rfl

def atkDual2 : CInfFramedSphere Euc4 (∅ : Set Euc4) :=
  let S := atkStdSphere (1 / 32768) (by norm_num) (by norm_num)
  { framing := ⟨fun p => atkAffDual2 (S.framing p), atk_contDiff_affDual2.continuous.comp S.framing.continuous⟩
    disjoint_K := disjoint_empty _
    locally_injective _ := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ h =>
      atk_stdSphereExt_injective (by norm_num) (by norm_num)
        (Function.LeftInverse.injective atk_affDual2_left_inv h)⟩
    extMap := fun p => atkAffDual2 (S.extMap p)
    contMDiff_extMap := (atk_contDiff_affDual2.comp (atk_contDiff_stdSphereExt _)).contMDiff
    extMap_eq _ _ := rfl }

def atkDual : Fin 3 → CInfFramedSphere Euc4 (∅ : Set Euc4)
  | ⟨0, _⟩ => atkDual0
  | ⟨1, _⟩ => atkDual1
  | ⟨2, _⟩ => atkDual2

lemma atkDisc2_core_eq (u : ClosedD2) :
    atkDisc2.core u = WithLp.toLp 2 ![(0 : ℝ), 1 / 4 - (1 / 8 : ℝ) * u.1 0,
      -1999 / 10 + (1 / 8 : ℝ) * u.1 1, 0] := by
  ext k; fin_cases k <;> simp [atkDisc2, FramedImmersedDisc.core, atkAffDisc2, handleToEuc4, euc2ProdToEuc4]

lemma atkDisc_core_injective (i : Fin 3) : Function.Injective (atkDisc i).core := by
  fin_cases i
  · exact witnessDisc0_core_injective
  · exact witnessDisc1_core_injective
  · intro x y h
    have h0 : atkAffDisc2 (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        atkAffDisc2 (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩)) := h
    exact congrArg Prod.fst (isEmbedding_handleToEuc4.injective
      (Function.LeftInverse.injective atk_affDisc2_left_inv h0))

lemma atkDual0_core_eq (y : SphereS2) :
    atkDual0.core y = WithLp.toLp 2 ![3 / 2 - y.1 2, (0 : ℝ), (1 / 8 : ℝ) * y.1 0, (1 / 8 : ℝ) * y.1 1] := by
  ext k; fin_cases k <;> simp [atkDual0, FramedImmersedSphere.core, atkAffDual0, atkStdSphere, atkStdSphereExt]

lemma atkDual1_core_eq (y : SphereS2) :
    atkDual1.core y = bentDiffeoEuc4 (atkDual0.core y) := rfl

lemma atkDual2_core_eq (y : SphereS2) :
    atkDual2.core y = WithLp.toLp 2 ![(999 / 10 : ℝ) * y.1 0, 1 / 4,
      -100 + (999 / 10 : ℝ) * y.1 2, (999 / 10 : ℝ) * y.1 1] := by
  ext k; fin_cases k <;> simp [atkDual2, FramedImmersedSphere.core, atkAffDual2, atkStdSphere, atkStdSphereExt]

lemma atkDual_core_injective (i : Fin 3) : Function.Injective (atkDual i).core := by
  intro x y hEq
  fin_cases i
  · exact congrArg Prod.fst (atk_stdSphereExt_injective (ρ := 1 / 64) (by norm_num) le_rfl
      (Function.LeftInverse.injective atk_affDual0_left_inv hEq))
  · exact congrArg Prod.fst (atk_stdSphereExt_injective (ρ := 1 / 64) (by norm_num) le_rfl
      (Function.LeftInverse.injective atk_affDual0_left_inv (bentDiffeoEuc4_injective hEq)))
  · exact congrArg Prod.fst (atk_stdSphereExt_injective (ρ := 1 / 32768) (by norm_num) (by norm_num)
      (Function.LeftInverse.injective atk_affDual2_left_inv hEq))

/-- Exact range identity connecting `atkDual2.core` to `swarmW12LinkMap`. -/
lemma atkDual2_range_core_eq :
    Set.range atkDual2.core = {x : Euc4 | swarmW12LinkMap x = 0} := by
  ext x
  rw [Set.mem_ofPred_eq, swarmW12LinkMap_eq_zero_iff]
  constructor
  · rintro ⟨y, rfl⟩
    rw [atkDual2_core_eq]
    refine ⟨by simp, ?_⟩
    have hsq := sphereS2_norm_sq_coords y
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    have h1 : -100 + (999 / 10 : ℝ) * y.1 2 + 100 = (999 / 10 : ℝ) * y.1 2 := by ring
    rw [h1]
    calc ((999 / 10 : ℝ) * y.1 0) ^ 2 + ((999 / 10 : ℝ) * y.1 2) ^ 2 + ((999 / 10 : ℝ) * y.1 1) ^ 2
        = (999 / 10 : ℝ) ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2) := by ring
      _ = (999 / 10 : ℝ) ^ 2 := by rw [hsq, mul_one]
  · rintro ⟨hx1, hsq⟩
    let yv : Euc 3 := WithLp.toLp 2 ![(10 / 999 : ℝ) * x 0, (10 / 999 : ℝ) * x 3,
      (10 / 999 : ℝ) * (x 2 + 100)]
    have hyv_mem : yv ∈ SphereS2 := by
      rw [SphereS2, mem_sphere_zero_iff_norm]
      have hnsq : ‖yv‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [yv, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hfac : ((10 / 999 : ℝ) * x 0) ^ 2 + ((10 / 999 : ℝ) * x 3) ^ 2 +
            ((10 / 999 : ℝ) * (x 2 + 100)) ^ 2 =
            (10 / 999 : ℝ) ^ 2 * (x 0 ^ 2 + (x 2 + 100) ^ 2 + x 3 ^ 2) := by ring
        rw [hfac, hsq]; norm_num
      nlinarith [norm_nonneg yv]
    refine ⟨⟨yv, hyv_mem⟩, ?_⟩
    rw [atkDual2_core_eq]
    ext k; fin_cases k <;> simp [yv, hx1] <;> ring

lemma atkDisc_bijective_fderiv (i : Fin 3) (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((atkDisc i).extMap (handleToEuc4 p)) ∘ (atkDisc i).extMap)
        (handleToEuc4 p)) := by
  fin_cases i
  · exact witnessDisc_bijective_fderiv 0 (handleToEuc4 p)
  · exact witnessDisc_bijective_fderiv 1 (handleToEuc4 p)
  · exact atk_bijective_fderiv_of_left_inv atk_contDiff_affDisc2 atk_contDiff_affDisc2Inv
      atk_affDisc2_left_inv (handleToEuc4 p)

lemma atkDual_bijective_fderiv (i : Fin 3) (x : SphereS2) (v : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((atkDual i).framing (x, v)) ∘ sphereLocalFramedMap4D (atkDual i) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  have hσ_cd : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hS_cd : ∀ (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 64),
      ContDiff ℝ ∞ (sphereLocalFramedMap4D (atkStdSphere ρ hρ hρ1) x) := fun ρ _ _ =>
    (atk_contDiff_stdSphereExt ρ).comp
      ((hσ_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  fin_cases i
  · change Function.Bijective (fderiv ℝ (atkAffDual0 ∘
      sphereLocalFramedMap4D (atkStdSphere (1 / 64) (by norm_num) le_rfl) x) z₀)
    rw [fderiv_comp z₀ (atk_contDiff_affDual0.differentiable (by simp) _)
      ((hS_cd (1 / 64) (by norm_num) le_rfl).differentiable (by simp) z₀)]
    exact (atk_bijective_fderiv_of_left_inv atk_contDiff_affDual0 atk_contDiff_affDual0Inv
      atk_affDual0_left_inv _).comp (atk_stdSphere_bijective_fderiv (by norm_num) le_rfl x v)
  · change Function.Bijective (fderiv ℝ (bentDiffeoEuc4 ∘ (atkAffDual0 ∘
      sphereLocalFramedMap4D (atkStdSphere (1 / 64) (by norm_num) le_rfl) x)) z₀)
    have hcomp_cd : ContDiff ℝ ∞ (atkAffDual0 ∘
        sphereLocalFramedMap4D (atkStdSphere (1 / 64) (by norm_num) le_rfl) x) :=
      atk_contDiff_affDual0.comp (hS_cd (1 / 64) (by norm_num) le_rfl)
    rw [fderiv_comp z₀ (contDiff_bentDiffeoEuc4.differentiable (by simp) _)
      (hcomp_cd.differentiable (by simp) z₀)]
    have hB_bij : Function.Bijective (fderiv ℝ bentDiffeoEuc4
        (atkAffDual0 (sphereLocalFramedMap4D (atkStdSphere (1 / 64) (by norm_num) le_rfl) x z₀))) :=
      atk_bijective_fderiv_of_left_inv contDiff_bentDiffeoEuc4 contDiff_bentDiffeoInvEuc4
        bentDiffeoInvEuc4_left _
    rw [fderiv_comp z₀ (atk_contDiff_affDual0.differentiable (by simp) _)
      ((hS_cd (1 / 64) (by norm_num) le_rfl).differentiable (by simp) z₀)]
    exact hB_bij.comp ((atk_bijective_fderiv_of_left_inv atk_contDiff_affDual0 atk_contDiff_affDual0Inv
      atk_affDual0_left_inv _).comp (atk_stdSphere_bijective_fderiv (by norm_num) le_rfl x v))
  · change Function.Bijective (fderiv ℝ (atkAffDual2 ∘
      sphereLocalFramedMap4D (atkStdSphere (1 / 32768) (by norm_num) (by norm_num)) x) z₀)
    rw [fderiv_comp z₀ (atk_contDiff_affDual2.differentiable (by simp) _)
      ((hS_cd (1 / 32768) (by norm_num) (by norm_num)).differentiable (by simp) z₀)]
    exact (atk_bijective_fderiv_of_left_inv atk_contDiff_affDual2 atk_contDiff_affDual2Inv
      atk_affDual2_left_inv _).comp (atk_stdSphere_bijective_fderiv (by norm_num) (by norm_num) x v)

/-! ## Section 4: Ball Containment (`closedBall 0 250`) -/

lemma atkDisc_subset_ball250 (i : Fin 3) :
    Set.range (atkDisc i).framing ⊆ Metric.closedBall (0 : Euc4) atkR := by
  rintro _ ⟨⟨u, v⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hu0 := abs_le.mp (atk_coord_abs_le_one_d2 u 0)
  have hu1 := abs_le.mp (atk_coord_abs_le_one_d2 u 1)
  have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
  have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
  have hnsq : ‖(atkDisc i).framing (u, v)‖ ^ 2 ≤ atkR ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases i
    · change u.1 0 ^ 2 + u.1 1 ^ 2 + ((1 / 16 : ℝ) * v.1 0) ^ 2 + ((1 / 16 : ℝ) * v.1 1) ^ 2 ≤ 250 ^ 2
      nlinarith
    · change u.1 0 ^ 2 + u.1 1 ^ 2 + (u.1 1 ^ 2 - 1 / 4 + (1 / 16 : ℝ) * v.1 0) ^ 2 +
        (u.1 0 + (1 / 16 : ℝ) * v.1 1) ^ 2 ≤ 250 ^ 2
      have hu1_sq : u.1 1 ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (u.1 1)]
    · change ((1 / 64 : ℝ) * v.1 0) ^ 2 + (1 / 4 - (1 / 8 : ℝ) * u.1 0) ^ 2 +
        (-1999 / 10 + (1 / 8 : ℝ) * u.1 1) ^ 2 + ((1 / 64 : ℝ) * v.1 1) ^ 2 ≤ 250 ^ 2
      nlinarith
  nlinarith [norm_nonneg ((atkDisc i).framing (u, v)), atkR_pos]

lemma atkDual_subset_ball250 (i : Fin 3) :
    Set.range (atkDual i).framing ⊆ Metric.closedBall (0 : Euc4) atkR := by
  rintro _ ⟨⟨y, v⟩, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hy0 := abs_le.mp (atk_coord_abs_le_one_s2 y 0)
  have hy1 := abs_le.mp (atk_coord_abs_le_one_s2 y 1)
  have hy2 := abs_le.mp (atk_coord_abs_le_one_s2 y 2)
  have hv0 := abs_le.mp (atk_coord_abs_le_one_d2 v 0)
  have hv1 := abs_le.mp (atk_coord_abs_le_one_d2 v 1)
  have hnsq : ‖(atkDual i).framing (y, v)‖ ^ 2 ≤ atkR ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases i
    · set r : ℝ := 1 + (1 / 64 : ℝ) * v.1 0
      have hr : 0 ≤ r ∧ r ≤ 2 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
      have h0 : |r * y.1 0| ≤ 2 := by rw [abs_mul, abs_of_nonneg hr.1]; nlinarith [atk_coord_abs_le_one_s2 y 0]
      have h1 : |r * y.1 1| ≤ 2 := by rw [abs_mul, abs_of_nonneg hr.1]; nlinarith [atk_coord_abs_le_one_s2 y 1]
      have h2 : |r * y.1 2| ≤ 2 := by rw [abs_mul, abs_of_nonneg hr.1]; nlinarith [atk_coord_abs_le_one_s2 y 2]
      have h0' := abs_le.mp h0; have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
      change (3 / 2 - r * y.1 2) ^ 2 + ((1 / 64 : ℝ) * v.1 1) ^ 2 +
        ((1 / 8 : ℝ) * (r * y.1 0)) ^ 2 + ((1 / 8 : ℝ) * (r * y.1 1)) ^ 2 ≤ 250 ^ 2
      nlinarith only [h0'.1, h0'.2, h1'.1, h1'.2, h2'.1, h2'.2, hv1.1, hv1.2]
    · set r : ℝ := 1 + (1 / 64 : ℝ) * v.1 0
      have hr : 0 ≤ r ∧ r ≤ 2 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
      have h0' := abs_le.mp (show |r * y.1 0| ≤ 2 by rw [abs_mul, abs_of_nonneg hr.1]; nlinarith [atk_coord_abs_le_one_s2 y 0])
      have h1' := abs_le.mp (show |r * y.1 1| ≤ 2 by rw [abs_mul, abs_of_nonneg hr.1]; nlinarith [atk_coord_abs_le_one_s2 y 1])
      have h2' := abs_le.mp (show |r * y.1 2| ≤ 2 by rw [abs_mul, abs_of_nonneg hr.1]; nlinarith [atk_coord_abs_le_one_s2 y 2])
      change (3 / 2 - r * y.1 2) ^ 2 + ((1 / 64 : ℝ) * v.1 1) ^ 2 +
        (((1 / 64 : ℝ) * v.1 1) ^ 2 - 1 / 4 + (1 / 8 : ℝ) * (r * y.1 0)) ^ 2 +
        (3 / 2 - r * y.1 2 + (1 / 8 : ℝ) * (r * y.1 1)) ^ 2 ≤ 250 ^ 2
      have hv1sq : ((1 / 64 : ℝ) * v.1 1) ^ 2 ≤ 1 := by nlinarith only [hv1.1, hv1.2]
      nlinarith only [h0'.1, h0'.2, h1'.1, h1'.2, h2'.1, h2'.2, hv1.1, hv1.2, hv1sq]
    · set r2 : ℝ := 1 + (1 / 32768 : ℝ) * v.1 0
      have hr2_nn : 0 ≤ r2 := by dsimp [r2]; linarith only [hv0.1]
      have hr2_le : (999 / 10 : ℝ) * r2 ≤ 101 := by dsimp [r2]; linarith only [hv0.2]
      have hsq := sphereS2_norm_sq_coords y
      have hxyz : ((999 / 10 : ℝ) * (r2 * y.1 0)) ^ 2 + (-100 + (999 / 10 : ℝ) * (r2 * y.1 2)) ^ 2 +
          ((999 / 10 : ℝ) * (r2 * y.1 1)) ^ 2 =
          ((999 / 10 : ℝ) * r2) ^ 2 + 10000 - 200 * ((999 / 10 : ℝ) * r2) * y.1 2 := by
        calc _ = ((999 / 10 : ℝ) * r2) ^ 2 * (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2) +
              10000 - 200 * ((999 / 10 : ℝ) * r2) * y.1 2 := by ring
          _ = _ := by rw [hsq, mul_one]
      have hterm1 : ((999 / 10 : ℝ) * r2) ^ 2 ≤ 101 ^ 2 := by nlinarith only [hr2_nn, hr2_le]
      have hterm2 : -20200 ≤ 200 * ((999 / 10 : ℝ) * r2) * y.1 2 := by nlinarith only [hr2_nn, hr2_le, hy2.1]
      have hterm3 : (1 / 4 + (1 / 32768 : ℝ) * v.1 1) ^ 2 ≤ 1 := by nlinarith only [hv1.1, hv1.2]
      change ((999 / 10 : ℝ) * (r2 * y.1 0)) ^ 2 + (1 / 4 + (1 / 32768 : ℝ) * v.1 1) ^ 2 +
        (-100 + (999 / 10 : ℝ) * (r2 * y.1 2)) ^ 2 + ((999 / 10 : ℝ) * (r2 * y.1 1)) ^ 2 ≤ 250 ^ 2
      linarith only [hxyz, hterm1, hterm2, hterm3]
  nlinarith [norm_nonneg ((atkDual i).framing (y, v)), atkR_pos]

end Poincare4DModern.Core
