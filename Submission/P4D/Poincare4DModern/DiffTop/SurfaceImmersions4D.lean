import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# 4D Surface Immersions, General Position, Model Kinks, Symmetric Contraction, and Whitney Circles

This file formalizes the core 4-dimensional differential-topological constructions for curves and
immersed surfaces in `Euc 4 := EuclideanSpace ℝ (Fin 4)` (following Behrens–Kalmár–Kim–Powell–Ray,
*The Disc Embedding Theorem*, Ch. 11 & Ch. 15):

1. **Part 1 — 4D General Position for Curves and Surfaces (`SardTransversality`)**:
   - `exists_small_translation_disjoint_curve_curve_4d`: arbitrarily small translation makes two
     differentiable curves in `ℝ⁴` disjoint (`2 < 4`).
   - `exists_small_translation_disjoint_curve_surface_4d`: arbitrarily small translation makes a
     differentiable curve and surface in `ℝ⁴` disjoint (`3 < 4`).
   - `exists_small_linear_perturbation_immersed_curve_injective_4d`: Whitney embedding perturbation
     `t ↦ γ t + Real.exp t • v` turning any `C¹` immersed curve on `[a, b]` into a globally
     embedded `C¹` curve in `ℝ⁴`.
   - `exists_small_linear_perturbation_disjoint_from_finite_surfaces_4d`: simultaneous embeddedness
     and disjointness from any finite family of differentiable surfaces in `ℝ⁴`.
   - `exists_small_fixed_endpoint_embedded_curve_4d`: fixed-endpoint 2-parameter perturbation making
     an immersed arc on `[a, b]` embedded and disjoint on `(a, b)` from any finite family of
     surfaces in `ℝ⁴`.

2. **Part 2 — Explicit 4D Model Interior Twist / Positive & Negative Kink (BKKPR §15.2.3)**:
   - Explicit `C^∞` immersion `kinkMap (s : Bool) : Euc 2 → Euc 4` agreeing with the flat plane
     `(u, v, 0, 0)` outside `Metric.ball 0 3`, with everywhere injective differential, a unique
     double-point pair `{kinkPosPt, kinkNegPt}`, and exact transverse intersection determinant
     `±16` (`transverseSign = if s then 1 else -1`) (`model_kink_4d`).

3. **Part 3 — Explicit 4D Model Capped Surface & Symmetric Contraction (BKKPR §15.3)**:
   - Standard Clifford-torus capped surface `ModelCappedSurface4D` with dual meridional caps
     `C_a, C_b` meeting uniquely at their core boundary point on `T²`.
   - Explicit `C^∞` embedded symmetric contraction `contractionDiscEmb` agreeing with `∂(T² \ D²)`
     and intersecting the dual transverse planes in exact opposite-sign pairs, together with
     explicit `C^∞` immersed symmetric contraction `contractionDiscImm` whose self-intersections
     form an opposite-sign transverse double-point pair (`model_symmetric_contraction_4d`).

4. **Part 4 — 4D Whitney Circle Construction (BKKPR Ch. 11 & Ch. 15)**:
   - `WhitneyCircle4D`, `exists_whitney_arcs_on_domain_avoiding_finite`,
     `exists_whitney_circle_4d`, and `model_contraction_whitney_circle_4d`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped Topology BigOperators ContDiff Matrix

namespace Poincare4DModern.DiffTop

/-! ### Section 0: Coordinate Constructors, Equivalences, Jacobian & `smoothTransition` Helpers -/

section CoordHelpers

/-- Explicit constructor for a vector in `Euc 2`. -/
noncomputable def vec2 (u v : ℝ) : Euc 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u, v]

/-- Explicit constructor for a vector in `Euc 4`. -/
noncomputable def vec4 (a b c d : ℝ) : Euc 4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm ![a, b, c, d]

@[simp] lemma vec2_zero (u v : ℝ) : vec2 u v 0 = u := rfl
@[simp] lemma vec2_one (u v : ℝ) : vec2 u v 1 = v := rfl

@[simp] lemma vec4_zero (a b c d : ℝ) : vec4 a b c d 0 = a := rfl
@[simp] lemma vec4_one (a b c d : ℝ) : vec4 a b c d 1 = b := rfl
@[simp] lemma vec4_two (a b c d : ℝ) : vec4 a b c d 2 = c := rfl
@[simp] lemma vec4_three (a b c d : ℝ) : vec4 a b c d 3 = d := rfl

lemma vec2_ext {x y : Euc 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma vec4_ext {x y : Euc 4}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma vec2_eta (p : Euc 2) : vec2 (p 0) (p 1) = p :=
  vec2_ext rfl rfl

lemma vec4_eta (x : Euc 4) : vec4 (x 0) (x 1) (x 2) (x 3) = x :=
  vec4_ext rfl rfl rfl rfl

lemma norm_sq_vec2 (p : Euc 2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_vec4 (x : Euc 4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

lemma coord_contDiff {n : ℕ} {k : ℕ∞} (i : Fin n) :
    ContDiff ℝ k (fun x : Euc n => x i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contDiff

lemma coord_differentiable {n : ℕ} (i : Fin n) :
    Differentiable ℝ (fun x : Euc n => x i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).differentiable

lemma contDiff_vec2 {k : ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} (h0 : ContDiff ℝ k f₀) (h1 : ContDiff ℝ k f₁) :
    ContDiff ℝ k (fun x => vec2 (f₀ x) (f₁ x)) := by
  have hpi : ContDiff ℝ k (fun x => ![f₀ x, f₁ x]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

lemma contDiff_vec4 {k : ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ}
    (h0 : ContDiff ℝ k f₀) (h1 : ContDiff ℝ k f₁)
    (h2 : ContDiff ℝ k f₂) (h3 : ContDiff ℝ k f₃) :
    ContDiff ℝ k (fun x => vec4 (f₀ x) (f₁ x) (f₂ x) (f₃ x)) := by
  have hpi : ContDiff ℝ k (fun x => ![f₀ x, f₁ x, f₂ x, f₃ x]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

lemma hasDerivAt_vec2 {f₀ f₁ : ℝ → ℝ} {f₀' f₁' t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t) :
    HasDerivAt (fun s => vec2 (f₀ s) (f₁ s)) (vec2 f₀' f₁') t := by
  have hpi : HasDerivAt (fun s => ![f₀ s, f₁ s]) ![f₀', f₁'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hpi

lemma hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {f₀' f₁' f₂' f₃' t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t)
    (h2 : HasDerivAt f₂ f₂' t) (h3 : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun s => vec4 (f₀ s) (f₁ s) (f₂ s) (f₃ s)) (vec4 f₀' f₁' f₂' f₃') t := by
  have hpi : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s, f₃ s]) ![f₀', f₁', f₂', f₃'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hpi

/-- Continuous linear equivalence `ℝ ≃L[ℝ] Euc 1`. -/
noncomputable def euc1Equiv : ℝ ≃L[ℝ] Euc 1 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun t => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => t)
      invFun := fun x => x 0
      map_add' := fun _ _ => by ext i; rfl
      map_smul' := fun _ _ => by ext i; rfl
      left_inv := fun _ => rfl
      right_inv := fun x => by ext i; fin_cases i; rfl }

/-- Continuous linear equivalence `(ℝ × ℝ) ≃L[ℝ] Euc 2`. -/
noncomputable def euc2Equiv : (ℝ × ℝ) ≃L[ℝ] Euc 2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => vec2 p.1 p.2
      invFun := fun x => (x 0, x 1)
      map_add' := fun _ _ => vec2_ext rfl rfl
      map_smul' := fun _ _ => vec2_ext rfl rfl
      left_inv := fun _ => rfl
      right_inv := fun x => vec2_eta x }

/-- Continuous linear equivalence `(ℝ × Euc 2) ≃L[ℝ] Euc 3`. -/
noncomputable def euc3Equiv : (ℝ × Euc 2) ≃L[ℝ] Euc 3 :=
  (euc1Equiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Euc 2))).trans
    (prodEucEquiv (rfl : 1 + 2 = 3))

@[simp] lemma euc1Equiv_apply (t : ℝ) : euc1Equiv t 0 = t := rfl
@[simp] lemma euc1Equiv_symm_apply (x : Euc 1) : euc1Equiv.symm x = x 0 := rfl
@[simp] lemma euc2Equiv_apply (p : ℝ × ℝ) : euc2Equiv p = vec2 p.1 p.2 := rfl
@[simp] lemma euc2Equiv_symm_apply (x : Euc 2) : euc2Equiv.symm x = (x 0, x 1) := rfl

lemma deriv_coord_euc4 {γ : ℝ → Euc 4} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (i : Fin 4) :
    deriv γ t i = deriv (fun s => γ s i) t := by
  let L : Euc 4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv.symm

lemma differentiableAt_comp_vec2_fst {f : Euc 2 → Euc 4} {p : Euc 2}
    (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun t => f (vec2 t (p 1))) (p 0) := by
  have hline : HasDerivAt (fun t : ℝ => vec2 t (p 1)) (vec2 1 0) (p 0) :=
    hasDerivAt_vec2 (hasDerivAt_id (p 0)) (hasDerivAt_const (p 0) (p 1))
  have hf' : HasFDerivAt f (fderiv ℝ f p) (vec2 (p 0) (p 1)) := by
    rw [vec2_eta p]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p 0) hline).differentiableAt

lemma differentiableAt_comp_vec2_snd {f : Euc 2 → Euc 4} {p : Euc 2}
    (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun t => f (vec2 (p 0) t)) (p 1) := by
  have hline : HasDerivAt (fun t : ℝ => vec2 (p 0) t) (vec2 0 1) (p 1) :=
    hasDerivAt_vec2 (hasDerivAt_const (p 1) (p 0)) (hasDerivAt_id (p 1))
  have hf' : HasFDerivAt f (fderiv ℝ f p) (vec2 (p 0) (p 1)) := by
    rw [vec2_eta p]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p 1) hline).differentiableAt

lemma fderiv_apply_basis0_euc2 {f : Euc 2 → Euc 4} {p : Euc 2}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (vec2 1 0) = deriv (fun s => f (vec2 s (p 1))) (p 0) := by
  have hline : HasDerivAt (fun s : ℝ => vec2 s (p 1)) (vec2 1 0) (p 0) :=
    hasDerivAt_vec2 (hasDerivAt_id (p 0)) (hasDerivAt_const (p 0) (p 1))
  have hf' : HasFDerivAt f (fderiv ℝ f p) (vec2 (p 0) (p 1)) := by
    rw [vec2_eta p]
    exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => f (vec2 s (p 1))) (fderiv ℝ f p (vec2 1 0)) (p 0) :=
    hf'.comp_hasDerivAt (p 0) hline
  exact hcomp.deriv.symm

lemma fderiv_apply_basis1_euc2 {f : Euc 2 → Euc 4} {p : Euc 2}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (vec2 0 1) = deriv (fun s => f (vec2 (p 0) s)) (p 1) := by
  have hline : HasDerivAt (fun s : ℝ => vec2 (p 0) s) (vec2 0 1) (p 1) :=
    hasDerivAt_vec2 (hasDerivAt_const (p 1) (p 0)) (hasDerivAt_id (p 1))
  have hf' : HasFDerivAt f (fderiv ℝ f p) (vec2 (p 0) (p 1)) := by
    rw [vec2_eta p]
    exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => f (vec2 (p 0) s)) (fderiv ℝ f p (vec2 0 1)) (p 1) :=
    hf'.comp_hasDerivAt (p 1) hline
  exact hcomp.deriv.symm

/-- Expressing `fderiv ℝ f p v` as a linear combination of the two partial derivatives on `Euc 2`. -/
lemma fderiv_apply_euc2 {f : Euc 2 → Euc 4} {p v : Euc 2}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p v =
      v 0 • deriv (fun s => f (vec2 s (p 1))) (p 0) +
      v 1 • deriv (fun s => f (vec2 (p 0) s)) (p 1) := by
  have hv : v = v 0 • vec2 1 0 + v 1 • vec2 0 1 := by
    apply vec2_ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, fderiv_apply_basis0_euc2 hf, fderiv_apply_basis1_euc2 hf]

/-- Criterion for `fderiv ℝ f p : Euc 2 →L[ℝ] Euc 4` to be injective in terms of partial
derivatives. -/
lemma fderiv_injective_of_partials_linIndep {f : Euc 2 → Euc 4} {p : Euc 2}
    (hf : DifferentiableAt ℝ f p)
    (hli : ∀ a b : ℝ,
      a • deriv (fun s => f (vec2 s (p 1))) (p 0) +
      b • deriv (fun s => f (vec2 (p 0) s)) (p 1) = 0 → a = 0 ∧ b = 0) :
    Function.Injective (fderiv ℝ f p) := by
  intro v₁ v₂ hv
  have h0 : fderiv ℝ f p (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  rw [fderiv_apply_euc2 hf] at h0
  obtain ⟨hv0, hv1⟩ := hli ((v₁ - v₂) 0) ((v₁ - v₂) 1) h0
  exact vec2_ext (sub_eq_zero.mp hv0) (sub_eq_zero.mp hv1)

/-- The `4 × 4` Jacobian matrix of `transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ x₁ x₂` in the
standard basis of `Euc 4` has columns `[∂₀ f₁(x₁), ∂₁ f₁(x₁), ∂₀ f₂(x₂), ∂₁ f₂(x₂)]`. -/
lemma det_transverseDiffMap_eq_matrix_det {f₁ f₂ : Euc 2 → Euc 4} {x₁ x₂ : Euc 2}
    (hf₁ : DifferentiableAt ℝ f₁ x₁) (hf₂ : DifferentiableAt ℝ f₂ x₂) :
    LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ x₁ x₂).toLinearMap =
      Matrix.det (Matrix.of fun i j : Fin 4 =>
        match j with
        | 0 => deriv (fun s => f₁ (vec2 s (x₁ 1))) (x₁ 0) i
        | 1 => deriv (fun s => f₁ (vec2 (x₁ 0) s)) (x₁ 1) i
        | 2 => deriv (fun s => f₂ (vec2 s (x₂ 1))) (x₂ 0) i
        | 3 => deriv (fun s => f₂ (vec2 (x₂ 0) s)) (x₂ 1) i) := by
  let b : Module.Basis (Fin 4) ℝ (Euc 4) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (transverseDiffMap (rfl : 2 + 2 = 4) f₁ f₂ x₁ x₂
    (EuclideanSpace.basisFun (Fin 4) ℝ j)) i = _
  have hprojL : ∀ k : Fin 4, projLeft (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ k) =
      match k with
      | 0 => vec2 1 0
      | 1 => vec2 0 1
      | 2 => 0
      | 3 => 0 := by
    intro k
    fin_cases k <;> apply vec2_ext <;>
      simp [projLeft_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hprojR : ∀ k : Fin 4, projRight (rfl : 2 + 2 = 4) (EuclideanSpace.basisFun (Fin 4) ℝ k) =
      match k with
      | 0 => 0
      | 1 => 0
      | 2 => vec2 1 0
      | 3 => vec2 0 1 := by
    intro k
    fin_cases k <;> apply vec2_ext <;>
      simp [projRight_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  simp only [transverseDiffMap, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.comp_apply, hprojL, hprojR]
  fin_cases j
  · simp [fderiv_apply_basis0_euc2 hf₁]
  · simp [fderiv_apply_basis1_euc2 hf₁]
  · simp [fderiv_apply_basis0_euc2 hf₂]
  · simp [fderiv_apply_basis1_euc2 hf₂]

/-! #### Analytical Properties of `Real.smoothTransition` -/

private lemma hasDerivAt_expNegInvGlue_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹)) x :=
    ((hasDerivAt_inv hx.ne').neg).exp
  have h2 : Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹) = Real.exp (-x⁻¹) * x⁻¹ ^ 2 := by
    rw [neg_neg, inv_pow]
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.mpr hy]

private lemma hasDerivAt_smoothTransition_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.smoothTransition
      ((Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) +
        expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hg : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x :=
    hasDerivAt_expNegInvGlue_pos hx.1
  have hh_inner : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hh : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-(Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) x := by
    simpa [Function.comp_def] using (hasDerivAt_expNegInvGlue_pos h1x).comp x hh_inner
  have hdiv := hg.fun_div (hg.fun_add hh) (Real.smoothTransition.pos_denom x).ne'
  have hfun : Real.smoothTransition =
      fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)) := rfl
  rw [hfun]
  convert hdiv using 1
  ring

private lemma deriv_smoothTransition_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < deriv Real.smoothTransition x := by
  rw [(hasDerivAt_smoothTransition_Ioo hx).deriv]
  have hxpos : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hg : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hxpos
  have hh : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos h1x
  have h1 : 0 < Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) := by positivity
  have h2 : 0 < expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2) := by positivity
  have hden : 0 < (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by positivity
  exact div_pos (by linarith) hden

private lemma strictMonoOn_smoothTransition_Icc :
    StrictMonoOn Real.smoothTransition (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_smoothTransition_pos_of_mem_Ioo hx

private lemma smoothTransition_at_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  unfold Real.smoothTransition
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  have hpos : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  field_simp [hpos.ne']
  ring

private lemma hasDerivAt_smoothTransition_at_half :
    HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have h := hasDerivAt_smoothTransition_Ioo (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  convert h using 1
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hval : expNegInvGlue (1 / 2) = Real.exp (-2) := by simp [expNegInvGlue]
  rw [hsub, hval, hinv]
  have hexp : Real.exp (-2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]
  ring

private lemma deriv_smoothTransition_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  have hdiff : DifferentiableAt ℝ Real.smoothTransition x :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x
  have hwithin : HasDerivWithinAt Real.smoothTransition 0 (Iic (0 : ℝ)) x := by
    refine (hasDerivWithinAt_const x (Iic (0 : ℝ)) (0 : ℝ)).congr ?_ ?_
    · intro y hy
      exact Real.smoothTransition.zero_of_nonpos hy
    · exact Real.smoothTransition.zero_of_nonpos hx
  have huniq : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) x := uniqueDiffOn_Iic (0 : ℝ) x hx
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huniq, hwithin.derivWithin huniq]

private lemma deriv_smoothTransition_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  have hdiff : DifferentiableAt ℝ Real.smoothTransition x :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x
  have hwithin : HasDerivWithinAt Real.smoothTransition 0 (Ici (1 : ℝ)) x := by
    refine (hasDerivWithinAt_const x (Ici (1 : ℝ)) (1 : ℝ)).congr ?_ ?_
    · intro y hy
      exact Real.smoothTransition.one_of_one_le hy
    · exact Real.smoothTransition.one_of_one_le hx
  have huniq : UniqueDiffWithinAt ℝ (Ici (1 : ℝ)) x := uniqueDiffOn_Ici (1 : ℝ) x hx
  rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin huniq, hwithin.derivWithin huniq]

private lemma deriv_smoothTransition_nonneg (x : ℝ) :
    0 ≤ deriv Real.smoothTransition x := by
  by_cases h0 : x ≤ 0
  · rw [deriv_smoothTransition_of_nonpos h0]
  · by_cases h1 : 1 ≤ x
    · rw [deriv_smoothTransition_of_one_le h1]
    · push Not at h0 h1
      exact (deriv_smoothTransition_pos_of_mem_Ioo ⟨h0, h1⟩).le

end CoordHelpers

/-! ### Part 1: 4D General Position for 1-Manifolds & 2-Manifolds in `ℝ⁴` -/

section GeneralPosition4D

/-- The difference set `{γ₂ t₂ - γ₁ t₁ | t₁ ∈ s₁, t₂ ∈ s₂}` of two differentiable curves in `ℝ⁴`
has Lebesgue measure zero (`2 < 4`). -/
lemma volume_diff_curve_curve_eq_zero_4d
    {s₁ s₂ : Set ℝ} {γ₁ γ₂ : ℝ → Euc 4}
    (hγ₁ : DifferentiableOn ℝ γ₁ s₁) (hγ₂ : DifferentiableOn ℝ γ₂ s₂) :
    volume ((fun z : Euc 2 => γ₂ (z 1) - γ₁ (z 0)) '' (euc2Equiv '' (s₁ ×ˢ s₂))) = 0 := by
  let S : Set (Euc 2) := euc2Equiv '' (s₁ ×ˢ s₂)
  have h1 : DifferentiableOn ℝ (fun z : Euc 2 => γ₁ (z 0)) S :=
    hγ₁.comp (coord_differentiable 0).differentiableOn (by
      rintro _ ⟨⟨t₁, t₂⟩, ⟨ht₁, _⟩, rfl⟩
      simpa using ht₁)
  have h2 : DifferentiableOn ℝ (fun z : Euc 2 => γ₂ (z 1)) S :=
    hγ₂.comp (coord_differentiable 1).differentiableOn (by
      rintro _ ⟨⟨t₁, t₂⟩, ⟨_, ht₂⟩, rfl⟩
      simpa using ht₂)
  exact volume_image_eq_zero_of_lt (by norm_num : 2 < 4) (h2.sub h1)

/-- **4D General Position (Curve–Curve Disjointness)**:
Given two differentiable curves `γ₁, γ₂ : ℝ → Euc 4` on sets `s₁, s₂` and any `ε > 0`, there
exists `v : Euc 4` with `‖v‖ < ε` such that `(fun t => γ₁ t + v) '' s₁` and `γ₂ '' s₂` are
disjoint. -/
theorem exists_small_translation_disjoint_curve_curve_4d
    {s₁ s₂ : Set ℝ} {γ₁ γ₂ : ℝ → Euc 4}
    (hγ₁ : DifferentiableOn ℝ γ₁ s₁) (hγ₂ : DifferentiableOn ℝ γ₂ s₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc 4, ‖v‖ < ε ∧ Disjoint ((fun t => γ₁ t + v) '' s₁) (γ₂ '' s₂) := by
  let S : Set (Euc 2) := euc2Equiv '' (s₁ ×ˢ s₂)
  let F : Euc 2 → Euc 4 := fun z => γ₂ (z 1) - γ₁ (z 0)
  have h1 : DifferentiableOn ℝ (fun z : Euc 2 => γ₁ (z 0)) S :=
    hγ₁.comp (coord_differentiable 0).differentiableOn (by
      rintro _ ⟨⟨t₁, t₂⟩, ⟨ht₁, _⟩, rfl⟩
      simpa using ht₁)
  have h2 : DifferentiableOn ℝ (fun z : Euc 2 => γ₂ (z 1)) S :=
    hγ₂.comp (coord_differentiable 1).differentiableOn (by
      rintro _ ⟨⟨t₁, t₂⟩, ⟨_, ht₂⟩, rfl⟩
      simpa using ht₂)
  obtain ⟨v, hv_norm, hv_not⟩ :=
    exists_small_avoiding_image_of_lt (by norm_num : 2 < 4) (h2.sub h1) hε
  refine ⟨v, hv_norm, Set.disjoint_left.2 ?_⟩
  rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
  apply hv_not
  refine ⟨euc2Equiv (t₁, t₂), ⟨(t₁, t₂), ⟨ht₁, ht₂⟩, rfl⟩, ?_⟩
  change γ₂ t₂ - γ₁ t₁ = v
  rw [heq, add_sub_cancel_left]

/-- **4D General Position (Curve–Surface Disjointness)**:
Given a differentiable curve `γ : ℝ → Euc 4` on `s` and a differentiable surface
`f : Euc 2 → Euc 4` on `u`, for every `ε > 0` there exists `v : Euc 4` with `‖v‖ < ε` such that
`(fun t => γ t + v) '' s` and `f '' u` are disjoint (`3 < 4`). -/
theorem exists_small_translation_disjoint_curve_surface_4d
    {s : Set ℝ} {u : Set (Euc 2)} {γ : ℝ → Euc 4} {f : Euc 2 → Euc 4}
    (hγ : DifferentiableOn ℝ γ s) (hf : DifferentiableOn ℝ f u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc 4, ‖v‖ < ε ∧ Disjoint ((fun t => γ t + v) '' s) (f '' u) := by
  let S : Set (Euc 3) := euc3Equiv '' (s ×ˢ u)
  let pT : Euc 3 →L[ℝ] ℝ := euc1Equiv.symm.toContinuousLinearMap.comp (projLeft (rfl : 1 + 2 = 3))
  let pU : Euc 3 →L[ℝ] Euc 2 := projRight (rfl : 1 + 2 = 3)
  have h1 : DifferentiableOn ℝ (fun z : Euc 3 => γ (pT z)) S :=
    hγ.comp pT.differentiable.differentiableOn (by
      rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      simpa [pT, euc3Equiv] using ht)
  have h2 : DifferentiableOn ℝ (fun z : Euc 3 => f (pU z)) S :=
    hf.comp pU.differentiable.differentiableOn (by
      rintro _ ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩
      simpa [pU, euc3Equiv] using hx)
  obtain ⟨v, hv_norm, hv_not⟩ :=
    exists_small_avoiding_image_of_lt (by norm_num : 3 < 4) (h2.sub h1) hε
  refine ⟨v, hv_norm, Set.disjoint_left.2 ?_⟩
  rintro y ⟨t, ht, rfl⟩ ⟨x, hx, heq⟩
  apply hv_not
  refine ⟨euc3Equiv (t, x), ⟨(t, x), ⟨ht, hx⟩, rfl⟩, ?_⟩
  change f (pU (euc3Equiv (t, x))) - γ (pT (euc3Equiv (t, x))) = v
  have hpT : pT (euc3Equiv (t, x)) = t := by simp [pT, euc3Equiv]
  have hpU : pU (euc3Equiv (t, x)) = x := by simp [pU, euc3Equiv]
  rw [hpT, hpU, heq, add_sub_cancel_left]

/-- Measure-zero secant obstruction set in `ℝ⁴` for the exponential perturbation
`t ↦ γ t + Real.exp t • v`: any `v` outside this null set makes `t ↦ γ t + Real.exp t • v`
globally injective on `s`. -/
private lemma volume_exp_secant_eq_zero_4d
    {s : Set ℝ} {γ : ℝ → Euc 4} (hγ : DifferentiableOn ℝ γ s) :
    let Ω : Set (Euc 2) := {z : Euc 2 | z 0 ∈ s ∧ z 1 ∈ s ∧ z 0 < z 1}
    let Φ : Euc 2 → Euc 4 := fun z => (Real.exp (z 1) - Real.exp (z 0))⁻¹ • (γ (z 0) - γ (z 1))
    volume (Φ '' Ω) = 0 := by
  intro Ω Φ
  have hγ0 : DifferentiableOn ℝ (fun z : Euc 2 => γ (z 0)) Ω :=
    hγ.comp (coord_differentiable 0).differentiableOn (fun z hz => hz.1)
  have hγ1 : DifferentiableOn ℝ (fun z : Euc 2 => γ (z 1)) Ω :=
    hγ.comp (coord_differentiable 1).differentiableOn (fun z hz => hz.2.1)
  have hden : DifferentiableOn ℝ (fun z : Euc 2 => Real.exp (z 1) - Real.exp (z 0)) Ω :=
    ((Real.differentiable_exp.comp (coord_differentiable 1)).sub
      (Real.differentiable_exp.comp (coord_differentiable 0))).differentiableOn
  have hinv : DifferentiableOn ℝ (fun z : Euc 2 => (Real.exp (z 1) - Real.exp (z 0))⁻¹) Ω := by
    refine hden.inv fun z hz => ?_
    exact sub_ne_zero.mpr (Real.exp_lt_exp.mpr hz.2.2).ne'
  exact volume_image_eq_zero_of_lt (by norm_num : 2 < 4) (hinv.smul (hγ0.sub hγ1))

/-- Measure-zero surface-avoidance obstruction set in `ℝ⁴` for the exponential perturbation
`t ↦ γ t + Real.exp t • v`: any `v` outside this null set makes `(fun t => γ t + Real.exp t • v) '' s`
disjoint from `f '' u`. -/
private lemma volume_exp_surface_avoid_eq_zero_4d
    {s : Set ℝ} {u : Set (Euc 2)} {γ : ℝ → Euc 4} {f : Euc 2 → Euc 4}
    (hγ : DifferentiableOn ℝ γ s) (hf : DifferentiableOn ℝ f u) :
    let S : Set (Euc 3) := euc3Equiv '' (s ×ˢ u)
    let pT : Euc 3 →L[ℝ] ℝ := euc1Equiv.symm.toContinuousLinearMap.comp (projLeft (rfl : 1 + 2 = 3))
    let pU : Euc 3 →L[ℝ] Euc 2 := projRight (rfl : 1 + 2 = 3)
    let Ψ : Euc 3 → Euc 4 := fun z => (Real.exp (pT z))⁻¹ • (f (pU z) - γ (pT z))
    volume (Ψ '' S) = 0 := by
  intro S pT pU Ψ
  have hγ' : DifferentiableOn ℝ (fun z : Euc 3 => γ (pT z)) S :=
    hγ.comp pT.differentiable.differentiableOn (by
      rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      simpa [pT, euc3Equiv] using ht)
  have hf' : DifferentiableOn ℝ (fun z : Euc 3 => f (pU z)) S :=
    hf.comp pU.differentiable.differentiableOn (by
      rintro _ ⟨⟨t, x⟩, ⟨_, hx⟩, rfl⟩
      simpa [pU, euc3Equiv] using hx)
  have hinv : DifferentiableOn ℝ (fun z : Euc 3 => (Real.exp (pT z))⁻¹) S :=
    (Real.differentiable_exp.comp pT.differentiable).differentiableOn.inv
      fun z _ => (Real.exp_pos _).ne'
  exact volume_image_eq_zero_of_lt (by norm_num : 3 < 4) (hinv.smul (hf'.sub hγ'))

/-- Uniform positive lower bound `δ > 0` such that `‖v‖ < δ` preserves `deriv ≠ 0` along
`t ↦ γ t + Real.exp t • v` on a compact set `K ⊆ ℝ`. -/
private lemma exists_immersion_margin_exp_4d
    {K : Set ℝ} {γ : ℝ → Euc 4}
    (hK : IsCompact K) (hγ : ContDiff ℝ 1 γ)
    (himm : ∀ t ∈ K, deriv γ t ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Euc 4, ‖v‖ < δ →
      ∀ t ∈ K, deriv (fun s => γ s + Real.exp s • v) t ≠ 0 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ _ _ ht => ht.elim⟩
  · have hcont_d : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
    have hcont_q : Continuous (fun t : ℝ => ‖deriv γ t‖ / Real.exp t) :=
      hcont_d.norm.div Real.continuous_exp fun t => (Real.exp_pos t).ne'
    obtain ⟨t₀, ht₀K, ht₀min⟩ := hK.exists_isMinOn hKne hcont_q.continuousOn
    have hδ_pos : 0 < ‖deriv γ t₀‖ / Real.exp t₀ :=
      div_pos (norm_pos_iff.mpr (himm t₀ ht₀K)) (Real.exp_pos t₀)
    refine ⟨‖deriv γ t₀‖ / Real.exp t₀, hδ_pos, fun v hv t ht => ?_⟩
    have hdγ : HasDerivAt γ (deriv γ t) t :=
      (hγ.differentiable one_ne_zero t).hasDerivAt
    have hdexp : HasDerivAt (fun s : ℝ => Real.exp s • v) (Real.exp t • v) t :=
      (Real.hasDerivAt_exp t).smul_const v
    have hderiv : deriv (fun s => γ s + Real.exp s • v) t = deriv γ t + Real.exp t • v :=
      (hdγ.add hdexp).deriv
    rw [hderiv]
    intro hzero
    have hnorm_eq : ‖deriv γ t‖ = Real.exp t * ‖v‖ := by
      have heq : deriv γ t = -(Real.exp t • v) := eq_neg_of_add_eq_zero_left hzero
      rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    have hle : ‖deriv γ t₀‖ / Real.exp t₀ ≤ ‖deriv γ t‖ / Real.exp t := ht₀min ht
    have hlt : ‖v‖ < ‖deriv γ t‖ / Real.exp t := lt_of_lt_of_le hv hle
    have hlt' : Real.exp t * ‖v‖ < ‖deriv γ t‖ := by
      rwa [lt_div_iff₀ (Real.exp_pos t), mul_comm] at hlt
    linarith

/-- **Whitney Embedding Perturbation for Immersed Curves in `ℝ⁴` (on compact `K`)**:
For any `C¹` curve `γ : ℝ → Euc 4` that is an immersion on a compact set `K ⊆ ℝ`
(`∀ t ∈ K, deriv γ t ≠ 0`) and any `ε > 0`, there exists `v : Euc 4` with `‖v‖ < ε` such that
`γ_v(t) := γ t + Real.exp t • v` is globally injective on `K`, an immersion on `K`, and a
topological embedding of `K` into `Euc 4`. -/
theorem exists_small_linear_perturbation_immersed_curve_injective_4d_of_isCompact
    {K : Set ℝ} {γ : ℝ → Euc 4}
    (hK : IsCompact K) (hγ : ContDiff ℝ 1 γ)
    (himm : ∀ t ∈ K, deriv γ t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc 4, ‖v‖ < ε ∧
      Set.InjOn (fun t => γ t + Real.exp t • v) K ∧
      (∀ t ∈ K, deriv (fun s => γ s + Real.exp s • v) t ≠ 0) ∧
      Topology.IsEmbedding (K.domRestrict (fun t => γ t + Real.exp t • v)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_immersion_margin_exp_4d hK hγ himm
  let r : ℝ := min ε δ
  have hr_pos : 0 < r := lt_min hε hδ_pos
  let Ω : Set (Euc 2) := {z : Euc 2 | z 0 ∈ K ∧ z 1 ∈ K ∧ z 0 < z 1}
  let Φ : Euc 2 → Euc 4 := fun z => (Real.exp (z 1) - Real.exp (z 0))⁻¹ • (γ (z 0) - γ (z 1))
  have hnull : volume (Φ '' Ω) = 0 :=
    volume_exp_secant_eq_zero_4d (hγ.differentiable one_ne_zero).differentiableOn
  have hball_ne : volume (Metric.ball (0 : Euc 4) r) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hr_pos)
  have hnot_sub : ¬ Metric.ball (0 : Euc 4) r ⊆ Φ '' Ω :=
    fun hsub => hball_ne (measure_mono_null hsub hnull)
  obtain ⟨v, hv_ball, hv_not⟩ := Set.not_subset.1 hnot_sub
  have hv_norm : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  have hinj : Set.InjOn (fun t => γ t + Real.exp t • v) K := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hv_not
      refine ⟨vec2 t₁ t₂, ⟨ht₁, ht₂, hlt⟩, ?_⟩
      change (Real.exp t₂ - Real.exp t₁)⁻¹ • (γ t₁ - γ t₂) = v
      have hpos : 0 < Real.exp t₂ - Real.exp t₁ := sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
      have hsmul : (Real.exp t₂ - Real.exp t₁) • v = γ t₁ - γ t₂ := by
        rw [sub_smul]
        have hsub : γ t₁ - γ t₂ = Real.exp t₂ • v - Real.exp t₁ • v := by
          rw [sub_eq_sub_iff_add_eq_add]
          simpa [add_comm] using heq
        exact hsub.symm
      rw [← hsmul, inv_smul_smul₀ hpos.ne']
    · apply hv_not
      refine ⟨vec2 t₂ t₁, ⟨ht₂, ht₁, hgt⟩, ?_⟩
      change (Real.exp t₁ - Real.exp t₂)⁻¹ • (γ t₂ - γ t₁) = v
      have hpos : 0 < Real.exp t₁ - Real.exp t₂ := sub_pos.mpr (Real.exp_lt_exp.mpr hgt)
      have hsmul : (Real.exp t₁ - Real.exp t₂) • v = γ t₂ - γ t₁ := by
        rw [sub_smul]
        have hsub : γ t₂ - γ t₁ = Real.exp t₁ • v - Real.exp t₂ • v := by
          rw [sub_eq_sub_iff_add_eq_add]
          simpa [add_comm] using heq.symm
        exact hsub.symm
      rw [← hsmul, inv_smul_smul₀ hpos.ne']
  have hcont : Continuous (K.domRestrict (fun t => γ t + Real.exp t • v)) :=
    ((hγ.continuous.add (Real.continuous_exp.smul continuous_const)).continuousOn).domRestrict
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hemb : Topology.IsEmbedding (K.domRestrict (fun t => γ t + Real.exp t • v)) :=
    (hcont.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).isEmbedding
  exact ⟨v, lt_of_lt_of_le hv_norm (min_le_left _ _), hinj,
    hδ v (lt_of_lt_of_le hv_norm (min_le_right _ _)), hemb⟩

/-- **Whitney Embedding Perturbation for Immersed Curves in `ℝ⁴` on `[a, b]`**:
For any `C¹` curve `γ : ℝ → Euc 4` with `deriv γ t ≠ 0` on `Icc a b` and `ε > 0`, there exists
`v : Euc 4` with `‖v‖ < ε` such that `t ↦ γ t + Real.exp t • v` is an injective `C¹` immersion
(and topological embedding) on `Icc a b`. -/
theorem exists_small_linear_perturbation_immersed_curve_injective_4d
    {a b : ℝ} {γ : ℝ → Euc 4}
    (hγ : ContDiff ℝ 1 γ)
    (himm : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc 4, ‖v‖ < ε ∧
      Set.InjOn (fun t => γ t + Real.exp t • v) (Icc a b) ∧
      (∀ t ∈ Icc a b, deriv (fun s => γ s + Real.exp s • v) t ≠ 0) ∧
      Topology.IsEmbedding ((Icc a b).domRestrict (fun t => γ t + Real.exp t • v)) :=
  exists_small_linear_perturbation_immersed_curve_injective_4d_of_isCompact
    isCompact_Icc hγ himm hε

/-- **Simultaneous Curve Embedding and Disjointness from Finite Families of Surfaces in `ℝ⁴`**:
Given a `C¹` curve `γ : ℝ → Euc 4` that is an immersion on a compact set `K ⊆ ℝ`, a finite family
of differentiable surfaces `f : ι → Euc 2 → Euc 4` on sets `u : ι → Set (Euc 2)`, and `ε > 0`,
there exists `v : Euc 4` with `‖v‖ < ε` such that `γ_v(t) := γ t + Real.exp t • v` is
simultaneously globally injective on `K`, an immersion on `K`, a topological embedding of `K`, and
disjoint from `f i '' u i` for every `i : ι`. -/
theorem exists_small_linear_perturbation_disjoint_from_finite_surfaces_4d
    {ι : Type*} [Finite ι]
    {K : Set ℝ} {γ : ℝ → Euc 4}
    {u : ι → Set (Euc 2)} {f : ι → Euc 2 → Euc 4}
    (hK : IsCompact K) (hγ : ContDiff ℝ 1 γ)
    (himm : ∀ t ∈ K, deriv γ t ≠ 0)
    (hf : ∀ i, DifferentiableOn ℝ (f i) (u i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc 4, ‖v‖ < ε ∧
      Set.InjOn (fun t => γ t + Real.exp t • v) K ∧
      (∀ t ∈ K, deriv (fun s => γ s + Real.exp s • v) t ≠ 0) ∧
      Topology.IsEmbedding (K.domRestrict (fun t => γ t + Real.exp t • v)) ∧
      ∀ i, Disjoint ((fun t => γ t + Real.exp t • v) '' K) (f i '' u i) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_immersion_margin_exp_4d hK hγ himm
  let r : ℝ := min ε δ
  have hr_pos : 0 < r := lt_min hε hδ_pos
  let Ω : Set (Euc 2) := {z : Euc 2 | z 0 ∈ K ∧ z 1 ∈ K ∧ z 0 < z 1}
  let Φ : Euc 2 → Euc 4 := fun z => (Real.exp (z 1) - Real.exp (z 0))⁻¹ • (γ (z 0) - γ (z 1))
  let pT : Euc 3 →L[ℝ] ℝ := euc1Equiv.symm.toContinuousLinearMap.comp (projLeft (rfl : 1 + 2 = 3))
  let pU : Euc 3 →L[ℝ] Euc 2 := projRight (rfl : 1 + 2 = 3)
  let S : ι → Set (Euc 3) := fun i => euc3Equiv '' (K ×ˢ u i)
  let Ψ : ι → Euc 3 → Euc 4 := fun i z => (Real.exp (pT z))⁻¹ • (f i (pU z) - γ (pT z))
  let bad : Set (Euc 4) := (Φ '' Ω) ∪ ⋃ i : ι, Ψ i '' S i
  have hbad_null : volume bad = 0 := by
    have h1 : volume (Φ '' Ω) = 0 :=
      volume_exp_secant_eq_zero_4d (hγ.differentiable one_ne_zero).differentiableOn
    have h2 : volume (⋃ i : ι, Ψ i '' S i) = 0 := by
      rw [measure_iUnion_null_iff]
      intro i
      exact volume_exp_surface_avoid_eq_zero_4d
        (hγ.differentiable one_ne_zero).differentiableOn (hf i)
    exact measure_union_null h1 h2
  have hball_ne : volume (Metric.ball (0 : Euc 4) r) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hr_pos)
  have hnot_sub : ¬ Metric.ball (0 : Euc 4) r ⊆ bad :=
    fun hsub => hball_ne (measure_mono_null hsub hbad_null)
  obtain ⟨v, hv_ball, hv_not⟩ := Set.not_subset.1 hnot_sub
  have hv_norm : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  have hv_not_sec : v ∉ Φ '' Ω := fun h => hv_not (Or.inl h)
  have hv_not_surf : ∀ i, v ∉ Ψ i '' S i := fun i h => hv_not (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))
  have hinj : Set.InjOn (fun t => γ t + Real.exp t • v) K := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply hv_not_sec
      refine ⟨vec2 t₁ t₂, ⟨ht₁, ht₂, hlt⟩, ?_⟩
      change (Real.exp t₂ - Real.exp t₁)⁻¹ • (γ t₁ - γ t₂) = v
      have hpos : 0 < Real.exp t₂ - Real.exp t₁ := sub_pos.mpr (Real.exp_lt_exp.mpr hlt)
      have hsmul : (Real.exp t₂ - Real.exp t₁) • v = γ t₁ - γ t₂ := by
        rw [sub_smul]
        have hsub : γ t₁ - γ t₂ = Real.exp t₂ • v - Real.exp t₁ • v := by
          rw [sub_eq_sub_iff_add_eq_add]
          simpa [add_comm] using heq
        exact hsub.symm
      rw [← hsmul, inv_smul_smul₀ hpos.ne']
    · apply hv_not_sec
      refine ⟨vec2 t₂ t₁, ⟨ht₂, ht₁, hgt⟩, ?_⟩
      change (Real.exp t₁ - Real.exp t₂)⁻¹ • (γ t₂ - γ t₁) = v
      have hpos : 0 < Real.exp t₁ - Real.exp t₂ := sub_pos.mpr (Real.exp_lt_exp.mpr hgt)
      have hsmul : (Real.exp t₁ - Real.exp t₂) • v = γ t₂ - γ t₁ := by
        rw [sub_smul]
        have hsub : γ t₂ - γ t₁ = Real.exp t₁ • v - Real.exp t₂ • v := by
          rw [sub_eq_sub_iff_add_eq_add]
          simpa [add_comm] using heq.symm
        exact hsub.symm
      rw [← hsmul, inv_smul_smul₀ hpos.ne']
  have hdisj : ∀ i, Disjoint ((fun t => γ t + Real.exp t • v) '' K) (f i '' u i) := by
    intro i
    rw [Set.disjoint_left]
    rintro y ⟨t, ht, rfl⟩ ⟨x, hx, heq⟩
    apply hv_not_surf i
    refine ⟨euc3Equiv (t, x), ⟨(t, x), ⟨ht, hx⟩, rfl⟩, ?_⟩
    change (Real.exp (pT (euc3Equiv (t, x))))⁻¹ •
      (f i (pU (euc3Equiv (t, x))) - γ (pT (euc3Equiv (t, x)))) = v
    have hpT : pT (euc3Equiv (t, x)) = t := by simp [pT, euc3Equiv]
    have hpU : pU (euc3Equiv (t, x)) = x := by simp [pU, euc3Equiv]
    rw [hpT, hpU, heq, add_sub_cancel_left, inv_smul_smul₀ (Real.exp_pos t).ne']
  have hcont : Continuous (K.domRestrict (fun t => γ t + Real.exp t • v)) :=
    ((hγ.continuous.add (Real.continuous_exp.smul continuous_const)).continuousOn).domRestrict
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hemb : Topology.IsEmbedding (K.domRestrict (fun t => γ t + Real.exp t • v)) :=
    (hcont.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).isEmbedding
  exact ⟨v, lt_of_lt_of_le hv_norm (min_le_left _ _), hinj,
    hδ v (lt_of_lt_of_le hv_norm (min_le_right _ _)), hemb, hdisj⟩

/-- **Fixed-Endpoint 4D Embedded Curve Perturbation**:
Given a `C¹` immersed arc `γ : ℝ → Euc 4` on `[a, b]` (`a < b`) with distinct endpoints
`γ a ≠ γ b`, a finite family of differentiable surfaces `f : ι → Euc 2 → Euc 4` on `u : ι → Set (Euc 2)`,
and `ε > 0`, there exist `v₁, v₂ : Euc 4` with `‖v₁‖ < ε`, `‖v₂‖ < ε` such that the
endpoint-fixing perturbation
`γ'(t) := γ t + ((t - a) * (b - t)) • v₁ + (t * (t - a) * (b - t)) • v₂`
satisfies `γ' a = γ a`, `γ' b = γ b`, is a globally injective `C¹` immersion (and embedding) on
`Icc a b`, and has open interior `γ' '' Ioo a b` disjoint from every surface `f i '' u i`. -/
theorem exists_small_fixed_endpoint_embedded_curve_4d
    {ι : Type*} [Finite ι]
    {a b : ℝ} (hab : a < b) {γ : ℝ → Euc 4}
    {u : ι → Set (Euc 2)} {f : ι → Euc 2 → Euc 4}
    (hγ : ContDiff ℝ 1 γ)
    (himm : ∀ t ∈ Icc a b, deriv γ t ≠ 0)
    (hend : γ a ≠ γ b)
    (hf : ∀ i, DifferentiableOn ℝ (f i) (u i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v₁ v₂ : Euc 4, ‖v₁‖ < ε ∧ ‖v₂‖ < ε ∧
      let p : ℝ → ℝ := fun t => (t - a) * (b - t)
      let q : ℝ → ℝ := fun t => t * (t - a) * (b - t)
      let γ' : ℝ → Euc 4 := fun t => γ t + p t • v₁ + q t • v₂
      γ' a = γ a ∧ γ' b = γ b ∧
      Set.InjOn γ' (Icc a b) ∧
      (∀ t ∈ Icc a b, deriv γ' t ≠ 0) ∧
      Topology.IsEmbedding ((Icc a b).domRestrict γ') ∧
      ∀ i, Disjoint (γ' '' Ioo a b) (f i '' u i) := by
  let p : ℝ → ℝ := fun t => (t - a) * (b - t)
  let q : ℝ → ℝ := fun t => t * (t - a) * (b - t)
  have hp_diff : Differentiable ℝ p :=
    (differentiable_id.sub (differentiable_const a)).mul
      ((differentiable_const b).sub differentiable_id)
  have hq_diff : Differentiable ℝ q :=
    (differentiable_id.mul (differentiable_id.sub (differentiable_const a))).mul
      ((differentiable_const b).sub differentiable_id)
  have hp_c1 : ContDiff ℝ 1 p :=
    (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
  have hq_c1 : ContDiff ℝ 1 q :=
    (contDiff_id.mul (contDiff_id.sub contDiff_const)).mul (contDiff_const.sub contDiff_id)
  -- Step 1: Margin `δ > 0` preserving `deriv γ' t ≠ 0` on `Icc a b` whenever `‖v₁‖, ‖v₂‖ < δ`.
  have hmargin : ∃ δ : ℝ, 0 < δ ∧ ∀ v₁ v₂ : Euc 4, ‖v₁‖ < δ → ‖v₂‖ < δ →
      ∀ t ∈ Icc a b, deriv (fun s => γ s + p s • v₁ + q s • v₂) t ≠ 0 := by
    have hKne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
    have hcont_d : Continuous (fun t => ‖deriv γ t‖) := (hγ.continuous_deriv le_rfl).norm
    obtain ⟨t₀, ht₀, ht₀min⟩ := isCompact_Icc.exists_isMinOn hKne hcont_d.continuousOn
    have hm_pos : 0 < ‖deriv γ t₀‖ := norm_pos_iff.mpr (himm t₀ ht₀)
    have hcont_pq : Continuous (fun t => |deriv p t| + |deriv q t| + 1) :=
      ((hp_c1.continuous_deriv le_rfl).abs.add
        (hq_c1.continuous_deriv le_rfl).abs).add continuous_const
    obtain ⟨t₁, ht₁, ht₁max⟩ := isCompact_Icc.exists_isMaxOn hKne hcont_pq.continuousOn
    have hM_pos : 0 < |deriv p t₁| + |deriv q t₁| + 1 := by positivity
    refine ⟨‖deriv γ t₀‖ / (|deriv p t₁| + |deriv q t₁| + 1), div_pos hm_pos hM_pos,
      fun v₁ v₂ hv₁ hv₂ t ht => ?_⟩
    have hd : deriv (fun s => γ s + p s • v₁ + q s • v₂) t =
        deriv γ t + deriv p t • v₁ + deriv q t • v₂ := by
      have h1 : HasDerivAt γ (deriv γ t) t := (hγ.differentiable one_ne_zero t).hasDerivAt
      have h2 : HasDerivAt (fun s => p s • v₁) (deriv p t • v₁) t :=
        (hp_diff t).hasDerivAt.smul_const v₁
      have h3 : HasDerivAt (fun s => q s • v₂) (deriv q t • v₂) t :=
        (hq_diff t).hasDerivAt.smul_const v₂
      exact ((h1.add h2).add h3).deriv
    rw [hd]
    intro hzero
    have hnorm_le : ‖deriv γ t‖ ≤ |deriv p t| * ‖v₁‖ + |deriv q t| * ‖v₂‖ := by
      have heq : deriv γ t = -(deriv p t • v₁ + deriv q t • v₂) := by
        rw [add_assoc] at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      calc ‖deriv γ t‖ = ‖deriv p t • v₁ + deriv q t • v₂‖ := by rw [heq, norm_neg]
        _ ≤ ‖deriv p t • v₁‖ + ‖deriv q t • v₂‖ := norm_add_le _ _
        _ = |deriv p t| * ‖v₁‖ + |deriv q t| * ‖v₂‖ := by
          simp [norm_smul, Real.norm_eq_abs]
    set δ := ‖deriv γ t₀‖ / (|deriv p t₁| + |deriv q t₁| + 1)
    have hle1 : |deriv p t| * ‖v₁‖ + |deriv q t| * ‖v₂‖ ≤
        (|deriv p t| + |deriv q t|) * max ‖v₁‖ ‖v₂‖ := by
      have h1 : |deriv p t| * ‖v₁‖ ≤ |deriv p t| * max ‖v₁‖ ‖v₂‖ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      have h2 : |deriv q t| * ‖v₂‖ ≤ |deriv q t| * max ‖v₁‖ ‖v₂‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
      linarith
    have hlt_max : max ‖v₁‖ ‖v₂‖ < δ := max_lt hv₁ hv₂
    have hM_ge : |deriv p t| + |deriv q t| + 1 ≤ |deriv p t₁| + |deriv q t₁| + 1 := ht₁max ht
    have hlt2 : (|deriv p t| + |deriv q t|) * max ‖v₁‖ ‖v₂‖ < ‖deriv γ t₀‖ := by
      have hstep1 : (|deriv p t| + |deriv q t|) * max ‖v₁‖ ‖v₂‖ <
          (|deriv p t| + |deriv q t| + 1) * δ := by
        have hnonneg : 0 ≤ max ‖v₁‖ ‖v₂‖ := le_trans (norm_nonneg v₁) (le_max_left _ _)
        have hpos_δ : 0 < δ := div_pos hm_pos hM_pos
        nlinarith [abs_nonneg (deriv p t), abs_nonneg (deriv q t)]
      have hstep2 : (|deriv p t| + |deriv q t| + 1) * δ ≤
          (|deriv p t₁| + |deriv q t₁| + 1) * δ :=
        mul_le_mul_of_nonneg_right hM_ge (div_pos hm_pos hM_pos).le
      have hstep3 : (|deriv p t₁| + |deriv q t₁| + 1) * δ = ‖deriv γ t₀‖ :=
        mul_div_cancel₀ _ hM_pos.ne'
      linarith
    have hmin : ‖deriv γ t₀‖ ≤ ‖deriv γ t‖ := ht₀min ht
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hmargin
  let r : ℝ := min ε δ
  have hr_pos : 0 < r := lt_min hε hδ_pos
  -- Step 2: Work in `Euc 8 ≃ Euc 4 × Euc 4` and show all bad parameter sets have measure zero!
  let e8 : (Euc 4 × Euc 4) ≃L[ℝ] Euc 8 := prodEucEquiv (rfl : 4 + 4 = 8)
  -- Bad set 1: `γ' t = γ a` for `t ∈ (a, b)` (5D → 8D, `5 < 8`)
  let e5 : (ℝ × Euc 4) ≃L[ℝ] Euc 5 :=
    (euc1Equiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Euc 4))).trans
      (prodEucEquiv (rfl : 1 + 4 = 5))
  let p5t : Euc 5 →L[ℝ] ℝ := euc1Equiv.symm.toContinuousLinearMap.comp (projLeft (rfl : 1 + 4 = 5))
  let p5v : Euc 5 →L[ℝ] Euc 4 := projRight (rfl : 1 + 4 = 5)
  let S5 : Set (Euc 5) := e5 '' (Ioo a b ×ˢ Set.univ)
  let F_a : Euc 5 → Euc 8 := fun z =>
    e8 ((p (p5t z))⁻¹ • (γ a - γ (p5t z) - q (p5t z) • p5v z), p5v z)
  let F_b : Euc 5 → Euc 8 := fun z =>
    e8 ((p (p5t z))⁻¹ • (γ b - γ (p5t z) - q (p5t z) • p5v z), p5v z)
  have hS5_pos : ∀ z ∈ S5, 0 < p (p5t z) := by
    rintro _ ⟨⟨t, v⟩, ⟨ht, _⟩, rfl⟩
    have ht' : p5t (e5 (t, v)) = t := by simp [p5t, e5]
    rw [ht']
    exact mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  have hF_a_null : volume (F_a '' S5) = 0 := by
    have hp_inv : DifferentiableOn ℝ (fun z : Euc 5 => (p (p5t z))⁻¹) S5 :=
      (hp_diff.comp p5t.differentiable).differentiableOn.inv fun z hz => (hS5_pos z hz).ne'
    have hnum : DifferentiableOn ℝ
        (fun z : Euc 5 => γ a - γ (p5t z) - q (p5t z) • p5v z) S5 :=
      (((differentiable_const (γ a)).sub
        ((hγ.differentiable one_ne_zero).comp p5t.differentiable)).sub
        ((hq_diff.comp p5t.differentiable).smul p5v.differentiable)).differentiableOn
    exact volume_image_eq_zero_of_lt (by norm_num : 5 < 8)
      (e8.toContinuousLinearMap.differentiable.comp_differentiableOn
        ((hp_inv.smul hnum).prodMk p5v.differentiable.differentiableOn))
  have hF_b_null : volume (F_b '' S5) = 0 := by
    have hp_inv : DifferentiableOn ℝ (fun z : Euc 5 => (p (p5t z))⁻¹) S5 :=
      (hp_diff.comp p5t.differentiable).differentiableOn.inv fun z hz => (hS5_pos z hz).ne'
    have hnum : DifferentiableOn ℝ
        (fun z : Euc 5 => γ b - γ (p5t z) - q (p5t z) • p5v z) S5 :=
      (((differentiable_const (γ b)).sub
        ((hγ.differentiable one_ne_zero).comp p5t.differentiable)).sub
        ((hq_diff.comp p5t.differentiable).smul p5v.differentiable)).differentiableOn
    exact volume_image_eq_zero_of_lt (by norm_num : 5 < 8)
      (e8.toContinuousLinearMap.differentiable.comp_differentiableOn
        ((hp_inv.smul hnum).prodMk p5v.differentiable.differentiableOn))
  -- Bad set 2: `γ' t₁ = γ' t₂` for `t₁, t₂ ∈ (a, b), t₁ < t₂` (6D → 8D, `6 < 8`)
  let e6 : (Euc 2 × Euc 4) ≃L[ℝ] Euc 6 := prodEucEquiv (rfl : 2 + 4 = 6)
  let p6t : Euc 6 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 4 = 6)
  let p6v : Euc 6 →L[ℝ] Euc 4 := projRight (rfl : 2 + 4 = 6)
  let S6p : Set (Euc 6) :=
    {z : Euc 6 | p6t z 0 ∈ Ioo a b ∧ p6t z 1 ∈ Ioo a b ∧ p (p6t z 1) - p (p6t z 0) ≠ 0}
  let S6q : Set (Euc 6) :=
    {z : Euc 6 | p6t z 0 ∈ Ioo a b ∧ p6t z 1 ∈ Ioo a b ∧ q (p6t z 1) - q (p6t z 0) ≠ 0}
  let F_p : Euc 6 → Euc 8 := fun z =>
    e8 ((p (p6t z 1) - p (p6t z 0))⁻¹ •
      (γ (p6t z 0) - γ (p6t z 1) - (q (p6t z 1) - q (p6t z 0)) • p6v z), p6v z)
  let F_q : Euc 6 → Euc 8 := fun z =>
    e8 (p6v z, (q (p6t z 1) - q (p6t z 0))⁻¹ •
      (γ (p6t z 0) - γ (p6t z 1) - (p (p6t z 1) - p (p6t z 0)) • p6v z))
  have hF_p_null : volume (F_p '' S6p) = 0 := by
    have ht0 : Differentiable ℝ (fun z : Euc 6 => p6t z 0) :=
      (coord_differentiable 0).comp p6t.differentiable
    have ht1 : Differentiable ℝ (fun z : Euc 6 => p6t z 1) :=
      (coord_differentiable 1).comp p6t.differentiable
    have hinv : DifferentiableOn ℝ (fun z : Euc 6 => (p (p6t z 1) - p (p6t z 0))⁻¹) S6p :=
      ((hp_diff.comp ht1).sub (hp_diff.comp ht0)).differentiableOn.inv fun z hz => hz.2.2
    have hnum : DifferentiableOn ℝ
        (fun z : Euc 6 => γ (p6t z 0) - γ (p6t z 1) - (q (p6t z 1) - q (p6t z 0)) • p6v z) S6p :=
      ((((hγ.differentiable one_ne_zero).comp ht0).sub
        ((hγ.differentiable one_ne_zero).comp ht1)).sub
        (((hq_diff.comp ht1).sub (hq_diff.comp ht0)).smul p6v.differentiable)).differentiableOn
    exact volume_image_eq_zero_of_lt (by norm_num : 6 < 8)
      (e8.toContinuousLinearMap.differentiable.comp_differentiableOn
        ((hinv.smul hnum).prodMk p6v.differentiable.differentiableOn))
  have hF_q_null : volume (F_q '' S6q) = 0 := by
    have ht0 : Differentiable ℝ (fun z : Euc 6 => p6t z 0) :=
      (coord_differentiable 0).comp p6t.differentiable
    have ht1 : Differentiable ℝ (fun z : Euc 6 => p6t z 1) :=
      (coord_differentiable 1).comp p6t.differentiable
    have hinv : DifferentiableOn ℝ (fun z : Euc 6 => (q (p6t z 1) - q (p6t z 0))⁻¹) S6q :=
      ((hq_diff.comp ht1).sub (hq_diff.comp ht0)).differentiableOn.inv fun z hz => hz.2.2
    have hnum : DifferentiableOn ℝ
        (fun z : Euc 6 => γ (p6t z 0) - γ (p6t z 1) - (p (p6t z 1) - p (p6t z 0)) • p6v z) S6q :=
      ((((hγ.differentiable one_ne_zero).comp ht0).sub
        ((hγ.differentiable one_ne_zero).comp ht1)).sub
        (((hp_diff.comp ht1).sub (hp_diff.comp ht0)).smul p6v.differentiable)).differentiableOn
    exact volume_image_eq_zero_of_lt (by norm_num : 6 < 8)
      (e8.toContinuousLinearMap.differentiable.comp_differentiableOn
        (p6v.differentiable.differentiableOn.prodMk (hinv.smul hnum)))
  -- Bad set 3: `γ' t = f i x` for `t ∈ (a, b), x ∈ u i` (7D → 8D, `7 < 8`)
  let e7 : ((ℝ × Euc 2) × Euc 4) ≃L[ℝ] Euc 7 :=
    (euc3Equiv.prodCongr (ContinuousLinearEquiv.refl ℝ (Euc 4))).trans
      (prodEucEquiv (rfl : 3 + 4 = 7))
  let p7t : Euc 7 →L[ℝ] ℝ :=
    (euc1Equiv.symm.toContinuousLinearMap.comp (projLeft (rfl : 1 + 2 = 3))).comp
      (projLeft (rfl : 3 + 4 = 7))
  let p7x : Euc 7 →L[ℝ] Euc 2 := (projRight (rfl : 1 + 2 = 3)).comp (projLeft (rfl : 3 + 4 = 7))
  let p7v : Euc 7 →L[ℝ] Euc 4 := projRight (rfl : 3 + 4 = 7)
  let S7 : ι → Set (Euc 7) := fun i => e7 '' ((Ioo a b ×ˢ u i) ×ˢ Set.univ)
  let F_s : ι → Euc 7 → Euc 8 := fun i z =>
    e8 ((p (p7t z))⁻¹ • (f i (p7x z) - γ (p7t z) - q (p7t z) • p7v z), p7v z)
  have hF_s_null : ∀ i, volume (F_s i '' S7 i) = 0 := by
    intro i
    have hS7_pos : ∀ z ∈ S7 i, 0 < p (p7t z) := by
      rintro _ ⟨⟨⟨t, x⟩, v⟩, ⟨⟨ht, _⟩, _⟩, rfl⟩
      have ht' : p7t (e7 ((t, x), v)) = t := by simp [p7t, e7, euc3Equiv]
      rw [ht']
      exact mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    have hinv : DifferentiableOn ℝ (fun z : Euc 7 => (p (p7t z))⁻¹) (S7 i) :=
      (hp_diff.comp p7t.differentiable).differentiableOn.inv fun z hz => (hS7_pos z hz).ne'
    have hfi : DifferentiableOn ℝ (fun z : Euc 7 => f i (p7x z)) (S7 i) :=
      (hf i).comp p7x.differentiable.differentiableOn (by
        rintro _ ⟨⟨⟨t, x⟩, v⟩, ⟨⟨_, hx⟩, _⟩, rfl⟩
        simpa [p7x, e7, euc3Equiv] using hx)
    have hnum : DifferentiableOn ℝ
        (fun z : Euc 7 => f i (p7x z) - γ (p7t z) - q (p7t z) • p7v z) (S7 i) :=
      (hfi.sub ((hγ.differentiable one_ne_zero).comp p7t.differentiable).differentiableOn).sub
        ((hq_diff.comp p7t.differentiable).smul p7v.differentiable).differentiableOn
    exact volume_image_eq_zero_of_lt (by norm_num : 7 < 8)
      (e8.toContinuousLinearMap.differentiable.comp_differentiableOn
        ((hinv.smul hnum).prodMk p7v.differentiable.differentiableOn))
  let bad : Set (Euc 8) :=
    (F_a '' S5) ∪ (F_b '' S5) ∪ (F_p '' S6p) ∪ (F_q '' S6q) ∪ ⋃ i : ι, F_s i '' S7 i
  have hbad_null : volume bad = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null (measure_union_null
      hF_a_null hF_b_null) hF_p_null) hF_q_null) ?_
    rw [measure_iUnion_null_iff]
    exact hF_s_null
  have hball_ne : volume (Metric.ball (0 : Euc 8) r) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hr_pos)
  have hnot_sub : ¬ Metric.ball (0 : Euc 8) r ⊆ bad :=
    fun hsub => hball_ne (measure_mono_null hsub hbad_null)
  obtain ⟨w, hw_ball, hw_not⟩ := Set.not_subset.1 hnot_sub
  have hw_norm : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
  let v₁ : Euc 4 := projLeft (rfl : 4 + 4 = 8) w
  let v₂ : Euc 4 := projRight (rfl : 4 + 4 = 8) w
  have hv₁_le : ‖v₁‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsplit := Fin.sum_univ_add (f := fun j : Fin 8 => ‖w j‖ ^ 2) (a := 4) (b := 4)
    have hle : ∑ i : Fin 4, ‖w (Fin.castAdd 4 i)‖ ^ 2 ≤ ∑ j : Fin 8, ‖w j‖ ^ 2 := by
      rw [hsplit]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa [v₁, projLeft_apply] using hle
  have hv₂_le : ‖v₂‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsplit := Fin.sum_univ_add (f := fun j : Fin 8 => ‖w j‖ ^ 2) (a := 4) (b := 4)
    have hle : ∑ i : Fin 4, ‖w (Fin.natAdd 4 i)‖ ^ 2 ≤ ∑ j : Fin 8, ‖w j‖ ^ 2 := by
      rw [hsplit]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa [v₂, projRight_apply] using hle
  have hv₁_lt : ‖v₁‖ < r := lt_of_le_of_lt hv₁_le hw_norm
  have hv₂_lt : ‖v₂‖ < r := lt_of_le_of_lt hv₂_le hw_norm
  have hw_eq : e8 (v₁, v₂) = w := prodEucEquiv_projLeft_projRight (rfl : 4 + 4 = 8) w
  let γ' : ℝ → Euc 4 := fun t => γ t + p t • v₁ + q t • v₂
  have hγ'_a : γ' a = γ a := by simp [γ', p, q]
  have hγ'_b : γ' b = γ b := by simp [γ', p, q]
  have hinj : Set.InjOn γ' (Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    -- Split by whether `t₁` or `t₂` is an endpoint
    have hno_a : ∀ t ∈ Ioo a b, γ' t ≠ γ a := by
      intro t ht hta
      apply hw_not
      refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
      refine ⟨e5 (t, v₂), ⟨(t, v₂), ⟨ht, trivial⟩, rfl⟩, ?_⟩
      have ht' : p5t (e5 (t, v₂)) = t := by simp [p5t, e5]
      have hv' : p5v (e5 (t, v₂)) = v₂ := by simp [p5v, e5]
      change e8 ((p (p5t (e5 (t, v₂))))⁻¹ •
        (γ a - γ (p5t (e5 (t, v₂))) - q (p5t (e5 (t, v₂))) • p5v (e5 (t, v₂))),
        p5v (e5 (t, v₂))) = w
      rw [ht', hv', ← hw_eq]
      congr 1
      refine Prod.ext ?_ rfl
      have hpt : 0 < p t := mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      have hsmul : p t • v₁ = γ a - γ t - q t • v₂ := by
        have : γ t + p t • v₁ + q t • v₂ = γ a := hta
        rw [← this]
        abel
      rw [← hsmul, inv_smul_smul₀ hpt.ne']
    have hno_b : ∀ t ∈ Ioo a b, γ' t ≠ γ b := by
      intro t ht htb
      apply hw_not
      refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
      refine ⟨e5 (t, v₂), ⟨(t, v₂), ⟨ht, trivial⟩, rfl⟩, ?_⟩
      have ht' : p5t (e5 (t, v₂)) = t := by simp [p5t, e5]
      have hv' : p5v (e5 (t, v₂)) = v₂ := by simp [p5v, e5]
      change e8 ((p (p5t (e5 (t, v₂))))⁻¹ •
        (γ b - γ (p5t (e5 (t, v₂))) - q (p5t (e5 (t, v₂))) • p5v (e5 (t, v₂))),
        p5v (e5 (t, v₂))) = w
      rw [ht', hv', ← hw_eq]
      congr 1
      refine Prod.ext ?_ rfl
      have hpt : 0 < p t := mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      have hsmul : p t • v₁ = γ b - γ t - q t • v₂ := by
        have : γ t + p t • v₁ + q t • v₂ = γ b := htb
        rw [← this]
        abel
      rw [← hsmul, inv_smul_smul₀ hpt.ne']
    by_cases ht1a : t₁ = a
    · subst ht1a
      rw [hγ'_a] at heq
      by_cases ht2b : t₂ = b
      · subst ht2b; rw [hγ'_b] at heq; exact hend heq
      · exact hno_a t₂ ⟨lt_of_le_of_ne ht₂.1 hne, lt_of_le_of_ne ht₂.2 ht2b⟩ heq.symm
    · by_cases ht1b : t₁ = b
      · subst ht1b
        rw [hγ'_b] at heq
        by_cases ht2a : t₂ = a
        · subst ht2a; rw [hγ'_a] at heq; exact hend heq.symm
        · exact hno_b t₂ ⟨lt_of_le_of_ne ht₂.1 (fun h => ht2a h.symm), lt_of_le_of_ne ht₂.2 (fun h => hne h.symm)⟩ heq.symm
      · have ht1_ioo : t₁ ∈ Ioo a b :=
          ⟨lt_of_le_of_ne ht₁.1 (Ne.symm ht1a), lt_of_le_of_ne ht₁.2 ht1b⟩
        by_cases ht2a : t₂ = a
        · subst ht2a; rw [hγ'_a] at heq; exact hno_a t₁ ht1_ioo heq
        · by_cases ht2b : t₂ = b
          · subst ht2b; rw [hγ'_b] at heq; exact hno_b t₁ ht1_ioo heq
          · have ht2_ioo : t₂ ∈ Ioo a b :=
              ⟨lt_of_le_of_ne ht₂.1 (Ne.symm ht2a), lt_of_le_of_ne ht₂.2 ht2b⟩
            by_cases hp_ne : p t₂ - p t₁ ≠ 0
            · apply hw_not
              refine Or.inl (Or.inl (Or.inr ?_))
              refine ⟨e6 (vec2 t₁ t₂, v₂), ?_, ?_⟩
              · refine ⟨?_, ?_, ?_⟩
                · simpa [p6t, e6] using ht1_ioo
                · simpa [p6t, e6] using ht2_ioo
                · simpa [p6t, e6] using hp_ne
              · have hpt : p6t (e6 (vec2 t₁ t₂, v₂)) = vec2 t₁ t₂ := by simp [p6t, e6]
                have hpv : p6v (e6 (vec2 t₁ t₂, v₂)) = v₂ := by simp [p6v, e6]
                change e8 ((p (p6t (e6 (vec2 t₁ t₂, v₂)) 1) - p (p6t (e6 (vec2 t₁ t₂, v₂)) 0))⁻¹ •
                  (γ (p6t (e6 (vec2 t₁ t₂, v₂)) 0) - γ (p6t (e6 (vec2 t₁ t₂, v₂)) 1) -
                    (q (p6t (e6 (vec2 t₁ t₂, v₂)) 1) - q (p6t (e6 (vec2 t₁ t₂, v₂)) 0)) •
                      p6v (e6 (vec2 t₁ t₂, v₂))),
                  p6v (e6 (vec2 t₁ t₂, v₂))) = w
                rw [hpt, hpv, vec2_zero, vec2_one, ← hw_eq]
                congr 1
                refine Prod.ext ?_ rfl
                have hsmul : (p t₂ - p t₁) • v₁ =
                    γ t₁ - γ t₂ - (q t₂ - q t₁) • v₂ := by
                  rw [sub_smul, sub_smul]
                  have h1 : γ t₁ + p t₁ • v₁ + q t₁ • v₂ = γ t₂ + p t₂ • v₁ + q t₂ • v₂ := heq
                  have h2 : (γ t₁ + p t₁ • v₁ + q t₁ • v₂) - (γ t₂ + p t₁ • v₁ + q t₂ • v₂) =
                      (γ t₂ + p t₂ • v₁ + q t₂ • v₂) - (γ t₂ + p t₁ • v₁ + q t₂ • v₂) :=
                    congrArg (fun x => x - (γ t₂ + p t₁ • v₁ + q t₂ • v₂)) h1
                  have hL : (γ t₁ + p t₁ • v₁ + q t₁ • v₂) - (γ t₂ + p t₁ • v₁ + q t₂ • v₂) =
                      γ t₁ - γ t₂ - (q t₂ • v₂ - q t₁ • v₂) := by abel
                  have hR : (γ t₂ + p t₂ • v₁ + q t₂ • v₂) - (γ t₂ + p t₁ • v₁ + q t₂ • v₂) =
                      p t₂ • v₁ - p t₁ • v₁ := by abel
                  rw [hL, hR] at h2
                  exact h2.symm
                rw [← hsmul, inv_smul_smul₀ hp_ne]
            · push Not at hp_ne
              have hp_eq : p t₂ = p t₁ := sub_eq_zero.mp hp_ne
              have hpt1_pos : 0 < p t₁ := mul_pos (sub_pos.mpr ht1_ioo.1) (sub_pos.mpr ht1_ioo.2)
              have hq_ne : q t₂ - q t₁ ≠ 0 := by
                have hqeq : q t₂ - q t₁ = (t₂ - t₁) * p t₁ := by
                  have hq1 : q t₁ = t₁ * p t₁ := by simp [q, p, mul_assoc]
                  have hq2 : q t₂ = t₂ * p t₂ := by simp [q, p, mul_assoc]
                  rw [hq1, hq2, hp_eq]
                  ring
                rw [hqeq]
                exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) hpt1_pos.ne'
              apply hw_not
              refine Or.inl (Or.inr ?_)
              refine ⟨e6 (vec2 t₁ t₂, v₁), ?_, ?_⟩
              · refine ⟨?_, ?_, ?_⟩
                · simpa [p6t, e6] using ht1_ioo
                · simpa [p6t, e6] using ht2_ioo
                · simpa [p6t, e6] using hq_ne
              · have hpt : p6t (e6 (vec2 t₁ t₂, v₁)) = vec2 t₁ t₂ := by simp [p6t, e6]
                have hpv : p6v (e6 (vec2 t₁ t₂, v₁)) = v₁ := by simp [p6v, e6]
                change e8 (p6v (e6 (vec2 t₁ t₂, v₁)),
                  (q (p6t (e6 (vec2 t₁ t₂, v₁)) 1) - q (p6t (e6 (vec2 t₁ t₂, v₁)) 0))⁻¹ •
                    (γ (p6t (e6 (vec2 t₁ t₂, v₁)) 0) - γ (p6t (e6 (vec2 t₁ t₂, v₁)) 1) -
                      (p (p6t (e6 (vec2 t₁ t₂, v₁)) 1) - p (p6t (e6 (vec2 t₁ t₂, v₁)) 0)) •
                        p6v (e6 (vec2 t₁ t₂, v₁)))) = w
                rw [hpt, hpv, vec2_zero, vec2_one, ← hw_eq]
                congr 1
                refine Prod.ext rfl ?_
                have hsmul : (q t₂ - q t₁) • v₂ =
                    γ t₁ - γ t₂ - (p t₂ - p t₁) • v₁ := by
                  rw [sub_smul, sub_smul]
                  have h1 : γ t₁ + p t₁ • v₁ + q t₁ • v₂ = γ t₂ + p t₂ • v₁ + q t₂ • v₂ := heq
                  have h2 : (γ t₁ + p t₁ • v₁ + q t₁ • v₂) - (γ t₂ + p t₂ • v₁ + q t₁ • v₂) =
                      (γ t₂ + p t₂ • v₁ + q t₂ • v₂) - (γ t₂ + p t₂ • v₁ + q t₁ • v₂) :=
                    congrArg (fun x => x - (γ t₂ + p t₂ • v₁ + q t₁ • v₂)) h1
                  have hL : (γ t₁ + p t₁ • v₁ + q t₁ • v₂) - (γ t₂ + p t₂ • v₁ + q t₁ • v₂) =
                      γ t₁ - γ t₂ - (p t₂ • v₁ - p t₁ • v₁) := by abel
                  have hR : (γ t₂ + p t₂ • v₁ + q t₂ • v₂) - (γ t₂ + p t₂ • v₁ + q t₁ • v₂) =
                      q t₂ • v₂ - q t₁ • v₂ := by abel
                  rw [hL, hR] at h2
                  exact h2.symm
                rw [← hsmul, inv_smul_smul₀ hq_ne]
  have hdisj : ∀ i, Disjoint (γ' '' Ioo a b) (f i '' u i) := by
    intro i
    rw [Set.disjoint_left]
    rintro y ⟨t, ht, rfl⟩ ⟨x, hx, heq⟩
    apply hw_not
    refine Or.inr (Set.mem_iUnion.2 ⟨i, e7 ((t, x), v₂), ⟨((t, x), v₂), ⟨⟨ht, hx⟩, trivial⟩, rfl⟩, ?_⟩)
    have ht' : p7t (e7 ((t, x), v₂)) = t := by simp [p7t, e7, euc3Equiv]
    have hx' : p7x (e7 ((t, x), v₂)) = x := by simp [p7x, e7, euc3Equiv]
    have hv' : p7v (e7 ((t, x), v₂)) = v₂ := by simp [p7v, e7]
    change e8 ((p (p7t (e7 ((t, x), v₂))))⁻¹ •
      (f i (p7x (e7 ((t, x), v₂))) - γ (p7t (e7 ((t, x), v₂))) -
        q (p7t (e7 ((t, x), v₂))) • p7v (e7 ((t, x), v₂))),
      p7v (e7 ((t, x), v₂))) = w
    rw [ht', hx', hv', ← hw_eq]
    congr 1
    refine Prod.ext ?_ rfl
    have hpt : 0 < p t := mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    have hsmul : p t • v₁ = f i x - γ t - q t • v₂ := by
      have : γ t + p t • v₁ + q t • v₂ = f i x := heq.symm
      rw [← this]
      abel
    rw [← hsmul, inv_smul_smul₀ hpt.ne']
  have hcont : Continuous ((Icc a b).domRestrict γ') :=
    ((hγ.continuous.add (hp_c1.continuous.smul continuous_const)).add
      (hq_c1.continuous.smul continuous_const)).continuousOn.domRestrict
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hemb : Topology.IsEmbedding ((Icc a b).domRestrict γ') :=
    (hcont.isClosedEmbedding (Set.injOn_iff_injective.mp hinj)).isEmbedding
  exact ⟨v₁, v₂, lt_of_lt_of_le hv₁_lt (min_le_left _ _), lt_of_lt_of_le hv₂_lt (min_le_left _ _),
    hγ'_a, hγ'_b, hinj,
    hδ v₁ v₂ (lt_of_lt_of_le hv₁_lt (min_le_right _ _)) (lt_of_lt_of_le hv₂_lt (min_le_right _ _)),
    hemb, hdisj⟩

end GeneralPosition4D

/-! ### Part 2: Explicit 4D Model Interior Twist / Positive & Negative Kink (BKKPR §15.2.3) -/

section ModelKink4D

/-- The standard flat coordinate 2-plane `Euc 2 → Euc 4`, `(u, v) ↦ (u, v, 0, 0)`. -/
noncomputable def flatPlane (p : Euc 2) : Euc 4 :=
  vec4 (p 0) (p 1) 0 0

/-- Smooth even bump `α(u) = smoothTransition(1 - u²/2)`: equals `1` at `u = 0`, `1/2` at
`u = ±1`, and vanishes for `u² ≥ 2`. -/
noncomputable def kinkAlpha (u : ℝ) : ℝ :=
  Real.smoothTransition (1 - u ^ 2 / 2)

/-- Smooth even bump `γ(v) = smoothTransition(2 - v²)`: equals `1` for `v² ≤ 1` and vanishes
for `v² ≥ 2`. -/
noncomputable def kinkGamma (v : ℝ) : ℝ :=
  Real.smoothTransition (2 - v ^ 2)

/-- Smooth even bump `η(u) = smoothTransition(7 - u²)`: equals `1` for `u² ≤ 6` (in particular
`|u| ≤ 2`) and vanishes for `u² ≥ 7` (in particular `|u| ≥ 3`). -/
noncomputable def kinkEta (u : ℝ) : ℝ :=
  Real.smoothTransition (7 - u ^ 2)

/-- 1D S-curve `x₀`-profile `X(u) = u * (1 - 2 * α(u))`. -/
noncomputable def kinkX (u : ℝ) : ℝ :=
  u * (1 - 2 * kinkAlpha u)

/-- 1D S-curve `x₃`-profile `W(u) = (1 - u²) * α(u)`. -/
noncomputable def kinkW (u : ℝ) : ℝ :=
  (1 - u ^ 2) * kinkAlpha u

/-- Sign multiplier `+1` for `true` and `-1` for `false`. -/
def signReal (s : Bool) : ℝ := if s then 1 else -1

/-- **Explicit 4D Model Interior Twist / Whitney Kink (`kinkMap s : Euc 2 → Euc 4`)**:
For `s = true` gives a positive (`+1`) local self-intersection, and for `s = false` gives a
negative (`-1`) local self-intersection, agreeing identically with `flatPlane` outside
`Metric.ball (0 : Euc 2) 3`. -/
noncomputable def kinkMap (s : Bool) (p : Euc 2) : Euc 4 :=
  let u := p 0
  let v := p 1
  vec4
    (u * (1 - 2 * kinkAlpha u * kinkGamma v))
    v
    (signReal s * v * u * kinkEta u * kinkGamma v)
    ((1 - u ^ 2) * kinkAlpha u * kinkGamma v)

/-- First preimage of the unique double point of `kinkMap s`: `p₊ = (1, 0)`. -/
noncomputable def kinkPosPt : Euc 2 := vec2 1 0

/-- Second preimage of the unique double point of `kinkMap s`: `p₋ = (-1, 0)`. -/
noncomputable def kinkNegPt : Euc 2 := vec2 (-1) 0

lemma kinkPosPt_ne_negPt : kinkPosPt ≠ kinkNegPt := by
  intro h
  have h0 := congrArg (fun p : Euc 2 => p 0) h
  simp [kinkPosPt, kinkNegPt] at h0
  norm_num at h0

/-! #### Analytical Properties of `kinkAlpha`, `kinkGamma`, `kinkEta`, `kinkX`, `kinkW` -/

lemma kinkAlpha_contDiff : ContDiff ℝ ∞ kinkAlpha :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.pow 2).div_const 2))

lemma kinkGamma_contDiff : ContDiff ℝ ∞ kinkGamma :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma kinkEta_contDiff : ContDiff ℝ ∞ kinkEta :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma kinkAlpha_nonneg (u : ℝ) : 0 ≤ kinkAlpha u := Real.smoothTransition.nonneg _
lemma kinkAlpha_le_one (u : ℝ) : kinkAlpha u ≤ 1 := Real.smoothTransition.le_one _
lemma kinkGamma_nonneg (v : ℝ) : 0 ≤ kinkGamma v := Real.smoothTransition.nonneg _
lemma kinkGamma_le_one (v : ℝ) : kinkGamma v ≤ 1 := Real.smoothTransition.le_one _
lemma kinkEta_nonneg (u : ℝ) : 0 ≤ kinkEta u := Real.smoothTransition.nonneg _
lemma kinkEta_le_one (u : ℝ) : kinkEta u ≤ 1 := Real.smoothTransition.le_one _

lemma kinkAlpha_even (u : ℝ) : kinkAlpha (-u) = kinkAlpha u := by simp [kinkAlpha]
lemma kinkX_odd (u : ℝ) : kinkX (-u) = -kinkX u := by simp [kinkX, kinkAlpha_even]
lemma kinkW_even (u : ℝ) : kinkW (-u) = kinkW u := by simp [kinkW, kinkAlpha_even]

@[simp] lemma kinkAlpha_zero : kinkAlpha 0 = 1 := by
  simp [kinkAlpha]

@[simp] lemma kinkAlpha_one : kinkAlpha 1 = 1 / 2 := by
  unfold kinkAlpha
  norm_num [smoothTransition_at_half]

@[simp] lemma kinkAlpha_neg_one : kinkAlpha (-1) = 1 / 2 := by
  rw [kinkAlpha_even, kinkAlpha_one]

lemma kinkAlpha_eq_zero_of_sq_ge {u : ℝ} (hu : 2 ≤ u ^ 2) : kinkAlpha u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma kinkGamma_eq_one_of_sq_le {v : ℝ} (hv : v ^ 2 ≤ 1) : kinkGamma v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma kinkGamma_eq_zero_of_sq_ge {v : ℝ} (hv : 2 ≤ v ^ 2) : kinkGamma v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma kinkEta_eq_one_of_sq_le {u : ℝ} (hu : u ^ 2 ≤ 6) : kinkEta u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma kinkEta_eq_zero_of_sq_ge {u : ℝ} (hu : 7 ≤ u ^ 2) : kinkEta u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma hasDerivAt_kinkAlpha (u : ℝ) :
    HasDerivAt kinkAlpha (deriv Real.smoothTransition (1 - u ^ 2 / 2) * (-u)) u := by
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (-u) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (2 * u ^ 1 / 2) u :=
      (hasDerivAt_pow 2 u).div_const 2
    have h2 := (hasDerivAt_const u (1 : ℝ)).fun_sub h1
    exact h2.congr_deriv (by ring)
  have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 - u ^ 2 / 2))
      (1 - u ^ 2 / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  change HasDerivAt (Real.smoothTransition ∘ fun t : ℝ => 1 - t ^ 2 / 2) _ u
  exact hst.comp u hinner

lemma deriv_kinkAlpha_at_one : deriv kinkAlpha 1 = -2 := by
  rw [(hasDerivAt_kinkAlpha 1).deriv]
  have h12 : (1 : ℝ) - 1 ^ 2 / 2 = 1 / 2 := by norm_num
  rw [h12, hasDerivAt_smoothTransition_at_half.deriv]
  ring

lemma deriv_kinkAlpha_at_neg_one : deriv kinkAlpha (-1) = 2 := by
  rw [(hasDerivAt_kinkAlpha (-1)).deriv]
  have h12 : (1 : ℝ) - (-1 : ℝ) ^ 2 / 2 = 1 / 2 := by norm_num
  rw [h12, hasDerivAt_smoothTransition_at_half.deriv]
  ring

lemma deriv_kinkAlpha_eq_zero_of_sq_ge {u : ℝ} (hu : 2 ≤ u ^ 2) : deriv kinkAlpha u = 0 := by
  rw [(hasDerivAt_kinkAlpha u).deriv, deriv_smoothTransition_of_nonpos (by linarith), zero_mul]

lemma deriv_kinkAlpha_nonpos_of_nonneg {u : ℝ} (hu : 0 ≤ u) : deriv kinkAlpha u ≤ 0 := by
  rw [(hasDerivAt_kinkAlpha u).deriv]
  have hst := deriv_smoothTransition_nonneg (1 - u ^ 2 / 2)
  nlinarith

lemma deriv_kinkAlpha_neg_of_pos_sq_lt {u : ℝ} (hu0 : 0 < u) (hu2 : u ^ 2 < 2) :
    deriv kinkAlpha u < 0 := by
  rw [(hasDerivAt_kinkAlpha u).deriv]
  have hst : 0 < deriv Real.smoothTransition (1 - u ^ 2 / 2) :=
    deriv_smoothTransition_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩
  nlinarith

lemma hasDerivAt_kinkX (u : ℝ) :
    HasDerivAt kinkX (1 - 2 * kinkAlpha u - 2 * u * deriv kinkAlpha u) u := by
  have hα : HasDerivAt kinkAlpha (deriv kinkAlpha u) u :=
    (kinkAlpha_contDiff.differentiable (by simp) u).hasDerivAt
  have h1 : HasDerivAt (fun t => 1 - 2 * kinkAlpha t) (-(2 * deriv kinkAlpha u)) u := by
    simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hα.const_mul 2)
  change HasDerivAt (fun t : ℝ => t * (1 - 2 * kinkAlpha t)) _ u
  exact ((hasDerivAt_id u).fun_mul h1).congr_deriv (by simp; ring)

lemma hasDerivAt_kinkW (u : ℝ) :
    HasDerivAt kinkW (-2 * u * kinkAlpha u + (1 - u ^ 2) * deriv kinkAlpha u) u := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * u) u :=
    ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
  have h2 : HasDerivAt kinkAlpha (deriv kinkAlpha u) u :=
    (kinkAlpha_contDiff.differentiable (by simp) u).hasDerivAt
  change HasDerivAt (fun t : ℝ => (1 - t ^ 2) * kinkAlpha t) _ u
  exact (h1.fun_mul h2).congr_deriv (by ring)

lemma deriv_kinkX_at_one : deriv kinkX 1 = 4 := by
  rw [(hasDerivAt_kinkX 1).deriv, kinkAlpha_one, deriv_kinkAlpha_at_one]
  ring

lemma deriv_kinkX_at_neg_one : deriv kinkX (-1) = 4 := by
  rw [(hasDerivAt_kinkX (-1)).deriv, kinkAlpha_neg_one, deriv_kinkAlpha_at_neg_one]
  ring

lemma deriv_kinkW_at_one : deriv kinkW 1 = -1 := by
  rw [(hasDerivAt_kinkW 1).deriv, kinkAlpha_one]
  ring

lemma deriv_kinkW_at_neg_one : deriv kinkW (-1) = 1 := by
  rw [(hasDerivAt_kinkW (-1)).deriv, kinkAlpha_neg_one]
  ring

lemma kinkAlpha_gt_half_of_sq_lt_one {u : ℝ} (hu : u ^ 2 < 1) : 1 / 2 < kinkAlpha u := by
  unfold kinkAlpha
  rw [← smoothTransition_at_half]
  exact strictMonoOn_smoothTransition_Icc
    ⟨by norm_num, by norm_num⟩ ⟨by nlinarith, by nlinarith⟩ (by linarith)

lemma kinkAlpha_lt_half_of_sq_gt_one {u : ℝ} (hu : 1 < u ^ 2) : kinkAlpha u < 1 / 2 := by
  by_cases h2 : 2 ≤ u ^ 2
  · rw [kinkAlpha_eq_zero_of_sq_ge h2]; norm_num
  · push Not at h2
    unfold kinkAlpha
    rw [← smoothTransition_at_half]
    exact strictMonoOn_smoothTransition_Icc
      ⟨by linarith, by nlinarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)

lemma deriv_kinkX_pos_of_one_le {u : ℝ} (hu : 1 ≤ u) : 0 < deriv kinkX u := by
  rw [(hasDerivAt_kinkX u).deriv]
  by_cases h2 : 2 ≤ u ^ 2
  · rw [kinkAlpha_eq_zero_of_sq_ge h2, deriv_kinkAlpha_eq_zero_of_sq_ge h2]; norm_num
  · push Not at h2
    have hd : deriv kinkAlpha u < 0 := deriv_kinkAlpha_neg_of_pos_sq_lt (by linarith) h2
    have hα : kinkAlpha u ≤ 1 / 2 := by
      rcases eq_or_lt_of_le hu with rfl | hgt
      · rw [kinkAlpha_one]
      · exact (kinkAlpha_lt_half_of_sq_gt_one (by nlinarith)).le
    nlinarith

lemma deriv_kinkW_neg_of_mem_Ioc {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : deriv kinkW u < 0 := by
  rw [(hasDerivAt_kinkW u).deriv]
  have hα : 1 / 2 ≤ kinkAlpha u := by
    rcases eq_or_lt_of_le hu1 with rfl | hlt
    · rw [kinkAlpha_one]
    · exact (kinkAlpha_gt_half_of_sq_lt_one (by nlinarith)).le
  have hd : deriv kinkAlpha u ≤ 0 := deriv_kinkAlpha_nonpos_of_nonneg hu0.le
  have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
  nlinarith

lemma kinkX_kinkW_deriv_ne_zero (u : ℝ) : deriv kinkX u ≠ 0 ∨ deriv kinkW u ≠ 0 := by
  by_cases h0 : u = 0
  · subst h0
    left
    rw [(hasDerivAt_kinkX 0).deriv, kinkAlpha_zero]
    norm_num
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · by_cases h1 : u ≤ -1
      · left
        have hpos' : 0 < deriv kinkX (-u) := deriv_kinkX_pos_of_one_le (by linarith)
        have heq : deriv kinkX u = deriv kinkX (-u) := by
          rw [(hasDerivAt_kinkX u).deriv, (hasDerivAt_kinkX (-u)).deriv, kinkAlpha_even]
          rw [(hasDerivAt_kinkAlpha u).deriv, (hasDerivAt_kinkAlpha (-u)).deriv]
          have hsq : (1 : ℝ) - (-u) ^ 2 / 2 = 1 - u ^ 2 / 2 := by ring
          rw [hsq]
          ring
        linarith
      · right
        push Not at h1
        have hneg' : deriv kinkW (-u) < 0 := deriv_kinkW_neg_of_mem_Ioc (by linarith) (by linarith)
        have heq : deriv kinkW u = -deriv kinkW (-u) := by
          rw [(hasDerivAt_kinkW u).deriv, (hasDerivAt_kinkW (-u)).deriv, kinkAlpha_even]
          rw [(hasDerivAt_kinkAlpha u).deriv, (hasDerivAt_kinkAlpha (-u)).deriv]
          have hsq : (1 : ℝ) - (-u) ^ 2 / 2 = 1 - u ^ 2 / 2 := by ring
          rw [hsq]
          ring
        linarith
    · by_cases h1 : 1 ≤ u
      · left; exact (deriv_kinkX_pos_of_one_le h1).ne'
      · right; push Not at h1; exact (deriv_kinkW_neg_of_mem_Ioc hpos h1.le).ne

/-- Strict monotonicity of `kinkX` on `[1, ∞)`. -/
lemma strictMonoOn_kinkX_Ici : StrictMonoOn kinkX (Ici (1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · exact (continuous_id.mul (continuous_const.sub
      (continuous_const.mul kinkAlpha_contDiff.continuous))).continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    exact deriv_kinkX_pos_of_one_le hu.le

/-- Strict antitonicity of `kinkW` on `[0, 1]`. -/
lemma strictAntiOn_kinkW_Icc : StrictAntiOn kinkW (Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
  · exact ((continuous_const.sub (continuous_id.pow 2)).mul
      kinkAlpha_contDiff.continuous).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact deriv_kinkW_neg_of_mem_Ioc hu.1 hu.2.le

/-- Exact double-point classification for the 1D curve `(kinkX u, kinkW u)`: the unique
self-intersection pair is `{-1, +1}`. -/
lemma kinkX_kinkW_eq_iff {u₁ u₂ : ℝ}
    (hX : kinkX u₁ = kinkX u₂) (hW : kinkW u₁ = kinkW u₂) :
    u₁ = u₂ ∨ (u₁ = 1 ∧ u₂ = -1) ∨ (u₁ = -1 ∧ u₂ = 1) := by
  -- Sign facts on the 7 regions
  have hW_pos : ∀ u, |u| < 1 → 0 < kinkW u := fun u hu => by
    have hsq : u ^ 2 < 1 := by nlinarith [sq_abs u, abs_nonneg u]
    have hα : 1 / 2 < kinkAlpha u := kinkAlpha_gt_half_of_sq_lt_one hsq
    unfold kinkW
    nlinarith
  have hW_nonpos : ∀ u, 1 ≤ |u| → kinkW u ≤ 0 := fun u hu => by
    have hsq : 1 ≤ u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
    have hα : 0 ≤ kinkAlpha u := kinkAlpha_nonneg u
    unfold kinkW
    nlinarith
  have hX_pos_of_gt_one : ∀ u, 1 < u → 0 < kinkX u := fun u hu => by
    have hα : kinkAlpha u < 1 / 2 := kinkAlpha_lt_half_of_sq_gt_one (by nlinarith)
    unfold kinkX
    nlinarith
  have hX_neg_of_Ioo : ∀ u, 0 < u → u < 1 → kinkX u < 0 := fun u hu0 hu1 => by
    have hα : 1 / 2 < kinkAlpha u := kinkAlpha_gt_half_of_sq_lt_one (by nlinarith)
    unfold kinkX
    nlinarith
  have hX_zero_at_zero : kinkX 0 = 0 := by simp [kinkX]
  have hX_zero_at_one : kinkX 1 = 0 := by simp [kinkX]
  have hX_zero_at_neg_one : kinkX (-1) = 0 := by simp [kinkX]
  by_cases h1 : |u₁| < 1
  · have h2 : |u₂| < 1 := by
      by_contra hge
      push Not at hge
      linarith [hW_pos u₁ h1, hW_nonpos u₂ hge]
    -- Both in `(-1, 1)`: compare `|u₁|` and `|u₂|` via `strictAntiOn_kinkW_Icc`!
    have habs_eq : |u₁| = |u₂| := by
      have hWabs : kinkW |u₁| = kinkW |u₂| := by
        have ha : ∀ u, kinkW |u| = kinkW u := fun u => by
          rcases le_or_gt 0 u with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, kinkW_even]
        rw [ha u₁, ha u₂, hW]
      exact strictAntiOn_kinkW_Icc.injOn ⟨abs_nonneg u₁, h1.le⟩ ⟨abs_nonneg u₂, h2.le⟩ hWabs
    rcases abs_eq_abs.mp habs_eq with rfl | rfl
    · left; rfl
    · -- `u₁ = -u₂` implies `kinkX u₁ = -kinkX u₁`, so `kinkX u₁ = 0`, forcing `u₁ = 0`!
      rw [kinkX_odd] at hX
      have hXz : kinkX u₂ = 0 := by linarith
      rcases lt_trichotomy u₂ 0 with hlt | rfl | hgt
      · have hpos : 0 < kinkX (-u₂) := by
          have := hX_neg_of_Ioo (-u₂) (by linarith) (by rw [abs_of_neg hlt] at h2; linarith)
          rw [kinkX_odd] at this; linarith
        rw [kinkX_odd] at hpos; linarith
      · left; simp
      · have := hX_neg_of_Ioo u₂ hgt (by rw [abs_of_pos hgt] at h2; linarith)
        linarith
  · push Not at h1
    have h2 : 1 ≤ |u₂| := by
      by_contra hlt
      push Not at hlt
      linarith [hW_nonpos u₁ h1, hW_pos u₂ hlt]
    -- Both have `|u| ≥ 1`: classify by sign of `kinkX`!
    rcases lt_trichotomy u₁ 1 with h1lt | rfl | h1gt
    · have h1le : u₁ ≤ -1 := by
        rw [le_abs] at h1
        rcases h1 with h | h <;> linarith
      rcases eq_or_lt_of_le h1le with rfl | h1neg
      · -- `u₁ = -1`, so `kinkX u₂ = 0`, hence `u₂ = 1 ∨ u₂ = -1`!
        rw [hX_zero_at_neg_one] at hX
        rcases lt_trichotomy u₂ 1 with h2lt | rfl | h2gt
        · have h2le : u₂ ≤ -1 := by rw [le_abs] at h2; rcases h2 with h | h <;> linarith
          rcases eq_or_lt_of_le h2le with rfl | h2neg
          · left; rfl
          · have hpos : 0 < kinkX (-u₂) := hX_pos_of_gt_one (-u₂) (by linarith)
            rw [kinkX_odd] at hpos; linarith
        · right; right; exact ⟨rfl, rfl⟩
        · linarith [hX_pos_of_gt_one u₂ h2gt]
      · -- `u₁ < -1`, so `kinkX u₁ < 0`, hence `u₂ < -1` and strict monotonicity gives `u₁ = u₂`!
        have hX1neg : kinkX u₁ < 0 := by
          have := hX_pos_of_gt_one (-u₁) (by linarith)
          rw [kinkX_odd] at this; linarith
        have h2neg : u₂ < -1 := by
          by_contra hge
          push Not at hge
          have h2ge1 : 1 ≤ u₂ := by
            rcases le_abs.mp h2 with h | h
            · exact h
            · have : u₂ = -1 := by linarith
              subst this; rw [hX_zero_at_neg_one] at hX; linarith
          rcases eq_or_lt_of_le h2ge1 with rfl | h2gt
          · rw [hX_zero_at_one] at hX; linarith
          · linarith [hX_pos_of_gt_one u₂ h2gt]
        left
        have heq_neg : kinkX (-u₁) = kinkX (-u₂) := by rw [kinkX_odd, kinkX_odd, hX]
        have := strictMonoOn_kinkX_Ici.injOn (by change 1 ≤ -u₁; linarith)
          (by change 1 ≤ -u₂; linarith) heq_neg
        linarith
    · -- `u₁ = 1`
      rw [hX_zero_at_one] at hX
      rcases lt_trichotomy u₂ 1 with h2lt | rfl | h2gt
      · have h2le : u₂ ≤ -1 := by rw [le_abs] at h2; rcases h2 with h | h <;> linarith
        rcases eq_or_lt_of_le h2le with rfl | h2neg
        · right; left; exact ⟨rfl, rfl⟩
        · have hpos : 0 < kinkX (-u₂) := hX_pos_of_gt_one (-u₂) (by linarith)
          rw [kinkX_odd] at hpos; linarith
      · left; rfl
      · linarith [hX_pos_of_gt_one u₂ h2gt]
    · -- `u₁ > 1`, so `kinkX u₁ > 0`, forcing `u₂ > 1` and `u₁ = u₂`!
      have hX1pos : 0 < kinkX u₁ := hX_pos_of_gt_one u₁ h1gt
      have h2gt : 1 < u₂ := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | h2lt
        · rw [hX_zero_at_one] at hX; linarith
        · have h2le : u₂ ≤ -1 := by rw [le_abs] at h2; rcases h2 with h | h <;> linarith
          rcases eq_or_lt_of_le h2le with rfl | h2neg
          · rw [hX_zero_at_neg_one] at hX; linarith
          · have hpos : 0 < kinkX (-u₂) := hX_pos_of_gt_one (-u₂) (by linarith)
            rw [kinkX_odd] at hpos; linarith
      left
      exact strictMonoOn_kinkX_Ici.injOn (by change 1 ≤ u₁; linarith)
        (by change 1 ≤ u₂; linarith) hX

/-! #### Main Properties of `kinkMap` -/

lemma kinkMap_contDiff (s : Bool) : ContDiff ℝ ∞ (kinkMap s) := by
  unfold kinkMap
  have hu : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := coord_contDiff 0
  have hv : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := coord_contDiff 1
  have hα : ContDiff ℝ ∞ (fun p : Euc 2 => kinkAlpha (p 0)) := kinkAlpha_contDiff.comp hu
  have hγ : ContDiff ℝ ∞ (fun p : Euc 2 => kinkGamma (p 1)) := kinkGamma_contDiff.comp hv
  have hη : ContDiff ℝ ∞ (fun p : Euc 2 => kinkEta (p 0)) := kinkEta_contDiff.comp hu
  refine contDiff_vec4 ?_ hv ?_ ?_
  · exact hu.mul (contDiff_const.sub ((contDiff_const.mul hα).mul hγ))
  · exact ((((contDiff_const.mul hv).mul hu).mul hη).mul hγ)
  · exact ((contDiff_const.sub (hu.pow 2)).mul hα).mul hγ

lemma kinkMap_eq_flatPlane_outside (s : Bool) {p : Euc 2}
    (hp : p ∉ Metric.ball (0 : Euc 2) 3) :
    kinkMap s p = flatPlane p := by
  have hnorm : 3 ≤ ‖p‖ := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hsq : 9 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    rw [← norm_sq_vec2]
    nlinarith
  by_cases hv : 2 ≤ p 1 ^ 2
  · have hγ : kinkGamma (p 1) = 0 := kinkGamma_eq_zero_of_sq_ge hv
    apply vec4_ext <;> simp [kinkMap, flatPlane, hγ]
  · push Not at hv
    have hu7 : 7 ≤ p 0 ^ 2 := by linarith
    have hα : kinkAlpha (p 0) = 0 := kinkAlpha_eq_zero_of_sq_ge (by linarith)
    have hη : kinkEta (p 0) = 0 := kinkEta_eq_zero_of_sq_ge hu7
    apply vec4_ext <;> simp [kinkMap, flatPlane, hα, hη]

lemma kinkMap_double_points (s : Bool) {p q : Euc 2}
    (heq : kinkMap s p = kinkMap s q) :
    p = q ∨ (p = kinkPosPt ∧ q = kinkNegPt) ∨ (p = kinkNegPt ∧ q = kinkPosPt) := by
  have h0 : kinkMap s p 0 = kinkMap s q 0 := congrArg (fun x : Euc 4 => x 0) heq
  have h1 : kinkMap s p 1 = kinkMap s q 1 := congrArg (fun x : Euc 4 => x 1) heq
  have h2 : kinkMap s p 2 = kinkMap s q 2 := congrArg (fun x : Euc 4 => x 2) heq
  have h3 : kinkMap s p 3 = kinkMap s q 3 := congrArg (fun x : Euc 4 => x 3) heq
  simp only [kinkMap, vec4_zero, vec4_one, vec4_two, vec4_three] at h0 h1 h2 h3
  set u₁ := p 0
  set u₂ := q 0
  set v := p 1
  have hv_eq : q 1 = v := h1.symm
  rw [hv_eq] at h0 h2 h3
  by_cases hv0 : v = 0
  · rw [hv0] at h0 h3
    have hγ1 : kinkGamma 0 = 1 := kinkGamma_eq_one_of_sq_le (by norm_num)
    simp only [hγ1, mul_one] at h0 h3
    rcases kinkX_kinkW_eq_iff h0 h3 with hu | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · left; exact vec2_ext hu h1
    · right; left; exact ⟨vec2_ext hu1 hv0, vec2_ext hu2 (hv_eq.trans hv0)⟩
    · right; right; exact ⟨vec2_ext hu1 hv0, vec2_ext hu2 (hv_eq.trans hv0)⟩
  · -- `v ≠ 0`: NO double points!
    left
    apply vec2_ext _ h1
    by_cases hγ0 : kinkGamma v = 0
    · simp only [hγ0, mul_zero, sub_zero, mul_one] at h0
      exact h0
    · have hγ_pos : 0 < kinkGamma v := lt_of_le_of_ne (kinkGamma_nonneg v) (Ne.symm hγ0)
      have hX_le : ∀ u, |u| ≤ 2 → |u * (1 - 2 * kinkAlpha u * kinkGamma v)| ≤ 2 := fun u hu => by
        have hα0 := kinkAlpha_nonneg u
        have hα1 := kinkAlpha_le_one u
        have hγ1 := kinkGamma_le_one v
        have hprod : 0 ≤ kinkAlpha u * kinkGamma v ∧ kinkAlpha u * kinkGamma v ≤ 1 :=
          ⟨mul_nonneg hα0 hγ_pos.le, by nlinarith⟩
        have habs : |1 - 2 * kinkAlpha u * kinkGamma v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul]
        calc |u| * |1 - 2 * kinkAlpha u * kinkGamma v| ≤ 2 * 1 :=
              mul_le_mul hu habs (abs_nonneg _) (by norm_num)
          _ = 2 := mul_one 2
      have hX_out : ∀ u, 2 < |u| → u * (1 - 2 * kinkAlpha u * kinkGamma v) = u := fun u hu => by
        have hsq : 2 ≤ u ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
        simp [kinkAlpha_eq_zero_of_sq_ge hsq]
      by_cases hu1 : |u₁| ≤ 2
      · by_cases hu2 : |u₂| ≤ 2
        · have hη1 : kinkEta u₁ = 1 :=
            kinkEta_eq_one_of_sq_le (by nlinarith [sq_abs u₁, abs_nonneg u₁])
          have hη2 : kinkEta u₂ = 1 :=
            kinkEta_eq_one_of_sq_le (by nlinarith [sq_abs u₂, abs_nonneg u₂])
          rw [hη1, hη2, mul_one, mul_one] at h2
          have hσ : signReal s ≠ 0 := by cases s <;> norm_num [signReal]
          have hcoef : signReal s * v * kinkGamma v ≠ 0 :=
            mul_ne_zero (mul_ne_zero hσ hv0) hγ0
          have h2' : (signReal s * v * kinkGamma v) * u₁ = (signReal s * v * kinkGamma v) * u₂ := by
            linarith
          exact mul_left_cancel₀ hcoef h2'
        · push Not at hu2
          rw [hX_out u₂ hu2] at h0
          have hle := hX_le u₁ hu1
          rw [h0] at hle
          linarith
      · push Not at hu1
        by_cases hu2 : |u₂| ≤ 2
        · rw [hX_out u₁ hu1] at h0
          have hle := hX_le u₂ hu2
          rw [← h0] at hle
          linarith
        · push Not at hu2
          rw [hX_out u₁ hu1, hX_out u₂ hu2] at h0
          exact h0

lemma kinkMap_pos_eq_neg (s : Bool) : kinkMap s kinkPosPt = kinkMap s kinkNegPt := by
  have hγ0 : kinkGamma 0 = 1 := kinkGamma_eq_one_of_sq_le (by norm_num)
  apply vec4_ext <;> simp [kinkMap, kinkPosPt, kinkNegPt, hγ0]

/-- `kinkMap s` is a smooth immersion everywhere on `Euc 2`. -/
lemma kinkMap_immersion (s : Bool) (p : Euc 2) :
    Function.Injective (fderiv ℝ (kinkMap s) p) := by
  have hf : DifferentiableAt ℝ (kinkMap s) p :=
    (kinkMap_contDiff s).differentiable (by simp) p
  refine fderiv_injective_of_partials_linIndep hf fun a b hab => ?_
  set u := p 0
  set v := p 1
  -- Compute coordinate 1 of both partials: `∂_u x₁ = 0`, `∂_v x₁ = 1`!
  have hd_u1 : HasDerivAt (fun t => kinkMap s (vec2 t v) 1) 0 u := by
    simpa [kinkMap] using hasDerivAt_const u v
  have hd_v1 : HasDerivAt (fun t => kinkMap s (vec2 u t) 1) 1 v := by
    simpa [kinkMap] using hasDerivAt_id' v
  have h1_eq : a * deriv (fun t => kinkMap s (vec2 t v) 1) u +
      b * deriv (fun t => kinkMap s (vec2 u t) 1) v = 0 := by
    have hcoord := congrArg (fun x : Euc 4 => x 1) hab
    have hdu : deriv (fun t => kinkMap s (vec2 t v)) u 1 =
        deriv (fun t => kinkMap s (vec2 t v) 1) u :=
      deriv_coord_euc4 (differentiableAt_comp_vec2_fst hf) 1
    have hdv : deriv (fun t => kinkMap s (vec2 u t)) v 1 =
        deriv (fun t => kinkMap s (vec2 u t) 1) v :=
      deriv_coord_euc4 (differentiableAt_comp_vec2_snd hf) 1
    simpa [hdu, hdv] using hcoord
  rw [hd_u1.deriv, hd_v1.deriv] at h1_eq
  have hb0 : b = 0 := by linarith
  subst hb0
  simp only [zero_smul, add_zero] at hab
  refine ⟨?_, rfl⟩
  -- It remains to show `deriv (fun t => kinkMap s (vec2 t v)) u ≠ 0`!
  suffices hdu_ne : deriv (fun t => kinkMap s (vec2 t v)) u ≠ 0 by
    exact (smul_eq_zero.mp hab).resolve_right hdu_ne
  -- Helper: extract coordinate `i` of `deriv (fun t => kinkMap s (vec2 t v)) u`
  have hcoord_du : ∀ i : Fin 4, deriv (fun t => kinkMap s (vec2 t v)) u i =
      deriv (fun t => kinkMap s (vec2 t v) i) u := fun i =>
    deriv_coord_euc4 (differentiableAt_comp_vec2_fst hf) i
  -- Derivative of coordinate 0 w.r.t. `u`
  have hd_u0 : HasDerivAt (fun t => kinkMap s (vec2 t v) 0)
      (1 - 2 * kinkAlpha u * kinkGamma v - 2 * u * deriv kinkAlpha u * kinkGamma v) u := by
    have hα : HasDerivAt kinkAlpha (deriv kinkAlpha u) u :=
      (kinkAlpha_contDiff.differentiable (by simp) u).hasDerivAt
    have h1 : HasDerivAt (fun t => 1 - 2 * kinkAlpha t * kinkGamma v)
        (-(2 * deriv kinkAlpha u * kinkGamma v)) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hα.const_mul 2).mul_const (kinkGamma v))
      simpa using h
    change HasDerivAt (fun t : ℝ => t * (1 - 2 * kinkAlpha t * kinkGamma v)) _ u
    exact ((hasDerivAt_id u).fun_mul h1).congr_deriv (by simp; ring)
  by_cases hγ0 : kinkGamma v = 0
  · intro hzero
    have h0 := congrArg (fun x : Euc 4 => x 0) hzero
    rw [hcoord_du 0, hd_u0.deriv, hγ0] at h0
    norm_num at h0
  · by_cases hu2 : 2 ≤ u ^ 2
    · intro hzero
      have h0 := congrArg (fun x : Euc 4 => x 0) hzero
      rw [hcoord_du 0, hd_u0.deriv, kinkAlpha_eq_zero_of_sq_ge hu2,
        deriv_kinkAlpha_eq_zero_of_sq_ge hu2] at h0
      norm_num at h0
    · push Not at hu2
      by_cases hv0 : v = 0
      · have hγ1 : kinkGamma 0 = 1 := kinkGamma_eq_one_of_sq_le (by norm_num)
        have hfun0 : (fun t => kinkMap s (vec2 t v) 0) = kinkX := by
          funext t; simp [kinkMap, kinkX, hv0, hγ1]
        have hfun3 : (fun t => kinkMap s (vec2 t v) 3) = kinkW := by
          funext t; simp [kinkMap, kinkW, hv0, hγ1]
        intro hzero
        rcases kinkX_kinkW_deriv_ne_zero u with hXne | hWne
        · have h0 := congrArg (fun x : Euc 4 => x 0) hzero
          rw [hcoord_du 0, hfun0] at h0
          exact hXne h0
        · have h3 := congrArg (fun x : Euc 4 => x 3) hzero
          rw [hcoord_du 3, hfun3] at h3
          exact hWne h3
      · -- `u² < 2 < 6`, `v ≠ 0`, `kinkGamma v ≠ 0`: `kinkEta = 1` on a neighborhood of `u`, so
        -- `∂_u x₂ = signReal s * v * kinkGamma v ≠ 0`!
        have hev : (fun t => kinkMap s (vec2 t v) 2) =ᶠ[𝓝 u]
            (fun t => signReal s * v * t * kinkGamma v) := by
          have hopen : IsOpen {t : ℝ | t ^ 2 < 6} :=
            isOpen_lt (continuous_pow 2) continuous_const
          filter_upwards [hopen.mem_nhds (by linarith : u ^ 2 < 6)] with t ht
          simp [kinkMap, kinkEta_eq_one_of_sq_le ht.le]
        have hd_u2 : HasDerivAt (fun t => kinkMap s (vec2 t v) 2)
            (signReal s * v * kinkGamma v) u := by
          have hlin : HasDerivAt (fun t : ℝ => signReal s * v * t * kinkGamma v)
              (signReal s * v * 1 * kinkGamma v) u :=
            ((hasDerivAt_id u).const_mul (signReal s * v)).mul_const (kinkGamma v)
          simpa using hlin.congr_of_eventuallyEq hev
        intro hzero
        have h2 := congrArg (fun x : Euc 4 => x 2) hzero
        rw [hcoord_du 2, hd_u2.deriv] at h2
        have hσ : signReal s ≠ 0 := by cases s <;> norm_num [signReal]
        exact mul_ne_zero (mul_ne_zero hσ hv0) hγ0 h2

private lemma det_kink_matrix (σ : ℝ) :
    Matrix.det (Matrix.of ![![4, 0, 4, 0], ![0, 1, 0, 1], ![0, σ, 0, -σ], ![-1, 0, 1, 0]] :
      Matrix (Fin 4) (Fin 4) ℝ) = 16 * σ := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  ring

/-- Exact `4 × 4` transverse differential determinant of `kinkMap s` at its unique double point
`(kinkPosPt, kinkNegPt)` is `16 * signReal s`. -/
lemma kinkMap_det_double_point (s : Bool) :
    LinearMap.det
      (transverseDiffMap (rfl : 2 + 2 = 4) (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt).toLinearMap
      = 16 * signReal s := by
  have hf1 : DifferentiableAt ℝ (kinkMap s) kinkPosPt :=
    (kinkMap_contDiff s).differentiable (by simp) _
  have hf2 : DifferentiableAt ℝ (kinkMap s) kinkNegPt :=
    (kinkMap_contDiff s).differentiable (by simp) _
  rw [det_transverseDiffMap_eq_matrix_det hf1 hf2]
  have hγ0 : kinkGamma 0 = 1 := kinkGamma_eq_one_of_sq_le (by norm_num)
  have hη1 : kinkEta 1 = 1 := kinkEta_eq_one_of_sq_le (by norm_num)
  have hηm1 : kinkEta (-1) = 1 := kinkEta_eq_one_of_sq_le (by norm_num)
  -- `∂_u F (1, 0) = (4, 0, 0, -1)`
  have hdu_pos : HasDerivAt (fun t => kinkMap s (vec2 t 0)) (vec4 4 0 0 (-1)) 1 := by
    have hfun : (fun t => kinkMap s (vec2 t 0)) = fun t => vec4 (kinkX t) 0 0 (kinkW t) := by
      funext t; simp [kinkMap, kinkX, kinkW, hγ0]
    rw [hfun]
    have hX : HasDerivAt kinkX 4 1 := by
      rw [← deriv_kinkX_at_one]; exact (hasDerivAt_kinkX 1).differentiableAt.hasDerivAt
    have hW : HasDerivAt kinkW (-1) 1 := by
      rw [← deriv_kinkW_at_one]; exact (hasDerivAt_kinkW 1).differentiableAt.hasDerivAt
    exact hasDerivAt_vec4 hX (hasDerivAt_const 1 0) (hasDerivAt_const 1 0) hW
  -- `∂_u F (-1, 0) = (4, 0, 0, 1)`
  have hdu_neg : HasDerivAt (fun t => kinkMap s (vec2 t 0)) (vec4 4 0 0 1) (-1) := by
    have hfun : (fun t => kinkMap s (vec2 t 0)) = fun t => vec4 (kinkX t) 0 0 (kinkW t) := by
      funext t; simp [kinkMap, kinkX, kinkW, hγ0]
    rw [hfun]
    have hX : HasDerivAt kinkX 4 (-1) := by
      rw [← deriv_kinkX_at_neg_one]; exact (hasDerivAt_kinkX (-1)).differentiableAt.hasDerivAt
    have hW : HasDerivAt kinkW 1 (-1) :=
      (hasDerivAt_kinkW (-1)).congr_deriv (by rw [← (hasDerivAt_kinkW (-1)).deriv, deriv_kinkW_at_neg_one])
    exact hasDerivAt_vec4 hX (hasDerivAt_const (-1) 0) (hasDerivAt_const (-1) 0) hW
  -- `∂_v F (1, 0) = (0, 1, signReal s, 0)` (since `kinkGamma t = 1` for `t² < 1`!)
  have hdv_pos : HasDerivAt (fun t => kinkMap s (vec2 1 t)) (vec4 0 1 (signReal s) 0) 0 := by
    have hev : (fun t => kinkMap s (vec2 1 t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => vec4 0 t (signReal s * t) 0) := by
      have hopen : IsOpen {t : ℝ | t ^ 2 < 1} := isOpen_lt (continuous_pow 2) continuous_const
      filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1)] with t ht
      have hγt : kinkGamma t = 1 := kinkGamma_eq_one_of_sq_le ht.le
      apply vec4_ext <;> simp [kinkMap, hγt, hη1]
    have hlin : HasDerivAt (fun t : ℝ => vec4 0 t (signReal s * t) 0)
        (vec4 0 1 (signReal s) 0) 0 :=
      hasDerivAt_vec4 (hasDerivAt_const 0 0) (hasDerivAt_id 0)
        (((hasDerivAt_id 0).const_mul (signReal s)).congr_deriv (by ring)) (hasDerivAt_const 0 0)
    exact hlin.congr_of_eventuallyEq hev
  -- `∂_v F (-1, 0) = (0, 1, -signReal s, 0)`
  have hdv_neg : HasDerivAt (fun t => kinkMap s (vec2 (-1) t)) (vec4 0 1 (-signReal s) 0) 0 := by
    have hev : (fun t => kinkMap s (vec2 (-1) t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => vec4 0 t (-signReal s * t) 0) := by
      have hopen : IsOpen {t : ℝ | t ^ 2 < 1} := isOpen_lt (continuous_pow 2) continuous_const
      filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) ^ 2 < 1)] with t ht
      have hγt : kinkGamma t = 1 := kinkGamma_eq_one_of_sq_le ht.le
      apply vec4_ext <;> simp [kinkMap, hγt, hηm1]
    have hlin : HasDerivAt (fun t : ℝ => vec4 0 t (-signReal s * t) 0)
        (vec4 0 1 (-signReal s) 0) 0 :=
      hasDerivAt_vec4 (hasDerivAt_const 0 0) (hasDerivAt_id 0)
        (((hasDerivAt_id 0).const_mul (-signReal s)).congr_deriv (by ring)) (hasDerivAt_const 0 0)
    exact hlin.congr_of_eventuallyEq hev
  have hmat : (Matrix.of fun i j : Fin 4 =>
        match j with
        | 0 => deriv (fun t => kinkMap s (vec2 t (kinkPosPt 1))) (kinkPosPt 0) i
        | 1 => deriv (fun t => kinkMap s (vec2 (kinkPosPt 0) t)) (kinkPosPt 1) i
        | 2 => deriv (fun t => kinkMap s (vec2 t (kinkNegPt 1))) (kinkNegPt 0) i
        | 3 => deriv (fun t => kinkMap s (vec2 (kinkNegPt 0) t)) (kinkNegPt 1) i) =
      Matrix.of ![![4, 0, 4, 0], ![0, 1, 0, 1], ![0, signReal s, 0, -signReal s], ![-1, 0, 1, 0]] := by
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [kinkPosPt, kinkNegPt, hdu_pos.deriv, hdv_pos.deriv, hdu_neg.deriv, hdv_neg.deriv]
  rw [hmat, det_kink_matrix]

lemma kinkMap_transverseSign (s : Bool) :
    transverseSign (rfl : 2 + 2 = 4) (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt =
      if s then 1 else -1 := by
  unfold transverseSign
  rw [kinkMap_det_double_point s]
  cases s <;> norm_num [signReal]

/-- **4D Model Interior Twist / Positive & Negative Kink (BKKPR §15.2.3)**:
For each `s : Bool`, `kinkMap s : Euc 2 → Euc 4` is a `C^∞` immersion everywhere on `Euc 2`
agreeing with `flatPlane` outside `Metric.ball 0 3`, with the unique transverse double-point pair
`{kinkPosPt, kinkNegPt}` of exact orientation sign `+1` (`s = true`) or `-1` (`s = false`). -/
theorem model_kink_4d (s : Bool) :
    ContDiff ℝ ∞ (kinkMap s) ∧
    (∀ p ∉ Metric.ball (0 : Euc 2) 3, kinkMap s p = flatPlane p) ∧
    (∀ p : Euc 2, Function.Injective (fderiv ℝ (kinkMap s) p)) ∧
    kinkPosPt ≠ kinkNegPt ∧
    kinkMap s kinkPosPt = kinkMap s kinkNegPt ∧
    (∀ p q : Euc 2, kinkMap s p = kinkMap s q →
      p = q ∨ (p = kinkPosPt ∧ q = kinkNegPt) ∨ (p = kinkNegPt ∧ q = kinkPosPt)) ∧
    IsTransverseAt (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt ∧
    transverseSign (rfl : 2 + 2 = 4) (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt =
      (if s then 1 else -1) ∧
    (s = true → 0 < LinearMap.det
      (transverseDiffMap (rfl : 2 + 2 = 4) (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt).toLinearMap) ∧
    (s = false → LinearMap.det
      (transverseDiffMap (rfl : 2 + 2 = 4) (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt).toLinearMap < 0) := by
  have hdet := kinkMap_det_double_point s
  have hdet_ne : LinearMap.det
      (transverseDiffMap (rfl : 2 + 2 = 4) (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt).toLinearMap ≠ 0 := by
    rw [hdet]
    cases s <;> norm_num [signReal]
  have htrans : IsTransverseAt (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt := fun _ =>
    (transverseDiffMap_det_ne_zero_iff (rfl : 2 + 2 = 4) (kinkMap s) (kinkMap s) kinkPosPt kinkNegPt).1 hdet_ne
  refine ⟨kinkMap_contDiff s, fun p hp => kinkMap_eq_flatPlane_outside s hp,
    kinkMap_immersion s, kinkPosPt_ne_negPt, kinkMap_pos_eq_neg s,
    fun p q h => kinkMap_double_points s h, htrans, kinkMap_transverseSign s, ?_, ?_⟩
  · intro hs; rw [hdet, hs]; norm_num [signReal]
  · intro hs; rw [hdet, hs]; norm_num [signReal]

end ModelKink4D

/-! ### Part 3: Explicit 4D Model Capped Surface & Symmetric Contraction (BKKPR §15.3) -/

section ModelCappedSurface4D

/-- Standard unit Clifford torus `T² = S¹ × S¹ ⊂ ℝ⁴`. -/
def modelCliffordTorus : Set (Euc 4) :=
  {x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 ^ 2 + x 3 ^ 2 = 1}

/-- Dual meridional cap `C_a = D² × {(-1, 0)} ⊂ ℝ⁴` bounding `∂C_a ⊂ T²`. -/
def modelCapA : Set (Euc 4) :=
  {x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ x 2 = -1 ∧ x 3 = 0}

/-- Dual meridional cap `C_b = {(0, -1)} × D² ⊂ ℝ⁴` bounding `∂C_b ⊂ T²`. -/
def modelCapB : Set (Euc 4) :=
  {x : Euc 4 | x 0 = 0 ∧ x 1 = -1 ∧ x 2 ^ 2 + x 3 ^ 2 ≤ 1}

/-- Boundary circle `∂C_a = C_a ∩ T²`. -/
def modelCapACurve : Set (Euc 4) :=
  {x : Euc 4 | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = -1 ∧ x 3 = 0}

/-- Boundary circle `∂C_b = C_b ∩ T²`. -/
def modelCapBCurve : Set (Euc 4) :=
  {x : Euc 4 | x 0 = 0 ∧ x 1 = -1 ∧ x 2 ^ 2 + x 3 ^ 2 = 1}

/-- Unique core intersection point `(0, -1, -1, 0) ∈ C_a ∩ C_b ∩ T²`. -/
noncomputable def modelCorePt : Euc 4 := vec4 0 (-1) (-1) 0

/-- Transverse dual 2-plane `{x₀ = 0, x₁ = 0}` intersecting `C_a` in a single interior point. -/
def dualPlaneA : Set (Euc 4) := {x : Euc 4 | x 0 = 0 ∧ x 1 = 0}

/-- Transverse dual 2-plane `{x₂ = 0, x₃ = 0}` intersecting `C_b` in a single interior point. -/
def dualPlaneB : Set (Euc 4) := {x : Euc 4 | x 2 = 0 ∧ x 3 = 0}

/-- Standard smooth parametrization of `dualPlaneA`. -/
noncomputable def paramDualA (p : Euc 2) : Euc 4 := vec4 0 0 (p 0) (p 1)

/-- Standard smooth parametrization of `dualPlaneB`. -/
noncomputable def paramDualB (p : Euc 2) : Euc 4 := vec4 (p 0) (p 1) 0 0

lemma modelCapA_inter_capB : modelCapA ∩ modelCapB = {modelCorePt} := by
  ext x
  simp only [Set.mem_inter_iff, modelCapA, modelCapB, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hx2, hx3⟩, ⟨hx0, hx1, _⟩⟩
    exact vec4_ext hx0 hx1 hx2 hx3
  · rintro rfl
    simp [modelCorePt]

lemma modelCorePt_mem_cliffordTorus : modelCorePt ∈ modelCliffordTorus := by
  simp [modelCliffordTorus, modelCorePt]

lemma modelCapA_inter_cliffordTorus : modelCapA ∩ modelCliffordTorus = modelCapACurve := by
  ext x
  simp only [Set.mem_inter_iff, modelCapA, modelCliffordTorus, modelCapACurve, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hx2, hx3⟩, ⟨h01, _⟩⟩
    exact ⟨h01, hx2, hx3⟩
  · rintro ⟨h01, hx2, hx3⟩
    exact ⟨⟨h01.le, hx2, hx3⟩, ⟨h01, by rw [hx2, hx3]; norm_num⟩⟩

lemma modelCapB_inter_cliffordTorus : modelCapB ∩ modelCliffordTorus = modelCapBCurve := by
  ext x
  simp only [Set.mem_inter_iff, modelCapB, modelCliffordTorus, modelCapBCurve, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx0, hx1, _⟩, ⟨_, h23⟩⟩
    exact ⟨hx0, hx1, h23⟩
  · rintro ⟨hx0, hx1, h23⟩
    exact ⟨⟨hx0, hx1, h23.le⟩, ⟨by rw [hx0, hx1]; norm_num, h23⟩⟩

lemma modelCapA_inter_dualPlaneA : modelCapA ∩ dualPlaneA = {vec4 0 0 (-1) 0} := by
  ext x
  simp only [Set.mem_inter_iff, modelCapA, dualPlaneA, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hx2, hx3⟩, ⟨hx0, hx1⟩⟩
    exact vec4_ext hx0 hx1 hx2 hx3
  · rintro rfl
    simp

lemma modelCapB_inter_dualPlaneB : modelCapB ∩ dualPlaneB = {vec4 0 (-1) 0 0} := by
  ext x
  simp only [Set.mem_inter_iff, modelCapB, dualPlaneB, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1, _⟩, ⟨hx2, hx3⟩⟩
    exact vec4_ext hx0 hx1 hx2 hx3
  · rintro rfl
    simp

/-! #### Explicit Smooth Contraction Scaling Functions `contractionG` and `contractionH` -/

/-- Auxiliary denominator `D(s) = (s - 3/4)² + 1/2 ≥ 1/2 > 0`. -/
noncomputable def contractionD (s : ℝ) : ℝ := (s - 3 / 4) ^ 2 + 1 / 2

/-- Smooth radial factor `g(t) = √((t² - 3/4)² + 1/2) > 0`. -/
noncomputable def contractionG (t : ℝ) : ℝ := Real.sqrt (contractionD (t ^ 2))

/-- Strictly increasing profile `h(s) = (s - 1/4) / √((s - 3/4)² + 1/2)` on `[0, 1]`. -/
noncomputable def contractionH (s : ℝ) : ℝ := (s - 1 / 4) / Real.sqrt (contractionD s)

lemma contractionD_pos (s : ℝ) : 0 < contractionD s := by
  unfold contractionD
  nlinarith [sq_nonneg (s - 3 / 4)]

lemma contractionD_ge_half (s : ℝ) : 1 / 2 ≤ contractionD s := by
  unfold contractionD
  nlinarith [sq_nonneg (s - 3 / 4)]

lemma contractionG_pos (t : ℝ) : 0 < contractionG t :=
  Real.sqrt_pos.mpr (contractionD_pos _)

lemma contractionG_sq (t : ℝ) : contractionG t ^ 2 = contractionD (t ^ 2) :=
  Real.sq_sqrt (contractionD_pos _).le

lemma contractionG_even (t : ℝ) : contractionG (-t) = contractionG t := by
  simp [contractionG]

lemma contractionD_identity (u v : ℝ) :
    u ^ 2 + (v ^ 2 - 1 / 4) ^ 2 + (1 - (u ^ 2 + v ^ 2)) = contractionD (v ^ 2) := by
  unfold contractionD
  ring

lemma contractionG_contDiff : ContDiff ℝ ∞ contractionG := by
  unfold contractionG contractionD
  have hinner : ContDiff ℝ ∞ (fun t : ℝ => (t ^ 2 - 3 / 4) ^ 2 + 1 / 2) :=
    (((contDiff_id.pow 2).sub contDiff_const).pow 2).add contDiff_const
  exact hinner.sqrt fun t => (contractionD_pos (t ^ 2)).ne'

lemma contractionH_contDiff : ContDiff ℝ ∞ contractionH := by
  unfold contractionH contractionD
  have hinner : ContDiff ℝ ∞ (fun s : ℝ => (s - 3 / 4) ^ 2 + 1 / 2) :=
    ((contDiff_id.sub contDiff_const).pow 2).add contDiff_const
  exact (contDiff_id.sub contDiff_const).div
    (hinner.sqrt fun s => (contractionD_pos s).ne')
    fun s => (Real.sqrt_pos.mpr (contractionD_pos s)).ne'

lemma hasDerivAt_contractionH (s : ℝ) :
    HasDerivAt contractionH ((7 / 8 - s / 2) / (Real.sqrt (contractionD s) ^ 3)) s := by
  have hDpos : 0 < contractionD s := contractionD_pos s
  have hsqpos : 0 < Real.sqrt (contractionD s) := Real.sqrt_pos.mpr hDpos
  have hD : HasDerivAt contractionD (2 * (s - 3 / 4)) s := by
    unfold contractionD
    have h1 : HasDerivAt (fun x : ℝ => x - 3 / 4) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (3 / 4 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (x - 3 / 4) ^ 2) (2 * (s - 3 / 4) ^ 1 * 1) s :=
      h1.pow 2
    exact (h2.add_const (1 / 2 : ℝ)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun x => Real.sqrt (contractionD x))
      ((s - 3 / 4) / Real.sqrt (contractionD s)) s := by
    exact (hD.sqrt hDpos.ne').congr_deriv (by field_simp [hsqpos.ne'])
  have hnum : HasDerivAt (fun x : ℝ => x - 1 / 4) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (1 / 4 : ℝ)
  have hdiv := hnum.fun_div hsqrt hsqpos.ne'
  change HasDerivAt (fun x : ℝ => (x - 1 / 4) / Real.sqrt (contractionD x)) _ s
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (contractionD s) ^ 2 = contractionD s := Real.sq_sqrt hDpos.le
  field_simp [hsqpos.ne']
  rw [show Real.sqrt (contractionD s) ^ 2 = contractionD s from hsq]
  unfold contractionD
  ring

lemma strictMonoOn_contractionH : StrictMonoOn contractionH (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    contractionH_contDiff.continuous.continuousOn ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(hasDerivAt_contractionH s).deriv]
  have hnum : 0 < 7 / 8 - s / 2 := by linarith [hs.2]
  have hden : 0 < Real.sqrt (contractionD s) ^ 3 :=
    pow_pos (Real.sqrt_pos.mpr (contractionD_pos s)) 3
  exact div_pos hnum hden

lemma hasDerivAt_inv_contractionG (t : ℝ) :
    HasDerivAt (fun x => (contractionG x)⁻¹)
      (-(2 * t * (t ^ 2 - 3 / 4)) / contractionG t ^ 3) t := by
  have hDpos : 0 < contractionD (t ^ 2) := contractionD_pos (t ^ 2)
  have hgpos : 0 < contractionG t := contractionG_pos t
  have hD : HasDerivAt (fun x : ℝ => contractionD (x ^ 2)) (4 * t * (t ^ 2 - 3 / 4)) t := by
    unfold contractionD
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 3 / 4) (2 * t) t := by
      exact ((hasDerivAt_pow 2 t).sub_const (3 / 4 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (x ^ 2 - 3 / 4) ^ 2)
        (2 * (t ^ 2 - 3 / 4) ^ 1 * (2 * t)) t := h1.pow 2
    exact (h2.add_const (1 / 2 : ℝ)).congr_deriv (by ring)
  have hg : HasDerivAt contractionG (2 * t * (t ^ 2 - 3 / 4) / contractionG t) t := by
    change HasDerivAt (fun x => Real.sqrt (contractionD (x ^ 2))) _ t
    exact (hD.sqrt hDpos.ne').congr_deriv (by
      change _ = 2 * t * (t ^ 2 - 3 / 4) / Real.sqrt (contractionD (t ^ 2))
      field_simp [hgpos.ne']
      ring)
  exact (hg.inv hgpos.ne').congr_deriv (by field_simp [hgpos.ne'])

lemma hasDerivAt_contractionH_sq (t : ℝ) :
    HasDerivAt (fun x => contractionH (x ^ 2))
      (2 * t * (7 / 8 - t ^ 2 / 2) / contractionG t ^ 3) t := by
  have h1 := (hasDerivAt_contractionH (t ^ 2)).comp t (hasDerivAt_pow 2 t)
  change HasDerivAt (contractionH ∘ fun x : ℝ => x ^ 2) _ t
  exact h1.congr_deriv (by
    change (7 / 8 - t ^ 2 / 2) / contractionG t ^ 3 * (2 * t ^ 1) = _
    ring)

/-! #### Explicit Smooth Embedded Symmetric Contraction Disc `contractionDiscEmb` -/

/-- **Explicit `C^∞` Embedded Symmetric Contraction Disc `D² → ℝ⁴`**:
`F(u, v) = (u / g(v), (v² - 1/4) / g(v), (u² - 1/4) / g(u), v / g(u))`.
Maps `sphere 0 1` into `modelCliffordTorus \ (modelCapACurve ∪ modelCapBCurve)`, maps `ball 0 1`
into the open bidisc disjoint from `modelCliffordTorus`, is disjoint from `modelCapA ∪ modelCapB`
on `closedBall 0 1`, is a `C^∞` embedding on `closedBall 0 1`, and intersects each dual plane
`dualPlaneA`, `dualPlaneB` transversely in an exact opposite-sign pair! -/
noncomputable def contractionDiscEmb (p : Euc 2) : Euc 4 :=
  let u := p 0
  let v := p 1
  vec4
    (u / contractionG v)
    (contractionH (v ^ 2))
    (contractionH (u ^ 2))
    (v / contractionG u)

lemma contractionDiscEmb_contDiff : ContDiff ℝ ∞ contractionDiscEmb := by
  unfold contractionDiscEmb
  have hu : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := coord_contDiff 0
  have hv : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := coord_contDiff 1
  exact contDiff_vec4
    (hu.div (contractionG_contDiff.comp hv) fun p => (contractionG_pos _).ne')
    (contractionH_contDiff.comp (hv.pow 2))
    (contractionH_contDiff.comp (hu.pow 2))
    (hv.div (contractionG_contDiff.comp hu) fun p => (contractionG_pos _).ne')

lemma contractionDiscEmb_norm_sq_fst (p : Euc 2) :
    contractionDiscEmb p 0 ^ 2 + contractionDiscEmb p 1 ^ 2 =
      (p 0 ^ 2 + (p 1 ^ 2 - 1 / 4) ^ 2) / contractionD (p 1 ^ 2) := by
  simp only [contractionDiscEmb, vec4_zero, vec4_one, contractionH, contractionG]
  have hsq : Real.sqrt (contractionD (p 1 ^ 2)) ^ 2 = contractionD (p 1 ^ 2) :=
    Real.sq_sqrt (contractionD_pos _).le
  rw [div_pow, div_pow, hsq, ← add_div]

lemma contractionDiscEmb_norm_sq_snd (p : Euc 2) :
    contractionDiscEmb p 2 ^ 2 + contractionDiscEmb p 3 ^ 2 =
      ((p 0 ^ 2 - 1 / 4) ^ 2 + p 1 ^ 2) / contractionD (p 0 ^ 2) := by
  simp only [contractionDiscEmb, vec4_two, vec4_three, contractionH, contractionG]
  have hsq : Real.sqrt (contractionD (p 0 ^ 2)) ^ 2 = contractionD (p 0 ^ 2) :=
    Real.sq_sqrt (contractionD_pos _).le
  rw [div_pow, div_pow, hsq, ← add_div]

lemma contractionDiscEmb_sphere_mem_cliffordTorus {p : Euc 2}
    (hp : p ∈ Metric.sphere (0 : Euc 2) 1) :
    contractionDiscEmb p ∈ modelCliffordTorus := by
  have hnorm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 := by rw [← norm_sq_vec2, hnorm]; norm_num
  constructor
  · rw [contractionDiscEmb_norm_sq_fst]
    have hnum : p 0 ^ 2 + (p 1 ^ 2 - 1 / 4) ^ 2 = contractionD (p 1 ^ 2) := by
      have := contractionD_identity (p 0) (p 1)
      linarith
    rw [hnum, div_self (contractionD_pos _).ne']
  · rw [contractionDiscEmb_norm_sq_snd]
    have hnum : (p 0 ^ 2 - 1 / 4) ^ 2 + p 1 ^ 2 = contractionD (p 0 ^ 2) := by
      have := contractionD_identity (p 1) (p 0)
      linarith
    rw [hnum, div_self (contractionD_pos _).ne']

lemma contractionDiscEmb_ball_disjoint_cliffordTorus :
    Disjoint (contractionDiscEmb '' Metric.ball (0 : Euc 2) 1) modelCliffordTorus := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨h01, _⟩
  have hnorm : ‖p‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 < 1 := by
    rw [← norm_sq_vec2]
    nlinarith [norm_nonneg p]
  rw [contractionDiscEmb_norm_sq_fst] at h01
  have hlt : p 0 ^ 2 + (p 1 ^ 2 - 1 / 4) ^ 2 < contractionD (p 1 ^ 2) := by
    have := contractionD_identity (p 0) (p 1)
    linarith
  have hlt1 : (p 0 ^ 2 + (p 1 ^ 2 - 1 / 4) ^ 2) / contractionD (p 1 ^ 2) < 1 :=
    (div_lt_one (contractionD_pos _)).mpr hlt
  linarith

lemma contractionDiscEmb_closedBall_disjoint_caps :
    Disjoint (contractionDiscEmb '' Metric.closedBall (0 : Euc 2) 1) (modelCapA ∪ modelCapB) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ (hA | hB)
  · have hnorm : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    have hsq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by rw [← norm_sq_vec2]; nlinarith [norm_nonneg p]
    have hx2 : contractionDiscEmb p 2 = -1 := hA.2.1
    have hx3 : contractionDiscEmb p 3 = 0 := hA.2.2
    simp only [contractionDiscEmb, vec4_two, vec4_three, contractionH] at hx2 hx3
    have hp1 : p 1 = 0 := (div_eq_zero_iff.mp hx3).resolve_right (contractionG_pos _).ne'
    have h23 : contractionDiscEmb p 2 ^ 2 + contractionDiscEmb p 3 ^ 2 = 1 := by
      rw [hA.2.1, hA.2.2]; norm_num
    rw [contractionDiscEmb_norm_sq_snd] at h23
    have hnum_eq : (p 0 ^ 2 - 1 / 4) ^ 2 + p 1 ^ 2 = contractionD (p 0 ^ 2) := by
      exact (div_eq_one_iff_eq (contractionD_pos _).ne').mp h23
    have hsum1 : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have := contractionD_identity (p 1) (p 0)
      linarith
    have hp0sq : p 0 ^ 2 = 1 := by rw [hp1] at hsum1; linarith
    rw [hp0sq] at hx2
    have hpos : 0 < (1 - 1 / 4 : ℝ) / Real.sqrt (contractionD 1) :=
      div_pos (by norm_num) (Real.sqrt_pos.mpr (contractionD_pos 1))
    linarith
  · have hnorm : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    have hsq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by rw [← norm_sq_vec2]; nlinarith [norm_nonneg p]
    have hx0 : contractionDiscEmb p 0 = 0 := hB.1
    have hx1 : contractionDiscEmb p 1 = -1 := hB.2.1
    simp only [contractionDiscEmb, vec4_zero, vec4_one, contractionH] at hx0 hx1
    have hp0 : p 0 = 0 := (div_eq_zero_iff.mp hx0).resolve_right (contractionG_pos _).ne'
    have h01 : contractionDiscEmb p 0 ^ 2 + contractionDiscEmb p 1 ^ 2 = 1 := by
      rw [hB.1, hB.2.1]; norm_num
    rw [contractionDiscEmb_norm_sq_fst] at h01
    have hnum_eq : p 0 ^ 2 + (p 1 ^ 2 - 1 / 4) ^ 2 = contractionD (p 1 ^ 2) :=
      (div_eq_one_iff_eq (contractionD_pos _).ne').mp h01
    have hsum1 : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have := contractionD_identity (p 0) (p 1)
      linarith
    have hp1sq : p 1 ^ 2 = 1 := by rw [hp0] at hsum1; linarith
    rw [hp1sq] at hx1
    have hpos : 0 < (1 - 1 / 4 : ℝ) / Real.sqrt (contractionD 1) :=
      div_pos (by norm_num) (Real.sqrt_pos.mpr (contractionD_pos 1))
    linarith

lemma contractionDiscEmb_injOn : Set.InjOn contractionDiscEmb (Metric.closedBall (0 : Euc 2) 1) := by
  intro p hp q hq heq
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_vec2]
    have h : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    nlinarith [norm_nonneg p]
  have hq_sq : q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_vec2]
    have h : ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
    nlinarith [norm_nonneg q]
  have h0 : p 0 / contractionG (p 1) = q 0 / contractionG (q 1) :=
    congrArg (fun x : Euc 4 => x 0) heq
  have h1 : contractionH (p 1 ^ 2) = contractionH (q 1 ^ 2) :=
    congrArg (fun x : Euc 4 => x 1) heq
  have h3 : p 1 / contractionG (p 0) = q 1 / contractionG (q 0) :=
    congrArg (fun x : Euc 4 => x 3) heq
  have hv_sq : p 1 ^ 2 = q 1 ^ 2 :=
    strictMonoOn_contractionH.injOn
      ⟨sq_nonneg _, by nlinarith [sq_nonneg (p 0)]⟩
      ⟨sq_nonneg _, by nlinarith [sq_nonneg (q 0)]⟩ h1
  have hgv : contractionG (p 1) = contractionG (q 1) := by
    unfold contractionG; rw [hv_sq]
  rw [hgv] at h0
  have hu : p 0 = q 0 := (div_left_inj' (contractionG_pos _).ne').mp h0
  have hgu : contractionG (p 0) = contractionG (q 0) := by rw [hu]
  rw [hgu] at h3
  have hv : p 1 = q 1 := (div_left_inj' (contractionG_pos _).ne').mp h3
  exact vec2_ext hu hv

lemma contractionDiscEmb_immersion {p : Euc 2} (hp : p ∈ Metric.closedBall (0 : Euc 2) 1) :
    Function.Injective (fderiv ℝ contractionDiscEmb p) := by
  have hf : DifferentiableAt ℝ contractionDiscEmb p :=
    contractionDiscEmb_contDiff.differentiable (by simp) p
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_vec2]
    have h : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    nlinarith [norm_nonneg p]
  refine fderiv_injective_of_partials_linIndep hf fun a b hab => ?_
  set u := p 0
  set v := p 1
  -- Compute coordinates 0 and 3 of both partial derivatives!
  have hdu0 : HasDerivAt (fun t => contractionDiscEmb (vec2 t v) 0) ((contractionG v)⁻¹) u := by
    simpa [contractionDiscEmb, div_eq_mul_inv] using (hasDerivAt_id u).mul_const (contractionG v)⁻¹
  have hdv0 : HasDerivAt (fun t => contractionDiscEmb (vec2 u t) 0)
      (u * (-(2 * v * (v ^ 2 - 3 / 4)) / contractionG v ^ 3)) v := by
    simpa [contractionDiscEmb, div_eq_mul_inv] using (hasDerivAt_inv_contractionG v).const_mul u
  have hdu3 : HasDerivAt (fun t => contractionDiscEmb (vec2 t v) 3)
      (v * (-(2 * u * (u ^ 2 - 3 / 4)) / contractionG u ^ 3)) u := by
    simpa [contractionDiscEmb, div_eq_mul_inv] using (hasDerivAt_inv_contractionG u).const_mul v
  have hdv3 : HasDerivAt (fun t => contractionDiscEmb (vec2 u t) 3) ((contractionG u)⁻¹) v := by
    simpa [contractionDiscEmb, div_eq_mul_inv] using (hasDerivAt_id v).mul_const (contractionG u)⁻¹
  have heq0 : a * (contractionG v)⁻¹ + b * (u * (-(2 * v * (v ^ 2 - 3 / 4)) / contractionG v ^ 3)) = 0 := by
    have hc := congrArg (fun x : Euc 4 => x 0) hab
    have h1 : deriv (fun s => contractionDiscEmb (vec2 s v)) u 0 =
        deriv (fun s => contractionDiscEmb (vec2 s v) 0) u :=
      deriv_coord_euc4 (differentiableAt_comp_vec2_fst hf) 0
    have h2 : deriv (fun s => contractionDiscEmb (vec2 u s)) v 0 =
        deriv (fun s => contractionDiscEmb (vec2 u s) 0) v :=
      deriv_coord_euc4 (differentiableAt_comp_vec2_snd hf) 0
    change a * deriv (fun s => contractionDiscEmb (vec2 s v)) u 0 +
      b * deriv (fun s => contractionDiscEmb (vec2 u s)) v 0 = 0 at hc
    rw [h1, h2, hdu0.deriv, hdv0.deriv] at hc
    exact hc
  have heq3 : a * (v * (-(2 * u * (u ^ 2 - 3 / 4)) / contractionG u ^ 3)) + b * (contractionG u)⁻¹ = 0 := by
    have hc := congrArg (fun x : Euc 4 => x 3) hab
    have h1 : deriv (fun s => contractionDiscEmb (vec2 s v)) u 3 =
        deriv (fun s => contractionDiscEmb (vec2 s v) 3) u :=
      deriv_coord_euc4 (differentiableAt_comp_vec2_fst hf) 3
    have h2 : deriv (fun s => contractionDiscEmb (vec2 u s)) v 3 =
        deriv (fun s => contractionDiscEmb (vec2 u s) 3) v :=
      deriv_coord_euc4 (differentiableAt_comp_vec2_snd hf) 3
    change a * deriv (fun s => contractionDiscEmb (vec2 s v)) u 3 +
      b * deriv (fun s => contractionDiscEmb (vec2 u s)) v 3 = 0 at hc
    rw [h1, h2, hdu3.deriv, hdv3.deriv] at hc
    exact hc
  -- The `2 × 2` determinant of rows `(0, 3)` is strictly positive on `closedBall 0 1`!
  have hbound : ∀ t : ℝ, t ^ 2 ≤ 1 → |2 * t ^ 2 * (t ^ 2 - 3 / 4)| < contractionD (t ^ 2) := by
    intro t ht
    rw [abs_lt]
    unfold contractionD
    constructor <;> nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]
  have hgu : 0 < contractionG u := contractionG_pos u
  have hgv : 0 < contractionG v := contractionG_pos v
  have hDu : contractionG u ^ 2 = contractionD (u ^ 2) := contractionG_sq u
  have hDv : contractionG v ^ 2 = contractionD (v ^ 2) := contractionG_sq v
  have hu_lt : |2 * u ^ 2 * (u ^ 2 - 3 / 4)| < contractionG u ^ 2 := by
    rw [hDu]; exact hbound u (by nlinarith [sq_nonneg v])
  have hv_lt : |2 * v ^ 2 * (v ^ 2 - 3 / 4)| < contractionG v ^ 2 := by
    rw [hDv]; exact hbound v (by nlinarith [sq_nonneg u])
  have hdet_pos : 0 < (contractionG v)⁻¹ * (contractionG u)⁻¹ -
      (u * (-(2 * v * (v ^ 2 - 3 / 4)) / contractionG v ^ 3)) *
      (v * (-(2 * u * (u ^ 2 - 3 / 4)) / contractionG u ^ 3)) := by
    have hprod_lt : (2 * u ^ 2 * (u ^ 2 - 3 / 4)) * (2 * v ^ 2 * (v ^ 2 - 3 / 4)) <
        contractionG u ^ 2 * contractionG v ^ 2 := by
      have h1 : |2 * u ^ 2 * (u ^ 2 - 3 / 4)| * |2 * v ^ 2 * (v ^ 2 - 3 / 4)| <
          contractionG u ^ 2 * contractionG v ^ 2 := by
        nlinarith [abs_nonneg (2 * u ^ 2 * (u ^ 2 - 3 / 4)),
          abs_nonneg (2 * v ^ 2 * (v ^ 2 - 3 / 4)), sq_nonneg (contractionG u),
          sq_nonneg (contractionG v)]
      have h2 := le_abs_self ((2 * u ^ 2 * (u ^ 2 - 3 / 4)) * (2 * v ^ 2 * (v ^ 2 - 3 / 4)))
      rw [abs_mul] at h2
      linarith
    have hden_pos : 0 < contractionG u ^ 3 * contractionG v ^ 3 := by positivity
    have hrew : (contractionG v)⁻¹ * (contractionG u)⁻¹ -
        (u * (-(2 * v * (v ^ 2 - 3 / 4)) / contractionG v ^ 3)) *
        (v * (-(2 * u * (u ^ 2 - 3 / 4)) / contractionG u ^ 3)) =
        (contractionG u ^ 2 * contractionG v ^ 2 -
          (2 * u ^ 2 * (u ^ 2 - 3 / 4)) * (2 * v ^ 2 * (v ^ 2 - 3 / 4))) /
        (contractionG u ^ 3 * contractionG v ^ 3) := by
      field_simp [hgu.ne', hgv.ne']
    rw [hrew]
    exact div_pos (by linarith) hden_pos
  -- Solve linear system `heq0, heq3` using nonzero determinant!
  set A := (contractionG v)⁻¹
  set B := u * (-(2 * v * (v ^ 2 - 3 / 4)) / contractionG v ^ 3)
  set C := v * (-(2 * u * (u ^ 2 - 3 / 4)) / contractionG u ^ 3)
  set D := (contractionG u)⁻¹
  have ha : (A * D - B * C) * a = 0 := by linear_combination D * heq0 - B * heq3
  have hb : (A * D - B * C) * b = 0 := by linear_combination A * heq3 - C * heq0
  exact ⟨(mul_eq_zero.mp ha).resolve_left hdet_pos.ne',
    (mul_eq_zero.mp hb).resolve_left hdet_pos.ne'⟩

/-! #### Explicit Puncture Embedding `punctureMap` on `modelCliffordTorus` -/

/-- Auxiliary positive denominator `q(t) = g(t) + t² - 1/4 > 0` for `t ∈ [-1, 1]`. -/
noncomputable def punctureQ (t : ℝ) : ℝ := contractionG t + t ^ 2 - 1 / 4

lemma punctureQ_pos_of_sq_le_one {t : ℝ} (ht : t ^ 2 ≤ 1) : 0 < punctureQ t := by
  unfold punctureQ
  have hsq : contractionG t ^ 2 = (t ^ 2 - 1 / 4) ^ 2 + (1 - t ^ 2) := by
    rw [contractionG_sq]; unfold contractionD; ring
  have hg_pos : 0 < contractionG t := contractionG_pos t
  rcases eq_or_lt_of_le ht with h1 | hlt
  · have hD : contractionD (t ^ 2) = 9 / 16 := by rw [h1]; unfold contractionD; norm_num
    have hg : contractionG t = 3 / 4 := by
      unfold contractionG; rw [hD]
      have : (9 / 16 : ℝ) = (3 / 4) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    linarith
  · have hgt : (t ^ 2 - 1 / 4) ^ 2 < contractionG t ^ 2 := by linarith
    have habs : |t ^ 2 - 1 / 4| < contractionG t := by
      nlinarith [sq_abs (t ^ 2 - 1 / 4), abs_nonneg (t ^ 2 - 1 / 4)]
    linarith [neg_abs_le (t ^ 2 - 1 / 4)]

lemma punctureQ_ge_half_of_sq_le_one (t : ℝ) : 1 / 4 < punctureQ t := by
  unfold punctureQ
  have hsq : (1 / 2 : ℝ) ≤ contractionG t ^ 2 := by
    rw [contractionG_sq]; exact contractionD_ge_half _
  have hg : 1 / 2 < contractionG t := by
    nlinarith [contractionG_pos t]
  nlinarith [sq_nonneg t]

lemma strictMonoOn_punctureQ : StrictMonoOn punctureQ (Icc (0 : ℝ) 1) := by
  have hcont : Continuous punctureQ :=
    (contractionG_contDiff.continuous.add (continuous_pow 2)).sub continuous_const
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  have hDpos : 0 < contractionD (t ^ 2) := contractionD_pos (t ^ 2)
  have hgpos : 0 < contractionG t := contractionG_pos t
  have hD : HasDerivAt (fun x : ℝ => contractionD (x ^ 2)) (4 * t * (t ^ 2 - 3 / 4)) t := by
    unfold contractionD
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 3 / 4) (2 * t) t :=
      ((hasDerivAt_pow 2 t).sub_const (3 / 4 : ℝ)).congr_deriv (by ring)
    exact ((h1.pow 2).add_const (1 / 2 : ℝ)).congr_deriv (by ring)
  have hg : HasDerivAt contractionG (2 * t * (t ^ 2 - 3 / 4) / contractionG t) t := by
    change HasDerivAt (fun x => Real.sqrt (contractionD (x ^ 2))) _ t
    exact (hD.sqrt hDpos.ne').congr_deriv (by
      change _ = 2 * t * (t ^ 2 - 3 / 4) / Real.sqrt (contractionD (t ^ 2))
      field_simp [hgpos.ne']
      ring)
  have hq : HasDerivAt punctureQ (2 * t * ((t ^ 2 - 3 / 4) / contractionG t + 1)) t := by
    unfold punctureQ
    exact ((hg.add (hasDerivAt_pow 2 t)).sub_const (1 / 4 : ℝ)).congr_deriv (by ring)
  rw [hq.deriv]
  have hlt : -(contractionG t) < t ^ 2 - 3 / 4 := by
    have hsq : (t ^ 2 - 3 / 4) ^ 2 < contractionG t ^ 2 := by
      rw [contractionG_sq]; unfold contractionD; linarith
    nlinarith [contractionG_pos t]
  have hsum : 0 < (t ^ 2 - 3 / 4) / contractionG t + 1 := by
    rw [div_add_one hgpos.ne']
    exact div_pos (by linarith) hgpos
  exact mul_pos (by linarith [ht.1]) hsum

/-- Stereographic inverse map `ℝ × ℝ → modelCliffordTorus \ (capACurve ∪ capBCurve)`. -/
noncomputable def stereoInvTorus (s t : ℝ) : Euc 4 :=
  vec4 (2 * s / (1 + s ^ 2)) ((1 - s ^ 2) / (1 + s ^ 2))
    ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2))

lemma stereoInvTorus_mem_torus (s t : ℝ) : stereoInvTorus s t ∈ modelCliffordTorus := by
  have hs : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  have ht : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  constructor <;> simp only [stereoInvTorus, vec4_zero, vec4_one, vec4_two, vec4_three]
  · field_simp [hs]; ring
  · field_simp [ht]; ring

lemma stereoInvTorus_disjoint_caps (s t : ℝ) :
    stereoInvTorus s t ∉ modelCapA ∪ modelCapB := by
  rintro (hA | hB)
  · have h2 : (1 - t ^ 2) / (1 + t ^ 2) = -1 := hA.2.1
    have ht : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [div_eq_iff ht.ne'] at h2
    linarith
  · have h1 : (1 - s ^ 2) / (1 + s ^ 2) = -1 := hB.2.1
    have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
    rw [div_eq_iff hs.ne'] at h1
    linarith

lemma stereoInvTorus_injective {s₁ t₁ s₂ t₂ : ℝ}
    (heq : stereoInvTorus s₁ t₁ = stereoInvTorus s₂ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have h0 : 2 * s₁ / (1 + s₁ ^ 2) = 2 * s₂ / (1 + s₂ ^ 2) :=
    congrArg (fun x : Euc 4 => x 0) heq
  have h1 : (1 - s₁ ^ 2) / (1 + s₁ ^ 2) = (1 - s₂ ^ 2) / (1 + s₂ ^ 2) :=
    congrArg (fun x : Euc 4 => x 1) heq
  have h2 : (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = (1 - t₂ ^ 2) / (1 + t₂ ^ 2) :=
    congrArg (fun x : Euc 4 => x 2) heq
  have h3 : 2 * t₁ / (1 + t₁ ^ 2) = 2 * t₂ / (1 + t₂ ^ 2) :=
    congrArg (fun x : Euc 4 => x 3) heq
  have hs_eq : ∀ a b : ℝ,
      2 * a / (1 + a ^ 2) = 2 * b / (1 + b ^ 2) →
      (1 - a ^ 2) / (1 + a ^ 2) = (1 - b ^ 2) / (1 + b ^ 2) → a = b := fun a b ha hb => by
    have ha1 : (0 : ℝ) < 1 + a ^ 2 := by positivity
    have hb1 : (0 : ℝ) < 1 + b ^ 2 := by positivity
    have h1' : (1 - a ^ 2) * (1 + b ^ 2) = (1 - b ^ 2) * (1 + a ^ 2) :=
      (div_eq_div_iff ha1.ne' hb1.ne').mp hb
    have hsq : a ^ 2 = b ^ 2 := by nlinarith
    rw [hsq] at ha
    have h2' := (div_left_inj' hb1.ne').mp ha
    linarith
  exact ⟨hs_eq s₁ s₂ h0 h1, hs_eq t₁ t₂ h3 h2⟩

/-- Explicit embedded 2-disc parametrization `punctureMap : closedBall 0 1 → modelCliffordTorus`
whose boundary `punctureMap '' sphere 0 1` equals `contractionDiscEmb '' sphere 0 1` identically
and whose image lies completely inside `modelCliffordTorus \ (modelCapA ∪ modelCapB)`. -/
noncomputable def punctureMap (p : Euc 2) : Euc 4 :=
  if p = 0 then stereoInvTorus 0 0
  else
    let r := ‖p‖
    let u := p 0 / r
    let v := p 1 / r
    stereoInvTorus (r * u / punctureQ v) (r * v / punctureQ u)

lemma punctureMap_mem_torus (p : Euc 2) : punctureMap p ∈ modelCliffordTorus := by
  unfold punctureMap
  split_ifs
  · exact stereoInvTorus_mem_torus _ _
  · exact stereoInvTorus_mem_torus _ _

lemma punctureMap_disjoint_caps (p : Euc 2) : punctureMap p ∉ modelCapA ∪ modelCapB := by
  unfold punctureMap
  split_ifs
  · exact stereoInvTorus_disjoint_caps _ _
  · exact stereoInvTorus_disjoint_caps _ _

lemma punctureMap_eq_contractionDiscEmb_on_sphere {p : Euc 2}
    (hp : p ∈ Metric.sphere (0 : Euc 2) 1) :
    punctureMap p = contractionDiscEmb p := by
  have hr : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hr; norm_num at hr
  have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 := by rw [← norm_sq_vec2, hr]; norm_num
  have hq0_pos : 0 < punctureQ (p 0) := punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg (p 1)])
  have hq1_pos : 0 < punctureQ (p 1) := punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg (p 0)])
  have hg0_pos : 0 < contractionG (p 0) := contractionG_pos (p 0)
  have hg1_pos : 0 < contractionG (p 1) := contractionG_pos (p 1)
  have hpair : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      let q := punctureQ b
      let s := a / q
      2 * s / (1 + s ^ 2) = a / contractionG b ∧
      (1 - s ^ 2) / (1 + s ^ 2) = contractionH (b ^ 2) := fun a b hab => by
    dsimp only
    have hqb : 0 < punctureQ b := punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg a])
    have hgb : 0 < contractionG b := contractionG_pos b
    have hgsq : contractionG b ^ 2 = contractionD (b ^ 2) := contractionG_sq b
    have hden : 1 + (a / punctureQ b) ^ 2 = 2 * contractionG b / punctureQ b := by
      field_simp [hqb.ne']
      unfold punctureQ
      have h1 : a ^ 2 = 1 - b ^ 2 := by linarith
      rw [h1]
      nlinarith [hgsq, show contractionD (b ^ 2) = (b ^ 2 - 3 / 4) ^ 2 + 1 / 2 from rfl]
    constructor
    · rw [hden]
      field_simp [hqb.ne', hgb.ne']
    · rw [hden]
      change (1 - (a / punctureQ b) ^ 2) / (2 * contractionG b / punctureQ b) =
        (b ^ 2 - 1 / 4) / contractionG b
      field_simp [hqb.ne', hgb.ne']
      unfold punctureQ
      have h1 : a ^ 2 = 1 - b ^ 2 := by linarith
      rw [h1]
      nlinarith [hgsq, show contractionD (b ^ 2) = (b ^ 2 - 3 / 4) ^ 2 + 1 / 2 from rfl]
  have hZ := hpair (p 0) (p 1) hsq
  have hW := hpair (p 1) (p 0) (by linarith)
  simp only [punctureMap, hp0, ↓reduceIte, hr, one_mul, div_one, stereoInvTorus, contractionDiscEmb]
  exact vec4_ext hZ.1 hZ.2 hW.2 hW.1

private lemma abs_le_one_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : |a| ≤ 1 := by
  have h1 : |a| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith [sq_nonneg b]
  nlinarith [abs_nonneg a]

private lemma punctureQ_cross_eq_imp_abs_eq {up vp uq vq : ℝ}
    (hp : up ^ 2 + vp ^ 2 = 1) (hq : uq ^ 2 + vq ^ 2 = 1)
    (hcross : |vp| * punctureQ |vp| * (|uq| * punctureQ |uq|) =
      |vq| * punctureQ |vq| * (|up| * punctureQ |up|)) :
    |vp| = |vq| := by
  have hQpos : ∀ t : ℝ, 0 < punctureQ t := fun t => lt_trans (by norm_num) (punctureQ_ge_half_of_sq_le_one t)
  have hvp1 : |vp| ≤ 1 := abs_le_one_of_sq_add_sq_eq_one (by rw [add_comm]; exact hp)
  have hvq1 : |vq| ≤ 1 := abs_le_one_of_sq_add_sq_eq_one (by rw [add_comm]; exact hq)
  have hup1 : |up| ≤ 1 := abs_le_one_of_sq_add_sq_eq_one hp
  have huq1 : |uq| ≤ 1 := abs_le_one_of_sq_add_sq_eq_one hq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hu_gt : |uq| < |up| := by
      have h1 : |vp| ^ 2 < |vq| ^ 2 := sq_lt_sq.mpr (by rw [abs_of_nonneg (abs_nonneg vp), abs_of_nonneg (abs_nonneg vq)]; exact hlt)
      rw [sq_abs, sq_abs] at h1
      have h2 : |uq| ^ 2 < |up| ^ 2 := by rw [sq_abs, sq_abs]; linarith
      nlinarith [abs_nonneg up, abs_nonneg uq]
    have hL : |vp| * punctureQ |vp| < |vq| * punctureQ |vq| :=
      mul_lt_mul'' hlt (strictMonoOn_punctureQ ⟨abs_nonneg _, hvp1⟩ ⟨abs_nonneg _, hvq1⟩ hlt)
        (abs_nonneg _) (hQpos _).le
    have hR : |uq| * punctureQ |uq| < |up| * punctureQ |up| :=
      mul_lt_mul'' hu_gt (strictMonoOn_punctureQ ⟨abs_nonneg _, huq1⟩ ⟨abs_nonneg _, hup1⟩ hu_gt)
        (abs_nonneg _) (hQpos _).le
    have hprod := mul_lt_mul'' hL hR (mul_nonneg (abs_nonneg _) (hQpos _).le)
      (mul_nonneg (abs_nonneg _) (hQpos _).le)
    linarith
  · have hu_lt : |up| < |uq| := by
      have h1 : |vq| ^ 2 < |vp| ^ 2 := sq_lt_sq.mpr (by rw [abs_of_nonneg (abs_nonneg vq), abs_of_nonneg (abs_nonneg vp)]; exact hgt)
      rw [sq_abs, sq_abs] at h1
      have h2 : |up| ^ 2 < |uq| ^ 2 := by rw [sq_abs, sq_abs]; linarith
      nlinarith [abs_nonneg up, abs_nonneg uq]
    have hL : |vq| * punctureQ |vq| < |vp| * punctureQ |vp| :=
      mul_lt_mul'' hgt (strictMonoOn_punctureQ ⟨abs_nonneg _, hvq1⟩ ⟨abs_nonneg _, hvp1⟩ hgt)
        (abs_nonneg _) (hQpos _).le
    have hR : |up| * punctureQ |up| < |uq| * punctureQ |uq| :=
      mul_lt_mul'' hu_lt (strictMonoOn_punctureQ ⟨abs_nonneg _, hup1⟩ ⟨abs_nonneg _, huq1⟩ hu_lt)
        (abs_nonneg _) (hQpos _).le
    have hprod := mul_lt_mul'' hL hR (mul_nonneg (abs_nonneg _) (hQpos _).le)
      (mul_nonneg (abs_nonneg _) (hQpos _).le)
    linarith

lemma punctureMap_injOn : Set.InjOn punctureMap (Metric.closedBall (0 : Euc 2) 1) := by
  intro p hp q hq heq
  by_cases hp0 : p = 0
  · subst hp0
    by_cases hq0 : q = 0
    · exact hq0.symm
    · simp only [punctureMap, ↓reduceIte, hq0] at heq
      obtain ⟨hs, ht⟩ := stereoInvTorus_injective heq
      have hnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hq_sq : (q 0 / ‖q‖) ^ 2 + (q 1 / ‖q‖) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← norm_sq_vec2, div_self (pow_ne_zero 2 hnorm.ne')]
      have hQ0 : 0 < punctureQ (q 0 / ‖q‖) :=
        punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg (q 1 / ‖q‖)])
      have hQ1 : 0 < punctureQ (q 1 / ‖q‖) :=
        punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg (q 0 / ‖q‖)])
      have h0 : ‖q‖ * (q 0 / ‖q‖) = 0 := (div_eq_zero_iff.mp hs.symm).resolve_right hQ1.ne'
      have h1 : ‖q‖ * (q 1 / ‖q‖) = 0 := (div_eq_zero_iff.mp ht.symm).resolve_right hQ0.ne'
      rw [mul_div_cancel₀ _ hnorm.ne'] at h0 h1
      exact (hq0 (vec2_ext h0 h1)).elim
  · by_cases hq0 : q = 0
    · subst hq0
      simp only [punctureMap, hp0, ↓reduceIte] at heq
      obtain ⟨hs, ht⟩ := stereoInvTorus_injective heq
      have hnorm : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hp_sq : (p 0 / ‖p‖) ^ 2 + (p 1 / ‖p‖) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← norm_sq_vec2, div_self (pow_ne_zero 2 hnorm.ne')]
      have hQ0 : 0 < punctureQ (p 0 / ‖p‖) :=
        punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg (p 1 / ‖p‖)])
      have hQ1 : 0 < punctureQ (p 1 / ‖p‖) :=
        punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg (p 0 / ‖p‖)])
      have h0 : ‖p‖ * (p 0 / ‖p‖) = 0 := (div_eq_zero_iff.mp hs).resolve_right hQ1.ne'
      have h1 : ‖p‖ * (p 1 / ‖p‖) = 0 := (div_eq_zero_iff.mp ht).resolve_right hQ0.ne'
      rw [mul_div_cancel₀ _ hnorm.ne'] at h0 h1
      exact (hp0 (vec2_ext h0 h1)).elim
    · simp only [punctureMap, hp0, hq0, ↓reduceIte] at heq
      obtain ⟨hs, ht⟩ := stereoInvTorus_injective heq
      set rp := ‖p‖
      set rq := ‖q‖
      have hrp : 0 < rp := norm_pos_iff.mpr hp0
      have hrq : 0 < rq := norm_pos_iff.mpr hq0
      set up := p 0 / rp
      set vp := p 1 / rp
      set uq := q 0 / rq
      set vq := q 1 / rq
      have hp_unit : up ^ 2 + vp ^ 2 = 1 := by
        simp only [up, vp, div_pow, ← add_div, ← norm_sq_vec2]
        exact div_self (pow_ne_zero 2 hrp.ne')
      have hq_unit : uq ^ 2 + vq ^ 2 = 1 := by
        simp only [uq, vq, div_pow, ← add_div, ← norm_sq_vec2]
        exact div_self (pow_ne_zero 2 hrq.ne')
      have hQup : 0 < punctureQ up := punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg vp])
      have hQvp : 0 < punctureQ vp := punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg up])
      have hQuq : 0 < punctureQ uq := punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg vq])
      have hQvq : 0 < punctureQ vq := punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg uq])
      have hQeven : ∀ t, punctureQ |t| = punctureQ t := fun t => by
        unfold punctureQ contractionG; rw [sq_abs]
      -- First prove `|up| = |uq|` and `|vp| = |vq|`!
      have hcross : |vp| * punctureQ |vp| * (|uq| * punctureQ |uq|) =
          |vq| * punctureQ |vq| * (|up| * punctureQ |up|) := by
        have hmul : (rp * up / punctureQ vp) * (rq * vq / punctureQ uq) =
            (rq * uq / punctureQ vq) * (rp * vp / punctureQ up) := by
          rw [hs, ht]
        have h1 : rp * rq * (up * vq * (punctureQ up * punctureQ vq)) =
            rp * rq * (uq * vp * (punctureQ uq * punctureQ vp)) := by
          have hdiv : (rp * up * (rq * vq)) / (punctureQ vp * punctureQ uq) =
              (rq * uq * (rp * vp)) / (punctureQ vq * punctureQ up) := by
            simpa [div_mul_div_comm] using hmul
          have hcr := (div_eq_div_iff (mul_ne_zero hQvp.ne' hQuq.ne')
            (mul_ne_zero hQvq.ne' hQup.ne')).mp hdiv
          linarith
        have h2 : up * vq * (punctureQ up * punctureQ vq) =
            uq * vp * (punctureQ uq * punctureQ vp) :=
          mul_left_cancel₀ (mul_ne_zero hrp.ne' hrq.ne') h1
        have h3 := congrArg abs h2
        simp only [abs_mul, abs_of_pos hQup, abs_of_pos hQvp, abs_of_pos hQuq,
          abs_of_pos hQvq] at h3
        rw [← hQeven up, ← hQeven vp, ← hQeven uq, ← hQeven vq] at h3
        linarith
      have hvp_abs : |vp| = |vq| := punctureQ_cross_eq_imp_abs_eq hp_unit hq_unit hcross
      have hup_abs : |up| = |uq| := by
        have hvsq : vp ^ 2 = vq ^ 2 := by rw [← sq_abs vp, ← sq_abs vq, hvp_abs]
        have husq : up ^ 2 = uq ^ 2 := by linarith
        rw [← sq_abs up, ← sq_abs uq] at husq
        nlinarith [abs_nonneg up, abs_nonneg uq]
      have hQvp_eq : punctureQ vp = punctureQ vq := by rw [← hQeven vp, ← hQeven vq, hvp_abs]
      have hQup_eq : punctureQ up = punctureQ uq := by rw [← hQeven up, ← hQeven uq, hup_abs]
      rw [hQvp_eq] at hs
      rw [hQup_eq] at ht
      have hs' : rp * up = rq * uq := (div_left_inj' hQvq.ne').mp hs
      have ht' : rp * vp = rq * vq := (div_left_inj' hQuq.ne').mp ht
      have h0 : p 0 = q 0 := by simpa [up, uq, mul_div_cancel₀ _ hrp.ne', mul_div_cancel₀ _ hrq.ne'] using hs'
      have h1 : p 1 = q 1 := by simpa [vp, vq, mul_div_cancel₀ _ hrp.ne', mul_div_cancel₀ _ hrq.ne'] using ht'
      exact vec2_ext h0 h1

lemma punctureMap_continuousOn : ContinuousOn punctureMap (Metric.closedBall (0 : Euc 2) 1) := by
  intro p hp
  by_cases hp0 : p = 0
  · subst hp0
    -- Continuity at `0`: `|r * u / Q(v)| ≤ 4 * ‖x‖ → 0` and `|r * v / Q(u)| ≤ 4 * ‖x‖ → 0`!
    have hstereo_cont : Continuous (fun z : ℝ × ℝ => stereoInvTorus z.1 z.2) := by
      unfold stereoInvTorus
      have h1 : Continuous (fun z : ℝ × ℝ => 2 * z.1 / (1 + z.1 ^ 2)) :=
        (continuous_const.mul continuous_fst).div
          (continuous_const.add (continuous_fst.pow 2)) fun _ => by positivity
      have h2 : Continuous (fun z : ℝ × ℝ => (1 - z.1 ^ 2) / (1 + z.1 ^ 2)) :=
        (continuous_const.sub (continuous_fst.pow 2)).div
          (continuous_const.add (continuous_fst.pow 2)) fun _ => by positivity
      have h3 : Continuous (fun z : ℝ × ℝ => (1 - z.2 ^ 2) / (1 + z.2 ^ 2)) :=
        (continuous_const.sub (continuous_snd.pow 2)).div
          (continuous_const.add (continuous_snd.pow 2)) fun _ => by positivity
      have h4 : Continuous (fun z : ℝ × ℝ => 2 * z.2 / (1 + z.2 ^ 2)) :=
        (continuous_const.mul continuous_snd).div
          (continuous_const.add (continuous_snd.pow 2)) fun _ => by positivity
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> assumption)
    let gPair : Euc 2 → ℝ × ℝ := fun x =>
      if x = 0 then (0, 0)
      else (‖x‖ * (x 0 / ‖x‖) / punctureQ (x 1 / ‖x‖),
            ‖x‖ * (x 1 / ‖x‖) / punctureQ (x 0 / ‖x‖))
    have hcomp : punctureMap = fun x => stereoInvTorus (gPair x).1 (gPair x).2 := by
      funext x; unfold punctureMap gPair; split_ifs <;> rfl
    rw [hcomp]
    have hg_tendsto : Tendsto gPair (𝓝[Metric.closedBall (0 : Euc 2) 1] 0) (𝓝 (0, 0)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : Euc 2) (by positivity : (0 : ℝ) < ε / 8))] with x hx
      have hx_norm : ‖x‖ < ε / 8 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      by_cases hx0 : x = 0
      · simp [gPair, hx0, hε]
      · simp only [gPair, hx0, ↓reduceIte]
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hQ0 : 1 / 4 < punctureQ (x 0 / ‖x‖) := punctureQ_ge_half_of_sq_le_one _
        have hQ1 : 1 / 4 < punctureQ (x 1 / ‖x‖) := punctureQ_ge_half_of_sq_le_one _
        have hx0_le : |x 0| ≤ ‖x‖ := by
          have : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by rw [norm_sq_vec2]; linarith [sq_nonneg (x 1)]
          nlinarith [sq_abs (x 0), abs_nonneg (x 0), norm_nonneg x]
        have hx1_le : |x 1| ≤ ‖x‖ := by
          have : x 1 ^ 2 ≤ ‖x‖ ^ 2 := by rw [norm_sq_vec2]; linarith [sq_nonneg (x 0)]
          nlinarith [sq_abs (x 1), abs_nonneg (x 1), norm_nonneg x]
        have h1 : |‖x‖ * (x 0 / ‖x‖) / punctureQ (x 1 / ‖x‖)| < ε := by
          rw [mul_div_cancel₀ _ hpos.ne', abs_div, abs_of_pos (by linarith : 0 < punctureQ (x 1 / ‖x‖))]
          rw [div_lt_iff₀ (by linarith : 0 < punctureQ (x 1 / ‖x‖))]
          nlinarith
        have h2 : |‖x‖ * (x 1 / ‖x‖) / punctureQ (x 0 / ‖x‖)| < ε := by
          rw [mul_div_cancel₀ _ hpos.ne', abs_div, abs_of_pos (by linarith : 0 < punctureQ (x 0 / ‖x‖))]
          rw [div_lt_iff₀ (by linarith : 0 < punctureQ (x 0 / ‖x‖))]
          nlinarith
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        exact ⟨h1, h2⟩
    have hg0 : gPair 0 = (0, 0) := by simp [gPair]
    exact (hstereo_cont.continuousAt.tendsto.comp (by rwa [hg0]))
  · -- Away from `0`, `punctureMap` is a smooth/continuous algebraic expression!
    have hopen : IsOpen ({0}ᶜ : Set (Euc 2)) := isOpen_compl_singleton
    have hcont_at : ContinuousAt
        (fun x : Euc 2 => stereoInvTorus (‖x‖ * (x 0 / ‖x‖) / punctureQ (x 1 / ‖x‖))
          (‖x‖ * (x 1 / ‖x‖) / punctureQ (x 0 / ‖x‖))) p := by
      have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hunit : (p 0 / ‖p‖) ^ 2 + (p 1 / ‖p‖) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← norm_sq_vec2, div_self (pow_ne_zero 2 hpos.ne')]
      have hQ0 : punctureQ (p 0 / ‖p‖) ≠ 0 :=
        (punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg (p 1 / ‖p‖)])).ne'
      have hQ1 : punctureQ (p 1 / ‖p‖) ≠ 0 :=
        (punctureQ_pos_of_sq_le_one (by nlinarith [sq_nonneg (p 0 / ‖p‖)])).ne'
      have hcQ : Continuous punctureQ :=
        (contractionG_contDiff.continuous.add (continuous_pow 2)).sub continuous_const
      have hcu : ContinuousAt (fun x : Euc 2 => x 0 / ‖x‖) p :=
        ((coord_contDiff (k := 0) 0).continuous.continuousAt).div
          continuous_norm.continuousAt hpos.ne'
      have hcv : ContinuousAt (fun x : Euc 2 => x 1 / ‖x‖) p :=
        ((coord_contDiff (k := 0) 1).continuous.continuousAt).div
          continuous_norm.continuousAt hpos.ne'
      have hcs : ContinuousAt (fun x : Euc 2 => ‖x‖ * (x 0 / ‖x‖) / punctureQ (x 1 / ‖x‖)) p :=
        (continuous_norm.continuousAt.mul hcu).div (hcQ.continuousAt.comp hcv) hQ1
      have hct : ContinuousAt (fun x : Euc 2 => ‖x‖ * (x 1 / ‖x‖) / punctureQ (x 0 / ‖x‖)) p :=
        (continuous_norm.continuousAt.mul hcv).div (hcQ.continuousAt.comp hcu) hQ0
      have hstereo : Continuous (fun z : ℝ × ℝ => stereoInvTorus z.1 z.2) := by
        unfold stereoInvTorus
        exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
          (continuous_pi fun i => by
            fin_cases i
            · exact (continuous_const.mul continuous_fst).div
                (continuous_const.add (continuous_fst.pow 2)) fun _ => by positivity
            · exact (continuous_const.sub (continuous_fst.pow 2)).div
                (continuous_const.add (continuous_fst.pow 2)) fun _ => by positivity
            · exact (continuous_const.sub (continuous_snd.pow 2)).div
                (continuous_const.add (continuous_snd.pow 2)) fun _ => by positivity
            · exact (continuous_const.mul continuous_snd).div
                (continuous_const.add (continuous_snd.pow 2)) fun _ => by positivity)
      exact hstereo.continuousAt.comp (hcs.prodMk hct)
    have hev : punctureMap =ᶠ[𝓝 p]
        (fun x : Euc 2 => stereoInvTorus (‖x‖ * (x 0 / ‖x‖) / punctureQ (x 1 / ‖x‖))
          (‖x‖ * (x 1 / ‖x‖) / punctureQ (x 0 / ‖x‖))) := by
      filter_upwards [hopen.mem_nhds hp0] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      simp [punctureMap, hx0]
    exact (hcont_at.congr hev.symm).continuousWithinAt

/-- **Model Capped Surface `T² \ D² ∪ C_a ∪ C_b` in `ℝ⁴` (BKKPR §15.3)**:
Bundles the punctured Clifford torus `body = T² \ int(D²)`, its boundary circle `bdry = ∂(T² \ D²)`,
the removed puncture embedding `puncture`, and the two dual meridional caps `capA, capB` meeting
uniquely at `corePt ∈ body`. -/
structure ModelCappedSurface4D where
  torus : Set (Euc 4)
  puncture : Euc 2 → Euc 4
  puncture_emb : Topology.IsEmbedding ((Metric.closedBall (0 : Euc 2) 1).domRestrict puncture)
  body : Set (Euc 4)
  bdry : Set (Euc 4)
  capA : Set (Euc 4)
  capB : Set (Euc 4)
  corePt : Euc 4
  hbody_eq : body = torus \ (puncture '' Metric.ball (0 : Euc 2) 1)
  hbdry_eq : bdry = puncture '' Metric.sphere (0 : Euc 2) 1
  hbdry_sub : bdry ⊆ body
  hcapA_capB : capA ∩ capB = {corePt}
  hcore_mem : corePt ∈ body
  hcaps_disj_puncture : Disjoint (capA ∪ capB) (puncture '' Metric.closedBall (0 : Euc 2) 1)

/-- The canonical explicit 4D model capped surface in `ℝ⁴`. -/
noncomputable def modelCappedSurface4D : ModelCappedSurface4D where
  torus := modelCliffordTorus
  puncture := punctureMap
  puncture_emb := by
    have : CompactSpace (Metric.closedBall (0 : Euc 2) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (punctureMap_continuousOn.domRestrict.isClosedEmbedding
      (Set.injOn_iff_injective.mp punctureMap_injOn)).isEmbedding
  body := modelCliffordTorus \ (punctureMap '' Metric.ball (0 : Euc 2) 1)
  bdry := punctureMap '' Metric.sphere (0 : Euc 2) 1
  capA := modelCapA
  capB := modelCapB
  corePt := modelCorePt
  hbody_eq := rfl
  hbdry_eq := rfl
  hbdry_sub := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨punctureMap_mem_torus p, ?_⟩
    rintro ⟨q, hq, hqp⟩
    have hpq : q = p :=
      punctureMap_injOn (Metric.ball_subset_closedBall hq) (Metric.sphere_subset_closedBall hp) hqp
    subst hpq
    have hlt : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    have heq : ‖q‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    linarith
  hcapA_capB := modelCapA_inter_capB
  hcore_mem := by
    refine ⟨modelCorePt_mem_cliffordTorus, ?_⟩
    rintro ⟨p, _, hp⟩
    exact punctureMap_disjoint_caps p (hp ▸ Or.inl (by simp [modelCapA, modelCorePt]))
  hcaps_disj_puncture := by
    rw [Set.disjoint_right]
    rintro _ ⟨p, _, rfl⟩
    exact punctureMap_disjoint_caps p

/-! #### Exact Dual-Plane Intersections of `contractionDiscEmb` -/

private lemma det_dualA_matrix (a b c : ℝ) :
    Matrix.det (Matrix.of ![![a, 0, 0, 0], ![0, b, 0, 0], ![0, 0, 1, 0], ![0, c, 0, 1]] :
      Matrix (Fin 4) (Fin 4) ℝ) = a * b := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]

private lemma det_dualB_matrix (a b c : ℝ) :
    Matrix.det (Matrix.of ![![c, 0, 1, 0], ![0, 0, 0, 1], ![b, 0, 0, 0], ![0, a, 0, 0]] :
      Matrix (Fin 4) (Fin 4) ℝ) = a * b := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  ring

/-- `contractionDiscEmb` intersects `dualPlaneA` at exactly `vec2 0 (1/2)` (sign `+1`) and
`vec2 0 (-1/2)` (sign `-1`). -/
lemma contractionDiscEmb_inter_dualPlaneA :
    {p : Euc 2 | contractionDiscEmb p ∈ dualPlaneA} = {vec2 0 (1 / 2), vec2 0 (-1 / 2)} ∧
    transverseSign (rfl : 2 + 2 = 4) contractionDiscEmb paramDualA
      (vec2 0 (1 / 2)) (vec2 (contractionH 0) (1 / (2 * contractionG 0))) = 1 ∧
    transverseSign (rfl : 2 + 2 = 4) contractionDiscEmb paramDualA
      (vec2 0 (-1 / 2)) (vec2 (contractionH 0) (-1 / (2 * contractionG 0))) = -1 := by
  have hset : {p : Euc 2 | contractionDiscEmb p ∈ dualPlaneA} =
      {vec2 0 (1 / 2), vec2 0 (-1 / 2)} := by
    ext p
    simp only [Set.mem_ofPred_eq, dualPlaneA, contractionDiscEmb, vec4_zero, vec4_one,
      contractionH, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h1⟩
      have hp0 : p 0 = 0 := (div_eq_zero_iff.mp h0).resolve_right (contractionG_pos _).ne'
      have hp1sq : p 1 ^ 2 - 1 / 4 = 0 :=
        (div_eq_zero_iff.mp h1).resolve_right (Real.sqrt_pos.mpr (contractionD_pos _)).ne'
      have hp1 : p 1 = 1 / 2 ∨ p 1 = -1 / 2 := by
        have : p 1 ^ 2 = (1 / 2 : ℝ) ^ 2 := by linarith
        simpa [neg_div] using sq_eq_sq_iff_eq_or_eq_neg.mp this
      rcases hp1 with h | h
      · left; exact vec2_ext hp0 h
      · right; exact vec2_ext hp0 h
    · rintro (rfl | rfl) <;> norm_num
  have hdet_at : ∀ v₀ : ℝ, ∀ y : Euc 2,
      LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) contractionDiscEmb paramDualA
        (vec2 0 v₀) y).toLinearMap =
        (contractionG v₀)⁻¹ * (2 * v₀ * (7 / 8 - v₀ ^ 2 / 2) / contractionG v₀ ^ 3) := by
    intro v₀ y
    have hf1 : DifferentiableAt ℝ contractionDiscEmb (vec2 0 v₀) :=
      contractionDiscEmb_contDiff.differentiable (by simp) _
    have hf2 : DifferentiableAt ℝ paramDualA y :=
      (contDiff_vec4 (k := 1) contDiff_const contDiff_const (coord_contDiff 0)
        (coord_contDiff 1)).differentiable one_ne_zero _
    rw [det_transverseDiffMap_eq_matrix_det hf1 hf2]
    have hdu : HasDerivAt (fun t => contractionDiscEmb (vec2 t v₀))
        (vec4 (contractionG v₀)⁻¹ 0 0 0) 0 := by
      have hfun : (fun t => contractionDiscEmb (vec2 t v₀)) =
          fun t => vec4 (t / contractionG v₀) (contractionH (v₀ ^ 2))
            (contractionH (t ^ 2)) (v₀ / contractionG t) := by funext t; rfl
      rw [hfun]
      refine hasDerivAt_vec4 ?_ (hasDerivAt_const (0 : ℝ) (contractionH (v₀ ^ 2))) ?_ ?_
      · simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const (contractionG v₀)⁻¹
      · simpa using hasDerivAt_contractionH_sq 0
      · simpa [div_eq_mul_inv] using (hasDerivAt_inv_contractionG 0).const_mul v₀
    have hdv : HasDerivAt (fun t => contractionDiscEmb (vec2 0 t))
        (vec4 0 (2 * v₀ * (7 / 8 - v₀ ^ 2 / 2) / contractionG v₀ ^ 3) 0 (contractionG 0)⁻¹) v₀ := by
      have hfun : (fun t => contractionDiscEmb (vec2 0 t)) =
          fun t => vec4 (0 / contractionG t) (contractionH (t ^ 2))
            (contractionH ((0 : ℝ) ^ 2)) (t / contractionG 0) := by funext t; rfl
      rw [hfun]
      refine hasDerivAt_vec4 ?_ (hasDerivAt_contractionH_sq v₀)
        (hasDerivAt_const v₀ (contractionH ((0 : ℝ) ^ 2))) ?_
      · simpa using hasDerivAt_const v₀ (0 : ℝ)
      · simpa [div_eq_mul_inv] using (hasDerivAt_id v₀).mul_const (contractionG 0)⁻¹
    have hdA0 : HasDerivAt (fun t => paramDualA (vec2 t (y 1))) (vec4 0 0 1 0) (y 0) :=
      hasDerivAt_vec4 (hasDerivAt_const _ 0) (hasDerivAt_const _ 0)
        (hasDerivAt_id _) (hasDerivAt_const _ _)
    have hdA1 : HasDerivAt (fun t => paramDualA (vec2 (y 0) t)) (vec4 0 0 0 1) (y 1) :=
      hasDerivAt_vec4 (hasDerivAt_const _ 0) (hasDerivAt_const _ 0)
        (hasDerivAt_const _ _) (hasDerivAt_id _)
    have hmat : (Matrix.of fun i j : Fin 4 =>
          match j with
          | 0 => deriv (fun t => contractionDiscEmb (vec2 t (vec2 0 v₀ 1))) (vec2 0 v₀ 0) i
          | 1 => deriv (fun t => contractionDiscEmb (vec2 (vec2 0 v₀ 0) t)) (vec2 0 v₀ 1) i
          | 2 => deriv (fun t => paramDualA (vec2 t (y 1))) (y 0) i
          | 3 => deriv (fun t => paramDualA (vec2 (y 0) t)) (y 1) i) =
        Matrix.of ![![(contractionG v₀)⁻¹, 0, 0, 0],
          ![0, 2 * v₀ * (7 / 8 - v₀ ^ 2 / 2) / contractionG v₀ ^ 3, 0, 0],
          ![0, 0, 1, 0],
          ![0, (contractionG 0)⁻¹, 0, 1]] := by
      ext i j
      fin_cases j <;> fin_cases i <;>
        simp [hdu.deriv, hdv.deriv, hdA0.deriv, hdA1.deriv]
    rw [hmat, det_dualA_matrix]
  refine ⟨hset, ?_, ?_⟩
  · unfold transverseSign
    rw [hdet_at (1 / 2) _]
    have hpos : 0 < (contractionG (1 / 2))⁻¹ *
        (2 * (1 / 2) * (7 / 8 - (1 / 2) ^ 2 / 2) / contractionG (1 / 2) ^ 3) := by
      have hg := contractionG_pos (1 / 2)
      positivity
    rw [ite_eq_left hpos]
  · unfold transverseSign
    rw [hdet_at (-1 / 2) _]
    have hneg : (contractionG (-1 / 2))⁻¹ *
        (2 * (-1 / 2) * (7 / 8 - (-1 / 2) ^ 2 / 2) / contractionG (-1 / 2) ^ 3) < 0 := by
      have hg := contractionG_pos (-1 / 2)
      have h1 : 0 < (contractionG (-1 / 2))⁻¹ := inv_pos.mpr hg
      have h2 : 0 < contractionG (-1 / 2) ^ 3 := pow_pos hg 3
      have h3 : 2 * (-1 / 2 : ℝ) * (7 / 8 - (-1 / 2) ^ 2 / 2) < 0 := by norm_num
      exact mul_neg_of_pos_of_neg h1 (div_neg_of_neg_of_pos h3 h2)
    rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg]

/-- `contractionDiscEmb` intersects `dualPlaneB` at exactly `vec2 (1/2) 0` (sign `+1`) and
`vec2 (-1/2) 0` (sign `-1`). -/
lemma contractionDiscEmb_inter_dualPlaneB :
    {p : Euc 2 | contractionDiscEmb p ∈ dualPlaneB} = {vec2 (1 / 2) 0, vec2 (-1 / 2) 0} ∧
    transverseSign (rfl : 2 + 2 = 4) contractionDiscEmb paramDualB
      (vec2 (1 / 2) 0) (vec2 (1 / (2 * contractionG 0)) (contractionH 0)) = 1 ∧
    transverseSign (rfl : 2 + 2 = 4) contractionDiscEmb paramDualB
      (vec2 (-1 / 2) 0) (vec2 (-1 / (2 * contractionG 0)) (contractionH 0)) = -1 := by
  have hset : {p : Euc 2 | contractionDiscEmb p ∈ dualPlaneB} =
      {vec2 (1 / 2) 0, vec2 (-1 / 2) 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, dualPlaneB, contractionDiscEmb, vec4_two, vec4_three,
      contractionH, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h2, h3⟩
      have hp1 : p 1 = 0 := (div_eq_zero_iff.mp h3).resolve_right (contractionG_pos _).ne'
      have hp0sq : p 0 ^ 2 - 1 / 4 = 0 :=
        (div_eq_zero_iff.mp h2).resolve_right (Real.sqrt_pos.mpr (contractionD_pos _)).ne'
      have hp0 : p 0 = 1 / 2 ∨ p 0 = -1 / 2 := by
        have : p 0 ^ 2 = (1 / 2 : ℝ) ^ 2 := by linarith
        simpa [neg_div] using sq_eq_sq_iff_eq_or_eq_neg.mp this
      rcases hp0 with h | h
      · left; exact vec2_ext h hp1
      · right; exact vec2_ext h hp1
    · rintro (rfl | rfl) <;> norm_num
  have hdet_at : ∀ u₀ : ℝ, ∀ y : Euc 2,
      LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) contractionDiscEmb paramDualB
        (vec2 u₀ 0) y).toLinearMap =
        (contractionG u₀)⁻¹ * (2 * u₀ * (7 / 8 - u₀ ^ 2 / 2) / contractionG u₀ ^ 3) := by
    intro u₀ y
    have hf1 : DifferentiableAt ℝ contractionDiscEmb (vec2 u₀ 0) :=
      contractionDiscEmb_contDiff.differentiable (by simp) _
    have hf2 : DifferentiableAt ℝ paramDualB y :=
      (contDiff_vec4 (k := 1) (coord_contDiff 0) (coord_contDiff 1) contDiff_const
        contDiff_const).differentiable one_ne_zero _
    rw [det_transverseDiffMap_eq_matrix_det hf1 hf2]
    have hdu : HasDerivAt (fun t => contractionDiscEmb (vec2 t 0))
        (vec4 (contractionG 0)⁻¹ 0 (2 * u₀ * (7 / 8 - u₀ ^ 2 / 2) / contractionG u₀ ^ 3) 0) u₀ := by
      have hfun : (fun t => contractionDiscEmb (vec2 t 0)) =
          fun t => vec4 (t / contractionG 0) (contractionH ((0 : ℝ) ^ 2))
            (contractionH (t ^ 2)) (0 / contractionG t) := by funext t; rfl
      rw [hfun]
      refine hasDerivAt_vec4 ?_ (hasDerivAt_const u₀ (contractionH ((0 : ℝ) ^ 2)))
        (hasDerivAt_contractionH_sq u₀) ?_
      · simpa [div_eq_mul_inv] using (hasDerivAt_id u₀).mul_const (contractionG 0)⁻¹
      · simpa using hasDerivAt_const u₀ (0 : ℝ)
    have hdv : HasDerivAt (fun t => contractionDiscEmb (vec2 u₀ t))
        (vec4 0 0 0 (contractionG u₀)⁻¹) 0 := by
      have hfun : (fun t => contractionDiscEmb (vec2 u₀ t)) =
          fun t => vec4 (u₀ / contractionG t) (contractionH (t ^ 2))
            (contractionH (u₀ ^ 2)) (t / contractionG u₀) := by funext t; rfl
      rw [hfun]
      refine hasDerivAt_vec4 ?_ ?_ (hasDerivAt_const (0 : ℝ) (contractionH (u₀ ^ 2))) ?_
      · simpa [div_eq_mul_inv] using (hasDerivAt_inv_contractionG 0).const_mul u₀
      · simpa using hasDerivAt_contractionH_sq 0
      · simpa [div_eq_mul_inv] using (hasDerivAt_id (0 : ℝ)).mul_const (contractionG u₀)⁻¹
    have hdB0 : HasDerivAt (fun t => paramDualB (vec2 t (y 1))) (vec4 1 0 0 0) (y 0) :=
      hasDerivAt_vec4 (hasDerivAt_id _) (hasDerivAt_const _ _)
        (hasDerivAt_const _ 0) (hasDerivAt_const _ 0)
    have hdB1 : HasDerivAt (fun t => paramDualB (vec2 (y 0) t)) (vec4 0 1 0 0) (y 1) :=
      hasDerivAt_vec4 (hasDerivAt_const _ _) (hasDerivAt_id _)
        (hasDerivAt_const _ 0) (hasDerivAt_const _ 0)
    have hmat : (Matrix.of fun i j : Fin 4 =>
          match j with
          | 0 => deriv (fun t => contractionDiscEmb (vec2 t (vec2 u₀ 0 1))) (vec2 u₀ 0 0) i
          | 1 => deriv (fun t => contractionDiscEmb (vec2 (vec2 u₀ 0 0) t)) (vec2 u₀ 0 1) i
          | 2 => deriv (fun t => paramDualB (vec2 t (y 1))) (y 0) i
          | 3 => deriv (fun t => paramDualB (vec2 (y 0) t)) (y 1) i) =
        Matrix.of ![![(contractionG 0)⁻¹, 0, 1, 0],
          ![0, 0, 0, 1],
          ![2 * u₀ * (7 / 8 - u₀ ^ 2 / 2) / contractionG u₀ ^ 3, 0, 0, 0],
          ![0, (contractionG u₀)⁻¹, 0, 0]] := by
      ext i j
      fin_cases j <;> fin_cases i <;>
        simp [hdu.deriv, hdv.deriv, hdB0.deriv, hdB1.deriv]
    rw [hmat, det_dualB_matrix]
  refine ⟨hset, ?_, ?_⟩
  · unfold transverseSign
    rw [hdet_at (1 / 2) _]
    have hpos : 0 < (contractionG (1 / 2))⁻¹ *
        (2 * (1 / 2) * (7 / 8 - (1 / 2) ^ 2 / 2) / contractionG (1 / 2) ^ 3) := by
      have hg := contractionG_pos (1 / 2); positivity
    rw [ite_eq_left hpos]
  · unfold transverseSign
    rw [hdet_at (-1 / 2) _]
    have hneg : (contractionG (-1 / 2))⁻¹ *
        (2 * (-1 / 2) * (7 / 8 - (-1 / 2) ^ 2 / 2) / contractionG (-1 / 2) ^ 3) < 0 := by
      have hg := contractionG_pos (-1 / 2)
      have h1 : 0 < (contractionG (-1 / 2))⁻¹ := inv_pos.mpr hg
      have h2 : 0 < contractionG (-1 / 2) ^ 3 := pow_pos hg 3
      have h3 : 2 * (-1 / 2 : ℝ) * (7 / 8 - (-1 / 2) ^ 2 / 2) < 0 := by norm_num
      exact mul_neg_of_pos_of_neg h1 (div_neg_of_neg_of_pos h3 h2)
    rw [ite_eq_right (not_lt.mpr hneg.le), ite_eq_left hneg]

/-! #### Explicit Smooth Immersed Symmetric Contraction Disc `contractionDiscImm` -/

/-- Scale parameter `δ = 1/20` for local kinks on the two parallel cap copies inside `D²`. -/
noncomputable def contrDelta : ℝ := 1 / 20

/-- Smooth localizing cutoff in `u` equal to `1` on `|u| ≤ 3δ` and `0` on `|u| ≥ 4δ`. -/
noncomputable def flatBeta (u : ℝ) : ℝ :=
  Real.smoothTransition (16 - (u / contrDelta) ^ 2)

/-- Smooth localizing cutoff in `v` equal to `1` on `|v ± 1/2| ≤ 3δ` and `0` outside `|v ± 1/2| < 4δ`. -/
noncomputable def flatGamma (v : ℝ) : ℝ :=
  Real.smoothTransition (16 - ((v - 1 / 2) / contrDelta) ^ 2) +
  Real.smoothTransition (16 - ((v + 1 / 2) / contrDelta) ^ 2)

/-- Flattened `u²`-coordinate equal to `0` on the two `3δ`-boxes around `(0, ±1/2)` and equal to
`u²` outside the two `4δ`-boxes. -/
noncomputable def sFlat (u v : ℝ) : ℝ := u ^ 2 * (1 - flatBeta u * flatGamma v)

/-- Flattened radial factor `√(contractionD (sFlat u v))`. -/
noncomputable def gFlat (u v : ℝ) : ℝ := Real.sqrt (contractionD (sFlat u v))

/-- Local `v`-cutoff around `v = +1/2`. -/
noncomputable def contrGammaPos (v : ℝ) : ℝ := kinkGamma ((v - 1 / 2) / contrDelta)

/-- Local `v`-cutoff around `v = -1/2`. -/
noncomputable def contrGammaNeg (v : ℝ) : ℝ := kinkGamma ((v + 1 / 2) / contrDelta)

/-- Combined `v`-cutoff `Γ₊(v) + Γ₋(v)` around `v = ±1/2`. -/
noncomputable def contrGamma (v : ℝ) : ℝ := contrGammaPos v + contrGammaNeg v

/-- **Explicit `C^∞` Immersed Symmetric Contraction Disc `contractionDiscImm : Euc 2 → Euc 4`**:
Agrees identically with `contractionDiscEmb` near `sphere 0 1` (hence has the exact same boundary
`∂(T² \ D²)`), is a `C^∞` immersion everywhere on `closedBall 0 1`, and models symmetric contraction
of an immersed cap (carrying one self-intersection), yielding an exact opposite-sign pair of
transverse double points: one `+1` at `(±δ, 1/2)` and one `-1` at `(±δ, -1/2)`! -/
noncomputable def contractionDiscImm (p : Euc 2) : Euc 4 :=
  let u := p 0
  let v := p 1
  vec4
    (u / contractionG v * (1 - 2 * kinkAlpha (u / contrDelta) * contrGamma v))
    (contractionH (v ^ 2))
    (contractionH (sFlat u v) +
      (v - 1 / 2) * (u / contrDelta) * kinkEta (u / contrDelta) * contrGammaPos v +
      (v + 1 / 2) * (u / contrDelta) * kinkEta (u / contrDelta) * contrGammaNeg v)
    (v / gFlat u v +
      (1 / 20) * (1 - (u / contrDelta) ^ 2) * kinkAlpha (u / contrDelta) * contrGamma v)

/-- Double-point preimages on the positive (`C_a^+`) and negative (`C_a^-`) cap sheets. -/
noncomputable def contrImmPosA : Euc 2 := vec2 contrDelta (1 / 2)
noncomputable def contrImmPosB : Euc 2 := vec2 (-contrDelta) (1 / 2)
noncomputable def contrImmNegA : Euc 2 := vec2 contrDelta (-1 / 2)
noncomputable def contrImmNegB : Euc 2 := vec2 (-contrDelta) (-1 / 2)

lemma flatBeta_nonneg (u : ℝ) : 0 ≤ flatBeta u := Real.smoothTransition.nonneg _
lemma flatBeta_le_one (u : ℝ) : flatBeta u ≤ 1 := Real.smoothTransition.le_one _

lemma flatBeta_eq_one_of_abs_le {u : ℝ} (hu : |u| ≤ 3 * contrDelta) : flatBeta u = 1 := by
  unfold flatBeta
  have hsq : (u / contrDelta) ^ 2 ≤ 9 := by
    have h : |u / contrDelta| ≤ 3 := by
      rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      rw [div_le_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      linarith
    nlinarith [sq_abs (u / contrDelta), abs_nonneg (u / contrDelta)]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma flatBeta_eq_zero_of_abs_ge {u : ℝ} (hu : 4 * contrDelta ≤ |u|) : flatBeta u = 0 := by
  unfold flatBeta
  have hsq : 16 ≤ (u / contrDelta) ^ 2 := by
    have h : 4 ≤ |u / contrDelta| := by
      rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      rw [le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      linarith
    nlinarith [sq_abs (u / contrDelta), abs_nonneg (u / contrDelta)]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma flatGamma_nonneg (v : ℝ) : 0 ≤ flatGamma v :=
  add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma flatGamma_le_one (v : ℝ) : flatGamma v ≤ 1 := by
  unfold flatGamma
  by_cases hp : |v - 1 / 2| < 4 * contrDelta
  · have hn : 4 * contrDelta ≤ |v + 1 / 2| := by
      rw [abs_lt] at hp; rw [le_abs]; left; norm_num [contrDelta] at hp ⊢; linarith
    have hsq : 16 ≤ ((v + 1 / 2) / contrDelta) ^ 2 := by
      have h : 4 ≤ |(v + 1 / 2) / contrDelta| := by
        rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
          le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
        linarith
      nlinarith [sq_abs ((v + 1 / 2) / contrDelta), abs_nonneg ((v + 1 / 2) / contrDelta)]
    have hz : Real.smoothTransition (16 - ((v + 1 / 2) / contrDelta) ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, add_zero]
    exact Real.smoothTransition.le_one _
  · push Not at hp
    have hsq : 16 ≤ ((v - 1 / 2) / contrDelta) ^ 2 := by
      have h : 4 ≤ |(v - 1 / 2) / contrDelta| := by
        rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
          le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
        linarith
      nlinarith [sq_abs ((v - 1 / 2) / contrDelta), abs_nonneg ((v - 1 / 2) / contrDelta)]
    have hz : Real.smoothTransition (16 - ((v - 1 / 2) / contrDelta) ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, zero_add]
    exact Real.smoothTransition.le_one _

lemma flatGamma_eq_one_of_pos_box {v : ℝ} (hv : |v - 1 / 2| ≤ 3 * contrDelta) : flatGamma v = 1 := by
  unfold flatGamma
  have h1 : ((v - 1 / 2) / contrDelta) ^ 2 ≤ 9 := by
    have h : |(v - 1 / 2) / contrDelta| ≤ 3 := by
      rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
        div_le_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      linarith
    nlinarith [sq_abs ((v - 1 / 2) / contrDelta), abs_nonneg ((v - 1 / 2) / contrDelta)]
  have h2 : 16 ≤ ((v + 1 / 2) / contrDelta) ^ 2 := by
    rw [abs_le] at hv
    have h : 4 ≤ (v + 1 / 2) / contrDelta := by
      rw [le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      norm_num [contrDelta] at *; linarith
    nlinarith
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

lemma flatGamma_eq_one_of_neg_box {v : ℝ} (hv : |v + 1 / 2| ≤ 3 * contrDelta) : flatGamma v = 1 := by
  unfold flatGamma
  have h1 : 16 ≤ ((v - 1 / 2) / contrDelta) ^ 2 := by
    rw [abs_le] at hv
    have h : (v - 1 / 2) / contrDelta ≤ -4 := by
      rw [div_le_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      norm_num [contrDelta] at *; linarith
    nlinarith
  have h2 : ((v + 1 / 2) / contrDelta) ^ 2 ≤ 9 := by
    have h : |(v + 1 / 2) / contrDelta| ≤ 3 := by
      rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
        div_le_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      linarith
    nlinarith [sq_abs ((v + 1 / 2) / contrDelta), abs_nonneg ((v + 1 / 2) / contrDelta)]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), zero_add]

lemma flatGamma_eq_zero_outside {v : ℝ}
    (hp : 4 * contrDelta ≤ |v - 1 / 2|) (hn : 4 * contrDelta ≤ |v + 1 / 2|) :
    flatGamma v = 0 := by
  unfold flatGamma
  have h1 : 16 ≤ ((v - 1 / 2) / contrDelta) ^ 2 := by
    have h : 4 ≤ |(v - 1 / 2) / contrDelta| := by
      rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
        le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      linarith
    nlinarith [sq_abs ((v - 1 / 2) / contrDelta), abs_nonneg ((v - 1 / 2) / contrDelta)]
  have h2 : 16 ≤ ((v + 1 / 2) / contrDelta) ^ 2 := by
    have h : 4 ≤ |(v + 1 / 2) / contrDelta| := by
      rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
        le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
      linarith
    nlinarith [sq_abs ((v + 1 / 2) / contrDelta), abs_nonneg ((v + 1 / 2) / contrDelta)]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

lemma contrGammaPos_eq_zero_of_abs_ge {v : ℝ} (hv : 2 * contrDelta ≤ |v - 1 / 2|) :
    contrGammaPos v = 0 := by
  unfold contrGammaPos
  apply kinkGamma_eq_zero_of_sq_ge
  have h : 2 ≤ |(v - 1 / 2) / contrDelta| := by
    rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
      le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
    linarith
  nlinarith [sq_abs ((v - 1 / 2) / contrDelta), abs_nonneg ((v - 1 / 2) / contrDelta)]

lemma contrGammaNeg_eq_zero_of_abs_ge {v : ℝ} (hv : 2 * contrDelta ≤ |v + 1 / 2|) :
    contrGammaNeg v = 0 := by
  unfold contrGammaNeg
  apply kinkGamma_eq_zero_of_sq_ge
  have h : 2 ≤ |(v + 1 / 2) / contrDelta| := by
    rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
      le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
    linarith
  nlinarith [sq_abs ((v + 1 / 2) / contrDelta), abs_nonneg ((v + 1 / 2) / contrDelta)]

lemma contrGammaPos_le_one (v : ℝ) : contrGammaPos v ≤ 1 := kinkGamma_le_one _
lemma contrGammaPos_nonneg (v : ℝ) : 0 ≤ contrGammaPos v := kinkGamma_nonneg _
lemma contrGammaNeg_le_one (v : ℝ) : contrGammaNeg v ≤ 1 := kinkGamma_le_one _
lemma contrGammaNeg_nonneg (v : ℝ) : 0 ≤ contrGammaNeg v := kinkGamma_nonneg _

lemma contrGamma_nonneg (v : ℝ) : 0 ≤ contrGamma v :=
  add_nonneg (contrGammaPos_nonneg v) (contrGammaNeg_nonneg v)

lemma contrGamma_le_one (v : ℝ) : contrGamma v ≤ 1 := by
  unfold contrGamma
  by_cases hp : |v - 1 / 2| < 2 * contrDelta
  · have hn : 2 * contrDelta ≤ |v + 1 / 2| := by
      rw [abs_lt] at hp; rw [le_abs]; left; norm_num [contrDelta] at *; linarith
    rw [contrGammaNeg_eq_zero_of_abs_ge hn, add_zero]
    exact contrGammaPos_le_one v
  · push Not at hp
    rw [contrGammaPos_eq_zero_of_abs_ge hp, zero_add]
    exact contrGammaNeg_le_one v

lemma sFlat_nonneg (u v : ℝ) : 0 ≤ sFlat u v := by
  unfold sFlat
  have h1 := flatBeta_le_one u
  have h2 := flatGamma_le_one v
  have h3 := flatBeta_nonneg u
  have h4 := flatGamma_nonneg v
  have hprod : flatBeta u * flatGamma v ≤ 1 := by nlinarith
  exact mul_nonneg (sq_nonneg u) (by linarith)

lemma sFlat_le_sq (u v : ℝ) : sFlat u v ≤ u ^ 2 := by
  unfold sFlat
  have h := mul_nonneg (flatBeta_nonneg u) (flatGamma_nonneg v)
  nlinarith [sq_nonneg u]

lemma gFlat_pos (u v : ℝ) : 0 < gFlat u v :=
  Real.sqrt_pos.mpr (contractionD_pos _)

lemma contractionDiscImm_contDiff : ContDiff ℝ ∞ contractionDiscImm := by
  unfold contractionDiscImm
  have hu : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := coord_contDiff 0
  have hv : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := coord_contDiff 1
  have hα : ContDiff ℝ ∞ (fun p : Euc 2 => kinkAlpha (p 0 / contrDelta)) :=
    kinkAlpha_contDiff.comp (hu.div_const contrDelta)
  have hη : ContDiff ℝ ∞ (fun p : Euc 2 => kinkEta (p 0 / contrDelta)) :=
    kinkEta_contDiff.comp (hu.div_const contrDelta)
  have hΓp : ContDiff ℝ ∞ (fun p : Euc 2 => contrGammaPos (p 1)) :=
    kinkGamma_contDiff.comp ((hv.sub contDiff_const).div_const contrDelta)
  have hΓn : ContDiff ℝ ∞ (fun p : Euc 2 => contrGammaNeg (p 1)) :=
    kinkGamma_contDiff.comp ((hv.add contDiff_const).div_const contrDelta)
  have hΓ : ContDiff ℝ ∞ (fun p : Euc 2 => contrGamma (p 1)) := hΓp.add hΓn
  have hβ : ContDiff ℝ ∞ (fun p : Euc 2 => flatBeta (p 0)) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((hu.div_const contrDelta).pow 2))
  have hfΓ : ContDiff ℝ ∞ (fun p : Euc 2 => flatGamma (p 1)) :=
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((hv.sub contDiff_const).div_const contrDelta).pow 2))).add
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (((hv.add contDiff_const).div_const contrDelta).pow 2)))
  have hsF : ContDiff ℝ ∞ (fun p : Euc 2 => sFlat (p 0) (p 1)) :=
    (hu.pow 2).mul (contDiff_const.sub (hβ.mul hfΓ))
  have hgF : ContDiff ℝ ∞ (fun p : Euc 2 => gFlat (p 0) (p 1)) := by
    have hD : ContDiff ℝ ∞ (fun p : Euc 2 => contractionD (sFlat (p 0) (p 1))) :=
      ((hsF.sub contDiff_const).pow 2).add contDiff_const
    exact hD.sqrt fun p => (contractionD_pos _).ne'
  refine contDiff_vec4 ?_ (contractionH_contDiff.comp (hv.pow 2)) ?_ ?_
  · exact (hu.div (contractionG_contDiff.comp hv) fun p => (contractionG_pos _).ne').mul
      (contDiff_const.sub ((contDiff_const.mul hα).mul hΓ))
  · exact ((contractionH_contDiff.comp hsF).add
      ((((hv.sub contDiff_const).mul (hu.div_const contrDelta)).mul hη).mul hΓp)).add
      ((((hv.add contDiff_const).mul (hu.div_const contrDelta)).mul hη).mul hΓn)
  · exact (hv.div hgF fun p => (gFlat_pos _ _).ne').add
      (((contDiff_const.mul (contDiff_const.sub ((hu.div_const contrDelta).pow 2))).mul hα).mul hΓ)

lemma contractionDiscImm_eq_emb_on_sphere {p : Euc 2}
    (hp : p ∈ Metric.sphere (0 : Euc 2) 1) :
    contractionDiscImm p = contractionDiscEmb p := by
  have hnorm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 := by rw [← norm_sq_vec2, hnorm]; norm_num
  by_cases hu : 4 * contrDelta ≤ |p 0|
  · have hβ : flatBeta (p 0) = 0 := flatBeta_eq_zero_of_abs_ge hu
    have hα : kinkAlpha (p 0 / contrDelta) = 0 := by
      apply kinkAlpha_eq_zero_of_sq_ge
      have h : 4 ≤ |p 0 / contrDelta| := by
        rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
          le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
        linarith
      nlinarith [sq_abs (p 0 / contrDelta), abs_nonneg (p 0 / contrDelta)]
    have hη : kinkEta (p 0 / contrDelta) = 0 := by
      apply kinkEta_eq_zero_of_sq_ge
      have h : 4 ≤ |p 0 / contrDelta| := by
        rw [abs_div, abs_of_pos (by norm_num [contrDelta] : (0 : ℝ) < contrDelta),
          le_div_iff₀ (by norm_num [contrDelta] : (0 : ℝ) < contrDelta)]
        linarith
      nlinarith [sq_abs (p 0 / contrDelta), abs_nonneg (p 0 / contrDelta)]
    have hsF : sFlat (p 0) (p 1) = p 0 ^ 2 := by simp [sFlat, hβ]
    have hgF : gFlat (p 0) (p 1) = contractionG (p 0) := by simp [gFlat, contractionG, hsF]
    apply vec4_ext <;> simp [contractionDiscImm, contractionDiscEmb, hα, hη, hsF, hgF]
  · push Not at hu
    have hp0sq : p 0 ^ 2 < 1 / 20 := by
      norm_num [contrDelta] at hu
      nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
    have hp1sq : 19 / 20 < p 1 ^ 2 := by linarith
    have hp1_abs : 9 / 10 < |p 1| := by nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
    have hvp : 4 * contrDelta ≤ |p 1 - 1 / 2| := by
      norm_num [contrDelta]
      rcases le_or_gt 0 (p 1) with h | h
      · rw [abs_of_nonneg h] at hp1_abs; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h] at hp1_abs; rw [abs_of_neg (by linarith)]; linarith
    have hvn : 4 * contrDelta ≤ |p 1 + 1 / 2| := by
      norm_num [contrDelta]
      rcases le_or_gt 0 (p 1) with h | h
      · rw [abs_of_nonneg h] at hp1_abs; rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg h] at hp1_abs; rw [abs_of_neg (by linarith)]; linarith
    have hfΓ : flatGamma (p 1) = 0 := flatGamma_eq_zero_outside hvp hvn
    have hΓp : contrGammaPos (p 1) = 0 := contrGammaPos_eq_zero_of_abs_ge (by linarith [hvp, show (0 : ℝ) < contrDelta by norm_num [contrDelta]])
    have hΓn : contrGammaNeg (p 1) = 0 := contrGammaNeg_eq_zero_of_abs_ge (by linarith [hvn, show (0 : ℝ) < contrDelta by norm_num [contrDelta]])
    have hΓ : contrGamma (p 1) = 0 := by simp [contrGamma, hΓp, hΓn]
    have hsF : sFlat (p 0) (p 1) = p 0 ^ 2 := by simp [sFlat, hfΓ]
    have hgF : gFlat (p 0) (p 1) = contractionG (p 0) := by simp [gFlat, contractionG, hsF]
    apply vec4_ext <;> simp [contractionDiscImm, contractionDiscEmb, hΓp, hΓn, hΓ, hsF, hgF]

lemma contractionDiscImm_x3_sign {p : Euc 2} (hp : p ∈ Metric.closedBall (0 : Euc 2) 1) :
    (0 < p 1 → 0 < contractionDiscImm p 3) ∧
    (p 1 < 0 → contractionDiscImm p 3 < 0) ∧
    (p 1 = 0 → contractionDiscImm p 3 = 0) := by
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_vec2]
    have h : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    nlinarith [norm_nonneg p]
  have hs0 : 0 ≤ sFlat (p 0) (p 1) := sFlat_nonneg _ _
  have hs1 : sFlat (p 0) (p 1) ≤ 1 := (sFlat_le_sq _ _).trans (by nlinarith [sq_nonneg (p 1)])
  have hg_pos : 0 < gFlat (p 0) (p 1) := gFlat_pos _ _
  have hg_lt : gFlat (p 0) (p 1) < 3 / 2 := by
    have hD : contractionD (sFlat (p 0) (p 1)) < 9 / 4 := by unfold contractionD; nlinarith
    have hsq : gFlat (p 0) (p 1) ^ 2 = contractionD (sFlat (p 0) (p 1)) :=
      Real.sq_sqrt (contractionD_pos _).le
    nlinarith
  -- Bound the perturbation term by `1/20`
  have hpert_le : |(1 / 20 : ℝ) * (1 - (p 0 / contrDelta) ^ 2) *
      kinkAlpha (p 0 / contrDelta) * contrGamma (p 1)| ≤ 1 / 20 := by
    by_cases h2 : 2 ≤ (p 0 / contrDelta) ^ 2
    · rw [kinkAlpha_eq_zero_of_sq_ge h2]; norm_num
    · push Not at h2
      have h1 : |1 - (p 0 / contrDelta) ^ 2| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (p 0 / contrDelta)]⟩
      have hα0 := kinkAlpha_nonneg (p 0 / contrDelta)
      have hα1 := kinkAlpha_le_one (p 0 / contrDelta)
      have hΓ0 := contrGamma_nonneg (p 1)
      have hΓ1 := contrGamma_le_one (p 1)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
        abs_of_nonneg hα0, abs_of_nonneg hΓ0]
      have h12 : |1 - (p 0 / contrDelta) ^ 2| * kinkAlpha (p 0 / contrDelta) ≤ 1 := by
        nlinarith [abs_nonneg (1 - (p 0 / contrDelta) ^ 2)]
      have h123 : |1 - (p 0 / contrDelta) ^ 2| * kinkAlpha (p 0 / contrDelta) * contrGamma (p 1) ≤ 1 := by
        nlinarith [mul_nonneg (abs_nonneg (1 - (p 0 / contrDelta) ^ 2)) hα0]
      linarith
  refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
  · simp only [contractionDiscImm, vec4_three]
    by_cases hΓ0 : contrGamma (p 1) = 0
    · rw [hΓ0, mul_zero, add_zero]; exact div_pos hv hg_pos
    · have hge : 2 / 5 < p 1 := by
        by_contra hle; push Not at hle
        have hp' : 2 * contrDelta ≤ |p 1 - 1 / 2| := by
          norm_num [contrDelta]; rw [abs_of_neg (by linarith)]; linarith
        have hn' : 2 * contrDelta ≤ |p 1 + 1 / 2| := by
          norm_num [contrDelta]; rw [abs_of_pos (by linarith)]; linarith
        exact hΓ0 (by simp [contrGamma, contrGammaPos_eq_zero_of_abs_ge hp',
          contrGammaNeg_eq_zero_of_abs_ge hn'])
      have hdiv : 1 / 4 < p 1 / gFlat (p 0) (p 1) := by
        rw [lt_div_iff₀ hg_pos]; linarith
      linarith [neg_abs_le ((1 / 20 : ℝ) * (1 - (p 0 / contrDelta) ^ 2) *
        kinkAlpha (p 0 / contrDelta) * contrGamma (p 1))]
  · simp only [contractionDiscImm, vec4_three]
    by_cases hΓ0 : contrGamma (p 1) = 0
    · rw [hΓ0, mul_zero, add_zero]; exact div_neg_of_neg_of_pos hv hg_pos
    · have hle : p 1 < -(2 / 5) := by
        by_contra hge; push Not at hge
        have hp' : 2 * contrDelta ≤ |p 1 - 1 / 2| := by
          norm_num [contrDelta]; rw [abs_of_neg (by linarith)]; linarith
        have hn' : 2 * contrDelta ≤ |p 1 + 1 / 2| := by
          norm_num [contrDelta]; rw [abs_of_pos (by linarith)]; linarith
        exact hΓ0 (by simp [contrGamma, contrGammaPos_eq_zero_of_abs_ge hp',
          contrGammaNeg_eq_zero_of_abs_ge hn'])
      have hdiv : p 1 / gFlat (p 0) (p 1) < -(1 / 4) := by
        rw [div_lt_iff₀ hg_pos]; linarith
      linarith [le_abs_self ((1 / 20 : ℝ) * (1 - (p 0 / contrDelta) ^ 2) *
        kinkAlpha (p 0 / contrDelta) * contrGamma (p 1))]
  · have hΓp : contrGammaPos 0 = 0 := contrGammaPos_eq_zero_of_abs_ge (by norm_num [contrDelta])
    have hΓn : contrGammaNeg 0 = 0 := contrGammaNeg_eq_zero_of_abs_ge (by norm_num [contrDelta])
    simp [contractionDiscImm, hv, contrGamma, hΓp, hΓn]

lemma contractionDiscImm_double_points_eq :
    contractionDiscImm contrImmPosA = contractionDiscImm contrImmPosB ∧
    contractionDiscImm contrImmNegA = contractionDiscImm contrImmNegB := by
  have hβ : flatBeta contrDelta = 1 :=
    flatBeta_eq_one_of_abs_le (by norm_num [contrDelta])
  have hβm : flatBeta (-contrDelta) = 1 :=
    flatBeta_eq_one_of_abs_le (by norm_num [contrDelta])
  have hfΓp : flatGamma (1 / 2) = 1 :=
    flatGamma_eq_one_of_pos_box (by norm_num [contrDelta])
  have hfΓn : flatGamma (-1 / 2) = 1 :=
    flatGamma_eq_one_of_neg_box (by norm_num [contrDelta])
  have hΓpp : contrGammaPos (1 / 2) = 1 := by
    unfold contrGammaPos; simp [kinkGamma_eq_one_of_sq_le]
  have hΓnp : contrGammaNeg (1 / 2) = 0 :=
    contrGammaNeg_eq_zero_of_abs_ge (by norm_num [contrDelta])
  have hΓpn : contrGammaPos (-1 / 2) = 0 :=
    contrGammaPos_eq_zero_of_abs_ge (by norm_num [contrDelta])
  have hΓnn : contrGammaNeg (-1 / 2) = 1 := by
    unfold contrGammaNeg; norm_num [kinkGamma_eq_one_of_sq_le]
  have hd : contrDelta ≠ 0 := by norm_num [contrDelta]
  have hd_neg : (-contrDelta) / contrDelta = -1 := by rw [neg_div, div_self hd]
  constructor
  · apply vec4_ext <;>
      simp only [contractionDiscImm, contrImmPosA, contrImmPosB, vec4_zero, vec4_one, vec4_two,
        vec4_three, vec2_zero, vec2_one, contrGamma, hΓpp, hΓnp, sFlat, gFlat, hβ, hβm, hfΓp,
        div_self hd, hd_neg, kinkAlpha_one, kinkAlpha_neg_one] <;> norm_num
  · apply vec4_ext <;>
      simp only [contractionDiscImm, contrImmNegA, contrImmNegB, vec4_zero, vec4_one, vec4_two,
        vec4_three, vec2_zero, vec2_one, contrGamma, hΓpn, hΓnn, sFlat, gFlat, hβ, hβm, hfΓn,
        div_self hd, hd_neg, kinkAlpha_one, kinkAlpha_neg_one] <;> norm_num

/-- Helper for `contractionDiscImm_double_points`: handles the inner strip `|u₁|, |u₂| ≤ 2δ`
when `|v - v₀| < 2δ` (`v₀ = ±1/2`). -/
private lemma contrImm_inner_strip_double_points {u₁ u₂ v v₀ : ℝ}
    (hv₀ : v₀ = 1 / 2 ∨ v₀ = -1 / 2)
    (hu1 : |u₁| ≤ 2 * contrDelta) (hu2 : |u₂| ≤ 2 * contrDelta)
    (hv_near : |v - v₀| < 2 * contrDelta) (hΓ_ne : contrGamma v ≠ 0)
    (h0' : u₁ * (1 - 2 * kinkAlpha (u₁ / contrDelta) * contrGamma v) =
      u₂ * (1 - 2 * kinkAlpha (u₂ / contrDelta) * contrGamma v))
    (h2 : contractionH (sFlat u₁ v) +
      (v - 1 / 2) * (u₁ / contrDelta) * kinkEta (u₁ / contrDelta) * contrGammaPos v +
      (v + 1 / 2) * (u₁ / contrDelta) * kinkEta (u₁ / contrDelta) * contrGammaNeg v =
      contractionH (sFlat u₂ v) +
      (v - 1 / 2) * (u₂ / contrDelta) * kinkEta (u₂ / contrDelta) * contrGammaPos v +
      (v + 1 / 2) * (u₂ / contrDelta) * kinkEta (u₂ / contrDelta) * contrGammaNeg v)
    (h3 : v / gFlat u₁ v +
      (1 / 20) * (1 - (u₁ / contrDelta) ^ 2) * kinkAlpha (u₁ / contrDelta) * contrGamma v =
      v / gFlat u₂ v +
      (1 / 20) * (1 - (u₂ / contrDelta) ^ 2) * kinkAlpha (u₂ / contrDelta) * contrGamma v) :
    u₁ = u₂ ∨ (v = v₀ ∧ ((u₁ = contrDelta ∧ u₂ = -contrDelta) ∨ (u₁ = -contrDelta ∧ u₂ = contrDelta))) := by
  have hd_pos : 0 < contrDelta := by norm_num [contrDelta]
  have hη1 : kinkEta (u₁ / contrDelta) = 1 := kinkEta_eq_one_of_sq_le (by
    have h : |u₁ / contrDelta| ≤ 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith
    nlinarith [sq_abs (u₁ / contrDelta), abs_nonneg (u₁ / contrDelta)])
  have hη2 : kinkEta (u₂ / contrDelta) = 1 := kinkEta_eq_one_of_sq_le (by
    have h : |u₂ / contrDelta| ≤ 2 := by
      rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith
    nlinarith [sq_abs (u₂ / contrDelta), abs_nonneg (u₂ / contrDelta)])
  have hβ1 : flatBeta u₁ = 1 := flatBeta_eq_one_of_abs_le (by linarith)
  have hβ2 : flatBeta u₂ = 1 := flatBeta_eq_one_of_abs_le (by linarith)
  have hfΓ1 : flatGamma v = 1 := by
    rcases hv₀ with rfl | rfl
    · exact flatGamma_eq_one_of_pos_box (by linarith)
    · exact flatGamma_eq_one_of_neg_box (by
        have : v - (-1 / 2 : ℝ) = v + 1 / 2 := by ring
        rw [← this]; linarith)
  have hs1 : sFlat u₁ v = 0 := by simp [sFlat, hβ1, hfΓ1]
  have hs2 : sFlat u₂ v = 0 := by simp [sFlat, hβ2, hfΓ1]
  by_cases hv_eq : v = v₀
  · have hΓ1 : contrGamma v = 1 := by
      rw [hv_eq]
      rcases hv₀ with rfl | rfl
      · have h1 : contrGammaPos (1 / 2) = 1 := by unfold contrGammaPos; simp [kinkGamma_eq_one_of_sq_le]
        have h2 : contrGammaNeg (1 / 2) = 0 := contrGammaNeg_eq_zero_of_abs_ge (by norm_num [contrDelta])
        unfold contrGamma; rw [h1, h2, add_zero]
      · have h1 : contrGammaPos (-1 / 2) = 0 := contrGammaPos_eq_zero_of_abs_ge (by norm_num [contrDelta])
        have h2 : contrGammaNeg (-1 / 2) = 1 := by unfold contrGammaNeg; norm_num [kinkGamma_eq_one_of_sq_le]
        unfold contrGamma; rw [h1, h2, zero_add]
    rw [hΓ1, mul_one, mul_one] at h0'
    have hXeq : kinkX (u₁ / contrDelta) = kinkX (u₂ / contrDelta) := by
      unfold kinkX
      have hdiv0 := congrArg (· / contrDelta) h0'
      have hL : u₁ / contrDelta * (1 - 2 * kinkAlpha (u₁ / contrDelta)) =
          (u₁ * (1 - 2 * kinkAlpha (u₁ / contrDelta))) / contrDelta := by ring
      have hR : u₂ / contrDelta * (1 - 2 * kinkAlpha (u₂ / contrDelta)) =
          (u₂ * (1 - 2 * kinkAlpha (u₂ / contrDelta))) / contrDelta := by ring
      rw [hL, hR, hdiv0]
    have hWeq : kinkW (u₁ / contrDelta) = kinkW (u₂ / contrDelta) := by
      unfold kinkW
      rw [gFlat, gFlat, hs1, hs2, hΓ1] at h3
      linarith
    rcases kinkX_kinkW_eq_iff hXeq hWeq with hu_eq | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · left; exact (div_left_inj' hd_pos.ne').mp hu_eq
    · right; refine ⟨hv_eq, Or.inl ⟨?_, ?_⟩⟩
      · rwa [div_eq_one_iff_eq hd_pos.ne'] at hA
      · have := congrArg (· * contrDelta) hB; rw [div_mul_cancel₀ _ hd_pos.ne'] at this; linarith
    · right; refine ⟨hv_eq, Or.inr ⟨?_, ?_⟩⟩
      · have := congrArg (· * contrDelta) hA; rw [div_mul_cancel₀ _ hd_pos.ne'] at this; linarith
      · rwa [div_eq_one_iff_eq hd_pos.ne'] at hB
  · left
    rw [hs1, hs2, hη1, hη2] at h2
    rcases hv₀ with rfl | rfl
    · have hvn : 2 * contrDelta ≤ |v + 1 / 2| := by
        rw [abs_lt] at hv_near; rw [le_abs]; left; norm_num [contrDelta] at hv_near ⊢; linarith
      have hΓn0 : contrGammaNeg v = 0 := contrGammaNeg_eq_zero_of_abs_ge hvn
      have hΓp_ne : contrGammaPos v ≠ 0 := fun h => hΓ_ne (by simp [contrGamma, h, hΓn0])
      rw [hΓn0] at h2
      have hcoef : (v - 1 / 2) / contrDelta * contrGammaPos v ≠ 0 :=
        mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hv_eq) hd_pos.ne') hΓp_ne
      have hsub : (v - 1 / 2) * (u₁ / contrDelta) * 1 * contrGammaPos v =
          (v - 1 / 2) * (u₂ / contrDelta) * 1 * contrGammaPos v := by linarith
      have h2' : ((v - 1 / 2) / contrDelta * contrGammaPos v) * u₁ =
          ((v - 1 / 2) / contrDelta * contrGammaPos v) * u₂ := by
        linarith [show (v - 1 / 2) * (u₁ / contrDelta) * 1 * contrGammaPos v =
            ((v - 1 / 2) / contrDelta * contrGammaPos v) * u₁ by ring,
          show (v - 1 / 2) * (u₂ / contrDelta) * 1 * contrGammaPos v =
            ((v - 1 / 2) / contrDelta * contrGammaPos v) * u₂ by ring]
      exact mul_left_cancel₀ hcoef h2'
    · have hvp : 2 * contrDelta ≤ |v - 1 / 2| := by
        rw [abs_lt] at hv_near; rw [le_abs]; right; norm_num [contrDelta] at hv_near ⊢; linarith
      have hΓp0 : contrGammaPos v = 0 := contrGammaPos_eq_zero_of_abs_ge hvp
      have hΓn_ne : contrGammaNeg v ≠ 0 := fun h => hΓ_ne (by simp [contrGamma, hΓp0, h])
      rw [hΓp0] at h2
      have hv_add : v + 1 / 2 ≠ 0 := fun h => hv_eq (by linarith)
      have hcoef : (v + 1 / 2) / contrDelta * contrGammaNeg v ≠ 0 :=
        mul_ne_zero (div_ne_zero hv_add hd_pos.ne') hΓn_ne
      have hsub : (v + 1 / 2) * (u₁ / contrDelta) * 1 * contrGammaNeg v =
          (v + 1 / 2) * (u₂ / contrDelta) * 1 * contrGammaNeg v := by linarith
      have h2' : ((v + 1 / 2) / contrDelta * contrGammaNeg v) * u₁ =
          ((v + 1 / 2) / contrDelta * contrGammaNeg v) * u₂ := by
        linarith [show (v + 1 / 2) * (u₁ / contrDelta) * 1 * contrGammaNeg v =
            ((v + 1 / 2) / contrDelta * contrGammaNeg v) * u₁ by ring,
          show (v + 1 / 2) * (u₂ / contrDelta) * 1 * contrGammaNeg v =
            ((v + 1 / 2) / contrDelta * contrGammaNeg v) * u₂ by ring]
      exact mul_left_cancel₀ hcoef h2'

/-- Complete classification of self-intersections of `contractionDiscImm` on `closedBall 0 1`:
there are EXACTLY TWO double-point pairs: `{contrImmPosA, contrImmPosB}` and
`{contrImmNegA, contrImmNegB}`! -/
lemma contractionDiscImm_double_points {p q : Euc 2}
    (hp : p ∈ Metric.closedBall (0 : Euc 2) 1) (hq : q ∈ Metric.closedBall (0 : Euc 2) 1)
    (heq : contractionDiscImm p = contractionDiscImm q) :
    p = q ∨
    (p = contrImmPosA ∧ q = contrImmPosB) ∨ (p = contrImmPosB ∧ q = contrImmPosA) ∨
    (p = contrImmNegA ∧ q = contrImmNegB) ∨ (p = contrImmNegB ∧ q = contrImmNegA) := by
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_vec2]
    have h : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
    nlinarith [norm_nonneg p]
  have hq_sq : q 0 ^ 2 + q 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_vec2]
    have h : ‖q‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
    nlinarith [norm_nonneg q]
  have h0 : contractionDiscImm p 0 = contractionDiscImm q 0 := congrArg (fun x : Euc 4 => x 0) heq
  have h1 : contractionDiscImm p 1 = contractionDiscImm q 1 := congrArg (fun x : Euc 4 => x 1) heq
  have h2 : contractionDiscImm p 2 = contractionDiscImm q 2 := congrArg (fun x : Euc 4 => x 2) heq
  have h3 : contractionDiscImm p 3 = contractionDiscImm q 3 := congrArg (fun x : Euc 4 => x 3) heq
  -- Step 1: Coordinate 1 gives `p 1 ^ 2 = q 1 ^ 2`, and coordinate 3 sign gives `p 1 = q 1`!
  have hv_sq : p 1 ^ 2 = q 1 ^ 2 :=
    strictMonoOn_contractionH.injOn
      ⟨sq_nonneg _, by nlinarith [sq_nonneg (p 0)]⟩
      ⟨sq_nonneg _, by nlinarith [sq_nonneg (q 0)]⟩ h1
  have hv_eq : p 1 = q 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq with h | h
    · exact h
    · rcases lt_trichotomy (p 1) 0 with hlt | h0' | hgt
      · have hs1 := (contractionDiscImm_x3_sign hp).2.1 hlt
        have hs2 := (contractionDiscImm_x3_sign hq).1 (by linarith)
        linarith
      · linarith
      · have hs1 := (contractionDiscImm_x3_sign hp).1 hgt
        have hs2 := (contractionDiscImm_x3_sign hq).2.1 (by linarith)
        linarith
  set u₁ := p 0
  set u₂ := q 0
  set v := p 1
  have hq1 : q 1 = v := hv_eq.symm
  simp only [contractionDiscImm, vec4_zero, vec4_two, vec4_three, hq1] at h0 h2 h3
  have hgv : 0 < contractionG v := contractionG_pos v
  have hd_pos : 0 < contrDelta := by norm_num [contrDelta]
  have h0' : u₁ * (1 - 2 * kinkAlpha (u₁ / contrDelta) * contrGamma v) =
      u₂ * (1 - 2 * kinkAlpha (u₂ / contrDelta) * contrGamma v) := by
    have h0'' : (u₁ * (1 - 2 * kinkAlpha (u₁ / contrDelta) * contrGamma v)) / contractionG v =
        (u₂ * (1 - 2 * kinkAlpha (u₂ / contrDelta) * contrGamma v)) / contractionG v := by
      simpa [div_mul_eq_mul_div] using h0
    exact (div_left_inj' hgv.ne').mp h0''
  have hX_le : ∀ u, |u| ≤ 2 * contrDelta →
      |u * (1 - 2 * kinkAlpha (u / contrDelta) * contrGamma v)| ≤ 2 * contrDelta := fun u hu => by
    have hprod : 0 ≤ kinkAlpha (u / contrDelta) * contrGamma v ∧
        kinkAlpha (u / contrDelta) * contrGamma v ≤ 1 :=
      ⟨mul_nonneg (kinkAlpha_nonneg _) (contrGamma_nonneg _),
        by nlinarith [kinkAlpha_le_one (u / contrDelta), contrGamma_le_one v,
          kinkAlpha_nonneg (u / contrDelta), contrGamma_nonneg v]⟩
    have habs : |1 - 2 * kinkAlpha (u / contrDelta) * contrGamma v| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul]
    calc |u| * |1 - 2 * kinkAlpha (u / contrDelta) * contrGamma v|
          ≤ 2 * contrDelta * 1 := mul_le_mul hu habs (abs_nonneg _) (by positivity)
      _ = 2 * contrDelta := mul_one _
  have hX_out : ∀ u, 2 * contrDelta < |u| →
      u * (1 - 2 * kinkAlpha (u / contrDelta) * contrGamma v) = u := fun u hu => by
    have h2' : 2 ≤ (u / contrDelta) ^ 2 := by
      have h : 2 < |u / contrDelta| := by
        rw [abs_div, abs_of_pos hd_pos, lt_div_iff₀ hd_pos]; linarith
      nlinarith [sq_abs (u / contrDelta), abs_nonneg (u / contrDelta)]
    simp [kinkAlpha_eq_zero_of_sq_ge h2']
  by_cases hΓ0 : contrGamma v = 0
  · simp only [hΓ0, mul_zero, sub_zero, mul_one] at h0'
    left; exact vec2_ext h0' hv_eq
  · by_cases hu1 : |u₁| ≤ 2 * contrDelta
    · by_cases hu2 : |u₂| ≤ 2 * contrDelta
      · by_cases hpos : |v - 1 / 2| < 2 * contrDelta
        · rcases contrImm_inner_strip_double_points (Or.inl rfl) hu1 hu2 hpos hΓ0 h0' h2 h3 with
            hu | ⟨hv12, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
          · left; exact vec2_ext hu hv_eq
          · right; left; exact ⟨vec2_ext hA hv12, vec2_ext hB (hq1.trans hv12)⟩
          · right; right; left; exact ⟨vec2_ext hA hv12, vec2_ext hB (hq1.trans hv12)⟩
        · push Not at hpos
          have hΓp0 : contrGammaPos v = 0 := contrGammaPos_eq_zero_of_abs_ge hpos
          have hneg : |v - (-1 / 2)| < 2 * contrDelta := by
            have hadd : v - (-1 / 2 : ℝ) = v + 1 / 2 := by ring
            rw [hadd]
            by_contra hge; push Not at hge
            exact hΓ0 (by simp [contrGamma, hΓp0, contrGammaNeg_eq_zero_of_abs_ge hge])
          rcases contrImm_inner_strip_double_points (Or.inr rfl) hu1 hu2 hneg hΓ0 h0' h2 h3 with
            hu | ⟨hv12, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
          · left; exact vec2_ext hu hv_eq
          · right; right; right; left; exact ⟨vec2_ext hA hv12, vec2_ext hB (hq1.trans hv12)⟩
          · right; right; right; right; exact ⟨vec2_ext hA hv12, vec2_ext hB (hq1.trans hv12)⟩
      · push Not at hu2
        rw [hX_out u₂ hu2] at h0'
        have hle := hX_le u₁ hu1
        rw [h0'] at hle
        linarith
    · push Not at hu1
      by_cases hu2 : |u₂| ≤ 2 * contrDelta
      · rw [hX_out u₁ hu1] at h0'
        have hle := hX_le u₂ hu2
        rw [← h0'] at hle
        linarith
      · push Not at hu2
        rw [hX_out u₁ hu1, hX_out u₂ hu2] at h0'
        left; exact vec2_ext h0' hv_eq

/-- `contractionDiscImm` is a `C^∞` immersion everywhere on `closedBall 0 1`. -/
lemma contractionDiscImm_immersion {p : Euc 2} (hp : p ∈ Metric.closedBall (0 : Euc 2) 1) :
    Function.Injective (fderiv ℝ contractionDiscImm p) := by
  have hd_pos : 0 < contrDelta := by norm_num [contrDelta]
  by_cases hbox : |p 1 - 1 / 2| ≤ 4 * contrDelta ∨ |p 1 + 1 / 2| ≤ 4 * contrDelta
  · -- Inside `|v ± 1/2| ≤ 4δ`: `∂_u x₁ = 0` and `∂_v x₁ = m(v) ≠ 0`, so `b = 0` automatically!
    have hf : DifferentiableAt ℝ contractionDiscImm p :=
      contractionDiscImm_contDiff.differentiable (by simp) p
    refine fderiv_injective_of_partials_linIndep hf fun a b hab => ?_
    set u := p 0
    set v := p 1
    have hv_ne : v ≠ 0 := by
      rcases hbox with h | h <;> (rw [abs_le] at h; norm_num [contrDelta] at h; intro hv0; rw [hv0] at h; linarith)
    have hv_sq : v ^ 2 ≤ 1 := by
      have hnorm : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
      have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by rw [← norm_sq_vec2]; nlinarith [norm_nonneg p]
      nlinarith [sq_nonneg u]
    have hm_ne : 2 * v * (7 / 8 - v ^ 2 / 2) / contractionG v ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hv_ne) (by linarith))
        (pow_ne_zero 3 (contractionG_pos v).ne')
    have hd_u1 : HasDerivAt (fun t => contractionDiscImm (vec2 t v) 1) 0 u := by
      simpa [contractionDiscImm] using hasDerivAt_const u (contractionH (v ^ 2))
    have hd_v1 : HasDerivAt (fun t => contractionDiscImm (vec2 u t) 1)
        (2 * v * (7 / 8 - v ^ 2 / 2) / contractionG v ^ 3) v := by
      simpa [contractionDiscImm] using hasDerivAt_contractionH_sq v
    have h1_eq : a * 0 + b * (2 * v * (7 / 8 - v ^ 2 / 2) / contractionG v ^ 3) = 0 := by
      have hc := congrArg (fun x : Euc 4 => x 1) hab
      have h1 : deriv (fun s => contractionDiscImm (vec2 s v)) u 1 =
          deriv (fun s => contractionDiscImm (vec2 s v) 1) u :=
        deriv_coord_euc4 (differentiableAt_comp_vec2_fst hf) 1
      have h2 : deriv (fun s => contractionDiscImm (vec2 u s)) v 1 =
          deriv (fun s => contractionDiscImm (vec2 u s) 1) v :=
        deriv_coord_euc4 (differentiableAt_comp_vec2_snd hf) 1
      change a * deriv (fun s => contractionDiscImm (vec2 s v)) u 1 +
        b * deriv (fun s => contractionDiscImm (vec2 u s)) v 1 = 0 at hc
      rw [h1, h2, hd_u1.deriv, hd_v1.deriv] at hc
      exact hc
    have hb0 : b = 0 := by
      rw [mul_zero, zero_add] at h1_eq
      exact (mul_eq_zero.mp h1_eq).resolve_right hm_ne
    subst hb0
    simp only [zero_smul, add_zero] at hab
    refine ⟨?_, rfl⟩
    suffices hdu_ne : deriv (fun t => contractionDiscImm (vec2 t v)) u ≠ 0 by
      exact (smul_eq_zero.mp hab).resolve_right hdu_ne
    have hcoord_du : ∀ i : Fin 4, deriv (fun t => contractionDiscImm (vec2 t v)) u i =
        deriv (fun t => contractionDiscImm (vec2 t v) i) u := fun i =>
      deriv_coord_euc4 (differentiableAt_comp_vec2_fst hf) i
    have hd_u0 : HasDerivAt (fun t => contractionDiscImm (vec2 t v) 0)
        ((1 - 2 * kinkAlpha (u / contrDelta) * contrGamma v -
          2 * (u / contrDelta) * deriv kinkAlpha (u / contrDelta) * contrGamma v) /
          contractionG v) u := by
      have hα_comp : HasDerivAt (fun t => kinkAlpha (t / contrDelta))
          (deriv kinkAlpha (u / contrDelta) * contrDelta⁻¹) u := by
        have hα := (kinkAlpha_contDiff.differentiable (by simp) (u / contrDelta)).hasDerivAt
        have hdiv : HasDerivAt (fun t : ℝ => t / contrDelta) contrDelta⁻¹ u := by
          simpa using (hasDerivAt_id u).div_const contrDelta
        simpa [Function.comp_def] using hα.comp u hdiv
      have h1 : HasDerivAt (fun t => 1 - 2 * kinkAlpha (t / contrDelta) * contrGamma v)
          (-(2 * (deriv kinkAlpha (u / contrDelta) * contrDelta⁻¹) * contrGamma v)) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hα_comp.const_mul 2).mul_const (contrGamma v))
      have h0 : HasDerivAt (fun t : ℝ => t / contractionG v) (contractionG v)⁻¹ u := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const (contractionG v)⁻¹
      change HasDerivAt (fun t : ℝ => t / contractionG v *
        (1 - 2 * kinkAlpha (t / contrDelta) * contrGamma v)) _ u
      exact (h0.fun_mul h1).congr_deriv (by field_simp [(contractionG_pos v).ne', hd_pos.ne']; ring)
    by_cases hΓ0 : contrGamma v = 0
    · intro hzero
      have h0 := congrArg (fun x : Euc 4 => x 0) hzero
      rw [hcoord_du 0, hd_u0.deriv, hΓ0] at h0
      have hpos : (0 : ℝ) < (contractionG v)⁻¹ := inv_pos.mpr (contractionG_pos v)
      simp only [mul_zero, sub_zero, one_div] at h0
      change (contractionG v)⁻¹ = 0 at h0
      linarith
    · by_cases hu2 : 2 ≤ (u / contrDelta) ^ 2
      · intro hzero
        have h0 := congrArg (fun x : Euc 4 => x 0) hzero
        rw [hcoord_du 0, hd_u0.deriv, kinkAlpha_eq_zero_of_sq_ge hu2,
          deriv_kinkAlpha_eq_zero_of_sq_ge hu2] at h0
        have hpos : (0 : ℝ) < (contractionG v)⁻¹ := inv_pos.mpr (contractionG_pos v)
        simp only [mul_zero, zero_mul, sub_zero, one_div] at h0
        change (contractionG v)⁻¹ = 0 at h0
        linarith
      · push Not at hu2
        have hu_lt3 : |u| < 3 * contrDelta := by
          have : |u / contrDelta| < 2 := by nlinarith [sq_abs (u / contrDelta), abs_nonneg (u / contrDelta)]
          rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos] at this
          linarith
        -- Inside `|u| < 3δ` and `contrGamma v > 0`: `sFlat t v = 0` and `kinkEta (t/δ) = 1` on a neighborhood of `u`!
        by_cases hpos : |v - 1 / 2| < 2 * contrDelta
        · have hvn : 2 * contrDelta ≤ |v + 1 / 2| := by
            rw [abs_lt] at hpos; rw [le_abs]; left; norm_num [contrDelta] at hpos ⊢; linarith
          have hΓn0 : contrGammaNeg v = 0 := contrGammaNeg_eq_zero_of_abs_ge hvn
          have hΓp_ne : contrGammaPos v ≠ 0 := by intro h; exact hΓ0 (by simp [contrGamma, h, hΓn0])
          have hfΓ1 : flatGamma v = 1 := flatGamma_eq_one_of_pos_box (by linarith)
          by_cases hv_half : v = 1 / 2
          · have hΓp1 : contrGammaPos v = 1 := by
              rw [hv_half]; unfold contrGammaPos; simp [kinkGamma_eq_one_of_sq_le]
            have hΓ1 : contrGamma v = 1 := by simp [contrGamma, hΓp1, hΓn0]
            have hev3 : (fun t => contractionDiscImm (vec2 t v) 3) =ᶠ[𝓝 u]
                (fun t => v / contractionG 0 + (1 / 20) * kinkW (t / contrDelta)) := by
              have hopen : IsOpen {t : ℝ | |t| < 3 * contrDelta} :=
                isOpen_lt continuous_abs continuous_const
              filter_upwards [hopen.mem_nhds hu_lt3] with t ht
              have hs0 : sFlat t v = 0 := by simp [sFlat, flatBeta_eq_one_of_abs_le ht.le, hfΓ1]
              have hg0 : gFlat t v = contractionG 0 := by simp [gFlat, contractionG, hs0]
              simp [contractionDiscImm, kinkW, hg0, hΓ1, mul_assoc]
            have hd_u3 : HasDerivAt (fun t => contractionDiscImm (vec2 t v) 3)
                ((1 / 20) * (deriv kinkW (u / contrDelta) * contrDelta⁻¹)) u := by
              have hW := (hasDerivAt_kinkW (u / contrDelta)).differentiableAt.hasDerivAt
              have hdiv : HasDerivAt (fun t : ℝ => t / contrDelta) contrDelta⁻¹ u := by
                simpa using (hasDerivAt_id u).div_const contrDelta
              have hcomp : HasDerivAt (fun t => v / contractionG 0 + (1 / 20) * kinkW (t / contrDelta))
                  ((1 / 20) * (deriv kinkW (u / contrDelta) * contrDelta⁻¹)) u := by
                have h := (hasDerivAt_const u (v / contractionG 0)).fun_add
                  ((hW.comp u hdiv).const_mul (1 / 20 : ℝ))
                exact h.congr_deriv (by ring)
              exact hcomp.congr_of_eventuallyEq hev3
            intro hzero
            rcases kinkX_kinkW_deriv_ne_zero (u / contrDelta) with hXne | hWne
            · have h0 := congrArg (fun x : Euc 4 => x 0) hzero
              rw [hcoord_du 0, hd_u0.deriv, hΓ1] at h0
              have hXeq : 1 - 2 * kinkAlpha (u / contrDelta) * 1 -
                  2 * (u / contrDelta) * deriv kinkAlpha (u / contrDelta) * 1 =
                  deriv kinkX (u / contrDelta) := by
                rw [(hasDerivAt_kinkX (u / contrDelta)).deriv]; ring
              rw [hXeq] at h0
              exact hXne ((div_eq_zero_iff.mp h0).resolve_right (contractionG_pos v).ne')
            · have h3 := congrArg (fun x : Euc 4 => x 3) hzero
              rw [hcoord_du 3, hd_u3.deriv] at h3
              have hne : (1 / 20 : ℝ) * (deriv kinkW (u / contrDelta) * contrDelta⁻¹) ≠ 0 :=
                mul_ne_zero (by norm_num) (mul_ne_zero hWne (inv_ne_zero hd_pos.ne'))
              exact hne h3
          · have hev2 : (fun t => contractionDiscImm (vec2 t v) 2) =ᶠ[𝓝 u]
                (fun t => contractionH 0 + (v - 1 / 2) * (t / contrDelta) * contrGammaPos v) := by
              have hopen : IsOpen {t : ℝ | |t| < 2 * contrDelta} :=
                isOpen_lt continuous_abs continuous_const
              have hu_lt2 : |u| < 2 * contrDelta := by
                have : |u / contrDelta| < 2 := by
                  nlinarith [sq_abs (u / contrDelta), abs_nonneg (u / contrDelta)]
                rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos] at this; exact this
              filter_upwards [hopen.mem_nhds hu_lt2] with t ht
              have hs0 : sFlat t v = 0 := by
                simp [sFlat, flatBeta_eq_one_of_abs_le (by linarith : |t| ≤ 3 * contrDelta), hfΓ1]
              have hη1 : kinkEta (t / contrDelta) = 1 := kinkEta_eq_one_of_sq_le (by
                have h : |t / contrDelta| < 2 := by
                  rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; exact ht
                nlinarith [sq_abs (t / contrDelta), abs_nonneg (t / contrDelta)])
              simp [contractionDiscImm, hs0, hη1, hΓn0]
            have hd_u2 : HasDerivAt (fun t => contractionDiscImm (vec2 t v) 2)
                ((v - 1 / 2) * contrDelta⁻¹ * contrGammaPos v) u := by
              have hlin : HasDerivAt (fun t : ℝ =>
                  contractionH 0 + (v - 1 / 2) * (t / contrDelta) * contrGammaPos v)
                  ((v - 1 / 2) * contrDelta⁻¹ * contrGammaPos v) u := by
                have hdiv : HasDerivAt (fun t : ℝ => t / contrDelta) contrDelta⁻¹ u := by
                  simpa using (hasDerivAt_id u).div_const contrDelta
                have h := (hasDerivAt_const u (contractionH 0)).fun_add
                  ((hdiv.const_mul (v - 1 / 2)).mul_const (contrGammaPos v))
                exact h.congr_deriv (by ring)
              exact hlin.congr_of_eventuallyEq hev2
            intro hzero
            have h2 := congrArg (fun x : Euc 4 => x 2) hzero
            rw [hcoord_du 2, hd_u2.deriv] at h2
            exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hv_half) (inv_ne_zero hd_pos.ne')) hΓp_ne h2
        · push Not at hpos
          have hΓp0 : contrGammaPos v = 0 := contrGammaPos_eq_zero_of_abs_ge hpos
          have hΓn_ne : contrGammaNeg v ≠ 0 := by intro h; exact hΓ0 (by simp [contrGamma, hΓp0, h])
          have hneg : |v + 1 / 2| < 2 * contrDelta := by
            by_contra hge; push Not at hge; exact hΓn_ne (contrGammaNeg_eq_zero_of_abs_ge hge)
          have hfΓ1 : flatGamma v = 1 := flatGamma_eq_one_of_neg_box (by linarith)
          by_cases hv_nhalf : v = -1 / 2
          · have hΓn1 : contrGammaNeg v = 1 := by
              rw [hv_nhalf]; unfold contrGammaNeg; norm_num [kinkGamma_eq_one_of_sq_le]
            have hΓ1 : contrGamma v = 1 := by simp [contrGamma, hΓp0, hΓn1]
            have hev3 : (fun t => contractionDiscImm (vec2 t v) 3) =ᶠ[𝓝 u]
                (fun t => v / contractionG 0 + (1 / 20) * kinkW (t / contrDelta)) := by
              have hopen : IsOpen {t : ℝ | |t| < 3 * contrDelta} :=
                isOpen_lt continuous_abs continuous_const
              filter_upwards [hopen.mem_nhds hu_lt3] with t ht
              have hs0 : sFlat t v = 0 := by simp [sFlat, flatBeta_eq_one_of_abs_le ht.le, hfΓ1]
              have hg0 : gFlat t v = contractionG 0 := by simp [gFlat, contractionG, hs0]
              simp [contractionDiscImm, kinkW, hg0, hΓ1, mul_assoc]
            have hd_u3 : HasDerivAt (fun t => contractionDiscImm (vec2 t v) 3)
                ((1 / 20) * (deriv kinkW (u / contrDelta) * contrDelta⁻¹)) u := by
              have hW := (hasDerivAt_kinkW (u / contrDelta)).differentiableAt.hasDerivAt
              have hdiv : HasDerivAt (fun t : ℝ => t / contrDelta) contrDelta⁻¹ u := by
                simpa using (hasDerivAt_id u).div_const contrDelta
              have hcomp : HasDerivAt (fun t => v / contractionG 0 + (1 / 20) * kinkW (t / contrDelta))
                  ((1 / 20) * (deriv kinkW (u / contrDelta) * contrDelta⁻¹)) u := by
                have h := (hasDerivAt_const u (v / contractionG 0)).fun_add
                  ((hW.comp u hdiv).const_mul (1 / 20 : ℝ))
                exact h.congr_deriv (by ring)
              exact hcomp.congr_of_eventuallyEq hev3
            intro hzero
            rcases kinkX_kinkW_deriv_ne_zero (u / contrDelta) with hXne | hWne
            · have h0 := congrArg (fun x : Euc 4 => x 0) hzero
              rw [hcoord_du 0, hd_u0.deriv, hΓ1] at h0
              have hXeq : 1 - 2 * kinkAlpha (u / contrDelta) * 1 -
                  2 * (u / contrDelta) * deriv kinkAlpha (u / contrDelta) * 1 =
                  deriv kinkX (u / contrDelta) := by
                rw [(hasDerivAt_kinkX (u / contrDelta)).deriv]; ring
              rw [hXeq] at h0
              exact hXne ((div_eq_zero_iff.mp h0).resolve_right (contractionG_pos v).ne')
            · have h3 := congrArg (fun x : Euc 4 => x 3) hzero
              rw [hcoord_du 3, hd_u3.deriv] at h3
              have hne : (1 / 20 : ℝ) * (deriv kinkW (u / contrDelta) * contrDelta⁻¹) ≠ 0 :=
                mul_ne_zero (by norm_num) (mul_ne_zero hWne (inv_ne_zero hd_pos.ne'))
              exact hne h3
          · have hev2 : (fun t => contractionDiscImm (vec2 t v) 2) =ᶠ[𝓝 u]
                (fun t => contractionH 0 + (v + 1 / 2) * (t / contrDelta) * contrGammaNeg v) := by
              have hopen : IsOpen {t : ℝ | |t| < 2 * contrDelta} :=
                isOpen_lt continuous_abs continuous_const
              have hu_lt2 : |u| < 2 * contrDelta := by
                have : |u / contrDelta| < 2 := by
                  nlinarith [sq_abs (u / contrDelta), abs_nonneg (u / contrDelta)]
                rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos] at this; exact this
              filter_upwards [hopen.mem_nhds hu_lt2] with t ht
              have hs0 : sFlat t v = 0 := by
                simp [sFlat, flatBeta_eq_one_of_abs_le (by linarith : |t| ≤ 3 * contrDelta), hfΓ1]
              have hη1 : kinkEta (t / contrDelta) = 1 := kinkEta_eq_one_of_sq_le (by
                have h : |t / contrDelta| < 2 := by
                  rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; exact ht
                nlinarith [sq_abs (t / contrDelta), abs_nonneg (t / contrDelta)])
              simp [contractionDiscImm, hs0, hη1, hΓp0]
            have hd_u2 : HasDerivAt (fun t => contractionDiscImm (vec2 t v) 2)
                ((v + 1 / 2) * contrDelta⁻¹ * contrGammaNeg v) u := by
              have hlin : HasDerivAt (fun t : ℝ =>
                  contractionH 0 + (v + 1 / 2) * (t / contrDelta) * contrGammaNeg v)
                  ((v + 1 / 2) * contrDelta⁻¹ * contrGammaNeg v) u := by
                have hdiv : HasDerivAt (fun t : ℝ => t / contrDelta) contrDelta⁻¹ u := by
                  simpa using (hasDerivAt_id u).div_const contrDelta
                have h := (hasDerivAt_const u (contractionH 0)).fun_add
                  ((hdiv.const_mul (v + 1 / 2)).mul_const (contrGammaNeg v))
                exact h.congr_deriv (by ring)
              exact hlin.congr_of_eventuallyEq hev2
            intro hzero
            have h2 := congrArg (fun x : Euc 4 => x 2) hzero
            rw [hcoord_du 2, hd_u2.deriv] at h2
            have hv_add : v + 1 / 2 ≠ 0 := by intro h; exact hv_nhalf (by linarith)
            exact mul_ne_zero (mul_ne_zero hv_add (inv_ne_zero hd_pos.ne')) hΓn_ne h2
  · -- Outside the `4δ`-strips: `contractionDiscImm = contractionDiscEmb` on an open neighborhood!
    push Not at hbox
    have hc1 : Continuous (fun q : Euc 2 => q 1) := (coord_contDiff (n := 2) (k := 0) 1).continuous
    have hopen : IsOpen {q : Euc 2 | 4 * contrDelta < |q 1 - 1 / 2| ∧ 4 * contrDelta < |q 1 + 1 / 2|} :=
      (isOpen_lt continuous_const (hc1.sub continuous_const).abs).inter
      (isOpen_lt continuous_const (hc1.add continuous_const).abs)
    have hev : contractionDiscImm =ᶠ[𝓝 p] contractionDiscEmb := by
      filter_upwards [hopen.mem_nhds hbox] with q hq
      have hfΓ : flatGamma (q 1) = 0 := flatGamma_eq_zero_outside hq.1.le hq.2.le
      have hΓp : contrGammaPos (q 1) = 0 := contrGammaPos_eq_zero_of_abs_ge (by linarith [hq.1])
      have hΓn : contrGammaNeg (q 1) = 0 := contrGammaNeg_eq_zero_of_abs_ge (by linarith [hq.2])
      have hΓ : contrGamma (q 1) = 0 := by simp [contrGamma, hΓp, hΓn]
      have hsF : sFlat (q 0) (q 1) = q 0 ^ 2 := by simp [sFlat, hfΓ]
      have hgF : gFlat (q 0) (q 1) = contractionG (q 0) := by simp [gFlat, contractionG, hsF]
      apply vec4_ext <;> simp [contractionDiscImm, contractionDiscEmb, hΓp, hΓn, hΓ, hsF, hgF]
    rw [hev.fderiv_eq]
    exact contractionDiscEmb_immersion hp

private lemma det_contrImm_matrix (A B C M : ℝ) :
    Matrix.det (Matrix.of ![![A, 0, A, 0], ![0, M, 0, M], ![0, 1, 0, -1], ![-B, C, B, C]] :
      Matrix (Fin 4) (Fin 4) ℝ) = 4 * A * B * M := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [Matrix.det_fin_three]
  simp [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  ring

/-- Exact opposite transverse signs `+1` and `-1` at the two double-point pairs of
`contractionDiscImm`. -/
lemma contractionDiscImm_transverseSigns :
    IsTransverseAt contractionDiscImm contractionDiscImm contrImmPosA contrImmPosB ∧
    transverseSign (rfl : 2 + 2 = 4) contractionDiscImm contractionDiscImm contrImmPosA contrImmPosB = 1 ∧
    IsTransverseAt contractionDiscImm contractionDiscImm contrImmNegA contrImmNegB ∧
    transverseSign (rfl : 2 + 2 = 4) contractionDiscImm contractionDiscImm contrImmNegA contrImmNegB = -1 := by
  have hd_pos : 0 < contrDelta := by norm_num [contrDelta]
  have hdet_at : ∀ v₀ : ℝ, v₀ = 1 / 2 ∨ v₀ = -1 / 2 →
      LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) contractionDiscImm contractionDiscImm
        (vec2 contrDelta v₀) (vec2 (-contrDelta) v₀)).toLinearMap =
        4 * (4 / contractionG v₀) * 1 * (2 * v₀ * (7 / 8 - v₀ ^ 2 / 2) / contractionG v₀ ^ 3) := by
    intro v₀ hv₀
    have hf1 : DifferentiableAt ℝ contractionDiscImm (vec2 contrDelta v₀) :=
      contractionDiscImm_contDiff.differentiable (by simp) _
    have hf2 : DifferentiableAt ℝ contractionDiscImm (vec2 (-contrDelta) v₀) :=
      contractionDiscImm_contDiff.differentiable (by simp) _
    rw [det_transverseDiffMap_eq_matrix_det hf1 hf2]
    have hΓ1 : contrGamma v₀ = 1 := by
      rcases hv₀ with rfl | rfl
      · have h1 : contrGammaPos (1 / 2) = 1 := by unfold contrGammaPos; simp [kinkGamma_eq_one_of_sq_le]
        have h2 : contrGammaNeg (1 / 2) = 0 := contrGammaNeg_eq_zero_of_abs_ge (by norm_num [contrDelta])
        unfold contrGamma; rw [h1, h2, add_zero]
      · have h1 : contrGammaPos (-1 / 2) = 0 := contrGammaPos_eq_zero_of_abs_ge (by norm_num [contrDelta])
        have h2 : contrGammaNeg (-1 / 2) = 1 := by unfold contrGammaNeg; norm_num [kinkGamma_eq_one_of_sq_le]
        unfold contrGamma; rw [h1, h2, zero_add]
    have hfΓ1 : flatGamma v₀ = 1 := by
      rcases hv₀ with rfl | rfl
      · exact flatGamma_eq_one_of_pos_box (by norm_num [contrDelta])
      · exact flatGamma_eq_one_of_neg_box (by norm_num [contrDelta])
    -- `∂_u` at `(±δ, v₀)`
    have hdu : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
        HasDerivAt (fun t => contractionDiscImm (vec2 t v₀))
          (vec4 (4 / contractionG v₀) 0 0 (-ε)) (ε * contrDelta) := by
      intro ε hε
      have hev : (fun t => contractionDiscImm (vec2 t v₀)) =ᶠ[𝓝 (ε * contrDelta)]
          (fun t => vec4 (contrDelta / contractionG v₀ * kinkX (t / contrDelta))
            (contractionH (v₀ ^ 2))
            (contractionH 0)
            (v₀ / contractionG 0 + (1 / 20) * kinkW (t / contrDelta))) := by
        have hopen : IsOpen {t : ℝ | |t| < 3 * contrDelta} :=
          isOpen_lt continuous_abs continuous_const
        have hmem : |ε * contrDelta| < 3 * contrDelta := by
          rcases hε with rfl | rfl <;> norm_num [contrDelta]
        filter_upwards [hopen.mem_nhds hmem] with t ht
        have hs0 : sFlat t v₀ = 0 := by simp [sFlat, flatBeta_eq_one_of_abs_le ht.le, hfΓ1]
        have hg0 : gFlat t v₀ = contractionG 0 := by simp [gFlat, contractionG, hs0]
        have hx2_zero : (v₀ - 1 / 2) * (t / contrDelta) * kinkEta (t / contrDelta) * contrGammaPos v₀ +
            (v₀ + 1 / 2) * (t / contrDelta) * kinkEta (t / contrDelta) * contrGammaNeg v₀ = 0 := by
          rcases hv₀ with rfl | rfl
          · have h2 : contrGammaNeg (1 / 2) = 0 := contrGammaNeg_eq_zero_of_abs_ge (by norm_num [contrDelta])
            rw [h2]; ring
          · have h1 : contrGammaPos (-1 / 2) = 0 := contrGammaPos_eq_zero_of_abs_ge (by norm_num [contrDelta])
            rw [h1]; ring
        apply vec4_ext
        · simp only [contractionDiscImm, vec4_zero, vec2_zero, vec2_one, kinkX, hΓ1, mul_one]
          field_simp [hd_pos.ne']
        · simp only [contractionDiscImm, vec4_one, vec2_one]
        · simp only [contractionDiscImm, vec4_two, vec2_zero, vec2_one, hs0]
          linarith
        · simp only [contractionDiscImm, vec4_three, vec2_zero, vec2_one, kinkW, hg0, hΓ1, mul_one]
          ring
      have hdiv : HasDerivAt (fun t : ℝ => t / contrDelta) contrDelta⁻¹ (ε * contrDelta) := by
        simpa using (hasDerivAt_id (ε * contrDelta)).div_const contrDelta
      have hXval : ε * contrDelta / contrDelta = ε := mul_div_cancel_right₀ ε hd_pos.ne'
      have hX : HasDerivAt kinkX 4 (ε * contrDelta / contrDelta) := by
        rw [hXval]
        rcases hε with rfl | rfl
        · rw [← deriv_kinkX_at_one]; exact (hasDerivAt_kinkX 1).differentiableAt.hasDerivAt
        · rw [← deriv_kinkX_at_neg_one]; exact (hasDerivAt_kinkX (-1)).differentiableAt.hasDerivAt
      have hW : HasDerivAt kinkW (-ε) (ε * contrDelta / contrDelta) := by
        rw [hXval]
        rcases hε with rfl | rfl
        · exact (hasDerivAt_kinkW 1).congr_deriv (by rw [← (hasDerivAt_kinkW 1).deriv, deriv_kinkW_at_one])
        · exact (hasDerivAt_kinkW (-1)).congr_deriv (by rw [← (hasDerivAt_kinkW (-1)).deriv, deriv_kinkW_at_neg_one]; norm_num)
      have h0 : HasDerivAt (fun t => contrDelta / contractionG v₀ * kinkX (t / contrDelta))
          (4 / contractionG v₀) (ε * contrDelta) := by
        have hc := (hX.comp (ε * contrDelta) hdiv).const_mul (contrDelta / contractionG v₀)
        exact hc.congr_deriv (by field_simp [hd_pos.ne', (contractionG_pos v₀).ne'])
      have h3 : HasDerivAt (fun t => v₀ / contractionG 0 + (1 / 20) * kinkW (t / contrDelta))
          (-ε) (ε * contrDelta) := by
        have hc := (hasDerivAt_const (ε * contrDelta) (v₀ / contractionG 0)).fun_add
          ((hW.comp (ε * contrDelta) hdiv).const_mul (1 / 20 : ℝ))
        exact hc.congr_deriv (by norm_num [contrDelta]; ring)
      exact (hasDerivAt_vec4 h0 (hasDerivAt_const _ _) (hasDerivAt_const _ _) h3).congr_of_eventuallyEq hev
    -- `∂_v` at `(±δ, v₀)`
    have hdv : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
        HasDerivAt (fun t => contractionDiscImm (vec2 (ε * contrDelta) t))
          (vec4 0 (2 * v₀ * (7 / 8 - v₀ ^ 2 / 2) / contractionG v₀ ^ 3) ε (contractionG 0)⁻¹) v₀ := by
      intro ε hε
      have hdiv_eq : ε * contrDelta / contrDelta = ε := mul_div_cancel_right₀ ε hd_pos.ne'
      have hα_half : kinkAlpha ε = 1 / 2 := by rcases hε with rfl | rfl <;> simp
      have hη_one : kinkEta ε = 1 := by rcases hε with rfl | rfl <;> exact kinkEta_eq_one_of_sq_le (by norm_num)
      have hβ_one : flatBeta (ε * contrDelta) = 1 :=
        flatBeta_eq_one_of_abs_le (by rcases hε with rfl | rfl <;> norm_num [contrDelta])
      have hsq_one : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hev : (fun t => contractionDiscImm (vec2 (ε * contrDelta) t)) =ᶠ[𝓝 v₀]
          (fun t => vec4 0 (contractionH (t ^ 2)) (contractionH 0 + (t - v₀) * ε) (t / contractionG 0)) := by
        have hopen : IsOpen {t : ℝ | |t - v₀| < contrDelta} :=
          isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
        filter_upwards [hopen.mem_nhds (by simpa using hd_pos)] with t ht
        have hΓpair : (v₀ = 1 / 2 → contrGammaPos t = 1 ∧ contrGammaNeg t = 0) ∧
            (v₀ = -1 / 2 → contrGammaPos t = 0 ∧ contrGammaNeg t = 1) := by
          constructor
          · intro hv1; rw [hv1] at ht
            refine ⟨kinkGamma_eq_one_of_sq_le ?_, contrGammaNeg_eq_zero_of_abs_ge ?_⟩
            · have h : |(t - 1 / 2) / contrDelta| < 1 := by
                rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith
              nlinarith [sq_abs ((t - 1 / 2) / contrDelta), abs_nonneg ((t - 1 / 2) / contrDelta)]
            · rw [abs_lt] at ht; rw [le_abs]; left; norm_num [contrDelta] at ht ⊢; linarith
          · intro hv1; rw [hv1] at ht
            have hadd : |t + 1 / 2| < contrDelta := by
              have : t - (-1 / 2 : ℝ) = t + 1 / 2 := by ring
              rwa [← this]
            refine ⟨contrGammaPos_eq_zero_of_abs_ge ?_, kinkGamma_eq_one_of_sq_le ?_⟩
            · rw [abs_lt] at hadd; rw [le_abs]; right; norm_num [contrDelta] at hadd ⊢; linarith
            · have h : |(t + 1 / 2) / contrDelta| < 1 := by
                rw [abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos]; linarith
              nlinarith [sq_abs ((t + 1 / 2) / contrDelta), abs_nonneg ((t + 1 / 2) / contrDelta)]
        have hΓt : contrGamma t = 1 := by
          rcases hv₀ with hv1 | hv1
          · obtain ⟨h1, h2⟩ := hΓpair.1 hv1; unfold contrGamma; rw [h1, h2, add_zero]
          · obtain ⟨h1, h2⟩ := hΓpair.2 hv1; unfold contrGamma; rw [h1, h2, zero_add]
        have hfΓt : flatGamma t = 1 := by
          rcases hv₀ with rfl | rfl
          · exact flatGamma_eq_one_of_pos_box (by linarith)
          · exact flatGamma_eq_one_of_neg_box (by
              have : t - (-1 / 2 : ℝ) = t + 1 / 2 := by ring
              rw [← this]; linarith)
        have hs0 : sFlat (ε * contrDelta) t = 0 := by simp [sFlat, hβ_one, hfΓt]
        have hg0 : gFlat (ε * contrDelta) t = contractionG 0 := by simp [gFlat, contractionG, hs0]
        apply vec4_ext
        · simp only [contractionDiscImm, vec4_zero, vec2_zero, vec2_one, hdiv_eq, hα_half, hΓt]
          ring
        · simp only [contractionDiscImm, vec4_one, vec2_one]
        · simp only [contractionDiscImm, vec4_two, vec2_zero, vec2_one, hs0, hdiv_eq, hη_one, mul_one]
          rcases hv₀ with rfl | rfl
          · obtain ⟨h1, h2⟩ := hΓpair.1 rfl; rw [h1, h2]; ring
          · obtain ⟨h1, h2⟩ := hΓpair.2 rfl; rw [h1, h2]; ring
        · simp only [contractionDiscImm, vec4_three, vec2_zero, vec2_one, hg0, hdiv_eq, hsq_one]
          ring
      have h2 : HasDerivAt (fun t => contractionH 0 + (t - v₀) * ε) ε v₀ := by
        have hsub : HasDerivAt (fun t : ℝ => t - v₀) 1 v₀ := by
          simpa using (hasDerivAt_id v₀).sub_const v₀
        exact ((hasDerivAt_const v₀ (contractionH 0)).fun_add (hsub.mul_const ε)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun t : ℝ => t / contractionG 0) (contractionG 0)⁻¹ v₀ := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id v₀).mul_const (contractionG 0)⁻¹
      exact (hasDerivAt_vec4 (hasDerivAt_const v₀ 0) (hasDerivAt_contractionH_sq v₀) h2 h3).congr_of_eventuallyEq hev
    have hdu1 := hdu 1 (Or.inl rfl); simp only [one_mul] at hdu1
    have hdu2 := hdu (-1) (Or.inr rfl); simp only [neg_one_mul, neg_neg] at hdu2
    have hdv1 := hdv 1 (Or.inl rfl); simp only [one_mul] at hdv1
    have hdv2 := hdv (-1) (Or.inr rfl); simp only [neg_one_mul] at hdv2
    have hmat : (Matrix.of fun i j : Fin 4 =>
          match j with
          | 0 => deriv (fun t => contractionDiscImm (vec2 t (vec2 contrDelta v₀ 1))) (vec2 contrDelta v₀ 0) i
          | 1 => deriv (fun t => contractionDiscImm (vec2 (vec2 contrDelta v₀ 0) t)) (vec2 contrDelta v₀ 1) i
          | 2 => deriv (fun t => contractionDiscImm (vec2 t (vec2 (-contrDelta) v₀ 1))) (vec2 (-contrDelta) v₀ 0) i
          | 3 => deriv (fun t => contractionDiscImm (vec2 (vec2 (-contrDelta) v₀ 0) t)) (vec2 (-contrDelta) v₀ 1) i) =
        Matrix.of ![![4 / contractionG v₀, 0, 4 / contractionG v₀, 0],
          ![0, 2 * v₀ * (7 / 8 - v₀ ^ 2 / 2) / contractionG v₀ ^ 3, 0,
            2 * v₀ * (7 / 8 - v₀ ^ 2 / 2) / contractionG v₀ ^ 3],
          ![0, 1, 0, -1],
          ![-1, (contractionG 0)⁻¹, 1, (contractionG 0)⁻¹]] := by
      ext i j
      fin_cases j <;> fin_cases i <;>
        simp [hdu1.deriv, hdv1.deriv, hdu2.deriv, hdv2.deriv]
    rw [hmat, det_contrImm_matrix]
  have hdet_pos : 0 < LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) contractionDiscImm
      contractionDiscImm contrImmPosA contrImmPosB).toLinearMap := by
    change 0 < LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) contractionDiscImm
      contractionDiscImm (vec2 contrDelta (1 / 2)) (vec2 (-contrDelta) (1 / 2))).toLinearMap
    rw [hdet_at (1 / 2) (Or.inl rfl)]
    have hg := contractionG_pos (1 / 2)
    positivity
  have hdet_neg : LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) contractionDiscImm
      contractionDiscImm contrImmNegA contrImmNegB).toLinearMap < 0 := by
    change LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) contractionDiscImm
      contractionDiscImm (vec2 contrDelta (-1 / 2)) (vec2 (-contrDelta) (-1 / 2))).toLinearMap < 0
    rw [hdet_at (-1 / 2) (Or.inr rfl)]
    have hg := contractionG_pos (-1 / 2)
    have h1 : 0 < 4 * (4 / contractionG (-1 / 2)) * 1 := by positivity
    have h2 : 2 * (-1 / 2 : ℝ) * (7 / 8 - (-1 / 2) ^ 2 / 2) / contractionG (-1 / 2) ^ 3 < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (pow_pos hg 3)
    exact mul_neg_of_pos_of_neg h1 h2
  refine ⟨fun _ => (transverseDiffMap_det_ne_zero_iff (rfl : 2 + 2 = 4) _ _ _ _).1 hdet_pos.ne',
    by unfold transverseSign; simp [hdet_pos],
    fun _ => (transverseDiffMap_det_ne_zero_iff (rfl : 2 + 2 = 4) _ _ _ _).1 hdet_neg.ne,
    by unfold transverseSign; simp [not_lt.mpr hdet_neg.le, hdet_neg]⟩

/-- **4D Model Symmetric Contraction Theorem (BKKPR §15.3)**:
On the standard capped punctured torus `S := modelCappedSurface4D` (`T² \ D²` with dual caps
`C_a, C_b` meeting uniquely at `corePt ∈ T²`):
1. **Embedded symmetric contraction (disjoint embedded caps)**: `contractionDiscEmb` is a `C^∞`
   smooth embedding of `closedBall 0 1` into `ℝ⁴` whose boundary equals `S.bdry = ∂(T² \ D²)`,
   whose interior misses `T²`, whose image is disjoint from `C_a ∪ C_b`, and which intersects
   each dual transverse plane `dualPlaneA`, `dualPlaneB` in an exact opposite-sign pair `+1, -1`.
2. **Immersed symmetric contraction (opposite-sign self-intersection pairs)**:
   `contractionDiscImm` is a `C^∞` immersion on `closedBall 0 1` agreeing identically with
   `contractionDiscEmb` on `sphere 0 1` (same boundary `∂(T² \ D²)`) whose self-intersections on
   `closedBall 0 1` consist of the exact opposite-sign pair of transverse double points
   `{contrImmPosA, contrImmPosB}` (`+1`) and `{contrImmNegA, contrImmNegB}` (`-1`), with total
   algebraic self-intersection sum `0`. -/
theorem model_symmetric_contraction_4d :
    let S := modelCappedSurface4D
    -- Part (1): Embedded symmetric contraction for disjoint embedded dual caps
    ContDiff ℝ ∞ contractionDiscEmb ∧
    contractionDiscEmb '' Metric.sphere (0 : Euc 2) 1 = S.bdry ∧
    Disjoint (contractionDiscEmb '' Metric.ball (0 : Euc 2) 1) S.torus ∧
    Disjoint (contractionDiscEmb '' Metric.closedBall (0 : Euc 2) 1) (S.capA ∪ S.capB) ∧
    Set.InjOn contractionDiscEmb (Metric.closedBall (0 : Euc 2) 1) ∧
    (∀ p ∈ Metric.closedBall (0 : Euc 2) 1, Function.Injective (fderiv ℝ contractionDiscEmb p)) ∧
    Topology.IsEmbedding ((Metric.closedBall (0 : Euc 2) 1).domRestrict contractionDiscEmb) ∧
    -- Part (2): Immersed symmetric contraction with opposite-sign self-intersection pair
    ContDiff ℝ ∞ contractionDiscImm ∧
    (∀ p ∈ Metric.sphere (0 : Euc 2) 1, contractionDiscImm p = contractionDiscEmb p) ∧
    contractionDiscImm '' Metric.sphere (0 : Euc 2) 1 = S.bdry ∧
    (∀ p ∈ Metric.closedBall (0 : Euc 2) 1, Function.Injective (fderiv ℝ contractionDiscImm p)) ∧
    contrImmPosA ∈ Metric.ball (0 : Euc 2) 1 ∧
    contrImmPosB ∈ Metric.ball (0 : Euc 2) 1 ∧
    contrImmNegA ∈ Metric.ball (0 : Euc 2) 1 ∧
    contrImmNegB ∈ Metric.ball (0 : Euc 2) 1 ∧
    contractionDiscImm contrImmPosA = contractionDiscImm contrImmPosB ∧
    contractionDiscImm contrImmNegA = contractionDiscImm contrImmNegB ∧
    (∀ p ∈ Metric.closedBall (0 : Euc 2) 1, ∀ q ∈ Metric.closedBall (0 : Euc 2) 1,
      contractionDiscImm p = contractionDiscImm q →
      p = q ∨
      (p = contrImmPosA ∧ q = contrImmPosB) ∨ (p = contrImmPosB ∧ q = contrImmPosA) ∨
      (p = contrImmNegA ∧ q = contrImmNegB) ∨ (p = contrImmNegB ∧ q = contrImmNegA)) ∧
    transverseSign (rfl : 2 + 2 = 4) contractionDiscImm contractionDiscImm
      contrImmPosA contrImmPosB = 1 ∧
    transverseSign (rfl : 2 + 2 = 4) contractionDiscImm contractionDiscImm
      contrImmNegA contrImmNegB = -1 := by
  have hbdry_emb : contractionDiscEmb '' Metric.sphere (0 : Euc 2) 1 = modelCappedSurface4D.bdry := by
    change contractionDiscEmb '' Metric.sphere (0 : Euc 2) 1 = punctureMap '' Metric.sphere (0 : Euc 2) 1
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, punctureMap_eq_contractionDiscEmb_on_sphere hp⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (punctureMap_eq_contractionDiscEmb_on_sphere hp).symm⟩
  have hbdry_imm : contractionDiscImm '' Metric.sphere (0 : Euc 2) 1 = modelCappedSurface4D.bdry := by
    rw [← hbdry_emb]
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (contractionDiscImm_eq_emb_on_sphere hp).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, contractionDiscImm_eq_emb_on_sphere hp⟩
  have hemb : Topology.IsEmbedding ((Metric.closedBall (0 : Euc 2) 1).domRestrict contractionDiscEmb) := by
    have : CompactSpace (Metric.closedBall (0 : Euc 2) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (contractionDiscEmb_contDiff.continuous.continuousOn.domRestrict.isClosedEmbedding
      (Set.injOn_iff_injective.mp contractionDiscEmb_injOn)).isEmbedding
  have hmem_ball : ∀ u v : ℝ, u ^ 2 + v ^ 2 < 1 → vec2 u v ∈ Metric.ball (0 : Euc 2) 1 := fun u v h => by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖vec2 u v‖ ^ 2 < 1 := by rw [norm_sq_vec2]; simpa using h
    nlinarith [norm_nonneg (vec2 u v)]
  obtain ⟨_, hs1, _, hs2⟩ := contractionDiscImm_transverseSigns
  exact ⟨contractionDiscEmb_contDiff, hbdry_emb,
    contractionDiscEmb_ball_disjoint_cliffordTorus,
    contractionDiscEmb_closedBall_disjoint_caps,
    contractionDiscEmb_injOn, fun _ hp => contractionDiscEmb_immersion hp, hemb,
    contractionDiscImm_contDiff, fun _ hp => contractionDiscImm_eq_emb_on_sphere hp,
    hbdry_imm, fun _ hp => contractionDiscImm_immersion hp,
    hmem_ball _ _ (by norm_num [contrDelta]),
    hmem_ball _ _ (by norm_num [contrDelta]),
    hmem_ball _ _ (by norm_num [contrDelta]),
    hmem_ball _ _ (by norm_num [contrDelta]),
    contractionDiscImm_double_points_eq.1,
    contractionDiscImm_double_points_eq.2,
    fun _ hp _ hq h => contractionDiscImm_double_points hp hq h,
    hs1, hs2⟩

end ModelCappedSurface4D

/-! ### Part 4: 4D Whitney Circle Construction (BKKPR Ch. 11 & Ch. 15) -/

section WhitneyCircle4D

/-- **4D Whitney Circle (`WhitneyCircle4D f₁ f₂ U₁ U₂`)**:
A pair of embedded `C¹` arcs `α₁ : [0, 1] → U₁` and `α₂ : [0, 1] → U₂` whose images `f₁ ∘ α₁` and
`f₂ ∘ α₂` connect two distinct opposite-sign transverse intersection points `q₊ = f₁ x₁₊ = f₂ x₂₊`
and `q₋ = f₁ x₁₋ = f₂ x₂₋` of `f₁` and `f₂` in `ℝ⁴`, meeting each other only at `{q₊, q₋}` and
avoiding all other intersections of `f₁` and `f₂` along their open interiors. -/
structure WhitneyCircle4D (f₁ f₂ : Euc 2 → Euc 4) (U₁ U₂ : Set (Euc 2)) where
  x₁_pos : Euc 2
  x₁_neg : Euc 2
  x₂_pos : Euc 2
  x₂_neg : Euc 2
  hx₁_pos : x₁_pos ∈ U₁
  hx₁_neg : x₁_neg ∈ U₁
  hx₂_pos : x₂_pos ∈ U₂
  hx₂_neg : x₂_neg ∈ U₂
  hinter_pos : f₁ x₁_pos = f₂ x₂_pos
  hinter_neg : f₁ x₁_neg = f₂ x₂_neg
  hdistinct : f₁ x₁_pos ≠ f₁ x₁_neg
  htrans_pos : IsTransverseAt f₁ f₂ x₁_pos x₂_pos
  htrans_neg : IsTransverseAt f₁ f₂ x₁_neg x₂_neg
  hopposite_sign :
    transverseSign (rfl : 2 + 2 = 4) f₁ f₂ x₁_pos x₂_pos =
      -transverseSign (rfl : 2 + 2 = 4) f₁ f₂ x₁_neg x₂_neg
  α₁ : ℝ → Euc 2
  α₂ : ℝ → Euc 2
  hα₁_c1 : ContDiff ℝ 1 α₁
  hα₂_c1 : ContDiff ℝ 1 α₂
  hα₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, α₁ t ∈ U₁
  hα₂_mem : ∀ t ∈ Icc (0 : ℝ) 1, α₂ t ∈ U₂
  hα₁_zero : α₁ 0 = x₁_pos
  hα₁_one : α₁ 1 = x₁_neg
  hα₂_zero : α₂ 0 = x₂_neg
  hα₂_one : α₂ 1 = x₂_pos
  hγ₁_inj : Set.InjOn (f₁ ∘ α₁) (Icc (0 : ℝ) 1)
  hγ₂_inj : Set.InjOn (f₂ ∘ α₂) (Icc (0 : ℝ) 1)
  hγ₁_imm : ∀ t ∈ Icc (0 : ℝ) 1, deriv (f₁ ∘ α₁) t ≠ 0
  hγ₂_imm : ∀ t ∈ Icc (0 : ℝ) 1, deriv (f₂ ∘ α₂) t ≠ 0
  hdisj_int : Disjoint ((f₁ ∘ α₁) '' Ioo (0 : ℝ) 1) ((f₂ ∘ α₂) '' Ioo (0 : ℝ) 1)
  hinter_arcs :
    ((f₁ ∘ α₁) '' Icc (0 : ℝ) 1) ∩ ((f₂ ∘ α₂) '' Icc (0 : ℝ) 1) = {f₁ x₁_pos, f₁ x₁_neg}
  havoid₁ : ∀ t ∈ Ioo (0 : ℝ) 1, f₁ (α₁ t) ∉ f₂ '' U₂
  havoid₂ : ∀ t ∈ Ioo (0 : ℝ) 1, f₂ (α₂ t) ∉ f₁ '' U₁

/-- **Whitney Arc Existence Avoiding Finite Obstructions in a Convex Open Domain `U ⊆ ℝ²`**:
Given a convex open set `U ⊆ Euc 2`, two distinct points `a, b ∈ U`, and a finite obstruction set
`B ⊆ Euc 2` with `a ∉ B` and `b ∉ B`, there exists a `C^∞` embedded arc `α : ℝ → Euc 2` on `[0, 1]`
joining `a` to `b` inside `U` and completely disjoint from `B`. -/
theorem exists_whitney_arcs_on_domain_avoiding_finite
    {U : Set (Euc 2)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {a b : Euc 2} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    {B : Set (Euc 2)} (hB : B.Finite) (haB : a ∉ B) (hbB : b ∉ B) :
    ∃ α : ℝ → Euc 2,
      ContDiff ℝ ∞ α ∧
      α 0 = a ∧ α 1 = b ∧
      (∀ t ∈ Icc (0 : ℝ) 1, α t ∈ U) ∧
      Set.InjOn α (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv α t ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, α t ∉ B := by
  let d : Euc 2 := b - a
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hab.symm
  let w : Euc 2 := vec2 (-d 1) (d 0)
  have hinner_dw : inner ℝ d w = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [w]
    ring
  have hnorm_w_sq : ‖w‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [norm_sq_vec2, norm_sq_vec2]; simp [w]; ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have : ‖d‖ ^ 2 = 0 := by rw [← hnorm_w_sq, hw0, norm_zero]; norm_num
    exact hd_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp this))
  -- Compact straight segment `ℓ(t) = (1 - t) • a + t • b` sits inside open convex `U`,
  -- so there exists a uniform ball radius `r > 0` around the segment inside `U`.
  let ℓ : ℝ → Euc 2 := fun t => (1 - t) • a + t • b
  have hℓ_mem : ∀ t ∈ Icc (0 : ℝ) 1, ℓ t ∈ U := fun t ht =>
    hU_conv ha hb (by linarith [ht.2]) ht.1 (by ring)
  have hrad : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (ℓ t) r ⊆ U := by
    have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (ℓ t) (2 * ρ) ⊆ U := by
      intro t ht
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open (ℓ t) (hℓ_mem t ht)
      exact ⟨ε / 2, half_pos hε, by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball⟩
    choose ρ hρ_pos hρ_sub using hloc
    have hℓ_cont : Continuous ℓ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    obtain ⟨F, hFcov⟩ := isCompact_Icc.elim_nhds_subcover'
      (fun t ht => ℓ ⁻¹' Metric.ball (ℓ t) (ρ t ht))
      (fun t ht => hℓ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (hρ_pos t ht)))
    have hFne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := hFcov (left_mem_Icc.mpr zero_le_one)
      simp [hempty] at h0
    let r : ℝ := F.inf' hFne (fun t => ρ t.1 t.2)
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hFne).2 fun t _ => hρ_pos t.1 t.2
    refine ⟨r, hr_pos, fun t ht x hx => ?_⟩
    have ht_cov := hFcov ht
    simp only [Set.mem_iUnion] at ht_cov
    obtain ⟨s, hsF, hts⟩ := ht_cov
    have hr_le : r ≤ ρ s.1 s.2 := Finset.inf'_le (fun z : {z // z ∈ Icc (0 : ℝ) 1} => ρ z.1 z.2) hsF
    refine hρ_sub s.1 s.2 ?_
    simp only [Set.mem_preimage, Metric.mem_ball] at hts
    rw [Metric.mem_ball] at hx ⊢
    calc dist x (ℓ s.1) ≤ dist x (ℓ t) + dist (ℓ t) (ℓ s.1) := dist_triangle _ _ _
      _ < r + ρ s.1 s.2 := add_lt_add hx hts
      _ ≤ 2 * ρ s.1 s.2 := by linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := hrad
  let αc : ℝ → ℝ → Euc 2 := fun c t => ℓ t + (c * t * (1 - t)) • w
  -- For each `p ∈ B`, at most ONE parameter `c ∈ ℝ` makes `αc c` pass through `p`!
  have hbad_sub : ∀ p ∈ B, ({c : ℝ | ∃ t ∈ Icc (0 : ℝ) 1, αc c t = p}).Subsingleton := by
    intro p hp c₁ ⟨t₁, ht₁, h1⟩ c₂ ⟨t₂, ht₂, h2⟩
    have hproj : ∀ c t, inner ℝ d (αc c t - a) = t * ‖d‖ ^ 2 := fun c t => by
      have hsub : αc c t - a = t • d + (c * t * (1 - t)) • w := by
        simp only [αc, ℓ, d, sub_smul, one_smul, smul_sub]
        abel
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, hinner_dw, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    have ht_eq : t₁ = t₂ := by
      have h1' := hproj c₁ t₁
      have h2' := hproj c₂ t₂
      rw [h1] at h1'; rw [h2] at h2'
      have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne)
      exact mul_right_cancel₀ hd2 (h1'.symm.trans h2')
    subst ht_eq
    have ht0 : t₁ ≠ 0 := by
      intro h; subst h; simp [αc, ℓ] at h1; exact haB (h1 ▸ hp)
    have ht1 : t₁ ≠ 1 := by
      intro h; subst h; simp [αc, ℓ] at h1; exact hbB (h1 ▸ hp)
    have heq_w : (c₁ * t₁ * (1 - t₁)) • w = (c₂ * t₁ * (1 - t₁)) • w := by
      have : ℓ t₁ + (c₁ * t₁ * (1 - t₁)) • w = ℓ t₁ + (c₂ * t₁ * (1 - t₁)) • w := h1.trans h2.symm
      exact add_left_cancel this
    have hcoef : c₁ * t₁ * (1 - t₁) = c₂ * t₁ * (1 - t₁) :=
      smul_left_injective ℝ hw_ne heq_w
    have hprod_ne : t₁ * (1 - t₁) ≠ 0 := mul_ne_zero ht0 (sub_ne_zero.mpr (Ne.symm ht1))
    have hcoef' : c₁ * (t₁ * (1 - t₁)) = c₂ * (t₁ * (1 - t₁)) := by linarith
    exact mul_right_cancel₀ hprod_ne hcoef'
  let badC : Set ℝ := ⋃ p ∈ B, {c : ℝ | ∃ t ∈ Icc (0 : ℝ) 1, αc c t = p}
  have hbad_fin : badC.Finite := hB.biUnion fun p hp => (hbad_sub p hp).finite
  let δ : ℝ := r / (‖w‖ + 1)
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  have hinf : (Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨c, hc_ioo, hc_not⟩ := (hinf.sdiff hbad_fin).nonempty
  refine ⟨αc c, ?_, by simp [αc, ℓ], by simp [αc, ℓ], ?_, ?_, ?_, ?_⟩
  · have hℓ_smooth : ContDiff ℝ ∞ ℓ :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    have hq_smooth : ContDiff ℝ ∞ (fun t : ℝ => c * t * (1 - t)) :=
      (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)
    exact hℓ_smooth.add (hq_smooth.smul contDiff_const)
  · intro t ht
    apply hr_sub t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : αc c t - ℓ t = (c * t * (1 - t)) • w := by simp [αc]
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have ht_le : |t * (1 - t)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg ht.1 (by linarith [ht.2]))]
      nlinarith [ht.1, ht.2]
    have hc_lt : |c| < δ := abs_lt.mpr hc_ioo
    have hprod_le : |c * t * (1 - t)| ≤ |c| := by
      have : c * t * (1 - t) = c * (t * (1 - t)) := by ring
      rw [this, abs_mul]
      nlinarith [abs_nonneg c]
    have hlt_r : δ * ‖w‖ < r := by
      have h1 : r / (‖w‖ + 1) * ‖w‖ < r / (‖w‖ + 1) * (‖w‖ + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hδ_pos
      rwa [div_mul_cancel₀ _ (by positivity : (‖w‖ + 1 : ℝ) ≠ 0)] at h1
    nlinarith [norm_nonneg w]
  · intro t₁ _ t₂ _ heq
    have hproj : ∀ t, inner ℝ d (αc c t - a) = t * ‖d‖ ^ 2 := fun t => by
      have hsub : αc c t - a = t • d + (c * t * (1 - t)) • w := by
        simp only [αc, ℓ, d, sub_smul, one_smul, smul_sub]; abel
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, hinner_dw, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    have h1 := hproj t₁; have h2 := hproj t₂
    rw [heq] at h1
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne)) (h1.symm.trans h2)
  · intro t _ hzero
    have hd_α : HasDerivAt (αc c) (d + (c * (1 - 2 * t)) • w) t := by
      have hℓ' : HasDerivAt ℓ d t := by
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) • a) ((-1 : ℝ) • a) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a |>.congr_deriv (by simp)
        have h2 : HasDerivAt (fun s : ℝ => s • b) ((1 : ℝ) • b) t := (hasDerivAt_id t).smul_const b
        exact (h1.add h2).congr_deriv (by simp [d]; abel)
      have hq' : HasDerivAt (fun s : ℝ => c * s * (1 - s)) (c * (1 - 2 * t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          exact ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
        exact (h1.fun_mul h2).congr_deriv (by ring)
      exact hℓ'.add (hq'.smul_const w)
    rw [hd_α.deriv] at hzero
    have h0 : inner ℝ d (d + (c * (1 - 2 * t)) • w) = 0 := by rw [hzero, inner_zero_right]
    rw [inner_add_right, inner_smul_right, hinner_dw, mul_zero, add_zero,
      real_inner_self_eq_norm_sq] at h0
    exact hd_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro t ht hmem
    exact hc_not (Set.mem_biUnion hmem ⟨t, ht, rfl⟩)

/-- **General 4D Whitney Circle Existence Theorem (BKKPR Ch. 11 & Ch. 15)**:
Given two `C¹` embedded surfaces `f₁, f₂ : Euc 2 → Euc 4` on convex open domains `U₁, U₂ ⊆ Euc 2`
that intersect transversely in finitely many points (for instance inside compact `K₁, K₂` via
`SardTransversality.finite_transverse_intersections`), and two distinct opposite-sign intersection
points `q₊ = f₁ x₁₊ = f₂ x₂₊` and `q₋ = f₁ x₁₋ = f₂ x₂₋`, there exists a `WhitneyCircle4D`
pairing `(x₁₊, x₂₊)` and `(x₁₋, x₂₋)` whose two smooth arcs avoid all other intersections! -/
theorem exists_whitney_circle_4d
    {U₁ U₂ : Set (Euc 2)} {f₁ f₂ : Euc 2 → Euc 4}
    (hU₁_open : IsOpen U₁) (hU₁_conv : Convex ℝ U₁)
    (hU₂_open : IsOpen U₂) (hU₂_conv : Convex ℝ U₂)
    (hf₁ : ContDiffOn ℝ 1 f₁ U₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (himm₁ : ∀ x ∈ U₁, Function.Injective (fderiv ℝ f₁ x))
    (himm₂ : ∀ x ∈ U₂, Function.Injective (fderiv ℝ f₂ x))
    (hinj₁ : Set.InjOn f₁ U₁) (hinj₂ : Set.InjOn f₂ U₂)
    (hfin : {p : Euc 2 × Euc 2 | p.1 ∈ U₁ ∧ p.2 ∈ U₂ ∧ f₁ p.1 = f₂ p.2}.Finite)
    {x₁_pos x₁_neg x₂_pos x₂_neg : Euc 2}
    (hx₁_pos : x₁_pos ∈ U₁) (hx₁_neg : x₁_neg ∈ U₁)
    (hx₂_pos : x₂_pos ∈ U₂) (hx₂_neg : x₂_neg ∈ U₂)
    (hinter_pos : f₁ x₁_pos = f₂ x₂_pos) (hinter_neg : f₁ x₁_neg = f₂ x₂_neg)
    (hdistinct : f₁ x₁_pos ≠ f₁ x₁_neg)
    (htrans_pos : IsTransverseAt f₁ f₂ x₁_pos x₂_pos)
    (htrans_neg : IsTransverseAt f₁ f₂ x₁_neg x₂_neg)
    (hopp : transverseSign (rfl : 2 + 2 = 4) f₁ f₂ x₁_pos x₂_pos =
      -transverseSign (rfl : 2 + 2 = 4) f₁ f₂ x₁_neg x₂_neg) :
    Nonempty (WhitneyCircle4D f₁ f₂ U₁ U₂) := by
  have hx₁_ne : x₁_pos ≠ x₁_neg := fun h => hdistinct (congrArg f₁ h)
  have hx₂_ne : x₂_neg ≠ x₂_pos := fun h => hdistinct (by rw [hinter_pos, hinter_neg, h])
  let B₁ : Set (Euc 2) := (Prod.fst '' {p : Euc 2 × Euc 2 | p.1 ∈ U₁ ∧ p.2 ∈ U₂ ∧ f₁ p.1 = f₂ p.2}) \
    {x₁_pos, x₁_neg}
  let B₂ : Set (Euc 2) := (Prod.snd '' {p : Euc 2 × Euc 2 | p.1 ∈ U₁ ∧ p.2 ∈ U₂ ∧ f₁ p.1 = f₂ p.2}) \
    {x₂_neg, x₂_pos}
  have hB₁_fin : B₁.Finite := (hfin.image Prod.fst).sdiff
  have hB₂_fin : B₂.Finite := (hfin.image Prod.snd).sdiff
  obtain ⟨α₁, hα₁_smooth, hα₁_0, hα₁_1, hα₁_mem, hα₁_inj, hα₁_imm, hα₁_avoid⟩ :=
    exists_whitney_arcs_on_domain_avoiding_finite hU₁_open hU₁_conv hx₁_pos hx₁_neg hx₁_ne
      hB₁_fin (fun h => h.2 (Or.inl rfl)) (fun h => h.2 (Or.inr rfl))
  obtain ⟨α₂, hα₂_smooth, hα₂_0, hα₂_1, hα₂_mem, hα₂_inj, hα₂_imm, hα₂_avoid⟩ :=
    exists_whitney_arcs_on_domain_avoiding_finite hU₂_open hU₂_conv hx₂_neg hx₂_pos hx₂_ne
      hB₂_fin (fun h => h.2 (Or.inl rfl)) (fun h => h.2 (Or.inr rfl))
  have havoid₁ : ∀ t ∈ Ioo (0 : ℝ) 1, f₁ (α₁ t) ∉ f₂ '' U₂ := by
    rintro t ht ⟨y, hyU₂, heq⟩
    have hmem_img : α₁ t ∈ Prod.fst '' {p : Euc 2 × Euc 2 | p.1 ∈ U₁ ∧ p.2 ∈ U₂ ∧ f₁ p.1 = f₂ p.2} :=
      ⟨(α₁ t, y), ⟨hα₁_mem t (Ioo_subset_Icc_self ht), hyU₂, heq.symm⟩, rfl⟩
    have hnot : α₁ t ∉ B₁ := hα₁_avoid t (Ioo_subset_Icc_self ht)
    have hor : α₁ t = x₁_pos ∨ α₁ t = x₁_neg := by
      by_contra h
      exact hnot ⟨hmem_img, h⟩
    rcases hor with h | h
    · have := hα₁_inj (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr zero_le_one) (h.trans hα₁_0.symm)
      linarith [ht.1]
    · have := hα₁_inj (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) (h.trans hα₁_1.symm)
      linarith [ht.2]
  have havoid₂ : ∀ t ∈ Ioo (0 : ℝ) 1, f₂ (α₂ t) ∉ f₁ '' U₁ := by
    rintro t ht ⟨x, hxU₁, heq⟩
    have hmem_img : α₂ t ∈ Prod.snd '' {p : Euc 2 × Euc 2 | p.1 ∈ U₁ ∧ p.2 ∈ U₂ ∧ f₁ p.1 = f₂ p.2} :=
      ⟨(x, α₂ t), ⟨hxU₁, hα₂_mem t (Ioo_subset_Icc_self ht), heq⟩, rfl⟩
    have hnot : α₂ t ∉ B₂ := hα₂_avoid t (Ioo_subset_Icc_self ht)
    have hor : α₂ t = x₂_neg ∨ α₂ t = x₂_pos := by
      by_contra h
      exact hnot ⟨hmem_img, h⟩
    rcases hor with h | h
    · have := hα₂_inj (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr zero_le_one) (h.trans hα₂_0.symm)
      linarith [ht.1]
    · have := hα₂_inj (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) (h.trans hα₂_1.symm)
      linarith [ht.2]
  refine ⟨{
    x₁_pos := x₁_pos, x₁_neg := x₁_neg, x₂_pos := x₂_pos, x₂_neg := x₂_neg
    hx₁_pos := hx₁_pos, hx₁_neg := hx₁_neg, hx₂_pos := hx₂_pos, hx₂_neg := hx₂_neg
    hinter_pos := hinter_pos, hinter_neg := hinter_neg, hdistinct := hdistinct
    htrans_pos := htrans_pos, htrans_neg := htrans_neg, hopposite_sign := hopp
    α₁ := α₁, α₂ := α₂
    hα₁_c1 := hα₁_smooth.of_le (by simp), hα₂_c1 := hα₂_smooth.of_le (by simp)
    hα₁_mem := hα₁_mem, hα₂_mem := hα₂_mem
    hα₁_zero := hα₁_0, hα₁_one := hα₁_1, hα₂_zero := hα₂_0, hα₂_one := hα₂_1
    hγ₁_inj := fun t₁ ht₁ t₂ ht₂ heq =>
      hα₁_inj ht₁ ht₂ (hinj₁ (hα₁_mem t₁ ht₁) (hα₁_mem t₂ ht₂) heq)
    hγ₂_inj := fun t₁ ht₁ t₂ ht₂ heq =>
      hα₂_inj ht₁ ht₂ (hinj₂ (hα₂_mem t₁ ht₁) (hα₂_mem t₂ ht₂) heq)
    hγ₁_imm := fun t ht => by
      have hdf : DifferentiableAt ℝ f₁ (α₁ t) :=
        (hf₁.contDiffAt (hU₁_open.mem_nhds (hα₁_mem t ht))).differentiableAt one_ne_zero
      have hdα : HasDerivAt α₁ (deriv α₁ t) t :=
        (hα₁_smooth.differentiable (by simp) t).hasDerivAt
      have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t hdα
      rw [hcomp.deriv]
      intro h0
      have hker := himm₁ (α₁ t) (hα₁_mem t ht) (h0.trans (map_zero _).symm)
      exact hα₁_imm t ht hker
    hγ₂_imm := fun t ht => by
      have hdf : DifferentiableAt ℝ f₂ (α₂ t) :=
        (hf₂.contDiffAt (hU₂_open.mem_nhds (hα₂_mem t ht))).differentiableAt one_ne_zero
      have hdα : HasDerivAt α₂ (deriv α₂ t) t :=
        (hα₂_smooth.differentiable (by simp) t).hasDerivAt
      have hcomp := hdf.hasFDerivAt.comp_hasDerivAt t hdα
      rw [hcomp.deriv]
      intro h0
      have hker := himm₂ (α₂ t) (hα₂_mem t ht) (h0.trans (map_zero _).symm)
      exact hα₂_imm t ht hker
    hdisj_int := by
      rw [Set.disjoint_left]
      rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
      exact havoid₁ t₁ ht₁ ⟨α₂ t₂, hα₂_mem t₂ (Ioo_subset_Icc_self ht₂), heq⟩
    hinter_arcs := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image, Function.comp_apply, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, heq⟩⟩
        by_cases h0 : t₁ = 0
        · left; rw [h0, hα₁_0]
        · by_cases h1 : t₁ = 1
          · right; rw [h1, hα₁_1]
          · exfalso
            exact havoid₁ t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h0), lt_of_le_of_ne ht₁.2 h1⟩
              ⟨α₂ t₂, hα₂_mem t₂ ht₂, heq⟩
      · rintro (rfl | rfl)
        · exact ⟨⟨0, left_mem_Icc.mpr zero_le_one, by rw [hα₁_0]⟩,
            ⟨1, right_mem_Icc.mpr zero_le_one, by rw [hα₂_1, hinter_pos]⟩⟩
        · exact ⟨⟨1, right_mem_Icc.mpr zero_le_one, by rw [hα₁_1]⟩,
            ⟨0, left_mem_Icc.mpr zero_le_one, by rw [hα₂_0, hinter_neg]⟩⟩
    havoid₁ := havoid₁
    havoid₂ := havoid₂ }⟩

/-- **Explicit 4D Whitney Circle for the Model Symmetric Contraction Disc**:
Constructs an explicit `WhitneyCircle4D contractionDiscEmb paramDualA (Metric.ball 0 1) Set.univ`
pairing the opposite-sign intersections `a₊ = (0, 1/2)` (`+1`) and `a₋ = (0, -1/2)` (`-1`) between
the contracted disc `contractionDiscEmb` and the dual transverse 2-plane `dualPlaneA`! -/
noncomputable def model_contraction_whitney_circle_4d :
    WhitneyCircle4D contractionDiscEmb paramDualA (Metric.ball (0 : Euc 2) 1) Set.univ := by
  obtain ⟨hset, hs_pos, hs_neg⟩ := contractionDiscEmb_inter_dualPlaneA
  have hmem_ball : ∀ v : ℝ, |v| < 1 → vec2 0 v ∈ Metric.ball (0 : Euc 2) 1 := fun v hv => by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖vec2 0 v‖ ^ 2 < 1 := by
      rw [norm_sq_vec2]; simp; nlinarith [sq_abs v, abs_nonneg v]
    nlinarith [norm_nonneg (vec2 0 v)]
  have htrans_pos : IsTransverseAt contractionDiscEmb paramDualA
      (vec2 0 (1 / 2)) (vec2 (contractionH 0) (1 / (2 * contractionG 0))) := by
    intro _
    apply (transverseDiffMap_det_ne_zero_iff (rfl : 2 + 2 = 4) _ _ _ _).1
    intro h0
    unfold transverseSign at hs_pos
    rw [h0] at hs_pos
    simp at hs_pos
  have htrans_neg : IsTransverseAt contractionDiscEmb paramDualA
      (vec2 0 (-1 / 2)) (vec2 (contractionH 0) (-1 / (2 * contractionG 0))) := by
    intro _
    apply (transverseDiffMap_det_ne_zero_iff (rfl : 2 + 2 = 4) _ _ _ _).1
    intro h0
    unfold transverseSign at hs_neg
    rw [h0] at hs_neg
    simp at hs_neg
  let α₁ : ℝ → Euc 2 := fun t => vec2 0 (1 / 2 - t)
  let α₂ : ℝ → Euc 2 := fun t => vec2 (contractionH 0) ((t - 1 / 2) / contractionG 0)
  have hg0 : 0 < contractionG 0 := contractionG_pos 0
  have hinter_pos : contractionDiscEmb (vec2 0 (1 / 2)) =
      paramDualA (vec2 (contractionH 0) (1 / (2 * contractionG 0))) := by
    apply vec4_ext
    · simp [contractionDiscEmb, paramDualA]
    · simp only [contractionDiscEmb, paramDualA, vec4_one, vec2_one, contractionH]; norm_num
    · simp [contractionDiscEmb, paramDualA]
    · simp only [contractionDiscEmb, paramDualA, vec4_three, vec2_zero, vec2_one]; ring
  have hinter_neg : contractionDiscEmb (vec2 0 (-1 / 2)) =
      paramDualA (vec2 (contractionH 0) (-1 / (2 * contractionG 0))) := by
    apply vec4_ext
    · simp [contractionDiscEmb, paramDualA]
    · simp only [contractionDiscEmb, paramDualA, vec4_one, vec2_one, contractionH]; norm_num
    · simp [contractionDiscEmb, paramDualA]
    · simp only [contractionDiscEmb, paramDualA, vec4_three, vec2_zero, vec2_one]; ring
  have hα₁_mem : ∀ t ∈ Icc (0 : ℝ) 1, α₁ t ∈ Metric.ball (0 : Euc 2) 1 := fun t ht =>
    hmem_ball (1 / 2 - t) (abs_lt.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have havoid₁ : ∀ t ∈ Ioo (0 : ℝ) 1, contractionDiscEmb (α₁ t) ∉ paramDualA '' Set.univ := by
    rintro t ht ⟨y, _, heq⟩
    have hmem : α₁ t ∈ {p : Euc 2 | contractionDiscEmb p ∈ dualPlaneA} := by
      change contractionDiscEmb (α₁ t) ∈ dualPlaneA
      rw [← heq]; exact ⟨rfl, rfl⟩
    rw [hset] at hmem
    rcases hmem with h | h
    · have h1 := congrArg (fun p : Euc 2 => p 1) h; simp [α₁] at h1; linarith [ht.1]
    · have h1 := congrArg (fun p : Euc 2 => p 1) h; simp [α₁] at h1; linarith [ht.2]
  have havoid₂ : ∀ t ∈ Ioo (0 : ℝ) 1,
      paramDualA (α₂ t) ∉ contractionDiscEmb '' Metric.ball (0 : Euc 2) 1 := by
    rintro t ht ⟨p, _, heq⟩
    have hmem : p ∈ {q : Euc 2 | contractionDiscEmb q ∈ dualPlaneA} := by
      change contractionDiscEmb p ∈ dualPlaneA
      rw [heq]; exact ⟨rfl, rfl⟩
    rw [hset] at hmem
    rcases hmem with rfl | rfl
    · have h3 := congrArg (fun x : Euc 4 => x 3) heq
      simp only [contractionDiscEmb, paramDualA, α₂, vec4_three, vec2_zero, vec2_one] at h3
      have := (div_left_inj' hg0.ne').mp h3
      linarith [ht.2]
    · have h3 := congrArg (fun x : Euc 4 => x 3) heq
      simp only [contractionDiscEmb, paramDualA, α₂, vec4_three, vec2_zero, vec2_one] at h3
      have := (div_left_inj' hg0.ne').mp h3
      linarith [ht.1]
  exact {
    x₁_pos := vec2 0 (1 / 2)
    x₁_neg := vec2 0 (-1 / 2)
    x₂_pos := vec2 (contractionH 0) (1 / (2 * contractionG 0))
    x₂_neg := vec2 (contractionH 0) (-1 / (2 * contractionG 0))
    hx₁_pos := hmem_ball (1 / 2) (by norm_num)
    hx₁_neg := hmem_ball (-1 / 2) (by norm_num)
    hx₂_pos := trivial
    hx₂_neg := trivial
    hinter_pos := hinter_pos
    hinter_neg := hinter_neg
    hdistinct := fun h => by
      have h3 := congrArg (fun x : Euc 4 => x 3) h
      simp only [contractionDiscEmb, vec4_three, vec2_zero, vec2_one] at h3
      have := (div_left_inj' hg0.ne').mp h3
      linarith
    htrans_pos := htrans_pos
    htrans_neg := htrans_neg
    hopposite_sign := by rw [hs_pos, hs_neg]; norm_num
    α₁ := α₁
    α₂ := α₂
    hα₁_c1 := contDiff_vec2 contDiff_const (contDiff_const.sub contDiff_id)
    hα₂_c1 := contDiff_vec2 contDiff_const ((contDiff_id.sub contDiff_const).div_const _)
    hα₁_mem := hα₁_mem
    hα₂_mem := fun _ _ => trivial
    hα₁_zero := by apply vec2_ext <;> simp [α₁]
    hα₁_one := by apply vec2_ext <;> (simp [α₁]; try norm_num)
    hα₂_zero := by apply vec2_ext <;> (simp [α₂]; try ring)
    hα₂_one := by apply vec2_ext <;> (simp [α₂]; try ring)
    hγ₁_inj := fun t₁ ht₁ t₂ ht₂ heq => by
      have hα := contractionDiscEmb_injOn (Metric.ball_subset_closedBall (hα₁_mem t₁ ht₁))
        (Metric.ball_subset_closedBall (hα₁_mem t₂ ht₂)) heq
      have h1 := congrArg (fun p : Euc 2 => p 1) hα
      simp [α₁] at h1; linarith
    hγ₂_inj := fun t₁ _ t₂ _ heq => by
      have h3 := congrArg (fun x : Euc 4 => x 3) heq
      simp only [Function.comp_apply, paramDualA, α₂, vec4_three, vec2_one] at h3
      have := (div_left_inj' hg0.ne').mp h3
      linarith
    hγ₁_imm := fun t _ h0 => by
      have h3 : HasDerivAt (fun s => (contractionDiscEmb ∘ α₁) s 3) (-(contractionG 0)⁻¹) t := by
        have hfun : (fun s => (contractionDiscEmb ∘ α₁) s 3) =
            fun s => (1 / 2 - s) * (contractionG 0)⁻¹ := by
          funext s; simp [Function.comp_apply, contractionDiscEmb, α₁, div_eq_mul_inv]
        rw [hfun]
        exact (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).mul_const
          (contractionG 0)⁻¹).congr_deriv (by ring)
      have hdiff : DifferentiableAt ℝ (contractionDiscEmb ∘ α₁) t :=
        (contractionDiscEmb_contDiff.differentiable (by simp) _).comp t
          ((contDiff_vec2 (k := 1) contDiff_const (contDiff_const.sub contDiff_id)).differentiable
            one_ne_zero t)
      have hc := congrArg (fun x : Euc 4 => x 3) h0
      rw [deriv_coord_euc4 hdiff 3, h3.deriv] at hc
      exact (neg_ne_zero.mpr (inv_ne_zero hg0.ne')) hc
    hγ₂_imm := fun t _ h0 => by
      have h3 : HasDerivAt (fun s => (paramDualA ∘ α₂) s 3) ((contractionG 0)⁻¹) t := by
        have hfun : (fun s => (paramDualA ∘ α₂) s 3) =
            fun s => (s - 1 / 2) * (contractionG 0)⁻¹ := by
          funext s; simp [Function.comp_apply, paramDualA, α₂, div_eq_mul_inv]
        rw [hfun]
        exact (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).mul_const
          (contractionG 0)⁻¹).congr_deriv (by ring)
      have hdiff : DifferentiableAt ℝ (paramDualA ∘ α₂) t :=
        ((contDiff_vec4 (k := 1) contDiff_const contDiff_const (coord_contDiff 0)
          (coord_contDiff 1)).differentiable one_ne_zero _).comp t
          ((contDiff_vec2 (k := 1) contDiff_const
            ((contDiff_id.sub contDiff_const).div_const _)).differentiable one_ne_zero t)
      have hc := congrArg (fun x : Euc 4 => x 3) h0
      rw [deriv_coord_euc4 hdiff 3, h3.deriv] at hc
      exact (inv_ne_zero hg0.ne') hc
    hdisj_int := by
      rw [Set.disjoint_left]
      rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, _, heq⟩
      exact havoid₁ t₁ ht₁ ⟨α₂ t₂, trivial, heq⟩
    hinter_arcs := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image, Function.comp_apply, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨t₁, ht₁, rfl⟩, ⟨t₂, _, heq⟩⟩
        by_cases h0 : t₁ = 0
        · left; rw [h0]; congr 1; apply vec2_ext <;> simp [α₁]
        · by_cases h1 : t₁ = 1
          · right; rw [h1]; congr 1; apply vec2_ext <;> (simp [α₁]; try norm_num)
          · exfalso
            exact havoid₁ t₁ ⟨lt_of_le_of_ne ht₁.1 (Ne.symm h0), lt_of_le_of_ne ht₁.2 h1⟩
              ⟨α₂ t₂, trivial, heq⟩
      · rintro (rfl | rfl)
        · refine ⟨⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩, ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩⟩
          · congr 1; apply vec2_ext <;> simp [α₁]
          · rw [hinter_pos]; congr 1; apply vec2_ext <;> (simp [α₂]; try ring)
        · refine ⟨⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩, ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩⟩
          · congr 1; apply vec2_ext <;> (simp [α₁]; try norm_num)
          · rw [hinter_neg]; congr 1; apply vec2_ext <;> (simp [α₂]; try ring)
    havoid₁ := havoid₁
    havoid₂ := havoid₂ }

end WhitneyCircle4D

end Poincare4DModern.DiffTop
