import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Explicit 4-Manifold Surface Operations in `ℝ⁴` (BKKPR Ch. 15.1–15.2)

This file formalizes the fundamental explicit local 4-dimensional surface models and geometric
operations of Behrens–Kalmár–Kim–Powell–Ray (*The Disc Embedding Theorem*, Ch. 15.1–15.2 &
Fig. 20.2) in `Euc 4 := EuclideanSpace ℝ (Fin 4)`:

1. **Part 1 — The Clifford Torus, Canonical Framing, Meridional Discs, and Whitney Disc
   Intersection (BKKPR §15.1 & Fig. 20.2)**:
   - Standard transverse coordinate 2-planes `PlaneA`, `PlaneB` intersecting uniquely at `0`.
   - `CliffordTorus r`, explicit homeomorphism `cliffordTorus_homeomorph_torus` to `S¹ × S¹`,
     disjointness from `PlaneA ∪ PlaneB`.
   - Canonical smooth orthonormal normal framing `cliffordFraming r` and explicit open tubular
     neighborhood homeomorphism `cliffordTorus_tubular_homeomorph` disjoint from `PlaneA ∪ PlaneB`.
   - Dual meridional discs `meridionalDiscA r`, `meridionalDiscB r` (and opposite-point discs
     `meridionalDiscA_opp r`, `meridionalDiscB_opp r`), each homeomorphic to `D²`, hitting the
     complementary plane once and intersecting each other once on the Clifford torus.
   - Local `ModelWhitneyQuarter` intersecting `CliffordTorus r` transversely in the single point
     `(r, 0, r, 0)` while remaining completely disjoint from both opposite meridional discs
     (formalizing BKKPR Fig. 20.2).

2. **Part 2 — Explicit Model Tubing Operation in `ℝ⁴` (BKKPR §15.2.1)**:
   - `TubedSurface ε` connecting two parallel transverse sheets `Sheet₀`, `Sheet₁` along a
     meridional tube `Tube ε` around an arc in `PlaneA`.
   - Disjointness from `PlaneA` (`tubedSurface_disjoint_planeA`), agreement with `Sheet₀ ∪ Sheet₁`
     outside a compact neighborhood (`tubedSurface_eq_outside`, `tubedSurface_eq_outside_box`),
     explicit annulus homeomorphism on the compact region (`tubedSurface_homeomorph_annulus`), and
     simultaneous `k`-fold pairwise disjoint parallel push-off tubings
     (`tubedSurface_parallel_pushoffs`, BKKPR Fig. 15.3).

3. **Part 3 — Explicit Model Boundary Twisting in `ℝ⁴` (BKKPR §15.2.2)**:
   - Globally `C^∞` embedded boundary-twisted half-plane `boundaryTwist s : ℝ × ℝ → Euc 4`
     supported in `[-1, 1] × [0, 1]`, fixing the boundary `v = 0` and agreeing with
     `UntwistedHalfPlane` outside (`boundaryTwist_eq_untwisted_outside`).
   - Exact single transverse interior intersection with `PlaneA` at `(0, 1/2)` for `s = ±1`
     (`boundaryTwist_inter_planeA_interior_eq_singleton`, `boundaryTwist_transverse_at_inter`)
     with Jacobian determinant `s * π`.
   - Exact full-turn winding (`±1` framing twist) of the inward normal framing along `v = 0`
     (`boundaryTwist_winding_one`).

4. **Part 4 — Explicit Model Pushing Down in `ℝ⁴` (BKKPR §15.2.4, Fig. 15.6)**:
   - Explicit compactly supported ambient isotopy `pushDownHomeo : ℝ → (Euc 4 ≃ₜ Euc 4)` pushing
     `SheetC` off `HalfB` across `∂HalfB ⊆ PlaneA` (`model_push_down_4d`), completely eliminating
     the intersection with `HalfB` at the cost of exactly two distinct transverse intersection
     points with `PlaneA` of opposite orientation signs (`±8 * √(1/2)`).
-/

set_option autoImplicit false

namespace Poincare4DModern.DiffTop

open Set Metric Topology Function
open scoped Topology ContDiff Matrix RealInnerProductSpace

/-- Local shorthand for `n`-dimensional Euclidean space `ℝⁿ` (definitionally equal to
`Poincare4DModern.DiffTop.Euc` without introducing a duplicate global declaration). -/
local macro "Euc" n:term:max : term => `(EuclideanSpace ℝ (Fin $n))

/-! ## Private Euclidean and Analytic Helpers -/

section Helpers

private lemma euc2_ext {x y : Euc 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euc4_ext {x y : Euc 4} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma norm_sq_euc2 (x : Euc 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euc4 (x : Euc 4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

private lemma continuous_euc2_coord (i : Fin 2) : Continuous (fun x : Euc 2 => x i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma continuous_euc4_coord (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 4) ℝ).continuous

private lemma continuous_toLp2 {α : Type*} [TopologicalSpace α] {f₀ f₁ : α → ℝ}
    (h0 : Continuous f₀) (h1 : Continuous f₁) :
    Continuous (fun a => (WithLp.toLp 2 ![f₀ a, f₁ a] : Euc 2)) := by
  have hpi : Continuous (fun a => ![f₀ a, f₁ a]) :=
    continuous_pi fun i => by fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private lemma continuous_toLp4 {α : Type*} [TopologicalSpace α] {f₀ f₁ f₂ f₃ : α → ℝ}
    (h0 : Continuous f₀) (h1 : Continuous f₁) (h2 : Continuous f₂) (h3 : Continuous f₃) :
    Continuous (fun a => (WithLp.toLp 2 ![f₀ a, f₁ a, f₂ a, f₃ a] : Euc 4)) := by
  have hpi : Continuous (fun a => ![f₀ a, f₁ a, f₂ a, f₃ a]) :=
    continuous_pi fun i => by fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi

private lemma contDiff_toLp4 {n : ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ f₃ : E → ℝ}
    (h0 : ContDiff ℝ n f₀) (h1 : ContDiff ℝ n f₁)
    (h2 : ContDiff ℝ n f₂) (h3 : ContDiff ℝ n f₃) :
    ContDiff ℝ n (fun a => (WithLp.toLp 2 ![f₀ a, f₁ a, f₂ a, f₃ a] : Euc 4)) := by
  have hpi : ContDiff ℝ n (fun a => ![f₀ a, f₁ a, f₂ a, f₃ a]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

private lemma hasDerivAt_toLp4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {f₀' f₁' f₂' f₃' t : ℝ}
    (h0 : HasDerivAt f₀ f₀' t) (h1 : HasDerivAt f₁ f₁' t)
    (h2 : HasDerivAt f₂ f₂' t) (h3 : HasDerivAt f₃ f₃' t) :
    HasDerivAt (fun s => (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : Euc 4))
      (WithLp.toLp 2 ![f₀', f₁', f₂', f₃']) t := by
  have hpi : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s, f₃ s]) ![f₀', f₁', f₂', f₃'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hpi

private lemma mem_sphere_euc2_iff {p : Euc 2} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere (0 : Euc 2) r ↔ p 0 ^ 2 + p 1 ^ 2 = r ^ 2 := by
  rw [Metric.mem_sphere, dist_zero_right, ← norm_sq_euc2]
  constructor
  · intro h
    rw [h]
  · intro h
    nlinarith [norm_nonneg p]

private lemma mem_closedBall_euc2_iff {p : Euc 2} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall (0 : Euc 2) r ↔ p 0 ^ 2 + p 1 ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← norm_sq_euc2]
  constructor
  · intro h
    nlinarith [norm_nonneg p]
  · intro h
    nlinarith [norm_nonneg p]

private lemma mem_ball_euc2_iff {p : Euc 2} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.ball (0 : Euc 2) r ↔ p 0 ^ 2 + p 1 ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right, ← norm_sq_euc2]
  constructor
  · intro h
    nlinarith [norm_nonneg p]
  · intro h
    nlinarith [norm_nonneg p]

/-- 4×4 intersection Jacobian matrix whose columns are the tangent vectors
`∂₁f, ∂₂f, ∂₁g, ∂₂g` of two parametrized 2-sheets `f, g : ℝ × ℝ → Euc 4` at `(u, v)`. -/
noncomputable def sheetIntersectionMatrix (f g : ℝ × ℝ → Euc 4) (u v : ℝ × ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    match j with
    | 0 => deriv (fun s => f (s, u.2)) u.1 i
    | 1 => deriv (fun s => f (u.1, s)) u.2 i
    | 2 => deriv (fun s => g (s, v.2)) v.1 i
    | 3 => deriv (fun s => g (v.1, s)) v.2 i

private lemma det_fin4_of (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℝ) :
    Matrix.det (Matrix.of
      ![![a00, a01, a02, a03],
        ![a10, a11, a12, a13],
        ![a20, a21, a22, a23],
        ![a30, a31, a32, a33]] : Matrix (Fin 4) (Fin 4) ℝ) =
    a00 * (a11 * a22 * a33 - a11 * a23 * a32 - a12 * a21 * a33 + a12 * a23 * a31 +
      a13 * a21 * a32 - a13 * a22 * a31) -
    a01 * (a10 * a22 * a33 - a10 * a23 * a32 - a12 * a20 * a33 + a12 * a23 * a30 +
      a13 * a20 * a32 - a13 * a22 * a30) +
    a02 * (a10 * a21 * a33 - a10 * a23 * a31 - a11 * a20 * a33 + a11 * a23 * a30 +
      a13 * a20 * a31 - a13 * a21 * a30) -
    a03 * (a10 * a21 * a32 - a10 * a22 * a31 - a11 * a20 * a32 + a11 * a22 * a30 +
      a12 * a20 * a31 - a12 * a21 * a30) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  norm_num [Fin.lt_def, Fin.castSucc, Fin.succ]
  ring

private lemma hasDerivAt_expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (-(-(x ^ 2)⁻¹))) x :=
    ((hasDerivAt_inv hx.ne').neg).exp
  have h2 : Real.exp (-x⁻¹) * -(-(x ^ 2)⁻¹) = Real.exp (-x⁻¹) * x⁻¹ ^ 2 := by
    rw [neg_neg, inv_pow]
  rw [h2] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.mpr hy]

private lemma hasDerivAt_smoothTransition_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt Real.smoothTransition
      ((Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) +
        expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hg : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x :=
    hasDerivAt_expNegInvGlue_of_pos hx.1
  have hh_inner : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hh : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-(Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2)) x := by
    have hcomp := (hasDerivAt_expNegInvGlue_of_pos h1x).comp x hh_inner
    simpa [Function.comp_def] using hcomp
  have hdiv := hg.fun_div (hg.fun_add hh) (Real.smoothTransition.pos_denom x).ne'
  have hfun : Real.smoothTransition =
      fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)) := rfl
  rw [hfun]
  convert hdiv using 1
  ring

private lemma strictMonoOn_smoothTransition :
    StrictMonoOn Real.smoothTransition (Icc (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_smoothTransition_of_mem_Ioo hx).deriv]
  have hxpos : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hg : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hxpos
  have hh : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos h1x
  have hnum : 0 < Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) +
      expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2) := by
    have h1 : 0 < Real.exp (-x⁻¹) * x⁻¹ ^ 2 * expNegInvGlue (1 - x) := by positivity
    have h2 : 0 < expNegInvGlue x * (Real.exp (-(1 - x)⁻¹) * (1 - x)⁻¹ ^ 2) := by positivity
    linarith
  have hden : 0 < (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 := by positivity
  exact div_pos hnum hden

private lemma smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  unfold Real.smoothTransition
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1]
  have hpos : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  field_simp [hpos.ne']
  ring

private lemma smoothTransition_eq_half_iff {x : ℝ} :
    Real.smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  constructor
  · intro hx
    have hgt : 0 < x := by
      by_contra hle
      push Not at hle
      rw [Real.smoothTransition.zero_of_nonpos hle] at hx
      norm_num at hx
    have hlt : x < 1 := by
      by_contra hge
      push Not at hge
      rw [Real.smoothTransition.one_of_one_le hge] at hx
      norm_num at hx
    exact strictMonoOn_smoothTransition.injOn ⟨hgt.le, hlt.le⟩ ⟨by norm_num, by norm_num⟩
      (hx.trans smoothTransition_half.symm)
  · rintro rfl
    exact smoothTransition_half

private lemma hasDerivAt_smoothTransition_half :
    HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have h := hasDerivAt_smoothTransition_of_mem_Ioo (x := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  convert h using 1
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hinv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hval : expNegInvGlue (1 / 2) = Real.exp (-2) := by
    simp [expNegInvGlue]
  rw [hsub, hval, hinv]
  have hexp : Real.exp (-2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]
  ring

end Helpers

/-! ## Part 1 — The Clifford Torus, Canonical Framing, Meridional Discs, and Whitney Disc
Intersection (BKKPR §15.1 & Fig. 20.2) -/

section CliffordTorus

/-- The standard `xy`-coordinate 2-plane `{x ∈ ℝ⁴ | x₂ = 0 ∧ x₃ = 0}`. -/
def PlaneA : Set (Euc 4) :=
  {x | x 2 = 0 ∧ x 3 = 0}

/-- The standard `zw`-coordinate 2-plane `{x ∈ ℝ⁴ | x₀ = 0 ∧ x₁ = 0}`. -/
def PlaneB : Set (Euc 4) :=
  {x | x 0 = 0 ∧ x 1 = 0}

/-- The two standard coordinate 2-planes `PlaneA` and `PlaneB` intersect transversely at the single
point `0`. -/
theorem planeA_inter_planeB : PlaneA ∩ PlaneB = {0} := by
  ext x
  simp only [mem_inter_iff, PlaneA, PlaneB, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h2, h3⟩, ⟨h0, h1⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The Clifford torus of radius `r > 0` around the double point `0 = PlaneA ∩ PlaneB`:
`T(r) = {x ∈ ℝ⁴ | x₀² + x₁² = r² ∧ x₂² + x₃² = r²}`. -/
def CliffordTorus (r : ℝ) : Set (Euc 4) :=
  {x | (x 0) ^ 2 + (x 1) ^ 2 = r ^ 2 ∧ (x 2) ^ 2 + (x 3) ^ 2 = r ^ 2}

/-- Explicit homeomorphism `CliffordTorus r ≃ₜ S¹ × S¹` sending
`(x₀, x₁, x₂, x₃) ↦ (r⁻¹ • (x₀, x₁), r⁻¹ • (x₂, x₃))`. -/
noncomputable def cliffordTorus_homeomorph_torus {r : ℝ} (hr : 0 < r) :
    CliffordTorus r ≃ₜ (Metric.sphere (0 : Euc 2) 1 × Metric.sphere (0 : Euc 2) 1) where
  toFun x :=
    (⟨WithLp.toLp 2 ![x.1 0 / r, x.1 1 / r], by
        rw [mem_sphere_euc2_iff zero_le_one]
        change (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2 = 1 ^ 2
        have h := x.2.1
        field_simp [hr.ne']
        linarith⟩,
     ⟨WithLp.toLp 2 ![x.1 2 / r, x.1 3 / r], by
        rw [mem_sphere_euc2_iff zero_le_one]
        change (x.1 2 / r) ^ 2 + (x.1 3 / r) ^ 2 = 1 ^ 2
        have h := x.2.2
        field_simp [hr.ne']
        linarith⟩)
  invFun pq :=
    ⟨WithLp.toLp 2 ![r * pq.1.1 0, r * pq.1.1 1, r * pq.2.1 0, r * pq.2.1 1], by
      have hp := (mem_sphere_euc2_iff zero_le_one).mp pq.1.2
      have hq := (mem_sphere_euc2_iff zero_le_one).mp pq.2.2
      constructor
      · change (r * pq.1.1 0) ^ 2 + (r * pq.1.1 1) ^ 2 = r ^ 2
        nlinarith
      · change (r * pq.2.1 0) ^ 2 + (r * pq.2.1 1) ^ 2 = r ^ 2
        nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    apply euc4_ext <;> simp [mul_div_cancel₀ _ hr.ne']
  right_inv pq := by
    apply Prod.ext
    · apply Subtype.ext
      apply euc2_ext <;> simp [mul_div_cancel_left₀ _ hr.ne']
    · apply Subtype.ext
      apply euc2_ext <;> simp [mul_div_cancel_left₀ _ hr.ne']
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_toLp2
        (((continuous_euc4_coord 0).comp continuous_subtype_val).div_const r)
        (((continuous_euc4_coord 1).comp continuous_subtype_val).div_const r)
    · refine Continuous.subtype_mk ?_ _
      exact continuous_toLp2
        (((continuous_euc4_coord 2).comp continuous_subtype_val).div_const r)
        (((continuous_euc4_coord 3).comp continuous_subtype_val).div_const r)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp4
      (continuous_const.mul ((continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)))
      (continuous_const.mul ((continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)))
      (continuous_const.mul ((continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_snd)))
      (continuous_const.mul ((continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_snd)))

/-- For `r > 0`, the Clifford torus `CliffordTorus r` is disjoint from `PlaneA ∪ PlaneB`. -/
theorem cliffordTorus_disjoint_planes {r : ℝ} (hr : 0 < r) :
    Disjoint (CliffordTorus r) (PlaneA ∪ PlaneB) := by
  rw [Set.disjoint_left]
  intro x hxT hxAB
  rcases hxAB with ⟨h2, h3⟩ | ⟨h0, h1⟩
  · have h := hxT.2
    rw [h2, h3] at h
    nlinarith
  · have h := hxT.1
    rw [h0, h1] at h
    nlinarith

/-- The canonical smooth normal framing `cliffordFraming r x : Euc 2 →L[ℝ] Euc 4` of the Clifford
torus `CliffordTorus r`, sending `(u₀, u₁)` to `(u₀ x₀ / r, u₀ x₁ / r, u₁ x₂ / r, u₁ x₃ / r)`. -/
noncomputable def cliffordFraming (r : ℝ) (x : Euc 4) : Euc 2 →L[ℝ] Euc 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 ![u 0 * x 0 / r, u 0 * x 1 / r, u 1 * x 2 / r, u 1 * x 3 / r]
      map_add' := fun u v => by
        apply euc4_ext <;> simp <;> ring
      map_smul' := fun c u => by
        apply euc4_ext <;> simp <;> ring }

@[simp]
lemma cliffordFraming_apply (r : ℝ) (x : Euc 4) (u : Euc 2) :
    cliffordFraming r x u =
      WithLp.toLp 2 ![u 0 * x 0 / r, u 0 * x 1 / r, u 1 * x 2 / r, u 1 * x 3 / r] :=
  rfl

/-- `x ↦ cliffordFraming r x` is itself a continuous linear map, hence `C^∞` smooth on `ℝ⁴`. -/
theorem cliffordFraming_contDiff (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cliffordFraming r) := by
  let L : Euc 4 →L[ℝ] (Euc 2 →L[ℝ] Euc 4) :=
    LinearMap.toContinuousLinearMap
      { toFun := cliffordFraming r
        map_add' := fun x y => by
          ext u i
          fin_cases i <;> simp [cliffordFraming_apply] <;> ring
        map_smul' := fun c x => by
          ext u i
          fin_cases i <;> simp [cliffordFraming_apply] <;> ring }
  exact L.contDiff

/-- At every point `x ∈ CliffordTorus r` (`r > 0`), the two framing vectors
`cliffordFraming r x (1, 0)` and `cliffordFraming r x (0, 1)` are orthonormal and orthogonal to
the tangent directions `(-x₁, x₀, 0, 0)` and `(0, 0, -x₃, x₂)` of `CliffordTorus r`. -/
theorem cliffordFraming_orthonormal {r : ℝ} (hr : 0 < r) {x : Euc 4} (hx : x ∈ CliffordTorus r) :
    let v₀ := cliffordFraming r x (WithLp.toLp 2 ![1, 0])
    let v₁ := cliffordFraming r x (WithLp.toLp 2 ![0, 1])
    let t₀ : Euc 4 := WithLp.toLp 2 ![-(x 1), x 0, 0, 0]
    let t₁ : Euc 4 := WithLp.toLp 2 ![0, 0, -(x 3), x 2]
    ‖v₀‖ = 1 ∧ ‖v₁‖ = 1 ∧ ⟪v₀, v₁⟫ = 0 ∧
      ⟪v₀, t₀⟫ = 0 ∧ ⟪v₀, t₁⟫ = 0 ∧ ⟪v₁, t₀⟫ = 0 ∧ ⟪v₁, t₁⟫ = 0 := by
  intro v₀ v₁ t₀ t₁
  have h1 := hx.1
  have h2 := hx.2
  have hv₀_sq : ‖v₀‖ ^ 2 = 1 := by
    rw [norm_sq_euc4]
    simp only [v₀, cliffordFraming_apply]
    change (1 * x 0 / r) ^ 2 + (1 * x 1 / r) ^ 2 + (0 * x 2 / r) ^ 2 + (0 * x 3 / r) ^ 2 = 1
    field_simp [hr.ne']
    linarith
  have hv₁_sq : ‖v₁‖ ^ 2 = 1 := by
    rw [norm_sq_euc4]
    simp only [v₁, cliffordFraming_apply]
    change (0 * x 0 / r) ^ 2 + (0 * x 1 / r) ^ 2 + (1 * x 2 / r) ^ 2 + (1 * x 3 / r) ^ 2 = 1
    field_simp [hr.ne']
    linarith
  refine ⟨by nlinarith [norm_nonneg v₀], by nlinarith [norm_nonneg v₁], ?_, ?_, ?_, ?_, ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v₀, v₁, cliffordFraming_apply]
  · rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v₀, t₀, cliffordFraming_apply]
    ring
  · rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v₀, t₁, cliffordFraming_apply]
  · rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v₁, t₀, cliffordFraming_apply]
  · rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v₁, t₁, cliffordFraming_apply]
    ring

/-- The explicit open tubular neighborhood of `CliffordTorus r` of normal radius `r / 2`:
`{z ∈ ℝ⁴ | (√(z₀² + z₁²) - r)² + (√(z₂² + z₃²) - r)² < (r / 2)²}`. -/
def cliffordTubularNhd (r : ℝ) : Set (Euc 4) :=
  {z | (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - r) ^ 2 +
       (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - r) ^ 2 < (r / 2) ^ 2}

theorem isOpen_cliffordTubularNhd (r : ℝ) : IsOpen (cliffordTubularNhd r) := by
  have hcont : Continuous (fun z : Euc 4 =>
      (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - r) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - r) ^ 2) := by
    have h0 := continuous_euc4_coord 0
    have h1 := continuous_euc4_coord 1
    have h2 := continuous_euc4_coord 2
    have h3 := continuous_euc4_coord 3
    exact (((Real.continuous_sqrt.comp ((h0.pow 2).add (h1.pow 2))).sub continuous_const).pow 2).add
      (((Real.continuous_sqrt.comp ((h2.pow 2).add (h3.pow 2))).sub continuous_const).pow 2)
  exact isOpen_Iio.preimage hcont

theorem cliffordTorus_subset_tubularNhd {r : ℝ} (hr : 0 < r) :
    CliffordTorus r ⊆ cliffordTubularNhd r := by
  intro z hz
  change (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - r) ^ 2 +
    (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - r) ^ 2 < (r / 2) ^ 2
  rw [hz.1, hz.2, Real.sqrt_sq hr.le]
  nlinarith

private lemma cliffordTubularNhd_radii_pos {r : ℝ} (hr : 0 < r) {z : Euc 4}
    (hz : z ∈ cliffordTubularNhd r) :
    r / 2 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) ∧ r / 2 < Real.sqrt (z 2 ^ 2 + z 3 ^ 2) := by
  have h : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - r) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - r) ^ 2 < (r / 2) ^ 2 := hz
  have h1 : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - r) ^ 2 < (r / 2) ^ 2 := by nlinarith
  have h2 : (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - r) ^ 2 < (r / 2) ^ 2 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- The open tubular neighborhood `cliffordTubularNhd r` is completely disjoint from
`PlaneA ∪ PlaneB`. -/
theorem cliffordTubularNhd_disjoint_planes {r : ℝ} (hr : 0 < r) :
    Disjoint (cliffordTubularNhd r) (PlaneA ∪ PlaneB) := by
  rw [Set.disjoint_left]
  intro z hz hzAB
  have ⟨hρ1, hρ2⟩ := cliffordTubularNhd_radii_pos hr hz
  rcases hzAB with ⟨h2, h3⟩ | ⟨h0, h1⟩
  · rw [h2, h3] at hρ2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_zero] at hρ2
    linarith
  · rw [h0, h1] at hρ1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_zero] at hρ1
    linarith

/-- **Tubular Neighborhood Homeomorphism for the Clifford Torus**:
The normal tubular map `(x, u) ↦ x + cliffordFraming r x u` is a homeomorphism from
`CliffordTorus r × Metric.ball (0 : Euc 2) (r / 2)` onto the open neighborhood
`cliffordTubularNhd r` (which contains `CliffordTorus r` and is disjoint from `PlaneA ∪ PlaneB`). -/
noncomputable def cliffordTorus_tubular_homeomorph {r : ℝ} (hr : 0 < r) :
    (CliffordTorus r × Metric.ball (0 : Euc 2) (r / 2)) ≃ₜ cliffordTubularNhd r where
  toFun p :=
    ⟨p.1.1 + cliffordFraming r p.1.1 p.2.1, by
      have hu : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 < (r / 2) ^ 2 :=
        (mem_ball_euc2_iff (by positivity)).mp p.2.2
      have hu0 : 0 < r + p.2.1 0 := by nlinarith only [hr, hu]
      have hu1 : 0 < r + p.2.1 1 := by nlinarith only [hr, hu]
      have hx1 := p.1.2.1
      have hx2 := p.1.2.2
      have hsq1 : (p.1.1 0 + p.2.1 0 * p.1.1 0 / r) ^ 2 +
          (p.1.1 1 + p.2.1 0 * p.1.1 1 / r) ^ 2 = (r + p.2.1 0) ^ 2 := by
        field_simp [hr.ne']
        nlinarith only [hx1]
      have hsq2 : (p.1.1 2 + p.2.1 1 * p.1.1 2 / r) ^ 2 +
          (p.1.1 3 + p.2.1 1 * p.1.1 3 / r) ^ 2 = (r + p.2.1 1) ^ 2 := by
        field_simp [hr.ne']
        nlinarith only [hx2]
      change (Real.sqrt ((p.1.1 0 + p.2.1 0 * p.1.1 0 / r) ^ 2 +
          (p.1.1 1 + p.2.1 0 * p.1.1 1 / r) ^ 2) - r) ^ 2 +
        (Real.sqrt ((p.1.1 2 + p.2.1 1 * p.1.1 2 / r) ^ 2 +
          (p.1.1 3 + p.2.1 1 * p.1.1 3 / r) ^ 2) - r) ^ 2 < (r / 2) ^ 2
      rw [hsq1, hsq2, Real.sqrt_sq hu0.le, Real.sqrt_sq hu1.le]
      simpa using hu⟩
  invFun z :=
    let ρ₁ := Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2)
    let ρ₂ := Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2)
    (⟨WithLp.toLp 2 ![r * z.1 0 / ρ₁, r * z.1 1 / ρ₁, r * z.1 2 / ρ₂, r * z.1 3 / ρ₂], by
        have ⟨hρ1, hρ2⟩ := cliffordTubularNhd_radii_pos hr z.2
        have hρ1_pos : 0 < ρ₁ := by linarith
        have hρ2_pos : 0 < ρ₂ := by linarith
        have hρ1_sq : ρ₁ ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2 :=
          Real.sq_sqrt (by positivity)
        have hρ2_sq : ρ₂ ^ 2 = z.1 2 ^ 2 + z.1 3 ^ 2 :=
          Real.sq_sqrt (by positivity)
        constructor
        · change (r * z.1 0 / ρ₁) ^ 2 + (r * z.1 1 / ρ₁) ^ 2 = r ^ 2
          field_simp [hρ1_pos.ne']
          nlinarith only [hρ1_sq]
        · change (r * z.1 2 / ρ₂) ^ 2 + (r * z.1 3 / ρ₂) ^ 2 = r ^ 2
          field_simp [hρ2_pos.ne']
          nlinarith only [hρ2_sq]⟩,
     ⟨WithLp.toLp 2 ![ρ₁ - r, ρ₂ - r], by
        rw [mem_ball_euc2_iff (by positivity)]
        exact z.2⟩)
  left_inv p := by
    have hu : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 < (r / 2) ^ 2 :=
      (mem_ball_euc2_iff (by positivity)).mp p.2.2
    have hu0 : 0 < r + p.2.1 0 := by nlinarith only [hr, hu]
    have hu1 : 0 < r + p.2.1 1 := by nlinarith only [hr, hu]
    have hx1 := p.1.2.1
    have hx2 := p.1.2.2
    have hsq1 : (p.1.1 0 + p.2.1 0 * p.1.1 0 / r) ^ 2 +
        (p.1.1 1 + p.2.1 0 * p.1.1 1 / r) ^ 2 = (r + p.2.1 0) ^ 2 := by
      field_simp [hr.ne']
      nlinarith only [hx1]
    have hsq2 : (p.1.1 2 + p.2.1 1 * p.1.1 2 / r) ^ 2 +
        (p.1.1 3 + p.2.1 1 * p.1.1 3 / r) ^ 2 = (r + p.2.1 1) ^ 2 := by
      field_simp [hr.ne']
      nlinarith only [hx2]
    have hρ1 : Real.sqrt ((p.1.1 0 + p.2.1 0 * p.1.1 0 / r) ^ 2 +
        (p.1.1 1 + p.2.1 0 * p.1.1 1 / r) ^ 2) = r + p.2.1 0 := by
      rw [hsq1, Real.sqrt_sq hu0.le]
    have hρ2 : Real.sqrt ((p.1.1 2 + p.2.1 1 * p.1.1 2 / r) ^ 2 +
        (p.1.1 3 + p.2.1 1 * p.1.1 3 / r) ^ 2) = r + p.2.1 1 := by
      rw [hsq2, Real.sqrt_sq hu1.le]
    apply Prod.ext
    · apply Subtype.ext
      apply euc4_ext
      · change r * (p.1.1 0 + p.2.1 0 * p.1.1 0 / r) /
          Real.sqrt ((p.1.1 0 + p.2.1 0 * p.1.1 0 / r) ^ 2 +
            (p.1.1 1 + p.2.1 0 * p.1.1 1 / r) ^ 2) = p.1.1 0
        rw [hρ1]
        field_simp [hr.ne', hu0.ne']
      · change r * (p.1.1 1 + p.2.1 0 * p.1.1 1 / r) /
          Real.sqrt ((p.1.1 0 + p.2.1 0 * p.1.1 0 / r) ^ 2 +
            (p.1.1 1 + p.2.1 0 * p.1.1 1 / r) ^ 2) = p.1.1 1
        rw [hρ1]
        field_simp [hr.ne', hu0.ne']
      · change r * (p.1.1 2 + p.2.1 1 * p.1.1 2 / r) /
          Real.sqrt ((p.1.1 2 + p.2.1 1 * p.1.1 2 / r) ^ 2 +
            (p.1.1 3 + p.2.1 1 * p.1.1 3 / r) ^ 2) = p.1.1 2
        rw [hρ2]
        field_simp [hr.ne', hu1.ne']
      · change r * (p.1.1 3 + p.2.1 1 * p.1.1 3 / r) /
          Real.sqrt ((p.1.1 2 + p.2.1 1 * p.1.1 2 / r) ^ 2 +
            (p.1.1 3 + p.2.1 1 * p.1.1 3 / r) ^ 2) = p.1.1 3
        rw [hρ2]
        field_simp [hr.ne', hu1.ne']
    · apply Subtype.ext
      apply euc2_ext
      · change Real.sqrt ((p.1.1 0 + p.2.1 0 * p.1.1 0 / r) ^ 2 +
            (p.1.1 1 + p.2.1 0 * p.1.1 1 / r) ^ 2) - r = p.2.1 0
        rw [hρ1]
        ring
      · change Real.sqrt ((p.1.1 2 + p.2.1 1 * p.1.1 2 / r) ^ 2 +
            (p.1.1 3 + p.2.1 1 * p.1.1 3 / r) ^ 2) - r = p.2.1 1
        rw [hρ2]
        ring
  right_inv z := by
    have ⟨hρ1, hρ2⟩ := cliffordTubularNhd_radii_pos hr z.2
    have hρ1_pos : 0 < Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) := by linarith
    have hρ2_pos : 0 < Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2) := by linarith
    apply Subtype.ext
    apply euc4_ext
    · change r * z.1 0 / Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) +
        (Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) - r) *
          (r * z.1 0 / Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2)) / r = z.1 0
      field_simp [hr.ne', hρ1_pos.ne']
      ring
    · change r * z.1 1 / Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) +
        (Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) - r) *
          (r * z.1 1 / Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2)) / r = z.1 1
      field_simp [hr.ne', hρ1_pos.ne']
      ring
    · change r * z.1 2 / Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2) +
        (Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2) - r) *
          (r * z.1 2 / Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2)) / r = z.1 2
      field_simp [hr.ne', hρ2_pos.ne']
      ring
    · change r * z.1 3 / Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2) +
        (Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2) - r) *
          (r * z.1 3 / Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2)) / r = z.1 3
      field_simp [hr.ne', hρ2_pos.ne']
      ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hx : Continuous (fun p : CliffordTorus r × Metric.ball (0 : Euc 2) (r / 2) => p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hu : Continuous (fun p : CliffordTorus r × Metric.ball (0 : Euc 2) (r / 2) => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hfr : Continuous (fun p : CliffordTorus r × Metric.ball (0 : Euc 2) (r / 2) =>
        cliffordFraming r p.1.1 p.2.1) :=
      continuous_toLp4
        ((((continuous_euc2_coord 0).comp hu).mul ((continuous_euc4_coord 0).comp hx)).div_const r)
        ((((continuous_euc2_coord 0).comp hu).mul ((continuous_euc4_coord 1).comp hx)).div_const r)
        ((((continuous_euc2_coord 1).comp hu).mul ((continuous_euc4_coord 2).comp hx)).div_const r)
        ((((continuous_euc2_coord 1).comp hu).mul ((continuous_euc4_coord 3).comp hx)).div_const r)
    exact hx.add hfr
  continuous_invFun := by
    have hz : ∀ i : Fin 4, Continuous (fun z : cliffordTubularNhd r => z.1 i) := fun i =>
      (continuous_euc4_coord i).comp continuous_subtype_val
    have hρ1 : Continuous (fun z : cliffordTubularNhd r =>
        Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2)) :=
      Real.continuous_sqrt.comp (((hz 0).pow 2).add ((hz 1).pow 2))
    have hρ2 : Continuous (fun z : cliffordTubularNhd r =>
        Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2)) :=
      Real.continuous_sqrt.comp (((hz 2).pow 2).add ((hz 3).pow 2))
    have hρ1_ne : ∀ z : cliffordTubularNhd r, Real.sqrt (z.1 0 ^ 2 + z.1 1 ^ 2) ≠ 0 := fun z =>
      (lt_trans (by positivity) (cliffordTubularNhd_radii_pos hr z.2).1).ne'
    have hρ2_ne : ∀ z : cliffordTubularNhd r, Real.sqrt (z.1 2 ^ 2 + z.1 3 ^ 2) ≠ 0 := fun z =>
      (lt_trans (by positivity) (cliffordTubularNhd_radii_pos hr z.2).2).ne'
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_toLp4
        ((continuous_const.mul (hz 0)).div hρ1 hρ1_ne)
        ((continuous_const.mul (hz 1)).div hρ1 hρ1_ne)
        ((continuous_const.mul (hz 2)).div hρ2 hρ2_ne)
        ((continuous_const.mul (hz 3)).div hρ2 hρ2_ne)
    · refine Continuous.subtype_mk ?_ _
      exact continuous_toLp2 (hρ1.sub continuous_const) (hρ2.sub continuous_const)

@[simp]
lemma cliffordTorus_tubular_homeomorph_apply {r : ℝ} (hr : 0 < r)
    (p : CliffordTorus r × Metric.ball (0 : Euc 2) (r / 2)) :
    (cliffordTorus_tubular_homeomorph hr p : Euc 4) = p.1.1 + cliffordFraming r p.1.1 p.2.1 :=
  rfl

/-! ### Meridional Discs and BKKPR Fig. 15.1 & Fig. 20.2 -/

/-- Meridional disc for `PlaneB` bounding a longitude circle on `CliffordTorus r` at `(x₂, x₃) = (r, 0)`. -/
def meridionalDiscA (r : ℝ) : Set (Euc 4) :=
  {x | (x 0) ^ 2 + (x 1) ^ 2 ≤ r ^ 2 ∧ x 2 = r ∧ x 3 = 0}

/-- Meridional disc for `PlaneA` bounding a meridian circle on `CliffordTorus r` at `(x₀, x₁) = (r, 0)`. -/
def meridionalDiscB (r : ℝ) : Set (Euc 4) :=
  {x | x 0 = r ∧ x 1 = 0 ∧ (x 2) ^ 2 + (x 3) ^ 2 ≤ r ^ 2}

/-- Explicit homeomorphism `meridionalDiscA r ≃ₜ D²`. -/
noncomputable def meridionalDiscA_homeomorph_D2 {r : ℝ} (hr : 0 < r) :
    meridionalDiscA r ≃ₜ Metric.closedBall (0 : Euc 2) 1 where
  toFun x :=
    ⟨WithLp.toLp 2 ![x.1 0 / r, x.1 1 / r], by
      rw [mem_closedBall_euc2_iff zero_le_one]
      change (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2 ≤ 1 ^ 2
      have h := x.2.1
      have hdiv : (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2 = (x.1 0 ^ 2 + x.1 1 ^ 2) / r ^ 2 := by ring
      rw [hdiv, one_pow, div_le_one (sq_pos_of_pos hr)]
      exact h⟩
  invFun p :=
    ⟨WithLp.toLp 2 ![r * p.1 0, r * p.1 1, r, 0], by
      have hp := (mem_closedBall_euc2_iff zero_le_one).mp p.2
      refine ⟨?_, rfl, rfl⟩
      change (r * p.1 0) ^ 2 + (r * p.1 1) ^ 2 ≤ r ^ 2
      nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    apply euc4_ext
    · simp [mul_div_cancel₀ _ hr.ne']
    · simp [mul_div_cancel₀ _ hr.ne']
    · exact x.2.2.1.symm
    · exact x.2.2.2.symm
  right_inv p := by
    apply Subtype.ext
    apply euc2_ext <;> simp [mul_div_cancel_left₀ _ hr.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp2
      (((continuous_euc4_coord 0).comp continuous_subtype_val).div_const r)
      (((continuous_euc4_coord 1).comp continuous_subtype_val).div_const r)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp4
      (continuous_const.mul ((continuous_euc2_coord 0).comp continuous_subtype_val))
      (continuous_const.mul ((continuous_euc2_coord 1).comp continuous_subtype_val))
      continuous_const continuous_const

/-- Explicit homeomorphism `meridionalDiscB r ≃ₜ D²`. -/
noncomputable def meridionalDiscB_homeomorph_D2 {r : ℝ} (hr : 0 < r) :
    meridionalDiscB r ≃ₜ Metric.closedBall (0 : Euc 2) 1 where
  toFun x :=
    ⟨WithLp.toLp 2 ![x.1 2 / r, x.1 3 / r], by
      rw [mem_closedBall_euc2_iff zero_le_one]
      change (x.1 2 / r) ^ 2 + (x.1 3 / r) ^ 2 ≤ 1 ^ 2
      have h := x.2.2.2
      have hdiv : (x.1 2 / r) ^ 2 + (x.1 3 / r) ^ 2 = (x.1 2 ^ 2 + x.1 3 ^ 2) / r ^ 2 := by ring
      rw [hdiv, one_pow, div_le_one (sq_pos_of_pos hr)]
      exact h⟩
  invFun p :=
    ⟨WithLp.toLp 2 ![r, 0, r * p.1 0, r * p.1 1], by
      have hp := (mem_closedBall_euc2_iff zero_le_one).mp p.2
      refine ⟨rfl, rfl, ?_⟩
      change (r * p.1 0) ^ 2 + (r * p.1 1) ^ 2 ≤ r ^ 2
      nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    apply euc4_ext
    · exact x.2.1.symm
    · exact x.2.2.1.symm
    · simp [mul_div_cancel₀ _ hr.ne']
    · simp [mul_div_cancel₀ _ hr.ne']
  right_inv p := by
    apply Subtype.ext
    apply euc2_ext <;> simp [mul_div_cancel_left₀ _ hr.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp2
      (((continuous_euc4_coord 2).comp continuous_subtype_val).div_const r)
      (((continuous_euc4_coord 3).comp continuous_subtype_val).div_const r)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp4
      continuous_const continuous_const
      (continuous_const.mul ((continuous_euc2_coord 0).comp continuous_subtype_val))
      (continuous_const.mul ((continuous_euc2_coord 1).comp continuous_subtype_val))

theorem meridionalDiscA_disjoint_planeA {r : ℝ} (hr : 0 < r) :
    Disjoint (meridionalDiscA r) PlaneA := by
  rw [Set.disjoint_left]
  intro x hxA hxP
  linarith [hxA.2.1, hxP.1]

theorem meridionalDiscA_inter_planeB (r : ℝ) :
    meridionalDiscA r ∩ PlaneB = {WithLp.toLp 2 ![0, 0, r, 0]} := by
  ext x
  simp only [mem_inter_iff, meridionalDiscA, PlaneB, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, h2, h3⟩, ⟨h0, h1⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    refine ⟨⟨?_, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ r ^ 2
    nlinarith

theorem meridionalDiscB_disjoint_planeB {r : ℝ} (hr : 0 < r) :
    Disjoint (meridionalDiscB r) PlaneB := by
  rw [Set.disjoint_left]
  intro x hxB hxP
  linarith [hxB.1, hxP.1]

theorem meridionalDiscB_inter_planeA (r : ℝ) :
    meridionalDiscB r ∩ PlaneA = {WithLp.toLp 2 ![r, 0, 0, 0]} := by
  ext x
  simp only [mem_inter_iff, meridionalDiscB, PlaneA, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1, _⟩, ⟨h2, h3⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl⟩⟩
    change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ r ^ 2
    nlinarith

theorem meridionalDiscA_inter_B_eq_pt (r : ℝ) :
    meridionalDiscA r ∩ meridionalDiscB r = {WithLp.toLp 2 ![r, 0, r, 0]} := by
  ext x
  simp only [mem_inter_iff, meridionalDiscA, meridionalDiscB, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, h2, h3⟩, ⟨h0, h1, _⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    refine ⟨⟨?_, rfl, rfl⟩, ⟨rfl, rfl, ?_⟩⟩
    · change r ^ 2 + 0 ^ 2 ≤ r ^ 2
      linarith
    · change r ^ 2 + 0 ^ 2 ≤ r ^ 2
      linarith

/-- Standard local model Whitney disc quarter-plane at the double point `0 = PlaneA ∩ PlaneB`,
bounded near `0` by the positive `x₀`-ray in `PlaneA` and the positive `x₂`-ray in `PlaneB`. -/
def ModelWhitneyQuarter : Set (Euc 4) :=
  {x | 0 ≤ x 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 ∧ x 3 = 0}

/-- **Clifford Torus–Whitney Disc Intersection (BKKPR §15.1 & Fig. 20.2)**:
`CliffordTorus r` intersects `ModelWhitneyQuarter` in the unique point `(r, 0, r, 0)`. -/
theorem cliffordTorus_inter_whitney_eq_singleton {r : ℝ} (hr : 0 < r) :
    CliffordTorus r ∩ ModelWhitneyQuarter = {WithLp.toLp 2 ![r, 0, r, 0]} := by
  ext x
  simp only [mem_inter_iff, CliffordTorus, ModelWhitneyQuarter, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hc1, hc2⟩, ⟨h0, h1, h2, h3⟩⟩
    rw [h1] at hc1
    rw [h3] at hc2
    have hx0 : x 0 = r := by nlinarith
    have hx2 : x 2 = r := by nlinarith
    exact euc4_ext hx0 h1 hx2 h3
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ⟨hr.le, rfl, hr.le, rfl⟩⟩
    · change r ^ 2 + 0 ^ 2 = r ^ 2; ring
    · change r ^ 2 + 0 ^ 2 = r ^ 2; ring

/-- Standard local angular parametrization `(θ, φ) ↦ (r cos θ, r sin θ, r cos φ, r sin φ)` of
`CliffordTorus r`. -/
noncomputable def cliffordParam (r : ℝ) (p : ℝ × ℝ) : Euc 4 :=
  WithLp.toLp 2 ![r * Real.cos p.1, r * Real.sin p.1, r * Real.cos p.2, r * Real.sin p.2]

/-- Standard parametrization `(u, v) ↦ (u, 0, v, 0)` of the plane containing
`ModelWhitneyQuarter`. -/
def whitneyQuarterParam (p : ℝ × ℝ) : Euc 4 :=
  WithLp.toLp 2 ![p.1, 0, p.2, 0]

lemma cliffordParam_mem (r : ℝ) (p : ℝ × ℝ) : cliffordParam r p ∈ CliffordTorus r := by
  constructor
  · change (r * Real.cos p.1) ^ 2 + (r * Real.sin p.1) ^ 2 = r ^ 2
    have h := Real.cos_sq_add_sin_sq p.1
    nlinarith
  · change (r * Real.cos p.2) ^ 2 + (r * Real.sin p.2) ^ 2 = r ^ 2
    have h := Real.cos_sq_add_sin_sq p.2
    nlinarith

/-- **Transversality of `CliffordTorus r ∩ ModelWhitneyQuarter` at `(r, 0, r, 0)`**:
1. The tangent space `span {e₁, e₃}` of `CliffordTorus r` and the tangent space `span {e₀, e₂}`
   of `ModelWhitneyQuarter` span all of `Euc 4`.
2. The 4×4 intersection Jacobian determinant of `cliffordParam r` at `(0, 0)` and
   `whitneyQuarterParam` at `(r, r)` equals `-(r ^ 2) ≠ 0`. -/
theorem cliffordTorus_whitney_transverse {r : ℝ} (hr : 0 < r) :
    let e₀ : Euc 4 := WithLp.toLp 2 ![1, 0, 0, 0]
    let e₁ : Euc 4 := WithLp.toLp 2 ![0, 1, 0, 0]
    let e₂ : Euc 4 := WithLp.toLp 2 ![0, 0, 1, 0]
    let e₃ : Euc 4 := WithLp.toLp 2 ![0, 0, 0, 1]
    Submodule.span ℝ ({e₁, e₃} : Set (Euc 4)) ⊔ Submodule.span ℝ ({e₀, e₂} : Set (Euc 4)) = ⊤ ∧
      Matrix.det (sheetIntersectionMatrix (cliffordParam r) whitneyQuarterParam (0, 0) (r, r)) =
        -(r ^ 2) ∧
      Matrix.det (sheetIntersectionMatrix (cliffordParam r) whitneyQuarterParam (0, 0) (r, r)) ≠
        0 := by
  intro e₀ e₁ e₂ e₃
  have hspan :
      Submodule.span ℝ ({e₁, e₃} : Set (Euc 4)) ⊔ Submodule.span ℝ ({e₀, e₂} : Set (Euc 4)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have h13 : v 1 • e₁ + v 3 • e₃ ∈ Submodule.span ℝ ({e₁, e₃} : Set (Euc 4)) :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have h02 : v 0 • e₀ + v 2 • e₂ ∈ Submodule.span ℝ ({e₀, e₂} : Set (Euc 4)) :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have hdecomp : v = (v 1 • e₁ + v 3 • e₃) + (v 0 • e₀ + v 2 • e₂) := by
      apply euc4_ext <;> simp [e₀, e₁, e₂, e₃]
    rw [hdecomp]
    exact Submodule.add_mem_sup h13 h02
  have hdC1 : HasDerivAt (fun s => cliffordParam r (s, 0)) (WithLp.toLp 2 ![0, r, 0, 0]) 0 := by
    unfold cliffordParam
    dsimp only
    have h0 : HasDerivAt (fun s => r * Real.cos s) 0 0 := by
      simpa using (Real.hasDerivAt_cos 0).const_mul r
    have h1 : HasDerivAt (fun s => r * Real.sin s) r 0 := by
      simpa using (Real.hasDerivAt_sin 0).const_mul r
    exact hasDerivAt_toLp4 h0 h1 (hasDerivAt_const (0 : ℝ) _) (hasDerivAt_const (0 : ℝ) _)
  have hdC2 : HasDerivAt (fun s => cliffordParam r (0, s)) (WithLp.toLp 2 ![0, 0, 0, r]) 0 := by
    unfold cliffordParam
    dsimp only
    have h2 : HasDerivAt (fun s => r * Real.cos s) 0 0 := by
      simpa using (Real.hasDerivAt_cos 0).const_mul r
    have h3 : HasDerivAt (fun s => r * Real.sin s) r 0 := by
      simpa using (Real.hasDerivAt_sin 0).const_mul r
    exact hasDerivAt_toLp4 (hasDerivAt_const (0 : ℝ) _) (hasDerivAt_const (0 : ℝ) _) h2 h3
  have hdW1 : HasDerivAt (fun s => whitneyQuarterParam (s, r)) (WithLp.toLp 2 ![1, 0, 0, 0]) r :=
    hasDerivAt_toLp4 (hasDerivAt_id r) (hasDerivAt_const r 0) (hasDerivAt_const r r)
      (hasDerivAt_const r 0)
  have hdW2 : HasDerivAt (fun s => whitneyQuarterParam (r, s)) (WithLp.toLp 2 ![0, 0, 1, 0]) r :=
    hasDerivAt_toLp4 (hasDerivAt_const r r) (hasDerivAt_const r 0) (hasDerivAt_id r)
      (hasDerivAt_const r 0)
  have hM : sheetIntersectionMatrix (cliffordParam r) whitneyQuarterParam (0, 0) (r, r) =
      Matrix.of ![![0, 0, 1, 0], ![r, 0, 0, 0], ![0, 0, 0, 1], ![0, r, 0, 0]] := by
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [sheetIntersectionMatrix, hdC1.deriv, hdC2.deriv, hdW1.deriv, hdW2.deriv]
  have hdet :
      Matrix.det (sheetIntersectionMatrix (cliffordParam r) whitneyQuarterParam (0, 0) (r, r)) =
        -(r ^ 2) := by
    rw [hM, det_fin4_of]
    ring
  exact ⟨hspan, hdet, by rw [hdet]; nlinarith⟩

/-- Opposite meridional disc for `PlaneB` placed at `x₂ = -r`, bounding a longitude circle on
`CliffordTorus r` disjoint from `ModelWhitneyQuarter` (BKKPR Fig. 20.2). -/
def meridionalDiscA_opp (r : ℝ) : Set (Euc 4) :=
  {x | (x 0) ^ 2 + (x 1) ^ 2 ≤ r ^ 2 ∧ x 2 = -r ∧ x 3 = 0}

/-- Opposite meridional disc for `PlaneA` placed at `x₀ = -r`, bounding a meridian circle on
`CliffordTorus r` disjoint from `ModelWhitneyQuarter` (BKKPR Fig. 20.2). -/
def meridionalDiscB_opp (r : ℝ) : Set (Euc 4) :=
  {x | x 0 = -r ∧ x 1 = 0 ∧ (x 2) ^ 2 + (x 3) ^ 2 ≤ r ^ 2}

noncomputable def meridionalDiscA_opp_homeomorph_D2 {r : ℝ} (hr : 0 < r) :
    meridionalDiscA_opp r ≃ₜ Metric.closedBall (0 : Euc 2) 1 where
  toFun x :=
    ⟨WithLp.toLp 2 ![x.1 0 / r, x.1 1 / r], by
      rw [mem_closedBall_euc2_iff zero_le_one]
      change (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2 ≤ 1 ^ 2
      have hdiv : (x.1 0 / r) ^ 2 + (x.1 1 / r) ^ 2 = (x.1 0 ^ 2 + x.1 1 ^ 2) / r ^ 2 := by ring
      rw [hdiv, one_pow, div_le_one (sq_pos_of_pos hr)]
      exact x.2.1⟩
  invFun p :=
    ⟨WithLp.toLp 2 ![r * p.1 0, r * p.1 1, -r, 0], by
      have hp := (mem_closedBall_euc2_iff zero_le_one).mp p.2
      refine ⟨?_, rfl, rfl⟩
      change (r * p.1 0) ^ 2 + (r * p.1 1) ^ 2 ≤ r ^ 2
      nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    apply euc4_ext
    · simp [mul_div_cancel₀ _ hr.ne']
    · simp [mul_div_cancel₀ _ hr.ne']
    · exact x.2.2.1.symm
    · exact x.2.2.2.symm
  right_inv p := by
    apply Subtype.ext
    apply euc2_ext <;> simp [mul_div_cancel_left₀ _ hr.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp2
      (((continuous_euc4_coord 0).comp continuous_subtype_val).div_const r)
      (((continuous_euc4_coord 1).comp continuous_subtype_val).div_const r)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp4
      (continuous_const.mul ((continuous_euc2_coord 0).comp continuous_subtype_val))
      (continuous_const.mul ((continuous_euc2_coord 1).comp continuous_subtype_val))
      continuous_const continuous_const

noncomputable def meridionalDiscB_opp_homeomorph_D2 {r : ℝ} (hr : 0 < r) :
    meridionalDiscB_opp r ≃ₜ Metric.closedBall (0 : Euc 2) 1 where
  toFun x :=
    ⟨WithLp.toLp 2 ![x.1 2 / r, x.1 3 / r], by
      rw [mem_closedBall_euc2_iff zero_le_one]
      change (x.1 2 / r) ^ 2 + (x.1 3 / r) ^ 2 ≤ 1 ^ 2
      have hdiv : (x.1 2 / r) ^ 2 + (x.1 3 / r) ^ 2 = (x.1 2 ^ 2 + x.1 3 ^ 2) / r ^ 2 := by ring
      rw [hdiv, one_pow, div_le_one (sq_pos_of_pos hr)]
      exact x.2.2.2⟩
  invFun p :=
    ⟨WithLp.toLp 2 ![-r, 0, r * p.1 0, r * p.1 1], by
      have hp := (mem_closedBall_euc2_iff zero_le_one).mp p.2
      refine ⟨rfl, rfl, ?_⟩
      change (r * p.1 0) ^ 2 + (r * p.1 1) ^ 2 ≤ r ^ 2
      nlinarith⟩
  left_inv x := by
    apply Subtype.ext
    apply euc4_ext
    · exact x.2.1.symm
    · exact x.2.2.1.symm
    · simp [mul_div_cancel₀ _ hr.ne']
    · simp [mul_div_cancel₀ _ hr.ne']
  right_inv p := by
    apply Subtype.ext
    apply euc2_ext <;> simp [mul_div_cancel_left₀ _ hr.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp2
      (((continuous_euc4_coord 2).comp continuous_subtype_val).div_const r)
      (((continuous_euc4_coord 3).comp continuous_subtype_val).div_const r)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp4
      continuous_const continuous_const
      (continuous_const.mul ((continuous_euc2_coord 0).comp continuous_subtype_val))
      (continuous_const.mul ((continuous_euc2_coord 1).comp continuous_subtype_val))

theorem meridionalDiscA_opp_disjoint_planeA {r : ℝ} (hr : 0 < r) :
    Disjoint (meridionalDiscA_opp r) PlaneA := by
  rw [Set.disjoint_left]
  intro x hxA hxP
  linarith [hxA.2.1, hxP.1]

theorem meridionalDiscA_opp_inter_planeB (r : ℝ) :
    meridionalDiscA_opp r ∩ PlaneB = {WithLp.toLp 2 ![0, 0, -r, 0]} := by
  ext x
  simp only [mem_inter_iff, meridionalDiscA_opp, PlaneB, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, h2, h3⟩, ⟨h0, h1⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    refine ⟨⟨?_, rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ r ^ 2
    nlinarith

theorem meridionalDiscB_opp_disjoint_planeB {r : ℝ} (hr : 0 < r) :
    Disjoint (meridionalDiscB_opp r) PlaneB := by
  rw [Set.disjoint_left]
  intro x hxB hxP
  linarith [hxB.1, hxP.1]

theorem meridionalDiscB_opp_inter_planeA (r : ℝ) :
    meridionalDiscB_opp r ∩ PlaneA = {WithLp.toLp 2 ![-r, 0, 0, 0]} := by
  ext x
  simp only [mem_inter_iff, meridionalDiscB_opp, PlaneA, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1, _⟩, ⟨h2, h3⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    refine ⟨⟨rfl, rfl, ?_⟩, ⟨rfl, rfl⟩⟩
    change (0 : ℝ) ^ 2 + 0 ^ 2 ≤ r ^ 2
    nlinarith

theorem meridionalDiscA_opp_inter_B_eq_pt (r : ℝ) :
    meridionalDiscA_opp r ∩ meridionalDiscB_opp r = {WithLp.toLp 2 ![-r, 0, -r, 0]} := by
  ext x
  simp only [mem_inter_iff, meridionalDiscA_opp, meridionalDiscB_opp, mem_ofPred_eq,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, h2, h3⟩, ⟨h0, h1, _⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    refine ⟨⟨?_, rfl, rfl⟩, ⟨rfl, rfl, ?_⟩⟩
    · change (-r) ^ 2 + 0 ^ 2 ≤ r ^ 2; nlinarith
    · change (-r) ^ 2 + 0 ^ 2 ≤ r ^ 2; nlinarith

/-- **BKKPR Fig. 20.2 Disjointness**: the opposite meridional cap `meridionalDiscA_opp r` is
completely disjoint from `ModelWhitneyQuarter`. -/
theorem meridionalDiscA_opp_inter_whitney_empty {r : ℝ} (hr : 0 < r) :
    meridionalDiscA_opp r ∩ ModelWhitneyQuarter = ∅ := by
  ext x
  simp only [mem_inter_iff, meridionalDiscA_opp, ModelWhitneyQuarter, mem_ofPred_eq,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, h2, _⟩, ⟨_, _, hx2, _⟩⟩
  linarith

/-- **BKKPR Fig. 20.2 Disjointness**: the opposite meridional cap `meridionalDiscB_opp r` is
completely disjoint from `ModelWhitneyQuarter`. -/
theorem meridionalDiscB_opp_inter_whitney_empty {r : ℝ} (hr : 0 < r) :
    meridionalDiscB_opp r ∩ ModelWhitneyQuarter = ∅ := by
  ext x
  simp only [mem_inter_iff, meridionalDiscB_opp, ModelWhitneyQuarter, mem_ofPred_eq,
    mem_empty_iff_false, iff_false]
  rintro ⟨⟨h0, _, _⟩, ⟨hx0, _, _, _⟩⟩
  linarith

end CliffordTorus

/-! ## Part 2 — Explicit Model Tubing Operation in `ℝ⁴` (BKKPR §15.2.1) -/

section ModelTubing

/-- First transverse sheet `{x ∈ ℝ⁴ | x₀ = 0 ∧ x₁ = 0}`, meeting `PlaneA` at `0`. -/
def Sheet₀ : Set (Euc 4) :=
  {x | x 0 = 0 ∧ x 1 = 0}

/-- Second parallel transverse sheet `{x ∈ ℝ⁴ | x₀ = 1 ∧ x₁ = 0}`, meeting `PlaneA` at `e₀`. -/
def Sheet₁ : Set (Euc 4) :=
  {x | x 0 = 1 ∧ x 1 = 0}

theorem sheet₀_inter_planeA : Sheet₀ ∩ PlaneA = {0} := by
  ext x
  simp only [mem_inter_iff, Sheet₀, PlaneA, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem sheet₁_inter_planeA : Sheet₁ ∩ PlaneA = {WithLp.toLp 2 ![1, 0, 0, 0]} := by
  ext x
  simp only [mem_inter_iff, Sheet₁, PlaneA, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The connecting meridional tube of radius `ε` along the segment `[0, 1] × {0} ⊆ PlaneA`. -/
def Tube (ε : ℝ) : Set (Euc 4) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ (x 2) ^ 2 + (x 3) ^ 2 = ε ^ 2}

/-- The solid tube neighborhood `[0, 1] × {0} × closedBall 0 ε` excised/modified by tubing. -/
def TubeBox (ε : ℝ) : Set (Euc 4) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0 ∧ (x 2) ^ 2 + (x 3) ^ 2 ≤ ε ^ 2}

/-- The explicit tubed surface obtained by removing the open discs of radius `ε` around `0` and
`(1, 0, 0, 0)` from `Sheet₀ ∪ Sheet₁` and gluing in the connecting tube `Tube ε`. -/
def TubedSurface (ε : ℝ) : Set (Euc 4) :=
  {x ∈ Sheet₀ | ε ^ 2 ≤ (x 2) ^ 2 + (x 3) ^ 2} ∪
  Tube ε ∪
  {x ∈ Sheet₁ | ε ^ 2 ≤ (x 2) ^ 2 + (x 3) ^ 2}

/-- The compact portion `{x ∈ TubedSurface ε | x₂² + x₃² ≤ 1}` of the tubed surface. -/
def TubedSurfaceCompact (ε : ℝ) : Set (Euc 4) :=
  {x ∈ TubedSurface ε | (x 2) ^ 2 + (x 3) ^ 2 ≤ 1}

/-- **Tubing eliminates both intersections with `PlaneA`**: for `ε > 0`, `TubedSurface ε` is
completely disjoint from `PlaneA`. -/
theorem tubedSurface_disjoint_planeA {ε : ℝ} (hε : 0 < ε) :
    Disjoint (TubedSurface ε) PlaneA := by
  rw [Set.disjoint_left]
  intro x hxT hxA
  have h23 : x 2 ^ 2 + x 3 ^ 2 = 0 := by rw [hxA.1, hxA.2]; ring
  rcases hxT with (⟨_, hge⟩ | ⟨_, _, _, heq⟩) | ⟨_, hge⟩ <;> nlinarith

/-- Outside the exact compact tube region `TubeBox ε = [0, 1] × {0} × closedBall 0 ε`,
`TubedSurface ε` coincides identically with `Sheet₀ ∪ Sheet₁`. -/
theorem tubedSurface_eq_outside_box (ε : ℝ) :
    TubedSurface ε \ TubeBox ε = (Sheet₀ ∪ Sheet₁) \ TubeBox ε := by
  ext x
  simp only [mem_sdiff, TubedSurface, TubeBox, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨(⟨hS0, _⟩ | hTube) | ⟨hS1, _⟩, hnot⟩
    · exact ⟨Or.inl hS0, hnot⟩
    · exfalso
      exact hnot ⟨hTube.1, hTube.2.1, hTube.2.2.1, le_of_eq hTube.2.2.2⟩
    · exact ⟨Or.inr hS1, hnot⟩
  · rintro ⟨hS0 | hS1, hnot⟩
    · refine ⟨Or.inl (Or.inl ⟨hS0, ?_⟩), hnot⟩
      by_contra hlt
      push Not at hlt
      exact hnot ⟨by linarith [hS0.1], by linarith [hS0.1], hS0.2, hlt.le⟩
    · refine ⟨Or.inr ⟨hS1, ?_⟩, hnot⟩
      by_contra hlt
      push Not at hlt
      exact hnot ⟨by linarith [hS1.1], by linarith [hS1.1], hS1.2, hlt.le⟩

/-- For `0 < ε < 1 / 4`, outside `Metric.ball (0 : Euc 4) 2`, `TubedSurface ε` coincides
identically with `Sheet₀ ∪ Sheet₁`. -/
theorem tubedSurface_eq_outside {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    TubedSurface ε \ Metric.ball (0 : Euc 4) 2 = (Sheet₀ ∪ Sheet₁) \ Metric.ball (0 : Euc 4) 2 := by
  have hbox_sub : TubeBox ε ⊆ Metric.ball (0 : Euc 4) 2 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    have hx0sq : x 0 ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1]
    have hsq : ‖x‖ ^ 2 < 2 ^ 2 := by
      rw [norm_sq_euc4, hx.2.2.1]
      nlinarith [hx.2.2.2]
    nlinarith [norm_nonneg x]
  ext x
  constructor
  · rintro ⟨hxT, hxOut⟩
    have hnotBox : x ∉ TubeBox ε := fun hb => hxOut (hbox_sub hb)
    have h := (Set.ext_iff.mp (tubedSurface_eq_outside_box ε) x).mp ⟨hxT, hnotBox⟩
    exact ⟨h.1, hxOut⟩
  · rintro ⟨hxS, hxOut⟩
    have hnotBox : x ∉ TubeBox ε := fun hb => hxOut (hbox_sub hb)
    have h := (Set.ext_iff.mp (tubedSurface_eq_outside_box ε) x).mpr ⟨hxS, hnotBox⟩
    exact ⟨h.1, hxOut⟩

private noncomputable def tubeAlpha (t : ℝ) : ℝ :=
  max 0 (min 1 ((3 * t + 1) / 2))

private noncomputable def tubeRho (ε t : ℝ) : ℝ :=
  ε + (1 - ε) * max 0 ((3 * |t| - 1) / 2)

private lemma tubeRho_bounds {ε t : ℝ} (hε1 : ε < 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    ε ≤ tubeRho ε t ∧ tubeRho ε t ≤ 1 := by
  have habs : |t| ≤ 1 := abs_le.mpr ht
  unfold tubeRho
  have h0 : 0 ≤ max 0 ((3 * |t| - 1) / 2) := le_max_left _ _
  have h1 : max 0 ((3 * |t| - 1) / 2) ≤ 1 := max_le (by norm_num) (by linarith)
  constructor <;> nlinarith

/-- **Compact Tubed Surface is an Annulus**: for `0 < ε < 1` (in particular `0 < ε < 1 / 4`),
the compact tubed surface `TubedSurfaceCompact ε` is explicitly homeomorphic to the connected
annulus `[-1, 1] × S¹`. -/
noncomputable def tubedSurface_homeomorph_annulus {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    TubedSurfaceCompact ε ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc 2) 1) where
  toFun x :=
    let R := Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2)
    (⟨((2 * x.1 0 - 1) / 3) * (1 + 2 * ((R - ε) / (1 - ε))), by
        have h1m : 0 < 1 - ε := sub_pos.mpr hε1
        have hRle : R ≤ 1 := (Real.sqrt_le_sqrt x.2.2).trans_eq Real.sqrt_one
        have hRge : ε ≤ R := by
          rcases x.2.1 with (⟨_, hge⟩ | ⟨_, _, _, heq⟩) | ⟨_, hge⟩
          · have h := Real.sqrt_le_sqrt hge
            rwa [Real.sqrt_sq hε0.le] at h
          · change ε ≤ Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2)
            rw [heq, Real.sqrt_sq hε0.le]
          · have h := Real.sqrt_le_sqrt hge
            rwa [Real.sqrt_sq hε0.le] at h
        have hfrac0 : 0 ≤ (R - ε) / (1 - ε) := div_nonneg (by linarith) h1m.le
        have hfrac1 : (R - ε) / (1 - ε) ≤ 1 := (div_le_one h1m).mpr (by linarith)
        rcases x.2.1 with (⟨hS0, _⟩ | ⟨hx0a, hx0b, _, heq⟩) | ⟨hS1, _⟩
        · rw [hS0.1]
          constructor <;> linarith
        · have hReq : R = ε := by
            change Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2) = ε
            rw [heq, Real.sqrt_sq hε0.le]
          rw [hReq]
          have hz : (ε - ε) / (1 - ε) = 0 := by simp
          rw [hz]
          constructor <;> linarith
        · rw [hS1.1]
          constructor <;> linarith⟩,
     ⟨WithLp.toLp 2 ![x.1 2 / R, x.1 3 / R], by
        have hRpos : 0 < R := by
          rcases x.2.1 with (⟨_, hge⟩ | ⟨_, _, _, heq⟩) | ⟨_, hge⟩
          · exact Real.sqrt_pos.mpr (by nlinarith)
          · exact Real.sqrt_pos.mpr (by nlinarith)
          · exact Real.sqrt_pos.mpr (by nlinarith)
        have hRsq : R ^ 2 = x.1 2 ^ 2 + x.1 3 ^ 2 := Real.sq_sqrt (by positivity)
        rw [mem_sphere_euc2_iff zero_le_one]
        change (x.1 2 / R) ^ 2 + (x.1 3 / R) ^ 2 = 1 ^ 2
        field_simp [hRpos.ne']
        nlinarith⟩)
  invFun p :=
    ⟨WithLp.toLp 2 ![tubeAlpha p.1.1, 0, tubeRho ε p.1.1 * p.2.1 0, tubeRho ε p.1.1 * p.2.1 1], by
      have hω : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 := by
        simpa using (mem_sphere_euc2_iff zero_le_one).mp p.2.2
      have ⟨hρge, hρle⟩ := tubeRho_bounds hε1 p.1.2
      have hrad : (tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2 =
          tubeRho ε p.1.1 ^ 2 := by
        nlinarith
      refine ⟨?_, ?_⟩
      · rcases le_or_gt p.1.1 (-(1 / 3 : ℝ)) with hle | hgt
        · left; left
          refine ⟨⟨?_, rfl⟩, ?_⟩
          · change tubeAlpha p.1.1 = 0
            unfold tubeAlpha
            have h1 : (3 * p.1.1 + 1) / 2 ≤ 0 := by linarith
            rw [min_eq_right (by linarith), max_eq_left h1]
          · change (tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2 ≥ ε ^ 2
            rw [hrad]
            nlinarith
        · rcases le_or_gt p.1.1 (1 / 3 : ℝ) with hmid | hhi
          · left; right
            refine ⟨?_, ?_, rfl, ?_⟩
            · change 0 ≤ tubeAlpha p.1.1
              exact le_max_left _ _
            · change tubeAlpha p.1.1 ≤ 1
              exact max_le zero_le_one (min_le_left _ _)
            · change (tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2 = ε ^ 2
              rw [hrad]
              have habs : |p.1.1| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
              have hρeq : tubeRho ε p.1.1 = ε := by
                unfold tubeRho
                rw [max_eq_left (by linarith)]
                ring
              rw [hρeq]
          · right
            refine ⟨⟨?_, rfl⟩, ?_⟩
            · change tubeAlpha p.1.1 = 1
              unfold tubeAlpha
              have h1 : 1 ≤ (3 * p.1.1 + 1) / 2 := by linarith
              rw [min_eq_left h1, max_eq_right zero_le_one]
            · change (tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2 ≥ ε ^ 2
              rw [hrad]
              nlinarith
      · change (tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2 ≤ 1
        rw [hrad]
        nlinarith⟩
  left_inv x := by
    let R := Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2)
    have h1m : 0 < 1 - ε := sub_pos.mpr hε1
    have hRle : R ≤ 1 := (Real.sqrt_le_sqrt x.2.2).trans_eq Real.sqrt_one
    have hRge : ε ≤ R := by
      rcases x.2.1 with (⟨_, hge⟩ | ⟨_, _, _, heq⟩) | ⟨_, hge⟩
      · have h := Real.sqrt_le_sqrt hge
        rwa [Real.sqrt_sq hε0.le] at h
      · change ε ≤ Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2)
        rw [heq, Real.sqrt_sq hε0.le]
      · have h := Real.sqrt_le_sqrt hge
        rwa [Real.sqrt_sq hε0.le] at h
    have hRpos : 0 < R := lt_of_lt_of_le hε0 hRge
    let t := ((2 * x.1 0 - 1) / 3) * (1 + 2 * ((R - ε) / (1 - ε)))
    have hα : tubeAlpha t = x.1 0 ∧ tubeRho ε t = R := by
      rcases x.2.1 with (⟨hS0, _⟩ | ⟨hx0a, hx0b, _, heq⟩) | ⟨hS1, _⟩
      · have ht_eq : t = -((1 + 2 * ((R - ε) / (1 - ε))) / 3) := by
          simp only [t, hS0.1]; ring
        have ht_le : t ≤ -(1 / 3 : ℝ) := by
          have hfrac : 0 ≤ (R - ε) / (1 - ε) := div_nonneg (by linarith) h1m.le
          linarith
        have hαeq : tubeAlpha t = 0 := by
          unfold tubeAlpha
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        have hρeq : tubeRho ε t = R := by
          unfold tubeRho
          rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), ht_eq]
          field_simp [h1m.ne']
          ring
        exact ⟨hαeq.trans hS0.1.symm, hρeq⟩
      · have hReq : R = ε := by
          change Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2) = ε
          rw [heq, Real.sqrt_sq hε0.le]
        have ht_eq : t = (2 * x.1 0 - 1) / 3 := by
          simp only [t, hReq, sub_self, zero_div, mul_zero, add_zero, mul_one]
        have habs : |t| ≤ 1 / 3 := by
          rw [ht_eq, abs_le]
          constructor <;> linarith
        have hαeq : tubeAlpha t = x.1 0 := by
          unfold tubeAlpha
          have hlin : (3 * t + 1) / 2 = x.1 0 := by rw [ht_eq]; ring
          rw [hlin, min_eq_right hx0b, max_eq_right hx0a]
        have hρeq : tubeRho ε t = R := by
          unfold tubeRho
          rw [max_eq_left (by linarith), hReq]
          ring
        exact ⟨hαeq, hρeq⟩
      · have ht_eq : t = (1 + 2 * ((R - ε) / (1 - ε))) / 3 := by
          simp only [t, hS1.1]; ring
        have ht_ge : (1 / 3 : ℝ) ≤ t := by
          have hfrac : 0 ≤ (R - ε) / (1 - ε) := div_nonneg (by linarith) h1m.le
          linarith
        have hαeq : tubeAlpha t = 1 := by
          unfold tubeAlpha
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        have hρeq : tubeRho ε t = R := by
          unfold tubeRho
          rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), ht_eq]
          field_simp [h1m.ne']
          ring
        exact ⟨hαeq.trans hS1.1.symm, hρeq⟩
    have hx1 : x.1 1 = 0 := by
      rcases x.2.1 with (⟨hS0, _⟩ | ⟨_, _, h1, _⟩) | ⟨hS1, _⟩
      · exact hS0.2
      · exact h1
      · exact hS1.2
    apply Subtype.ext
    apply euc4_ext
    · exact hα.1
    · exact hx1.symm
    · change tubeRho ε t * (x.1 2 / R) = x.1 2
      rw [hα.2, mul_div_cancel₀ _ hRpos.ne']
    · change tubeRho ε t * (x.1 3 / R) = x.1 3
      rw [hα.2, mul_div_cancel₀ _ hRpos.ne']
  right_inv p := by
    have h1m : 0 < 1 - ε := sub_pos.mpr hε1
    have hω : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 := by
      simpa using (mem_sphere_euc2_iff zero_le_one).mp p.2.2
    have ⟨hρge, _⟩ := tubeRho_bounds hε1 p.1.2
    have hρpos : 0 < tubeRho ε p.1.1 := lt_of_lt_of_le hε0 hρge
    have hR : Real.sqrt ((tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2) =
        tubeRho ε p.1.1 := by
      have hsq : (tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2 =
          tubeRho ε p.1.1 ^ 2 := by nlinarith
      rw [hsq, Real.sqrt_sq hρpos.le]
    apply Prod.ext
    · apply Subtype.ext
      change ((2 * tubeAlpha p.1.1 - 1) / 3) *
        (1 + 2 * ((Real.sqrt ((tubeRho ε p.1.1 * p.2.1 0) ^ 2 +
          (tubeRho ε p.1.1 * p.2.1 1) ^ 2) - ε) / (1 - ε))) = p.1.1
      rw [hR]
      rcases le_or_gt p.1.1 (-(1 / 3 : ℝ)) with hle | hgt
      · have hα : tubeAlpha p.1.1 = 0 := by
          unfold tubeAlpha
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        have hρ : tubeRho ε p.1.1 = ε + (1 - ε) * ((-3 * p.1.1 - 1) / 2) := by
          unfold tubeRho
          rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
          ring
        rw [hα, hρ]
        field_simp [h1m.ne']
        ring
      · rcases le_or_gt p.1.1 (1 / 3 : ℝ) with hmid | hhi
        · have hα : tubeAlpha p.1.1 = (3 * p.1.1 + 1) / 2 := by
            unfold tubeAlpha
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          have habs : |p.1.1| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hρ : tubeRho ε p.1.1 = ε := by
            unfold tubeRho
            rw [max_eq_left (by linarith)]
            ring
          rw [hα, hρ]
          ring
        · have hα : tubeAlpha p.1.1 = 1 := by
            unfold tubeAlpha
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          have hρ : tubeRho ε p.1.1 = ε + (1 - ε) * ((3 * p.1.1 - 1) / 2) := by
            unfold tubeRho
            rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
          rw [hα, hρ]
          field_simp [h1m.ne']
          ring
    · apply Subtype.ext
      apply euc2_ext
      · change tubeRho ε p.1.1 * p.2.1 0 /
          Real.sqrt ((tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2) = p.2.1 0
        rw [hR, mul_div_cancel_left₀ _ hρpos.ne']
      · change tubeRho ε p.1.1 * p.2.1 1 /
          Real.sqrt ((tubeRho ε p.1.1 * p.2.1 0) ^ 2 + (tubeRho ε p.1.1 * p.2.1 1) ^ 2) = p.2.1 1
        rw [hR, mul_div_cancel_left₀ _ hρpos.ne']
  continuous_toFun := by
    have hx : ∀ i : Fin 4, Continuous (fun x : TubedSurfaceCompact ε => x.1 i) := fun i =>
      (continuous_euc4_coord i).comp continuous_subtype_val
    have hR : Continuous (fun x : TubedSurfaceCompact ε =>
        Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2)) :=
      Real.continuous_sqrt.comp (((hx 2).pow 2).add ((hx 3).pow 2))
    have hRne : ∀ x : TubedSurfaceCompact ε, Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2) ≠ 0 := fun x => by
      have hpos : 0 < Real.sqrt (x.1 2 ^ 2 + x.1 3 ^ 2) := by
        rcases x.2.1 with (⟨_, hge⟩ | ⟨_, _, _, heq⟩) | ⟨_, hge⟩
        · exact Real.sqrt_pos.mpr (by nlinarith)
        · exact Real.sqrt_pos.mpr (by nlinarith)
        · exact Real.sqrt_pos.mpr (by nlinarith)
      exact hpos.ne'
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact ((((continuous_const.mul (hx 0)).sub continuous_const).div_const 3).mul
        (continuous_const.add (continuous_const.mul ((hR.sub continuous_const).div_const (1 - ε)))))
    · refine Continuous.subtype_mk ?_ _
      exact continuous_toLp2 ((hx 2).div hR hRne) ((hx 3).div hR hRne)
  continuous_invFun := by
    have ht : Continuous (fun p : Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc 2) 1 => p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hω : ∀ i : Fin 2, Continuous
        (fun p : Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc 2) 1 => p.2.1 i) := fun i =>
      (continuous_euc2_coord i).comp (continuous_subtype_val.comp continuous_snd)
    have hα : Continuous (fun p : Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc 2) 1 =>
        tubeAlpha p.1.1) :=
      continuous_const.max
        (continuous_const.min (((continuous_const.mul ht).add continuous_const).div_const 2))
    have hρ : Continuous (fun p : Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc 2) 1 =>
        tubeRho ε p.1.1) :=
      continuous_const.add
        (continuous_const.mul
          (continuous_const.max
            (((continuous_const.mul ht.abs).sub continuous_const).div_const 2)))
    refine Continuous.subtype_mk ?_ _
    exact continuous_toLp4 hα continuous_const (hρ.mul (hω 0)) (hρ.mul (hω 1))

/-- Shifted copy of `TubedSurface ε` translated by `y₁` in the `x₁`-direction (parallel push-off
for simultaneous multiple tubing, BKKPR Fig. 15.3). -/
def ShiftedTubedSurface (y₁ ε : ℝ) : Set (Euc 4) :=
  (fun x : Euc 4 => x + WithLp.toLp 2 ![0, y₁, 0, 0]) '' TubedSurface ε

/-- **Simultaneous Multiple Tubing via Parallel Push-offs (BKKPR Fig. 15.3)**:
For any `k : ℕ`, there exist `k` pairwise disjoint parallel tubings at strictly increasing radii
`0 < ε₀ < ε₁ < ⋯ < ε_{k-1} < 1/4` and strictly increasing `x₁`-offsets `y₀ < y₁ < ⋯ < y_{k-1}`,
each completely disjoint from `PlaneA` and homeomorphic (on its compact core) to the annulus
`[-1, 1] × S¹`. -/
theorem tubedSurface_parallel_pushoffs (k : ℕ) :
    ∃ (ε y : Fin k → ℝ),
      StrictMono ε ∧
      StrictMono y ∧
      (∀ i, 0 < ε i ∧ ε i < 1 / 4) ∧
      (∀ i, Disjoint (ShiftedTubedSurface (y i) (ε i)) PlaneA) ∧
      (∀ i j, i ≠ j →
        Disjoint (ShiftedTubedSurface (y i) (ε i)) (ShiftedTubedSurface (y j) (ε j))) ∧
      (∀ i, Nonempty
        ({x ∈ ShiftedTubedSurface (y i) (ε i) | (x 2) ^ 2 + (x 3) ^ 2 ≤ 1} ≃ₜ
          (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc 2) 1))) := by
  let ε : Fin k → ℝ := fun i => ((i.1 : ℝ) + 1) / (4 * ((k : ℝ) + 1))
  let y : Fin k → ℝ := fun i => (i.1 : ℝ)
  have hε_pos : ∀ i : Fin k, 0 < ε i := fun i => by
    have hnum : (0 : ℝ) < (i.1 : ℝ) + 1 := by positivity
    have hden : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
    exact div_pos hnum hden
  have hε_lt : ∀ i : Fin k, ε i < 1 / 4 := fun i => by
    have hi : (i.1 : ℝ) < (k : ℝ) := Nat.cast_lt.mpr i.2
    have hden : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine ⟨ε, y, ?_, ?_, fun i => ⟨hε_pos i, hε_lt i⟩, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    have hden : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
    exact div_lt_div_of_pos_right (by linarith) hden
  · intro i j hij
    exact Nat.cast_lt.mpr hij
  · intro i
    rw [Set.disjoint_left]
    rintro z ⟨x, hxT, rfl⟩ hzA
    have hxA : x ∈ PlaneA := by
      constructor
      · have h := hzA.1
        change x 2 + 0 = 0 at h
        linarith
      · have h := hzA.2
        change x 3 + 0 = 0 at h
        linarith
    exact Set.disjoint_left.mp (tubedSurface_disjoint_planeA (hε_pos i)) hxT hxA
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x, hxT, rfl⟩ ⟨w, hwT, hzw⟩
    have hx1 : x 1 = 0 := by
      rcases hxT with (⟨hS0, _⟩ | ⟨_, _, h1, _⟩) | ⟨hS1, _⟩
      · exact hS0.2
      · exact h1
      · exact hS1.2
    have hw1 : w 1 = 0 := by
      rcases hwT with (⟨hS0, _⟩ | ⟨_, _, h1, _⟩) | ⟨hS1, _⟩
      · exact hS0.2
      · exact h1
      · exact hS1.2
    have h1eq := congrArg (fun v : Euc 4 => v 1) hzw
    change w 1 + y j = x 1 + y i at h1eq
    rw [hx1, hw1, zero_add, zero_add] at h1eq
    have hnat : j.1 = i.1 := Nat.cast_injective h1eq
    exact hij (Fin.ext hnat.symm)
  · intro i
    let shift : Euc 4 ≃ₜ Euc 4 := Homeomorph.addRight (WithLp.toLp 2 ![0, y i, 0, 0])
    let eCore : {x ∈ ShiftedTubedSurface (y i) (ε i) | (x 2) ^ 2 + (x 3) ^ 2 ≤ 1} ≃ₜ
        TubedSurfaceCompact (ε i) :=
      { toFun := fun z =>
          ⟨shift.symm z.1, by
            rcases z.2.1 with ⟨x, hxT, hzx⟩
            have hsymm : shift.symm z.1 = x := by
              rw [← hzx]
              exact shift.symm_apply_apply x
            rw [hsymm]
            refine ⟨hxT, ?_⟩
            have h2 : z.1 2 = x 2 := by rw [← hzx]; change x 2 + 0 = x 2; ring
            have h3 : z.1 3 = x 3 := by rw [← hzx]; change x 3 + 0 = x 3; ring
            have hle := z.2.2
            rwa [h2, h3] at hle⟩
        invFun := fun x =>
          ⟨shift x.1, by
            refine ⟨⟨x.1, x.2.1, rfl⟩, ?_⟩
            change (x.1 2 + 0) ^ 2 + (x.1 3 + 0) ^ 2 ≤ 1
            simpa using x.2.2⟩
        left_inv := fun z => Subtype.ext (shift.apply_symm_apply z.1)
        right_inv := fun x => Subtype.ext (shift.symm_apply_apply x.1)
        continuous_toFun := by
          exact (shift.symm.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          exact (shift.continuous.comp continuous_subtype_val).subtype_mk _ }
    exact ⟨eCore.trans (tubedSurface_homeomorph_annulus (hε_pos i) (by linarith [hε_lt i]))⟩

end ModelTubing

/-! ## Part 3 — Explicit Model Boundary Twisting in `ℝ⁴` (BKKPR §15.2.2) -/

section BoundaryTwisting

/-- Untwisted half-plane `W₀ = {x ∈ ℝ⁴ | x₁ = 0 ∧ 0 ≤ x₂ ∧ x₃ = 0}` meeting `PlaneA` only along
its boundary `{x₁ = x₂ = x₃ = 0}`. -/
def UntwistedHalfPlane : Set (Euc 4) :=
  {x | x 1 = 0 ∧ 0 ≤ x 2 ∧ x 3 = 0}

/-- Smooth monotone angle function `θ(u) = 2π · smoothTransition((u + 1)/2)` transitioning from
`0` (for `u ≤ -1`) through `π` (at `u = 0`) to `2π` (for `u ≥ 1`). -/
noncomputable def twistAngle (u : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition ((u + 1) / 2)

/-- Smooth radial damping function `ρ(v) = smoothTransition(1 - v)` equal to `1` for `v ≤ 0`,
`1/2` at `v = 1/2`, and `0` for `v ≥ 1`. -/
noncomputable def twistDamp (v : ℝ) : ℝ :=
  Real.smoothTransition (1 - v)

lemma twistAngle_contDiff : ContDiff ℝ (⊤ : ℕ∞) twistAngle :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))

lemma twistDamp_contDiff : ContDiff ℝ (⊤ : ℕ∞) twistDamp :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma twistAngle_of_le_neg_one {u : ℝ} (hu : u ≤ -1) : twistAngle u = 0 := by
  unfold twistAngle
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma twistAngle_of_one_le {u : ℝ} (hu : 1 ≤ u) : twistAngle u = 2 * Real.pi := by
  unfold twistAngle
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma twistAngle_zero : twistAngle 0 = Real.pi := by
  unfold twistAngle
  have h : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [h, smoothTransition_half]
  ring

lemma twistAngle_mem_Icc (u : ℝ) : twistAngle u ∈ Icc 0 (2 * Real.pi) := by
  unfold twistAngle
  have h0 := Real.smoothTransition.nonneg ((u + 1) / 2)
  have h1 := Real.smoothTransition.le_one ((u + 1) / 2)
  have hpi := Real.pi_pos
  exact ⟨by positivity, by nlinarith⟩

lemma twistAngle_eq_pi_iff {u : ℝ} : twistAngle u = Real.pi ↔ u = 0 := by
  unfold twistAngle
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have hst : Real.smoothTransition ((u + 1) / 2) = 1 / 2 := by
      have h1 : 2 * Real.pi * Real.smoothTransition ((u + 1) / 2) = 2 * Real.pi * (1 / 2) := by
        linarith
      exact mul_left_cancel₀ (by positivity) h1
    have hu := smoothTransition_eq_half_iff.mp hst
    linarith
  · rintro rfl
    have h : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
    rw [h, smoothTransition_half]
    ring

lemma hasDerivAt_twistAngle_zero : HasDerivAt twistAngle (2 * Real.pi) 0 := by
  have hlin : HasDerivAt (fun u : ℝ => (u + 1) / 2) (1 / 2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).div_const 2
    simpa using h
  have hst : HasDerivAt Real.smoothTransition 2 (((0 : ℝ) + 1) / 2) := by
    have h : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
    rw [h]
    exact hasDerivAt_smoothTransition_half
  have hcomp := (hst.comp (0 : ℝ) hlin).const_mul (2 * Real.pi)
  simp only [Function.comp_def] at hcomp
  unfold twistAngle
  convert hcomp using 1
  ring

lemma twistDamp_zero : twistDamp 0 = 1 := by
  unfold twistDamp
  exact Real.smoothTransition.one_of_one_le (by norm_num)

lemma twistDamp_of_one_le {v : ℝ} (hv : 1 ≤ v) : twistDamp v = 0 := by
  unfold twistDamp
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma twistDamp_half : twistDamp (1 / 2) = 1 / 2 := by
  unfold twistDamp
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h, smoothTransition_half]

lemma twistDamp_pos_of_lt_one {v : ℝ} (hv : v < 1) : 0 < twistDamp v :=
  Real.smoothTransition.pos_of_pos (sub_pos.mpr hv)

lemma hasDerivAt_twistDamp_half : HasDerivAt twistDamp (-2) (1 / 2) := by
  have hlin : HasDerivAt (fun v : ℝ => 1 - v) (-1) (1 / 2) := by
    simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
  have hst : HasDerivAt Real.smoothTransition 2 ((1 : ℝ) - 1 / 2) := by
    have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h]
    exact hasDerivAt_smoothTransition_half
  have hcomp := hst.comp (1 / 2 : ℝ) hlin
  simp only [Function.comp_def] at hcomp
  unfold twistDamp
  convert hcomp using 1
  ring

/-- **Explicit `C^∞` Boundary-Twisted Immersion/Embedding (BKKPR §15.2.2)**:
For `s : ℤ` (in particular `s = ±1`) and `(u, v) ∈ ℝ × ℝ`:
`boundaryTwist s (u, v) = (u, v ρ(v) sin(s θ(u)/2), v (ρ(v) cos(s θ(u)) + (1 - ρ(v))), v ρ(v) sin(s θ(u)))`.
This is globally `C^∞`, has an explicit `C^∞` global left inverse (so it is a globally embedded
surface with no self-intersections), agrees identically with `(u, 0, v, 0)` on `v = 0`, `v ≥ 1`,
and `|u| ≥ 1`, winds the boundary normal framing by `s` full turns, and for `s = ±1` creates
exactly one transverse interior intersection with `PlaneA` at `(u, v) = (0, 1/2)`. -/
noncomputable def boundaryTwist (s : ℤ) (p : ℝ × ℝ) : Euc 4 :=
  WithLp.toLp 2 ![
    p.1,
    p.2 * twistDamp p.2 * Real.sin ((s : ℝ) * twistAngle p.1 / 2),
    p.2 * (twistDamp p.2 * Real.cos ((s : ℝ) * twistAngle p.1) + (1 - twistDamp p.2)),
    p.2 * twistDamp p.2 * Real.sin ((s : ℝ) * twistAngle p.1)
  ]

/-- `boundaryTwist s` is globally `C^∞` on `ℝ × ℝ`. -/
theorem boundaryTwist_contDiff (s : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (boundaryTwist s) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => twistAngle p.1) :=
    twistAngle_contDiff.comp hu
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => twistDamp p.2) :=
    twistDamp_contDiff.comp hv
  have hsin_half : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Real.sin ((s : ℝ) * twistAngle p.1 / 2)) :=
    Real.contDiff_sin.comp ((contDiff_const.mul hθ).div_const 2)
  have hcos : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Real.cos ((s : ℝ) * twistAngle p.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul hθ)
  have hsin : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Real.sin ((s : ℝ) * twistAngle p.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul hθ)
  exact contDiff_toLp4 hu
    ((hv.mul hρ).mul hsin_half)
    (hv.mul ((hρ.mul hcos).add (contDiff_const.sub hρ)))
    ((hv.mul hρ).mul hsin)

/-- Explicit `C^∞` global left inverse `x ↦ (x₀, x₂ + 2 sin(s θ(x₀)/2) x₁)` to `boundaryTwist s`,
showing `boundaryTwist s` is a global smooth topological embedding with zero self-intersections. -/
noncomputable def boundaryTwistLeftInv (s : ℤ) (x : Euc 4) : ℝ × ℝ :=
  (x 0, x 2 + 2 * Real.sin ((s : ℝ) * twistAngle (x 0) / 2) * x 1)

theorem boundaryTwist_left_inverse (s : ℤ) (p : ℝ × ℝ) :
    boundaryTwistLeftInv s (boundaryTwist s p) = p := by
  apply Prod.ext
  · rfl
  · change p.2 * (twistDamp p.2 * Real.cos ((s : ℝ) * twistAngle p.1) + (1 - twistDamp p.2)) +
      2 * Real.sin ((s : ℝ) * twistAngle p.1 / 2) *
        (p.2 * twistDamp p.2 * Real.sin ((s : ℝ) * twistAngle p.1 / 2)) = p.2
    have htrig : Real.cos ((s : ℝ) * twistAngle p.1) +
        2 * Real.sin ((s : ℝ) * twistAngle p.1 / 2) ^ 2 = 1 := by
      have h := Real.cos_two_mul ((s : ℝ) * twistAngle p.1 / 2)
      have h2 : 2 * ((s : ℝ) * twistAngle p.1 / 2) = (s : ℝ) * twistAngle p.1 := by ring
      rw [h2] at h
      have hsq := Real.sin_sq_add_cos_sq ((s : ℝ) * twistAngle p.1 / 2)
      linarith
    have hfac :
        p.2 * (twistDamp p.2 * Real.cos ((s : ℝ) * twistAngle p.1) + (1 - twistDamp p.2)) +
        2 * Real.sin ((s : ℝ) * twistAngle p.1 / 2) *
          (p.2 * twistDamp p.2 * Real.sin ((s : ℝ) * twistAngle p.1 / 2)) =
        p.2 * (twistDamp p.2 * (Real.cos ((s : ℝ) * twistAngle p.1) +
          2 * Real.sin ((s : ℝ) * twistAngle p.1 / 2) ^ 2) + (1 - twistDamp p.2)) := by
      ring
    rw [hfac, htrig]
    ring

theorem boundaryTwist_injective (s : ℤ) : Function.Injective (boundaryTwist s) :=
  Function.LeftInverse.injective (boundaryTwist_left_inverse s)

/-- `boundaryTwist s` agrees identically with the untwisted half-plane parametrization
`(u, v) ↦ (u, 0, v, 0)` outside `(-1, 1) × (0, 1)` (i.e. whenever `u ≤ -1`, `1 ≤ u`, `1 ≤ v`, or
`v = 0`). -/
theorem boundaryTwist_eq_untwisted_outside (s : ℤ) {u v : ℝ}
    (h : u ≤ -1 ∨ 1 ≤ u ∨ 1 ≤ v ∨ v = 0) :
    boundaryTwist s (u, v) = WithLp.toLp 2 ![u, 0, v, 0] := by
  rcases h with hu0 | hu1 | hv1 | hv0
  · have hθ := twistAngle_of_le_neg_one hu0
    apply euc4_ext <;> simp [boundaryTwist, hθ]
  · have hθ := twistAngle_of_one_le hu1
    have hsin_half : Real.sin ((s : ℝ) * (2 * Real.pi) / 2) = 0 := by
      have hmul : (s : ℝ) * (2 * Real.pi) / 2 = (s : ℝ) * Real.pi := by ring
      rw [hmul]
      exact Real.sin_int_mul_pi s
    have hcos : Real.cos ((s : ℝ) * (2 * Real.pi)) = 1 := by
      have hmul : (s : ℝ) * (2 * Real.pi) = 0 + (s : ℝ) * (2 * Real.pi) := by ring
      rw [hmul, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    have hsin : Real.sin ((s : ℝ) * (2 * Real.pi)) = 0 := by
      have hmul : (s : ℝ) * (2 * Real.pi) = 0 + (s : ℝ) * (2 * Real.pi) := by ring
      rw [hmul, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    apply euc4_ext <;> simp [boundaryTwist, hθ, hsin_half, hcos, hsin]
  · have hρ := twistDamp_of_one_le hv1
    apply euc4_ext <;> simp [boundaryTwist, hρ]
  · subst hv0
    apply euc4_ext <;> simp [boundaryTwist]

private lemma sin_eq_zero_in_Ioo_two_pi {t : ℝ} (h0 : 0 < t) (h2 : t < 2 * Real.pi)
    (hsin : Real.sin t = 0) : t = Real.pi := by
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨k, hk⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 2 := by nlinarith
  have hk_int1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_int2 : k < 2 := by exact_mod_cast hk_lt
  have hk1 : k = 1 := by omega
  rw [hk1] at hk
  simpa using hk.symm

/-- **Exact Single Interior Intersection of Boundary Twisting with `PlaneA` (BKKPR §15.2.2)**:
For `s = ±1`, in the open half-plane `{v > 0}`, `boundaryTwist s (u, v) ∈ PlaneA` holds at the
UNIQUE point `(u, v) = (0, 1/2)`. -/
theorem boundaryTwist_inter_planeA_interior_eq_singleton {s : ℤ} (hs : s = 1 ∨ s = -1) :
    {p : ℝ × ℝ | 0 < p.2 ∧ boundaryTwist s p ∈ PlaneA} = {(0, 1 / 2)} := by
  ext ⟨u, v⟩
  simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hv_pos, hz, hw⟩
    change v * (twistDamp v * Real.cos ((s : ℝ) * twistAngle u) + (1 - twistDamp v)) = 0 at hz
    change v * twistDamp v * Real.sin ((s : ℝ) * twistAngle u) = 0 at hw
    have hv_lt : v < 1 := by
      by_contra hge
      push Not at hge
      rw [twistDamp_of_one_le hge] at hz
      linarith
    have hρ_pos : 0 < twistDamp v := twistDamp_pos_of_lt_one hv_lt
    have hsin_s : Real.sin ((s : ℝ) * twistAngle u) = 0 := by
      rcases mul_eq_zero.mp hw with hvr | hsin
      · exfalso
        have : 0 < v * twistDamp v := mul_pos hv_pos hρ_pos
        linarith
      · exact hsin
    have hsin : Real.sin (twistAngle u) = 0 := by
      rcases hs with rfl | rfl
      · simpa using hsin_s
      · simpa [Real.sin_neg] using hsin_s
    have ⟨hθ0, hθ2⟩ := twistAngle_mem_Icc u
    have hθ_ne_zero : twistAngle u ≠ 0 := by
      intro h0
      rw [h0, mul_zero, Real.cos_zero] at hz
      have : v * (twistDamp v * 1 + (1 - twistDamp v)) = v := by ring
      rw [this] at hz
      linarith
    have hθ_ne_two_pi : twistAngle u ≠ 2 * Real.pi := by
      intro h2
      have hcos : Real.cos ((s : ℝ) * twistAngle u) = 1 := by
        rw [h2]
        rcases hs with rfl | rfl
        · simp [Real.cos_two_pi]
        · simp [Real.cos_neg, Real.cos_two_pi]
      rw [hcos] at hz
      have : v * (twistDamp v * 1 + (1 - twistDamp v)) = v := by ring
      rw [this] at hz
      linarith
    have hθ_pi : twistAngle u = Real.pi :=
      sin_eq_zero_in_Ioo_two_pi (lt_of_le_of_ne hθ0 hθ_ne_zero.symm)
        (lt_of_le_of_ne hθ2 hθ_ne_two_pi) hsin
    have hu0 : u = 0 := twistAngle_eq_pi_iff.mp hθ_pi
    have hcos_neg : Real.cos ((s : ℝ) * twistAngle u) = -1 := by
      rw [hθ_pi]
      rcases hs with rfl | rfl <;> simp [Real.cos_pi]
    rw [hcos_neg] at hz
    have hρ_half : twistDamp v = 1 / 2 := by
      have hfac : v * (1 - 2 * twistDamp v) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hv0 | h12
      · linarith
      · linarith
    have hv_half : v = 1 / 2 := by
      unfold twistDamp at hρ_half
      have h1v := smoothTransition_eq_half_iff.mp hρ_half
      linarith
    exact ⟨hu0, hv_half⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, ?_, ?_⟩
    · change (1 / 2 : ℝ) * (twistDamp (1 / 2) * Real.cos ((s : ℝ) * twistAngle 0) +
        (1 - twistDamp (1 / 2))) = 0
      rw [twistDamp_half, twistAngle_zero]
      rcases hs with rfl | rfl <;> simp [Real.cos_pi] <;> norm_num
    · change (1 / 2 : ℝ) * twistDamp (1 / 2) * Real.sin ((s : ℝ) * twistAngle 0) = 0
      rw [twistAngle_zero]
      rcases hs with rfl | rfl <;> simp [Real.sin_pi]

/-- Exact value of `boundaryTwist s` at the unique interior intersection point `(0, 1/2)`. -/
lemma boundaryTwist_at_inter {s : ℤ} (hs : s = 1 ∨ s = -1) :
    boundaryTwist s (0, 1 / 2) = WithLp.toLp 2 ![0, (s : ℝ) / 4, 0, 0] := by
  have hsin_half : Real.sin ((s : ℝ) * Real.pi / 2) = (s : ℝ) := by
    rcases hs with rfl | rfl
    · simp [Real.sin_pi_div_two]
    · have : ((-1 : ℤ) : ℝ) * Real.pi / 2 = -(Real.pi / 2) := by push_cast; ring
      rw [this, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
  have hcos : Real.cos ((s : ℝ) * Real.pi) = -1 := by
    rcases hs with rfl | rfl <;> simp [Real.cos_pi]
  have hsin : Real.sin ((s : ℝ) * Real.pi) = 0 := by
    rcases hs with rfl | rfl <;> simp [Real.sin_pi]
  apply euc4_ext
  · rfl
  · change (1 / 2 : ℝ) * twistDamp (1 / 2) * Real.sin ((s : ℝ) * twistAngle 0 / 2) = (s : ℝ) / 4
    rw [twistDamp_half, twistAngle_zero, hsin_half]
    ring
  · change (1 / 2 : ℝ) * (twistDamp (1 / 2) * Real.cos ((s : ℝ) * twistAngle 0) +
      (1 - twistDamp (1 / 2))) = 0
    rw [twistDamp_half, twistAngle_zero, hcos]
    ring
  · change (1 / 2 : ℝ) * twistDamp (1 / 2) * Real.sin ((s : ℝ) * twistAngle 0) = 0
    rw [twistAngle_zero, hsin]
    ring

/-- Image form of `boundaryTwist_inter_planeA_interior_eq_singleton`: the interior image of the
boundary-twisted half-plane meets `PlaneA` in the single point `(0, s / 4, 0, 0)`. -/
theorem boundaryTwist_image_inter_planeA_interior_eq_singleton {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (boundaryTwist s '' {p : ℝ × ℝ | 0 < p.2}) ∩ PlaneA =
      {WithLp.toLp 2 ![0, (s : ℝ) / 4, 0, 0]} := by
  ext x
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨p, hp_pos, rfl⟩, hxA⟩
    have hp : p = (0, 1 / 2) := by
      have h := (Set.ext_iff.mp (boundaryTwist_inter_planeA_interior_eq_singleton hs) p).mp
        ⟨hp_pos, hxA⟩
      simpa using h
    rw [hp]
    exact boundaryTwist_at_inter hs
  · rintro rfl
    refine ⟨⟨(0, 1 / 2), by norm_num, boundaryTwist_at_inter hs⟩, ⟨rfl, rfl⟩⟩

/-- Standard parametrization `(u, v) ↦ (u, v, 0, 0)` of `PlaneA`. -/
def planeAParam (p : ℝ × ℝ) : Euc 4 :=
  WithLp.toLp 2 ![p.1, p.2, 0, 0]

/-- **Transversality of Boundary Twisting at the Interior Intersection Point**:
At `(u, v) = (0, 1/2)` (hitting `PlaneA` at `(0, s/4, 0, 0)`), the 4×4 intersection Jacobian
determinant between `boundaryTwist s` and `planeAParam` equals `(s : ℝ) * Real.pi ≠ 0`
(`+π > 0` for `s = +1`, `-π < 0` for `s = -1`). -/
theorem boundaryTwist_transverse_at_inter {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Matrix.det (sheetIntersectionMatrix (boundaryTwist s) planeAParam (0, 1 / 2) (0, (s : ℝ) / 4)) =
      (s : ℝ) * Real.pi ∧
    Matrix.det (sheetIntersectionMatrix (boundaryTwist s) planeAParam (0, 1 / 2) (0, (s : ℝ) / 4)) ≠
      0 := by
  have hcos_half : Real.cos ((s : ℝ) * Real.pi / 2) = 0 := by
    rcases hs with rfl | rfl
    · simp [Real.cos_pi_div_two]
    · have : ((-1 : ℤ) : ℝ) * Real.pi / 2 = -(Real.pi / 2) := by push_cast; ring
      rw [this, Real.cos_neg, Real.cos_pi_div_two]
  have hsin_half : Real.sin ((s : ℝ) * Real.pi / 2) = (s : ℝ) := by
    rcases hs with rfl | rfl
    · simp [Real.sin_pi_div_two]
    · have : ((-1 : ℤ) : ℝ) * Real.pi / 2 = -(Real.pi / 2) := by push_cast; ring
      rw [this, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
  have hcos_pi : Real.cos ((s : ℝ) * Real.pi) = -1 := by
    rcases hs with rfl | rfl <;> simp [Real.cos_pi]
  have hsin_pi : Real.sin ((s : ℝ) * Real.pi) = 0 := by
    rcases hs with rfl | rfl <;> simp [Real.sin_pi]
  -- Partial derivative w.r.t. u at (0, 1/2)
  have hdu : HasDerivAt (fun u => boundaryTwist s (u, 1 / 2))
      (WithLp.toLp 2 ![1, 0, 0, -((s : ℝ) * Real.pi / 2)]) 0 := by
    have hθ := hasDerivAt_twistAngle_zero
    have h1 : HasDerivAt
        (fun u => (1 / 2 : ℝ) * twistDamp (1 / 2) * Real.sin ((s : ℝ) * twistAngle u / 2)) 0 0 := by
      have ha : HasDerivAt (fun u => (s : ℝ) * twistAngle u / 2) ((s : ℝ) * Real.pi) 0 := by
        convert (hθ.const_mul (s : ℝ)).div_const 2 using 1
        ring
      have hsin := (Real.hasDerivAt_sin ((s : ℝ) * twistAngle 0 / 2)).comp 0 ha
      have hmul := hsin.const_mul ((1 / 2 : ℝ) * twistDamp (1 / 2))
      simp only [Function.comp_def] at hmul
      convert hmul using 1
      rw [twistAngle_zero, hcos_half]
      ring
    have h2 : HasDerivAt
        (fun u => (1 / 2 : ℝ) * (twistDamp (1 / 2) * Real.cos ((s : ℝ) * twistAngle u) +
          (1 - twistDamp (1 / 2)))) 0 0 := by
      have ha : HasDerivAt (fun u => (s : ℝ) * twistAngle u) ((s : ℝ) * (2 * Real.pi)) 0 :=
        hθ.const_mul (s : ℝ)
      have hcos := (Real.hasDerivAt_cos ((s : ℝ) * twistAngle 0)).comp 0 ha
      have hmul := ((hcos.const_mul (twistDamp (1 / 2))).add_const (1 - twistDamp (1 / 2))).const_mul
        (1 / 2 : ℝ)
      simp only [Function.comp_def] at hmul
      convert hmul using 1
      rw [twistAngle_zero, hsin_pi]
      ring
    have h3 : HasDerivAt
        (fun u => (1 / 2 : ℝ) * twistDamp (1 / 2) * Real.sin ((s : ℝ) * twistAngle u))
        (-((s : ℝ) * Real.pi / 2)) 0 := by
      have ha : HasDerivAt (fun u => (s : ℝ) * twistAngle u) ((s : ℝ) * (2 * Real.pi)) 0 :=
        hθ.const_mul (s : ℝ)
      have hsin := (Real.hasDerivAt_sin ((s : ℝ) * twistAngle 0)).comp 0 ha
      have hmul := hsin.const_mul ((1 / 2 : ℝ) * twistDamp (1 / 2))
      simp only [Function.comp_def] at hmul
      convert hmul using 1
      rw [twistDamp_half, twistAngle_zero, hcos_pi]
      ring
    exact hasDerivAt_toLp4 (hasDerivAt_id (0 : ℝ)) h1 h2 h3
  -- Partial derivative w.r.t. v at (0, 1/2)
  have hdv : HasDerivAt (fun v => boundaryTwist s (0, v))
      (WithLp.toLp 2 ![0, -((s : ℝ) / 2), 2, 0]) (1 / 2) := by
    have hρ := hasDerivAt_twistDamp_half
    have hvρ : HasDerivAt (fun v => v * twistDamp v) (-(1 / 2 : ℝ)) (1 / 2) := by
      have h := (hasDerivAt_id (1 / 2 : ℝ)).fun_mul hρ
      simp only [id_eq] at h
      convert h using 1
      rw [twistDamp_half]
      ring
    have h1 : HasDerivAt
        (fun v => v * twistDamp v * Real.sin ((s : ℝ) * twistAngle 0 / 2))
        (-((s : ℝ) / 2)) (1 / 2) := by
      have h := hvρ.mul_const (Real.sin ((s : ℝ) * twistAngle 0 / 2))
      convert h using 1
      rw [twistAngle_zero, hsin_half]
      ring
    have h2 : HasDerivAt
        (fun v => v * (twistDamp v * Real.cos ((s : ℝ) * twistAngle 0) + (1 - twistDamp v)))
        2 (1 / 2) := by
      have hinner : HasDerivAt
          (fun v => twistDamp v * Real.cos ((s : ℝ) * twistAngle 0) + (1 - twistDamp v))
          4 (1 / 2) := by
        have ha := hρ.mul_const (Real.cos ((s : ℝ) * twistAngle 0))
        have hb := (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub hρ
        have hab := ha.fun_add hb
        convert hab using 1
        rw [twistAngle_zero, hcos_pi]
        ring
      have h := (hasDerivAt_id (1 / 2 : ℝ)).fun_mul hinner
      simp only [id_eq] at h
      convert h using 1
      rw [twistDamp_half, twistAngle_zero, hcos_pi]
      ring
    have h3 : HasDerivAt
        (fun v => v * twistDamp v * Real.sin ((s : ℝ) * twistAngle 0)) 0 (1 / 2) := by
      have h := hvρ.mul_const (Real.sin ((s : ℝ) * twistAngle 0))
      convert h using 1
      rw [twistAngle_zero, hsin_pi]
      ring
    exact hasDerivAt_toLp4 (hasDerivAt_const (1 / 2 : ℝ) 0) h1 h2 h3
  have hdP1 : HasDerivAt (fun a => planeAParam (a, (s : ℝ) / 4))
      (WithLp.toLp 2 ![1, 0, 0, 0]) 0 :=
    hasDerivAt_toLp4 (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) _)
      (hasDerivAt_const (0 : ℝ) 0) (hasDerivAt_const (0 : ℝ) 0)
  have hdP2 : HasDerivAt (fun b => planeAParam (0, b))
      (WithLp.toLp 2 ![0, 1, 0, 0]) ((s : ℝ) / 4) :=
    hasDerivAt_toLp4 (hasDerivAt_const ((s : ℝ) / 4) 0) (hasDerivAt_id ((s : ℝ) / 4))
      (hasDerivAt_const ((s : ℝ) / 4) 0) (hasDerivAt_const ((s : ℝ) / 4) 0)
  have hdu' : deriv (fun u => boundaryTwist s (u, 2⁻¹)) 0 =
      WithLp.toLp 2 ![1, 0, 0, -((s : ℝ) * Real.pi / 2)] := by
    simpa [one_div] using hdu.deriv
  have hdv' : deriv (fun v => boundaryTwist s (0, v)) 2⁻¹ =
      WithLp.toLp 2 ![0, -((s : ℝ) / 2), 2, 0] := by
    simpa [one_div] using hdv.deriv
  have hM : sheetIntersectionMatrix (boundaryTwist s) planeAParam (0, 1 / 2) (0, (s : ℝ) / 4) =
      Matrix.of ![![1, 0, 1, 0], ![0, -((s : ℝ) / 2), 0, 1], ![0, 2, 0, 0],
        ![-((s : ℝ) * Real.pi / 2), 0, 0, 0]] := by
    ext i j
    fin_cases j <;> fin_cases i <;>
      simp [sheetIntersectionMatrix, hdu', hdv', hdP1.deriv, hdP2.deriv]
  have hdet :
      Matrix.det (sheetIntersectionMatrix (boundaryTwist s) planeAParam (0, 1 / 2) (0, (s : ℝ) / 4)) =
        (s : ℝ) * Real.pi := by
    rw [hM, det_fin4_of]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have hs_ne : (s : ℝ) ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num
  exact mul_ne_zero hs_ne Real.pi_ne_zero

/-- **Full-Turn Normal Framing Twist Along the Boundary `v = 0` (BKKPR §15.2.2)**:
Along the boundary `v = 0`, the inward tangent vector `∂(boundaryTwist s)/∂v (u, 0)` equals
`(0, sin(s θ(u)/2), cos(s θ(u)), sin(s θ(u)))`, whose normal projection onto `PlaneAᗮ = (x₂, x₃)`
is the unit-circle path `u ↦ (cos(s θ(u)), sin(s θ(u)))` with smooth angle lift
`α(u) = s * twistAngle u` winding by `s` full turns (`(α(1) - α(-1)) / (2π) = s`). -/
theorem boundaryTwist_winding_one (s : ℤ) :
    (∀ u : ℝ, HasDerivAt (fun v => boundaryTwist s (u, v))
      (WithLp.toLp 2 ![
        0,
        Real.sin ((s : ℝ) * twistAngle u / 2),
        Real.cos ((s : ℝ) * twistAngle u),
        Real.sin ((s : ℝ) * twistAngle u)]) 0) ∧
    (∀ u : ℝ, Real.cos ((s : ℝ) * twistAngle u) ^ 2 + Real.sin ((s : ℝ) * twistAngle u) ^ 2 = 1) ∧
    ((s : ℝ) * twistAngle (-1) = 0) ∧
    ((s : ℝ) * twistAngle 1 = (s : ℝ) * (2 * Real.pi)) ∧
    (((s : ℝ) * twistAngle 1 - (s : ℝ) * twistAngle (-1)) / (2 * Real.pi) = (s : ℝ)) := by
  refine ⟨fun u => ?_, fun u => Real.cos_sq_add_sin_sq _, ?_, ?_, ?_⟩
  · have hρ_diff : DifferentiableAt ℝ twistDamp 0 :=
      (twistDamp_contDiff.differentiable (by simp)).differentiableAt
    have hvρ : HasDerivAt (fun v => v * twistDamp v) 1 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).fun_mul hρ_diff.hasDerivAt
      simp only [id_eq] at h
      convert h using 1
      rw [twistDamp_zero]
      ring
    have h1 : HasDerivAt
        (fun v => v * twistDamp v * Real.sin ((s : ℝ) * twistAngle u / 2))
        (Real.sin ((s : ℝ) * twistAngle u / 2)) 0 := by
      simpa using hvρ.mul_const (Real.sin ((s : ℝ) * twistAngle u / 2))
    have h2 : HasDerivAt
        (fun v => v * (twistDamp v * Real.cos ((s : ℝ) * twistAngle u) + (1 - twistDamp v)))
        (Real.cos ((s : ℝ) * twistAngle u)) 0 := by
      have hinner_diff : DifferentiableAt ℝ
          (fun v => twistDamp v * Real.cos ((s : ℝ) * twistAngle u) + (1 - twistDamp v)) 0 :=
        (hρ_diff.mul_const _).add ((differentiableAt_const (1 : ℝ)).sub hρ_diff)
      have h := (hasDerivAt_id (0 : ℝ)).fun_mul hinner_diff.hasDerivAt
      simp only [id_eq] at h
      convert h using 1
      rw [twistDamp_zero]
      ring
    have h3 : HasDerivAt
        (fun v => v * twistDamp v * Real.sin ((s : ℝ) * twistAngle u))
        (Real.sin ((s : ℝ) * twistAngle u)) 0 := by
      simpa using hvρ.mul_const (Real.sin ((s : ℝ) * twistAngle u))
    exact hasDerivAt_toLp4 (hasDerivAt_const (0 : ℝ) u) h1 h2 h3
  · rw [twistAngle_of_le_neg_one le_rfl, mul_zero]
  · rw [twistAngle_of_one_le le_rfl]
  · rw [twistAngle_of_one_le le_rfl, twistAngle_of_le_neg_one le_rfl, mul_zero, sub_zero]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]

end BoundaryTwisting

/-! ## Part 4 — Explicit Model Pushing Down in `ℝ⁴` (BKKPR §15.2.4, Fig. 15.6) -/

section ModelPushingDown

/-- Half-plane `HalfB = {x ∈ ℝ⁴ | x₁ = 0 ∧ 0 ≤ x₂ ∧ x₃ = 0}` with boundary
`∂HalfB = {x₁ = x₂ = x₃ = 0} ⊆ PlaneA`. -/
def HalfB : Set (Euc 4) :=
  {x | x 1 = 0 ∧ 0 ≤ x 2 ∧ x 3 = 0}

/-- Boundary line `∂HalfB = {x ∈ ℝ⁴ | x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0} ⊆ PlaneA`. -/
def HalfB_boundary : Set (Euc 4) :=
  {x | x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0}

theorem halfB_boundary_subset_planeA : HalfB_boundary ⊆ PlaneA :=
  fun _ hx => ⟨hx.2.1, hx.2.2⟩

/-- Third sheet `SheetC = {x ∈ ℝ⁴ | x₀ = 0 ∧ x₂ = 1}`, initially intersecting `HalfB` in the
single point `(0, 0, 1, 0)` and disjoint from `PlaneA`. -/
def SheetC : Set (Euc 4) :=
  {x | x 0 = 0 ∧ x 2 = 1}

theorem sheetC_inter_halfB : SheetC ∩ HalfB = {WithLp.toLp 2 ![0, 0, 1, 0]} := by
  ext x
  simp only [mem_inter_iff, SheetC, HalfB, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h2⟩, ⟨h1, _, h3⟩⟩
    exact euc4_ext h0 h1 h2 h3
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, by norm_num, rfl⟩⟩

theorem sheetC_disjoint_planeA : Disjoint SheetC PlaneA := by
  rw [Set.disjoint_left]
  intro x hxC hxA
  linarith [hxC.2, hxA.1]

/-- Smooth scalar pushing-down amplitude
`A(x) = 2 * smoothTransition(1 - (x₀² + x₁²)) * smoothTransition(2 - 2 x₃²)`,
equal to `2` at `x₀ = x₁ = x₃ = 0`, vanishing for `x₀² + x₁² ≥ 1` or `|x₃| ≥ 1`, and constant
in `x₃` on `[-1/2, 1/2]`. -/
noncomputable def pushDownAmp (x : Euc 4) : ℝ :=
  2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) *
    Real.smoothTransition (2 - 2 * x 3 ^ 2)

private lemma pushDownAmp_nonneg (x : Euc 4) : 0 ≤ pushDownAmp x := by
  unfold pushDownAmp
  have h1 := Real.smoothTransition.nonneg (1 - (x 0 ^ 2 + x 1 ^ 2))
  have h2 := Real.smoothTransition.nonneg (2 - 2 * x 3 ^ 2)
  positivity

private lemma pushDownAmp_le_two (x : Euc 4) : pushDownAmp x ≤ 2 := by
  unfold pushDownAmp
  have h1 := Real.smoothTransition.le_one (1 - (x 0 ^ 2 + x 1 ^ 2))
  have h2 := Real.smoothTransition.le_one (2 - 2 * x 3 ^ 2)
  have h1' := Real.smoothTransition.nonneg (1 - (x 0 ^ 2 + x 1 ^ 2))
  have h2' := Real.smoothTransition.nonneg (2 - 2 * x 3 ^ 2)
  nlinarith

private lemma pushDownAmp_continuous : Continuous pushDownAmp := by
  unfold pushDownAmp
  have h0 := continuous_euc4_coord 0
  have h1 := continuous_euc4_coord 1
  have h3 := continuous_euc4_coord 3
  have ht1 : Continuous (fun x : Euc 4 => Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2))) :=
    Real.smoothTransition.continuous.comp
      ((continuous_const (y := (1 : ℝ))).sub ((h0.pow 2).add (h1.pow 2)))
  have ht3 : Continuous (fun x : Euc 4 => Real.smoothTransition (2 - 2 * x 3 ^ 2)) :=
    Real.smoothTransition.continuous.comp
      ((continuous_const (y := (2 : ℝ))).sub ((continuous_const (y := (2 : ℝ))).mul (h3.pow 2)))
  exact (continuous_const.mul ht1).mul ht3

/-- `(1/5)`-Lipschitz trapezoid cutoff in the `x₂`-direction: equal to `1` on `[-2, 2]` and `0`
outside `(-7, 7)`. -/
noncomputable def pushDownCutoff2 (y : ℝ) : ℝ :=
  max 0 (min 1 ((7 - |y|) / 5))

private lemma pushDownCutoff2_nonneg (y : ℝ) : 0 ≤ pushDownCutoff2 y :=
  le_max_left _ _

private lemma pushDownCutoff2_le_one (y : ℝ) : pushDownCutoff2 y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma pushDownCutoff2_eq_one_of_abs_le_two {y : ℝ} (hy : |y| ≤ 2) :
    pushDownCutoff2 y = 1 := by
  unfold pushDownCutoff2
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma pushDownCutoff2_eq_zero_of_seven_le_abs {y : ℝ} (hy : 7 ≤ |y|) :
    pushDownCutoff2 y = 0 := by
  unfold pushDownCutoff2
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right ha, min_eq_right hb]

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rw [max_comm c a, max_comm c b]
  exact abs_max_sub_max_le_abs a b c

private lemma pushDownCutoff2_lipschitz (y₁ y₂ : ℝ) :
    |pushDownCutoff2 y₁ - pushDownCutoff2 y₂| ≤ (1 / 5 : ℝ) * |y₁ - y₂| := by
  unfold pushDownCutoff2
  have hmax : |max (0 : ℝ) (min 1 ((7 - |y₁|) / 5)) - max 0 (min 1 ((7 - |y₂|) / 5))| ≤
      |min (1 : ℝ) ((7 - |y₁|) / 5) - min 1 ((7 - |y₂|) / 5)| :=
    abs_max_sub_max_le (0 : ℝ) _ _
  have hmin : |min (1 : ℝ) ((7 - |y₁|) / 5) - min 1 ((7 - |y₂|) / 5)| ≤
      |(7 - |y₁|) / 5 - (7 - |y₂|) / 5| :=
    abs_min_sub_min_le (1 : ℝ) _ _
  have hlin : |(7 - |y₁|) / 5 - (7 - |y₂|) / 5| = (1 / 5 : ℝ) * |(|y₂|) - (|y₁|)| := by
    have heq : (7 - |y₁|) / 5 - (7 - |y₂|) / 5 = (1 / 5 : ℝ) * (|y₂| - |y₁|) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
  have habs : |(|y₂|) - (|y₁|)| ≤ |y₁ - y₂| := by
    rw [abs_sub_comm y₁ y₂]
    exact abs_abs_sub_abs_le_abs_sub y₂ y₁
  linarith

private lemma pushDownCutoff2_continuous : Continuous pushDownCutoff2 :=
  continuous_const.max
    (continuous_const.min ((continuous_const.sub continuous_abs).div_const 5))

/-- Clamping parameter `t ↦ max 0 (min 1 t)` to `[0, 1]`. -/
def pushDownClamp (t : ℝ) : ℝ :=
  max 0 (min 1 t)

private lemma pushDownClamp_mem_Icc (t : ℝ) : pushDownClamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma pushDownClamp_zero : pushDownClamp 0 = 0 := by
  simp [pushDownClamp]

private lemma pushDownClamp_one : pushDownClamp 1 = 1 := by
  simp [pushDownClamp]

private lemma pushDownClamp_continuous : Continuous pushDownClamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- 1D fiber shift `y ↦ y - c * pushDownCutoff2 y`. For every `c ∈ [0, 2]`, this is a
`(3/5)`-bi-Lipschitz homeomorphism of `ℝ` equal to `id` outside `(-7, 7)`. -/
noncomputable def pushDownFiber (c y : ℝ) : ℝ :=
  y - c * pushDownCutoff2 y

private lemma pushDownFiber_biLip {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (y₁ y₂ : ℝ) :
    (3 / 5 : ℝ) * |y₁ - y₂| ≤ |pushDownFiber c y₁ - pushDownFiber c y₂| := by
  have hlip := pushDownCutoff2_lipschitz y₁ y₂
  have h1 : |c * (pushDownCutoff2 y₁ - pushDownCutoff2 y₂)| ≤ (2 / 5 : ℝ) * |y₁ - y₂| := by
    rw [abs_mul, abs_of_nonneg hc0]
    have : 0 ≤ |pushDownCutoff2 y₁ - pushDownCutoff2 y₂| := abs_nonneg _
    nlinarith
  have htri : |y₁ - y₂| - |c * (pushDownCutoff2 y₁ - pushDownCutoff2 y₂)| ≤
      |(y₁ - y₂) - c * (pushDownCutoff2 y₁ - pushDownCutoff2 y₂)| :=
    abs_sub_abs_le_abs_sub _ _
  have heq : pushDownFiber c y₁ - pushDownFiber c y₂ =
      (y₁ - y₂) - c * (pushDownCutoff2 y₁ - pushDownCutoff2 y₂) := by
    unfold pushDownFiber
    ring
  rw [heq]
  linarith

private lemma pushDownFiber_injective {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    Function.Injective (pushDownFiber c) := by
  intro y₁ y₂ h
  have hlip := pushDownFiber_biLip hc0 hc2 y₁ y₂
  rw [h, sub_self, abs_zero] at hlip
  have habs : |y₁ - y₂| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

private lemma pushDownFiber_surjective (c : ℝ) :
    Function.Surjective (pushDownFiber c) := by
  intro z
  let M : ℝ := max 7 |z|
  have hM7 : 7 ≤ M := le_max_left _ _
  have hMz : |z| ≤ M := le_max_right _ _
  have hM_nonneg : 0 ≤ M := by linarith
  have hneg : pushDownFiber c (-M) = -M := by
    unfold pushDownFiber
    rw [pushDownCutoff2_eq_zero_of_seven_le_abs (by rw [abs_neg, abs_of_nonneg hM_nonneg]; exact hM7)]
    ring
  have hpos : pushDownFiber c M = M := by
    unfold pushDownFiber
    rw [pushDownCutoff2_eq_zero_of_seven_le_abs (by rw [abs_of_nonneg hM_nonneg]; exact hM7)]
    ring
  have hcont : ContinuousOn (pushDownFiber c) (Icc (-M) M) :=
    (continuous_id.sub (continuous_const.mul pushDownCutoff2_continuous)).continuousOn
  have hz_mem : z ∈ Icc (pushDownFiber c (-M)) (pushDownFiber c M) := by
    rw [hneg, hpos]
    exact abs_le.mp hMz
  rcases intermediate_value_Icc (by linarith : -M ≤ M) hcont hz_mem with ⟨y, _, hy⟩
  exact ⟨y, hy⟩

private lemma pushDownFiber_bijective {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    Function.Bijective (pushDownFiber c) :=
  ⟨pushDownFiber_injective hc0 hc2, pushDownFiber_surjective c⟩

/-- Explicit inverse of the 1D fiber map `pushDownFiber c` (clamping `c` to `[0, 2]`). -/
private noncomputable def pushDownFiberInv (c z : ℝ) : ℝ :=
  let c' := max 0 (min 2 c)
  (Equiv.ofBijective (pushDownFiber c')
    (pushDownFiber_bijective (le_max_left 0 _) (max_le (by norm_num) (min_le_left 2 c)))).symm z

private lemma pushDownFiber_inv_right {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (z : ℝ) :
    pushDownFiber c (pushDownFiberInv c z) = z := by
  have hc' : max 0 (min 2 c) = c := by rw [min_eq_right hc2, max_eq_right hc0]
  unfold pushDownFiberInv
  simp only [hc']
  exact (Equiv.ofBijective (pushDownFiber c) (pushDownFiber_bijective hc0 hc2)).apply_symm_apply z

private lemma pushDownFiber_inv_left {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (y : ℝ) :
    pushDownFiberInv c (pushDownFiber c y) = y := by
  have hc' : max 0 (min 2 c) = c := by rw [min_eq_right hc2, max_eq_right hc0]
  unfold pushDownFiberInv
  simp only [hc']
  exact (Equiv.ofBijective (pushDownFiber c) (pushDownFiber_bijective hc0 hc2)).symm_apply_apply y

private lemma pushDownFiberInv_continuous :
    Continuous (fun p : ℝ × ℝ => pushDownFiberInv p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨c₁, z₁⟩ ε hε
  refine ⟨(3 / 10 : ℝ) * ε, by positivity, ?_⟩
  rintro ⟨c₂, z₂⟩ hdist
  have hdc : |c₁ - c₂| < (3 / 10 : ℝ) * ε := by
    have h := (max_lt_iff.mp (show max (dist c₂ c₁) (dist z₂ z₁) < (3 / 10 : ℝ) * ε from hdist)).1
    rwa [Real.dist_eq, abs_sub_comm] at h
  have hdz : |z₁ - z₂| < (3 / 10 : ℝ) * ε := by
    have h := (max_lt_iff.mp (show max (dist c₂ c₁) (dist z₂ z₁) < (3 / 10 : ℝ) * ε from hdist)).2
    rwa [Real.dist_eq, abs_sub_comm] at h
  let c₁' := max (0 : ℝ) (min 2 c₁)
  let c₂' := max (0 : ℝ) (min 2 c₂)
  have hc₁0 : 0 ≤ c₁' := le_max_left _ _
  have hc₁2 : c₁' ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  have hc₂0 : 0 ≤ c₂' := le_max_left _ _
  have hc₂2 : c₂' ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  have hclamp_lip : |c₁' - c₂'| ≤ |c₁ - c₂| :=
    (abs_max_sub_max_le (0 : ℝ) _ _).trans (abs_min_sub_min_le (2 : ℝ) c₁ c₂)
  let y₁ := pushDownFiberInv c₁ z₁
  let y₂ := pushDownFiberInv c₂ z₂
  have hy₁ : pushDownFiber c₁' y₁ = z₁ := by
    have : pushDownFiberInv c₁ z₁ = pushDownFiberInv c₁' z₁ := by
      unfold pushDownFiberInv
      simp only [c₁', min_eq_right hc₁2, max_eq_right hc₁0]
    rw [show y₁ = pushDownFiberInv c₁' z₁ from this]
    exact pushDownFiber_inv_right hc₁0 hc₁2 z₁
  have hy₂ : pushDownFiber c₂' y₂ = z₂ := by
    have : pushDownFiberInv c₂ z₂ = pushDownFiberInv c₂' z₂ := by
      unfold pushDownFiberInv
      simp only [c₂', min_eq_right hc₂2, max_eq_right hc₂0]
    rw [show y₂ = pushDownFiberInv c₂' z₂ from this]
    exact pushDownFiber_inv_right hc₂0 hc₂2 z₂
  have hlip := pushDownFiber_biLip hc₁0 hc₁2 y₁ y₂
  have hdiff : pushDownFiber c₁' y₁ - pushDownFiber c₁' y₂ =
      (z₁ - z₂) + (c₁' - c₂') * pushDownCutoff2 y₂ := by
    rw [hy₁, ← hy₂]
    unfold pushDownFiber
    ring
  have hbound : |pushDownFiber c₁' y₁ - pushDownFiber c₁' y₂| ≤ |z₁ - z₂| + |c₁' - c₂'| := by
    rw [hdiff]
    calc |(z₁ - z₂) + (c₁' - c₂') * pushDownCutoff2 y₂|
        ≤ |z₁ - z₂| + |(c₁' - c₂') * pushDownCutoff2 y₂| := abs_add_le _ _
      _ = |z₁ - z₂| + |c₁' - c₂'| * |pushDownCutoff2 y₂| := by rw [abs_mul]
      _ ≤ |z₁ - z₂| + |c₁' - c₂'| * 1 := by
          gcongr
          rw [abs_of_nonneg (pushDownCutoff2_nonneg _)]
          exact pushDownCutoff2_le_one _
      _ = |z₁ - z₂| + |c₁' - c₂'| := by rw [mul_one]
  rw [Real.dist_eq, abs_sub_comm]
  change |y₁ - y₂| < ε
  linarith

private lemma pushDownAmp_in_bounds (t : ℝ) (x : Euc 4) :
    0 ≤ pushDownClamp t * pushDownAmp x ∧ pushDownClamp t * pushDownAmp x ≤ 2 := by
  have ⟨ht0, ht1⟩ := pushDownClamp_mem_Icc t
  have ha0 := pushDownAmp_nonneg x
  have ha2 := pushDownAmp_le_two x
  exact ⟨mul_nonneg ht0 ha0, by nlinarith⟩

/-- **Explicit Compactly Supported Ambient Isotopy Pushing Down in `ℝ⁴` (BKKPR §15.2.4)**:
For each `t : ℝ`, `pushDownHomeo t : Euc 4 ≃ₜ Euc 4` shifts the `x₂`-coordinate downward inside
`Metric.closedBall 0 8` while fixing `x₀, x₁, x₃` and fixing all points outside
`Metric.closedBall 0 8`. -/
noncomputable def pushDownHomeo (t : ℝ) : Euc 4 ≃ₜ Euc 4 where
  toFun x :=
    WithLp.toLp 2 ![x 0, x 1, pushDownFiber (pushDownClamp t * pushDownAmp x) (x 2), x 3]
  invFun y :=
    WithLp.toLp 2 ![y 0, y 1, pushDownFiberInv (pushDownClamp t * pushDownAmp y) (y 2), y 3]
  left_inv x := by
    have hamp : pushDownAmp
        (WithLp.toLp 2 ![x 0, x 1, pushDownFiber (pushDownClamp t * pushDownAmp x) (x 2), x 3]) =
        pushDownAmp x := rfl
    have ⟨hc0, hc2⟩ := pushDownAmp_in_bounds t x
    apply euc4_ext
    · rfl
    · rfl
    · change pushDownFiberInv (pushDownClamp t * pushDownAmp
        (WithLp.toLp 2 ![x 0, x 1, pushDownFiber (pushDownClamp t * pushDownAmp x) (x 2), x 3]))
        (pushDownFiber (pushDownClamp t * pushDownAmp x) (x 2)) = x 2
      rw [hamp]
      exact pushDownFiber_inv_left hc0 hc2 (x 2)
    · rfl
  right_inv y := by
    have hamp : pushDownAmp
        (WithLp.toLp 2 ![y 0, y 1, pushDownFiberInv (pushDownClamp t * pushDownAmp y) (y 2), y 3]) =
        pushDownAmp y := rfl
    have ⟨hc0, hc2⟩ := pushDownAmp_in_bounds t y
    apply euc4_ext
    · rfl
    · rfl
    · change pushDownFiber (pushDownClamp t * pushDownAmp
        (WithLp.toLp 2 ![y 0, y 1, pushDownFiberInv (pushDownClamp t * pushDownAmp y) (y 2), y 3]))
        (pushDownFiberInv (pushDownClamp t * pushDownAmp y) (y 2)) = y 2
      rw [hamp]
      exact pushDownFiber_inv_right hc0 hc2 (y 2)
    · rfl
  continuous_toFun := by
    exact continuous_toLp4
      (continuous_euc4_coord 0)
      (continuous_euc4_coord 1)
      ((continuous_euc4_coord 2).sub
        ((continuous_const.mul pushDownAmp_continuous).mul
          (pushDownCutoff2_continuous.comp (continuous_euc4_coord 2))))
      (continuous_euc4_coord 3)
  continuous_invFun := by
    exact continuous_toLp4
      (continuous_euc4_coord 0)
      (continuous_euc4_coord 1)
      (pushDownFiberInv_continuous.comp
        ((continuous_const.mul pushDownAmp_continuous).prodMk (continuous_euc4_coord 2)))
      (continuous_euc4_coord 3)

theorem pushDownHomeo_zero : pushDownHomeo 0 = Homeomorph.refl (Euc 4) := by
  ext x i
  fin_cases i <;> simp [pushDownHomeo, pushDownClamp_zero, pushDownFiber]

theorem continuous_pushDownHomeo :
    Continuous (fun p : ℝ × Euc 4 => pushDownHomeo p.1 p.2) := by
  have hx : ∀ i : Fin 4, Continuous (fun p : ℝ × Euc 4 => p.2 i) := fun i =>
    (continuous_euc4_coord i).comp continuous_snd
  have ht : Continuous (fun p : ℝ × Euc 4 => pushDownClamp p.1) :=
    pushDownClamp_continuous.comp continuous_fst
  have ha : Continuous (fun p : ℝ × Euc 4 => pushDownAmp p.2) :=
    pushDownAmp_continuous.comp continuous_snd
  exact continuous_toLp4 (hx 0) (hx 1)
    ((hx 2).sub ((ht.mul ha).mul (pushDownCutoff2_continuous.comp (hx 2)))) (hx 3)

theorem continuous_pushDownHomeo_symm :
    Continuous (fun p : ℝ × Euc 4 => (pushDownHomeo p.1).symm p.2) := by
  have hx : ∀ i : Fin 4, Continuous (fun p : ℝ × Euc 4 => p.2 i) := fun i =>
    (continuous_euc4_coord i).comp continuous_snd
  have ht : Continuous (fun p : ℝ × Euc 4 => pushDownClamp p.1) :=
    pushDownClamp_continuous.comp continuous_fst
  have ha : Continuous (fun p : ℝ × Euc 4 => pushDownAmp p.2) :=
    pushDownAmp_continuous.comp continuous_snd
  exact continuous_toLp4 (hx 0) (hx 1)
    (pushDownFiberInv_continuous.comp ((ht.mul ha).prodMk (hx 2))) (hx 3)

/-- Compact support of `pushDownHomeo`: it equals the identity outside `Metric.closedBall 0 8`
for all `t : ℝ`. -/
theorem pushDownHomeo_eq_self_outside (t : ℝ) {x : Euc 4}
    (hx : x ∉ Metric.closedBall (0 : Euc 4) 8) :
    pushDownHomeo t x = x := by
  have hgt : (8 : ℝ) < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hsq : (64 : ℝ) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← norm_sq_euc4]
    nlinarith [norm_nonneg x]
  have hzero : pushDownClamp t * pushDownAmp x * pushDownCutoff2 (x 2) = 0 := by
    by_cases h01 : 1 ≤ x 0 ^ 2 + x 1 ^ 2
    · have hst : Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [pushDownAmp, hst]
    · by_cases h3 : 1 ≤ x 3 ^ 2
      · have hst : Real.smoothTransition (2 - 2 * x 3 ^ 2) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        simp [pushDownAmp, hst]
      · push Not at h01 h3
        have hx2sq : (62 : ℝ) < x 2 ^ 2 := by linarith
        have hx2abs : 7 ≤ |x 2| := by
          nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
        rw [pushDownCutoff2_eq_zero_of_seven_le_abs hx2abs, mul_zero]
  apply euc4_ext
  · rfl
  · rfl
  · change x 2 - pushDownClamp t * pushDownAmp x * pushDownCutoff2 (x 2) = x 2
    rw [hzero, sub_zero]
  · rfl

/-- Exact formula for `pushDownHomeo 1` on `SheetC` (where `x₀ = 0` and `x₂ = 1`, so
`pushDownCutoff2 1 = 1`). -/
lemma pushDownHomeo_one_on_sheetC {x : Euc 4} (hx : x ∈ SheetC) :
    pushDownHomeo 1 x = WithLp.toLp 2 ![0, x 1, 1 - pushDownAmp x, x 3] := by
  apply euc4_ext
  · exact hx.1
  · rfl
  · change x 2 - pushDownClamp 1 * pushDownAmp x * pushDownCutoff2 (x 2) = 1 - pushDownAmp x
    rw [hx.2, pushDownClamp_one, one_mul,
      pushDownCutoff2_eq_one_of_abs_le_two (by norm_num), mul_one]
  · rfl

/-- The pushed-down sheet `SheetC' = pushDownHomeo 1 '' SheetC`. -/
noncomputable def SheetC' : Set (Euc 4) :=
  pushDownHomeo 1 '' SheetC

/-- The radial coordinate `r₀ = √(1/2)` of the two new intersection points between `SheetC'` and
`PlaneA`. -/
noncomputable def pushDownRoot : ℝ :=
  Real.sqrt (1 / 2)

lemma pushDownRoot_pos : 0 < pushDownRoot :=
  Real.sqrt_pos.mpr (by norm_num)

lemma pushDownRoot_sq : pushDownRoot ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

/-- Positive-sign intersection point `(0, +√(1/2), 0, 0) ∈ SheetC' ∩ PlaneA`. -/
noncomputable def pushDownPosPt : Euc 4 :=
  WithLp.toLp 2 ![0, pushDownRoot, 0, 0]

/-- Negative-sign intersection point `(0, -√(1/2), 0, 0) ∈ SheetC' ∩ PlaneA`. -/
noncomputable def pushDownNegPt : Euc 4 :=
  WithLp.toLp 2 ![0, -pushDownRoot, 0, 0]

lemma pushDownPosPt_ne_negPt : pushDownPosPt ≠ pushDownNegPt := by
  intro h
  have h1 := congrArg (fun x : Euc 4 => x 1) h
  change pushDownRoot = -pushDownRoot at h1
  linarith [pushDownRoot_pos]

/-- **Pushing Down Eliminates the Intersection with `HalfB`**: `SheetC' ∩ HalfB = ∅`. -/
theorem sheetC'_inter_halfB_empty : SheetC' ∩ HalfB = ∅ := by
  ext y
  simp only [mem_inter_iff, SheetC', mem_image, HalfB, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨⟨x, hxC, rfl⟩, hy1, hy2, hy3⟩
  rw [pushDownHomeo_one_on_sheetC hxC] at hy1 hy2 hy3
  change x 1 = 0 at hy1
  change 0 ≤ 1 - pushDownAmp x at hy2
  change x 3 = 0 at hy3
  have hamp : pushDownAmp x = 2 := by
    unfold pushDownAmp
    rw [hxC.1, hy1, hy3]
    have h1 : (1 : ℝ) - (0 ^ 2 + 0 ^ 2) = 1 := by norm_num
    have h2 : (2 : ℝ) - 2 * 0 ^ 2 = 2 := by norm_num
    rw [h1, h2, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.one_of_one_le (by norm_num)]
    ring
  linarith

/-- **Pushing Down Creates Exactly Two Intersection Points with `PlaneA`**:
`SheetC' ∩ PlaneA = {(0, +√(1/2), 0, 0), (0, -√(1/2), 0, 0)}`. -/
theorem sheetC'_inter_planeA :
    SheetC' ∩ PlaneA = {pushDownPosPt, pushDownNegPt} := by
  ext y
  constructor
  · rintro ⟨⟨x, hxC, rfl⟩, hy2, hy3⟩
    rw [pushDownHomeo_one_on_sheetC hxC] at hy2 hy3 ⊢
    change 1 - pushDownAmp x = 0 at hy2
    change x 3 = 0 at hy3
    have hamp : pushDownAmp x = 2 * Real.smoothTransition (1 - x 1 ^ 2) := by
      unfold pushDownAmp
      rw [hxC.1, hy3]
      have h0 : (0 : ℝ) ^ 2 + x 1 ^ 2 = x 1 ^ 2 := by ring
      have h3 : (2 : ℝ) - 2 * 0 ^ 2 = 2 := by norm_num
      rw [h0, h3, Real.smoothTransition.one_of_one_le (x := (2 : ℝ)) (by norm_num), mul_one]
    have hst : Real.smoothTransition (1 - x 1 ^ 2) = 1 / 2 := by linarith
    have hx1sq : x 1 ^ 2 = 1 / 2 := by
      have h := smoothTransition_eq_half_iff.mp hst
      linarith
    have hx1_cases : x 1 = pushDownRoot ∨ x 1 = -pushDownRoot :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (hx1sq.trans pushDownRoot_sq.symm)
    rw [hy2, hy3]
    rcases hx1_cases with hpos | hneg
    · left; rw [hpos]; rfl
    · right; rw [hneg]; rfl
  · rintro (rfl | rfl)
    · refine ⟨⟨WithLp.toLp 2 ![0, pushDownRoot, 1, 0], ⟨rfl, rfl⟩, ?_⟩, ⟨rfl, rfl⟩⟩
      rw [pushDownHomeo_one_on_sheetC ⟨rfl, rfl⟩]
      apply euc4_ext
      · rfl
      · rfl
      · change 1 - 2 * Real.smoothTransition (1 - (0 ^ 2 + pushDownRoot ^ 2)) *
          Real.smoothTransition (2 - 2 * 0 ^ 2) = 0
        rw [pushDownRoot_sq]
        have h1 : (1 : ℝ) - (0 ^ 2 + 1 / 2) = 1 / 2 := by norm_num
        have h2 : (2 : ℝ) - 2 * 0 ^ 2 = 2 := by norm_num
        rw [h1, h2, smoothTransition_half, Real.smoothTransition.one_of_one_le (by norm_num)]
        norm_num
      · rfl
    · refine ⟨⟨WithLp.toLp 2 ![0, -pushDownRoot, 1, 0], ⟨rfl, rfl⟩, ?_⟩, ⟨rfl, rfl⟩⟩
      rw [pushDownHomeo_one_on_sheetC ⟨rfl, rfl⟩]
      apply euc4_ext
      · rfl
      · rfl
      · change 1 - 2 * Real.smoothTransition (1 - (0 ^ 2 + (-pushDownRoot) ^ 2)) *
          Real.smoothTransition (2 - 2 * 0 ^ 2) = 0
        rw [neg_sq, pushDownRoot_sq]
        have h1 : (1 : ℝ) - (0 ^ 2 + 1 / 2) = 1 / 2 := by norm_num
        have h2 : (2 : ℝ) - 2 * 0 ^ 2 = 2 := by norm_num
        rw [h1, h2, smoothTransition_half, Real.smoothTransition.one_of_one_le (by norm_num)]
        norm_num
      · rfl

/-- Smooth parametrization of `SheetC'` induced by `pushDownHomeo 1` on `SheetC`. -/
noncomputable def sheetC'Param (p : ℝ × ℝ) : Euc 4 :=
  pushDownHomeo 1 (WithLp.toLp 2 ![0, p.1, 1, p.2])

lemma range_sheetC'Param : Set.range sheetC'Param = SheetC' := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨WithLp.toLp 2 ![0, p.1, 1, p.2], ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨x, hxC, rfl⟩
    refine ⟨(x 1, x 3), ?_⟩
    show pushDownHomeo 1 (WithLp.toLp 2 ![0, x 1, 1, x 3]) = pushDownHomeo 1 x
    congr 1
    exact euc4_ext hxC.1.symm rfl hxC.2.symm rfl

private lemma det_pushDown_matrix (c : ℝ) :
    Matrix.det (Matrix.of ![![0, 0, 1, 0], ![1, 0, 0, 1], ![c, 0, 0, 0], ![0, 1, 0, 0]] :
      Matrix (Fin 4) (Fin 4) ℝ) = c := by
  rw [det_fin4_of]
  ring

private lemma pushDown_intersectionMatrix_eq (ε : ℝ) (hε : ε ^ 2 = 1) :
    sheetIntersectionMatrix sheetC'Param planeAParam (ε * pushDownRoot, 0) (0, ε * pushDownRoot) =
      Matrix.of ![![0, 0, 1, 0], ![1, 0, 0, 1], ![8 * ε * pushDownRoot, 0, 0, 0], ![0, 1, 0, 0]] := by
  have hsq : (ε * pushDownRoot) ^ 2 = 1 / 2 := by
    rw [mul_pow, hε, one_mul, pushDownRoot_sq]
  have hhalf : 1 - (ε * pushDownRoot) ^ 2 = 1 / 2 := by rw [hsq]; norm_num
  have hdC1 : HasDerivAt (fun s => sheetC'Param (s, 0))
      (WithLp.toLp 2 ![0, 1, 8 * ε * pushDownRoot, 0]) (ε * pushDownRoot) := by
    have hfun : (fun s => sheetC'Param (s, 0)) =
        fun s => WithLp.toLp 2 ![0, s, 1 - 2 * Real.smoothTransition (1 - s ^ 2), 0] := by
      funext s
      unfold sheetC'Param
      rw [pushDownHomeo_one_on_sheetC ⟨rfl, rfl⟩]
      apply euc4_ext
      · rfl
      · rfl
      · change 1 - 2 * Real.smoothTransition (1 - (0 ^ 2 + s ^ 2)) *
          Real.smoothTransition (2 - 2 * 0 ^ 2) = 1 - 2 * Real.smoothTransition (1 - s ^ 2)
        have h0 : (0 : ℝ) ^ 2 + s ^ 2 = s ^ 2 := by ring
        have h3 : (2 : ℝ) - 2 * 0 ^ 2 = 2 := by norm_num
        rw [h0, h3, Real.smoothTransition.one_of_one_le (x := (2 : ℝ)) (by norm_num), mul_one]
      · rfl
    rw [hfun]
    have hinner : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * (ε * pushDownRoot)))
        (ε * pushDownRoot) := by
      have h := (hasDerivAt_const (ε * pushDownRoot) (1 : ℝ)).fun_sub
        (hasDerivAt_pow 2 (ε * pushDownRoot))
      convert h using 1
      ring
    have hst : HasDerivAt Real.smoothTransition 2 (1 - (ε * pushDownRoot) ^ 2) := by
      rw [hhalf]; exact hasDerivAt_smoothTransition_half
    have h2 : HasDerivAt (fun s : ℝ => 1 - 2 * Real.smoothTransition (1 - s ^ 2))
        (8 * ε * pushDownRoot) (ε * pushDownRoot) := by
      have hcomp := (hst.comp (ε * pushDownRoot) hinner).const_mul 2
      have hsub := (hasDerivAt_const (ε * pushDownRoot) (1 : ℝ)).fun_sub hcomp
      simp only [Function.comp_def] at hsub
      convert hsub using 1
      ring
    exact hasDerivAt_toLp4 (hasDerivAt_const _ 0) (hasDerivAt_id _) h2 (hasDerivAt_const _ 0)
  have hdC2 : HasDerivAt (fun s => sheetC'Param (ε * pushDownRoot, s))
      (WithLp.toLp 2 ![0, 0, 0, 1]) 0 := by
    have hev : (fun s => sheetC'Param (ε * pushDownRoot, s)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s => WithLp.toLp 2 ![0, ε * pushDownRoot, 0, s]) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      have hsabs : |s| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      have hs2 : 1 ≤ 2 - 2 * s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
      unfold sheetC'Param
      rw [pushDownHomeo_one_on_sheetC ⟨rfl, rfl⟩]
      apply euc4_ext
      · rfl
      · rfl
      · change 1 - 2 * Real.smoothTransition (1 - (0 ^ 2 + (ε * pushDownRoot) ^ 2)) *
          Real.smoothTransition (2 - 2 * s ^ 2) = 0
        rw [zero_pow (by norm_num), zero_add, hhalf, smoothTransition_half,
          Real.smoothTransition.one_of_one_le hs2]
        norm_num
      · rfl
    exact (hasDerivAt_toLp4 (hasDerivAt_const (0 : ℝ) 0) (hasDerivAt_const (0 : ℝ) _)
      (hasDerivAt_const (0 : ℝ) 0) (hasDerivAt_id (0 : ℝ))).congr_of_eventuallyEq hev
  have hdP1 : HasDerivAt (fun a => planeAParam (a, ε * pushDownRoot))
      (WithLp.toLp 2 ![1, 0, 0, 0]) 0 :=
    hasDerivAt_toLp4 (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) _)
      (hasDerivAt_const (0 : ℝ) 0) (hasDerivAt_const (0 : ℝ) 0)
  have hdP2 : HasDerivAt (fun b => planeAParam (0, b))
      (WithLp.toLp 2 ![0, 1, 0, 0]) (ε * pushDownRoot) :=
    hasDerivAt_toLp4 (hasDerivAt_const (ε * pushDownRoot) 0) (hasDerivAt_id (ε * pushDownRoot))
      (hasDerivAt_const (ε * pushDownRoot) 0) (hasDerivAt_const (ε * pushDownRoot) 0)
  ext i j
  fin_cases j <;> fin_cases i <;>
    simp [sheetIntersectionMatrix, hdC1.deriv, hdC2.deriv, hdP1.deriv, hdP2.deriv]

/-- **Explicit Model Pushing Down in `ℝ⁴` (BKKPR §15.2.4, Fig. 15.6)**:
There exists an explicit compactly supported ambient isotopy `H : ℝ → (Euc 4 ≃ₜ Euc 4)` supported
in `Metric.closedBall 0 8` (`H 0 = refl`, jointly continuous with jointly continuous inverse)
moving `SheetC` (which initially hits `HalfB` once and misses `PlaneA`) to `SheetC' = H 1 '' SheetC`
such that:
1. `SheetC' ∩ HalfB = ∅` (the intersection with `HalfB` is completely eliminated);
2. `SheetC' ∩ PlaneA = {p₊, p₋}` with `p₊ ≠ p₋`;
3. `SheetC'` and `PlaneA` intersect transversely at `p₊` and `p₋` with opposite orientation signs
   (`det = +8 √(1/2) > 0` at `p₊` and `det = -8 √(1/2) < 0` at `p₋`). -/
theorem model_push_down_4d :
    ∃ (H : ℝ → (Euc 4 ≃ₜ Euc 4)),
      H 0 = Homeomorph.refl (Euc 4) ∧
      Continuous (fun p : ℝ × Euc 4 => H p.1 p.2) ∧
      Continuous (fun p : ℝ × Euc 4 => (H p.1).symm p.2) ∧
      (∀ t : ℝ, ∀ x : Euc 4, x ∉ Metric.closedBall (0 : Euc 4) 8 → H t x = x) ∧
      (H 1 '' SheetC) ∩ HalfB = ∅ ∧
      (H 1 '' SheetC) ∩ PlaneA = {pushDownPosPt, pushDownNegPt} ∧
      pushDownPosPt ≠ pushDownNegPt ∧
      0 < Matrix.det
        (sheetIntersectionMatrix sheetC'Param planeAParam (pushDownRoot, 0) (0, pushDownRoot)) ∧
      Matrix.det
        (sheetIntersectionMatrix sheetC'Param planeAParam (-pushDownRoot, 0) (0, -pushDownRoot)) <
        0 := by
  have hdet_pos :
      Matrix.det
        (sheetIntersectionMatrix sheetC'Param planeAParam (pushDownRoot, 0) (0, pushDownRoot)) =
      8 * pushDownRoot := by
    have hM := pushDown_intersectionMatrix_eq 1 (by norm_num)
    simp only [one_mul, mul_one] at hM
    rw [hM, det_pushDown_matrix]
  have hdet_neg :
      Matrix.det
        (sheetIntersectionMatrix sheetC'Param planeAParam (-pushDownRoot, 0) (0, -pushDownRoot)) =
      -(8 * pushDownRoot) := by
    have hM := pushDown_intersectionMatrix_eq (-1) (by norm_num)
    have hmul : 8 * (-1 : ℝ) * pushDownRoot = -(8 * pushDownRoot) := by ring
    simp only [neg_one_mul] at hM
    rw [hmul] at hM
    rw [hM, det_pushDown_matrix]
  exact ⟨pushDownHomeo, pushDownHomeo_zero, continuous_pushDownHomeo,
    continuous_pushDownHomeo_symm, pushDownHomeo_eq_self_outside,
    sheetC'_inter_halfB_empty, sheetC'_inter_planeA, pushDownPosPt_ne_negPt,
    by rw [hdet_pos]; linarith [pushDownRoot_pos],
    by rw [hdet_neg]; linarith [pushDownRoot_pos]⟩

end ModelPushingDown

end Poincare4DModern.DiffTop
