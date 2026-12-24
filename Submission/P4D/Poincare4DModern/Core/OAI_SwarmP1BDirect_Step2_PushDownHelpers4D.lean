import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1Clear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4B-1a: Flat Seam Push-Off Helpers (`OAI_SwarmP1BDirect_Step2_PushDownHelpers4D`)

Analytic and linear-algebraic building blocks for the single-step flat-seam push-off model
(`OAI_SwarmP1BDirect_Step2_PushDownModel4D`):
1. `p1bStep2_deriv_smoothTransition_pos` & `p1bStep2_smoothTransition_deriv_pos_on_Icc`:
   uniform strictly positive lower bound on `deriv Real.smoothTransition` on any `[a, b] ⊂ (0, 1)`.
2. `p1bStep2_smoothBoxBump1D_deriv_le`: explicit bound `|deriv (smoothBoxBump1D a b) t| ≤ 30 / (b - a)`.
3. `p1bStep2_manifoldTransverseSign4D_comp_emb`: chart-invariant factorization through `immersionOrientSign`.
4. `p1bStep2_graph_cylinder_transverseDet`: exact 4×4 transverse determinant of a graph
   `v ↦ (xTil v, Y v, v 0, v 1)` against the cylinder `(θ, t) ↦ (cos θ, sin θ, t, 0)`.
5. `p1bStep2_local_w_graph`: local inverse function theorem along the normal 2D coordinate `w`.
6. `p1bStep2_seamPush_root_analysis`: exact 2-root analysis (`w_pos ∈ (0, r_out)` with `g'(w_pos) < 0`
   and `w_neg ∈ (-r_out, 0)` with `g'(w_neg) > 0`) for the sheared intersection equation `g(t) = 0`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

section PushDownHelpers

/-- Helper: if a linear endomorphism of a finite-dimensional real vector space is bijective,
its determinant is nonzero. -/
lemma p1bStep2_det_ne_zero_of_bijective {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {L : E →ₗ[ℝ] E} (hbij : Function.Bijective L) :
    LinearMap.det L ≠ 0 := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective L hbij
  have hprod : LinearMap.det e.symm.toLinearMap * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : e.symm.toLinearMap.comp L = LinearMap.id := by
      ext v; exact e.symm_apply_apply v
    rw [hcomp]; exact LinearMap.det_id
  exact right_ne_zero_of_mul_eq_one hprod

/-- Helper: a 2×2 real linear endomorphism with nonzero determinant is bijective. -/
lemma p1bStep2_bijective_euc2_of_det_ne_zero {L : Euc2 →L[ℝ] Euc2}
    (hdet : LinearMap.det L.toLinearMap ≠ 0) : Function.Bijective L := by
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M := LinearMap.toMatrix b2 b2 L.toLinearMap
  have hMdet : M.det ≠ 0 := by rw [← LinearMap.det_toMatrix b2] at hdet; exact hdet
  have hdet2 : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by rwa [Matrix.det_fin_two] at hMdet
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hE (i j : Fin 2) : M i j = (L (b2 j)) i := by dsimp [M]; rw [LinearMap.toMatrix_apply]; simp [b2]
    have hv_eq : v = v 0 • b2 0 + v 1 • b2 1 := by
      ext i; fin_cases i <;> simp [b2, EuclideanSpace.basisFun_apply]
    have hL0 : M 0 0 * v 0 + M 0 1 * v 1 = 0 := by
      have h := congrArg (fun q : Euc2 => q 0) hv
      rw [hv_eq, map_add, map_smul, map_smul] at h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
      rw [hE 0 0, hE 0 1]; linarith
    have hL1 : M 1 0 * v 0 + M 1 1 * v 1 = 0 := by
      have h := congrArg (fun q : Euc2 => q 1) hv
      rw [hv_eq, map_add, map_smul, map_smul] at h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h
      rw [hE 1 0, hE 1 1]; linarith
    have hv0 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 0 = 0 := by
      calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 0
          = M 1 1 * (M 0 0 * v 0 + M 0 1 * v 1) - M 0 1 * (M 1 0 * v 0 + M 1 1 * v 1) := by ring
        _ = 0 := by rw [hL0, hL1]; ring
    have hv1 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 1 = 0 := by
      calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) * v 1
          = M 0 0 * (M 1 0 * v 0 + M 1 1 * v 1) - M 1 0 * (M 0 0 * v 0 + M 0 1 * v 1) := by ring
        _ = 0 := by rw [hL0, hL1]; ring
    have h0 : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left hdet2
    have h1 : v 1 = 0 := (mul_eq_zero.mp hv1).resolve_left hdet2
    ext i; fin_cases i; exact h0; exact h1
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Derivative of `Real.smoothTransition` is strictly positive on `(0, 1)`. -/
lemma p1bStep2_deriv_smoothTransition_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 < deriv Real.smoothTransition t := by
  have h1t : 0 < 1 - t := sub_pos.mpr h1
  have hda_pos : ∀ {x : ℝ}, 0 < x → HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * x⁻¹ ^ 2) x := fun {x} hx => by
    have hev : expNegInvGlue =ᶠ[𝓝 x] fun s => Real.exp (-s⁻¹) := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      unfold expNegInvGlue; exact ite_eq_right (not_le.mpr hs)
    have h1' : HasDerivAt (fun s : ℝ => -s⁻¹) (x⁻¹ ^ 2) x := by
      have hi := (hasDerivAt_inv hx.ne').fun_neg
      convert hi using 1; rw [neg_neg, inv_pow]
    exact (h1'.exp).congr_of_eventuallyEq hev
  have hA := hda_pos h0
  have hB0 := hda_pos h1t
  have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    rw [zero_sub] at h; exact h
  have hB : HasDerivAt (fun s : ℝ => expNegInvGlue (1 - s))
      (Real.exp (-(1 - t)⁻¹) * (1 - t)⁻¹ ^ 2 * (-1)) t := hB0.comp t hsub
  have hden_pos : 0 < expNegInvGlue t + expNegInvGlue (1 - t) :=
    add_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos h1t)
  have hq : HasDerivAt Real.smoothTransition
      ((Real.exp (-t⁻¹) * t⁻¹ ^ 2 * (expNegInvGlue t + expNegInvGlue (1 - t)) -
        expNegInvGlue t * (Real.exp (-t⁻¹) * t⁻¹ ^ 2 +
          Real.exp (-(1 - t)⁻¹) * (1 - t)⁻¹ ^ 2 * (-1))) /
        (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 2) t :=
    hA.div (hA.add hB) hden_pos.ne'
  have hAeq : expNegInvGlue t = Real.exp (-t⁻¹) := by
    unfold expNegInvGlue; exact ite_eq_right (not_le.mpr h0)
  have hBeq : expNegInvGlue (1 - t) = Real.exp (-(1 - t)⁻¹) := by
    unfold expNegInvGlue; exact ite_eq_right (not_le.mpr h1t)
  have hd_eq : deriv Real.smoothTransition t =
      (Real.exp (-t⁻¹) * Real.exp (-(1 - t)⁻¹) * (t⁻¹ ^ 2 + (1 - t)⁻¹ ^ 2)) /
        (Real.exp (-t⁻¹) + Real.exp (-(1 - t)⁻¹)) ^ 2 := by
    rw [hq.deriv, hAeq, hBeq]; ring
  rw [hd_eq]; positivity

/-- Uniform strictly positive lower bound on `deriv Real.smoothTransition` on any compact `[a, b] ⊂ (0, 1)`. -/
lemma p1bStep2_smoothTransition_deriv_pos_on_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, c ≤ deriv Real.smoothTransition s := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨s₀, hs₀, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    (nonempty_Icc.mpr hab) hcont.continuousOn
  exact ⟨deriv Real.smoothTransition s₀,
    p1bStep2_deriv_smoothTransition_pos (lt_of_lt_of_le ha hs₀.1) (lt_of_le_of_lt hs₀.2 hb),
    fun s hs => hmin hs⟩

/-- Explicit derivative bound `|deriv (smoothBoxBump1D a b) t| ≤ 30 / (b - a)`. -/
lemma p1bStep2_smoothBoxBump1D_deriv_le {a b : ℝ} (hab : a < b) (t : ℝ) :
    |deriv (smoothBoxBump1D a b) t| ≤ 30 / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let u₁ : ℝ → ℝ := fun s => 3 * (s - a) / (b - a)
  let u₂ : ℝ → ℝ := fun s => 3 * (b - s) / (b - a)
  have hu₁ : HasDerivAt u₁ (3 / (b - a)) t := by
    have h := (((hasDerivAt_id t).sub_const a).const_mul (3 : ℝ)).div_const (b - a)
    exact h.congr_deriv (by ring)
  have hu₂ : HasDerivAt u₂ (-(3 / (b - a))) t := by
    have h := (((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul (3 : ℝ)).div_const (b - a)
    exact h.congr_deriv (by ring)
  have hf₁ : HasDerivAt (Real.smoothTransition ∘ u₁)
      (deriv Real.smoothTransition (u₁ t) * (3 / (b - a))) t :=
    (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (u₁ t)).hasDerivAt).comp t hu₁
  have hf₂ : HasDerivAt (Real.smoothTransition ∘ u₂)
      (deriv Real.smoothTransition (u₂ t) * (-(3 / (b - a)))) t :=
    (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (u₂ t)).hasDerivAt).comp t hu₂
  have hprod : HasDerivAt (smoothBoxBump1D a b)
      ((deriv Real.smoothTransition (u₁ t) * (3 / (b - a))) * Real.smoothTransition (u₂ t) +
        Real.smoothTransition (u₁ t) * (deriv Real.smoothTransition (u₂ t) * (-(3 / (b - a))))) t :=
    hf₁.mul hf₂
  rw [hprod.deriv]
  have hd1 := abs_deriv_smoothTransition_le_five (u₁ t)
  have hd2 := abs_deriv_smoothTransition_le_five (u₂ t)
  have h10 := Real.smoothTransition.nonneg (u₁ t)
  have h11 := Real.smoothTransition.le_one (u₁ t)
  have h20 := Real.smoothTransition.nonneg (u₂ t)
  have h21 := Real.smoothTransition.le_one (u₂ t)
  have hpos : 0 < 3 / (b - a) := div_pos (by norm_num) hba
  have ht1 : |deriv Real.smoothTransition (u₁ t) * (3 / (b - a)) * Real.smoothTransition (u₂ t)| ≤
      15 / (b - a) := by
    rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_nonneg h20]
    have ha1 : |deriv Real.smoothTransition (u₁ t)| * (3 / (b - a)) ≤ 5 * (3 / (b - a)) :=
      mul_le_mul_of_nonneg_right hd1 hpos.le
    calc |deriv Real.smoothTransition (u₁ t)| * (3 / (b - a)) * Real.smoothTransition (u₂ t)
        ≤ (5 * (3 / (b - a))) * 1 := mul_le_mul ha1 h21 h20 (by positivity)
      _ = 15 / (b - a) := by ring
  have ht2 : |Real.smoothTransition (u₁ t) * (deriv Real.smoothTransition (u₂ t) * -(3 / (b - a)))| ≤
      15 / (b - a) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hpos, abs_of_nonneg h10]
    have ha2 : |deriv Real.smoothTransition (u₂ t)| * (3 / (b - a)) ≤ 5 * (3 / (b - a)) :=
      mul_le_mul_of_nonneg_right hd2 hpos.le
    calc Real.smoothTransition (u₁ t) * (|deriv Real.smoothTransition (u₂ t)| * (3 / (b - a)))
        ≤ 1 * (5 * (3 / (b - a))) := mul_le_mul h11 ha2 (by positivity) zero_le_one
      _ = 15 / (b - a) := by ring
  have htri := abs_add_le
    (deriv Real.smoothTransition (u₁ t) * (3 / (b - a)) * Real.smoothTransition (u₂ t))
    (Real.smoothTransition (u₁ t) * (deriv Real.smoothTransition (u₂ t) * -(3 / (b - a))))
  have hsum : 15 / (b - a) + 15 / (b - a) = 30 / (b - a) := by ring
  linarith only [htri, ht1, ht2, hsum]

/-- Factor `manifoldTransverseSign4D` through an open smooth embedding `F : Euc4 → M` using
`immersionOrientSign orient F z`. -/
lemma p1bStep2_manifoldTransverseSign4D_comp_emb
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {W : Set Euc4} {F : Euc4 → M} (hW_open : IsOpen W)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    {α₀ β₀ : Euc2 → Euc4} {x y : Euc2}
    (hα₀ : DifferentiableAt ℝ α₀ x) (hβ₀ : DifferentiableAt ℝ β₀ y)
    (hEq : α₀ x = β₀ y) (hzW : α₀ x ∈ W)
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F (α₀ x)) ∘ F) (α₀ x))) :
    manifoldTransverseSign4D orient (F ∘ α₀) (F ∘ β₀) x y =
      immersionOrientSign orient F (α₀ x) *
        transverseSign (show 2 + 2 = 4 by norm_num) α₀ β₀ x y := by
  let z := α₀ x
  let e := chartAt Euc4 (F z)
  have heF_cd : ContDiffAt ℝ ∞ (e ∘ F) z :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 (F z)))).comp z
        (hF_cd.contMDiffAt (hW_open.mem_nhds hzW)))
  have heF_diff : DifferentiableAt ℝ (e ∘ F) z := heF_cd.differentiableAt (by simp)
  have hfd_α : fderiv ℝ (e ∘ (F ∘ α₀)) x = (fderiv ℝ (e ∘ F) z).comp (fderiv ℝ α₀ x) := by
    change fderiv ℝ ((e ∘ F) ∘ α₀) x = _
    exact (heF_diff.hasFDerivAt.comp x hα₀.hasFDerivAt).fderiv
  have hfd_β : fderiv ℝ (e ∘ (F ∘ β₀)) y = (fderiv ℝ (e ∘ F) z).comp (fderiv ℝ β₀ y) := by
    change fderiv ℝ ((e ∘ F) ∘ β₀) y = _
    have hdiff_y : DifferentiableAt ℝ (e ∘ F) (β₀ y) := hEq ▸ heF_diff
    have h1 := (hdiff_y.hasFDerivAt.comp y hβ₀.hasFDerivAt).fderiv
    change fderiv ℝ ((e ∘ F) ∘ β₀) y = (fderiv ℝ (e ∘ F) (α₀ x)).comp (fderiv ℝ β₀ y)
    rwa [hEq]
  have hT_eq : (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ (F ∘ α₀)) (e ∘ (F ∘ β₀)) x y).toLinearMap =
      (fderiv ℝ (e ∘ F) z).toLinearMap.comp
        (transverseDiffMap (show 2 + 2 = 4 by norm_num) α₀ β₀ x y).toLinearMap := by
    apply LinearMap.ext; intro v
    change fderiv ℝ (e ∘ (F ∘ α₀)) x (projLeft (show 2 + 2 = 4 by norm_num) v) +
        fderiv ℝ (e ∘ (F ∘ β₀)) y (projRight (show 2 + 2 = 4 by norm_num) v) =
      fderiv ℝ (e ∘ F) z (fderiv ℝ α₀ x (projLeft (show 2 + 2 = 4 by norm_num) v) +
        fderiv ℝ β₀ y (projRight (show 2 + 2 = 4 by norm_num) v))
    rw [hfd_α, hfd_β, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_add]
  have hdet_mul : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ (F ∘ α₀)) (e ∘ (F ∘ β₀)) x y).toLinearMap =
      LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap *
        LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) α₀ β₀ x y).toLinearMap := by
    rw [hT_eq, LinearMap.det_comp]
  have hdF_ne : LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap ≠ 0 :=
    p1bStep2_det_ne_zero_of_bijective hbij
  unfold manifoldTransverseSign4D immersionOrientSign transverseSign
  change orient.chartSign e (F z) *
      (if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ (F ∘ α₀)) (e ∘ (F ∘ β₀)) x y).toLinearMap then 1
       else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e ∘ (F ∘ α₀)) (e ∘ (F ∘ β₀)) x y).toLinearMap < 0 then -1 else 0) =
    (orient.chartSign e (F z) * (if 0 < LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap then 1 else -1)) *
      (if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) α₀ β₀ x y).toLinearMap then 1
       else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) α₀ β₀ x y).toLinearMap < 0 then -1 else 0)
  rw [hdet_mul, mul_assoc]
  congr 1
  set dF := LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap
  set dT := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) α₀ β₀ x y).toLinearMap
  rcases lt_or_gt_of_ne hdF_ne with hFn | hFp <;> rcases lt_trichotomy dT 0 with hTn | hT0 | hTp
  · have hpos : 0 < dF * dT := mul_pos_of_neg_of_neg hFn hTn
    simp [hpos, not_lt.mpr hFn.le, not_lt.mpr hTn.le, hTn]
  · simp [hT0]
  · have hneg : dF * dT < 0 := mul_neg_of_neg_of_pos hFn hTp
    simp [not_lt.mpr hneg.le, hneg, not_lt.mpr hFn.le, hTp]
  · have hneg : dF * dT < 0 := mul_neg_of_pos_of_neg hFp hTn
    simp [not_lt.mpr hneg.le, hneg, hFp, not_lt.mpr hTn.le, hTn]
  · simp [hT0]
  · have hpos : 0 < dF * dT := mul_pos hFp hTp
    simp [hpos, hFp, hTp]

/-- Exact 4×4 transverse determinant of graph `v ↦ (xTil v, Y v, v 0, v 1)` against the cylinder
`(θ, t) ↦ (cos θ, sin θ, t, 0)` at `v₀`, `(θ₀, t₀)` where `xTil v₀ = cos θ₀` and `Y v₀ = sin θ₀`:
equals `xTil v₀ * ∂₀ xTil + Y v₀ * ∂₀ Y`! -/
lemma p1bStep2_graph_cylinder_transverseDet
    {xTil Y : Euc2 → ℝ} {v₀ : Euc2} {θ₀ t₀ : ℝ}
    (hxTil : DifferentiableAt ℝ xTil v₀) (hY : DifferentiableAt ℝ Y v₀)
    (hx_eq : xTil v₀ = Real.cos θ₀) (hy_eq : Y v₀ = Real.sin θ₀) :
    let α₀ : Euc2 → Euc4 := fun v => WithLp.toLp 2 ![xTil v, Y v, v 0, v 1]
    let β₀ : Euc2 → Euc4 := fun u => WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), u 1, 0]
    let e0 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) α₀ β₀ v₀ (WithLp.toLp 2 ![θ₀, t₀])).toLinearMap =
      xTil v₀ * fderiv ℝ xTil v₀ e0 + Y v₀ * fderiv ℝ Y v₀ e0 := by
  intro α₀ β₀ e0
  let e1 : Euc2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hα_fd : HasFDerivAt α₀
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => fderiv ℝ xTil v₀
          | ⟨1, _⟩ => fderiv ℝ Y v₀
          | ⟨2, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | ⟨3, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) v₀ := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp v₀ ?_
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hxTil.hasFDerivAt
    · exact hY.hasFDerivAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  let u₀ : Euc2 := WithLp.toLp 2 ![θ₀, t₀]
  have hcos_fd : HasFDerivAt (fun u : Euc2 => Real.cos (u 0))
      ((-Real.sin θ₀) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u₀ := by
    have h1 := (Real.hasDerivAt_cos (u₀ 0)).comp_hasFDerivAt u₀
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    exact h1.congr_fderiv (by ext v; simp [u₀])
  have hsin_fd : HasFDerivAt (fun u : Euc2 => Real.sin (u 0))
      ((Real.cos θ₀) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u₀ := by
    have h1 := (Real.hasDerivAt_sin (u₀ 0)).comp_hasFDerivAt u₀
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    exact h1.congr_fderiv (by ext v; simp [u₀])
  have hβ_fd : HasFDerivAt β₀
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (-Real.sin θ₀) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | ⟨1, _⟩ => (Real.cos θ₀) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | ⟨2, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          | ⟨3, _⟩ => 0)) u₀ := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp u₀ ?_
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact hcos_fd
    · exact hsin_fd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    · exact hasFDerivAt_const (0 : ℝ) u₀
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b4]
  let A := LinearMap.toMatrix b4 b4 (transverseDiffMap (show 2 + 2 = 4 by norm_num) α₀ β₀ v₀ u₀).toLinearMap
  have hA (i j : Fin 4) : A i j = (transverseDiffMap (show 2 + 2 = 4 by norm_num) α₀ β₀ v₀ u₀ (b4 j)) i := by
    dsimp [A]; rw [LinearMap.toMatrix_apply]; simp [b4]
  have hpl0 : projLeft (show 2 + 2 = 4 by norm_num) (b4 0) = e0 := by
    ext k; fin_cases k <;> simp [projLeft, prodEucEquiv, b4, e0, EuclideanSpace.basisFun_apply]
  have hpl1 : projLeft (show 2 + 2 = 4 by norm_num) (b4 1) = e1 := by
    ext k; fin_cases k <;> simp [projLeft, prodEucEquiv, b4, e1, EuclideanSpace.basisFun_apply]
  have hpl2 : projLeft (show 2 + 2 = 4 by norm_num) (b4 2) = 0 := by
    ext k; fin_cases k <;> simp [projLeft, prodEucEquiv, b4, EuclideanSpace.basisFun_apply]
  have hpl3 : projLeft (show 2 + 2 = 4 by norm_num) (b4 3) = 0 := by
    ext k; fin_cases k <;> simp [projLeft, prodEucEquiv, b4, EuclideanSpace.basisFun_apply]
  have hpr0 : projRight (show 2 + 2 = 4 by norm_num) (b4 0) = 0 := by
    ext k; fin_cases k <;> simp [projRight, prodEucEquiv, b4, EuclideanSpace.basisFun_apply]
  have hpr1 : projRight (show 2 + 2 = 4 by norm_num) (b4 1) = 0 := by
    ext k; fin_cases k <;> simp [projRight, prodEucEquiv, b4, EuclideanSpace.basisFun_apply]
  have hpr2 : projRight (show 2 + 2 = 4 by norm_num) (b4 2) = e0 := by
    ext k; fin_cases k <;> simp [projRight, prodEucEquiv, b4, e0, EuclideanSpace.basisFun_apply]
  have hpr3 : projRight (show 2 + 2 = 4 by norm_num) (b4 3) = e1 := by
    ext k; fin_cases k <;> simp [projRight, prodEucEquiv, b4, e1, EuclideanSpace.basisFun_apply]
  have hA_eq : A = Matrix.of
      ![![fderiv ℝ xTil v₀ e0, fderiv ℝ xTil v₀ e1, -Real.sin θ₀, 0],
        ![fderiv ℝ Y v₀ e0, fderiv ℝ Y v₀ e1,  Real.cos θ₀, 0],
        ![1,                0,                 0,            1],
        ![0,                1,                 0,            0]] := by
    ext i j
    rw [hA i j]
    change (fderiv ℝ α₀ v₀ (projLeft (show 2 + 2 = 4 by norm_num) (b4 j)) +
        fderiv ℝ β₀ u₀ (projRight (show 2 + 2 = 4 by norm_num) (b4 j))) i = _
    fin_cases j
    · change (fderiv ℝ α₀ v₀ (projLeft (show 2 + 2 = 4 by norm_num) (b4 0)) +
          fderiv ℝ β₀ u₀ (projRight (show 2 + 2 = 4 by norm_num) (b4 0))) i = _
      rw [hpl0, hpr0, hα_fd.fderiv, hβ_fd.fderiv]; fin_cases i <;> simp [e0, e1]
    · change (fderiv ℝ α₀ v₀ (projLeft (show 2 + 2 = 4 by norm_num) (b4 1)) +
          fderiv ℝ β₀ u₀ (projRight (show 2 + 2 = 4 by norm_num) (b4 1))) i = _
      rw [hpl1, hpr1, hα_fd.fderiv, hβ_fd.fderiv]; fin_cases i <;> simp [e0, e1]
    · change (fderiv ℝ α₀ v₀ (projLeft (show 2 + 2 = 4 by norm_num) (b4 2)) +
          fderiv ℝ β₀ u₀ (projRight (show 2 + 2 = 4 by norm_num) (b4 2))) i = _
      rw [hpl2, hpr2, hα_fd.fderiv, hβ_fd.fderiv]; fin_cases i <;> simp [e0, e1]
    · change (fderiv ℝ α₀ v₀ (projLeft (show 2 + 2 = 4 by norm_num) (b4 3)) +
          fderiv ℝ β₀ u₀ (projRight (show 2 + 2 = 4 by norm_num) (b4 3))) i = _
      rw [hpl3, hpr3, hα_fd.fderiv, hβ_fd.fderiv]; fin_cases i <;> simp [e0, e1]
  change A.det = _
  rw [hA_eq, Matrix.det_succ_row _ (3 : Fin 4), Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  rw [hx_eq, hy_eq]; ring

/-- Local graph inversion for a `C^∞` map `z : U → Euc4` (on open `U ∋ y₀`) transverse to `{w = 0}` at `y₀`. -/
lemma p1bStep2_local_w_graph
    {U : Set Euc2} {z : Euc2 → Euc4} {y₀ : Euc2}
    (hU_open : IsOpen U) (hy₀U : y₀ ∈ U)
    (hz_cd : ContDiffOn ℝ ∞ z U)
    (hz_w0 : (euc4ToEuc2Prod (z y₀)).2 = 0)
    (hdet_ne : LinearMap.det (fderiv ℝ (fun u => (euc4ToEuc2Prod (z u)).2) y₀).toLinearMap ≠ 0) :
    ∃ (ρ_u r_max : ℝ) (h : Euc2 → Euc2),
      0 < ρ_u ∧ 0 < r_max ∧
      ball y₀ ρ_u ⊆ U ∧
      ContDiffOn ℝ ∞ h (ball (0 : Euc2) r_max) ∧
      h 0 = y₀ ∧
      (∀ v ∈ ball (0 : Euc2) r_max, h v ∈ ball y₀ ρ_u ∧ (euc4ToEuc2Prod (z (h v))).2 = v) ∧
      (∀ u ∈ ball y₀ ρ_u, ‖(euc4ToEuc2Prod (z u)).2‖ < r_max → h ((euc4ToEuc2Prod (z u)).2) = u) ∧
      (∀ v ∈ ball (0 : Euc2) r_max, LinearMap.det (fderiv ℝ h v).toLinearMap ≠ 0) := by
  let w : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (z u)).2
  have hw_on : ContDiffOn ℝ ∞ w U := euc4SndCLM.contDiff.comp_contDiffOn hz_cd
  have hw_at : ContDiffAt ℝ ∞ w y₀ := hw_on.contDiffAt (hU_open.mem_nhds hy₀U)
  have hbij : Function.Bijective (fderiv ℝ w y₀) := p1bStep2_bijective_euc2_of_det_ne_zero hdet_ne
  let L : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ w y₀)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hsf : HasStrictFDerivAt w (L : Euc2 →L[ℝ] Euc2) y₀ := hw_at.hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph w
  have hy_src : y₀ ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : Euc2) ∈ loc.target := by
    have h1 : w y₀ ∈ loc.target := loc.mapsTo hy_src
    rwa [show w y₀ = 0 from hz_w0] at h1
  have h0_symm : loc.symm 0 = y₀ := by
    have h := loc.left_inv hy_src
    change loc.symm (w y₀) = y₀ at h; rwa [show w y₀ = 0 from hz_w0] at h
  -- Shrink `ball y₀ ρ_u ⊆ U ∩ loc.source` where `det(fderiv w) ≠ 0`!
  have hdet_cont : ContinuousOn (fun u => LinearMap.det (fderiv ℝ w u).toLinearMap) U := by
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hfd_cont : ContinuousOn (fderiv ℝ w) U :=
      (hw_on.continuousOn_fderivWithin hU_open.uniqueDiffOn (by simp)).congr fun u hu =>
        (fderivWithin_of_isOpen hU_open hu).symm
    have hproj (i j : Fin 2) : ContinuousOn (fun u => (fderiv ℝ w u (b2 j)) i) U :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc2 (b2 j)).continuous).comp_continuousOn hfd_cont
    exact (((hproj 0 0).mul (hproj 1 1)).sub ((hproj 0 1).mul (hproj 1 0))).congr fun u _ => by
      rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
      have hE (i j : Fin 2) : LinearMap.toMatrix b2 b2 (fderiv ℝ w u).toLinearMap i j = (fderiv ℝ w u (b2 j)) i := by
        rw [LinearMap.toMatrix_apply]; simp [b2]
      simp [hE]
  have hU_good : IsOpen ((U ∩ loc.source) ∩ {u | LinearMap.det (fderiv ℝ w u).toLinearMap ≠ 0}) := by
    have hO1 : IsOpen (U ∩ {u | LinearMap.det (fderiv ℝ w u).toLinearMap ≠ 0}) :=
      hdet_cont.isOpen_inter_preimage hU_open isOpen_ne
    have hEq : (U ∩ loc.source) ∩ {u | LinearMap.det (fderiv ℝ w u).toLinearMap ≠ 0} =
        loc.source ∩ (U ∩ {u | LinearMap.det (fderiv ℝ w u).toLinearMap ≠ 0}) := by
      ext u; simp only [mem_inter_iff]; tauto
    rw [hEq]; exact loc.open_source.inter hO1
  obtain ⟨ρ_u, hρu_pos, hBρu⟩ := Metric.isOpen_iff.mp hU_good y₀ ⟨⟨hy₀U, hy_src⟩, hdet_ne⟩
  have hV_open : IsOpen (loc.target ∩ loc.symm ⁻¹' ball y₀ ρ_u) :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target isOpen_ball
  obtain ⟨r_max, hrmax_pos, hBrmax⟩ := Metric.isOpen_iff.mp hV_open 0
    ⟨h0_tgt, by rw [mem_preimage, h0_symm]; exact mem_ball_self hρu_pos⟩
  have hloc_cd : ∀ v ∈ ball (0 : Euc2) r_max, ContDiffAt ℝ ∞ loc.symm v := fun v hv => by
    have hv' := hBrmax hv
    have hu_good := hBρu hv'.2
    have hwa : ContDiffAt ℝ ∞ w (loc.symm v) := hw_on.contDiffAt (hU_open.mem_nhds hu_good.1.1)
    have hbij_u := p1bStep2_bijective_euc2_of_det_ne_zero hu_good.2
    let Lu : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ w (loc.symm v))
      (LinearMap.ker_eq_bot.mpr hbij_u.1) (LinearMap.range_eq_top.mpr hbij_u.2)
    have hsf_u : HasStrictFDerivAt w (Lu : Euc2 →L[ℝ] Euc2) (loc.symm v) := hwa.hasStrictFDerivAt_fderiv (by simp)
    let loc_u := hsf_u.toOpenPartialHomeomorph w
    have hcd_u : ContDiffAt ℝ ∞ loc_u.symm v := by
      have h1 : ContDiffAt ℝ ∞ loc_u.symm (w (loc.symm v)) := hwa.to_localInverse hsf_u.hasFDerivAt (by simp)
      have hrv : w (loc.symm v) = v := loc.right_inv hv'.1
      rwa [hrv] at h1
    have hev : (loc.symm : Euc2 → Euc2) =ᶠ[𝓝 v] loc_u.symm := by
      have hO : IsOpen ((loc.target ∩ loc.symm ⁻¹' loc_u.source) ∩ loc_u.target) :=
        (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target loc_u.open_source).inter loc_u.open_target
      have hv_in : v ∈ (loc.target ∩ loc.symm ⁻¹' loc_u.source) ∩ loc_u.target := by
        refine ⟨⟨hv'.1, hsf_u.mem_toOpenPartialHomeomorph_source⟩, ?_⟩
        have h1 := loc_u.mapsTo hsf_u.mem_toOpenPartialHomeomorph_source
        have hrv : w (loc.symm v) = v := loc.right_inv hv'.1
        change w (loc.symm v) ∈ loc_u.target at h1
        rwa [hrv] at h1
      filter_upwards [hO.mem_nhds hv_in] with q hq
      have h1 : loc_u.symm (w (loc.symm q)) = loc.symm q := loc_u.left_inv hq.1.2
      have hrq : w (loc.symm q) = q := loc.right_inv hq.1.1
      rw [hrq] at h1; exact h1.symm
    exact hcd_u.congr_of_eventuallyEq hev
  refine ⟨ρ_u, r_max, loc.symm, hρu_pos, hrmax_pos, fun u hu => (hBρu hu).1.1,
    fun v hv => (hloc_cd v hv).contDiffWithinAt, h0_symm,
    fun v hv => ⟨(hBrmax hv).2, loc.right_inv (hBrmax hv).1⟩,
    fun u hu _ => loc.left_inv (hBρu hu).1.2,
    fun v hv => ?_⟩
  have hv' := hBrmax hv
  have hu_good := hBρu hv'.2
  have hwa : ContDiffAt ℝ ∞ w (loc.symm v) := hw_on.contDiffAt (hU_open.mem_nhds hu_good.1.1)
  have hev : (w ∘ loc.symm) =ᶠ[𝓝 v] id :=
    Filter.eventually_of_mem (loc.open_target.mem_nhds hv'.1) fun t ht => loc.right_inv ht
  have hcomp : (fderiv ℝ w (loc.symm v)).comp (fderiv ℝ loc.symm v) = ContinuousLinearMap.id ℝ Euc2 := by
    have h1 := (hwa.differentiableAt (by simp)).hasFDerivAt.comp v ((hloc_cd v hv).differentiableAt (by simp)).hasFDerivAt
    exact (h1.congr_of_eventuallyEq hev.symm).fderiv.symm.trans (hasFDerivAt_id v).fderiv
  have hprod : LinearMap.det (fderiv ℝ w (loc.symm v)).toLinearMap *
      LinearMap.det (fderiv ℝ loc.symm v).toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    change LinearMap.det ((fderiv ℝ w (loc.symm v)).comp (fderiv ℝ loc.symm v)).toLinearMap = 1
    rw [hcomp]; exact LinearMap.det_id
  exact right_ne_zero_of_mul_eq_one hprod

/-- Exact two-root analysis for the sheared intersection equation
`g(t) = (X(t, 0) + 2ε · smoothTransition((r_out² - t²) / (r_out² - r_in²)))² + Y(t, 0)² - 1 = 0`
on `(-r_out, r_out)` when `r_in = r_out / 2` and `X, Y` are `M_xy`-Lipschitz near `(1 - ε, 0)`. -/
lemma p1bStep2_seamPush_root_analysis
    {X Y : Euc2 → ℝ} {ε r_g M_xy r_lim r_s δ_tube : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 100) (hrg_pos : 0 < r_g)
    (hMxy_pos : 0 < M_xy) (hrlim_pos : 0 < r_lim) (hrs_pos : 0 < r_s) (hδt_pos : 0 < δ_tube)
    (hX_cd : ContDiffOn ℝ ∞ X (ball (0 : Euc2) r_g))
    (hY_cd : ContDiffOn ℝ ∞ Y (ball (0 : Euc2) r_g))
    (hX0 : X 0 = 1 - ε) (hY0 : Y 0 = 0)
    (hDX_le : ∀ v ∈ closedBall (0 : Euc2) (r_g / 2), ‖fderiv ℝ X v‖ ≤ M_xy)
    (hDY_le : ∀ v ∈ closedBall (0 : Euc2) (r_g / 2), ‖fderiv ℝ Y v‖ ≤ M_xy) :
    ∃ (r_out w_pos w_neg θ_pos θ_neg : ℝ),
      0 < r_out ∧ r_out ≤ r_g / 2 ∧ r_out ≤ δ_tube / 4 ∧ r_out ≤ r_lim / 2 ∧
      r_out ≤ r_s / (6 * M_xy) ∧
      (∀ v ∈ closedBall (0 : Euc2) r_out, |X v - (1 - ε)| < ε / 8 ∧ |Y v| < ε / 8 ∧ |Y v| ≤ r_s / 3) ∧
      let r_in : ℝ := r_out / 2
      let xTil : Euc2 → ℝ := fun v => X v + 2 * ε *
        Real.smoothTransition ((r_out ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
      let g : ℝ → ℝ := fun t => (xTil (WithLp.toLp 2 ![t, 0])) ^ 2 + (Y (WithLp.toLp 2 ![t, 0])) ^ 2 - 1
      let e0 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
      0 < w_pos ∧ w_pos < r_out ∧ -r_out < w_neg ∧ w_neg < 0 ∧
      |θ_pos| < π / 8 ∧ |θ_neg| < π / 8 ∧
      Real.cos θ_pos = xTil (WithLp.toLp 2 ![w_pos, 0]) ∧ Real.sin θ_pos = Y (WithLp.toLp 2 ![w_pos, 0]) ∧
      Real.cos θ_neg = xTil (WithLp.toLp 2 ![w_neg, 0]) ∧ Real.sin θ_neg = Y (WithLp.toLp 2 ![w_neg, 0]) ∧
      (∀ t : ℝ, |t| < r_out → (g t = 0 ↔ t = w_pos ∨ t = w_neg)) ∧
      (xTil (WithLp.toLp 2 ![w_pos, 0]) * fderiv ℝ xTil (WithLp.toLp 2 ![w_pos, 0]) e0 +
        Y (WithLp.toLp 2 ![w_pos, 0]) * fderiv ℝ Y (WithLp.toLp 2 ![w_pos, 0]) e0 < 0) ∧
      (0 < xTil (WithLp.toLp 2 ![w_neg, 0]) * fderiv ℝ xTil (WithLp.toLp 2 ![w_neg, 0]) e0 +
        Y (WithLp.toLp 2 ![w_neg, 0]) * fderiv ℝ Y (WithLp.toLp 2 ![w_neg, 0]) e0) := by
  obtain ⟨s_lo, hs_lo_Icc, hs_lo_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    Real.smoothTransition.continuous.continuousOn
    (show (3 / 8 : ℝ) ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) from
      ⟨by rw [Real.smoothTransition.zero_of_nonpos le_rfl]; norm_num,
       by rw [Real.smoothTransition.one_of_one_le le_rfl]; norm_num⟩)
  obtain ⟨s_hi, hs_hi_Icc, hs_hi_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    Real.smoothTransition.continuous.continuousOn
    (show (9 / 16 : ℝ) ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) from
      ⟨by rw [Real.smoothTransition.zero_of_nonpos le_rfl]; norm_num,
       by rw [Real.smoothTransition.one_of_one_le le_rfl]; norm_num⟩)
  have hs_lo_pos : 0 < s_lo := lt_of_le_of_ne hs_lo_Icc.1 fun h0 => by
    rw [← h0, Real.smoothTransition.zero_of_nonpos le_rfl] at hs_lo_eq; norm_num at hs_lo_eq
  have hs_hi_lt1 : s_hi < 1 := lt_of_le_of_ne hs_hi_Icc.2 fun h1 => by
    rw [h1, Real.smoothTransition.one_of_one_le le_rfl] at hs_hi_eq; norm_num at hs_hi_eq
  have hs_lt : s_lo < s_hi := by
    by_contra hge; push Not at hge
    have hm := monotone_smoothTransition hge
    linarith only [hs_lo_eq, hs_hi_eq, hm]
  obtain ⟨c_st, hcst_pos, hcst_ge⟩ := p1bStep2_smoothTransition_deriv_pos_on_Icc hs_lo_pos hs_lt.le hs_hi_lt1
  let r_out : ℝ := min (min (min (δ_tube / 4) (r_g / 2)) (min (r_lim / 2) (r_s / (6 * M_xy))))
    (min (ε / (16 * M_xy)) (c_st * ε / (2 * M_xy)))
  have hrout_pos : 0 < r_out := lt_min
    (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    (lt_min (by positivity) (by positivity))
  have hrout_le_rg2 : r_out ≤ r_g / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrout_le_dt : r_out ≤ δ_tube / 4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrout_le_rlim : r_out ≤ r_lim / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrout_le_rs : r_out ≤ r_s / (6 * M_xy) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrout_le_eps : r_out ≤ ε / (16 * M_xy) := (min_le_right _ _).trans (min_le_left _ _)
  have hrout_le_cst : r_out ≤ c_st * ε / (2 * M_xy) := (min_le_right _ _).trans (min_le_right _ _)
  let r_in : ℝ := r_out / 2
  have hrin_pos : 0 < r_in := half_pos hrout_pos
  have hden_r : r_out ^ 2 - r_in ^ 2 = (3 / 4 : ℝ) * r_out ^ 2 := by dsimp [r_in]; ring
  have hden_pos : 0 < r_out ^ 2 - r_in ^ 2 := by rw [hden_r]; positivity
  have hX_close : ∀ v ∈ closedBall (0 : Euc2) r_out, |X v - (1 - ε)| < ε / 8 := fun v hv => by
    have hdiff : ∀ w ∈ closedBall (0 : Euc2) r_out, DifferentiableAt ℝ X w := fun w hw =>
      (hX_cd.contDiffAt (isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (lt_of_le_of_lt hrout_le_rg2 (half_lt_self hrg_pos)) hw))).differentiableAt (by simp)
    have hmv := (convex_closedBall (0 : Euc2) r_out).norm_image_sub_le_of_norm_fderiv_le
      hdiff (fun w hw => hDX_le w (Metric.closedBall_subset_closedBall hrout_le_rg2 hw))
      (mem_closedBall_self hrout_pos.le) hv
    rw [hX0, Real.norm_eq_abs, sub_zero] at hmv
    have h2 : M_xy * ‖v‖ ≤ M_xy * r_out := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hMxy_pos.le
    have h3 : M_xy * r_out ≤ ε / 16 := by
      have := mul_le_mul_of_nonneg_left hrout_le_eps hMxy_pos.le
      rwa [show M_xy * (ε / (16 * M_xy)) = ε / 16 by field_simp [hMxy_pos.ne']] at this
    linarith only [hmv, h2, h3, hε_pos]
  have hY_close : ∀ v ∈ closedBall (0 : Euc2) r_out, |Y v| < ε / 8 ∧ |Y v| ≤ r_s / 3 := fun v hv => by
    have hdiff : ∀ w ∈ closedBall (0 : Euc2) r_out, DifferentiableAt ℝ Y w := fun w hw =>
      (hY_cd.contDiffAt (isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (lt_of_le_of_lt hrout_le_rg2 (half_lt_self hrg_pos)) hw))).differentiableAt (by simp)
    have hmv := (convex_closedBall (0 : Euc2) r_out).norm_image_sub_le_of_norm_fderiv_le
      hdiff (fun w hw => hDY_le w (Metric.closedBall_subset_closedBall hrout_le_rg2 hw))
      (mem_closedBall_self hrout_pos.le) hv
    rw [hY0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
    have h2 : M_xy * ‖v‖ ≤ M_xy * r_out := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hMxy_pos.le
    have h3 : M_xy * r_out ≤ ε / 16 := by
      have := mul_le_mul_of_nonneg_left hrout_le_eps hMxy_pos.le
      rwa [show M_xy * (ε / (16 * M_xy)) = ε / 16 by field_simp [hMxy_pos.ne']] at this
    have h4 : M_xy * r_out ≤ r_s / 6 := by
      have := mul_le_mul_of_nonneg_left hrout_le_rs hMxy_pos.le
      rwa [show M_xy * (r_s / (6 * M_xy)) = r_s / 6 by field_simp [hMxy_pos.ne']] at this
    exact ⟨by linarith only [hmv, h2, h3, hε_pos], by linarith only [hmv, h2, h4, hrs_pos]⟩
  let xTil : Euc2 → ℝ := fun v => X v + 2 * ε *
    Real.smoothTransition ((r_out ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
  let s_of : ℝ → ℝ := fun t => (r_out ^ 2 - t ^ 2) / (r_out ^ 2 - r_in ^ 2)
  let g : ℝ → ℝ := fun t => (xTil (WithLp.toLp 2 ![t, 0])) ^ 2 + (Y (WithLp.toLp 2 ![t, 0])) ^ 2 - 1
  let e0 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]
  have hnorm_t0 (t : ℝ) : ‖(WithLp.toLp 2 ![t, (0 : ℝ)] : Euc2)‖ = |t| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]
  let t_lo : ℝ := Real.sqrt (r_out ^ 2 - s_hi * (r_out ^ 2 - r_in ^ 2))
  let t_hi : ℝ := Real.sqrt (r_out ^ 2 - s_lo * (r_out ^ 2 - r_in ^ 2))
  have ht_lo_sq : t_lo ^ 2 = r_out ^ 2 - s_hi * (r_out ^ 2 - r_in ^ 2) :=
    Real.sq_sqrt (by nlinarith only [hs_hi_lt1, hden_pos, hrin_pos])
  have ht_hi_sq : t_hi ^ 2 = r_out ^ 2 - s_lo * (r_out ^ 2 - r_in ^ 2) :=
    Real.sq_sqrt (by nlinarith only [hs_lt, hs_hi_lt1, hden_pos, hrin_pos])
  have ht_lo_gt : r_in < t_lo := by
    have h1 : r_in ^ 2 < t_lo ^ 2 := by rw [ht_lo_sq]; nlinarith only [hs_hi_lt1, hden_pos]
    nlinarith only [h1, hrin_pos, Real.sqrt_nonneg (r_out ^ 2 - s_hi * (r_out ^ 2 - r_in ^ 2))]
  have ht_lt : t_lo < t_hi := by
    have h1 : t_lo ^ 2 < t_hi ^ 2 := by rw [ht_lo_sq, ht_hi_sq]; nlinarith only [hs_lt, hden_pos]
    nlinarith only [h1, ht_lo_gt, hrin_pos, Real.sqrt_nonneg (r_out ^ 2 - s_lo * (r_out ^ 2 - r_in ^ 2))]
  have ht_hi_lt : t_hi < r_out := by
    have h1 : t_hi ^ 2 < r_out ^ 2 := by rw [ht_hi_sq]; nlinarith only [hs_lo_pos, hden_pos]
    nlinarith only [h1, hrout_pos, Real.sqrt_nonneg (r_out ^ 2 - s_lo * (r_out ^ 2 - r_in ^ 2))]
  have hs_of_tlo : s_of t_lo = s_hi := by dsimp [s_of]; rw [ht_lo_sq]; field_simp [hden_pos.ne']; ring
  have hs_of_thi : s_of t_hi = s_lo := by dsimp [s_of]; rw [ht_hi_sq]; field_simp [hden_pos.ne']; ring
  have hg_pos_inner : ∀ t : ℝ, |t| ≤ t_lo → 0 < g t := fun t ht => by
    have hv : (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc2) ∈ closedBall (0 : Euc2) r_out := by
      rw [mem_closedBall_zero_iff, hnorm_t0]; linarith only [ht, ht_lt, ht_hi_lt]
    have hst : s_hi ≤ s_of t := by
      rw [← hs_of_tlo]; dsimp [s_of]
      have hsq : t ^ 2 ≤ t_lo ^ 2 := by rw [← sq_abs]; nlinarith only [ht, abs_nonneg t]
      exact div_le_div_of_nonneg_right (by linarith only [hsq]) hden_pos.le
    have hφ : (9 / 16 : ℝ) ≤ Real.smoothTransition (s_of t) := hs_hi_eq ▸ monotone_smoothTransition hst
    have hXc := (abs_lt.mp (hX_close _ hv)).1
    have hx_gt : 1 < xTil (WithLp.toLp 2 ![t, 0]) := by
      change 1 < X (WithLp.toLp 2 ![t, 0]) + 2 * ε * Real.smoothTransition ((r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
      rw [show (r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2) = s_of t by dsimp [s_of]; ring]
      nlinarith only [hXc, hφ, hε_pos]
    dsimp only [g]; nlinarith only [hx_gt, sq_nonneg (Y (WithLp.toLp 2 ![t, 0]))]
  have hg_neg_outer : ∀ t : ℝ, t_hi ≤ |t| → |t| ≤ r_out → g t < 0 := fun t hlo hhi => by
    have hv : (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc2) ∈ closedBall (0 : Euc2) r_out := by
      rw [mem_closedBall_zero_iff, hnorm_t0]; exact hhi
    have hst : s_of t ≤ s_lo := by
      rw [← hs_of_thi]; dsimp [s_of]
      have hsq : t_hi ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith only [hlo, ht_lo_gt, ht_lt, hrin_pos]
      exact div_le_div_of_nonneg_right (by linarith only [hsq]) hden_pos.le
    have hφ : Real.smoothTransition (s_of t) ≤ 3 / 8 := hs_lo_eq ▸ monotone_smoothTransition hst
    have hXc := abs_lt.mp (hX_close _ hv)
    have hYc := abs_lt.mp (hY_close _ hv).1
    have hφ0 := Real.smoothTransition.nonneg (s_of t)
    have hx_bds : 0 < xTil (WithLp.toLp 2 ![t, 0]) ∧ xTil (WithLp.toLp 2 ![t, 0]) < 1 - ε / 8 := by
      change 0 < X (WithLp.toLp 2 ![t, 0]) + 2 * ε * Real.smoothTransition ((r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2)) ∧
        X (WithLp.toLp 2 ![t, 0]) + 2 * ε * Real.smoothTransition ((r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2)) < 1 - ε / 8
      rw [show (r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2) = s_of t by dsimp [s_of]; ring]
      exact ⟨by nlinarith only [hXc.1, hφ0, hε_pos, hε_lt], by nlinarith only [hXc.2, hφ, hε_pos]⟩
    dsimp only [g]
    nlinarith only [hx_bds.1, hx_bds.2, hYc.1, hYc.2, hε_pos, hε_lt]
  have hg_hasDeriv : ∀ t : ℝ, |t| < r_out →
      let v : Euc2 := WithLp.toLp 2 ![t, 0]
      HasDerivAt g (2 * (xTil v * fderiv ℝ xTil v e0 + Y v * fderiv ℝ Y v e0)) t ∧
      fderiv ℝ xTil v e0 = fderiv ℝ X v e0 + 2 * ε * (deriv Real.smoothTransition (s_of t) * (-2 * t / (r_out ^ 2 - r_in ^ 2))) := fun t ht => by
    let v : Euc2 := WithLp.toLp 2 ![t, 0]
    have hv_ball : v ∈ ball (0 : Euc2) r_g := mem_ball_zero_iff.mpr
      (by rw [hnorm_t0]; linarith only [ht, hrout_le_rg2, hrg_pos])
    have hX_da : DifferentiableAt ℝ X v := (hX_cd.contDiffAt (isOpen_ball.mem_nhds hv_ball)).differentiableAt (by simp)
    have hY_da : DifferentiableAt ℝ Y v := (hY_cd.contDiffAt (isOpen_ball.mem_nhds hv_ball)).differentiableAt (by simp)
    have hline : HasDerivAt (fun τ : ℝ => (WithLp.toLp 2 ![τ, (0 : ℝ)] : Euc2)) e0 t := by
      have hpi : HasDerivAt (fun τ : ℝ => fun i : Fin 2 => ![τ, (0 : ℝ)] i) (fun i : Fin 2 => ![(1 : ℝ), 0] i) t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact hasDerivAt_id t
        · exact hasDerivAt_const t (0 : ℝ)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
    have hXt : HasDerivAt (fun τ => X (WithLp.toLp 2 ![τ, 0])) (fderiv ℝ X v e0) t :=
      hX_da.hasFDerivAt.comp_hasDerivAt t hline
    have hYt : HasDerivAt (fun τ => Y (WithLp.toLp 2 ![τ, 0])) (fderiv ℝ Y v e0) t :=
      hY_da.hasFDerivAt.comp_hasDerivAt t hline
    have hst_d : HasDerivAt s_of (-2 * t / (r_out ^ 2 - r_in ^ 2)) t := by
      have h1 : HasDerivAt (fun τ : ℝ => r_out ^ 2 - τ ^ 2) (-2 * t) t :=
        ((hasDerivAt_const t (r_out ^ 2)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
      exact h1.div_const (r_out ^ 2 - r_in ^ 2)
    have hφ_d : HasDerivAt (fun τ => Real.smoothTransition (s_of τ))
        (deriv Real.smoothTransition (s_of t) * (-2 * t / (r_out ^ 2 - r_in ^ 2))) t :=
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (s_of t)).hasDerivAt).comp t hst_d
    have hxTil_t : HasDerivAt (fun τ => xTil (WithLp.toLp 2 ![τ, 0]))
        (fderiv ℝ X v e0 + 2 * ε * (deriv Real.smoothTransition (s_of t) * (-2 * t / (r_out ^ 2 - r_in ^ 2)))) t := by
      have hEq : (fun τ => xTil (WithLp.toLp 2 ![τ, 0])) =
          fun τ => X (WithLp.toLp 2 ![τ, 0]) + 2 * ε * Real.smoothTransition (s_of τ) := funext fun τ => by
        simp only [xTil, s_of, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_pow (by norm_num : 2 ≠ 0), add_zero]
      rw [hEq]; exact hXt.add (hφ_d.const_mul (2 * ε))
    have hxTil_da : DifferentiableAt ℝ xTil v := by
      have hsq_cd : ContDiff ℝ ∞ (fun w : Euc2 => (r_out ^ 2 - (w 0 ^ 2 + w 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2)) :=
        (contDiff_const.sub ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).pow 2))).div_const _
      exact hX_da.add ((Real.smoothTransition.contDiff.comp hsq_cd).differentiable (by simp) v |>.const_mul (2 * ε))
    have hfd_eq : fderiv ℝ xTil v e0 = fderiv ℝ X v e0 + 2 * ε *
        (deriv Real.smoothTransition (s_of t) * (-2 * t / (r_out ^ 2 - r_in ^ 2))) :=
      (hxTil_da.hasFDerivAt.comp_hasDerivAt t hline).unique
        (show HasDerivAt (xTil ∘ fun τ : ℝ => (WithLp.toLp 2 ![τ, (0 : ℝ)] : Euc2)) _ t from hxTil_t)
    have hgt : HasDerivAt g (2 * (xTil v * fderiv ℝ xTil v e0 + Y v * fderiv ℝ Y v e0)) t := by
      rw [hfd_eq]; exact (((hxTil_t.pow 2).add (hYt.pow 2)).sub_const 1).congr_deriv (by ring)
    exact ⟨hgt, hfd_eq⟩
  have hstep_est : ∀ t : ℝ, t_lo ≤ |t| → |t| ≤ t_hi →
      4 * M_xy ≤ 2 * ε * (deriv Real.smoothTransition (s_of t) * (2 * |t| / (r_out ^ 2 - r_in ^ 2))) := fun t hlo hhi => by
    have hst_Icc : s_of t ∈ Icc s_lo s_hi := by
      have hsq1 : t_lo ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith only [hlo, ht_lo_gt, hrin_pos]
      have hsq2 : t ^ 2 ≤ t_hi ^ 2 := by rw [← sq_abs t]; nlinarith only [hhi, abs_nonneg t]
      constructor
      · rw [← hs_of_thi]; dsimp [s_of]; exact div_le_div_of_nonneg_right (by linarith only [hsq2]) hden_pos.le
      · rw [← hs_of_tlo]; dsimp [s_of]; exact div_le_div_of_nonneg_right (by linarith only [hsq1]) hden_pos.le
    have hdc := hcst_ge (s_of t) hst_Icc
    have h1 : (4 / 3 : ℝ) / r_out ≤ 2 * |t| / (r_out ^ 2 - r_in ^ 2) := by
      rw [hden_r, div_le_div_iff₀ hrout_pos (by positivity)]
      have ht_gt : r_out / 2 < |t| := lt_of_lt_of_le ht_lo_gt hlo
      nlinarith only [ht_gt, hrout_pos]
    have h2 : c_st * ((4 / 3 : ℝ) / r_out) ≤ deriv Real.smoothTransition (s_of t) * (2 * |t| / (r_out ^ 2 - r_in ^ 2)) :=
      mul_le_mul hdc h1 (by positivity) (hcst_pos.le.trans hdc)
    have h3 : (16 / 3 : ℝ) * M_xy ≤ 2 * ε * (c_st * ((4 / 3 : ℝ) / r_out)) := by
      have hr : 2 * M_xy * r_out ≤ c_st * ε := by
        have := mul_le_mul_of_nonneg_left hrout_le_cst (by positivity : (0 : ℝ) ≤ 2 * M_xy)
        rwa [show 2 * M_xy * (c_st * ε / (2 * M_xy)) = c_st * ε by field_simp [hMxy_pos.ne']] at this
      have hEq : 2 * ε * (c_st * ((4 / 3 : ℝ) / r_out)) = (8 / 3 : ℝ) * (c_st * ε) / r_out := by ring
      rw [hEq, le_div_iff₀ hrout_pos]; nlinarith only [hr]
    nlinarith only [h2, h3, hε_pos, hMxy_pos]
  have hg_deriv_neg : ∀ t ∈ Icc t_lo t_hi, deriv g t < 0 := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le (hrin_pos.trans ht_lo_gt) ht.1
    have ht_lt : |t| < r_out := by rw [abs_of_pos ht_pos]; exact lt_of_le_of_lt ht.2 ht_hi_lt
    have hv_cl : (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc2) ∈ closedBall (0 : Euc2) r_out := by
      rw [mem_closedBall_zero_iff, hnorm_t0]; exact ht_lt.le
    obtain ⟨hhd, hfd⟩ := hg_hasDeriv t ht_lt
    rw [hhd.deriv, hfd]
    have hDX_e0 : |fderiv ℝ X (WithLp.toLp 2 ![t, 0]) e0| ≤ M_xy := by
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ X (WithLp.toLp 2 ![t, 0])) e0
      rw [he0_norm, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hDX_le _ (Metric.closedBall_subset_closedBall hrout_le_rg2 hv_cl))
    have hDY_e0 : |fderiv ℝ Y (WithLp.toLp 2 ![t, 0]) e0| ≤ M_xy := by
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ Y (WithLp.toLp 2 ![t, 0])) e0
      rw [he0_norm, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hDY_le _ (Metric.closedBall_subset_closedBall hrout_le_rg2 hv_cl))
    have hstep := hstep_est t (by rw [abs_of_pos ht_pos]; exact ht.1) (by rw [abs_of_pos ht_pos]; exact ht.2)
    rw [abs_of_pos ht_pos] at hstep
    have hneg_dx : fderiv ℝ X (WithLp.toLp 2 ![t, 0]) e0 +
        2 * ε * (deriv Real.smoothTransition (s_of t) * (-2 * t / (r_out ^ 2 - r_in ^ 2))) ≤ -3 * M_xy := by
      have hneg : 2 * ε * (deriv Real.smoothTransition (s_of t) * (-2 * t / (r_out ^ 2 - r_in ^ 2))) =
          -(2 * ε * (deriv Real.smoothTransition (s_of t) * (2 * t / (r_out ^ 2 - r_in ^ 2)))) := by ring
      rw [hneg]; linarith only [(abs_le.mp hDX_e0).2, hstep]
    have hx_gt : (3 / 4 : ℝ) < xTil (WithLp.toLp 2 ![t, 0]) := by
      have hXc := (abs_lt.mp (hX_close _ hv_cl)).1
      have hφ0 := Real.smoothTransition.nonneg (s_of t)
      change 3 / 4 < X (WithLp.toLp 2 ![t, 0]) + 2 * ε * Real.smoothTransition ((r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
      rw [show (r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2) = s_of t by dsimp [s_of]; ring]
      nlinarith only [hXc, hφ0, hε_pos, hε_lt]
    have hY_sm : |Y (WithLp.toLp 2 ![t, 0])| < 1 / 4 := lt_trans (hY_close _ hv_cl).1 (by linarith)
    have hYprod : Y (WithLp.toLp 2 ![t, 0]) * fderiv ℝ Y (WithLp.toLp 2 ![t, 0]) e0 ≤ (1 / 4 : ℝ) * M_xy := by
      have h1 : |Y (WithLp.toLp 2 ![t, 0]) * fderiv ℝ Y (WithLp.toLp 2 ![t, 0]) e0| ≤ (1 / 4 : ℝ) * M_xy := by
        rw [abs_mul]; exact mul_le_mul hY_sm.le hDY_e0 (abs_nonneg _) (by norm_num)
      exact (abs_le.mp h1).2
    nlinarith only [hx_gt, hneg_dx, hYprod, hMxy_pos]
  have hg_deriv_pos : ∀ t ∈ Icc (-t_hi) (-t_lo), 0 < deriv g t := fun t ht => by
    have ht_neg : t < 0 := lt_of_le_of_lt ht.2 (neg_lt_zero.mpr (hrin_pos.trans ht_lo_gt))
    have ht_lt : |t| < r_out := by rw [abs_of_neg ht_neg]; linarith only [ht.1, ht_hi_lt]
    have hv_cl : (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc2) ∈ closedBall (0 : Euc2) r_out := by
      rw [mem_closedBall_zero_iff, hnorm_t0]; exact ht_lt.le
    obtain ⟨hhd, hfd⟩ := hg_hasDeriv t ht_lt
    rw [hhd.deriv, hfd]
    have hDX_e0 : |fderiv ℝ X (WithLp.toLp 2 ![t, 0]) e0| ≤ M_xy := by
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ X (WithLp.toLp 2 ![t, 0])) e0
      rw [he0_norm, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hDX_le _ (Metric.closedBall_subset_closedBall hrout_le_rg2 hv_cl))
    have hDY_e0 : |fderiv ℝ Y (WithLp.toLp 2 ![t, 0]) e0| ≤ M_xy := by
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ Y (WithLp.toLp 2 ![t, 0])) e0
      rw [he0_norm, mul_one, Real.norm_eq_abs] at h1
      exact h1.trans (hDY_le _ (Metric.closedBall_subset_closedBall hrout_le_rg2 hv_cl))
    have hstep := hstep_est t (by rw [abs_of_neg ht_neg]; linarith only [ht.2]) (by rw [abs_of_neg ht_neg]; linarith only [ht.1])
    rw [abs_of_neg ht_neg] at hstep
    have hpos_dx : 3 * M_xy ≤ fderiv ℝ X (WithLp.toLp 2 ![t, 0]) e0 +
        2 * ε * (deriv Real.smoothTransition (s_of t) * (-2 * t / (r_out ^ 2 - r_in ^ 2))) := by
      have hpos : 2 * ε * (deriv Real.smoothTransition (s_of t) * (-2 * t / (r_out ^ 2 - r_in ^ 2))) =
          2 * ε * (deriv Real.smoothTransition (s_of t) * (2 * -t / (r_out ^ 2 - r_in ^ 2))) := by ring
      rw [hpos]; linarith only [(abs_le.mp hDX_e0).1, hstep]
    have hx_gt : (3 / 4 : ℝ) < xTil (WithLp.toLp 2 ![t, 0]) := by
      have hXc := (abs_lt.mp (hX_close _ hv_cl)).1
      have hφ0 := Real.smoothTransition.nonneg (s_of t)
      change 3 / 4 < X (WithLp.toLp 2 ![t, 0]) + 2 * ε * Real.smoothTransition ((r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
      rw [show (r_out ^ 2 - (t ^ 2 + 0 ^ 2)) / (r_out ^ 2 - r_in ^ 2) = s_of t by dsimp [s_of]; ring]
      nlinarith only [hXc, hφ0, hε_pos, hε_lt]
    have hY_sm : |Y (WithLp.toLp 2 ![t, 0])| < 1 / 4 := lt_trans (hY_close _ hv_cl).1 (by linarith)
    have hYprod : -(1 / 4 : ℝ) * M_xy ≤ Y (WithLp.toLp 2 ![t, 0]) * fderiv ℝ Y (WithLp.toLp 2 ![t, 0]) e0 := by
      have h1 : |Y (WithLp.toLp 2 ![t, 0]) * fderiv ℝ Y (WithLp.toLp 2 ![t, 0]) e0| ≤ (1 / 4 : ℝ) * M_xy := by
        rw [abs_mul]; exact mul_le_mul hY_sm.le hDY_e0 (abs_nonneg _) (by norm_num)
      linarith only [(abs_le.mp h1).1]
    nlinarith only [hx_gt, hpos_dx, hYprod, hMxy_pos]
  have hg_cont_pos : ContinuousOn g (Icc t_lo t_hi) := fun t ht =>
    ((hg_hasDeriv t (by rw [abs_of_pos (lt_of_lt_of_le (hrin_pos.trans ht_lo_gt) ht.1)]; exact lt_of_le_of_lt ht.2 ht_hi_lt)).1.continuousAt).continuousWithinAt
  have hg_cont_neg : ContinuousOn g (Icc (-t_hi) (-t_lo)) := fun t ht =>
    ((hg_hasDeriv t (by rw [abs_of_neg (lt_of_le_of_lt ht.2 (neg_lt_zero.mpr (hrin_pos.trans ht_lo_gt)))]; linarith only [ht.1, ht_hi_lt])).1.continuousAt).continuousWithinAt
  have hg_tlo : 0 < g t_lo := hg_pos_inner t_lo (by rw [abs_of_pos (hrin_pos.trans ht_lo_gt)])
  have hg_thi : g t_hi < 0 := hg_neg_outer t_hi (by rw [abs_of_pos (hrin_pos.trans (ht_lo_gt.trans ht_lt))]) (by rw [abs_of_pos (hrin_pos.trans (ht_lo_gt.trans ht_lt))]; exact ht_hi_lt.le)
  have hg_mtlo : 0 < g (-t_lo) := hg_pos_inner (-t_lo) (by rw [abs_neg, abs_of_pos (hrin_pos.trans ht_lo_gt)])
  have hg_mthi : g (-t_hi) < 0 := hg_neg_outer (-t_hi) (by rw [abs_neg, abs_of_pos (hrin_pos.trans (ht_lo_gt.trans ht_lt))]) (by rw [abs_neg, abs_of_pos (hrin_pos.trans (ht_lo_gt.trans ht_lt))]; exact ht_hi_lt.le)
  obtain ⟨w_pos, hwpos_Icc, hwpos_g⟩ := intermediate_value_Icc' ht_lt.le hg_cont_pos
    (show (0 : ℝ) ∈ Icc (g t_hi) (g t_lo) from ⟨hg_thi.le, hg_tlo.le⟩)
  obtain ⟨w_neg, hwneg_Icc, hwneg_g⟩ := intermediate_value_Icc (show -t_hi ≤ -t_lo by linarith only [ht_lt]) hg_cont_neg
    (show (0 : ℝ) ∈ Icc (g (-t_hi)) (g (-t_lo)) from ⟨hg_mthi.le, hg_mtlo.le⟩)
  have hg_anti : StrictAntiOn g (Icc t_lo t_hi) :=
    strictAntiOn_of_deriv_neg (convex_Icc t_lo t_hi) hg_cont_pos fun t ht => by
      rw [interior_Icc] at ht; exact hg_deriv_neg t (Ioo_subset_Icc_self ht)
  have hg_mono : StrictMonoOn g (Icc (-t_hi) (-t_lo)) :=
    strictMonoOn_of_deriv_pos (convex_Icc (-t_hi) (-t_lo)) hg_cont_neg fun t ht => by
      rw [interior_Icc] at ht; exact hg_deriv_pos t (Ioo_subset_Icc_self ht)
  have hwpos_pos : 0 < w_pos := lt_of_lt_of_le (hrin_pos.trans ht_lo_gt) hwpos_Icc.1
  have hwpos_lt : w_pos < r_out := lt_of_le_of_lt hwpos_Icc.2 ht_hi_lt
  have hwneg_neg : w_neg < 0 := lt_of_le_of_lt hwneg_Icc.2 (neg_lt_zero.mpr (hrin_pos.trans ht_lo_gt))
  have hwneg_gt : -r_out < w_neg := lt_of_lt_of_le (neg_lt_neg ht_hi_lt) hwneg_Icc.1
  have hwpos_abs : |w_pos| < r_out := by rw [abs_of_pos hwpos_pos]; exact hwpos_lt
  have hwneg_abs : |w_neg| < r_out := by rw [abs_of_neg hwneg_neg]; linarith only [hwneg_gt]
  have hsin_pi8 : (1 / 100 : ℝ) < Real.sin (π / 8) := by
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hpi4 : π < 4 := Real.pi_lt_four
    have h1 := Real.sin_gt_sub_cube (show (0 : ℝ) < π / 8 by positivity)
    have hsq : (π / 8) ^ 2 < 1 / 4 := by nlinarith only [hpi3, hpi4]
    have hcube : (π / 8) ^ 3 < 1 / 8 := by nlinarith only [hsq, hpi3, hpi4]
    linarith only [h1, hcube, hpi3]
  have hθ_props : ∀ (w : ℝ), |w| < r_out → g w = 0 →
      |Real.arcsin (Y (WithLp.toLp 2 ![w, 0]))| < π / 8 ∧
      Real.cos (Real.arcsin (Y (WithLp.toLp 2 ![w, 0]))) = xTil (WithLp.toLp 2 ![w, 0]) ∧
      Real.sin (Real.arcsin (Y (WithLp.toLp 2 ![w, 0]))) = Y (WithLp.toLp 2 ![w, 0]) := by
    intro w hw hgw
    let v : Euc2 := WithLp.toLp 2 ![w, 0]
    let θ : ℝ := Real.arcsin (Y v)
    change |θ| < π / 8 ∧ Real.cos θ = xTil v ∧ Real.sin θ = Y v
    have hv_cl : v ∈ closedBall (0 : Euc2) r_out := by rw [mem_closedBall_zero_iff, hnorm_t0]; exact hw.le
    have hY_sm : |Y v| < 1 / 100 := lt_trans (hY_close v hv_cl).1 (by linarith)
    have hY_le1 : |Y v| ≤ 1 := hY_sm.le.trans (by norm_num)
    have hsin : Real.sin θ = Y v := Real.sin_arcsin (abs_le.mp hY_le1).1 (abs_le.mp hY_le1).2
    have hx_pos : 0 < xTil v := by
      have hXc := (abs_lt.mp (hX_close v hv_cl)).1
      have hφ0 := Real.smoothTransition.nonneg ((r_out ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
      change 0 < X v + 2 * ε * Real.smoothTransition ((r_out ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) / (r_out ^ 2 - r_in ^ 2))
      nlinarith only [hXc, hφ0, hε_pos, hε_lt]
    have hcos_eq : Real.cos θ = xTil v := by
      have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hsq : Real.cos θ ^ 2 = (xTil v) ^ 2 := by
        have hcs := Real.sin_sq_add_cos_sq θ
        rw [hsin] at hcs
        have hg0 : (xTil v) ^ 2 + (Y v) ^ 2 - 1 = 0 := hgw
        linarith only [hcs, hg0]
      nlinarith only [hc0, hx_pos, hsq]
    have hθ_lt : |θ| < π / 8 := by
      rw [abs_lt]
      have hpi8_in : π / 8 ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hmpi8_in : -(π / 8) ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hθ_in : θ ∈ Icc (-(π / 2)) (π / 2) := ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      constructor
      · by_contra hle; push Not at hle
        have hm := Real.strictMonoOn_sin.monotoneOn hθ_in hmpi8_in hle
        rw [hsin, Real.sin_neg] at hm
        linarith only [hm, (abs_lt.mp hY_sm).1, hsin_pi8]
      · by_contra hge; push Not at hge
        have hm := Real.strictMonoOn_sin.monotoneOn hpi8_in hθ_in hge
        rw [hsin] at hm
        linarith only [hm, (abs_lt.mp hY_sm).2, hsin_pi8]
    exact ⟨hθ_lt, hcos_eq, hsin⟩
  obtain ⟨hθpos_lt, hcos_pos, hsin_pos⟩ := hθ_props w_pos hwpos_abs hwpos_g
  obtain ⟨hθneg_lt, hcos_neg, hsin_neg⟩ := hθ_props w_neg hwneg_abs hwneg_g
  refine ⟨r_out, w_pos, w_neg, Real.arcsin (Y (WithLp.toLp 2 ![w_pos, 0])), Real.arcsin (Y (WithLp.toLp 2 ![w_neg, 0])),
    hrout_pos, hrout_le_rg2, hrout_le_dt, hrout_le_rlim, hrout_le_rs,
    fun v hv => ⟨hX_close v hv, (hY_close v hv).1, (hY_close v hv).2⟩,
    hwpos_pos, hwpos_lt, hwneg_gt, hwneg_neg, hθpos_lt, hθneg_lt, hcos_pos, hsin_pos, hcos_neg, hsin_neg, ?_, ?_, ?_⟩
  · intro t ht
    constructor
    · intro h0
      by_cases hle : |t| ≤ t_lo
      · linarith only [hg_pos_inner t hle, h0]
      · by_cases hge : t_hi ≤ |t|
        · linarith only [hg_neg_outer t hge ht.le, h0]
        · push Not at hle hge
          rcases le_or_gt 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0] at hle hge
            left; exact hg_anti.injOn ⟨hle.le, hge.le⟩ hwpos_Icc (h0.trans hwpos_g.symm)
          · rw [abs_of_neg ht0] at hle hge
            right; exact hg_mono.injOn ⟨by linarith, by linarith⟩ hwneg_Icc (h0.trans hwneg_g.symm)
    · rintro (rfl | rfl) <;> assumption
  · have hd := hg_deriv_neg w_pos hwpos_Icc
    rw [(hg_hasDeriv w_pos hwpos_abs).1.deriv] at hd
    linarith only [hd]
  · have hd := hg_deriv_pos w_neg hwneg_Icc
    rw [(hg_hasDeriv w_neg hwneg_abs).1.deriv] at hd
    linarith only [hd]

end PushDownHelpers

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_deriv_smoothTransition_pos
#print axioms Poincare4DModern.Core.p1bStep2_smoothTransition_deriv_pos_on_Icc
#print axioms Poincare4DModern.Core.p1bStep2_smoothBoxBump1D_deriv_le
#print axioms Poincare4DModern.Core.p1bStep2_manifoldTransverseSign4D_comp_emb
#print axioms Poincare4DModern.Core.p1bStep2_graph_cylinder_transverseDet
#print axioms Poincare4DModern.Core.p1bStep2_local_w_graph
#print axioms Poincare4DModern.Core.p1bStep2_seamPush_root_analysis
