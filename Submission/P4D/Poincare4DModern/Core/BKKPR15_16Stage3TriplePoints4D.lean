/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# BKKPR Ch. 15–16 Stage 3 — local triple-point splitting

Local normal shifts and the finite triple-point iteration.
-/

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyMove4D

set_option maxSynthPendingDepth 3

noncomputable section


noncomputable section

open Metric Set Filter Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

namespace Poincare4DModern.Core

/-! ## Part A — Eliminating Triple Points of a Framed Immersed Whitney Disc -/

section EliminateWhitneyTriplePoints

@[simp] private lemma euc2_reconstruct_stage3_move (p : Euc 2) :
    (WithLp.toLp 2 ![p 0, p 1] : Euc 2) = p := by
  ext i; fin_cases i <;> rfl

/-- Two transverse smooth 2D surfaces `f₁, f₂ : Euc 2 → Euc4` intersecting at `(x₀, y₀)` have an
isolated intersection: there exists `r > 0` such that on `ball x₀ r × ball y₀ r`, `f₁ x = f₂ y`
implies `x = x₀ ∧ y = y₀`! -/
lemma isolated_transverse_intersection_euc4
    {f₁ f₂ : Euc 2 → Euc4} {x₀ y₀ : Euc 2}
    (hf₁ : ContDiffAt ℝ ∞ f₁ x₀) (hf₂ : ContDiffAt ℝ ∞ f₂ y₀)
    (hEq : f₁ x₀ = f₂ y₀)
    (htr : LinearMap.range (fderiv ℝ f₁ x₀).toLinearMap ⊔ LinearMap.range (fderiv ℝ f₂ y₀).toLinearMap = ⊤) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball y₀ r, f₁ x = f₂ y → x = x₀ ∧ y = y₀ := by
  let F : Euc4 → Euc4 := fun z => f₁ (euc4ToEuc2Prod z).1 - f₂ (euc4ToEuc2Prod z).2
  let z₀ : Euc4 := euc2ProdToEuc4 (x₀, y₀)
  have hz₀_1 : (euc4ToEuc2Prod z₀).1 = x₀ := by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hz₀_2 : (euc4ToEuc2Prod z₀).2 = y₀ := by simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hF_cd : ContDiffAt ℝ ∞ F z₀ :=
    ((by rwa [hz₀_1] : ContDiffAt ℝ ∞ f₁ (euc4ToEuc2Prod z₀).1).comp z₀
      (contDiff_fst.comp euc4ToEuc2Prod_contDiff).contDiffAt).sub
      ((by rwa [hz₀_2] : ContDiffAt ℝ ∞ f₂ (euc4ToEuc2Prod z₀).2).comp z₀
        (contDiff_snd.comp euc4ToEuc2Prod_contDiff).contDiffAt)
  have hF_fd : ∀ v : Euc4, fderiv ℝ F z₀ v =
      fderiv ℝ f₁ x₀ (euc4ToEuc2Prod v).1 - fderiv ℝ f₂ y₀ (euc4ToEuc2Prod v).2 := by
    have h1 : HasFDerivAt (fun z => f₁ (euc4ToEuc2Prod z).1)
        ((fderiv ℝ f₁ x₀).comp ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)) z₀ := by
      have ha : HasFDerivAt f₁ (fderiv ℝ f₁ x₀) (euc4ToEuc2Prod z₀).1 := by
        rw [hz₀_1]; exact (hf₁.differentiableAt (by simp)).hasFDerivAt
      have hb : HasFDerivAt (fun z => (euc4ToEuc2Prod z).1)
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap) z₀ :=
        ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap).hasFDerivAt
      exact ha.comp z₀ hb
    have h2 : HasFDerivAt (fun z => f₂ (euc4ToEuc2Prod z).2)
        ((fderiv ℝ f₂ y₀).comp ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)) z₀ := by
      have ha : HasFDerivAt f₂ (fderiv ℝ f₂ y₀) (euc4ToEuc2Prod z₀).2 := by
        rw [hz₀_2]; exact (hf₂.differentiableAt (by simp)).hasFDerivAt
      have hb : HasFDerivAt (fun z => (euc4ToEuc2Prod z).2)
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap) z₀ :=
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap).hasFDerivAt
      exact ha.comp z₀ hb
    intro v; have hd := (h1.sub h2).fderiv
    change fderiv ℝ F z₀ = _ at hd
    rw [hd]; rfl
  have hF_surj : Function.Surjective (fderiv ℝ F z₀) := by
    intro w
    have hw : w ∈ (⊤ : Submodule ℝ Euc4) := trivial
    rw [← htr] at hw
    rcases Submodule.mem_sup.mp hw with ⟨w₁, ⟨a, rfl⟩, w₂, ⟨b, rfl⟩, hsum⟩
    refine ⟨euc2ProdToEuc4 (a, -b), ?_⟩
    rw [hF_fd, euc4ToEuc2Prod_euc2ProdToEuc4, map_neg, sub_neg_eq_add]
    exact hsum
  have hF_bij : Function.Bijective (fderiv ℝ F z₀) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hF_surj, hF_surj⟩
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hF_bij).toContinuousLinearEquiv
  have hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z₀ := ContinuousLinearMap.ext fun _ => rfl
    rw [hLeq]; exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hF_cd.toOpenPartialHomeomorph F hfd (by simp)
  have hW_open : IsOpen ph.source := ph.open_source
  have hz₀_W : z₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hW_inj : Set.InjOn F ph.source := fun a ha b hb hEq => by
    have hcoe : ∀ z, ph z = F z := fun z => congrFun (hF_cd.toOpenPartialHomeomorph_coe hfd (by simp)) z
    exact ph.injOn ha hb (by rw [hcoe, hcoe, hEq])
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hW_open z₀ hz₀_W
  refine ⟨ρ / 2, half_pos hρ_pos, fun x hx y hy hxy => ?_⟩
  have hz_mem : euc2ProdToEuc4 (x, y) ∈ Metric.ball z₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖euc2ProdToEuc4 (x, y) - z₀‖ ^ 2 = ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [z₀, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs] <;> ring
    have hx' : ‖x - x₀‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hy' : ‖y - y₀‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    nlinarith [norm_nonneg (euc2ProdToEuc4 (x, y) - z₀), norm_nonneg (x - x₀), norm_nonneg (y - y₀), hsq]
  have hFz : F (euc2ProdToEuc4 (x, y)) = F z₀ := by
    dsimp only [F]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hz₀_1, hz₀_2, hxy, hEq, sub_self, sub_self]
  have hzeq : euc2ProdToEuc4 (x, y) = z₀ := hW_inj (hρ_sub hz_mem) hz₀_W hFz
  have hp_eq := congrArg euc4ToEuc2Prod hzeq
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp_eq
  exact Prod.ext_iff.mp hp_eq

/-- Local normal shift diffeomorphism `Φ_bump (x₀, s, y, x₃) = (x₀ + η₀ * χ(s, y), s, y, x₃)`
supported inside `ball p₁ r_p` (with `χ = 1` on `closedBall p₁ (r_p / 2)` and `χ = 0` outside `ball p₁ r_p`)! -/
def localNormalBump2D (p₁ : Euc 2) (r_p : ℝ) (p : Euc 2) : ℝ :=
  Real.smoothTransition (4 / 3 - 4 / 3 * (‖p - p₁‖ ^ 2 / r_p ^ 2))

lemma localNormalBump2D_contDiff (p₁ : Euc 2) (r_p : ℝ) :
    ContDiff ℝ ∞ (localNormalBump2D p₁ r_p) := by
  have hsq : ContDiff ℝ ∞ (fun p : Euc 2 => ‖p - p₁‖ ^ 2) := by
    have hEq : (fun p : Euc 2 => ‖p - p₁‖ ^ 2) = fun p => (p 0 - p₁ 0) ^ 2 + (p 1 - p₁ 1) ^ 2 := by
      funext p; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (hsq.div_const _)))

lemma localNormalBump2D_eq_one {p₁ : Euc 2} {r_p : ℝ} (hrp : 0 < r_p)
    {p : Euc 2} (hp : ‖p - p₁‖ ≤ r_p / 2) : localNormalBump2D p₁ r_p p = 1 := by
  unfold localNormalBump2D
  have hle : ‖p - p₁‖ ^ 2 / r_p ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hrp) (by norm_num)]
    nlinarith [norm_nonneg (p - p₁), hrp, hp]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma localNormalBump2D_eq_zero {p₁ : Euc 2} {r_p : ℝ} (hrp : 0 < r_p)
    {p : Euc 2} (hp : r_p ≤ ‖p - p₁‖) : localNormalBump2D p₁ r_p p = 0 := by
  unfold localNormalBump2D
  have hge : 1 ≤ ‖p - p₁‖ ^ 2 / r_p ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hrp)]
    nlinarith [norm_nonneg (p - p₁), hrp, hp]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma localNormalBump2D_bounds (p₁ : Euc 2) (r_p : ℝ) (p : Euc 2) :
    0 ≤ localNormalBump2D p₁ r_p p ∧ localNormalBump2D p₁ r_p p ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Local `x₀`-shift diffeomorphism of `Euc4`: `(x₀, s, y, x₃) ↦ (x₀ + η₀ * localNormalBump2D p₁ r_p (s, y), s, y, x₃)`. -/
def localNormalShift4D (p₁ : Euc 2) (r_p η₀ : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0 + η₀ * localNormalBump2D p₁ r_p (WithLp.toLp 2 ![z 1, z 2]), z 1, z 2, z 3]

lemma localNormalShift4D_contDiff (p₁ : Euc 2) (r_p η₀ : ℝ) : ContDiff ℝ ∞ (localNormalShift4D p₁ r_p η₀) := by
  have hz0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have h12 : ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2 ![z 1, z 2]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k; exact hz1; exact hz2
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hz0.add (contDiff_const.mul ((localNormalBump2D_contDiff p₁ r_p).comp h12))
  · exact hz1
  · exact hz2
  · exact hz3

lemma localNormalShift4D_comp_neg (p₁ : Euc 2) (r_p η₀ : ℝ) (z : Euc4) :
    localNormalShift4D p₁ r_p (-η₀) (localNormalShift4D p₁ r_p η₀ z) = z := by
  ext k; fin_cases k <;> simp [localNormalShift4D]

lemma localNormalShift4D_bijective_fderiv (p₁ : Euc 2) (r_p η₀ : ℝ) (z : Euc4) :
    Function.Bijective (fderiv ℝ (localNormalShift4D p₁ r_p η₀) z) := by
  have hcomp : localNormalShift4D p₁ r_p (-η₀) ∘ localNormalShift4D p₁ r_p η₀ = id :=
    funext (localNormalShift4D_comp_neg p₁ r_p η₀)
  have h1 := (((localNormalShift4D_contDiff p₁ r_p (-η₀)).differentiable (by simp) _).hasFDerivAt.comp z
    ((localNormalShift4D_contDiff p₁ r_p η₀).differentiable (by simp) z).hasFDerivAt).fderiv
  rw [hcomp, fderiv_id] at h1
  have hinj : Function.Injective (fderiv ℝ (localNormalShift4D p₁ r_p η₀) z) := fun a b hEq => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h1
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [ha, hb, hEq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Bundle of invariant properties maintained during triple-point elimination on a framed Whitney disc. -/
structure CleanWhitneyState
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (m : ℤ) (r_W r_top : ℝ) (Φ_col : Euc4 → M) (K_disj : Set M)
    {N_ext : ℕ} (extSurf : Fin N_ext → Euc 2 → M) (extDom : Fin N_ext → Set (Euc 2)) where
  rW_pos : 0 < r_W
  rtop_pos : 0 < r_top
  rtop_le : r_top ≤ r_W
  rtop_lt : r_top < 1 / 4
  Ψ_W : Euc4 → M
  sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W parabLens4D)
  bij : ∀ z ∈ Metric.thickening r_W parabLens4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z)
  eq_top : ∀ z ∈ Metric.thickening r_top parabLensBdry4D, Ψ_W z = Φ_col (topTwistDiffeo m z)
  img_sub : Set M
  img_in : Ψ_W '' Metric.thickening r_W parabLens4D ⊆ img_sub
  disj_K : ∀ p ∈ parabLens2D, Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_disj
  F_disj_int : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + r_top / 8 → |q 1| ≤ r_top / 8 →
    Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ≠ Φ_col (parabSheetF q)
  self_tr : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q →
    IsManifoldTransverseAt 4
      (fun u : Euc 2 => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), u 0, u 1, 0]))
      (fun u : Euc 2 => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), u 0, u 1, 0])) p q
  dp_fin : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
    Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.1 0, pq.1 1, 0]) = Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.2 0, pq.2 1, 0])}.Finite
  dp_int : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q →
    Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = Ψ_W (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) →
    p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D
  ext_int : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ extDom j,
    Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = extSurf j y → p ∈ parabLensInt2D
  ext_dom_int : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ extDom j,
    Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = extSurf j y → y ∈ interior (extDom j)
  ext_tr : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ extDom j,
    IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), u 0, u 1, 0])) (extSurf j) p y
  ext_fin : ∀ j, {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧ py.2 ∈ extDom j ∧
    Ψ_W (WithLp.toLp 2 ![(0 : ℝ), py.1 0, py.1 1, 0]) = extSurf j py.2}.Finite
  ext_no_dp_on_W : ∀ j₁ j₂, ∀ y₁ ∈ extDom j₁, ∀ y₂ ∈ extDom j₂,
    (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → extSurf j₁ y₁ = extSurf j₂ y₂ →
    ∀ p ∈ parabLens2D, Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ≠ extSurf j₁ y₁

/-- Bad set of `p ∈ parabLens2D` participating in a triple point (either `≥ 3` branches of `wCore`
or `≥ 2` branches of `wCore` plus an `extSurf` branch). -/
def CleanWhitneyState.tripleSet
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {r_W r_top : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom) : Set (Euc 2) :=
  {p ∈ parabLens2D |
    (∃ q₁ ∈ parabLens2D, ∃ q₂ ∈ parabLens2D, p ≠ q₁ ∧ p ≠ q₂ ∧ q₁ ≠ q₂ ∧
      S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), q₁ 0, q₁ 1, 0]) ∧
      S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), q₂ 0, q₂ 1, 0])) ∨
    (∃ q ∈ parabLens2D, p ≠ q ∧
      S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) ∧
      ∃ j, ∃ y ∈ extDom j, S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = extSurf j y)}

lemma CleanWhitneyState.tripleSet_finite
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {r_W r_top : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom) :
    S.tripleSet.Finite := by
  refine (S.dp_fin.image Prod.fst).subset ?_
  rintro p ⟨hpL, ⟨q₁, hq₁L, _, _, hne, _, _, hEq, _⟩ | ⟨q, hqL, hne, hEq, _⟩⟩
  · exact ⟨(p, q₁), ⟨hpL, hq₁L, hne, hEq⟩, rfl⟩
  · exact ⟨(p, q), ⟨hpL, hqL, hne, hEq⟩, rfl⟩

set_option maxHeartbeats 1200000 in
/-- Single-point triple-point splitting step: pushes ONE interior point `p₁ ∈ S.tripleSet` by
`localNormalShift4D p₁ r_p η₀` (`η₀ > 0` tiny), strictly decreasing `S.tripleSet.ncard`! -/
lemma CleanWhitneyState.split_one_triple_point
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {r_W r_top : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (hK_cl : IsClosed K_disj)
    (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    (hext_cpt : ∀ j, IsCompact (extDom j))
    (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom)
    {p₁ : Euc 2} (hp₁ : p₁ ∈ S.tripleSet) :
    ∃ (r_W' r_top' : ℝ) (S' : CleanWhitneyState m r_W' r_top' Φ_col K_disj extSurf extDom),
      r_top' ≤ r_top ∧ S'.img_sub = S.img_sub ∧
      S'.tripleSet.ncard < S.tripleSet.ncard := by
  classical
  let wCore : Euc 2 → M := fun p => S.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  have hp₁_int : p₁ ∈ parabLensInt2D := by
    rcases hp₁.2 with ⟨q₁, hq₁L, _, _, hne, _, _, hEq, _⟩ | ⟨q, hqL, hne, hEq, _⟩
    · exact (S.dp_int p₁ hp₁.1 q₁ hq₁L hne hEq).1
    · exact (S.dp_int p₁ hp₁.1 q hqL hne hEq).1
  -- All OTHER `wCore` branches and `extSurf` branches hitting `wCore p₁`!
  let Q_other : Set (Euc 2) := {q ∈ parabLens2D | q ≠ p₁ ∧ wCore q = wCore p₁}
  have hQo_fin : Q_other.Finite := (S.dp_fin.image Prod.snd).subset fun q hq =>
    ⟨(p₁, q), ⟨hp₁.1, hq.1, hq.2.1.symm, hq.2.2.symm⟩, rfl⟩
  let Q_fin : Finset (Euc 2) := hQo_fin.toFinset
  let E_other : Set (Σ j : Fin N_ext, Euc 2) := {jy | jy.2 ∈ extDom jy.1 ∧ extSurf jy.1 jy.2 = wCore p₁}
  have hEo_fin : E_other.Finite := by
    have hsub : E_other ⊆ ⋃ j : Fin N_ext, (fun y : Euc 2 => (⟨j, y⟩ : Σ j : Fin N_ext, Euc 2)) ''
        (Prod.snd '' {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧ py.2 ∈ extDom j ∧ wCore py.1 = extSurf j py.2}) := by
      rintro ⟨j, y⟩ ⟨hy, hEq⟩
      exact Set.mem_iUnion.mpr ⟨j, y, ⟨(p₁, y), ⟨hp₁.1, hy, hEq.symm⟩, rfl⟩, rfl⟩
    exact (Set.finite_iUnion fun j => ((S.ext_fin j).image Prod.snd).image _).subset hsub
  let E_fin : Finset (Σ j : Fin N_ext, Euc 2) := hEo_fin.toFinset
  -- Also collect ALL double points of `wCore` and ALL external intersections of `wCore` (`≠ p₁`) to avoid in `ball p₁ (2 * r_p)`!
  let P_spec : Set (Euc 2) := (Prod.fst '' {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      pq.1 ≠ pq.2 ∧ wCore pq.1 = wCore pq.2}) ∪
      (⋃ j : Fin N_ext, Prod.fst '' {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧ py.2 ∈ extDom j ∧ wCore py.1 = extSurf j py.2})
  have hPspec_fin : P_spec.Finite := (S.dp_fin.image Prod.fst).union (Set.finite_iUnion fun j => (S.ext_fin j).image Prod.fst)
  -- Local chart `e_loc` around `z₁ = (0, p₁ 0, p₁ 1, 0)`!
  let z₁ : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p₁ 0, p₁ 1, 0]
  have hz₁_th : z₁ ∈ Metric.thickening r_W parabLens4D :=
    Metric.self_subset_thickening S.rW_pos parabLens4D ⟨rfl, rfl, hp₁.1.1, hp₁.1.2.1, hp₁.1.2.2⟩
  obtain ⟨W_loc, hWloc_open, hz₁_W, hWloc_sub, hWloc_inj⟩ :=
    exists_open_nhds_injOn_of_bij_fderiv_4d Metric.isOpen_thickening S.sm hz₁_th (S.bij z₁ hz₁_th)
  obtain ⟨r_loc, hrloc_pos, hrloc_sub⟩ := Metric.isOpen_iff.mp hWloc_open z₁ hz₁_W
  have hball_th : Metric.ball z₁ r_loc ⊆ Metric.thickening r_W parabLens4D := hrloc_sub.trans hWloc_sub
  have hball_inj : Set.InjOn S.Ψ_W (Metric.ball z₁ r_loc) := hWloc_inj.mono hrloc_sub
  obtain ⟨e_loc, heloc_max, heloc_src, heloc_tgt, heloc_symm, heloc_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball
      (S.sm.mono hball_th) hball_inj (fun z hz => S.bij z (hball_th hz))
  -- For every branch `b ∈ Q_fin ⊕ E_fin`, extract local `(0, 3)` graph in `e_loc` AND pairwise isolation!
  let BType := {q // q ∈ Q_fin} ⊕ {jy // jy ∈ E_fin}
  haveI : Fintype BType := inferInstance
  let bMap : BType → Euc 2 → M := Sum.elim (fun _ => wCore) (fun jy => extSurf jy.1.1)
  let bPt : BType → Euc 2 := Sum.elim (fun q => q.1) (fun jy => jy.1.2)
  have hb_eq : ∀ b : BType, bMap b (bPt b) = wCore p₁ := by
    rintro (⟨q, hq⟩ | ⟨⟨j, y⟩, hjy⟩)
    · exact (hQo_fin.mem_toFinset.mp hq).2.2
    · exact (hEo_fin.mem_toFinset.mp hjy).2
  have hb_sm : ∀ b : BType, ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (bMap b) (bPt b) := by
    have hcore_in : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)).contMDiff
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    rintro (⟨q, hq⟩ | ⟨⟨j, y⟩, hjy⟩)
    · have hqL := (hQo_fin.mem_toFinset.mp hq).1
      exact (S.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening S.rW_pos parabLens4D ⟨rfl, rfl, hqL.1, hqL.2.1, hqL.2.2⟩))).comp q hcore_in.contMDiffAt
    · exact (hext_sm j).contMDiffAt
  have hb_tr_p1 : ∀ b : BType, IsManifoldTransverseAt 4 wCore (bMap b) p₁ (bPt b) := by
    rintro (⟨q, hq⟩ | ⟨⟨j, y⟩, hjy⟩)
    · have hq' := hQo_fin.mem_toFinset.mp hq
      exact S.self_tr p₁ hp₁.1 q hq'.1 hq'.2.1.symm
    · have hjy' := hEo_fin.mem_toFinset.mp hjy
      exact S.ext_tr j p₁ hp₁.1 y hjy'.1
  have hb_tr_pair : ∀ b₁ b₂ : BType, b₁ ≠ b₂ → IsManifoldTransverseAt 4 (bMap b₁) (bMap b₂) (bPt b₁) (bPt b₂) := by
    intro b₁ b₂ hne
    rcases b₁ with ⟨q₁, hq₁⟩ | ⟨⟨j₁, y₁⟩, hjy₁⟩ <;> rcases b₂ with ⟨q₂, hq₂⟩ | ⟨⟨j₂, y₂⟩, hjy₂⟩
    · have hq1' := hQo_fin.mem_toFinset.mp hq₁
      have hq2' := hQo_fin.mem_toFinset.mp hq₂
      exact S.self_tr q₁ hq1'.1 q₂ hq2'.1 (fun h => hne (by subst h; rfl))
    · have hq1' := hQo_fin.mem_toFinset.mp hq₁
      have hj2' := hEo_fin.mem_toFinset.mp hjy₂
      exact S.ext_tr j₂ q₁ hq1'.1 y₂ hj2'.1
    · have hj1' := hEo_fin.mem_toFinset.mp hjy₁
      have hq2' := hQo_fin.mem_toFinset.mp hq₂
      intro hEq
      change extSurf j₁ y₁ = wCore q₂ at hEq
      have h := S.ext_tr j₁ q₂ hq2'.1 y₁ hj1'.1 hEq.symm
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (extSurf j₁ y₁) ∘ extSurf j₁) y₁).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (extSurf j₁ y₁) ∘ wCore) q₂).toLinearMap = ⊤
      rw [hEq, sup_comm]; exact h
    · exfalso
      have hj1' := hEo_fin.mem_toFinset.mp hjy₁
      have hj2' := hEo_fin.mem_toFinset.mp hjy₂
      have hne' : j₁ ≠ j₂ ∨ y₁ ≠ y₂ := by
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨rfl, rfl⟩; exact hne rfl
      exact S.ext_no_dp_on_W j₁ j₂ y₁ hj1'.1 y₂ hj2'.1 hne' (hj1'.2.trans hj2'.2.symm) p₁ hp₁.1 hj1'.2.symm
  -- Extract local `(0, 3)` graph `u_inv b` for each `b : BType`, and pairwise isolation radius `r_iso b₁ b₂`!
  have hwp1_src : wCore p₁ ∈ e_loc.source := by rw [heloc_src]; exact ⟨z₁, Metric.mem_ball_self hrloc_pos, rfl⟩
  have hwCore_p1_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ wCore p₁ := by
    have hcore_in : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)).contMDiff
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    exact (S.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz₁_th)).comp p₁ hcore_in.contMDiffAt
  have hb_graph : ∀ b : BType, ∃ (r_u r_v : ℝ) (u_inv : Euc 2 → Euc 2),
      0 < r_u ∧ 0 < r_v ∧
      (∀ u ∈ Metric.closedBall (bPt b) r_u, bMap b u ∈ e_loc.source) ∧
      ContDiffOn ℝ ∞ u_inv (Metric.ball (0 : Euc 2) r_v) ∧
      u_inv 0 = bPt b ∧
      (∀ v ∈ Metric.ball (0 : Euc 2) r_v, u_inv v ∈ Metric.ball (bPt b) r_u) ∧
      (∀ v ∈ Metric.ball (0 : Euc 2) r_v, (e_loc (bMap b (u_inv v))) 0 = v 0 ∧ (e_loc (bMap b (u_inv v))) 3 = v 1) ∧
      (∀ u ∈ Metric.closedBall (bPt b) r_u,
        WithLp.toLp 2 ![(e_loc (bMap b u)) 0, (e_loc (bMap b u)) 3] ∈ Metric.ball (0 : Euc 2) r_v →
        u_inv (WithLp.toLp 2 ![(e_loc (bMap b u)) 0, (e_loc (bMap b u)) 3]) = u) := fun b => by
    have hsrc_b : bMap b (bPt b) ∈ e_loc.source := (hb_eq b).symm ▸ hwp1_src
    obtain ⟨r_s, hrs_pos, hrs_sub⟩ := Metric.mem_nhds_iff.mp
      ((hb_sm b).continuousAt.preimage_mem_nhds (e_loc.open_source.mem_nhds hsrc_b))
    have hUb_ex : ∃ U_b : Set (Euc 2), IsOpen U_b ∧ bPt b ∈ U_b ∧ ContDiffOn ℝ ∞ (e_loc ∘ bMap b) U_b := by
      cases b with
      | inl q =>
        let inc : Euc 2 → Euc4 := fun p => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
        have hinc_cd : ContDiff ℝ ∞ inc := by
          refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
          fin_cases k; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
        let U_W : Set (Euc 2) := inc ⁻¹' Metric.thickening r_W parabLens4D
        have hUW_open : IsOpen U_W := Metric.isOpen_thickening.preimage hinc_cd.continuous
        have hw_on : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ wCore U_W :=
          S.sm.comp hinc_cd.contMDiff.contMDiffOn fun _ hu => hu
        have hq_UW : q.1 ∈ U_W :=
          Metric.self_subset_thickening S.rW_pos parabLens4D
            ⟨rfl, rfl, (hQo_fin.mem_toFinset.mp q.2).1.1, (hQo_fin.mem_toFinset.mp q.2).1.2.1, (hQo_fin.mem_toFinset.mp q.2).1.2.2⟩
        refine ⟨U_W ∩ wCore ⁻¹' e_loc.source, hw_on.continuousOn.isOpen_inter_preimage hUW_open e_loc.open_source,
          ⟨hq_UW, hsrc_b⟩, contMDiffOn_iff_contDiffOn.mp <|
            (contMDiffOn_of_mem_maximalAtlas heloc_max).comp (hw_on.mono Set.inter_subset_left) fun _ hu => hu.2⟩
      | inr jy =>
        refine ⟨extSurf jy.1.1 ⁻¹' e_loc.source, e_loc.open_source.preimage (hext_sm jy.1.1).continuous, hsrc_b,
          contMDiffOn_iff_contDiffOn.mp <|
            (contMDiffOn_of_mem_maximalAtlas heloc_max).comp (hext_sm jy.1.1).contMDiffOn fun _ hu => hu⟩
    obtain ⟨U_b, hUb_open, hbPt_Ub, hSloc_cd_on⟩ := hUb_ex
    have hSloc_cd : ContDiffAt ℝ ∞ (e_loc ∘ bMap b) (bPt b) := hSloc_cd_on.contDiffAt (hUb_open.mem_nhds hbPt_Ub)
    have htr_b := transverse_in_chart_of_IsManifoldTransverseAt hwCore_p1_sm (hb_sm b) (hb_eq b).symm (hb_tr_p1 b)
      heloc_max hwp1_src (T := id) (x' := p₁) rfl contDiffAt_id (by rw [fderiv_id]; exact Function.bijective_id)
    have hw_ev : (e_loc ∘ wCore ∘ id) =ᶠ[𝓝 p₁] (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      have hcont : Continuous (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        have hcd : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
          refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
          fin_cases k
          · exact contDiff_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
          · exact contDiff_const
        exact hcd.continuous
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrloc_pos))] with p hp
      exact heloc_apply _ hp
    rw [hw_ev.fderiv_eq] at htr_b
    let π : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![(e_loc (bMap b u)) 0, (e_loc (bMap b u)) 3]
    have hπ_cd_on : ContDiffOn ℝ ∞ π U_b := by
      have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on
      have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun k => by fin_cases k; exact h0; exact h3)
    have hπ_0 : π (bPt b) = 0 := by
      have hval : e_loc (bMap b (bPt b)) = z₁ := by rw [hb_eq b]; exact heloc_apply z₁ (Metric.mem_ball_self hrloc_pos)
      ext i; fin_cases i <;> simp [π, hval, z₁]
    have hπ_bij : Function.Bijective (fderiv ℝ π (bPt b)) :=
      bijective_proj03_of_transverse_12 (hSloc_cd.differentiableAt (by simp)) htr_b
    obtain ⟨r_u, r_v, u_inv, hru_pos, hru_le, hrv_pos, huinv_cd, huinv_0, huinv_maps, huinv_right,
      huinv_left, _, _, _⟩ :=
      exists_local_inverse_2d_with_const_det_sign (half_pos hrs_pos) hUb_open hbPt_Ub hπ_cd_on hπ_0 hπ_bij
    refine ⟨r_u, r_v, u_inv, hru_pos, hrv_pos, fun u hu => hrs_sub (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (lt_of_le_of_lt hru_le (half_lt_self hrs_pos)))),
      huinv_cd, huinv_0, huinv_maps, fun v hv => ⟨congrArg (fun w : Euc 2 => w 0) (huinv_right v hv),
        congrArg (fun w : Euc 2 => w 1) (huinv_right v hv)⟩, huinv_left⟩
  choose r_u_b r_v_b u_inv_b hrub_pos hrvb_pos hb_src huinv_cd huinv_0 huinv_maps huinv_right huinv_left using hb_graph
  -- Pairwise isolation radius `r_iso` so `bMap b₁ u₁ = bMap b₂ u₂` near `(bPt b₁, bPt b₂)` forces `u₁ = bPt b₁ ∧ u₂ = bPt b₂`!
  have hb_iso : ∀ b₁ b₂ : BType, b₁ ≠ b₂ → ∃ r > 0, ∀ u₁ ∈ Metric.ball (bPt b₁) r, ∀ u₂ ∈ Metric.ball (bPt b₂) r,
      bMap b₁ u₁ = bMap b₂ u₂ → u₁ = bPt b₁ ∧ u₂ = bPt b₂ := fun b₁ b₂ hne => by
    have hsrc1 : bMap b₁ (bPt b₁) ∈ e_loc.source := (hb_eq b₁).symm ▸ hwp1_src
    have hsrc2 : bMap b₂ (bPt b₂) ∈ e_loc.source := (hb_eq b₂).symm ▸ hwp1_src
    have hcd1 : ContDiffAt ℝ ∞ (e_loc ∘ bMap b₁) (bPt b₁) := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heloc_max).contMDiffAt (e_loc.open_source.mem_nhds hsrc1)).comp (bPt b₁) (hb_sm b₁)
    have hcd2 : ContDiffAt ℝ ∞ (e_loc ∘ bMap b₂) (bPt b₂) := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas heloc_max).contMDiffAt (e_loc.open_source.mem_nhds hsrc2)).comp (bPt b₂) (hb_sm b₂)
    have htr12 := transverse_in_chart_of_IsManifoldTransverseAt (hb_sm b₁) (hb_sm b₂) ((hb_eq b₁).trans (hb_eq b₂).symm)
      (hb_tr_pair b₁ b₂ hne) heloc_max hsrc1 (T := id) (x' := bPt b₁) rfl contDiffAt_id
      (by rw [fderiv_id]; exact Function.bijective_id)
    obtain ⟨r_i, hri_pos, hri_prop⟩ := isolated_transverse_intersection_euc4 hcd1 hcd2
      (congrArg e_loc ((hb_eq b₁).trans (hb_eq b₂).symm)) htr12
    exact ⟨min r_i (min (r_u_b b₁) (r_u_b b₂)), lt_min hri_pos (lt_min (hrub_pos b₁) (hrub_pos b₂)),
      fun u₁ hu₁ u₂ hu₂ hEq => hri_prop u₁ (Metric.ball_subset_ball (min_le_left _ _) hu₁)
        u₂ (Metric.ball_subset_ball (min_le_left _ _) hu₂) (congrArg e_loc hEq)⟩
  -- Pick tiny `r_p > 0` so `closedBall p₁ r_p ⊂ parabLensInt2D`, `ball p₁ r_p` avoids all `P_spec \ {p₁}`,
  -- avoids all `closedBall (bPt b) r_u_b'` for `b = Sum.inl q`, and `z ∈ ball z₁ r_loc` for `‖p - p₁‖ ≤ r_p`!
  obtain ⟨r_int, hrint_pos, hrint_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p₁ hp₁_int
  let S_other_p : Finset (Euc 2) := (hPspec_fin.toFinset).erase p₁
  have hS_dist : ∃ d_p > 0, ∀ q ∈ S_other_p, d_p ≤ ‖q - p₁‖ := by
    by_cases hne : S_other_p.Nonempty
    · refine ⟨(S_other_p.image fun q => ‖q - p₁‖).min' (hne.image _), ?_, fun q hq =>
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)⟩
      change 0 < _
      rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
      exact norm_sub_pos_iff.mpr (Finset.ne_of_mem_erase hq)
    · exact ⟨1, zero_lt_one, fun q hq => absurd ⟨q, hq⟩ hne⟩
  obtain ⟨d_p, hdp_pos, hdp_sep⟩ := hS_dist
  -- Shrink `r_u_b` into `r_u_use b` so `closedBall (bPt (Sum.inl q)) (r_u_use _)` are pairwise disjoint and disjoint from `closedBall p₁ r_p`,
  -- AND inside every `r_iso` ball!
  have hru_use_ex : ∃ r_u_use : BType → ℝ,
      (∀ b, 0 < r_u_use b ∧ r_u_use b ≤ r_u_b b) ∧
      (∀ (q : {q // q ∈ Q_fin}), Metric.closedBall q.1 (r_u_use (Sum.inl q)) ⊆ parabLensInt2D) ∧
      (∀ (jy : {jy // jy ∈ E_fin}), Metric.closedBall jy.1.2 (r_u_use (Sum.inr jy)) ⊆ interior (extDom jy.1.1)) ∧
      (∀ b₁ b₂ : BType, b₁ ≠ b₂ → ∀ u₁ ∈ Metric.closedBall (bPt b₁) (r_u_use b₁),
        ∀ u₂ ∈ Metric.closedBall (bPt b₂) (r_u_use b₂), bMap b₁ u₁ = bMap b₂ u₂ → u₁ = bPt b₁ ∧ u₂ = bPt b₂) ∧
      (∀ q : {q // q ∈ Q_fin}, r_u_use (Sum.inl q) < ‖q.1 - p₁‖ / 4) := by
    have hq_int : ∀ q : {q // q ∈ Q_fin}, ∃ d > 0, Metric.closedBall q.1 d ⊆ parabLensInt2D := fun q => by
      have hq' := hQo_fin.mem_toFinset.mp q.2
      have hqint := (S.dp_int p₁ hp₁.1 q.1 hq'.1 hq'.2.1.symm hq'.2.2.symm).2
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D q.1 hqint
      exact ⟨δ / 2, half_pos hδ_pos, (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub⟩
    have hjy_int : ∀ jy : {jy // jy ∈ E_fin}, ∃ d > 0, Metric.closedBall jy.1.2 d ⊆ interior (extDom jy.1.1) := fun jy => by
      have hjy' := hEo_fin.mem_toFinset.mp jy.2
      have hint := S.ext_dom_int jy.1.1 p₁ hp₁.1 jy.1.2 hjy'.1 hjy'.2.symm
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior jy.1.2 hint
      exact ⟨δ / 2, half_pos hδ_pos, (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub⟩
    let isoRad : BType → BType → ℝ := fun b₁ b₂ =>
      if h : b₁ ≠ b₂ then (hb_iso b₁ b₂ h).choose / 2 else 1
    have hiso_pos : ∀ b₁ b₂, 0 < isoRad b₁ b₂ := fun b₁ b₂ => by
      by_cases h : b₁ ≠ b₂
      · simp only [isoRad, dite_eq_left h]; exact half_pos (hb_iso b₁ b₂ h).choose_spec.1
      · simp only [isoRad, dite_eq_right h]; exact zero_lt_one
    let r_u_use : BType → ℝ := fun b =>
      let hneB : (Finset.univ : Finset BType).Nonempty := ⟨b, Finset.mem_univ b⟩
      let r1 := min (r_u_b b) ((Finset.univ.image (isoRad b)).min' (hneB.image _))
      let r2 := min r1 ((Finset.univ.image (fun b' => isoRad b' b)).min' (hneB.image _))
      match b with
      | Sum.inl q => min r2 (min (hq_int q).choose (‖q.1 - p₁‖ / 8))
      | Sum.inr jy => min r2 (hjy_int jy).choose
    have hruu_pos : ∀ b, 0 < r_u_use b := fun b => by
      have hneB : (Finset.univ : Finset BType).Nonempty := ⟨b, Finset.mem_univ b⟩
      have h1 : 0 < (Finset.univ.image (isoRad b)).min' (hneB.image _) := by
        rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨b', _, rfl⟩; exact hiso_pos b b'
      have h2 : 0 < (Finset.univ.image (fun b' => isoRad b' b)).min' (hneB.image _) := by
        rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨b', _, rfl⟩; exact hiso_pos b' b
      cases b with
      | inl q =>
        have hqne : q.1 ≠ p₁ := (hQo_fin.mem_toFinset.mp q.2).2.1
        exact lt_min (lt_min (lt_min (hrub_pos _) h1) h2) (lt_min (hq_int q).choose_spec.1 (by have := norm_sub_pos_iff.mpr hqne; positivity))
      | inr jy => exact lt_min (lt_min (lt_min (hrub_pos _) h1) h2) (hjy_int jy).choose_spec.1
    refine ⟨r_u_use, fun b => ⟨hruu_pos b, ?_⟩, fun q => ?_, fun jy => ?_, fun b₁ b₂ hne u₁ hu₁ u₂ hu₂ hEq => ?_, fun q => ?_⟩
    · cases b with
      | inl q => exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      | inr jy => exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    · exact (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _))).trans (hq_int q).choose_spec.2
    · exact (Metric.closedBall_subset_closedBall (min_le_right _ _)).trans (hjy_int jy).choose_spec.2
    · have h1 : r_u_use b₁ < (hb_iso b₁ b₂ hne).choose := by
        have hle : r_u_use b₁ ≤ isoRad b₁ b₂ := by
          have hneB1 : (Finset.univ : Finset BType).Nonempty := ⟨b₁, Finset.mem_univ b₁⟩
          have hm : isoRad b₁ b₂ ∈ Finset.univ.image (isoRad b₁) := Finset.mem_image.mpr ⟨b₂, Finset.mem_univ _, rfl⟩
          have hle1 : (Finset.univ.image (isoRad b₁)).min' (hneB1.image _) ≤ isoRad b₁ b₂ := Finset.min'_le _ _ hm
          cases b₁ with
          | inl q => exact (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans hle1
          | inr jy => exact (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)).trans hle1
        dsimp only [isoRad] at hle; rw [dite_eq_left hne] at hle
        linarith [(hb_iso b₁ b₂ hne).choose_spec.1]
      have h2 : r_u_use b₂ < (hb_iso b₁ b₂ hne).choose := by
        have hle : r_u_use b₂ ≤ isoRad b₁ b₂ := by
          have hneB2 : (Finset.univ : Finset BType).Nonempty := ⟨b₂, Finset.mem_univ b₂⟩
          have hm : isoRad b₁ b₂ ∈ Finset.univ.image (fun b' => isoRad b' b₂) := Finset.mem_image.mpr ⟨b₁, Finset.mem_univ _, rfl⟩
          have hle1 : (Finset.univ.image (fun b' => isoRad b' b₂)).min' (hneB2.image _) ≤ isoRad b₁ b₂ := Finset.min'_le _ _ hm
          cases b₂ with
          | inl q => exact ((min_le_left _ _).trans (min_le_right _ _)).trans hle1
          | inr jy => exact ((min_le_left _ _).trans (min_le_right _ _)).trans hle1
        dsimp only [isoRad] at hle; rw [dite_eq_left hne] at hle
        linarith [(hb_iso b₁ b₂ hne).choose_spec.1]
      exact (hb_iso b₁ b₂ hne).choose_spec.2 u₁ (Metric.closedBall_subset_ball h1 hu₁)
        u₂ (Metric.closedBall_subset_ball h2 hu₂) hEq
    · have hqne : q.1 ≠ p₁ := (hQo_fin.mem_toFinset.mp q.2).2.1
      have hle : r_u_use (Sum.inl q) ≤ ‖q.1 - p₁‖ / 8 := (min_le_right _ _).trans (min_le_right _ _)
      have hpos := norm_sub_pos_iff.mpr hqne; linarith
  obtain ⟨r_u_use, hruu_bds, hruu_int, hruu_eint, hruu_iso, hruu_sep_p1⟩ := hru_use_ex
  -- Pick `r_p > 0` small enough!
  let r_p : ℝ := min (min (r_int / 4) (d_p / 4)) (min (r_loc / 4) (r_W / 8))
  have hrp_pos : 0 < r_p := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by linarith [S.rW_pos]))
  have hrp_int : Metric.closedBall p₁ r_p ⊆ parabLensInt2D :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))).trans hrint_sub
  have hrp_dist_bdry : ∃ d_cl > 0, Metric.thickening d_cl (Metric.closedBall p₁ r_p) ⊆ parabLensInt2D :=
    (isCompact_closedBall p₁ r_p).exists_thickening_subset_open isOpen_parabLensInt2D hrp_int
  obtain ⟨d_cl, hdcl_pos, hdcl_sub⟩ := hrp_dist_bdry
  have hrp_disj_Qo : ∀ q : {q // q ∈ Q_fin}, Disjoint (Metric.closedBall p₁ r_p) (Metric.closedBall q.1 (r_u_use (Sum.inl q))) := by
    intro q
    rw [Set.disjoint_left]; intro x hx1 hx2
    have hq_mem : q.1 ∈ S_other_p := Finset.mem_erase.mpr ⟨(hQo_fin.mem_toFinset.mp q.2).2.1,
      hPspec_fin.mem_toFinset.mpr (Or.inl ⟨(q.1, p₁), ⟨(hQo_fin.mem_toFinset.mp q.2).1, hp₁.1,
        (hQo_fin.mem_toFinset.mp q.2).2.1, (hQo_fin.mem_toFinset.mp q.2).2.2⟩, rfl⟩)⟩
    have hdp_le : d_p ≤ ‖q.1 - p₁‖ := hdp_sep q.1 hq_mem
    have h1 : ‖x - p₁‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx1
    have h2 : ‖x - q.1‖ ≤ r_u_use (Sum.inl q) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx2
    have htri : ‖q.1 - p₁‖ ≤ ‖x - p₁‖ + ‖x - q.1‖ := by
      have : q.1 - p₁ = (x - p₁) - (x - q.1) := by abel
      rw [this]; exact norm_sub_le _ _
    have hrp_le : r_p ≤ d_p / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hruu_sep_p1 q]
  -- Compact complement sets to avoid when shifting `ball p₁ r_p`:
  -- (a) `K_W_out := parabLens2D \ (ball p₁ r_p ∪ ⋃ q ∈ Q_fin, ball q (r_u_use q))`
  -- (b) `K_E_out j := extDom j \ ⋃ jy ∈ E_fin with jy.1 = j, ball jy.2 (r_u_use jy)`
  -- (c) `K_ann := {p | r_p / 2 ≤ ‖p - p₁‖ ∧ ‖p - p₁‖ ≤ r_p}` must stay away from ALL `wCore '' (parabLens2D \ ball p₁ r_p)` and ALL `extSurf j '' extDom j`!
  -- (d) `K_disj` and `Φ_col ∘ parabSheetF '' K_F`!
  let K_W_out : Set (Euc 2) := parabLens2D \ (Metric.ball p₁ (3 / 2 * r_p) ∪ ⋃ q : {q // q ∈ Q_fin}, Metric.ball q.1 (r_u_use (Sum.inl q)))
  have hKWout_cpt : IsCompact K_W_out := isCompact_parabLens2D.diff
    (Metric.isOpen_ball.union (isOpen_iUnion fun _ => Metric.isOpen_ball))
  let K_E_out : Fin N_ext → Set (Euc 2) := fun j =>
    extDom j \ ⋃ (jy : {jy // jy ∈ E_fin}) (_ : jy.1.1 = j), Metric.ball jy.1.2 (r_u_use (Sum.inr jy))
  have hKEout_cpt : ∀ j, IsCompact (K_E_out j) := fun j =>
    (hext_cpt j).diff (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball)
  let K_F : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + r_top / 8 ∧ |q 1| ≤ r_top / 8}
  have hKF_cpt : IsCompact K_F := (isCompact_closedBall (0 : Euc 2) (2 + r_top)).of_isClosed_subset
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
    (fun q hq => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : q 0 ^ 2 ≤ (1 + r_top / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1, S.rtop_pos]
      have h1 : q 1 ^ 2 ≤ (r_top / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq.2, S.rtop_pos]
      nlinarith [norm_nonneg q, S.rtop_pos])
  have hwCore_cont : ContinuousOn wCore parabLens2D := by
    have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    exact S.sm.continuousOn.comp h1.continuous.continuousOn fun p hp =>
      Metric.self_subset_thickening S.rW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩
  have hF_in_th : ∀ q ∈ K_F, parabSheetF q ∈ Metric.thickening r_top parabLensBdry4D := fun q hq => by
    let s_cl : ℝ := max (-1) (min 1 (q 0))
    have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hscl_diff : |q 0 - s_cl| ≤ r_top / 8 := by
      rcases abs_le.mp hq.1 with ⟨hlo, hhi⟩
      by_cases h1 : q 0 ≤ -1
      · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this, abs_of_nonpos (by linarith)]; linarith
      · by_cases h2 : 1 ≤ q 0
        · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this, abs_of_nonneg (by linarith)]; linarith
        · push Not at h1 h2
          have : s_cl = q 0 := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
          rw [this, sub_self, abs_zero]; linarith [S.rtop_pos]
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0], ⟨rfl, rfl, hscl_abs, Or.inl rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]‖ ^ 2 =
        (q 0 - s_cl) ^ 2 + (q 0 ^ 2 - s_cl ^ 2) ^ 2 + q 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [parabSheetF, Real.norm_eq_abs, sq_abs]
    have hsum : |q 0 + s_cl| ≤ 3 := (abs_add_le (q 0) s_cl).trans (by linarith [hq.1, hscl_abs, S.rtop_lt])
    have hsqd : |q 0 ^ 2 - s_cl ^ 2| ≤ 3 * (r_top / 8) := by
      rw [show q 0 ^ 2 - s_cl ^ 2 = (q 0 + s_cl) * (q 0 - s_cl) by ring, abs_mul]
      exact mul_le_mul hsum hscl_diff (abs_nonneg _) (by norm_num)
    have h0' : (q 0 - s_cl) ^ 2 ≤ (r_top / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0 - s_cl), hscl_diff, S.rtop_pos]
    have h1' : (q 0 ^ 2 - s_cl ^ 2) ^ 2 ≤ (3 * (r_top / 8)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0 ^ 2 - s_cl ^ 2), hsqd, S.rtop_pos]
    have h2' : q 1 ^ 2 ≤ (r_top / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq.2, S.rtop_pos]
    nlinarith [norm_nonneg (parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]), S.rtop_pos]
  have hF_eq_Ψ : ∀ q ∈ K_F, Φ_col (parabSheetF q) = S.Ψ_W (parabSheetF q) := fun q hq => by
    rw [S.eq_top _ (hF_in_th q hq)]
    have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    congr 1; rw [hq_eq]; exact (topTwistDiffeo_fixes_parabSheetF m (q 0) (q 1)).symm
  have hKF_img_cl : IsClosed ((Φ_col ∘ parabSheetF) '' K_F) := by
    have hcont : ContinuousOn (Φ_col ∘ parabSheetF) K_F := by
      refine (S.sm.continuousOn.comp parabSheetF_contDiff.continuous.continuousOn fun q hq => ?_).congr (fun q hq => hF_eq_Ψ q hq)
      have hbdry_sub : parabLensBdry4D ⊆ parabLens4D := fun x hx =>
        ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.elim (fun h => h.symm.le) (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]),
          hx.2.2.2.elim (fun h => by rw [h]; nlinarith [sq_abs (x 1), abs_nonneg (x 1), hx.2.2.1]) (fun h => h.le)⟩
      exact Metric.thickening_mono S.rtop_le _ (Metric.thickening_subset_of_subset r_top hbdry_sub
        (hF_in_th q hq))
    exact (hKF_cpt.image_of_continuousOn hcont).isClosed
  -- Closed bad set `K_avoid_ball` disjoint from `wCore '' closedBall p₁ r_p`:
  -- `K_disj ∪ (Φ_col ∘ parabSheetF) '' K_F ∪ wCore '' K_W_out ∪ ⋃ j, extSurf j '' K_E_out j`!
  let K_avoid_ball : Set M := K_disj ∪ (Φ_col ∘ parabSheetF) '' K_F ∪ wCore '' K_W_out ∪
    ⋃ j : Fin N_ext, extSurf j '' K_E_out j
  have hKavoid_cl : IsClosed K_avoid_ball :=
    ((hK_cl.union hKF_img_cl).union (hKWout_cpt.image_of_continuousOn (hwCore_cont.mono Set.diff_subset)).isClosed).union
      (isClosed_iUnion_of_finite fun j => ((hKEout_cpt j).image_of_continuousOn (hext_sm j).continuous.continuousOn).isClosed)
  have hcl_ball_avoid : ∀ p ∈ Metric.closedBall p₁ r_p, wCore p ∉ K_avoid_ball := by
    intro p hp
    have hp_int : p ∈ parabLensInt2D := hrp_int hp
    have hp_L : p ∈ parabLens2D := parabLensInt2D_subset_parabLens2D hp_int
    have hpn_le : ‖p - p₁‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
    have hp_only_p1 : p ≠ p₁ → p ∉ P_spec := fun hne hmem => by
      have h1 : p ∈ S_other_p := Finset.mem_erase.mpr ⟨hne, hPspec_fin.mem_toFinset.mpr hmem⟩
      have h2 := hdp_sep p h1
      have h3 : r_p ≤ d_p / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    rintro (((hK | ⟨q, hqKF, hFeq⟩) | ⟨q, ⟨hqL, hqnot⟩, hWeq⟩) | hE)
    · exact S.disj_K p hp_L hK
    · exact S.F_disj_int p hp_int q hqKF.1 hqKF.2 hFeq.symm
    · have hne_pq : p ≠ q := fun h => by
        subst h
        exact hqnot (Or.inl (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [hpn_le, hrp_pos])))
      have hp_eq_p1 : p = p₁ := by
        by_contra hnp
        exact hp_only_p1 hnp (Or.inl ⟨(p, q), ⟨hp_L, hqL, hne_pq, hWeq.symm⟩, rfl⟩)
      subst hp_eq_p1
      have hq_mem : q ∈ Q_fin := hQo_fin.mem_toFinset.mpr ⟨hqL, hne_pq.symm, hWeq⟩
      exact hqnot (Or.inr (Set.mem_iUnion.mpr ⟨⟨q, hq_mem⟩, Metric.mem_ball_self (hruu_bds (Sum.inl ⟨q, hq_mem⟩)).1⟩))
    · rcases Set.mem_iUnion.mp hE with ⟨j, y, ⟨hyDom, hynot⟩, hEeq⟩
      have hp_eq_p1 : p = p₁ := by
        by_contra hnp
        exact hp_only_p1 hnp (Or.inr (Set.mem_iUnion.mpr ⟨j, (p, y), ⟨hp_L, hyDom, hEeq.symm⟩, rfl⟩))
      subst hp_eq_p1
      have hjy_mem : (⟨j, y⟩ : Σ j : Fin N_ext, Euc 2) ∈ E_fin := hEo_fin.mem_toFinset.mpr ⟨hyDom, hEeq⟩
      exact hynot (Set.mem_iUnion₂.mpr ⟨⟨⟨j, y⟩, hjy_mem⟩, rfl, Metric.mem_ball_self (hruu_bds (Sum.inr ⟨⟨j, y⟩, hjy_mem⟩)).1⟩)
  -- Closed set for annulus `r_p / 2 ≤ ‖p - p₁‖ ≤ r_p`: ALL `wCore '' (parabLens2D \ ball p₁ r_p)` and ALL `extSurf j '' extDom j`!
  let K_ann : Set (Euc 2) := {p : Euc 2 | r_p / 2 ≤ ‖p - p₁‖ ∧ ‖p - p₁‖ ≤ r_p}
  have hKann_cpt : IsCompact K_ann := (isCompact_closedBall p₁ r_p).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
    (fun p hp => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hp.2)
  let K_avoid_ann : Set M := (wCore '' (parabLens2D \ Metric.ball p₁ (3 / 2 * r_p))) ∪ ⋃ j : Fin N_ext, extSurf j '' extDom j
  have hKavoid_ann_cl : IsClosed K_avoid_ann :=
    ((isCompact_parabLens2D.diff Metric.isOpen_ball).image_of_continuousOn (hwCore_cont.mono Set.sdiff_subset)).isClosed.union
      (isClosed_iUnion_of_finite fun j => ((hext_cpt j).image_of_continuousOn (hext_sm j).continuous.continuousOn).isClosed)
  have hKann_avoid : ∀ p ∈ K_ann, wCore p ∉ K_avoid_ann := by
    intro p hp
    have hp_ne : p ≠ p₁ := fun h => by
      have hh : r_p / 2 ≤ ‖p - p₁‖ := hp.1
      rw [h, sub_self, norm_zero] at hh
      linarith
    have hp_L : p ∈ parabLens2D := parabLensInt2D_subset_parabLens2D (hrp_int (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hp.2)))
    have hp_not_spec : p ∉ P_spec := fun hmem => by
      have h1 := hdp_sep p (Finset.mem_erase.mpr ⟨hp_ne, hPspec_fin.mem_toFinset.mpr hmem⟩)
      have h2 : r_p ≤ d_p / 4 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hp.2]
    rintro (⟨q, ⟨hqL, hqout⟩, hWeq⟩ | hE)
    · have hne : p ≠ q := fun h => by
        subst h
        exact hqout (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [hp.2, hrp_pos]))
      exact hp_not_spec (Or.inl ⟨(p, q), ⟨hp_L, hqL, hne, hWeq.symm⟩, rfl⟩)
    · rcases Set.mem_iUnion.mp hE with ⟨j, y, hyDom, hEeq⟩
      exact hp_not_spec (Or.inr (Set.mem_iUnion.mpr ⟨j, (p, y), ⟨hp_L, hyDom, hEeq.symm⟩, rfl⟩))
  -- Choose `η₀ > 0` tiny enough so:
  -- 1. Shifting `closedBall p₁ r_p` by `[0, η₀]` stays in `thickening r_W parabLens4D`, avoids `K_avoid_ball`,
  -- 2. Shifting `K_ann` by `[0, η₀]` avoids `K_avoid_ann`,
  -- 3. For every `b : BType`, `(η₀, 0) ∈ ball 0 (r_v_b b)`, `u_inv_b b (η₀, 0) ∈ ball (bPt b) (r_u_use b)`,
  --    AND `(e_loc (bMap b (u_inv_b b (η₀, 0))) 1, e_loc (bMap b (u_inv_b b (η₀, 0))) 2) ∈ ball p₁ (r_p / 2)`!
  let K_ball4 : Set Euc4 := (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' Metric.closedBall p₁ r_p
  have hKball4_cpt : IsCompact K_ball4 := (isCompact_closedBall p₁ r_p).image (by
    have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
    exact h1.continuous)
  have hKball4_sub : K_ball4 ⊆ Metric.thickening r_W parabLens4D ∩ S.Ψ_W ⁻¹' K_avoid_ballᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    have hpL := parabLensInt2D_subset_parabLens2D (hrp_int hp)
    exact ⟨Metric.self_subset_thickening S.rW_pos parabLens4D ⟨rfl, rfl, hpL.1, hpL.2.1, hpL.2.2⟩, hcl_ball_avoid p hp⟩
  obtain ⟨η_ball, hηball_pos, hηball_sub⟩ := hKball4_cpt.exists_thickening_subset_open
    (S.sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKavoid_cl.isOpen_compl) hKball4_sub
  let K_ann4 : Set Euc4 := (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' K_ann
  have hKann4_cpt : IsCompact K_ann4 := hKann_cpt.image (by
    have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
    exact h1.continuous)
  have hKann4_sub : K_ann4 ⊆ Metric.thickening r_W parabLens4D ∩ S.Ψ_W ⁻¹' K_avoid_annᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    have hpL := parabLensInt2D_subset_parabLens2D (hrp_int (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hp.2)))
    exact ⟨Metric.self_subset_thickening S.rW_pos parabLens4D ⟨rfl, rfl, hpL.1, hpL.2.1, hpL.2.2⟩, hKann_avoid p hp⟩
  obtain ⟨η_ann, hηann_pos, hηann_sub⟩ := hKann4_cpt.exists_thickening_subset_open
    (S.sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKavoid_ann_cl.isOpen_compl) hKann4_sub
  have hb_η : ∀ b : BType, ∃ η_b > 0, η_b ≤ r_v_b b ∧
      ∀ t : ℝ, |t| < η_b →
        let v := WithLp.toLp 2 ![t, (0 : ℝ)]
        v ∈ Metric.ball (0 : Euc 2) (r_v_b b) ∧
        u_inv_b b v ∈ Metric.ball (bPt b) (r_u_use b) ∧
        WithLp.toLp 2 ![(e_loc (bMap b (u_inv_b b v))) 1, (e_loc (bMap b (u_inv_b b v))) 2] ∈ Metric.ball p₁ (r_p / 2) := fun b => by
    have hcu : ContinuousAt (u_inv_b b) 0 :=
      (huinv_cd b).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrvb_pos b)))
    have hce : ContinuousAt (fun v : Euc 2 => WithLp.toLp 2 ![(e_loc (bMap b (u_inv_b b v))) 1, (e_loc (bMap b (u_inv_b b v))) 2]) 0 := by
      have hsrc_b : bMap b (bPt b) ∈ e_loc.source := (hb_eq b).symm ▸ hwp1_src
      have h1 : ContinuousAt (e_loc ∘ bMap b) (bPt b) :=
        (e_loc.continuousOn.continuousAt (e_loc.open_source.mem_nhds hsrc_b)).comp (hb_sm b).continuousAt
      have h2 : ContinuousAt (fun v : Euc 2 => e_loc (bMap b (u_inv_b b v))) 0 := by
        have h1' : ContinuousAt (e_loc ∘ bMap b) (u_inv_b b 0) := by
          rw [huinv_0 b]; exact h1
        exact h1'.comp hcu
      have h3 : Continuous (fun z : Euc4 => WithLp.toLp 2 ![z 1, z 2]) := by
        have hcd : ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2 ![z 1, z 2]) := by
          refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
          fin_cases k; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff; exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
        exact hcd.continuous
      exact h3.continuousAt.comp h2
    have h0_p1 : WithLp.toLp 2 ![(e_loc (bMap b (u_inv_b b 0))) 1, (e_loc (bMap b (u_inv_b b 0))) 2] = p₁ := by
      rw [huinv_0 b, hb_eq b, heloc_apply z₁ (Metric.mem_ball_self hrloc_pos)]; ext k; fin_cases k <;> rfl
    have hnhds : (u_inv_b b ⁻¹' Metric.ball (bPt b) (r_u_use b)) ∩
        ((fun v : Euc 2 => WithLp.toLp 2 ![(e_loc (bMap b (u_inv_b b v))) 1, (e_loc (bMap b (u_inv_b b v))) 2]) ⁻¹' Metric.ball p₁ (r_p / 2)) ∈
        𝓝 (0 : Euc 2) :=
      Filter.inter_mem
        (hcu.preimage_mem_nhds (by rw [huinv_0 b]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hruu_bds b).1)))
        (hce.preimage_mem_nhds (by rw [h0_p1]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hrp_pos))))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨min (r_v_b b) ρ, lt_min (hrvb_pos b) hρ_pos, min_le_left _ _, fun t ht => ?_⟩
    have hv_norm : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ = |t| := by
      have hsq : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ ^ 2 = t ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t, (0 : ℝ)]), abs_nonneg t, sq_abs t]
    have hv_rv : WithLp.toLp 2 ![t, (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) (r_v_b b) := by
      rw [Metric.mem_ball, dist_zero_right, hv_norm]; exact lt_of_lt_of_le ht (min_le_left _ _)
    have hv_ρ : WithLp.toLp 2 ![t, (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) ρ := by
      rw [Metric.mem_ball, dist_zero_right, hv_norm]; exact lt_of_lt_of_le ht (min_le_right _ _)
    exact ⟨hv_rv, (hρ_sub hv_ρ).1, (hρ_sub hv_ρ).2⟩
  let η_B : ℝ := if hne : (Finset.univ : Finset BType).Nonempty then
    (Finset.univ.image fun b => (hb_η b).choose).min' (hne.image _) else 1
  have hηB_pos : 0 < η_B := by
    dsimp [η_B]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact (hb_η b).choose_spec.1
    · exact zero_lt_one
  let η₀ : ℝ := min (min (η_ball / 2) (η_ann / 2)) (min (η_B / 2) (min (r_loc / 4) (r_W / 4)))
  have hη₀_pos : 0 < η₀ := lt_min (lt_min (half_pos hηball_pos) (half_pos hηann_pos))
    (lt_min (half_pos hηB_pos) (lt_min (by positivity) (by linarith [S.rW_pos])))
  have hη₀_ball : η₀ < η_ball := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hηball_pos)
  have hη₀_ann : η₀ < η_ann := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hηann_pos)
  have hη₀_b : ∀ b : BType, η₀ < (hb_η b).choose := fun b => by
    have hle : η₀ ≤ η_B / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : η_B ≤ (hb_η b).choose := by
      dsimp only [η_B]; rw [dif_pos ⟨b, Finset.mem_univ b⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    linarith [(hb_η b).choose_spec.1]
  have hη₀_rloc : η₀ ≤ r_loc / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη₀_rW : η₀ ≤ r_W / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Define shifted immersion `Ψ_new := S.Ψ_W ∘ localNormalShift4D p₁ r_p η₀`!
  let Φ_sh : Euc4 → Euc4 := localNormalShift4D p₁ r_p η₀
  let Ψ_new : Euc4 → M := S.Ψ_W ∘ Φ_sh
  let wNew : Euc 2 → M := fun p => Ψ_new (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  let r_W' : ℝ := r_W / 2
  let r_top' : ℝ := min (min r_W' r_top) (d_cl / 4)
  have hrW'_pos : 0 < r_W' := half_pos S.rW_pos
  have hrtop'_pos : 0 < r_top' := lt_min (lt_min hrW'_pos S.rtop_pos) (by positivity)
  have hΦsh_dist : ∀ z : Euc4, dist (Φ_sh z) z ≤ η₀ := fun z => by
    rw [dist_eq_norm]
    have hbd := localNormalBump2D_bounds p₁ r_p (WithLp.toLp 2 ![z 1, z 2])
    have hsq : ‖Φ_sh z - z‖ ^ 2 = (η₀ * localNormalBump2D p₁ r_p (WithLp.toLp 2 ![z 1, z 2])) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [Φ_sh, localNormalShift4D, Real.norm_eq_abs, abs_of_pos hη₀_pos, abs_of_nonneg hbd.1]
    rw [(sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hη₀_pos.le hbd.1)).mp hsq]
    simpa using mul_le_mul_of_nonneg_left hbd.2 hη₀_pos.le
  have hΦsh_maps : ∀ z ∈ Metric.thickening r_W' parabLens4D, Φ_sh z ∈ Metric.thickening r_W parabLens4D := fun z hz => by
    rcases Metric.mem_thickening_iff.mp hz with ⟨x, hx, hdzx⟩
    refine Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩
    change dist z x < r_W / 2 at hdzx
    exact lt_of_le_of_lt (dist_triangle (Φ_sh z) z x) (by linarith [hΦsh_dist z, hη₀_rW, S.rW_pos])
  have hΦsh_fix_bdry : ∀ z ∈ Metric.thickening r_top' parabLensBdry4D, Φ_sh z = z := fun z hz => by
    have hge : r_p ≤ ‖WithLp.toLp 2 ![z 1, z 2] - p₁‖ := by
      by_contra hlt; push Not at hlt
      rcases Metric.mem_thickening_iff.mp hz with ⟨x, hx, hdzx⟩
      have hx_notint : WithLp.toLp 2 ![x 1, x 2] ∉ parabLensInt2D := by
        intro hint; rcases hx.2.2.2 with hbot | htop
        · exact (ne_of_lt hint.2.1) hbot.symm
        · exact (ne_of_lt hint.2.2) htop
      have hd2 : dist (WithLp.toLp 2 ![x 1, x 2]) (WithLp.toLp 2 ![z 1, z 2]) < d_cl := by
        have hle : dist (WithLp.toLp 2 ![x 1, x 2]) (WithLp.toLp 2 ![z 1, z 2]) ≤ dist z x := by
          rw [dist_eq_norm, dist_eq_norm]
          have hsq : ‖WithLp.toLp 2 ![x 1, x 2] - WithLp.toLp 2 ![z 1, z 2]‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z 0 - x 0), sq_nonneg (z 3 - x 3)]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![x 1, x 2] - WithLp.toLp 2 ![z 1, z 2]), norm_nonneg (z - x)]
        have h1 : r_top' ≤ d_cl / 4 := min_le_right _ _
        linarith [hdcl_pos]
      exact hx_notint (hdcl_sub (Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![z 1, z 2],
        Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le), hd2⟩))
    ext k; fin_cases k <;> simp [Φ_sh, localNormalShift4D, localNormalBump2D_eq_zero hrp_pos hge]
  have hwNew_eq_out : ∀ p : Euc 2, p ∉ Metric.ball p₁ r_p → wNew p = wCore p := fun p hp => by
    have hge : r_p ≤ ‖p - p₁‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hEq : Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] := by
      ext k; fin_cases k <;> simp [Φ_sh, localNormalShift4D, localNormalBump2D_eq_zero hrp_pos hge]
    change S.Ψ_W (Φ_sh _) = S.Ψ_W _; rw [hEq]
  have hwNew_in_ball_z1 : ∀ p ∈ Metric.closedBall p₁ r_p,
      Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ Metric.ball z₁ r_loc := fun p hp => by
    rw [Metric.mem_ball]
    let z : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]
    have hsq : ‖z - z₁‖ ^ 2 = ‖p - p₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [z, z₁, Real.norm_eq_abs, sq_abs]
    have hd : dist z z₁ ≤ r_p := by
      rw [dist_eq_norm, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
      exact (by simpa [Metric.mem_closedBall, dist_eq_norm] using hp)
    have hrp_loc : r_p ≤ r_loc / 4 := (min_le_right _ _).trans (min_le_left _ _)
    exact lt_of_le_of_lt (dist_triangle (Φ_sh z) z z₁)
      (by linarith [hΦsh_dist z, hη₀_rloc, hd])
  have hwNew_in_ball_avoid : ∀ p ∈ Metric.closedBall p₁ r_p, wNew p ∉ K_avoid_ball := fun p hp => by
    have hmem : Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ Metric.thickening η_ball K_ball4 := by
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], ⟨p, hp, rfl⟩, ?_⟩
      exact lt_of_le_of_lt (hΦsh_dist _) hη₀_ball
    exact (hηball_sub hmem).2
  have hwNew_ann_avoid : ∀ p ∈ K_ann, wNew p ∉ K_avoid_ann := fun p hp => by
    have hmem : Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ Metric.thickening η_ann K_ann4 := by
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], ⟨p, hp, rfl⟩, ?_⟩
      exact lt_of_le_of_lt (hΦsh_dist _) hη₀_ann
    exact (hηann_sub hmem).2
  -- Exact unique hit `(p_new b, u_new b)` of `wNew` on `ball p₁ r_p` with each branch `b : BType`!
  let u_new : BType → Euc 2 := fun b => u_inv_b b (WithLp.toLp 2 ![η₀, (0 : ℝ)])
  let p_new : BType → Euc 2 := fun b =>
    WithLp.toLp 2 ![(e_loc (bMap b (u_new b))) 1, (e_loc (bMap b (u_new b))) 2]
  have hb_new_prop : ∀ b : BType,
      u_new b ∈ Metric.ball (bPt b) (r_u_use b) ∧
      p_new b ∈ Metric.ball p₁ (r_p / 2) ∧
      wNew (p_new b) = bMap b (u_new b) ∧
      IsManifoldTransverseAt 4 wNew (bMap b) (p_new b) (u_new b) := fun b => by
    have hbd := (hb_η b).choose_spec.2.2 η₀ (by rw [abs_of_pos hη₀_pos]; exact hη₀_b b)
    have hu_in : u_new b ∈ Metric.ball (bPt b) (r_u_use b) := hbd.2.1
    have hp_in : p_new b ∈ Metric.ball p₁ (r_p / 2) := hbd.2.2
    have hpn_le : ‖p_new b - p₁‖ ≤ r_p / 2 := (Metric.mem_ball.mp hp_in).le |> fun h => by rwa [← dist_eq_norm]
    have h03 := huinv_right b _ hbd.1
    have he_eq : e_loc (bMap b (u_new b)) = Φ_sh (WithLp.toLp 2 ![(0 : ℝ), (p_new b) 0, (p_new b) 1, 0]) := by
      ext k; fin_cases k
      · have h0 : (e_loc (bMap b (u_new b))) 0 = η₀ := h03.1
        simp [Φ_sh, localNormalShift4D, localNormalBump2D_eq_one hrp_pos hpn_le, h0]
      · simp [Φ_sh, localNormalShift4D, p_new]
      · simp [Φ_sh, localNormalShift4D, p_new]
      · have h3 : (e_loc (bMap b (u_new b))) 3 = 0 := h03.2
        simp [Φ_sh, localNormalShift4D, h3]
    have hsrc_u : bMap b (u_new b) ∈ e_loc.source :=
      hb_src b (u_new b) (Metric.closedBall_subset_closedBall (hruu_bds b).2 (Metric.ball_subset_closedBall hu_in))
    have hEq_b : wNew (p_new b) = bMap b (u_new b) := by
      have hth := hwNew_in_ball_z1 (p_new b) (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_lt_self hrp_pos).le hp_in))
      calc wNew (p_new b) = e_loc.symm (Φ_sh (WithLp.toLp 2 ![(0 : ℝ), (p_new b) 0, (p_new b) 1, 0])) := (heloc_symm _ hth).symm
        _ = e_loc.symm (e_loc (bMap b (u_new b))) := by rw [← he_eq]
        _ = bMap b (u_new b) := e_loc.left_inv hsrc_u
    -- Transversality at `(p_new b, u_new b)`: in `e_loc`, `wNew` near `p_new b` is `(η₀, p 0, p 1, 0)`!
    have htr_b : IsManifoldTransverseAt 4 wNew (bMap b) (p_new b) (u_new b) := by
      intro _
      have hev_w : (e_loc ∘ wNew) =ᶠ[𝓝 (p_new b)] fun p : Euc 2 => WithLp.toLp 2 ![η₀, p 0, p 1, (0 : ℝ)] := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hp_in] with p hp
        have hple : ‖p - p₁‖ ≤ r_p / 2 := (by simpa [Metric.mem_ball, dist_eq_norm] using hp : ‖p - p₁‖ < r_p / 2).le
        have hth := hwNew_in_ball_z1 p (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_lt_self hrp_pos).le hp))
        change e_loc (S.Ψ_W (Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))) = _
        rw [heloc_apply _ hth]
        ext k; fin_cases k <;> simp [Φ_sh, localNormalShift4D, localNormalBump2D_eq_one hrp_pos hple]
      have htr_eloc : LinearMap.range (fderiv ℝ (e_loc ∘ wNew) (p_new b)).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e_loc ∘ bMap b) (u_new b)).toLinearMap = ⊤ := by
        rw [hev_w.fderiv_eq]
        have hfd_w : ∀ a : Euc 2, fderiv ℝ (fun p : Euc 2 => WithLp.toLp 2 ![η₀, p 0, p 1, (0 : ℝ)]) (p_new b) a =
            WithLp.toLp 2 ![(0 : ℝ), a 0, a 1, 0] := by
          have hEq_lin : (fun p : Euc 2 => WithLp.toLp 2 ![η₀, p 0, p 1, (0 : ℝ)]) =
              fun p => WithLp.toLp 2 ![η₀, (0 : ℝ), 0, 0] +
                ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) +
                 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) p := by
            funext p; ext k; fin_cases k <;> simp [EuclideanSpace.single]
          rw [hEq_lin]
          have h1 := (hasFDerivAt_const (𝕜 := ℝ) (WithLp.toLp 2 ![η₀, (0 : ℝ), 0, 0]) (p_new b)).fun_add
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) +
             (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))).hasFDerivAt
          intro a; rw [h1.fderiv]; ext k; fin_cases k <;> simp [EuclideanSpace.single]
        -- Surjectivity of `(0, 3)` projection of `fderiv (e_loc ∘ bMap b) (u_new b)` follows from `u_inv_b` right inverse!
        have h03_surj : ∀ c : Euc 2, ∃ v : Euc 2,
            (fderiv ℝ (e_loc ∘ bMap b) (u_new b) v) 0 = c 0 ∧ (fderiv ℝ (e_loc ∘ bMap b) (u_new b) v) 3 = c 1 := by
          let π03 : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![(e_loc (bMap b u)) 0, (e_loc (bMap b u)) 3]
          have hcomp_ev : (π03 ∘ u_inv_b b) =ᶠ[𝓝 (WithLp.toLp 2 ![η₀, (0 : ℝ)])] id :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hbd.1) fun v hv => by
              ext i; fin_cases i
              · exact (huinv_right b v hv).1
              · exact (huinv_right b v hv).2
          have hS_at : ContDiffAt ℝ ∞ (e_loc ∘ bMap b) (u_new b) := by
            have hbm_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (bMap b) (u_new b) := by
              cases b with
              | inl q =>
                have hqL : u_new (Sum.inl q) ∈ parabLens2D :=
                  parabLensInt2D_subset_parabLens2D (hruu_int q (Metric.ball_subset_closedBall hu_in))
                have hcore_in : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
                  refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)).contMDiff
                  fin_cases k; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
                  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
                exact (S.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds
                  (Metric.self_subset_thickening S.rW_pos parabLens4D ⟨rfl, rfl, hqL.1, hqL.2.1, hqL.2.2⟩))).comp _ hcore_in.contMDiffAt
              | inr jy => exact (hext_sm jy.1.1).contMDiffAt
            exact contMDiffAt_iff_contDiffAt.mp
              (((contMDiffOn_of_mem_maximalAtlas heloc_max).contMDiffAt (e_loc.open_source.mem_nhds hsrc_u)).comp _ hbm_at)
          let P03 : Euc4 →L[ℝ] Euc 2 :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
            (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
          have hπ_eq : π03 = P03 ∘ (e_loc ∘ bMap b) := by funext u; ext i; fin_cases i <;> simp [π03, P03, EuclideanSpace.single]
          have hd_π : DifferentiableAt ℝ π03 (u_new b) := by
            rw [hπ_eq]; exact P03.differentiableAt.comp _ (hS_at.differentiableAt (by simp))
          have hd_ui : DifferentiableAt ℝ (u_inv_b b) (WithLp.toLp 2 ![η₀, (0 : ℝ)]) :=
            ((huinv_cd b).contDiffAt (Metric.isOpen_ball.mem_nhds hbd.1)).differentiableAt (by simp)
          have hfd_id : (fderiv ℝ π03 (u_new b)).comp (fderiv ℝ (u_inv_b b) (WithLp.toLp 2 ![η₀, (0 : ℝ)])) =
              ContinuousLinearMap.id ℝ (Euc 2) :=
            ((hd_π.hasFDerivAt.comp (WithLp.toLp 2 ![η₀, (0 : ℝ)]) hd_ui.hasFDerivAt).congr_of_eventuallyEq hcomp_ev.symm).fderiv.symm.trans
              (hasFDerivAt_id _).fderiv
          have hfd_π : fderiv ℝ π03 (u_new b) = P03.comp (fderiv ℝ (e_loc ∘ bMap b) (u_new b)) := by
            rw [hπ_eq]; exact (P03.hasFDerivAt.comp _ (hS_at.differentiableAt (by simp)).hasFDerivAt).fderiv
          intro c
          let v := fderiv ℝ (u_inv_b b) (WithLp.toLp 2 ![η₀, (0 : ℝ)]) c
          have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L c) hfd_id
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfd_π, ContinuousLinearMap.comp_apply] at h1
          exact ⟨v, by simpa [P03, EuclideanSpace.single] using congrArg (fun w : Euc 2 => w 0) h1,
            by simpa [P03, EuclideanSpace.single] using congrArg (fun w : Euc 2 => w 1) h1⟩
        rw [eq_top_iff]; intro w _
        obtain ⟨v, hv0, hv3⟩ := h03_surj (WithLp.toLp 2 ![w 0, w 3])
        let y2 := fderiv ℝ (e_loc ∘ bMap b) (u_new b) v
        let a : Euc 2 := WithLp.toLp 2 ![w 1 - y2 1, w 2 - y2 2]
        have hsum : fderiv ℝ (fun p : Euc 2 => WithLp.toLp 2 ![η₀, p 0, p 1, (0 : ℝ)]) (p_new b) a + y2 = w := by
          rw [hfd_w a]; ext k; fin_cases k <;> simp [a, y2, hv0, hv3]
        rw [← hsum]
        exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨v, rfl⟩
      -- Transfer from `e_loc` back to `chartAt Euc4 (wNew (p_new b))`!
      let e0 := chartAt Euc4 (wNew (p_new b))
      have he0_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (wNew (p_new b))
      have hsrc0 := mem_chart_source Euc4 (wNew (p_new b))
      have hwn_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ wNew (p_new b) := by
        have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
          (localNormalShift4D_contDiff p₁ r_p η₀).comp (by
            refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
            fin_cases k; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const)
        have hth := hball_th (hwNew_in_ball_z1 (p_new b) (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_lt_self hrp_pos).le hp_in)))
        exact (S.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hth)).comp (p_new b) h1.contMDiff.contMDiffAt
      have hbm_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (bMap b) (u_new b) := by
        cases b with
        | inl q =>
          have hqL : u_new (Sum.inl q) ∈ parabLens2D :=
            parabLensInt2D_subset_parabLens2D (hruu_int q (Metric.ball_subset_closedBall hu_in))
          have hcore_in : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
            refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)).contMDiff
            fin_cases k; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
          exact (S.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds
            (Metric.self_subset_thickening S.rW_pos parabLens4D ⟨rfl, rfl, hqL.1, hqL.2.1, hqL.2.2⟩))).comp _ hcore_in.contMDiffAt
        | inr jy => exact (hext_sm jy.1.1).contMDiffAt
      have hsrc_w : wNew (p_new b) ∈ e_loc.source := hEq_b ▸ hsrc_u
      exact (isManifoldTransverseAt_iff_chart hwn_at hbm_at heloc_max hsrc_w hsrc_u).mpr
        (fun _ => htr_eloc) hEq_b
    exact ⟨hu_in, hp_in, hEq_b, htr_b⟩
  -- Uniqueness: ANY hit of `wNew p` (`p ∈ ball p₁ r_p`) with `wNew q` (`q ∈ parabLens2D, q ≠ p`) or `extSurf j y`
  -- MUST equal `(p_new b, u_new b)` for some `b : BType`!
  have hhit_in_ball_W : ∀ p ∈ Metric.ball p₁ r_p, ∀ q ∈ parabLens2D, q ≠ p → wNew p = wNew q →
      ∃ b : {q // q ∈ Q_fin}, p = p_new (Sum.inl b) ∧ q = u_new (Sum.inl b) := by
    intro p hp q hqL hne hEq
    by_cases hq_near : q ∈ Metric.ball p₁ (3 / 2 * r_p)
    · -- Impossible: BOTH `Φ_sh (0, p, 0)` and `Φ_sh (0, q, 0)` lie in `ball z₁ r_loc` where `S.Ψ_W` is injective!
      exfalso
      have hq_z1 : Φ_sh (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) ∈ Metric.ball z₁ r_loc := by
        by_cases hq_in : q ∈ Metric.ball p₁ r_p
        · exact hwNew_in_ball_z1 q (Metric.ball_subset_closedBall hq_in)
        · have hge : r_p ≤ ‖q - p₁‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in
          have hfix : Φ_sh (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) = WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] := by
            ext k; fin_cases k <;> simp [Φ_sh, localNormalShift4D, localNormalBump2D_eq_zero hrp_pos hge]
          rw [hfix, Metric.mem_ball, dist_eq_norm]
          have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) - z₁‖ ^ 2 = ‖q - p₁‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [z₁, Real.norm_eq_abs, sq_abs]
          have hqn : ‖q - p₁‖ < 3 / 2 * r_p := by simpa [Metric.mem_ball, dist_eq_norm] using hq_near
          have hrp_loc : r_p ≤ r_loc / 4 := (min_le_right _ _).trans (min_le_left _ _)
          nlinarith [norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0] : Euc4) - z₁), norm_nonneg (q - p₁), hrloc_pos]
      have h1 := hball_inj (hwNew_in_ball_z1 p (Metric.ball_subset_closedBall hp)) hq_z1 hEq
      have hpq : p = q := by
        ext k; fin_cases k
        · exact congrArg (fun w : Euc4 => w 1) h1
        · exact congrArg (fun w : Euc4 => w 2) h1
      exact hne hpq.symm
    · have hq_in : q ∉ Metric.ball p₁ r_p := fun hb => hq_near (Metric.ball_subset_ball (by linarith [hrp_pos]) hb)
      rw [hwNew_eq_out q hq_in] at hEq
      have hp_half : p ∈ Metric.ball p₁ (r_p / 2) := by
        by_contra hnot
        have hge : r_p / 2 ≤ ‖p - p₁‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hnot
        have hle : ‖p - p₁‖ ≤ r_p := (by simpa [Metric.mem_ball, dist_eq_norm] using hp : ‖p - p₁‖ < r_p).le
        exact hwNew_ann_avoid p ⟨hge, hle⟩ (Or.inl ⟨q, ⟨hqL, hq_near⟩, hEq.symm⟩)
      have hq_not_out : q ∉ K_W_out := fun hqO =>
        hwNew_in_ball_avoid p (Metric.ball_subset_closedBall hp) (Or.inl (Or.inr ⟨q, hqO, hEq.symm⟩))
      have hq_in_u : ∃ b : {q // q ∈ Q_fin}, q ∈ Metric.ball b.1 (r_u_use (Sum.inl b)) := by
        by_contra hall; push Not at hall
        exact hq_not_out ⟨hqL, by rintro (h | h); exact hq_near h; rcases Set.mem_iUnion.mp h with ⟨b, hb⟩; exact hall b hb⟩
      rcases hq_in_u with ⟨b, hqb⟩
      have hple : ‖p - p₁‖ ≤ r_p / 2 := (by simpa [Metric.mem_ball, dist_eq_norm] using hp_half : ‖p - p₁‖ < r_p / 2).le
      have he_eq : e_loc (wCore q) = WithLp.toLp 2 ![η₀, p 0, p 1, (0 : ℝ)] := by
        rw [← hEq]
        have hth := hwNew_in_ball_z1 p (Metric.ball_subset_closedBall hp)
        change e_loc (S.Ψ_W (Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))) = _
        rw [heloc_apply _ hth]; ext k; fin_cases k <;> simp [Φ_sh, localNormalShift4D, localNormalBump2D_eq_one hrp_pos hple]
      have hbd := (hb_η (Sum.inl b)).choose_spec.2.2 η₀ (by rw [abs_of_pos hη₀_pos]; exact hη₀_b (Sum.inl b))
      have hq_eq : q = u_new (Sum.inl b) := by
        have h03 : WithLp.toLp 2 ![(e_loc (bMap (Sum.inl b) q)) 0, (e_loc (bMap (Sum.inl b) q)) 3] = WithLp.toLp 2 ![η₀, (0 : ℝ)] := by
          ext i; fin_cases i <;> simp [bMap, he_eq]
        have hleft := huinv_left (Sum.inl b) q (Metric.closedBall_subset_closedBall (hruu_bds (Sum.inl b)).2 (Metric.ball_subset_closedBall hqb))
          (h03 ▸ hbd.1)
        rw [h03] at hleft; exact hleft.symm
      refine ⟨b, ?_, hq_eq⟩
      ext k; fin_cases k
      · change p 0 = (e_loc (wCore (u_new (Sum.inl b)))) 1; rw [← hq_eq, he_eq]; rfl
      · change p 1 = (e_loc (wCore (u_new (Sum.inl b)))) 2; rw [← hq_eq, he_eq]; rfl
  have hhit_in_ball_E : ∀ p ∈ Metric.ball p₁ r_p, ∀ j, ∀ y ∈ extDom j, wNew p = extSurf j y →
      ∃ b : {jy // jy ∈ E_fin}, b.1.1 = j ∧ p = p_new (Sum.inr b) ∧ y = u_new (Sum.inr b) := by
    intro p hp j y hyDom hEq
    have hp_half : p ∈ Metric.ball p₁ (r_p / 2) := by
      by_contra hnot
      have hge : r_p / 2 ≤ ‖p - p₁‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hnot
      have hle : ‖p - p₁‖ ≤ r_p := (by simpa [Metric.mem_ball, dist_eq_norm] using hp : ‖p - p₁‖ < r_p).le
      exact hwNew_ann_avoid p ⟨hge, hle⟩ (Or.inr (Set.mem_iUnion.mpr ⟨j, y, hyDom, hEq.symm⟩))
    have hy_not_out : y ∉ K_E_out j := fun hyO =>
      hwNew_in_ball_avoid p (Metric.ball_subset_closedBall hp) (Or.inr (Set.mem_iUnion.mpr ⟨j, y, hyO, hEq.symm⟩))
    have hy_in_u : ∃ b : {jy // jy ∈ E_fin}, b.1.1 = j ∧ y ∈ Metric.ball b.1.2 (r_u_use (Sum.inr b)) := by
      by_contra hall; push Not at hall
      exact hy_not_out ⟨hyDom, by rintro h; rcases Set.mem_iUnion₂.mp h with ⟨b, hbj, hyb⟩; exact hall b hbj hyb⟩
    rcases hy_in_u with ⟨b, hbj, hyb⟩
    have hple : ‖p - p₁‖ ≤ r_p / 2 := (by simpa [Metric.mem_ball, dist_eq_norm] using hp_half : ‖p - p₁‖ < r_p / 2).le
    have he_eq : e_loc (bMap (Sum.inr b) y) = WithLp.toLp 2 ![η₀, p 0, p 1, (0 : ℝ)] := by
      change e_loc (extSurf b.1.1 y) = _; rw [hbj, ← hEq]
      have hth := hwNew_in_ball_z1 p (Metric.ball_subset_closedBall hp)
      change e_loc (S.Ψ_W (Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))) = _
      rw [heloc_apply _ hth]; ext k; fin_cases k <;> simp [Φ_sh, localNormalShift4D, localNormalBump2D_eq_one hrp_pos hple]
    have hbd := (hb_η (Sum.inr b)).choose_spec.2.2 η₀ (by rw [abs_of_pos hη₀_pos]; exact hη₀_b (Sum.inr b))
    have hy_eq : y = u_new (Sum.inr b) := by
      have h03 : WithLp.toLp 2 ![(e_loc (bMap (Sum.inr b) y)) 0, (e_loc (bMap (Sum.inr b) y)) 3] = WithLp.toLp 2 ![η₀, (0 : ℝ)] := by
        ext i; fin_cases i <;> simp [he_eq]
      have hleft := huinv_left (Sum.inr b) y (Metric.closedBall_subset_closedBall (hruu_bds (Sum.inr b)).2 (Metric.ball_subset_closedBall hyb))
        (h03 ▸ hbd.1)
      rw [h03] at hleft; exact hleft.symm
    refine ⟨b, hbj, ?_, hy_eq⟩
    ext k; fin_cases k
    · change p 0 = (e_loc (bMap (Sum.inr b) (u_new (Sum.inr b)))) 1; rw [← hy_eq, he_eq]; rfl
    · change p 1 = (e_loc (bMap (Sum.inr b) (u_new (Sum.inr b)))) 2; rw [← hy_eq, he_eq]; rfl
  -- Pairwise distinctness of `bMap b (u_new b)` across distinct `b₁ ≠ b₂ : BType` (from `hruu_iso` since `x₀ = η₀ ≠ 0`)!
  have hb_new_disj : ∀ b₁ b₂ : BType, b₁ ≠ b₂ → bMap b₁ (u_new b₁) ≠ bMap b₂ (u_new b₂) := by
    intro b₁ b₂ hne hEq
    obtain ⟨hu1, _⟩ := hruu_iso b₁ b₂ hne (u_new b₁) (Metric.ball_subset_closedBall (hb_new_prop b₁).1)
      (u_new b₂) (Metric.ball_subset_closedBall (hb_new_prop b₂).1) hEq
    have hbd := (hb_η b₁).choose_spec.2.2 η₀ (by rw [abs_of_pos hη₀_pos]; exact hη₀_b b₁)
    have h0 := (huinv_right b₁ _ hbd.1).1
    rw [show u_inv_b b₁ (WithLp.toLp 2 ![η₀, (0 : ℝ)]) = u_new b₁ from rfl, hu1, hb_eq b₁,
      heloc_apply z₁ (Metric.mem_ball_self hrloc_pos)] at h0
    simp [z₁] at h0; linarith [hη₀_pos]
  -- Assemble `S' : CleanWhitneyState`!
  have hΨnew_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_new (Metric.thickening r_W' parabLens4D) :=
    S.sm.comp (localNormalShift4D_contDiff p₁ r_p η₀).contMDiff.contMDiffOn hΦsh_maps
  have hΨnew_bij : ∀ z ∈ Metric.thickening r_W' parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_new z) ∘ Ψ_new) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (S.Ψ_W (Φ_sh z)) ∘ S.Ψ_W) (Φ_sh z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.Ψ_W (Φ_sh z))) (S.Ψ_W (Φ_sh z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (S.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hΦsh_maps z hz))))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ Φ_sh z := (localNormalShift4D_contDiff p₁ r_p η₀).differentiable (by simp) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.Ψ_W (Φ_sh z)) ∘ S.Ψ_W) ∘ Φ_sh) z)
    rw [(hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv]
    exact (S.bij (Φ_sh z) (hΦsh_maps z hz)).comp (localNormalShift4D_bijective_fderiv p₁ r_p η₀ z)
  have hwNew_ev_out : ∀ p : Euc 2, p ∉ Metric.closedBall p₁ r_p → wNew =ᶠ[𝓝 p] wCore := fun p hp =>
    Filter.eventually_of_mem ((isClosed_closedBall (x := p₁) (ε := r_p)).isOpen_compl.mem_nhds hp)
      fun q hq => hwNew_eq_out q fun hb => hq (Metric.ball_subset_closedBall hb)
  have hu_new_not_cl : ∀ b : {q // q ∈ Q_fin}, u_new (Sum.inl b) ∉ Metric.closedBall p₁ r_p := fun b hmem =>
    Set.disjoint_left.mp (hrp_disj_Qo b) hmem (Metric.ball_subset_closedBall (hb_new_prop (Sum.inl b)).1)
  have hS'_self_tr : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q → IsManifoldTransverseAt 4 wNew wNew p q := by
    intro p hpL q hqL hne hEq
    by_cases hp : p ∈ Metric.ball p₁ r_p
    · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W p hp q hqL hne.symm hEq
      have htr := (hb_new_prop (Sum.inl b)).2.2.2 (hb_new_prop (Sum.inl b)).2.2.1
      have hev := hwNew_ev_out (u_new (Sum.inl b)) (hu_new_not_cl b)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew (p_new (Sum.inl b))) ∘ wNew) (p_new (Sum.inl b))).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew (p_new (Sum.inl b))) ∘ wNew) (u_new (Sum.inl b))).toLinearMap = ⊤
      rw [(hev.fun_comp (chartAt Euc4 (wNew (p_new (Sum.inl b))))).fderiv_eq]
      exact htr
    · by_cases hq : q ∈ Metric.ball p₁ r_p
      · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W q hq p hpL hne hEq.symm
        have htr := (hb_new_prop (Sum.inl b)).2.2.2 (hb_new_prop (Sum.inl b)).2.2.1
        have hev := hwNew_ev_out (u_new (Sum.inl b)) (hu_new_not_cl b)
        change LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew (u_new (Sum.inl b))) ∘ wNew) (u_new (Sum.inl b))).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew (u_new (Sum.inl b))) ∘ wNew) (p_new (Sum.inl b))).toLinearMap = ⊤
        rw [hEq, (hev.fun_comp (chartAt Euc4 (wNew (p_new (Sum.inl b))))).fderiv_eq, sup_comm]
        exact htr
      · -- Neither `p` nor `q` in `ball p₁ r_p` (and cannot lie on `‖· - p₁‖ = r_p` since `K_ann` avoids `wCore '' (parabLens2D \ ball p₁ r_p)`)!
        have hnear_inj : ∀ a b : Euc 2, a ∈ Metric.ball p₁ (3 / 2 * r_p) → b ∈ Metric.ball p₁ (3 / 2 * r_p) →
            wCore a = wCore b → a = b := fun a b ha hb hWab => by
          have hin : ∀ x ∈ Metric.ball p₁ (3 / 2 * r_p), (WithLp.toLp 2 ![(0 : ℝ), x 0, x 1, 0] : Euc4) ∈ Metric.ball z₁ r_loc := fun x hx => by
            rw [Metric.mem_ball, dist_eq_norm]
            have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), x 0, x 1, 0] : Euc4) - z₁‖ ^ 2 = ‖x - p₁‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [z₁, Real.norm_eq_abs, sq_abs]
            have hxn : ‖x - p₁‖ < 3 / 2 * r_p := by simpa [Metric.mem_ball, dist_eq_norm] using hx
            have hrp_loc : r_p ≤ r_loc / 4 := (min_le_right _ _).trans (min_le_left _ _)
            nlinarith [norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), x 0, x 1, 0] : Euc4) - z₁), norm_nonneg (x - p₁), hrloc_pos]
          have h1 := hball_inj (hin a ha) (hin b hb) hWab
          ext k; fin_cases k
          · exact congrArg (fun w : Euc4 => w 1) h1
          · exact congrArg (fun w : Euc4 => w 2) h1
        have hp_notcl : p ∉ Metric.closedBall p₁ r_p := fun hcl => by
          have hge : r_p ≤ ‖p - p₁‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hp
          have hle : ‖p - p₁‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hcl
          by_cases hqn : q ∈ Metric.ball p₁ (3 / 2 * r_p)
          · exact hne (hnear_inj p q (Metric.closedBall_subset_ball (by linarith [hrp_pos]) hcl) hqn
              (by rw [← hwNew_eq_out p hp, ← hwNew_eq_out q hq, hEq]))
          · exact hKann_avoid p ⟨by linarith [hrp_pos], hle⟩ (Or.inl ⟨q, ⟨hqL, hqn⟩, by rw [← hwNew_eq_out p hp, ← hwNew_eq_out q hq, hEq]⟩)
        have hq_notcl : q ∉ Metric.closedBall p₁ r_p := fun hcl => by
          have hge : r_p ≤ ‖q - p₁‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hq
          have hle : ‖q - p₁‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hcl
          by_cases hpn : p ∈ Metric.ball p₁ (3 / 2 * r_p)
          · exact hne (hnear_inj p q hpn (Metric.closedBall_subset_ball (by linarith [hrp_pos]) hcl)
              (by rw [← hwNew_eq_out p hp, ← hwNew_eq_out q hq, hEq]))
          · exact hKann_avoid q ⟨by linarith [hrp_pos], hle⟩ (Or.inl ⟨p, ⟨hpL, hpn⟩, by rw [← hwNew_eq_out p hp, ← hwNew_eq_out q hq, hEq]⟩)
        have hEq0 : wCore p = wCore q := by rwa [hwNew_eq_out p hp, hwNew_eq_out q hq] at hEq
        have htr0 := S.self_tr p hpL q hqL hne hEq0
        change LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew p) ∘ wNew) p).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew p) ∘ wNew) q).toLinearMap = ⊤
        rw [hwNew_eq_out p hp, ((hwNew_ev_out p hp_notcl).fun_comp _).fderiv_eq, ((hwNew_ev_out q hq_notcl).fun_comp _).fderiv_eq]
        exact htr0
  have hS'_dp_fin : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧ wNew pq.1 = wNew pq.2}.Finite := by
    let NewL : Set (Euc 2 × Euc 2) := (fun b : {q // q ∈ Q_fin} => (p_new (Sum.inl b), u_new (Sum.inl b))) '' Set.univ
    let NewR : Set (Euc 2 × Euc 2) := (fun b : {q // q ∈ Q_fin} => (u_new (Sum.inl b), p_new (Sum.inl b))) '' Set.univ
    refine ((S.dp_fin.union (Set.toFinite NewL)).union (Set.toFinite NewR)).subset ?_
    rintro ⟨p, q⟩ ⟨hpL, hqL, hne, hEq⟩
    by_cases hp : p ∈ Metric.ball p₁ r_p
    · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W p hp q hqL hne.symm hEq
      exact Or.inl (Or.inr ⟨b, trivial, rfl⟩)
    · by_cases hq : q ∈ Metric.ball p₁ r_p
      · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W q hq p hpL hne hEq.symm
        exact Or.inr ⟨b, trivial, rfl⟩
      · exact Or.inl (Or.inl ⟨hpL, hqL, hne, by rwa [hwNew_eq_out p hp, hwNew_eq_out q hq] at hEq⟩)
  have hS'_ext_tr : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ extDom j, IsManifoldTransverseAt 4 wNew (extSurf j) p y := by
    intro j p hpL y hyDom hEq
    by_cases hp : p ∈ Metric.ball p₁ r_p
    · obtain ⟨b, rfl, rfl, rfl⟩ := hhit_in_ball_E p hp j y hyDom hEq
      exact (hb_new_prop (Sum.inr b)).2.2.2 hEq
    · have hp_notcl : p ∉ Metric.closedBall p₁ r_p := fun hcl => by
        have hge : r_p ≤ ‖p - p₁‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hp
        have hle : ‖p - p₁‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hcl
        exact hKann_avoid p ⟨by linarith [hrp_pos], hle⟩ (Or.inr (Set.mem_iUnion.mpr ⟨j, y, hyDom, (hwNew_eq_out p hp ▸ hEq).symm⟩))
      have hEq0 : wCore p = extSurf j y := by rwa [hwNew_eq_out p hp] at hEq
      have htr0 := S.ext_tr j p hpL y hyDom hEq0
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew p) ∘ wNew) p).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew p) ∘ extSurf j) y).toLinearMap = ⊤
      rw [hwNew_eq_out p hp, ((hwNew_ev_out p hp_notcl).fun_comp _).fderiv_eq]
      exact htr0
  have hS'_ext_fin : ∀ j, {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧ py.2 ∈ extDom j ∧ wNew py.1 = extSurf j py.2}.Finite := fun j => by
    let NewE : Set (Euc 2 × Euc 2) := (fun b : {jy // jy ∈ E_fin} => (p_new (Sum.inr b), u_new (Sum.inr b))) '' Set.univ
    refine ((S.ext_fin j).union (Set.toFinite NewE)).subset ?_
    rintro ⟨p, y⟩ ⟨hpL, hyDom, hEq⟩
    by_cases hp : p ∈ Metric.ball p₁ r_p
    · obtain ⟨b, _, rfl, rfl⟩ := hhit_in_ball_E p hp j y hyDom hEq
      exact Or.inr ⟨b, trivial, rfl⟩
    · exact Or.inl ⟨hpL, hyDom, by rwa [hwNew_eq_out p hp] at hEq⟩
  let S' : CleanWhitneyState m r_W' r_top' Φ_col K_disj extSurf extDom :=
    { rW_pos := hrW'_pos
      rtop_pos := hrtop'_pos
      rtop_le := (min_le_left _ _).trans (min_le_left _ _)
      rtop_lt := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt S.rtop_lt
      Ψ_W := Ψ_new
      sm := hΨnew_sm
      bij := hΨnew_bij
      eq_top := fun z hz => by
        change S.Ψ_W (Φ_sh z) = Φ_col (topTwistDiffeo m z)
        rw [hΦsh_fix_bdry z hz]
        exact S.eq_top z (Metric.thickening_mono ((min_le_left _ _).trans (min_le_right _ _)) _ hz)
      img_sub := S.img_sub
      img_in := fun y ⟨z, hz, hzy⟩ => S.img_in ⟨Φ_sh z, hΦsh_maps z hz, hzy⟩
      disj_K := fun p hpL => by
        change wNew p ∉ K_disj
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · intro hK; exact hwNew_in_ball_avoid p (Metric.ball_subset_closedBall hp) (Or.inl (Or.inl (Or.inl hK)))
        · rw [hwNew_eq_out p hp]; exact S.disj_K p hpL
      F_disj_int := fun p hpInt q hq0 hq1 => by
        change wNew p ≠ Φ_col (parabSheetF q)
        have hle_rt : r_top' ≤ r_top := (min_le_left _ _).trans (min_le_right _ _)
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · intro hEq; exact hwNew_in_ball_avoid p (Metric.ball_subset_closedBall hp)
            (Or.inl (Or.inl (Or.inr ⟨q, ⟨by linarith, by linarith⟩, hEq.symm⟩)))
        · rw [hwNew_eq_out p hp]; exact S.F_disj_int p hpInt q (by linarith) (by linarith)
      self_tr := hS'_self_tr
      dp_fin := hS'_dp_fin
      dp_int := fun p hpL q hqL hne hEq => by
        change wNew p = wNew q at hEq
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W p hp q hqL hne.symm hEq
          exact ⟨hrp_int (Metric.ball_subset_closedBall hp), hruu_int b (Metric.ball_subset_closedBall (hb_new_prop (Sum.inl b)).1)⟩
        · by_cases hq : q ∈ Metric.ball p₁ r_p
          · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W q hq p hpL hne hEq.symm
            exact ⟨hruu_int b (Metric.ball_subset_closedBall (hb_new_prop (Sum.inl b)).1), hrp_int (Metric.ball_subset_closedBall hq)⟩
          · exact S.dp_int p hpL q hqL hne (by rwa [hwNew_eq_out p hp, hwNew_eq_out q hq] at hEq)
      ext_int := fun j p hpL y hyDom hEq => by
        change wNew p = extSurf j y at hEq
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · exact hrp_int (Metric.ball_subset_closedBall hp)
        · exact S.ext_int j p hpL y hyDom (by rwa [hwNew_eq_out p hp] at hEq)
      ext_dom_int := fun j p hpL y hyDom hEq => by
        change wNew p = extSurf j y at hEq
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · obtain ⟨b, rfl, rfl, rfl⟩ := hhit_in_ball_E p hp j y hyDom hEq
          exact hruu_eint b (Metric.ball_subset_closedBall (hb_new_prop (Sum.inr b)).1)
        · exact S.ext_dom_int j p hpL y hyDom (by rwa [hwNew_eq_out p hp] at hEq)
      ext_tr := hS'_ext_tr
      ext_fin := hS'_ext_fin
      ext_no_dp_on_W := fun j₁ j₂ y₁ hy₁ y₂ hy₂ hne hEq12 p hpL hEq => by
        change wNew p = extSurf j₁ y₁ at hEq
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · obtain ⟨b₁, rfl, rfl, rfl⟩ := hhit_in_ball_E p hp j₁ y₁ hy₁ hEq
          obtain ⟨b₂, rfl, _, rfl⟩ := hhit_in_ball_E (p_new (Sum.inr b₁)) hp j₂ y₂ hy₂ (hEq.trans hEq12)
          have hb_eq' : (Sum.inr b₁ : BType) = Sum.inr b₂ := by
            by_contra hnb; exact hb_new_disj _ _ hnb hEq12
          rcases Sum.inr.inj hb_eq' with rfl
          rcases hne with h | h <;> exact h rfl
        · exact S.ext_no_dp_on_W j₁ j₂ y₁ hy₁ y₂ hy₂ hne hEq12 p hpL (by rwa [hwNew_eq_out p hp] at hEq) }
  -- Key punchline: `S'.tripleSet ⊆ S.tripleSet \ {p₁}`, hence `S'.tripleSet.ncard < S.tripleSet.ncard`!
  have hsub_tr : S'.tripleSet ⊆ S.tripleSet \ {p₁} := by
    intro p hp
    have hball_no_two_W : ∀ a ∈ Metric.ball p₁ r_p, ∀ c₁ ∈ parabLens2D, ∀ c₂ ∈ parabLens2D,
        a ≠ c₁ → a ≠ c₂ → c₁ ≠ c₂ → wNew a = wNew c₁ → wNew a = wNew c₂ → False := by
      intro a ha c₁ hc₁L c₂ hc₂L hac1 hac2 hc12 hA1 hA2
      obtain ⟨b₁, _, rfl⟩ := hhit_in_ball_W a ha c₁ hc₁L hac1.symm hA1
      obtain ⟨b₂, _, rfl⟩ := hhit_in_ball_W a ha c₂ hc₂L hac2.symm hA2
      have hb_same : (Sum.inl b₁ : BType) = Sum.inl b₂ := by
        by_contra hnb
        have h1 : bMap (Sum.inl b₁) (u_new (Sum.inl b₁)) = bMap (Sum.inl b₂) (u_new (Sum.inl b₂)) := by
          change wCore (u_new (Sum.inl b₁)) = wCore (u_new (Sum.inl b₂))
          rw [← hwNew_eq_out _ fun h => hu_new_not_cl b₁ (Metric.ball_subset_closedBall h),
              ← hwNew_eq_out _ fun h => hu_new_not_cl b₂ (Metric.ball_subset_closedBall h)]
          exact hA1.symm.trans hA2
        exact hb_new_disj _ _ hnb h1
      rcases Sum.inl.inj hb_same with rfl; exact hc12 rfl
    -- First show `p ∉ Metric.ball p₁ r_p` (every hit inside `ball p₁ r_p` has multiplicity EXACTLY 2 by `hb_new_disj`!)
    have hp_notball : p ∉ Metric.ball p₁ r_p := by
      intro hpb
      rcases hp.2 with ⟨q₁, hq₁L, q₂, hq₂L, hne1, hne2, hne12, hEq1, hEq2⟩ | ⟨q, hqL, hne, hEq1, j, y, hyDom, hEq2⟩
      · exact hball_no_two_W p hpb q₁ hq₁L q₂ hq₂L hne1 hne2 hne12 hEq1 hEq2
      · obtain ⟨b₁, _, rfl⟩ := hhit_in_ball_W p hpb q hqL hne.symm hEq1
        obtain ⟨b₂, rfl, _, rfl⟩ := hhit_in_ball_E p hpb j y hyDom hEq2
        have h1 : bMap (Sum.inl b₁) (u_new (Sum.inl b₁)) = bMap (Sum.inr b₂) (u_new (Sum.inr b₂)) := by
          change wCore (u_new (Sum.inl b₁)) = extSurf b₂.1.1 (u_new (Sum.inr b₂))
          rw [← hwNew_eq_out _ fun h => hu_new_not_cl b₁ (Metric.ball_subset_closedBall h)]
          exact hEq1.symm.trans hEq2
        exact hb_new_disj _ _ (by simp) h1
    have hp_nep1 : p ≠ p₁ := fun h => hp_notball (h ▸ Metric.mem_ball_self hrp_pos)
    refine ⟨⟨hp.1, ?_⟩, hp_nep1⟩
    -- Moreover, NO branch `q` hitting `wNew p` can lie in `ball p₁ r_p` either (otherwise `q ∈ ball p₁ r_p` would be in `S'.tripleSet`, impossible)!
    have hno_hit_ball : ∀ q ∈ parabLens2D, q ≠ p → wNew p = wNew q → q ∉ Metric.ball p₁ r_p := by
      intro q hqL hne hEq hqb
      rcases hp.2 with ⟨q₁, hq₁L, q₂, hq₂L, hne1, hne2, hne12, hE1, hE2⟩ | ⟨q', hq'L, hne', hE1, j, y, hyDom, hE2⟩
      · by_cases hqq1 : q = q₁
        · subst hqq1
          exact hball_no_two_W q hqb p hp.1 q₂ hq₂L hne hne12 hne2 hEq.symm (hEq.symm.trans hE2)
        · exact hball_no_two_W q hqb p hp.1 q₁ hq₁L hne hqq1 hne1 hEq.symm (hEq.symm.trans hE1)
      · obtain ⟨b₁, _, rfl⟩ := hhit_in_ball_W q hqb p hp.1 hne.symm hEq.symm
        obtain ⟨b₂, rfl, _, rfl⟩ := hhit_in_ball_E q hqb j y hyDom (hEq.symm.trans hE2)
        have h1 : bMap (Sum.inl b₁) (u_new (Sum.inl b₁)) = bMap (Sum.inr b₂) (u_new (Sum.inr b₂)) := by
          change wCore (u_new (Sum.inl b₁)) = extSurf b₂.1.1 (u_new (Sum.inr b₂))
          rw [← hwNew_eq_out _ fun h => hu_new_not_cl b₁ (Metric.ball_subset_closedBall h)]
          exact hE2
        exact hb_new_disj _ _ (by simp) h1
    rcases hp.2 with ⟨q₁, hq₁L, q₂, hq₂L, hne1, hne2, hne12, hEq1, hEq2⟩ | ⟨q, hqL, hne, hEq1, j, y, hyDom, hEq2⟩
    · left
      have hq1_out := hno_hit_ball q₁ hq₁L hne1.symm hEq1
      have hq2_out := hno_hit_ball q₂ hq₂L hne2.symm hEq2
      exact ⟨q₁, hq₁L, q₂, hq₂L, hne1, hne2, hne12,
        by
          change wCore p = wCore q₁
          change wNew p = wNew q₁ at hEq1
          rwa [hwNew_eq_out p hp_notball, hwNew_eq_out q₁ hq1_out] at hEq1,
        by
          change wCore p = wCore q₂
          change wNew p = wNew q₂ at hEq2
          rwa [hwNew_eq_out p hp_notball, hwNew_eq_out q₂ hq2_out] at hEq2⟩
    · right
      have hq_out := hno_hit_ball q hqL hne.symm hEq1
      exact ⟨q, hqL, hne, by
          change wCore p = wCore q
          change wNew p = wNew q at hEq1
          rwa [hwNew_eq_out p hp_notball, hwNew_eq_out q hq_out] at hEq1,
        j, y, hyDom, by
          change wCore p = extSurf j y
          change wNew p = extSurf j y at hEq2
          rwa [hwNew_eq_out p hp_notball] at hEq2⟩
  have hlt_card : S'.tripleSet.ncard < S.tripleSet.ncard := by
    have h1 : S'.tripleSet.ncard ≤ (S.tripleSet \ {p₁}).ncard :=
      Set.ncard_le_ncard hsub_tr (S.tripleSet_finite.diff)
    have h2 : (S.tripleSet \ {p₁}).ncard < S.tripleSet.ncard :=
      Set.ncard_sdiff_singleton_lt_of_mem hp₁ S.tripleSet_finite
    exact lt_of_le_of_lt h1 h2
  exact ⟨r_W', r_top', S', (min_le_left _ _).trans (min_le_right _ _), rfl, hlt_card⟩

/-- **Global Triple-Point Elimination on a Framed Immersed Whitney Disc (`eliminate_whitney_triple_points_4d`)**:
Iterates `split_one_triple_point` by strong induction on `S.tripleSet.ncard`, returning a perturbed
`CleanWhitneyState` with **ZERO triple points** (`S'.tripleSet = ∅`)! -/
theorem eliminate_whitney_triple_points_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {r_W r_top : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (hK_cl : IsClosed K_disj)
    (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    (hext_cpt : ∀ j, IsCompact (extDom j))
    (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom) :
    ∃ (r_W' r_top' : ℝ) (S' : CleanWhitneyState m r_W' r_top' Φ_col K_disj extSurf extDom),
      r_top' ≤ r_top ∧ S'.img_sub = S.img_sub ∧ S'.tripleSet = ∅ := by
  have hind : ∀ n : ℕ, ∀ (rW rt : ℝ) (St : CleanWhitneyState m rW rt Φ_col K_disj extSurf extDom),
      St.tripleSet.ncard ≤ n →
      ∃ (r_W' r_top' : ℝ) (S' : CleanWhitneyState m r_W' r_top' Φ_col K_disj extSurf extDom),
        r_top' ≤ rt ∧ S'.img_sub = St.img_sub ∧ S'.tripleSet = ∅ := by
    intro n
    induction n with
    | zero =>
      intro rW rt St hle
      have h0 : St.tripleSet.ncard = 0 := Nat.eq_zero_of_le_zero hle
      exact ⟨rW, rt, St, le_rfl, rfl, (Set.ncard_eq_zero St.tripleSet_finite).mp h0⟩
    | succ k ih =>
      intro rW rt St hle
      by_cases hemp : St.tripleSet = ∅
      · exact ⟨rW, rt, St, le_rfl, rfl, hemp⟩
      · obtain ⟨p₁, hp₁⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨rW1, rt1, St1, hrt1, himg1, hlt1⟩ := St.split_one_triple_point hK_cl hext_sm hext_cpt hp₁
        obtain ⟨rW2, rt2, St2, hrt2, himg2, hemp2⟩ := ih rW1 rt1 St1 (by omega)
        exact ⟨rW2, rt2, St2, hrt2.trans hrt1, himg2.trans himg1, hemp2⟩
  exact hind S.tripleSet.ncard r_W r_top S le_rfl

end EliminateWhitneyTriplePoints


end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.CleanWhitneyState.split_one_triple_point
#print axioms Poincare4DModern.Core.eliminate_whitney_triple_points_4d
