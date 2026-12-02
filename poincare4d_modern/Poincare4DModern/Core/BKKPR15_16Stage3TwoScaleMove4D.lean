/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# BKKPR Ch. 15–16 Stage 3 — Triple-Point Elimination & Two-Scale Immersed Whitney Move

Completes Move B on top of `BKKPR15_16Stage3WhitneyMove4D`:
1. **`eliminate_whitney_triple_points_4d`**: local normal-bundle shift `x₀ ↦ x₀ + χ(s, y) η₀`
   inside `W.Ψ_W` eliminating ALL triple self-intersections of `W.wCore` and ALL triple
   intersections `W ∩ W ∩ extSurf` while preserving every boundary, collar, framing, and
   transversality property!
2. **`whitney_move_twoScale_core_4d`**: executes the complete two-scale immersed Whitney move on a
   framed patch `f_B` across `W`, cancelling `{p_+, p_-}` with `Φ_col ∘ parabSheetF` and producing
   `IsAlgebraicallyBalanced` opposite-sign pairs against every `extSurf j` and on self-intersections
   with ZERO triple points.
3. **`whitney_move_sphere_across_disc_4d`** & **`whitney_move_disc_across_disc_4d`**: global
   `CInfFramedSphere` and `CInfFramedDisc` wrappers!
-/

import Poincare4DModern.Core.BKKPR15_16Stage3WhitneyMove4D

noncomputable section

open Metric Set Filter Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

namespace Poincare4DModern.Core

/-! ## Part A — Eliminating Triple Points of a Framed Immersed Whitney Disc -/

section EliminateWhitneyTriplePoints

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
        ((fderiv ℝ f₁ x₀).comp ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2Prod.toContinuousLinearMap)) z₀ := by
      have ha : HasFDerivAt f₁ (fderiv ℝ f₁ x₀) (euc4ToEuc2Prod z₀).1 := by
        rw [hz₀_1]; exact (hf₁.differentiableAt (by simp)).hasFDerivAt
      have hb : HasFDerivAt (fun z => (euc4ToEuc2Prod z).1)
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2Prod.toContinuousLinearMap) z₀ :=
        ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2Prod.toContinuousLinearMap).hasFDerivAt
      exact ha.comp z₀ hb
    have h2 : HasFDerivAt (fun z => f₂ (euc4ToEuc2Prod z).2)
        ((fderiv ℝ f₂ y₀).comp ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2Prod.toContinuousLinearMap)) z₀ := by
      have ha : HasFDerivAt f₂ (fderiv ℝ f₂ y₀) (euc4ToEuc2Prod z₀).2 := by
        rw [hz₀_2]; exact (hf₂.differentiableAt (by simp)).hasFDerivAt
      have hb : HasFDerivAt (fun z => (euc4ToEuc2Prod z).2)
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2Prod.toContinuousLinearMap) z₀ :=
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ToEuc2Prod.toContinuousLinearMap).hasFDerivAt
      exact ha.comp z₀ hb
    intro v; rw [(h1.sub h2).fderiv]; rfl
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
      simp [z₀, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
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
      intro hEq; have h := S.ext_tr j₁ q₂ hq2'.1 y₁ hj1'.1 hEq.symm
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
    have hp_ne : p ≠ p₁ := fun h => by rw [h, sub_self, norm_zero] at hp; linarith [hp.1, hrp_pos]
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
      have h2 : ContinuousAt (fun v : Euc 2 => e_loc (bMap b (u_inv_b b v))) 0 := h1.comp (by rw [huinv_0 b]; exact hcu)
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
  have hΦsh_maps : ∀ z ∈ Metric.thickening r_W' parabLens4D, Φ_sh z ∈ Metric.thickening r_W parabLens4D := fun z hz => by
    rcases Metric.mem_thickening_iff.mp hz with ⟨x, hx, hdzx⟩
    refine Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩
    have hd : dist (Φ_sh z) z ≤ η₀ := by
      rw [dist_eq_norm]
      have hsq : ‖Φ_sh z - z‖ ^ 2 = (η₀ * localNormalBump2D p₁ r_p (WithLp.toLp 2 ![z 1, z 2])) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [Φ_sh, localNormalShift4D, Real.norm_eq_abs, sq_abs]
      have hbd := localNormalBump2D_bounds p₁ r_p (WithLp.toLp 2 ![z 1, z 2])
      nlinarith [norm_nonneg (Φ_sh z - z), hη₀_pos, hbd.1, hbd.2]
    exact lt_of_le_of_lt (dist_triangle (Φ_sh z) z x) (by linarith [hη₀_rW, S.rW_pos])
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
    rw [Metric.mem_ball, dist_eq_norm]
    have hbd := localNormalBump2D_bounds p₁ r_p p
    have hsq : ‖Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) - z₁‖ ^ 2 =
        (η₀ * localNormalBump2D p₁ r_p p) ^ 2 + ‖p - p₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [Φ_sh, localNormalShift4D, z₁, Real.norm_eq_abs, sq_abs]
    have hpn : ‖p - p₁‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
    have hrp_loc : r_p ≤ r_loc / 4 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [norm_nonneg (Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) - z₁), norm_nonneg (p - p₁),
      hη₀_pos, hη₀_rloc, hbd.1, hbd.2, hrloc_pos]
  have hwNew_in_ball_avoid : ∀ p ∈ Metric.closedBall p₁ r_p, wNew p ∉ K_avoid_ball := fun p hp => by
    have hmem : Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ Metric.thickening η_ball K_ball4 := by
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], ⟨p, hp, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) - WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]‖ ^ 2 =
          (η₀ * localNormalBump2D p₁ r_p p) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Φ_sh, localNormalShift4D, Real.norm_eq_abs, sq_abs]
      have hbd := localNormalBump2D_bounds p₁ r_p p
      nlinarith [norm_nonneg (Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) - WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]),
        hη₀_pos, hη₀_ball, hbd.1, hbd.2]
    exact (hηball_sub hmem).2
  have hwNew_ann_avoid : ∀ p ∈ K_ann, wNew p ∉ K_avoid_ann := fun p hp => by
    have hmem : Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ Metric.thickening η_ann K_ann4 := by
      refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], ⟨p, hp, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) - WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]‖ ^ 2 =
          (η₀ * localNormalBump2D p₁ r_p p) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Φ_sh, localNormalShift4D, Real.norm_eq_abs, sq_abs]
      have hbd := localNormalBump2D_bounds p₁ r_p p
      nlinarith [norm_nonneg (Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) - WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]),
        hη₀_pos, hη₀_ann, hbd.1, hbd.2]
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
    have hbd := (hb_η b).choose_spec.2 η₀ (by rw [abs_of_pos hη₀_pos]; exact hη₀_b b)
    have hu_in : u_new b ∈ Metric.ball (bPt b) (r_u_use b) := hbd.2.1
    have hp_in : p_new b ∈ Metric.ball p₁ (r_p / 2) := hbd.2.2
    have hpn_le : ‖p_new b - p₁‖ ≤ r_p / 2 := (Metric.mem_ball.mp hp_in).le |> fun h => by rwa [← dist_eq_norm]
    have h03 := huinv_right b _ hbd.1
    have he_eq : e_loc (bMap b (u_new b)) = Φ_sh (WithLp.toLp 2 ![(0 : ℝ), (p_new b) 0, (p_new b) 1, 0]) := by
      ext k; fin_cases k
      · simp [Φ_sh, localNormalShift4D, localNormalBump2D_eq_one hrp_pos hpn_le, h03.1]
      · simp [Φ_sh, localNormalShift4D, p_new]
      · simp [Φ_sh, localNormalShift4D, p_new]
      · simp [Φ_sh, localNormalShift4D, h03.2]
    have hsrc_u : bMap b (u_new b) ∈ e_loc.source :=
      hb_src b (u_new b) (Metric.closedBall_subset_closedBall (hruu_bds b).2 (Metric.ball_subset_closedBall hu_in))
    have hEq_b : wNew (p_new b) = bMap b (u_new b) := by
      have hth := hwNew_in_ball_z1 (p_new b) (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_lt_self hrp_pos) hp_in))
      calc wNew (p_new b) = e_loc.symm (Φ_sh (WithLp.toLp 2 ![(0 : ℝ), (p_new b) 0, (p_new b) 1, 0])) := (heloc_symm _ hth).symm
        _ = e_loc.symm (e_loc (bMap b (u_new b))) := by rw [← he_eq]
        _ = bMap b (u_new b) := e_loc.left_inv hsrc_u
    -- Transversality at `(p_new b, u_new b)`: in `e_loc`, `wNew` near `p_new b` is `(η₀, p 0, p 1, 0)`!
    have htr_b : IsManifoldTransverseAt 4 wNew (bMap b) (p_new b) (u_new b) := by
      intro _
      have hev_w : (e_loc ∘ wNew) =ᶠ[𝓝 (p_new b)] fun p : Euc 2 => WithLp.toLp 2 ![η₀, p 0, p 1, (0 : ℝ)] := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hp_in] with p hp
        have hple : ‖p - p₁‖ ≤ r_p / 2 := (by simpa [Metric.mem_ball, dist_eq_norm] using hp : ‖p - p₁‖ < r_p / 2).le
        have hth := hwNew_in_ball_z1 p (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_lt_self hrp_pos) hp))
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
            ((hd_π.hasFDerivAt.comp _ hd_ui.hasFDerivAt).congr_of_eventuallyEq hcomp_ev.symm).fderiv.symm.trans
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
        have hth := hball_th (hwNew_in_ball_z1 (p_new b) (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_lt_self hrp_pos) hp_in)))
        exact (S.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hth)).comp _ h1.contMDiff.contMDiffAt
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
      -- Use `e0 ∘ e_loc.symm` surjectivity to push `htr_eloc` to `e0`!
      let φ : Euc4 → Euc4 := e0 ∘ e_loc.symm
      let ψ : Euc4 → Euc4 := e_loc ∘ e0.symm
      have hsrc_w : wNew (p_new b) ∈ e_loc.source := hEq_b ▸ hsrc_u
      have hφ_cd : ContDiffAt ℝ ∞ φ (e_loc (wNew (p_new b))) := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas he0_max).contMDiffAt (e0.open_source.mem_nhds
          (by rw [e_loc.left_inv hsrc_w]; exact hsrc0))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas heloc_max).contMDiffAt (e_loc.open_target.mem_nhds (e_loc.map_source hsrc_w)))
      have hψ_cd : ContDiffAt ℝ ∞ ψ (e0 (wNew (p_new b))) := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas heloc_max).contMDiffAt (e_loc.open_source.mem_nhds
          (by rw [e0.left_inv hsrc0]; exact hsrc_w))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas he0_max).contMDiffAt (e0.open_target.mem_nhds (e0.map_source hsrc0)))
      have hφψ_ev : φ ∘ ψ =ᶠ[𝓝 (e0 (wNew (p_new b)))] id := by
        have hO : IsOpen (e0.target ∩ e0.symm ⁻¹' e_loc.source) :=
          e0.continuousOn_symm.isOpen_inter_preimage e0.open_target e_loc.open_source
        filter_upwards [hO.mem_nhds ⟨e0.map_source hsrc0, by change e0.symm (e0 _) ∈ _; rw [e0.left_inv hsrc0]; exact hsrc_w⟩] with z hz
        change e0 (e_loc.symm (e_loc (e0.symm z))) = z; rw [e_loc.left_inv hz.2, e0.right_inv hz.1]
      have hφ_surj : Function.Surjective (fderiv ℝ φ (e_loc (wNew (p_new b)))) := by
        have hval : ψ (e0 (wNew (p_new b))) = e_loc (wNew (p_new b)) := congrArg e_loc (e0.left_inv hsrc0)
        have hd1 : HasFDerivAt φ (fderiv ℝ φ (e_loc (wNew (p_new b)))) (ψ (e0 (wNew (p_new b)))) := by
          rw [hval]; exact (hφ_cd.differentiableAt (by simp)).hasFDerivAt
        have hcomp := ((hd1.comp _ (hψ_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hφψ_ev.symm).fderiv.symm.trans
          (hasFDerivAt_id _).fderiv
        intro w; refine ⟨fderiv ℝ ψ (e0 (wNew (p_new b))) w, ?_⟩
        simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hcomp
      have h1_ev : (e0 ∘ wNew) =ᶠ[𝓝 (p_new b)] φ ∘ (e_loc ∘ wNew) := by
        filter_upwards [hwn_at.continuousAt.preimage_mem_nhds (e_loc.open_source.mem_nhds hsrc_w)] with p hp
        change e0 (wNew p) = e0 (e_loc.symm (e_loc (wNew p))); rw [e_loc.left_inv hp]
      have h2_ev : (e0 ∘ bMap b) =ᶠ[𝓝 (u_new b)] φ ∘ (e_loc ∘ bMap b) := by
        filter_upwards [hbm_at.continuousAt.preimage_mem_nhds (e_loc.open_source.mem_nhds hsrc_u)] with u hu
        change e0 (bMap b u) = e0 (e_loc.symm (e_loc (bMap b u))); rw [e_loc.left_inv hu]
      have hd_w : DifferentiableAt ℝ (e_loc ∘ wNew) (p_new b) :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heloc_max).contMDiffAt
          (e_loc.open_source.mem_nhds hsrc_w)).comp _ hwn_at)).differentiableAt (by simp)
      have hd_b : DifferentiableAt ℝ (e_loc ∘ bMap b) (u_new b) :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heloc_max).contMDiffAt
          (e_loc.open_source.mem_nhds hsrc_u)).comp _ hbm_at)).differentiableAt (by simp)
      have hfd1 : fderiv ℝ (e0 ∘ wNew) (p_new b) = (fderiv ℝ φ (e_loc (wNew (p_new b)))).comp (fderiv ℝ (e_loc ∘ wNew) (p_new b)) :=
        (((hφ_cd.differentiableAt (by simp)).hasFDerivAt.comp _ hd_w.hasFDerivAt).congr_of_eventuallyEq h1_ev).fderiv
      have hfd2 : fderiv ℝ (e0 ∘ bMap b) (u_new b) = (fderiv ℝ φ (e_loc (wNew (p_new b)))).comp (fderiv ℝ (e_loc ∘ bMap b) (u_new b)) := by
        have hdφ : HasFDerivAt φ (fderiv ℝ φ (e_loc (wNew (p_new b)))) ((e_loc ∘ bMap b) (u_new b)) := by
          change HasFDerivAt φ _ (e_loc (bMap b (u_new b))); rw [← hEq_b]; exact (hφ_cd.differentiableAt (by simp)).hasFDerivAt
        exact ((hdφ.comp _ hd_b.hasFDerivAt).congr_of_eventuallyEq h2_ev).fderiv
      change LinearMap.range (fderiv ℝ (e0 ∘ wNew) (p_new b)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e0 ∘ bMap b) (u_new b)).toLinearMap = ⊤
      rw [eq_top_iff]; intro w _
      obtain ⟨v, rfl⟩ := hφ_surj w
      have hv : v ∈ (⊤ : Submodule ℝ Euc4) := trivial
      rw [← htr_eloc] at hv
      rcases Submodule.mem_sup.mp hv with ⟨v₁, ⟨a, rfl⟩, v₂, ⟨c, rfl⟩, hsum⟩
      rw [← hsum, map_add]
      exact Submodule.add_mem_sup ⟨a, by rw [hfd1]; rfl⟩ ⟨c, by rw [hfd2]; rfl⟩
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
      have hbd := (hb_η (Sum.inl b)).choose_spec.2 η₀ (by rw [abs_of_pos hη₀_pos]; exact hη₀_b (Sum.inl b))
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
    have hbd := (hb_η (Sum.inr b)).choose_spec.2 η₀ (by rw [abs_of_pos hη₀_pos]; exact hη₀_b (Sum.inr b))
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
    have hbd := (hb_η b₁).choose_spec.2 η₀ (by rw [abs_of_pos hη₀_pos]; exact hη₀_b b₁)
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
      have htr := (hb_new_prop (Sum.inl b)).2.2.2 hEq
      have hev := hwNew_ev_out (u_new (Sum.inl b)) (hu_new_not_cl b)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew (p_new (Sum.inl b))) ∘ wNew) (p_new (Sum.inl b))).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew (p_new (Sum.inl b))) ∘ wNew) (u_new (Sum.inl b))).toLinearMap = ⊤
      rw [(hev.fun_comp (chartAt Euc4 (wNew (p_new (Sum.inl b))))).fderiv_eq]
      exact htr
    · by_cases hq : q ∈ Metric.ball p₁ r_p
      · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W q hq p hpL hne hEq.symm
        have htr := (hb_new_prop (Sum.inl b)).2.2.2 hEq.symm
        have hev := hwNew_ev_out (u_new (Sum.inl b)) (hu_new_not_cl b)
        change LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew (u_new (Sum.inl b))) ∘ wNew) (u_new (Sum.inl b))).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chartAt Euc4 (wNew (u_new (Sum.inl b))) ∘ wNew) (p_new (Sum.inl b))).toLinearMap = ⊤
        rw [hEq.symm, (hev.fun_comp (chartAt Euc4 (wNew (p_new (Sum.inl b))))).fderiv_eq, sup_comm]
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
      img_in := fun y ⟨z, hz, rfl⟩ => S.img_in ⟨Φ_sh z, hΦsh_maps z hz, rfl⟩
      disj_K := fun p hpL => by
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · intro hK; exact hwNew_in_ball_avoid p (Metric.ball_subset_closedBall hp) (Or.inl (Or.inl (Or.inl hK)))
        · rw [hwNew_eq_out p hp]; exact S.disj_K p hpL
      F_disj_int := fun p hpInt q hq0 hq1 => by
        have hle_rt : r_top' ≤ r_top := (min_le_left _ _).trans (min_le_right _ _)
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · intro hEq; exact hwNew_in_ball_avoid p (Metric.ball_subset_closedBall hp)
            (Or.inl (Or.inl (Or.inr ⟨q, ⟨by linarith, by linarith⟩, hEq.symm⟩)))
        · rw [hwNew_eq_out p hp]; exact S.F_disj_int p hpInt q (by linarith) (by linarith)
      self_tr := hS'_self_tr
      dp_fin := hS'_dp_fin
      dp_int := fun p hpL q hqL hne hEq => by
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W p hp q hqL hne.symm hEq
          exact ⟨hrp_int (Metric.ball_subset_closedBall hp), hruu_int b (Metric.ball_subset_closedBall (hb_new_prop (Sum.inl b)).1)⟩
        · by_cases hq : q ∈ Metric.ball p₁ r_p
          · obtain ⟨b, rfl, rfl⟩ := hhit_in_ball_W q hq p hpL hne hEq.symm
            exact ⟨hruu_int b (Metric.ball_subset_closedBall (hb_new_prop (Sum.inl b)).1), hrp_int (Metric.ball_subset_closedBall hq)⟩
          · exact S.dp_int p hpL q hqL hne (by rwa [hwNew_eq_out p hp, hwNew_eq_out q hq] at hEq)
      ext_int := fun j p hpL y hyDom hEq => by
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · exact hrp_int (Metric.ball_subset_closedBall hp)
        · exact S.ext_int j p hpL y hyDom (by rwa [hwNew_eq_out p hp] at hEq)
      ext_dom_int := fun j p hpL y hyDom hEq => by
        by_cases hp : p ∈ Metric.ball p₁ r_p
        · obtain ⟨b, rfl, rfl, rfl⟩ := hhit_in_ball_E p hp j y hyDom hEq
          exact hruu_eint b (Metric.ball_subset_closedBall (hb_new_prop (Sum.inr b)).1)
        · exact S.ext_dom_int j p hpL y hyDom (by rwa [hwNew_eq_out p hp] at hEq)
      ext_tr := hS'_ext_tr
      ext_fin := hS'_ext_fin
      ext_no_dp_on_W := fun j₁ j₂ y₁ hy₁ y₂ hy₂ hne hEq12 p hpL hEq => by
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
          exact hball_no_two_W q hqb p hp.1 q₂ hq₂L hne hne12 hne2.symm hEq.symm (hEq.symm.trans hE2)
        · exact hball_no_two_W q hqb p hp.1 q₁ hq₁L hne hqq1 hne1.symm hEq.symm (hEq.symm.trans hE1)
      · obtain ⟨b₁, _, rfl⟩ := hhit_in_ball_W q hqb p hp.1 hne hEq.symm
        obtain ⟨b₂, rfl, _, rfl⟩ := hhit_in_ball_E q hqb j y hyDom (hEq.symm.trans hE2)
        have h1 : bMap (Sum.inl b₁) (u_new (Sum.inl b₁)) = bMap (Sum.inr b₂) (u_new (Sum.inr b₂)) := by
          change wCore (u_new (Sum.inl b₁)) = extSurf b₂.1.1 (u_new (Sum.inr b₂))
          rw [← hwNew_eq_out _ fun h => hu_new_not_cl b₁ (Metric.ball_subset_closedBall h)]
          exact hEq.trans hE2
        exact hb_new_disj _ _ (by simp) h1
    rcases hp.2 with ⟨q₁, hq₁L, q₂, hq₂L, hne1, hne2, hne12, hEq1, hEq2⟩ | ⟨q, hqL, hne, hEq1, j, y, hyDom, hEq2⟩
    · left
      have hq1_out := hno_hit_ball q₁ hq₁L hne1.symm hEq1
      have hq2_out := hno_hit_ball q₂ hq₂L hne2.symm hEq2
      exact ⟨q₁, hq₁L, q₂, hq₂L, hne1, hne2, hne12,
        by rwa [hwNew_eq_out p hp_notball, hwNew_eq_out q₁ hq1_out] at hEq1,
        by rwa [hwNew_eq_out p hp_notball, hwNew_eq_out q₂ hq2_out] at hEq2⟩
    · right
      have hq_out := hno_hit_ball q hqL hne.symm hEq1
      exact ⟨q, hqL, hne, by rwa [hwNew_eq_out p hp_notball, hwNew_eq_out q hq_out] at hEq1,
        j, y, hyDom, by rwa [hwNew_eq_out p hp_notball] at hEq2⟩
  have hlt_card : S'.tripleSet.ncard < S.tripleSet.ncard := by
    have h1 : S'.tripleSet.ncard ≤ (S.tripleSet \ {p₁}).ncard :=
      Set.ncard_le_ncard hsub_tr (S.tripleSet_finite.diff)
    have h2 : (S.tripleSet \ {p₁}).ncard < S.tripleSet.ncard := by
      have hdiff : (S.tripleSet \ {p₁}).ncard + 1 = S.tripleSet.ncard := by
        have hunion : (S.tripleSet \ {p₁}) ∪ {p₁} = S.tripleSet := Set.diff_union_of_subset (Set.singleton_subset_iff.mpr hp₁)
        rw [← hunion, Set.ncard_union_eq (Set.disjoint_singleton_right.mpr (fun h => h.2 rfl)) S.tripleSet_finite.diff (Set.finite_singleton p₁),
          Set.ncard_singleton]
      omega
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

/-! ## Part B — Complete Two-Scale Immersed Whitney Move on a Framed Patch -/

section TwoScalePatchMove

/-- If `p₀ ∈ parabLensInt2D` and `r_loc ≤ min ((1 - |p₀ 0|) / 4) ((1 - p₀ 0 ^ 2 - p₀ 1) / 4)`, then
ANY `p : Euc 2` with `whitneyMovedCoreVar δ ε_fun p ∈ Metric.ball (0, p₀ 0, p₀ 1, 0) r_loc` MUST
lie strictly in the moving strip (`|p 0| < ε_fun (p 1)`, `p 1 ^ 2 < 1 + δ`, `|p 1 - p₀ 0| < r_loc`)! -/
lemma whitneyMovedCoreVar_mem_ball_implies_strip
    {δ r_loc : ℝ} (hδ : 0 < δ) {ε_fun : ℝ → ℝ} (hε_pos : ∀ s, 0 < ε_fun s)
    {p₀ p : Euc 2} (hp₀ : p₀ ∈ parabLensInt2D)
    (hr_s : r_loc ≤ (1 - |p₀ 0|) / 4) (hr_y : r_loc ≤ (1 - p₀ 0 ^ 2 - p₀ 1) / 4)
    (hmem : whitneyMovedCoreVar δ ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) r_loc) :
    |p 0| < ε_fun (p 1) ∧ p 1 ^ 2 < 1 + δ ∧ |p 1 - p₀ 0| < r_loc := by
  have hd : ‖whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]‖ < r_loc := by
    simpa [Metric.mem_ball, dist_eq_norm] using hmem
  have h1 : |p 1 - p₀ 0| < r_loc := by
    have := (Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) (1 : Fin 4))
    simpa [whitneyMovedCoreVar] using this.trans_lt hd
  have h2 : |whitneyMovedHeightVar δ ε_fun (p 0) (p 1) - p₀ 1| < r_loc := by
    have := (Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) (2 : Fin 4))
    simpa [whitneyMovedCoreVar] using this.trans_lt hd
  have hnot_out : ¬ (ε_fun (p 1) ≤ |p 0| ∨ 1 + δ ≤ p 1 ^ 2) := by
    intro hout
    have hht : whitneyMovedHeightVar δ ε_fun (p 0) (p 1) = 1 - p 1 ^ 2 := by
      have hsh := whitneyShearMove4D_eq_self_of_out hδ hε_pos (z := parabSheetG p) (by simpa [parabSheetG] using hout)
      rw [whitneyShearMove4D_parabSheetG] at hsh
      exact congrArg (fun w : Euc4 => w 2) hsh
    rw [hht] at h2
    have hp1_lt1 : |p 1| < 1 := by
      have htri : |p 1| ≤ |p₀ 0| + |p 1 - p₀ 0| := by
        simpa only [add_sub_cancel] using abs_add_le (p₀ 0) (p 1 - p₀ 0)
      linarith [hp₀.1]
    have hsum_lt2 : |p 1 + p₀ 0| < 2 := (abs_add_le (p 1) (p₀ 0)).trans_lt (by linarith [hp₀.1])
    have hsq_diff : |p 1 ^ 2 - p₀ 0 ^ 2| < 2 * r_loc := by
      rw [show p 1 ^ 2 - p₀ 0 ^ 2 = (p 1 + p₀ 0) * (p 1 - p₀ 0) by ring, abs_mul]
      calc |p 1 + p₀ 0| * |p 1 - p₀ 0| ≤ 2 * |p 1 - p₀ 0| := mul_le_mul_of_nonneg_right hsum_lt2.le (abs_nonneg _)
        _ < 2 * r_loc := by linarith
    have hgap : 1 - p₀ 0 ^ 2 - p₀ 1 = ((1 - p 1 ^ 2) - p₀ 1) + (p 1 ^ 2 - p₀ 0 ^ 2) := by ring
    linarith [(abs_lt.mp h2).2, (abs_lt.mp hsq_diff).2, hgap, hr_y, h1, abs_nonneg (p 1 - p₀ 0)]
  push Not at hnot_out
  exact ⟨hnot_out.1, hnot_out.2, h1⟩

private lemma manifoldTransverseSign4D_congr_nhds
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α α' β β' : Euc 2 → M} {x y : Euc 2}
    (hα : α =ᶠ[𝓝 x] α') (hβ : β =ᶠ[𝓝 y] β') :
    manifoldTransverseSign4D orient α β x y = manifoldTransverseSign4D orient α' β' x y := by
  have hαx : α x = α' x := hα.eq_of_nhds
  unfold manifoldTransverseSign4D
  rw [hαx]
  dsimp only
  congr 1
  unfold transverseSign transverseDiffMap
  have h1 : fderiv ℝ (chartAt Euc4 (α' x) ∘ α) x = fderiv ℝ (chartAt Euc4 (α' x) ∘ α') x :=
    (hα.fun_comp (chartAt Euc4 (α' x))).fderiv_eq
  have h2 : fderiv ℝ (chartAt Euc4 (α' x) ∘ β) y = fderiv ℝ (chartAt Euc4 (α' x) ∘ β') y :=
    (hβ.fun_comp (chartAt Euc4 (α' x))).fderiv_eq
  rw [h1, h2]

private lemma manifoldTransverseSign4D_eq_pm_one_of_ne_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hEq : α x = β y) (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    manifoldTransverseSign4D orient α β x y = 1 ∨ manifoldTransverseSign4D orient α β x y = -1 := by
  have htr := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hne
  have hts := transverseSign_eq_one_or_neg_one_of_isTransverseAt (show 2 + 2 = 4 by norm_num)
    (congrArg (chartAt Euc4 (α x)) hEq) (fun _ => htr hEq)
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x)) (α x) (mem_chart_source Euc4 (α x))
  unfold manifoldTransverseSign4D
  rcases hcs with h1 | h1 <;> rcases hts with h2 | h2 <;> simp [h1, h2]

set_option maxHeartbeats 4000000 in
/-- **Master Two-Scale Immersed Whitney Move on a Framed Patch (`whitney_move_twoScale_core_4d`)**:
Takes ANY `CleanWhitneyState` `S0` (with framing twist `m`), eliminates triple points, separates
`s`-coordinates, chooses two-scale widths `ε_inner ≪ ε_outer` and zero-blending shear move
`f_moved = Ψ_W' ∘ S_move ∘ K_B`, and proves:
1. Smooth immersion `f_moved` with bijective `fderiv` on `P_G × ClosedD2`, agreeing identically with
   `f_B (·, η • smoothClamp2DR (3/2) ·)` on an open collar of `∂P_G`,
2. Image `f_moved '' (P_G × ClosedD2) ⊆ S0.img_sub`,
3. Core `f_core` unchanged outside `M_strip`, disjoint from `K_disj`, and **ZERO intersections** with
   `Φ_col ∘ parabSheetF` (cancelling `{p_+, p_-}`!),
4. **`IsAlgebraicallyBalanced`** on every external surface `extSurf j` (with exact opposite-sign pairs),
5. **`IsAlgebraicallyBalanced`** on self-intersections inside `P_G × P_G` (4 self-double points = 2
   opposite-sign pairs per self-double point of `W`),
6. **ZERO triple points** among `f_core` on `P_G` and all `extSurf j`! -/
theorem whitney_move_twoScale_core_with_homotopy_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {m : ℤ} {ρ_c r_W0 r_top0 : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hrtop0_lt : r_top0 < ρ_c / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    {K_disj : Set M} (hKdisj_cl : IsClosed K_disj)
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    {extDom : Fin N_ext → Set (Euc 2)} (hext_cpt : ∀ j, IsCompact (extDom j))
    (S0 : CleanWhitneyState m r_W0 r_top0 Φ_col K_disj extSurf extDom)
    {t_00 s_00 : ℝ} (ht00 : 0 < t_00) (hs00 : 1 < s_00)
    {U_B : Set Euc4} (hUB_open : IsOpen U_B)
    {f_B : Euc4 → M}
    (hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B U_B)
    (hfB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z))
    (hPG0_sub_UB : {z : Euc4 | |z 0| ≤ t_00 ∧ |z 1| ≤ s_00 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_B)
    (hfB_core : ∀ t s : ℝ, |t| ≤ t_00 → |s| ≤ s_00 →
      f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s]))) :
    ∃ (t_0 s_0 η : ℝ) (U_P U_col : Set (Euc 2)) (f_moved : Euc4 → M),
      0 < t_0 ∧ t_0 ≤ t_00 ∧ 1 < s_0 ∧ s_0 ≤ s_00 ∧ 0 < η ∧ η ≤ 1 ∧
      IsOpen U_P ∧ ({p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ U_P) ∧
      IsOpen U_col ∧
      ({p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
        f_moved z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))) ∧
      (∃ H_moved : ℝ → Euc4 → M,
        ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun p : ℝ × Euc4 => H_moved p.1 p.2)
          (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}) ∧
        (∀ τ : ℝ, 1 ≤ τ → ∀ z : Euc4, H_moved τ z = f_moved z) ∧
        (∀ τ : ℝ, τ ≤ 0 → ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P →
          H_moved τ z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))) ∧
        (∀ τ : ℝ, ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
          H_moved τ z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)))) ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → f_moved z ∈ S0.img_sub) ∧
      let f_core : Euc 2 → M := fun p => f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
      let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
      (∀ p ∈ P_G, f_core p ∉ K_disj) ∧
      (∃ r_F_cancel > 0, r_F_cancel ≤ r_top0 ∧
        ∀ p ∈ P_G, ∀ q : Euc 2, |q 0| ≤ 1 + r_F_cancel / 8 → |q 1| ≤ r_F_cancel / 8 →
          f_core p ≠ Φ_col (parabSheetF q)) ∧
      (∀ j : Fin N_ext,
        IsAlgebraicallyBalanced {py : Euc 2 × Euc 2 | py.1 ∈ P_G ∧ py.2 ∈ extDom j ∧ f_core py.1 = extSurf j py.2}
          (fun py => manifoldTransverseSign4D orient f_core (extSurf j) py.1 py.2)) ∧
      IsAlgebraicallyBalanced {pq : Euc 2 × Euc 2 | pq.1 ∈ P_G ∧ pq.2 ∈ P_G ∧ pq.1 ≠ pq.2 ∧ f_core pq.1 = f_core pq.2}
        (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) ∧
      (∀ p₁ ∈ P_G, ∀ p₂ ∈ P_G, ∀ p₃ ∈ P_G, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        f_core p₁ = f_core p₂ → f_core p₁ ≠ f_core p₃) ∧
      (∀ p₁ ∈ P_G, ∀ p₂ ∈ P_G, p₁ ≠ p₂ → f_core p₁ = f_core p₂ →
        ∀ j, ∀ y ∈ extDom j, f_core p₁ ≠ extSurf j y) ∧
      (∀ p ∈ P_G, ∀ j₁ j₂, ∀ y₁ ∈ extDom j₁, ∀ y₂ ∈ extDom j₂, (j₁ ≠ j₂ ∨ y₁ ≠ y₂) →
        f_core p = extSurf j₁ y₁ → f_core p ≠ extSurf j₂ y₂) := by
  classical
  -- Step 1: Eliminate all triple points of `S0`!
  obtain ⟨r_W1, r_top1, S1, hrt1_le0, hS1_img, hS1_notr⟩ :=
    eliminate_whitney_triple_points_4d hKdisj_cl hext_sm hext_cpt S0
  let wCore1 : Euc 2 → M := fun p => S1.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  -- Step 2: Enumerate unordered self-double points of `wCore1` (`Fin m_dp`) and external intersections (`Fin m_ext`)!
  let D_ord : Set (Euc 2 × Euc 2) := {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
    (pq.1 0 < pq.2 0 ∨ (pq.1 0 = pq.2 0 ∧ pq.1 1 < pq.2 1)) ∧ wCore1 pq.1 = wCore1 pq.2}
  have hDord_fin : D_ord.Finite := S1.dp_fin.subset fun pq hpq =>
    ⟨hpq.1, hpq.2.1, fun h => by rcases hpq.2.2.1 with hlt | ⟨_, hlt⟩ <;> rw [h] at hlt <;> exact lt_irrefl _ hlt, hpq.2.2.2⟩
  let L_dp : List (Euc 2 × Euc 2) := hDord_fin.toFinset.toList
  let m_dp : ℕ := L_dp.length
  let a_orig : Fin m_dp → Euc 2 := fun r => (L_dp.get r).1
  let b_orig : Fin m_dp → Euc 2 := fun r => (L_dp.get r).2
  have hdp_mem : ∀ r : Fin m_dp, (a_orig r, b_orig r) ∈ D_ord := fun r =>
    hDord_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem L_dp r))
  have hdp_ne : ∀ r : Fin m_dp, a_orig r ≠ b_orig r := fun r h => by
    rcases (hdp_mem r).2.2.1 with hlt | ⟨_, hlt⟩ <;> rw [h] at hlt <;> exact lt_irrefl _ hlt
  have hdp_int1 : ∀ r : Fin m_dp, a_orig r ∈ parabLensInt2D ∧ b_orig r ∈ parabLensInt2D := fun r =>
    S1.dp_int (a_orig r) (hdp_mem r).1 (b_orig r) (hdp_mem r).2.1 (hdp_ne r) (hdp_mem r).2.2.2
  have hdp_nodup : L_dp.Nodup := Finset.nodup_toList _
  have hdp_all_disj : ∀ r₁ r₂ : Fin m_dp, r₁ ≠ r₂ →
      a_orig r₁ ≠ a_orig r₂ ∧ a_orig r₁ ≠ b_orig r₂ ∧ b_orig r₁ ≠ a_orig r₂ ∧ b_orig r₁ ≠ b_orig r₂ := by
    intro r₁ r₂ hne
    have hpair_ne : (a_orig r₁, b_orig r₁) ≠ (a_orig r₂, b_orig r₂) := fun h =>
      hne (hdp_nodup.get_inj_iff.mp h)
    have hno3 : ∀ p q₁ q₂ : Euc 2, p ∈ parabLens2D → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
        p ≠ q₁ → p ≠ q₂ → wCore1 p = wCore1 q₁ → wCore1 p = wCore1 q₂ → q₁ = q₂ := by
      intro p q₁ q₂ hpL hq1L hq2L h1 h2 hE1 hE2
      by_contra hqne
      have hmem : p ∈ S1.tripleSet := ⟨hpL, Or.inl ⟨q₁, hq1L, q₂, hq2L, h1, h2, hqne, hE1, hE2⟩⟩
      rw [hS1_notr] at hmem; exact hmem
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hpair_ne; refine Prod.ext h ?_
      exact hno3 (a_orig r₁) (b_orig r₁) (b_orig r₂) (hdp_mem r₁).1 (hdp_mem r₁).2.1 (hdp_mem r₂).2.1
        (hdp_ne r₁) (h ▸ hdp_ne r₂) (hdp_mem r₁).2.2.2 (h ▸ (hdp_mem r₂).2.2.2)
    · intro h
      have hb_eq : b_orig r₁ = a_orig r₂ :=
        hno3 (a_orig r₁) (b_orig r₁) (a_orig r₂) (hdp_mem r₁).1 (hdp_mem r₁).2.1 (hdp_mem r₂).1
          (hdp_ne r₁) (h ▸ (hdp_ne r₂).symm) (hdp_mem r₁).2.2.2 (h ▸ (hdp_mem r₂).2.2.2.symm)
      rcases (hdp_mem r₁).2.2.1 with h1 | ⟨h1a, h1b⟩ <;> rcases (hdp_mem r₂).2.2.1 with h2 | ⟨h2a, h2b⟩ <;>
        rw [h, hb_eq] at * <;> linarith
    · intro h
      have ha_eq : a_orig r₁ = b_orig r₂ :=
        hno3 (b_orig r₁) (a_orig r₁) (b_orig r₂) (hdp_mem r₁).2.1 (hdp_mem r₁).1 (hdp_mem r₂).2.1
          (hdp_ne r₁).symm (h ▸ hdp_ne r₂) (hdp_mem r₁).2.2.2.symm (h ▸ (hdp_mem r₂).2.2.2)
      rcases (hdp_mem r₁).2.2.1 with h1 | ⟨h1a, h1b⟩ <;> rcases (hdp_mem r₂).2.2.1 with h2 | ⟨h2a, h2b⟩ <;>
        rw [h, ha_eq] at * <;> linarith
    · intro h; apply hpair_ne; refine Prod.ext ?_ h
      exact hno3 (b_orig r₁) (a_orig r₁) (a_orig r₂) (hdp_mem r₁).2.1 (hdp_mem r₁).1 (hdp_mem r₂).1
        (hdp_ne r₁).symm (h ▸ (hdp_ne r₂).symm) (hdp_mem r₁).2.2.2.symm (h ▸ (hdp_mem r₂).2.2.2.symm)
  let E_all : Set (Fin N_ext × Euc 2 × Euc 2) :=
    {jpy | jpy.2.1 ∈ parabLens2D ∧ jpy.2.2 ∈ extDom jpy.1 ∧ wCore1 jpy.2.1 = extSurf jpy.1 jpy.2.2}
  have hEall_fin : E_all.Finite := by
    have hsub : E_all ⊆ ⋃ j : Fin N_ext, (fun py : Euc 2 × Euc 2 => (j, py)) ''
        {py : Euc 2 × Euc 2 | py.1 ∈ parabLens2D ∧ py.2 ∈ extDom j ∧ wCore1 py.1 = extSurf j py.2} := by
      rintro ⟨j, p, y⟩ h; exact Set.mem_iUnion.mpr ⟨j, (p, y), h, rfl⟩
    exact (Set.finite_iUnion fun j => (S1.ext_fin j).image _).subset hsub
  let L_ext : List (Fin N_ext × Euc 2 × Euc 2) := hEall_fin.toFinset.toList
  let m_ext : ℕ := L_ext.length
  let j_ext : Fin m_ext → Fin N_ext := fun k => (L_ext.get k).1
  let p_orig : Fin m_ext → Euc 2 := fun k => (L_ext.get k).2.1
  let y_ext : Fin m_ext → Euc 2 := fun k => (L_ext.get k).2.2
  have hext_mem : ∀ k : Fin m_ext, p_orig k ∈ parabLens2D ∧ y_ext k ∈ extDom (j_ext k) ∧
      wCore1 (p_orig k) = extSurf (j_ext k) (y_ext k) := fun k =>
    hEall_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem L_ext k))
  have hext_int1 : ∀ k : Fin m_ext, p_orig k ∈ parabLensInt2D := fun k =>
    S1.ext_int (j_ext k) (p_orig k) (hext_mem k).1 (y_ext k) (hext_mem k).2.1 (hext_mem k).2.2
  have hext_nodup : L_ext.Nodup := Finset.nodup_toList _
  have hext_p_inj : Function.Injective p_orig := fun k₁ k₂ hEq => by
    by_contra hne
    have hne_tr : (j_ext k₁, p_orig k₁, y_ext k₁) ≠ (j_ext k₂, p_orig k₂, y_ext k₂) := fun h =>
      hne (hext_nodup.get_inj_iff.mp h)
    have hjy_ne : j_ext k₁ ≠ j_ext k₂ ∨ y_ext k₁ ≠ y_ext k₂ := by
      by_contra hnot; push Not at hnot
      exact hne_tr (Prod.ext hnot.1 (Prod.ext hEq hnot.2))
    exact S1.ext_no_dp_on_W (j_ext k₁) (j_ext k₂) (y_ext k₁) (hext_mem k₁).2.1 (y_ext k₂) (hext_mem k₂).2.1
      hjy_ne ((hext_mem k₁).2.2.symm.trans (hEq ▸ (hext_mem k₂).2.2)) (p_orig k₁) (hext_mem k₁).1 (hext_mem k₁).2.2
  have hext_disj_dp : ∀ (k : Fin m_ext) (r : Fin m_dp), p_orig k ≠ a_orig r ∧ p_orig k ≠ b_orig r := by
    intro k r; constructor <;> intro hEq
    · have hmem : a_orig r ∈ S1.tripleSet := ⟨(hdp_mem r).1, Or.inr ⟨b_orig r, (hdp_mem r).2.1, hdp_ne r,
        (hdp_mem r).2.2.2, j_ext k, y_ext k, (hext_mem k).2.1, hEq ▸ (hext_mem k).2.2⟩⟩
      rw [hS1_notr] at hmem; exact hmem
    · have hmem : b_orig r ∈ S1.tripleSet := ⟨(hdp_mem r).2.1, Or.inr ⟨a_orig r, (hdp_mem r).1, (hdp_ne r).symm,
        (hdp_mem r).2.2.2.symm, j_ext k, y_ext k, (hext_mem k).2.1, hEq ▸ (hext_mem k).2.2⟩⟩
      rw [hS1_notr] at hmem; exact hmem
  -- Step 3: Horizontal interior shear `separate_whitney_dp_s_coords` separating ALL `s`-coordinates!
  let P_bad : Set (Euc 2) := Set.range a_orig ∪ Set.range b_orig ∪ Set.range p_orig
  have hPbad_fin : P_bad.Finite := ((Set.finite_range a_orig).union (Set.finite_range b_orig)).union (Set.finite_range p_orig)
  have hPbad_int : P_bad ⊆ parabLensInt2D := by
    rintro p ((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨k, rfl⟩)
    · exact (hdp_int1 r).1
    · exact (hdp_int1 r).2
    · exact hext_int1 k
  obtain ⟨Φ_sh, Φ_sh2, r_W2, r_top2, hrW2_pos, hrW2_le, hrtop2_pos, hrtop2_leW, hrtop2_le1,
    hΦsh_cd, hΦsh_inv_cd, hΦsh2_cd, hΦsh2_inv_cd, hΦsh_emb, hΦsh_inv_emb,
    hΦsh2_lens, hΦsh2_int, hΦsh_th_sub, hΦsh_fix_bdry, hsep_s⟩ :=
    separate_whitney_dp_s_coords S1.rW_pos S1.rtop_pos hPbad_fin hPbad_int
  let Ψ_W : Euc4 → M := S1.Ψ_W ∘ Φ_sh.symm
  let wCore : Euc 2 → M := fun p => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  have hwCore_eq : ∀ p : Euc 2, wCore p = wCore1 (Φ_sh2.symm p) := fun p => by
    change S1.Ψ_W (Φ_sh.symm (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) = _
    rw [hΦsh_inv_emb p]
  let a_dp : Fin m_dp → Euc 2 := fun r => Φ_sh2 (a_orig r)
  let b_dp : Fin m_dp → Euc 2 := fun r => Φ_sh2 (b_orig r)
  let p_ext : Fin m_ext → Euc 2 := fun k => Φ_sh2 (p_orig k)
  have ha_int : ∀ r, a_dp r ∈ parabLensInt2D := fun r => (hΦsh2_int _).mpr (hdp_int1 r).1
  have hb_int : ∀ r, b_dp r ∈ parabLensInt2D := fun r => (hΦsh2_int _).mpr (hdp_int1 r).2
  have hp_int : ∀ k, p_ext k ∈ parabLensInt2D := fun k => (hΦsh2_int _).mpr (hext_int1 k)
  have hΨW_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W2 parabLens4D) :=
    S1.sm.comp hΦsh_inv_cd.contMDiff.contMDiffOn fun z hz => hΦsh_th_sub ⟨z, hz, rfl⟩
  have hΦsh_inv_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ Φ_sh.symm z) := fun z => by
    have hcomp : (Φ_sh : Euc4 → Euc4) ∘ Φ_sh.symm = id := funext Φ_sh.apply_symm_apply
    have h1 := ((hΦsh_cd.differentiable (by simp) _).hasFDerivAt.comp z
      (hΦsh_inv_cd.differentiable (by simp) z).hasFDerivAt).fderiv
    rw [hcomp, fderiv_id] at h1
    have hinj : Function.Injective (fderiv ℝ Φ_sh.symm z) := fun u v hEq => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) h1
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [ha, hb, hEq]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hΨW_bij : ∀ z ∈ Metric.thickening r_W2 parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z) := fun z hz => by
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (S1.Ψ_W (Φ_sh.symm z)) ∘ S1.Ψ_W) (Φ_sh.symm z) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S1.Ψ_W (Φ_sh.symm z))) (S1.Ψ_W (Φ_sh.symm z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) (mem_chart_source Euc4 _)
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ (S1.sm.contMDiffAt
        (Metric.isOpen_thickening.mem_nhds (hΦsh_th_sub ⟨z, hz, rfl⟩))))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ Φ_sh.symm z := hΦsh_inv_cd.differentiable (by simp) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S1.Ψ_W (Φ_sh.symm z)) ∘ S1.Ψ_W) ∘ Φ_sh.symm) z)
    rw [(hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv]
    exact (S1.bij (Φ_sh.symm z) (hΦsh_th_sub ⟨z, hz, rfl⟩)).comp (hΦsh_inv_bij z)
  have hΨW_eq_top : ∀ z ∈ Metric.thickening r_top2 parabLensBdry4D, Ψ_W z = Φ_col (topTwistDiffeo m z) := fun z hz => by
    change S1.Ψ_W (Φ_sh.symm z) = Φ_col (topTwistDiffeo m z)
    rw [(hΦsh_fix_bdry z hz).2]
    exact S1.eq_top z (Metric.thickening_mono hrtop2_le1 _ hz)
  have hΦsh2_inv_bij : ∀ p : Euc 2, Function.Bijective (fderiv ℝ Φ_sh2.symm p) := fun p => by
    have hcomp : (Φ_sh2 : Euc 2 → Euc 2) ∘ Φ_sh2.symm = id := funext Φ_sh2.apply_symm_apply
    have h1 := ((hΦsh2_cd.differentiable (by simp) _).hasFDerivAt.comp p
      (hΦsh2_inv_cd.differentiable (by simp) p).hasFDerivAt).fderiv
    rw [hcomp, fderiv_id] at h1
    have hinj : Function.Injective (fderiv ℝ Φ_sh2.symm p) := fun u v hEq => by
      have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L u) h1
      have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [ha, hb, hEq]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hwCore_tr_ext : ∀ k : Fin m_ext, IsManifoldTransverseAt 4 wCore (extSurf (j_ext k)) (p_ext k) (y_ext k) := fun k hEq => by
    have hEq1 : wCore1 (p_orig k) = extSurf (j_ext k) (y_ext k) := (hext_mem k).2.2
    have htr1 := S1.ext_tr (j_ext k) (p_orig k) (hext_mem k).1 (y_ext k) (hext_mem k).2.1 hEq1
    have hcomp_eq : chartAt Euc4 (wCore (p_ext k)) ∘ wCore = (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) ∘ Φ_sh2.symm := by
      funext p; dsimp only [Function.comp_def]; rw [hwCore_eq p, hwCore_eq (p_ext k), Φ_sh2.symm_apply_apply]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (wCore1 (p_orig k))) (wCore1 (p_orig k)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) (mem_chart_source Euc4 _)
      have hcore_in : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
        refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contMDiff
        fin_cases i; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
      have hsm1 := (S1.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening S1.rW_pos parabLens4D ⟨rfl, rfl, (hext_mem k).1.1, (hext_mem k).1.2.1, (hext_mem k).1.2.2⟩))).comp _ hcore_in.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hsm1)).differentiableAt (by simp)
    have hfd_w : fderiv ℝ (chartAt Euc4 (wCore (p_ext k)) ∘ wCore) (p_ext k) =
        (fderiv ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k)).comp (fderiv ℝ Φ_sh2.symm (p_ext k)) := by
      rw [hcomp_eq]
      have h1 : HasFDerivAt (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1)
          (fderiv ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k)) (Φ_sh2.symm (p_ext k)) := by
        rw [Φ_sh2.symm_apply_apply]; exact hd1.hasFDerivAt
      exact (h1.comp (p_ext k) (hΦsh2_inv_cd.differentiable (by simp) (p_ext k)).hasFDerivAt).fderiv
    have hrange_eq : LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (p_ext k)) ∘ wCore) (p_ext k)).toLinearMap =
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k)).toLinearMap := by
      rw [hfd_w]
      change LinearMap.range ((fderiv ℝ (chartAt Euc4 (wCore1 (p_orig k)) ∘ wCore1) (p_orig k)).toLinearMap.comp (fderiv ℝ Φ_sh2.symm (p_ext k)).toLinearMap) = _
      rw [LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (hΦsh2_inv_bij (p_ext k)).2, Submodule.map_top]
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (p_ext k)) ∘ wCore) (p_ext k)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (p_ext k)) ∘ extSurf (j_ext k)) (y_ext k)).toLinearMap = ⊤
    rw [hrange_eq, hwCore_eq (p_ext k), Φ_sh2.symm_apply_apply]
    exact htr1
  have hwCore_tr_dp : ∀ r : Fin m_dp, IsManifoldTransverseAt 4 wCore wCore (b_dp r) (a_dp r) := fun r hEq => by
    have hEq1 : wCore1 (b_orig r) = wCore1 (a_orig r) := (hdp_mem r).2.2.2.symm
    have htr1 := S1.self_tr (b_orig r) (hdp_mem r).2.1 (a_orig r) (hdp_mem r).1 (hdp_ne r).symm hEq1
    have hch_eq : wCore (b_dp r) = wCore1 (b_orig r) := by rw [hwCore_eq, Φ_sh2.symm_apply_apply]
    have hcomp_eq : chartAt Euc4 (wCore (b_dp r)) ∘ wCore = (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) ∘ Φ_sh2.symm := by
      funext p; dsimp only [Function.comp_def]; rw [hch_eq, hwCore_eq p]
    have hcore_in : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)).contMDiff
      fin_cases i; exact contDiff_const; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff; exact contDiff_const
    have hrange_at : ∀ p_o : Euc 2, p_o ∈ parabLens2D → wCore1 p_o = wCore1 (b_orig r) →
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (Φ_sh2 p_o)).toLinearMap =
          LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o).toLinearMap := fun p_o hpL hpoEq => by
      have hd1 : DifferentiableAt ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o := by
        have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (wCore1 (b_orig r))) (wCore1 p_o) := by
          rw [hpoEq]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _) (mem_chart_source Euc4 _)
        have hsm1 := (S1.sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (Metric.self_subset_thickening S1.rW_pos parabLens4D ⟨rfl, rfl, hpL.1, hpL.2.1, hpL.2.2⟩))).comp _ hcore_in.contMDiffAt
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hsm1)).differentiableAt (by simp)
      have hfd : fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (Φ_sh2 p_o) =
          (fderiv ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o).comp (fderiv ℝ Φ_sh2.symm (Φ_sh2 p_o)) := by
        rw [hcomp_eq]
        have h1 : HasFDerivAt (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1)
            (fderiv ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o) (Φ_sh2.symm (Φ_sh2 p_o)) := by
          rw [Φ_sh2.symm_apply_apply]; exact hd1.hasFDerivAt
        exact (h1.comp (Φ_sh2 p_o) (hΦsh2_inv_cd.differentiable (by simp) (Φ_sh2 p_o)).hasFDerivAt).fderiv
      rw [hfd]
      change LinearMap.range ((fderiv ℝ (chartAt Euc4 (wCore1 (b_orig r)) ∘ wCore1) p_o).toLinearMap.comp (fderiv ℝ Φ_sh2.symm (Φ_sh2 p_o)).toLinearMap) = _
      rw [LinearMap.range_comp,
        LinearMap.range_eq_top.mpr (hΦsh2_inv_bij (Φ_sh2 p_o)).2, Submodule.map_top]
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (b_dp r)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (a_dp r)).toLinearMap = ⊤
    rw [hrange_at (b_orig r) (hdp_mem r).2.1 rfl, hrange_at (a_orig r) (hdp_mem r).1 (hdp_mem r).2.2.2]
    exact htr1
  -- Step 4: Minimum `s`-spacing `δ_s0` across ALL `a_dp, b_dp, p_ext`, and boundary clearance `r_clr`!
  let S_all : Finset (Euc 2) := (Finset.univ.image a_dp) ∪ (Finset.univ.image b_dp) ∪ (Finset.univ.image p_ext)
  have hSall_s_inj : ∀ p ∈ S_all, ∀ q ∈ S_all, p ≠ q → p 0 ≠ q 0 := fun p hp q hq hne => by
    have hmem : ∀ x ∈ S_all, Φ_sh2.symm x ∈ P_bad := fun x hx => by
      simp only [S_all, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with (⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨k, rfl⟩
      · exact Or.inl (Or.inl ⟨r, (Φ_sh2.symm_apply_apply _).symm⟩)
      · exact Or.inl (Or.inr ⟨r, (Φ_sh2.symm_apply_apply _).symm⟩)
      · exact Or.inr ⟨k, (Φ_sh2.symm_apply_apply _).symm⟩
    have h1 := hsep_s (Φ_sh2.symm p) (hmem p hp) (Φ_sh2.symm q) (hmem q hq)
      (fun h => hne (Φ_sh2.symm.injective h))
    simpa [Φ_sh2.apply_symm_apply] using h1
  have hSall_int : ∀ p ∈ S_all, p ∈ parabLensInt2D := fun p hp => by
    simp only [S_all, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with (⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨k, rfl⟩
    · exact ha_int r
    · exact hb_int r
    · exact hp_int k
  let pairs_s := (S_all ×ˢ S_all).filter fun pq => pq.1 ≠ pq.2
  let d_s_min : ℝ := if hne : pairs_s.Nonempty then (pairs_s.image fun pq => |pq.1 0 - pq.2 0|).min' (hne.image _) else 1
  have hds_min_pos : 0 < d_s_min := by
    dsimp [d_s_min]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
      rcases Finset.mem_filter.mp hpq with ⟨hpr, hne_pq⟩
      rcases Finset.mem_product.mp hpr with ⟨hp1, hp2⟩
      exact abs_pos.mpr (sub_ne_zero.mpr (hSall_s_inj pq.1 hp1 pq.2 hp2 hne_pq))
    · exact zero_lt_one
  let d_y_min : ℝ := if hne : S_all.Nonempty then
    (S_all.image fun p => min ((1 - |p 0|) / 4) (min ((1 - p 0 ^ 2 - p 1) / 4) ((p 1 - (p 0 ^ 2 - 1)) / 4))).min' (hne.image _) else 1
  have hdy_min_pos : 0 < d_y_min := by
    dsimp [d_y_min]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      have hint := hSall_int p hp
      exact lt_min (by linarith [hint.1]) (lt_min (by linarith [hint.2.2]) (by linarith [hint.2.1]))
    · exact zero_lt_one
  let r_loc0 : ℝ := min (d_s_min / 8) (min (d_y_min / 2) (r_W2 / 4))
  have hrloc0_pos : 0 < r_loc0 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Also minimum separation between `y_ext k₁, y_ext k₂` with `j_ext k₁ = j_ext k₂` and `k₁ ≠ k₂`!
  let pairs_y := (Finset.univ ×ˢ Finset.univ : Finset (Fin m_ext × Fin m_ext)).filter fun kk =>
    kk.1 ≠ kk.2 ∧ j_ext kk.1 = j_ext kk.2
  let d_y_ext : ℝ := if hne : pairs_y.Nonempty then (pairs_y.image fun kk => ‖y_ext kk.1 - y_ext kk.2‖).min' (hne.image _) else 1
  have hdyext_pos : 0 < d_y_ext := by
    dsimp [d_y_ext]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨kk, hkk, rfl⟩
      rcases Finset.mem_filter.mp hkk with ⟨_, hne_k, hj_eq⟩
      refine norm_sub_pos_iff.mpr fun hy_eq => hne_k ?_
      have hp_eq : p_orig kk.1 = p_orig kk.2 := by
        by_contra hpn
        have hW_eq : wCore1 (p_orig kk.1) = wCore1 (p_orig kk.2) := by
          rw [(hext_mem kk.1).2.2, (hext_mem kk.2).2.2, hj_eq, hy_eq]
        have hmem : p_orig kk.1 ∈ S1.tripleSet := ⟨(hext_mem kk.1).1, Or.inr ⟨p_orig kk.2, (hext_mem kk.2).1, hpn,
          hW_eq, j_ext kk.1, y_ext kk.1, (hext_mem kk.1).2.1, (hext_mem kk.1).2.2⟩⟩
        rw [hS1_notr] at hmem; exact hmem
      exact hext_p_inj hp_eq
    · exact zero_lt_one
  -- Step 5: Run `whitneyMove_local_pair_of_transverse_graph` at EVERY `p_ext k` AND EVERY `b_dp r`!
  have hext_loc : ∀ k : Fin m_ext, ∃ (r_loc r_y δ_s_loc : ℝ),
      0 < r_loc ∧ r_loc ≤ r_loc0 ∧ 0 < r_y ∧ r_y ≤ d_y_ext / 4 ∧ 0 < δ_s_loc ∧ δ_s_loc ≤ r_loc ∧
      Metric.ball (y_ext k) r_y ⊆ extDom (j_ext k) ∧
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc ⊆ Metric.thickening r_W2 parabLens4D ∧
      Set.InjOn Ψ_W (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc) ∧
      (∀ y ∈ Metric.closedBall (y_ext k) r_y,
        extSurf (j_ext k) y ∈ Ψ_W '' Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc) ∧
      ∀ δ_mv : ℝ, 0 < δ_mv → ∃ ε_max : ℝ, 0 < ε_max ∧
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_max →
        (∀ s, |s - (p_ext k) 0| ≤ δ_s_loc → ε_fun s = ε) →
        ∃ (p_pos p_neg y_pos y_neg : Euc 2),
          0 < p_pos 0 ∧ p_pos 0 < ε ∧ -ε < p_neg 0 ∧ p_neg 0 < 0 ∧
          |p_pos 1 - (p_ext k) 0| < δ_s_loc ∧ |p_neg 1 - (p_ext k) 0| < δ_s_loc ∧
          whitneyMovedCoreVar δ_mv ε_fun p_pos ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc ∧
          whitneyMovedCoreVar δ_mv ε_fun p_neg ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc ∧
          y_pos ∈ Metric.ball (y_ext k) r_y ∧ y_neg ∈ Metric.ball (y_ext k) r_y ∧
          p_pos ≠ p_neg ∧ y_pos ≠ y_neg ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pos) = extSurf (j_ext k) y_pos ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_neg) = extSurf (j_ext k) y_neg ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) p_pos y_pos ≠ 0 ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) p_pos y_pos =
            -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) p_neg y_neg ∧
          (∀ p : Euc 2, ∀ y ∈ Metric.closedBall (y_ext k) r_y,
            |p 0| ≤ ε → |p 1 - (p_ext k) 0| ≤ δ_s_loc →
            whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) r_loc →
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = extSurf (j_ext k) y →
            (p = p_pos ∧ y = y_pos) ∨ (p = p_neg ∧ y = y_neg)) := fun k => by
    have hy_int := S1.ext_dom_int (j_ext k) (p_orig k) (hext_mem k).1 (y_ext k) (hext_mem k).2.1 (hext_mem k).2.2
    obtain ⟨r_yi, hryi_pos, hryi_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (y_ext k) hy_int
    obtain ⟨rl, ry, δs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      whitneyMove_local_pair_of_transverse_graph orient hrW2_pos hΨW_sm hΨW_bij (hp_int k) (hext_sm (j_ext k))
        (by change wCore (p_ext k) = _; rw [hwCore_eq, Φ_sh2.symm_apply_apply]; exact (hext_mem k).2.2)
        (hwCore_tr_ext k) hrloc0_pos (lt_min (show (0 : ℝ) < d_y_ext / 4 by positivity) hryi_pos)
    exact ⟨rl, ry, δs, h1, h2, h3, h4.trans (min_le_left _ _), h5, h6,
      (Metric.ball_subset_ball (h4.trans (min_le_right _ _))).trans (hryi_sub.trans interior_subset),
      h7, h8, h9, h10⟩
  choose r_loc_ext r_y_ext δ_s_ext hrle_pos hrle_le hrye_pos hrye_le hδse_pos hδse_le hrye_in_dom hbe_th hbe_inj hbe_cov hext_pair using hext_loc
  -- Global smooth extension `wCore_glob` of `wCore` near `a_dp r` (using `smoothClamp2DR` into `ball (a_dp r) (d_y_min/2)`)!
  let wCore_at_a : Fin m_dp → Euc 2 → M := fun r p =>
    wCore (a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r))
  have hwa_in_int : ∀ r (p : Euc 2), a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r) ∈ parabLensInt2D := fun r p => by
    have hlt : ‖smoothClamp2DR (d_y_min / 4) (p - a_dp r)‖ < d_y_min / 2 := by
      have := smoothClamp2DR_norm_lt (by positivity : (0 : ℝ) < d_y_min / 4) (p - a_dp r); linarith
    have ha_mem : a_dp r ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
    have hdy_le : d_y_min ≤ min ((1 - |(a_dp r) 0|) / 4) (min ((1 - (a_dp r) 0 ^ 2 - (a_dp r) 1) / 4)
        (((a_dp r) 1 - ((a_dp r) 0 ^ 2 - 1)) / 4)) := by
      dsimp only [d_y_min]; rw [dif_pos ⟨a_dp r, ha_mem⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a_dp r, ha_mem, rfl⟩)
    set q := a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r)
    have hq_dist : ‖q - a_dp r‖ < d_y_min / 2 := by simpa [q] using hlt
    have h0 : |q 0 - (a_dp r) 0| < d_y_min / 2 :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (q - a_dp r) (0 : Fin 2))).trans_lt hq_dist
    have h1 : |q 1 - (a_dp r) 1| < d_y_min / 2 :=
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (q - a_dp r) (1 : Fin 2))).trans_lt hq_dist
    have ha_lt1 : |(a_dp r) 0| < 1 := (ha_int r).1
    have hq0_lt1 : |q 0| < 1 := by
      have htri : |q 0| ≤ |(a_dp r) 0| + |q 0 - (a_dp r) 0| := by
        simpa only [add_sub_cancel] using abs_add_le ((a_dp r) 0) (q 0 - (a_dp r) 0)
      have : d_y_min ≤ (1 - |(a_dp r) 0|) / 4 := hdy_le.trans (min_le_left _ _)
      linarith
    have hsq_diff : |q 0 ^ 2 - (a_dp r) 0 ^ 2| < d_y_min := by
      rw [show q 0 ^ 2 - (a_dp r) 0 ^ 2 = (q 0 + (a_dp r) 0) * (q 0 - (a_dp r) 0) by ring, abs_mul]
      have hsum : |q 0 + (a_dp r) 0| < 2 := (abs_add_le (q 0) ((a_dp r) 0)).trans_lt (by linarith)
      calc |q 0 + (a_dp r) 0| * |q 0 - (a_dp r) 0| ≤ 2 * |q 0 - (a_dp r) 0| := mul_le_mul_of_nonneg_right hsum.le (abs_nonneg _)
        _ < d_y_min := by linarith
    have hdy_hi : d_y_min ≤ (1 - (a_dp r) 0 ^ 2 - (a_dp r) 1) / 4 :=
      hdy_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hdy_lo : d_y_min ≤ ((a_dp r) 1 - ((a_dp r) 0 ^ 2 - 1)) / 4 :=
      hdy_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨hq0_lt1, by linarith [(abs_lt.mp h1).1, (abs_lt.mp hsq_diff).2, hdy_lo, hdy_min_pos],
      by linarith [(abs_lt.mp h1).2, (abs_lt.mp hsq_diff).1, hdy_hi, hdy_min_pos]⟩
  have hwa_sm : ∀ r : Fin m_dp, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (wCore_at_a r) := fun r => by
    have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ),
        (a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r)) 0,
        (a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r)) 1, 0]) := by
      have ha_cd : ContDiff ℝ ∞ (fun p : Euc 2 => a_dp r + smoothClamp2DR (d_y_min / 4) (p - a_dp r)) :=
        contDiff_const.add ((smoothClamp2DR_contDiff (d_y_min / 4)).comp (contDiff_id.sub contDiff_const))
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp ha_cd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp ha_cd
      · exact contDiff_const
    exact hΨW_sm.comp_contMDiff h1.contMDiff fun p =>
      Metric.self_subset_thickening hrW2_pos parabLens4D
        ⟨rfl, rfl, (hwa_in_int r p).1.le, (hwa_in_int r p).2.1.le, (hwa_in_int r p).2.2.le⟩
  have hwa_eq_near : ∀ r : Fin m_dp, ∀ p : Euc 2, ‖p - a_dp r‖ ≤ d_y_min / 4 → wCore_at_a r p = wCore p := fun r p hp => by
    dsimp only [wCore_at_a]; rw [smoothClamp2DR_eq_self (by positivity) hp, add_sub_cancel]
  -- Injective radius `r_a r ≤ min r_loc0 (d_y_min / 4)` around `z_{a_dp r}` for `Ψ_W` (chosen BEFORE `hdp_b_loc` so `r_a_y r ≤ r_a r / 2`!)
  have hr_a_ex : ∀ r : Fin m_dp, ∃ r_a > 0, r_a ≤ min r_loc0 (d_y_min / 4) ∧
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) r_a ⊆ Metric.thickening r_W2 parabLens4D ∧
      Set.InjOn Ψ_W (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) r_a) := fun r => by
    let za : Euc4 := WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]
    have hza_th : za ∈ Metric.thickening r_W2 parabLens4D :=
      Metric.self_subset_thickening hrW2_pos parabLens4D ⟨rfl, rfl, (ha_int r).1.le, (ha_int r).2.1.le, (ha_int r).2.2.le⟩
    obtain ⟨Wloc, hWloc_open, hza_W, hWloc_sub, hWloc_inj⟩ :=
      exists_open_nhds_injOn_of_bij_fderiv_4d Metric.isOpen_thickening hΨW_sm hza_th (hΨW_bij za hza_th)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hWloc_open za hza_W
    refine ⟨min ρ (min r_loc0 (d_y_min / 4)), lt_min hρ_pos (lt_min hrloc0_pos (by positivity)), min_le_right _ _,
      ((Metric.ball_subset_ball (min_le_left _ _)).trans hρ_sub).trans hWloc_sub,
      hWloc_inj.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hρ_sub)⟩
  choose r_a hra_pos hra_le hba_th hba_inj using hr_a_ex
  have hdp_b_loc : ∀ r : Fin m_dp, ∃ (r_loc_b r_a_y δ_s_b : ℝ),
      0 < r_loc_b ∧ r_loc_b ≤ r_loc0 ∧ 0 < r_a_y ∧ r_a_y ≤ min (r_a r / 2) (d_y_min / 8) ∧ 0 < δ_s_b ∧ δ_s_b ≤ r_loc_b ∧
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b ⊆ Metric.thickening r_W2 parabLens4D ∧
      Set.InjOn Ψ_W (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b) ∧
      (∀ y ∈ Metric.closedBall (a_dp r) r_a_y,
        wCore_at_a r y ∈ Ψ_W '' Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b) ∧
      ∀ δ_mv : ℝ, 0 < δ_mv → ∃ ε_max : ℝ, 0 < ε_max ∧
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_max →
        (∀ s, |s - (b_dp r) 0| ≤ δ_s_b → ε_fun s = ε) →
        ∃ (p_pos p_neg y_pos y_neg : Euc 2),
          0 < p_pos 0 ∧ p_pos 0 < ε ∧ -ε < p_neg 0 ∧ p_neg 0 < 0 ∧
          |p_pos 1 - (b_dp r) 0| < δ_s_b ∧ |p_neg 1 - (b_dp r) 0| < δ_s_b ∧
          whitneyMovedCoreVar δ_mv ε_fun p_pos ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b ∧
          whitneyMovedCoreVar δ_mv ε_fun p_neg ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b ∧
          y_pos ∈ Metric.ball (a_dp r) r_a_y ∧ y_neg ∈ Metric.ball (a_dp r) r_a_y ∧
          p_pos ≠ p_neg ∧ y_pos ≠ y_neg ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pos) = wCore_at_a r y_pos ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_neg) = wCore_at_a r y_neg ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (wCore_at_a r) p_pos y_pos ≠ 0 ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (wCore_at_a r) p_pos y_pos =
            -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (wCore_at_a r) p_neg y_neg ∧
          (∀ p : Euc 2, ∀ y ∈ Metric.closedBall (a_dp r) r_a_y,
            |p 0| ≤ ε → |p 1 - (b_dp r) 0| ≤ δ_s_b →
            whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) r_loc_b →
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = wCore_at_a r y →
            (p = p_pos ∧ y = y_pos) ∨ (p = p_neg ∧ y = y_neg)) := fun r => by
    have hEq_ba : wCore (b_dp r) = wCore_at_a r (a_dp r) := by
      rw [hwa_eq_near r (a_dp r) (by simp; positivity), hwCore_eq, hwCore_eq, Φ_sh2.symm_apply_apply, Φ_sh2.symm_apply_apply]
      exact (hdp_mem r).2.2.2.symm
    have htr_ba : IsManifoldTransverseAt 4 wCore (wCore_at_a r) (b_dp r) (a_dp r) := by
      intro _
      have hev : wCore_at_a r =ᶠ[𝓝 (a_dp r)] wCore :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : (0 : ℝ) < d_y_min / 4)))
          fun p hp => hwa_eq_near r p (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hp))
      have htr0 := hwCore_tr_dp r (by rw [← hwa_eq_near r (a_dp r) (by simp; positivity)]; exact hEq_ba)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore) (b_dp r)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (b_dp r)) ∘ wCore_at_a r) (a_dp r)).toLinearMap = ⊤
      rw [(hev.fun_comp (chartAt Euc4 (wCore (b_dp r)))).fderiv_eq]
      exact htr0
    exact whitneyMove_local_pair_of_transverse_graph orient hrW2_pos hΨW_sm hΨW_bij (hb_int r) (hwa_sm r)
      hEq_ba htr_ba hrloc0_pos (lt_min (half_pos (hra_pos r)) (by positivity))
  choose r_loc_b r_a_y δ_s_b hrlb_pos hrlb_le hray_pos hray_le hδsb_pos hδsb_le hbb_th hbb_inj hbb_cov hdp_b_pair using hdp_b_loc
  -- Step 6: Envelope `ρ_env` from `exists_env_thickening_for_whitney_move`!
  have hrtop2_lt_ρ : r_top2 < ρ_c / 4 := (hrtop2_le1.trans hrt1_le0).trans_lt hrtop0_lt
  obtain ⟨ρ_env, hρenv_pos, hρenv_le, hρenv_disjK, hρenv_F, hρenv_ext, hρenv_dp⟩ :=
    exists_env_thickening_for_whitney_move hρc0 hρc1 hrW2_pos hrtop2_pos hrtop2_leW hrtop2_lt_ρ
      hΦ_inj hΨW_sm hΨW_bij hΨW_eq_top hKdisj_cl
      (fun p hpL => by change wCore p ∉ K_disj; rw [hwCore_eq p]; exact S1.disj_K _ ((hΦsh2_lens _).mp (by simpa [Φ_sh2.apply_symm_apply] using hpL)))
      (fun p hpInt q hq0 hq1 => by
        change wCore p ≠ Φ_col (parabSheetF q)
        rw [hwCore_eq p]
        exact S1.F_disj_int _ ((hΦsh2_int _).mp (by simpa [Φ_sh2.apply_symm_apply] using hpInt)) q
          (by linarith [hrtop2_le1]) (by linarith [hrtop2_le1]))
      hext_sm hext_cpt hδse_pos hrye_pos
      (fun j p hpL y hyDom hEq => by
        have hp1L : Φ_sh2.symm p ∈ parabLens2D := (hΦsh2_lens _).mp (by simpa [Φ_sh2.apply_symm_apply] using hpL)
        have hmem : (j, Φ_sh2.symm p, y) ∈ E_all := ⟨hp1L, hyDom, by rwa [← hwCore_eq p]⟩
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hEall_fin.mem_toFinset.mpr hmem))
        refine ⟨k, congrArg Prod.fst hk, ?_, (congrArg (fun x => x.2.2) hk).symm⟩
        dsimp only [p_ext, p_orig]; rw [hk]; exact (Φ_sh2.apply_symm_apply p).symm)
      (fun r => half_pos (hray_pos r)) (fun r => half_pos (hδsb_pos r))
      (fun p hpL q hqL hne hEq => by
        have hp1 : Φ_sh2.symm p ∈ parabLens2D := (hΦsh2_lens _).mp (by simpa [Φ_sh2.apply_symm_apply] using hpL)
        have hq1 : Φ_sh2.symm q ∈ parabLens2D := (hΦsh2_lens _).mp (by simpa [Φ_sh2.apply_symm_apply] using hqL)
        have hne1 : Φ_sh2.symm p ≠ Φ_sh2.symm q := fun h => hne (Φ_sh2.symm.injective h)
        have hEq1 : wCore1 (Φ_sh2.symm p) = wCore1 (Φ_sh2.symm q) := by rwa [← hwCore_eq p, ← hwCore_eq q]
        by_cases hlt : (Φ_sh2.symm p) 0 < (Φ_sh2.symm q) 0 ∨ ((Φ_sh2.symm p) 0 = (Φ_sh2.symm q) 0 ∧ (Φ_sh2.symm p) 1 < (Φ_sh2.symm q) 1)
        · have hmemD : (Φ_sh2.symm p, Φ_sh2.symm q) ∈ D_ord := ⟨hp1, hq1, hlt, hEq1⟩
          obtain ⟨r, hr⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hDord_fin.mem_toFinset.mpr hmemD))
          refine ⟨r, Or.inl ⟨by dsimp [a_dp, a_orig]; rw [hr, Φ_sh2.apply_symm_apply],
            by dsimp [b_dp, b_orig]; rw [hr, Φ_sh2.apply_symm_apply]⟩⟩
        · have hgt : (Φ_sh2.symm q) 0 < (Φ_sh2.symm p) 0 ∨ ((Φ_sh2.symm q) 0 = (Φ_sh2.symm p) 0 ∧ (Φ_sh2.symm q) 1 < (Φ_sh2.symm p) 1) := by
            rcases lt_trichotomy ((Φ_sh2.symm p) 0) ((Φ_sh2.symm q) 0) with h1 | h1 | h1
            · exact absurd (Or.inl h1) hlt
            · right; refine ⟨h1.symm, ?_⟩
              rcases lt_trichotomy ((Φ_sh2.symm p) 1) ((Φ_sh2.symm q) 1) with h2 | h2 | h2
              · exact absurd (Or.inr ⟨h1, h2⟩) hlt
              · exfalso; exact hne1 (by ext i; fin_cases i; exact h1; exact h2)
              · exact h2
            · exact Or.inl h1
          have hmemD : (Φ_sh2.symm q, Φ_sh2.symm p) ∈ D_ord := ⟨hq1, hp1, hgt, hEq1.symm⟩
          obtain ⟨r, hr⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr (hDord_fin.mem_toFinset.mpr hmemD))
          refine ⟨r, Or.inr ⟨by dsimp [b_dp, b_orig]; rw [hr, Φ_sh2.apply_symm_apply],
            by dsimp [a_dp, a_orig]; rw [hr, Φ_sh2.apply_symm_apply]⟩⟩)
  -- Step 7: Fix `t_0, s_0, δ_mv` so ALL of `whitneyMovedCoreVar δ_mv ε_fun '' P_G ⊆ Metric.thickening ρ_env parabLens4D`!
  let bud : ℝ := min (r_top2 / 4) (min (r_W2 / 2) ρ_env)
  have hbud_pos : 0 < bud := lt_min (by positivity) (lt_min (by positivity) hρenv_pos)
  let t_0 : ℝ := min t_00 (bud / 16)
  have ht0_pos : 0 < t_0 := lt_min ht00 (by positivity)
  have ht0_le00 : t_0 ≤ t_00 := min_le_left _ _
  let ds0 : ℝ := min (s_00 - 1) (min (bud / 32) (1 / 4))
  have hds0_pos : 0 < ds0 := lt_min (by linarith) (lt_min (by positivity) (by norm_num))
  let s_0 : ℝ := 1 + ds0
  have hs0_gt1 : 1 < s_0 := by dsimp [s_0]; linarith
  have hs0_le00 : s_0 ≤ s_00 := by dsimp [s_0, ds0]; linarith [min_le_left (s_00 - 1) (min (bud / 32) (1 / 4))]
  let δ_mv : ℝ := min ((s_0 ^ 2 - 1) / 2) (bud / 32)
  have hδmv_pos : 0 < δ_mv := lt_min (by nlinarith [hs0_gt1]) (by positivity)
  have hδmv_lt : 1 + δ_mv < s_0 ^ 2 := by have : δ_mv ≤ (s_0 ^ 2 - 1) / 2 := min_le_left _ _; nlinarith [hs0_gt1]
  have hs0_sq_diff : s_0 ^ 2 - 1 ≤ 3 * ds0 := by
    have hds_le : ds0 ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [s_0]; nlinarith [hds0_pos]
  have hsize_bud : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < bud / 2 := by
    have h1 : t_0 ≤ bud / 16 := min_le_right _ _
    have h2 : δ_mv ≤ bud / 32 := min_le_right _ _
    have h3 : ds0 ≤ bud / 32 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : s_0 - 1 = ds0 := by dsimp [s_0]; ring
    linarith [hs0_sq_diff, hbud_pos]
  have hsize_rtop2 : t_0 + (s_0 - 1) + (s_0 ^ 2 - 1) < r_top2 / 4 := by
    have : bud ≤ r_top2 / 4 := min_le_left _ _; linarith [hδmv_pos]
  have hsize_rW2 : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < r_W2 / 2 := by
    have : bud ≤ r_W2 / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith [hrW2_pos]
  have hsize_env : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < ρ_env / 2 := by
    have : bud ≤ ρ_env := (min_le_right _ _).trans (min_le_right _ _); linarith
  -- Step 8: Choose `δ_s_step := d_s_min / 4` and `ε_outer` (freezing all `b_dp r` branches and external pairs)!
  let δ_s_step : ℝ := d_s_min / 4
  have hδstep_pos : 0 < δ_s_step := by positivity
  let A_s : Finset ℝ := Finset.univ.image fun r : Fin m_dp => (a_dp r) 0
  have hA_sep : ∀ a₁ ∈ A_s, ∀ a₂ ∈ A_s, a₁ ≠ a₂ → 2 * δ_s_step ≤ |a₁ - a₂| := by
    intro a₁ ha₁ a₂ ha₂ hne
    rcases Finset.mem_image.mp ha₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨r₂, _, rfl⟩
    have hrne : a_dp r₁ ≠ a_dp r₂ := fun h => hne (congrArg (fun p : Euc 2 => p 0) h)
    have hmem_pr : (a_dp r₁, a_dp r₂) ∈ pairs_s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, rfl⟩)),
       Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, rfl⟩))⟩, hrne⟩
    have h1 : d_s_min ≤ |(a_dp r₁) 0 - (a_dp r₂) 0| := by
      dsimp only [d_s_min]; rw [dif_pos ⟨_, hmem_pr⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem_pr, rfl⟩)
    dsimp [δ_s_step]; linarith
  have hB_sep_ext : ∀ k : Fin m_ext, ∀ a ∈ A_s, 2 * δ_s_step ≤ |a - (p_ext k) 0| := by
    intro k a ha
    rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    have hne : a_dp r ≠ p_ext k := fun h => (hext_disj_dp k r).1 (Φ_sh2.injective h).symm
    have hmem_pr : (a_dp r, p_ext k) ∈ pairs_s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)),
       Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩, hne⟩
    have h1 : d_s_min ≤ |(a_dp r) 0 - (p_ext k) 0| := by
      dsimp only [d_s_min]; rw [dif_pos ⟨_, hmem_pr⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem_pr, rfl⟩)
    dsimp [δ_s_step]; linarith
  have hB_sep_b : ∀ r : Fin m_dp, ∀ a ∈ A_s, 2 * δ_s_step ≤ |a - (b_dp r) 0| := by
    intro r a ha
    rcases Finset.mem_image.mp ha with ⟨r₁, _, rfl⟩
    have hne : a_dp r₁ ≠ b_dp r := by
      by_cases hrr : r₁ = r
      · subst hrr; exact fun h => hdp_ne r₁ (Φ_sh2.injective h)
      · exact fun h => (hdp_all_disj r₁ r hrr).2.1 (Φ_sh2.injective h)
    have hmem_pr : (a_dp r₁, b_dp r) ∈ pairs_s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, rfl⟩)),
       Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))⟩, hne⟩
    have h1 : d_s_min ≤ |(a_dp r₁) 0 - (b_dp r) 0| := by
      dsimp only [d_s_min]; rw [dif_pos ⟨_, hmem_pr⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem_pr, rfl⟩)
    dsimp [δ_s_step]; linarith
  -- Instantiate `ε_max` at `δ_mv` for every `k : Fin m_ext` and every `r : Fin m_dp`!
  have hext_eps : ∀ k : Fin m_ext, ∃ ε_k > 0,
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_k →
        (∀ s, |s - (p_ext k) 0| ≤ δ_s_ext k → ε_fun s = ε) → _ := fun k => hext_pair k δ_mv hδmv_pos
  choose ε_ext_max hεext_pos hext_exec using hext_eps
  have hb_eps : ∀ r : Fin m_dp, ∃ ε_r > 0,
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_r →
        (∀ s, |s - (b_dp r) 0| ≤ δ_s_b r → ε_fun s = ε) → _ := fun r => hdp_b_pair r δ_mv hδmv_pos
  choose ε_b_max hεb_pos hb_exec using hb_eps
  let ε_ext_min : ℝ := if hne : (Finset.univ : Finset (Fin m_ext)).Nonempty then
    (Finset.univ.image ε_ext_max).min' (hne.image _) else 1
  have hεext_min_pos : 0 < ε_ext_min := by
    dsimp [ε_ext_min]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hεext_pos k
    · exact zero_lt_one
  let ε_b_min : ℝ := if hne : (Finset.univ : Finset (Fin m_dp)).Nonempty then
    (Finset.univ.image ε_b_max).min' (hne.image _) else 1
  have hεb_min_pos : 0 < ε_b_min := by
    dsimp [ε_b_min]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hεb_pos r
    · exact zero_lt_one
  let ε_outer : ℝ := min (t_0 / 4) (min ε_ext_min ε_b_min)
  have hεout_pos : 0 < ε_outer := lt_min (by positivity) (lt_min hεext_min_pos hεb_min_pos)
  have hεout_lt_t0 : ε_outer < t_0 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεout_le_ext : ∀ k : Fin m_ext, ε_outer ≤ ε_ext_max k := fun k => by
    have h1 : ε_outer ≤ ε_ext_min := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : ε_ext_min ≤ ε_ext_max k := by
      dsimp only [ε_ext_min]; rw [dif_pos ⟨k, Finset.mem_univ k⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    exact h1.trans h2
  have hεout_le_b : ∀ r : Fin m_dp, ε_outer ≤ ε_b_max r := fun r => by
    have h1 : ε_outer ≤ ε_b_min := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε_b_min ≤ ε_b_max r := by
      dsimp only [ε_b_min]; rw [dif_pos ⟨r, Finset.mem_univ r⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    exact h1.trans h2
  -- Freeze the `b_dp r` branches at constant width `ε_outer` and extract the TWO frozen transverse
  -- intersection points `(p_b_pos r, q_a_pos r)` and `(p_b_neg r, q_a_neg r)` near `a_dp r`!
  let S_outer : Euc 2 → M := fun p => Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer)
    (WithLp.toLp 2 ![max (-t_0) (min t_0 (p 0)), max (-s_0) (min s_0 (p 1))]))
  -- Use `smoothClamp2DR` around `0` to get a globally `C^∞` map `Σ_out_glob` agreeing with `Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)` on `P_G`!
  let R_pg : ℝ := Real.sqrt (t_0 ^ 2 + s_0 ^ 2) + 1
  have hRpg_pos : 0 < R_pg := by positivity
  -- Better: clamp each coordinate smoothly into `(-t_0 - bud/64, t_0 + bud/64)` and `(-s_0 - bud/64, s_0 + bud/64)`!
  -- Actually `whitneyMovedCoreVar_mem_thickening` works on `[-t_0, t_0] × [-s_0, s_0]`, so use `fig15_9Stretch` or simply
  -- note `t_0` and `s_0` have `t_0 + 4*δ_mv + (s_0 - 1) + (s_0^2 - 1) < r_W2 / 2` — even simpler:
  -- on `ball p_b r_loc`, clamp `p - p_b` via `smoothClamp2DR r_c` for small `r_c > 0`!
  have hb_frozen : ∀ r : Fin m_dp,
      ∃ (p_b_pos p_b_neg q_a_pos q_a_neg : Euc 2),
        0 < p_b_pos 0 ∧ p_b_pos 0 < ε_outer ∧ -ε_outer < p_b_neg 0 ∧ p_b_neg 0 < 0 ∧
        |p_b_pos 1 - (b_dp r) 0| < δ_s_b r ∧ |p_b_neg 1 - (b_dp r) 0| < δ_s_b r ∧
        whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p_b_pos ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) ∧
        whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p_b_neg ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) ∧
        q_a_pos ∈ Metric.ball (a_dp r) (r_a_y r) ∧ q_a_neg ∈ Metric.ball (a_dp r) (r_a_y r) ∧
        p_b_pos ≠ p_b_neg ∧ q_a_pos ≠ q_a_neg ∧
        Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p_b_pos) = wCore_at_a r q_a_pos ∧
        Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p_b_neg) = wCore_at_a r q_a_neg ∧
        manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) (wCore_at_a r) p_b_pos q_a_pos ≠ 0 ∧
        manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) (wCore_at_a r) p_b_neg q_a_neg ≠ 0 ∧
        (∀ p : Euc 2, ∀ y ∈ Metric.closedBall (a_dp r) (r_a_y r),
          |p 0| ≤ ε_outer → |p 1 - (b_dp r) 0| ≤ δ_s_b r →
          whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) →
          Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) p) = wCore_at_a r y →
          (p = p_b_pos ∧ y = q_a_pos) ∨ (p = p_b_neg ∧ y = q_a_neg)) := fun r => by
    obtain ⟨pp, pn, qp, qn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      hb_exec r (fun _ => ε_outer) ε_outer contDiff_const (fun _ => hεout_pos) hεout_pos (hεout_le_b r) (fun _ _ => rfl)
    exact ⟨pp, pn, qp, qn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      fun h0 => h15 (by rw [h16, h0, neg_zero]), h17⟩
  choose p_b_pos p_b_neg q_a_pos q_a_neg hp_bp0 hp_bplt hp_bngt hp_bn0 hp_bps hp_bns
    hp_bp_ball hp_bn_ball hq_ap_ball hq_an_ball hpb_ne hqa_ne hEq_bp hEq_bn hsgn_bp hsgn_bn hb_uniq using hb_frozen
  -- Step 9: For each `r : Fin m_dp` and BOTH `q_a_pos r, q_a_neg r`, run `whitneyMove_local_pair_of_transverse_graph`
  -- against the frozen `b_dp r` sheet, AND pick `ε_inner ∈ (0, ε_outer]` so ONLY those 4 points occur!
  have hqa_int : ∀ (r : Fin m_dp) (q : Euc 2), q ∈ Metric.ball (a_dp r) (r_a_y r) → q ∈ parabLensInt2D := fun r q hq => by
    have hq_norm : ‖q - a_dp r‖ < r_a_y r := by simpa [Metric.mem_ball, dist_eq_norm] using hq
    have hq_le : ‖q - a_dp r‖ ≤ d_y_min / 4 := hq_norm.le.trans ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
    have hEq_cl : a_dp r + smoothClamp2DR (d_y_min / 4) (q - a_dp r) = q := by
      rw [smoothClamp2DR_eq_self (by positivity) hq_le, add_sub_cancel]
    exact hEq_cl ▸ hwa_in_int r q
  -- Localized globally smooth version of `Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)` around `p_b_pos r` and `p_b_neg r`!
  have hba_step2 : ∀ (r : Fin m_dp),
      ∃ (ε_in_r r_yb_p r_yb_n : ℝ),
        0 < ε_in_r ∧ ε_in_r ≤ ε_outer ∧ 0 < r_yb_p ∧ 0 < r_yb_n ∧
        Disjoint (Metric.closedBall (p_b_pos r) r_yb_p) (Metric.closedBall (p_b_neg r) r_yb_n) ∧
        (∀ q ∈ Metric.closedBall (p_b_pos r) r_yb_p, |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r ∧
          whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r)) ∧
        (∀ q ∈ Metric.closedBall (p_b_neg r) r_yb_n, |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r ∧
          whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r)) ∧
        (∀ (ε_fun : ℝ → ℝ) (ε_in : ℝ), ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε_in → ε_in ≤ ε_in_r →
          (∀ s, |s - (a_dp r) 0| ≤ δ_s_step / 2 → ε_fun s = ε_in) →
          (∀ s, |s - (b_dp r) 0| ≤ δ_s_step / 2 → ε_fun s = ε_outer) →
          ∃ (p_pp p_pm q_pp q_pm p_mp p_mm q_mp q_mm : Euc 2),
            |p_pp 0| < ε_in ∧ |p_pp 1 - (a_dp r) 0| < r_a r ∧
            |p_pm 0| < ε_in ∧ |p_pm 1 - (a_dp r) 0| < r_a r ∧
            |p_mp 0| < ε_in ∧ |p_mp 1 - (a_dp r) 0| < r_a r ∧
            |p_mm 0| < ε_in ∧ |p_mm 1 - (a_dp r) 0| < r_a r ∧
            q_pp ∈ Metric.ball (p_b_pos r) r_yb_p ∧ q_pm ∈ Metric.ball (p_b_pos r) r_yb_p ∧
            q_mp ∈ Metric.ball (p_b_neg r) r_yb_n ∧ q_mm ∈ Metric.ball (p_b_neg r) r_yb_n ∧
            p_pp ≠ p_pm ∧ q_pp ≠ q_pm ∧ p_mp ≠ p_mm ∧ q_mp ≠ q_mm ∧
            p_pp ≠ p_mp ∧ p_pp ≠ p_mm ∧ p_pm ≠ p_mp ∧ p_pm ≠ p_mm ∧
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pp) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q_pp) ∧
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pm) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q_pm) ∧
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_mp) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q_mp) ∧
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_mm) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q_mm) ∧
            manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_pp q_pp ≠ 0 ∧
            manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_pp q_pp =
              -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_pm q_pm ∧
            manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_mp q_mp ≠ 0 ∧
            manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_mp q_mp =
              -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_mm q_mm ∧
            (∀ p q : Euc 2, |p 0| ≤ t_0 → |p 1| ≤ s_0 → |q 0| ≤ t_0 → |q 1| ≤ s_0 →
              whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a_y r / 2) →
              whitneyMovedCoreVar δ_mv ε_fun q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (δ_s_b r / 2) →
              Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q) →
              (p = p_pp ∧ q = q_pp) ∨ (p = p_pm ∧ q = q_pm) ∨ (p = p_mp ∧ q = q_mp) ∨ (p = p_mm ∧ q = q_mm))) := by
    intro r
    have hWout_cd : ContDiff ℝ ∞ (whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact whitneyMovedHeightVar_contDiff δ_mv contDiff_const (fun _ => hεout_pos)
      · exact contDiff_const
    let U_b_open : Set (Euc 2) := {q : Euc 2 | |q 0| < ε_outer ∧ |q 1 - (b_dp r) 0| < δ_s_b r} ∩
      whitneyMovedCoreVar δ_mv (fun _ => ε_outer) ⁻¹' Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r)
    have hUb_open : IsOpen U_b_open :=
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)).inter
        (Metric.isOpen_ball.preimage hWout_cd.continuous)
    have hpbp_Ub : p_b_pos r ∈ U_b_open := ⟨⟨by rw [abs_of_pos (hp_bp0 r)]; exact hp_bplt r, hp_bps r⟩, hp_bp_ball r⟩
    have hpbn_Ub : p_b_neg r ∈ U_b_open := ⟨⟨by rw [abs_of_neg (hp_bn0 r)]; linarith [hp_bngt r], hp_bns r⟩, hp_bn_ball r⟩
    obtain ⟨rc_p, hrcp_pos, hrcp_sub⟩ := Metric.isOpen_iff.mp hUb_open (p_b_pos r) hpbp_Ub
    obtain ⟨rc_n, hrcn_pos, hrcn_sub⟩ := Metric.isOpen_iff.mp hUb_open (p_b_neg r) hpbn_Ub
    let r_sep_b : ℝ := ‖p_b_pos r - p_b_neg r‖ / 4
    have hrsepb_pos : 0 < r_sep_b := by have := norm_sub_pos_iff.mpr (hpb_ne r); positivity
    let r_c_p : ℝ := min (rc_p / 4) (r_sep_b / 2)
    let r_c_n : ℝ := min (rc_n / 4) (r_sep_b / 2)
    have hrcp'_pos : 0 < r_c_p := lt_min (by positivity) (by positivity)
    have hrcn'_pos : 0 < r_c_n := lt_min (by positivity) (by positivity)
    let S_bp : Euc 2 → M := fun q => Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_pos r + smoothClamp2DR r_c_p (q - p_b_pos r)))
    let S_bn : Euc 2 → M := fun q => Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_neg r + smoothClamp2DR r_c_n (q - p_b_neg r)))
    have hSbp_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ S_bp := by
      have h1 : ContDiff ℝ ∞ (fun q : Euc 2 => whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_pos r + smoothClamp2DR r_c_p (q - p_b_pos r))) :=
        hWout_cd.comp (contDiff_const.add ((smoothClamp2DR_contDiff r_c_p).comp (contDiff_id.sub contDiff_const)))
      refine hΨW_sm.comp_contMDiff h1.contMDiff fun q => hbb_th r (hrcp_sub (Metric.mem_ball.mpr ?_)).2
      rw [dist_eq_norm, add_sub_cancel_left]
      have hlt := smoothClamp2DR_norm_lt hrcp'_pos (q - p_b_pos r)
      have hle : r_c_p ≤ rc_p / 4 := min_le_left _ _; linarith
    have hSbn_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ S_bn := by
      have h1 : ContDiff ℝ ∞ (fun q : Euc 2 => whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (p_b_neg r + smoothClamp2DR r_c_n (q - p_b_neg r))) :=
        hWout_cd.comp (contDiff_const.add ((smoothClamp2DR_contDiff r_c_n).comp (contDiff_id.sub contDiff_const)))
      refine hΨW_sm.comp_contMDiff h1.contMDiff fun q => hbb_th r (hrcn_sub (Metric.mem_ball.mpr ?_)).2
      rw [dist_eq_norm, add_sub_cancel_left]
      have hlt := smoothClamp2DR_norm_lt hrcn'_pos (q - p_b_neg r)
      have hle : r_c_n ≤ rc_n / 4 := min_le_left _ _; linarith
    have hSbp_eq : ∀ q ∈ Metric.closedBall (p_b_pos r) r_c_p, S_bp q = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q) := fun q hq => by
      dsimp only [S_bp]; rw [smoothClamp2DR_eq_self hrcp'_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq), add_sub_cancel]
    have hSbn_eq : ∀ q ∈ Metric.closedBall (p_b_neg r) r_c_n, S_bn q = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q) := fun q hq => by
      dsimp only [S_bn]; rw [smoothClamp2DR_eq_self hrcn'_pos (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq), add_sub_cancel]
    have hqap_eq : wCore (q_a_pos r) = S_bp (p_b_pos r) := by
      rw [hSbp_eq _ (Metric.mem_closedBall_self hrcp'_pos.le), hEq_bp r]
      have hle : ‖q_a_pos r - a_dp r‖ ≤ d_y_min / 4 :=
        (by simpa [Metric.mem_ball, dist_eq_norm] using hq_ap_ball r : ‖q_a_pos r - a_dp r‖ < r_a_y r).le.trans
          ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
      exact (hwa_eq_near r (q_a_pos r) hle).symm
    have hqan_eq : wCore (q_a_neg r) = S_bn (p_b_neg r) := by
      rw [hSbn_eq _ (Metric.mem_closedBall_self hrcn'_pos.le), hEq_bn r]
      have hle : ‖q_a_neg r - a_dp r‖ ≤ d_y_min / 4 :=
        (by simpa [Metric.mem_ball, dist_eq_norm] using hq_an_ball r : ‖q_a_neg r - a_dp r‖ < r_a_y r).le.trans
          ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
      exact (hwa_eq_near r (q_a_neg r) hle).symm
    have htr_ap : IsManifoldTransverseAt 4 wCore S_bp (q_a_pos r) (p_b_pos r) := by
      have h1 := (manifoldTransverseSign4D_ne_zero_iff_transverse orient (hEq_bp r)).mp (hsgn_bp r) (hEq_bp r)
      intro _
      have hev_a : wCore_at_a r =ᶠ[𝓝 (q_a_pos r)] wCore := by
        have hlt : ‖q_a_pos r - a_dp r‖ < d_y_min / 4 :=
          lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hq_ap_ball r)
            ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))] with q hq
        exact hwa_eq_near r q (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
      have hev_b : S_bp =ᶠ[𝓝 (p_b_pos r)] (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrcp'_pos))
          fun q hq => hSbp_eq q (Metric.ball_subset_closedBall hq)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (q_a_pos r)) ∘ wCore) (q_a_pos r)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (q_a_pos r)) ∘ S_bp) (p_b_pos r)).toLinearMap = ⊤
      rw [hqap_eq, hSbp_eq _ (Metric.mem_closedBall_self hrcp'_pos.le),
        (hev_b.fun_comp _).fderiv_eq, ← (hev_a.fun_comp _).fderiv_eq, sup_comm]
      exact h1
    have htr_an : IsManifoldTransverseAt 4 wCore S_bn (q_a_neg r) (p_b_neg r) := by
      have h1 := (manifoldTransverseSign4D_ne_zero_iff_transverse orient (hEq_bn r)).mp (hsgn_bn r) (hEq_bn r)
      intro _
      have hev_a : wCore_at_a r =ᶠ[𝓝 (q_a_neg r)] wCore := by
        have hlt : ‖q_a_neg r - a_dp r‖ < d_y_min / 4 :=
          lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hq_an_ball r)
            ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))] with q hq
        exact hwa_eq_near r q (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hq))
      have hev_b : S_bn =ᶠ[𝓝 (p_b_neg r)] (Ψ_W ∘ whitneyMovedCoreVar δ_mv (fun _ => ε_outer)) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrcn'_pos))
          fun q hq => hSbn_eq q (Metric.ball_subset_closedBall hq)
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (q_a_neg r)) ∘ wCore) (q_a_neg r)).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (wCore (q_a_neg r)) ∘ S_bn) (p_b_neg r)).toLinearMap = ⊤
      rw [hqan_eq, hSbn_eq _ (Metric.mem_closedBall_self hrcn'_pos.le),
        (hev_b.fun_comp _).fderiv_eq, ← (hev_a.fun_comp _).fderiv_eq, sup_comm]
      exact h1
    have hq_dist_ra : ∀ q ∈ Metric.ball (a_dp r) (r_a_y r), ‖q - a_dp r‖ < r_a r / 2 := fun q hq =>
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hq) ((hray_le r).trans (min_le_left _ _))
    let r_qa_sep : ℝ := ‖q_a_pos r - q_a_neg r‖ / 4
    have hrqasep_pos : 0 < r_qa_sep := by have := norm_sub_pos_iff.mpr (hqa_ne r); positivity
    let r_loc_a0 : ℝ := min (r_a r / 4) (min r_qa_sep (δ_s_step / 8))
    have hrla0_pos : 0 < r_loc_a0 := lt_min (by positivity) (lt_min hrqasep_pos (by positivity))
    obtain ⟨r_loc_ap, r_yb_p, δ_s_ap, hrlap_pos, hrlap_le, hrybp_pos, hrybp_le, hδsap_pos, hδsap_le,
      _, _, _, hap_pair⟩ :=
      whitneyMove_local_pair_of_transverse_graph orient hrW2_pos hΨW_sm hΨW_bij
        (hqa_int r (q_a_pos r) (hq_ap_ball r)) hSbp_sm hqap_eq htr_ap hrla0_pos hrcp'_pos
    obtain ⟨r_loc_an, r_yb_n, δ_s_an, hrlan_pos, hrlan_le, hrybn_pos, hrybn_le, hδsan_pos, hδsan_le,
      _, _, _, han_pair⟩ :=
      whitneyMove_local_pair_of_transverse_graph orient hrW2_pos hΨW_sm hΨW_bij
        (hqa_int r (q_a_neg r) (hq_an_ball r)) hSbn_sm hqan_eq htr_an hrla0_pos hrcn'_pos
    obtain ⟨ε_ap, hεap_pos, hap_exec⟩ := hap_pair δ_mv hδmv_pos
    obtain ⟨ε_an, hεan_pos, han_exec⟩ := han_pair δ_mv hδmv_pos
    -- Compactness on `closedBall z_{a_dp r} (r_a_y r / 2) × K_b_box`!
    let K_b_box : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r / 2 ∧
      whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (δ_s_b r / 2)}
    have hKbbox_cpt : IsCompact K_b_box := (isCompact_closedBall (0 : Euc 2) (ε_outer + |(b_dp r) 0| + δ_s_b r + 1)).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        ((isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
          (Metric.isClosed_closedBall.preimage hWout_cd.continuous)))
      (fun q hq => by
        rw [mem_closedBall_zero_iff]
        have h1 : |q 1| ≤ |(b_dp r) 0| + δ_s_b r :=
          (by simpa only [add_sub_cancel] using abs_add_le ((b_dp r) 0) (q 1 - (b_dp r) 0) :
            |q 1| ≤ |(b_dp r) 0| + |q 1 - (b_dp r) 0|).trans (by linarith [hq.2.1, hδsb_pos r])
        have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h0' : q 0 ^ 2 ≤ ε_outer ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1, hεout_pos]
        have h1' : q 1 ^ 2 ≤ (|(b_dp r) 0| + δ_s_b r) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), h1, abs_nonneg ((b_dp r) 0), hδsb_pos r]
        nlinarith [norm_nonneg q, hεout_pos, abs_nonneg ((b_dp r) 0), hδsb_pos r])
    have hKbox_in_rb : ∀ q ∈ K_b_box, whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈
        Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) := fun q hq =>
      Metric.closedBall_subset_ball (lt_of_lt_of_le (half_lt_self (hδsb_pos r)) (hδsb_le r)) hq.2.2
    have hcomp_r : ∃ ε_c > 0,
        ∀ z ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a_y r / 2),
        ∀ q ∈ K_b_box, |z 0| ≤ ε_c → z 3 = 0 →
        Ψ_W z = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q) →
        (z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) δ_s_ap ∧ q ∈ Metric.ball (p_b_pos r) r_yb_p) ∨
        (z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) δ_s_an ∧ q ∈ Metric.ball (p_b_neg r) r_yb_n) := by
      by_contra hno; push Not at hno
      have hseq : ∀ n : ℕ, ∃ z q, z ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a_y r / 2) ∧
          q ∈ K_b_box ∧ |z 0| ≤ 1 / ((n : ℝ) + 1) ∧ z 3 = 0 ∧
          Ψ_W z = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q) ∧
          ¬(z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) δ_s_ap ∧ q ∈ Metric.ball (p_b_pos r) r_yb_p) ∧
          ¬(z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) δ_s_an ∧ q ∈ Metric.ball (p_b_neg r) r_yb_n) := fun n => by
        obtain ⟨z, hz, q, hq, h0, h3, hEq, hb1, hb2⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
        exact ⟨z, q, hz, hq, h0, h3, hEq, fun h => hb1 h.1 h.2, fun h => hb2 h.1 h.2⟩
      choose zn qn hzn hqn h0n h3n hEqn hbadp hbadn using hseq
      obtain ⟨⟨zstar, qstar⟩, ⟨hzs_cl, hqs_box⟩, φ, hφ, hlim⟩ :=
        ((isCompact_closedBall (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a_y r / 2)).prod hKbbox_cpt).tendsto_subseq
          (fun n => ⟨hzn n, hqn n⟩)
      have hz_lim : Tendsto (zn ∘ φ) atTop (𝓝 zstar) := (continuous_fst.tendsto _).comp hlim
      have hq_lim : Tendsto (qn ∘ φ) atTop (𝓝 qstar) := (continuous_snd.tendsto _).comp hlim
      have hzs0 : zstar 0 = 0 := by
        have hlim0 : Tendsto (fun k => |zn (φ k) 0|) atTop (𝓝 |zstar 0|) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs.tendsto zstar).comp hz_lim
        have hzero : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
        have hle0 : |zstar 0| ≤ 0 := le_of_tendsto_of_tendsto hlim0 hzero (Eventually.of_forall fun k => h0n (φ k))
        exact abs_nonpos_iff.mp hle0
      have hzs3 : zstar 3 = 0 := by
        have hlim3 : Tendsto (fun k => zn (φ k) 3) atTop (𝓝 (zstar 3)) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.tendsto zstar).comp hz_lim
        have hc0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
        exact tendsto_nhds_unique hlim3 (hc0.congr fun k => (h3n (φ k)).symm)
      have hzs_th : zstar ∈ Metric.thickening r_W2 parabLens4D := by
        refine hba_th r (Metric.closedBall_subset_ball ?_ hzs_cl)
        have h1 : r_a_y r ≤ r_a r / 2 := (hray_le r).trans (min_le_left _ _)
        linarith [hray_pos r]
      have hqs_th : whitneyMovedCoreVar δ_mv (fun _ => ε_outer) qstar ∈ Metric.thickening r_W2 parabLens4D :=
        hbb_th r (hKbox_in_rb qstar hqs_box)
      have hΨz_lim : Tendsto (fun k => Ψ_W (zn (φ k))) atTop (𝓝 (Ψ_W zstar)) :=
        (hΨW_sm.continuousOn.continuousAt (Metric.isOpen_thickening.mem_nhds hzs_th)).tendsto.comp hz_lim
      have hΨq_lim : Tendsto (fun k => Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) (qn (φ k)))) atTop
          (𝓝 (Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) qstar))) :=
        ((hΨW_sm.continuousOn.continuousAt (Metric.isOpen_thickening.mem_nhds hqs_th)).comp
          hWout_cd.continuous.continuousAt).tendsto.comp hq_lim
      have hEq_star : Ψ_W zstar = Ψ_W (whitneyMovedCoreVar δ_mv (fun _ => ε_outer) qstar) :=
        tendsto_nhds_unique hΨz_lim (hΨq_lim.congr fun k => (hEqn (φ k)).symm)
      let ystar : Euc 2 := WithLp.toLp 2 ![zstar 1, zstar 2]
      have hzs_eq : zstar = WithLp.toLp 2 ![(0 : ℝ), ystar 0, ystar 1, 0] := by
        ext k; fin_cases k <;> simp [ystar, hzs0, hzs3]
      have hy_cl : ystar ∈ Metric.closedBall (a_dp r) (r_a_y r) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsq : ‖ystar - a_dp r‖ ^ 2 = ‖zstar - WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
          simp [ystar, hzs0, hzs3, Real.norm_eq_abs, sq_abs]
        have hnorm_eq : ‖ystar - a_dp r‖ = ‖zstar - WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]‖ := by
          nlinarith [norm_nonneg (ystar - a_dp r), norm_nonneg (zstar - WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]), hsq]
        have hle : ‖zstar - WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]‖ ≤ r_a_y r / 2 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hzs_cl
        linarith [hray_pos r]
      have hwa_ystar : wCore_at_a r ystar = Ψ_W zstar := by
        have hle : ‖ystar - a_dp r‖ ≤ d_y_min / 4 :=
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cl : ‖ystar - a_dp r‖ ≤ r_a_y r).trans
            ((hray_le r).trans ((min_le_right _ _).trans (by linarith [hdy_min_pos])))
        rw [hwa_eq_near r ystar hle, hzs_eq]; rfl
      rcases hb_uniq r qstar ystar hy_cl hqs_box.1 (hqs_box.2.1.trans (half_le_self (hδsb_pos r).le))
          (hKbox_in_rb qstar hqs_box) (hEq_star.symm.trans hwa_ystar.symm) with ⟨hqs_p, hys_p⟩ | ⟨hqs_n, hys_n⟩
      · have hzs_p : zstar = WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0] := by rw [← hys_p]; exact hzs_eq
        have hev1 : ∀ᶠ k in atTop, zn (φ k) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) δ_s_ap :=
          hz_lim.eventually (Metric.isOpen_ball.mem_nhds (hzs_p ▸ Metric.mem_ball_self hδsap_pos))
        have hev2 : ∀ᶠ k in atTop, qn (φ k) ∈ Metric.ball (p_b_pos r) r_yb_p :=
          hq_lim.eventually (Metric.isOpen_ball.mem_nhds (hqs_p ▸ Metric.mem_ball_self hrybp_pos))
        obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
        exact hbadp (φ k) ⟨hk1, hk2⟩
      · have hzs_n : zstar = WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0] := by rw [← hys_n]; exact hzs_eq
        have hev1 : ∀ᶠ k in atTop, zn (φ k) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) δ_s_an :=
          hz_lim.eventually (Metric.isOpen_ball.mem_nhds (hzs_n ▸ Metric.mem_ball_self hδsan_pos))
        have hev2 : ∀ᶠ k in atTop, qn (φ k) ∈ Metric.ball (p_b_neg r) r_yb_n :=
          hq_lim.eventually (Metric.isOpen_ball.mem_nhds (hqs_n ▸ Metric.mem_ball_self hrybn_pos))
        obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
        exact hbadn (φ k) ⟨hk1, hk2⟩
    obtain ⟨ε_c, hεc_pos, hcomp_prop⟩ := hcomp_r
    let ε_in_r : ℝ := min ε_outer (min ε_ap (min ε_an ε_c))
    have hεinr_pos : 0 < ε_in_r := lt_min hεout_pos (lt_min hεap_pos (lt_min hεan_pos hεc_pos))
    have hdisj_b : Disjoint (Metric.closedBall (p_b_pos r) r_yb_p) (Metric.closedBall (p_b_neg r) r_yb_n) := by
      rw [Set.disjoint_left]; intro q hq1 hq2
      have hd1 : ‖q - p_b_pos r‖ ≤ r_sep_b / 2 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq1 : ‖q - p_b_pos r‖ ≤ r_yb_p).trans
          (hrybp_le.trans (min_le_right _ _))
      have hd2 : ‖q - p_b_neg r‖ ≤ r_sep_b / 2 :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq2 : ‖q - p_b_neg r‖ ≤ r_yb_n).trans
          (hrybn_le.trans (min_le_right _ _))
      have htri : ‖p_b_pos r - p_b_neg r‖ ≤ ‖q - p_b_pos r‖ + ‖q - p_b_neg r‖ := by
        calc ‖p_b_pos r - p_b_neg r‖ = ‖(q - p_b_neg r) - (q - p_b_pos r)‖ := by congr 1; abel
          _ ≤ ‖q - p_b_neg r‖ + ‖q - p_b_pos r‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      dsimp [r_sep_b] at hd1 hd2; linarith [norm_sub_pos_iff.mpr (hpb_ne r)]
    have hbp_prop : ∀ q ∈ Metric.closedBall (p_b_pos r) r_yb_p, |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r ∧
        whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) := fun q hq => by
      have hq_rc : q ∈ Metric.ball (p_b_pos r) rc_p :=
        Metric.closedBall_subset_ball (lt_of_le_of_lt (hrybp_le.trans (min_le_left _ _)) (by linarith)) hq
      have hu := hrcp_sub hq_rc
      exact ⟨hu.1.1.le, hu.1.2.le, hu.2⟩
    have hbn_prop : ∀ q ∈ Metric.closedBall (p_b_neg r) r_yb_n, |q 0| ≤ ε_outer ∧ |q 1 - (b_dp r) 0| ≤ δ_s_b r ∧
        whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_loc_b r) := fun q hq => by
      have hq_rc : q ∈ Metric.ball (p_b_neg r) rc_n :=
        Metric.closedBall_subset_ball (lt_of_le_of_lt (hrybn_le.trans (min_le_left _ _)) (by linarith)) hq
      have hu := hrcn_sub hq_rc
      exact ⟨hu.1.1.le, hu.1.2.le, hu.2⟩
    refine ⟨ε_in_r, r_yb_p, r_yb_n, hεinr_pos, min_le_left _ _, hrybp_pos, hrybn_pos, hdisj_b, hbp_prop, hbn_prop, ?_⟩
    intro ε_fun ε_in hεf_cd hεf_pos hεin_pos hεin_le hεf_a hεf_b
    have hqa_s_dist : ∀ q ∈ Metric.ball (a_dp r) (r_a_y r), |q 0 - (a_dp r) 0| < r_a r / 2 := fun q hq =>
      ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (q - a_dp r) (0 : Fin 2))).trans_lt (hq_dist_ra q hq)
    have hra_le_step : r_a r ≤ δ_s_step / 2 := (hra_le r).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by dsimp [δ_s_step]; linarith)))
    have hεf_ap : ∀ s, |s - (q_a_pos r) 0| ≤ δ_s_ap → ε_fun s = ε_in := fun s hs => by
      refine hεf_a s ?_
      have h1 := hqa_s_dist (q_a_pos r) (hq_ap_ball r)
      have h2 : δ_s_ap ≤ δ_s_step / 8 := hδsap_le.trans (hrlap_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have htri : |s - (a_dp r) 0| ≤ |s - (q_a_pos r) 0| + |(q_a_pos r) 0 - (a_dp r) 0| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (s - (q_a_pos r) 0) ((q_a_pos r) 0 - (a_dp r) 0)
      linarith
    have hεf_an : ∀ s, |s - (q_a_neg r) 0| ≤ δ_s_an → ε_fun s = ε_in := fun s hs => by
      refine hεf_a s ?_
      have h1 := hqa_s_dist (q_a_neg r) (hq_an_ball r)
      have h2 : δ_s_an ≤ δ_s_step / 8 := hδsan_le.trans (hrlan_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
      have htri : |s - (a_dp r) 0| ≤ |s - (q_a_neg r) 0| + |(q_a_neg r) 0 - (a_dp r) 0| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (s - (q_a_neg r) 0) ((q_a_neg r) 0 - (a_dp r) 0)
      linarith
    obtain ⟨p_pp, p_pm, q_pp, q_pm, hpp0, hpp_lt, hpm_gt, hpm0, hpp_s, hpm_s, hpp_b, hpm_b, hqpp_b, hqpm_b,
      hp_pne, hq_pne, hEq_pp, hEq_pm, hsgn_pp, hsgn_popp, huniq_ap⟩ :=
      hap_exec ε_fun ε_in hεf_cd hεf_pos hεin_pos (hεin_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hεf_ap
    obtain ⟨p_mp, p_mm, q_mp, q_mm, hmp0, hmp_lt, hmm_gt, hmm0, hmp_s, hmm_s, hmp_b, hmm_b, hqmp_b, hqmm_b,
      hp_mne, hq_mne, hEq_mp, hEq_mm, hsgn_mp, hsgn_mopp, huniq_an⟩ :=
      han_exec ε_fun ε_in hεf_cd hεf_pos hεin_pos (hεin_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hεf_an
    -- On `ball (p_b_± r) r_yb_±`, `Σ_b± =ᶠ Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun`!
    have hδsb_lt_step : δ_s_b r < δ_s_step / 2 := by
      have h1 : δ_s_b r ≤ r_loc0 := (hδsb_le r).trans (hrlb_le r)
      have h2 : r_loc0 ≤ d_s_min / 8 := min_le_left _ _
      dsimp [δ_s_step]; linarith [hds_min_pos]
    have hSbp_eq_f : ∀ q ∈ Metric.closedBall (p_b_pos r) r_yb_p,
        S_bp q = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q) := fun q hq => by
      rw [hSbp_eq q (Metric.closedBall_subset_closedBall hrybp_le hq)]
      congr 1; ext k; fin_cases k <;> simp [whitneyMovedCoreVar, whitneyMovedHeightVar]
      rw [hεf_b (q 1) ((hbp_prop q hq).2.1.trans hδsb_lt_step.le)]
    have hSbn_eq_f : ∀ q ∈ Metric.closedBall (p_b_neg r) r_yb_n,
        S_bn q = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun q) := fun q hq => by
      rw [hSbn_eq q (Metric.closedBall_subset_closedBall hrybn_le hq)]
      congr 1; ext k; fin_cases k <;> simp [whitneyMovedCoreVar, whitneyMovedHeightVar]
      rw [hεf_b (q 1) ((hbn_prop q hq).2.1.trans hδsb_lt_step.le)]
    have hSbp_ev : ∀ q ∈ Metric.ball (p_b_pos r) r_yb_p, S_bp =ᶠ[𝓝 q] (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) := fun q hq =>
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun x hx => hSbp_eq_f x (Metric.ball_subset_closedBall hx)
    have hSbn_ev : ∀ q ∈ Metric.ball (p_b_neg r) r_yb_n, S_bn =ᶠ[𝓝 q] (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) := fun q hq =>
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun x hx => hSbn_eq_f x (Metric.ball_subset_closedBall hx)
    have hne_cross : ∀ p₁ p₂ : Euc 2,
        whitneyMovedCoreVar δ_mv ε_fun p₁ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) r_loc_ap →
        whitneyMovedCoreVar δ_mv ε_fun p₂ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) r_loc_an →
        p₁ ≠ p₂ := fun p₁ p₂ h1 h2 hEq => by
      subst hEq
      have hd1 : dist (whitneyMovedCoreVar δ_mv ε_fun p₁) (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) < r_qa_sep :=
        lt_of_lt_of_le (Metric.mem_ball.mp h1) (hrlap_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hd2 : dist (whitneyMovedCoreVar δ_mv ε_fun p₁) (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) < r_qa_sep :=
        lt_of_lt_of_le (Metric.mem_ball.mp h2) (hrlan_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have htri := dist_triangle_left (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0])
        (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) (whitneyMovedCoreVar δ_mv ε_fun p₁)
      have hdeq : dist (WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0] : Euc4)
          (WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) = ‖q_a_pos r - q_a_neg r‖ := by
        rw [dist_eq_norm]
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0] : Euc4) -
            WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]‖ ^ 2 = ‖q_a_pos r - q_a_neg r‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg ((WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0] : Euc4) -
          WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]), norm_nonneg (q_a_pos r - q_a_neg r), hsq]
      rw [hdeq] at htri; dsimp [r_qa_sep] at hd1 hd2; linarith [norm_sub_pos_iff.mpr (hqa_ne r)]
    have hs_in_ra : ∀ (p q : Euc 2) (δs : ℝ), q ∈ Metric.ball (a_dp r) (r_a_y r) →
        δs ≤ r_a r / 4 → |p 1 - q 0| < δs → |p 1 - (a_dp r) 0| < r_a r := fun p q δs hq hδ hps => by
      have h1 := hqa_s_dist q hq
      have htri : |p 1 - (a_dp r) 0| ≤ |p 1 - q 0| + |q 0 - (a_dp r) 0| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (p 1 - q 0) (q 0 - (a_dp r) 0)
      linarith [hra_pos r]
    refine ⟨p_pp, p_pm, q_pp, q_pm, p_mp, p_mm, q_mp, q_mm,
      by rw [abs_of_pos hpp0]; exact hpp_lt, hs_in_ra p_pp (q_a_pos r) δ_s_ap (hq_ap_ball r) (hδsap_le.trans (hrlap_le.trans (min_le_left _ _))) hpp_s,
      by rw [abs_of_neg hpm0]; linarith, hs_in_ra p_pm (q_a_pos r) δ_s_ap (hq_ap_ball r) (hδsap_le.trans (hrlap_le.trans (min_le_left _ _))) hpm_s,
      by rw [abs_of_pos hmp0]; exact hmp_lt, hs_in_ra p_mp (q_a_neg r) δ_s_an (hq_an_ball r) (hδsan_le.trans (hrlan_le.trans (min_le_left _ _))) hmp_s,
      by rw [abs_of_neg hmm0]; linarith, hs_in_ra p_mm (q_a_neg r) δ_s_an (hq_an_ball r) (hδsan_le.trans (hrlan_le.trans (min_le_left _ _))) hmm_s,
      hqpp_b, hqpm_b, hqmp_b, hqmm_b, hp_pne, hq_pne, hp_mne, hq_mne,
      hne_cross p_pp p_mp hpp_b hmp_b, hne_cross p_pp p_mm hpp_b hmm_b,
      hne_cross p_pm p_mp hpm_b hmp_b, hne_cross p_pm p_mm hpm_b hmm_b,
      hEq_pp.trans (hSbp_eq_f q_pp (Metric.ball_subset_closedBall hqpp_b)),
      hEq_pm.trans (hSbp_eq_f q_pm (Metric.ball_subset_closedBall hqpm_b)),
      hEq_mp.trans (hSbn_eq_f q_mp (Metric.ball_subset_closedBall hqmp_b)),
      hEq_mm.trans (hSbn_eq_f q_mm (Metric.ball_subset_closedBall hqmm_b)),
      by rwa [← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbp_ev q_pp hqpp_b)],
      by rw [← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbp_ev q_pp hqpp_b),
             ← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbp_ev q_pm hqpm_b)]; exact hsgn_popp,
      by rwa [← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbn_ev q_mp hqmp_b)],
      by rw [← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbn_ev q_mp hqmp_b),
             ← manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl (hSbn_ev q_mm hqmm_b)]; exact hsgn_mopp,
      ?_⟩
    -- Uniqueness on `(ball z_{a_dp r} (r_a_y r / 2), ball z_{b_dp r} (δ_s_b r / 2))`!
    intro p q _ _ _ _ hp_ba hq_bb hEq_pq
    have hdy_a : d_y_min ≤ min ((1 - |(a_dp r) 0|) / 4) (min ((1 - (a_dp r) 0 ^ 2 - (a_dp r) 1) / 4) (((a_dp r) 1 - ((a_dp r) 0 ^ 2 - 1)) / 4)) := by
      have hm : a_dp r ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
      dsimp only [d_y_min]; rw [dif_pos ⟨a_dp r, hm⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a_dp r, hm, rfl⟩)
    have hdy_b : d_y_min ≤ min ((1 - |(b_dp r) 0|) / 4) (min ((1 - (b_dp r) 0 ^ 2 - (b_dp r) 1) / 4) (((b_dp r) 1 - ((b_dp r) 0 ^ 2 - 1)) / 4)) := by
      have hm : b_dp r ∈ S_all := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
      dsimp only [d_y_min]; rw [dif_pos ⟨b_dp r, hm⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨b_dp r, hm, rfl⟩)
    have hstrip_p := whitneyMovedCoreVar_mem_ball_implies_strip hδmv_pos hεf_pos (ha_int r)
      (by have h1 := (hray_le r).trans (min_le_right _ _); have h2 := hdy_a.trans (min_le_left _ _); linarith [hdy_min_pos])
      (by have h1 := (hray_le r).trans (min_le_right _ _); have h2 := hdy_a.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [hdy_min_pos])
      hp_ba
    have hstrip_q := whitneyMovedCoreVar_mem_ball_implies_strip hδmv_pos hεf_pos (hb_int r)
      (by have h1 := (hδsb_le r).trans ((hrlb_le r).trans ((min_le_right _ _).trans (min_le_left _ _))); have h2 := hdy_b.trans (min_le_left _ _); linarith [hdy_min_pos])
      (by have h1 := (hδsb_le r).trans ((hrlb_le r).trans ((min_le_right _ _).trans (min_le_left _ _))); have h2 := hdy_b.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [hdy_min_pos])
      hq_bb
    have hp_s_le : |p 1 - (a_dp r) 0| ≤ δ_s_step / 2 :=
      hstrip_p.2.2.le.trans (by have := (hray_le r).trans (min_le_left _ _); linarith [hra_le_step, hray_pos r])
    have hq_s_le : |q 1 - (b_dp r) 0| ≤ δ_s_step / 2 :=
      hstrip_q.2.2.le.trans (by linarith [hδsb_lt_step, hδsb_pos r])
    have hp0_lt : |p 0| < ε_in := by rwa [hεf_a (p 1) hp_s_le] at hstrip_p
    have hq0_lt : |q 0| < ε_outer := by rwa [hεf_b (q 1) hq_s_le] at hstrip_q
    have hwq_eq : whitneyMovedCoreVar δ_mv ε_fun q = whitneyMovedCoreVar δ_mv (fun _ => ε_outer) q := by
      ext k; fin_cases k <;> simp [whitneyMovedCoreVar, whitneyMovedHeightVar, hεf_b (q 1) hq_s_le]
    have hq_Kbox : q ∈ K_b_box := ⟨hq0_lt.le, hstrip_q.2.2.le, hwq_eq ▸ Metric.ball_subset_closedBall hq_bb⟩
    have hwp_0_le : |(whitneyMovedCoreVar δ_mv ε_fun p) 0| ≤ ε_c := by
      change |p 0| ≤ ε_c
      exact hp0_lt.le.trans (hεin_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rcases hcomp_prop (whitneyMovedCoreVar δ_mv ε_fun p) (Metric.ball_subset_closedBall hp_ba) q hq_Kbox
        hwp_0_le rfl (by rw [← hwq_eq]; exact hEq_pq) with ⟨hp_box, hq_box⟩ | ⟨hp_box, hq_box⟩
    · have hp_s_ap : |p 1 - (q_a_pos r) 0| ≤ δ_s_ap := by
        have hd := Metric.mem_ball.mp hp_box; rw [dist_eq_norm] at hd
        have h1 := (Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le (whitneyMovedCoreVar δ_mv ε_fun p - WithLp.toLp 2 ![(0 : ℝ), (q_a_pos r) 0, (q_a_pos r) 1, 0]) (1 : Fin 4))
        exact (by simpa [whitneyMovedCoreVar] using h1.trans_lt hd : |p 1 - (q_a_pos r) 0| < δ_s_ap).le
      rcases huniq_ap p q (Metric.ball_subset_closedBall hq_box) hp0_lt.le hp_s_ap
          (Metric.ball_subset_ball hδsap_le hp_box) (hEq_pq.trans (hSbp_eq_f q (Metric.ball_subset_closedBall hq_box)).symm) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    · have hp_s_an : |p 1 - (q_a_neg r) 0| ≤ δ_s_an := by
        have hd := Metric.mem_ball.mp hp_box; rw [dist_eq_norm] at hd
        have h1 := (Real.norm_eq_abs _).symm.trans_le
          (PiLp.norm_apply_le (whitneyMovedCoreVar δ_mv ε_fun p - WithLp.toLp 2 ![(0 : ℝ), (q_a_neg r) 0, (q_a_neg r) 1, 0]) (1 : Fin 4))
        exact (by simpa [whitneyMovedCoreVar] using h1.trans_lt hd : |p 1 - (q_a_neg r) 0| < δ_s_an).le
      rcases huniq_an p q (Metric.ball_subset_closedBall hq_box) hp0_lt.le hp_s_an
          (Metric.ball_subset_ball hδsan_le hp_box) (hEq_pq.trans (hSbn_eq_f q (Metric.ball_subset_closedBall hq_box)).symm) with h1 | h2
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h2))
  choose ε_in_r r_yb_p r_yb_n hεinr_pos hεinr_le hrybp_pos hrybn_pos hdisj_b hbp_prop hbn_prop hba_exec using hba_step2
  -- Step 10: Pick global `ε_inner`, define `ε_fun := varWidthStepFun A_s δ_s_step ε_inner ε_outer`, run
  -- `whitneyMove_framed_sheared_patch`, and assemble ALL conclusions!
  let ε_inner : ℝ := if hne : (Finset.univ : Finset (Fin m_dp)).Nonempty then
    (Finset.univ.image ε_in_r).min' (hne.image _) else ε_outer
  have hεin_pos : 0 < ε_inner := by
    dsimp [ε_inner]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hεinr_pos r
    · exact hεout_pos
  have hεin_le_out : ε_inner ≤ ε_outer := by
    dsimp [ε_inner]; split_ifs with hne
    · obtain ⟨r, _⟩ := hne
      exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)).trans (hεinr_le r)
    · exact le_rfl
  have hεin_le_r : ∀ r : Fin m_dp, ε_inner ≤ ε_in_r r := fun r => by
    dsimp only [ε_inner]; rw [dif_pos ⟨r, Finset.mem_univ r⟩]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
  let ε_fun : ℝ → ℝ := varWidthStepFun A_s δ_s_step ε_inner ε_outer
  have hεfun_cd : ContDiff ℝ ∞ ε_fun := varWidthStepFun_contDiff A_s δ_s_step ε_inner ε_outer
  have hεfun_bds : ∀ s, ε_inner ≤ ε_fun s ∧ ε_fun s ≤ ε_outer := fun s =>
    varWidthStepFun_bounds hδstep_pos hεin_le_out hA_sep s
  have hεfun_pos : ∀ s, 0 < ε_fun s := fun s => lt_of_lt_of_le hεin_pos (hεfun_bds s).1
  have hεfun_le : ∀ s, ε_fun s ≤ ε_outer := fun s => (hεfun_bds s).2
  have hεfun_a : ∀ r : Fin m_dp, ∀ s, |s - (a_dp r) 0| ≤ δ_s_step / 2 → ε_fun s = ε_inner := fun r s hs =>
    varWidthStepFun_eq_inner hδstep_pos hA_sep (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩) hs
  have hεfun_b : ∀ r : Fin m_dp, ∀ s, |s - (b_dp r) 0| ≤ δ_s_step / 2 → ε_fun s = ε_outer := fun r s hs =>
    varWidthStepFun_eq_outer hδstep_pos (hB_sep_b r) hs
  have hεfun_ext : ∀ k : Fin m_ext, ∀ s, |s - (p_ext k) 0| ≤ δ_s_step / 2 → ε_fun s = ε_outer := fun k s hs =>
    varWidthStepFun_eq_outer hδstep_pos (hB_sep_ext k) hs
  -- Run the zero-blending framed patch move `whitneyMove_framed_sheared_patch`!
  obtain ⟨η, U_P, U_col, f_moved, hη0, hη1, hUP_open, hPG_sub_UP, hUcol_open, hbdy_sub_Ucol,
    hfmv_sm, hfmv_bij, hfmv_core, hfmv_col, hfmv_img, hHmv_ex⟩ :=
    whitneyMove_framed_sheared_patch hρc0 hρc1 hrW2_pos hrtop2_pos hrtop2_leW hrtop2_lt_ρ
      hΦ_sm hΦ_inj hΦ_bij hΨW_sm hΨW_bij hΨW_eq_top
      ht0_pos hs0_gt1 hδmv_pos hεout_pos hεout_lt_t0 hδmv_lt hsize_rtop2 hsize_rW2
      hεfun_cd hεfun_pos hεfun_le hUB_open hfB_sm hfB_bij
      (fun z hz => hPG0_sub_UB ⟨hz.1.trans ht0_le00, hz.2.1.trans hs0_le00, hz.2.2⟩)
      (fun t s ht hs => hfB_core t s (ht.trans ht0_le00) (hs.trans hs0_le00))
  let f_core : Euc 2 → M := fun p => f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
  let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
  have hfcore_eq : ∀ p ∈ P_G, f_core p = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) := fun p hp => by
    have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    change f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]) = _
    rw [hfmv_core (p 0) (p 1) hp.1 hp.2, ← hp_eq]
  have hfcore_ev : ∀ p : Euc 2, |p 0| < t_0 → |p 1| < s_0 →
      f_core =ᶠ[𝓝 p] (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) := fun p hp0 hp1 => by
    have hopen : IsOpen {q : Euc 2 | |q 0| < t_0 ∧ |q 1| < s_0} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hp0, hp1⟩] with q hq
    exact hfcore_eq q ⟨hq.1.le, hq.2.le⟩
  have hPG_in_env : ∀ p ∈ P_G, whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.thickening ρ_env parabLens4D := fun p hp =>
    Metric.thickening_mono (by linarith [hρenv_pos]) _
      (whitneyMovedCoreVar_mem_thickening hδmv_pos ht0_pos hs0_gt1 hεfun_pos hsize_env hp.1 hp.2)
  -- Helper: any point `p` with `|p 0| ≤ ε_outer` and `|p 1 - x 0| ≤ d_y_min / 2` (for `x ∈ S_all`) lies strictly inside `P_G`!
  have h_in_PG_strict : ∀ (x p : Euc 2), x ∈ S_all → |p 0| ≤ ε_outer → |p 1 - x 0| ≤ d_y_min / 2 →
      |p 0| < t_0 ∧ |p 1| < s_0 := fun x p hx hp0 hps => by
    have hdy_x : d_y_min ≤ (1 - |x 0|) / 4 := by
      dsimp only [d_y_min]; rw [dif_pos ⟨x, hx⟩]
      exact (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)).trans (min_le_left _ _)
    have htri : |p 1| ≤ |x 0| + |p 1 - x 0| := by
      simpa only [add_sub_cancel] using abs_add_le (x 0) (p 1 - x 0)
    exact ⟨lt_of_le_of_lt hp0 (by linarith [hεout_lt_t0, ht0_pos]), by linarith [(hSall_int x hx).1, hs0_gt1]⟩
  -- Helper: pairwise disjointness of `s`-intervals `|s - x 0| < d_s_min / 4` across distinct `x ∈ S_all`!
  have hs_disj_Sall : ∀ (x₁ x₂ : Euc 2) (s : ℝ), x₁ ∈ S_all → x₂ ∈ S_all →
      |s - x₁ 0| < d_s_min / 4 → |s - x₂ 0| < d_s_min / 4 → x₁ = x₂ := fun x₁ x₂ s hx₁ hx₂ h1 h2 => by
    by_contra hne
    have hmem : (x₁, x₂) ∈ pairs_s := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx₁, hx₂⟩, hne⟩
    have hge : d_s_min ≤ |x₁ 0 - x₂ 0| := by
      dsimp only [d_s_min]; rw [dif_pos ⟨_, hmem⟩]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
    have htri : |x₁ 0 - x₂ 0| ≤ |s - x₁ 0| + |s - x₂ 0| := by
      have : x₁ 0 - x₂ 0 = (s - x₂ 0) - (s - x₁ 0) := by ring
      rw [this]; exact (abs_sub (s - x₂ 0) (s - x₁ 0)).trans (by linarith)
    linarith [hds_min_pos]
  -- Extract the concrete external pairs `(p_ext_pos k, p_ext_neg k, y_ext_pos k, y_ext_neg k)`!
  have hext_inst : ∀ k : Fin m_ext, ∃ (pp pn yp yn : Euc 2),
      0 < pp 0 ∧ pp 0 < ε_outer ∧ -ε_outer < pn 0 ∧ pn 0 < 0 ∧
      |pp 1 - (p_ext k) 0| < δ_s_ext k ∧ |pn 1 - (p_ext k) 0| < δ_s_ext k ∧
      whitneyMovedCoreVar δ_mv ε_fun pp ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) ∧
      whitneyMovedCoreVar δ_mv ε_fun pn ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) ∧
      yp ∈ Metric.ball (y_ext k) (r_y_ext k) ∧ yn ∈ Metric.ball (y_ext k) (r_y_ext k) ∧
      pp ≠ pn ∧ yp ≠ yn ∧
      Ψ_W (whitneyMovedCoreVar δ_mv ε_fun pp) = extSurf (j_ext k) yp ∧
      Ψ_W (whitneyMovedCoreVar δ_mv ε_fun pn) = extSurf (j_ext k) yn ∧
      manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) pp yp ≠ 0 ∧
      manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) pp yp =
        -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) pn yn ∧
      (∀ p : Euc 2, ∀ y ∈ Metric.closedBall (y_ext k) (r_y_ext k),
        |p 0| ≤ ε_outer → |p 1 - (p_ext k) 0| ≤ δ_s_ext k →
        whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) →
        Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = extSurf (j_ext k) y →
        (p = pp ∧ y = yp) ∨ (p = pn ∧ y = yn)) := fun k =>
    hext_exec k ε_fun ε_outer hεfun_cd hεfun_pos hεout_pos (hεout_le_ext k)
      (fun s hs => hεfun_ext k s (hs.trans ((hδse_le k).trans ((hrle_le k).trans ((min_le_left _ _).trans (by dsimp [δ_s_step]; linarith))))))
  choose p_ep p_en y_ep y_en hpep0 hpep_lt hpen_gt hpen0 hpep_s hpen_s hpep_b hpen_b hyep_b hyen_b
    hpe_ne hye_ne hEq_ep hEq_en hsgn_ep hsgn_eopp hext_uniq using hext_inst
  -- Extract the concrete 4 self-double points per `r : Fin m_dp`!
  have hself_inst : ∀ r : Fin m_dp, _ := fun r =>
    hba_exec r ε_fun ε_inner hεfun_cd hεfun_pos hεin_pos (hεin_le_r r) (hεfun_a r) (hεfun_b r)
  choose p_pp p_pm q_pp q_pm p_mp p_mm q_mp q_mm
    hppp0 hppp_s hppm0 hppm_s hpmp0 hpmp_s hpmm0 hpmm_s
    hqpp_b hqpm_b hqmp_b hqmm_b hpp_ne hqp_ne hpm_ne hqm_ne
    hcr1 hcr2 hcr3 hcr4 hEq_pp hEq_pm hEq_mp hEq_mm
    hsgn_pp hsgn_popp hsgn_mp hsgn_mopp hself_uniq using hself_inst
  -- Membership helpers in `S_all`!
  have hma_mem : ∀ r : Fin m_dp, a_dp r ∈ S_all := fun r =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
  have hmb_mem : ∀ r : Fin m_dp, b_dp r ∈ S_all := fun r =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
  have hmp_mem : ∀ k : Fin m_ext, p_ext k ∈ S_all := fun k =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  -- All external hits `p_ep k, p_en k` and self hits `p_**, q_**` lie strictly inside `P_G`!
  have hpe_PG : ∀ k : Fin m_ext, (|p_ep k 0| < t_0 ∧ |p_ep k 1| < s_0) ∧ (|p_en k 0| < t_0 ∧ |p_en k 1| < s_0) := fun k => by
    have hδ_le : δ_s_ext k ≤ d_y_min / 2 := (hδse_le k).trans ((hrle_le k).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact ⟨h_in_PG_strict (p_ext k) (p_ep k) (hmp_mem k) (by rw [abs_of_pos (hpep0 k)]; exact (hpep_lt k).le) ((hpep_s k).le.trans hδ_le),
           h_in_PG_strict (p_ext k) (p_en k) (hmp_mem k) (by rw [abs_of_neg (hpen0 k)]; linarith [hpen_gt k]) ((hpen_s k).le.trans hδ_le)⟩
  have hpself_PG : ∀ r : Fin m_dp,
      (|p_pp r 0| < t_0 ∧ |p_pp r 1| < s_0) ∧ (|p_pm r 0| < t_0 ∧ |p_pm r 1| < s_0) ∧
      (|p_mp r 0| < t_0 ∧ |p_mp r 1| < s_0) ∧ (|p_mm r 0| < t_0 ∧ |p_mm r 1| < s_0) ∧
      (|q_pp r 0| < t_0 ∧ |q_pp r 1| < s_0) ∧ (|q_pm r 0| < t_0 ∧ |q_pm r 1| < s_0) ∧
      (|q_mp r 0| < t_0 ∧ |q_mp r 1| < s_0) ∧ (|q_mm r 0| < t_0 ∧ |q_mm r 1| < s_0) := fun r => by
    have hra_le_dy : r_a r ≤ d_y_min / 2 := (hra_le r).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hδb_le_dy : δ_s_b r ≤ d_y_min / 2 := (hδsb_le r).trans ((hrlb_le r).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hqpp_p := hbp_prop r (q_pp r) (Metric.ball_subset_closedBall (hqpp_b r))
    have hqpm_p := hbp_prop r (q_pm r) (Metric.ball_subset_closedBall (hqpm_b r))
    have hqmp_p := hbn_prop r (q_mp r) (Metric.ball_subset_closedBall (hqmp_b r))
    have hqmm_p := hbn_prop r (q_mm r) (Metric.ball_subset_closedBall (hqmm_b r))
    exact ⟨h_in_PG_strict (a_dp r) (p_pp r) (hma_mem r) ((hppp0 r).le.trans hεin_le_out) ((hppp_s r).le.trans hra_le_dy),
           h_in_PG_strict (a_dp r) (p_pm r) (hma_mem r) ((hppm0 r).le.trans hεin_le_out) ((hppm_s r).le.trans hra_le_dy),
           h_in_PG_strict (a_dp r) (p_mp r) (hma_mem r) ((hpmp0 r).le.trans hεin_le_out) ((hpmp_s r).le.trans hra_le_dy),
           h_in_PG_strict (a_dp r) (p_mm r) (hma_mem r) ((hpmm0 r).le.trans hεin_le_out) ((hpmm_s r).le.trans hra_le_dy),
           h_in_PG_strict (b_dp r) (q_pp r) (hmb_mem r) hqpp_p.1 (hqpp_p.2.1.trans hδb_le_dy),
           h_in_PG_strict (b_dp r) (q_pm r) (hmb_mem r) hqpm_p.1 (hqpm_p.2.1.trans hδb_le_dy),
           h_in_PG_strict (b_dp r) (q_mp r) (hmb_mem r) hqmp_p.1 (hqmp_p.2.1.trans hδb_le_dy),
           h_in_PG_strict (b_dp r) (q_mm r) (hmb_mem r) hqmm_p.1 (hqmm_p.2.1.trans hδb_le_dy)⟩
  -- Short `s`-proximity bounds (`< d_s_min / 4`) for EVERY hit point!
  have hs_ep : ∀ k : Fin m_ext, |p_ep k 1 - (p_ext k) 0| < d_s_min / 4 := fun k =>
    lt_of_lt_of_le (hpep_s k) ((hδse_le k).trans ((hrle_le k).trans ((min_le_left _ _).trans (by linarith [hds_min_pos]))))
  have hs_en : ∀ k : Fin m_ext, |p_en k 1 - (p_ext k) 0| < d_s_min / 4 := fun k =>
    lt_of_lt_of_le (hpen_s k) ((hδse_le k).trans ((hrle_le k).trans ((min_le_left _ _).trans (by linarith [hds_min_pos]))))
  have hra_lt_ds : ∀ r : Fin m_dp, r_a r < d_s_min / 4 := fun r =>
    lt_of_le_of_lt ((hra_le r).trans ((min_le_left _ _).trans (min_le_left _ _))) (by linarith [hds_min_pos])
  have hδb_lt_ds : ∀ r : Fin m_dp, δ_s_b r < d_s_min / 4 := fun r =>
    lt_of_le_of_lt ((hδsb_le r).trans ((hrlb_le r).trans (min_le_left _ _))) (by linarith [hds_min_pos])
  have hs_qpp : ∀ r : Fin m_dp, |q_pp r 1 - (b_dp r) 0| < d_s_min / 4 := fun r =>
    lt_of_le_of_lt (hbp_prop r (q_pp r) (Metric.ball_subset_closedBall (hqpp_b r))).2.1 (hδb_lt_ds r)
  have hs_qpm : ∀ r : Fin m_dp, |q_pm r 1 - (b_dp r) 0| < d_s_min / 4 := fun r =>
    lt_of_le_of_lt (hbp_prop r (q_pm r) (Metric.ball_subset_closedBall (hqpm_b r))).2.1 (hδb_lt_ds r)
  have hs_qmp : ∀ r : Fin m_dp, |q_mp r 1 - (b_dp r) 0| < d_s_min / 4 := fun r =>
    lt_of_le_of_lt (hbn_prop r (q_mp r) (Metric.ball_subset_closedBall (hqmp_b r))).2.1 (hδb_lt_ds r)
  have hs_qmm : ∀ r : Fin m_dp, |q_mm r 1 - (b_dp r) 0| < d_s_min / 4 := fun r =>
    lt_of_le_of_lt (hbn_prop r (q_mm r) (Metric.ball_subset_closedBall (hqmm_b r))).2.1 (hδb_lt_ds r)
  -- Injectivity / disjointness across `a_dp, b_dp, p_ext`!
  have hab_ne : ∀ r₁ r₂ : Fin m_dp, a_dp r₁ ≠ b_dp r₂ := fun r₁ r₂ hEq => by
    have h0 := Φ_sh2.injective hEq
    by_cases hrr : r₁ = r₂
    · subst hrr; exact hdp_ne r₁ h0
    · exact (hdp_all_disj r₁ r₂ hrr).2.1 h0
  have haa_inj : Function.Injective a_dp := fun r₁ r₂ hEq => by
    by_contra hne; exact (hdp_all_disj r₁ r₂ hne).1 (Φ_sh2.injective hEq)
  have hbb_inj_idx : Function.Injective b_dp := fun r₁ r₂ hEq => by
    by_contra hne; exact (hdp_all_disj r₁ r₂ hne).2.2.2 (Φ_sh2.injective hEq)
  have hpp_inj_idx : Function.Injective p_ext := fun k₁ k₂ hEq => hext_p_inj (Φ_sh2.injective hEq)
  have hpa_ne : ∀ (k : Fin m_ext) (r : Fin m_dp), p_ext k ≠ a_dp r := fun k r hEq =>
    (hext_disj_dp k r).1 (Φ_sh2.injective hEq)
  have hpb_ne_ext : ∀ (k : Fin m_ext) (r : Fin m_dp), p_ext k ≠ b_dp r := fun k r hEq =>
    (hext_disj_dp k r).2 (Φ_sh2.injective hEq)
  -- Exact characterization of ALL external intersections!
  have hext_char : ∀ (j : Fin N_ext) (p y : Euc 2), p ∈ P_G → y ∈ extDom j →
      (f_core p = extSurf j y ↔
        ∃ k : Fin m_ext, j_ext k = j ∧ ((p = p_ep k ∧ y = y_ep k) ∨ (p = p_en k ∧ y = y_en k))) := by
    intro j p y hp hy
    constructor
    · intro hEq
      rw [hfcore_eq p hp] at hEq
      obtain ⟨k, hjk, hp_ball, hy_ball⟩ := hρenv_ext j _ (hPG_in_env p hp) y hy hEq
      have hdy_p : d_y_min ≤ min ((1 - |(p_ext k) 0|) / 4) (min ((1 - (p_ext k) 0 ^ 2 - (p_ext k) 1) / 4)
          (((p_ext k) 1 - ((p_ext k) 0 ^ 2 - 1)) / 4)) := by
        dsimp only [d_y_min]; rw [dif_pos ⟨p_ext k, hmp_mem k⟩]
        exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨p_ext k, hmp_mem k, rfl⟩)
      have hδse_le_dy2 : δ_s_ext k ≤ d_y_min / 2 :=
        (hδse_le k).trans ((hrle_le k).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hstrip := whitneyMovedCoreVar_mem_ball_implies_strip hδmv_pos hεfun_pos (hp_int k)
        (by have := hdy_p.trans (min_le_left _ _); linarith [hdy_min_pos])
        (by have := hdy_p.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [hdy_min_pos])
        hp_ball
      have hs_step : |p 1 - (p_ext k) 0| ≤ δ_s_step / 2 :=
        hstrip.2.2.le.trans ((hδse_le k).trans ((hrle_le k).trans ((min_le_left _ _).trans (by dsimp [δ_s_step]; linarith))))
      have hp0_le : |p 0| ≤ ε_outer := by
        have hlt := hstrip.1; rw [hεfun_ext k (p 1) hs_step] at hlt; exact hlt.le
      refine ⟨k, hjk, ?_⟩
      exact hext_uniq k p y (Metric.ball_subset_closedBall hy_ball) hp0_le hstrip.2.2.le
        (Metric.ball_subset_ball (hδse_le k) hp_ball) (by rwa [hjk])
    · rintro ⟨k, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hfcore_eq (p_ep k) ⟨(hpe_PG k).1.1.le, (hpe_PG k).1.2.le⟩]; exact hEq_ep k
      · rw [hfcore_eq (p_en k) ⟨(hpe_PG k).2.1.le, (hpe_PG k).2.2.le⟩]; exact hEq_en k
  -- Exact characterization of ALL self-intersections inside `P_G × P_G`!
  have hself_char : ∀ (p q : Euc 2), p ∈ P_G → q ∈ P_G → p ≠ q →
      (f_core p = f_core q ↔
        ∃ r : Fin m_dp,
          (p = p_pp r ∧ q = q_pp r) ∨ (p = p_pm r ∧ q = q_pm r) ∨
          (p = p_mp r ∧ q = q_mp r) ∨ (p = p_mm r ∧ q = q_mm r) ∨
          (p = q_pp r ∧ q = p_pp r) ∨ (p = q_pm r ∧ q = p_pm r) ∨
          (p = q_mp r ∧ q = p_mp r) ∨ (p = q_mm r ∧ q = p_mm r)) := by
    intro p q hp hq hne
    constructor
    · intro hEq
      rw [hfcore_eq p hp, hfcore_eq q hq] at hEq
      have hne_w : whitneyMovedCoreVar δ_mv ε_fun p ≠ whitneyMovedCoreVar δ_mv ε_fun q := fun h => by
        apply hne; ext i; fin_cases i
        · exact congrArg (fun w : Euc4 => w 0) h
        · exact congrArg (fun w : Euc4 => w 1) h
      obtain ⟨r, ⟨hp_b, hq_b⟩ | ⟨hp_b, hq_b⟩⟩ := hρenv_dp _ (hPG_in_env p hp) _ (hPG_in_env q hq) hne_w hEq
      · refine ⟨r, ?_⟩
        rcases hself_uniq r p q hp.1 hp.2 hq.1 hq.2 hp_b hq_b hEq with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · refine ⟨r, ?_⟩
        rcases hself_uniq r q p hq.1 hq.2 hp.1 hp.2 hq_b hp_b hEq.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))))
    · rintro ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact hEq_pp r
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact hEq_pm r
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact hEq_mp r
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact hEq_mm r
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact (hEq_pp r).symm
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact (hEq_pm r).symm
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact (hEq_mp r).symm
      · rw [hfcore_eq _ hp, hfcore_eq _ hq]; exact (hEq_mm r).symm
  -- Helper: opposite-sign pair balancing!
  have hpair_bal : ∀ {α : Type*} {x y : α} {sgn : α → ℤ},
      x ≠ y → (sgn x = 1 ∨ sgn x = -1) → sgn x = -sgn y → IsAlgebraicallyBalanced ({x, y} : Set α) sgn := by
    intro α x y sgn hxy hx hopp
    rcases hx with hx1 | hxm1
    · exact IsAlgebraicallyBalanced.of_pair x y sgn hxy hx1 (by omega)
    · have hswap : ({x, y} : Set α) = {y, x} := Set.pair_comm x y
      rw [hswap]
      exact IsAlgebraicallyBalanced.of_pair y x sgn hxy.symm (by omega) hxm1
  -- Helper: distinctness of `p_** r` vs `q_** r'` (in particular `p_** r ≠ q_** r`)!
  have hpq_ne_all : ∀ (r₁ r₂ : Fin m_dp) (p q : Euc 2),
      |p 1 - (a_dp r₁) 0| < d_s_min / 4 → |q 1 - (b_dp r₂) 0| < d_s_min / 4 → p ≠ q := fun r₁ r₂ p q hp1 hq1 hEq =>
    hab_ne r₁ r₂ (hs_disj_Sall (a_dp r₁) (b_dp r₂) (p 1) (hma_mem r₁) (hmb_mem r₂) hp1 (hEq ▸ hq1))
  -- Helper: distinctness of `q_pp/q_pm r` vs `q_mp/q_mm r`!
  have hq_cross_ne : ∀ (r : Fin m_dp) (q₁ q₂ : Euc 2),
      q₁ ∈ Metric.ball (p_b_pos r) (r_yb_p r) → q₂ ∈ Metric.ball (p_b_neg r) (r_yb_n r) → q₁ ≠ q₂ :=
    fun r q₁ q₂ h1 h2 hEq => Set.disjoint_left.mp (hdisj_b r)
      (Metric.ball_subset_closedBall h1) (hEq ▸ Metric.ball_subset_closedBall h2)
  -- Assemble all conclusions of `whitney_move_twoScale_core_4d`!
  refine ⟨t_0, s_0, η, U_P, U_col, f_moved,
    ht0_pos, ht0_le00, hs0_gt1, hs0_le00, hη0, hη1,
    hUP_open, hPG_sub_UP, hUcol_open, hbdy_sub_Ucol,
    hfmv_sm, hfmv_bij, hfmv_col, hHmv_ex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Image inside `S0.img_sub`
    intro z hz0 hz1 hz2
    rcases hfmv_img z hz0 hz1 hz2 with ⟨w, hw, rfl⟩
    exact hS1_img (S1.img_in ⟨Φ_sh.symm w, hΦsh_th_sub ⟨w, hw, rfl⟩, rfl⟩)
  · -- `f_core` on `P_G` avoids `K_disj`
    intro p hp
    rw [hfcore_eq p hp]
    exact Set.disjoint_left.mp hρenv_disjK ⟨whitneyMovedCoreVar δ_mv ε_fun p, hPG_in_env p hp, rfl⟩
  · -- `f_core` on `P_G` is completely disjoint from `Φ_col ∘ parabSheetF`!
    refine ⟨r_top2, hrtop2_pos, hrtop2_le1.trans hrt1_le0, fun p hp q hq0 hq1 hEq => ?_⟩
    rw [hfcore_eq p hp] at hEq
    exact whitneyMovedCoreVar_ne_parabSheetF hδmv_pos hεfun_pos p q (hρenv_F _ (hPG_in_env p hp) q hq0 hq1 hEq)
  · -- External `IsAlgebraicallyBalanced` for each `j : Fin N_ext`!
    intro j
    let T_j : Finset (Fin m_ext) := Finset.univ.filter fun k => j_ext k = j
    let F_k : Fin m_ext → Set (Euc 2 × Euc 2) := fun k => {(p_ep k, y_ep k), (p_en k, y_en k)}
    have hset_eq : {py : Euc 2 × Euc 2 | py.1 ∈ P_G ∧ py.2 ∈ extDom j ∧ f_core py.1 = extSurf j py.2} =
        ⋃ k ∈ T_j, F_k k := by
      ext ⟨p, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, T_j, Finset.mem_filter, Finset.mem_univ, true_and, F_k,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hy, hEq⟩
        exact (hext_char j p y hp hy).mp hEq
      · rintro ⟨k, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hp : p_ep k ∈ P_G := ⟨(hpe_PG k).1.1.le, (hpe_PG k).1.2.le⟩
          have hy : y_ep k ∈ extDom (j_ext k) := hrye_in_dom k (hyep_b k)
          exact ⟨hp, hy, (hext_char (j_ext k) (p_ep k) (y_ep k) hp hy).mpr ⟨k, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
        · have hp : p_en k ∈ P_G := ⟨(hpe_PG k).2.1.le, (hpe_PG k).2.2.le⟩
          have hy : y_en k ∈ extDom (j_ext k) := hrye_in_dom k (hyen_b k)
          exact ⟨hp, hy, (hext_char (j_ext k) (p_en k) (y_en k) hp hy).mpr ⟨k, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
    rw [hset_eq]
    refine IsAlgebraicallyBalanced.finset_biUnion ?_ ?_
    · intro k hk
      have hjk : j_ext k = j := (Finset.mem_filter.mp hk).2
      subst hjk
      have hne_pair : (p_ep k, y_ep k) ≠ (p_en k, y_en k) := fun h => hpe_ne k (congrArg Prod.fst h)
      have hsgn_eq_p : manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) (p_ep k) (y_ep k) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) (p_ep k) (y_ep k) :=
        manifoldTransverseSign4D_congr_nhds orient (hfcore_ev (p_ep k) (hpe_PG k).1.1 (hpe_PG k).1.2) EventuallyEq.rfl
      have hsgn_eq_n : manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) (p_en k) (y_en k) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (extSurf (j_ext k)) (p_en k) (y_en k) :=
        manifoldTransverseSign4D_congr_nhds orient (hfcore_ev (p_en k) (hpe_PG k).2.1 (hpe_PG k).2.2) EventuallyEq.rfl
      have hpm : manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) (p_ep k) (y_ep k) = 1 ∨
          manifoldTransverseSign4D orient f_core (extSurf (j_ext k)) (p_ep k) (y_ep k) = -1 := by
        rw [hsgn_eq_p]
        exact manifoldTransverseSign4D_eq_pm_one_of_ne_zero orient (hEq_ep k) (hsgn_ep k)
      exact hpair_bal hne_pair hpm (by rw [hsgn_eq_p, hsgn_eq_n]; exact hsgn_eopp k)
    · intro k₁ _ k₂ _ hne
      rw [Set.disjoint_left]
      rintro ⟨p, y⟩ h1 h2
      have h1s : |p 1 - (p_ext k₁) 0| < d_s_min / 4 := by
        rcases h1 with h | h <;> have hp := congrArg Prod.fst h <;> dsimp only at hp <;> subst hp
        · exact hs_ep k₁
        · exact hs_en k₁
      have h2s : |p 1 - (p_ext k₂) 0| < d_s_min / 4 := by
        rcases h2 with h | h <;> have hp := congrArg Prod.fst h <;> dsimp only at hp <;> subst hp
        · exact hs_ep k₂
        · exact hs_en k₂
      exact hne (hpp_inj_idx (hs_disj_Sall (p_ext k₁) (p_ext k₂) (p 1) (hmp_mem k₁) (hmp_mem k₂) h1s h2s))
  · -- Self `IsAlgebraicallyBalanced` on `P_G × P_G`!
    let P1 : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => {(p_pp r, q_pp r), (p_pm r, q_pm r)}
    let P2 : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => {(p_mp r, q_mp r), (p_mm r, q_mm r)}
    let P3 : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => {(q_pp r, p_pp r), (q_pm r, p_pm r)}
    let P4 : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => {(q_mp r, p_mp r), (q_mm r, p_mm r)}
    let Pr : Fin m_dp → Set (Euc 2 × Euc 2) := fun r => (P1 r ∪ P2 r) ∪ (P3 r ∪ P4 r)
    have hself_eq : {pq : Euc 2 × Euc 2 | pq.1 ∈ P_G ∧ pq.2 ∈ P_G ∧ pq.1 ≠ pq.2 ∧ f_core pq.1 = f_core pq.2} =
        ⋃ r ∈ (Finset.univ : Finset (Fin m_dp)), Pr r := by
      ext ⟨p, q⟩
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_univ, true_and, Pr, P1, P2, P3, P4,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hp, hq, hne, hEq⟩
        obtain ⟨r, hr⟩ := (hself_char p q hp hq hne).mp hEq
        refine ⟨r, ?_⟩
        rcases hr with h | h | h | h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro ⟨r, ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))⟩
        · have hp : p_pp r ∈ P_G := ⟨(hpself_PG r).1.1.le, (hpself_PG r).1.2.le⟩
          have hq : q_pp r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.1.2.le⟩
          have hne := hpq_ne_all r r _ _ ((hppp_s r).trans (hra_lt_ds r)) (hs_qpp r)
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inl ⟨rfl, rfl⟩⟩⟩
        · have hp : p_pm r ∈ P_G := ⟨(hpself_PG r).2.1.1.le, (hpself_PG r).2.1.2.le⟩
          have hq : q_pm r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.1.2.le⟩
          have hne := hpq_ne_all r r _ _ ((hppm_s r).trans (hra_lt_ds r)) (hs_qpm r)
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
        · have hp : p_mp r ∈ P_G := ⟨(hpself_PG r).2.2.1.1.le, (hpself_PG r).2.2.1.2.le⟩
          have hq : q_mp r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.2.1.2.le⟩
          have hne := hpq_ne_all r r _ _ ((hpmp_s r).trans (hra_lt_ds r)) (hs_qmp r)
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
        · have hp : p_mm r ∈ P_G := ⟨(hpself_PG r).2.2.2.1.1.le, (hpself_PG r).2.2.2.1.2.le⟩
          have hq : q_mm r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.2.2.1.le, (hpself_PG r).2.2.2.2.2.2.2.2.le⟩
          have hne := hpq_ne_all r r _ _ ((hpmm_s r).trans (hra_lt_ds r)) (hs_qmm r)
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩⟩
        · have hp : q_pp r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.1.2.le⟩
          have hq : p_pp r ∈ P_G := ⟨(hpself_PG r).1.1.le, (hpself_PG r).1.2.le⟩
          have hne := (hpq_ne_all r r _ _ ((hppp_s r).trans (hra_lt_ds r)) (hs_qpp r)).symm
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩⟩
        · have hp : q_pm r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.1.2.le⟩
          have hq : p_pm r ∈ P_G := ⟨(hpself_PG r).2.1.1.le, (hpself_PG r).2.1.2.le⟩
          have hne := (hpq_ne_all r r _ _ ((hppm_s r).trans (hra_lt_ds r)) (hs_qpm r)).symm
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩⟩
        · have hp : q_mp r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.2.1.2.le⟩
          have hq : p_mp r ∈ P_G := ⟨(hpself_PG r).2.2.1.1.le, (hpself_PG r).2.2.1.2.le⟩
          have hne := (hpq_ne_all r r _ _ ((hpmp_s r).trans (hra_lt_ds r)) (hs_qmp r)).symm
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩⟩
        · have hp : q_mm r ∈ P_G := ⟨(hpself_PG r).2.2.2.2.2.2.2.1.le, (hpself_PG r).2.2.2.2.2.2.2.2.le⟩
          have hq : p_mm r ∈ P_G := ⟨(hpself_PG r).2.2.2.1.1.le, (hpself_PG r).2.2.2.1.2.le⟩
          have hne := (hpq_ne_all r r _ _ ((hpmm_s r).trans (hra_lt_ds r)) (hs_qmm r)).symm
          exact ⟨hp, hq, hne, (hself_char _ _ hp hq hne).mpr ⟨r, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩⟩
    rw [hself_eq]
    refine IsAlgebraicallyBalanced.finset_biUnion ?_ ?_
    · intro r _
      have hs1_pp : manifoldTransverseSign4D orient f_core f_core (p_pp r) (q_pp r) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (p_pp r) (q_pp r) :=
        manifoldTransverseSign4D_congr_nhds orient
          (hfcore_ev _ (hpself_PG r).1.1 (hpself_PG r).1.2)
          (hfcore_ev _ (hpself_PG r).2.2.2.2.1.1 (hpself_PG r).2.2.2.2.1.2)
      have hs1_pm : manifoldTransverseSign4D orient f_core f_core (p_pm r) (q_pm r) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (p_pm r) (q_pm r) :=
        manifoldTransverseSign4D_congr_nhds orient
          (hfcore_ev _ (hpself_PG r).2.1.1 (hpself_PG r).2.1.2)
          (hfcore_ev _ (hpself_PG r).2.2.2.2.2.1.1 (hpself_PG r).2.2.2.2.2.1.2)
      have hs1_mp : manifoldTransverseSign4D orient f_core f_core (p_mp r) (q_mp r) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (p_mp r) (q_mp r) :=
        manifoldTransverseSign4D_congr_nhds orient
          (hfcore_ev _ (hpself_PG r).2.2.1.1 (hpself_PG r).2.2.1.2)
          (hfcore_ev _ (hpself_PG r).2.2.2.2.2.2.1.1 (hpself_PG r).2.2.2.2.2.2.1.2)
      have hs1_mm : manifoldTransverseSign4D orient f_core f_core (p_mm r) (q_mm r) =
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) (p_mm r) (q_mm r) :=
        manifoldTransverseSign4D_congr_nhds orient
          (hfcore_ev _ (hpself_PG r).2.2.2.1.1 (hpself_PG r).2.2.2.1.2)
          (hfcore_ev _ (hpself_PG r).2.2.2.2.2.2.2.1 (hpself_PG r).2.2.2.2.2.2.2.2)
      have hpm_pp := manifoldTransverseSign4D_eq_pm_one_of_ne_zero orient (hEq_pp r) (hsgn_pp r)
      have hpm_mp := manifoldTransverseSign4D_eq_pm_one_of_ne_zero orient (hEq_mp r) (hsgn_mp r)
      have hbal1 : IsAlgebraicallyBalanced (P1 r) (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) :=
        hpair_bal (fun h => hpp_ne r (congrArg Prod.fst h)) (by rwa [hs1_pp]) (by rw [hs1_pp, hs1_pm]; exact hsgn_popp r)
      have hbal2 : IsAlgebraicallyBalanced (P2 r) (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) :=
        hpair_bal (fun h => hpm_ne r (congrArg Prod.fst h)) (by rwa [hs1_mp]) (by rw [hs1_mp, hs1_mm]; exact hsgn_mopp r)
      have hEq_f_pp : f_core (p_pp r) = f_core (q_pp r) := by
        rw [hfcore_eq _ ⟨(hpself_PG r).1.1.le, (hpself_PG r).1.2.le⟩,
            hfcore_eq _ ⟨(hpself_PG r).2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.1.2.le⟩]; exact hEq_pp r
      have hEq_f_pm : f_core (p_pm r) = f_core (q_pm r) := by
        rw [hfcore_eq _ ⟨(hpself_PG r).2.1.1.le, (hpself_PG r).2.1.2.le⟩,
            hfcore_eq _ ⟨(hpself_PG r).2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.1.2.le⟩]; exact hEq_pm r
      have hEq_f_mp : f_core (p_mp r) = f_core (q_mp r) := by
        rw [hfcore_eq _ ⟨(hpself_PG r).2.2.1.1.le, (hpself_PG r).2.2.1.2.le⟩,
            hfcore_eq _ ⟨(hpself_PG r).2.2.2.2.2.2.1.1.le, (hpself_PG r).2.2.2.2.2.2.1.2.le⟩]; exact hEq_mp r
      have hEq_f_mm : f_core (p_mm r) = f_core (q_mm r) := by
        rw [hfcore_eq _ ⟨(hpself_PG r).2.2.2.1.1.le, (hpself_PG r).2.2.2.1.2.le⟩,
            hfcore_eq _ ⟨(hpself_PG r).2.2.2.2.2.2.2.1.le, (hpself_PG r).2.2.2.2.2.2.2.2.le⟩]; exact hEq_mm r
      have hbal3 : IsAlgebraicallyBalanced (P3 r) (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) :=
        hpair_bal (fun h => hqp_ne r (congrArg Prod.fst h))
          (by rw [manifoldTransverseSign4D_swap orient hEq_f_pp.symm, hs1_pp]; exact hpm_pp)
          (by rw [manifoldTransverseSign4D_swap orient hEq_f_pp.symm, manifoldTransverseSign4D_swap orient hEq_f_pm.symm,
                  hs1_pp, hs1_pm]; exact hsgn_popp r)
      have hbal4 : IsAlgebraicallyBalanced (P4 r) (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) :=
        hpair_bal (fun h => hqm_ne r (congrArg Prod.fst h))
          (by rw [manifoldTransverseSign4D_swap orient hEq_f_mp.symm, hs1_mp]; exact hpm_mp)
          (by rw [manifoldTransverseSign4D_swap orient hEq_f_mp.symm, manifoldTransverseSign4D_swap orient hEq_f_mm.symm,
                  hs1_mp, hs1_mm]; exact hsgn_mopp r)
      have hdisj12 : Disjoint (P1 r) (P2 r) := by
        rw [Set.disjoint_left]; rintro ⟨p, q⟩ h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hcr1 r ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
        · exact hcr2 r ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
        · exact hcr3 r ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
        · exact hcr4 r ((congrArg Prod.fst h1).symm.trans (congrArg Prod.fst h2))
      have hdisj34 : Disjoint (P3 r) (P4 r) := by
        rw [Set.disjoint_left]; rintro ⟨p, q⟩ h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hcr1 r ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
        · exact hcr2 r ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
        · exact hcr3 r ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
        · exact hcr4 r ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))
      have hdisj12_34 : Disjoint (P1 r ∪ P2 r) (P3 r ∪ P4 r) := by
        rw [Set.disjoint_left]; rintro ⟨p, q⟩ h1 h2
        have hp_a : |p 1 - (a_dp r) 0| < d_s_min / 4 := by
          rcases h1 with (h | h) | (h | h) <;> have hEq := congrArg Prod.fst h <;> dsimp only at hEq <;> subst hEq
          · exact (hppp_s r).trans (hra_lt_ds r)
          · exact (hppm_s r).trans (hra_lt_ds r)
          · exact (hpmp_s r).trans (hra_lt_ds r)
          · exact (hpmm_s r).trans (hra_lt_ds r)
        have hp_b : |p 1 - (b_dp r) 0| < d_s_min / 4 := by
          rcases h2 with (h | h) | (h | h) <;> have hEq := congrArg Prod.fst h <;> dsimp only at hEq <;> subst hEq
          · exact hs_qpp r
          · exact hs_qpm r
          · exact hs_qmp r
          · exact hs_qmm r
        exact hpq_ne_all r r p p hp_a hp_b rfl
      exact (hbal1.union_disjoint hbal2 hdisj12).union_disjoint (hbal3.union_disjoint hbal4 hdisj34) hdisj12_34
    · intro r₁ _ r₂ _ hne
      rw [Set.disjoint_left]; rintro ⟨p, q⟩ h1 h2
      have hs1 : |p 1 - (a_dp r₁) 0| < d_s_min / 4 ∨ |p 1 - (b_dp r₁) 0| < d_s_min / 4 := by
        rcases h1 with ((h | h) | (h | h)) | ((h | h) | (h | h)) <;>
          have hEq := congrArg Prod.fst h <;> dsimp only at hEq <;> subst hEq
        · exact Or.inl ((hppp_s r₁).trans (hra_lt_ds r₁))
        · exact Or.inl ((hppm_s r₁).trans (hra_lt_ds r₁))
        · exact Or.inl ((hpmp_s r₁).trans (hra_lt_ds r₁))
        · exact Or.inl ((hpmm_s r₁).trans (hra_lt_ds r₁))
        · exact Or.inr (hs_qpp r₁)
        · exact Or.inr (hs_qpm r₁)
        · exact Or.inr (hs_qmp r₁)
        · exact Or.inr (hs_qmm r₁)
      have hs2 : |p 1 - (a_dp r₂) 0| < d_s_min / 4 ∨ |p 1 - (b_dp r₂) 0| < d_s_min / 4 := by
        rcases h2 with ((h | h) | (h | h)) | ((h | h) | (h | h)) <;>
          have hEq := congrArg Prod.fst h <;> dsimp only at hEq <;> subst hEq
        · exact Or.inl ((hppp_s r₂).trans (hra_lt_ds r₂))
        · exact Or.inl ((hppm_s r₂).trans (hra_lt_ds r₂))
        · exact Or.inl ((hpmp_s r₂).trans (hra_lt_ds r₂))
        · exact Or.inl ((hpmm_s r₂).trans (hra_lt_ds r₂))
        · exact Or.inr (hs_qpp r₂)
        · exact Or.inr (hs_qpm r₂)
        · exact Or.inr (hs_qmp r₂)
        · exact Or.inr (hs_qmm r₂)
      rcases hs1 with h1a | h1b <;> rcases hs2 with h2a | h2b
      · exact hne (haa_inj (hs_disj_Sall (a_dp r₁) (a_dp r₂) (p 1) (hma_mem r₁) (hma_mem r₂) h1a h2a))
      · exact hab_ne r₁ r₂ (hs_disj_Sall (a_dp r₁) (b_dp r₂) (p 1) (hma_mem r₁) (hmb_mem r₂) h1a h2b)
      · exact hab_ne r₂ r₁ (hs_disj_Sall (a_dp r₂) (b_dp r₁) (p 1) (hma_mem r₂) (hmb_mem r₁) h2a h1b)
      · exact hne (hbb_inj_idx (hs_disj_Sall (b_dp r₁) (b_dp r₂) (p 1) (hmb_mem r₁) (hmb_mem r₂) h1b h2b))
  · -- ZERO self-triple points inside `P_G`!
    intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h13 h23 hEq12 hEq13
    obtain ⟨r₁, hr₁⟩ := (hself_char p₁ p₂ hp₁ hp₂ h12).mp hEq12
    obtain ⟨r₂, hr₂⟩ := (hself_char p₁ p₃ hp₁ hp₃ h13).mp hEq13
    -- First show `r₁ = r₂` via `s`-intervals around `a_dp, b_dp`!
    have hs_slot : ∀ (r : Fin m_dp) (p q : Euc 2),
        ((p = p_pp r ∧ q = q_pp r) ∨ (p = p_pm r ∧ q = q_pm r) ∨
         (p = p_mp r ∧ q = q_mp r) ∨ (p = p_mm r ∧ q = q_mm r) ∨
         (p = q_pp r ∧ q = p_pp r) ∨ (p = q_pm r ∧ q = p_pm r) ∨
         (p = q_mp r ∧ q = p_mp r) ∨ (p = q_mm r ∧ q = p_mm r)) →
        |p 1 - (a_dp r) 0| < d_s_min / 4 ∨ |p 1 - (b_dp r) 0| < d_s_min / 4 := by
      rintro r p q (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
      · exact Or.inl ((hppp_s r).trans (hra_lt_ds r))
      · exact Or.inl ((hppm_s r).trans (hra_lt_ds r))
      · exact Or.inl ((hpmp_s r).trans (hra_lt_ds r))
      · exact Or.inl ((hpmm_s r).trans (hra_lt_ds r))
      · exact Or.inr (hs_qpp r)
      · exact Or.inr (hs_qpm r)
      · exact Or.inr (hs_qmp r)
      · exact Or.inr (hs_qmm r)
    have hr_eq : r₁ = r₂ := by
      rcases hs_slot r₁ p₁ p₂ hr₁ with h1a | h1b <;> rcases hs_slot r₂ p₁ p₃ hr₂ with h2a | h2b
      · exact haa_inj (hs_disj_Sall (a_dp r₁) (a_dp r₂) (p₁ 1) (hma_mem r₁) (hma_mem r₂) h1a h2a)
      · exact absurd (hs_disj_Sall (a_dp r₁) (b_dp r₂) (p₁ 1) (hma_mem r₁) (hmb_mem r₂) h1a h2b) (hab_ne r₁ r₂)
      · exact absurd (hs_disj_Sall (a_dp r₂) (b_dp r₁) (p₁ 1) (hma_mem r₂) (hmb_mem r₁) h2a h1b) (hab_ne r₂ r₁)
      · exact hbb_inj_idx (hs_disj_Sall (b_dp r₁) (b_dp r₂) (p₁ 1) (hmb_mem r₁) (hmb_mem r₂) h1b h2b)
    subst hr_eq
    -- Map the 8 pairwise-distinct slots at `r₁` to `Fin 8` so distinctness is checked ONCE instead of 64×57!
    let slot : Fin 8 → Euc 2 :=
      ![p_pp r₁, p_pm r₁, p_mp r₁, p_mm r₁, q_pp r₁, q_pm r₁, q_mp r₁, q_mm r₁]
    let partner : Fin 8 → Euc 2 :=
      ![q_pp r₁, q_pm r₁, q_mp r₁, q_mm r₁, p_pp r₁, p_pm r₁, p_mp r₁, p_mm r₁]
    have hslot_inj : Function.Injective slot := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij (hpp_ne r₁)
        | exact absurd hij.symm (hpp_ne r₁)
        | exact absurd hij (hpm_ne r₁)
        | exact absurd hij.symm (hpm_ne r₁)
        | exact absurd hij (hqp_ne r₁)
        | exact absurd hij.symm (hqp_ne r₁)
        | exact absurd hij (hqm_ne r₁)
        | exact absurd hij.symm (hqm_ne r₁)
        | exact absurd hij (hcr1 r₁)
        | exact absurd hij.symm (hcr1 r₁)
        | exact absurd hij (hcr2 r₁)
        | exact absurd hij.symm (hcr2 r₁)
        | exact absurd hij (hcr3 r₁)
        | exact absurd hij.symm (hcr3 r₁)
        | exact absurd hij (hcr4 r₁)
        | exact absurd hij.symm (hcr4 r₁)
        | exact absurd hij (hq_cross_ne r₁ _ _ (hqpp_b r₁) (hqmp_b r₁))
        | exact absurd hij (hq_cross_ne r₁ _ _ (hqpp_b r₁) (hqmm_b r₁))
        | exact absurd hij (hq_cross_ne r₁ _ _ (hqpm_b r₁) (hqmp_b r₁))
        | exact absurd hij (hq_cross_ne r₁ _ _ (hqpm_b r₁) (hqmm_b r₁))
        | exact absurd hij.symm (hq_cross_ne r₁ _ _ (hqpp_b r₁) (hqmp_b r₁))
        | exact absurd hij.symm (hq_cross_ne r₁ _ _ (hqpp_b r₁) (hqmm_b r₁))
        | exact absurd hij.symm (hq_cross_ne r₁ _ _ (hqpm_b r₁) (hqmp_b r₁))
        | exact absurd hij.symm (hq_cross_ne r₁ _ _ (hqpm_b r₁) (hqmm_b r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppp_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hppm_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmp_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qpp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qpm r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qmp r₁))
        | exact absurd hij.symm (hpq_ne_all r₁ r₁ _ _ ((hpmm_s r₁).trans (hra_lt_ds r₁)) (hs_qmm r₁))
    have to_slot : ∀ a b : Euc 2,
        ((a = p_pp r₁ ∧ b = q_pp r₁) ∨ (a = p_pm r₁ ∧ b = q_pm r₁) ∨
         (a = p_mp r₁ ∧ b = q_mp r₁) ∨ (a = p_mm r₁ ∧ b = q_mm r₁) ∨
         (a = q_pp r₁ ∧ b = p_pp r₁) ∨ (a = q_pm r₁ ∧ b = p_pm r₁) ∨
         (a = q_mp r₁ ∧ b = p_mp r₁) ∨ (a = q_mm r₁ ∧ b = p_mm r₁)) →
        ∃ i : Fin 8, a = slot i ∧ b = partner i := by
      rintro a b (h | h | h | h | h | h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
      · exact ⟨6, h⟩
      · exact ⟨7, h⟩
    obtain ⟨i₁, hi1a, hi1b⟩ := to_slot p₁ p₂ hr₁
    obtain ⟨i₂, hi2a, hi2b⟩ := to_slot p₁ p₃ hr₂
    have hi_eq : i₁ = i₂ := hslot_inj (hi1a.symm.trans hi2a)
    exact h23 (hi1b.trans (by rw [hi_eq]; exact hi2b.symm))
  · -- ZERO mixed triple points (`f_core p₁ = f_core p₂ = extSurf j y`)!
    intro p₁ hp₁ p₂ hp₂ h12 hEq12 j y hy hEq_ext
    obtain ⟨r, hr⟩ := (hself_char p₁ p₂ hp₁ hp₂ h12).mp hEq12
    obtain ⟨k, _, hk⟩ := (hext_char j p₁ y hp₁ hy).mp hEq_ext
    have hk_s : |p₁ 1 - (p_ext k) 0| < d_s_min / 4 := by
      rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hs_ep k
      · exact hs_en k
    rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hpa_ne k r (hs_disj_Sall (p_ext k) (a_dp r) _ (hmp_mem k) (hma_mem r) hk_s ((hppp_s r).trans (hra_lt_ds r)))
    · exact hpa_ne k r (hs_disj_Sall (p_ext k) (a_dp r) _ (hmp_mem k) (hma_mem r) hk_s ((hppm_s r).trans (hra_lt_ds r)))
    · exact hpa_ne k r (hs_disj_Sall (p_ext k) (a_dp r) _ (hmp_mem k) (hma_mem r) hk_s ((hpmp_s r).trans (hra_lt_ds r)))
    · exact hpa_ne k r (hs_disj_Sall (p_ext k) (a_dp r) _ (hmp_mem k) (hma_mem r) hk_s ((hpmm_s r).trans (hra_lt_ds r)))
    · exact hpb_ne_ext k r (hs_disj_Sall (p_ext k) (b_dp r) _ (hmp_mem k) (hmb_mem r) hk_s (hs_qpp r))
    · exact hpb_ne_ext k r (hs_disj_Sall (p_ext k) (b_dp r) _ (hmp_mem k) (hmb_mem r) hk_s (hs_qpm r))
    · exact hpb_ne_ext k r (hs_disj_Sall (p_ext k) (b_dp r) _ (hmp_mem k) (hmb_mem r) hk_s (hs_qmp r))
    · exact hpb_ne_ext k r (hs_disj_Sall (p_ext k) (b_dp r) _ (hmp_mem k) (hmb_mem r) hk_s (hs_qmm r))
  · -- ZERO external-double-point-on-`f_core` triple points!
    intro p hp j₁ j₂ y₁ hy₁ y₂ hy₂ hne hEq1 hEq2
    obtain ⟨k₁, hj1, hk1⟩ := (hext_char j₁ p y₁ hp hy₁).mp hEq1
    obtain ⟨k₂, hj2, hk2⟩ := (hext_char j₂ p y₂ hp hy₂).mp hEq2
    have h1s : |p 1 - (p_ext k₁) 0| < d_s_min / 4 := by
      rcases hk1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hs_ep k₁
      · exact hs_en k₁
    have h2s : |p 1 - (p_ext k₂) 0| < d_s_min / 4 := by
      rcases hk2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hs_ep k₂
      · exact hs_en k₂
    have hk_eq : k₁ = k₂ := hpp_inj_idx (hs_disj_Sall (p_ext k₁) (p_ext k₂) (p 1) (hmp_mem k₁) (hmp_mem k₂) h1s h2s)
    subst hk_eq
    have hj_eq : j₁ = j₂ := hj1.symm.trans hj2
    have hy_eq : y₁ = y₂ := by
      rcases hk1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hk2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact h1b.trans h2b.symm
      · exact absurd (h1a.symm.trans h2a) (hpe_ne k₁)
      · exact absurd (h2a.symm.trans h1a) (hpe_ne k₁)
      · exact h1b.trans h2b.symm
    rcases hne with hjne | hyne
    · exact hjne hj_eq
    · exact hyne hy_eq

/-- Compatibility wrapper `whitney_move_twoScale_core_4d` matching `Stage3TwoScalePatchOutput.nonempty_iff`
verbatim (dropping the 1-parameter smooth homotopy `H_moved`). -/
theorem whitney_move_twoScale_core_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {m : ℤ} {ρ_c r_W0 r_top0 : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hrtop0_lt : r_top0 < ρ_c / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    {K_disj : Set M} (hKdisj_cl : IsClosed K_disj)
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    {extDom : Fin N_ext → Set (Euc 2)} (hext_cpt : ∀ j, IsCompact (extDom j))
    (S0 : CleanWhitneyState m r_W0 r_top0 Φ_col K_disj extSurf extDom)
    {t_00 s_00 : ℝ} (ht00 : 0 < t_00) (hs00 : 1 < s_00)
    {U_B : Set Euc4} (hUB_open : IsOpen U_B)
    {f_B : Euc4 → M}
    (hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B U_B)
    (hfB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z))
    (hPG0_sub_UB : {z : Euc4 | |z 0| ≤ t_00 ∧ |z 1| ≤ s_00 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_B)
    (hfB_core : ∀ t s : ℝ, |t| ≤ t_00 → |s| ≤ s_00 →
      f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s]))) :
    ∃ (t_0 s_0 η : ℝ) (U_P U_col : Set (Euc 2)) (f_moved : Euc4 → M),
      0 < t_0 ∧ t_0 ≤ t_00 ∧ 1 < s_0 ∧ s_0 ≤ s_00 ∧ 0 < η ∧ η ≤ 1 ∧
      IsOpen U_P ∧ ({p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ U_P) ∧
      IsOpen U_col ∧
      ({p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
        f_moved z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))) ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → f_moved z ∈ S0.img_sub) ∧
      let f_core : Euc 2 → M := fun p => f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
      let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
      (∀ p ∈ P_G, f_core p ∉ K_disj) ∧
      (∃ r_F_cancel > 0, r_F_cancel ≤ r_top0 ∧
        ∀ p ∈ P_G, ∀ q : Euc 2, |q 0| ≤ 1 + r_F_cancel / 8 → |q 1| ≤ r_F_cancel / 8 →
          f_core p ≠ Φ_col (parabSheetF q)) ∧
      (∀ j : Fin N_ext,
        IsAlgebraicallyBalanced {py : Euc 2 × Euc 2 | py.1 ∈ P_G ∧ py.2 ∈ extDom j ∧ f_core py.1 = extSurf j py.2}
          (fun py => manifoldTransverseSign4D orient f_core (extSurf j) py.1 py.2)) ∧
      IsAlgebraicallyBalanced {pq : Euc 2 × Euc 2 | pq.1 ∈ P_G ∧ pq.2 ∈ P_G ∧ pq.1 ≠ pq.2 ∧ f_core pq.1 = f_core pq.2}
        (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) ∧
      (∀ p₁ ∈ P_G, ∀ p₂ ∈ P_G, ∀ p₃ ∈ P_G, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        f_core p₁ = f_core p₂ → f_core p₁ ≠ f_core p₃) ∧
      (∀ p₁ ∈ P_G, ∀ p₂ ∈ P_G, p₁ ≠ p₂ → f_core p₁ = f_core p₂ →
        ∀ j, ∀ y ∈ extDom j, f_core p₁ ≠ extSurf j y) ∧
      (∀ p ∈ P_G, ∀ j₁ j₂, ∀ y₁ ∈ extDom j₁, ∀ y₂ ∈ extDom j₂, (j₁ ≠ j₂ ∨ y₁ ≠ y₂) →
        f_core p = extSurf j₁ y₁ → f_core p ≠ extSurf j₂ y₂) := by
  obtain ⟨t_0, s_0, η, U_P, U_col, f_moved, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h14, h15, h16, h17, h18, h19, h20, h21⟩ :=
    whitney_move_twoScale_core_with_homotopy_4d orient hρc0 hρc1 hrtop0_lt hΦ_sm hΦ_inj hΦ_bij
      hKdisj_cl hext_sm hext_cpt S0 ht00 hs00 hUB_open hfB_sm hfB_bij hPG0_sub_UB hfB_core
  exact ⟨t_0, s_0, η, U_P, U_col, f_moved, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩

end TwoScalePatchMove

end Poincare4DModern.Core
