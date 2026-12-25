import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingBirthLift5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1 — Manifold Flowbox Chart & Simultaneous Smooth 5D `(2, 3)` Birth

This module lifts the Euclidean `(2, 3)` birth model `(localBirth23Fun, birthGradVF)` from
`BKKPR20_Step1_HandleTradingBirthLift5D` to ANY smooth Hausdorff 5-manifold `M`:

1. `exists_regular_flowbox_chart_5d`: around any regular point `p₀` with `0 < X.lieDeriv F p₀`,
   constructs a maximal-atlas flowbox chart `e_box : OpenPartialHomeomorph M (Euc 5)` and `R > 0`
   straightening BOTH `F` (`F (e_box.symm y) = F p₀ + y 2`) AND `X`
   (`chartVec e_box X.toFun y = X.lieDeriv F (e_box.symm y) • mkEuc5 0 0 1 0 0`).
2. `exists_local_23_birth_in_regular_open_5d`: inside any open regular neighborhood `W ∋ p₀` and
   any height tolerance `η_h > 0`, constructs `(F_born, X_born)` agreeing with `(F, X)` outside a
   compact subset `K_box ⊆ W`, birthing EXACTLY two nondegenerate critical points `p₂` (index `2`)
   and `p₃` (index `3`) with `F p₀ - η_h < F_born p₂ < F_born p₃ < F p₀ + η_h`, preserving
   `IsMorse 5` and strict gradient-likeness `X_born.lieDeriv F_born ≥ 0` (`> 0 ↔ noncritical`),
   with explicit flat round attaching circle for `p₂` at the completely unmodified level `c_below`.
3. `exists_simultaneous_23_birth_5d`: simultaneous locally finite `(2, 3)` birth across any
   pairwise-disjoint locally finite family of regular open neighborhoods `W i ∋ p₀ i`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

private lemma contMDiffOn_mkEuc5 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {s : Set M} {f0 f1 f2 f3 f4 : M → ℝ}
    (h0 : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f0 s)
    (h1 : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f1 s)
    (h2 : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f2 s)
    (h3 : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f3 s)
    (h4 : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ f4 s) :
    ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞
      (fun x => mkEuc5 (f0 x) (f1 x) (f2 x) (f3 x) (f4 x)) s := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, Fin 5 → ℝ) ∞
      (fun x => ![f0 x, f1 x, f2 x, f3 x, f4 x]) s := by
    rw [contMDiffOn_pi_module_iff]
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact toEuc.contDiff.contMDiff.comp_contMDiffOn hpi

/-- Build a local `C^∞` chart `ψ` around `p₀` inside `W` with `ψ p₀ = 0`, `F (ψ.symm y) = F p₀ + y 2`,
and `0 < X.lieDeriv F x` on `ψ.source`. -/
private lemma exists_height_coord2_chart_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    {p₀ : M} (hXp : 0 < X.lieDeriv F p₀)
    {W : Set M} (hW_open : IsOpen W) (hp₀_W : p₀ ∈ W) :
    ∃ ψ : OpenPartialHomeomorph M Euc5,
      p₀ ∈ ψ.source ∧ ψ p₀ = 0 ∧ ψ.source ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ ψ.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψ.symm ψ.target ∧
      (∀ x ∈ ψ.source, 0 < X.lieDeriv F x) ∧
      (∀ y ∈ ψ.target, F (ψ.symm y) = F p₀ + y 2) := by
  classical
  let e₀ := chartAt Euc5 p₀
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp₀_src : p₀ ∈ e₀.source := mem_chart_source Euc5 p₀
  have hp₀_tgt : e₀ p₀ ∈ e₀.target := e₀.map_source hp₀_src
  let w : Euc5 → ℝ := fun y => F (e₀.symm y) - F p₀
  have hw_sm : ContDiffOn ℝ ∞ w e₀.target :=
    (contDiffOn_comp_chart_symm le_rfl he₀ hF).sub contDiffOn_const
  have hfd_ne : fderiv ℝ w (e₀ p₀) ≠ 0 := by
    intro h0
    have hlie := X.lieDeriv_chart hF he₀ hp₀_tgt
    rw [e₀.left_inv hp₀_src] at hlie
    have hfeq : fderiv ℝ (F ∘ e₀.symm) (e₀ p₀) = fderiv ℝ w (e₀ p₀) := by
      have hdiff : DifferentiableAt ℝ (F ∘ e₀.symm) (e₀ p₀) :=
        ((contDiffOn_comp_chart_symm le_rfl he₀ hF).contDiffAt (e₀.open_target.mem_nhds hp₀_tgt)).differentiableAt (by simp)
      exact ((hdiff.hasFDerivAt.sub_const (F p₀)).fderiv).symm
    rw [hfeq, h0, zero_apply] at hlie
    linarith
  have hex_r : ∃ r : Fin 5, fderiv ℝ w (e₀ p₀) (EuclideanSpace.single r (1 : ℝ)) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hfd_ne
    ext v
    have hv : v = ∑ r : Fin 5, v r • EuclideanSpace.single r (1 : ℝ) := by
      ext i
      simp [EuclideanSpace.single, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hv, map_sum]
    exact Finset.sum_eq_zero fun r _ => by rw [map_smul, hall r, smul_zero]
  rcases hex_r with ⟨r, hr_ne⟩
  obtain ⟨φc, Vc, W'c, hVc_open, hW'c_open, hp₀_Vc, hVc_sub, hVc_src, hW'c_tgt,
      hφc_eq, hVc_maps, hW'c_maps, hφcs_sm⟩ :=
    exists_coord_replace_diffeo e₀.open_target hw_sm hp₀_tgt hr_ne
  -- Coordinate swap `r ↔ 2` and translation so `p₀ ↦ 0` and coordinate `2` is `w`!
  let sw : Equiv.Perm (Fin 5) := Equiv.swap r (2 : Fin 5)
  let swapL : Euc5 ≃L[ℝ] Euc5 :=
    (LinearEquiv.ofBijective
      ({ toFun := fun y => WithLp.toLp 2 (fun i => y (sw i))
         map_add' := fun u v => by ext i; rfl
         map_smul' := fun c v => by ext i; rfl } : Euc5 →ₗ[ℝ] Euc5)
      ⟨fun u v h => by
        ext i
        have := congrArg (fun z : Euc5 => z (sw i)) h
        simpa [sw] using this,
       fun v => ⟨WithLp.toLp 2 (fun i => v (sw i)), by ext i; simp [sw]⟩⟩).toContinuousLinearEquiv
  have hswapL_inv : ∀ y : Euc5, swapL (swapL y) = y := fun y => by
    ext i; change y (sw (sw i)) = y i; simp [sw]
  have hswapL_2 : ∀ y : Euc5, swapL y 2 = y r := fun y => by
    change y (sw 2) = y r; simp [sw]
  let c₀ : Euc5 := φc (e₀ p₀)
  have hc₀_r : c₀ r = 0 := by
    dsimp [c₀]; rw [hφc_eq (e₀ p₀) hp₀_Vc]
    simp [w, e₀.left_inv hp₀_src, EuclideanSpace.single]
  let U_src : Set M :=
    (e₀.source ∩ e₀ ⁻¹' Vc) ∩ (W ∩ {x : M | 0 < X.lieDeriv F x})
  have hU_open : IsOpen U_src :=
    (e₀.continuousOn.isOpen_inter_preimage e₀.open_source hVc_open).inter
      (hW_open.inter (isOpen_lt continuous_const (X.contMDiff_lieDeriv hF).continuous))
  have hp₀_U : p₀ ∈ U_src := ⟨⟨hp₀_src, hp₀_Vc⟩, hp₀_W, hXp⟩
  let toF : M → Euc5 := fun x => swapL (φc (e₀ x) - c₀)
  let invF : Euc5 → M := fun y => e₀.symm (φc.symm (c₀ + swapL y))
  let U_tgt : Set Euc5 :=
    {y : Euc5 | c₀ + swapL y ∈ W'c ∧ invF y ∈ U_src}
  have hU_tgt_open : IsOpen U_tgt := by
    have h1 : IsOpen {y : Euc5 | c₀ + swapL y ∈ W'c} :=
      hW'c_open.preimage (continuous_const.add swapL.continuous)
    have hinv_cont : ContinuousOn invF {y : Euc5 | c₀ + swapL y ∈ W'c} :=
      e₀.continuousOn_symm.comp
        (hφcs_sm.continuousOn.comp (continuous_const.add swapL.continuous).continuousOn fun _ hy => hy)
        (fun y hy => hVc_sub (hW'c_maps _ hy))
    exact hinv_cont.isOpen_inter_preimage h1 hU_open
  have htoF_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ toF U_src := by
    have hφ_cd : ContDiffOn ℝ ∞ φc Vc := by
      have hraw : ContDiffOn ℝ ∞ (fun z : Euc5 => z + (w z - z r) • EuclideanSpace.single r (1 : ℝ)) Vc :=
        contDiffOn_id.add (((hw_sm.mono hVc_sub).sub (EuclideanSpace.proj r : Euc5 →L[ℝ] ℝ).contDiff.contDiffOn).smul
          contDiffOn_const)
      exact hraw.congr hφc_eq
    have he₀_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e₀ U_src :=
      (contMDiffOn_of_mem_maximalAtlas he₀).mono fun _ hx => hx.1.1
    exact (swapL.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      (hφ_cd.contMDiffOn.comp he₀_sm fun _ hx => hx.1.2)
  have hinvF_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ invF U_tgt := by
    have h1 : ContDiffOn ℝ ∞ (fun y : Euc5 => φc.symm (c₀ + swapL y)) U_tgt :=
      hφcs_sm.comp (contDiff_const.add swapL.contDiff).contDiffOn fun _ hy => hy.1
    exact (contMDiffOn_symm_of_mem_maximalAtlas he₀).comp h1.contMDiffOn fun _ hy =>
      hVc_sub (hW'c_maps _ hy.1)
  let ψ : OpenPartialHomeomorph M Euc5 :=
    { toFun := toF
      invFun := invF
      source := U_src
      target := U_tgt
      map_source' := fun x hx => by
        have hmemW' : c₀ + swapL (toF x) ∈ W'c := by
          dsimp [toF]; rw [hswapL_inv, add_sub_cancel]; exact hVc_maps (e₀ x) hx.1.2
        have hinv_eq : invF (toF x) = x := by
          dsimp [invF, toF]; rw [hswapL_inv, add_sub_cancel, φc.left_inv (hVc_src hx.1.2), e₀.left_inv hx.1.1]
        exact ⟨hmemW', hinv_eq.symm ▸ hx⟩
      map_target' := fun _ hy => hy.2
      left_inv' := fun x hx => by
        dsimp [invF, toF]; rw [hswapL_inv, add_sub_cancel, φc.left_inv (hVc_src hx.1.2), e₀.left_inv hx.1.1]
      right_inv' := fun y hy => by
        have hxV : φc.symm (c₀ + swapL y) ∈ Vc := hW'c_maps _ hy.1
        dsimp [toF, invF]
        rw [e₀.right_inv (hVc_sub hxV), φc.right_inv (hW'c_tgt hy.1), add_sub_cancel_left, hswapL_inv]
      open_source := hU_open
      open_target := hU_tgt_open
      continuousOn_toFun := htoF_sm.continuousOn
      continuousOn_invFun := hinvF_sm.continuousOn }
  refine ⟨ψ, hp₀_U, ?_, fun _ hx => hx.2.1, htoF_sm, hinvF_sm, fun _ hx => hx.2.2, fun y hy => ?_⟩
  · change swapL (φc (e₀ p₀) - c₀) = 0; simp [c₀]
  · change F (e₀.symm (φc.symm (c₀ + swapL y))) = F p₀ + y 2
    have hxV : φc.symm (c₀ + swapL y) ∈ Vc := hW'c_maps _ hy.1
    have hφeq := hφc_eq (φc.symm (c₀ + swapL y)) hxV
    rw [φc.right_inv (hW'c_tgt hy.1)] at hφeq
    have hcoord := congrArg (fun z : Euc5 => z r) hφeq
    have hsing : (EuclideanSpace.single r (1 : ℝ)) r = 1 := by simp [EuclideanSpace.single]
    have hsw : swapL y r = y 2 := by change y (sw r) = y 2; simp [sw]
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hc₀_r, zero_add, hsing, mul_one, hsw, w] at hcoord
    linarith

/-- **Simultaneous Regular Flowbox Chart (`exists_regular_flowbox_chart_5d`)**:
Around ANY regular point `p₀` with `0 < X.lieDeriv F p₀` inside open `W ∋ p₀`, constructs a
maximal-atlas `C^∞` flowbox chart `e_box` and `R > 0` such that:
1. `p₀ ∈ e_box.source`, `e_box p₀ = 0`, `Metric.closedBall (0 : Euc5) R ⊆ e_box.target`,
   `e_box.symm '' Metric.closedBall (0 : Euc5) R ⊆ W`,
2. `∀ y ∈ e_box.target, F (e_box.symm y) = F p₀ + y 2`,
3. `∀ y ∈ Metric.closedBall (0 : Euc5) R, 0 < X.lieDeriv F (e_box.symm y)`, AND
4. **`∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec e_box X.toFun y = X.lieDeriv F (e_box.symm y) • mkEuc5 0 0 1 0 0`**! -/
theorem exists_regular_flowbox_chart_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    {p₀ : M} (hXp : 0 < X.lieDeriv F p₀)
    {W : Set M} (hW_open : IsOpen W) (hp₀_W : p₀ ∈ W) :
    ∃ (e_box : OpenPartialHomeomorph M Euc5) (R : ℝ),
      0 < R ∧ p₀ ∈ e_box.source ∧ e_box p₀ = 0 ∧
      e_box ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      Metric.closedBall (0 : Euc5) R ⊆ e_box.target ∧
      e_box.symm '' Metric.closedBall (0 : Euc5) R ⊆ W ∧
      (∀ y ∈ e_box.target, F (e_box.symm y) = F p₀ + y 2) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) R, 0 < X.lieDeriv F (e_box.symm y)) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) R,
        chartVec e_box X.toFun y = X.lieDeriv F (e_box.symm y) • mkEuc5 0 0 1 0 0) := by
  classical
  obtain ⟨ψ, hp₀_src, hψp₀, hψ_W, hψ_sm, hψs_sm, hψ_pos, hψ_F⟩ :=
    exists_height_coord2_chart_5d hF hXp hW_open hp₀_W
  have h0_tgt : (0 : Euc5) ∈ ψ.target := by rw [← hψp₀]; exact ψ.map_source hp₀_src
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp ψ.open_target 0 h0_tgt
  have hcb_ψ : Metric.closedBall (0 : Euc5) (r₀ / 2) ⊆ ψ.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr₀_sub
  obtain ⟨χ, hχ_sm, hχ_Icc, hχ_one, hχ_van, hKχ_cpt, hKχ_sub⟩ :=
    chartBump ψ hψ_sm (0 : Euc5) (r₁ := r₀ / 4) (r₂ := r₀ / 2) (by positivity) (by linarith) hcb_ψ
  -- Compactly supported unit-speed vector field `X_norm := (χ / X.lieDeriv F) • X`:
  let g_inv : M → ℝ := fun x => if x ∈ ψ.source then χ x / X.lieDeriv F x else 0
  have hg_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_inv := by
    intro x
    by_cases hxK : x ∈ ψ.symm '' Metric.closedBall (0 : Euc5) (r₀ / 2)
    · have hxs : x ∈ ψ.source := hKχ_sub hxK
      have hinv : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => (X.lieDeriv F z)⁻¹) x :=
        (contDiffAt_inv ℝ (hψ_pos x hxs).ne').contMDiffAt.comp x ((X.contMDiff_lieDeriv hF) x)
      have hdiv : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => χ z / X.lieDeriv F z) x := by
        have hmul : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => χ z * (X.lieDeriv F z)⁻¹) x :=
          (hχ_sm x).mul hinv
        simpa only [div_eq_mul_inv] using hmul
      refine hdiv.congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hxs] with z hz; simp [g_inv, hz]
    · refine contMDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hKχ_cpt.isClosed.isOpen_compl.mem_nhds hxK] with z hz
      simp only [g_inv, hχ_van z hz, zero_div, ite_self]
  let X_norm : SmoothVectorField 5 M := SmoothVectorField.smul g_inv hg_sm X
  have hXn_van : ∀ x ∉ ψ.symm '' Metric.closedBall (0 : Euc5) (r₀ / 2), X_norm.toFun x = 0 := fun x hx => by
    change g_inv x • X.toFun x = 0
    simp only [g_inv, hχ_van x hx, zero_div, ite_self, zero_smul]
  let U₁ : Set M := ψ.source ∩ ψ ⁻¹' Metric.ball (0 : Euc5) (r₀ / 4)
  have hU₁_open : IsOpen U₁ := ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball
  have hp₀_U₁ : p₀ ∈ U₁ := ⟨hp₀_src, by rw [Set.mem_preimage, hψp₀]; exact Metric.mem_ball_self (by positivity)⟩
  have hU₁_sub : U₁ ⊆ ψ.symm '' Metric.closedBall (0 : Euc5) (r₀ / 4) := fun x hx =>
    ⟨ψ x, Metric.ball_subset_closedBall hx.2, ψ.left_inv hx.1⟩
  have hXn_one : ∀ x ∈ U₁, X_norm.lieDeriv F x = 1 := fun x hx => by
    rw [SmoothVectorField.lieDeriv_smul]
    simp only [g_inv, hx.1, ↓reduceIte, hχ_one x (hU₁_sub hx)]
    exact div_mul_cancel₀ 1 (hψ_pos x hx.1).ne'
  have hXn_toFun : ∀ x ∈ U₁, X_norm.toFun x = (1 / X.lieDeriv F x) • X.toFun x := fun x hx => by
    change g_inv x • X.toFun x = _
    simp only [g_inv, hx.1, ↓reduceIte, hχ_one x (hU₁_sub hx)]
  obtain ⟨Φ, hΦ0, hΦ_add, _, hΦ_sm, hΦ_curve, hΦ_deriv⟩ :=
    X_norm.exists_global_smooth_flow_compact_support hKχ_cpt hXn_van
  -- Choose `ε_box > 0` so `Φ '' (Ioo (-ε_box) ε_box ×ˢ (ψ.symm '' ball 0 ε_box)) ⊆ U₁`!
  have hopen_pre : IsOpen (Function.uncurry Φ ⁻¹' U₁) := hU₁_open.preimage hΦ_sm.continuous
  have hmem_pre : ((0 : ℝ), p₀) ∈ Function.uncurry Φ ⁻¹' U₁ := by
    change Φ 0 p₀ ∈ U₁; rwa [hΦ0]
  obtain ⟨I_t, V_x, hIt_open, hVx_open, h0_It, hp₀_Vx, hprod_sub⟩ :=
    isOpen_prod_iff.mp hopen_pre 0 p₀ hmem_pre
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.isOpen_iff.mp hIt_open 0 h0_It
  have hV_pre_open : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (V_x ∩ U₁)) :=
    ψ.continuousOn_symm.isOpen_inter_preimage ψ.open_target (hVx_open.inter hU₁_open)
  have h0_Vpre : (0 : Euc5) ∈ ψ.target ∩ ψ.symm ⁻¹' (V_x ∩ U₁) :=
    ⟨h0_tgt, by change ψ.symm 0 ∈ V_x ∩ U₁; rw [← hψp₀, ψ.left_inv hp₀_src]; exact ⟨hp₀_Vx, hp₀_U₁⟩⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.isOpen_iff.mp hV_pre_open 0 h0_Vpre
  let r_b : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (r₀ / 8)
  have hrb_pos : 0 < r_b := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hrb_ε₁ : r_b < ε₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hrb_ε₂ : r_b < ε₂ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hrb_r0 : r_b ≤ r₀ / 8 := min_le_right _ _
  -- Linear height along `Φ` inside `U₁`!
  have hΦ_stay_U₁ : ∀ (z : M), z ∈ ψ.symm '' Metric.ball (0 : Euc5) r_b →
      ∀ s : ℝ, |s| ≤ r_b → Φ s z ∈ U₁ := fun z hz s hs => by
    rcases hz with ⟨u, hu, rfl⟩
    have hu_ε₂ : u ∈ Metric.ball (0 : Euc5) ε₂ := Metric.ball_subset_ball hrb_ε₂.le hu
    have hs_ε₁ : s ∈ I_t := hε₁_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact lt_of_le_of_lt hs hrb_ε₁)
    exact hprod_sub (show (s, ψ.symm u) ∈ I_t ×ˢ V_x from ⟨hs_ε₁, (hε₂_sub hu_ε₂).2.1⟩)
  have hΦ_height : ∀ (z : M), z ∈ ψ.symm '' Metric.ball (0 : Euc5) r_b →
      ∀ s : ℝ, |s| ≤ r_b → F (Φ s z) = F z + s := by
    intro z hz s hs
    let g : ℝ → ℝ := fun τ => F (Φ τ z) - τ
    have hg_d : ∀ τ ∈ Set.Ioo (-r_b - (ε₁ - r_b) / 2) (r_b + (ε₁ - r_b) / 2), HasDerivAt g 0 τ := fun τ hτ => by
      have hτ_It : τ ∈ I_t := hε₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hτ.1, hτ.2])
      rcases hz with ⟨u, hu, rfl⟩
      have hU : Φ τ (ψ.symm u) ∈ U₁ :=
        hprod_sub (show (τ, ψ.symm u) ∈ I_t ×ˢ V_x from ⟨hτ_It, (hε₂_sub (Metric.ball_subset_ball hrb_ε₂.le hu)).2.1⟩)
      have h1 := (hΦ_deriv F hF τ (ψ.symm u)).sub (hasDerivAt_id' τ)
      rw [hXn_one _ hU, sub_self] at h1; exact h1
    have hIoo_s : s ∈ Set.Ioo (-r_b - (ε₁ - r_b) / 2) (r_b + (ε₁ - r_b) / 2) := by
      have := abs_le.mp hs; constructor <;> linarith
    have hIoo_0 : (0 : ℝ) ∈ Set.Ioo (-r_b - (ε₁ - r_b) / 2) (r_b + (ε₁ - r_b) / 2) :=
      ⟨by linarith, by linarith⟩
    have hconst := Convex.is_const_of_fderivWithin_eq_zero (convex_Ioo _ _)
      (fun τ hτ => (hg_d τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hτ, (hg_d τ hτ).hasFDerivAt.fderiv]; ext; simp)
      hIoo_s hIoo_0
    dsimp only [g] at hconst; rw [hΦ0, sub_zero] at hconst; linarith
  -- Flowbox chart `e_box` on `tgt := {y | birthRPerpSq y < r_b² ∧ |y 2| < r_b}`!
  let tgt : Set Euc5 := {y : Euc5 | birthRPerpSq y < r_b ^ 2 ∧ |y 2| < r_b}
  have hc_cont : ∀ i : Fin 5, Continuous (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).continuous
  have hrp_cont : Continuous birthRPerpSq :=
    ((((hc_cont 0).pow 2).add ((hc_cont 1).pow 2)).add ((hc_cont 3).pow 2)).add ((hc_cont 4).pow 2)
  have htgt_open : IsOpen tgt :=
    (isOpen_lt hrp_cont continuous_const).inter (isOpen_lt (continuous_abs.comp (hc_cont 2)) continuous_const)
  let proj0 : M → M := fun x => Φ (F p₀ - F x) x
  have hproj0_sm : ContMDiff (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ proj0 :=
    hΦ_sm.comp ((contMDiff_const.sub hF).prodMk contMDiff_id)
  let toF : M → Euc5 := fun x =>
    let z := ψ (proj0 x)
    mkEuc5 (z 0) (z 1) (F x - F p₀) (z 3) (z 4)
  let invF : Euc5 → M := fun y => Φ (y 2) (ψ.symm (mkEuc5 (y 0) (y 1) 0 (y 3) (y 4)))
  let src : Set M :=
    {x : M | |F x - F p₀| < r_b} ∩
      (proj0 ⁻¹' (ψ.source ∩ ψ ⁻¹' {u : Euc5 | u 2 = 0 ∧ birthRPerpSq u < r_b ^ 2}))
  -- Note: `{x | F (proj0 x) = F p₀}` holds automatically whenever `proj0 x ∈ ψ.symm '' ball 0 r_b`!
  -- To make `src` manifestly open (without an equality `u 2 = 0`), note `u 2 = 0` follows automatically
  -- on `src₀ := {x | |F x - F p₀| < r_b} ∩ proj0 ⁻¹' (ψ.source ∩ ψ ⁻¹' Metric.ball 0 r_b)`?
  -- Wait: if `proj0 x ∈ ψ.symm '' ball 0 r_b` and `|F x - F p₀| < r_b`, then flowing `proj0 x` by `F x - F p₀`
  -- reaches `x` with height `F (proj0 x) + (F x - F p₀) = F x`, SO `F (proj0 x) = F p₀`, HENCE `ψ (proj0 x) 2 = 0`!!
  let src₀ : Set M :=
    {x : M | |F x - F p₀| < r_b} ∩
      (proj0 ⁻¹' (ψ.source ∩ ψ ⁻¹' Metric.ball (0 : Euc5) r_b))
  have hsrc₀_open : IsOpen src₀ :=
    (isOpen_lt (continuous_abs.comp (hF.continuous.sub continuous_const)) continuous_const).inter
      ((ψ.continuousOn.isOpen_inter_preimage ψ.open_source Metric.isOpen_ball).preimage hproj0_sm.continuous)
  have hsrc₀_u2 : ∀ x ∈ src₀, ψ (proj0 x) 2 = 0 := fun x hx => by
    have hmem : proj0 x ∈ ψ.symm '' Metric.ball (0 : Euc5) r_b :=
      ⟨ψ (proj0 x), hx.2.2, ψ.left_inv hx.2.1⟩
    have hht := hΦ_height (proj0 x) hmem (F x - F p₀) hx.1.le
    have hback : Φ (F x - F p₀) (proj0 x) = x := by
      dsimp [proj0]; rw [hΦ_add, show (F x - F p₀) + (F p₀ - F x) = 0 by ring, hΦ0]
    rw [hback] at hht
    have hFp : F (proj0 x) = F p₀ := by linarith
    have hψval := hψ_F (ψ (proj0 x)) (ψ.map_source hx.2.1)
    rw [ψ.left_inv hx.2.1, hFp] at hψval
    linarith
  have htoF_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ toF src₀ := by
    have hψp : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (fun x => ψ (proj0 x)) src₀ :=
      hψ_sm.comp hproj0_sm.contMDiffOn fun _ hx => hx.2.1
    exact contMDiffOn_mkEuc5
      ((EuclideanSpace.proj 0 : Euc5 →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hψp)
      ((EuclideanSpace.proj 1 : Euc5 →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hψp)
      (hF.sub contMDiff_const).contMDiffOn
      ((EuclideanSpace.proj 3 : Euc5 →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hψp)
      ((EuclideanSpace.proj 4 : Euc5 →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn hψp)
  have hslice_ball : ∀ y ∈ tgt, mkEuc5 (y 0) (y 1) 0 (y 3) (y 4) ∈ Metric.ball (0 : Euc5) r_b := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖mkEuc5 (y 0) (y 1) 0 (y 3) (y 4)‖ ^ 2 = birthRPerpSq y := by
      rw [norm_sq_euc5]; simp [birthRPerpSq]
    nlinarith [norm_nonneg (mkEuc5 (y 0) (y 1) 0 (y 3) (y 4)), hy.1]
  have hinvF_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ invF tgt := by
    have hslice_cd : ContDiff ℝ ∞ (fun y : Euc5 => mkEuc5 (y 0) (y 1) 0 (y 3) (y 4)) := by
      have hc : ∀ i : Fin 5, ContDiff ℝ ∞ (fun z : Euc5 => z i) := fun i => (EuclideanSpace.proj i : Euc5 →L[ℝ] ℝ).contDiff
      exact contDiff_mkEuc5 (hc 0) (hc 1) contDiff_const (hc 3) (hc 4)
    have hψs_comp : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞
        (fun y : Euc5 => ψ.symm (mkEuc5 (y 0) (y 1) 0 (y 3) (y 4))) tgt :=
      hψs_sm.comp hslice_cd.contMDiff.contMDiffOn fun y hy =>
        (hε₂_sub (Metric.ball_subset_ball hrb_ε₂.le (hslice_ball y hy))).1
    exact hΦ_sm.comp_contMDiffOn ((EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffOn.prodMk hψs_comp)
  have hinvF_F : ∀ y ∈ tgt, F (invF y) = F p₀ + y 2 := fun y hy => by
    have hsb := hslice_ball y hy
    have hst : mkEuc5 (y 0) (y 1) 0 (y 3) (y 4) ∈ ψ.target :=
      (hε₂_sub (Metric.ball_subset_ball hrb_ε₂.le hsb)).1
    have hht := hΦ_height (ψ.symm (mkEuc5 (y 0) (y 1) 0 (y 3) (y 4))) ⟨_, hsb, rfl⟩ (y 2) hy.2.le
    rw [hψ_F _ hst] at hht; simpa [invF] using hht
  let e_box : OpenPartialHomeomorph M Euc5 :=
    { toFun := toF
      invFun := invF
      source := src₀
      target := tgt
      map_source' := fun x hx => by
        refine ⟨?_, hx.1⟩
        have hu2 := hsrc₀_u2 x hx
        have hball : ‖ψ (proj0 x)‖ < r_b := by simpa [Metric.mem_ball, dist_zero_right] using hx.2.2
        have hsq : birthRPerpSq (toF x) = ‖ψ (proj0 x)‖ ^ 2 := by
          rw [norm_sq_euc5]; simp [toF, birthRPerpSq, hu2]
        rw [hsq]; nlinarith [norm_nonneg (ψ (proj0 x))]
      map_target' := fun y hy => by
        have hFval := hinvF_F y hy
        have hsb := hslice_ball y hy
        have hst : mkEuc5 (y 0) (y 1) 0 (y 3) (y 4) ∈ ψ.target :=
          (hε₂_sub (Metric.ball_subset_ball hrb_ε₂.le hsb)).1
        have hproj : proj0 (invF y) = ψ.symm (mkEuc5 (y 0) (y 1) 0 (y 3) (y 4)) := by
          dsimp [proj0, invF]; rw [hFval, hΦ_add, show F p₀ - (F p₀ + y 2) + y 2 = 0 by ring, hΦ0]
        refine ⟨by change |F (invF y) - F p₀| < r_b; rw [hFval, add_sub_cancel_left]; exact hy.2, ?_, ?_⟩
        · rw [hproj]; exact ψ.map_target hst
        · change ψ (proj0 (invF y)) ∈ Metric.ball 0 r_b; rw [hproj, ψ.right_inv hst]; exact hsb
      left_inv' := fun x hx => by
        have hu2 := hsrc₀_u2 x hx
        have hmk : mkEuc5 (ψ (proj0 x) 0) (ψ (proj0 x) 1) 0 (ψ (proj0 x) 3) (ψ (proj0 x) 4) = ψ (proj0 x) := by
          apply euc5_ext <;> simp [hu2]
        change Φ (F x - F p₀) (ψ.symm (mkEuc5 (ψ (proj0 x) 0) (ψ (proj0 x) 1) 0 (ψ (proj0 x) 3) (ψ (proj0 x) 4))) = x
        rw [hmk, ψ.left_inv hx.2.1]
        dsimp [proj0]; rw [hΦ_add, show (F x - F p₀) + (F p₀ - F x) = 0 by ring, hΦ0]
      right_inv' := fun y hy => by
        have hFval := hinvF_F y hy
        have hsb := hslice_ball y hy
        have hst : mkEuc5 (y 0) (y 1) 0 (y 3) (y 4) ∈ ψ.target :=
          (hε₂_sub (Metric.ball_subset_ball hrb_ε₂.le hsb)).1
        have hproj : proj0 (invF y) = ψ.symm (mkEuc5 (y 0) (y 1) 0 (y 3) (y 4)) := by
          dsimp [proj0, invF]; rw [hFval, hΦ_add, show F p₀ - (F p₀ + y 2) + y 2 = 0 by ring, hΦ0]
        change mkEuc5 (ψ (proj0 (invF y)) 0) (ψ (proj0 (invF y)) 1) (F (invF y) - F p₀)
          (ψ (proj0 (invF y)) 3) (ψ (proj0 (invF y)) 4) = y
        rw [hproj, ψ.right_inv hst, hFval, add_sub_cancel_left]
        apply euc5_ext <;> simp
      open_source := hsrc₀_open
      open_target := htgt_open
      continuousOn_toFun := htoF_sm.continuousOn
      continuousOn_invFun := hinvF_sm.continuousOn }
  have he_ma : e_box ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
    mem_maximalAtlas_of_contMDiffOn e_box htoF_sm hinvF_sm
  let R : ℝ := r_b / 2
  have hR_pos : 0 < R := half_pos hrb_pos
  have hcb_tgt : Metric.closedBall (0 : Euc5) R ⊆ e_box.target := fun y hy => by
    have hnorm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hnsq : ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y, hR_pos]
    have hsq : ‖y‖ ^ 2 = birthRPerpSq y + y 2 ^ 2 := by rw [norm_sq_euc5]; unfold birthRPerpSq; ring
    have hrp_nn : 0 ≤ birthRPerpSq y := by unfold birthRPerpSq; positivity
    have hR_eq : R = r_b / 2 := rfl
    have h2 : |y 2| < r_b := by
      have : y 2 ^ 2 ≤ (r_b / 2) ^ 2 := by linarith [hR_eq ▸ hnsq]
      rw [abs_lt]; constructor <;> nlinarith [hrb_pos]
    have hrp : birthRPerpSq y < r_b ^ 2 := by nlinarith [sq_nonneg (y 2), hrb_pos, hR_eq ▸ hnsq]
    exact ⟨hrp, h2⟩
  have hcb_U₁ : ∀ y ∈ Metric.closedBall (0 : Euc5) R, e_box.symm y ∈ U₁ := fun y hy =>
    hΦ_stay_U₁ (ψ.symm (mkEuc5 (y 0) (y 1) 0 (y 3) (y 4))) ⟨_, hslice_ball y (hcb_tgt hy), rfl⟩ (y 2) (hcb_tgt hy).2.le
  refine ⟨e_box, R, hR_pos, ?_, ?_, he_ma, hcb_tgt, ?_, hinvF_F, ?_, ?_⟩
  · refine ⟨by simp [hrb_pos], ?_, ?_⟩
    · change Φ (F p₀ - F p₀) p₀ ∈ ψ.source; rw [sub_self, hΦ0]; exact hp₀_src
    · change ψ (Φ (F p₀ - F p₀) p₀) ∈ Metric.ball 0 r_b
      rw [sub_self, hΦ0, hψp₀]; exact Metric.mem_ball_self hrb_pos
  · change mkEuc5 (ψ (Φ (F p₀ - F p₀) p₀) 0) (ψ (Φ (F p₀ - F p₀) p₀) 1) (F p₀ - F p₀)
      (ψ (Φ (F p₀ - F p₀) p₀) 3) (ψ (Φ (F p₀ - F p₀) p₀) 4) = 0
    rw [sub_self, hΦ0, hψp₀]; apply euc5_ext <;> simp
  · rintro _ ⟨y, hy, rfl⟩; exact hψ_W (hcb_U₁ y hy).1
  · intro y hy; exact hψ_pos _ (hcb_U₁ y hy).1
  · intro y hy
    have hyt : y ∈ e_box.target := hcb_tgt hy
    have hxs : e_box.symm y ∈ e_box.source := e_box.map_target hyt
    have hU₁ : e_box.symm y ∈ U₁ := hcb_U₁ y hy
    -- Along `τ ↦ Φ τ (e_box.symm y)`, `e_box (Φ τ (e_box.symm y)) = y + τ • e₂` near `τ = 0`!
    have hcurv := (hΦ_curve (e_box.symm y)).2 0 (Set.mem_univ 0) e_box he_ma (by simpa [hΦ0] using hxs)
    dsimp only at hcurv
    rw [hΦ0, e_box.right_inv hyt] at hcurv
    have hev : (fun τ => e_box (Φ τ (e_box.symm y))) =ᶠ[𝓝 (0 : ℝ)] fun τ => y + τ • mkEuc5 0 0 1 0 0 := by
      have hδ_pos : 0 < r_b - |y 2| := sub_pos.mpr hyt.2
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with τ hτ
      have hytτ : y + τ • mkEuc5 0 0 1 0 0 ∈ tgt := by
        refine ⟨by simpa [birthRPerpSq] using hyt.1, ?_⟩
        have h2 : (y + τ • mkEuc5 0 0 1 0 0) 2 = y 2 + τ := by simp
        rw [h2]
        have h1 := le_abs_self (y 2)
        have h2' := neg_le_abs (y 2)
        rw [abs_lt]; constructor <;> linarith [hτ.1, hτ.2]
      have hinvτ : e_box.symm (y + τ • mkEuc5 0 0 1 0 0) = Φ τ (e_box.symm y) := by
        have h0 : (y + τ • mkEuc5 0 0 1 0 0) 0 = y 0 := by simp
        have h1 : (y + τ • mkEuc5 0 0 1 0 0) 1 = y 1 := by simp
        have h2' : (y + τ • mkEuc5 0 0 1 0 0) 2 = y 2 + τ := by simp
        have h3 : (y + τ • mkEuc5 0 0 1 0 0) 3 = y 3 := by simp
        have h4 : (y + τ • mkEuc5 0 0 1 0 0) 4 = y 4 := by simp
        change Φ ((y + τ • mkEuc5 0 0 1 0 0) 2)
            (ψ.symm (mkEuc5 ((y + τ • mkEuc5 0 0 1 0 0) 0) ((y + τ • mkEuc5 0 0 1 0 0) 1) 0
              ((y + τ • mkEuc5 0 0 1 0 0) 3) ((y + τ • mkEuc5 0 0 1 0 0) 4))) =
          Φ τ (Φ (y 2) (ψ.symm (mkEuc5 (y 0) (y 1) 0 (y 3) (y 4))))
        rw [h0, h1, h2', h3, h4, hΦ_add, add_comm]
      rw [← hinvτ, e_box.right_inv hytτ]
    have hd_lin : HasDerivAt (fun τ : ℝ => y + τ • mkEuc5 0 0 1 0 0) (mkEuc5 0 0 1 0 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (mkEuc5 0 0 1 0 0)).const_add y
    have hXn_chart : chartVec e_box X_norm.toFun y = mkEuc5 0 0 1 0 0 :=
      (hcurv.congr_of_eventuallyEq hev.symm).unique hd_lin
    have hrel : X.toFun (e_box.symm y) = X.lieDeriv F (e_box.symm y) • X_norm.toFun (e_box.symm y) := by
      rw [hXn_toFun _ hU₁, smul_smul, mul_one_div_cancel (hψ_pos _ hU₁.1).ne', one_smul]
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm y) (X.toFun (e_box.symm y)) = _
    rw [hrel, map_smul]
    exact congrArg (X.lieDeriv F (e_box.symm y) • ·) hXn_chart

set_option maxHeartbeats 1600000 in
/-- **Local 5D `(2, 3)` Morse Birth in Any Arbitrarily Small Regular Open Set (`exists_local_23_birth_in_regular_open_5d`)**:
Given a smooth Hausdorff 5-manifold `M`, `C^∞` `F : M → ℝ`, `X : SmoothVectorField 5 M`, a regular
point `p₀ ∈ W` (`0 < X.lieDeriv F p₀`), and `η_h > 0`, constructs compact `K_box ⊆ W`, flowbox
chart `e_box`, `C^∞` `F_born`, `X_born : SmoothVectorField 5 M`, `ρ, δ, r_bot > 0` such that:
1. `F_born = F` and `X_born = X` outside `K_box ⊆ W`,
2. `Crit(F_born) ∩ e_box.symm '' ball 0 R = {p₂, p₃}` (`p₂` index 2, `p₃` index 3) with
   `F p₀ - η_h < F_born p₂ < F_born p₃ < F p₀ + η_h`,
3. `IsMorse 5 F → IsMorse 5 F_born`,
4. `X_born.lieDeriv F_born ≥ 0` everywhere where `X.lieDeriv F ≥ 0`, strictly `> 0` off `Crit(F_born)`,
5. At the completely unmodified level `c_below = F p₀ - (ρ² + 7δ)`, `F_born = F`, `X_born = X`
   on a neighborhood of `{y 2 = -(ρ² + 7δ)}` inside `e_box`, and inside `e_box` the attaching
   circle of `p₂` under `X_born` is the exact flat round circle
   `e_box.symm '' {mkEuc5 (r_bot * cos θ) (r_bot * sin θ) (-(ρ² + 7δ)) 0 0 | θ ∈ ℝ}` (`0 < r_bot < ρ`)! -/
theorem exists_local_23_birth_in_regular_open_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {p₀ : M} (hXp : 0 < X.lieDeriv F p₀)
    {W : Set M} (hW_open : IsOpen W) (hp₀_W : p₀ ∈ W)
    {η_h : ℝ} (hη_pos : 0 < η_h) :
    ∃ (e_box : OpenPartialHomeomorph M Euc5) (R ρ δ r_bot : ℝ)
      (K_box : Set M) (F_born : M → ℝ) (X_born : SmoothVectorField 5 M),
      0 < R ∧ 0 < ρ ∧ 0 < δ ∧ 0 < r_bot ∧ r_bot < ρ ∧
      ρ + ρ ^ 2 + 12 * δ < R / 2 ∧
      e_box ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      Metric.closedBall (0 : Euc5) R ⊆ e_box.target ∧
      e_box.symm '' Metric.closedBall (0 : Euc5) R ⊆ W ∧
      K_box = e_box.symm '' Metric.closedBall (0 : Euc5) (3 * R / 4) ∧
      IsCompact K_box ∧ K_box ⊆ W ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_born ∧
      (∀ x ∉ K_box, F_born x = F x) ∧
      (∀ x ∉ K_box, X_born.toFun x = X.toFun x) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) R, F_born (e_box.symm y) = F p₀ + localBirth23Fun ρ δ y) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) (R / 2), chartVec e_box X_born.toFun y = birthGradVF ρ δ y) ∧
      (∀ y ∈ Metric.ball (0 : Euc5) R,
        IsCriticalPt 5 F_born (e_box.symm y) ↔ y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ) ∧
      (F p₀ - η_h < F_born (e_box.symm (localBirth23_p2 δ)) ∧
       F_born (e_box.symm (localBirth23_p2 δ)) < F_born (e_box.symm (localBirth23_p3 δ)) ∧
       F_born (e_box.symm (localBirth23_p3 δ)) < F p₀ + η_h) ∧
      (∃ φ₂ : OpenPartialHomeomorph M Euc5,
        e_box.symm (localBirth23_p2 δ) ∈ φ₂.source ∧ φ₂ (e_box.symm (localBirth23_p2 δ)) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂ φ₂.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂.symm φ₂.target ∧
        ∀ y ∈ φ₂.target, F_born (φ₂.symm y) = F_born (e_box.symm (localBirth23_p2 δ)) + morseQuad 2 5 y) ∧
      (∃ φ₃ : OpenPartialHomeomorph M Euc5,
        e_box.symm (localBirth23_p3 δ) ∈ φ₃.source ∧ φ₃ (e_box.symm (localBirth23_p3 δ)) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃ φ₃.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃.symm φ₃.target ∧
        ∀ y ∈ φ₃.target, F_born (φ₃.symm y) = F_born (e_box.symm (localBirth23_p3 δ)) + morseQuad 3 5 y) ∧
      (IsMorse 5 F → IsMorse 5 F_born) ∧
      (∀ x : M, 0 ≤ X_born.lieDeriv F_born x) ∧
      (∀ x : M, 0 < X_born.lieDeriv F_born x ↔ ¬ IsCriticalPt 5 F_born x) ∧
      (∀ θ : ℝ, ∃ γ : ℝ → M,
        γ 0 = e_box.symm (mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-(ρ ^ 2 + 7 * δ)) 0 0) ∧
        X_born.IsIntegralCurve γ (Set.Ioi 0) ∧
        ContinuousOn γ (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → γ t ∈ e_box.symm '' Metric.closedBall (0 : Euc5) (R / 2)) ∧
        Tendsto γ atTop (𝓝 (e_box.symm (localBirth23_p2 δ)))) := by
  classical
  obtain ⟨e_box, R₀, hR₀_pos, _, _, he_ma, hcb₀, hW₀, he_F, he_Xpos, he_Xchart⟩ :=
    exists_regular_flowbox_chart_5d hF hXp hW_open hp₀_W
  obtain ⟨M_st, hM_ge1, hM_bd⟩ := exists_deriv_smoothTransition_bound
  let R : ℝ := min R₀ (η_h / 2)
  have hR_pos : 0 < R := lt_min hR₀_pos (by positivity)
  have hcb_R : Metric.closedBall (0 : Euc5) R ⊆ e_box.target :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hcb₀
  have hW_R : e_box.symm '' Metric.closedBall (0 : Euc5) R ⊆ W :=
    (Set.image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))).trans hW₀
  let ρ : ℝ := min (R / 8) (1 / 8)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ_le_R8 : ρ ≤ R / 8 := min_le_left _ _
  have hρ_le_8 : ρ ≤ 1 / 8 := min_le_right _ _
  let δ : ℝ := ρ ^ 2 / (100 * M_st)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsmall : 8 * M_st * δ < ρ ^ 2 := by
    dsimp [δ]; field_simp [show M_st ≠ 0 by linarith]; nlinarith [sq_pos_of_pos hρ_pos]
  have hδρ : 40 * δ < ρ ^ 2 := by
    dsimp [δ]; rw [div_eq_mul_inv, show 40 * (ρ ^ 2 * (100 * M_st)⁻¹) = (40 / (100 * M_st)) * ρ ^ 2 by ring]
    have hfrac : 40 / (100 * M_st) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith [sq_pos_of_pos hρ_pos]
  have hbox_in : ρ + ρ ^ 2 + 12 * δ < R / 2 := by
    have hρ2 : ρ ^ 2 ≤ ρ / 8 := by nlinarith
    nlinarith
  obtain ⟨r_bot, hrbot_pos, hrbot_lt, hcirc_fwd, _⟩ :=
    exists_birthGradVF_bottom_round_circle hρ_pos hδ_pos hM_bd hsmall hδρ
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box e_box.source :=
    contMDiffOn_of_mem_maximalAtlas he_ma
  have hes_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e_box.symm e_box.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_ma
  let K_in : Set M := e_box.symm '' Metric.closedBall (0 : Euc5) (R / 2)
  let K_box : Set M := e_box.symm '' Metric.closedBall (0 : Euc5) (3 * R / 4)
  have hcb_34 : Metric.closedBall (0 : Euc5) (3 * R / 4) ⊆ e_box.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb_R
  obtain ⟨χ, hχ_sm, hχ_Icc, hχ_one, hχ_van, hKbox_cpt, hKbox_sub⟩ :=
    chartBump e_box he_sm (0 : Euc5) (r₁ := R / 2) (r₂ := 3 * R / 4) (by positivity) (by linarith) hcb_34
  have hKbox_W : K_box ⊆ W :=
    (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith))).trans hW_R
  let U_R : Set M := e_box.symm '' Metric.ball (0 : Euc5) R
  have hUR_open : IsOpen U_R := by
    have hEq : U_R = e_box.source ∩ e_box ⁻¹' Metric.ball (0 : Euc5) R := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyt := hcb_R (Metric.ball_subset_closedBall hy)
        exact ⟨e_box.map_target hyt, by simpa [e_box.right_inv hyt] using hy⟩
      · rintro ⟨hxs, hxy⟩; exact ⟨e_box x, hxy, e_box.left_inv hxs⟩
    rw [hEq]; exact e_box.continuousOn.isOpen_inter_preimage e_box.open_source Metric.isOpen_ball
  let F_born : M → ℝ := fun x =>
    if x ∈ U_R then F p₀ + localBirth23Fun ρ δ (e_box x) else F x
  have hFborn_out_in : ∀ x ∉ K_in, F_born x = F x := fun x hx => by
    dsimp only [F_born]
    split_ifs with hU
    · rcases hU with ⟨y, hy, rfl⟩
      have hyt := hcb_R (Metric.ball_subset_closedBall hy)
      have hy_ge : R / 2 ≤ ‖y‖ := by
        by_contra hlt; push Not at hlt
        exact hx ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hlt.le, rfl⟩
      rw [e_box.right_inv hyt, localBirth23Fun_eq_proj2_of_norm_ge hρ_pos hδ_pos (by linarith), he_F y hyt]
    · rfl
  have hFborn_out : ∀ x ∉ K_box, F_born x = F x := fun x hx =>
    hFborn_out_in x fun hin => hx (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hin)
  have hKin_cpt : IsCompact K_in :=
    (isCompact_closedBall (0 : Euc5) (R / 2)).image_of_continuousOn
      (e_box.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_R))
  have hFborn_ev_out : ∀ x ∉ K_in, F_born =ᶠ[𝓝 x] F := fun x hx =>
    Filter.eventually_of_mem (hKin_cpt.isClosed.isOpen_compl.mem_nhds hx) fun z hz => hFborn_out_in z hz
  have hFborn_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_born := by
    intro x
    by_cases hU : x ∈ U_R
    · have hev : F_born =ᶠ[𝓝 x] fun z => F p₀ + localBirth23Fun ρ δ (e_box z) :=
        Filter.eventually_of_mem (hUR_open.mem_nhds hU) fun z hz => by simp [F_born, hz]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have hxs : x ∈ e_box.source := by
        rcases hU with ⟨y, hy, rfl⟩; exact e_box.map_target (hcb_R (Metric.ball_subset_closedBall hy))
      exact (contDiff_const.add (contDiff_localBirth23Fun ρ δ)).contMDiff.contMDiffAt.comp x
        (he_sm.contMDiffAt (e_box.open_source.mem_nhds hxs))
    · have hx_not : x ∉ K_in := fun hin =>
        hU (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) hin)
      exact (hF x).congr_of_eventuallyEq (hFborn_ev_out x hx_not)
  have hFborn_cb : ∀ y ∈ Metric.closedBall (0 : Euc5) R,
      F_born (e_box.symm y) = F p₀ + localBirth23Fun ρ δ y := fun y hy => by
    by_cases hyb : y ∈ Metric.ball (0 : Euc5) R
    · have hmem : e_box.symm y ∈ U_R := ⟨y, hyb, rfl⟩
      simp only [F_born, hmem, ↓reduceIte, e_box.right_inv (hcb_R hy)]
    · have hy_ge : R ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hyb
      have hx_not : e_box.symm y ∉ K_in := by
        rintro ⟨z, hz, heq⟩
        have hyz := e_box.symm.injOn (hcb_R hy) ((Metric.closedBall_subset_closedBall (by linarith)).trans hcb_R hz) heq.symm
        rw [hyz] at hy_ge
        have : ‖z‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        linarith
      rw [hFborn_out_in _ hx_not, localBirth23Fun_eq_proj2_of_norm_ge hρ_pos hδ_pos (by linarith), he_F y (hcb_R hy)]
  -- Blended vector field `X_born := (1 - χ) • X + pushforwardChart e_box (birthGradVF ρ δ) χ`!
  let X_push : SmoothVectorField 5 M :=
    SmoothVectorField.pushforwardChart e_box he_sm hes_sm (birthGradVF ρ δ) (contDiff_birthGradVF ρ δ)
      χ hχ_sm K_box hKbox_cpt.isClosed hKbox_sub hχ_van
  let X_born : SmoothVectorField 5 M :=
    SmoothVectorField.add
      (SmoothVectorField.smul (fun x => 1 - χ x) (contMDiff_const.sub hχ_sm) X) X_push
  have hXborn_out : ∀ x ∉ K_box, X_born.toFun x = X.toFun x := fun x hx => by
    change (1 - χ x) • X.toFun x + X_push.toFun x = X.toFun x
    rw [hχ_van x hx, sub_zero, one_smul,
      SmoothVectorField.pushforwardChart_eq_zero_of_not_mem _ _ _ _ _ _ _ _ _ _ _ hx, add_zero]
  have hXborn_in_chart : ∀ y ∈ Metric.closedBall (0 : Euc5) (R / 2),
      chartVec e_box X_born.toFun y = birthGradVF ρ δ y := fun y hy => by
    have hyt : y ∈ e_box.target := hcb_R (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hxs : e_box.symm y ∈ e_box.source := e_box.map_target hyt
    have hχ1 : χ (e_box.symm y) = 1 := hχ_one _ ⟨y, hy, rfl⟩
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm y)
      ((1 - χ (e_box.symm y)) • X.toFun (e_box.symm y) + X_push.toFun (e_box.symm y)) = _
    rw [hχ1, sub_self, zero_smul, zero_add]
    -- Unfold `X_push.toFun (e_box.symm y)` in chart `e_box`:
    have hleft : e_box.symm (e_box (e_box.symm y)) = e_box.symm y := e_box.left_inv hxs
    have hcast : ∀ {w₁ w₂ : M} (h : w₁ = w₂) (u : TangentSpace (𝓘(ℝ, Euc5)) w₁),
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box w₂ (h ▸ u) =
          mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box w₁ u := by
      intro w₁ w₂ h; subst h; intro u; rfl
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm y)
      (if hxe : e_box.symm y ∈ e_box.source then
        χ (e_box.symm y) • (e_box.left_inv hxe ▸
          (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box (e_box.symm y))
            (birthGradVF ρ δ (e_box (e_box.symm y))) :
            TangentSpace (𝓘(ℝ, Euc5)) (e_box.symm (e_box (e_box.symm y)))))
      else 0) = _
    simp only [hxs, ↓reduceDIte, hχ1, one_smul]
    rw [hcast hleft]
    have hcomp := mfderiv_comp (e_box (e_box.symm y))
      (he_sm.contMDiffAt (e_box.open_source.mem_nhds (e_box.map_target (e_box.map_source hxs))) |>.mdifferentiableAt (by simp))
      (hes_sm.contMDiffAt (e_box.open_target.mem_nhds (e_box.map_source hxs)) |>.mdifferentiableAt (by simp))
    have h1 := congrArg (fun L => L (birthGradVF ρ δ (e_box (e_box.symm y)))) hcomp
    have hev_id : (e_box ∘ e_box.symm) =ᶠ[𝓝 (e_box (e_box.symm y))] id :=
      Filter.eventually_of_mem (e_box.open_target.mem_nhds (e_box.map_source hxs)) fun z hz => e_box.right_inv hz
    have hmf_id : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e_box ∘ e_box.symm) (e_box (e_box.symm y)) =
        ContinuousLinearMap.id ℝ Euc5 := by
      rw [hev_id.mfderiv_eq]; exact mfderiv_id
    rw [hmf_id] at h1
    change birthGradVF ρ δ (e_box (e_box.symm y)) =
      mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box (e_box.symm (e_box (e_box.symm y)))
        (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e_box.symm (e_box (e_box.symm y))
          (birthGradVF ρ δ (e_box (e_box.symm y)))) at h1
    rw [e_box.right_inv hyt] at h1 ⊢
    exact h1.symm
  -- Exact critical points inside `ball 0 R`!
  have hcrit_ball : ∀ y ∈ Metric.ball (0 : Euc5) R,
      IsCriticalPt 5 F_born (e_box.symm y) ↔ y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ := fun y hy => by
    have hyt := hcb_R (Metric.ball_subset_closedBall hy)
    have hxs := e_box.map_target hyt
    rw [isCriticalPt_iff_chart (n := 5) he_ma hxs (hFborn_sm (e_box.symm y) |>.of_le (by simp)),
      e_box.right_inv hyt]
    have hev : (F_born ∘ e_box.symm) =ᶠ[𝓝 y] fun z => F p₀ + localBirth23Fun ρ δ z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz =>
        hFborn_cb z (Metric.ball_subset_closedBall hz)
    rw [hev.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (localBirth23Fun ρ δ) y :=
      (contDiff_localBirth23Fun ρ δ).differentiable (by simp) y
    have hfd : fderiv ℝ (fun z => F p₀ + localBirth23Fun ρ δ z) y = fderiv ℝ (localBirth23Fun ρ δ) y :=
      ((hasFDerivAt_const (F p₀) y).add hdiff.hasFDerivAt).fderiv |>.trans (by simp)
    rw [hfd]
    exact localBirth23Fun_critical_iff hρ_pos hδ_pos hM_bd hsmall y
  -- Critical point values & Morse charts!
  have hp2_ball : localBirth23_p2 δ ∈ Metric.ball (0 : Euc5) (R / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖localBirth23_p2 δ‖ ^ 2 = (3 * δ / 4) ^ 2 := by
      rw [norm_sq_euc5]; simp [localBirth23_p2]
    nlinarith [norm_nonneg (localBirth23_p2 δ)]
  have hp3_ball : localBirth23_p3 δ ∈ Metric.ball (0 : Euc5) (R / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖localBirth23_p3 δ‖ ^ 2 = (3 * δ / 4) ^ 2 := by
      rw [norm_sq_euc5]; simp [localBirth23_p3]
    nlinarith [norm_nonneg (localBirth23_p3 δ)]
  have hcb_crit := localBirth23Fun_crit_bounds hρ_pos hδ_pos
  have hvals : F p₀ - η_h < F_born (e_box.symm (localBirth23_p2 δ)) ∧
      F_born (e_box.symm (localBirth23_p2 δ)) < F_born (e_box.symm (localBirth23_p3 δ)) ∧
      F_born (e_box.symm (localBirth23_p3 δ)) < F p₀ + η_h := by
    rw [hFborn_cb _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp2_ball)),
        hFborn_cb _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp3_ball))]
    have hR_η : R ≤ η_h / 2 := min_le_right _ _
    exact ⟨by linarith [hcb_crit.1], by linarith [hcb_crit.2.1], by linarith [hcb_crit.2.2]⟩
  -- Pull back Morse charts from `localBirth23Fun_morse_indices`!
  have hpull_chart : ∀ (k : ℕ) (q : Euc5), q ∈ Metric.ball (0 : Euc5) R →
      (∃ φ : OpenPartialHomeomorph Euc5 Euc5,
        q ∈ φ.source ∧ φ q = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ φ.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.target, localBirth23Fun ρ δ (φ.symm y) = localBirth23Fun ρ δ q + morseQuad k 5 y) →
      ∃ ψm : OpenPartialHomeomorph M Euc5,
        e_box.symm q ∈ ψm.source ∧ ψm (e_box.symm q) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψm ψm.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ ψm.symm ψm.target ∧
        ∀ y ∈ ψm.target, F_born (ψm.symm y) = F_born (e_box.symm q) + morseQuad k 5 y := by
    intro k q hq ⟨φ, hq_src, hφq, hφ_sm, hφs_sm, hφ_quad⟩
    let φ' := φ.restrOpen (φ.source ∩ Metric.ball (0 : Euc5) R) (φ.open_source.inter Metric.isOpen_ball)
    let ψm := e_box.trans φ'
    have hqt : q ∈ e_box.target := hcb_R (Metric.ball_subset_closedBall hq)
    refine ⟨ψm, ⟨e_box.map_target hqt, by
        change e_box (e_box.symm q) ∈ φ'.source
        rw [e_box.right_inv hqt]; exact ⟨hq_src, ⟨hq_src, hq⟩⟩⟩,
      by change φ (e_box (e_box.symm q)) = 0; rw [e_box.right_inv hqt, hφq], ?_, ?_, fun y hy => ?_⟩
    · exact (hφ_sm.mono (t := φ'.source) fun _ hz => (by exact hz.1)).comp (he_sm.mono (by exact fun _ hx => hx.1)) fun _ hx => hx.2
    · exact (hes_sm.mono (t := φ'.source) fun _ hz => hcb_R (Metric.ball_subset_closedBall (by exact hz.2.2))).comp
        (hφs_sm.mono (by exact fun _ hy => hy.1.1)) fun _ hy => φ'.map_target hy.1
    · have hpy : φ.symm y ∈ φ.source ∩ Metric.ball (0 : Euc5) R := (φ'.map_target hy.1).2
      change F_born (e_box.symm (φ.symm y)) = _
      rw [hFborn_cb _ (Metric.ball_subset_closedBall hpy.2),
        hFborn_cb _ (Metric.ball_subset_closedBall hq), hφ_quad y hy.1.1]; ring
  obtain ⟨hch2_euc, hch3_euc⟩ := localBirth23Fun_morse_indices hρ_pos hδ_pos
  have hch2 := hpull_chart 2 (localBirth23_p2 δ) (Metric.ball_subset_ball (by linarith) hp2_ball) hch2_euc
  have hch3 := hpull_chart 3 (localBirth23_p3 δ) (Metric.ball_subset_ball (by linarith) hp3_ball) hch3_euc
  -- `IsMorse 5 F → IsMorse 5 F_born`:
  have hMorse : IsMorse 5 F → IsMorse 5 F_born := fun hFM x _ hxCrit => by
    by_cases hU : x ∈ U_R
    · rcases hU with ⟨y, hy, rfl⟩
      have hyt := hcb_R (Metric.ball_subset_closedBall hy)
      have hxs := e_box.map_target hyt
      have hy_crit : y = localBirth23_p2 δ ∨ y = localBirth23_p3 δ := (hcrit_ball y hy).mp hxCrit
      rw [isNondegenerateCrit_iff_chart (n := 5) he_ma hxs (hFborn_sm _ |>.of_le (by simp)), e_box.right_inv hyt]
      have hev : (F_born ∘ e_box.symm) =ᶠ[𝓝 y] fun z => F p₀ + localBirth23Fun ρ δ z :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz =>
          hFborn_cb z (Metric.ball_subset_closedBall hz)
      have hev_fd : fderiv ℝ (F_born ∘ e_box.symm) =ᶠ[𝓝 y] fderiv ℝ (localBirth23Fun ρ δ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        have hev_z : (F_born ∘ e_box.symm) =ᶠ[𝓝 z] fun u => F p₀ + localBirth23Fun ρ δ u :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu =>
            hFborn_cb u (Metric.ball_subset_closedBall hu)
        rw [hev_z.fderiv_eq]
        have hdiff := ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) z).hasFDerivAt
        exact ((hasFDerivAt_const (F p₀) z).add hdiff).fderiv.trans (by simp)
      have hfd0 : fderiv ℝ (F_born ∘ e_box.symm) y = 0 := by
        rw [hev.fderiv_eq]
        have hdiff := ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) y).hasFDerivAt
        have hfd_add : fderiv ℝ (fun z => F p₀ + localBirth23Fun ρ δ z) y = fderiv ℝ (localBirth23Fun ρ δ) y :=
          ((hasFDerivAt_const (F p₀) y).add hdiff).fderiv.trans (by simp)
        rw [hfd_add]
        exact (localBirth23Fun_critical_iff hρ_pos hδ_pos hM_bd hsmall y).mpr hy_crit
      rw [hev_fd.fderiv_eq]
      exact ⟨hfd0, localBirth23Fun_hessian_bijective hρ_pos hδ_pos hy_crit⟩
    · have hx_not : x ∉ K_in := fun hin => hU (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) hin)
      have hev := hFborn_ev_out x hx_not
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))
  -- Strict gradient-likeness of `X_born` along `F_born`:
  have hXborn_grad : (∀ x : M, 0 ≤ X_born.lieDeriv F_born x) ∧
      (∀ x : M, 0 < X_born.lieDeriv F_born x ↔ ¬ IsCriticalPt 5 F_born x) := by
    have hpt : ∀ x : M, 0 ≤ X_born.lieDeriv F_born x ∧
        (0 < X_born.lieDeriv F_born x ↔ ¬ IsCriticalPt 5 F_born x) := fun x => by
      by_cases hxK : x ∈ K_box
      · rcases hxK with ⟨y, hy, rfl⟩
        have hy_R : y ∈ Metric.ball (0 : Euc5) R := Metric.closedBall_subset_ball (by linarith) hy
        have hyt : y ∈ e_box.target := hcb_R (Metric.ball_subset_closedBall hy_R)
        have hxs : e_box.symm y ∈ e_box.source := e_box.map_target hyt
        have hfd_Fborn : fderiv ℝ (F_born ∘ e_box.symm) y = fderiv ℝ (localBirth23Fun ρ δ) y := by
          have hev : (F_born ∘ e_box.symm) =ᶠ[𝓝 y] fun z => F p₀ + localBirth23Fun ρ δ z :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_R) fun z hz =>
              hFborn_cb z (Metric.ball_subset_closedBall hz)
          rw [hev.fderiv_eq]
          exact ((hasFDerivAt_const (F p₀) y).add
            ((contDiff_localBirth23Fun ρ δ).differentiable (by simp) y).hasFDerivAt).fderiv.trans (by simp)
        have hpush : X_push.lieDeriv F_born (e_box.symm y) =
            χ (e_box.symm y) * fderiv ℝ (localBirth23Fun ρ δ) y (birthGradVF ρ δ y) := by
          rw [SmoothVectorField.lieDeriv_pushforwardChart _ _ _ _ _ _ _ _ _ _ _ hFborn_sm hxs,
            e_box.right_inv hyt, hfd_Fborn]
        have hX_term : X.lieDeriv F_born (e_box.symm y) =
            X.lieDeriv F (e_box.symm y) * fderiv ℝ (localBirth23Fun ρ δ) y (mkEuc5 0 0 1 0 0) := by
          rw [X.lieDeriv_chart hFborn_sm he_ma hyt, hfd_Fborn,
            he_Xchart y (Metric.closedBall_subset_closedBall (min_le_left _ _) (Metric.ball_subset_closedBall hy_R)),
            map_smul, smul_eq_mul]
        have hlie : X_born.lieDeriv F_born (e_box.symm y) =
            (1 - χ (e_box.symm y)) * X.lieDeriv F_born (e_box.symm y) +
            X_push.lieDeriv F_born (e_box.symm y) := by
          rw [SmoothVectorField.lieDeriv_add, SmoothVectorField.lieDeriv_smul]
        rw [hlie, hpush, hX_term]
        by_cases hy_in : y ∈ Metric.closedBall (0 : Euc5) (R / 2)
        · rw [hχ_one _ ⟨y, hy_in, rfl⟩, sub_self, zero_mul, zero_add, one_mul]
          have hbg := fderiv_localBirth23Fun_birthGradVF_nonneg_and_pos_iff hρ_pos hδ_pos hM_bd hsmall y
          refine ⟨hbg.1, ?_⟩
          rw [hbg.2, hcrit_ball y hy_R, not_or]
        · have hy_gt : R / 2 < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hy_in
          have hev_p2 : localBirth23Fun ρ δ =ᶠ[𝓝 y] fun z => z 2 :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy_gt) fun z hz => by
              have hzn : R / 2 < ‖z‖ := hz
              exact localBirth23Fun_eq_proj2_of_norm_ge hρ_pos hδ_pos (by linarith)
          have hfd_e2 : fderiv ℝ (localBirth23Fun ρ δ) y = (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) := by
            rw [hev_p2.fderiv_eq]; exact (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ).hasFDerivAt.fderiv
          have hbg_e2 : birthGradVF ρ δ y = mkEuc5 0 0 1 0 0 :=
            birthGradVF_eq_e2_of_norm_ge hρ_pos hδ_pos (by linarith)
          rw [hfd_e2, hbg_e2]
          have heval : (EuclideanSpace.proj 2 : Euc5 →L[ℝ] ℝ) (mkEuc5 0 0 1 0 0) = 1 := rfl
          rw [heval, mul_one, mul_one]
          have hχ_b := hχ_Icc (e_box.symm y)
          have hXp_y := he_Xpos y (Metric.closedBall_subset_closedBall (min_le_left _ _) (Metric.ball_subset_closedBall hy_R))
          have hpos_val : 0 < (1 - χ (e_box.symm y)) * X.lieDeriv F (e_box.symm y) + χ (e_box.symm y) := by
            by_cases hχ0 : χ (e_box.symm y) = 0
            · rw [hχ0]; linarith
            · have hχ_pos : 0 < χ (e_box.symm y) := lt_of_le_of_ne hχ_b.1 (Ne.symm hχ0)
              have h1 : 0 ≤ (1 - χ (e_box.symm y)) * X.lieDeriv F (e_box.symm y) :=
                mul_nonneg (by linarith [hχ_b.2]) hXp_y.le
              linarith
          have hnot_crit : ¬ IsCriticalPt 5 F_born (e_box.symm y) := by
            rw [hcrit_ball y hy_R, not_or]
            refine ⟨fun h => by rw [h] at hy_gt; have := Metric.mem_ball.mp hp2_ball; simp [dist_zero_right] at this; linarith,
                    fun h => by rw [h] at hy_gt; have := Metric.mem_ball.mp hp3_ball; simp [dist_zero_right] at this; linarith⟩
          exact ⟨hpos_val.le, iff_of_true hpos_val hnot_crit⟩
      · have hx_not_in : x ∉ K_in := fun hin =>
          hxK (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hin)
        have hev := hFborn_ev_out x hx_not_in
        have hlie_eq : X_born.lieDeriv F_born x = X.lieDeriv F x := by
          unfold SmoothVectorField.lieDeriv
          rw [hXborn_out x hxK, mfderivReal_congr_of_eventuallyEq hev]
        rw [hlie_eq, isCriticalPt_congr_of_eventuallyEq hev]
        exact ⟨hX_nn x, hX_pos x⟩
    exact ⟨fun x => (hpt x).1, fun x => (hpt x).2⟩
  -- Lift the exact round attaching circle integral curves from `hcirc_fwd`!
  have hcirc_lift : ∀ θ : ℝ, ∃ γ : ℝ → M,
      γ 0 = e_box.symm (mkEuc5 (r_bot * Real.cos θ) (r_bot * Real.sin θ) (-(ρ ^ 2 + 7 * δ)) 0 0) ∧
      X_born.IsIntegralCurve γ (Set.Ioi 0) ∧
      ContinuousOn γ (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → γ t ∈ e_box.symm '' Metric.closedBall (0 : Euc5) (R / 2)) ∧
      Tendsto γ atTop (𝓝 (e_box.symm (localBirth23_p2 δ))) := fun θ => by
    obtain ⟨γ_euc, hγ0, hγd, hγbd, hγlim⟩ := hcirc_fwd θ
    have hγ_cb : ∀ t : ℝ, 0 ≤ t → γ_euc t ∈ Metric.closedBall (0 : Euc5) (R / 2) := fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hbd := hγbd t ht
      have hsq : ‖γ_euc t‖ ^ 2 = birthRPerpSq (γ_euc t) + γ_euc t 2 ^ 2 := by
        rw [norm_sq_euc5]; unfold birthRPerpSq; ring
      have h2sq : γ_euc t 2 ^ 2 ≤ (ρ ^ 2 + 11 * δ) ^ 2 := by have := abs_le.mp hbd.2; nlinarith
      have hsum : ‖γ_euc t‖ ^ 2 ≤ (ρ + (ρ ^ 2 + 11 * δ)) ^ 2 := by nlinarith [hbd.1, h2sq, mul_pos hρ_pos (by positivity : 0 < ρ ^ 2 + 11 * δ)]
      nlinarith [norm_nonneg (γ_euc t)]
    have hγ_cont : ContinuousOn γ_euc (Set.Ici 0) := fun t ht => (hγd t ht).continuousAt.continuousWithinAt
    let γ : ℝ → M := fun t => e_box.symm (γ_euc t)
    have hγ_contM : ContinuousOn γ (Set.Ici 0) :=
      e_box.continuousOn_symm.comp hγ_cont fun t ht =>
        hcb_R (Metric.closedBall_subset_closedBall (by linarith) (hγ_cb t ht))
    refine ⟨γ, by simp [γ, hγ0], ?_, hγ_contM, fun t ht => ⟨γ_euc t, hγ_cb t ht, rfl⟩, ?_⟩
    · refine ⟨hγ_contM.mono Set.Ioi_subset_Ici_self, fun t ht e he hmem => ?_⟩
      have hcb_t := hγ_cb t ht.le
      have hyt := hcb_R (Metric.closedBall_subset_closedBall (by linarith) hcb_t)
      have hd_box : HasDerivAt (fun τ => e_box (γ τ)) (chartVec e_box X_born.toFun (e_box (γ t))) t := by
        have hev : (fun τ => e_box (γ τ)) =ᶠ[𝓝 t] γ_euc :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun τ hτ =>
            e_box.right_inv (hcb_R (Metric.closedBall_subset_closedBall (by linarith) (hγ_cb τ hτ.le)))
        have hd := (hγd t ht.le).congr_of_eventuallyEq hev
        rwa [e_box.right_inv hyt, hXborn_in_chart _ hcb_t]
      exact X_born.hasDerivAt_chart_of_chart he_ma he
        (hγ_contM.continuousAt (Ici_mem_nhds ht)) (e_box.map_target hyt) hmem hd_box
    · have hp2_t : localBirth23_p2 δ ∈ e_box.target :=
        hcb_R (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hp2_ball))
      exact (e_box.continuousOn_symm.continuousAt (e_box.open_target.mem_nhds hp2_t)).tendsto.comp hγlim
  exact ⟨e_box, R, ρ, δ, r_bot, K_box, F_born, X_born,
    hR_pos, hρ_pos, hδ_pos, hrbot_pos, hrbot_lt, hbox_in,
    he_ma, hcb_R, hW_R, rfl, hKbox_cpt, hKbox_W,
    hFborn_sm, hFborn_out, hXborn_out, hFborn_cb, hXborn_in_chart,
    hcrit_ball, hvals, hch2, hch3, hMorse, hXborn_grad.1, hXborn_grad.2, hcirc_lift⟩

/-- **Simultaneous Locally Finite 5D `(2, 3)` Morse Birth (`exists_simultaneous_23_birth_5d`)**:
Given ANY smooth Hausdorff 5-manifold `M`, `C^∞` `(F, X)` with `0 ≤ X.lieDeriv F` (`> 0 ↔ noncritical`),
and ANY pairwise-disjoint locally finite family of open regular neighborhoods `W i ∋ p₀ i` (`i : ι`),
simultaneously executes `exists_local_23_birth_in_regular_open_5d` inside every `W i`, returning
globally `C^∞` `(F_born, X_born)` agreeing with `(F, X)` outside `⋃ i, K_box i`! -/
theorem exists_simultaneous_23_birth_5d
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    (p₀ : ι → M) (hXp : ∀ i, 0 < X.lieDeriv F (p₀ i))
    (W : ι → Set M) (hW_open : ∀ i, IsOpen (W i)) (hp₀_W : ∀ i, p₀ i ∈ W i)
    (hW_pw : Pairwise (Disjoint on W))
    (hW_lf : LocallyFinite W)
    (η_h : ι → ℝ) (hη_pos : ∀ i, 0 < η_h i) :
    ∃ (e_box : ι → OpenPartialHomeomorph M Euc5) (R ρ δ r_bot : ι → ℝ)
      (K_box : ι → Set M) (F_born : M → ℝ) (X_born : SmoothVectorField 5 M),
      (∀ i, 0 < R i ∧ 0 < ρ i ∧ 0 < δ i ∧ 0 < r_bot i ∧ r_bot i < ρ i ∧
        ρ i + ρ i ^ 2 + 12 * δ i < R i / 2) ∧
      (∀ i, e_box i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M) ∧
      (∀ i, Metric.closedBall (0 : Euc5) (R i) ⊆ (e_box i).target) ∧
      (∀ i, (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i) ⊆ W i) ∧
      (∀ i, K_box i = (e_box i).symm '' Metric.closedBall (0 : Euc5) (3 * R i / 4)) ∧
      (∀ i, IsCompact (K_box i) ∧ K_box i ⊆ W i) ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_born ∧
      (∀ x, (∀ i, x ∉ K_box i) → F_born x = F x) ∧
      (∀ x, (∀ i, x ∉ K_box i) → X_born.toFun x = X.toFun x) ∧
      (∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R i),
        F_born ((e_box i).symm y) = F (p₀ i) + localBirth23Fun (ρ i) (δ i) y) ∧
      (∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R i / 2),
        chartVec (e_box i) X_born.toFun y = birthGradVF (ρ i) (δ i) y) ∧
      (∀ i, ∀ y ∈ Metric.ball (0 : Euc5) (R i),
        IsCriticalPt 5 F_born ((e_box i).symm y) ↔
          y = localBirth23_p2 (δ i) ∨ y = localBirth23_p3 (δ i)) ∧
      (∀ i, F (p₀ i) - η_h i < F_born ((e_box i).symm (localBirth23_p2 (δ i))) ∧
        F_born ((e_box i).symm (localBirth23_p2 (δ i))) < F_born ((e_box i).symm (localBirth23_p3 (δ i))) ∧
        F_born ((e_box i).symm (localBirth23_p3 (δ i))) < F (p₀ i) + η_h i) ∧
      (∀ i, ∃ φ₂ : OpenPartialHomeomorph M Euc5,
        (e_box i).symm (localBirth23_p2 (δ i)) ∈ φ₂.source ∧ φ₂ ((e_box i).symm (localBirth23_p2 (δ i))) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂ φ₂.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂.symm φ₂.target ∧
        ∀ y ∈ φ₂.target, F_born (φ₂.symm y) = F_born ((e_box i).symm (localBirth23_p2 (δ i))) + morseQuad 2 5 y) ∧
      (∀ i, ∃ φ₃ : OpenPartialHomeomorph M Euc5,
        (e_box i).symm (localBirth23_p3 (δ i)) ∈ φ₃.source ∧ φ₃ ((e_box i).symm (localBirth23_p3 (δ i))) = 0 ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃ φ₃.source ∧
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃.symm φ₃.target ∧
        ∀ y ∈ φ₃.target, F_born (φ₃.symm y) = F_born ((e_box i).symm (localBirth23_p3 (δ i))) + morseQuad 3 5 y) ∧
      (IsMorse 5 F → IsMorse 5 F_born) ∧
      (∀ x : M, 0 ≤ X_born.lieDeriv F_born x) ∧
      (∀ x : M, 0 < X_born.lieDeriv F_born x ↔ ¬ IsCriticalPt 5 F_born x) ∧
      (∀ i, ∀ θ : ℝ, ∃ γ : ℝ → M,
        γ 0 = (e_box i).symm (mkEuc5 (r_bot i * Real.cos θ) (r_bot i * Real.sin θ)
          (-(ρ i ^ 2 + 7 * δ i)) 0 0) ∧
        X_born.IsIntegralCurve γ (Set.Ioi 0) ∧
        ContinuousOn γ (Set.Ici 0) ∧
        (∀ t : ℝ, 0 ≤ t → γ t ∈ (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i / 2)) ∧
        Tendsto γ atTop (𝓝 ((e_box i).symm (localBirth23_p2 (δ i))))) := by
  classical
  have hloc := fun i : ι => exists_local_23_birth_in_regular_open_5d hF hX_nn hX_pos (hXp i)
    (hW_open i) (hp₀_W i) (hη_pos i)
  choose e_box R ρ δ r_bot K_box Fi Xi hspec using hloc
  have hparams : ∀ i, 0 < R i ∧ 0 < ρ i ∧ 0 < δ i ∧ 0 < r_bot i ∧ r_bot i < ρ i ∧
      ρ i + ρ i ^ 2 + 12 * δ i < R i / 2 := fun i => by
    rcases hspec i with ⟨h1, h2, h3, h4, h5, h6, _⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  have he_ma : ∀ i, e_box i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, h, _⟩; exact h
  have hcb_R : ∀ i, Metric.closedBall (0 : Euc5) (R i) ⊆ (e_box i).target := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, h, _⟩; exact h
  have hW_R : ∀ i, (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i) ⊆ W i := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, h, _⟩; exact h
  have hK_eq : ∀ i, K_box i = (e_box i).symm '' Metric.closedBall (0 : Euc5) (3 * R i / 4) := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hK_cpt : ∀ i, IsCompact (K_box i) := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hK_W : ∀ i, K_box i ⊆ W i := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hFi_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (Fi i) := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hFi_out : ∀ i, ∀ x ∉ K_box i, Fi i x = F x := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hXi_out : ∀ i, ∀ x ∉ K_box i, (Xi i).toFun x = X.toFun x := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hFi_cb : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R i),
      Fi i ((e_box i).symm y) = F (p₀ i) + localBirth23Fun (ρ i) (δ i) y := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hXi_cb : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (R i / 2),
      chartVec (e_box i) (Xi i).toFun y = birthGradVF (ρ i) (δ i) y := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hFi_crit : ∀ i, ∀ y ∈ Metric.ball (0 : Euc5) (R i),
      IsCriticalPt 5 (Fi i) ((e_box i).symm y) ↔
        y = localBirth23_p2 (δ i) ∨ y = localBirth23_p3 (δ i) := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hFi_vals : ∀ i, F (p₀ i) - η_h i < Fi i ((e_box i).symm (localBirth23_p2 (δ i))) ∧
      Fi i ((e_box i).symm (localBirth23_p2 (δ i))) < Fi i ((e_box i).symm (localBirth23_p3 (δ i))) ∧
      Fi i ((e_box i).symm (localBirth23_p3 (δ i))) < F (p₀ i) + η_h i := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hFi_ch2 : ∀ i, ∃ φ₂ : OpenPartialHomeomorph M Euc5,
      (e_box i).symm (localBirth23_p2 (δ i)) ∈ φ₂.source ∧ φ₂ ((e_box i).symm (localBirth23_p2 (δ i))) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂ φ₂.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₂.symm φ₂.target ∧
      ∀ y ∈ φ₂.target, Fi i (φ₂.symm y) = Fi i ((e_box i).symm (localBirth23_p2 (δ i))) + morseQuad 2 5 y := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hFi_ch3 : ∀ i, ∃ φ₃ : OpenPartialHomeomorph M Euc5,
      (e_box i).symm (localBirth23_p3 (δ i)) ∈ φ₃.source ∧ φ₃ ((e_box i).symm (localBirth23_p3 (δ i))) = 0 ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃ φ₃.source ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ φ₃.symm φ₃.target ∧
      ∀ y ∈ φ₃.target, Fi i (φ₃.symm y) = Fi i ((e_box i).symm (localBirth23_p3 (δ i))) + morseQuad 3 5 y := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hFi_morse : ∀ i, IsMorse 5 F → IsMorse 5 (Fi i) := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hXi_nn : ∀ i, ∀ x : M, 0 ≤ (Xi i).lieDeriv (Fi i) x := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hXi_pos : ∀ i, ∀ x : M, 0 < (Xi i).lieDeriv (Fi i) x ↔ ¬ IsCriticalPt 5 (Fi i) x := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
  have hXi_circ : ∀ i, ∀ θ : ℝ, ∃ γ : ℝ → M,
      γ 0 = (e_box i).symm (mkEuc5 (r_bot i * Real.cos θ) (r_bot i * Real.sin θ) (-(ρ i ^ 2 + 7 * δ i)) 0 0) ∧
      (Xi i).IsIntegralCurve γ (Set.Ioi 0) ∧
      ContinuousOn γ (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → γ t ∈ (e_box i).symm '' Metric.closedBall (0 : Euc5) (R i / 2)) ∧
      Tendsto γ atTop (𝓝 ((e_box i).symm (localBirth23_p2 (δ i)))) := fun i => by
    rcases hspec i with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩; exact h
  have hK_lf : LocallyFinite K_box := hW_lf.subset hK_W
  have hK_closed : IsClosed (⋃ i, K_box i) := hK_lf.isClosed_iUnion fun i => (hK_cpt i).isClosed
  let F_born : M → ℝ := fun x => if hx : ∃ i, x ∈ W i then Fi hx.choose x else F x
  let X_raw : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x := fun x =>
    if hx : ∃ i, x ∈ W i then (Xi hx.choose).toFun x else X.toFun x
  have hF_W : ∀ i, ∀ x ∈ W i, F_born x = Fi i x := fun i x hx => by
    have hex : ∃ j, x ∈ W j := ⟨i, hx⟩
    dsimp only [F_born]; simp only [hex, ↓reduceDIte]
    have heq : hex.choose = i := by by_contra hne; exact Set.disjoint_left.mp (hW_pw hne) hex.choose_spec hx
    subst heq; rfl
  have hX_W : ∀ i, ∀ x ∈ W i, X_raw x = (Xi i).toFun x := fun i x hx => by
    have hex : ∃ j, x ∈ W j := ⟨i, hx⟩
    dsimp only [X_raw]; simp only [hex, ↓reduceDIte]
    have heq : hex.choose = i := by by_contra hne; exact Set.disjoint_left.mp (hW_pw hne) hex.choose_spec hx
    subst heq; rfl
  have hF_out : ∀ x, (∀ i, x ∉ K_box i) → F_born x = F x := fun x hx => by
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩; rw [hF_W i x hxW]; exact hFi_out i x (hx i)
    · dsimp only [F_born]; simp only [hex, ↓reduceDIte]
  have hX_out : ∀ x, (∀ i, x ∉ K_box i) → X_raw x = X.toFun x := fun x hx => by
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩; rw [hX_W i x hxW]; exact hXi_out i x (hx i)
    · dsimp only [X_raw]; simp only [hex, ↓reduceDIte]
  have hF_ev_W : ∀ i, ∀ x ∈ W i, F_born =ᶠ[𝓝 x] Fi i := fun i x hxW =>
    Filter.eventually_of_mem ((hW_open i).mem_nhds hxW) fun z hz => hF_W i z hz
  have hF_ev_out : ∀ x, (∀ i, x ∉ K_box i) → F_born =ᶠ[𝓝 x] F := fun x hx =>
    Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds (by simp [hx])) fun z hz =>
      hF_out z (by simpa using hz)
  have hF_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F_born := by
    intro x
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩
      exact (hFi_sm i x).congr_of_eventuallyEq (hF_ev_W i x hxW)
    · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
      exact (hF x).congr_of_eventuallyEq (hF_ev_out x hxK)
  have hX_chart : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
      ContDiffOn ℝ ∞ (chartVec e X_raw) e.target := by
    intro e he y hy
    refine ContDiffAt.contDiffWithinAt ?_
    let x := e.symm y
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' W i) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW_open i)
      refine (((Xi i).smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy, hxW⟩] with z hz
      dsimp only [chartVec]
      rw [hX_W i (e.symm z) hz.2]
    · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (⋃ i, K_box i)ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hK_closed.isOpen_compl
      refine ((X.smooth_chartVec e he).contDiffAt (e.open_target.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hy, by simpa using hxK⟩] with z hz
      dsimp only [chartVec]
      rw [hX_out (e.symm z) (by simpa using hz.2)]
  let X_born : SmoothVectorField 5 M := ⟨X_raw, hX_chart⟩
  have hp2_cb : ∀ i, localBirth23_p2 (δ i) ∈ Metric.closedBall (0 : Euc5) (R i) := fun i => by
    have hp := hparams i
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖localBirth23_p2 (δ i)‖ ^ 2 = (3 * δ i / 4) ^ 2 := by
      rw [norm_sq_euc5]; simp [localBirth23_p2]
    nlinarith [norm_nonneg (localBirth23_p2 (δ i)), sq_nonneg (ρ i)]
  have hp3_cb : ∀ i, localBirth23_p3 (δ i) ∈ Metric.closedBall (0 : Euc5) (R i) := fun i => by
    have hp := hparams i
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖localBirth23_p3 (δ i)‖ ^ 2 = (3 * δ i / 4) ^ 2 := by
      rw [norm_sq_euc5]; simp [localBirth23_p3]
    nlinarith [norm_nonneg (localBirth23_p3 (δ i)), sq_nonneg (ρ i)]
  refine ⟨e_box, R, ρ, δ, r_bot, K_box, F_born, X_born,
    hparams, he_ma, hcb_R, hW_R, hK_eq, fun i => ⟨hK_cpt i, hK_W i⟩,
    hF_sm, hF_out, hX_out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y hy
    rw [hF_W i _ (hW_R i ⟨y, hy, rfl⟩)]
    exact hFi_cb i y hy
  · intro i y hy
    have hp := hparams i
    have hyW : (e_box i).symm y ∈ W i :=
      hW_R i ⟨y, Metric.closedBall_subset_closedBall (by linarith) hy, rfl⟩
    change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (e_box i) ((e_box i).symm y) (X_raw ((e_box i).symm y)) = _
    rw [hX_W i _ hyW]
    exact hXi_cb i y hy
  · intro i y hy
    have hyW : (e_box i).symm y ∈ W i := hW_R i ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
    rw [isCriticalPt_congr_of_eventuallyEq (hF_ev_W i _ hyW)]
    exact hFi_crit i y hy
  · intro i
    rw [hF_W i _ (hW_R i ⟨_, hp2_cb i, rfl⟩), hF_W i _ (hW_R i ⟨_, hp3_cb i, rfl⟩)]
    exact hFi_vals i
  · intro i
    obtain ⟨φ₂, hsrc, h0, hsm, hss, hq⟩ := hFi_ch2 i
    let φ₂' := φ₂.restrOpen (φ₂.source ∩ W i) (φ₂.open_source.inter (hW_open i))
    have hp2W : (e_box i).symm (localBirth23_p2 (δ i)) ∈ W i := hW_R i ⟨_, hp2_cb i, rfl⟩
    refine ⟨φ₂', ⟨hsrc, ⟨hsrc, hp2W⟩⟩, h0,
      hsm.mono fun _ hx => hx.1, hss.mono fun _ hy => hy.1, fun y hy => ?_⟩
    have hpyW : φ₂'.symm y ∈ W i := (φ₂'.map_target hy).2.2
    rw [hF_W i _ hpyW, hF_W i _ hp2W]
    exact hq y hy.1
  · intro i
    obtain ⟨φ₃, hsrc, h0, hsm, hss, hq⟩ := hFi_ch3 i
    let φ₃' := φ₃.restrOpen (φ₃.source ∩ W i) (φ₃.open_source.inter (hW_open i))
    have hp3W : (e_box i).symm (localBirth23_p3 (δ i)) ∈ W i := hW_R i ⟨_, hp3_cb i, rfl⟩
    refine ⟨φ₃', ⟨hsrc, ⟨hsrc, hp3W⟩⟩, h0,
      hsm.mono fun _ hx => hx.1, hss.mono fun _ hy => hy.1, fun y hy => ?_⟩
    have hpyW : φ₃'.symm y ∈ W i := (φ₃'.map_target hy).2.2
    rw [hF_W i _ hpyW, hF_W i _ hp3W]
    exact hq y hy.1
  · intro hFM x _ hxCrit
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩
      have hev := hF_ev_W i x hxW
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hFi_morse i hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))
    · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hev := hF_ev_out x hxK
      exact (isNondegenerateCrit_congr_of_eventuallyEq hev).mpr
        (hFM x (Set.mem_univ x) ((isCriticalPt_congr_of_eventuallyEq hev).mp hxCrit))
  · intro x
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩
      have hlie : X_born.lieDeriv F_born x = (Xi i).lieDeriv (Fi i) x := by
        unfold SmoothVectorField.lieDeriv
        change mfderivReal 5 F_born x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
        rw [hX_W i x hxW, mfderivReal_congr_of_eventuallyEq (hF_ev_W i x hxW)]
      rw [hlie]; exact hXi_nn i x
    · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hlie : X_born.lieDeriv F_born x = X.lieDeriv F x := by
        unfold SmoothVectorField.lieDeriv
        change mfderivReal 5 F_born x (X_raw x) = mfderivReal 5 F x (X.toFun x)
        rw [hX_out x hxK, mfderivReal_congr_of_eventuallyEq (hF_ev_out x hxK)]
      rw [hlie]; exact hX_nn x
  · intro x
    by_cases hex : ∃ i, x ∈ W i
    · rcases hex with ⟨i, hxW⟩
      have hev := hF_ev_W i x hxW
      have hlie : X_born.lieDeriv F_born x = (Xi i).lieDeriv (Fi i) x := by
        unfold SmoothVectorField.lieDeriv
        change mfderivReal 5 F_born x (X_raw x) = mfderivReal 5 (Fi i) x ((Xi i).toFun x)
        rw [hX_W i x hxW, mfderivReal_congr_of_eventuallyEq hev]
      rw [hlie, isCriticalPt_congr_of_eventuallyEq hev]; exact hXi_pos i x
    · have hxK : ∀ i, x ∉ K_box i := fun i hi => hex ⟨i, hK_W i hi⟩
      have hev := hF_ev_out x hxK
      have hlie : X_born.lieDeriv F_born x = X.lieDeriv F x := by
        unfold SmoothVectorField.lieDeriv
        change mfderivReal 5 F_born x (X_raw x) = mfderivReal 5 F x (X.toFun x)
        rw [hX_out x hxK, mfderivReal_congr_of_eventuallyEq hev]
      rw [hlie, isCriticalPt_congr_of_eventuallyEq hev]; exact hX_pos x
  · intro i θ
    obtain ⟨γ, hγ0, hγcurv, hγcont, hγin, hγlim⟩ := hXi_circ i θ
    refine ⟨γ, hγ0, ⟨hγcurv.1, fun t ht e he hmem => ?_⟩, hγcont, hγin, hγlim⟩
    have hγW : γ t ∈ W i := by
      rcases hγin t ht.le with ⟨y, hy, hyEq⟩
      rw [← hyEq]
      exact hW_R i ⟨y, Metric.closedBall_subset_closedBall (by linarith [(hparams i).1]) hy, rfl⟩
    have hderiv := hγcurv.2 t ht e he hmem
    have hcv : chartVec e X_born.toFun (e (γ t)) = chartVec e (Xi i).toFun (e (γ t)) := by
      dsimp only [chartVec]
      rw [e.left_inv hmem]
      exact congrArg (mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (γ t)) (hX_W i (γ t) hγW)
    rwa [hcv]

end Poincare4DModern.Outer
