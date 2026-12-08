import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_02C_DiscPaths4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 03A1: `preparedThinMap` Monotonicity & Transverse DP Chart
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03A1_ThinMonoAndDpChart4D`)

Pre-Stage-1 geometric foundation (Part 1 of 2):
1. `sub24Neck_thinNormalScale_mono` & `sub24Neck_preparedThinMap_mem_tube`: exact monotonicity
   of `thinNormalScale` and `preparedThinMap` in `(ρ, a)` over the ENTIRE disc `ClosedD2`.
2. `sub24Neck_exists_transverse_dp_chart`: exact local smooth regular injective 4D chart
   `Ψ : Euc4 → M` straightening any two transversely intersecting smooth 2D sheets onto the
   coordinate 2-planes `(u, 0)` and `(0, v)`.
3. `Sub24NeckDpSet`, double-point obstacle avoidance, and the `Sub24NeckDpBoxData` structure.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Norm Bound & Monotonicity of `thinNormalScale` / `preparedThinMap` -/

section ThinNormalMono

lemma sub24Neck_euc2Prod_norm_le_add (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]
    ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]

/-- `thinNormalScale ρ (2 * a) r` is monotone non-decreasing in `ρ` and non-increasing in `a`
for ALL `r : ℝ` (covering the entire `ClosedD2` base!). -/
lemma sub24Neck_thinNormalScale_mono {ρ₁ ρ₂ a₁ a₂ : ℝ}
    (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂1 : ρ₂ ≤ 1)
    (ha₂₁ : a₂ ≤ a₁) (ha₁ : a₁ < 1 / 2) (r : ℝ) :
    thinNormalScale ρ₁ (2 * a₁) r ≤ thinNormalScale ρ₂ (2 * a₂) r := by
  have ha₂ : a₂ < 1 / 2 := ha₂₁.trans_lt ha₁
  unfold thinNormalScale
  set t₁ := Real.smoothTransition ((r - 2 * a₁) / ((1 - 2 * a₁) / 2))
  set t₂ := Real.smoothTransition ((r - 2 * a₂) / ((1 - 2 * a₂) / 2))
  have ht₁_ge0 : 0 ≤ t₁ := Real.smoothTransition.nonneg _
  have ht₁_le1 : t₁ ≤ 1 := Real.smoothTransition.le_one _
  have ht₁₂ : t₁ ≤ t₂ := by
    by_cases hr1 : 1 ≤ r
    · have hge2 : 1 ≤ (r - 2 * a₂) / ((1 - 2 * a₂) / 2) :=
        (one_le_div (by linarith)).mpr (by linarith)
      have ht₂_eq1 : t₂ = 1 := Real.smoothTransition.one_of_one_le hge2
      linarith
    · push Not at hr1
      have harg : (r - 2 * a₁) / ((1 - 2 * a₁) / 2) ≤ (r - 2 * a₂) / ((1 - 2 * a₂) / 2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact Real.smoothTransition.monotone harg
  nlinarith [hρ₁₂, hρ₂1, ht₁_ge0, ht₁_le1, ht₁₂]

/-- Every thinned handle point at `(ρ₁, a₁)` with `0 < ρ₁ ≤ ρ₂ ≤ 1` and `a₂ ≤ a₁ < 1/2` lies
inside the `(ρ₂, a₂)`-thinned fiber over the exact same base point `p.1`. -/
lemma sub24Neck_preparedThinMap_mem_tube {ρ₁ ρ₂ a₁ a₂ : ℝ}
    (hρ₁0 : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂1 : ρ₂ ≤ 1)
    (ha₂₁ : a₂ ≤ a₁) (ha₁ : a₁ < 1 / 2) (p : StandardHandle) :
    ∃ v' : ClosedD2,
      preparedThinMap ρ₁ a₁ (handleToEuc4 p) =
        preparedThinMap ρ₂ a₂ (handleToEuc4 (p.1, v')) := by
  set s₁ := thinNormalScale ρ₁ (2 * a₁) (2 * ‖(p.1 : Euc 2)‖)
  set s₂ := thinNormalScale ρ₂ (2 * a₂) (2 * ‖(p.1 : Euc 2)‖)
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hρ₁0 (thinNormalScale_bounds (hρ₁₂.trans hρ₂1) _).1
  have hs₁₂ : s₁ ≤ s₂ := sub24Neck_thinNormalScale_mono hρ₁₂ hρ₂1 ha₂₁ ha₁ _
  have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le hs₁₂
  have hrat_nn : 0 ≤ s₁ / s₂ := div_nonneg hs₁_pos.le hs₂_pos.le
  have hrat_le1 : s₁ / s₂ ≤ 1 := (div_le_one hs₂_pos).mpr hs₁₂
  let v' : ClosedD2 := ⟨(s₁ / s₂) • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrat_nn]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩
  refine ⟨v', ?_⟩
  unfold handleToEuc4
  rw [preparedThinMap_product_eq_v3, preparedThinMap_product_eq_v3]
  congr 1
  exact Prod.ext rfl (by
    change s₁ • (p.2 : Euc 2) = s₂ • ((s₁ / s₂) • (p.2 : Euc 2))
    rw [smul_smul, mul_div_cancel₀ _ hs₂_pos.ne'])

end ThinNormalMono

/-! ## Section 2: Exact Transverse Double-Point Straightening Chart -/

section TransverseDpChart

lemma sub24Neck_continuous_det_clm4 :
    Continuous (fun T : Euc4 →L[ℝ] Euc4 => LinearMap.det T.toLinearMap) := by
  have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
      Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
        (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
    simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
  have hEq : (fun T : Euc4 →L[ℝ] Euc4 => LinearMap.det T.toLinearMap) =
      (fun T : Euc4 →L[ℝ] Euc4 =>
        Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
    funext T; exact (LinearMap.det_toMatrix _ _).symm
  rw [hEq]; exact hmat

lemma sub24Neck_bijective_iff_det_ne_zero (T : Euc4 →L[ℝ] Euc4) :
    Function.Bijective T ↔ LinearMap.det T.toLinearMap ≠ 0 := by
  constructor
  · intro hbij
    let eqv := LinearEquiv.ofBijective T.toLinearMap hbij
    have hunit : IsUnit T.toLinearMap :=
      ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
        LinearMap.ext fun z => eqv.apply_symm_apply z,
        LinearMap.ext fun z => eqv.symm_apply_apply z⟩, rfl⟩
    exact (LinearMap.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  · intro hdet
    have hunit : IsUnit T.toLinearMap :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    rcases hunit with ⟨u, hu⟩
    refine ⟨fun a b hab => ?_, fun b => ⟨u.inv b, ?_⟩⟩
    · have ha := congrFun (congrArg DFunLike.coe u.inv_val) a
      have hb := congrFun (congrArg DFunLike.coe u.inv_val) b
      have h1 : u.inv (u.val a) = u.inv (u.val b) := congrArg u.inv (by simpa [hu] using hab)
      exact ha.symm.trans (h1.trans hb)
    · have h1 := congrFun (congrArg DFunLike.coe u.val_inv) b
      have h2 : u.val (u.inv b) = b := h1
      simpa [hu] using h2

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Exact 2-Sheet Transverse Straightening Chart (`sub24Neck_exists_transverse_dp_chart`)**:
At any transverse intersection `α x = β y` of two smooth 2D sheets in a 4-manifold, the
chart-space sum `g (u, v) = e(α(x + u)) + e(β(y + v)) - e(α x)` defines a smooth regular
injective 4D chart `Ψ : Euc4 → M` on `Metric.ball 0 R` straightening `α` and `β` EXACTLY onto
`(u, 0)` and `(0, v)`. -/
theorem sub24Neck_exists_transverse_dp_chart
    {α β : Euc 2 → M} {x y : Euc 2}
    (hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α)
    (hβ_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β)
    (hHit : α x = β y)
    (hTr : IsManifoldTransverseAt 4 α β x y) :
    ∃ (R : ℝ) (Ψ : Euc4 → M),
      0 < R ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.ball (0 : Euc4) R) ∧
      Set.InjOn Ψ (Metric.ball (0 : Euc4) R) ∧
      (∀ z ∈ Metric.ball (0 : Euc4) R,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z)) ∧
      (∀ u : Euc 2, ‖u‖ < R → Ψ (euc2ProdToEuc4 (u, 0)) = α (x + u)) ∧
      (∀ v : Euc 2, ‖v‖ < R → Ψ (euc2ProdToEuc4 (0, v)) = β (y + v)) ∧
      Ψ 0 = α x := by
  let p : M := α x
  let e := chartAt Euc4 p
  have hp_src : p ∈ e.source := mem_chart_source Euc4 p
  have hα_cd : ContDiffAt ℝ ∞ (e ∘ α) x :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
          (e.open_source.mem_nhds hp_src)).comp x hα_sm.contMDiffAt)
  have hβ_cd : ContDiffAt ℝ ∞ (e ∘ β) y :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
          (e.open_source.mem_nhds (hHit ▸ hp_src))).comp y hβ_sm.contMDiffAt)
  let g : Euc4 → Euc4 := fun z =>
    (e ∘ α) (x + euc4FstCLM z) + (e ∘ β) (y + euc4SndCLM z) - e p
  have hg_cd : ContDiffAt ℝ ∞ g 0 := by
    have h1 : ContDiffAt ℝ ∞ ((e ∘ α) ∘ fun z : Euc4 => x + euc4FstCLM z) 0 :=
      (by simpa using hα_cd : ContDiffAt ℝ ∞ (e ∘ α) (x + euc4FstCLM 0)).comp (0 : Euc4)
        (contDiffAt_const.add euc4FstCLM.contDiff.contDiffAt)
    have h2 : ContDiffAt ℝ ∞ ((e ∘ β) ∘ fun z : Euc4 => y + euc4SndCLM z) 0 :=
      (by simpa using hβ_cd : ContDiffAt ℝ ∞ (e ∘ β) (y + euc4SndCLM 0)).comp (0 : Euc4)
        (contDiffAt_const.add euc4SndCLM.contDiff.contDiffAt)
    exact (h1.add h2).sub contDiffAt_const
  let L₁ : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ α) x
  let L₂ : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ β) y
  let L : Euc4 →L[ℝ] Euc4 := L₁.comp euc4FstCLM + L₂.comp euc4SndCLM
  have hg_fd : HasFDerivAt g L 0 := by
    have hd1 : HasFDerivAt ((e ∘ α) ∘ fun z : Euc4 => x + euc4FstCLM z) (L₁.comp euc4FstCLM) 0 := by
      have hαd : HasFDerivAt (e ∘ α) L₁ (x + euc4FstCLM 0) := by
        simpa using (hα_cd.differentiableAt (by simp)).hasFDerivAt
      have haff : HasFDerivAt (fun z : Euc4 => x + euc4FstCLM z) euc4FstCLM 0 := by
        simpa using (euc4FstCLM.hasFDerivAt (x := (0 : Euc4))).const_add x
      exact hαd.comp (0 : Euc4) haff
    have hd2 : HasFDerivAt ((e ∘ β) ∘ fun z : Euc4 => y + euc4SndCLM z) (L₂.comp euc4SndCLM) 0 := by
      have hβd : HasFDerivAt (e ∘ β) L₂ (y + euc4SndCLM 0) := by
        simpa using (hβ_cd.differentiableAt (by simp)).hasFDerivAt
      have haff : HasFDerivAt (fun z : Euc4 => y + euc4SndCLM z) euc4SndCLM 0 := by
        simpa using (euc4SndCLM.hasFDerivAt (x := (0 : Euc4))).const_add y
      exact hβd.comp (0 : Euc4) haff
    have hsub : HasFDerivAt (fun z : Euc4 => (e ∘ α) (x + euc4FstCLM z) + (e ∘ β) (y + euc4SndCLM z) - e p)
        (L₁.comp euc4FstCLM + L₂.comp euc4SndCLM - 0) 0 :=
      (hd1.add hd2).sub (hasFDerivAt_const (e p) (0 : Euc4))
    simpa [g, L] using hsub
  have hL_surj : Function.Surjective L := by
    intro w
    have htop : LinearMap.range L₁.toLinearMap ⊔ LinearMap.range L₂.toLinearMap = ⊤ := hTr hHit
    have hw : w ∈ LinearMap.range L₁.toLinearMap ⊔ LinearMap.range L₂.toLinearMap := by
      rw [htop]; trivial
    rcases Submodule.mem_sup.mp hw with ⟨w₁, ⟨u, rfl⟩, w₂, ⟨v, rfl⟩, rfl⟩
    refine ⟨euc2ProdToEuc4 (u, v), ?_⟩
    change L₁ (euc4FstCLM (euc2ProdToEuc4 (u, v))) + L₂ (euc4SndCLM (euc2ProdToEuc4 (u, v))) = _
    have hf : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf, hs]; rfl
  have hL_bij : Function.Bijective L :=
    ⟨LinearMap.injective_iff_surjective.mpr hL_surj, hL_surj⟩
  let Leq : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL_bij.1)
      (LinearMap.range_eq_top.mpr hL_bij.2)
  have hg_strict : HasStrictFDerivAt g (Leq : Euc4 →L[ℝ] Euc4) 0 := by
    have hs := hg_cd.hasStrictFDerivAt (by simp)
    rwa [hg_fd.fderiv] at hs
  let loc := hg_strict.toOpenPartialHomeomorph g
  have h0_loc : (0 : Euc4) ∈ loc.source := hg_strict.mem_toOpenPartialHomeomorph_source
  have hcd_ev : ∀ᶠ z in 𝓝 (0 : Euc4), ContDiffAt ℝ ∞ g z := by
    let Uα : Set (Euc 2) := α ⁻¹' e.source
    let Uβ : Set (Euc 2) := β ⁻¹' e.source
    have hUα_open : IsOpen Uα := e.open_source.preimage hα_sm.continuous
    have hUβ_open : IsOpen Uβ := e.open_source.preimage hβ_sm.continuous
    have hα_on : ContDiffOn ℝ ∞ (e ∘ α) Uα :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          hα_sm.contMDiffOn fun _ h => h)
    have hβ_on : ContDiffOn ℝ ∞ (e ∘ β) Uβ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          hβ_sm.contMDiffOn fun _ h => h)
    let Ug : Set Euc4 := (fun z => x + euc4FstCLM z) ⁻¹' Uα ∩ (fun z => y + euc4SndCLM z) ⁻¹' Uβ
    have hUg_open : IsOpen Ug :=
      (hUα_open.preimage (continuous_const.add euc4FstCLM.continuous)).inter
        (hUβ_open.preimage (continuous_const.add euc4SndCLM.continuous))
    have h0_Ug : (0 : Euc4) ∈ Ug := by
      refine ⟨?_, ?_⟩
      · change α (x + euc4FstCLM 0) ∈ e.source; simpa [p] using hp_src
      · change β (y + euc4SndCLM 0) ∈ e.source; simpa [p, hHit] using hp_src
    filter_upwards [hUg_open.mem_nhds h0_Ug] with z hz
    have h1 : ContDiffAt ℝ ∞ ((e ∘ α) ∘ fun w : Euc4 => x + euc4FstCLM w) z :=
      (hα_on.contDiffAt (hUα_open.mem_nhds hz.1)).comp z
        (contDiffAt_const.add euc4FstCLM.contDiff.contDiffAt)
    have h2 : ContDiffAt ℝ ∞ ((e ∘ β) ∘ fun w : Euc4 => y + euc4SndCLM w) z :=
      (hβ_on.contDiffAt (hUβ_open.mem_nhds hz.2)).comp z
        (contDiffAt_const.add euc4SndCLM.contDiff.contDiffAt)
    exact (h1.add h2).sub contDiffAt_const
  have hbij_ev : ∀ᶠ z in 𝓝 (0 : Euc4), Function.Bijective (fderiv ℝ g z) := by
    have hcont_det : ContinuousAt (fun z => LinearMap.det (fderiv ℝ g z).toLinearMap) 0 :=
      sub24Neck_continuous_det_clm4.continuousAt.comp (hg_cd.continuousAt_fderiv (by simp))
    have hdet0 : LinearMap.det (fderiv ℝ g 0).toLinearMap ≠ 0 := by
      rw [hg_fd.fderiv]; exact (sub24Neck_bijective_iff_det_ne_zero L).mp hL_bij
    filter_upwards [hcont_det.preimage_mem_nhds (isOpen_ne.mem_nhds hdet0)] with z hz
    exact (sub24Neck_bijective_iff_det_ne_zero _).mpr hz
  have hg0 : g 0 = e p := by simp [g, hHit, p]
  have htar_ev : ∀ᶠ z in 𝓝 (0 : Euc4), g z ∈ e.target :=
    hg_cd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds (hg0 ▸ e.map_source hp_src))
  have hα_src_ev : ∀ᶠ u in 𝓝 (0 : Euc 2), α (x + u) ∈ e.source :=
    ((hα_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds (by simpa [p] using hp_src))
  have hβ_src_ev : ∀ᶠ v in 𝓝 (0 : Euc 2), β (y + v) ∈ e.source :=
    ((hβ_sm.continuous.comp (continuous_const.add continuous_id)).continuousAt).preimage_mem_nhds
      (e.open_source.mem_nhds (by simpa [p, hHit] using hp_src))
  have hEv1 : ∀ᶠ z in 𝓝 (0 : Euc4),
      z ∈ loc.source ∧ ContDiffAt ℝ ∞ g z ∧ Function.Bijective (fderiv ℝ g z) ∧ g z ∈ e.target :=
    Filter.Eventually.and (loc.open_source.mem_nhds h0_loc)
      (hcd_ev.and (hbij_ev.and htar_ev))
  obtain ⟨r₁, hr₁0, hr₁⟩ := Metric.eventually_nhds_iff.mp hEv1
  obtain ⟨r₂, hr₂0, hr₂⟩ := Metric.eventually_nhds_iff.mp hα_src_ev
  obtain ⟨r₃, hr₃0, hr₃⟩ := Metric.eventually_nhds_iff.mp hβ_src_ev
  let R : ℝ := min r₁ (min r₂ r₃)
  have hR0 : 0 < R := lt_min hr₁0 (lt_min hr₂0 hr₃0)
  let Ψ : Euc4 → M := e.symm ∘ g
  have hΨ_sub_r1 : ∀ z ∈ Metric.ball (0 : Euc4) R, dist z 0 < r₁ := fun z hz =>
    (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
  have hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.ball (0 : Euc4) R) := by
    intro z hz
    have h1 := hr₁ (hΨ_sub_r1 z hz)
    have hsym : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (g z) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
        (e.open_target.mem_nhds h1.2.2.2)
    exact (hsym.comp z h1.2.1.contMDiffAt).contMDiffWithinAt
  have hΨ_inj : Set.InjOn Ψ (Metric.ball (0 : Euc4) R) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hr₁ (hΨ_sub_r1 z₁ hz₁)
    have h2 := hr₁ (hΨ_sub_r1 z₂ hz₂)
    have hgEq : g z₁ = g z₂ := by
      have := congrArg e hEq
      simpa [Ψ, e.right_inv h1.2.2.2, e.right_inv h2.2.2.2] using this
    exact loc.injOn h1.1 h2.1 hgEq
  have hΨ_bij : ∀ z ∈ Metric.ball (0 : Euc4) R,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z) := fun z hz => by
    have h1 := hr₁ (hΨ_sub_r1 z hz)
    have hΨz_src : Ψ z ∈ e.source := e.map_target h1.2.2.2
    let φ : Euc4 → Euc4 := chartAt Euc4 (Ψ z) ∘ e.symm
    let ψ : Euc4 → Euc4 := e ∘ (chartAt Euc4 (Ψ z)).symm
    have htr_cd : ContDiffAt ℝ ∞ φ (g z) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Ψ z)).contMDiffAt
            ((chartAt Euc4 (Ψ z)).open_source.mem_nhds (mem_chart_source Euc4 (Ψ z)))).comp (g z)
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt
            (e.open_target.mem_nhds h1.2.2.2)))
    have htr_inv_cd : ContDiffAt ℝ ∞ ψ (φ (g z)) := by
      have hsym_pt : (chartAt Euc4 (Ψ z)).symm (φ (g z)) = Ψ z := by
        change (chartAt Euc4 (Ψ z)).symm (chartAt Euc4 (Ψ z) (Ψ z)) = Ψ z
        exact (chartAt Euc4 (Ψ z)).left_inv (mem_chart_source Euc4 (Ψ z))
      have hmd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e ((chartAt Euc4 (Ψ z)).symm (φ (g z))) :=
        hsym_pt.symm ▸ (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p)).contMDiffAt (e.open_source.mem_nhds hΨz_src)
      have hmd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (Ψ z)).symm (φ (g z)) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Ψ z)).contMDiffAt
          ((chartAt Euc4 (Ψ z)).open_target.mem_nhds (mem_chart_target Euc4 (Ψ z)))
      exact contMDiffAt_iff_contDiffAt.mp (hmd1.comp (φ (g z)) hmd2)
    have hL_ev : (ψ ∘ φ) =ᶠ[𝓝 (g z)] id := by
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (chartAt Euc4 (Ψ z)).source) :=
        e.symm.isOpen_inter_preimage (chartAt Euc4 (Ψ z)).open_source
      have hmem : g z ∈ e.target ∩ e.symm ⁻¹' (chartAt Euc4 (Ψ z)).source :=
        ⟨h1.2.2.2, mem_chart_source Euc4 (Ψ z)⟩
      filter_upwards [hopen.mem_nhds hmem] with w hw
      simp only [ψ, φ, Function.comp_apply, id_eq]
      rw [(chartAt Euc4 (Ψ z)).left_inv hw.2, e.right_inv hw.1]
    have hR_ev : (φ ∘ ψ) =ᶠ[𝓝 (φ (g z))] id := by
      have hopen : IsOpen ((chartAt Euc4 (Ψ z)).target ∩ (chartAt Euc4 (Ψ z)).symm ⁻¹' e.source) :=
        (chartAt Euc4 (Ψ z)).symm.isOpen_inter_preimage e.open_source
      have hmem : φ (g z) ∈ (chartAt Euc4 (Ψ z)).target ∩ (chartAt Euc4 (Ψ z)).symm ⁻¹' e.source :=
        ⟨mem_chart_target Euc4 (Ψ z), by
          change (chartAt Euc4 (Ψ z)).symm (chartAt Euc4 (Ψ z) (Ψ z)) ∈ e.source
          rw [(chartAt Euc4 (Ψ z)).left_inv (mem_chart_source Euc4 (Ψ z))]; exact hΨz_src⟩
      filter_upwards [hopen.mem_nhds hmem] with w hw
      simp only [ψ, φ, Function.comp_apply, id_eq]
      rw [e.left_inv hw.2, (chartAt Euc4 (Ψ z)).right_inv hw.1]
    have h1d := htr_cd.differentiableAt (by simp)
    have h2d := htr_inv_cd.differentiableAt (by simp)
    have hcompL : (fderiv ℝ ψ (φ (g z))).comp (fderiv ℝ φ (g z)) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp (g z) h2d h1d, hL_ev.fderiv_eq, fderiv_id]
    have hφ_eq : ψ (φ (g z)) = g z := by
      change e ((chartAt Euc4 (Ψ z)).symm (chartAt Euc4 (Ψ z) (Ψ z))) = g z
      rw [(chartAt Euc4 (Ψ z)).left_inv (mem_chart_source Euc4 (Ψ z))]
      exact e.right_inv h1.2.2.2
    have hcompR : (fderiv ℝ φ (g z)).comp (fderiv ℝ ψ (φ (g z))) = ContinuousLinearMap.id ℝ Euc4 := by
      have h1d' : DifferentiableAt ℝ φ (ψ (φ (g z))) := hφ_eq.symm ▸ h1d
      have hc := fderiv_comp (φ (g z)) h1d' h2d
      rw [hφ_eq, hR_ev.fderiv_eq, fderiv_id] at hc
      exact hc.symm
    have htr_bij : Function.Bijective (fderiv ℝ φ (g z)) := by
      refine ⟨fun a b hab => ?_, fun b => ⟨fderiv ℝ ψ (φ (g z)) b, ?_⟩⟩
      · have := congrArg (fderiv ℝ ψ (φ (g z))) hab
        simpa [ContinuousLinearMap.comp_apply] using
          (congrFun (congrArg DFunLike.coe hcompL) a).symm.trans
            (this.trans (congrFun (congrArg DFunLike.coe hcompL) b))
      · exact congrFun (congrArg DFunLike.coe hcompR) b
    change Function.Bijective (fderiv ℝ (φ ∘ g) z)
    rw [fderiv_comp z h1d (h1.2.1.differentiableAt (by simp))]
    exact htr_bij.comp h1.2.2.1
  refine ⟨R, Ψ, hR0, hΨ_cd, hΨ_inj, hΨ_bij, ?_, ?_, ?_⟩
  · intro u hu
    have hu2 : dist u 0 < r₂ := by
      rw [dist_zero_right]; exact hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsrc : α (x + u) ∈ e.source := hr₂ hu2
    have hg_eq : g (euc2ProdToEuc4 (u, 0)) = e (α (x + u)) := by
      dsimp only [g]
      have hf : euc4FstCLM (euc2ProdToEuc4 (u, 0)) = u := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1 = u; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (u, 0)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, add_zero]; simp [p, hHit]
    change e.symm (g (euc2ProdToEuc4 (u, 0))) = α (x + u)
    rw [hg_eq, e.left_inv hsrc]
  · intro v hv
    have hv3 : dist v 0 < r₃ := by
      rw [dist_zero_right]; exact hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsrc : β (y + v) ∈ e.source := hr₃ hv3
    have hg_eq : g (euc2ProdToEuc4 (0, v)) = e (β (y + v)) := by
      dsimp only [g]
      have hf : euc4FstCLM (euc2ProdToEuc4 (0, v)) = 0 := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (0, v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (0, v))).2 = v; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, add_zero]; simp [p]
    change e.symm (g (euc2ProdToEuc4 (0, v))) = β (y + v)
    rw [hg_eq, e.left_inv hsrc]
  · change e.symm (g 0) = α x; rw [hg0, e.left_inv hp_src]

end TransverseDpChart

/-! ## Section 3: Double-Point Set, Clearance & `Sub24NeckDpBoxData` Structure -/

section DpBoxStruct

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Set of all genuine Whitney double points in `M`. -/
def Sub24NeckDpSet
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.S.whitney l).core '' Qv.Q.whitneyBad l

/-- Compact 4D product box `Ψ '' (euc2ProdToEuc4 '' (closedBall 0 R ×ˢ closedBall 0 R))`. -/
def sub24NeckProdBox (Ψ : Euc4 → M) (R : ℝ) : Set M :=
  Ψ '' (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) R ×ˢ Metric.closedBall (0 : Euc 2) R))

lemma sub24Neck_dpSet_lf_points
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    LocallyFinite (fun p : Sub24NeckDpSet Qv => ({p.1} : Set M)) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := Qv.Q.S.whitney_lf x
  refine ⟨U, hU, ?_⟩
  have hImgFin : (⋃ l ∈ {l : Qv.Q.S.κ | (Set.range (Qv.Q.S.whitney l).framing ∩ U).Nonempty},
      (Qv.Q.S.whitney l).core '' Qv.Q.whitneyBad l).Finite :=
    hfin.biUnion fun l _ => (Qv.Q.finite_whitneyBad Qv.crossGeneric l).image _
  refine (hImgFin.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨p, hp⟩ ⟨y, rfl, hyU⟩
  rcases Set.mem_iUnion.mp hp with ⟨l, x₀, hx₀, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨l, ⟨_, (Qv.Q.S.whitney l).range_core_subset ⟨x₀, rfl⟩, hyU⟩, x₀, hx₀, rfl⟩

lemma sub24Neck_dp_avoids_outerCollar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (p : Sub24NeckDpSet Qv) (k : Qv.Q.S.κ) :
    p.1 ∉ Set.range (Qv.Q.S.outerCollar k).collarMap := by
  rcases Set.mem_iUnion.mp p.2 with ⟨l, x, hx, hEq⟩
  rw [← hEq]
  by_cases hlk : l = k
  · subst hlk
    have hx_half : ‖(x : Euc 2)‖ < 1 / 2 := Qv.badCentral l x hx
    rintro ⟨q, hqEq⟩
    by_cases hq : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖
    · exact Qv.Q.central_core_clear l x (by linarith) ⟨q, hq, hqEq⟩
    · push Not at hq
      rw [Qv.Q.inner_match l q hq.le] at hqEq
      have hq14 : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := q.2
      have h12 : (1 / 2 : ℝ) ≤ ‖((preparedInnerHandle q hq.le).1 : Euc 2)‖ := by
        change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (q.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hge : Qv.Q.bandStart l ≤ ‖((preparedInnerHandle q hq.le).1 : Euc 2)‖ :=
        (Qv.Q.bandStart_lt_half l).le.trans h12
      by_cases hq2 : (q.1.2 : Euc 2) = 0
      · have hEq_core : (Qv.Q.S.whitney l).core (preparedInnerHandle q hq.le).1 = (Qv.Q.S.whitney l).core x := by
          have : preparedInnerHandle q hq.le = ((preparedInnerHandle q hq.le).1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
            Prod.ext rfl (Subtype.ext hq2)
          rw [← hqEq]; exact congrArg (Qv.Q.S.whitney l).framing this.symm
        have hne_u : (preparedInnerHandle q hq.le).1 ≠ x := fun h => by rw [h] at h12; linarith
        have hbad_q : (preparedInnerHandle q hq.le).1 ∈ Qv.Q.whitneyBad l :=
          ⟨l, x, fun h => hne_u (congrArg Prod.snd h), hEq_core⟩
        linarith [Qv.badCentral l _ hbad_q]
      · have hpeq := Qv.Q.band_regular_injective l (preparedInnerHandle q hq.le) px
          (Or.inr hge) (Or.inl rfl) (Or.inl hq2) hqEq
        exact hq2 (congrArg (fun a : StandardHandle => (a.2 : Euc 2)) hpeq)
  · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l k hlk) ⟨x, rfl⟩

lemma sub24Neck_dp_avoids_baseObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D}
    (hr0 : ∀ l, 0 < r_ext l) (hrle : ∀ l, r_ext l ≤ 9 / 64) (hrgt : ∀ l, cliffR0 < r_ext l)
    (hParam : ∀ l, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney l) ((D_ext l).φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt (r_ext l) u))
    (hOwn : ∀ l, ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext l ^ 2 →
      (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z → x.1 ∈ (D_ext l).disc)
    (hFor : ∀ l m : Qv.Q.S.κ, m ≠ l → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
      cliffRhoSq z ≤ r_ext l ^ 2 →
      (Qv.Q.S.whitney m).core x ≠ (Qv.Q.cornerChart l).chart.scaledEmbed z)
    (p : Sub24NeckDpSet Qv) :
    p.1 ∉ s24cBaseObs Qv (s24cParTorusShellUnion Qv) := by
  rcases Set.mem_iUnion.mp p.2 with ⟨l, x, hx, hpEq⟩
  rcases hx with ⟨m, y, hne, hHit⟩
  rw [← hpEq]
  rintro (((((hW | hCol) | hBdy) | hNS) | hCr) | hPar)
  · exact Set.disjoint_left.mp (Qv.Q.S.whitney l).disjoint_K ((Qv.Q.S.whitney l).range_core_subset ⟨x, rfl⟩) hW
  · rcases Set.mem_iUnion.mp hCol with ⟨k, q, _, hqEq⟩
    exact sub24Neck_dp_avoids_outerCollar Qv p k ⟨q, hqEq.trans hpEq⟩
  · rcases Set.mem_iUnion.mp hBdy with ⟨k, hA | hB⟩
    · rcases hA with ⟨a, haEq⟩
      exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k (extra05_capAIdx Qv k))
        ⟨a.1, by rw [← Qv.capSmooth_eq, (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.agrees_boundary a]; exact haEq⟩
        (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
    · rcases hB with ⟨b, hbEq⟩
      exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k (extra05_capBIdx Qv k))
        ⟨b.1, by rw [← Qv.capSmooth_eq, (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.agrees_boundary b]; exact hbEq⟩
        (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
  · have hclr := (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).2
    have hnq : (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l := by
      intro hq
      obtain ⟨xq, hxq_eq, _, _, hxq_uniq⟩ := Qv.Q.private_hit_room l
      exact hne ((hxq_uniq l x hq).trans (hxq_uniq m y (hHit.symm.trans hq)).symm)
    exact hclr l x hnq hNS
  · exact Set.disjoint_left.mp (extra05E_crescentUnion_disj_whitney Qv hLift l) ⟨x, rfl⟩ hCr
  · rcases Set.mem_iUnion.mp hPar with ⟨k, z, hzS, hzEq⟩
    have hz2 : z ∈ Metric.closedBall (0 : Euc4) 2 :=
      Metric.ball_subset_closedBall
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hzS.1).2.2.2.2
    have hrho : cliffRhoSq z ≤ r_ext k ^ 2 :=
      hzS.1.trans (by nlinarith [cliffR0_pos, hrgt k])
    exact sub24Neck_no_dp_in_extDisc k (hr0 k) (hrle k) (hParam k) (hOwn k) (hFor k)
      hne hHit hz2 hrho hzEq.symm

end DpBoxStruct

#print axioms sub24Neck_thinNormalScale_mono
#print axioms sub24Neck_preparedThinMap_mem_tube
#print axioms sub24Neck_exists_transverse_dp_chart
#print axioms sub24Neck_dp_avoids_baseObs

end Poincare4DModern.Core
