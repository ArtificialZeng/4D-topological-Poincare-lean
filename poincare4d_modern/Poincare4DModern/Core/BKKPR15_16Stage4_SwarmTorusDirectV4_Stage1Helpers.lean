import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusDirectV4_StripAndCollar

/-!
# Frontier #3 Direct V4 — Stage-1 Assembly Geometric Helpers
(`BKKPR15_16Stage4_SwarmTorusDirectV4_Stage1Helpers`)

Clean, modular, self-contained 4D differential-topology helpers for unconditional Stage-1
ambient neck insertion on ANY `Qv : P1APreparedStage3Output_v4 η P` + `hLift : SwarmCliffordModelLiftEq Qv`:

1. **`directV4_invFunOn_smooth`**: smooth manifold inverse `E_inv : M → Euc4` for any regular
   injective `C^∞` map `E : Ω → M` on open `Ω ⊆ Euc4`.
2. **`directV4_tubeNeck4D_ext_inj_and_bij`**: extends `tubeNeck4D_injOn` and
   `tubeNeck4D_bijective_fderiv` to the open extended annulus
   `{z | 15/32 < ‖fst z‖ ∧ ‖fst z‖ < 33/32 ∧ ‖snd z‖ < 1}` using the exact flat inner/outer collars.
3. **`directV4_exists_strip_chart`**: constructs the regular injective 4D guide-arc chart
   `E (y, s) = (whitney l).extMap (Φ s, y)` and its smooth inverse `E_inv` over any compact
   core-injective strip envelope `K_strip ⊆ ball (0 : Euc 2) 1`.
4. **`directV4_kept_handle_inj_and_regular`**: generalizes `swarm_directV4_clean_handle_inj_and_regular`
   to ANY closed domain `K_dom ⊆ ClosedD2` on which `(whitney k).core` is injective.
5. **`directV4_normal_thin_subset_avoids_closed`**: compactness band/normal thinning on any closed
   `K_dom ⊆ ClosedD2` avoiding any closed ambient obstacle `Z : Set M`.
6. **`DirectV4SingleTubeData` & `directV4_exists_single_tube_in_strip` & `directV4_scale_and_glue_tube`**:
   builds a matched tube neck inside a single 4D strip chart avoiding a closed obstacle `Z_tube`,
   extracts a uniform positive core-clearance radius `r_min > 0` independent of downstream thinning
   `ρ_k`, verifies `stage4PieceRadius_A3` chain proximity to the guide arc, and for ANY
   `ρ_k ∈ (0, ρ_i / 2]` scales and glues onto `swarmLiftParTorus Qv hLift l (!sgnV1) α ρ_par` via
   `directV4_glue_tube_onto_parTorus`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ManifoldInversion

private lemma directV4_h_bijective_fderiv_eventually
    {f : Euc4 → Euc4} {z₀ : Euc4}
    (hf : ContDiffAt ℝ ∞ f z₀)
    (hbij : Function.Bijective (fderiv ℝ f z₀)) :
    {z : Euc4 | Function.Bijective (fderiv ℝ f z)} ∈ 𝓝 z₀ := by
  let L : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ f z₀)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let Lc : Euc4 →L[ℝ] Euc4 := L.toContinuousLinearMap
  let Lsc : Euc4 →L[ℝ] Euc4 := L.symm.toContinuousLinearMap
  let ε : ℝ := (‖Lsc‖ + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by linarith [norm_nonneg Lsc])
  have hpre := (hf.continuousAt_fderiv (by simp)).preimage_mem_nhds
    (Metric.ball_mem_nhds (fderiv ℝ f z₀) hε)
  refine Filter.mem_of_superset hpre fun z hz => ?_
  have hdist : ‖Lc - fderiv ℝ f z‖ < ε := by
    change fderiv ℝ f z ∈ Metric.ball (fderiv ℝ f z₀) ε at hz
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz
    exact hz
  have hinj : Function.Injective (fderiv ℝ f z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hlv : Lsc ((Lc - fderiv ℝ f z) v) = v := by
      change L.symm (L v - fderiv ℝ f z v) = v
      rw [hv, sub_zero, L.symm_apply_apply]
    have hle1 : ‖v‖ ≤ ‖Lsc‖ * ‖(Lc - fderiv ℝ f z) v‖ := by
      conv_lhs => rw [← hlv]
      exact ContinuousLinearMap.le_opNorm Lsc _
    have hle2 : ‖(Lc - fderiv ℝ f z) v‖ ≤ ‖Lc - fderiv ℝ f z‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hden : 0 < ‖Lsc‖ + 1 := by linarith [norm_nonneg Lsc]
    have hprod : ‖Lsc‖ * ‖Lc - fderiv ℝ f z‖ < 1 := by
      have h1 : ‖Lsc‖ * ε < 1 := by dsimp only [ε]; rw [mul_inv_lt_iff₀ hden]; linarith
      exact (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)).trans_lt h1
    nlinarith [norm_nonneg Lsc]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma directV4_h_chart_trans_bij
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {e₀ e₁ : OpenPartialHomeomorph M Euc4}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {y : M} (hy₀ : y ∈ e₀.source) (hy₁ : y ∈ e₁.source) :
    ContDiffAt ℝ ∞ (e₁ ∘ e₀.symm) (e₀ y) ∧
    Function.Bijective (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ y)) := by
  have htr : ContDiffAt ℝ ∞ (e₁ ∘ e₀.symm) (e₀ y) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
        (e₁.open_source.mem_nhds (by rwa [e₀.left_inv hy₀]))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
          (e₀.open_target.mem_nhds (e₀.map_source hy₀))))
  have hinv : ContDiffAt ℝ ∞ (e₀ ∘ e₁.symm) (e₁ y) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₀).contMDiffAt
        (e₀.open_source.mem_nhds (by rwa [e₁.left_inv hy₁]))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
          (e₁.open_target.mem_nhds (e₁.map_source hy₁))))
  have hev : (e₀ ∘ e₁.symm) ∘ (e₁ ∘ e₀.symm) =ᶠ[𝓝 (e₀ y)] id := by
    have h1 : e₀.symm ⁻¹' e₁.source ∈ 𝓝 (e₀ y) :=
      (e₀.continuousOn_symm.continuousAt (e₀.open_target.mem_nhds (e₀.map_source hy₀))).preimage_mem_nhds
        (e₁.open_source.mem_nhds (by rwa [e₀.left_inv hy₀]))
    filter_upwards [h1, e₀.open_target.mem_nhds (e₀.map_source hy₀)] with w hw1 hw2
    simp only [Function.comp_apply, id_eq, e₁.left_inv hw1, e₀.right_inv hw2]
  have hval : (e₁ ∘ e₀.symm) (e₀ y) = e₁ y := by simp only [Function.comp_apply, e₀.left_inv hy₀]
  have hcomp : (fderiv ℝ (e₀ ∘ e₁.symm) (e₁ y)).comp (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ y)) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← hval, ← fderiv_comp _ (by rw [hval]; exact hinv.differentiableAt (by simp))
      (htr.differentiableAt (by simp)), hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (e₁ ∘ e₀.symm) (e₀ y)) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hv]
  exact ⟨htr, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Smooth Inverse of an Injective Regular `C^∞` Map `Ω → M`**:
Given open `Ω ⊆ Euc4` and `E : Euc4 → M` that is `C^∞`, everywhere regular, and injective on `Ω`,
produces `E_inv : M → Euc4` that is `C^∞` on the open image `E '' Ω` and is a two-sided inverse
between `Ω` and `E '' Ω`. -/
theorem directV4_invFunOn_smooth
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E : Euc4 → M} {Ω : Set Euc4}
    (hΩ_open : IsOpen Ω)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E Ω)
    (hE_bij : ∀ z ∈ Ω, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hE_inj : Set.InjOn E Ω) :
    let E_inv : M → Euc4 := Function.invFunOn E Ω
    IsOpen (E '' Ω) ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (E '' Ω) ∧
    (∀ z ∈ Ω, E_inv (E z) = z) ∧
    (∀ y ∈ E '' Ω, E (E_inv y) = y) := by
  classical
  intro E_inv
  have hV_open : IsOpen (E '' Ω) :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hΩ_open hE_cd hE_bij hΩ_open subset_rfl
  have hleft : ∀ z ∈ Ω, E_inv (E z) = z := fun z hz =>
    hE_inj (Function.invFunOn_mem (⟨z, hz, rfl⟩ : E z ∈ E '' Ω)) hz
      (Function.invFunOn_eq (⟨z, hz, rfl⟩ : E z ∈ E '' Ω))
  have hright : ∀ y ∈ E '' Ω, E (E_inv y) = y := fun y hy => Function.invFunOn_eq hy
  have hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (E '' Ω) := by
    intro y hy
    rcases hy with ⟨z, hz, rfl⟩
    let e := chartAt Euc4 (E z)
    have hcomp_cd : ContDiffAt ℝ ∞ (e ∘ E) z :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E z))
          (mem_chart_source Euc4 (E z))).comp z (hE_cd.contMDiffAt (hΩ_open.mem_nhds hz)))
    let L : Euc4 ≃L[ℝ] Euc4 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E) z)
        (LinearMap.ker_eq_bot.mpr (hE_bij z hz).1) (LinearMap.range_eq_top.mpr (hE_bij z hz).2)
    have hfd : HasFDerivAt (e ∘ E) (L : Euc4 →L[ℝ] Euc4) z :=
      (hcomp_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_cd.toOpenPartialHomeomorph (e ∘ E) hfd (by simp)
    have hz_ph : z ∈ ph.source := hcomp_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hph_coe : ∀ w, ph w = e (E w) := fun w =>
      congrFun (hcomp_cd.toOpenPartialHomeomorph_coe hfd (by simp)) w
    have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (E z)) := by
      have h := hcomp_cd.to_localInverse (f := e ∘ E) (f' := L) hfd (by simp)
      exact h
    let U_z : Set Euc4 := Ω ∩ ph.source ∩ E ⁻¹' e.source
    have hUz_open : IsOpen U_z := by
      have h1 : IsOpen (Ω ∩ E ⁻¹' e.source) :=
        hE_cd.continuousOn.isOpen_inter_preimage hΩ_open e.open_source
      have hEq : U_z = (Ω ∩ E ⁻¹' e.source) ∩ ph.source := by
        ext w; simp only [U_z, mem_inter_iff]; tauto
      rw [hEq]; exact h1.inter ph.open_source
    have hz_Uz : z ∈ U_z := ⟨⟨hz, hz_ph⟩, mem_chart_source Euc4 (E z)⟩
    have hEUz_open : IsOpen (E '' U_z) :=
      isOpen_image_of_contMDiffOn_bijective_fderiv hΩ_open hE_cd hE_bij hUz_open
        (inter_subset_left.trans inter_subset_left)
    have hev : E_inv =ᶠ[𝓝 (E z)] (ph.symm ∘ e) := by
      filter_upwards [hEUz_open.mem_nhds ⟨z, hz_Uz, rfl⟩] with y' hy'
      rcases hy' with ⟨w, ⟨⟨hwΩ, hwph⟩, _⟩, rfl⟩
      rw [hleft w hwΩ]
      change w = ph.symm (e (E w))
      rw [← hph_coe w, ph.left_inv hwph]
    have hloc_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ph.symm ∘ e) (E z) :=
      hph_symm_cd.contMDiffAt.comp (E z)
        (contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E z))
          (mem_chart_source Euc4 (E z)))
    exact (hloc_cd.congr_of_eventuallyEq hev).contMDiffWithinAt
  exact ⟨hV_open, hinv_cd, hleft, hright⟩

end ManifoldInversion

/-! ## Section 2: Extended Open-Annulus Injectivity & Regularity of `tubeNeck4D` -/

section TubeNeckExtended

private def directV4InnerFlip2D (u : Euc 2) : Euc 2 :=
  ((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u

private lemma directV4InnerFlip2D_norm {u : Euc 2} (h0 : 0 < ‖u‖) (hhi : ‖u‖ < 3 / 2) :
    ‖directV4InnerFlip2D u‖ = 3 / 2 - ‖u‖ := by
  dsimp only [directV4InnerFlip2D]
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr h0.le))]
  field_simp [h0.ne']

private lemma directV4InnerFlip2D_invol {u : Euc 2} (h0 : 0 < ‖u‖) (hhi : ‖u‖ < 3 / 2) :
    directV4InnerFlip2D (directV4InnerFlip2D u) = u := by
  have hn := directV4InnerFlip2D_norm h0 hhi
  have hnp : 0 < 3 / 2 - ‖u‖ := by linarith
  dsimp only [directV4InnerFlip2D]
  rw [show ‖((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u‖ = 3 / 2 - ‖u‖ from hn, smul_smul]
  have hc : (3 / 2 - (3 / 2 - ‖u‖)) * (3 / 2 - ‖u‖)⁻¹ * ((3 / 2 - ‖u‖) * ‖u‖⁻¹) = 1 := by
    rw [show (3 / 2 : ℝ) - (3 / 2 - ‖u‖) = ‖u‖ by ring]
    field_simp [h0.ne', hnp.ne']
    exact div_self (by linarith)
  rw [hc, one_smul]

private lemma directV4InnerFlip2D_contDiffAt {u : Euc 2} (h0 : 0 < ‖u‖) :
    ContDiffAt ℝ ∞ directV4InnerFlip2D u := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp h0.ne'
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖) u := contDiffAt_norm ℝ hne
  exact ((contDiffAt_const.sub hnorm).mul (hnorm.inv h0.ne')).smul contDiffAt_id

private lemma directV4InnerFlip2D_bij_fderiv {u : Euc 2} (h0 : 0 < ‖u‖) (hhi : ‖u‖ < 3 / 2) :
    Function.Bijective (fderiv ℝ directV4InnerFlip2D u) := by
  have hn := directV4InnerFlip2D_norm h0 hhi
  have hev : (directV4InnerFlip2D ∘ directV4InnerFlip2D) =ᶠ[𝓝 u] id := by
    have hopen : IsOpen {x : Euc 2 | 0 < ‖x‖ ∧ ‖x‖ < 3 / 2} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    filter_upwards [hopen.mem_nhds ⟨h0, hhi⟩] with x hx
    exact directV4InnerFlip2D_invol hx.1 hx.2
  have hd1 := (directV4InnerFlip2D_contDiffAt h0).differentiableAt (by simp)
  have hd2 := (directV4InnerFlip2D_contDiffAt (by rw [hn]; linarith)).differentiableAt (by simp)
  have hcomp : (fderiv ℝ directV4InnerFlip2D (directV4InnerFlip2D u)).comp
      (fderiv ℝ directV4InnerFlip2D u) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← fderiv_comp u hd2 hd1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ directV4InnerFlip2D u) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- On the compact annulus `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`, `‖fst (tubeNeck4D 1 1 wScale z)‖ ≤ 1`. -/
lemma directV4_tubeNeck4D_fst_norm_le_one {wScale ρ : ℝ}
    (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    (hρ : (1 / tubeHeight) * wScale = ρ)
    {z : Euc4} (hr1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hr2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ‖(euc4ToEuc2Prod (tubeNeck4D 1 1 wScale z)).1‖ ≤ 1 := by
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  have hz_eq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  by_cases hhi : 7 / 8 ≤ ‖u‖
  · rw [hz_eq, tubeNeck4D_outer_collar hρ hhi, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hr2
  · by_cases hlo : ‖u‖ ≤ 5 / 8
    · rw [hz_eq, tubeNeck4D_inner_collar hρ (by linarith) hlo, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hn := directV4InnerFlip2D_norm (u := u) (by linarith) (by linarith)
      change ‖directV4InnerFlip2D u‖ ≤ 1; rw [hn]; linarith
    · push Not at hhi hlo
      have ht1 : 1 / 4 ≤ 2 * (1 - ‖u‖) := by linarith
      have ht2 : 2 * (1 - ‖u‖) ≤ 3 / 4 := by linarith
      have hR0 := tubeR0_le_neg_quarter ht1 ht2
      have hrad_pos := tubeNeck4D_rad_pos zero_lt_one hw0 hw hr1 hr2 hv
      have hu_pos : 0 < ‖u‖ := by linarith
      have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
      have hsin : |Real.sin (tubeAngle (2 * (1 - ‖u‖)))| ≤ 1 := Real.abs_sin_le_one _
      have hw8 : wScale ≤ 1 / 8 := hw.trans tubeMaxWidth_le
      have hterm : wScale * v 0 * Real.sin (tubeAngle (2 * (1 - ‖u‖))) ≤ 1 / 8 := by
        have habs : |wScale * v 0 * Real.sin (tubeAngle (2 * (1 - ‖u‖)))| ≤ 1 / 8 := by
          rw [abs_mul, abs_mul, abs_of_pos hw0]
          exact (mul_le_of_le_one_right (by positivity) hsin).trans (by nlinarith)
        exact (abs_le.mp habs).2
      dsimp only [tubeNeck4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hu_pos.le))]
      have hsimp : (1 + 1 / 2 * (tubeR0 (2 * (1 - ‖u‖)) +
            wScale * v 0 * Real.sin (tubeAngle (2 * (1 - ‖u‖))))) * ‖u‖⁻¹ * ‖u‖ =
          1 + 1 / 2 * (tubeR0 (2 * (1 - ‖u‖)) +
            wScale * v 0 * Real.sin (tubeAngle (2 * (1 - ‖u‖)))) := by
        field_simp [hu_pos.ne']
      rw [hsimp]; linarith

/-- **Extended Open-Annulus Smoothness, Regularity & Global Injectivity of `tubeNeck4D`**:
On `U_neck = {z | 15/32 < ‖fst z‖ ∧ ‖fst z‖ < 33/32 ∧ ‖snd z‖ < 1}` (for `0 < ρ ≤ 1/8`),
`tubeNeck4D 1 1 wScale` is `C^∞`, has bijective `fderiv` at every point, and is globally `InjOn`! -/
theorem directV4_tubeNeck4D_ext_inj_and_bij {wScale ρ : ℝ}
    (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    (hρ0 : 0 < ρ) (hρle : ρ ≤ 1 / 8)
    (hρ : (1 / tubeHeight) * wScale = ρ) :
    let U_neck : Set Euc4 :=
      {z : Euc4 | 15 / 32 < ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 33 / 32 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
    IsOpen U_neck ∧
    ContDiffOn ℝ ∞ (tubeNeck4D 1 1 wScale) U_neck ∧
    (∀ z ∈ U_neck, Function.Bijective (fderiv ℝ (tubeNeck4D 1 1 wScale) z)) ∧
    Set.InjOn (tubeNeck4D 1 1 wScale) U_neck := by
  intro U_neck
  have hopen : IsOpen U_neck := by
    have hEq : U_neck = {z : Euc4 | 15 / 32 < ‖euc4FstCLM z‖} ∩
        ({z : Euc4 | ‖euc4FstCLM z‖ < 33 / 32} ∩ {z : Euc4 | ‖euc4SndCLM z‖ < 1}) := by
      ext z; simp [U_neck, euc4FstCLM, euc4SndCLM]
    rw [hEq]
    exact (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hcd : ContDiffOn ℝ ∞ (tubeNeck4D 1 1 wScale) U_neck :=
    (tubeNeck4D_contDiffOn 1 1 wScale).mono fun z hz => norm_ne_zero_iff.mp (by linarith [hz.1])
  have hbij : ∀ z ∈ U_neck, Function.Bijective (fderiv ℝ (tubeNeck4D 1 1 wScale) z) := by
    intro z hz
    by_cases hmid : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1
    · exact tubeNeck4D_bijective_fderiv zero_lt_one zero_lt_one hw0 hw hmid.1 hmid.2 hz.2.2.le
    · by_cases hhi : 1 < ‖(euc4ToEuc2Prod z).1‖
      · let L : Euc4 →L[ℝ] Euc4 :=
          euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ • euc4SndCLM))
        let Linv : Euc4 →L[ℝ] Euc4 :=
          euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ⁻¹ • euc4SndCLM))
        have hev : tubeNeck4D 1 1 wScale =ᶠ[𝓝 z] L := by
          have ho : IsOpen {w : Euc4 | 7 / 8 < ‖euc4FstCLM w‖} :=
            isOpen_lt continuous_const euc4FstCLM.continuous.norm
          filter_upwards [ho.mem_nhds (show (7 / 8 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith)] with w hw'
          have h := tubeNeck4D_outer_collar (u := (euc4ToEuc2Prod w).1) (v := (euc4ToEuc2Prod w).2) hρ
            (show (7 / 8 : ℝ) ≤ ‖(euc4ToEuc2Prod w).1‖ by linarith [show (7 / 8 : ℝ) < ‖(euc4ToEuc2Prod w).1‖ from hw'])
          rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h
          exact h
        rw [hev.fderiv_eq, L.fderiv]
        exact ⟨Function.LeftInverse.injective (g := Linv) fun w => by
            change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ • (euc4ToEuc2Prod w).2))).1,
              ρ⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ • (euc4ToEuc2Prod w).2))).2) = w
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul,
              euc2ProdToEuc4_euc4ToEuc2Prod],
          Function.RightInverse.surjective (g := Linv) fun w => by
            change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ⁻¹ • (euc4ToEuc2Prod w).2))).1,
              ρ • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ⁻¹ • (euc4ToEuc2Prod w).2))).2) = w
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul,
              euc2ProdToEuc4_euc4ToEuc2Prod]⟩
      · have hlo : ‖(euc4ToEuc2Prod z).1‖ < 1 / 2 := by
          by_contra hge; exact hmid ⟨not_lt.mp hge, not_lt.mp hhi⟩
        have hzf0 : 0 < ‖euc4FstCLM z‖ := by change 0 < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1]
        have hzf_lo : ‖euc4FstCLM z‖ < 1 / 2 := hlo
        let G : Euc4 → Euc4 := fun w =>
          euc2ProdToEuc4 (directV4InnerFlip2D (euc4FstCLM w),
            WithLp.toLp 2 ![(1 : ℝ), 0] + ρ • tgReflX2D false (euc4SndCLM w))
        have hev : tubeNeck4D 1 1 wScale =ᶠ[𝓝 z] G := by
          have ho : IsOpen {w : Euc4 | 0 < ‖euc4FstCLM w‖ ∧ ‖euc4FstCLM w‖ < 5 / 8} :=
            (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
              (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
          filter_upwards [ho.mem_nhds ⟨hzf0, by linarith⟩] with w hw'
          have h := tubeNeck4D_inner_collar (u := (euc4ToEuc2Prod w).1) (v := (euc4ToEuc2Prod w).2) hρ
            hw'.1 hw'.2.le
          rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h
          exact h
        rw [hev.fderiv_eq]
        have hG1 : HasFDerivAt (fun w => directV4InnerFlip2D (euc4FstCLM w))
            ((fderiv ℝ directV4InnerFlip2D (euc4FstCLM z)).comp euc4FstCLM) z :=
          ((directV4InnerFlip2D_contDiffAt hzf0).differentiableAt (by simp)).hasFDerivAt.comp
            z euc4FstCLM.hasFDerivAt
        let L2 : Euc 2 →L[ℝ] Euc 2 := ρ • tgReflX2D false
        have hG2 : HasFDerivAt (fun w => WithLp.toLp 2 ![(1 : ℝ), 0] + L2 (euc4SndCLM w))
            (L2.comp euc4SndCLM) z :=
          (L2.comp euc4SndCLM).hasFDerivAt.const_add _
        have hG_fd : fderiv ℝ G z =
            euc2ProdToEuc4CLM.comp
              (((fderiv ℝ directV4InnerFlip2D (euc4FstCLM z)).comp euc4FstCLM).prod
                (L2.comp euc4SndCLM)) :=
          (euc2ProdToEuc4CLM.hasFDerivAt.comp z (hG1.prodMk hG2)).fderiv
        rw [hG_fd]
        have hf_bij := directV4InnerFlip2D_bij_fderiv hzf0 (by linarith)
        have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
              (((fderiv ℝ directV4InnerFlip2D (euc4FstCLM z)).comp euc4FstCLM).prod
                (L2.comp euc4SndCLM))) := fun v₁ v₂ hv => by
          have hp := congrArg euc4ToEuc2Prod hv
          change euc4ToEuc2Prod (euc2ProdToEuc4 (fderiv ℝ directV4InnerFlip2D (euc4FstCLM z) (euc4FstCLM v₁),
              L2 (euc4SndCLM v₁))) =
            euc4ToEuc2Prod (euc2ProdToEuc4 (fderiv ℝ directV4InnerFlip2D (euc4FstCLM z) (euc4FstCLM v₂),
              L2 (euc4SndCLM v₂))) at hp
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
          have h1 : euc4FstCLM v₁ = euc4FstCLM v₂ := hf_bij.1 hp.1
          have h2s : tgReflX2D false (euc4SndCLM v₁) = tgReflX2D false (euc4SndCLM v₂) :=
            smul_right_injective (Euc 2) hρ0.ne' hp.2
          have h2 : euc4SndCLM v₁ = euc4SndCLM v₂ := by
            have := congrArg (tgReflX2D false) h2s
            simpa [directV4_tgReflX2D_invol] using this
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod v₁, ← euc2ProdToEuc4_euc4ToEuc2Prod v₂]
          exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2)
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hinj : Set.InjOn (tubeNeck4D 1 1 wScale) U_neck := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hhi_info : ∀ z ∈ U_neck, 1 < ‖(euc4ToEuc2Prod z).1‖ →
        1 < ‖(euc4ToEuc2Prod (tubeNeck4D 1 1 wScale z)).1‖ ∧
        (euc4ToEuc2Prod (tubeNeck4D 1 1 wScale z)).2 0 < 1 / 4 := fun z hz hgt => by
      have hc := tubeNeck4D_outer_collar (u := (euc4ToEuc2Prod z).1) (v := (euc4ToEuc2Prod z).2)
        hρ (by linarith)
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hc
      rw [hc, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨hgt, ?_⟩
      have hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
        (Real.norm_eq_abs ((euc4ToEuc2Prod z).2 0) ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod z).2) (0 : Fin 2)).trans hz.2.2.le
      change ρ * (euc4ToEuc2Prod z).2 0 < 1 / 4
      nlinarith [(abs_le.mp hv0).2]
    have hlo_info : ∀ z ∈ U_neck, ‖(euc4ToEuc2Prod z).1‖ < 1 / 2 →
        1 < ‖(euc4ToEuc2Prod (tubeNeck4D 1 1 wScale z)).1‖ ∧
        3 / 4 < (euc4ToEuc2Prod (tubeNeck4D 1 1 wScale z)).2 0 := fun z hz hlt => by
      have hc := tubeNeck4D_inner_collar (u := (euc4ToEuc2Prod z).1) (v := (euc4ToEuc2Prod z).2)
        hρ (by linarith [hz.1]) (by linarith)
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hc
      rw [hc, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hn := directV4InnerFlip2D_norm (u := (euc4ToEuc2Prod z).1) (by linarith [hz.1]) (by linarith)
      refine ⟨by change 1 < ‖directV4InnerFlip2D _‖; rw [hn]; linarith, ?_⟩
      have hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
        (Real.norm_eq_abs ((euc4ToEuc2Prod z).2 0) ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod z).2) (0 : Fin 2)).trans hz.2.2.le
      have h0 : (WithLp.toLp 2 ![(1 : ℝ), 0] + ρ • tgReflX2D false (euc4ToEuc2Prod z).2) 0 =
          1 - ρ * (euc4ToEuc2Prod z).2 0 := by
        simp [tgReflX2D]; ring
      rw [h0]; nlinarith [(abs_le.mp hv0).2]
    by_cases h1hi : 1 < ‖(euc4ToEuc2Prod z₁).1‖
    · have i1 := hhi_info z₁ hz₁ h1hi
      by_cases h2hi : 1 < ‖(euc4ToEuc2Prod z₂).1‖
      · have c1 := tubeNeck4D_outer_collar (u := (euc4ToEuc2Prod z₁).1) (v := (euc4ToEuc2Prod z₁).2) hρ (by linarith)
        have c2 := tubeNeck4D_outer_collar (u := (euc4ToEuc2Prod z₂).1) (v := (euc4ToEuc2Prod z₂).2) hρ (by linarith)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at c1 c2
        rw [c1, c2] at hEq
        have hp := congrArg euc4ToEuc2Prod hEq
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
        exact congrArg euc2ProdToEuc4 (Prod.ext hp.1 (smul_right_injective (Euc 2) hρ0.ne' hp.2))
      · by_cases h2lo : ‖(euc4ToEuc2Prod z₂).1‖ < 1 / 2
        · have i2 := hlo_info z₂ hz₂ h2lo; rw [hEq] at i1; linarith [i1.2, i2.2]
        · have hm2 := directV4_tubeNeck4D_fst_norm_le_one hw0 hw hρ
            (not_lt.mp h2lo) (not_lt.mp h2hi) hz₂.2.2.le
          rw [hEq] at i1; linarith [i1.1]
    · by_cases h1lo : ‖(euc4ToEuc2Prod z₁).1‖ < 1 / 2
      · have i1 := hlo_info z₁ hz₁ h1lo
        by_cases h2hi : 1 < ‖(euc4ToEuc2Prod z₂).1‖
        · have i2 := hhi_info z₂ hz₂ h2hi; rw [hEq] at i1; linarith [i1.2, i2.2]
        · by_cases h2lo : ‖(euc4ToEuc2Prod z₂).1‖ < 1 / 2
          · have c1 := tubeNeck4D_inner_collar (u := (euc4ToEuc2Prod z₁).1) (v := (euc4ToEuc2Prod z₁).2)
              hρ (by linarith [hz₁.1]) (by linarith)
            have c2 := tubeNeck4D_inner_collar (u := (euc4ToEuc2Prod z₂).1) (v := (euc4ToEuc2Prod z₂).2)
              hρ (by linarith [hz₂.1]) (by linarith)
            rw [euc2ProdToEuc4_euc4ToEuc2Prod] at c1 c2
            rw [c1, c2] at hEq
            have hp := congrArg euc4ToEuc2Prod hEq
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp
            have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
              have h := congrArg directV4InnerFlip2D (show directV4InnerFlip2D (euc4ToEuc2Prod z₁).1 =
                directV4InnerFlip2D (euc4ToEuc2Prod z₂).1 from hp.1)
              rwa [directV4InnerFlip2D_invol (by linarith [hz₁.1]) (by linarith),
                directV4InnerFlip2D_invol (by linarith [hz₂.1]) (by linarith)] at h
            have hv1 : tgReflX2D false (euc4ToEuc2Prod z₁).2 = tgReflX2D false (euc4ToEuc2Prod z₂).2 :=
              smul_right_injective (Euc 2) hρ0.ne' (add_left_cancel hp.2)
            have hv : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
              have h := congrArg (tgReflX2D false) hv1
              simpa [directV4_tgReflX2D_invol] using h
            rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
            exact congrArg euc2ProdToEuc4 (Prod.ext hu hv)
          · have hm2 := directV4_tubeNeck4D_fst_norm_le_one hw0 hw hρ
              (not_lt.mp h2lo) (not_lt.mp h2hi) hz₂.2.2.le
            rw [hEq] at i1; linarith [i1.1]
      · have hm1 := directV4_tubeNeck4D_fst_norm_le_one hw0 hw hρ
          (not_lt.mp h1lo) (not_lt.mp h1hi) hz₁.2.2.le
        by_cases h2hi : 1 < ‖(euc4ToEuc2Prod z₂).1‖
        · have i2 := hhi_info z₂ hz₂ h2hi; rw [← hEq] at i2; linarith [i2.1]
        · by_cases h2lo : ‖(euc4ToEuc2Prod z₂).1‖ < 1 / 2
          · have i2 := hlo_info z₂ hz₂ h2lo; rw [← hEq] at i2; linarith [i2.1]
          · exact tubeNeck4D_injOn zero_lt_one zero_lt_one hw0 hw
              ⟨not_lt.mp h1lo, not_lt.mp h1hi, hz₁.2.2.le⟩
              ⟨not_lt.mp h2lo, not_lt.mp h2hi, hz₂.2.2.le⟩ hEq
  exact ⟨hopen, hcd, hbij, hinj⟩

end TubeNeckExtended

/-! ## Section 3: 4D Guide-Strip Chart & Smooth Inverse -/

section StripChart4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Builds a globally injective, everywhere regular, `C^∞` 4D guide-strip chart
`E (y, s) = (whitney l).extMap (Φ s, y)` AND its smooth two-sided inverse `E_inv` on `V = E '' Ω`
for ANY compact `K_strip ⊆ ball 0 1` on which `(whitney l).core` is injective. -/
theorem directV4_exists_strip_chart
    (Qv : P1APreparedStage3Output_v4 η P) (l : Qv.Q.S.κ)
    (Φ : Euc 2 ≃ₜ Euc 2) (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_inv : ContDiff ℝ ∞ Φ.symm)
    {ε : ℝ} (_hε : 0 < ε) {K_strip : Set (Euc 2)}
    (hK_cpt : IsCompact K_strip) (hK_sub : K_strip ⊆ Metric.ball (0 : Euc 2) 1)
    (hStrip_sub : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε → Φ s ∈ K_strip)
    (hK_inj : ∀ x y : ClosedD2, x.1 ∈ K_strip → y.1 ∈ K_strip →
      (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y → x = y) :
    let E : Euc4 → M := fun z =>
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z))
    ∃ (R_E : ℝ) (E_inv : M → Euc4),
      0 < R_E ∧ R_E ≤ 1 ∧
      let Ω : Set Euc4 :=
        {z | ‖euc4FstCLM z‖ < R_E ∧ (euc4SndCLM z) 0 ∈ Set.Ioo (-ε) (1 + ε) ∧ |(euc4SndCLM z) 1| < ε}
      IsOpen Ω ∧
      IsOpen (E '' Ω) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E ∧
      (∀ z ∈ Ω, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) ∧
      Set.InjOn E Ω ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (E '' Ω) ∧
      (∀ z ∈ Ω, E_inv (E z) = z) ∧
      (∀ y ∈ E '' Ω, E (E_inv y) = y) := by
  classical
  intro E
  let W := Qv.Q.S.whitney l
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  let A : Set StandardHandle := {p : StandardHandle | p.1.1 ∈ K_strip ∧ (p.2 : Euc 2) = 0}
  have hA_cpt : IsCompact A :=
    ((hK_cpt.isClosed.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact
  let Bad : Set (StandardHandle × StandardHandle) :=
    {pq | pq.1 ≠ pq.2 ∧ W.framing pq.1 = W.framing pq.2}
  have hBad_cl : IsClosed Bad := swarm_isClosed_offdiag_coincidences W.framing W.locally_injective
  have hAA_sub : A ×ˢ A ⊆ Badᶜ := by
    rintro ⟨p, q⟩ ⟨⟨hpK, hp0⟩, ⟨hqK, hq0⟩⟩ ⟨hne, hEq⟩
    have hp' : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
    have hq' : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hq0)
    rw [hp', hq'] at hEq
    exact hne (by rw [hp', hq', hK_inj p.1 q.1 hpK hqK hEq])
  obtain ⟨U_A, V_A, hUA, hVA, hAU, hAV, hUV⟩ :=
    generalized_tube_lemma hA_cpt hA_cpt hBad_cl.isOpen_compl hAA_sub
  obtain ⟨r_inj, hr_inj0, hr_inj_sub⟩ :=
    hA_cpt.exists_thickening_subset_open (hUA.inter hVA) (subset_inter hAU hAV)
  have hReg_pt (p : StandardHandle) :
      ∃ U : Set Euc4, IsOpen U ∧ handleToEuc4 p ∈ U ∧
        ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z) := by
    let e0 := chartAt Euc4 (W.extMap (handleToEuc4 p))
    have hcont : ContDiffAt ℝ ∞ (e0 ∘ W.extMap) (handleToEuc4 p) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ W.contMDiff_extMap.contMDiffAt)
    have hsrc : W.extMap ⁻¹' e0.source ∈ 𝓝 (handleToEuc4 p) :=
      W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e0.open_source.mem_nhds (mem_chart_source Euc4 _))
    have hbij_ev := directV4_h_bijective_fderiv_eventually hcont (Qv.Q.S.whitney_bij_fderiv l p)
    obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hsrc hbij_ev)
    refine ⟨U, hU_open, hpU, fun z hz => ?_⟩
    let e1 := chartAt Euc4 (W.extMap z)
    have hz_src : W.extMap z ∈ e0.source := (hU_sub hz).1
    obtain ⟨htr_cd, htr_bij⟩ := directV4_h_chart_trans_bij
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      hz_src (mem_chart_source Euc4 _)
    have hev_eq : (e1 ∘ W.extMap) =ᶠ[𝓝 z] (e1 ∘ e0.symm) ∘ (e0 ∘ W.extMap) := by
      filter_upwards [W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e0.open_source.mem_nhds hz_src)] with w hw
      simp only [Function.comp_apply, e0.left_inv hw]
    have hd0 : DifferentiableAt ℝ (e0 ∘ W.extMap) z :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (e0.open_source.mem_nhds hz_src)).comp _ W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    rw [hev_eq.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp)) hd0]
    exact htr_bij.comp (hU_sub hz).2
  choose U_reg hUreg_open hUreg_mem hUreg_bij using hReg_pt
  let U_all : Set Euc4 := ⋃ p : StandardHandle, U_reg p
  have hUall_open : IsOpen U_all := isOpen_iUnion hUreg_open
  have hcont_h2e : Continuous handleToEuc4 :=
    contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨r_reg, hr_reg0, hr_reg_sub⟩ :=
    (hA_cpt.image hcont_h2e).exists_thickening_subset_open hUall_open
      (by rintro _ ⟨p, -, rfl⟩; exact mem_iUnion.mpr ⟨p, hUreg_mem p⟩)
  let R_E : ℝ := min 1 (min (r_inj / 2) (r_reg / 2))
  have hRE_pos : 0 < R_E := lt_min zero_lt_one (lt_min (half_pos hr_inj0) (half_pos hr_reg0))
  have hRE_le1 : R_E ≤ 1 := min_le_left _ _
  let pre : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z)
  let preInv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4SndCLM z, Φ.symm (euc4FstCLM z))
  have hpre_cd : ContDiff ℝ ∞ pre :=
    euc2ProdToEuc4CLM.contDiff.comp ((hΦ_cd.comp euc4SndCLM.contDiff).prodMk euc4FstCLM.contDiff)
  have hpreInv_cd : ContDiff ℝ ∞ preInv :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4SndCLM.contDiff.prodMk (hΦ_inv.comp euc4FstCLM.contDiff))
  have hpre_left : Function.LeftInverse preInv pre := fun z => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1))).2,
      Φ.symm (euc4ToEuc2Prod (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1))).1) = z
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, Homeomorph.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hpre_bij (z : Euc4) : Function.Bijective (fderiv ℝ pre z) := by
    have hcomp : (fderiv ℝ preInv (pre z)).comp (fderiv ℝ pre z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hpreInv_cd.differentiable (by simp) _) (hpre_cd.differentiable (by simp) _),
        show preInv ∘ pre = id from funext hpre_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ pre z) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let Ω : Set Euc4 :=
    {z | ‖euc4FstCLM z‖ < R_E ∧ (euc4SndCLM z) 0 ∈ Set.Ioo (-ε) (1 + ε) ∧ |(euc4SndCLM z) 1| < ε}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_Ioo.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous)).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs
          continuous_const))
  have hE_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E := W.contMDiff_extMap.comp hpre_cd.contMDiff
  have hE_bij : ∀ z ∈ Ω, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
    intro z hz
    have hΦ_K : Φ (euc4SndCLM z) ∈ K_strip :=
      hStrip_sub _ ⟨hz.2.1.1.le, hz.2.1.2.le⟩ hz.2.2.le
    have hΦ_n : ‖Φ (euc4SndCLM z)‖ ≤ 1 := (mem_ball_zero_iff.mp (hK_sub hΦ_K)).le
    let p0 : StandardHandle :=
      (⟨Φ (euc4SndCLM z), mem_closedBall_zero_iff.mpr hΦ_n⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hdist : dist (pre z) (handleToEuc4 p0) < r_reg := by
      rw [dist_eq_norm]
      have hsub : pre z - handleToEuc4 p0 = euc2ProdToEuc4 (0, euc4FstCLM z) := by
        ext i; fin_cases i <;> simp [pre, handleToEuc4, p0, euc2ProdToEuc4]
      rw [hsub]
      have hnq : ‖euc2ProdToEuc4 (0, euc4FstCLM z)‖ = ‖euc4FstCLM z‖ := by
        have hsq : ‖euc2ProdToEuc4 (0, euc4FstCLM z)‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, euc4FstCLM z)), norm_nonneg (euc4FstCLM z)]
      rw [hnq]
      exact (hz.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans (half_lt_self hr_reg0)
    have hmem_all : pre z ∈ U_all :=
      hr_reg_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p0, ⟨p0, ⟨hΦ_K, rfl⟩, rfl⟩, hdist⟩)
    rcases mem_iUnion.mp hmem_all with ⟨q, hq⟩
    have hWe_diff : DifferentiableAt ℝ (chartAt Euc4 (W.extMap (pre z)) ∘ W.extMap) (pre z) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (W.extMap (pre z)) ∘ W.extMap) ∘ pre) z)
    rw [fderiv_comp z hWe_diff (hpre_cd.differentiable (by simp) z)]
    exact (hUreg_bij q (pre z) hq).comp (hpre_bij z)
  have hE_inj : Set.InjOn E Ω := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have mkH (z : Euc4) (hz : z ∈ Ω) :
        ∃ p : StandardHandle, pre z = handleToEuc4 p ∧ p ∈ U_A ∩ V_A := by
      have hΦ_K : Φ (euc4SndCLM z) ∈ K_strip :=
        hStrip_sub _ ⟨hz.2.1.1.le, hz.2.1.2.le⟩ hz.2.2.le
      have hΦ_n : ‖Φ (euc4SndCLM z)‖ ≤ 1 := (mem_ball_zero_iff.mp (hK_sub hΦ_K)).le
      have hy_n : ‖euc4FstCLM z‖ ≤ 1 := hz.1.le.trans hRE_le1
      let p : StandardHandle :=
        (⟨Φ (euc4SndCLM z), mem_closedBall_zero_iff.mpr hΦ_n⟩,
         ⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hy_n⟩)
      let p0 : StandardHandle :=
        (⟨Φ (euc4SndCLM z), mem_closedBall_zero_iff.mpr hΦ_n⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      refine ⟨p, rfl, hr_inj_sub (Metric.mem_thickening_iff.mpr ⟨p0, ⟨hΦ_K, rfl⟩, ?_⟩)⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_zero_right]
      exact (hz.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans (half_lt_self hr_inj0)
    obtain ⟨p₁, hp₁_eq, hp₁_mem⟩ := mkH z₁ hz₁
    obtain ⟨p₂, hp₂_eq, hp₂_mem⟩ := mkH z₂ hz₂
    have hfeq : W.framing p₁ = W.framing p₂ := by
      rw [← W.extMap_eq p₁, ← W.extMap_eq p₂, ← hp₁_eq, ← hp₂_eq]; exact hEq
    have hp_eq : p₁ = p₂ := by
      by_contra hne
      exact hUV (show (p₁, p₂) ∈ U_A ×ˢ V_A from ⟨hp₁_mem.1, hp₂_mem.2⟩) ⟨hne, hfeq⟩
    exact hpre_left.injective (by rw [hp₁_eq, hp₂_eq, hp_eq])
  obtain ⟨hV_open, hinv_cd, hleft, hright⟩ :=
    directV4_invFunOn_smooth hΩ_open hE_cd.contMDiffOn hE_bij hE_inj
  exact ⟨R_E, Function.invFunOn E Ω, hRE_pos, hRE_le1, hΩ_open, hV_open, hE_cd, hE_bij, hE_inj,
    hinv_cd, hleft, hright⟩

end StripChart4D

/-! ## Section 4: Kept-Domain Handle Injectivity & Subset Normal Thinning -/

section KeptHandleAndThinning

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Smoothness, bijective `fderiv`, and global injectivity of `W.extMap ∘ preparedThinMap ρ a`
on an open neighborhood `V` of `handleToEuc4 '' {p | p.1 ∈ K_dom}` for ANY closed `K_dom ⊆ ClosedD2`
on which `(Qv.Q.S.whitney k).core` is injective! -/
theorem directV4_kept_handle_inj_and_regular
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    {K_dom : Set ClosedD2} (hK_cl : IsClosed K_dom)
    (hK_inj : Set.InjOn (Qv.Q.S.whitney k).core K_dom)
    {a : ℝ} (ha_lo : Qv.Q.bandStart k < a) (ha_hi : a < 1 / 2) :
    ∃ ρ_inj : ℝ, 0 < ρ_inj ∧ ρ_inj ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_inj →
        let F := (Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a
        ∃ V : Set Euc4,
          IsOpen V ∧
          handleToEuc4 '' {p : StandardHandle | p.1 ∈ K_dom} ⊆ V ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V ∧
          (∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
          Set.InjOn F V := by
  classical
  let W := Qv.Q.S.whitney k
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  let Bad : Set (StandardHandle × StandardHandle) :=
    {pq | pq.1 ≠ pq.2 ∧ W.framing pq.1 = W.framing pq.2}
  have hBad_closed : IsClosed Bad := swarm_isClosed_offdiag_coincidences W.framing W.locally_injective
  let A : Set StandardHandle :=
    {p : StandardHandle | p.1 ∈ K_dom ∧ ((p.2 : Euc 2) = 0 ∨ Qv.Q.bandStart k ≤ ‖(p.1 : Euc 2)‖)}
  have hA_cpt : IsCompact A :=
    ((hK_cl.preimage continuous_fst).inter
      ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm))).isCompact
  have hAA_sub : A ×ˢ A ⊆ Badᶜ := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩ ⟨hne, hEq⟩
    by_cases hzero : (p.2 : Euc 2) = 0 ∧ (q.2 : Euc 2) = 0
    · have hp_eq : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hzero.1)
      have hq_eq : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hzero.2)
      rw [hp_eq, hq_eq] at hEq
      have h1 : p.1 = q.1 := hK_inj hp.1 hq.1 hEq
      exact hne (by rw [hp_eq, hq_eq, h1])
    · push Not at hzero
      have hnz : (p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0 :=
        if hp0 : (p.2 : Euc 2) = 0 then Or.inr (hzero hp0) else Or.inl hp0
      exact hne (Qv.Q.band_regular_injective k p q hp.2 hq.2 hnz hEq)
  obtain ⟨U_A, V_A, hUA, hVA, hAU, hAV, hUV⟩ :=
    generalized_tube_lemma hA_cpt hA_cpt hBad_closed.isOpen_compl hAA_sub
  obtain ⟨r_inj, hr_inj0, hr_inj_sub⟩ :=
    hA_cpt.exists_thickening_subset_open (hUA.inter hVA) (subset_inter hAU hAV)
  let ρ_inj : ℝ := min 1 (r_inj / 2)
  refine ⟨ρ_inj, lt_min zero_lt_one (half_pos hr_inj0), min_le_left _ _, fun ρ hρ0 hρ_le => ?_⟩
  have hρ1 : ρ ≤ 1 := hρ_le.trans (min_le_left _ _)
  let F : Euc4 → M := W.extMap ∘ preparedThinMap ρ a
  have ha_pos : 0 < a := (Qv.Q.bandStart_pos k).trans ha_lo
  have hT_cd : ContDiff ℝ ∞ (preparedThinMap ρ a) :=
    (contDiff_affDisc4DInv 0 2).comp
      ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))
  have hT_inj : Function.Injective (preparedThinMap ρ a) :=
    (Function.LeftInverse.injective (affDisc4D_rightInv 0 (by norm_num : (2 : ℝ) ≠ 0))).comp
      ((Function.LeftInverse.injective (thinNormalMap4D_leftInv hρ0 hρ1)).comp
        (Function.LeftInverse.injective (affDisc4D_leftInv 0 (by norm_num : (2 : ℝ) ≠ 0))))
  have hT_bij (z : Euc4) : Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) := by
    have hA' := (contDiff_affDisc4D 0 2).differentiable (by simp)
    have hB' := (contDiff_thinNormalMap4D (ρ := ρ) (r₀ := 2 * a) (by linarith) (by linarith)).differentiable (by simp)
    have hC' := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
    unfold preparedThinMap
    rw [fderiv_comp z (hC' _) ((hB'.comp hA') z), fderiv_comp z (hB' _) (hA' z)]
    exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
      ((thinNormalMap4D_bijective_fderiv hρ0 hρ1 (by linarith) (by linarith) _).comp
        (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))
  have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F := W.contMDiff_extMap.comp hT_cd.contMDiff
  have hReg_W (p : StandardHandle) :
      ∃ U : Set Euc4, IsOpen U ∧ handleToEuc4 p ∈ U ∧
        ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap z) ∘ W.extMap) z) := by
    let e0 := chartAt Euc4 (W.extMap (handleToEuc4 p))
    have hcont : ContDiffAt ℝ ∞ (e0 ∘ W.extMap) (handleToEuc4 p) := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        (mem_chart_source Euc4 _)).comp _ W.contMDiff_extMap.contMDiffAt)
    have hsrc : W.extMap ⁻¹' e0.source ∈ 𝓝 (handleToEuc4 p) :=
      W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e0.open_source.mem_nhds (mem_chart_source Euc4 _))
    obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem hsrc (directV4_h_bijective_fderiv_eventually hcont (Qv.Q.S.whitney_bij_fderiv k p)))
    refine ⟨U, hU_open, hpU, fun z hz => ?_⟩
    let e1 := chartAt Euc4 (W.extMap z)
    obtain ⟨htr_cd, htr_bij⟩ := directV4_h_chart_trans_bij
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      (hU_sub hz).1 (mem_chart_source Euc4 _)
    have hev : (e1 ∘ W.extMap) =ᶠ[𝓝 z] (e1 ∘ e0.symm) ∘ (e0 ∘ W.extMap) := by
      filter_upwards [W.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e0.open_source.mem_nhds (hU_sub hz).1)] with w hw
      simp only [Function.comp_apply, e0.left_inv hw]
    have hd0 : DifferentiableAt ℝ (e0 ∘ W.extMap) z :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)).contMDiffAt
          (e0.open_source.mem_nhds (hU_sub hz).1)).comp _ W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp)) hd0]
    exact htr_bij.comp (hU_sub hz).2
  choose UW hUW_open hUW_mem hUW_bij using hReg_W
  let U_regW : Set Euc4 := ⋃ p : StandardHandle, UW p
  let U_regF : Set Euc4 := preparedThinMap ρ a ⁻¹' U_regW
  have hUregF_open : IsOpen U_regF := (isOpen_iUnion hUW_open).preimage hT_cd.continuous
  let K_h : Set Euc4 := handleToEuc4 '' {p : StandardHandle | p.1 ∈ K_dom}
  have hKh_cpt : IsCompact K_h :=
    (hK_cl.preimage continuous_fst).isCompact.image isEmbedding_handleToEuc4.continuous
  have hKh_sub : K_h ⊆ U_regF := by
    rintro _ ⟨p, -, rfl⟩
    let c := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
    have hc0 : 0 ≤ c := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
    have hc1 : c ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (p.1, ⟨c • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
      exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp p.2.2)).trans hc1⟩)
    change preparedThinMap ρ a (handleToEuc4 p) ∈ U_regW
    rw [show preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 q from
      preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1]
    exact mem_iUnion.mpr ⟨q, hUW_mem q⟩
  have hUregF_bij : ∀ z ∈ U_regF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨q, hq⟩
    have hWe_diff : DifferentiableAt ℝ (chartAt Euc4 (W.extMap (preparedThinMap ρ a z)) ∘ W.extMap)
        (preparedThinMap ρ a z) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ W.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ
      ((chartAt Euc4 (W.extMap (preparedThinMap ρ a z)) ∘ W.extMap) ∘ preparedThinMap ρ a) z)
    rw [fderiv_comp z hWe_diff (hT_cd.differentiable (by simp) z)]
    exact (hUW_bij q _ hq).comp (hT_bij z)
  have hF_inj_Kh : Set.InjOn F K_h := by
    rintro _ ⟨p, hpK, rfl⟩ _ ⟨q, hqK, rfl⟩ hEq
    let mp (s : StandardHandle) : StandardHandle :=
      (s.1, ⟨thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) • s.2.1, by
        have hc0 : 0 ≤ thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) :=
          hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
        have hc1 : thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) ≤ 1 :=
          (thinNormalScale_bounds hρ1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
        exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp s.2.2)).trans hc1⟩)
    have hmp_eq (s : StandardHandle) : F (handleToEuc4 s) = W.framing (mp s) := by
      change W.extMap (preparedThinMap ρ a (handleToEuc4 s)) = W.framing (mp s)
      rw [show preparedThinMap ρ a (handleToEuc4 s) = handleToEuc4 (mp s) from
        preparedThinMap_product_eq_v3 ρ a s.1.1 s.2.1]
      exact W.extMap_eq (mp s)
    have hmp_mem (s : StandardHandle) (hsK : s.1 ∈ K_dom) : mp s ∈ U_A ∩ V_A := by
      apply hr_inj_sub
      by_cases hs : Qv.Q.bandStart k ≤ ‖(s.1 : Euc 2)‖
      · exact Metric.self_subset_thickening hr_inj0 _ ⟨hsK, Or.inr hs⟩
      · push Not at hs
        have hsc : thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) = ρ :=
          thinNormalScale_eq_rho (by linarith) (by linarith)
        rw [Metric.mem_thickening_iff]
        refine ⟨(s.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hsK, Or.inl rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_zero_right]
        change ‖thinNormalScale ρ (2 * a) (2 * ‖(s.1 : Euc 2)‖) • s.2.1‖ < r_inj
        rw [hsc, norm_smul, Real.norm_of_nonneg hρ0.le]
        exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp s.2.2)).trans_lt
          (hρ_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_inj0)))
    have hmp_pq : mp p = mp q := by
      by_contra hne
      exact hUV (show (mp p, mp q) ∈ U_A ×ˢ V_A from ⟨(hmp_mem p hpK).1, (hmp_mem q hqK).2⟩)
        ⟨hne, by rw [← hmp_eq p, ← hmp_eq q, hEq]⟩
    exact hT_inj (by
      rw [show preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 (mp p) from
            preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1,
          show preparedThinMap ρ a (handleToEuc4 q) = handleToEuc4 (mp q) from
            preparedThinMap_product_eq_v3 ρ a q.1.1 q.2.1, hmp_pq])
  -- Extend injectivity from compact `K_h` to an open neighborhood `V ⊆ U_regF`!
  have hloc_inj (z : Euc4) (hz : z ∈ U_regF) : ∃ Wz : Set Euc4, IsOpen Wz ∧ z ∈ Wz ∧ Set.InjOn F Wz := by
    let e := chartAt Euc4 (F z)
    have hcomp_cd : ContDiffAt ℝ ∞ (e ∘ F) z :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp z hF_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z)
        (LinearMap.ker_eq_bot.mpr (hUregF_bij z hz).1) (LinearMap.range_eq_top.mpr (hUregF_bij z hz).2)
    have hfd : HasFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) z :=
      (hcomp_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_cd.toOpenPartialHomeomorph (e ∘ F) hfd (by simp)
    refine ⟨ph.source, ph.open_source, hcomp_cd.mem_toOpenPartialHomeomorph_source hfd (by simp),
      fun x hx y hy hxy => ?_⟩
    have hcoe : ∀ w, ph w = e (F w) := fun w =>
      congrFun (hcomp_cd.toOpenPartialHomeomorph_coe hfd (by simp)) w
    exact ph.injOn hx hy (by rw [hcoe x, hcoe y, hxy])
  let BadF : Set (U_regF × U_regF) := {pq | pq.1 ≠ pq.2 ∧ F pq.1.1 = F pq.2.1}
  have hBadF_cl : IsClosed BadF :=
    swarm_isClosed_offdiag_coincidences ⟨fun z : U_regF => F z.1, hF_cd.continuous.comp continuous_subtype_val⟩
      (fun z => by
        obtain ⟨Wz, hWz_o, hzW, hWz_inj⟩ := hloc_inj z.1 z.2
        exact ⟨Subtype.val ⁻¹' Wz, (hWz_o.preimage continuous_subtype_val).mem_nhds hzW,
          fun a ha b hb hab => Subtype.ext (hWz_inj ha hb hab)⟩)
  let K_sub : Set U_regF := Subtype.val ⁻¹' K_h
  have hKsub_cpt : IsCompact K_sub :=
    IsInducing.subtypeVal.isCompact_preimage' hKh_cpt (by rwa [Subtype.range_coe])
  have hKK : K_sub ×ˢ K_sub ⊆ BadFᶜ := fun ⟨p, q⟩ ⟨hp, hq⟩ ⟨hne, hEq⟩ =>
    hne (Subtype.ext (hF_inj_Kh hp hq hEq))
  obtain ⟨U1, U2, hU1, hU2, hKU1, hKU2, hU12⟩ :=
    generalized_tube_lemma hKsub_cpt hKsub_cpt hBadF_cl.isOpen_compl hKK
  obtain ⟨W1, hW1_o, hW1_eq⟩ := isOpen_induced_iff.mp (hU1.inter hU2)
  refine ⟨W1 ∩ U_regF, hW1_o.inter hUregF_open, fun z hz => ?_,
    hF_cd.contMDiffOn, fun z hz => hUregF_bij z hz.2, fun x hx y hy hEq => ?_⟩
  · have hmem : (⟨z, hKh_sub hz⟩ : U_regF) ∈ U1 ∩ U2 := ⟨hKU1 hz, hKU2 hz⟩
    rw [← hW1_eq] at hmem; exact ⟨hmem, hKh_sub hz⟩
  · by_contra hne
    have hx' : (⟨x, hx.2⟩ : U_regF) ∈ U1 ∩ U2 := hW1_eq ▸ hx.1
    have hy' : (⟨y, hy.2⟩ : U_regF) ∈ U1 ∩ U2 := hW1_eq ▸ hy.1
    exact hU12 (show ((⟨x, hx.2⟩ : U_regF), (⟨y, hy.2⟩ : U_regF)) ∈ U1 ×ˢ U2 from ⟨hx'.1, hy'.2⟩)
      ⟨fun h => hne (congrArg Subtype.val h), hEq⟩

/-- **Subset Band-and-Normal Thinning Avoiding Any Closed Set `Z`**:
For any closed `K_dom ⊆ ClosedD2`, closed `Z : Set M`, and `a_lo < 1/2`, if both `W.core '' K_dom`
and `W.framing '' {p | p.1 ∈ K_dom ∧ 1/2 ≤ ‖p.1‖}` are disjoint from `Z`, then there exist
`a' ∈ (a_lo, 1/2)` and `ρ₀ ∈ (0, 1]` such that for ALL `a ∈ [a', 1/2)` and ALL `ρ ∈ (0, ρ₀]`,
`(W.extMap ∘ preparedThinMap ρ a) '' (handleToEuc4 '' {p | p.1 ∈ K_dom})` is disjoint from `Z`! -/
theorem directV4_normal_thin_subset_avoids_closed
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ)
    {K_dom : Set ClosedD2} (hK_cl : IsClosed K_dom)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hCore_Z : Disjoint ((Qv.Q.S.whitney k).core '' K_dom) Z)
    (hBand_Z : Disjoint ((Qv.Q.S.whitney k).framing ''
      {p : StandardHandle | p.1 ∈ K_dom ∧ (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z)
    {a_lo : ℝ} (ha_lo : a_lo < 1 / 2) :
    ∃ (a' ρ₀ : ℝ), a_lo < a' ∧ a' < 1 / 2 ∧ 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      ∀ (a : ℝ), a' ≤ a → a < 1 / 2 → ∀ (ρ : ℝ), 0 < ρ → ρ ≤ ρ₀ →
        Disjoint
          (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) ''
            (handleToEuc4 '' {p : StandardHandle | p.1 ∈ K_dom})) Z := by
  let W := Qv.Q.S.whitney k
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  -- Part A: Find `a' ∈ (a_lo, 1/2)` such that NO point `q ∈ K_dom × ClosedD2` with `‖q.1‖ > a'` hits `Z`!
  let B_bad : Set StandardHandle := {p : StandardHandle | p.1 ∈ K_dom ∧ W.framing p ∈ Z}
  have hB_cpt : IsCompact B_bad :=
    ((hK_cl.preimage continuous_fst).inter (hZ_cl.preimage W.framing.continuous)).isCompact
  have hB_lt : ∀ p ∈ B_bad, ‖(p.1 : Euc 2)‖ < 1 / 2 := fun p ⟨hpK, hpZ⟩ =>
    lt_of_not_ge fun hge => Set.disjoint_left.mp hBand_Z ⟨p, ⟨hpK, hge⟩, rfl⟩ hpZ
  have ha_ex : ∃ a' : ℝ, a_lo < a' ∧ a' < 1 / 2 ∧
      ∀ p : StandardHandle, p.1 ∈ K_dom → a' < ‖(p.1 : Euc 2)‖ → W.framing p ∉ Z := by
    by_cases hne : B_bad.Nonempty
    · obtain ⟨p_max, hp_mem, hp_max⟩ :=
        hB_cpt.exists_isMaxOn hne (continuous_subtype_val.comp continuous_fst).norm.continuousOn
      let m : ℝ := max a_lo ‖(p_max.1 : Euc 2)‖
      have hm_lt : m < 1 / 2 := max_lt ha_lo (hB_lt p_max hp_mem)
      refine ⟨(m + 1 / 2) / 2, by linarith [le_max_left a_lo ‖(p_max.1 : Euc 2)‖], by linarith,
        fun p hpK hgt hpZ => ?_⟩
      have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(p_max.1 : Euc 2)‖ := hp_max ⟨hpK, hpZ⟩
      linarith [le_max_right a_lo ‖(p_max.1 : Euc 2)‖]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨(a_lo + 1 / 2) / 2, by linarith, by linarith, fun p hpK _ hpZ => ?_⟩
      have : p ∈ B_bad := ⟨hpK, hpZ⟩
      rw [hne] at this; exact this
  obtain ⟨a', ha'_gt, ha'_lt, ha'_clear⟩ := ha_ex
  -- Part B: Find `ρ₀ ∈ (0, 1]` such that `K_dom × closedBall 0 ρ₀` avoids `Z`!
  let S_core : Set StandardHandle := {p : StandardHandle | p.1 ∈ K_dom ∧ (p.2 : Euc 2) = 0}
  have hSc_cpt : IsCompact S_core :=
    ((hK_cl.preimage continuous_fst).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact
  have hSc_open : S_core ⊆ W.framing ⁻¹' Zᶜ := by
    rintro p ⟨hpK, hp0⟩ hZ
    have hp' : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
    rw [hp'] at hZ
    exact Set.disjoint_left.mp hCore_Z ⟨p.1, hpK, rfl⟩ hZ
  obtain ⟨r_s, hrs0, hrs_sub⟩ :=
    hSc_cpt.exists_thickening_subset_open (hZ_cl.isOpen_compl.preimage W.framing.continuous) hSc_open
  let ρ₀ : ℝ := min 1 (r_s / 2)
  refine ⟨a', ρ₀, ha'_gt, ha'_lt, lt_min zero_lt_one (half_pos hrs0), min_le_left _ _, ?_⟩
  intro a ha_ge ha_lt ρ hρ0 hρ_le
  have hρ1 : ρ ≤ 1 := hρ_le.trans (min_le_left _ _)
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, hpK, rfl⟩, rfl⟩ hZ
  let c := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
  have hc0 : 0 ≤ c := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
  have hc1 : c ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨c • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0]
    exact (mul_le_of_le_one_right hc0 (mem_closedBall_zero_iff.mp p.2.2)).trans hc1⟩)
  have hq_eq : (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) = W.framing q := by
    change W.extMap (preparedThinMap ρ a (handleToEuc4 p)) = W.framing q
    rw [show preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 q from
      preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1]
    exact W.extMap_eq q
  rw [hq_eq] at hZ
  by_cases hpa : ‖(p.1 : Euc 2)‖ ≤ a
  · have hsc : c = ρ := thinNormalScale_eq_rho (by linarith) (by linarith)
    exact hrs_sub (Metric.mem_thickening_iff.mpr
      ⟨(p.1, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpK, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_zero_right]
        change ‖c • p.2.1‖ < r_s
        rw [hsc, norm_smul, Real.norm_of_nonneg hρ0.le]
        exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans_lt
          (hρ_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrs0)))⟩) hZ
  · exact ha'_clear q hpK (ha_ge.trans_lt (not_le.mp hpa)) hZ

end KeptHandleAndThinning

/-! ## Section 5: Single-Tube Matched Neck inside a 4D Strip Chart & Uniform Scaling/Gluing -/

section SingleTubeInStrip

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Complete single-tube matched neck data inside a 4D guide-strip chart `E`, with positive
normal-clearance radius `r_min` and compact ambient envelope `tubeCompact` **independent** of the
downstream source thinning radius `ρ_k ∈ (0, ρ_i / 2]`! -/
structure DirectV4SingleTubeData
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l k : Qv.Q.S.κ)
    (j_src : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g)
    (α ρ_par : ℝ) (hα16 : |α| ≤ 1 / 16) (hρp0 : 0 < ρ_par) (hρp32 : ρ_par ≤ 1 / 32)
    (Φ : Euc 2 ≃ₜ Euc 2) (ε R_E r_H : ℝ) (Z_tube : Set M) where
  b_q : Bool
  sgnV1 : Bool
  r_i : ℝ
  ρ_i : ℝ
  r_min : ℝ
  wScale : ℝ
  U_tube : Set Euc4
  φ_euc : Euc4 → Euc4
  hr0 : 0 < r_i
  hr_max : r_i ≤ (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax j_src / 2
  hr8 : r_i ≤ 1 / 8
  hr_rH : r_i < r_H / 4
  hρ0 : 0 < ρ_i
  hρ8 : ρ_i ≤ 1 / 8
  hρ_rH : ρ_i < r_H / 4
  hrmin0 : 0 < r_min
  hw0 : 0 < wScale
  hw_max : wScale ≤ tubeMaxWidth
  hw_eq : (1 / tubeHeight) * wScale = ρ_i
  hUt_open : IsOpen U_tube
  hφ_cd : ContDiffOn ℝ ∞ φ_euc U_tube
  hφ_bij : ∀ w ∈ U_tube, Function.Bijective (fderiv ℝ φ_euc w)
  hφ_inj : Set.InjOn φ_euc U_tube
  hTube_in : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
    ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 → tubeNeck4D 1 1 wScale z ∈ U_tube
  hBox_mem : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
    ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
    let p := φ_euc (tubeNeck4D 1 1 wScale z)
    0 < ‖(euc4ToEuc2Prod p).1‖ ∧ ‖(euc4ToEuc2Prod p).1‖ < R_E ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-(ε / 2)) (1 + ε / 2) ∧
    |(euc4ToEuc2Prod p).2 1| ≤ ε / 2
  hBox_disj_Z : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
    ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 →
    let p := φ_euc (tubeNeck4D 1 1 wScale z)
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), euc4FstCLM p)) ∉ Z_tube
  hBox_r_close : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    let p := φ_euc (tubeNeck4D 1 1 wScale z)
    let y := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), euc4FstCLM p))
    let a := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), 0))
    dist (r y) (r a) < stage4PieceRadius_A3 η (r y) ∧
    dist (r a) (r y) < stage4PieceRadius_A3 η (r a)
  hrmin_le : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    r_min ≤ ‖(euc4ToEuc2Prod (φ_euc (tubeNeck4D 1 1 wScale z))).1‖
  hStart_eq : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
    let p := φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v)))
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), euc4FstCLM p)) =
      (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4
        ((Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j_src + r_i • u, ρ_i • v))
  hEnd_eq : ∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
    let p := φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v)))
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), euc4FstCLM p)) =
      (swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32).torusMap
        (torusChordMap (euc2ProdToEuc4
          (r_i • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u), ρ_i • v)))
  hDisj_start_near : ∀ u v u_s w_s : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ 1 →
    r_i ≤ ‖u_s‖ → ‖u_s‖ ≤ r_H / 2 → ‖w_s‖ ≤ ρ_i →
    let p := φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v)))
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), euc4FstCLM p)) ≠
      (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4
        ((Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j_src + u_s, w_s))
  hDisj_end_near : ∀ u v u_e w_e : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    r_i ≤ ‖u_e‖ → ‖u_e‖ ≤ r_H / 2 → ‖w_e‖ ≤ ρ_i →
    let p := φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v)))
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), euc4FstCLM p)) ≠
      (swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32).torusMap
        (torusChordMap (euc2ProdToEuc4 (u_e, w_e)))

/-- Compact ambient envelope of a single tube neck (independent of downstream source thinning `ρ_k`). -/
def DirectV4SingleTubeData.tubeCompact
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {l k : Qv.Q.S.κ} {j_src : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g}
    {α ρ_par : ℝ} {hα16 : |α| ≤ 1 / 16} {hρp0 : 0 < ρ_par} {hρp32 : ρ_par ≤ 1 / 32}
    {Φ : Euc 2 ≃ₜ Euc 2} {ε R_E r_H : ℝ} {Z_tube : Set M}
    (td : DirectV4SingleTubeData Qv hLift l k j_src α ρ_par hα16 hρp0 hρp32 Φ ε R_E r_H Z_tube) :
    Set M :=
  (fun z : Euc4 =>
    let p := td.φ_euc (tubeNeck4D 1 1 td.wScale z)
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), euc4FstCLM p))) ''
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

lemma DirectV4SingleTubeData.isCompact_tubeCompact
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {l k : Qv.Q.S.κ} {j_src : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g}
    {α ρ_par : ℝ} {hα16 : |α| ≤ 1 / 16} {hρp0 : 0 < ρ_par} {hρp32 : ρ_par ≤ 1 / 32}
    {Φ : Euc 2 ≃ₜ Euc 2} {ε R_E r_H : ℝ} {Z_tube : Set M}
    (td : DirectV4SingleTubeData Qv hLift l k j_src α ρ_par hα16 hρp0 hρp32 Φ ε R_E r_H Z_tube) :
    IsCompact td.tubeCompact := by
  let K_ann : Set Euc4 :=
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hK_cpt : IsCompact K_ann := by
    have hsub : K_ann ⊆ Metric.closedBall (0 : Euc4) 2 := by
      rintro z ⟨_, h1, h2⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
    have hcl : IsClosed K_ann :=
      (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))
    exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hsub
  have hcont_t : ContinuousOn (tubeNeck4D 1 1 td.wScale) K_ann :=
    (tubeNeck4D_contDiffOn 1 1 td.wScale).continuousOn.mono fun z hz =>
      norm_ne_zero_iff.mp (by linarith [hz.1])
  have hcont_φ : ContinuousOn (td.φ_euc ∘ tubeNeck4D 1 1 td.wScale) K_ann :=
    td.hφ_cd.continuousOn.comp hcont_t fun z hz =>
      td.hTube_in z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2])
  have hcont_E : Continuous (fun p : Euc4 =>
      (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), euc4FstCLM p))) :=
    (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp
      (contDiff_euc2ProdToEuc4.continuous.comp
        ((Φ.continuous.comp euc4SndCLM.continuous).prodMk euc4FstCLM.continuous))
  exact hK_cpt.image_of_continuousOn (hcont_E.comp_continuousOn hcont_φ)

lemma DirectV4SingleTubeData.tubeCompact_disjoint_Z
    {Qv : P1APreparedStage3Output_v4 η P} {hLift : SwarmCliffordModelLiftEq Qv}
    {l k : Qv.Q.S.κ} {j_src : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g}
    {α ρ_par : ℝ} {hα16 : |α| ≤ 1 / 16} {hρp0 : 0 < ρ_par} {hρp32 : ρ_par ≤ 1 / 32}
    {Φ : Euc 2 ≃ₜ Euc 2} {ε R_E r_H : ℝ} {Z_tube : Set M}
    (td : DirectV4SingleTubeData Qv hLift l k j_src α ρ_par hα16 hρp0 hρp32 Φ ε R_E r_H Z_tube) :
    Disjoint td.tubeCompact Z_tube := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩
  exact td.hBox_disj_Z z (by linarith) (by linarith) (by linarith)

private lemma directV4_fderiv_invFunOn_comp_bij
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E : Euc4 → M} {E_inv : M → Euc4} {Ω : Set Euc4}
    (hΩ_open : IsOpen Ω)
    (hE_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E Ω)
    (hEinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (E '' Ω))
    (hV_open : IsOpen (E '' Ω))
    (hleft : ∀ z ∈ Ω, E_inv (E z) = z)
    {s₀ : Euc 2} (hs₀ : euc2ProdToEuc4 (0, s₀) ∈ Ω)
    {G : Euc4 → M} {r_H : ℝ} (hrH : 0 < r_H)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G (Metric.ball (0 : Euc4) r_H))
    (_hG_maps : MapsTo G (Metric.ball (0 : Euc4) r_H) (E '' Ω))
    (hG0 : G 0 = E (euc2ProdToEuc4 (0, s₀)))
    (hG_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G 0) ∘ G) 0)) :
    Function.Bijective (fderiv ℝ (fun z => E_inv (G z) - euc2ProdToEuc4 (0, s₀)) 0) := by
  let p₀ := euc2ProdToEuc4 (0, s₀)
  let e := chartAt Euc4 (G 0)
  have hEinv_e_cd : ContDiffAt ℝ ∞ (E_inv ∘ e.symm) (e (G 0)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (e.symm (e (G 0))) := by
      rw [e.left_inv (mem_chart_source Euc4 (G 0))]
      exact hEinv_cd.contMDiffAt (hV_open.mem_nhds (by rw [hG0]; exact ⟨p₀, hs₀, rfl⟩))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (G 0)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G 0))).contMDiffAt
        (e.open_target.mem_nhds (e.map_source (mem_chart_source Euc4 (G 0))))
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp (e (G 0)) h2)
  have he_E_cd : ContDiffAt ℝ ∞ (e ∘ E) p₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G 0))
        (by rw [← hG0]; exact mem_chart_source Euc4 (G 0))).comp p₀
        (hE_cd.contMDiffAt (hΩ_open.mem_nhds hs₀)))
  have hev_id : ((E_inv ∘ e.symm) ∘ (e ∘ E)) =ᶠ[𝓝 p₀] id := by
    have h1 : E ⁻¹' e.source ∈ 𝓝 p₀ :=
      (hE_cd.continuousOn.continuousAt (hΩ_open.mem_nhds hs₀)).preimage_mem_nhds
        (e.open_source.mem_nhds (by rw [← hG0]; exact mem_chart_source Euc4 (G 0)))
    filter_upwards [hΩ_open.mem_nhds hs₀, h1] with z hzΩ hzs
    simp only [Function.comp_apply, id_eq, e.left_inv hzs, hleft z hzΩ]
  have hEinv_surj : Function.Surjective (fderiv ℝ (E_inv ∘ e.symm) (e (G 0))) := by
    have hcomp : (fderiv ℝ (E_inv ∘ e.symm) ((e ∘ E) p₀)).comp (fderiv ℝ (e ∘ E) p₀) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hfd1 : DifferentiableAt ℝ (E_inv ∘ e.symm) ((e ∘ E) p₀) := by
        change DifferentiableAt ℝ (E_inv ∘ e.symm) (e (E p₀))
        rw [← hG0]; exact hEinv_e_cd.differentiableAt (by simp)
      rw [← fderiv_comp p₀ hfd1 (he_E_cd.differentiableAt (by simp)), hev_id.fderiv_eq, fderiv_id]
    intro v
    refine ⟨fderiv ℝ (e ∘ E) p₀ v, ?_⟩
    rw [hG0]
    exact congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp
  have hEinv_bij : Function.Bijective (fderiv ℝ (E_inv ∘ e.symm) (e (G 0))) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hEinv_surj, hEinv_surj⟩
  have hev_G : (fun z => E_inv (G z)) =ᶠ[𝓝 (0 : Euc4)] ((E_inv ∘ e.symm) ∘ (e ∘ G)) := by
    have h1 : G ⁻¹' e.source ∈ 𝓝 (0 : Euc4) :=
      (hG_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH))).preimage_mem_nhds
        (e.open_source.mem_nhds (mem_chart_source Euc4 (G 0)))
    filter_upwards [h1] with z hzs
    simp only [Function.comp_apply, e.left_inv hzs]
  have he_G_diff : DifferentiableAt ℝ (e ∘ G) 0 :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G 0))
        (mem_chart_source Euc4 (G 0))).comp 0
        (hG_cd.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH))))).differentiableAt (by simp)
  have hsub_fd : fderiv ℝ (fun z => E_inv (G z) - p₀) 0 = fderiv ℝ (fun z => E_inv (G z)) 0 :=
    fderiv_sub_const p₀
  rw [hsub_fd, hev_G.fderiv_eq,
    fderiv_comp (0 : Euc4) (hEinv_e_cd.differentiableAt (by simp)) he_G_diff]
  exact hEinv_bij.comp hG_bij

/-- Canonical 4D guide-strip chart map `E (y, s) = (whitney l).extMap (Φ s, y)`. -/
def directV4StripMap
    (Qv : P1APreparedStage3Output_v4 η P) (l : Qv.Q.S.κ) (Φ : Euc 2 ≃ₜ Euc 2) (z : Euc4) : M :=
  (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z))

/-- Canonical open 4D guide-strip box `‖y‖ < R_E ∧ s 0 ∈ (-ε, 1+ε) ∧ |s 1| < ε`. -/
def directV4StripDom (ε R_E : ℝ) : Set Euc4 :=
  {z : Euc4 | ‖euc4FstCLM z‖ < R_E ∧
    (euc4SndCLM z) 0 ∈ Set.Ioo (-ε) (1 + ε) ∧ |(euc4SndCLM z) 1| < ε}

set_option maxHeartbeats 800000 in
/-- **Single-Tube Existence inside a 4D Strip Chart**:
Given a regular injective 4D strip chart `(E, E_inv, Ω, V)` connecting `a_pt = Φ (0, 0)` (hit
transversely by `W_k.core` at `(C k).u j_src`) to `b_pt = Φ (1, 0)` (hit transversely by
`T_base = swarmLiftParTorus Qv hLift l false α ρ_par` at its puncture center), `r_H ∈ (0, 1/2]`
small enough that both endpoint germs land inside `V` and stay off the strip axis away from `0`,
and ANY closed ambient obstacle `Z_tube` disjoint from the compact half-strip core
`W_l.core '' (Φ '' ([-ε/2, 1+ε/2] × [-ε/2, ε/2]))`, constructs `DirectV4SingleTubeData`! -/
theorem directV4_exists_single_tube_in_strip
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (l k : Qv.Q.S.κ)
    (j_src : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g)
    {α ρ_par : ℝ} (hα16 : |α| ≤ 1 / 16) (hρp0 : 0 < ρ_par) (hρp32 : ρ_par ≤ 1 / 32)
    (Φ : Euc 2 ≃ₜ Euc 2)
    {ε R_E : ℝ} (hε : 0 < ε) (hRE0 : 0 < R_E)
    {E_inv : M → Euc4}
    (hΩ_open : IsOpen (directV4StripDom ε R_E))
    (hV_open : IsOpen (directV4StripMap Qv l Φ '' directV4StripDom ε R_E))
    (hE_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (directV4StripMap Qv l Φ))
    (hEinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (directV4StripMap Qv l Φ '' directV4StripDom ε R_E))
    (hleft : ∀ z ∈ directV4StripDom ε R_E, E_inv (directV4StripMap Qv l Φ z) = z)
    (hright : ∀ y ∈ directV4StripMap Qv l Φ '' directV4StripDom ε R_E, directV4StripMap Qv l Φ (E_inv y) = y)
    {r_H : ℝ} (hrH0 : 0 < r_H) (hrH_le : r_H ≤ 1 / 2)
    (hStart_hit : (Qv.Q.S.whitney k).extMap
      (euc2ProdToEuc4 ((Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j_src, 0)) =
      directV4StripMap Qv l Φ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, 0])))
    (hEnd_hit : (swarmLiftParTorus Qv hLift l false hα16 hρp0 hρp32).torusMap
      (torusThickMap torusBaseE0 torusBaseE0 0) =
      directV4StripMap Qv l Φ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![1, 0])))
    (hStart_tr : IsManifoldTransverseAt 4
      (fun s : Euc 2 => directV4StripMap Qv l Φ (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => (Qv.Q.S.whitney k).extMap
        (euc2ProdToEuc4 ((Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j_src + u, 0)))
      (WithLp.toLp 2 ![0, 0]) 0)
    (hEnd_tr : IsManifoldTransverseAt 4
      (fun s : Euc 2 => directV4StripMap Qv l Φ (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => (swarmLiftParTorus Qv hLift l false hα16 hρp0 hρp32).torusMap
        (torusChordMap (euc2ProdToEuc4 (u, 0))))
      (WithLp.toLp 2 ![1, 0]) 0)
    (hStart_maps : MapsTo
      (fun z : Euc4 => (Qv.Q.S.whitney k).extMap
        (euc2ProdToEuc4 ((Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j_src +
          (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)))
      (Metric.ball (0 : Euc4) r_H) (directV4StripMap Qv l Φ '' directV4StripDom ε R_E))
    (hEnd_maps : MapsTo
      (fun z : Euc4 => (swarmLiftParTorus Qv hLift l false hα16 hρp0 hρp32).torusMap
        (torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2))))
      (Metric.ball (0 : Euc4) r_H) (directV4StripMap Qv l Φ '' directV4StripDom ε R_E))
    (hStart_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      ∀ s : Euc 2, s 0 ∈ Set.Ioo (-ε) (1 + ε) → |s 1| < ε →
      (Qv.Q.S.whitney k).extMap
        (euc2ProdToEuc4 ((Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j_src + u, 0)) ≠
        directV4StripMap Qv l Φ (euc2ProdToEuc4 (0, s)))
    (hStrip_closedD2 : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε) (1 + ε) → |s 1| ≤ ε → ‖Φ s‖ ≤ 1)
    {Z_tube : Set M} (hZ_cl : IsClosed Z_tube)
    (hCore_disj_Z : ∀ s : Euc 2, s 0 ∈ Set.Icc (-(ε / 2)) (1 + ε / 2) → |s 1| ≤ ε / 2 →
      directV4StripMap Qv l Φ (euc2ProdToEuc4 (0, s)) ∉ Z_tube) :
    Nonempty (DirectV4SingleTubeData Qv hLift l k j_src α ρ_par hα16 hρp0 hρp32 Φ ε R_E r_H Z_tube) := by
  classical
  let letE := directV4StripMap Qv l Φ
  let letΩ := directV4StripDom ε R_E
  let Ck := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
  let uk := Ck.u j_src
  let Wk := Qv.Q.S.whitney k
  let Wl := Qv.Q.S.whitney l
  let Tb := swarmLiftParTorus Qv hLift l false hα16 hρp0 hρp32
  let s0 : Euc 2 := WithLp.toLp 2 ![0, 0]
  let s1 : Euc 2 := WithLp.toLp 2 ![1, 0]
  have hs0_Ω : euc2ProdToEuc4 (0, s0) ∈ letΩ := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, s0] <;> linarith
  have hs1_Ω : euc2ProdToEuc4 (0, s1) ∈ letΩ := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, s1] <;> linarith
  -- Choose `R_cap ∈ (0, R_E)` keeping the half-strip box disjoint from `Z_tube` AND `r`-close to core!
  let BoxS : Set (Euc 2) := {s : Euc 2 | s 0 ∈ Set.Icc (-(ε / 2)) (1 + ε / 2) ∧ |s 1| ≤ ε / 2}
  have hBoxS_cpt : IsCompact BoxS := by
    have hcl : IsClosed BoxS :=
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    have hsub : BoxS ⊆ Metric.closedBall (0 : Euc 2) (1 + ε) := by
      rintro s ⟨⟨h0l, h0u⟩, h1⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖s‖ ^ 2 = s 0 ^ 2 + s 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have ha0 : |s 0| ≤ 1 + ε / 2 := abs_le.mpr ⟨by linarith, h0u⟩
      have hs0sq : s 0 ^ 2 ≤ (1 + ε / 2) ^ 2 := by nlinarith [sq_abs (s 0), abs_nonneg (s 0)]
      have hs1sq : s 1 ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith [sq_abs (s 1), abs_nonneg (s 1)]
      nlinarith [norm_nonneg s]
    exact (isCompact_closedBall (0 : Euc 2) (1 + ε)).of_isClosed_subset hcl hsub
  let Core0 : Set Euc4 := {z : Euc4 | euc4FstCLM z = 0 ∧ euc4SndCLM z ∈ BoxS}
  have hCore0_cpt : IsCompact Core0 := by
    have hEq : Core0 = (fun s : Euc 2 => euc2ProdToEuc4 (0, s)) '' BoxS := by
      ext z; constructor
      · rintro ⟨h1, h2⟩; refine ⟨euc4SndCLM z, h2, ?_⟩
        rw [← h1]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · rintro ⟨s, hs, rfl⟩; exact ⟨by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4],
          by simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hs⟩
    rw [hEq]
    exact hBoxS_cpt.image (contDiff_euc2ProdToEuc4.continuous.comp (continuous_const.prodMk continuous_id))
  let δp := stage4PieceRadius_A3 η
  let U_safe : Set Euc4 :=
    letE ⁻¹' Z_tubeᶜ ∩
    {z : Euc4 | dist (r (letE z)) (r (letE (euc2ProdToEuc4 (0, euc4SndCLM z)))) < δp (r (letE z))} ∩
    {z : Euc4 | dist (r (letE (euc2ProdToEuc4 (0, euc4SndCLM z)))) (r (letE z)) <
      δp (r (letE (euc2ProdToEuc4 (0, euc4SndCLM z))))}
  have hcont_rE : Continuous (fun z : Euc4 => r (letE z)) := P.continuous_r.comp hE_cd.continuous
  have hcont_rA : Continuous (fun z : Euc4 => r (letE (euc2ProdToEuc4 (0, euc4SndCLM z)))) :=
    hcont_rE.comp (contDiff_euc2ProdToEuc4.continuous.comp (continuous_const.prodMk euc4SndCLM.continuous))
  have hUsafe_open : IsOpen U_safe :=
    ((hZ_cl.isOpen_compl.preimage hE_cd.continuous).inter
      (isOpen_lt (hcont_rE.dist hcont_rA) (δp.continuous_toFun.comp hcont_rE))).inter
      (isOpen_lt (hcont_rA.dist hcont_rE) (δp.continuous_toFun.comp hcont_rA))
  have hCore0_sub : Core0 ⊆ U_safe := by
    rintro z ⟨hz0, hzS⟩
    have hzeq : euc2ProdToEuc4 (0, euc4SndCLM z) = z := by
      rw [← hz0]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change letE z ∉ Z_tube; rw [← hzeq]; exact hCore_disj_Z _ hzS.1 hzS.2
    · change dist _ _ < _; rw [hzeq, dist_self]; exact δp.pos _
    · change dist _ _ < _; rw [hzeq, dist_self]; exact δp.pos _
  obtain ⟨r_safe, hrs0, hrs_sub⟩ := hCore0_cpt.exists_thickening_subset_open hUsafe_open hCore0_sub
  let R_cap : ℝ := min (R_E / 2) (r_safe / 2)
  have hRcap0 : 0 < R_cap := lt_min (half_pos hRE0) (half_pos hrs0)
  have hRcap_lt_RE : R_cap < R_E := (min_le_left _ _).trans_lt (half_lt_self hRE0)
  -- Endpoint germs `G_s, G_e` and `H_start, H_end`:
  let G_s : Euc4 → M := fun z => Wk.extMap (euc2ProdToEuc4 (uk + (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  let G_e : Euc4 → M := fun z =>
    Tb.torusMap (torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2)))
  let H_start : Euc4 → Euc4 := fun z => E_inv (G_s z) - euc2ProdToEuc4 (0, s0)
  let H_end : Euc4 → Euc4 := fun z => E_inv (G_e z) - euc2ProdToEuc4 (0, s1)
  have hGs_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_s :=
    Wk.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)).contMDiff
  let reflE : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((tgReflX2D false).comp euc4SndCLM))
  have hfst_le (z : Euc4) : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖z‖ := by
    have hsq : ‖(euc4ToEuc2Prod z).1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      change z 0 ^ 2 + z 1 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2
      nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1]
  have hsnd_le (z : Euc4) : ‖(euc4ToEuc2Prod z).2‖ ≤ ‖z‖ := by
    have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      change z 2 ^ 2 + z 3 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2]
  have hreflE_norm (z : Euc4) : ‖euc4FstCLM (reflE z)‖ = ‖euc4FstCLM z‖ ∧
      ‖euc4SndCLM (reflE z)‖ = ‖euc4SndCLM z‖ := by
    constructor
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2))).1‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2))).2‖ = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, directV4_norm_tgReflX2D]; rfl
  have hreflE_maps : MapsTo (torusChordMap ∘ reflE) (Metric.ball (0 : Euc4) r_H) Tb.torusOpenDom := by
    intro z hz
    have hzn : ‖z‖ < r_H := mem_ball_zero_iff.mp hz
    have h1 : ‖(euc4ToEuc2Prod z).1‖ < r_H := (hfst_le z).trans_lt hzn
    have h2 : ‖(euc4ToEuc2Prod z).2‖ < r_H := (hsnd_le z).trans_lt hzn
    apply Tb.htor_dom_full
    have hu0 : |(euc4ToEuc2Prod z).1 0| ≤ 2 :=
      ((Real.norm_eq_abs ((euc4ToEuc2Prod z).1 0) ▸
        PiLp.norm_apply_le ((euc4ToEuc2Prod z).1) (0 : Fin 2)).trans h1.le).trans (by linarith)
    have hu1 : |(euc4ToEuc2Prod z).1 1| ≤ 2 :=
      ((Real.norm_eq_abs ((euc4ToEuc2Prod z).1 1) ▸
        PiLp.norm_apply_le ((euc4ToEuc2Prod z).1) (1 : Fin 2)).trans h1.le).trans (by linarith)
    refine ⟨chordS1 ((euc4ToEuc2Prod z).1 0), chordS1 ((euc4ToEuc2Prod z).1 1),
      tgReflX2D false (euc4ToEuc2Prod z).2, norm_chordS1 hu0, norm_chordS1 hu1, ?_, ?_⟩
    · rw [directV4_norm_tgReflX2D]; linarith
    · change torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2)) =
        torusThickMap _ _ _
      simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hreflE_chord : MapsTo reflE (Metric.ball (0 : Euc4) r_H) directV4ChordDom := by
    intro z hz
    have hzn : ‖z‖ < r_H := mem_ball_zero_iff.mp hz
    have h1 : ‖euc4FstCLM z‖ < r_H := (hfst_le z).trans_lt hzn
    have h2 : ‖euc4SndCLM z‖ < r_H := (hsnd_le z).trans_lt hzn
    exact ⟨by rw [(hreflE_norm z).1]; linarith, by rw [(hreflE_norm z).2]; linarith⟩
  have hGe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_e (Metric.ball (0 : Euc4) r_H) :=
    Tb.htor_cd.comp ((directV4_contDiffOn_chordMap.comp reflE.contDiff.contDiffOn hreflE_chord).contMDiffOn)
      hreflE_maps
  have h0_split : (euc4ToEuc2Prod 0).1 = 0 ∧ (euc4ToEuc2Prod 0).2 = 0 :=
    ⟨by ext i; fin_cases i <;> simp [euc4ToEuc2Prod], by ext i; fin_cases i <;> simp [euc4ToEuc2Prod]⟩
  have hGs0 : G_s 0 = letE (euc2ProdToEuc4 (0, s0)) := by
    change Wk.extMap (euc2ProdToEuc4 (uk + (euc4ToEuc2Prod 0).1, (euc4ToEuc2Prod 0).2)) = _
    rw [h0_split.1, h0_split.2, add_zero]; exact hStart_hit
  have hGe0 : G_e 0 = letE (euc2ProdToEuc4 (0, s1)) := by
    have hch0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    have h0 : torusChordMap (euc2ProdToEuc4 ((0 : Euc 2), tgReflX2D false 0)) =
        torusThickMap torusBaseE0 torusBaseE0 0 := by
      rw [map_zero]; simp [torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, hch0]
    change Tb.torusMap (torusChordMap (euc2ProdToEuc4 ((euc4ToEuc2Prod 0).1, tgReflX2D false (euc4ToEuc2Prod 0).2))) = _
    rw [h0_split.1, h0_split.2, h0]; exact hEnd_hit
  have hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H) :=
    (contMDiffOn_iff_contDiffOn.mp (hEinv_cd.comp hGs_cd.contMDiffOn hStart_maps)).sub contDiffOn_const
  have hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H) :=
    (contMDiffOn_iff_contDiffOn.mp (hEinv_cd.comp hGe_cd hEnd_maps)).sub contDiffOn_const
  have hHs0 : H_start 0 = 0 := by dsimp only [H_start]; rw [hGs0, hleft _ hs0_Ω, sub_self]
  have hHe0 : H_end 0 = 0 := by dsimp only [H_end]; rw [hGe0, hleft _ hs1_Ω, sub_self]
  have hGs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_s 0) ∘ G_s) 0) := by
    let p_uk : StandardHandle :=
      (⟨uk, mem_closedBall_zero_iff.mpr (by linarith [Ck.half j_src, Ck.radiusMax_pos j_src])⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩)
    let sh : Euc4 → Euc4 := fun z => z + handleToEuc4 p_uk
    have hEq : G_s = Wk.extMap ∘ sh := by
      funext z; apply congrArg Wk.extMap; ext i; fin_cases i <;>
        simp [sh, handleToEuc4, p_uk, euc2ProdToEuc4, euc4ToEuc2Prod, add_comm]
    have hsh0 : sh 0 = handleToEuc4 p_uk := zero_add _
    have hsh_fd : fderiv ℝ sh 0 = ContinuousLinearMap.id ℝ Euc4 :=
      ((hasFDerivAt_id (0 : Euc4)).add_const (handleToEuc4 p_uk)).fderiv
    have hWk_diff : DifferentiableAt ℝ (chartAt Euc4 (Wk.extMap (handleToEuc4 p_uk)) ∘ Wk.extMap)
        (handleToEuc4 p_uk) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ Wk.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hGs0_eq : G_s 0 = Wk.extMap (handleToEuc4 p_uk) := by rw [hEq, Function.comp_apply, hsh0]
    rw [hGs0_eq, hEq]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Wk.extMap (handleToEuc4 p_uk)) ∘ Wk.extMap) ∘ sh) 0)
    have hfd_c : fderiv ℝ ((chartAt Euc4 (Wk.extMap (handleToEuc4 p_uk)) ∘ Wk.extMap) ∘ sh) 0 =
        (fderiv ℝ (chartAt Euc4 (Wk.extMap (handleToEuc4 p_uk)) ∘ Wk.extMap) (sh 0)).comp (fderiv ℝ sh 0) :=
      fderiv_comp (0 : Euc4) (by rw [hsh0]; exact hWk_diff) (differentiableAt_id.add_const _)
    rw [hfd_c, hsh0, hsh_fd, ContinuousLinearMap.comp_id]
    exact Qv.Q.S.whitney_bij_fderiv k p_uk
  have hGe_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_e 0) ∘ G_e) 0) := by
    have hr0_dom : reflE 0 ∈ directV4ChordDom := hreflE_chord (Metric.mem_ball_self hrH0)
    have hc0_dom : torusChordMap (reflE 0) ∈ Tb.torusOpenDom := hreflE_maps (Metric.mem_ball_self hrH0)
    have hTb_diff : DifferentiableAt ℝ (chartAt Euc4 (Tb.torusMap (torusChordMap (reflE 0))) ∘ Tb.torusMap)
        (torusChordMap (reflE 0)) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _
          (Tb.htor_cd.contMDiffAt (Tb.htor_open.mem_nhds hc0_dom)))).differentiableAt (by simp)
    have hch_diff : DifferentiableAt ℝ torusChordMap (reflE 0) :=
      (directV4_contDiffOn_chordMap.contDiffAt (isOpen_directV4ChordDom.mem_nhds hr0_dom)).differentiableAt (by simp)
    have hrefl_invol : Function.LeftInverse reflE reflE := fun z => by
      change euc2ProdToEuc4
        ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2))).1,
         tgReflX2D false (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflX2D false (euc4ToEuc2Prod z).2))).2) = z
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, directV4_tgReflX2D_invol, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hrefl_bij : Function.Bijective reflE := ⟨hrefl_invol.injective, hrefl_invol.surjective⟩
    change Function.Bijective (fderiv ℝ
      ((chartAt Euc4 (Tb.torusMap (torusChordMap (reflE 0))) ∘ Tb.torusMap) ∘
        (torusChordMap ∘ reflE)) 0)
    rw [fderiv_comp (0 : Euc4) hTb_diff (hch_diff.comp 0 reflE.differentiableAt),
      fderiv_comp (0 : Euc4) hch_diff reflE.differentiableAt, reflE.fderiv]
    exact (Tb.htor_bij _ hc0_dom).comp ((directV4_chordMap_bijective_fderiv hr0_dom).comp hrefl_bij)
  have hHs_bij : Function.Bijective (fderiv ℝ H_start 0) :=
    directV4_fderiv_invFunOn_comp_bij hΩ_open hE_cd.contMDiffOn hEinv_cd hV_open hleft
      hs0_Ω hrH0 hGs_cd.contMDiffOn hStart_maps hGs0 hGs_bij
  have hHe_bij : Function.Bijective (fderiv ℝ H_end 0) :=
    directV4_fderiv_invFunOn_comp_bij hΩ_open hE_cd.contMDiffOn hEinv_cd hV_open hleft
      hs1_Ω hrH0 hGe_cd hEnd_maps hGe0 hGe_bij
  have hAs_bij := directV4_transverse_to_fst_bij hΩ_open hV_open hs0_Ω hE_cd.contMDiffOn
    (mapsTo_image letE letΩ) hEinv_cd hleft hright hrH0 hGs_cd.contMDiffOn hStart_maps hGs0
    (by simpa [G_s, euc4ToEuc2Prod_euc2ProdToEuc4] using hStart_tr)
  have hAe_bij := directV4_transverse_to_fst_bij hΩ_open hV_open hs1_Ω hE_cd.contMDiffOn
    (mapsTo_image letE letΩ) hEinv_cd hleft hright hrH0 hGe_cd hEnd_maps hGe0
    (by simpa [G_e, euc4ToEuc2Prod_euc2ProdToEuc4, map_zero] using hEnd_tr)
  have hnorm_u0 (u : Euc 2) : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ = ‖u‖ := by
    have hsq : ‖euc2ProdToEuc4 (u, (0 : Euc 2))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u, (0 : Euc 2))), norm_nonneg u]
  have hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0 := fun u hu0 hur hEq => by
    have hmem : G_s (euc2ProdToEuc4 (u, 0)) ∈ letE '' letΩ :=
      hStart_maps (mem_ball_zero_iff.mpr (by rw [hnorm_u0]; exact hur))
    rcases hmem with ⟨z, hzΩ, hzEq⟩
    have hz_inv : E_inv (G_s (euc2ProdToEuc4 (u, 0))) = z := by rw [← hzEq, hleft z hzΩ]
    have hz1 : (euc4ToEuc2Prod z).1 = 0 := by
      have : (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 = (euc4ToEuc2Prod z).1 := by
        dsimp only [H_start]; rw [hz_inv]; ext i; fin_cases i <;>
          simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      rw [← this]; exact hEq
    have hz_eq : z = euc2ProdToEuc4 (0, euc4SndCLM z) := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact congrArg euc2ProdToEuc4 (Prod.ext hz1 rfl)
    exact hStart_axis u hu0 hur (euc4SndCLM z) hzΩ.2.1 hzΩ.2.2 (by
      change Wk.extMap (euc2ProdToEuc4 (uk + u, 0)) = letE (euc2ProdToEuc4 (0, euc4SndCLM z))
      rw [← hz_eq, hzEq]
      change Wk.extMap (euc2ProdToEuc4 (uk + u, 0)) =
        Wk.extMap (euc2ProdToEuc4 (uk + (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2))
      rw [euc4ToEuc2Prod_euc2ProdToEuc4])
  have hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 ≠ 0 := fun u hu0 hur hEq => by
    have hmem : G_e (euc2ProdToEuc4 (u, 0)) ∈ letE '' letΩ :=
      hEnd_maps (mem_ball_zero_iff.mpr (by rw [hnorm_u0]; exact hur))
    rcases hmem with ⟨z, hzΩ, hzEq⟩
    have hz_inv : E_inv (G_e (euc2ProdToEuc4 (u, 0))) = z := by rw [← hzEq, hleft z hzΩ]
    have hz1 : (euc4ToEuc2Prod z).1 = 0 := by
      have : (euc4ToEuc2Prod (H_end (euc2ProdToEuc4 (u, 0)))).1 = (euc4ToEuc2Prod z).1 := by
        dsimp only [H_end]; rw [hz_inv]; ext i; fin_cases i <;>
          simp [euc4ToEuc2Prod, euc2ProdToEuc4]
      rw [← this]; exact hEq
    have hΦ_le : ‖Φ (euc4SndCLM z)‖ ≤ 1 :=
      hStrip_closedD2 _ ⟨hzΩ.2.1.1.le, hzΩ.2.1.2.le⟩ hzΩ.2.2.le
    let y : ClosedD2 := ⟨Φ (euc4SndCLM z), mem_closedBall_zero_iff.mpr hΦ_le⟩
    have hcore : letE z = Wl.core y := by
      dsimp only [letE, directV4StripMap]; rw [show euc4FstCLM z = 0 from hz1]
      exact Wl.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hu0_le : |u 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hur.le).trans (by linarith)
    have hu1_le : |u 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hur.le).trans (by linarith)
    have hne : chordS1 (u 0) ≠ torusBaseE0 ∨ chordS1 (u 1) ≠ torusBaseE0 := by
      by_contra hall; push Not at hall
      have h0sq := norm_sq_chordS1_sub_e0 hu0_le
      have h1sq := norm_sq_chordS1_sub_e0 hu1_le
      rw [hall.1, sub_self, norm_zero, zero_pow two_ne_zero] at h0sq
      rw [hall.2, sub_self, norm_zero, zero_pow two_ne_zero] at h1sq
      have hnsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith
    have hdisj := directV4_parTorus_punctured_disjoint_all_whitney Qv hLift l false hα16 hρp0 hρp32
      (norm_chordS1 hu0_le) (norm_chordS1 hu1_le) (by simp : ‖(0 : Euc 2)‖ ≤ 1) hne l
    apply hdisj
    refine ⟨y, ?_⟩
    rw [← hcore, hzEq]
    simp [G_e, Tb, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4, map_zero]
  -- Invoke `exists_matched_tubeNeck4D_disj`!
  let rs_max : ℝ := min (Ck.radiusMax j_src / 2) (1 / 8)
  have hrs_max0 : 0 < rs_max := lt_min (half_pos (Ck.radiusMax_pos j_src)) (by norm_num)
  obtain ⟨b_q, sgnV1, r_i, ρ_i, wScale, U_tube, φ_euc,
    hr0, hr_smax, hr_emax, hr_rH, hρ0, hρ8, hρ_rH, hw0, hw_max, hw_eq,
    hUt_open, hφ_cd, hφ_bij, hφ_inj, hTube_in, hStart_m, hEnd_m, hBox_m,
    hDisj_s, hDisj_e⟩ :=
    exists_matched_tubeNeck4D_disj zero_lt_one hRcap0 (half_pos hε) hrH0 hrs_max0
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 1 / 8)
      hHs_cd hHs0 hHs_bij hAs_bij hHs_axis hHe_cd hHe0 hHe_bij hAe_bij hHe_axis
  -- Extract uniform `r_min > 0` on compact `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`!
  let K_ann : Set Euc4 :=
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hK_cpt : IsCompact K_ann := by
    have hsub : K_ann ⊆ Metric.closedBall (0 : Euc4) 2 := by
      rintro z ⟨_, h1, h2⟩; rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
    exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))) hsub
  have hK_ne : K_ann.Nonempty := ⟨euc2ProdToEuc4 (euc2E0, 0), by
    have he0 : ‖euc2E0‖ = 1 := by
      have hsq : ‖euc2E0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc2E0]
      nlinarith [norm_nonneg euc2E0]
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4] <;> simp [he0]; norm_num⟩
  have hcont_norm : ContinuousOn (fun z => ‖(euc4ToEuc2Prod (φ_euc (tubeNeck4D 1 1 wScale z))).1‖) K_ann :=
    euc4FstCLM.continuous.norm.comp_continuousOn
      (hφ_cd.continuousOn.comp ((tubeNeck4D_contDiffOn 1 1 wScale).continuousOn.mono
        fun z hz => norm_ne_zero_iff.mp (by linarith [hz.1]))
        fun z hz => hTube_in z (by linarith [hz.1]) (by linarith [hz.2.1]) (by linarith [hz.2.2]))
  obtain ⟨z_min, hzmin_mem, hzmin_le⟩ := hK_cpt.exists_isMinOn hK_ne hcont_norm
  let r_min := ‖(euc4ToEuc2Prod (φ_euc (tubeNeck4D 1 1 wScale z_min))).1‖
  have hrmin0 : 0 < r_min :=
    (hBox_m z_min (by linarith [hzmin_mem.1]) (by linarith [hzmin_mem.2.1]) (by linarith [hzmin_mem.2.2])).1
  -- Safe-box containment helper:
  have hBox_safe : ∀ z : Euc4, 63 / 128 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 129 / 128 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 9 / 8 → φ_euc (tubeNeck4D 1 1 wScale z) ∈ U_safe := fun z h1 h2 h3 => by
    obtain ⟨_, hnr, hs0_m, hs1_m⟩ := hBox_m z h1 h2 h3
    apply hrs_sub
    rw [Metric.mem_thickening_iff]
    let p := φ_euc (tubeNeck4D 1 1 wScale z)
    refine ⟨euc2ProdToEuc4 (0, euc4SndCLM p),
      ⟨by simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4],
       by simpa [BoxS, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro hs0_m hs1_m⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : p - euc2ProdToEuc4 (0, euc4SndCLM p) = euc2ProdToEuc4 (euc4FstCLM p, 0) := by
      ext i; fin_cases i <;> simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, euc2ProdToEuc4]
    rw [hsub, hnorm_u0]
    exact hnr.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrs0))
  have hNorm4_le : ∀ u v : Euc 2, ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := fun u v => by
    have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u, v)), norm_nonneg u, norm_nonneg v]
  have hs0_zero : euc2ProdToEuc4 (0, s0) = 0 := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, s0]
  have hflip_torus : ∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ < 2 →
      Tb.torusMap (torusChordMap (euc2ProdToEuc4 (u, tgReflY2D sgnV1 v))) =
        (swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32).torusMap
          (torusChordMap (euc2ProdToEuc4 (u, v))) := fun u v hu hv => by
    have hu0 : |u 0| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu).trans (by norm_num)
    have hu1 : |u 1| ≤ 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu).trans (by norm_num)
    have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
    have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
    simp only [Tb, torusChordMap, euc4ToEuc2Prod_euc2ProdToEuc4,
      (swarmLiftParTorus Qv hLift l false hα16 hρp0 hρp32).torusMap_eq,
      (swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32).torusMap_eq]
    exact congrArg (Qv.Q.cornerChart l).chart.scaledEmbed
      (directV4_parTorus_flipV1_eq sgnV1 α ρ_par (norm_chordS1 hu0) (norm_chordS1 hu1) hv0 hv1)
  refine ⟨{
    b_q := b_q, sgnV1 := sgnV1, r_i := r_i, ρ_i := ρ_i, r_min := r_min, wScale := wScale
    U_tube := U_tube, φ_euc := φ_euc
    hr0 := hr0, hr_max := hr_smax.trans (min_le_left _ _), hr8 := hr_emax, hr_rH := hr_rH
    hρ0 := hρ0, hρ8 := hρ8, hρ_rH := hρ_rH, hrmin0 := hrmin0
    hw0 := hw0, hw_max := hw_max, hw_eq := hw_eq
    hUt_open := hUt_open, hφ_cd := hφ_cd, hφ_bij := hφ_bij, hφ_inj := hφ_inj
    hTube_in := hTube_in
    hBox_mem := fun z h1 h2 h3 => by
      obtain ⟨hp, hnr, hs0_m, hs1_m⟩ := hBox_m z h1 h2 h3
      exact ⟨hp, hnr.trans_lt hRcap_lt_RE, hs0_m, hs1_m⟩
    hBox_disj_Z := fun z h1 h2 h3 => (hBox_safe z h1 h2 h3).1.1
    hBox_r_close := fun z h1 h2 h3 =>
      let hs := hBox_safe z (by linarith) (by linarith) (by linarith)
      ⟨hs.1.2, hs.2⟩
    hrmin_le := fun z h1 h2 h3 => hzmin_le ⟨h1, h2, h3⟩
    hStart_eq := fun u v h1 h2 h3 => by
      dsimp only
      rw [hStart_m u v h1 h2 h3]
      have hball : euc2ProdToEuc4 (r_i • u, ρ_i • v) ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        have hle := hNorm4_le (r_i • u) (ρ_i • v)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hρ0.le] at hle
        nlinarith
      change directV4StripMap Qv l Φ (E_inv (G_s (euc2ProdToEuc4 (r_i • u, ρ_i • v))) - euc2ProdToEuc4 (0, s0)) = _
      rw [hs0_zero, sub_zero, hright _ (hStart_maps hball)]
      change Wk.extMap (euc2ProdToEuc4 (uk + (euc4ToEuc2Prod (euc2ProdToEuc4 (r_i • u, ρ_i • v))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (r_i • u, ρ_i • v))).2)) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    hEnd_eq := fun u v h1 h2 h3 => by
      dsimp only
      rw [hEnd_m u v h1 h2 h3]
      let u' := r_i • tgReflX2D b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u)
      let v' := ρ_i • tgReflY2D sgnV1 (tgReflX2D false v)
      have hu'_n : ‖u'‖ = r_i * (3 / 2 - ‖u‖) := by
        dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg hr0.le, directV4_norm_tgReflX2D]
        exact congrArg (r_i * ·) (directV4InnerFlip2D_norm (by linarith) (by linarith))
      have hv'_n : ‖v'‖ = ρ_i * ‖v‖ := by
        dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg hρ0.le,
          directV4_norm_tgReflY2D, directV4_norm_tgReflX2D]
      have hball : euc2ProdToEuc4 (u', v') ∈ Metric.ball (0 : Euc4) r_H := by
        rw [mem_ball_zero_iff]
        have hle := hNorm4_le u' v'; rw [hu'_n, hv'_n] at hle; nlinarith
      change directV4StripMap Qv l Φ (euc2ProdToEuc4 (0, s1) + (E_inv (G_e (euc2ProdToEuc4 (u', v'))) - euc2ProdToEuc4 (0, s1))) = _
      rw [add_sub_cancel, hright _ (hEnd_maps hball)]
      change Tb.torusMap (torusChordMap (euc2ProdToEuc4 (u', tgReflX2D false v'))) = _
      have hv_eq : tgReflX2D false v' = tgReflY2D sgnV1 (ρ_i • v) := by
        dsimp only [v']; rw [map_smul, map_smul, directV4_tgReflX_Y_X]
      rw [hv_eq]
      exact hflip_torus u' (ρ_i • v) (by rw [hu'_n]; nlinarith)
        (by rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith)
    hDisj_start_near := fun u v u_s w_s h1 h2 h3 h4 h5 h6 hEq => by
      have hmem_p : φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) ∈ directV4StripDom ε R_E := by
        have hm := hBox_m (euc2ProdToEuc4 (u, v))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show 63 / 128 ≤ ‖u‖ by linarith))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show ‖u‖ ≤ 129 / 128 by linarith))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show ‖v‖ ≤ 9 / 8 by linarith))
        change ‖(euc4ToEuc2Prod _).1‖ < R_E ∧ (euc4ToEuc2Prod _).2 0 ∈ Set.Ioo (-ε) (1 + ε) ∧
          |(euc4ToEuc2Prod _).2 1| < ε
        exact ⟨hm.2.1.trans_lt hRcap_lt_RE, ⟨by linarith [hm.2.2.1.1], by linarith [hm.2.2.1.2]⟩,
          by linarith [hm.2.2.2]⟩
      have hGs_u : G_s (euc2ProdToEuc4 (u_s, w_s)) = Wk.extMap (euc2ProdToEuc4 (uk + u_s, w_s)) := by
        change Wk.extMap (euc2ProdToEuc4 (uk + (euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w_s))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w_s))).2)) = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hEq' : E_inv (directV4StripMap Qv l Φ (φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))))) =
          E_inv (G_s (euc2ProdToEuc4 (u_s, w_s))) := congrArg E_inv (hEq.trans hGs_u.symm)
      rw [hleft _ hmem_p] at hEq'
      exact hDisj_s u v u_s w_s h1 h2 h3 h4 h5 h6 (by
        dsimp only [H_start]; rw [hs0_zero, sub_zero]; exact hEq')
    hDisj_end_near := fun u v u_e w_e h1 h2 h3 h4 h5 h6 hEq => by
      let w_e' := tgReflX2D false (tgReflY2D sgnV1 w_e)
      have hwe'_n : ‖w_e'‖ = ‖w_e‖ := by
        dsimp only [w_e']; rw [directV4_norm_tgReflX2D, directV4_norm_tgReflY2D]
      have hGe_eq : G_e (euc2ProdToEuc4 (u_e, w_e')) =
          (swarmLiftParTorus Qv hLift l (!sgnV1) hα16 hρp0 hρp32).torusMap
            (torusChordMap (euc2ProdToEuc4 (u_e, w_e))) := by
        change Tb.torusMap (torusChordMap (euc2ProdToEuc4 (u_e, tgReflX2D false w_e'))) = _
        rw [show tgReflX2D false w_e' = tgReflY2D sgnV1 w_e from directV4_tgReflX2D_invol false _]
        exact hflip_torus u_e w_e (by linarith) (by linarith)
      have hmem_p : φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))) ∈ directV4StripDom ε R_E := by
        have hm := hBox_m (euc2ProdToEuc4 (u, v))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show 63 / 128 ≤ ‖u‖ by linarith))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show ‖u‖ ≤ 129 / 128 by linarith))
          (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show ‖v‖ ≤ 9 / 8 by linarith))
        change ‖(euc4ToEuc2Prod _).1‖ < R_E ∧ (euc4ToEuc2Prod _).2 0 ∈ Set.Ioo (-ε) (1 + ε) ∧
          |(euc4ToEuc2Prod _).2 1| < ε
        exact ⟨hm.2.1.trans_lt hRcap_lt_RE, ⟨by linarith [hm.2.2.1.1], by linarith [hm.2.2.1.2]⟩,
          by linarith [hm.2.2.2]⟩
      have hEq' : E_inv (directV4StripMap Qv l Φ (φ_euc (tubeNeck4D 1 1 wScale (euc2ProdToEuc4 (u, v))))) =
          E_inv (G_e (euc2ProdToEuc4 (u_e, w_e'))) := congrArg E_inv (hEq.trans hGe_eq.symm)
      rw [hleft _ hmem_p] at hEq'
      exact hDisj_e u v u_e w_e' h1 h2 h3 h4 h5 (by rw [hwe'_n]; exact h6) (by
        dsimp only [H_end]; change _ = euc2ProdToEuc4 (0, s1) + (E_inv _ - euc2ProdToEuc4 (0, s1))
        rw [add_sub_cancel]; exact hEq') }⟩

/-- **Scale & Glue a Single Tube onto `swarmLiftParTorus` for ANY `ρ_k ∈ (0, ρ_i / 2]`**:
Directly invokes `directV4_tubeNeck4D_ext_inj_and_bij` + `directV4_glue_tube_onto_parTorus`! -/
theorem directV4_scale_and_glue_tube
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    {l k : Qv.Q.S.κ}
    {j_src : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g}
    {α ρ_par : ℝ} {hα16 : |α| ≤ 1 / 16} {hρp0 : 0 < ρ_par} {hρp32 : ρ_par ≤ 1 / 32}
    {Φ : Euc 2 ≃ₜ Euc 2} {ε R_E r_H : ℝ} {Z_tube : Set M}
    (hε : 0 < ε) (hrH_le : r_H ≤ 1 / 2)
    (hΩ_open : IsOpen (directV4StripDom ε R_E))
    (hE_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (directV4StripMap Qv l Φ))
    (hE_bij : ∀ z ∈ directV4StripDom ε R_E,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (directV4StripMap Qv l Φ z) ∘ directV4StripMap Qv l Φ) z))
    (hE_inj : Set.InjOn (directV4StripMap Qv l Φ) (directV4StripDom ε R_E))
    (td : DirectV4SingleTubeData Qv hLift l k j_src α ρ_par hα16 hρp0 hρp32 Φ ε R_E r_H Z_tube)
    {a_k ρ_k : ℝ} (ha_k_lt : a_k < 1 / 2)
    (ha_k_punc : ‖(Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j_src‖ +
      (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax j_src ≤ a_k)
    (hρk0 : 0 < ρ_k) (hρk_le : ρ_k ≤ td.ρ_i / 2)
    (hFar_sub_Z : (swarmLiftParTorus Qv hLift l (!td.sgnV1) hα16 hρp0 hρp32).torusMap ''
      {z ∈ swarmFullThickTorus4D | ∀ q w : Euc 2, ‖q‖ < r_H / 2 → ‖w‖ ≤ 1 →
        z ≠ torusChordMap (euc2ProdToEuc4 (q, w))} ⊆ Z_tube) :
    let F_base : Euc4 → M := (Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ_k a_k
    let T := swarmLiftParTorus Qv hLift l (!td.sgnV1) hα16 hρp0 hρp32
    let u_k := (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).u j_src
    ∃ (torusMap : Euc4 → M) (torusOpenDom : Set Euc4) (seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry),
      IsOpen torusOpenDom ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom ∧
      (∀ z ∈ torusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z)) ∧
      modelPuncturedTorus4D ⊆ torusOpenDom ∧
      Set.InjOn torusMap modelPuncturedTorus4D ∧
      (∀ p : attachingRegion,
        F_base (handleToEuc4 (⟨u_k + td.r_i • (p.1.1 : Euc 2), by
          rw [mem_closedBall_zero_iff]
          have hhalf := (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).half j_src
          calc ‖u_k + td.r_i • (p.1.1 : Euc 2)‖ ≤ ‖u_k‖ + ‖td.r_i • (p.1.1 : Euc 2)‖ := norm_add_le _ _
            _ = ‖u_k‖ + td.r_i := by rw [norm_smul, Real.norm_of_nonneg td.hr0.le,
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := by linarith [td.hr_max, (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax_pos j_src]⟩,
          p.1.2)) =
        torusMap (torusThickMap
          (seamParam ⟨p.1.1.1, p.2⟩).1.1.1
          (seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1)) ∧
      (∀ p : attachingRegion, torusMap (torusBasisAMap p) = T.torusMap (torusBasisAMap p)) ∧
      (∀ p : attachingRegion, torusMap (torusBasisBMap p) = T.torusMap (torusBasisBMap p)) ∧
      (torusMap '' modelPuncturedTorus4D ⊆
        td.tubeCompact ∪
        (T.torusMap '' {z ∈ swarmFullThickTorus4D |
          (∀ q w : Euc 2, ‖q‖ < td.r_i → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) ∧
          (∀ q w : Euc 2, ‖q‖ < 7 / 16 → ‖w‖ ≤ 1 → z = torusChordMap (euc2ProdToEuc4 (q, w)) → ‖w‖ ≤ ρ_k)})) ∧
      (∀ u v : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        (let p := td.φ_euc (tubeNeck4D 1 1 td.wScale (euc2ProdToEuc4 (u, (ρ_k / td.ρ_i) • v)))
         directV4StripMap Qv l Φ p) ∈ td.tubeCompact) ∧
      (torusMap '' modelPuncturedTorus4D ⊆
        ((fun w : Euc4 =>
          directV4StripMap Qv l Φ (td.φ_euc (tubeNeck4D 1 1 td.wScale
            (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, (ρ_k / td.ρ_i) • (euc4ToEuc2Prod w).2))))) ''
          {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧
            ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) ∪
        (T.torusMap '' {z ∈ swarmFullThickTorus4D |
          (∀ q w : Euc 2, ‖q‖ < td.r_i → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) ∧
          (∀ q w : Euc 2, ‖q‖ < 7 / 16 → ‖w‖ ≤ 1 → z = torusChordMap (euc2ProdToEuc4 (q, w)) → ‖w‖ ≤ ρ_k)})) ∧
      (∀ u v : Euc 2, 127 / 512 < ‖u‖ → ‖u‖ < 65 / 256 → ‖v‖ < 9 / 8 →
        torusChordMap (euc2ProdToEuc4 (u, v)) ∈ torusOpenDom ∧
        torusMap (torusChordMap (euc2ProdToEuc4 (u, v))) =
          F_base (euc2ProdToEuc4 (u_k + td.r_i • directV4InnerRadial td.b_q u, v))) := by
  intro F_base T u_k
  let letE := directV4StripMap Qv l Φ
  let letΩ := directV4StripDom ε R_E
  let lam : ℝ := ρ_k / td.ρ_i
  have hlam0 : 0 < lam := div_pos hρk0 td.hρ0
  have hlam_half : lam ≤ 1 / 2 := (div_le_iff₀ td.hρ0).mpr (by linarith)
  let scaleV : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (lam • euc4SndCLM))
  let scaleVInv : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (lam⁻¹ • euc4SndCLM))
  have hsc_bij : Function.Bijective scaleV :=
    ⟨Function.LeftInverse.injective (g := scaleVInv) fun w => by
        change euc2ProdToEuc4
          ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, lam • (euc4ToEuc2Prod w).2))).1,
           lam⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, lam • (euc4ToEuc2Prod w).2))).2) = w
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul,
          euc2ProdToEuc4_euc4ToEuc2Prod],
     Function.RightInverse.surjective (g := scaleVInv) fun w => by
        change euc2ProdToEuc4
          ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, lam⁻¹ • (euc4ToEuc2Prod w).2))).1,
           lam • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, lam⁻¹ • (euc4ToEuc2Prod w).2))).2) = w
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul,
          euc2ProdToEuc4_euc4ToEuc2Prod]⟩
  obtain ⟨hUn_open, htn_cd, htn_bij, htn_inj⟩ :=
    directV4_tubeNeck4D_ext_inj_and_bij td.hw0 td.hw_max td.hρ0 td.hρ8 td.hw_eq
  let U_neck : Set Euc4 :=
    {z : Euc4 | 15 / 32 < ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 33 / 32 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  let U_tΩ : Set Euc4 := td.U_tube ∩ td.φ_euc ⁻¹' letΩ
  have hUtΩ_open : IsOpen U_tΩ := td.hφ_cd.continuousOn.isOpen_inter_preimage td.hUt_open hΩ_open
  let U_nΩ : Set Euc4 := U_neck ∩ tubeNeck4D 1 1 td.wScale ⁻¹' U_tΩ
  have hUnΩ_open : IsOpen U_nΩ := htn_cd.continuousOn.isOpen_inter_preimage hUn_open hUtΩ_open
  let U_psi : Set Euc4 := scaleV ⁻¹' U_nΩ
  have hUpsi_open : IsOpen U_psi := hUnΩ_open.preimage scaleV.continuous
  let ψ_tube : Euc4 → M := fun w => letE (td.φ_euc (tubeNeck4D 1 1 td.wScale (scaleV w)))
  have hsc_uv : ∀ u v : Euc 2, scaleV (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, lam • v) := fun u v => by
    change euc2ProdToEuc4
      ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1,
       lam • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2) = euc2ProdToEuc4 (u, lam • v)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hUpsi_sub : ∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
      euc2ProdToEuc4 (u, v) ∈ U_psi := fun u v h1 h2 h3 => by
    have hvn : ‖lam • v‖ ≤ 9 / 16 := by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith
    change scaleV (euc2ProdToEuc4 (u, v)) ∈ U_nΩ
    rw [hsc_uv]
    refine ⟨⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith,
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith⟩,
            td.hTube_in _ (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1)
              (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h2)
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith), ?_⟩
    have hm := td.hBox_mem (euc2ProdToEuc4 (u, lam • v))
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h2)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    change ‖(euc4ToEuc2Prod _).1‖ < R_E ∧ (euc4ToEuc2Prod _).2 0 ∈ Set.Ioo (-ε) (1 + ε) ∧
      |(euc4ToEuc2Prod _).2 1| < ε
    exact ⟨hm.2.1, ⟨by linarith [hε, hm.2.2.1.1], by linarith [hε, hm.2.2.1.2]⟩,
      by linarith [hε, hm.2.2.2]⟩
  have hψ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ_tube U_psi :=
    hE_cd.contMDiffOn.comp
      ((td.hφ_cd.comp (htn_cd.comp scaleV.contDiff.contDiffOn fun _ hw => hw.1)
        fun _ hw => hw.2.1).contMDiffOn)
      fun _ hw => hw.2.2
  have hψ_bij : ∀ w ∈ U_psi, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ_tube w) ∘ ψ_tube) w) := by
    intro w hw
    let fE : Euc4 → Euc4 := chartAt Euc4 (ψ_tube w) ∘ letE
    have hd_E : DifferentiableAt ℝ fE (td.φ_euc (tubeNeck4D 1 1 td.wScale (scaleV w))) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp _ hE_cd.contMDiffAt)).differentiableAt (by simp)
    have hd_φ : DifferentiableAt ℝ td.φ_euc (tubeNeck4D 1 1 td.wScale (scaleV w)) :=
      (td.hφ_cd.contDiffAt (td.hUt_open.mem_nhds hw.2.1)).differentiableAt (by simp)
    have hd_t : DifferentiableAt ℝ (tubeNeck4D 1 1 td.wScale) (scaleV w) :=
      (htn_cd.contDiffAt (hUn_open.mem_nhds hw.1)).differentiableAt (by simp)
    have hfd_top := fderiv_comp w (hd_E.comp _ hd_φ) (hd_t.comp w scaleV.differentiableAt)
    have hfd_1 := fderiv_comp (tubeNeck4D 1 1 td.wScale (scaleV w)) hd_E hd_φ
    have hfd_2 := fderiv_comp w hd_t scaleV.differentiableAt
    have heq_fd : fderiv ℝ (chartAt Euc4 (ψ_tube w) ∘ ψ_tube) w =
        ((fderiv ℝ fE (td.φ_euc (tubeNeck4D 1 1 td.wScale (scaleV w)))).comp
          (fderiv ℝ td.φ_euc (tubeNeck4D 1 1 td.wScale (scaleV w)))).comp
        ((fderiv ℝ (tubeNeck4D 1 1 td.wScale) (scaleV w)).comp scaleV) := by
      change fderiv ℝ ((fE ∘ td.φ_euc) ∘ (tubeNeck4D 1 1 td.wScale ∘ scaleV)) w = _
      rw [hfd_top]
      dsimp only [Function.comp_apply]
      rw [hfd_1, hfd_2, scaleV.fderiv]
    rw [heq_fd]
    exact ((hE_bij _ hw.2.2).comp (td.hφ_bij _ hw.2.1)).comp ((htn_bij _ hw.1).comp hsc_bij)
  have hψ_inj : Set.InjOn ψ_tube U_psi := fun w₁ hw₁ w₂ hw₂ hEq =>
    hsc_bij.1 (htn_inj hw₁.1 hw₂.1 (td.hφ_inj hw₁.2.1 hw₂.2.1 (hE_inj hw₁.2.2 hw₂.2.2 hEq)))
  have hρk_eq : ∀ v : Euc 2, td.ρ_i • (lam • v) = ρ_k • v := fun v => by
    rw [smul_smul]; dsimp only [lam]; rw [mul_div_cancel₀ _ td.hρ0.ne']
  have hψ_start : ∀ u v : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ 129 / 128 → ‖v‖ ≤ 9 / 8 →
      ψ_tube (euc2ProdToEuc4 (u, v)) = F_base (euc2ProdToEuc4 (u_k + td.r_i • u, v)) := by
    intro u v h1 h2 h3
    have hvn : ‖lam • v‖ ≤ 9 / 8 := by rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith
    dsimp only [ψ_tube, letE, directV4StripMap]; rw [hsc_uv, td.hStart_eq u (lam • v) h1 h2 hvn, hρk_eq]
    have hnorm_in : ‖u_k + td.r_i • u‖ ≤ a_k := by
      have htri := norm_add_le u_k (td.r_i • u)
      rw [norm_smul, Real.norm_of_nonneg td.hr0.le] at htri
      nlinarith [td.hr_max, td.hr0,
        (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax_pos j_src]
    dsimp only [F_base, Function.comp_apply]
    rw [preparedThinMap_product_eq_v3,
      thinNormalScale_eq_rho (by linarith) (by linarith)]
  have hψ_end : ∀ u v : Euc 2, 63 / 128 ≤ ‖u‖ → ‖u‖ ≤ 65 / 128 → ‖v‖ ≤ 9 / 8 →
      ψ_tube (euc2ProdToEuc4 (u, v)) =
        T.torusMap (torusChordMap (euc2ProdToEuc4
          (td.r_i • tgReflX2D td.b_q (((3 / 2 - ‖u‖) * ‖u‖⁻¹) • u), ρ_k • v))) := by
    intro u v h1 h2 h3
    have hvn : ‖lam • v‖ ≤ 9 / 8 := by rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith
    dsimp only [ψ_tube, letE, directV4StripMap]; rw [hsc_uv, td.hEnd_eq u (lam • v) h1 h2 hvn, hρk_eq]
  have hψ_disj_end_near : ∀ u v u_e w_e : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      td.r_i ≤ ‖u_e‖ → ‖u_e‖ ≤ r_H / 2 → ‖w_e‖ ≤ ρ_k →
      ψ_tube (euc2ProdToEuc4 (u, v)) ≠ T.torusMap (torusChordMap (euc2ProdToEuc4 (u_e, w_e))) := by
    intro u v u_e w_e h1 h2 h3 h4 h5 h6
    have hvn : ‖lam • v‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith
    dsimp only [ψ_tube, letE]; rw [hsc_uv]
    exact td.hDisj_end_near u (lam • v) u_e w_e h1 h2 hvn h4 h5 (by linarith [td.hρ0])
  have hψ_disj_end_far : ∀ u v : Euc 2, 1 / 2 < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∀ z ∈ swarmFullThickTorus4D,
        (∀ q w : Euc 2, ‖q‖ < r_H / 2 → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) →
        ψ_tube (euc2ProdToEuc4 (u, v)) ≠ T.torusMap z := by
    intro u v h1 h2 h3 z hz hfar hEq
    have hvn : ‖lam • v‖ ≤ 9 / 8 := by rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith
    dsimp only [ψ_tube, letE, directV4StripMap] at hEq; rw [hsc_uv] at hEq
    exact td.hBox_disj_Z (euc2ProdToEuc4 (u, lam • v))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hvn)
      (hEq ▸ hFar_sub_Z ⟨z, ⟨hz, hfar⟩, rfl⟩)
  have hu_k_in : ‖u_k‖ + td.r_i < 1 := by
    linarith [td.hr_max,
      (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).half j_src,
      (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).radiusMax_pos j_src]
  obtain ⟨torusMap, torusOpenDom, seamParam, ho, hcd, hbij, hdom, hinj, hglue, hbA, hbB, hsub, hcol⟩ :=
    directV4_glue_tube_onto_parTorus Qv hLift l td.b_q td.sgnV1 hα16 hρp0 hρp32
      td.hr0 td.hr8 hrH_le td.hr_rH hρk0 (by linarith [td.hρ8]) hu_k_in
      hUpsi_open hUpsi_sub hψ_cd hψ_bij hψ_inj hψ_start hψ_end hψ_disj_end_near hψ_disj_end_far
  have hmem_cpt : ∀ u v : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      letE (td.φ_euc (tubeNeck4D 1 1 td.wScale (euc2ProdToEuc4 (u, lam • v)))) ∈ td.tubeCompact :=
    fun u v h1 h2 h3 =>
      ⟨euc2ProdToEuc4 (u, lam • v), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1,
        by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h2,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith⟩, rfl⟩
  have hsub_cpt : torusMap '' modelPuncturedTorus4D ⊆
      td.tubeCompact ∪ (T.torusMap '' {z ∈ swarmFullThickTorus4D |
        (∀ q w : Euc 2, ‖q‖ < td.r_i → ‖w‖ ≤ 1 → z ≠ torusChordMap (euc2ProdToEuc4 (q, w))) ∧
        (∀ q w : Euc 2, ‖q‖ < 7 / 16 → ‖w‖ ≤ 1 → z = torusChordMap (euc2ProdToEuc4 (q, w)) → ‖w‖ ≤ ρ_k)}) := by
    intro y hy
    rcases hsub hy with ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩ | hT
    · left
      have hsc_eq : scaleV w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, lam • (euc4ToEuc2Prod w).2) := rfl
      dsimp only [ψ_tube]; rw [hsc_eq]
      exact hmem_cpt _ _ hw1 hw2 hw3
    · exact Or.inr hT
  refine ⟨torusMap, torusOpenDom, seamParam, ho, hcd, hbij, hdom, hinj, hglue, hbA, hbB,
    hsub_cpt, hmem_cpt, hsub, hcol⟩

/-- **Control Diameter of `td.tubeCompact ∪ T.torusMap '' swarmFullThickTorus4D`**:
Every pair of points is linked by a 3-step chain at `stage4PieceRadius_A3 η ≤ chainControlRadius (stage4LoopFillRadius_A3 η) 3`! -/
theorem directV4_tube_union_parTorus_small
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    {l k : Qv.Q.S.κ}
    {j_src : Fin (Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k).g}
    {α ρ_par : ℝ} {hα16 : |α| ≤ 1 / 16} {hρp0 : 0 < ρ_par} {hρp32 : ρ_par ≤ 1 / 32}
    {Φ : Euc 2 ≃ₜ Euc 2} {ε R_E r_H : ℝ} {Z_tube : Set M}
    (td : DirectV4SingleTubeData Qv hLift l k j_src α ρ_par hα16 hρp0 hρp32 Φ ε R_E r_H Z_tube)
    (hStrip_d2 : ∀ s : Euc 2, s 0 ∈ Set.Icc (-(ε / 2)) (1 + ε / 2) → |s 1| ≤ ε / 2 → ‖Φ s‖ ≤ 1)
    (hMeet : (Set.range (Qv.Q.S.whitney l).core ∩
      ((swarmLiftParTorus Qv hLift l (!td.sgnV1) hα16 hρp0 hρp32).torusMap ''
        swarmFullThickTorus4D)).Nonempty) :
    HasControlDiameter r (stage4LoopFillRadius_A3 η)
      (td.tubeCompact ∪
        (swarmLiftParTorus Qv hLift l (!td.sgnV1) hα16 hρp0 hρp32).torusMap ''
          swarmFullThickTorus4D) := by
  let δ3 := chainControlRadius (stage4LoopFillRadius_A3 η) 3 (by omega)
  have hle : ∀ t : HalfLine, stage4PieceRadius_A3 η t ≤ δ3 t := fun t =>
    chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η) (by omega) (by omega) (by omega) t
  let W_core := Set.range (Qv.Q.S.whitney l).core
  let T_img := (swarmLiftParTorus Qv hLift l (!td.sgnV1) hα16 hρp0 hρp32).torusMap ''
    swarmFullThickTorus4D
  have hW_small : HasControlDiameter r δ3 W_core :=
    (hasControlDiameter_mono_radius hle (Qv.Q.S.whitney_small l)).mono
      (Qv.Q.S.whitney l).range_core_subset
  have hT_small : HasControlDiameter r δ3 T_img :=
    hasControlDiameter_mono_radius hle
      (swarmLiftParTorus Qv hLift l (!td.sgnV1) hα16 hρp0 hρp32).small
  obtain ⟨q₀, hqW, hqT⟩ := hMeet
  have hhop : ∀ x ∈ td.tubeCompact ∪ T_img,
      ∃ a ∈ W_core, dist (r x) (r a) < δ3 (r x) ∧ dist (r a) (r x) < δ3 (r a) := by
    rintro x (⟨z, ⟨h1, h2, h3⟩, rfl⟩ | hxT)
    · have hm := td.hBox_mem z (by linarith) (by linarith) (by linarith)
      have hc := td.hBox_r_close z h1 h2 h3
      let p := td.φ_euc (tubeNeck4D 1 1 td.wScale z)
      let y_d : ClosedD2 := ⟨Φ (euc4SndCLM p), mem_closedBall_zero_iff.mpr (hStrip_d2 _ hm.2.2.1 hm.2.2.2)⟩
      have ha_mem : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (Φ (euc4SndCLM p), 0)) ∈ W_core :=
        ⟨y_d, ((Qv.Q.S.whitney l).extMap_eq (y_d, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
      exact ⟨_, ha_mem, lt_of_lt_of_le hc.1 (hle _), lt_of_lt_of_le hc.2 (hle _)⟩
    · exact ⟨q₀, hqW, hT_small x hxT q₀ hqT, hT_small q₀ hqT x hxT⟩
  refine hasControlDiameter_of_chain (N := 3) (by omega) fun x hx y hy => ?_
  obtain ⟨ax, haxW, hxa, _⟩ := hhop x hx
  obtain ⟨ay, hayW, _, hay⟩ := hhop y hy
  refine ⟨![x, ax, ay, y], rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact hxa
  · exact hW_small ax haxW ay hayW
  · exact hay

end SingleTubeInStrip

#print axioms directV4_invFunOn_smooth
#print axioms directV4_tubeNeck4D_ext_inj_and_bij
#print axioms directV4_exists_strip_chart
#print axioms directV4_kept_handle_inj_and_regular
#print axioms directV4_normal_thin_subset_avoids_closed
#print axioms directV4_exists_single_tube_in_strip
#print axioms directV4_scale_and_glue_tube
#print axioms directV4_tube_union_parTorus_small

end Poincare4DModern.Core
