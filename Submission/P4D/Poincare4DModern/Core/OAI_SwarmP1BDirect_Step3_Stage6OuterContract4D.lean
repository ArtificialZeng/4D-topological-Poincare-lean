import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_OAICapBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AsymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4B3b: Outlet-Cap Polar Reparam & Stage-6 Outer Contraction

1. **`p1bStep3_outletCap_reparam_to_polar`**: reparametrizes any `SmoothCap4D` carrying an OAI collar
   germ `Φ ∘ g.chart` into a `SmoothCap4D b` matching `p1bStep3_polarCollarMap η ρ_base sgn ∘ TW`.
2. **`p1bStep3_stage6_outerContract_to_smoothCap`**: contracts any Stage-6 `r₆ : TowerStage .partiallyCapped`
   along external Level-7 caps (handling BOTH empty and nonempty `r₆.surface.sites.sites`!) into a
   literal `SmoothCap4D b` with compact interior core and exact outer-collar exit.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Reparametrizing an External `SmoothCap4D` with OAI Collar Germ -/

section OutletCapReparam

set_option maxHeartbeats 1200000 in
/-- **External `SmoothCap4D` → Polar-Collar `SmoothCap4D` Reparametrization**:
Given ANY `C : SmoothCap4D b_orig` whose `extMap ∘ complexTwoToEuc4CLE_A8` shares the OAI boundary
germ `Φ ∘ g.chart` (e.g. `SwarmLevel4OutletDisk.collar`), reparametrizes `C` into a literal
`SmoothCap4D b` matching `Φ ∘ g.chart ∘ p1bStep3_polarCollarMap η ρ_base sgn ∘ TW`, keeping its
range inside `range C.disc.framing`, its open interior inside `C.openInt`, and splitting cleanly
into a fixed compact core `K_in ⊆ C.openInt` and the exact outer collar `1 - η / 8 ≤ ‖p.1‖ < 1`. -/
theorem p1bStep3_outletCap_reparam_to_polar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_orig : FramedDiskBoundary M K}
    (C : SmoothCap4D b_orig) (g : FramedCircle)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W) (hΦ_inj : InjOn Φ W) (hgW : g.support ⊆ W)
    (hCollar : (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ g.chart))
    (hC_disj_g : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Φ '' g.support))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ (K_in : Set M) (ρ_max : ℝ),
      IsCompact K_in ∧ K_in ⊆ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      0 < ρ_max ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C' : SmoothCap4D b,
            Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
            C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
              C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
            ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
              C'.disc.framing p ∈ K_in ∨
              (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                C'.disc.framing p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) := by
  classical
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨V_col, hVcol_nhds, hVcol_eq⟩ := Filter.eventually_iff_exists_mem.mp hCollar
  obtain ⟨V_col', hVcol'_open, hVcol'_sub, hVcol'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVcol_nhds
  have hVcol'_agree : ∀ w ∈ V_col', C.disc.extMap (complexTwoToEuc4CLE_A8 w) = Φ (g.chart w) :=
    fun w hw => hVcol_eq w (hVcol'_mem hw)
  let V₀ : Set complexTwoSpace := V_col' ∩ (e_g.source ∩ g.chart ⁻¹' W)
  have hV₀_open : IsOpen V₀ :=
    hVcol'_open.inter ((hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hWo)
  have hV₀_sub : attachingCircle ⊆ V₀ := fun w hw => ⟨hVcol'_sub hw, hg_src hw, hgW ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV₀_open hV₀_sub
  let ε_g : ℝ := min (ε₀ / 4) (η / 32)
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (by positivity)
  have hεg_lt : ε_g < η / 16 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hball_V₀ : ∀ w : complexTwoSpace, |‖w.1‖ - 1| < 2 * ε_g → ‖w.2‖ < 2 * ε_g → w ∈ V₀ := by
    intro w h1 h2
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection w.1
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₀_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    have hlt0 : 2 * ε_g < ε₀ := by have : ε_g ≤ ε₀ / 4 := min_le_left _ _; linarith
    exact max_lt (h1.trans hlt0) (h2.trans hlt0)
  let K_in : Set M := C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - ε_g / 2}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - ε_g / 2} :=
      isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
    exact hcl.isCompact.image C.disc.framing.continuous
  have hKin_sub : K_in ⊆ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    have hple : ‖(p.1 : Euc2)‖ ≤ 1 - ε_g / 2 := hp
    exact ⟨p, mem_ball_zero_iff.mpr (by linarith [hple, hεg_pos]), rfl⟩
  have hΦ_cont_V₀ : ContinuousOn (Φ ∘ g.chart) V₀ := by
    intro w hw
    have hev : (Φ ∘ g.chart) =ᶠ[𝓝 w] (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) :=
      Filter.eventually_of_mem (hVcol'_open.mem_nhds hw.1) fun y hy => (hVcol'_agree y hy).symm
    exact ((C.disc.contMDiff_extMap.continuous.comp complexTwoToEuc4CLE_A8.continuous).continuousAt.congr
      hev.symm).continuousWithinAt
  have hO₂_open : IsOpen (V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ) :=
    hΦ_cont_V₀.isOpen_inter_preimage hV₀_open hKin_cpt.isClosed.isOpen_compl
  have hO₂_sub : attachingCircle ⊆ V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ := fun w hw =>
    ⟨hV₀_sub hw, Set.disjoint_right.mp (hC_disj_g.mono_left hKin_sub) ⟨g.chart w, ⟨w, hw, rfl⟩, rfl⟩⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hO₂_open hO₂_sub
  let ρ_max : ℝ := min (1 / (4 * C_η)) (min (ε_g / 4) (min (1 / 4) (ε₁ / 4)))
  have hρ_max_pos : 0 < ρ_max := by
    dsimp only [ρ_max]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨K_in, ρ_max, hKin_cpt, hKin_sub, hρ_max_pos,
    fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
  have hρC : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base ≤ 1 / (4 * C_η) := le_of_lt (lt_of_lt_of_le hρ_lt (min_le_left _ _))
    have h2 : ρ_base * C_η ≤ (1 / (4 * C_η)) * C_η := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : (1 / (4 * C_η)) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
    linarith
  have hρε : ρ_base < ε_g / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ_base < 1 / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρε1 : ρ_base < ε₁ / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_rad : ρ_base < (1 - η / 2) / 2 := by linarith
  obtain ⟨hU_pol_open, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
  let Q : Euc4 → Euc4 := fun z => complexTwoToEuc4CLE_A8 (baseCoord z)
  let F : Euc4 → M := C.disc.extMap ∘ Q
  let U_dom : Set Euc4 := {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2}
  have hUdom_open : IsOpen U_dom :=
    isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous))) continuous_const
  have hHandle_sub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, -, rfl⟩
    change |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 3 / 2
    have h1 : |(p.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) (1 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.2.2)
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
  have hQ_reg : ∀ z ∈ U_dom, ContDiffAt ℝ ∞ Q z ∧ Function.Bijective (fderiv ℝ Q z) := by
    intro z hz
    have hv1 : |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2 := by rw [hTW_snd]; exact hz
    have h1 : ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η ρ_base sgn) (TW z) :=
      (hpol_cd _ hv1).contDiffAt (hU_pol_open.mem_nhds hv1)
    have hbc_cd : ContDiffAt ℝ ∞ baseCoord z := h1.comp z hTW_cd.contDiffAt
    have hbc_bij : Function.Bijective (fderiv ℝ baseCoord z) := by
      change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
      rw [fderiv_comp z (h1.differentiableAt (by simp)) (hTW_cd.differentiable (by simp) z)]
      exact (hpol_bij _ hv1).comp (hTW_bij z)
    have hQcd : ContDiffAt ℝ ∞ Q z := complexTwoToEuc4CLE_A8.contDiff.contDiffAt.comp z hbc_cd
    have hQbij : Function.Bijective (fderiv ℝ Q z) := by
      change Function.Bijective (fderiv ℝ (complexTwoToEuc4CLE_A8 ∘ baseCoord) z)
      rw [fderiv_comp z (complexTwoToEuc4CLE_A8.differentiableAt) (hbc_cd.differentiableAt (by simp)),
        ContinuousLinearEquiv.fderiv]
      exact complexTwoToEuc4CLE_A8.bijective.comp hbc_bij
    exact ⟨hQcd, hQbij⟩
  have hQ_handle : ∀ p : StandardHandle, ∃ p' : StandardHandle,
      Q (handleToEuc4 p) = handleToEuc4 p' ∧
      ‖(p'.1 : Euc2)‖ = ‖(baseCoord (handleToEuc4 p)).1‖ ∧
      ‖(p'.1 : Euc2)‖ ≤ ‖(p.1 : Euc2)‖ := by
    intro p
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h1 : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ ‖(p.1 : Euc2)‖ := by
      have h := hbd.1; rw [← hbc_eq, hTW_norm] at h; simpa [handleToEuc4] using h
    have h2 : ‖(baseCoord (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by rw [hbc_eq]; exact hbd.2.1
    let u' : ClosedD2 := ⟨complexToEuc2CLE_A8 (baseCoord (handleToEuc4 p)).1, by
      rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm]
      exact h1.trans (mem_closedBall_zero_iff.mp p.1.2)⟩
    let v' : ClosedD2 := ⟨complexToEuc2CLE_A8 (baseCoord (handleToEuc4 p)).2, by
      rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm]; linarith⟩
    refine ⟨(u', v'), ?_, by simp [u', complexToEuc2CLE_A8_norm], by simp [u', complexToEuc2CLE_A8_norm, h1]⟩
    rfl
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_open hHandle_sub
      (fun z hz => C.disc.contMDiff_extMap.contMDiffAt.comp z (hQ_reg z hz).1.contMDiffAt |>.contMDiffWithinAt)
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
      rfl
    rw [hev.fderiv_eq]
    obtain ⟨p', hp', -, -⟩ := hQ_handle p
    let e := chartAt Euc4 (C.disc.extMap (handleToEuc4 p'))
    have hcd1 : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (handleToEuc4 p') :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ C.disc.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (Q (handleToEuc4 p))) ∘ C.disc.extMap) ∘ Q)
      (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) (by rw [hp']; exact hcd1.differentiableAt (by simp))
        ((hQ_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).1.differentiableAt (by simp)), hp']
    exact (C.bij_fderiv p').comp (hQ_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2
  have hE_loc_inj : ∀ p : StandardHandle,
      ∃ V ∈ 𝓝 p, InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) V := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hOuter_V₀ : ∀ p : StandardHandle, 1 - ε_g / 2 ≤ ‖(p.1 : Euc2)‖ →
      baseCoord (handleToEuc4 p) ∈ V₀ ∧
      F (handleToEuc4 p) = Φ (g.chart (baseCoord (handleToEuc4 p))) := by
    intro p hge
    have hbd := p1bStep3_polarCollarMap_ext_bounds hη0 hη1 hρ0 hsgn hεg_pos hεg_lt hρε
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith))
      (by rw [hTW_snd]; simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num))
    have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h3 := hbd.2.2 (by rw [hTW_norm]; simpa [handleToEuc4] using hge)
    have hwV₀ : baseCoord (handleToEuc4 p) ∈ V₀ := hball_V₀ _ (by simpa [hbc_eq] using h3.1)
      (by simpa [hbc_eq] using h3.2)
    exact ⟨hwV₀, hVcol'_agree _ hwV₀.1⟩
  have hBdy_O₂ : ∀ q : attachingRegion, baseCoord (handleToEuc4 q.1) ∈ V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ := by
    intro q
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.1.2)
      (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2)
    have hu1 : ‖(euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1‖ = 1 := by
      rw [hTW_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
    have hbc_eq : baseCoord (handleToEuc4 q.1) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1, (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h1 : |‖(baseCoord (handleToEuc4 q.1)).1‖ - 1| ≤ ρ_base := by rw [hbc_eq]; exact hbd.2.2 hu1
    have h2 : ‖(baseCoord (handleToEuc4 q.1)).2‖ ≤ 2 * ρ_base := by rw [hbc_eq]; exact hbd.2.1
    have hrad1 : ‖(radialDirection (baseCoord (handleToEuc4 q.1)).1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist (baseCoord (handleToEuc4 q.1)).1 (radialDirection (baseCoord (handleToEuc4 q.1)).1).val =
        |‖(baseCoord (handleToEuc4 q.1)).1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection (baseCoord (handleToEuc4 q.1)).1
      have hsub : (baseCoord (handleToEuc4 q.1)).1 - (radialDirection (baseCoord (handleToEuc4 q.1)).1).val =
          (‖(baseCoord (handleToEuc4 q.1)).1‖ - 1) • (radialDirection (baseCoord (handleToEuc4 q.1)).1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₁_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection (baseCoord (handleToEuc4 q.1)).1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    exact max_lt (by linarith) (by linarith)
  have hRng_sub : ∀ p : StandardHandle, E_glob (handleToEuc4 p) ∈ Set.range C.disc.framing := by
    intro p; rw [hE_eq p]
    obtain ⟨p', hp', -, -⟩ := hQ_handle p
    exact ⟨p', by rw [← C.disc.extMap_eq p']; exact congrArg C.disc.extMap hp'.symm⟩
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq p.1, hb_eq p]
        exact (hOuter_V₀ p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).2
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact hRng_sub p)
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  have hopen_sub : D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    obtain ⟨p', hp', -, hle⟩ := hQ_handle p
    exact ⟨p', mem_ball_zero_iff.mpr (lt_of_le_of_lt hle (mem_ball_zero_iff.mp hp)),
      by rw [← C.disc.extMap_eq p']; exact congrArg C.disc.extMap hp'.symm⟩
  have hopen_disj : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hEq' : E_glob (handleToEuc4 p) = b.map q := hEq.symm
    rw [hE_eq p, hb_eq q] at hEq'
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - ε_g / 2
    · obtain ⟨p', hp', -, hle⟩ := hQ_handle p
      have hmem : F (handleToEuc4 p) ∈ K_in :=
        ⟨p', le_trans hle hlt.le, by rw [← C.disc.extMap_eq p']; exact congrArg C.disc.extMap hp'.symm⟩
      exact (hBdy_O₂ q).2 (show Φ (g.chart (baseCoord (handleToEuc4 q.1))) ∈ K_in from hEq' ▸ hmem)
    · push Not at hlt
      have hp_out := hOuter_V₀ p hlt
      have hq_out := hOuter_V₀ q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith)
      change F (handleToEuc4 p) = _ at hEq'
      rw [hp_out.2] at hEq'
      have h1 := hΦ_inj hp_out.1.2.2 hq_out.1.2.2 hEq'
      have h2 := e_g.injOn hp_out.1.2.1 hq_out.1.2.1 (by rw [congrFun hg_eq, congrFun hg_eq]; exact h1)
      have hp2 : |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 3 / 2 := by
        rw [hTW_snd]
        have hle1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hle2 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)
        linarith
      have hq2 : |(euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2 1| ≤ 3 / 2 := by
        rw [hTW_snd]
        have hle1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2
        have hle2 : |(euc4ToEuc2Prod (handleToEuc4 q.1)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 q.1)).2 (1 : Fin 2)
        linarith
      have h3 := hpol_inj hp2 hq2 h2
      have h4 : p = q.1 := isEmbedding_handleToEuc4.injective (hTW_inj h3)
      have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [h4, heq1] at hlt1; exact lt_irrefl 1 hlt1
  refine ⟨⟨D, hE_bij, hopen_disj⟩, by rintro _ ⟨p, rfl⟩; exact hRng_sub p, hopen_sub, fun p hp => ?_⟩
  change E_glob (handleToEuc4 p) ∈ K_in ∨
      (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        E_glob (handleToEuc4 p) = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))))
  rw [hE_eq p]
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - ε_g / 2
  · obtain ⟨p', hp', -, hle⟩ := hQ_handle p
    exact Or.inl ⟨p', le_trans hle hlt.le, by rw [← C.disc.extMap_eq p']; exact congrArg C.disc.extMap hp'.symm⟩
  · push Not at hlt
    exact Or.inr ⟨by linarith, (hOuter_V₀ p hlt).2⟩

end OutletCapReparam

/-! ## Section 2 — Stage-6 Outer Contraction (`p1bStep3_stage6_outerContract_to_smoothCap`) -/

section Stage6OuterContract

set_option maxHeartbeats 1200000 in
/-- **Stage-6 Outer Contraction to `SmoothCap4D b`**:
Given `r₆ : TowerStage .partiallyCapped`, open `U_box ⊆ W` with `r₆.interiorSupport ⊆ U_box`,
open `V_amb ⊆ M` containing `Φ '' (r₆.surface.image \ r₆.surface.attachingBoundary.support)` disjoint
from `K`, and external caps `C_out o` on every `o : r₆.Outlet` with OAI collar germ and open interior
avoiding `Φ '' r₆.surface.image`, contracts `r₆` along its `.second` side (`asymmetricContractSurfaceStageB`
when `Nonempty`, or `p1bStep3_stage6_innerContract` when empty!) into a literal `SmoothCap4D b`! -/
theorem p1bStep3_stage6_outerContract_to_smoothCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    {V_amb : Set M} (hVamb_o : IsOpen V_amb)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hVamb_sub : Φ '' (r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ))) ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    {b_out : r₆.Outlet → FramedDiskBoundary M K}
    (C_out : ∀ o : r₆.Outlet, SmoothCap4D (b_out o))
    (hOut_collar : ∀ o : r₆.Outlet,
      ((C_out o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ (r₆.outletCircle o).chart))
    (hOut_disj : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Φ '' r₆.surface.image)) :
    ∃ (K_in_box : Set complexTwoSpace) (K_ext : Set M) (ρ_max : ℝ),
      IsCompact K_in_box ∧ K_in_box ⊆ U_box ∧
      IsCompact K_ext ∧ K_ext ⊆ (⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      0 < ρ_max ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (r₆.surface.attachingBoundary.chart
              (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C : SmoothCap4D b,
            Set.range C.disc.framing ⊆
              Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ∪
                Φ '' K_in_box ∪ (⋃ o : r₆.Outlet, Set.range (C_out o).disc.framing) ∪ V_amb ∧
            (∀ y ∈ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2},
              y ∈ Φ '' K_in_box ∪ K_ext ∪ V_amb ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                y = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) := by
  classical
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ := p1bStep3_oaiStage_to_smoothModelSurface r₆.surface hne
      hWo hΦ_cd hΦ_bij hΦ_inj (subset_union_left.trans hr₆_W) hW_K hη0 hη1 hη_sites
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    obtain ⟨hKs_cpt, hKs_sub, _⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    have hOV_open : IsOpen (W ∩ Φ ⁻¹' V_amb) :=
      hΦ_cd.continuousOn.isOpen_inter_preimage hWo hVamb_o
    have hOV_sub : r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' V_amb := by
      rintro x hx
      rcases hx with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact ⟨(subset_union_left.trans hr₆_W) ⟨s, hKs_sub hs, rfl⟩,
        hVamb_sub ⟨r₆.surface.chart (s, 0), ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩⟩
    obtain ⟨ρ_V, hρV_pos, hρV_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
        hKs_cpt hKs_sub hOV_open hOV_sub
    let η_c : ℝ := min (1 / 4 : ℝ) (min (ρ_tube / 2) (4 * ρ_V))
    have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hηc1 : η_c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηc_V : η_c ≤ 4 * ρ_V := (min_le_right _ _).trans (min_le_right _ _)
    have hOut_supp_sub : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ r₆.surface.image := by
      intro o
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
      have h1 := r₆.surface.outgoingBoundary_eq o.1
      rw [TowerStage.outletCircle, h1]
      have hrot : r₆.surface.outletRotation o.1 = 1 := r₆.freeFactorUntwisted o.1 o.2
      rw [hrot]; simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
      let θw : unitCircle := ⟨w.1, mem_sphere_zero_iff_norm.mpr hw1⟩
      have hrad_eq : radialDirection w.1 = θw := by
        apply Subtype.ext
        have hsc := scale_radialDirection w.1
        rw [hw1, one_smul] at hsc; exact hsc
      refine ⟨r₆.surface.sites.torusInclusion o.1.1 (o.1.2.coordinateCircle θw),
        r₆.surface.sites.torus_mem_surface o.1.1.2 _
          (axes_subset_puncturedTorus (coordinateCircle_axes o.1.2 θw)), ?_⟩
      change r₆.surface.chart (r₆.surface.sites.torusInclusion o.1.1 (o.1.2.coordinateCircle θw), 0) = _
      congr 1; apply Prod.ext
      · simp only [TorusFactor.outletCoordinates, TorusFactor.coordinateCircle, hrad_eq, hw2,
          Complex.zero_re, circleParam_zero, Prod.map_apply]
      · simp only [TorusFactor.outletCoordinates, hw1, sub_self, hw2, Complex.zero_im,
          Prod.map_apply, id_eq]
        cases o.1.2 <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;>
          exact (show Complex.equivRealProdCLM.symm (0 : ℝ × ℝ) = 0 from map_zero _).symm
    have hRep_ex : ∀ o : r₆.Outlet, ∃ (K_o : Set M) (ρ_o ρ_sep_o : ℝ),
        IsCompact K_o ∧ K_o ⊆ (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        0 < ρ_o ∧ 0 < ρ_sep_o ∧
        Disjoint K_o (Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o)))) ∧
        ∀ (ρ_c : ℝ), 0 < ρ_c → ρ_c < ρ_o →
          ∀ {b_c : FramedDiskBoundary M K} {TW_c : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW_c)
            (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW_c z))
            (_hTW_inj : Function.Injective TW_c)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW_c z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW_c z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_c / 2 → TW_c z = z)
            {sgn_c : ℝ} (_hsgn_c : |sgn_c| = 1),
            (∀ p : attachingRegion,
              b_c.map p = Φ ((r₆.outletCircle o).chart
                (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p.1))))) →
            ∃ C' : SmoothCap4D b_c,
              Set.range C'.disc.framing ⊆ Set.range (C_out o).disc.framing ∧
              C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
                (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
              ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
                C'.disc.framing p ∈ K_o ∨
                (1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  C'.disc.framing p = Φ ((r₆.outletCircle o).chart
                    (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p))))) := fun o => by
      obtain ⟨K_o, ρ_o, hKo_cpt, hKo_sub, hρo_pos, hRep⟩ :=
        p1bStep3_outletCap_reparam_to_polar (C_out o) (r₆.outletCircle o) hWo hΦ_inj
          ((hOut_supp_sub o).trans (subset_union_left.trans hr₆_W)) (hOut_collar o)
          ((hOut_disj o).mono_right (image_mono (hOut_supp_sub o))) hηc0 hηc1
      have hOo_open : IsOpen (W ∩ Φ ⁻¹' K_oᶜ) :=
        hΦ_cd.continuousOn.isOpen_inter_preimage hWo hKo_cpt.isClosed.isOpen_compl
      have hOo_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' K_oᶜ := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨(subset_union_left.trans hr₆_W) ⟨s, hs, rfl⟩,
          Set.disjoint_right.mp ((hOut_disj o).mono_left hKo_sub) ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
      obtain ⟨ρ_sep_o, hρsep_pos, hsep_sub⟩ :=
        p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
          r₆.surface.sites.isCompact_surface Subset.rfl hOo_open hOo_sub
      refine ⟨K_o, ρ_o, ρ_sep_o, hKo_cpt, hKo_sub, hρo_pos, hρsep_pos, ?_, hRep⟩
      rw [Set.disjoint_right]
      rintro _ ⟨y, hy, rfl⟩ hmem
      exact (hsep_sub hy).2 hmem
    choose K_o ρ_o ρ_sep_o hKo_cpt hKo_sub hρo_pos hρsep_pos hKo_disj hRep using hRep_ex
    let _instF : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    let K_ext : Set M := ⋃ o : r₆.Outlet, K_o o
    have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKo_cpt
    have hKext_sub : K_ext ⊆ ⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      iUnion_mono hKo_sub
    let R_all : Finset ℝ :=
      insert ρ_surf (insert ρ_V (insert (4 * δ_pt) (insert (ρ_tube / 2)
        (insert (4 * (1 - η_c / 8)) (insert (1 / (2 * Real.pi))
          ((Finset.univ.image fun o : r₆.Outlet => 8 * ρ_o o) ∪
           (Finset.univ.image fun o : r₆.Outlet => ρ_sep_o o)))))))
    have hRne : R_all.Nonempty := Finset.insert_nonempty _ _
    let ρ_max : ℝ := R_all.min' hRne
    have hρmax_pos : 0 < ρ_max := by
      dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
      · exact hρsurf_pos
      · exact hρV_pos
      · positivity
      · positivity
      · linarith
      · positivity
      · linarith [hρo_pos o]
      · exact hρsep_pos o
    refine ⟨∅, K_ext, ρ_max, isCompact_empty, empty_subset _, hKext_cpt, hKext_sub, hρmax_pos,
      fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
    have hρ_le_surf : ρ_base < ρ_surf :=
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_V : ρ_base < ρ_V :=
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_pt : ρ_base < 4 * δ_pt :=
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_tube : ρ_base < ρ_tube / 2 :=
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_rad : ρ_base < 4 * (1 - η_c / 8) :=
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_pi : ρ_base < 1 / (2 * Real.pi) :=
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_o : ∀ o : r₆.Outlet, ρ_base / 8 < ρ_o o := fun o => by
      have h1 : ρ_base < 8 * ρ_o o := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))))))))
      linarith
    have hρ_le_sep : ∀ o : r₆.Outlet, ρ_base < ρ_sep_o o := fun o =>
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩))))))))
    obtain ⟨e, S₆, hG, hS₆_W, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis, _, _, _⟩ :=
      hSurf ρ_base hρ0 hρ_le_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    let ρ_tor : ℝ := ρ_base / 8
    let lam_tor : ℝ := 2 * Real.pi * ρ_tor
    have hρtor_pos : 0 < ρ_tor := by positivity
    have hlam0 : 0 < lam_tor := by positivity
    have hlam1 : lam_tor ≤ 1 := by
      dsimp only [lam_tor, ρ_tor]
      have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
      linarith
    obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
    let TW_next : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
    obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
      p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    let outOf : Fin S₆.toThickened.genus → r₆.Outlet := fun j =>
      ⟨(e (j.cast hG), .second), Or.inr rfl⟩
    have hOutChart_eq : ∀ j : Fin S₆.toThickened.genus,
        (r₆.outletCircle (outOf j)).chart =
          r₆.surface.chart ∘ r₆.surface.sites.outletChart (e (j.cast hG)).1 .second 1 := fun j => by
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted _ (outOf j).2]
    have hC_B_ex : ∀ j : Fin S₆.toThickened.genus, ∃ CB : SmoothCap4D (S₆.toThickened.basisB j),
        Set.range CB.disc.framing ⊆ Set.range (C_out (outOf j)).disc.framing ∧
        CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ K_o (outOf j) ∪ V_amb ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S₆.toThickened.thickening := by
      intro j
      have hb_match : ∀ p : attachingRegion,
          (S₆.toThickened.basisB j).map p =
            Φ ((r₆.outletCircle (outOf j)).chart
              (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p.1)))) := fun p => by
        have h1 := (hS₆_basis (j.cast hG) η_c hηc0 p).2
        have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
        rw [hcast] at h1
        rw [h1, hOutChart_eq j, Function.comp_apply]
        dsimp only [TW_next, lam_tor, ρ_tor]
        rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
      obtain ⟨CB, hCBrng, _, hCBzone⟩ :=
        hRep (outOf j) ρ_tor hρtor_pos (hρ_le_o (outOf j))
          hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (by rwa [abs_neg]) hb_match
      have hCB_collar_props : ∀ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
          let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p))
          (TorusFactor.second.outletCoordinates w_pol).1 ∈ puncturedTorus ∧
          ρ_tor < ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ < ρ_tube ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ≤ 2 * ρ_V := by
        intro p hge hplt w_pol
        set u_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1
        set v_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2
        have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
        have hu_lt : ‖u_t‖ < 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using hplt
        have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hv0 : |v_t 0| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (0 : Fin 2)
          linarith
        have hv1 : |v_t 1| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)
          linarith
        have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
        have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt.le hv0 hv1 .second
        have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt hv1 .second
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (euc2ProdToEuc4 (u_t, v_t)) := by
          simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hw_eq]
        refine ⟨hδpt .second _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith)),
          hexit, by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith,
          by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith⟩
      refine ⟨CB, hCBrng, ?_, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone p hplt with hKo_mem | ⟨hge, hEq⟩
        · exact Or.inl hKo_mem
        · obtain ⟨ht_mem, _, _, hleV⟩ := hCB_collar_props p hge hplt
          rw [hEq, hOutChart_eq j]
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
          exact Or.inr (hρV_sub ⟨(r₆.surface.sites.torusInclusion (e (j.cast hG)).1
            (TorusFactor.second.outletCoordinates _).1, (TorusFactor.second.outletCoordinates _).2),
            ⟨Or.inr (mem_iUnion₂.mpr ⟨(e (j.cast hG)).1, (e (j.cast hG)).2, _, ht_mem, rfl⟩),
             mem_closedBall_zero_iff.mpr hleV⟩, rfl⟩).2
      · rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ hSmem
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone p hplt with hKo_mem | ⟨hge, hEq⟩
        · have hsub_sep : Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ⊆
              Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o (outOf j)))) :=
            image_mono (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_le_sep (outOf j)]))))
          exact Set.disjoint_left.mp (hKo_disj (outOf j)) hKo_mem (hsub_sep (hS₆_tube hSmem))
        · obtain ⟨ht_mem, hexit, hz_lt, _⟩ := hCB_collar_props p hge hplt
          rw [hEq, hOutChart_eq j] at hSmem
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hSmem
          have hle_tor := hS₆_torNorm (j.cast hG) (TorusFactor.second.outletCoordinates _).1
            (TorusFactor.second.outletCoordinates _).2 ht_mem hSmem hz_lt
          dsimp only [ρ_tor] at hexit
          linarith
    choose C_B hCB_rng hCB_open hCB_disj using hC_B_ex
    have hVamb_tor : ∀ j : Fin S₆.toThickened.genus, S₆.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := fun j => by
      intro y hy
      rcases hS₆_torSub j hy with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      have hwV : w ∈ closedBall (0 : ℂ) (2 * ρ_V) :=
        closedBall_subset_closedBall (by linarith) hw
      exact (hρV_sub ⟨(s, w), ⟨Or.inr hs, hwV⟩, rfl⟩).2
    obtain ⟨C_fin, _, _, _, hCfin_rng, hCfin_open⟩ :=
      asymmetricContractSurfaceStageB S₆ C_B hCB_disj V_amb hVamb_o hVamb_tor hVamb_K
    refine ⟨C_fin, ?_, ?_⟩
    · intro y hy
      rcases hCfin_rng hy with (hTh | hCB) | hV
      · exact Or.inl (Or.inl (Or.inl (hS₆_tube hTh)))
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf j, hCB_rng j hj⟩))
      · exact Or.inr hV
    · intro y hy
      rcases hCfin_open hy with (⟨hTh, hnb⟩ | hCB) | hV
      · rcases hS₆_twoZone y hTh with hInner | ⟨p, hge, hEq⟩
        · rcases hInner with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
          exact Or.inl (Or.inr (hρV_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2)
        · have hplt : ‖(p.1 : Euc2)‖ < 1 := by
            by_contra hnot; push Not at hnot
            have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hnot
            exact hnb ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by rw [hb_eq]; exact hEq.symm⟩
          exact Or.inr ⟨p, hge, hplt, hEq⟩
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        rcases hCB_open j hj with hKo | hV
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf j, hKo⟩)))
        · exact Or.inl (Or.inr hV)
      · exact Or.inl (Or.inr hV)
  · obtain ⟨d, hgerm, hd⟩ := p1bStep3_stage6_innerContract r₆ hUbox_o hUbox_sub
    obtain ⟨K_in, ρ_max0, hKin_cpt, hKin_sub, hρ_pos0, hCap⟩ :=
      p1bStep3_framedDisk_to_smoothCap r₆.surface.attachingBoundary d hWo hΦ_cd hΦ_bij hΦ_inj hW_K
        hUbox_o hUbox_W (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans hr₆_W))
        hUbox_disj_bdy hd hgerm hη0 hη1
    let ρ_max : ℝ := min ρ_max0 ((1 - η / 2) / 4)
    have hρ_pos : 0 < ρ_max := lt_min hρ_pos0 (by linarith)
    refine ⟨K_in, ∅, ρ_max, hKin_cpt, hKin_sub, isCompact_empty, empty_subset _, hρ_pos,
      fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
    have hρ0_lt : ρ_base < ρ_max0 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_rad : ρ_base < (1 - η / 2) / 2 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (by linarith))
    obtain ⟨C, hCrng, hCzone⟩ := hCap ρ_base hρ0 hρ0_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    have hEmpty_sites : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hcol_in_surf : ∀ p : StandardHandle,
        Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) ∈
          Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) := fun p => by
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
        (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
        (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      set w := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))
      have hw_eq : w = p1bStep3_polarCollarMap η ρ_base sgn
          (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
        simp [w, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hw1 : ‖w.1‖ ≤ 1 := by
        have h1 := hbd.1; rw [← hw_eq, hTW_norm] at h1
        exact h1.trans (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      have hw2 : ‖w.2‖ ≤ 2 * ρ_base := by rw [hw_eq]; exact hbd.2.1
      have hpd : w.1 ∈ r₆.surface.sites.puncturedDisk :=
        ⟨mem_closedUnitDisk_iff.mpr hw1, by simp [HandleSites.puncturedPlane, HandleSites.remainingPlane, hEmpty_sites]⟩
      rw [r₆.surface.attachingBoundary_eq]
      exact mem_image_of_mem Φ (mem_image_of_mem r₆.surface.chart
        ⟨r₆.surface.sites.plane_mem_surface hpd, mem_closedBall_zero_iff.mpr hw2⟩)
    refine ⟨C, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      by_cases hp : ‖(p.1 : Euc2)‖ < 1
      · rcases hCzone p hp with hKin | ⟨-, hEq⟩
        · exact Or.inl (Or.inl (Or.inr hKin))
        · rw [hEq]; exact Or.inl (Or.inl (Or.inl (hcol_in_surf p)))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        rw [C.disc.agrees_boundary q, hb_eq q]
        exact Or.inl (Or.inl (Or.inl (hcol_in_surf p)))
    · rintro _ ⟨p, hp, rfl⟩
      have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      rcases hCzone p hplt with hKin | ⟨hge, hEq⟩
      · exact Or.inl (Or.inl (Or.inl hKin))
      · exact Or.inr ⟨p, hge, hplt, hEq⟩

end Stage6OuterContract

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_outletCap_reparam_to_polar
#print axioms Poincare4DModern.Core.p1bStep3_stage6_outerContract_to_smoothCap
