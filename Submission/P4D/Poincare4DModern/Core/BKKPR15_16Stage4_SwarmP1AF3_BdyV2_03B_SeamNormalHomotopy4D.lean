import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Classical
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

section SeamNormalHomotopy

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]


set_option maxHeartbeats 1200000 in
/-- **Reusable Seam Normal-Fiber Homotopy Avoiding BOTH Base and Torus (`bdyV2_seam_normal_homotopy_clear`)**:
At ANY seam point `u_s = u_c + δ_c • α₀` (`(θ_s, φ_s) = seamParam α₀`) where `F(u_s, v) = G(torusThickMap θ_s φ_s v)`
for `‖v‖ ≤ 1`, produces `ε₀ > 0` such that for ALL `0 < ε ≤ ε₀`, there is a continuous homotopy
`H : C(unitInterval × BoundaryS1, M)` connecting `G(torusThickMap θ_s φ_s ((1+ε)•w))` (`t = 0`) to
`F(u_s, (1+ε)•w)` (`t = 1`) that stays inside `U_shell` and avoids **ALL of `K_avoid ∪ F '' K_ret ∪ G '' modelPuncturedTorus4D`**!
Because `d/ds|_{s=0} Φ(u_s, (1+s)•w) = d/ds|_{s=0} torusThickMap θ_s φ_s ((1+s)•w)`, the straight-line
homotopy in `G`-coordinates has BOTH `‖v_G‖ = 1 + ε + o(ε) > 1` AND `‖v_F‖ = 1 + ε + o(ε) > 1`! -/
theorem bdyV2_seam_normal_homotopy_clear
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {A_ret : Set (Euc 2)} (hAret_cpt : IsCompact A_ret)
    (hF_dom : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF)
    (hF_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    {u_s : Euc 2} {θ_s φ_s : BoundaryS1} (hseam : (θ_s, φ_s) ∈ torusPuncturedBdry)
    (hu_s_mem : u_s ∈ A_ret)
    (hmatch : ∀ v : ClosedD2, F (euc2ProdToEuc4 (u_s, v.1)) = G (torusThickMap θ_s.1 φ_s.1 v.1))
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSeam_ok : ∀ w : BoundaryS1, F (euc2ProdToEuc4 (u_s, w.1)) ∉ K_avoid ∧ F (euc2ProdToEuc4 (u_s, w.1)) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ w : BoundaryS1, H (0, w) = G (torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w.1))) ∧
          (∀ w : BoundaryS1, H (1, w) = F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))) ∧
          Disjoint (Set.range H)
            (K_avoid ∪ F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) ∪
              G '' modelPuncturedTorus4D) ∧
          Set.range H ⊆ U_shell := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_F, hrF0, hrF_sub, hrF_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hF_dom hF_cd hF_bij hF_inj
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open hMod_cpt hG_dom hG_cd hG_bij hG_inj
  let V_F : Set Euc4 := Metric.thickening r_F K_ret
  let V_G : Set Euc4 := Metric.thickening r_G modelPuncturedTorus4D
  -- Global canonical transition map `Φ_glob : Euc4 → Euc4` (unique on `V_G` by `hrG_inj`!):
  let Φ_glob : Euc4 → Euc4 := fun z =>
    if h : ∃ y ∈ V_G, G y = F z then Classical.choose h else 0
  have hΦ_glob_eq : ∀ z y, y ∈ V_G → G y = F z → Φ_glob z = y := fun z y hy hEq => by
    have hex : ∃ y' ∈ V_G, G y' = F z := ⟨y, hy, hEq⟩
    dsimp only [Φ_glob]; rw [dite_eq_left hex]
    exact hrG_inj (Classical.choose_spec hex).1 hy ((Classical.choose_spec hex).2.trans hEq.symm)
  -- Local analysis around each `w₀ ∈ BoundaryS1`:
  have hloc : ∀ w₀ : BoundaryS1,
      ∃ (r_w ε_w : ℝ), 0 < r_w ∧ 0 < ε_w ∧
        (∀ w : BoundaryS1, dist w w₀ < r_w → ∀ s : ℝ, 0 < s → s ≤ ε_w →
          ContinuousAt Φ_glob (euc2ProdToEuc4 (u_s, (1 + s) • w.1)) ∧
          Φ_glob (euc2ProdToEuc4 (u_s, (1 + s) • w.1)) ∈ V_G ∧
          G (Φ_glob (euc2ProdToEuc4 (u_s, (1 + s) • w.1))) = F (euc2ProdToEuc4 (u_s, (1 + s) • w.1)) ∧
          ∀ t : unitInterval,
            let zt := (1 - (t : ℝ)) • torusThickMap θ_s.1 φ_s.1 ((1 + s) • w.1) +
              (t : ℝ) • Φ_glob (euc2ProdToEuc4 (u_s, (1 + s) • w.1))
            zt ∈ V_G ∧
            G zt ∉ K_avoid ∧ G zt ∈ U_shell ∧
            G zt ∉ F '' K_ret ∧ G zt ∉ G '' modelPuncturedTorus4D) := by
    intro w₀
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
    have hzF₀_K : zF₀ ∈ K_ret := ⟨(u_s, w₀.1), ⟨hu_s_mem, sphere_subset_closedBall w₀.2⟩, rfl⟩
    have hzF₀_UF : zF₀ ∈ UF := hF_dom hzF₀_K
    have hzG₀_M : zG₀ ∈ modelPuncturedTorus4D := ⟨((θ_s, φ_s), boundaryS1ToD2 w₀), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
    have hzG₀_UG : zG₀ ∈ UG := hG_dom hzG₀_M
    have hFG₀ : F zF₀ = G zG₀ := hmatch (boundaryS1ToD2 w₀)
    have hw₀0 : -4 < w₀.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hw₀1 : -4 < w₀.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hzG₀_dom : zG₀ ∈ r2bTorusUnpackDom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1).1
    let e := chartAt Euc4 (G zG₀)
    have hG0_src : G zG₀ ∈ e.source := mem_chart_source Euc4 (G zG₀)
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G) zG₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hG0_src)).comp zG₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hzG₀_UG)))
    have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) zF₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))).comp zF₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hzF₀_UF)))
    let LG : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) zG₀).toLinearMap (hG_bij zG₀ hzG₀_UG)).toContinuousLinearEquiv
    let LF : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) zF₀).toLinearMap (by simpa [e, hFG₀] using hF_bij zF₀ hzF₀_UF)).toContinuousLinearEquiv
    have hLG_st : HasStrictFDerivAt (e ∘ G) (LG : Euc4 →L[ℝ] Euc4) zG₀ := by
      have : (LG : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) zG₀ := by ext v; rfl
      rw [this]; exact hfG_cd.hasStrictFDerivAt_fderiv (by simp)
    have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) zF₀ := by
      have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) zF₀ := by ext v; rfl
      rw [this]; exact hfF_cd.hasStrictFDerivAt_fderiv (by simp)
    let phG := hfG_cd.toOpenPartialHomeomorph (e ∘ G) hLG_st.hasFDerivAt (by simp)
    let phF := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
    have hzG₀_ph : zG₀ ∈ phG.source := hfG_cd.mem_toOpenPartialHomeomorph_source hLG_st.hasFDerivAt (by simp)
    have hzF₀_ph : zF₀ ∈ phF.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
    let Φ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
    let Ψ : Euc4 → Euc4 := fun z => phF.symm (e (G z))
    have hΦ_cd : ContDiffAt ℝ ∞ Φ zF₀ :=
      ((by rw [hFG₀]; exact hfG_cd.to_localInverse hLG_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phG.symm (e (F zF₀)))).comp zF₀ hfF_cd
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ zG₀ :=
      ((by rw [← hFG₀]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phF.symm (e (G zG₀)))).comp zG₀ hfG_cd
    have hΦ0 : Φ zF₀ = zG₀ := by dsimp only [Φ]; rw [hFG₀]; exact phG.left_inv hzG₀_ph
    have hΨ0 : Ψ zG₀ = zF₀ := by dsimp only [Ψ]; rw [← hFG₀]; exact phF.left_inv hzF₀_ph
    -- Eventual `Φ_glob = Φ` near `zF₀`, and `F (Ψ z) = G z` near `zG₀`:
    have hΦ_ev : ∀ᶠ z in 𝓝 zF₀, z ∈ UF ∧ Φ z ∈ V_G ∧ G (Φ z) = F z ∧ Φ_glob z = Φ z := by
      have h1 : ∀ᶠ z in 𝓝 zF₀, z ∈ UF := hUF_open.mem_nhds hzF₀_UF
      have h2 : ∀ᶠ z in 𝓝 zF₀, F z ∈ e.source :=
        (hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds hzF₀_UF)).preimage_mem_nhds
          (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))
      have h3 : ∀ᶠ z in 𝓝 zF₀, e (F z) ∈ phG.target :=
        hfF_cd.continuousAt.preimage_mem_nhds (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hFG₀]; exact phG.map_source hzG₀_ph))
      have h4 : ∀ᶠ z in 𝓝 zF₀, Φ z ∈ V_G :=
        hΦ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΦ0.symm ▸ Metric.self_subset_thickening hrG0 _ hzG₀_M))
      have h5 : ∀ᶠ z in 𝓝 zF₀, G (Φ z) ∈ e.source :=
        ((hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds (hΦ0.symm ▸ hzG₀_UG))).comp hΦ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change G (Φ zF₀) ∈ e.source; rw [hΦ0]; exact hG0_src))
      filter_upwards [h1, h2, h3, h4, h5] with z h1z h2z h3z h4z h5z
      have hGF : G (Φ z) = F z := e.injOn h5z h2z (phG.right_inv h3z)
      exact ⟨h1z, h4z, hGF, hΦ_glob_eq z (Φ z) h4z hGF⟩
    have hΨ_ev : ∀ᶠ z in 𝓝 zG₀, z ∈ V_G ∧ z ∈ r2bTorusUnpackDom ∧ Ψ z ∈ V_F ∧ F (Ψ z) = G z ∧
        G z ∉ K_avoid ∧ G z ∈ U_shell := by
      have h1 : ∀ᶠ z in 𝓝 zG₀, z ∈ V_G := Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hrG0 _ hzG₀_M)
      have h2 : ∀ᶠ z in 𝓝 zG₀, z ∈ r2bTorusUnpackDom := r2bTorusUnpackDom_isOpen.mem_nhds hzG₀_dom
      have h3 : ∀ᶠ z in 𝓝 zG₀, Ψ z ∈ V_F :=
        hΨ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΨ0.symm ▸ Metric.self_subset_thickening hrF0 _ hzF₀_K))
      have h4 : ∀ᶠ z in 𝓝 zG₀, G z ∈ e.source :=
        (hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds hzG₀_UG)).preimage_mem_nhds (e.open_source.mem_nhds hG0_src)
      have h5 : ∀ᶠ z in 𝓝 zG₀, e (G z) ∈ phF.target :=
        hfG_cd.continuousAt.preimage_mem_nhds (phF.open_target.mem_nhds (by change e (G zG₀) ∈ phF.target; rw [← hFG₀]; exact phF.map_source hzF₀_ph))
      have h6 : ∀ᶠ z in 𝓝 zG₀, F (Ψ z) ∈ e.source :=
        ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hΨ0.symm ▸ hzF₀_UF))).comp hΨ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change F (Ψ zG₀) ∈ e.source; rw [hΨ0, hFG₀]; exact hG0_src))
      have h7 : ∀ᶠ z in 𝓝 zG₀, G z ∈ U_shell ∩ K_avoidᶜ :=
        (hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds hzG₀_UG)).preimage_mem_nhds
          ((hU_open.inter hK_cl.isOpen_compl).mem_nhds ⟨hFG₀ ▸ (hSeam_ok w₀).2, hFG₀ ▸ (hSeam_ok w₀).1⟩)
      filter_upwards [h1, h2, h3, h4, h5, h6, h7] with z h1z h2z h3z h4z h5z h6z h7z
      exact ⟨h1z, h2z, h3z, e.injOn h6z h4z (phF.right_inv h5z), h7z.2, h7z.1⟩
    -- Smooth normal-squared functions `nG z = ‖r2bTorusUnpackV z‖²` and `nF z = ‖euc4SndCLM (Ψ z)‖²`:
    let nG : Euc4 → ℝ := fun z => ‖r2bTorusUnpackV z‖ ^ 2
    let nF : Euc4 → ℝ := fun z => ‖euc4SndCLM (Ψ z)‖ ^ 2
    have hnG_cd : ContDiffAt ℝ ∞ nG zG₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp zG₀
        (contDiffOn_r2bTorusUnpackV.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hzG₀_dom))
    have hnF_cd : ContDiffAt ℝ ∞ nF zG₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp zG₀ (euc4SndCLM.contDiff.contDiffAt.comp zG₀ hΨ_cd)
    -- Compute `dΦ_{zF₀}(0, w) = d(torusThickMap θ_s φ_s)(w)` for EVERY `w : Euc 2`!
    -- Indeed, `Φ(u_s, v) = torusThickMap θ_s φ_s v` for all `v` near `w₀` with `‖v‖ ≤ 1`!
    let v_tor : Euc 2 → Euc4 := fun v => euc2ProdToEuc4 (((1 / 4 : ℝ) * v 0) • θ_s.1, ((1 / 4 : ℝ) * v 1) • φ_s.1)
    have htor_eq : ∀ v : Euc 2, torusThickMap θ_s.1 φ_s.1 v = torusThickMap θ_s.1 φ_s.1 0 + v_tor v := fun v => by
      ext i; fin_cases i <;> simp [torusThickMap, v_tor, euc2ProdToEuc4] <;> ring
    have hvtor_add : ∀ v₁ v₂ : Euc 2, v_tor (v₁ + v₂) = v_tor v₁ + v_tor v₂ := fun v₁ v₂ => by
      ext i; fin_cases i <;> simp [v_tor, euc2ProdToEuc4] <;> ring
    have hvtor_smul : ∀ (c : ℝ) (v : Euc 2), v_tor (c • v) = c • v_tor v := fun c v => by
      ext i; fin_cases i <;> simp [v_tor, euc2ProdToEuc4] <;> ring
    have hdΦ_eq : fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w₀.1)) = v_tor w₀.1 := by
      let γF : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, (1 - r) • w₀.1)
      let γG : ℝ → Euc4 := fun r => torusThickMap θ_s.1 φ_s.1 ((1 - r) • w₀.1)
      have hγF0 : γF 0 = zF₀ := by simp [γF, zF₀]
      have hγF_hd : HasDerivAt γF (-euc2ProdToEuc4 (0, w₀.1)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => (u_s, (1 - r) • w₀.1)) (0, -w₀.1) 0 :=
          (hasDerivAt_const (0 : ℝ) u_s).prodMk
            (((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).smul_const w₀.1 |>.congr_deriv (by simp))
        have h2 : HasDerivAt γF (euc2ProdToEuc4 (0, -w₀.1)) 0 :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        exact h2.congr_deriv (by ext i; fin_cases i <;> simp [euc2ProdToEuc4])
      have hγG_hd : HasDerivAt γG (-v_tor w₀.1) 0 := by
        have hfun : γG = fun r => zG₀ + (-r) • v_tor w₀.1 := by
          funext r; ext i; fin_cases i <;> simp [γG, zG₀, torusThickMap, v_tor, euc2ProdToEuc4] <;> ring
        rw [hfun]
        exact ((((hasDerivAt_id (0 : ℝ)).neg).smul_const (v_tor w₀.1)).const_add zG₀).congr_deriv (by simp)
      have hev : (Φ ∘ γF) =ᶠ[𝓝[>] (0 : ℝ)] γG := by
        have htend : Filter.Tendsto γF (𝓝[>] (0 : ℝ)) (𝓝 zF₀) :=
          hγF0 ▸ (hγF_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hm := htend.eventually hΦ_ev
        filter_upwards [hm, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hGeq : G (Φ (γF r)) = G (γG r) := hr.2.2.1.trans (hmatch vc)
        have hM : γG r ∈ modelPuncturedTorus4D := ⟨((θ_s, φ_s), vc), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
        exact hrG_inj hr.2.1 (Metric.self_subset_thickening hrG0 _ hM) hGeq
      have hΦf : HasFDerivAt Φ (fderiv ℝ Φ zF₀) (γF 0) := by rw [hγF0]; exact (hΦ_cd.differentiableAt (by simp)).hasFDerivAt
      have hd1 : HasDerivWithinAt (Φ ∘ γF) (fderiv ℝ Φ zF₀ (-euc2ProdToEuc4 (0, w₀.1))) (Set.Ioi 0) 0 :=
        (hΦf.comp_hasDerivAt 0 hγF_hd).hasDerivWithinAt
      have hd2 := hγG_hd.hasDerivWithinAt.congr_of_eventuallyEq hev (by
        change Φ (γF 0) = γG 0; rw [hγF0, hΦ0]; simp [γG, zG₀])
      have heq := (hd1.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        (hd2.derivWithin (uniqueDiffWithinAt_Ioi 0))
      rw [map_neg] at heq; exact neg_inj.mp heq
    have hdnG_v : fderiv ℝ nG zG₀ (v_tor w₀.1) = 2 := by
      let γ : ℝ → Euc4 := fun r => torusThickMap θ_s.1 φ_s.1 ((1 + r) • w₀.1)
      have hγ0 : γ 0 = zG₀ := by simp [γ, zG₀]
      have hγ_hd : HasDerivAt γ (v_tor w₀.1) 0 := by
        have hfun : γ = fun r => zG₀ + r • v_tor w₀.1 := by
          funext r; ext i; fin_cases i <;> simp [γ, zG₀, torusThickMap, v_tor, euc2ProdToEuc4] <;> ring
        rw [hfun]
        exact (((hasDerivAt_id (0 : ℝ)).smul_const (v_tor w₀.1)).const_add zG₀).congr_deriv (by simp)
      have hev : (nG ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun r => (1 + r) ^ 2 := by
        filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)] with r ⟨hr1, hr2⟩
        have hvn : ‖(1 + r) • w₀.1‖ ≤ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        have hv0 : -4 < ((1 + r) • w₀.1) 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + r) • w₀.1) (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        have hv1 : -4 < ((1 + r) • w₀.1) 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + r) • w₀.1) (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        obtain ⟨_, hv_eq, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        change ‖r2bTorusUnpackV (γ r)‖ ^ 2 = (1 + r) ^ 2
        rw [hv_eq, norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]
      have hnGf : HasFDerivAt nG (fderiv ℝ nG zG₀) (γ 0) := by rw [hγ0]; exact (hnG_cd.differentiableAt (by simp)).hasFDerivAt
      have hd1 : HasDerivAt (nG ∘ γ) (fderiv ℝ nG zG₀ (v_tor w₀.1)) 0 := hnGf.comp_hasDerivAt 0 hγ_hd
      have hd2 : HasDerivAt (fun r : ℝ => (1 + r) ^ 2) 2 0 :=
        (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).pow 2).congr_deriv (by norm_num)
      exact hd1.unique (hd2.congr_of_eventuallyEq hev)
    have hdnF_v : fderiv ℝ nF zG₀ (v_tor w₀.1) = 2 := by
      let γ : ℝ → Euc4 := fun r => torusThickMap θ_s.1 φ_s.1 ((1 - r) • w₀.1)
      have hγ0 : γ 0 = zG₀ := by simp [γ, zG₀]
      have hγ_hd : HasDerivAt γ (-v_tor w₀.1) 0 := by
        have hfun : γ = fun r => zG₀ + (-r) • v_tor w₀.1 := by
          funext r; ext i; fin_cases i <;> simp [γ, zG₀, torusThickMap, v_tor, euc2ProdToEuc4] <;> ring
        rw [hfun]
        exact ((((hasDerivAt_id (0 : ℝ)).neg).smul_const (v_tor w₀.1)).const_add zG₀).congr_deriv (by simp)
      have hev : (nF ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] fun r => (1 - r) ^ 2 := by
        have htend : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 zG₀) :=
          hγ0 ▸ (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hm := htend.eventually hΨ_ev
        filter_upwards [hm, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hFeq : F (Ψ (γ r)) = F (euc2ProdToEuc4 (u_s, vc.1)) := hr.2.2.2.1.trans (hmatch vc).symm
        have hK : euc2ProdToEuc4 (u_s, vc.1) ∈ K_ret := ⟨(u_s, vc.1), ⟨hu_s_mem, vc.2⟩, rfl⟩
        have hΨeq : Ψ (γ r) = euc2ProdToEuc4 (u_s, vc.1) :=
          hrF_inj hr.2.2.1 (Metric.self_subset_thickening hrF0 _ hK) hFeq
        change ‖euc4SndCLM (Ψ (γ r))‖ ^ 2 = (1 - r) ^ 2
        rw [hΨeq]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, vc.1))).2‖ ^ 2 = (1 - r) ^ 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change ‖(1 - r) • w₀.1‖ ^ 2 = (1 - r) ^ 2
        rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]
      have hnFf : HasFDerivAt nF (fderiv ℝ nF zG₀) (γ 0) := by rw [hγ0]; exact (hnF_cd.differentiableAt (by simp)).hasFDerivAt
      have hd1 : HasDerivWithinAt (nF ∘ γ) (fderiv ℝ nF zG₀ (-v_tor w₀.1)) (Set.Ioi 0) 0 :=
        (hnFf.comp_hasDerivAt 0 hγ_hd).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun r : ℝ => (1 - r) ^ 2) (-2) (Set.Ioi 0) 0 :=
        ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2).congr_deriv (by norm_num)).hasDerivWithinAt
      have h0eq : (nF ∘ γ) 0 = (1 - (0 : ℝ)) ^ 2 := by
        change ‖euc4SndCLM (Ψ (γ 0))‖ ^ 2 = (1 - (0 : ℝ)) ^ 2
        rw [hγ0, hΨ0]; change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w₀.1))).2‖ ^ 2 = (1 - (0 : ℝ)) ^ 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w₀]; norm_num
      have heq := (hd1.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        ((hd2.congr_of_eventuallyEq hev h0eq).derivWithin (uniqueDiffWithinAt_Ioi 0))
      rw [map_neg] at heq; linarith
    -- Strict-derivative estimates on `Φ`, `nG`, `nF` around `zF₀`, `zG₀`:
    have hΦ_st := hΦ_cd.hasStrictFDerivAt_fderiv (by simp)
    have hnG_st := hnG_cd.hasStrictFDerivAt_fderiv (by simp)
    have hnF_st := hnF_cd.hasStrictFDerivAt_fderiv (by simp)
    let C_d : ℝ := max (‖fderiv ℝ nG zG₀‖) (‖fderiv ℝ nF zG₀‖) + 1
    have hCd_pos : 0 < C_d := by positivity
    let η₁ : ℝ := 1 / (8 * C_d)
    let η₂ : ℝ := 1 / 4
    have hΦ_o := (Asymptotics.isLittleO_iff.mp hΦ_st.isLittleO) (show 0 < η₁ by positivity)
    have hnG_o := (Asymptotics.isLittleO_iff.mp hnG_st.isLittleO) (show 0 < η₂ by positivity)
    have hnF_o := (Asymptotics.isLittleO_iff.mp hnF_st.isLittleO) (show 0 < η₂ by positivity)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hΦ_o hnG_o hnF_o
    obtain ⟨pF1, hpF1, pF2, hpF2, hΦ_pair⟩ := hΦ_o
    obtain ⟨pG1, hpG1, pG2, hpG2, hnG_pair⟩ := hnG_o
    obtain ⟨qG1, hqG1, qG2, hqG2, hnF_pair⟩ := hnF_o
    obtain ⟨r_bF, hrbF0, hrbF_sub⟩ := Metric.mem_nhds_iff.mp (hΦ_ev.and (hpF1.and hpF2))
    obtain ⟨r_bG, hrbG0, hrbG_sub⟩ := Metric.mem_nhds_iff.mp (hΨ_ev.and (hpG1.and (hpG2.and (hqG1.and hqG2))))
    -- Continuity of `w ↦ fderiv ℝ Φ zF₀ (0, w) - v_tor w`, `w ↦ dnG (v_tor w)`, `w ↦ dnF (v_tor w)`:
    have hvtor_c : Continuous v_tor :=
      euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).smul continuous_const).prodMk
          ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).smul continuous_const))
    have hc_diff : Continuous (fun w : BoundaryS1 => ‖fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1‖) :=
      (((fderiv ℝ Φ zF₀).continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (continuous_const.prodMk continuous_subtype_val))).sub (hvtor_c.comp continuous_subtype_val)).norm
    have hc_nG : Continuous (fun w : BoundaryS1 => fderiv ℝ nG zG₀ (v_tor w.1)) :=
      (fderiv ℝ nG zG₀).continuous.comp (hvtor_c.comp continuous_subtype_val)
    have hc_nF : Continuous (fun w : BoundaryS1 => fderiv ℝ nF zG₀ (v_tor w.1)) :=
      (fderiv ℝ nF zG₀).continuous.comp (hvtor_c.comp continuous_subtype_val)
    have hO_w : IsOpen {w : BoundaryS1 |
        ‖fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1‖ < η₁ ∧
        (3 / 2 : ℝ) < fderiv ℝ nG zG₀ (v_tor w.1) ∧
        (3 / 2 : ℝ) < fderiv ℝ nF zG₀ (v_tor w.1)} :=
      (isOpen_lt hc_diff continuous_const).inter
        ((isOpen_lt continuous_const hc_nG).inter (isOpen_lt continuous_const hc_nF))
    have hw₀_Ow : w₀ ∈ {w : BoundaryS1 |
        ‖fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1‖ < η₁ ∧
        (3 / 2 : ℝ) < fderiv ℝ nG zG₀ (v_tor w.1) ∧
        (3 / 2 : ℝ) < fderiv ℝ nF zG₀ (v_tor w.1)} := by
      refine ⟨?_, by linarith [hdnG_v], by linarith [hdnF_v]⟩
      rw [hdΦ_eq, sub_self, norm_zero]; positivity
    obtain ⟨r_w1, hrw10, hrw1_sub⟩ := Metric.isOpen_iff.mp hO_w w₀ hw₀_Ow
    -- Also require `Φ` continuous on `ball zF₀ r_bF` and `Φ (u_s, (1+s)•w) ∈ ball zG₀ r_bG`:
    have hΦ_ev_c : ∀ᶠ z in 𝓝 zF₀, ContinuousAt Φ z ∧ dist (Φ z) zG₀ < r_bG / 2 :=
      (((hΦ_cd.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually (by simp)).mono fun _ h => h.continuousAt).and
        (hΦ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hΦ0]; exact Metric.mem_ball_self (half_pos hrbG0))))
    obtain ⟨r_bF2, hrbF20, hrbF2_sub⟩ := Metric.mem_nhds_iff.mp hΦ_ev_c
    let r_Fmin : ℝ := min r_bF r_bF2
    let r_w : ℝ := min (min r_w1 (r_Fmin / 4)) (r_bG / 4)
    let ε_w : ℝ := min (min (r_Fmin / 4) (r_bG / 4)) (1 / 2)
    have hrw0 : 0 < r_w := lt_min (lt_min hrw10 (by positivity)) (by positivity)
    have hεw0 : 0 < ε_w := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    refine ⟨r_w, ε_w, hrw0, hεw0, fun w hw s hs0 hs_le => ?_⟩
    have hdw_F : ‖w.1 - w₀.1‖ < r_Fmin / 4 := hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hdw_G : ‖w.1 - w₀.1‖ < r_bG / 4 := hw.trans_le (min_le_right _ _)
    have hs_F : s ≤ r_Fmin / 4 := hs_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hs_G : s ≤ r_bG / 4 := hs_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    let zF1 : Euc4 := euc2ProdToEuc4 (u_s, w.1)
    let zF2 : Euc4 := euc2ProdToEuc4 (u_s, (1 + s) • w.1)
    have hnorm_euc2_0 : ∀ v : Euc 2, ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ = ‖v‖ := fun v => by
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), v)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), v)), norm_nonneg v]
    have hdist_F1 : dist zF1 zF₀ < r_Fmin := by
      rw [dist_eq_norm, show zF1 - zF₀ = euc2ProdToEuc4 (0, w.1 - w₀.1) by ext i; fin_cases i <;> simp [zF1, zF₀, euc2ProdToEuc4],
        hnorm_euc2_0]
      linarith
    have hdist_F2 : dist zF2 zF₀ < r_Fmin := by
      have hsub : zF2 - zF₀ = euc2ProdToEuc4 (0, (w.1 - w₀.1) + s • w.1) := by
        ext i; fin_cases i <;> simp [zF2, zF₀, euc2ProdToEuc4] <;> ring
      rw [dist_eq_norm, hsub, hnorm_euc2_0]
      calc ‖(w.1 - w₀.1) + s • w.1‖ ≤ ‖w.1 - w₀.1‖ + ‖s • w.1‖ := norm_add_le _ _
        _ = ‖w.1 - w₀.1‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_one_of_boundaryS1 w, mul_one]
        _ < r_Fmin := by linarith
    have hzF1_b : dist zF1 zF₀ < r_bF := hdist_F1.trans_le (min_le_left _ _)
    have hzF2_b : dist zF2 zF₀ < r_bF := hdist_F2.trans_le (min_le_left _ _)
    have hzF2_b2 : dist zF2 zF₀ < r_bF2 := hdist_F2.trans_le (min_le_right _ _)
    have hprF1 := hrbF_sub hzF1_b
    have hprF2 := hrbF_sub hzF2_b
    have hprF2_c := hrbF2_sub hzF2_b2
    have hΦglob_ca : ContinuousAt Φ_glob zF2 := by
      have hev_nhds : Φ_glob =ᶠ[𝓝 zF2] Φ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (show zF2 ∈ Metric.ball zF₀ r_bF from hzF2_b)] with z hz
        exact (hrbF_sub hz).1.2.2.2
      exact hprF2_c.1.congr hev_nhds.symm
    refine ⟨hΦglob_ca, hprF2.1.2.2.2.symm ▸ hprF2.1.2.1, hprF2.1.2.2.2.symm ▸ hprF2.1.2.2.1, fun t => ?_⟩
    -- Compare `zt` against `zG1 := torusThickMap θ_s φ_s w.1`!
    let zG1 : Euc4 := torusThickMap θ_s.1 φ_s.1 w.1
    let zG2 : Euc4 := torusThickMap θ_s.1 φ_s.1 ((1 + s) • w.1)
    let zt : Euc4 := (1 - (t : ℝ)) • zG2 + (t : ℝ) • Φ_glob zF2
    have hΦ1_eq : Φ zF1 = zG1 := by
      have hGeq : G (Φ zF1) = G zG1 := hprF1.1.2.2.1.trans (hmatch (boundaryS1ToD2 w))
      have hM : zG1 ∈ modelPuncturedTorus4D := ⟨((θ_s, φ_s), boundaryS1ToD2 w), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
      exact hrG_inj hprF1.1.2.1 (Metric.self_subset_thickening hrG0 _ hM) hGeq
    have hvtor_norm : ∀ u : Euc 2, ‖v_tor u‖ = (1 / 4 : ℝ) * ‖u‖ := fun u => by
      have hsq : ‖v_tor u‖ ^ 2 = ((1 / 4 : ℝ) * ‖u‖) ^ 2 := by
        have hθ1 := EuclideanSpace.norm_sq_eq θ_s.1
        have hφ1 := EuclideanSpace.norm_sq_eq φ_s.1
        rw [norm_eq_one_of_boundaryS1 θ_s, one_pow, Fin.sum_univ_two] at hθ1
        rw [norm_eq_one_of_boundaryS1 φ_s, one_pow, Fin.sum_univ_two] at hφ1
        rw [EuclideanSpace.norm_sq_eq (v_tor u), mul_pow, EuclideanSpace.norm_sq_eq u, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [v_tor, euc2ProdToEuc4, Real.norm_eq_abs, mul_pow] at hθ1 hφ1 ⊢
        linear_combination -(4 ^ 2 : ℝ)⁻¹ * u.ofLp 0 ^ 2 * hθ1 - (4 ^ 2 : ℝ)⁻¹ * u.ofLp 1 ^ 2 * hφ1
      nlinarith [norm_nonneg (v_tor u), norm_nonneg u]
    have hdist_G1 : dist zG1 zG₀ < r_bG := by
      have hsub : zG1 - zG₀ = v_tor (w.1 - w₀.1) := by
        dsimp only [zG1, zG₀]; rw [htor_eq w.1, htor_eq w₀.1]
        have h1 : w.1 = w₀.1 + (w.1 - w₀.1) := by abel
        conv_lhs => rw [h1, hvtor_add]
        abel
      rw [dist_eq_norm, hsub, hvtor_norm]
      linarith
    have hdist_G2 : dist zG2 zG₀ < r_bG / 2 := by
      have hsub : zG2 - zG₀ = v_tor ((w.1 - w₀.1) + s • w.1) := by
        dsimp only [zG2, zG₀]; rw [htor_eq ((1 + s) • w.1), htor_eq w₀.1]
        have h1 : (1 + s) • w.1 = w₀.1 + ((w.1 - w₀.1) + s • w.1) := by module
        conv_lhs => rw [h1, hvtor_add]
        abel
      rw [dist_eq_norm, hsub, hvtor_norm]
      have hle : ‖(w.1 - w₀.1) + s • w.1‖ ≤ ‖w.1 - w₀.1‖ + s := by
        calc ‖(w.1 - w₀.1) + s • w.1‖ ≤ ‖w.1 - w₀.1‖ + ‖s • w.1‖ := norm_add_le _ _
          _ = ‖w.1 - w₀.1‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_one_of_boundaryS1 w, mul_one]
      linarith
    have hdist_zt : dist zt zG₀ < r_bG := by
      have hconv : zt - zG₀ = (1 - (t : ℝ)) • (zG2 - zG₀) + (t : ℝ) • (Φ zF2 - zG₀) := by
        dsimp only [zt]; rw [hprF2.1.2.2.2]; module
      rw [dist_eq_norm, hconv]
      calc ‖(1 - (t : ℝ)) • (zG2 - zG₀) + (t : ℝ) • (Φ zF2 - zG₀)‖
          ≤ ‖(1 - (t : ℝ)) • (zG2 - zG₀)‖ + ‖(t : ℝ) • (Φ zF2 - zG₀)‖ := norm_add_le _ _
        _ = (1 - (t : ℝ)) * dist zG2 zG₀ + (t : ℝ) * dist (Φ zF2) zG₀ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
              Real.norm_of_nonneg t.2.1, dist_eq_norm, dist_eq_norm]
        _ ≤ (1 - (t : ℝ)) * (r_bG / 2) + (t : ℝ) * (r_bG / 2) := by
            nlinarith [t.2.1, t.2.2, hdist_G2, hprF2_c.2]
        _ < r_bG := by linarith
    have hprG1 := hrbG_sub hdist_G1
    have hprGt := hrbG_sub hdist_zt
    -- Estimate `‖(zt - zG1) - s • v_tor w.1‖ ≤ 2 * η₁ * s`!
    have herr_zt : ‖(zt - zG1) - s • v_tor w.1‖ ≤ 2 * η₁ * s := by
      have hzG2_sub : zG2 - zG1 = s • v_tor w.1 := by
        dsimp only [zG2, zG1]; rw [htor_eq ((1 + s) • w.1), htor_eq w.1]
        have : (1 + s) • w.1 = w.1 + s • w.1 := by module
        rw [this, hvtor_add, hvtor_smul]; abel
      have hzF2_sub : zF2 - zF1 = s • euc2ProdToEuc4 (0, w.1) := by
        ext i; fin_cases i <;> simp [zF2, zF1, euc2ProdToEuc4] <;> ring
      have hzF2_n : ‖zF2 - zF1‖ = s := by
        rw [hzF2_sub, norm_smul, Real.norm_of_nonneg hs0.le, hnorm_euc2_0, norm_eq_one_of_boundaryS1 w, mul_one]
      have hpairF := hΦ_pair hprF2.2.1 hprF1.2.2
      rw [hΦ1_eq, hzF2_n, hzF2_sub, map_smul] at hpairF
      have hOw := hrw1_sub (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hΦ_err : ‖(Φ zF2 - zG1) - s • v_tor w.1‖ ≤ 2 * η₁ * s := by
        have htri : (Φ zF2 - zG1) - s • v_tor w.1 =
            (Φ zF2 - zG1 - s • fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1))) +
            s • (fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1) := by module
        rw [htri]
        calc ‖(Φ zF2 - zG1 - s • fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1))) +
              s • (fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1)‖
            ≤ ‖Φ zF2 - zG1 - s • fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1))‖ +
              ‖s • (fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1)‖ := norm_add_le _ _
          _ ≤ η₁ * s + s * ‖fderiv ℝ Φ zF₀ (euc2ProdToEuc4 (0, w.1)) - v_tor w.1‖ := by
              rw [norm_smul, Real.norm_of_nonneg hs0.le]; linarith
          _ ≤ 2 * η₁ * s := by nlinarith [hOw.1]
      have hconv_err : (zt - zG1) - s • v_tor w.1 = (t : ℝ) • ((Φ zF2 - zG1) - s • v_tor w.1) := by
        dsimp only [zt]; rw [hprF2.1.2.2.2]
        have : (1 - (t : ℝ)) • zG2 + (t : ℝ) • Φ zF2 - zG1 - s • v_tor w.1 =
            (1 - (t : ℝ)) • (zG2 - zG1 - s • v_tor w.1) + (t : ℝ) • ((Φ zF2 - zG1) - s • v_tor w.1) := by module
        rw [this, hzG2_sub, sub_self, smul_zero, zero_add]
      rw [hconv_err, norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans hΦ_err
    have hnorm_dz : ‖zt - zG1‖ ≤ s := by
      have : zt - zG1 = s • v_tor w.1 + ((zt - zG1) - s • v_tor w.1) := by abel
      rw [this]
      calc ‖s • v_tor w.1 + ((zt - zG1) - s • v_tor w.1)‖
          ≤ ‖s • v_tor w.1‖ + ‖(zt - zG1) - s • v_tor w.1‖ := norm_add_le _ _
        _ = (1 / 4) * s + ‖(zt - zG1) - s • v_tor w.1‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs0.le, hvtor_norm, norm_eq_one_of_boundaryS1 w]; ring
        _ ≤ (1 / 4) * s + 2 * η₁ * s := by linarith
        _ ≤ s := by
            have hη1_le : η₁ ≤ 1 / 8 := by
              dsimp only [η₁]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              dsimp only [C_d]; linarith [le_max_left ‖fderiv ℝ nG zG₀‖ ‖fderiv ℝ nF zG₀‖, norm_nonneg (fderiv ℝ nG zG₀)]
            nlinarith
    have hOw := hrw1_sub (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have h2ηC : 2 * η₁ * C_d = 1 / 4 := by
      dsimp only [η₁]; field_simp [hCd_pos.ne']; norm_num
    refine ⟨hprGt.1.1, hprGt.1.2.2.2.2.1, hprGt.1.2.2.2.2.2, ?_, ?_⟩
    -- (1) `G zt ∉ F '' K_ret` because `nF zt > 1`!
    · rintro ⟨z_r, hzr_K, hEq_r⟩
      have hΨeq : Ψ zt = z_r :=
        hrF_inj hprGt.1.2.2.1 (Metric.self_subset_thickening hrF0 _ hzr_K) (hprGt.1.2.2.2.1.trans hEq_r.symm)
      have hnFt_le : nF zt ≤ 1 := by
        dsimp only [nF]; rw [hΨeq]
        rcases hzr_K with ⟨⟨u_r, v_r⟩, ⟨_, hv_r⟩, rfl⟩
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_r, v_r))).2‖ ^ 2 ≤ 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : ‖v_r‖ ≤ 1 := mem_closedBall_zero_iff.mp hv_r
        nlinarith [norm_nonneg v_r]
      have hnF1 : nF zG1 = 1 := by
        have hΨ1 : Ψ zG1 = zF1 :=
          hrF_inj hprG1.1.2.2.1 (Metric.self_subset_thickening hrF0 _ ⟨(u_s, w.1), ⟨hu_s_mem, sphere_subset_closedBall w.2⟩, rfl⟩)
            (hprG1.1.2.2.2.1.trans (hmatch (boundaryS1ToD2 w)).symm)
        dsimp only [nF]; rw [hΨ1]
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_s, w.1))).2‖ ^ 2 = 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_eq_one_of_boundaryS1 w]; norm_num
      have hpair := hnF_pair hprGt.2.2.2.1 hprG1.2.2.2.2
      have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hpair)).1
      dsimp only at h1
      rw [hnF1] at h1
      have hlin : fderiv ℝ nF zG₀ (zt - zG1) ≥ s * fderiv ℝ nF zG₀ (v_tor w.1) - ‖fderiv ℝ nF zG₀‖ * (2 * η₁ * s) := by
        have hsp : fderiv ℝ nF zG₀ (zt - zG1) =
            s * fderiv ℝ nF zG₀ (v_tor w.1) + fderiv ℝ nF zG₀ ((zt - zG1) - s • v_tor w.1) := by
          have : zt - zG1 = s • v_tor w.1 + ((zt - zG1) - s • v_tor w.1) := by abel
          conv_lhs => rw [this]
          rw [map_add, map_smul, smul_eq_mul]
        have hbd : |fderiv ℝ nF zG₀ ((zt - zG1) - s • v_tor w.1)| ≤ ‖fderiv ℝ nF zG₀‖ * (2 * η₁ * s) := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ nF zG₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left herr_zt (norm_nonneg _))
        linarith [(abs_le.mp hbd).1]
      have hnorm_le_C : ‖fderiv ℝ nF zG₀‖ ≤ C_d :=
        (le_max_right _ _).trans (by dsimp only [C_d]; linarith)
      have hη2 : η₂ = 1 / 4 := rfl
      rw [hη2] at h1
      have hterm : ‖fderiv ℝ nF zG₀‖ * (2 * η₁ * s) ≤ (1 / 4 : ℝ) * s := by
        calc ‖fderiv ℝ nF zG₀‖ * (2 * η₁ * s) ≤ C_d * (2 * η₁ * s) :=
              mul_le_mul_of_nonneg_right hnorm_le_C (by positivity)
          _ = (2 * η₁ * C_d) * s := by ring
          _ = (1 / 4 : ℝ) * s := by rw [h2ηC]
      have hdn_s : s * (3 / 2 : ℝ) < s * fderiv ℝ nF zG₀ (v_tor w.1) :=
        mul_lt_mul_of_pos_left hOw.2.2 hs0
      linarith [hnFt_le, h1, hlin, hnorm_dz, hterm, hdn_s]
    -- (2) `G zt ∉ G '' modelPuncturedTorus4D` because `nG zt > 1`!
    · rintro ⟨z_m, hzm_M, hEq_m⟩
      have hzeq : zt = z_m := hrG_inj hprGt.1.1 (Metric.self_subset_thickening hrG0 _ hzm_M) hEq_m.symm
      have hnGt_le : nG zt ≤ 1 := by
        dsimp only [nG]; rw [hzeq]
        rcases hzm_M with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
        have hv0 : -4 < v.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
          linarith [(abs_le.mp this).1]
        have hv1 : -4 < v.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
          linarith [(abs_le.mp this).1]
        obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
        rw [hv]; have h1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        nlinarith [norm_nonneg v.1]
      have hnG1 : nG zG1 = 1 := by
        have hw0' : -4 < w.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
          linarith [(abs_le.mp this).1]
        have hw1' : -4 < w.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
          linarith [(abs_le.mp this).1]
        obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw0' hw1'
        dsimp only [nG, zG1]; rw [hv, norm_eq_one_of_boundaryS1 w]; norm_num
      have hpair := hnG_pair hprGt.2.1 hprG1.2.2.1
      have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hpair)).1
      dsimp only at h1
      rw [hnG1] at h1
      have hlin : fderiv ℝ nG zG₀ (zt - zG1) ≥ s * fderiv ℝ nG zG₀ (v_tor w.1) - ‖fderiv ℝ nG zG₀‖ * (2 * η₁ * s) := by
        have hsp : fderiv ℝ nG zG₀ (zt - zG1) =
            s * fderiv ℝ nG zG₀ (v_tor w.1) + fderiv ℝ nG zG₀ ((zt - zG1) - s • v_tor w.1) := by
          have : zt - zG1 = s • v_tor w.1 + ((zt - zG1) - s • v_tor w.1) := by abel
          conv_lhs => rw [this]
          rw [map_add, map_smul, smul_eq_mul]
        have hbd : |fderiv ℝ nG zG₀ ((zt - zG1) - s • v_tor w.1)| ≤ ‖fderiv ℝ nG zG₀‖ * (2 * η₁ * s) := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ nG zG₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left herr_zt (norm_nonneg _))
        linarith [(abs_le.mp hbd).1]
      have hnorm_le_C : ‖fderiv ℝ nG zG₀‖ ≤ C_d :=
        (le_max_left _ _).trans (by dsimp only [C_d]; linarith)
      have hη2 : η₂ = 1 / 4 := rfl
      rw [hη2] at h1
      have hterm : ‖fderiv ℝ nG zG₀‖ * (2 * η₁ * s) ≤ (1 / 4 : ℝ) * s := by
        calc ‖fderiv ℝ nG zG₀‖ * (2 * η₁ * s) ≤ C_d * (2 * η₁ * s) :=
              mul_le_mul_of_nonneg_right hnorm_le_C (by positivity)
          _ = (2 * η₁ * C_d) * s := by ring
          _ = (1 / 4 : ℝ) * s := by rw [h2ηC]
      have hdn_s : s * (3 / 2 : ℝ) < s * fderiv ℝ nG zG₀ (v_tor w.1) :=
        mul_lt_mul_of_pos_left hOw.2.1 hs0
      linarith [hnGt_le, h1, hlin, hnorm_dz, hterm, hdn_s]
  -- Compactness of `BoundaryS1` gives uniform `ε₀ > 0`!
  choose r_w ε_w hrw0 hεw0 hloc_w using hloc
  obtain ⟨fs, hfs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun w₀ : BoundaryS1 => Metric.ball w₀ (r_w w₀)) (fun _ => Metric.isOpen_ball)
    (fun w _ => Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hrw0 w)⟩)
  have hfs_ne : fs.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hfs_cov (Set.mem_univ basePointS1)) with ⟨w₀, hw₀, _⟩
    exact ⟨w₀, hw₀⟩
  let ε₀ : ℝ := (fs.image ε_w).min' (hfs_ne.image ε_w)
  have hε0_pos : 0 < ε₀ := by
    dsimp only [ε₀]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨w₀, _, rfl⟩; exact hεw0 w₀
  refine ⟨ε₀, hε0_pos, fun ε hε0 hε_le => ?_⟩
  have hε_ok : ∀ w : BoundaryS1,
      ContinuousAt Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) ∧
      Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) ∈ V_G ∧
      G (Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))) = F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1)) ∧
      ∀ t : unitInterval,
        let zt := (1 - (t : ℝ)) • torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w.1) +
          (t : ℝ) • Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))
        zt ∈ V_G ∧ G zt ∉ K_avoid ∧ G zt ∈ U_shell ∧ G zt ∉ F '' K_ret ∧ G zt ∉ G '' modelPuncturedTorus4D := fun w => by
    rcases Set.mem_iUnion₂.mp (hfs_cov (Set.mem_univ w)) with ⟨w₀, hw₀, hww₀⟩
    exact hloc_w w₀ w (Metric.mem_ball.mp hww₀) ε hε0
      (hε_le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem ε_w hw₀)))
  let Φ_b : BoundaryS1 → Euc4 := fun w => Φ_glob (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))
  have hΦb_c : Continuous Φ_b := continuous_iff_continuousAt.mpr fun w =>
    ContinuousAt.comp (g := Φ_glob) (f := fun w' : BoundaryS1 => euc2ProdToEuc4 (u_s, (1 + ε) • w'.1))
      (hε_ok w).1
      (euc2ProdToEuc4CLM.continuous.comp
        (continuous_const.prodMk (continuous_subtype_val.const_smul (1 + ε)))).continuousAt
  let zH : unitInterval × BoundaryS1 → Euc4 := fun p =>
    (1 - (p.1 : ℝ)) • torusThickMap θ_s.1 φ_s.1 ((1 + ε) • p.2.1) + (p.1 : ℝ) • Φ_b p.2
  have hzH_c : Continuous zH :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (s32c_torusThickMap_continuous.comp
        ((continuous_const.prodMk continuous_const).prodMk
          ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))).add
      ((continuous_subtype_val.comp continuous_fst).smul (hΦb_c.comp continuous_snd))
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => G (zH p), (hG_cd.continuousOn.mono hrG_sub).comp_continuous hzH_c fun p => (hε_ok p.2).2.2.2 p.1 |>.1⟩
  refine ⟨H, fun w => by change G (zH (0, w)) = _; simp [zH], fun w => by
    change G (zH (1, w)) = _; simp only [zH, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    exact (hε_ok w).2.2.1, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ((hK | hF) | hG)
    · exact ((hε_ok p.2).2.2.2 p.1).2.1 hK
    · exact ((hε_ok p.2).2.2.2 p.1).2.2.2.1 hF
    · exact ((hε_ok p.2).2.2.2 p.1).2.2.2.2 hG
  · rintro _ ⟨p, rfl⟩; exact ((hε_ok p.2).2.2.2 p.1).2.2.1

end SeamNormalHomotopy

#print axioms bdyV2_seam_normal_homotopy_clear

end Poincare4DModern.Core
