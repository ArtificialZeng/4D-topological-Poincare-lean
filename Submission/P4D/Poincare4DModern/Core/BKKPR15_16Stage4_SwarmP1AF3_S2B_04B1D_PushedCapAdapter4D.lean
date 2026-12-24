import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1C_GluedShellFinger4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_03A_PushedBranchEngine_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04B1D: Start Transition & Pushed-Cap Adapter
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1D_PushedCapAdapter4D`)

1. `s2b_exists_start_transition_4d`: pre-`r_hit` start transition and axis-avoidance radius `r_Hs`.
2. `s2b_pushed_punctured_cap_body_of_glued`: converts a family of `SwarmV5.SwarmGluedNeckFamily`
   shell-fingers attached to a base cap `C_x` directly into the `.punctured` body components of
   `SwarmOblig2BPushedCapBranchData` (`C'`, `hC_inj`, `hseam_glue`, `hbase_inter_torus`,
   `hseam_open`, `hC_punc_lower`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section PushedCapAdapter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- **Start-Transition & Axis-Avoidance Pre-Builder (`s2b_exists_start_transition_4d`)**:
Independent of `r_hit` and `S`! Given `(C_x, u_x)` hitting `(C_y, v_y)` transversely and a strip
chart `Ψ(y, s) = C_y.disc.extMap (Φ s, y)` regular and injective on `U_0 ∋ 0`, builds `H_start`
and `r_Hs > 0` satisfying `hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_axis, hHs_lift` BEFORE choosing
`r_hit` or `ε_s`! -/
theorem s2b_exists_start_transition_4d
    {K_obs : Set M} {b_x b_y : FramedDiskBoundary M K_obs}
    (C_x : SmoothCap4D b_x) (C_y : SmoothCap4D b_y)
    {u_x v_y : ClosedD2}
    (hhit : C_x.disc.core u_x = C_y.disc.core v_y)
    (htransv : IsManifoldTransverseAt 4 (discCoreMap4D C_x.disc) (discCoreMap4D C_y.disc) u_x.1 v_y.1)
    (Φ : Euc 2 ≃ₜ Euc 2) (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦinv_cd : ContDiff ℝ ∞ Φ.symm)
    (hΦ_0 : Φ 0 = v_y.1)
    {U_0 : Set Euc4} (hU0_open : IsOpen U_0) (h0_U0 : (0 : Euc4) ∈ U_0)
    (hΨ_bij : ∀ z ∈ U_0, Function.Bijective (fderiv ℝ (chartAt Euc4
      (C_y.disc.extMap (euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z))) ∘
      fun z => C_y.disc.extMap (euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z))) z))
    (hΨ_inj : Set.InjOn (fun z => C_y.disc.extMap (euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z))) U_0) :
    let Ψ : Euc4 → M := fun z => C_y.disc.extMap (euc2ProdToEuc4 (Φ (euc4SndCLM z), euc4FstCLM z))
    let F_start : Euc4 → M := fun w => C_x.disc.extMap (euc2ProdToEuc4 (u_x.1 + euc4FstCLM w, euc4SndCLM w))
    ∃ (r_Hs : ℝ) (H_start : Euc4 → Euc4),
      0 < r_Hs ∧
      ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_Hs) ∧
      H_start 0 = 0 ∧
      Function.Bijective (fderiv ℝ H_start 0) ∧
      Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
        ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_Hs →
        (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) r_Hs, H_start w ∈ U_0 ∧ Ψ (H_start w) = F_start w) := by
  intro Ψ F_start
  have hΨ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ :=
    C_y.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((hΦ_cd.comp euc4SndCLM.contDiff).prodMk euc4FstCLM.contDiff)).contMDiff
  obtain ⟨hΨU_open, Ψ_inv, hΨinv_l, hΨinv_r, hΨinv_cd⟩ :=
    s2b_open_embedding_inv hU0_open hΨ_cd.contMDiffOn hΨ_bij hΨ_inj
  have hFs_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_start :=
    C_x.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp ((contDiff_const.add euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)).contMDiff
  have hFs_0 : F_start 0 = Ψ 0 := by
    dsimp only [F_start, Ψ]
    have h1 : u_x.1 + euc4FstCLM (0 : Euc4) = u_x.1 := by simp
    have h2 : euc4SndCLM (0 : Euc4) = 0 := map_zero _
    have h3 : euc4FstCLM (0 : Euc4) = 0 := map_zero _
    rw [h1, h2, h3, hΦ_0]
    exact (C_x.disc.extMap_eq (u_x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
      (hhit.trans (C_y.disc.extMap_eq (v_y, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
  have hFs_bij0 : Function.Bijective (fderiv ℝ (chartAt Euc4 (F_start 0) ∘ F_start) 0) := by
    let p0 : StandardHandle := (u_x, ⟨0, mem_closedBall_self zero_le_one⟩)
    let sh : Euc4 → Euc4 := fun w => handleToEuc4 p0 + w
    have hsh_eq : F_start = C_x.disc.extMap ∘ sh := by
      funext w; dsimp only [F_start, Function.comp_apply, sh, handleToEuc4, p0]
      congr 1; ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2]
    have hsh_d : HasFDerivAt sh (ContinuousLinearMap.id ℝ Euc4) 0 := by
      have h := (hasFDerivAt_const (handleToEuc4 p0) (0 : Euc4)).add (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc4)); rwa [zero_add] at h
    have hCx_d : DifferentiableAt ℝ (chartAt Euc4 (C_x.disc.extMap (handleToEuc4 p0)) ∘ C_x.disc.extMap) (handleToEuc4 p0) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C_x.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hsh0 : sh 0 = handleToEuc4 p0 := add_zero _
    rw [hsh_eq]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C_x.disc.extMap (sh 0)) ∘ C_x.disc.extMap) ∘ sh) 0)
    rw [fderiv_comp (0 : Euc4) (by rw [hsh0]; exact hCx_d) hsh_d.differentiableAt, hsh0, hsh_d.fderiv,
      ContinuousLinearMap.comp_id]
    exact C_x.bij_fderiv p0
  obtain ⟨r_Hs0, hrHs0, hFs_pre⟩ := Metric.isOpen_iff.mp (hΨU_open.preimage hFs_cd.continuous) 0
    (by rw [mem_preimage, hFs_0]; exact ⟨0, h0_U0, rfl⟩)
  let H_start : Euc4 → Euc4 := fun w => Ψ_inv (F_start w)
  have hHs_cd0 : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_Hs0) :=
    contMDiffOn_iff_contDiffOn.mp (hΨinv_cd.comp hFs_cd.contMDiffOn fun _ hw => hFs_pre hw)
  have hHs_0 : H_start 0 = 0 := by dsimp only [H_start]; rw [hFs_0]; exact hΨinv_l 0 h0_U0
  have hHs_lift0 : ∀ w ∈ Metric.ball (0 : Euc4) r_Hs0, H_start w ∈ U_0 ∧ Ψ (H_start w) = F_start w := fun w hw =>
    hΨinv_r (F_start w) (hFs_pre hw)
  have hHs_bij : Function.Bijective (fderiv ℝ H_start 0) := by
    let e := chartAt Euc4 (Ψ 0)
    have hΨ_d : DifferentiableAt ℝ (e ∘ Ψ) 0 :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp 0 hΨ_cd.contMDiffAt)).differentiableAt (by simp)
    have hHs_d : DifferentiableAt ℝ H_start 0 :=
      (hHs_cd0.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrHs0))).differentiableAt (by simp)
    have hev : (e ∘ F_start) =ᶠ[𝓝 (0 : Euc4)] (e ∘ Ψ) ∘ H_start := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrHs0)] with w hw
      simp only [Function.comp_apply, (hHs_lift0 w hw).2]
    have hfd : fderiv ℝ (e ∘ F_start) 0 = (fderiv ℝ (e ∘ Ψ) 0).comp (fderiv ℝ H_start 0) := by
      rw [hev.fderiv_eq, fderiv_comp (0 : Euc4) (by rw [hHs_0]; exact hΨ_d) hHs_d, hHs_0]
    have hFb : Function.Bijective (fderiv ℝ (e ∘ F_start) 0) := by simpa only [e, ← hFs_0] using hFs_bij0
    have hinj : Function.Injective (fderiv ℝ H_start 0) := fun x y hxy =>
      hFb.1 (by rw [hfd]; change fderiv ℝ (e ∘ Ψ) 0 (fderiv ℝ H_start 0 x) = fderiv ℝ (e ∘ Ψ) 0 (fderiv ℝ H_start 0 y); rw [hxy])
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  have hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp ι₁)) := by
    have htr_symm : IsManifoldTransverseAt 4
        (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s)))
        (fun u : Euc 2 => F_start (euc2ProdToEuc4 (u, 0))) 0 0 := by
      have h1_eq : (fun s : Euc 2 => Ψ (euc2ProdToEuc4 (0, s))) = discCoreMap4D C_y.disc ∘ Φ := by
        funext s; simp [Ψ, discCoreMap4D, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2_eq : (fun u : Euc 2 => F_start (euc2ProdToEuc4 (u, 0))) =
          discCoreMap4D C_x.disc ∘ (fun u : Euc 2 => u_x.1 + u) := by
        funext u; simp [F_start, discCoreMap4D, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      let e := chartAt Euc4 (C_y.disc.core v_y)
      have hCy_eq : discCoreMap4D C_y.disc v_y.1 = C_y.disc.core v_y :=
        C_y.disc.extMap_eq (v_y, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hCx_eq : discCoreMap4D C_x.disc u_x.1 = C_y.disc.core v_y :=
        (C_x.disc.extMap_eq (u_x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hhit
      have hCy_s : discCoreMap4D C_y.disc (Φ 0) = C_y.disc.core v_y := by rw [hΦ_0]; exact hCy_eq
      have hCx_s : discCoreMap4D C_x.disc (u_x.1 + 0) = C_y.disc.core v_y := by rw [add_zero]; exact hCx_eq
      have hΦ_bij0 : Function.Bijective (fderiv ℝ (Φ : Euc 2 → Euc 2) 0) := by
        have hfd : (fderiv ℝ (Φ.symm : Euc 2 → Euc 2) (Φ 0)).comp (fderiv ℝ (Φ : Euc 2 → Euc 2) 0) =
            ContinuousLinearMap.id ℝ (Euc 2) := by
          rw [← fderiv_comp 0 (hΦinv_cd.differentiable (by simp) _) (hΦ_cd.differentiable (by simp) _),
            show (Φ.symm : Euc 2 → Euc 2) ∘ (Φ : Euc 2 → Euc 2) = id from funext Φ.symm_apply_apply, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (Φ : Euc 2 → Euc 2) 0) := fun x y hxy => by
          have hx := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x) hfd
          have hy := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L y) hfd
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
          rw [← hx, ← hy, hxy]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hcd_y : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_y.disc) v_y.1 :=
        C_y.disc.contMDiff_extMap.contMDiffAt.comp v_y.1
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have hcd_x : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_x.disc) u_x.1 :=
        C_x.disc.contMDiff_extMap.contMDiffAt.comp u_x.1
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have htr_e := (isManifoldTransverseAt_iff_chart (e := e) hcd_x hcd_y
        (IsManifold.chart_mem_maximalAtlas _)
        (by rw [hCx_eq]; exact mem_chart_source Euc4 _)
        (by rw [hCy_eq]; exact mem_chart_source Euc4 _)).mp htransv
          (by change e (discCoreMap4D C_x.disc u_x.1) = e (discCoreMap4D C_y.disc v_y.1); rw [hCx_eq, hCy_eq])
      rw [h1_eq, h2_eq]
      refine (isManifoldTransverseAt_iff_chart (e := e)
        ((hΦ_0.symm ▸ hcd_y).comp 0 hΦ_cd.contMDiff.contMDiffAt)
        (((add_zero u_x.1).symm ▸ hcd_x).comp 0 (contDiff_const.add contDiff_id).contMDiff.contMDiffAt)
        (IsManifold.chart_mem_maximalAtlas _)
        (by change discCoreMap4D C_y.disc (Φ 0) ∈ e.source; rw [hCy_s]; exact mem_chart_source Euc4 _)
        (by change discCoreMap4D C_x.disc (u_x.1 + 0) ∈ e.source; rw [hCx_s]; exact mem_chart_source Euc4 _)).mpr fun _ => ?_
      have he_y : DifferentiableAt ℝ (e ∘ discCoreMap4D C_y.disc) v_y.1 :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (by rw [hCy_eq]; exact mem_chart_source Euc4 _))).comp _
            hcd_y)).differentiableAt (by simp)
      have he_x : DifferentiableAt ℝ (e ∘ discCoreMap4D C_x.disc) u_x.1 :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (by rw [hCx_eq]; exact mem_chart_source Euc4 _))).comp _
            hcd_x)).differentiableAt (by simp)
      have hrg1 : LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D C_y.disc ∘ Φ) 0).toLinearMap =
          LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D C_y.disc) v_y.1).toLinearMap := by
        change LinearMap.range (fderiv ℝ ((e ∘ discCoreMap4D C_y.disc) ∘ Φ) 0).toLinearMap = _
        rw [fderiv_comp (0 : Euc 2) (by rw [hΦ_0]; exact he_y) (hΦ_cd.differentiable (by simp) 0), hΦ_0]
        ext w; constructor
        · rintro ⟨a, rfl⟩; exact ⟨fderiv ℝ (Φ : Euc 2 → Euc 2) 0 a, rfl⟩
        · rintro ⟨b, rfl⟩; obtain ⟨a, rfl⟩ := hΦ_bij0.2 b; exact ⟨a, rfl⟩
      have hrg2 : LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D C_x.disc ∘ fun u => u_x.1 + u) 0).toLinearMap =
          LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D C_x.disc) u_x.1).toLinearMap := by
        have hadd_d : HasFDerivAt (fun u : Euc 2 => u_x.1 + u) (ContinuousLinearMap.id ℝ (Euc 2)) 0 := by
          have h := (hasFDerivAt_const u_x.1 (0 : Euc 2)).add (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)); rwa [zero_add] at h
        change LinearMap.range (fderiv ℝ ((e ∘ discCoreMap4D C_x.disc) ∘ fun u => u_x.1 + u) 0).toLinearMap = _
        rw [fderiv_comp (0 : Euc 2) (by rw [add_zero]; exact he_x) hadd_d.differentiableAt, add_zero,
          hadd_d.fderiv, ContinuousLinearMap.comp_id]
      rw [hrg1, hrg2, sup_comm]; exact htr_e
    have h0_eq : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact tube4d_transverse_fst_block_bij (s₀ := 0) (H := H_start)
      (by rw [h0_eq]; exact hΨ_cd.contMDiffAt) (by rw [h0_eq]; exact hΨ_bij 0 h0_U0)
      hFs_cd.contMDiffAt hFs_bij0
      (hHs_cd0.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrHs0))) hHs_0
      (by filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrHs0)] with w hw
          rw [h0_eq, zero_add]; exact (hHs_lift0 w hw).2) htr_symm
  let g_start : Euc 2 → Euc 2 := fun u => euc4FstCLM (H_start (ι₁ u))
  have hgs_cd : ContDiffOn ℝ ∞ g_start (Metric.ball (0 : Euc 2) r_Hs0) := by
    refine euc4FstCLM.contDiff.comp_contDiffOn (hHs_cd0.comp ι₁.contDiff.contDiffOn fun u hu => ?_)
    rw [mem_ball_zero_iff] at hu ⊢
    have hsq : ‖ι₁ u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [ι₁, euc2ProdToEuc4CLM, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, hu, norm_nonneg (ι₁ u), norm_nonneg u]
  have hgs_0 : g_start 0 = 0 := by dsimp only [g_start]; rw [map_zero, hHs_0, map_zero]
  have hgs_fd0 : fderiv ℝ g_start 0 = euc4FstCLM.comp ((fderiv ℝ H_start 0).comp ι₁) := by
    have h1 : DifferentiableAt ℝ H_start 0 :=
      (hHs_cd0.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrHs0))).differentiableAt (by simp)
    have h1' : DifferentiableAt ℝ H_start (ι₁ 0) := by rw [map_zero]; exact h1
    change fderiv ℝ (euc4FstCLM ∘ (H_start ∘ ι₁)) 0 = _
    rw [fderiv_comp (0 : Euc 2) euc4FstCLM.differentiableAt (h1'.comp (0 : Euc 2) ι₁.differentiableAt),
      euc4FstCLM.fderiv, fderiv_comp (0 : Euc 2) h1' ι₁.differentiableAt,
      map_zero, ι₁.fderiv]
  let eAs : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ g_start 0).toLinearMap (hgs_fd0 ▸ hAs_bij)).toContinuousLinearEquiv
  have hgs_fd_cont : ContinuousAt (fun u => eAs.symm.toContinuousLinearMap.comp (fderiv ℝ g_start u) -
      ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2) eAs.symm.toContinuousLinearMap).continuous.continuousAt.comp
      ((hgs_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrHs0))).continuousAt_fderiv (by simp))).sub
      continuousAt_const
  have hgs_err0 : eAs.symm.toContinuousLinearMap.comp (fderiv ℝ g_start 0) - ContinuousLinearMap.id ℝ (Euc 2) = 0 := by
    apply ContinuousLinearMap.ext; intro v
    have hev : eAs.symm (eAs v) = v := eAs.symm_apply_apply v
    change eAs.symm (eAs v) - v = 0
    rw [hev, sub_self]
  obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_norm continuous_const) 0 (by rw [norm_zero]; norm_num : ‖(0 : Euc 2 →L[ℝ] Euc 2)‖ < 1 / 2)
  obtain ⟨r1, hr10, hr1⟩ := Metric.mem_nhds_iff.mp
    (hgs_fd_cont.preimage_mem_nhds (by rw [hgs_err0]; exact Metric.ball_mem_nhds 0 hδ0))
  let r_Hs_ax : ℝ := min r1 r_Hs0
  have hrHsax0 : 0 < r_Hs_ax := lt_min hr10 hrHs0
  have hgs_near : ∀ u ∈ Metric.ball (0 : Euc 2) r_Hs_ax,
      ‖eAs.symm.toContinuousLinearMap.comp (fderiv ℝ g_start u) - ContinuousLinearMap.id ℝ (Euc 2)‖ < 1 / 2 :=
    fun u hu => hδ (hr1 (Metric.ball_subset_ball (min_le_left _ _) hu))
  refine ⟨r_Hs_ax, H_start, hrHsax0, hHs_cd0.mono (Metric.ball_subset_ball (min_le_right _ _)),
    hHs_0, hHs_bij, hAs_bij, ?_, fun w hw => hHs_lift0 w (Metric.ball_subset_ball (min_le_right _ _) hw)⟩
  intro u hu0 hult hzero
  let φ : Euc 2 → Euc 2 := fun y => eAs.symm (g_start y) - y
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : Euc 2) r_Hs_ax) :=
    (eAs.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hgs_cd.mono (Metric.ball_subset_ball (min_le_right _ _)))).sub contDiffOn_id
  have hφ_lip : ∀ y ∈ Metric.ball (0 : Euc 2) r_Hs_ax, ‖fderiv ℝ φ y‖ ≤ 1 / 2 := fun y hy => by
    have hd : DifferentiableAt ℝ g_start y :=
      (hgs_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_right _ _) hy))).differentiableAt (by simp)
    have hfd : fderiv ℝ φ y = eAs.symm.toContinuousLinearMap.comp (fderiv ℝ g_start y) - ContinuousLinearMap.id ℝ (Euc 2) :=
      ((eAs.symm.toContinuousLinearMap.hasFDerivAt.comp y hd.hasFDerivAt).sub (hasFDerivAt_id y)).fderiv
    rw [hfd]; exact (hgs_near y hy).le
  have hmv := (convex_ball (0 : Euc 2) r_Hs_ax).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
    hφ_lip (Metric.mem_ball_self hrHsax0) (mem_ball_zero_iff.mpr hult)
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [hgs_0, map_zero, sub_zero]
  have hφu : φ u = -u := by
    dsimp only [φ]; have hgu : g_start u = 0 := hzero; rw [hgu, map_zero, zero_sub]
  rw [hφu, hφ0, sub_zero, sub_zero, norm_neg] at hmv; linarith only [hmv, hu0]

omit [SecondCountableTopology M] in
/-- **Outer Ramp Disjointness from Closed Set (`s2b_exists_outer_ramp_disj_closed`)**:
If a closed set `Z ⊆ M` is disjoint from `Set.range b.map`, then there exists `r_bdy ∈ [1/2, 1)`
such that the full-width outer ramp `C.disc.framing '' {p | r_bdy ≤ ‖p.1‖}` is disjoint from `Z`. -/
theorem s2b_exists_outer_ramp_disj_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {Z : Set M} (hZ_cl : IsClosed Z)
    (hBdy_Z : Disjoint (Set.range b.map) Z) :
    ∃ r_bdy : ℝ, 1 / 2 ≤ r_bdy ∧ r_bdy < 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | r_bdy ≤ ‖(p.1 : Euc 2)‖}) Z := by
  let U : Set Euc4 := C.disc.extMap ⁻¹' Zᶜ
  have hU_open : IsOpen U := hZ_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous
  have hAtt_sub : s2bAttachingCompact ⊆ U := fun z hz => by
    let p : attachingRegion := ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    change C.disc.extMap z ∉ Z
    rw [← hpz, C.disc.extMap_eq p.1, C.disc.agrees_boundary p]
    exact Set.disjoint_left.mp hBdy_Z ⟨p, rfl⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hU_open hAtt_sub
  let r_bdy : ℝ := max (1 / 2) (1 - δ / 2)
  refine ⟨r_bdy, le_max_left _ _, max_lt (by norm_num) (by linarith only [hδ0]), ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩
  have hp_pos : 0 < ‖(p.1 : Euc 2)‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hp)
  have hp_le1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  let θ : Euc 2 := ‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)
  have hθ_n : ‖θ‖ = 1 := by
    dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
  let z_att : Euc4 := euc2ProdToEuc4 (θ, p.2.1)
  have hz_att : z_att ∈ s2bAttachingCompact :=
    ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ_n],
     by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  have hdist : dist (handleToEuc4 p) z_att < δ := by
    rw [dist_eq_norm]
    have hsub : handleToEuc4 p - z_att = euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0) := by
      have hp_eq : (p.1 : Euc 2) - θ = (‖(p.1 : Euc 2)‖ - 1) • θ := by
        dsimp only [θ]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [← hp_eq]; ext i; fin_cases i <;>
        simp [handleToEuc4, z_att, euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0)‖ ^ 2 = (1 - ‖(p.1 : Euc 2)‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ_n] at this
        simpa [Real.norm_eq_abs] using this.symm
      nlinarith only [h1]
    have hnorm : ‖euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0)‖ = 1 - ‖(p.1 : Euc 2)‖ := by
      nlinarith only [hsq, hp_le1, norm_nonneg (euc2ProdToEuc4 ((‖(p.1 : Euc 2)‖ - 1) • θ, 0))]
    have hp' : r_bdy ≤ ‖(p.1 : Euc 2)‖ := hp
    rw [hnorm]; linarith only [(le_max_right _ _).trans hp', hδ0]
  rw [← C.disc.extMap_eq p]
  exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨z_att, hz_att, hdist⟩)

omit [SecondCountableTopology M] in
/-- **Normal-Thinning Disjointness from Closed Obstacle (`s2b_exists_thinNormal_disj_closed`)**:
If a closed set `Z ⊆ M` is disjoint from `C.disc.core '' K_dom` (`K_dom ⊆ ClosedD2` closed) and from
`Set.range b.map`, then for all sufficiently large `r₀ < 1` and small `ρ' > 0`, the thinned framing
`(C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing '' {p | p.1 ∈ K_dom}` is disjoint from `Z`. -/
theorem s2b_exists_thinNormal_disj_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {K_dom : Set ClosedD2} (hK_cl : IsClosed K_dom)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hCore_Z : Disjoint (C.disc.core '' K_dom) Z)
    (hBdy_Z : Disjoint (Set.range b.map) Z) :
    ∃ (r_thin ρ_thin : ℝ), 1 / 2 ≤ r_thin ∧ r_thin < 1 ∧ 0 < ρ_thin ∧ ρ_thin ≤ 1 ∧
      ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
        r_thin ≤ r₀ → ρ' ≤ ρ_thin →
        Disjoint ((C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing '' {p : StandardHandle | p.1 ∈ K_dom}) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨r_bdy, hrbdy_lo, hrbdy_lt1, hRamp_Z⟩ := s2b_exists_outer_ramp_disj_closed C hZ_cl hBdy_Z
  let A : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' K_dom
  have hA_cpt : IsCompact A :=
    hK_cl.isCompact.image (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  let U : Set Euc4 := C.disc.extMap ⁻¹' Zᶜ
  have hU_open : IsOpen U := hZ_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous
  have hA_sub : A ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    change C.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ Z
    rw [C.disc.extMap_eq]
    exact Set.disjoint_left.mp hCore_Z ⟨u, hu, rfl⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := hA_cpt.exists_thickening_subset_open hU_open hA_sub
  let ρ_thin : ℝ := min 1 (δ / 2)
  refine ⟨r_bdy, ρ_thin, hrbdy_lo, hrbdy_lt1, lt_min zero_lt_one (half_pos hδ0), min_le_left _ _,
    fun {ρ' r₀} hρ'0 hρ'1 hr0 hr1 hrb_le hρ_le => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hpK, rfl⟩
  by_cases hge : r_bdy ≤ ‖(p.1 : Euc 2)‖
  · let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
    have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
    have hmem : (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p ∈
        C.disc.framing '' {q : StandardHandle | r_bdy ≤ ‖(q.1 : Euc 2)‖} :=
      ⟨(p.1, ⟨s • (p.2 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith only [hs0, hs1, mem_closedBall_zero_iff.mp p.2.2]⟩), hge, rfl⟩
    exact Set.disjoint_left.mp hRamp_Z hmem
  · push Not at hge
    have hle_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := hge.le.trans hrb_le
    rw [← (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap_eq p]
    change C.disc.extMap (thinNormalMap4D ρ' r₀ (euc2ProdToEuc4 (p.1.1, p.2.1))) ∉ Z
    have heq : (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) =
        C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ' • p.2.1)) :=
      SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0 hr1 hle_r0
    change (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1)) ∉ Z
    rw [heq]
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨p.1, hpK, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (p.1.1, ρ' • p.2.1) - euc2ProdToEuc4 (p.1.1, 0) = euc2ProdToEuc4 (0, ρ' • p.2.1) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), ρ' • p.2.1)‖ ^ 2 = ‖ρ' • p.2.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs]
    have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), ρ' • p.2.1)‖ = ‖ρ' • p.2.1‖ := by
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), ρ' • p.2.1)), norm_nonneg (ρ' • p.2.1)]
    have hρp : ‖ρ' • p.2.1‖ ≤ ρ' := by
      rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
      exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
    have hρ_lt : ρ' < δ := lt_of_le_of_lt (hρ_le.trans (min_le_right _ _)) (half_lt_self hδ0)
    linarith only [hnm, hρp, hρ_lt]

private lemma s2b_modelPunc_chord_bounds {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hcd : z ∈ torusChordOpenDom) :
    1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
    ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ ≤ 1 := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hv0 : |v.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv).trans_lt (by norm_num)
  have hv1 : |v.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv).trans_lt (by norm_num)
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hsq := torusChordInv_fst_norm_sq hcd; rw [k1, k2] at hsq
  have hp' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hp
  have hve : (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).2 = v.1 := by
    unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
  exact ⟨by nlinarith only [hsq, hp', norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1],
    by rwa [hve]⟩

omit [SecondCountableTopology M] in
/-- **Pushed Punctured-Cap Body Adapter (`s2b_pushed_punctured_cap_body_of_glued`)**:
Given a base cap `C`, `g ≥ 1` punctures `u_s j` with glued neck families `G j`
(`SwarmV5.SwarmGluedNeckFamily`), and external thinning bounds `(r_ext, ρ_ext)` certifying that
`C'` avoids each `K_neck j` (away from `u_s j`) and each outer shell, builds a single thinned cap
`C' = C.thinNormal hρ'0 hρ'1 hr0 hr1` (`r_ext ≤ r₀ < 1`, `0 < ρ' ≤ ρ_ext`) satisfying ALL body
fields of `SwarmOblig2BPushedCapBranchData.punctured`: `hC_inj`, `hseam_glue`, `hbase_inter_torus`,
and `hseam_open`! -/
theorem s2b_pushed_punctured_cap_body_of_glued
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {g : ℕ} (hg : 1 ≤ g)
    (u_s : Fin g → Euc 2)
    {L R_cap ε_cap r_H : Fin g → ℝ}
    {Ψ : Fin g → Euc4 → M}
    {T_end : Fin g → Bool → Euc4 → M}
    (G : ∀ j : Fin g, SwarmV5.SwarmGluedNeckFamily (Ψ j)
      (fun w => C.disc.extMap (euc2ProdToEuc4 (u_s j + euc4FstCLM w, euc4SndCLM w)))
      (T_end j) (L j) (R_cap j) (ε_cap j) (r_H j))
    (hrH_in : ∀ j, ‖u_s j‖ + r_H j / 2 < 1)
    (hu_gap : Pairwise fun j₁ j₂ => (G j₁).r + (G j₂).r < ‖u_s j₁ - u_s j₂‖)
    (hCore_inj_off : Set.InjOn C.disc.core {u : ClosedD2 | ∀ j : Fin g, (u : Euc 2) ≠ u_s j})
    {r_ext ρ_ext : ℝ} (hrext0 : 0 < r_ext) (hrext1 : r_ext < 1) (hρext0 : 0 < ρ_ext) (hρext1 : ρ_ext ≤ 1)
    (hBase_far_disj_Kneck : ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
      r_ext ≤ r₀ → ρ' ≤ ρ_ext → ∀ j,
        Disjoint ((C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
          {p : StandardHandle | r_H j / 2 < ‖(p.1 : Euc 2) - u_s j‖}) (G j).K_neck)
    (hBase_disj_outerShell : ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
      r_ext ≤ r₀ → ρ' ≤ ρ_ext → ∀ j,
        Disjoint (Set.range (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing)
          (T_end j (G j).sgnV1 '' (swarmFullThickTorus4D ∩
            {w : Euc4 | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 +
              ‖torusThickInvPhi w - torusBaseE0‖ ^ 2}) ∪
           T_end j (G j).sgnV1 '' (torusChordMap '' {w : Euc4 |
            (G j).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
            ‖(euc4ToEuc2Prod w).2‖ ≤ ρ'}))) :
    ∃ (ρ' r₀ : ℝ) (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
      r_ext ≤ r₀ ∧ ρ' ≤ ρ_ext ∧ (∀ j, ρ' ≤ (G j).ρ_max) ∧
      (∀ j, ‖u_s j‖ + (G j).r < 1) ∧
      let C' := C.thinNormal hρ'0 hρ'1 hr0 hr1
      Set.InjOn C'.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, (G j).r ≤ ‖(p.1 : Euc 2) - u_s j‖}) ∧
      (∀ (j : Fin g) (p : attachingRegion),
        C'.disc.extMap (handleToEuc4 (⟨u_s j + (G j).r • (p.1.1 : Euc 2), by
          rw [mem_closedBall_zero_iff]
          have h1 : ‖u_s j + (G j).r • (p.1.1 : Euc 2)‖ ≤ ‖u_s j‖ + (G j).r := by
            calc ‖u_s j + (G j).r • (p.1.1 : Euc 2)‖
                ≤ ‖u_s j‖ + ‖(G j).r • (p.1.1 : Euc 2)‖ := norm_add_le _ _
              _ = ‖u_s j‖ + (G j).r := by rw [norm_smul, Real.norm_of_nonneg (G j).hr_pos.le,
                  mem_sphere_zero_iff_norm.mp p.2, mul_one]
          linarith only [h1, (G j).hr_lt_rH, hrH_in j, (G j).hr_pos]⟩, p.1.2)) =
        (G j).torusMap ρ' (torusThickMap
          ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.1.1 ((G j).seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1)) ∧
      (∀ j : Fin g,
        (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g, (G l).r ≤ ‖(p.1 : Euc 2) - u_s l‖})) ∩
          ((G j).torusMap ρ' '' modelPuncturedTorus4D) =
        C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - u_s j‖ = (G j).r})) ∧
      (∀ (j : Fin g) (p : StandardHandle),
        ‖(p.1 : Euc 2) - u_s j‖ = (G j).r → (p.2 : Euc 2) ∈ OpenD2 →
        ∃ W : Set M, IsOpen W ∧ C'.disc.extMap (handleToEuc4 p) ∈ W ∧
          W ⊆ C'.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
                {q : StandardHandle | ∀ l : Fin g, (G l).r < ‖(q.1 : Euc 2) - u_s l‖})) ∪
              ((G j).torusMap ρ' '' modelPuncturedTorus4DInt) ∪
              C'.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u_s j‖ = (G j).r} ∩
                {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2}))) := by
  classical
  let K_base : Set ClosedD2 := {u : ClosedD2 | ∀ j : Fin g, (G j).r ≤ ‖(u : Euc 2) - u_s j‖}
  have hKbase_cl : IsClosed K_base := by
    have hEq : K_base = ⋂ j : Fin g, {u : ClosedD2 | (G j).r ≤ ‖(u : Euc 2) - u_s j‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
  have hKbase_inj : Set.InjOn C.disc.core K_base :=
    hCore_inj_off.mono (by
      intro u hu j heq
      have hle := hu j; rw [heq, sub_self, norm_zero] at hle; linarith only [hle, (G j).hr_pos])
  obtain ⟨r_inj, ρ_inj, hrinj0, hrinj1, hρinj0, hρinj1, hThinInj⟩ :=
    C.exists_thinNormal_injOn_punctured_v5 hKbase_cl hKbase_inj
  have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let ρ' : ℝ := min (min ρ_ext ρ_inj) (Finset.univ.inf' hFin_ne fun j => (G j).ρ_max)
  have hρ'0 : 0 < ρ' := lt_min (lt_min hρext0 hρinj0) ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => (G j).hρ_pos)
  have hρ'_ext : ρ' ≤ ρ_ext := (min_le_left _ _).trans (min_le_left _ _)
  have hρ'_inj : ρ' ≤ ρ_inj := (min_le_left _ _).trans (min_le_right _ _)
  have hρ'1 : ρ' ≤ 1 := hρ'_ext.trans hρext1
  have hρ'_max : ∀ j : Fin g, ρ' ≤ (G j).ρ_max := fun j =>
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  let m_rad : ℝ := Finset.univ.sup' hFin_ne fun j => ‖u_s j‖ + r_H j / 2
  have hm_lt1 : m_rad < 1 := (Finset.sup'_lt_iff hFin_ne).mpr fun j _ => hrH_in j
  let r₀ : ℝ := max (max r_ext r_inj) ((m_rad + 1) / 2)
  have hr0_pos : 0 < r₀ := lt_of_lt_of_le hrext0 ((le_max_left _ _).trans (le_max_left _ _))
  have hr0_lt1 : r₀ < 1 := max_lt (max_lt hrext1 hrinj1) (by linarith only [hm_lt1])
  have hr_ext_le : r_ext ≤ r₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hr_inj_le : r_inj ≤ r₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hu_rH_lt_r0 : ∀ j : Fin g, ‖u_s j‖ + r_H j / 2 < r₀ := fun j => by
    have hle : ‖u_s j‖ + r_H j / 2 ≤ m_rad :=
      Finset.le_sup' (f := fun j => ‖u_s j‖ + r_H j / 2) (Finset.mem_univ j)
    exact lt_of_lt_of_le (by linarith only [hle, hm_lt1]) (le_max_right _ _)
  have hu_r_lt_r0 : ∀ j : Fin g, ‖u_s j‖ + (G j).r < r₀ := fun j => by
    linarith only [(G j).hr_pos, (G j).hr_lt_rH, hu_rH_lt_r0 j]
  have hu_in : ∀ j : Fin g, ‖u_s j‖ + (G j).r < 1 := fun j => (hu_r_lt_r0 j).trans hr0_lt1
  let C' : SmoothCap4D b := C.thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
  refine ⟨ρ', r₀, hρ'0, hρ'1, hr0_pos, hr0_lt1, hr_ext_le, hρ'_ext, hρ'_max, hu_in,
    hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 hr_inj_le hρ'_inj, ?_, ?_, ?_⟩
  · -- `hseam_glue`
    intro j p
    have hnorm_le : ‖u_s j + (G j).r • (p.1.1 : Euc 2)‖ ≤ r₀ := by
      have h1 : ‖u_s j + (G j).r • (p.1.1 : Euc 2)‖ ≤ ‖u_s j‖ + (G j).r := by
        calc ‖u_s j + (G j).r • (p.1.1 : Euc 2)‖
            ≤ ‖u_s j‖ + ‖(G j).r • (p.1.1 : Euc 2)‖ := norm_add_le _ _
          _ = ‖u_s j‖ + (G j).r := by rw [norm_smul, Real.norm_of_nonneg (G j).hr_pos.le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
      exact h1.trans (hu_r_lt_r0 j).le
    change C'.disc.extMap (euc2ProdToEuc4 (u_s j + (G j).r • (p.1.1 : Euc 2), p.1.2.1)) = _
    rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hnorm_le]
    have hgl := (G j).hseam_glue hρ'0 (hρ'_max j) p
    have hfst : euc4FstCLM (euc2ProdToEuc4 ((G j).r • p.1.1.1, ρ' • p.1.2.1)) = (G j).r • p.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 ((G j).r • p.1.1.1, ρ' • p.1.2.1)) = ρ' • p.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simpa only [hfst, hsnd] using hgl
  · -- `hbase_inter_torus`
    intro j; ext y; constructor
    · rintro ⟨⟨_, ⟨p, hp_all, rfl⟩, rfl⟩, ⟨z, hz_dom, hz_eq⟩⟩
      by_cases hch : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
      · have hbd := s2b_modelPunc_chord_bounds hz_dom hch.1
        rcases eq_or_lt_of_le hbd.1 with hq_eq | hq_gt
        · rcases hz_dom with ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, _⟩, rfl⟩
          have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
          have hv0 : |v.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans hv).trans_lt (by norm_num)
          have hv1 : |v.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans hv).trans_lt (by norm_num)
          obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open
            (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
          have hsq := torusChordInv_fst_norm_sq hch.1; rw [k1, k2, ← hq_eq] at hsq
          have hbdry : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 = 1 / 16 := by linarith only [hsq]
          let s : BoundaryS1 := (G j).seamParam.symm ⟨(θ, φ), hbdry⟩
          have hss : (G j).seamParam s = ⟨(θ, φ), hbdry⟩ := (G j).seamParam.apply_symm_apply _
          let ar : attachingRegion := ⟨(⟨s.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.2).le⟩, v), s.2⟩
          have hu_le_r0 : ‖u_s j + (G j).r • s.1‖ ≤ r₀ := by
            have h1 : ‖u_s j + (G j).r • s.1‖ ≤ ‖u_s j‖ + (G j).r := by
              calc ‖u_s j + (G j).r • s.1‖ ≤ ‖u_s j‖ + ‖(G j).r • s.1‖ := norm_add_le _ _
                _ = ‖u_s j‖ + (G j).r := by rw [norm_smul, Real.norm_of_nonneg (G j).hr_pos.le,
                    mem_sphere_zero_iff_norm.mp s.2, mul_one]
            exact h1.trans (hu_r_lt_r0 j).le
          let qH : StandardHandle :=
            (⟨u_s j + (G j).r • s.1, mem_closedBall_zero_iff.mpr (hu_le_r0.trans hr0_lt1.le)⟩, v)
          refine ⟨handleToEuc4 qH, ⟨qH, ?_, rfl⟩, ?_⟩
          · change ‖u_s j + (G j).r • s.1 - u_s j‖ = (G j).r
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (G j).hr_pos.le,
              mem_sphere_zero_iff_norm.mp s.2, mul_one]
          · change C'.disc.extMap (euc2ProdToEuc4 (u_s j + (G j).r • s.1, v.1)) = _
            rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hu_le_r0]
            have hgl := (G j).hseam_glue hρ'0 (hρ'_max j) ar
            have hfst : euc4FstCLM (euc2ProdToEuc4 ((G j).r • s.1, ρ' • v.1)) = (G j).r • s.1 := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsnd : euc4SndCLM (euc2ProdToEuc4 ((G j).r • s.1, ρ' • v.1)) = ρ' • v.1 := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hst1 : ((G j).seamParam s).1.1.1 = θ.1 := congrArg (fun x : torusPuncturedBdry => x.1.1.1) hss
            have hst2 : ((G j).seamParam s).1.2.1 = φ.1 := congrArg (fun x : torusPuncturedBdry => x.1.2.1) hss
            dsimp only [ar] at hgl
            rw [hfst, hsnd, hst1, hst2] at hgl
            exact hgl.trans hz_eq
        · exfalso
          by_cases hnear : ‖(p.1 : Euc 2) - u_s j‖ ≤ r_H j / 2
          · have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
              have htri := norm_add_le (u_s j) ((p.1 : Euc 2) - u_s j)
              rw [add_sub_cancel] at htri; linarith only [htri, hnear, hu_rH_lt_r0 j]
            have hp_ext : C'.disc.extMap (handleToEuc4 p) =
                C.disc.extMap (euc2ProdToEuc4 (u_s j + ((p.1 : Euc 2) - u_s j), ρ' • p.2.1)) := by
              rw [add_sub_cancel]; exact SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0
            have hws : ‖ρ' • (p.2 : Euc 2)‖ ≤ ρ' := by
              rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
              exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
            have hfst : euc4FstCLM (euc2ProdToEuc4 ((p.1 : Euc 2) - u_s j, ρ' • p.2.1)) = (p.1 : Euc 2) - u_s j := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsnd : euc4SndCLM (euc2ProdToEuc4 ((p.1 : Euc 2) - u_s j, ρ' • p.2.1)) = ρ' • p.2.1 := by
              change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            exact (G j).hstart_local_disj hρ'0 (hρ'_max j) z hz_dom ⟨hch.1, hq_gt, hch.2.le⟩
              ((p.1 : Euc 2) - u_s j) (ρ' • p.2.1) (hp_all j) hnear hws
              (by simpa only [hfst, hsnd] using hz_eq.trans hp_ext)
          · push Not at hnear
            have hsh := (G j).himg_sub_sharp hρ'0 (hρ'_max j) ⟨z, hz_dom, rfl⟩
            rw [hz_eq, C'.disc.extMap_eq p] at hsh
            rcases hsh with (hK | hFar) | hAnn
            · exact Set.disjoint_left.mp (hBase_far_disj_Kneck hρ'0 hρ'1 hr0_pos hr0_lt1 hr_ext_le hρ'_ext j)
                ⟨p, hnear, rfl⟩ hK
            · exact Set.disjoint_left.mp (hBase_disj_outerShell hρ'0 hρ'1 hr0_pos hr0_lt1 hr_ext_le hρ'_ext j)
                ⟨p, rfl⟩ (Or.inl hFar)
            · exact Set.disjoint_left.mp (hBase_disj_outerShell hρ'0 hρ'1 hr0_pos hr0_lt1 hr_ext_le hρ'_ext j)
                ⟨p, rfl⟩ (Or.inr hAnn)
      · exfalso
        have hout := (G j).houter_torus_sub hρ'0 (hρ'_max j) z hz_dom hch
        rw [hz_eq, C'.disc.extMap_eq p] at hout
        exact Set.disjoint_left.mp (hBase_disj_outerShell hρ'0 hρ'1 hr0_pos hr0_lt1 hr_ext_le hρ'_ext j) ⟨p, rfl⟩ hout
    · rintro ⟨_, ⟨p, hp_eq, rfl⟩, rfl⟩
      have hp_eq' : ‖(p.1 : Euc 2) - u_s j‖ = (G j).r := hp_eq
      refine ⟨⟨handleToEuc4 p, ⟨p, fun l => ?_, rfl⟩, rfl⟩, ?_⟩
      · by_cases hlj : l = j
        · subst hlj; exact hp_eq'.ge
        · have hgap := hu_gap hlj
          have htri := norm_sub_le ((p.1 : Euc 2) - u_s l) ((p.1 : Euc 2) - u_s j)
          rw [show ((p.1 : Euc 2) - u_s l) - ((p.1 : Euc 2) - u_s j) = u_s j - u_s l by abel,
            norm_sub_rev (u_s j) (u_s l)] at htri; linarith only [hp_eq', hgap, htri]
      · let s : BoundaryS1 := ⟨((G j).r)⁻¹ • (p.1.1 - u_s j), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (G j).hr_pos.le),
            hp_eq', inv_mul_cancel₀ (G j).hr_pos.ne']⟩
        have hps : u_s j + (G j).r • s.1 = p.1.1 := by
          dsimp only [s]; rw [smul_smul, mul_inv_cancel₀ (G j).hr_pos.ne', one_smul, add_sub_cancel]
        let ar : attachingRegion := ⟨(⟨s.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp s.2).le⟩, p.2), s.2⟩
        let sp := (G j).seamParam s
        refine ⟨torusThickMap sp.1.1.1 sp.1.2.1 p.2.1, ⟨(sp.1, p.2), ⟨sp.2.ge, Set.mem_univ _⟩, rfl⟩, ?_⟩
        have hp_le_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := by
          have htri := norm_add_le (u_s j) ((p.1 : Euc 2) - u_s j)
          rw [add_sub_cancel] at htri; linarith only [hp_eq', htri, hu_r_lt_r0 j]
        have hgl := (G j).hseam_glue hρ'0 (hρ'_max j) ar
        have hfst : euc4FstCLM (euc2ProdToEuc4 ((G j).r • s.1, ρ' • p.2.1)) = (G j).r • s.1 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsnd : euc4SndCLM (euc2ProdToEuc4 ((G j).r • s.1, ρ' • p.2.1)) = ρ' • p.2.1 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        change (G j).torusMap ρ' (torusThickMap sp.1.1.1 sp.1.2.1 p.2.1) = C'.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1))
        rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hp_le_r0, ← hps]
        simpa only [ar, sp, hfst, hsnd] using hgl.symm
  · -- `hseam_open`
    intro j p hpr hpv
    exact SwarmV5.swarmS1_seam_open_of_outer_collar
      (fun l => (G l).hr_pos) hu_in hu_gap
      ((G j).htor_open hρ'0 (hρ'_max j))
      ((G j).htor_cd hρ'0 (hρ'_max j))
      ((G j).htor_bij hρ'0 (hρ'_max j))
      (b_q := (G j).b_q) (j := j) (a_thr := r₀) (hu_r_lt_r0 j)
      (fun q v hq1 hq2 hv => by
        obtain ⟨hdom, heq⟩ := (G j).houter_collar hρ'0 (hρ'_max j) q v hq1 hq2 hv
        refine ⟨hdom, fun hxr0 => ?_⟩
        rw [SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0_pos hr0_lt1 hxr0.le]
        have hfst : euc4FstCLM (euc2ProdToEuc4 ((G j).r • SwarmV5.swarmNeckU (G j).b_q q, ρ' • v)) =
            (G j).r • SwarmV5.swarmNeckU (G j).b_q q := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsnd : euc4SndCLM (euc2ProdToEuc4 ((G j).r • SwarmV5.swarmNeckU (G j).b_q q, ρ' • v)) = ρ' • v := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hfst, hsnd] at heq; exact heq)
      p hpr hpv

end PushedCapAdapter

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s2b_exists_start_transition_4d
#print axioms Poincare4DModern.Core.s2b_exists_outer_ramp_disj_closed
#print axioms Poincare4DModern.Core.s2b_exists_thinNormal_disj_closed
#print axioms Poincare4DModern.Core.s2b_pushed_punctured_cap_body_of_glued
