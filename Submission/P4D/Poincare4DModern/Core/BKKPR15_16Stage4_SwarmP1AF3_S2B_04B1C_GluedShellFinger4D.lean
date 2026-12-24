import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1B_ShellCapDisjointness4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckGlue4D_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` — Module S2B_04B1C: Glued Shell-Finger Builder
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1C_GluedShellFinger4D`)

Wraps `SwarmV5.exists_glued_neck_torus_chart_4d` at exact pre-`r_hit` `r_H`, producing a
`SwarmV5.SwarmGluedNeckFamily` whose `K_neck` lies inside any prescribed open neighborhood `U_neck`
of the finger arc.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section GluedShellFinger

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
omit [SecondCountableTopology M] in
/-- **Single-Puncture Glued Shell Finger (`s2b_exists_glued_shell_finger_4d`)**:
Wraps `SwarmV5.exists_glued_neck_torus_chart_4d` at exact `r_H` (chosen BEFORE `r_hit` and `ε_s`!),
requiring ONLY `Set.range C_y.disc.core` to avoid `T_end false '' farT(r_H)` (certified uniformly by
`s2b_cap_core_disj_shell_far` + `s2b_stage1Shell_threshold`), and shrinking `(R_cap, ε_cap)` so the
entire guide box stays inside ANY prescribed open neighborhood `U_neck` of the finger arc! -/
theorem s2b_exists_glued_shell_finger_4d
    {G_y : Euc4 → M} {UG_y V_inj : Set Euc4}
    (hUG_open : IsOpen UG_y)
    (hGy_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_y UG_y)
    (hGy_bij : ∀ z ∈ UG_y, Function.Bijective (fderiv ℝ (chartAt Euc4 (G_y z) ∘ G_y) z))
    (hV_UG : V_inj ⊆ UG_y) (hGy_inj : Set.InjOn G_y V_inj)
    {K_obs : Set M} {b_y : FramedDiskBoundary M K_obs}
    (C_y : SmoothCap4D b_y) {isB_y : Bool}
    (tr : S2BCollarTransition G_y V_inj C_y isB_y)
    {r_0 r_1 r_col r_hit τ_p : ℝ}
    (hr0 : 0 < r_0) (hr0_r1 : r_0 < r_1) (hr1_rcol : r_1 < r_col)
    (hrcol_rhit : r_col < r_hit) (_hrhit_lt1 : r_hit < 1)
    (H : Euc 2 ≃ₜ Euc 2) (hH_cd : ContDiff ℝ ∞ H) (_hHinv_cd : ContDiff ℝ ∞ H.symm)
    (hH_out : ∀ u, r_1 ≤ ‖u‖ → H u = u ∧ H.symm u = u)
    {R_Ψ ε_Ψ : ℝ} (hRΨ0 : 0 < R_Ψ) (hεΨ0 : 0 < ε_Ψ)
    (hUΨ_open : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ ∧
      (euc4SndCLM z) 0 ∈ Set.Ioo (-ε_Ψ) ((r_hit - r_0) + ε_Ψ) ∧ |(euc4SndCLM z) 1| < ε_Ψ})
    (hΨ_bij : ∀ z ∈ {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ ∧
      (euc4SndCLM z) 0 ∈ Set.Ioo (-ε_Ψ) ((r_hit - r_0) + ε_Ψ) ∧ |(euc4SndCLM z) 1| < ε_Ψ},
      Function.Bijective (fderiv ℝ (chartAt Euc4
        (C_y.disc.extMap (euc2ProdToEuc4 (H (s2bRayAffFun r_0 (rotAngle2D τ_p torusAntiE0) (euc4SndCLM z)), euc4FstCLM z))) ∘
        fun z => C_y.disc.extMap (euc2ProdToEuc4 (H (s2bRayAffFun r_0 (rotAngle2D τ_p torusAntiE0) (euc4SndCLM z)), euc4FstCLM z))) z))
    (hΨ_inj : Set.InjOn (fun z => C_y.disc.extMap (euc2ProdToEuc4
      (H (s2bRayAffFun r_0 (rotAngle2D τ_p torusAntiE0) (euc4SndCLM z)), euc4FstCLM z)))
      {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ ∧
        (euc4SndCLM z) 0 ∈ Set.Ioo (-ε_Ψ) ((r_hit - r_0) + ε_Ψ) ∧ |(euc4SndCLM z) 1| < ε_Ψ})
    {F_start : Euc4 → M} {H_start : Euc4 → Euc4} {r_H : ℝ}
    (hrH0 : 0 < r_H) (hrH_le : r_H ≤ 1 / 4)
    (hHs_cd : ContDiffOn ℝ ∞ H_start (Metric.ball (0 : Euc4) r_H))
    (hHs0 : H_start 0 = 0)
    (hHs_bij : Function.Bijective (fderiv ℝ H_start 0))
    (hAs_bij : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_start 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHs_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      (euc4ToEuc2Prod (H_start (euc2ProdToEuc4 (u, 0)))).1 ≠ 0)
    (hHs_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H,
      H_start w ∈ {z : Euc4 | ‖euc4FstCLM z‖ < R_Ψ ∧
        (euc4SndCLM z) 0 ∈ Set.Ioo (-ε_Ψ) ((r_hit - r_0) + ε_Ψ) ∧ |(euc4SndCLM z) 1| < ε_Ψ} ∧
      C_y.disc.extMap (euc2ProdToEuc4 (H (s2bRayAffFun r_0 (rotAngle2D τ_p torusAntiE0) (euc4SndCLM (H_start w))),
        euc4FstCLM (H_start w))) = F_start w)
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1)
    (hS_dom_V : ∀ sgn : Bool, ∃ U_T : Set Euc4, IsOpen U_T ∧ swarmFullThickTorus4D ⊆ U_T ∧
      U_T ⊆ swarmParTorusOpenDom ∧ s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn '' U_T ⊆ V_inj)
    (hS_hit : s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false (torusChordMap 0) =
      tr.H (euc2ProdToEuc4 (r_hit • rotAngle2D τ_p torusAntiE0, 0)))
    (hS_ball_V : ∀ w ∈ Metric.ball (0 : Euc4) r_H,
      s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false (torusChordMap w) ∈ tr.V_col ∧
      ‖tr.H_inv (s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false (torusChordMap w)) -
        euc2ProdToEuc4 (r_hit • rotAngle2D τ_p torusAntiE0, 0)‖ < min (min R_Ψ ε_Ψ) (r_col - r_1))
    (hAe_bij : Function.Bijective (euc4SndCLM.comp ((fderiv ℝ (tr.H_inv ∘
        s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false ∘ torusChordMap) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))))
    (hHe_axis : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < r_H →
      euc4SndCLM (tr.H_inv (s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false
        (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0)
    (hRay_hit_W : euc2ProdToEuc4 (r_hit • rotAngle2D τ_p torusAntiE0, 0) ∈ tr.W_col)
    (hCore_disj_far : Disjoint (Set.range C_y.disc.core)
      (G_y '' (s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false '' (swarmFullThickTorus4D ∩
        {z : Euc4 | (r_H / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))))
    {U_neck : Set M} (hUneck_open : IsOpen U_neck)
    (hArc_Uneck : ∀ t ∈ Set.Icc (0 : ℝ) (r_hit - r_0),
      C_y.disc.extMap (euc2ProdToEuc4 (H (s2bRayAffFun r_0 (rotAngle2D τ_p torusAntiE0)
        (WithLp.toLp 2 ![t, 0])), 0)) ∈ U_neck)
    (hArc_in_D2 : ∀ t ∈ Set.Icc (0 : ℝ) (r_hit - r_0),
      H (s2bRayAffFun r_0 (rotAngle2D τ_p torusAntiE0) (WithLp.toLp 2 ![t, 0])) ∈ OpenD2)
    {r_start_max ρ_max_in : ℝ} (hrs_max : 0 < r_start_max) (hρ_max_in : 0 < ρ_max_in) :
    let θ_p := rotAngle2D τ_p torusAntiE0
    let Ψ : Euc4 → M := fun z => C_y.disc.extMap (euc2ProdToEuc4 (H (s2bRayAffFun r_0 θ_p (euc4SndCLM z)), euc4FstCLM z))
    let T_end : Bool → Euc4 → M := fun sgn z =>
      G_y (s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z)
    let L : ℝ := r_hit - r_0
    ∃ (R_cap ε_cap : ℝ) (G : SwarmV5.SwarmGluedNeckFamily Ψ F_start T_end L R_cap ε_cap r_H),
      0 < R_cap ∧ R_cap < R_Ψ ∧ 0 < ε_cap ∧ ε_cap < ε_Ψ ∧
      G.r ≤ r_start_max ∧ G.ρ_max ≤ ρ_max_in ∧
      G.K_neck ⊆ U_neck ∧
      (∀ p : Euc4, ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap →
        (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) →
        |(euc4ToEuc2Prod p).2 1| ≤ ε_cap →
        Ψ p ∈ U_neck ∧ H (s2bRayAffFun r_0 θ_p (euc4SndCLM p)) ∈ OpenD2) := by
  classical
  intro θ_p Ψ T_end L
  have hθn : ‖θ_p‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hL0 : 0 < L := by dsimp only [L]; linarith only [hr0_r1, hr1_rcol, hrcol_rhit]
  let U_Ψ : Set Euc4 :=
    {z | ‖euc4FstCLM z‖ < R_Ψ ∧ (euc4SndCLM z) 0 ∈ Set.Ioo (-ε_Ψ) (L + ε_Ψ) ∧ |(euc4SndCLM z) 1| < ε_Ψ}
  have hΨ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ :=
    C_y.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (((hH_cd.comp (contDiff_s2bRayAffFun r_0 θ_p)).comp euc4SndCLM.contDiff).prodMk
        euc4FstCLM.contDiff)).contMDiff
  -- Step 1: Compactness of `farSet false` and `farSet sgn = farSet false`
  let farDom : Set Euc4 := swarmFullThickTorus4D ∩
    {z : Euc4 | (r_H / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}
  let farSet (sgn : Bool) : Set M := T_end sgn '' farDom
  have hfarSet_eq (sgn : Bool) : farSet sgn = farSet false := by
    ext y; constructor
    · rintro ⟨z, ⟨⟨θ, φ, v, hθ, hφ, hv, rfl⟩, hfar⟩, rfl⟩
      have hv' : ‖tgReflY2D (!sgn) v‖ ≤ 1 := by rw [tgReflY2D_norm]; exact hv
      refine ⟨torusThickMap θ φ (tgReflY2D (!sgn) v), ⟨⟨θ, φ, tgReflY2D (!sgn) v, hθ, hφ, hv', rfl⟩, ?_⟩, ?_⟩
      · have hi1 := torusThickInv_leftInverse_open (θ := θ) (φ := φ) (v := v) hθ hφ
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv).trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num))
        have hi2 := torusThickInv_leftInverse_open (θ := θ) (φ := φ) (v := tgReflY2D (!sgn) v) hθ hφ
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (tgReflY2D (!sgn) v) (0 : Fin 2)).trans hv').trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (tgReflY2D (!sgn) v) (1 : Fin 2)).trans hv').trans_lt (by norm_num))
        change (r_H / 2) ^ 2 ≤ _ at hfar ⊢
        rw [hi1.1, hi1.2.1] at hfar; rw [hi2.1, hi2.2.1]; exact hfar
      · exact congrArg G_y (s2bShellPinched_flip isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hθ hφ hv)
    · rintro ⟨z, ⟨⟨θ, φ, v, hθ, hφ, hv, rfl⟩, hfar⟩, rfl⟩
      have hv' : ‖tgReflY2D (!sgn) v‖ ≤ 1 := by rw [tgReflY2D_norm]; exact hv
      refine ⟨torusThickMap θ φ (tgReflY2D (!sgn) v), ⟨⟨θ, φ, tgReflY2D (!sgn) v, hθ, hφ, hv', rfl⟩, ?_⟩, ?_⟩
      · have hi1 := torusThickInv_leftInverse_open (θ := θ) (φ := φ) (v := v) hθ hφ
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv).trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv).trans_lt (by norm_num))
        have hi2 := torusThickInv_leftInverse_open (θ := θ) (φ := φ) (v := tgReflY2D (!sgn) v) hθ hφ
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (tgReflY2D (!sgn) v) (0 : Fin 2)).trans hv').trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (tgReflY2D (!sgn) v) (1 : Fin 2)).trans hv').trans_lt (by norm_num))
        change (r_H / 2) ^ 2 ≤ _ at hfar ⊢
        rw [hi1.1, hi1.2.1] at hfar; rw [hi2.1, hi2.2.1]; exact hfar
      · have hfl := s2bShellPinched_flip isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hθ hφ hv'
        rw [tgReflY2D_invol] at hfl
        exact congrArg G_y hfl.symm
  choose U_T hUT_open hUT_full hUT_dom hUT_V using hS_dom_V
  have hT_cd : ∀ sgn : Bool, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_end sgn) (U_T sgn) := fun sgn =>
    hGy_cd.comp ((contDiffOn_s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn).mono (hUT_dom sgn)).contMDiffOn
      fun _ hz => hV_UG (hUT_V sgn ⟨_, hz, rfl⟩)
  have hfarDom_cpt : IsCompact farDom := by
    have hfull_cpt : IsCompact swarmFullThickTorus4D := by
      let S := Metric.sphere (0 : Euc 2) 1 ×ˢ (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1)
      have hS_cpt : IsCompact S := (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
      have hEq : swarmFullThickTorus4D = (fun p : Euc 2 × Euc 2 × Euc 2 => torusThickMap p.1 p.2.1 p.2.2) '' S := by
        ext z; constructor
        · rintro ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
          exact ⟨(θ, φ, v), ⟨mem_sphere_zero_iff_norm.mpr hθ, mem_sphere_zero_iff_norm.mpr hφ, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
        · rintro ⟨⟨θ, φ, v⟩, ⟨hθ, hφ, hv⟩, rfl⟩
          exact ⟨θ, φ, v, mem_sphere_zero_iff_norm.mp hθ, mem_sphere_zero_iff_norm.mp hφ, mem_closedBall_zero_iff.mp hv, rfl⟩
      rw [hEq]; refine hS_cpt.image ?_
      have hc1 : Continuous (fun p : Euc 2 × Euc 2 × Euc 2 => (1 + (1 / 4 : ℝ) * p.2.2 0) • p.1) :=
        (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul continuous_fst
      have hc2 : Continuous (fun p : Euc 2 × Euc 2 × Euc 2 => (1 + (1 / 4 : ℝ) * p.2.2 1) • p.2.1) :=
        (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul (continuous_fst.comp continuous_snd)
      exact euc2ProdToEuc4CLM.continuous.comp (hc1.prodMk hc2)
    have hfull_dom : swarmFullThickTorus4D ⊆ torusThickOpenDom := fun _ hz => (s2b_fullThick_sub_openDom hz).1
    have hcont_d : ContinuousOn (fun z : Euc4 => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) swarmFullThickTorus4D :=
      ((((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub continuousOn_const).norm.pow 2).add
        ((((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub continuousOn_const).norm.pow 2)).mono hfull_dom
    have hcl_rel : IsClosed (swarmFullThickTorus4D ∩ {z : Euc4 | (r_H / 2) ^ 2 ≤
        ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) := by
      have hopen : IsOpen (torusThickOpenDom ∩ {z : Euc4 | ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (r_H / 2) ^ 2}) :=
        ((((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub continuousOn_const).norm.pow 2).add
          ((((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub continuousOn_const).norm.pow 2)).isOpen_inter_preimage
          isOpen_torusThickOpenDom isOpen_Iio
      have hEq : swarmFullThickTorus4D ∩ {z : Euc4 | (r_H / 2) ^ 2 ≤
          ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2} =
          swarmFullThickTorus4D \ (torusThickOpenDom ∩ {z : Euc4 |
            ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < (r_H / 2) ^ 2}) := by
        ext z; simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]; constructor
        · rintro ⟨hz1, hz2⟩; exact ⟨hz1, fun h => not_lt_of_ge hz2 h.2⟩
        · rintro ⟨hz1, hnot⟩; exact ⟨hz1, le_of_not_gt fun hlt => hnot ⟨hfull_dom hz1, hlt⟩⟩
      rw [hEq]; exact hfull_cpt.isClosed.sdiff hopen
    exact hfull_cpt.of_isClosed_subset hcl_rel inter_subset_left
  have hfar_cl : IsClosed (farSet false) :=
    (hfarDom_cpt.image_of_continuousOn ((hT_cd false).continuousOn.mono (inter_subset_left.trans (hUT_full false)))).isClosed
  -- Step 2: Shrink `(R_cap, ε_cap)` around the compact arc `[0, L]` in `U_Ψ ∩ Ψ ⁻¹' (U_neck \ farSet false) ∩ (Φ ∘ snd) ⁻¹' OpenD2`!
  let K_arc : Set Euc4 := (fun t : ℝ => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) '' Set.Icc 0 L
  have hKarc_cpt : IsCompact K_arc := by
    refine isCompact_Icc.image ?_
    have h2 : Continuous (fun t : ℝ => (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc 2)) := by
      have hEq : (fun t : ℝ => (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc 2)) = fun t =>
          (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => 0) := by
        funext t; ext i; fin_cases i <;> rfl
      rw [hEq]; refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i; exact continuous_id; exact continuous_const
    exact euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk h2)
  let U_safe : Set Euc4 := U_Ψ ∩ (Ψ ⁻¹' (U_neck ∩ (farSet false)ᶜ)) ∩
    ((fun z : Euc4 => H (s2bRayAffFun r_0 θ_p (euc4SndCLM z))) ⁻¹' OpenD2)
  have hUsafe_open : IsOpen U_safe :=
    (hUΨ_open.inter ((hUneck_open.inter hfar_cl.isOpen_compl).preimage hΨ_cd.continuous)).inter
      (Metric.isOpen_ball.preimage (hH_cd.continuous.comp ((contDiff_s2bRayAffFun r_0 θ_p).continuous.comp euc4SndCLM.continuous)))
  have hKarc_safe : K_arc ⊆ U_safe := by
    rintro _ ⟨t, ht, rfl⟩
    have hf0 : euc4FstCLM (euc2ProdToEuc4 ((0 : Euc 2), WithLp.toLp 2 ![t, 0])) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs0 : euc4SndCLM (euc2ProdToEuc4 ((0 : Euc 2), WithLp.toLp 2 ![t, 0])) = WithLp.toLp 2 ![t, 0] := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hD2 : H (s2bRayAffFun r_0 θ_p (WithLp.toLp 2 ![t, 0])) ∈ OpenD2 := hArc_in_D2 t ht
    refine ⟨⟨⟨by rw [hf0, norm_zero]; exact hRΨ0,
              ⟨by rw [hs0]; simp only [Matrix.cons_val_zero]; linarith only [ht.1, hεΨ0],
               by rw [hs0]; simp only [Matrix.cons_val_zero]; linarith only [ht.2, hεΨ0]⟩,
              by rw [hs0]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact hεΨ0⟩,
            ⟨by dsimp only [Ψ]; rw [hf0, hs0]; exact hArc_Uneck t ht, ?_⟩⟩,
           by change H (s2bRayAffFun r_0 θ_p _) ∈ OpenD2; rw [hs0]; exact hD2⟩
    -- `Ψ (0, (t, 0)) ∈ Set.range C_y.disc.core`, disjoint from `farSet false`!
    dsimp only [Ψ]; rw [hf0, hs0]
    let uD : ClosedD2 := ⟨H (s2bRayAffFun r_0 θ_p (WithLp.toLp 2 ![t, 0])), Metric.ball_subset_closedBall hD2⟩
    have hcore : C_y.disc.extMap (euc2ProdToEuc4 (uD.1, 0)) = C_y.disc.core uD :=
      C_y.disc.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    intro hmem; rcases hmem with ⟨z, hz, hzeq⟩
    exact Set.disjoint_left.mp hCore_disj_far ⟨uD, hcore.symm⟩ ⟨_, ⟨z, hz, rfl⟩, hzeq⟩
  obtain ⟨δ_box, hδbox0, hδbox_sub⟩ := hKarc_cpt.exists_thickening_subset_open hUsafe_open hKarc_safe
  let R_cap : ℝ := min (R_Ψ / 2) (δ_box / 4)
  let ε_cap : ℝ := min (ε_Ψ / 2) (δ_box / 4)
  have hRcap0 : 0 < R_cap := lt_min (half_pos hRΨ0) (by positivity)
  have hεcap0 : 0 < ε_cap := lt_min (half_pos hεΨ0) (by positivity)
  have hbox_safe : ∀ p : Euc4, ‖(euc4ToEuc2Prod p).1‖ ≤ R_cap →
      (euc4ToEuc2Prod p).2 0 ∈ Set.Icc (-ε_cap) (L + ε_cap) → |(euc4ToEuc2Prod p).2 1| ≤ ε_cap →
      p ∈ U_safe := fun p hp1 hp2 hp3 => by
    let t : ℝ := max 0 (min L ((euc4ToEuc2Prod p).2 0))
    have ht_Icc : t ∈ Set.Icc 0 L := ⟨le_max_left _ _, max_le hL0.le (min_le_left _ _)⟩
    have ht_diff : |(euc4ToEuc2Prod p).2 0 - t| ≤ ε_cap := by
      dsimp only [t]; rw [abs_le]
      by_cases hlo : (euc4ToEuc2Prod p).2 0 < 0
      · have h1 : max 0 (min L ((euc4ToEuc2Prod p).2 0)) = 0 := max_eq_left ((min_le_right _ _).trans hlo.le)
        rw [h1]; constructor <;> linarith only [hp2.1, hlo, hεcap0]
      · by_cases hhi : L < (euc4ToEuc2Prod p).2 0
        · have h1 : max 0 (min L ((euc4ToEuc2Prod p).2 0)) = L := by rw [min_eq_left hhi.le, max_eq_right hL0.le]
          rw [h1]; constructor <;> linarith only [hp2.2, hhi, hεcap0]
        · push Not at hlo hhi
          have h1 : max 0 (min L ((euc4ToEuc2Prod p).2 0)) = (euc4ToEuc2Prod p).2 0 := by
            rw [min_eq_right hhi, max_eq_right hlo]
          rw [h1, sub_self]; constructor <;> linarith only [hεcap0]
    apply hδbox_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0]), ⟨t, ht_Icc, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖p - euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])‖ ^ 2 =
        ‖(euc4ToEuc2Prod p).1‖ ^ 2 + ((euc4ToEuc2Prod p).2 0 - t) ^ 2 + ((euc4ToEuc2Prod p).2 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, euc2ProdToEuc4, mkEuc4, euc4ToEuc2Prod, mkEuc2, PiLp.toLp_apply,
        PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        Real.norm_eq_abs, sq_abs]
    have h1 : ‖(euc4ToEuc2Prod p).1‖ ^ 2 ≤ (δ_box / 4) ^ 2 := by
      nlinarith only [hp1, min_le_right (R_Ψ / 2) (δ_box / 4), norm_nonneg (euc4ToEuc2Prod p).1, hδbox0]
    have h2 : ((euc4ToEuc2Prod p).2 0 - t) ^ 2 ≤ (δ_box / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith only [ht_diff, min_le_right (ε_Ψ / 2) (δ_box / 4), abs_nonneg ((euc4ToEuc2Prod p).2 0 - t), hδbox0]
    have h3 : ((euc4ToEuc2Prod p).2 1) ^ 2 ≤ (δ_box / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hp3, min_le_right (ε_Ψ / 2) (δ_box / 4), abs_nonneg ((euc4ToEuc2Prod p).2 1), hδbox0]
    nlinarith only [hsq, h1, h2, h3, norm_nonneg (p - euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])), hδbox0]
  -- Step 3: End transition `H_end` on `Metric.ball 0 r_H`!
  let S0 : Euc4 → Euc4 := s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false
  let H_end : Euc4 → Euc4 := fun w =>
    let z := tr.H_inv (S0 (torusChordMap w))
    euc2ProdToEuc4 (euc4SndCLM z, s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0])
  have hch_cd_hit : ContDiffOn ℝ ∞ torusChordMap (Metric.ball (0 : Euc4) r_H) := by
    refine contDiffOn_torusChordMap.mono fun w hw => ?_
    have hwn : ‖w‖ < 1 / 4 := (mem_ball_zero_iff.mp hw).trans_le hrH_le
    have hsq : ‖(euc4ToEuc2Prod w).1‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [euc4ToEuc2Prod, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]; nlinarith only [sq_nonneg (w 2), sq_nonneg (w 3)]
    change ‖(euc4ToEuc2Prod w).1‖ < 2
    nlinarith only [hsq, hwn, norm_nonneg (euc4ToEuc2Prod w).1, norm_nonneg w]
  have hch_dom_hit : Set.MapsTo torusChordMap (Metric.ball (0 : Euc4) r_H) swarmParTorusOpenDom := fun w hw => by
    have hwn : ‖w‖ < 1 / 4 := (mem_ball_zero_iff.mp hw).trans_le hrH_le
    have hv_le : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      have hsq : ‖(euc4ToEuc2Prod w).2‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp only [euc4ToEuc2Prod, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]; nlinarith only [sq_nonneg (w 0), sq_nonneg (w 1)]
      nlinarith only [hsq, hwn, norm_nonneg (euc4ToEuc2Prod w).2, norm_nonneg w]
    exact s2b_fullThick_sub_openDom ⟨chordS1 ((euc4ToEuc2Prod w).1 0), chordS1 ((euc4ToEuc2Prod w).1 1),
      (euc4ToEuc2Prod w).2,
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (0 : Fin 4)).trans_lt hwn).trans (by norm_num)).le,
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 4)).trans_lt hwn).trans (by norm_num)).le,
      hv_le, rfl⟩
  have hZ_cd : ContDiffOn ℝ ∞ (fun w => tr.H_inv (S0 (torusChordMap w))) (Metric.ball (0 : Euc4) r_H) :=
    tr.hHinv_cd.comp ((contDiffOn_s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false).comp
      hch_cd_hit hch_dom_hit) (fun w hw => (hS_ball_V w hw).1)
  have hHe_cd : ContDiffOn ℝ ∞ H_end (Metric.ball (0 : Euc4) r_H) :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((euc4SndCLM.contDiff.comp_contDiffOn hZ_cd).prodMk
        (((contDiff_s2bRayAffInv r_0 θ_p).comp_contDiffOn (euc4FstCLM.contDiff.comp_contDiffOn hZ_cd)).sub
          contDiffOn_const))
  have hZ_0 : tr.H_inv (S0 (torusChordMap 0)) = euc2ProdToEuc4 (r_hit • θ_p, 0) := by
    dsimp only [S0]; rw [hS_hit]; exact tr.hH_left _ hRay_hit_W
  have hHe_0 : H_end 0 = 0 := by
    dsimp only [H_end]; rw [hZ_0]
    have h1 : euc4SndCLM (euc2ProdToEuc4 (r_hit • θ_p, (0 : Euc 2))) = 0 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : euc4FstCLM (euc2ProdToEuc4 (r_hit • θ_p, (0 : Euc 2))) = r_hit • θ_p := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h3 : s2bRayAffInv r_0 θ_p (r_hit • θ_p) = WithLp.toLp 2 ![L, 0] := by
      have hr : r_hit • θ_p = s2bRayAffFun r_0 θ_p (WithLp.toLp 2 ![L, 0]) := by
        rw [s2bRayAffFun_axis]; dsimp only [L]; rw [add_sub_cancel]
      rw [hr]; exact s2bRayAff_leftInv hθn _
    rw [h1, h2, h3, sub_self]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hHe_bij : Function.Bijective (fderiv ℝ H_end 0) := by
    let lin : Euc4 → Euc4 := fun z =>
      euc2ProdToEuc4 (euc4SndCLM z, s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0])
    let linInv : Euc4 → Euc4 := fun y =>
      euc2ProdToEuc4 (s2bRayAffFun r_0 θ_p (euc4SndCLM y + WithLp.toLp 2 ![L, 0]), euc4FstCLM y)
    have hlin_cd : ContDiff ℝ ∞ lin :=
      euc2ProdToEuc4CLM.contDiff.comp (euc4SndCLM.contDiff.prodMk
        (((contDiff_s2bRayAffInv r_0 θ_p).comp euc4FstCLM.contDiff).sub contDiff_const))
    have hlinInv_cd : ContDiff ℝ ∞ linInv :=
      euc2ProdToEuc4CLM.contDiff.comp
        (((contDiff_s2bRayAffFun r_0 θ_p).comp (euc4SndCLM.contDiff.add contDiff_const)).prodMk euc4FstCLM.contDiff)
    have hlin_left : ∀ z, linInv (lin z) = z := fun z => by
      dsimp only [linInv, lin]
      have h1 : euc4SndCLM (euc2ProdToEuc4 (euc4SndCLM z, s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0])) =
          s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0] := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4FstCLM (euc2ProdToEuc4 (euc4SndCLM z, s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0])) =
          euc4SndCLM z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, sub_add_cancel, s2bRayAff_rightInv hθn]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hlin_bij (z : Euc4) : Function.Bijective (fderiv ℝ lin z) := by
      have hfd : (fderiv ℝ linInv (lin z)).comp (fderiv ℝ lin z) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp z (hlinInv_cd.differentiable (by simp) _) (hlin_cd.differentiable (by simp) _),
          show linInv ∘ lin = id from funext hlin_left, fderiv_id]
      have hinj : Function.Injective (fderiv ℝ lin z) := fun a b hab => by
        have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
        have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [← ha, ← hb, hab]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hZ_bij : Function.Bijective (fderiv ℝ (fun w => tr.H_inv (S0 (torusChordMap w))) 0) := by
      have hch_d := (hch_cd_hit.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))).differentiableAt (by simp)
      have hch_bij : Function.Bijective (fderiv ℝ torusChordMap 0) := by
        have hch0_dom : torusChordMap 0 ∈ torusChordOpenDom :=
          (torusChordInv_torusChordMap (w := 0)
            (by rw [show (euc4ToEuc2Prod 0).1 = 0 by ext i; fin_cases i <;> rfl, norm_zero]; norm_num)
            (by rw [show (euc4ToEuc2Prod 0).2 = 0 by ext i; fin_cases i <;> rfl, norm_zero]; norm_num)).1
        have hci_d : DifferentiableAt ℝ torusChordInv (torusChordMap 0) :=
          (contDiffOn_torusChordInv.contDiffAt (isOpen_torusChordOpenDom.mem_nhds hch0_dom)).differentiableAt (by simp)
        have hev : (torusChordInv ∘ torusChordMap) =ᶠ[𝓝 (0 : Euc4)] id := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with w hw
          have hwn : ‖w‖ < 1 / 4 := mem_ball_zero_iff.mp hw
          have hsq1 : ‖(euc4ToEuc2Prod w).1‖ ^ 2 ≤ ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp only [euc4ToEuc2Prod, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Real.norm_eq_abs, sq_abs]; nlinarith only [sq_nonneg (w 2), sq_nonneg (w 3)]
          have hsq2 : ‖(euc4ToEuc2Prod w).2‖ ^ 2 ≤ ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp only [euc4ToEuc2Prod, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Real.norm_eq_abs, sq_abs]; nlinarith only [sq_nonneg (w 0), sq_nonneg (w 1)]
          exact (torusChordInv_torusChordMap (w := w)
            (by nlinarith only [hsq1, hwn, norm_nonneg (euc4ToEuc2Prod w).1, norm_nonneg w])
            (by nlinarith only [hsq2, hwn, norm_nonneg (euc4ToEuc2Prod w).2, norm_nonneg w])).2
        have hfd : (fderiv ℝ torusChordInv (torusChordMap 0)).comp (fderiv ℝ torusChordMap 0) = ContinuousLinearMap.id ℝ Euc4 := by
          rw [← fderiv_comp (0 : Euc4) hci_d hch_d, hev.fderiv_eq, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ torusChordMap 0) := fun a b hab => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
          rw [← ha, ← hb, hab]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hS0_d : DifferentiableAt ℝ S0 (torusChordMap 0) :=
        ((contDiffOn_s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 false).contDiffAt
          (isOpen_swarmParTorusOpenDom.mem_nhds (hch_dom_hit (Metric.mem_ball_self hrH0)))).differentiableAt (by simp)
      have hHinv_d : DifferentiableAt ℝ tr.H_inv (S0 (torusChordMap 0)) :=
        (tr.hHinv_cd.contDiffAt (tr.hV_open.mem_nhds (hS_ball_V 0 (Metric.mem_ball_self hrH0)).1)).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ (tr.H_inv ∘ (S0 ∘ torusChordMap)) 0)
      rw [fderiv_comp (0 : Euc4) hHinv_d (hS0_d.comp (0 : Euc4) hch_d), fderiv_comp (0 : Euc4) hS0_d hch_d]
      exact (tr.hHinv_bij _ (hS_ball_V 0 (Metric.mem_ball_self hrH0)).1).comp
        ((s2bShellPinched_bijective_fderiv isB_y hp false (hch_dom_hit (Metric.mem_ball_self hrH0))).comp hch_bij)
    have hZ_d : DifferentiableAt ℝ (fun w => tr.H_inv (S0 (torusChordMap w))) 0 :=
      (hZ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (lin ∘ fun w => tr.H_inv (S0 (torusChordMap w))) 0)
    rw [fderiv_comp (0 : Euc4) (hlin_cd.differentiable (by simp) _) hZ_d]
    exact (hlin_bij _).comp hZ_bij
  have hAe_bij' : Function.Bijective (euc4FstCLM.comp ((fderiv ℝ H_end 0).comp (euc2ProdToEuc4CLM.comp
      ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) := by
    have hfst_eq : euc4FstCLM ∘ H_end = euc4SndCLM ∘ (tr.H_inv ∘ S0 ∘ torusChordMap) := by
      funext w; dsimp only [Function.comp_apply, H_end]
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hHe_d : DifferentiableAt ℝ H_end 0 :=
      (hHe_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))).differentiableAt (by simp)
    have hZ_d : DifferentiableAt ℝ (tr.H_inv ∘ S0 ∘ torusChordMap) 0 :=
      (hZ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrH0))).differentiableAt (by simp)
    have hfd_eq : euc4FstCLM.comp (fderiv ℝ H_end 0) = euc4SndCLM.comp (fderiv ℝ (tr.H_inv ∘ S0 ∘ torusChordMap) 0) := by
      have h1 := fderiv_comp (0 : Euc4) euc4FstCLM.differentiableAt hHe_d
      have h2 := fderiv_comp (0 : Euc4) euc4SndCLM.differentiableAt hZ_d
      rw [euc4FstCLM.fderiv] at h1; rw [euc4SndCLM.fderiv] at h2
      rw [← h1, hfst_eq, h2]
    rw [← ContinuousLinearMap.comp_assoc, hfd_eq, ContinuousLinearMap.comp_assoc]; exact hAe_bij
  have hHe_lift : ∀ w ∈ Metric.ball (0 : Euc4) r_H,
      euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w ∈ U_Ψ ∧
      Ψ (euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w) = T_end false (torusChordMap w) := fun w hw => by
    obtain ⟨hV, hbd⟩ := hS_ball_V w hw
    set z := tr.H_inv (S0 (torusChordMap w))
    have hsum : euc2ProdToEuc4 (0, WithLp.toLp 2 ![L, 0]) + H_end w =
        euc2ProdToEuc4 (euc4SndCLM z, s2bRayAffInv r_0 θ_p (euc4FstCLM z)) := by
      ext i; fin_cases i
      · change 0 + (euc4SndCLM z) 0 = (euc4SndCLM z) 0; ring
      · change 0 + (euc4SndCLM z) 1 = (euc4SndCLM z) 1; ring
      · change L + ((s2bRayAffInv r_0 θ_p (euc4FstCLM z)) 0 - L) = (s2bRayAffInv r_0 θ_p (euc4FstCLM z)) 0; ring
      · change 0 + ((s2bRayAffInv r_0 θ_p (euc4FstCLM z)) 1 - 0) = (s2bRayAffInv r_0 θ_p (euc4FstCLM z)) 1; ring
    have hdiff_sq : ‖euc4FstCLM z - r_hit • θ_p‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 =
        ‖z - euc2ProdToEuc4 (r_hit • θ_p, 0)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [PiLp.sub_apply, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2, euc2ProdToEuc4, mkEuc4,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, PiLp.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero, Real.norm_eq_abs, sq_abs]; ring
    have hfst_bd : ‖euc4FstCLM z - r_hit • θ_p‖ < min (min R_Ψ ε_Ψ) (r_col - r_1) := by
      have hle : ‖euc4FstCLM z - r_hit • θ_p‖ ≤ ‖z - euc2ProdToEuc4 (r_hit • θ_p, 0)‖ := by
        nlinarith only [hdiff_sq, sq_nonneg ‖euc4SndCLM z‖, norm_nonneg (euc4FstCLM z - r_hit • θ_p),
          norm_nonneg (z - euc2ProdToEuc4 (r_hit • θ_p, 0))]
      exact hle.trans_lt hbd
    have hsnd_bd : ‖euc4SndCLM z‖ < min (min R_Ψ ε_Ψ) (r_col - r_1) := by
      have hle : ‖euc4SndCLM z‖ ≤ ‖z - euc2ProdToEuc4 (r_hit • θ_p, 0)‖ := by
        nlinarith only [hdiff_sq, sq_nonneg ‖euc4FstCLM z - r_hit • θ_p‖, norm_nonneg (euc4SndCLM z),
          norm_nonneg (z - euc2ProdToEuc4 (r_hit • θ_p, 0))]
      exact hle.trans_lt hbd
    have hinv_diff : ‖s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0]‖ < ε_Ψ := by
      have hL_inv : s2bRayAffInv r_0 θ_p (r_hit • θ_p) = WithLp.toLp 2 ![L, 0] := by
        have hr : r_hit • θ_p = s2bRayAffFun r_0 θ_p (WithLp.toLp 2 ![L, 0]) := by
          rw [s2bRayAffFun_axis]; dsimp only [L]; rw [add_sub_cancel]
        rw [hr]; exact s2bRayAff_leftInv hθn _
      rw [← hL_inv, s2bRayAffInv_isometry_norm hθn]
      exact hfst_bd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hnorm_ge_r1 : r_1 ≤ ‖euc4FstCLM z‖ := by
      have htri := norm_sub_norm_le (r_hit • θ_p) (euc4FstCLM z)
      rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by linarith only [hr0, hr0_r1, hr1_rcol, hrcol_rhit]),
        hθn, mul_one] at htri
      have hlt : ‖euc4FstCLM z - r_hit • θ_p‖ < r_col - r_1 := hfst_bd.trans_le (min_le_right _ _)
      linarith only [htri, hlt, hrcol_rhit]
    rw [hsum]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ < R_Ψ; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact hsnd_bd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · change -ε_Ψ < (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0]) (0 : Fin 2)).trans_lt hinv_diff
        simp only [PiLp.sub_apply, Matrix.cons_val_zero] at h0
        linarith only [(abs_lt.mp h0).1, hL0]
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 0 < L + ε_Ψ; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0]) (0 : Fin 2)).trans_lt hinv_diff
        simp only [PiLp.sub_apply, Matrix.cons_val_zero] at h0
        linarith only [(abs_lt.mp h0).2]
      · change |(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 1| < ε_Ψ; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s2bRayAffInv r_0 θ_p (euc4FstCLM z) - WithLp.toLp 2 ![L, 0]) (1 : Fin 2)).trans_lt hinv_diff
        simpa only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero] using h1
    · dsimp only [Ψ]
      have hf : euc4FstCLM (euc2ProdToEuc4 (euc4SndCLM z, s2bRayAffInv r_0 θ_p (euc4FstCLM z))) = euc4SndCLM z := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hs : euc4SndCLM (euc2ProdToEuc4 (euc4SndCLM z, s2bRayAffInv r_0 θ_p (euc4FstCLM z))) =
          s2bRayAffInv r_0 θ_p (euc4FstCLM z) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf, hs, s2bRayAff_rightInv hθn, (hH_out _ hnorm_ge_r1).1,
        show euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact tr.hCHinv _ hV
  -- Step 4: Invoke `SwarmV5.exists_glued_neck_torus_chart_4d`!
  obtain ⟨G, hGr, hGρ⟩ := SwarmV5.exists_glued_neck_torus_chart_4d
    (Ψ := Ψ) (U_Ψ := U_Ψ) (F_start := F_start) (H_start := H_start)
    (T_end := T_end) (T_open := U_T) (H_end := H_end)
    hL0 hRcap0 hεcap0 hrH0 (hrH_le.trans (by norm_num)) hrs_max hρ_max_in
    hUΨ_open hΨ_cd.contMDiffOn hΨ_bij hΨ_inj (fun p ⟨h1, h2, h3⟩ => (hbox_safe p h1 h2 h3).1.1)
    hHs_cd hHs0 hHs_bij hAs_bij hHs_axis hHs_lift
    hUT_open hUT_full hT_cd
    (fun sgn z hz => by
      have hS_z : s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z ∈ UG_y :=
        hV_UG (hUT_V sgn ⟨z, hz, rfl⟩)
      have hGy_d : DifferentiableAt ℝ (chartAt Euc4 (T_end sgn z) ∘ G_y)
          (s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hGy_cd.contMDiffAt (hUG_open.mem_nhds hS_z)))).differentiableAt (by simp)
      have hS_d : DifferentiableAt ℝ (s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z :=
        ((contDiffOn_s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn).contDiffAt
          (isOpen_swarmParTorusOpenDom.mem_nhds (hUT_dom sgn hz))).differentiableAt (by simp)
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (T_end sgn z) ∘ G_y) ∘
        s2bShellPinched isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z)
      rw [fderiv_comp z hGy_d hS_d]
      exact (hGy_bij _ hS_z).comp (s2bShellPinched_bijective_fderiv isB_y hp sgn (hUT_dom sgn hz)))
    (fun sgn z₁ hz₁ z₂ hz₂ hEq =>
      s2bShellPinched_injOn isB_y hp sgn (s2b_fullThick_sub_openDom hz₁) (s2b_fullThick_sub_openDom hz₂)
        (hGy_inj (hUT_V sgn ⟨z₁, hUT_full sgn hz₁, rfl⟩) (hUT_V sgn ⟨z₂, hUT_full sgn hz₂, rfl⟩) hEq))
    (fun sgn {_ _ _} hθ hφ hv => congrArg G_y (s2bShellPinched_flip isB_y τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hθ hφ hv))
    hHe_cd hHe_0 hHe_bij hAe_bij'
    (fun u hu0 hult => by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 ≠ 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact hHe_axis u hu0 hult)
    hHe_lift
    (fun sgn => by
      rw [show (T_end sgn '' (swarmFullThickTorus4D ∩ _)) = farSet sgn from rfl, hfarSet_eq sgn, Set.disjoint_left]
      rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩ hfar
      exact (hbox_safe p h1 h2 h3).1.2.2 hfar)
  refine ⟨R_cap, ε_cap, G, hRcap0, (min_le_left _ _).trans_lt (half_lt_self hRΨ0),
    hεcap0, (min_le_left _ _).trans_lt (half_lt_self hεΨ0), hGr, hGρ, ?_,
    fun p h1 h2 h3 => ⟨(hbox_safe p h1 h2 h3).1.2.1, (hbox_safe p h1 h2 h3).2⟩⟩
  refine G.hK_sub_box.trans ?_
  rintro _ ⟨p, ⟨_, h1, h2, h3⟩, rfl⟩
  exact (hbox_safe p h1 h2 h3).1.2.1

end GluedShellFinger
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s2b_exists_glued_shell_finger_4d
