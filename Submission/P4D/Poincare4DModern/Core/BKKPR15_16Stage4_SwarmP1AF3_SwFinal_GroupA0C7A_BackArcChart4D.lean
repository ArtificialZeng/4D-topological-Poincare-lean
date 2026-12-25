/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7A0_BackCoord4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7A: Back-Arc Torus Chart Regularity, Injectivity & Dock Overlap
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7A_BackArcChart4D`)

Zero `SwFinal_99B*` dependency module exporting `swA0C7_psiBack_regular_and_overlap`:
`ContMDiffOn ∞`, `Bijective fderiv`, `InjOn`, and exact overlap of `swA0C7PsiBack` with `Φ_sub p`
at `z 1 = -L_p + t` and `z 1 = L_p + t`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section GroupA0C7A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private lemma a0c7_comp3_cd_bij {U V : Set Euc4} (hU : IsOpen U) (hV : IsOpen V)
    {f g h : Euc4 → Euc4}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiff ℝ ∞ g) (hh : ContDiffOn ℝ ∞ h V)
    (hmap : ∀ z ∈ U, g (f z) ∈ V)
    (hfb : ∀ z ∈ U, Function.Bijective (fderiv ℝ f z))
    (hgb : ∀ z ∈ U, Function.Bijective (fderiv ℝ g (f z)))
    (hhb : ∀ z ∈ U, Function.Bijective (fderiv ℝ h (g (f z)))) :
    ContDiffOn ℝ ∞ (h ∘ g ∘ f) U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (h ∘ g ∘ f) z)) := by
  have hgf : ContDiffOn ℝ ∞ (g ∘ f) U := hg.contDiffOn.comp hf fun _ _ => Set.mem_univ _
  refine ⟨hh.comp hgf hmap, fun z hz => ?_⟩
  have h1 : DifferentiableAt ℝ f z := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ g (f z) := hg.differentiable (by simp) _
  have h3 : DifferentiableAt ℝ h (g (f z)) := (hh.contDiffAt (hV.mem_nhds (hmap z hz))).differentiableAt (by simp)
  have hfd : fderiv ℝ (h ∘ g ∘ f) z =
      (fderiv ℝ h (g (f z))).comp ((fderiv ℝ g (f z)).comp (fderiv ℝ f z)) := by
    rw [fderiv_comp z h3 (h2.comp z h1), fderiv_comp z h2 h1]; rfl
  rw [hfd]
  exact (hhb z hz).comp ((hgb z hz).comp (hfb z hz))

omit [SecondCountableTopology M] in
private lemma a0c7_regular_of_factor
    (φ : OpenChart4D_A4 M) {mapC : Euc4 → M} (hdom : φ.dom = Metric.ball (0 : Euc4) 4) (hmap : φ.map = mapC)
    {U : Set Euc4} (hU : IsOpen U) {f : Euc4 → M} {F : Euc4 → Euc4}
    (hF_cd : ContDiffOn ℝ ∞ F U)
    (hF_ball : ∀ z ∈ U, F z ∈ Metric.ball (0 : Euc4) 4)
    (hF_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ F z))
    (hEq : Set.EqOn f (mapC ∘ F) U) :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U ∧
    (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) := by
  subst hmap
  have hF_dom : ∀ z ∈ U, F z ∈ φ.dom := fun z hz => hdom.symm ▸ hF_ball z hz
  have hF_cmd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U := hF_cd.contMDiffOn
  have hComp : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ.map ∘ F) U :=
    φ.smooth_on.comp hF_cmd hF_dom
  refine ⟨hComp.congr hEq, fun z hz => ?_⟩
  have hEv : chartAt Euc4 (f z) ∘ f =ᶠ[𝓝 z] (chartAt Euc4 (φ.map (F z)) ∘ φ.map) ∘ F :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy => by
      simp only [Function.comp_apply, hEq hy, hEq hz]
  rw [hEv.fderiv_eq]
  have hd1 : DifferentiableAt ℝ F z := (hF_cd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (φ.map (F z))) (φ.map (F z)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt Euc4 (φ.map (F z))).open_source.mem_nhds (mem_chart_source Euc4 _))
  have hd2 : DifferentiableAt ℝ (chartAt Euc4 (φ.map (F z)) ∘ φ.map) (F z) :=
    (contMDiffAt_iff_contDiffAt.mp
      (hch_at.comp (F z) (φ.smooth_on.contMDiffAt (φ.isOpen_dom.mem_nhds (hF_dom z hz))))).differentiableAt (by simp)
  rw [fderiv_comp z hd2 hd1]
  exact (φ.regular (F z) (hF_dom z hz)).comp (hF_bij z hz)

/-- **Main Theorem (`swA0C7_psiBack_regular_and_overlap`)**:
Proves `ContMDiffOn ∞`, `Bijective fderiv`, `InjOn`, and exact overlap of `swA0C7PsiBack` with
`Φ_sub p` at `z 1 = -L_p + t` and `z 1 = L_p + t`. -/
theorem swA0C7_psiBack_regular_and_overlap
    {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d))))
    (hParEq : ∀ p (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
      S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
        ‖v‖ ≤ 1 + c_tot p →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v))) :
    ∀ p : S2BPuncIdx Sel,
      let L_p := swA0C7BackL (swFinalGroupA4IsB Sel p)
      let Ψ_back := swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p)
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_back (swA0C7Uback L_p) ∧
      (∀ z ∈ swA0C7Uback L_p, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_back z) ∘ Ψ_back) z)) ∧
      Set.InjOn Ψ_back (swA0C7Uback L_p) ∧
      (∀ (s₁ t w₂ w₃ : ℝ), |s₁| < 1 / 4 → |t| < 1 / 16 →
        3 / 4 < ‖(WithLp.toLp 2 ![w₂, w₃] : Euc 2)‖ → ‖(WithLp.toLp 2 ![w₂, w₃] : Euc 2)‖ < 3 / 2 →
        Ψ_back (WithLp.toLp 2 ![s₁, -L_p + t, w₂, w₃]) = Φ_sub p (WithLp.toLp 2 ![s₁, 1 / 2 + t, w₂, w₃]) ∧
        Ψ_back (WithLp.toLp 2 ![s₁, L_p + t, w₂, w₃]) = Φ_sub p (WithLp.toLp 2 ![s₁, -(1 / 2) + t, w₂, w₃])) := by
  intro p
  let isB := swFinalGroupA4IsB Sel p
  let L_p := swA0C7BackL isB
  let Ψ_back := swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p)
  have htp_isB : if isB then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2) := by
    have h := htp p; cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simpa [isB, swFinalGroupA4IsB, hS] using h
  have hpar : S1.isParTorus (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 :=
    (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
  cases hk : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    let g_ang : Euc4 → Euc4 := sub24Prot_torAngleChart ∘ swA0C7BackCoord isB (t_p p) (lam p) (c_tot p)
    let F_euc : Euc4 → Euc4 := swarmParTorusMap sgn α ρ ∘ g_ang
    have hPar_z (z : Euc4) (hz : z ∈ swA0C7Uback L_p) :
        g_ang z ∈ swarmParTorusOpenDom ∧
        Ψ_back z = ((Qv.Q.cornerChart l).chart.scaledEmbed ∘ F_euc) z := by
      obtain ⟨_, _, hnv54, hnv_ct, hfar, _⟩ :=
        swA0C7_backCoord_mem_and_far isB (hlam p) (hct p) htp_isB hz
      set w := swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z
      let θ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w).1 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w).1 1) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      have hv0 : |((euc4ToEuc2Prod w).2 : Euc 2) 0| < 5 / 4 :=
        lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0) hnv54
      have hv1 : |((euc4ToEuc2Prod w).2 : Euc 2) 1| < 5 / 4 :=
        lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1) hnv54
      obtain ⟨_, _, h3, hmem⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (hv0.trans (by norm_num)) (hv1.trans (by norm_num))
      have hgw : g_ang z = torusThickMap θ.1 φ.1 (euc4ToEuc2Prod w).2 := rfl
      refine ⟨?_, ?_⟩
      · rw [hgw]; refine ⟨hmem, ?_⟩
        change |(torusThickInvV (torusThickMap θ.1 φ.1 (euc4ToEuc2Prod w).2)) 0| < _ ∧
          |(torusThickInvV (torusThickMap θ.1 φ.1 (euc4ToEuc2Prod w).2)) 1| < _
        rw [h3]; exact ⟨hv0, hv1⟩
      · have h1 : Ψ_back z = (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
            (torusThickMap θ.1 φ.1 (euc4ToEuc2Prod w).2) :=
          swA0C7_psiBack_eq_torAngleChart Sel p (t_p p) (lam p) (c_tot p) z
        have h2 := hParEq p l sgn α ρ hα hρ0 hρ hA hB hk θ φ (euc4ToEuc2Prod w).2 hfar hnv_ct
        calc Ψ_back z
            = (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 (euc4ToEuc2Prod w).2)) := h1.trans h2
          _ = ((Qv.Q.cornerChart l).chart.scaledEmbed ∘ F_euc) z := by rw [← hgw]; rfl
    obtain ⟨_, hAng_cd, hAng_bij, hAng_inj⟩ := sub24Prot_04B1_torAngleChart_regular
    obtain ⟨hC_cd, hC_bij, hC_inj⟩ := swA0C7_backCoord_contDiff_bij_inj isB (hlam p).1 (hct p).1 (hct p).2
    obtain ⟨hFeuc_cd, hFeuc_bij⟩ := a0c7_comp3_cd_bij (swA0C7Uback_isOpen L_p) isOpen_swarmParTorusOpenDom
      hC_cd hAng_cd (contDiffOn_swarmParTorusMap sgn hα hρ0 hρ)
      (fun z hz => (hPar_z z hz).1) hC_bij
      (fun z hz => hAng_bij _ (swA0C7_backCoord_mem_and_far isB (hlam p) (hct p) htp_isB hz).1)
      (fun z hz => swarmParTorusMap_bijective_fderiv sgn hα hρ0 hρ (hPar_z z hz).1)
    have hFeuc_ball : ∀ z ∈ swA0C7Uback L_p, F_euc z ∈ Metric.ball (0 : Euc4) 4 := fun z hz =>
      swA0C7_swarmParTorusMap_mem_ball4_openDom sgn hα hρ0 hρ (hPar_z z hz).1
    have hEqOn : Set.EqOn Ψ_back ((Qv.Q.cornerChart l).chart.scaledEmbed ∘ F_euc) (swA0C7Uback L_p) :=
      fun z hz => (hPar_z z hz).2
    -- Name the map in one way only: comparing its two spellings inside a membership would unfold all the formulas.
    have hFeuc_cd' : ContDiffOn ℝ ∞ F_euc (swA0C7Uback L_p) := hFeuc_cd
    have hFeuc_bij' : ∀ z ∈ swA0C7Uback L_p, Function.Bijective (fderiv ℝ F_euc z) := hFeuc_bij
    obtain ⟨hPsi_cd, hPsi_bij⟩ := a0c7_regular_of_factor (F := F_euc)
      (OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four)
      rfl rfl (swA0C7Uback_isOpen L_p) hFeuc_cd' hFeuc_ball hFeuc_bij' hEqOn
    have hPsi_inj : Set.InjOn Ψ_back (swA0C7Uback L_p) := fun z₁ hz₁ z₂ hz₂ hEq => by
      rw [hEqOn hz₁, hEqOn hz₂] at hEq
      have h1 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (ball_subset_closedBall (hFeuc_ball z₁ hz₁)) (ball_subset_closedBall (hFeuc_ball z₂ hz₂)) hEq
      dsimp only [F_euc, g_ang, Function.comp_apply, sub24Prot_torAngleChart] at h1
      obtain ⟨hdom₁, _, hnv₁54, _, _, _⟩ := swA0C7_backCoord_mem_and_far isB (hlam p) (hct p) htp_isB hz₁
      obtain ⟨hdom₂, _, hnv₂54, _, _, _⟩ := swA0C7_backCoord_mem_and_far isB (hlam p) (hct p) htp_isB hz₂
      set v₁ : Euc 2 := (euc4ToEuc2Prod (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z₁)).2
      set v₂ : Euc 2 := (euc4ToEuc2Prod (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z₂)).2
      obtain ⟨hθeq, hφeq, hveq⟩ := swA0C7_swarmParTorusMap_inj_thick sgn hα hρ0 hρ
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ (0 : Fin 2)).trans_lt hnv₁54)
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ (1 : Fin 2)).trans_lt hnv₁54)
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ (0 : Fin 2)).trans_lt hnv₂54)
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ (1 : Fin 2)).trans_lt hnv₂54) h1
      have h2 : sub24Prot_torAngleChart (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z₁) =
          sub24Prot_torAngleChart (swA0C7BackCoord isB (t_p p) (lam p) (c_tot p) z₂) := by
        dsimp only [sub24Prot_torAngleChart]
        exact congr (congr (congrArg torusThickMap hθeq) hφeq) hveq
      exact hC_inj hz₁ hz₂ (hAng_inj hdom₁ hdom₂ h2)
    refine ⟨hPsi_cd, hPsi_bij, hPsi_inj, fun s₁ t w₂ w₃ _ _ hr_lo _ => ?_⟩
    set wv : Euc 2 := WithLp.toLp 2 ![w₂, w₃]
    have hr0 : 0 < ‖wv‖ := lt_trans (by norm_num) hr_lo
    let u : Euc 2 := ‖wv‖⁻¹ • wv
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
    have hrec (x : ℝ) : (WithLp.toLp 2 ![s₁, x, w₂, w₃] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, x], ‖wv‖ • u) := by
      have hwu : ‖wv‖ • u = wv := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      rw [hwu]; ext i; fin_cases i <;> rfl
    have hsnd_eq (x : ℝ) : euc4SndCLM (WithLp.toLp 2 ![s₁, x, w₂, w₃] : Euc4) = wv := by
      ext i; fin_cases i <;> rfl
    have hEv1 := hEval p s₁ (1 / 2 + t) ‖wv‖ u hr_lo.le hu1
    have hEv2 := hEval p s₁ (-(1 / 2) + t) ‖wv‖ u hr_lo.le hu1
    rw [← hrec (1 / 2 + t)] at hEv1; rw [← hrec (-(1 / 2) + t)] at hEv2
    cases hB_eq : swFinalGroupA4IsB Sel p
    · rw [hEv1.1 hB_eq, hEv2.1 hB_eq]; unfold swA0C7PsiBack swA0C7BackL
      simp only [hB_eq, Bool.false_eq_true, ↓reduceIte, hsnd_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · congr 2; rw [show Real.pi + (-(Real.pi - 1 / 2) + t) = 1 / 2 + t by ring]
      · congr 2
        rw [show Real.pi + (Real.pi - 1 / 2 + t) = (-(1 / 2) + t) + 2 * Real.pi by ring]
        ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · rw [hEv1.2 hB_eq, hEv2.2 hB_eq]; unfold swA0C7PsiBack swA0C7BackL
      simp only [hB_eq, ↓reduceIte, hsnd_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · congr 2
        rw [show -(19 / 16 : ℝ) + (25 / 6) * (-((6 / 25) * (Real.pi - 25 / 12)) + t) =
            swV3BGlue06ThetaAng (1 / 2 + t) - Real.pi by unfold swV3BGlue06ThetaAng; ring]
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_sub_pi, Real.sin_sub_pi]
      · congr 2
        rw [show -(19 / 16 : ℝ) + (25 / 6) * ((6 / 25) * (Real.pi - 25 / 12) + t) =
            swV3BGlue06ThetaAng (-(1 / 2) + t) + Real.pi by unfold swV3BGlue06ThetaAng; ring]
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]

end GroupA0C7A

#print axioms Poincare4DModern.Core.swA0C7_psiBack_regular_and_overlap

end Poincare4DModern.Core
