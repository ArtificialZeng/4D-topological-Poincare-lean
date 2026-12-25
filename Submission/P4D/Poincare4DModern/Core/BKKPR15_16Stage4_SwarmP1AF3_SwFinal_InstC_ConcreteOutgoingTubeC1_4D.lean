/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTube4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstCross_ConcreteCrossPack4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group C (`SwFinal_InstC`, Part C1): Straightened `W_str` Collar Taper & Own-Low Disjointness
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeC1_4D`)

Strictly `≤ 30 KB` Part C1 of `SwFinal_InstC_ConcreteOutgoingTube4D`:
1. `swFinalInstC_wstr_bij_and_inj_of_ball`: local immersion (`Bijective fderiv`) + `InjOn` for
   straightened `W_str l := (Qv.Q.S.whitney l).extMap ∘ Φ_l.toEquiv`.
2. `swFinalInstC_wstr_poleCollar_taperAndLift_cyl`: straightened `W_str` product-cylinder pole-collar
   taper+lift `(ρ_0, R_0) → (ρ_1, R_1)` preserving `#17 hRim_in` and landing in `A_in₀ ∪ U_safe`.
3. `swFinalInstC_out4zone_disj_ownLow`: discharges `A_out₀ i ⊥ W_str '' {‖u - x₀‖ ≤ δ₀ ∧ ‖v‖ ≤ R_0 * ρ_l}`
   across all 4 zones from `hRetGuard`, `hCyl_clear`, `hCyl_inj`, and `Mid ⊥ rCyl`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private swInstCross_isOpen_image_of_bij swInstCross_norm_sub_z0 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstCross_ConcreteCrossPack4D

section StraightenedCollar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Local immersion (`Bijective fderiv`) + `InjOn` for straightened `W_str := W.extMap ∘ Φ.toEquiv`. -/
theorem swFinalInstC_wstr_bij_and_inj_of_ball
    (l : Qv.Q.S.κ) (Φ : SmoothEucDiffeo 4) {U : Set Euc4} {x₀ : ClosedD2} {δ_W : ℝ}
    (hInjW : Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W))
    (hU_ball : ∀ z ∈ U, Φ.toEquiv z ∈ Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W)
    (hU_hdl : ∀ z ∈ U, ‖(euc4ToEuc2Prod (Φ.toEquiv z)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (Φ.toEquiv z)).2‖ ≤ 1) :
    let W_str : Euc4 → M := (Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv
    Set.InjOn W_str U ∧
    ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (W_str z) ∘ W_str) z) := by
  intro W_str
  refine ⟨fun z₁ hz₁ z₂ hz₂ hEq => Φ.toEquiv.injective (hInjW (hU_ball z₁ hz₁) (hU_ball z₂ hz₂) hEq), fun z hz => ?_⟩
  let w : Euc4 := Φ.toEquiv z
  let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (hU_hdl z hz).1⟩,
    ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr (hU_hdl z hz).2⟩)
  have hp_eq : handleToEuc4 p = w := euc2ProdToEuc4_euc4ToEuc2Prod w
  have hW_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap w) ∘ (Qv.Q.S.whitney l).extMap) w) := by
    have h := Qv.Q.S.whitney_bij_fderiv l p; rwa [hp_eq] at h
  have hW_diff : DifferentiableAt ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap w) ∘ (Qv.Q.S.whitney l).extMap) w :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := (Qv.Q.S.whitney l).extMap w)).contMDiffAt
        ((chartAt Euc4 ((Qv.Q.S.whitney l).extMap w)).open_source.mem_nhds (mem_chart_source Euc4 _))).comp w
        (Qv.Q.S.whitney l).contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
  have hf : HasFDerivAt (fun x : Euc4 => Φ.toEquiv x) (fderiv ℝ (fun x : Euc4 => Φ.toEquiv x) z) z :=
    (Φ.contDiff_toFun.differentiable (by simp) z).hasFDerivAt
  have hg : HasFDerivAt (fun x : Euc4 => Φ.toEquiv.symm x) (fderiv ℝ (fun x : Euc4 => Φ.toEquiv.symm x) w) w :=
    (Φ.contDiff_invFun.differentiable (by simp) w).hasFDerivAt
  have hgf : (fderiv ℝ (fun x : Euc4 => Φ.toEquiv.symm x) w).comp (fderiv ℝ (fun x : Euc4 => Φ.toEquiv x) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    refine (hg.comp z hf).unique ?_
    have heq : ((fun x : Euc4 => Φ.toEquiv.symm x) ∘ Φ.toEquiv.1) = id := funext fun x => Φ.toEquiv.left_inv x
    rw [heq]; exact hasFDerivAt_id z
  have hΦ_inj : Function.Injective (fderiv ℝ (fun x : Euc4 => Φ.toEquiv x) z) := fun a b hab => by
    have h1 := congrArg (fderiv ℝ (fun x : Euc4 => Φ.toEquiv.symm x) w) hab
    have hL : ∀ v, (fderiv ℝ (fun x : Euc4 => Φ.toEquiv.symm x) w) ((fderiv ℝ (fun x : Euc4 => Φ.toEquiv x) z) v) = v := fun v => by
      simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hgf
    simpa [hL] using h1
  have hΦ_bij : Function.Bijective (fderiv ℝ (fun x : Euc4 => Φ.toEquiv x) z) :=
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hΦ_inj⟩
  have hcomp : HasFDerivAt (chartAt Euc4 (W_str z) ∘ W_str)
      ((fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap w) ∘ (Qv.Q.S.whitney l).extMap) w).comp
        (fderiv ℝ (fun x : Euc4 => Φ.toEquiv x) z)) z :=
    hW_diff.hasFDerivAt.comp z hf
  rw [hcomp.fderiv]
  exact hW_bij.comp hΦ_bij

/-- Straightened `W_str` product-cylinder pole-collar taper+lift `(ρ_0, R_0) → (ρ_1, R_1)`
preserving `#17 hRim_in` and matching `A_out`'s inner rim in `W_str` coordinates. -/
theorem swFinalInstC_wstr_poleCollar_taperAndLift_cyl
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (Φ : SmoothEucDiffeo 4) (z_p : ClosedD2) (flipW_eff b_pole b_u : Bool)
    {ρ_0 ρ_1 R_0 R_1 r_u R_max : ℝ}
    (hρ0 : 0 < ρ_0) (hρ1 : 0 < ρ_1) (hR0_1 : 1 < R_0) (hR_lt : R_0 < R_1)
    (hru : max ρ_0 ρ_1 < r_u) (hRmax : R_1 * (S1.ρ l).1 < R_max)
    (hcyl_bij : ∀ z ∈ swFinalInstCross_cyl z_p.1 r_u R_max,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) z) ∘
        ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv)) z))
    (hcyl_inj : Set.InjOn ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) (swFinalInstCross_cyl z_p.1 r_u R_max))
    {U_safe : Set M} (hUsafe_open : IsOpen U_safe)
    (hUsafe_shell : ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) ''
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - z_p.1‖ ≤ max ρ_0 ρ_1 ∧
        R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_1 * (S1.ρ l).1} ⊆ U_safe)
    (A_in₀ : Cdx25B2RegularAnnulus M)
    (hIn₀_out : ∀ q : attachingRegion,
      A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) (euc2ProdToEuc4
          (z_p.1 + ρ_0 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1),
            (R_0 * (S1.ρ l).1) • tgReflX2D b_u q.1.1.1)))
    (hIn₀_ceiling : ∀ z ∈ swFinalInstCross_cyl z_p.1 r_u R_max,
      R_0 * (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
        ((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) z ∉ A_in₀.F '' cdx25B_annulus) :
    let W_str : Euc4 → M := (Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv
    let C_cyl : Set Euc4 := swFinalInstCross_cyl z_p.1 r_u R_max
    ∃ A_in : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_in.F (handleToEuc4 q.1) = A_in₀.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A_in.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          W_str (euc2ProdToEuc4
            (z_p.1 + ρ_1 • tgReflY2D flipW_eff (tgReflX2D b_pole q.1.2.1),
              (R_1 * (S1.ρ l).1) • tgReflX2D b_u q.1.1.1))) ∧
      A_in.F '' cdx25B_annulus ⊆ A_in₀.F '' cdx25B_annulus ∪ U_safe ∧
      A_in.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        A_in₀.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ U_safe ∧
      (∀ y ∈ A_in.F '' cdx25B_openAnnulus,
        y ∈ A_in₀.F '' cdx25B_annulus ∨
        ∃ z ∈ C_cyl, ‖(euc4ToEuc2Prod z).2‖ < R_1 * (S1.ρ l).1 ∧ y = W_str z) := by
  intro W_str C_cyl
  have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  have hWstr_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ W_str :=
    (Qv.Q.S.whitney l).contMDiff_extMap.comp Φ.contDiff_toFun.contMDiff
  let L_pol : Euc 2 →L[ℝ] Euc 2 := (tgReflY2D flipW_eff).comp (tgReflX2D b_pole)
  have hLpol_bij : Function.Bijective L_pol :=
    Function.bijective_iff_has_inverse.mpr ⟨(tgReflX2D b_pole).comp (tgReflY2D flipW_eff),
      fun v => by change tgReflX2D b_pole (tgReflY2D flipW_eff (tgReflY2D flipW_eff (tgReflX2D b_pole v))) = v
                  rw [tgReflY2D_invol, tgReflX2D_invol],
      fun v => by change tgReflY2D flipW_eff (tgReflX2D b_pole (tgReflX2D b_pole (tgReflY2D flipW_eff v))) = v
                  rw [tgReflX2D_invol, tgReflY2D_invol]⟩
  have hLpol_norm : ‖L_pol‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp only [L_pol, ContinuousLinearMap.comp_apply, tgReflY2D_norm, tgReflX2D_norm, one_mul, le_refl]
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_bd⟩ :=
    swFinalSeamBC_taperLift_euc4 z_p.1 L_pol hLpol_bij b_u hρ0 hρ1
      (by nlinarith : (0 : ℝ) < R_0 * (S1.ρ l).1) (by nlinarith : R_0 * (S1.ρ l).1 < R_1 * (S1.ρ l).1)
  have hAe_cyl : ∀ z ∈ cdx25B_annulus, A_euc.F z ∈ C_cyl := fun z hz => by
    obtain ⟨h1, _, h3, _, _⟩ := hAe_bd z hz
    have hmax0 : 0 ≤ max ρ_0 ρ_1 := hρ0.le.trans (le_max_left _ _)
    exact ⟨lt_of_le_of_lt (h1.trans (mul_le_of_le_one_right hmax0 hLpol_norm)) hru, lt_of_le_of_lt h3 hRmax⟩
  let A_lift : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc (swFinalInstCross_isOpen_cyl z_p.1 r_u R_max)
      hWstr_cd.contMDiffOn hcyl_bij hcyl_inj (image_subset_iff.mpr hAe_cyl)
  have hLift_sub_shell : A_lift.F '' cdx25B_annulus ⊆
      W_str '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - z_p.1‖ ≤ max ρ_0 ρ_1 ∧
        R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_1 * (S1.ρ l).1} := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3, _, _⟩ := hAe_bd z hz
    have hmax0 : 0 ≤ max ρ_0 ρ_1 := hρ0.le.trans (le_max_left _ _)
    exact ⟨A_euc.F z, ⟨h1.trans (mul_le_of_le_one_right hmax0 hLpol_norm), h2, h3⟩, rfl⟩
  have hSeam : ∀ q : attachingRegion,
      A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_lift.F (handleToEuc4 q.1) := fun q => by
    rw [hIn₀_out q]; change W_str _ = W_str (A_euc.F (handleToEuc4 q.1)); rw [hAe_in q]; rfl
  have hDisj : Disjoint (A_in₀.F '' cdx25B_openAnnulus) (A_lift.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₁_ann : z₁ ∈ cdx25B_annulus := ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    rcases eq_or_lt_of_le (hAe_bd z₂ hz₂).2.1 with hEqR | hGtR
    · have hz₂_1 : ‖(euc4ToEuc2Prod z₂).1‖ = 1 := (hAe_bd z₂ hz₂).2.2.2.1 hEqR.symm
      obtain ⟨q, hqz₂⟩ := cdx25B2_at_radius 1 zero_lt_one hz₂_1 hz₂.2.2
      have hq_handle : z₂ = handleToEuc4 q.1 := by simpa [handleToEuc4, one_smul] using hqz₂
      have hEq_rim : A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_in₀.F z₁ := by
        rw [hSeam q, ← hq_handle]; exact hEq
      have hz₁_eq := A_in₀.hinj (cdx25B2_param_mem (by norm_num) le_rfl q) hz₁_ann hEq_rim
      have hnorm := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hz₁_eq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num),
        mem_sphere_zero_iff_norm.mp q.2, mul_one] at hnorm
      linarith [hz₁.2.1]
    · exact hIn₀_ceiling (A_euc.F z₂) (hAe_cyl z₂ hz₂) hGtR ⟨z₁, hz₁_ann, hEq.symm⟩
  let U_mid : Set Euc4 := C_cyl ∩
    {z : Euc4 | (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < R_1 * (S1.ρ l).1}
  have hUmid_open : IsOpen U_mid :=
    (swFinalInstCross_isOpen_cyl z_p.1 r_u R_max).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let V_mid : Set M := U_safe ∩ W_str '' U_mid
  have hVmid_open : IsOpen V_mid :=
    hUsafe_open.inter (swInstCross_isOpen_image_of_bij hUmid_open inter_subset_left hWstr_cd.contMDiffOn hcyl_bij)
  have hRoom : ∀ q : attachingRegion, A_lift.F (handleToEuc4 q.1) ∈ V_mid := fun q => by
    have hqm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    refine ⟨hUsafe_shell (hLift_sub_shell ⟨_, hqm, rfl⟩), A_euc.F (handleToEuc4 q.1), ⟨hAe_cyl _ hqm, ?_, ?_⟩, rfl⟩
    · rw [hAe_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by positivity),
        tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith
    · rw [hAe_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by positivity),
        tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith
  obtain ⟨A_in, hIn_eq, hOut_eq, hSub, hOpen, hStrict⟩ :=
    sub24_08D_join_two_regular_annuli A_in₀ A_lift hVmid_open hSeam hDisj hRoom
  refine ⟨A_in, hIn_eq, fun q => ?_, ?_, ?_, fun y hy => ?_⟩
  · rw [hOut_eq q]; change W_str (A_euc.F _) = _; rw [hAe_out q]; rfl
  · exact hSub.trans fun y hy => by
      rcases hy with (h1 | hV) | hL
      · exact Or.inl h1
      · exact Or.inr hV.1
      · exact Or.inr (hUsafe_shell (hLift_sub_shell hL))
  · exact hStrict.trans fun y hy => by
      rcases hy with (h1 | hV) | hL
      · exact Or.inl h1
      · exact Or.inr hV.1
      · exact Or.inr (hUsafe_shell (hLift_sub_shell hL))
  · rcases hOpen hy with (h1 | ⟨_, z, hz, rfl⟩) | ⟨w, hw, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨z, hz.1, hz.2.2, rfl⟩
    · exact Or.inr ⟨A_euc.F w, hAe_cyl w ⟨hw.1, hw.2.1.le, hw.2.2⟩,
        (hAe_bd w ⟨hw.1, hw.2.1.le, hw.2.2⟩).2.2.2.2 hw, rfl⟩

section OwnLowDisj

variable {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
  {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
    SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
  {b_clif : Qv.Q.S.κ → ℝ}

local notation "J_don" => Bool × S2BPuncIdx Sel

/-- Pure-`Qv` simultaneous guard excluding BOTH `S1.B.swarmRetainedBase S1.ρ l` AND
`swFinalOutEnv_retCyl Qv l x₀ (2 * δ₀) R` for all `R ≤ ρ_safe` on `ball (x₀, 0) δ_safe` above `R`. -/
theorem swFinalInstC_exists_pureQv_retCylAndBaseGuard
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ)
    (x₀ : ClosedD2) (hx₀_eq : (Qv.Q.S.whitney l).core x₀ = Qv.Q.q l)
    {δ₀ δ_W : ℝ} (hδ₀0 : 0 < δ₀) (hδW0 : 0 < δ_W)
    (hx₀_band : ‖(x₀ : Euc 2)‖ + 4 * δ₀ < Qv.Q.bandStart l)
    (hInjW : Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W)) :
    ∃ δ_safe ρ_safe : ℝ, 0 < δ_safe ∧ δ_safe ≤ δ_W ∧ δ_safe ≤ 2 * δ₀ ∧ 0 < ρ_safe ∧
      (∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift), (S1.ρ l).1 ≤ ρ_safe →
        ∀ z ∈ Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_safe,
          (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
            (Qv.Q.S.whitney l).extMap z ∉ S1.B.swarmRetainedBase S1.ρ l) ∧
      (∀ R : ℝ, R ≤ ρ_safe →
        ∀ z ∈ Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_safe,
          R < ‖(euc4ToEuc2Prod z).2‖ →
            (Qv.Q.S.whitney l).extMap z ∉ swFinalOutEnv_retCyl Qv l x₀ (2 * δ₀) R) := by
  classical
  obtain ⟨δ₁, ρ₁, hδ10, hδ1_W, hδ1_2δ₀, hρ10, hRet1⟩ :=
    swFinalInstC_exists_pureQv_retBaseGuard Qv hLift l x₀ hx₀_eq hδ₀0 hδW0 hx₀_band hInjW
  let W := Qv.Q.S.whitney l
  let δ_W' : ℝ := min δ_W (2 * δ₀)
  have hδW'0 : 0 < δ_W' := lt_min hδW0 (by linarith)
  have hδW'_W : δ_W' ≤ δ_W := min_le_left _ _
  have hx₀_uniq : ∀ u : ClosedD2, W.core u = W.core x₀ → u = x₀ := fun u hu => by
    obtain ⟨_, _, _, _, huni⟩ := Qv.Q.private_hit_room l
    exact (congrArg Prod.snd (huni l u (hu.trans hx₀_eq))).trans (congrArg Prod.snd (huni l x₀ hx₀_eq)).symm
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_far_u : Set ClosedD2 := {u : ClosedD2 | δ_W' / 2 ≤ ‖u.1 - x₀.1‖}
  have hKfu_cpt : IsCompact K_far_u :=
    (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact
  have hx₀_not_Kfu : W.extMap (euc2ProdToEuc4 (x₀.1, 0)) ∉ W.core '' K_far_u := by
    rintro ⟨u, hu_far, hu_eq⟩
    have heq := hx₀_uniq u (hu_eq.trans (W.extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)))
    have hge : δ_W' / 2 ≤ ‖u.1 - x₀.1‖ := hu_far
    rw [heq, sub_self, norm_zero] at hge; linarith
  obtain ⟨r_sep, hrsep0, hrsep_sub⟩ := Metric.isOpen_iff.mp
    (hKfu_cpt.image W.core.continuous).isClosed.isOpen_compl (W.extMap (euc2ProdToEuc4 (x₀.1, 0))) hx₀_not_Kfu
  let U_near : Set M := Metric.ball (W.extMap (euc2ProdToEuc4 (x₀.1, 0))) (r_sep / 2)
  let U_far : Set M := (Metric.closedBall (W.extMap (euc2ProdToEuc4 (x₀.1, 0))) (r_sep / 2))ᶜ
  have hDisj_nf : Disjoint U_near U_far :=
    Set.disjoint_left.mpr fun _ hn hf => hf (Metric.ball_subset_closedBall hn)
  obtain ⟨δ_near, hδn0, hδn_sub⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage W.contMDiff_extMap.continuous) (euc2ProdToEuc4 (x₀.1, 0))
    (Metric.mem_ball_self (half_pos hrsep0))
  let K_far_0 : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' K_far_u
  have hKf0_sub : K_far_0 ⊆ W.extMap ⁻¹' U_far := by
    rintro _ ⟨u, hu, rfl⟩ hcl
    have hball : W.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ Metric.ball (W.extMap (euc2ProdToEuc4 (x₀.1, 0))) r_sep :=
      Metric.closedBall_subset_ball (half_lt_self hrsep0) hcl
    change W.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ _ at hball
    rw [W.extMap_eq] at hball; exact hrsep_sub hball ⟨u, hu, rfl⟩
  obtain ⟨ρ_rf, hρrf0, hρrf_sub⟩ :=
    (hKfu_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))).exists_thickening_subset_open
      (Metric.isClosed_closedBall.isOpen_compl.preimage W.contMDiff_extMap.continuous) hKf0_sub
  let δ_safe : ℝ := min δ₁ (min (δ_W' / 2) δ_near)
  let ρ_safe : ℝ := min ρ₁ (min (ρ_rf / 2) (δ_W' / 4))
  have hδs_W : δ_safe ≤ δ_W := (min_le_left _ _).trans hδ1_W
  refine ⟨δ_safe, ρ_safe, lt_min hδ10 (lt_min (half_pos hδW'0) hδn0), hδs_W, (min_le_left _ _).trans hδ1_2δ₀,
    lt_min hρ10 (lt_min (half_pos hρrf0) (by positivity)),
    fun S1 hρS1 z hz hv => hRet1 S1 (hρS1.trans (min_le_left _ _)) z (Metric.ball_subset_ball (min_le_left _ _) hz) hv,
    fun R hR z hz hv_gt hmem => ?_⟩
  rcases hmem with ⟨z', ⟨hz'u, hz'v⟩, hEq⟩
  by_cases hnear : ‖(euc4ToEuc2Prod z').1 - x₀.1‖ < δ_W' / 2
  · have hz'_ball : z' ∈ Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 := swInstCross_norm_sub_z0 x₀.1 z'
      have hρ_le : R ≤ δ_W' / 4 := hR.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    rw [← hInjW hz'_ball (Metric.ball_subset_ball hδs_W hz) hEq] at hv_gt; linarith
  · push Not at hnear
    have hu'_le1 : ‖(euc4ToEuc2Prod z').1‖ ≤ 1 := by
      have htri := norm_add_le ((euc4ToEuc2Prod z').1 - x₀.1) x₀.1
      rw [sub_add_cancel] at htri; linarith [Qv.Q.bandStart_lt_half l]
    let u' : ClosedD2 := ⟨(euc4ToEuc2Prod z').1, mem_closedBall_zero_iff.mpr hu'_le1⟩
    have hz'_th : z' ∈ Metric.thickening ρ_rf K_far_0 := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u'.1, 0), ⟨u', hnear, rfl⟩, ?_⟩
      have hdiff : z' - euc2ProdToEuc4 (u'.1, 0) = euc2ProdToEuc4 (0, (euc4ToEuc2Prod z').2) := by
        conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z']
        ext k; fin_cases k <;> simp [u', euc2ProdToEuc4]
      rw [dist_eq_norm, hdiff]
      have hsq := swP1Wire03_norm_sq_euc2Prod 0 (euc4ToEuc2Prod z').2
      rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
      have hnorm : ‖euc2ProdToEuc4 (0, (euc4ToEuc2Prod z').2)‖ = ‖(euc4ToEuc2Prod z').2‖ := by
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, (euc4ToEuc2Prod z').2)), norm_nonneg (euc4ToEuc2Prod z').2]
      have hR_le : R ≤ ρ_rf / 2 := hR.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    exact Set.disjoint_left.mp hDisj_nf
      (hδn_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)) (hEq ▸ hρrf_sub hz'_th)

/-- Discharges `A_out₀ i ⊥ W_str l '' {‖fst - x₀‖ ≤ δ₀ ∧ ‖snd‖ ≤ R_0 * ρ_l}` across all 4 zones
from pure-`Qv` `hRetCyl`, `hCyl_res`, and `Mid ⊥ rCyl` (requiring zero `hCyl_inj`!). -/
theorem swFinalInstC_out4zone_disj_ownLow
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (i : J_don) (x₀ : ClosedD2) (δ₀ δ_W δ_far ε_post R_mid R_0 R_in d_thin r_exp : ℝ)
    (a_k : Euc 2 → Euc 2) (Φ : SmoothEucDiffeo 4) (A_out₀ : Cdx25B2RegularAnnulus M)
    (hδ0 : 0 < δ₀) (hδ_le : δ_far ≤ δ_W)
    (hR0_lt : R_0 * (S1.ρ (swInstC_base (Sel := Sel) i)).1 < R_in)
    (hR0_le_eps : R_0 ≤ 1 + ε_post)
    (ha_2δ : ‖(x₀ : Euc 2)‖ + 2 * δ₀ ≤ S1.B.a (swInstC_base (Sel := Sel) i))
    (hstrict : ∀ j : Fin (S1.C (swInstC_base (Sel := Sel) i)).g,
      (S1.δ (swInstC_base (Sel := Sel) i)).1 j + 2 * δ₀ < ‖(x₀ : Euc 2) - (S1.C (swInstC_base (Sel := Sel) i)).u j‖)
    (hΦ_snd : ∀ z : Euc4, (euc4ToEuc2Prod (Φ.toEquiv z)).2 = (euc4ToEuc2Prod z).2)
    (hΦ_loc : ∀ u v : Euc 2, ‖u - x₀.1‖ ≤ δ₀ → ‖v‖ ≤ (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 →
      Φ.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + (a_k v - x₀.1), v))
    (hak_sm : ∀ v : Euc 2, ‖v‖ ≤ (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 → ‖a_k v - x₀.1‖ ≤ δ₀ / 4)
    (hRetCyl : ∀ R : ℝ, R ≤ (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 →
      ∀ z ∈ Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W, R < ‖(euc4ToEuc2Prod z).2‖ →
        (Qv.Q.S.whitney (swInstC_base (Sel := Sel) i)).extMap z ∉
          swFinalOutEnv_retCyl Qv (swInstC_base (Sel := Sel) i) x₀ (2 * δ₀) R)
    (hCyl_res : ∀ u ∈ Metric.closedBall x₀.1 (2 * δ₀), ∀ v : Euc 2,
      (S1.ρ (swInstC_base (Sel := Sel) i)).1 < ‖v‖ → ‖v‖ ≤ (1 + ε_post) * (S1.ρ (swInstC_base (Sel := Sel) i)).1 →
      (Qv.Q.S.whitney (swInstC_base (Sel := Sel) i)).extMap (euc2ProdToEuc4 (u, v)) ∉
        swGroupCReserveCollar ((R i.1).torus i.2) (r_res (swInstC_base (Sel := Sel) i)))
    (hd1 : d_thin ≤ 1) (hr_ge : r_res (swInstC_base (Sel := Sel) i) ≤ r_exp) (hr_lt : r_exp < 1 / 4)
    (h4zone : ∀ y ∈ A_out₀.F '' cdx25B_annulus,
      let l := swInstC_base (Sel := Sel) i; let W_str := (Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv
      let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
      (∃ z : Euc4, Φ.toEquiv z ∈ Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_far ∧
        R_in ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_mid ∧ y = W_str z) ∨
      y ∉ swFinalOutEnv_retCyl Qv l x₀ (2 * δ₀) ((1 + ε_post) * (S1.ρ l).1) ∨
      y ∈ H_don '' {w : Euc4 | r_res l ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ r_exp ∧ ‖(euc4ToEuc2Prod w).2‖ < d_thin} ∨
      y ∈ H_don '' {w : Euc4 | r_exp ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) :
    let l := swInstC_base (Sel := Sel) i
    Disjoint (A_out₀.F '' cdx25B_annulus)
      (((Qv.Q.S.whitney l).extMap ∘ Φ.toEquiv) ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - x₀.1‖ ≤ δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_0 * (S1.ρ l).1}) := by
  intro l; rw [Set.disjoint_left]
  rintro y hyOut ⟨z₂, ⟨hz2u, hz2v⟩, hEq2⟩
  have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  have hz2v_eps : ‖(euc4ToEuc2Prod z₂).2‖ ≤ (1 + ε_post) * (S1.ρ l).1 :=
    hz2v.trans (mul_le_mul_of_nonneg_right hR0_le_eps hρ0.le)
  have hΦ2 : Φ.toEquiv z₂ = euc2ProdToEuc4 ((euc4ToEuc2Prod z₂).1 + (a_k (euc4ToEuc2Prod z₂).2 - x₀.1), (euc4ToEuc2Prod z₂).2) := by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact hΦ_loc _ _ hz2u hz2v_eps
  set u₂ := (euc4ToEuc2Prod z₂).1 + (a_k (euc4ToEuc2Prod z₂).2 - x₀.1)
  set v₂ := (euc4ToEuc2Prod z₂).2
  have hu₂_2δ : ‖u₂ - x₀.1‖ ≤ 2 * δ₀ := by
    have h1 := norm_add_le ((euc4ToEuc2Prod z₂).1 - x₀.1) (a_k v₂ - x₀.1)
    have h2 : (euc4ToEuc2Prod z₂).1 - x₀.1 + (a_k v₂ - x₀.1) = u₂ - x₀.1 := by dsimp only [u₂]; abel
    rw [h2] at h1; linarith [hak_sm v₂ hz2v_eps]
  have hy_eq2 : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u₂, v₂)) = y := by
    rw [← hEq2]; change _ = (Qv.Q.S.whitney l).extMap (Φ.toEquiv z₂); rw [hΦ2]
  have hy_rCyl : y ∈ swFinalOutEnv_retCyl Qv l x₀ (2 * δ₀) ((1 + ε_post) * (S1.ρ l).1) :=
    ⟨euc2ProdToEuc4 (u₂, v₂), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu₂_2δ,
      by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hz2v_eps⟩, hy_eq2⟩
  have hRet_sub := (swFinalOutEnv_retCyl_at_rho_clear_all hGood l x₀ ha_2δ hstrict).1
  rcases h4zone y hyOut with ⟨z₁, hz1b, hz1_ge, _, hy1⟩ | hnotCyl | hDT | hRim
  · have hy_rCyl0 : y ∈ swFinalOutEnv_retCyl Qv l x₀ (2 * δ₀) (R_0 * (S1.ρ l).1) :=
      ⟨euc2ProdToEuc4 (u₂, v₂), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu₂_2δ,
        by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hz2v⟩, hy_eq2⟩
    exact hRetCyl (R_0 * (S1.ρ l).1) (mul_le_mul_of_nonneg_right hR0_le_eps hρ0.le) (Φ.toEquiv z₁)
      (Metric.ball_subset_ball hδ_le hz1b) (by rw [hΦ_snd]; exact hR0_lt.trans_le hz1_ge) (by rwa [hy1] at hy_rCyl0)
  · exact hnotCyl hy_rCyl
  · have hRes : y ∈ swGroupCReserveCollar ((R i.1).torus i.2) (r_res l) := by
      rcases hDT with ⟨w, hw, rfl⟩; exact ⟨w, ⟨hw.1, hw.2.1.trans hr_lt.le, hw.2.2.le.trans hd1⟩, rfl⟩
    by_cases hv2_le : ‖v₂‖ ≤ (S1.ρ l).1
    · exact Set.disjoint_left.mp (hGood.h04A.hRet l)
        (hRet_sub ⟨euc2ProdToEuc4 (u₂, v₂), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu₂_2δ,
          by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv2_le⟩, hy_eq2⟩) (swInstC_resCollar_sub_Zres hGood i le_rfl hRes)
    · exact hCyl_res u₂ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂_2δ) v₂ (not_le.mp hv2_le) hz2v_eps (hy_eq2.symm ▸ hRes)
  · have hRes : y ∈ swGroupCReserveCollar ((R i.1).torus i.2) (r_res l) := by
      rcases hRim with ⟨w, hw, rfl⟩; exact ⟨w, ⟨hr_ge.trans hw.1, hw.2.1, hw.2.2⟩, rfl⟩
    by_cases hv2_le : ‖v₂‖ ≤ (S1.ρ l).1
    · exact Set.disjoint_left.mp (hGood.h04A.hRet l)
        (hRet_sub ⟨euc2ProdToEuc4 (u₂, v₂), ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu₂_2δ,
          by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hv2_le⟩, hy_eq2⟩) (swInstC_resCollar_sub_Zres hGood i le_rfl hRes)
    · exact hCyl_res u₂ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂_2δ) v₂ (not_le.mp hv2_le) hz2v_eps (hy_eq2.symm ▸ hRes)

end OwnLowDisj
end StraightenedCollar

#print axioms Poincare4DModern.Core.swFinalInstC_wstr_bij_and_inj_of_ball
#print axioms Poincare4DModern.Core.swFinalInstC_wstr_poleCollar_taperAndLift_cyl
#print axioms Poincare4DModern.Core.swFinalInstC_exists_pureQv_retCylAndBaseGuard
#print axioms Poincare4DModern.Core.swFinalInstC_out4zone_disj_ownLow

end Poincare4DModern.Core
