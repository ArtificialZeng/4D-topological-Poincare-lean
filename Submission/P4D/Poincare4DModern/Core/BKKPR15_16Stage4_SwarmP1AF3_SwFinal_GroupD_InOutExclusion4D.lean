/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_01_RoomDisjointnessEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08E_ActualTwoBankSplicedHandles4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_02_SimultaneousTwoFlankShellBridges4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group D — In/Out Tube Exclusion (`SwFinal_GroupD`): Supply Ledger Fields `#36–#37`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupD_InOutExclusion4D`)

Compact (`≤ 18 KB`) direct closer for **Supply Ledger Fields `#36` (`hIn_open_ownOut`)** and
**`#37` (`hIn_otherOut`)** of `Sub24_08F3` / `SwFinal_00` / `SwFinal_01`:
1. **`#37` (`hIn_otherOut`, distinct punctures `j ≠ i`)**: `swFinalGroupD_hIn_otherOut_of_rooms`,
   `swFinalGroupD_hIn_otherOut_of_slotRooms`, `swFinalGroupD_pole_mem_stage1`,
   `swFinalGroupD_exists_poleRooms_clear_otherIn`, `swFinalGroupD_hIn_otherOut_of_poleTailDecomp`.
2. **`#36` (`hIn_open_ownOut`, same puncture `i`)**: `swFinalGroupD_hIn_open_ownOut_of_whitneyRadialLower`
   (`SwP1MidJ_02D` shape) & `swFinalGroupD_hIn_open_ownOut_of_baseLinearRadialSplit` (`SwPosGenus_04B` +
   `Sub24_08E.sub24_08E_baseF_eq_whitneyExt_linear` radial monotonicity at `R_hi i * (S1.ρ (l i)).1`).
3. **Vertical pole-collar radial lift (`swFinalGroupD_poleCollar_radialLift`)**: upgrades any incoming
   tube arriving at `R_0 < R_hi` into a strictly `< R_hi * (S1.ρ l).1` open-annulus tube.
4. **Master Group D closers (`swFinalGroupD_close_fields_36_37`, `swFinalGroupD_join_of_rooms_with_radialSplit`)**.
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

section PoleHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Any retained donor pole `z_pole` lies in `(S1.T l).stage.toThickened.thickening`, so every
Stage-1-clear incoming tube automatically misses it. -/
theorem swFinalGroupD_pole_mem_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_pole : ClosedD2) (hz_a : ‖(z_pole : Euc 2)‖ ≤ S1.B.a l)
    (hRet : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(z_pole : Euc 2) - (S1.C l).u m‖) :
    (Qv.Q.S.whitney l).core z_pole ∈ (S1.T l).stage.toThickened.thickening := by
  let p₀ : StandardHandle := (z_pole, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hF : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p₀) = (Qv.Q.S.whitney l).core z_pole := by
    change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (z_pole.1, 0)) = _
    rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l hz_a, smul_zero]
    exact (Qv.Q.S.whitney l).extMap_eq p₀
  rw [S1.stage1_thickening_eq]
  exact Or.inl ⟨handleToEuc4 p₀, ⟨p₀, hRet, rfl⟩, hF⟩

omit [SecondCountableTopology M] in
private lemma swGroupD_isOpen_image_of_bij {f : Euc4 → M} {V U : Set Euc4}
    (hU : IsOpen U) (hUV : U ⊆ V)
    (hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f V)
    (hbij : ∀ x ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (f x) ∘ f) x)) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  let e := chartAt Euc4 (f x)
  let W₀ : Set Euc4 := U ∩ f ⁻¹' e.source
  have hW₀_open : IsOpen W₀ := (hcd.continuousOn.mono hUV).isOpen_inter_preimage hU e.open_source
  have hxW : x ∈ W₀ := ⟨hxU, mem_chart_source Euc4 (f x)⟩
  have hcdW : ContDiffOn ℝ ∞ (e ∘ f) W₀ :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        (hcd.mono (inter_subset_left.trans hUV)) fun _ h => h.2)
  have hbx : Function.Bijective (fderiv ℝ (e ∘ f) x) := hbij x (hUV hxU)
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ f) x)
    (LinearMap.ker_eq_bot.mpr hbx.1) (LinearMap.range_eq_top.mpr hbx.2)
  have hsf : HasStrictFDerivAt (e ∘ f) (eL : Euc4 →L[ℝ] Euc4) x :=
    (hcdW.contDiffAt (hW₀_open.mem_nhds hxW)).hasStrictFDerivAt_fderiv (by simp)
  let loc := hsf.toOpenPartialHomeomorph (e ∘ f)
  have hT_open : IsOpen (loc.target ∩ loc.symm ⁻¹' W₀) :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hW₀_open
  have hN_open : IsOpen (e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hT_open
  have hfx_N : f x ∈ e.source ∩ e ⁻¹' (loc.target ∩ loc.symm ⁻¹' W₀) := by
    refine ⟨mem_chart_source Euc4 (f x), loc.map_source hsf.mem_toOpenPartialHomeomorph_source, ?_⟩
    have hinv : loc.symm (e (f x)) = x := loc.left_inv hsf.mem_toOpenPartialHomeomorph_source
    change loc.symm (e (f x)) ∈ W₀; rw [hinv]; exact hxW
  refine Filter.mem_of_superset (hN_open.mem_nhds hfx_N) fun y hy => ?_
  exact ⟨loc.symm (e y), hy.2.2.1, e.injOn hy.2.2.2 hy.1 (loc.right_inv hy.2.1)⟩

private lemma swGroupD_norm_sub_z0 (u₀ : Euc 2) (z : Euc4) :
    ‖z - euc2ProdToEuc4 (u₀, 0)‖ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ + ‖(euc4ToEuc2Prod z).2‖ := by
  have hsub : z - euc2ProdToEuc4 (u₀, 0) =
      euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2) := by
    calc z - euc2ProdToEuc4 (u₀, 0)
        = euc2ProdToEuc4CLM (euc4ToEuc2Prod z) - euc2ProdToEuc4CLM (u₀, 0) := by
            rw [show euc2ProdToEuc4CLM (euc4ToEuc2Prod z) = z from euc2ProdToEuc4_euc4ToEuc2Prod z]; rfl
      _ = euc2ProdToEuc4CLM (euc4ToEuc2Prod z - (u₀, 0)) := (map_sub _ _ _).symm
      _ = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2) := by
            simp only [Prod.sub_def, sub_zero]; rfl
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2)‖ ^ 2 =
      ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1 - u₀, (euc4ToEuc2Prod z).2)),
    norm_nonneg ((euc4ToEuc2Prod z).1 - u₀), norm_nonneg (euc4ToEuc2Prod z).2]

/-- **Vertical Pole-Collar Radial Lift (`swFinalGroupD_poleCollar_radialLift`)**:
Appends a strictly monotone vertical cylinder `R_0 → R_hi` inside the regular injective Whitney
pole ball `Metric.ball (z_p.1, 0) r_room`, preserving the `s = 1` rim and strict-inner-open
containment while guaranteeing every open-annulus point either stays in `A_in₀` or lies strictly
below `R_hi * (S1.ρ l).1` in the pole ball. -/
theorem swFinalGroupD_poleCollar_radialLift
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (z_p : ClosedD2) (flipW b_pole : Bool) {ρ_eff R_0 R_hi r_room : ℝ}
    (hρ0 : 0 < ρ_eff) (hR0_1 : 1 < R_0) (hR_lt : R_0 < R_hi)
    (hball_a : ‖(z_p : Euc 2)‖ + ρ_eff ≤ S1.B.a l)
    (hfit : ρ_eff + R_hi * (S1.ρ l).1 < r_room)
    (hroom_bij : ∀ z ∈ Metric.ball (euc2ProdToEuc4 (z_p.1, 0)) r_room,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney l).extMap z) ∘
        (Qv.Q.S.whitney l).extMap) z))
    (hroom_inj : Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 (z_p.1, 0)) r_room))
    {U_safe : Set M} (hUsafe_open : IsOpen U_safe)
    (hUsafe_cyl : (Qv.Q.S.whitney l).extMap ''
      {z ∈ Metric.ball (euc2ProdToEuc4 (z_p.1, 0)) r_room |
        R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi * (S1.ρ l).1} ⊆ U_safe)
    (A_in₀ : Cdx25B2RegularAnnulus M)
    (hIn₀_out : ∀ q : attachingRegion,
      A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
          (z_p.1 + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_0 • q.1.1.1)))
    (hIn₀_open_disj : Disjoint (A_in₀.F '' cdx25B_openAnnulus)
      ((Qv.Q.S.whitney l).extMap ''
        {z ∈ Metric.ball (euc2ProdToEuc4 (z_p.1, 0)) r_room |
          R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi * (S1.ρ l).1})) :
    let W := Qv.Q.S.whitney l
    let z₀ : Euc4 := euc2ProdToEuc4 (z_p.1, 0)
    ∃ A_in : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_in.F (handleToEuc4 q.1) = A_in₀.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        A_in.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
            (z_p.1 + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_hi • q.1.1.1))) ∧
      A_in.F '' cdx25B_annulus ⊆ A_in₀.F '' cdx25B_annulus ∪
        (U_safe ∩ W.extMap '' {z ∈ Metric.ball z₀ r_room |
          (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi * (S1.ρ l).1}) ∧
      A_in.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ⊆
        A_in₀.F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪
          (U_safe ∩ W.extMap '' {z ∈ Metric.ball z₀ r_room |
            (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi * (S1.ρ l).1}) ∧
      (∀ y ∈ A_in.F '' cdx25B_openAnnulus,
        y ∈ A_in₀.F '' cdx25B_annulus ∨
        ∃ z ∈ Metric.ball z₀ r_room, ‖(euc4ToEuc2Prod z).2‖ < R_hi * (S1.ρ l).1 ∧ y = W.extMap z) := by
  intro W z₀
  have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  let L_pol : Euc 2 →L[ℝ] Euc 2 := ρ_eff • ((tgReflY2D flipW).comp (tgReflX2D b_pole))
  have hLpol_bij : Function.Bijective L_pol := by
    let L_inv : Euc 2 →L[ℝ] Euc 2 := ρ_eff⁻¹ • ((tgReflX2D b_pole).comp (tgReflY2D flipW))
    refine Function.bijective_iff_has_inverse.mpr ⟨L_inv, fun v => ?_, fun v => ?_⟩
    · change ρ_eff⁻¹ • tgReflX2D b_pole (tgReflY2D flipW (ρ_eff • tgReflY2D flipW (tgReflX2D b_pole v))) = v
      rw [map_smul, map_smul, tgReflY2D_invol, tgReflX2D_invol, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
    · change ρ_eff • tgReflY2D flipW (tgReflX2D b_pole (ρ_eff⁻¹ • tgReflX2D b_pole (tgReflY2D flipW v))) = v
      rw [map_smul, map_smul, tgReflX2D_invol, tgReflY2D_invol, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
  have hLpol_norm : ‖L_pol‖ ≤ ρ_eff :=
    ContinuousLinearMap.opNorm_le_bound _ hρ0.le fun v => by
      simp only [L_pol, smul_apply, ContinuousLinearMap.comp_apply,
        norm_smul, Real.norm_of_nonneg hρ0.le, tgReflY2D_norm, tgReflX2D_norm, le_refl]
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_bd⟩ :=
    swP1Wire02_straightSlide_euc4 z_p.1 z_p.1 L_pol hLpol_bij
      (by nlinarith : (0 : ℝ) < R_0 * (S1.ρ l).1) (by nlinarith : R_0 * (S1.ρ l).1 < R_hi * (S1.ρ l).1)
  have hAe_ball : ∀ z ∈ cdx25B_annulus, A_euc.F z ∈ Metric.ball z₀ r_room := fun z hz => by
    obtain ⟨⟨t, _, hdist⟩, _, hle, _⟩ := hAe_bd z hz
    rw [show (1 - t) • z_p.1 + t • z_p.1 = z_p.1 by module] at hdist
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [swGroupD_norm_sub_z0 z_p.1 (A_euc.F z), hdist.trans hLpol_norm]
  let A_lift : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc Metric.isOpen_ball W.contMDiff_extMap.contMDiffOn
      hroom_bij hroom_inj (image_subset_iff.mpr hAe_ball)
  have hu_le : ∀ q : attachingRegion,
      ‖z_p.1 + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1)‖ ≤ S1.B.a l := fun q => by
    have htri := norm_add_le z_p.1 (ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1))
    rw [norm_smul, Real.norm_of_nonneg hρ0.le, tgReflY2D_norm, tgReflX2D_norm] at htri
    have hq1 : ρ_eff * ‖q.1.2.1‖ ≤ ρ_eff :=
      mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp q.1.2.2)
    linarith
  have hSeam : ∀ q : attachingRegion,
      A_in₀.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_lift.F (handleToEuc4 q.1) := fun q => by
    rw [hIn₀_out q, sub24_08E_baseF_eq_whitneyExt_linear S1 l (hu_le q)]
    change W.extMap _ = W.extMap (A_euc.F (handleToEuc4 q.1))
    rw [hAe_in q, smul_smul, mul_comm (S1.ρ l).1 R_0]; rfl
  have hLift_sub_cyl : A_lift.F '' cdx25B_annulus ⊆
      W.extMap '' {z ∈ Metric.ball z₀ r_room |
        R_0 * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi * (S1.ρ l).1} := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨A_euc.F z, ⟨hAe_ball z hz, (hAe_bd z hz).2.1, (hAe_bd z hz).2.2.1⟩, rfl⟩
  let U_mid : Set Euc4 := Metric.ball z₀ r_room ∩
    {z : Euc4 | (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < R_hi * (S1.ρ l).1}
  have hUmid_open : IsOpen U_mid :=
    Metric.isOpen_ball.inter ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  let V_mid : Set M := U_safe ∩ W.extMap '' U_mid
  have hVmid_open : IsOpen V_mid :=
    hUsafe_open.inter (swGroupD_isOpen_image_of_bij hUmid_open inter_subset_left
      W.contMDiff_extMap.contMDiffOn hroom_bij)
  have hRoom : ∀ q : attachingRegion, A_lift.F (handleToEuc4 q.1) ∈ V_mid := fun q => by
    have hqm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    refine ⟨hUsafe_cyl (hLift_sub_cyl ⟨_, hqm, rfl⟩), A_euc.F (handleToEuc4 q.1),
      ⟨hAe_ball _ hqm, ?_, ?_⟩, rfl⟩
    · rw [hAe_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith
    · rw [hAe_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
        Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith
  obtain ⟨A_in, hIn_eq, hOut_eq, hSub, hOpen, hStrict⟩ :=
    sub24_08D_join_two_regular_annuli A_in₀ A_lift hVmid_open hSeam
      (hIn₀_open_disj.mono_right hLift_sub_cyl) hRoom
  have hBox_sub : V_mid ∪ A_lift.F '' cdx25B_annulus ⊆
      U_safe ∩ W.extMap '' {z ∈ Metric.ball z₀ r_room |
        (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ R_hi * (S1.ρ l).1} := by
    rintro y (⟨hU, z, hz, rfl⟩ | hyL)
    · exact ⟨hU, z, ⟨hz.1, hz.2.1, hz.2.2.le⟩, rfl⟩
    · rcases hLift_sub_cyl hyL with ⟨z, hz, rfl⟩
      exact ⟨hUsafe_cyl ⟨z, hz, rfl⟩, z, ⟨hz.1, by nlinarith [hz.2.1], hz.2.2⟩, rfl⟩
  refine ⟨A_in, hIn_eq, fun q => ?_, ?_, ?_, fun y hy => ?_⟩
  · rw [hOut_eq q, sub24_08E_baseF_eq_whitneyExt_linear S1 l (hu_le q)]
    change W.extMap (A_euc.F _) = _
    rw [hAe_out q, smul_smul, mul_comm (S1.ρ l).1 R_hi]; rfl
  · exact hSub.trans fun y hy => by
      rcases hy with (h1 | hV) | hL
      · exact Or.inl h1
      · exact Or.inr (hBox_sub (Or.inl hV))
      · exact Or.inr (hBox_sub (Or.inr hL))
  · exact hStrict.trans fun y hy => by
      rcases hy with (h1 | hV) | hL
      · exact Or.inl h1
      · exact Or.inr (hBox_sub (Or.inl hV))
      · exact Or.inr (hBox_sub (Or.inr hL))
  · rcases hOpen hy with (h1 | ⟨_, z, hz, rfl⟩) | ⟨w, hw, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨z, hz.1, hz.2.2, rfl⟩
    · exact Or.inr ⟨A_euc.F w, hAe_ball w ⟨hw.1, hw.2.1.le, hw.2.2⟩,
        (hAe_bd w ⟨hw.1, hw.2.1.le, hw.2.2⟩).2.2.2 hw, rfl⟩

end PoleHelpers

section LedgerFields36And37

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- **Ledger Field `#37` (`hIn_otherOut`) via Separate In/Out Rooms**. -/
theorem swFinalGroupD_hIn_otherOut_of_rooms
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {W_in W_out : Bool × S2BPuncIdx Sel → Set M}
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ W_in i)
    (hOut_sub : ∀ j, (A_out j).F '' cdx25B_annulus ⊆ W_out j)
    (hRoom_disj : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (W_in i) (W_out j)) :
    ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus) :=
  fun i j hji => (hRoom_disj i j hji).mono (hIn_sub i) (hOut_sub j)

/-- **Ledger Field `#37` (`hIn_otherOut`) via Unified Pairwise-Disjoint Slot Rooms**. -/
theorem swFinalGroupD_hIn_otherOut_of_slotRooms
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {W_slot : Bool × S2BPuncIdx Sel → Set M}
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ W_slot i)
    (hOut_sub : ∀ j, (A_out j).F '' cdx25B_annulus ⊆ W_slot j)
    (hSlot_pw : Pairwise (Disjoint on W_slot)) :
    ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus) :=
  fun i j hji => (hSlot_pw hji.symm).mono (hIn_sub i) (hOut_sub j)

/-- **Automatic Open Pole-Room Separator Clearing All Foreign Incoming Tubes**. -/
theorem swFinalGroupD_exists_poleRooms_clear_otherIn
    {A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hIn_lf : LocallyFinite (fun i => (A_in i).F '' cdx25B_annulus))
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (hPole_miss : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel j.2)).core (z_p j) ∉ (A_in i).F '' cdx25B_annulus) :
    ∃ U_pole : Bool × S2BPuncIdx Sel → Set M,
      (∀ j, IsOpen (U_pole j)) ∧
      (∀ j, (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel j.2)).core (z_p j) ∈ U_pole j) ∧
      (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint ((A_in i).F '' cdx25B_annulus) (U_pole j)) := by
  let J := Bool × S2BPuncIdx Sel
  let U_pole (j : J) : Set M := (⋃ i : {i : J // j ≠ i}, (A_in i.1).F '' cdx25B_annulus)ᶜ
  refine ⟨U_pole, fun j => ?_, fun j => ?_, fun i j hji => ?_⟩
  · exact ((hIn_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      fun i => (cdx25B_regular_annulus_compact (A_in i.1)).isClosed).isOpen_compl
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨⟨i, hji⟩, hi⟩
    exact hPole_miss i j hji hi
  · exact Set.disjoint_left.mpr fun _ hx hU => hU (Set.mem_iUnion.mpr ⟨⟨i, hji⟩, hx⟩)

/-- **Ledger Field `#37` (`hIn_otherOut`) via Pole-Room + Donor-Tail Decomposition**. -/
theorem swFinalGroupD_hIn_otherOut_of_poleTailDecomp
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {U_pole K_tail : Bool × S2BPuncIdx Sel → Set M}
    (hOut_sub : ∀ j, (A_out j).F '' cdx25B_annulus ⊆ U_pole j ∪ K_tail j)
    (hIn_U : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint ((A_in i).F '' cdx25B_annulus) (U_pole j))
    (hIn_tail : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint ((A_in i).F '' cdx25B_annulus) (K_tail j)) :
    ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus) :=
  fun i j hji => ((hIn_U i j hji).union_right (hIn_tail i j hji)).mono_right (hOut_sub j)

/-- **Ledger Field `#36` (`hIn_open_ownOut`) via Whitney Radial Lower Bound (`SwP1MidJ_02D` shape)**. -/
theorem swFinalGroupD_hIn_open_ownOut_of_whitneyRadialLower
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (B : Bool × S2BPuncIdx Sel → Set Euc4) (R_hi : Bool × S2BPuncIdx Sel → ℝ)
    (hOut_noBelow : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ B i, ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
        (Qv.Q.S.whitney l).extMap z ∉ (A_out i).F '' cdx25B_annulus)
    (hIn_open_split : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ y ∈ (A_in i).F '' cdx25B_openAnnulus,
        (∃ z ∈ B i, ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 ∧
          y = (Qv.Q.S.whitney l).extMap z) ∨
        y ∉ (A_out i).F '' cdx25B_annulus) :
    ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus) := by
  intro i; rw [Set.disjoint_left]; intro y hyIn hyOut
  rcases hIn_open_split i y hyIn with ⟨z, hzB, hzLt, rfl⟩ | hnotOut
  · exact hOut_noBelow i z hzB hzLt hyOut
  · exact hnotOut hyOut

/-- **Ledger Field `#36` (`hIn_open_ownOut`) via Base-Linear Pole Room + Donor Tail (`SwPosGenus_04B` shape)**. -/
theorem swFinalGroupD_hIn_open_ownOut_of_baseLinearRadialSplit
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (B : Bool × S2BPuncIdx Sel → Set Euc4)
    (K_tail : Bool × S2BPuncIdx Sel → Set M) (R_hi : Bool × S2BPuncIdx Sel → ℝ)
    (hW_inj : ∀ i : Bool × S2BPuncIdx Sel,
      Set.InjOn (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel i.2)).extMap (B i))
    (hOut_decomp : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ y ∈ (A_out i).F '' cdx25B_annulus,
        (∃ z ∈ B i, R_hi i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧
          y = (Qv.Q.S.whitney l).extMap z) ∨ y ∈ K_tail i)
    (hIn_noTail : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_openAnnulus) (K_tail i))
    (hIn_open_split : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ y ∈ (A_in i).F '' cdx25B_openAnnulus,
        (∃ u v : Euc 2, ‖u‖ ≤ S1.B.a l ∧ ‖v‖ < R_hi i ∧
          euc2ProdToEuc4 (u, (S1.ρ l).1 • v) ∈ B i ∧
          y = (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v))) ∨
        y ∉ (Qv.Q.S.whitney l).extMap '' B i) :
    ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus) := by
  intro i; let l := cdxAstra25_partnerBase Sel i.2
  rw [Set.disjoint_left]; intro y hyIn hyOut
  rcases hOut_decomp i y hyOut with ⟨z, hzB, hzGe, hyz⟩ | hyTail
  · rcases hIn_open_split i y hyIn with ⟨u, v, hu, hvLt, hwB, hyF⟩ | hnotB
    · have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
      have hEqW : (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, (S1.ρ l).1 • v)) =
          (Qv.Q.S.whitney l).extMap z := by
        rw [← sub24_08E_baseF_eq_whitneyExt_linear S1 l hu, ← hyF, hyz]
      have hwz := hW_inj i hwB hzB hEqW
      have hnorm : ‖(euc4ToEuc2Prod z).2‖ = (S1.ρ l).1 * ‖v‖ := by
        rw [← hwz, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le]
      have hlt : ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 := by rw [hnorm]; nlinarith
      linarith
    · exact hnotB ⟨z, hzB, hyz.symm⟩
  · exact Set.disjoint_left.mp (hIn_noTail i) hyIn hyTail

/-- **Master Group D Closer (`swFinalGroupD_close_fields_36_37`)**:
Simultaneously discharges **Supply Ledger Fields `#36` (`hIn_open_ownOut`)** and **`#37` (`hIn_otherOut`)**. -/
theorem swFinalGroupD_close_fields_36_37
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {W_in W_out : Bool × S2BPuncIdx Sel → Set M}
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ W_in i)
    (hOut_sub : ∀ j, (A_out j).F '' cdx25B_annulus ⊆ W_out j)
    (hRoom_disj : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i → Disjoint (W_in i) (W_out j))
    (B : Bool × S2BPuncIdx Sel → Set Euc4) (R_hi : Bool × S2BPuncIdx Sel → ℝ)
    (hOut_noBelow : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ B i, ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
        (Qv.Q.S.whitney l).extMap z ∉ (A_out i).F '' cdx25B_annulus)
    (hIn_open_split : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ y ∈ (A_in i).F '' cdx25B_openAnnulus,
        (∃ z ∈ B i, ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 ∧
          y = (Qv.Q.S.whitney l).extMap z) ∨
        y ∉ (A_out i).F '' cdx25B_annulus) :
    (∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus)) ∧
    (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)) :=
  ⟨swFinalGroupD_hIn_open_ownOut_of_whitneyRadialLower B R_hi hOut_noBelow hIn_open_split,
   swFinalGroupD_hIn_otherOut_of_rooms hIn_sub hOut_sub hRoom_disj⟩

/-- **1-Call `SwFinal_01` Plug-In (`swFinalGroupD_join_of_rooms_with_radialSplit`)**:
Feeds `SwFinalRoomPack` + Group D's pole open-room radial bound directly into `SwFinal_01.swFinal_join_of_rooms`. -/
theorem swFinalGroupD_join_of_rooms_with_radialSplit
    {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    {u : ∀ x, Fin (g x) → Euc 2} {δ : ∀ x, Fin (g x) → ℝ}
    {slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {N_br W_base : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M}
    {W_in W_out W_D : Bool × S2BPuncIdx Sel → Set M}
    (hRooms : SwFinalRoomPack sep G Sel CA_ext CB_ext slot N_br W_base W_in W_out W_D)
    (hBase_sub : ∀ x, swFinalBasePunc C u δ x ⊆ W_base x)
    (hIn_sub : ∀ i, (A_in i).F '' cdx25B_annulus ⊆ W_in i)
    (hOut_sub : ∀ i, (A_out i).F '' cdx25B_annulus ⊆ W_out i)
    (hD_sub : ∀ i, swFinalThinDonor R i ⊆ W_D i)
    (B : Bool × S2BPuncIdx Sel → Set Euc4) (R_hi : Bool × S2BPuncIdx Sel → ℝ)
    (hOut_noBelow : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ z ∈ B i, ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 →
        (Qv.Q.S.whitney l).extMap z ∉ (A_out i).F '' cdx25B_annulus)
    (hIn_open_split : ∀ i : Bool × S2BPuncIdx Sel,
      let l := cdxAstra25_partnerBase Sel i.2
      ∀ y ∈ (A_in i).F '' cdx25B_openAnnulus,
        (∃ z ∈ B i, ‖(euc4ToEuc2Prod z).2‖ < R_hi i * (S1.ρ l).1 ∧
          y = (Qv.Q.S.whitney l).extMap z) ∨
        y ∉ (A_out i).F '' cdx25B_annulus)
    (hOut_disj_ownD : ∀ i, Disjoint ((A_out i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i))
    (hIn_disj_ownBase : ∀ x (j : Fin (g x)),
      Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x)) :
    SwFinalRoom28Fields sep G Sel CA_ext CB_ext C u δ slot A_in A_out N_br :=
  swFinal_join_of_rooms hRooms hBase_sub hIn_sub hOut_sub hD_sub
    (swFinalGroupD_hIn_open_ownOut_of_whitneyRadialLower B R_hi hOut_noBelow hIn_open_split)
    hOut_disj_ownD hIn_disj_ownBase

end LedgerFields36And37

#print axioms Poincare4DModern.Core.swFinalGroupD_pole_mem_stage1
#print axioms Poincare4DModern.Core.swFinalGroupD_poleCollar_radialLift
#print axioms Poincare4DModern.Core.swFinalGroupD_hIn_otherOut_of_rooms
#print axioms Poincare4DModern.Core.swFinalGroupD_hIn_otherOut_of_slotRooms
#print axioms Poincare4DModern.Core.swFinalGroupD_exists_poleRooms_clear_otherIn
#print axioms Poincare4DModern.Core.swFinalGroupD_hIn_otherOut_of_poleTailDecomp
#print axioms Poincare4DModern.Core.swFinalGroupD_hIn_open_ownOut_of_whitneyRadialLower
#print axioms Poincare4DModern.Core.swFinalGroupD_hIn_open_ownOut_of_baseLinearRadialSplit
#print axioms Poincare4DModern.Core.swFinalGroupD_close_fields_36_37
#print axioms Poincare4DModern.Core.swFinalGroupD_join_of_rooms_with_radialSplit

end Poincare4DModern.Core
