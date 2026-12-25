/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC_OutgoingTubeFields4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03A1_HelpersAndSeamCrossRoom4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group C (`SwFinal_InstC`, Part A): Pure-`Qv` Retained-Base Guard & Delayed Rim Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstC_ConcreteOutgoingTubeA_4D`)

Strictly `≤ 30 KB` Part A of `SwFinal_InstC_ConcreteOutgoingTube4D`:
1. `swFinalInstC_exists_pureQv_retBaseGuard`: pure-`Qv` `(δ_safe, ρ_safe)` clearing
   `S1.B.swarmRetainedBase S1.ρ l` above `(S1.ρ l).1` across all 3 `u'` ranges (no `S1.B.a l` lower bound).
2. `swInstC_fst_norm_le`, `swInstC_finite_sameBase`, `swInstC_hdonThin_sub_thinPuncBox`,
   `swInstC_resCollar_sub_Zres`: shared Group C outgoing-tube helpers.
3. `swFinalInstC_delayedRim_clear_slotObs`: Catch #3 delayed `r_exp` rim-collar `swFinalSlotObs` clearance.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private swOutEnv_norm_sub_z0 from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D
open private swGroupC_slotObs_sub_universal swGroupC_fullDonor_disj_outerCollar swGroupC_scale_torusChordMap from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupC_OutgoingTubeFields4D

section PureQvGuard

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Pure `Qv`-only `(δ_safe, ρ_safe)` clearing `S1.B.swarmRetainedBase S1.ρ l` above `(S1.ρ l).1`. -/
theorem swFinalInstC_exists_pureQv_retBaseGuard
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (x₀ : ClosedD2) {δ₀ δ_W : ℝ}
    (hx₀_q : (Qv.Q.S.whitney l).core x₀ = Qv.Q.q l) (hδ₀ : 0 < δ₀) (hδW : 0 < δ_W)
    (hx₀_band : ‖(x₀ : Euc 2)‖ + 4 * δ₀ < Qv.Q.bandStart l)
    (hInjW : Set.InjOn (Qv.Q.S.whitney l).extMap (Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W)) :
    ∃ δ_safe ρ_safe : ℝ, 0 < δ_safe ∧ δ_safe ≤ δ_W ∧ δ_safe ≤ 2 * δ₀ ∧ 0 < ρ_safe ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift), (S1.ρ l).1 ≤ ρ_safe →
        ∀ z ∈ Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_safe, (S1.ρ l).1 < ‖(euc4ToEuc2Prod z).2‖ →
          (Qv.Q.S.whitney l).extMap z ∉ S1.B.swarmRetainedBase S1.ρ l := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let W := Qv.Q.S.whitney l; let δ_W' : ℝ := min δ_W (4 * δ₀)
  have hδW'0 : 0 < δ_W' := lt_min hδW (by positivity)
  have hδW'_W : δ_W' ≤ δ_W := min_le_left _ _; have hδW'_4 : δ_W' ≤ 4 * δ₀ := min_le_right _ _
  obtain ⟨x₁, _, _, _, hx₁_uniq⟩ := Qv.Q.private_hit_room l
  have hx₀_uniq : ∀ u : ClosedD2, W.core u = W.core x₀ → u = x₀ := fun u hu =>
    (congrArg Prod.snd (hx₁_uniq l u (hu.trans hx₀_q))).trans (congrArg Prod.snd (hx₁_uniq l x₀ hx₀_q)).symm
  let B_band : Set M := W.framing '' {p : StandardHandle | Qv.Q.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  have hBband_cl : IsClosed B_band :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      W.framing.continuous).isClosed
  have hx₀_not_Bb : W.extMap (euc2ProdToEuc4 (x₀.1, 0)) ∉ B_band := by
    rintro ⟨p, hp_band, hp_eq⟩
    change Qv.Q.bandStart l ≤ ‖(p.1 : Euc 2)‖ at hp_band
    have hcore_eq : W.framing p = W.core x₀ := hp_eq.trans (W.extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩))
    by_cases hv0 : (p.2 : Euc 2) = 0
    · have hpeq0 : (p.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = p := Prod.ext rfl (Subtype.ext hv0.symm)
      have hu := hx₀_uniq p.1 (by change W.framing _ = _; rw [hpeq0, hcore_eq])
      rw [hu] at hp_band; linarith
    · exact hv0 (congrArg (fun q : StandardHandle => (q.2 : Euc 2))
        (Qv.Q.band_regular_injective l p (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
          (Or.inr hp_band) (Or.inl rfl) (Or.inl hv0) hcore_eq))
  obtain ⟨δ_band, hδb0, hδb_sub⟩ := Metric.isOpen_iff.mp
    (hBband_cl.isOpen_compl.preimage W.contMDiff_extMap.continuous) (euc2ProdToEuc4 (x₀.1, 0)) hx₀_not_Bb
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
    rw [W.extMap_eq] at hball
    exact hrsep_sub hball ⟨u, hu, rfl⟩
  obtain ⟨ρ_rf, hρrf0, hρrf_sub⟩ :=
    (hKfu_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))).exists_thickening_subset_open
      (Metric.isClosed_closedBall.isOpen_compl.preimage W.contMDiff_extMap.continuous) hKf0_sub
  let δ_safe : ℝ := min (δ_W' / 2) (min δ_near δ_band)
  let ρ_safe : ℝ := min (ρ_rf / 2) (δ_W' / 4)
  refine ⟨δ_safe, ρ_safe, lt_min (half_pos hδW'0) (lt_min hδn0 hδb0),
    ((min_le_left _ _).trans (by linarith)).trans hδW'_W, (min_le_left _ _).trans (by linarith),
    lt_min (half_pos hρrf0) (by positivity), fun S1 hρS1 z hz hv_gt hmem => ?_⟩
  rcases hmem with ⟨_, ⟨⟨u', w'⟩, _, rfl⟩, hEq⟩
  change (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u'.1, w'.1)) = W.extMap z at hEq
  by_cases ha : ‖u'.1‖ ≤ S1.B.a l
  · rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l ha] at hEq
    by_cases hnear : ‖u'.1 - x₀.1‖ < δ_W' / 2
    · let z' : Euc4 := euc2ProdToEuc4 (u'.1, (S1.ρ l).1 • w'.1)
      have hz'_snd : ‖(euc4ToEuc2Prod z').2‖ ≤ (S1.ρ l).1 := by
        rw [show (euc4ToEuc2Prod z').2 = (S1.ρ l).1 • w'.1 from by simp [z', euc4ToEuc2Prod_euc2ProdToEuc4],
          norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
        exact mul_le_of_le_one_right (S1.ρ l).2.1.le (mem_closedBall_zero_iff.mp w'.2)
      have hz'_ball : z' ∈ Metric.ball (euc2ProdToEuc4 (x₀.1, 0)) δ_W := by
        rw [Metric.mem_ball, dist_eq_norm]; have h1 := swOutEnv_norm_sub_z0 x₀.1 z'
        have h2 : (euc4ToEuc2Prod z').1 = u'.1 := by simp [z', euc4ToEuc2Prod_euc2ProdToEuc4]
        have hρ_le : (S1.ρ l).1 ≤ δ_W' / 4 := hρS1.trans (min_le_right _ _); rw [h2] at h1; linarith
      rw [← hInjW hz'_ball (Metric.ball_subset_ball (((min_le_left _ _).trans (by linarith)).trans hδW'_W) hz) hEq] at hv_gt
      linarith
    · push Not at hnear
      have hz'_th : euc2ProdToEuc4 (u'.1, (S1.ρ l).1 • w'.1) ∈ Metric.thickening ρ_rf K_far_0 := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u'.1, 0), ⟨u', hnear, rfl⟩, ?_⟩
        rw [dist_eq_norm, show euc2ProdToEuc4 (u'.1, (S1.ρ l).1 • w'.1) - euc2ProdToEuc4 (u'.1, 0) =
            euc2ProdToEuc4 (0, (S1.ρ l).1 • w'.1) by ext k; fin_cases k <;> simp [euc2ProdToEuc4]]
        have hsq := swP1Wire03_norm_sq_euc2Prod 0 ((S1.ρ l).1 • w'.1)
        rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        have hnorm : ‖euc2ProdToEuc4 (0, (S1.ρ l).1 • w'.1)‖ = ‖(S1.ρ l).1 • w'.1‖ := by
          nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (0, (S1.ρ l).1 • w'.1)), norm_nonneg ((S1.ρ l).1 • w'.1)]
        rw [hnorm, norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
        have h1 := mul_le_of_le_one_right (S1.ρ l).2.1.le (mem_closedBall_zero_iff.mp w'.2)
        have h2 : (S1.ρ l).1 ≤ ρ_rf / 2 := hρS1.trans (min_le_left _ _); linarith
      exact Set.disjoint_left.mp hDisj_nf
        (hδn_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)) (hEq ▸ hρrf_sub hz'_th)
  · push Not at ha
    let s := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖u'.1‖)
    have hs_bd := thinNormalScale_bounds ((S1.ρ l).2.2.trans (S1.B.base l).ρmax_le) (r₀ := 2 * S1.B.a l) (2 * ‖u'.1‖)
    let w'' : ClosedD2 := ⟨s • w'.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg ((S1.ρ l).2.1.le.trans hs_bd.1)]
      exact (mul_le_mul_of_nonneg_right hs_bd.2 (norm_nonneg _)).trans (by rw [one_mul]; exact mem_closedBall_zero_iff.mp w'.2))⟩
    refine hδb_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
      ⟨(u', w''), (S1.B.a_room l).1.le.trans ha.le, ?_⟩
    rw [← hEq]
    have hmap : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u'.1, w'.1)) =
        W.extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l) (euc2ProdToEuc4 (u'.1, w'.1))) := rfl
    rw [hmap, preparedThinMap_product_eq_v3]
    exact (W.extMap_eq (u', w'')).symm

end PureQvGuard

section HelpersAndDelayedRim

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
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

local notation "I_par" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "J_don" => Bool × S2BPuncIdx Sel

abbrev swInstC_base (i : J_don) : Qv.Q.S.κ := cdxAstra25_partnerBase Sel i.2

lemma swInstC_fst_norm_le (w : Euc4) : ‖(euc4ToEuc2Prod w).1‖ ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]
    exact swP1Wire03_norm_sq_euc2Prod _ _
  nlinarith [norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).1, sq_nonneg ‖(euc4ToEuc2Prod w).2‖]

lemma swInstC_finite_sameBase (l : Qv.Q.S.κ) : Finite {i : J_don // swInstC_base (Sel := Sel) i = l} :=
  Set.Finite.to_subtype (s := {i : J_don | swInstC_base (Sel := Sel) i = l})
    ((Set.finite_univ.prod (partnerBase_finite Sel l)).subset
      fun (i : J_don) (hi : swInstC_base (Sel := Sel) i = l) => ⟨trivial, hi⟩)

lemma swInstC_hdonThin_sub_thinPuncBox (i : J_don) {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d} ⊆
      swGroupCThinPuncBox ((R i.1).torus i.2) (d / 2) := by
  intro H_don; rintro _ ⟨w, ⟨hq, hv⟩, rfl⟩
  let w' : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, d⁻¹ • (euc4ToEuc2Prod w).2)
  have hw'_q : ‖(euc4ToEuc2Prod w').1‖ ≤ 1 / 4 := by simpa [w', euc4ToEuc2Prod_euc2ProdToEuc4] using hq
  have hw'_v : ‖(euc4ToEuc2Prod w').2‖ ≤ 1 := by
    rw [show (euc4ToEuc2Prod w').2 = d⁻¹ • (euc4ToEuc2Prod w).2 from by simp [w', euc4ToEuc2Prod_euc2ProdToEuc4],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le)]
    exact (inv_mul_le_iff₀ hd0).mpr (by linarith)
  refine ⟨w', ⟨hw'_q, hw'_v⟩, ?_⟩
  change ((R i.1).torus i.2).torusMap (torusNormalScale (d / 2) (torusChordMap w')) =
    ((R i.1).torus i.2).torusMap (torusNormalScale (1 / 2) (torusChordMap w))
  rw [swGroupC_scale_torusChordMap (hw'_q.trans (by norm_num)) hw'_v,
    swGroupC_scale_torusChordMap (hq.trans (by norm_num)) (hv.trans hd1)]
  congr 2; refine congrArg euc2ProdToEuc4 (Prod.ext (by simp [w', euc4ToEuc2Prod_euc2ProdToEuc4]) ?_)
  simp only [w', euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; rw [show d / 2 * d⁻¹ = 1 / 2 by field_simp [hd0.ne']]

lemma swInstC_resCollar_sub_Zres
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (i : J_don) {r_lo : ℝ} (hr_ge : r_res (swInstC_base (Sel := Sel) i) ≤ r_lo) :
    swGroupCReserveCollar ((R i.1).torus i.2) r_lo ⊆ Z_res := by
  rintro _ ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
  change ((R i.1).torus i.2).torusMap (torusNormalScale (1 / 2) (torusChordMap z)) ∈ Z_res
  rw [swGroupC_scale_torusChordMap (hz2.trans (by norm_num)) hz3]
  exact hGood.h04A.hCont (swInstC_base (Sel := Sel) i) false ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
    ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).num.offset_bd i.2)
    ((R i.1).num.width_bd i.2) ((R i.1).torus i.2) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
    (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)

/-- **Catch #3 Delayed Rim-Collar Clearance (`swFinalInstC_delayedRim_clear_slotObs`)**. -/
theorem swFinalInstC_delayedRim_clear_slotObs
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    (i : J_don) {r_exp : ℝ} (hr_ge : r_res (swInstC_base (Sel := Sel) i) ≤ r_exp)
    (hRim_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
      Disjoint (swGroupCReserveCollar ((R i.1).torus i.2) r_exp) ((S1.t k).torusMap j '' modelPuncturedTorus4D))
    (x : I_par) :
    Disjoint (swGroupCReserveCollar ((R i.1).torus i.2) r_exp) (swFinalSlotObs sep x) := by
  let T := (R i.1).torus i.2
  have hSub_half : swGroupCReserveCollar T r_exp ⊆ swGroupCHalfPuncBox T := Set.image_mono (by exact fun _ hz => ⟨hz.2.1, hz.2.2⟩)
  have hSub_full : swGroupCReserveCollar T r_exp ⊆ T.torusMap '' swarmFullThickTorus4D :=
    hSub_half.trans ((sub24_08F2_thinChordBox_subset_donorPuncBox T (by norm_num) (by norm_num)).trans
      (sub24_08F2_donorPuncBox_subset_full T))
  have hSub_Z := swInstC_resCollar_sub_Zres hGood i hr_ge
  have hWall := (swRSplice03_halfChordBox_avoids_obstacle_and_walls hLift hFull.cornerChart_imgBall_pairwise_disjoint
    ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2) ((R i.1).num.width_pos i.2)
    ((R i.1).num.width_le i.2) T (by norm_num) le_rfl).mono_right
    (Set.union_subset_union_right _ (r2b_v6StepDKbB_subset_v0AllCapBdy Qv))
  obtain ⟨hExDual, hCres⟩ := sub24_08F3_fullDonor_clear_exactDual_and_crescent hFull sep
    ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2) ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) T
  refine Disjoint.mono_right (swGroupC_slotObs_sub_universal sep x) ?_
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_
    (disjoint_iUnion_right.mpr fun m => (hExDual m).mono_left hSub_full))
    (hCres.mono_left hSub_full)) (hWall.mono_left hSub_half)
  refine Disjoint.union_right (Disjoint.union_right (disjoint_iUnion_right.mpr fun m => ?_) ?_)
    (disjoint_iUnion_right.mpr fun m => (swGroupC_fullDonor_disj_outerCollar hLift
      ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2) ((R i.1).num.width_pos i.2)
      ((R i.1).num.width_le i.2) T m).mono_left hSub_full)
  · rw [S1.stage1_thickening_eq]
    exact Disjoint.union_right ((hGood.h04A.hRet m).symm.mono_left hSub_Z) (disjoint_iUnion_right.mpr fun j => hRim_tori m j)
  · refine disjoint_iUnion_right.mpr fun m => disjoint_iUnion_right.mpr fun j => ?_
    have hEx := hGood.h04A.hClear.1.1.2.2.2.1 m j
    cases hkind : S1.kind m j with
    | parallelTorus => exact disjoint_empty _
    | localFill => rw [hkind] at hEx; exact (hEx.1.mono_right (hSub_Z.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm

end HelpersAndDelayedRim

#print axioms Poincare4DModern.Core.swFinalInstC_exists_pureQv_retBaseGuard
#print axioms Poincare4DModern.Core.swFinalInstC_delayedRim_clear_slotObs

end Poincare4DModern.Core
