import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02B_ManifoldPushOut4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v5_canon` Geometric Closer — Module 02C: Manifold Radial Push-Out Diffeomorphism
(`BKKPR15_16Stage4_SwarmTorusV5Geom_02C_CapBPushOut4D`)

1. **`exists_v5geom_clifford_radial_pushOut_manifold`**: Lifts the Euclidean radial push-out
   diffeomorphism `Ψ` from Module `02A` via `SmoothDiffeo4D.ofChartDiffeo` into `M`, supported inside
   `scaledEmbed '' {cliffRhoSq < (cliffR0 + δ)²}`, fixing `(Qv.Q.clifford k).torus`,
   `Set.range (Qv.Q.torusPuncture k).framing`, and `Set.range (Qv.Q.S.whitney k).core` pointwise,
   preserving `D_thick kᶜ`, and pushing ANY compact `X` avoiding those three sets strictly outside
   `D_thick k` AND strictly outside EVERY `SwarmV5.swarmLiftParTorus Qv hLift k ...`!
2. **`v5geom_isClosed_stage3WhitneyObstacle`** & **`v5geom_isClosed_clifford_torus`**: Clean closedness
   lemmas for the obstacle and Clifford torus.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Geom

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Manifold-Level Clifford Radial Push-Out Diffeomorphism -/

/-- **Manifold-Level Clifford Radial Push-Out Diffeomorphism (`exists_v5geom_clifford_radial_pushOut_manifold`)**:
Given ANY compact `X ⊆ M` disjoint from `(Qv.Q.clifford k).torus`, `Set.range (Qv.Q.torusPuncture k).framing`,
and `Set.range (Qv.Q.S.whitney k).core`, and ANY `0 < δ ≤ 1/16`, produces a global `Φ : SmoothDiffeo4D M`
supported inside `scaledEmbed '' {cliffRhoSq < (cliffR0 + δ)²}` fixing `CliffordTorus 1`,
`torusPuncture k`, and `whitney k .core` pointwise, mapping the complement of `D_thick k` into itself,
and pushing ALL of `X` strictly outside `D_thick k` AND strictly outside EVERY `swarmLiftParTorus k`! -/
theorem exists_v5geom_clifford_radial_pushOut_manifold
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {X : Set M} (hX_cpt : IsCompact X)
    (hX_tor : Disjoint X (Qv.Q.clifford k).torus)
    (hX_punc : Disjoint X (Set.range (Qv.Q.torusPuncture k).framing))
    (hX_whit : Disjoint X (Set.range (Qv.Q.S.whitney k).core))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ (Qv.Q.cornerChart k).chart.scaledEmbed ''
          {z : Euc4 | cliffRhoSq z < (cliffR0 + δ) ^ 2}, Φ x = x) ∧
      (∀ x ∈ (Qv.Q.clifford k).torus, Φ x = x) ∧
      (∀ x ∈ Set.range (Qv.Q.torusPuncture k).framing, Φ x = x) ∧
      (∀ x ∈ Set.range (Qv.Q.S.whitney k).core, Φ x = x) ∧
      (∀ x, x ∉ (Qv.Q.transverseSurface k).body.thickening →
        Φ x ∉ (Qv.Q.transverseSurface k).body.thickening) ∧
      Disjoint (Φ '' X) (Qv.Q.transverseSurface k).body.thickening ∧
      (∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        Disjoint (Φ '' X)
          ((SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) := by
  classical
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hsc0 : 0 < C.scale := C.scale_pos
  have hInj4 := C.scaledEmbed_injOn hR4.le
  let D_E : Set Euc4 := swarmModelStage.toThickened.thickening
  have hDE_sub2 : D_E ⊆ Metric.ball (0 : Euc4) 2 := fun _ hz => swarmModelStage_thickening_subset_ball2 hz
  have hDE_cpt : IsCompact D_E := swarmModelStage.toThickened.isCompact_thickening
  have hDE_rho : ∀ z ∈ D_E, cliffRhoSq z ≤ cliffR0 ^ 2 := fun z hz => by
    rw [cliffR0_sq]; exact swarmModelStage_thickening_cliffRhoSq_le hz
  let X_E : Set Euc4 := {z : Euc4 | z ∈ D_E ∧ C.scaledEmbed z ∈ X}
  have hcontD : ContinuousOn C.scaledEmbed D_E :=
    (OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.mono
      fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hDE_sub2 hz)
  have hXE_cpt : IsCompact X_E :=
    hDE_cpt.of_isClosed_subset
      (hcontD.preimage_isClosed_of_isClosed hDE_cpt.isClosed hX_cpt.isClosed)
      fun _ hz => hz.1
  by_cases hXE_ne : X_E.Nonempty
  · have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hXE_rho_pos : ∀ z ∈ X_E, 0 < cliffRhoSq z := by
      intro z ⟨_, hzX⟩
      refine lt_of_le_of_ne (cliffRhoSq_nonneg z) fun h0 => ?_
      have h1 : ‖euc4FstCLM z‖ = 1 := by
        unfold cliffRhoSq at h0; nlinarith [sq_nonneg (‖euc4FstCLM z‖ - 1), sq_nonneg (‖euc4SndCLM z‖ - 1)]
      have h2 : ‖euc4SndCLM z‖ = 1 := by
        unfold cliffRhoSq at h0; nlinarith [sq_nonneg (‖euc4FstCLM z‖ - 1), sq_nonneg (‖euc4SndCLM z‖ - 1)]
      have hCT : z ∈ DiffTop.CliffordTorus 1 := by
        have hs1 : (z 0) ^ 2 + (z 1) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq (euc4FstCLM z); rw [Fin.sum_univ_two, h1] at h
          have h00 : (euc4FstCLM z) 0 = z 0 := rfl
          have h01 : (euc4FstCLM z) 1 = z 1 := rfl
          simp only [h00, h01, Real.norm_eq_abs, sq_abs] at h; linarith
        have hs2 : (z 2) ^ 2 + (z 3) ^ 2 = 1 := by
          have h := EuclideanSpace.norm_sq_eq (euc4SndCLM z); rw [Fin.sum_univ_two, h2] at h
          have h02 : (euc4SndCLM z) 0 = z 2 := rfl
          have h03 : (euc4SndCLM z) 1 = z 3 := rfl
          simp only [h02, h03, Real.norm_eq_abs, sq_abs] at h; linarith
        exact ⟨by linarith, by linarith⟩
      exact Set.disjoint_left.mp hX_tor hzX (by rw [Qv.Q.clifford_torus k]; exact ⟨z, hCT, rfl⟩)
    obtain ⟨zm, hzm, hmin⟩ := hXE_cpt.exists_isMinOn hXE_ne continuous_cliffRhoSq.continuousOn
    have hzm_pos : 0 < cliffRhoSq zm := hXE_rho_pos zm hzm
    let ρ_min : ℝ := min (Real.sqrt (cliffRhoSq zm) / 2) (cliffR0 / 2)
    have hρ0 : 0 < ρ_min := lt_min (half_pos (Real.sqrt_pos.mpr hzm_pos)) (half_pos cliffR0_pos)
    have hρlt : ρ_min < cliffR0 := lt_of_le_of_lt (min_le_right _ _) (by linarith [cliffR0_pos])
    have hXE_ge : ∀ z ∈ X_E, ρ_min ^ 2 ≤ cliffRhoSq z := fun z hz => by
      have h1 : ρ_min ≤ Real.sqrt (cliffRhoSq zm) / 2 := min_le_left _ _
      have h2 : ρ_min ^ 2 ≤ cliffRhoSq zm / 4 := by
        have hsq : (Real.sqrt (cliffRhoSq zm) / 2) ^ 2 = cliffRhoSq zm / 4 := by
          rw [div_pow, Real.sq_sqrt hzm_pos.le]; norm_num
        nlinarith [Real.sqrt_nonneg (cliffRhoSq zm)]
      have hmin_z : cliffRhoSq zm ≤ cliffRhoSq z := hmin hz
      linarith
    have hXE_nz : ∀ z ∈ X_E, euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0 := fun z hz => by
      have hbd := cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) (hDE_rho z hz.1)
      exact ⟨norm_pos_iff.mp (by linarith [hbd.1, cliffR0_lt_16]), norm_pos_iff.mp (by linarith [hbd.2.2.1, cliffR0_lt_16])⟩
    have hPunc_nz : ∀ z ∈ Set.range swarmModelPuncture.framing, euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0 := by
      rintro _ ⟨p, rfl⟩
      obtain ⟨h1, h2, _⟩ := swarmModelPuncture_norms_and_dir p
      have hv := mem_closedBall_zero_iff.mp p.2.2
      have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans hv)
      have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans hv)
      exact ⟨norm_pos_iff.mp (by linarith), norm_pos_iff.mp (by linarith)⟩
    let K_T : Set Euc4 := cliffDirPair '' X_E
    let K_punc : Set Euc4 :=
      cliffDirPair '' Set.range swarmModelPuncture.framing ∪ {euc2ProdToEuc4 (torusBaseE0, torusBaseE0)}
    have hKT_cpt : IsCompact K_T := hXE_cpt.image_of_continuousOn (continuousOn_cliffDirPair.mono hXE_nz)
    have hKp_cpt : IsCompact K_punc :=
      ((isCompact_range swarmModelPuncture.framing.continuous).image_of_continuousOn
        (continuousOn_cliffDirPair.mono hPunc_nz)).union isCompact_singleton
    have hKT_disj : Disjoint K_T K_punc := by
      rw [Set.disjoint_left]
      rintro _ ⟨z, hzXE, rfl⟩ hp
      rcases hp with ⟨_, ⟨p, rfl⟩, hdir_eq⟩ | hsing
      · obtain ⟨v, hn1, hn2⟩ := swarmModelStage_thickening_norms hzXE.1
        let p' : StandardHandle := (p.1, v)
        obtain ⟨hpn1, hpn2, hpdir'⟩ := swarmModelPuncture_norms_and_dir p'
        obtain ⟨_, _, hpdir⟩ := swarmModelPuncture_norms_and_dir p
        have hdir_p' : cliffDirPair z = cliffDirPair (swarmModelPuncture.framing p') := by
          rw [← hdir_eq, hpdir, hpdir']
        have hzeq : z = swarmModelPuncture.framing p' :=
          eq_of_cliffDirPair_and_norms (hXE_nz z hzXE).1 (hXE_nz z hzXE).2 hdir_p'
            (hn1.trans hpn1.symm) (hn2.trans hpn2.symm)
        exact Set.disjoint_left.mp hX_punc hzXE.2 ⟨p', by rw [hLift.puncture_framing_eq k p', hzeq]⟩
      · have hdir_e0 : cliffDirPair z = euc2ProdToEuc4 (torusBaseE0, torusBaseE0) := mem_singleton_iff.mp hsing
        have hbd := cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) (hDE_rho z hzXE.1)
        have hR1 : 0 < ‖euc4FstCLM z‖ := by linarith [hbd.1, cliffR0_lt_16]
        have hR2 : 0 < ‖euc4SndCLM z‖ := by linarith [hbd.2.2.1, cliffR0_lt_16]
        have hzeq : z = euc2ProdToEuc4 (‖euc4FstCLM z‖ • torusBaseE0, ‖euc4SndCLM z‖ • torusBaseE0) := by
          refine eq_of_cliffDirPair_and_norms (hXE_nz z hzXE).1 (hXE_nz z hzXE).2 ?_ ?_ ?_
          · rw [hdir_e0, cliffDirPair_smul_unit norm_torusBaseE0 norm_torusBaseE0 hR1 hR2]
          · change ‖euc4FstCLM z‖ = ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_torusBaseE0, mul_one, Real.norm_of_nonneg hR1.le]
          · change ‖euc4SndCLM z‖ = ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_torusBaseE0, mul_one, Real.norm_of_nonneg hR2.le]
        have hzW : z ∈ DiffTop.ModelWhitneyQuarter := by
          rw [hzeq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [euc2ProdToEuc4, torusBaseE0, hR1.le, hR2.le]
        exact Set.disjoint_left.mp hX_whit hzXE.2
          (v5geom_whitney_covers_modelQuarter_in_thickening Qv hLift k (hDE_rho z hzXE.1) hzW)
    obtain ⟨U_T, U_punc, hUT_open, hUp_open, hKT_sub, hKp_sub, hU_disj⟩ :=
      normal_separation hKT_cpt.isClosed hKp_cpt.isClosed hKT_disj
    have hδ'_ex : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
        ∀ z : Euc4, cliffRhoSq z ≤ (cliffR0 + δ') ^ 2 →
          C.scaledEmbed z ∈ Set.range (Qv.Q.S.whitney k).core → cliffDirPair z ∈ U_punc := by
      let B_hi : Set Euc4 := {z : Euc4 | cliffRhoSq z ≤ (cliffR0 + δ) ^ 2}
      have hBhi_sub2 : B_hi ⊆ Metric.ball (0 : Euc4) 2 := fun z hz =>
        (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16]) hz).2.2.2.2
      have hBhi_cpt : IsCompact B_hi :=
        (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
          (isClosed_le continuous_cliffRhoSq continuous_const) fun z hz => Metric.ball_subset_closedBall (hBhi_sub2 hz)
      have hBhi_nz : ∀ z ∈ B_hi, euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0 := fun z hz => by
        have hbd := cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16]) hz
        exact ⟨norm_pos_iff.mp (by linarith [hbd.1, cliffR0_lt_16]), norm_pos_iff.mp (by linarith [hbd.2.2.1, cliffR0_lt_16])⟩
      have hW_cpt : IsCompact (Set.range (Qv.Q.S.whitney k).core) :=
        isCompact_range (Qv.Q.S.whitney k).core.continuous
      have hCB_cont : ContinuousOn C.scaledEmbed B_hi :=
        (OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.mono
          fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hBhi_sub2 hz)
      let BadW : Set Euc4 := {z : Euc4 | z ∈ B_hi ∧ C.scaledEmbed z ∈ Set.range (Qv.Q.S.whitney k).core ∧
          cliffDirPair z ∉ U_punc}
      have hBadW_cpt : IsCompact BadW := by
        have hcl1 := hCB_cont.preimage_isClosed_of_isClosed hBhi_cpt.isClosed hW_cpt.isClosed
        have hcl2 := (continuousOn_cliffDirPair.mono hBhi_nz).preimage_isClosed_of_isClosed
          hBhi_cpt.isClosed hUp_open.isClosed_compl
        exact hBhi_cpt.of_isClosed_subset (by
          have : BadW = {z | z ∈ B_hi ∧ C.scaledEmbed z ∈ Set.range (Qv.Q.S.whitney k).core} ∩
              {z | z ∈ B_hi ∧ cliffDirPair z ∉ U_punc} := by ext z; simp [BadW]
          rw [this]; exact hcl1.inter hcl2) fun _ hz => hz.1
      by_cases hne : BadW.Nonempty
      · obtain ⟨zw, hzw, hminW⟩ := hBadW_cpt.exists_isMinOn hne continuous_cliffRhoSq.continuousOn
        have hzw_gt : cliffR0 ^ 2 < cliffRhoSq zw := by
          refine lt_of_not_ge fun hle => ?_
          have hmem_BP : C.scaledEmbed zw ∈ (Qv.Q.transverseSurface k).body.thickening ∪
              Set.range (Qv.Q.torusPuncture k).framing := by
            rcases cliffRhoSq_le_mem_stage_union_puncture hle with hB | ⟨p, hp⟩
            · left; rw [hLift.body_thickening_eq k]; exact ⟨zw, hB, rfl⟩
            · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
          obtain ⟨w', ⟨hw'W, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model k ⟨hzw.2.1, hmem_BP⟩
          have heq : zw = w' := hInj4 (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hBhi_sub2 hzw.1))) hw'4 hw'Eq.symm
          rw [← heq] at hw'W
          have hbd := cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hle
          have hR1 : 0 < ‖euc4FstCLM zw‖ := by linarith [hbd.1, cliffR0_lt_16]
          have hR2 : 0 < ‖euc4SndCLM zw‖ := by linarith [hbd.2.2.1, cliffR0_lt_16]
          have hdir : cliffDirPair zw = euc2ProdToEuc4 (torusBaseE0, torusBaseE0) := by
            have hzw_eq : zw = euc2ProdToEuc4 (zw 0 • torusBaseE0, zw 2 • torusBaseE0) := by
              ext i; fin_cases i <;> simp [euc2ProdToEuc4, torusBaseE0, hw'W.2.1, hw'W.2.2.2]
            have hz0 : 0 < zw 0 := by
              have : ‖euc4FstCLM zw‖ = zw 0 := by
                have h : ‖euc4FstCLM zw‖ ^ 2 = zw 0 ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
                  simp [euc4FstCLM, euc4ToEuc2Prod, hw'W.2.1, Real.norm_eq_abs, sq_abs]
                nlinarith [norm_nonneg (euc4FstCLM zw), hw'W.1]
              linarith
            have hz2 : 0 < zw 2 := by
              have : ‖euc4SndCLM zw‖ = zw 2 := by
                have h : ‖euc4SndCLM zw‖ ^ 2 = zw 2 ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
                  simp [euc4SndCLM, euc4ToEuc2Prod, hw'W.2.2.2, Real.norm_eq_abs, sq_abs]
                nlinarith [norm_nonneg (euc4SndCLM zw), hw'W.2.2.1]
              linarith
            conv_lhs => rw [hzw_eq]
            exact cliffDirPair_smul_unit norm_torusBaseE0 norm_torusBaseE0 hz0 hz2
          exact hzw.2.2 (hKp_sub (Or.inr (mem_singleton_iff.mpr hdir)))
        let δ' : ℝ := min δ ((Real.sqrt (cliffRhoSq zw) - cliffR0) / 2)
        have hsq_gt : cliffR0 < Real.sqrt (cliffRhoSq zw) := by
          have : cliffR0 ^ 2 < Real.sqrt (cliffRhoSq zw) ^ 2 := by
            rw [Real.sq_sqrt (cliffRhoSq_nonneg zw)]; exact hzw_gt
          nlinarith [cliffR0_pos, Real.sqrt_nonneg (cliffRhoSq zw)]
        have hδ'0 : 0 < δ' := lt_min hδ0 (by linarith)
        refine ⟨δ', hδ'0, min_le_left _ _, fun z hz hW => ?_⟩
        by_contra hnot
        have hz_Bhi : z ∈ B_hi := show cliffRhoSq z ≤ (cliffR0 + δ) ^ 2 from hz.trans (by
          have : δ' ≤ δ := min_le_left _ _
          nlinarith [cliffR0_pos])
        have hmin_le : cliffRhoSq zw ≤ cliffRhoSq z := hminW ⟨hz_Bhi, hW, hnot⟩
        have hlt : cliffR0 + δ' < Real.sqrt (cliffRhoSq zw) := by
          have : δ' ≤ (Real.sqrt (cliffRhoSq zw) - cliffR0) / 2 := min_le_right _ _
          linarith
        have hlt_sq : (cliffR0 + δ') ^ 2 < cliffRhoSq zw := by
          have h := mul_self_lt_mul_self (by linarith [cliffR0_pos]) hlt
          rwa [← sq, ← sq, Real.sq_sqrt (cliffRhoSq_nonneg zw)] at h
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨δ, hδ0, le_rfl, fun z hz hW => ?_⟩
        by_contra hnot
        have : z ∈ BadW := ⟨hz, hW, hnot⟩
        rw [hne] at this; exact this
    obtain ⟨δ', hδ'0, hδ'le, hW_in_Up⟩ := hδ'_ex
    obtain ⟨Ψ, hΨ_cd, hΨ_bij, hΨ_fd, hΨ_outer, hΨ_ball2, hΨ_inner, hΨ_punc, hΨ_mono, hΨ_push⟩ :=
      exists_clifford_radial_pushOut_diffeo4D hρ0 hρlt hδ'0 (hδ'le.trans hδ) hKT_cpt hUT_open hKT_sub hU_disj
    let A : Euc4 → Euc4 := fun y => C.center + C.scale • y
    let B : Euc4 → Euc4 := fun w => C.scale⁻¹ • (w - C.center)
    let g : Euc4 → Euc4 := fun w => A (Ψ (B w))
    have hAB : ∀ y, B (A y) = y := fun y => by
      dsimp only [A, B]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsc0.ne', one_smul]
    have hBA : ∀ w, A (B w) = w := fun w => by
      dsimp only [A, B]; rw [smul_smul, mul_inv_cancel₀ hsc0.ne', one_smul, add_sub_cancel]
    have hA_cd : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul C.scale)
    have hB_cd : ContDiff ℝ ∞ B := (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
    have hg_cd : ContDiff ℝ ∞ g := hA_cd.comp (hΨ_cd.comp hB_cd)
    have hA_bij : Function.Bijective A :=
      ⟨fun x y h => by have := congrArg B h; simpa [hAB] using this, fun w => ⟨B w, hBA w⟩⟩
    have hB_bij : Function.Bijective B :=
      ⟨fun x y h => by have := congrArg A h; simpa [hBA] using this, fun y => ⟨A y, hAB y⟩⟩
    have hg_bij : Function.Bijective g := hA_bij.comp (hΨ_bij.comp hB_bij)
    have hg_fd : ∀ w : Euc4, Function.Bijective (fderiv ℝ g w) := fun w => by
      have hfdA : fderiv ℝ A (Ψ (B w)) = C.scale • ContinuousLinearMap.id ℝ Euc4 :=
        ((hasFDerivAt_id (Ψ (B w))).const_smul C.scale |>.const_add C.center).fderiv
      have hfdB : fderiv ℝ B w = C.scale⁻¹ • ContinuousLinearMap.id ℝ Euc4 :=
        ((hasFDerivAt_id w).sub_const C.center |>.const_smul C.scale⁻¹).fderiv
      have hA_fd_bij : Function.Bijective (fderiv ℝ A (Ψ (B w))) := by
        rw [hfdA]
        refine ⟨fun u v h => ?_, fun u => ⟨C.scale⁻¹ • u, by
          simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hsc0.ne',
            one_smul]⟩⟩
        have h' : C.scale • u = C.scale • v := by simpa using h
        exact smul_right_injective Euc4 hsc0.ne' h'
      have hB_fd_bij : Function.Bijective (fderiv ℝ B w) := by
        rw [hfdB]
        refine ⟨fun u v h => ?_, fun u => ⟨C.scale • u, by
          simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul,
            inv_mul_cancel₀ hsc0.ne', one_smul]⟩⟩
        have h' : C.scale⁻¹ • u = C.scale⁻¹ • v := by simpa using h
        exact smul_right_injective Euc4 (inv_ne_zero hsc0.ne') h'
      have hcomp : fderiv ℝ g w =
          (fderiv ℝ A (Ψ (B w))).comp ((fderiv ℝ Ψ (B w)).comp (fderiv ℝ B w)) :=
        (((hA_cd.differentiable (by simp) _).hasFDerivAt.comp (B w)
          (hΨ_cd.differentiable (by simp) _).hasFDerivAt).comp w
          (hB_cd.differentiable (by simp) _).hasFDerivAt).fderiv
      rw [hcomp]
      exact hA_fd_bij.comp ((hΨ_fd (B w)).comp hB_fd_bij)
    have hg_id : ∀ w : Euc4, w ∉ Metric.ball C.center (2 * C.scale) → g w = w := fun w hw => by
      have hBw : B w ∉ Metric.ball (0 : Euc4) 2 := by
        intro hmem; apply hw
        rw [Metric.mem_ball, dist_eq_norm]
        have h2 : ‖C.scale⁻¹ • (w - C.center)‖ < 2 := mem_ball_zero_iff.mp hmem
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsc0.le)] at h2
        have h3 := mul_lt_mul_of_pos_left h2 hsc0
        rwa [← mul_assoc, mul_inv_cancel₀ hsc0.ne', one_mul, mul_comm C.scale 2] at h3
      dsimp only [g]; rw [hΨ_ball2 (B w) hBw, hBA w]
    obtain ⟨Φ, hΦ_on, hΦ_off⟩ :=
      SmoothDiffeo4D.ofChartDiffeo C (by positivity : 0 < 2 * C.scale) (by linarith : 2 * C.scale < C.radius)
        g hg_cd hg_bij hg_fd hg_id
    have hΦ_scaled : ∀ z ∈ Metric.ball (0 : Euc4) 4, Φ (C.scaledEmbed z) = C.scaledEmbed (Ψ z) := fun z hz => by
      have hbz : A z ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm]; dsimp only [A]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsc0.le]
        have h4 : ‖z‖ < 4 := mem_ball_zero_iff.mp hz; nlinarith
      have hmem : C.scaledEmbed z ∈ C.imgOpenBall := ⟨A z, hbz, rfl⟩
      rw [hΦ_on _ hmem]
      change C.e.symm (g (C.e (C.e.symm (A z)))) = C.e.symm (A (Ψ z))
      rw [C.e.right_inv (C.closedBall_subset_target (Metric.ball_subset_closedBall hbz))]
      dsimp only [g]; rw [hAB z]
    have hΨ_maps_ball2 : ∀ z : Euc4, z ∈ Metric.ball (0 : Euc4) 2 → Ψ z ∈ Metric.ball (0 : Euc4) 2 := fun z hz => by
      by_contra hnot
      have h1 : Ψ (Ψ z) = Ψ z := hΨ_ball2 (Ψ z) hnot
      exact hnot ((hΨ_bij.1 h1).symm ▸ hz)
    have hfix_punc : ∀ x ∈ Set.range (Qv.Q.torusPuncture k).framing, Φ x = x := by
      rintro _ ⟨p, rfl⟩
      rw [hLift.puncture_framing_eq k p]
      have hbp : swarmModelPuncture.framing p ∈ Metric.ball (0 : Euc4) 2 := by
        obtain ⟨h1, h2, _⟩ := swarmModelPuncture_norms_and_dir p
        have hv := mem_closedBall_zero_iff.mp p.2.2
        have hvsq : (p.2 : Euc 2) 0 ^ 2 + (p.2 : Euc 2) 1 ^ 2 ≤ 1 := by
          have h := EuclideanSpace.norm_sq_eq (p.2 : Euc 2); rw [Fin.sum_univ_two] at h
          simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith [norm_nonneg (p.2 : Euc 2)]
        have hrho : cliffRhoSq (swarmModelPuncture.framing p) ≤ cliffR0 ^ 2 := by
          rw [cliffR0_sq]; unfold cliffRhoSq; rw [h1, h2]; nlinarith
        exact (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hrho).2.2.2.2
      rw [hΦ_scaled _ (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hbp)]
      rw [hΨ_punc _ (hKp_sub (Or.inl ⟨swarmModelPuncture.framing p, ⟨p, rfl⟩, rfl⟩))]
    have hpres_compl : ∀ x, x ∉ (Qv.Q.transverseSurface k).body.thickening →
        Φ x ∉ (Qv.Q.transverseSurface k).body.thickening := by
      intro x hx hΦx
      rw [hLift.body_thickening_eq k] at hΦx
      rcases hΦx with ⟨w, hwD, hwEq⟩
      by_cases hxB : x ∈ C.e.symm '' Metric.ball C.center (2 * C.scale)
      · rcases hxB with ⟨y, hyB, rfl⟩
        have hBy2 : B y ∈ Metric.ball (0 : Euc4) 2 := by
          rw [Metric.mem_ball, dist_eq_norm] at hyB
          rw [mem_ball_zero_iff]; dsimp only [B]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsc0.le)]
          have h3 := mul_lt_mul_of_pos_left hyB (inv_pos.mpr hsc0)
          rwa [mul_comm 2 C.scale, ← mul_assoc, inv_mul_cancel₀ hsc0.ne', one_mul] at h3
        have hx_eq : C.e.symm y = C.scaledEmbed (B y) := by
          change C.e.symm y = C.e.symm (A (B y)); rw [hBA y]
        rw [hx_eq, hΦ_scaled (B y) (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hBy2)] at hwEq
        have hΨ_eq : Ψ (B y) = w :=
          hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hΨ_maps_ball2 _ hBy2)))
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hDE_sub2 hwD)))
            hwEq.symm
        have hrho_le : cliffRhoSq (B y) ≤ cliffR0 ^ 2 :=
          (hΨ_mono (B y)).trans (by rw [hΨ_eq]; exact hDE_rho w hwD)
        rcases cliffRhoSq_le_mem_stage_union_puncture hrho_le with hD' | ⟨p, hp⟩
        · exact hx (by rw [hx_eq, hLift.body_thickening_eq k]; exact ⟨B y, hD', rfl⟩)
        · have hfix : Ψ (B y) = B y :=
            hΨ_punc (B y) (hKp_sub (Or.inl ⟨B y, ⟨p, hp⟩, rfl⟩))
          rw [hfix] at hΨ_eq
          exact hx (by rw [hx_eq, hΨ_eq, hLift.body_thickening_eq k]; exact ⟨w, hwD, rfl⟩)
      · rw [hΦ_off x hxB] at hwEq
        exact hx (by rw [← hwEq, hLift.body_thickening_eq k]; exact ⟨w, hwD, rfl⟩)
    have hdisj_body : Disjoint (Φ '' X) (Qv.Q.transverseSurface k).body.thickening := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hxX, rfl⟩ hΦD
      have hxD : x ∈ (Qv.Q.transverseSurface k).body.thickening := by
        by_contra hnot; exact hpres_compl x hnot hΦD
      rw [hLift.body_thickening_eq k] at hxD hΦD
      rcases hxD with ⟨z, hzD, rfl⟩
      rcases hΦD with ⟨w, hwD, hwEq⟩
      have hzXE : z ∈ X_E := ⟨hzD, hxX⟩
      have hgt : cliffR0 ^ 2 < cliffRhoSq (Ψ z) := hΨ_push z (hXE_ge z hzXE) ⟨z, hzXE, rfl⟩
      rw [hΦ_scaled z (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hDE_sub2 hzD))] at hwEq
      have hΨ_eq : Ψ z = w :=
        hInj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (hΨ_maps_ball2 z (hDE_sub2 hzD))))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hDE_sub2 hwD)))
          hwEq.symm
      have hle : cliffRhoSq (Ψ z) ≤ cliffR0 ^ 2 := by rw [hΨ_eq]; exact hDE_rho w hwD
      linarith
    refine ⟨Φ, ?_, ?_, hfix_punc, ?_, hpres_compl, hdisj_body, ?_⟩
    · intro x hx
      by_cases hxB : x ∈ C.e.symm '' Metric.ball C.center (2 * C.scale)
      · rcases hxB with ⟨y, hyB, rfl⟩
        have hBy2 : B y ∈ Metric.ball (0 : Euc4) 2 := by
          rw [Metric.mem_ball, dist_eq_norm] at hyB
          rw [mem_ball_zero_iff]; dsimp only [B]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsc0.le)]
          have h3 := mul_lt_mul_of_pos_left hyB (inv_pos.mpr hsc0)
          rwa [mul_comm 2 C.scale, ← mul_assoc, inv_mul_cancel₀ hsc0.ne', one_mul] at h3
        have hx_eq : C.e.symm y = C.scaledEmbed (B y) := by
          change C.e.symm y = C.e.symm (A (B y)); rw [hBA y]
        rw [hx_eq, hΦ_scaled (B y) (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hBy2)]
        have hge : (cliffR0 + δ) ^ 2 ≤ cliffRhoSq (B y) :=
          not_lt.mp fun hlt => hx ⟨B y, hlt, hx_eq.symm⟩
        have hge' : (cliffR0 + δ') ^ 2 ≤ cliffRhoSq (B y) :=
          (by nlinarith [cliffR0_pos] : (cliffR0 + δ') ^ 2 ≤ (cliffR0 + δ) ^ 2).trans hge
        rw [hΨ_outer (B y) hge']
      · exact hΦ_off x hxB
    · intro x hx
      rw [Qv.Q.clifford_torus k] at hx
      rcases hx with ⟨z, hzCT, rfl⟩
      have hrho0 : cliffRhoSq z = 0 := by
        have h1 : ‖euc4FstCLM z‖ = 1 := by
          have hsq : ‖euc4FstCLM z‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have h00 : (euc4FstCLM z) 0 = z 0 := rfl
            have h01 : (euc4FstCLM z) 1 = z 1 := rfl
            simp only [h00, h01, Real.norm_eq_abs, sq_abs]
            linarith [hzCT.1]
          nlinarith [norm_nonneg (euc4FstCLM z)]
        have h2 : ‖euc4SndCLM z‖ = 1 := by
          have hsq : ‖euc4SndCLM z‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have h02 : (euc4SndCLM z) 0 = z 2 := rfl
            have h03 : (euc4SndCLM z) 1 = z 3 := rfl
            simp only [h02, h03, Real.norm_eq_abs, sq_abs]
            linarith [hzCT.2]
          nlinarith [norm_nonneg (euc4SndCLM z)]
        unfold cliffRhoSq; rw [h1, h2]; ring
      have hz2 : z ∈ Metric.ball (0 : Euc4) 2 :=
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) (by rw [hrho0]; positivity)).2.2.2.2
      rw [hΦ_scaled z (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz2)]
      rw [hΨ_inner z (by rw [hrho0]; positivity)]
    · intro x hxW
      by_cases hxB : x ∈ C.e.symm '' Metric.ball C.center (2 * C.scale)
      · rcases hxB with ⟨y, hyB, rfl⟩
        have hBy2 : B y ∈ Metric.ball (0 : Euc4) 2 := by
          rw [Metric.mem_ball, dist_eq_norm] at hyB
          rw [mem_ball_zero_iff]; dsimp only [B]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsc0.le)]
          have h3 := mul_lt_mul_of_pos_left hyB (inv_pos.mpr hsc0)
          rwa [mul_comm 2 C.scale, ← mul_assoc, inv_mul_cancel₀ hsc0.ne', one_mul] at h3
        have hx_eq : C.e.symm y = C.scaledEmbed (B y) := by
          change C.e.symm y = C.e.symm (A (B y)); rw [hBA y]
        rw [hx_eq, hΦ_scaled (B y) (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hBy2)]
        by_cases hle : cliffRhoSq (B y) ≤ (cliffR0 + δ') ^ 2
        · rw [hΨ_punc (B y) (hW_in_Up (B y) hle (hx_eq ▸ hxW))]
        · rw [hΨ_outer (B y) (le_of_not_ge hle)]
      · exact hΦ_off x hxB
    · intro sgn α ρ hα hρ0 hρ
      rw [Set.disjoint_left]
      rintro _ ⟨x, hxX, rfl⟩ hxP
      rcases (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).subset_body_union_puncture hxP with hB | hP
      · exact Set.disjoint_left.mp hdisj_body ⟨x, hxX, rfl⟩ hB
      · have hx_eq : x = Φ x := Φ.injective (hfix_punc (Φ x) hP).symm
        exact Set.disjoint_left.mp hX_punc hxX (hx_eq ▸ hP)
  · rw [Set.not_nonempty_iff_eq_empty] at hXE_ne
    refine ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ h => h, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hxX, rfl⟩ hxD
      rw [hLift.body_thickening_eq k] at hxD
      rcases hxD with ⟨z, hzD, rfl⟩
      have : z ∈ X_E := ⟨hzD, hxX⟩
      rw [hXE_ne] at this; exact this
    · intro sgn α ρ hα hρ0 hρ
      rw [Set.disjoint_left]
      rintro _ ⟨x, hxX, rfl⟩ hxP
      rcases (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα hρ0 hρ).subset_body_union_puncture hxP with hB | hP
      · rw [hLift.body_thickening_eq k] at hB
        rcases hB with ⟨z, hzD, rfl⟩
        have : z ∈ X_E := ⟨hzD, hxX⟩
        rw [hXE_ne] at this; exact this
      · exact Set.disjoint_left.mp hX_punc hxX hP

/-! ## Section 2: Outward B-Cap Push-Out Avoiding `D_thick k`, All `swarmLiftParTorus k`, & Closed `Z_fix` -/

lemma v5geom_isClosed_stage3WhitneyObstacle
    {δ_in δ_3 : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r δ_in K ι}
    (S : Stage3CleanDualOutput P δ_3) :
    IsClosed (stage3WhitneyObstacle P S.F') := by
  refine P.isClosed_K_union_bdy.union ?_
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact (S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
    fun l => (isCompact_range (S.F' l).core.continuous).isClosed

lemma v5geom_cliffordTorus_subset_ball2 : DiffTop.CliffordTorus 1 ⊆ Metric.ball (0 : Euc4) 2 := fun z hz => by
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]; linarith [hz.1, hz.2]
  nlinarith [norm_nonneg z]

lemma v5geom_cliffordTorus_rho0 {z : Euc4} (hz : z ∈ DiffTop.CliffordTorus 1) : cliffRhoSq z = 0 := by
  have h1 : ‖euc4FstCLM z‖ = 1 := by
    have hsq : ‖euc4FstCLM z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h00 : (euc4FstCLM z) 0 = z 0 := rfl; have h01 : (euc4FstCLM z) 1 = z 1 := rfl
      simp only [h00, h01, Real.norm_eq_abs, sq_abs]; linarith [hz.1]
    nlinarith [norm_nonneg (euc4FstCLM z)]
  have h2 : ‖euc4SndCLM z‖ = 1 := by
    have hsq : ‖euc4SndCLM z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h02 : (euc4SndCLM z) 0 = z 2 := rfl; have h03 : (euc4SndCLM z) 1 = z 3 := rfl
      simp only [h02, h03, Real.norm_eq_abs, sq_abs]; linarith [hz.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]
  unfold cliffRhoSq; rw [h1, h2]; ring

lemma v5geom_isClosed_clifford_torus
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    IsClosed (Qv.Q.clifford k).torus := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hCT_cl : IsClosed (DiffTop.CliffordTorus 1) := by
    have h1 : IsClosed {z : Euc4 | (z 0) ^ 2 + (z 1) ^ 2 = 1 ^ 2} :=
      isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2)) continuous_const
    have h2 : IsClosed {z : Euc4 | (z 2) ^ 2 + (z 3) ^ 2 = 1 ^ 2} :=
      isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.pow 2)) continuous_const
    exact h1.inter h2
  have hCT_cpt : IsCompact (DiffTop.CliffordTorus 1) :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hCT_cl fun z hz =>
      Metric.ball_subset_closedBall (v5geom_cliffordTorus_subset_ball2 hz)
  rw [Qv.Q.clifford_torus k]
  exact (hCT_cpt.image_of_continuousOn
    ((OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.mono
      fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (v5geom_cliffordTorus_subset_ball2 hz))).isClosed

end SwarmV5Geom

end Poincare4DModern.Core
