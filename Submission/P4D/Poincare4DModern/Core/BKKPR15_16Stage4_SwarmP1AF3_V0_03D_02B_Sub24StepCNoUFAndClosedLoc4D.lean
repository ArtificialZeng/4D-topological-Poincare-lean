import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02A_Stage1ClosedLocalFillRaw4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_F3Sub3V3Close4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05C1_BaseClearStepC4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_04B2_Round1StepDFinWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05A_OuterAnnulusPullIn4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module V0_03D_02B: Unconditional Closed-`.localFill` Stage-1 + Obstruction-17A-Free Step-C Driver
(`BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D`)

Eliminates **Obstruction 17A (`hLoc_sub`)** AND discharges **ALL 5 closed-`.localFill` obligations**
(`hLoc_chart`, `hLoc_pw`, `hLoc_disj_ret`, `hLoc_disj_foreign_stage1`, `hLoc_disj_own_parTor`)
plus `K_par = ∅` `hLoc_disj_baseObs` & `hBase_step` unconditionally:

1. **`V0Stage1ClearV3_ClosedLoc` & `v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond`**:
   Unconditional Stage-1 handoff simultaneously delivering `V0Stage1ClearV3 ε Z_extra S1` AND
   `V0Stage1ClosedLocalFillClear S1` (`V0_03D_02A`).
2. **`v0d_clear_localFill_puncture_noUF` & `V0Sub24StepCOracleNoUF`**:
   Obstruction-17A-free local-fill puncture clearer and Step-C oracle replacing `hLoc_sub`/`hLoc_inj`
   with an explicit regular injective open domain `U_loc` (`hLoc_chart`).
3. **`v0d_stepC_pass1_clear_localFill_noUF`, `v0d_stepC_pass2_clear_stage1_noUF`, `v0d_stepC_clear_all_noUF`**:
   Obstruction-17A-free full two-pass Round-1 Step-C driver outputting literal
   `S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par`.
4. **`V0Sub24ParTorStepEmpty`, `v0d_stepC_oracleNoUF_empty_of_parTorStep`,
   `v0d_stepC_clear_all_empty_of_parTorStep`, `v0d_stepE1_innerHits_empty_of_parTorStep`**:
   Plugs `V0Stage1ClosedLocalFillClear S1` + `Sub24_05C1` (`hLoc_disj_baseObs_empty` & `hBase_step_empty`)
   + `S24C_04B2` + `Sub24_05A` end-to-end to produce literal
   `Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅` from the **SINGLE**
   remaining `.parallelTorus` push-down step `V0Sub24ParTorStepEmpty`!
5. **`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` & `v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull`**:
   Wires `v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond` + `v0_f3_sub3_v3_uncond` directly into
   untouched frozen `Poincare4DModern.Core.hP1A_v3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Unconditional Stage-1 Handoff with Closed-`.localFill` Clearance -/

section Stage1ClosedLocalFillUncond

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Unified V3 Stage-1 clearance augmented with the 5-clause closed-`.localFill` bundle. -/
def V0Stage1ClearV3_ClosedLoc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (Z_extra : Set M)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Prop :=
  V0Stage1ClearV3 ε Z_extra S1 ∧ V0Stage1ClosedLocalFillClear S1

lemma v0Stage1ClearV3_closedLoc_mono_Z
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z₁ Z₂ : Set M} (hsub : Z₁ ⊆ Z₂)
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z₂ S1) :
    V0Stage1ClearV3_ClosedLoc ε Z₁ S1 :=
  ⟨v0Stage1ClearV3_mono_Z hsub hClear.1, hClear.2⟩

private lemma v0d_exists_eps_ext_of_extEq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ_par : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ_par} {hρ : ρ_par ≤ 1 / 32}
    {dom : Set Euc4} {tmap : Euc4 → M}
    (hExtEq : ∀ z ∈ torusThickOpenDom ∩ (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
      (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
      z ∈ dom ∧ tmap z = (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z) :
    ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        ((7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) →
        ‖v‖ < 1 + ε_ext →
        torusThickMap θ.1 φ.1 v ∈ dom ∧
        tmap (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v) := by
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ
  let g : Euc 2 × Euc 2 × Euc 2 → Euc4 := fun p => torusThickMap p.1 p.2.1 p.2.2
  have hg_cont : Continuous g := by
    unfold g torusThickMap
    refine euc2ProdToEuc4CLM.continuous.comp ?_
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul continuous_fst
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul (continuous_fst.comp continuous_snd)
  let K_full : Set (Euc 2 × Euc 2 × Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hKfull_cpt : IsCompact K_full :=
    (isCompact_sphere (0 : Euc 2) 1).prod
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1))
  have hKfull_sub : K_full ⊆ g ⁻¹' T.torusOpenDom := by
    rintro ⟨θ, φ, v⟩ ⟨hθ, hφ, hv⟩
    exact T.htor_dom_full ⟨θ, φ, v, mem_sphere_zero_iff_norm.mp hθ,
      mem_sphere_zero_iff_norm.mp hφ, mem_closedBall_zero_iff.mp hv, rfl⟩
  obtain ⟨r_th, hrth_pos, hrth_sub⟩ :=
    hKfull_cpt.exists_thickening_subset_open (T.htor_open.preimage hg_cont) hKfull_sub
  refine ⟨min (r_th / 2) (1 / 8), lt_min (half_pos hrth_pos) (by norm_num), fun θ φ v hgt hv => ?_⟩
  have hv_lt_2 : ‖v‖ < 2 := by
    have : min (r_th / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    linarith
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_lt_2
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_lt_2
  obtain ⟨h1, h2, _, hdom_thick⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hmem_T : torusThickMap θ.1 φ.1 v ∈ T.torusOpenDom := by
    have hgv : g (θ.1, φ.1, v) = torusThickMap θ.1 φ.1 v := rfl
    rw [← hgv]
    refine Set.mem_preimage.mp ?_
    apply hrth_sub
    by_cases hv1le : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening hrth_pos K_full ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv1le⟩
    · push Not at hv1le
      have hv_pos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀_norm : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨(θ.1, φ.1, v₀),
        ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv₀_norm.le⟩, ?_⟩
      have hdist : dist (θ.1, φ.1, v) (θ.1, φ.1, v₀) = dist v v₀ := by
        simp [Prod.dist_eq, dist_nonneg]
      rw [hdist, dist_eq_norm]
      have hsub : v - v₀ = (1 - ‖v‖⁻¹) • v := by dsimp only [v₀]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by
        have hinv_le : ‖v‖⁻¹ ≤ 1 := (inv_le_one₀ hv_pos).mpr hv1le.le
        linarith)]
      have hmul : (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
      rw [hmul]
      have hle_half : min (r_th / 2) (1 / 8) ≤ r_th / 2 := min_le_left _ _
      linarith
  exact hExtEq (torusThickMap θ.1 φ.1 v) ⟨hdom_thick, hmem_T⟩ (by rwa [h1, h2])

private lemma v0d_exists_band_and_thin_avoids_closed
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_whit : Disjoint (Set.range (Qv.Q.S.whitney k).core) Z)
    (hZ_col : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z) :
    ∃ (a_min ρ_cap : ℝ), a_min < 1 / 2 ∧ 0 < ρ_cap ∧
      ∀ (a ρ : ℝ), a_min ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_cap → ρ ≤ 1 →
        Disjoint
          (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ a) '' (handleToEuc4 '' Set.univ))
          Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hHalf_disj : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Qv.Q.S.whitney k).framing p ∉ Z := by
    intro p hp
    have hnorm1 : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    let u_col : ClosedD2 := ⟨(1 / 2 : ℝ) • (p.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith⟩
    have hu_norm : ‖(u_col : Euc 2)‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc 2)‖ := by
      change ‖(1 / 2 : ℝ) • (p.1 : Euc 2)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    let q : outerCollarAnnulus := ⟨(u_col, p.2), by
      change (1 / 4 : ℝ) ≤ ‖(u_col : Euc 2)‖; rw [hu_norm]; linarith⟩
    have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by
      change ‖(u_col : Euc 2)‖ ≤ 1 / 2; rw [hu_norm]; linarith
    have hprep : preparedInnerHandle q hq_le = p := by
      apply Prod.ext
      · apply Subtype.ext
        change (2 : ℝ) • ((1 / 2 : ℝ) • (p.1 : Euc 2)) = (p.1 : Euc 2)
        rw [smul_smul]; norm_num
      · rfl
    have hcol_mem : (Qv.Q.S.whitney k).framing p ∈ Set.range (Qv.Q.S.outerCollar k).collarMap :=
      ⟨q, by rw [Qv.Q.inner_match k q hq_le, hprep]⟩
    exact Set.disjoint_left.mp hZ_col hcol_mem
  let S_pre : Set StandardHandle := (Qv.Q.S.whitney k).framing ⁻¹' Z
  have hSpre_cpt : IsCompact S_pre := (hZ_cl.preimage (Qv.Q.S.whitney k).framing.continuous).isCompact
  have ha_ex : ∃ a_min : ℝ, 0 < a_min ∧ a_min < 1 / 2 ∧
      ∀ p : StandardHandle, a_min ≤ ‖(p.1 : Euc 2)‖ → (Qv.Q.S.whitney k).framing p ∉ Z := by
    by_cases hne : S_pre.Nonempty
    · have hcont : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
        (continuous_subtype_val.comp continuous_fst).norm
      obtain ⟨pm, hpm, hmax⟩ := hSpre_cpt.exists_isMaxOn hne hcont.continuousOn
      have hpm_lt : ‖(pm.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge => hHalf_disj pm hge hpm
      let a_min : ℝ := max (1 / 4) ((‖(pm.1 : Euc 2)‖ + 1 / 2) / 2)
      refine ⟨a_min, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), fun p hp hZ => ?_⟩
      have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(pm.1 : Euc 2)‖ := hmax hZ
      have hlt : ‖(pm.1 : Euc 2)‖ < a_min := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 4, by norm_num, by norm_num, fun p _ hZ => ?_⟩
      have : p ∈ S_pre := hZ; rw [hne] at this; exact this
  obtain ⟨a_min, _, ha_lt, ha_disj⟩ := ha_ex
  have hρ_ex : ∃ ρ_cap : ℝ, 0 < ρ_cap ∧
      ∀ p : StandardHandle, ‖(p.2 : Euc 2)‖ ≤ ρ_cap → (Qv.Q.S.whitney k).framing p ∉ Z := by
    by_cases hne : S_pre.Nonempty
    · have hcont : Continuous (fun p : StandardHandle => ‖(p.2 : Euc 2)‖) :=
        (continuous_subtype_val.comp continuous_snd).norm
      obtain ⟨pv, hpv, hmin⟩ := hSpre_cpt.exists_isMinOn hne hcont.continuousOn
      have hpv_pos : 0 < ‖(pv.2 : Euc 2)‖ := by
        refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
        have hv0 : (pv.2 : Euc 2) = 0 := norm_eq_zero.mp h0.symm
        have hpv_eq : pv = (pv.1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
          Prod.ext rfl (Subtype.ext hv0)
        have hmem : (Qv.Q.S.whitney k).framing pv ∈ Set.range (Qv.Q.S.whitney k).core := by
          rw [hpv_eq]; exact ⟨pv.1, rfl⟩
        exact Set.disjoint_left.mp hZ_whit hmem hpv
      refine ⟨min 1 (‖(pv.2 : Euc 2)‖ / 2), lt_min one_pos (half_pos hpv_pos), fun p hp hZ => ?_⟩
      have hle : ‖(pv.2 : Euc 2)‖ ≤ ‖(p.2 : Euc 2)‖ := hmin hZ
      have hlt : min 1 (‖(pv.2 : Euc 2)‖ / 2) < ‖(pv.2 : Euc 2)‖ :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, one_pos, fun p _ hZ => ?_⟩
      have : p ∈ S_pre := hZ; rw [hne] at this; exact this
  obtain ⟨ρ_cap, hρ_pos, hρ_disj⟩ := hρ_ex
  refine ⟨a_min, ρ_cap, ha_lt, hρ_pos, fun a ρ ha_ge ha1 hρ0 hρ_le hρ1 => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩ hZ
  change (Qv.Q.S.whitney k).extMap (preparedThinMap ρ a (handleToEuc4 p)) ∈ Z at hZ
  let s : ℝ := thinNormalScale ρ (2 * a) (2 * ‖(p.1 : Euc 2)‖)
  have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
  have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
  let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hprep_eq : preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 q := by
    unfold handleToEuc4 q s; exact preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1
  rw [hprep_eq, (Qv.Q.S.whitney k).extMap_eq q] at hZ
  by_cases hpa : a ≤ ‖(p.1 : Euc 2)‖
  · exact ha_disj q (ha_ge.trans hpa) hZ
  · push Not at hpa
    have hs_eq : s = ρ := thinNormalScale_eq_rho (by linarith : 2 * a < 1) (by linarith)
    have hqn : ‖(q.2 : Euc 2)‖ ≤ ρ_cap := by
      change ‖s • (p.2 : Euc 2)‖ ≤ ρ_cap
      rw [hs_eq, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2)).trans hρ_le
    exact hρ_disj q hqn hZ

/-- **Unconditional Extended Stage-1 Handoff with Closed-`.localFill` Bundle**:
Produces `S1` satisfying `P1AStage4Stage1Clear`, `V0Stage1ExtClear`, `V0Stage1NeckSplit516`,
AND `V0Stage1ClosedLocalFillClear S1` for ANY closed Whitney/collar-clear `Z_extra`! -/
theorem v0d_stage1_exactClear_avoiding_closed_extSplit_closedLoc
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      P1AStage4Stage1Clear ε Z_extra S1 ∧
      V0Stage1ExtClear S1 ∧
      V0Stage1NeckSplit516 Z_extra S1 ∧
      V0Stage1ClosedLocalFillClear S1 := by
  classical
  have hBT (k : Qv.Q.S.κ) := v0d_exists_band_and_thin_avoids_closed Qv k hZ_cl (hZ_whit k) (hZ_col k)
  choose a_min ρ_min_cap ha_lt hρ_pos hAvoid using hBT
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hα_pos : ∀ l, 0 < α_cap l := fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)
  have hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_extra :=
    fun l x _ _ => Set.disjoint_left.mp (hZ_whit l) ⟨x, rfl⟩
  obtain ⟨S1, ha_ge, hρ_le, hkind, hBaseCaps, hClosedLoc⟩ :=
    SwarmV5.v0d_exists_stage1_exactDual_clear_extSplit_closedLoc Qv hLift
      α_cap (fun _ => 1 / 32) hα_pos (fun _ => by norm_num)
      a_min ha_lt ρ_min_cap hρ_pos hZ_cl hZ_clear
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  refine ⟨S1, ⟨?_, ?_, ?_, ?_, ?_, hBaseCaps⟩, ?_, ?_, hClosedLoc⟩
  · intro x
    have hk := hkind x.1 x.2.1
    cases h : S1.kind x.1 x.2.1 with
    | localFill =>
      have hx := x.2.2
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [h] at hk
      obtain ⟨hα0, hαle, hα200, _, hρ8, _, _, _, _⟩ := hk
      obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
      have h_cap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂)
          (hg1 : 1 = (Qv.Q.transverseSurface l₁).body.genus)
          (hg2 : 1 = (Qv.Q.transverseSurface l₂).body.genus),
          (⟨l₁, Sum.inl ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inl ((0 : Fin 1).cast hg2)⟩ ∧
          (⟨l₁, Sum.inr ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inr ((0 : Fin 1).cast hg2)⟩ := by
        rintro l₁ _ rfl hg1 hg2; exact ⟨rfl, rfl⟩
      obtain ⟨hcapA, hcapB⟩ := h_cap_eq hl (Qv.Q.genus_one _).symm (Qv.Q.genus_one l).symm
      dsimp only
      rw [hαe, hρe, hcapA, hcapB]
      have hmin : 0 < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := lt_min (hε _) (hε _)
      have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
        dsimp only [α_cap] at hαle; linarith
      refine ⟨hα0, hα200, hρ8, ?_, ?_⟩
      · rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _)
      · rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)
  · intro k l j
    have hk := hkind l j
    cases h : S1.kind l j with
    | localFill =>
      rw [h] at hk
      exact hk.2.mono_right
        (((subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
          subset_union_right).trans subset_union_left)
    | parallelTorus =>
      rw [h] at hk
      exact hk.2.2.2.2.2.2.1.mono_right
        (subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k)
  · intro k j
    have hk := hkind k j
    have hsub_u : Z_exact ∪ Z_caps ⊆ Z_extra ∪ Z_exact ∪ Z_caps :=
      union_subset (subset_union_right.trans subset_union_left) subset_union_right
    cases h : S1.kind k j with
    | localFill =>
      rw [h] at hk
      exact ⟨hk.1.mono_right hsub_u, hk.2.mono_right hsub_u⟩
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, hFor, _⟩ := hk
      exact ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, hFor⟩
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => rw [h] at hk; exact hk
    | parallelTorus =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hsub, hKn_disj⟩
  · intro k
    have hbase_sub : S1.B.swarmRetainedBase S1.ρ k ⊆
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ) := by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
    have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
    exact (hAvoid k (S1.B.a k) (S1.ρ k).1 (ha_ge k) (S1.B.a_room k).2 (S1.ρ k).2.1
      (hρ_le k) hρ1).mono_left hbase_sub
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      exact v0d_exists_eps_ext_of_extEq hk.2.2.2.2.2.2.2.2
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, _, hKn_disj, hKn_split⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hKn_disj, hKn_split⟩

/-- **UNCONDITIONAL CLOSURE OF V3 + CLOSED-`.localFill` STAGE-1 HANDOFF**! -/
theorem v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z_extra : Set M) (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 := by
  obtain ⟨ownProbe⟩ := s2b_exists_ownBaseProbe Qv hLift
  obtain ⟨S1, hClearU, hExt, hSplitU, hClosedLoc⟩ :=
    v0d_stage1_exactClear_avoiding_closed_extSplit_closedLoc Qv hLift ε hε
      (hZ_cl.union ownProbe.hZ_closed)
      (fun k => Disjoint.union_right (hZ_whit k) (ownProbe.hZ_whitney k))
      (fun k => Disjoint.union_right (hZ_col k) (ownProbe.hZ_collar k))
  have hClear : P1AStage4Stage1Clear ε Z_extra S1 := by
    refine ⟨hClearU.1, hClearU.2.1, hClearU.2.2.1, ?_,
      fun k => (hClearU.2.2.2.2.1 k).mono_right Set.subset_union_left, hClearU.2.2.2.2.2⟩
    intro k j
    have hkj := hClearU.2.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill =>
      rw [hk] at hkj
      exact ⟨hkj.1.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)),
        hkj.2.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hkj
      obtain ⟨Kn, hKn_cpt, hKn_sub, hKn_disj⟩ := hkj
      exact ⟨Kn, hKn_cpt, hKn_sub,
        hKn_disj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
  have hSplit : V0Stage1NeckSplit516 Z_extra S1 :=
    v0Stage1NeckSplit516_mono_Z Set.subset_union_left hSplitU
  have hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe :=
    fun m => (hClearU.2.2.2.2.1 m).mono_right Set.subset_union_right
  exact ⟨S1, ⟨hClear, hExt, hSplit, ownProbe, hOwn⟩, hClosedLoc⟩

end Stage1ClosedLocalFillUncond

/-! ## Section 2: Obstruction-17A-Free `.localFill` Clearer & Step-C Oracle (`NoUF`) -/

section NoUFOracleAndLocalFill

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction-17A-Free `.localFill` Puncture Clearer (`v0d_clear_localFill_puncture_noUF`)**:
Identical to `S24C_04A1.s24c_clear_localFill_puncture`, replacing the obstructed `hB0_sub` on
`(S1.B.base l).UF` with any explicit open regular injective chart `U_loc` (`hLoc_chart`)! -/
theorem v0d_clear_localFill_puncture_noUF
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hloc : ¬ S1.isParTorus l j)
    {U_loc : Set Euc4}
    (hUloc_open : IsOpen U_loc)
    (hB0_sub : euc2ProdToEuc4 ''
      (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_loc)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base l).F (S1.ρ l)) U_loc)
    (hF_bij : ∀ z ∈ U_loc, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) z) ∘ (S1.B.base l).F (S1.ρ l)) z))
    (hF_inj : Set.InjOn ((S1.B.base l).F (S1.ρ l)) U_loc)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hB0_avoid : Disjoint (s24cPunctureClosedBall S1 l j) K_avoid)
    (hB0_shell : s24cPunctureClosedBall S1 l j ⊆ U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 l j))
    (hf_miss_center : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j, 0)) ∉
      f '' parabLens2D) :
    ∃ (ε : ℝ) (f' : Euc 2 → M),
      0 < ε ∧
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D)
        (K_avoid ∪ s24cPunctureClosedBall S1 l j ∪
          (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆ U_shell := by
  have hBall_eq : (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
      (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
      s24cPunctureClosedBall S1 l j := by
    unfold s24cPunctureClosedBall; congr 1; ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hu1 : ‖u‖ ≤ 1 := by
        have htri := norm_add_le (u - (S1.C l).u j) ((S1.C l).u j)
        rw [sub_add_cancel] at htri
        linarith [(S1.C l).size_in (S1.δ l) j]
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hu, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨by rwa [Metric.mem_closedBall, dist_eq_norm], p.2.2⟩, rfl⟩
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cPunctureClosedBall S1 l j := by
    cases hk : S1.kind l j with
    | parallelTorus =>
      exact False.elim (hloc (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill _ fill hteq _ _ _ _ _ =>
      rw [hteq]; exact fill.htor_sub
  obtain ⟨ε, f', hε0, hf'_c, hf'_b, hf'_d, hf'_s, _⟩ :=
    s24c_clear_localFill_ball_one hUloc_open hF_cd hF_bij
      ((S1.C l).size_pos (S1.δ l) j) hB0_sub (hF_inj.mono hB0_sub)
      hK_cl hU_open (hBall_eq.symm ▸ hB0_avoid) (hBall_eq.symm ▸ hB0_shell)
      hf_cont hf_avoid hf_shell (hBall_eq.symm ▸ hf_bdry_miss) hf_miss_center
  rw [hBall_eq] at hf'_d
  refine ⟨ε, f', hε0, hf'_c, hf'_b, ?_, hf'_s⟩
  rw [Set.disjoint_left]; rintro y hy ((hK | hB) | hT)
  · exact Set.disjoint_left.mp hf'_d hy (Or.inl hK)
  · exact Set.disjoint_left.mp hf'_d hy (Or.inr hB)
  · exact Set.disjoint_left.mp hf'_d hy (Or.inr (hTor_sub hT))

/-- **Obstruction-17A-Free Round-1 Step-C Oracle (`V0Sub24StepCOracleNoUFGen`)**:
Exact drop-in replacement for `S24CRound1StepCOracleGen`, replacing obstructed `hLoc_sub`/`hLoc_inj`
with `hLoc_chart` (supplied unconditionally by `V0Stage1ClosedLocalFillClear` AND `R2BKeptBaseProbe`)! -/
structure V0Sub24StepCOracleNoUFGen
    {η : ControlRadius} (η_r1W η_sph : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOneGen η_sph Qv hLift S1 m ∅)
    (K_par : Set M) : Prop where
  hKpar_cl : IsClosed K_par
  hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv
  hLoc_chart : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    ∃ U_loc : Set Euc4,
      IsOpen U_loc ∧
      euc2ProdToEuc4 ''
        (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_loc ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base l).F (S1.ρ l)) U_loc ∧
      (∀ z ∈ U_loc, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((S1.B.base l).F (S1.ρ l) z) ∘ (S1.B.base l).F (S1.ρ l)) z)) ∧
      Set.InjOn ((S1.B.base l).F (S1.ρ l)) U_loc
  hLoc_pw : ∀ l₁ (j₁ : Fin (S1.C l₁).g) l₂ (j₂ : Fin (S1.C l₂).g),
    ¬ S1.isParTorus l₁ j₁ → ¬ S1.isParTorus l₂ j₂ →
    (⟨l₁, j₁⟩ : Σ l : Qv.Q.S.κ, Fin (S1.C l).g) ≠ ⟨l₂, j₂⟩ →
    Disjoint (s24cPunctureClosedBall S1 l₁ j₁) (s24cPunctureClosedBall S1 l₂ j₂)
  hLoc_disj_baseObs : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (s24cPunctureClosedBall S1 l j) (s24cBaseObs Qv K_par)
  hLoc_disj_foreign_stage1 : ∀ l (j : Fin (S1.C l).g) (m : Qv.Q.S.κ),
    ¬ S1.isParTorus l j → m ≠ l →
    Disjoint (s24cPunctureClosedBall S1 l j) (S1.T m).stage.toThickened.thickening
  hLoc_disj_own_parTor : ∀ l (j j' : Fin (S1.C l).g),
    ¬ S1.isParTorus l j → S1.isParTorus l j' →
    Disjoint (s24cPunctureClosedBall S1 l j) ((S1.t l).torusMap j' '' modelPuncturedTorus4D)
  hBase_step : ∀ (l : Qv.Q.S.κ) (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    ∀ {K_cur : Set M}, IsClosed K_cur →
      s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆ K_cur →
      K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) →
      Disjoint K_cur (Set.range (sph l).sphere.core) →
      K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆ s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) K_cur →
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D) (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l) ∧
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * η_r1W (r p₀))
  hParTor_step : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g), S1.isParTorus l j →
    ∀ (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * η_r1W (r p₀)} →
    ∀ {K_ext : Set M}, IsClosed K_ext →
      s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆ K_ext →
      K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) →
      Disjoint K_ext (Set.range (sph l).sphere.core) →
      K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
        s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
          ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D →
      K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv K_par →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) →
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * η_r1W (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D)
            (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
          (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * η_r1W (r p₀))

/-- Canonical-radius specialization of `V0Sub24StepCOracleNoUFGen`. -/
abbrev V0Sub24StepCOracleNoUF
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (K_par : Set M) : Prop :=
  V0Sub24StepCOracleNoUFGen (extra05_r1SlabClearRadius η_fill)
    (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
    Qv hLift S1 sph K_par

end NoUFOracleAndLocalFill

/-! ## Section 3: Obstruction-17A-Free Two-Pass Step-C Driver (`S24CStepCClearedFills`) -/

section NoUFTwoPassDriver

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma v0d_localFillBall_in_3_10
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {p₀ y₁ : M} {l : Qv.Q.S.κ} {j : Fin (S1.C l).g}
    (hy₁ : y₁ ∈ s24cPunctureClosedBall S1 l j)
    (hy₁_sh : dist (r p₀) (r y₁) < (26 / 100 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    s24cPunctureClosedBall S1 l j ⊆
      {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  intro y hy
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hη₁ := s24c_r1SlabClear_le_of_shell hy₁_sh
  have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
    have h := (s24c_punctureClosedBall_small Qv hLift S1 l j y₁ hy₁ y hy).trans_le
      (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
    rwa [s24c_r1PreSlab2_eq_div] at h
  have htri := dist_triangle (r p₀) (r y₁) (r y)
  change dist (r p₀) (r y) < (3 / 10 : ℝ) * R
  linarith

/-- Obstruction-17A-free Pass 1: clears ALL closed `.localFill` puncture balls inside `< (3/10) * R`. -/
theorem v0d_stepC_pass1_clear_localFill_noUF
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅}
    {K_par : Set M}
    (hOr : V0Sub24StepCOracleNoUF η_fill Qv hLift S1 sph K_par)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f_raw : Euc 2 → M}
    (hf_cont : ContinuousOn f_raw parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_raw '' parabLens2D) (s24cBaseObs Qv K_par))
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f_raw p)) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D) (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).toFinset
  let LocIdx := Σ l : Qv.Q.S.κ, Fin (S1.C l).g
  let S_loc : Finset LocIdx :=
    (L_fin.sigma fun l => (Finset.univ : Finset (Fin (S1.C l).g))).filter
      fun x => ¬ S1.isParTorus x.1 x.2
  have hSloc_notPar : ∀ x ∈ S_loc, ¬ S1.isParTorus x.1 x.2 := fun x hx =>
    (Finset.mem_filter.mp hx).2
  let ctr : LocIdx → M := fun x =>
    (S1.B.base x.1).F (S1.ρ x.1) (euc2ProdToEuc4 ((S1.C x.1).u x.2, 0))
  have hctr_in_ball : ∀ x : LocIdx, ctr x ∈ s24cPunctureClosedBall S1 x.1 x.2 := fun x =>
    ⟨euc2ProdToEuc4 ((S1.C x.1).u x.2, 0),
     ⟨(⟨(S1.C x.1).u x.2, mem_closedBall_zero_iff.mpr
         (by linarith [(S1.C x.1).size_pos (S1.δ x.1) x.2, (S1.C x.1).size_in (S1.δ x.1) x.2])⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩),
      by simpa using ((S1.C x.1).size_pos (S1.δ x.1) x.2).le, rfl⟩, rfl⟩
  have hBall_in_union : ∀ x ∈ S_loc, s24cPunctureClosedBall S1 x.1 x.2 ⊆ s24cLocalFillUnion S1 := by
    intro x hx y hy
    refine Set.mem_iUnion.mpr ⟨x.1, Set.mem_iUnion.mpr ⟨x.2, ?_⟩⟩
    cases hk : S1.kind x.1 x.2 with
    | localFill => exact hy
    | parallelTorus =>
      exact False.elim (hSloc_notPar x hx (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  let P_pts : Set M := (S_loc.image ctr : Set M)
  have hBase_sub_big : s24cBaseObs Qv K_par ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) :=
    fun y hy => Or.inl (Or.inl (hy.imp_right fun hp => hOr.hKpar_sub hp))
  have hΦ_disj_P : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) P_pts := by
    refine hΦ_disj.mono_right ?_
    rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hxS, rfl⟩
    exact Or.inr (hBall_in_union x hxS (hctr_in_ball x))
  obtain ⟨f₀, hf₀_c, hf₀_b, hf₀_d, hf₀_s⟩ :=
    s24c_resmooth_miss_finite_pts P.continuous_r
      (by norm_num : (0 : ℝ) < 26 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by norm_num : 2 * (26 / 100 : ℝ) + (26 / 100) * (1 / 12) ≤ 1)
      (s24c_r1SlabClear_lipschitz η_fill)
      (s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl) (Finset.finite_toSet _)
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (hΦ_disj.mono_right hBase_sub_big) hΦ_disj_P
      (fun y hy => (hΦ_shell y hy).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
      hf_cont hf_bdry hf_disj
      (fun p hp => (hf_shell p hp).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
  have hBall_cl : ∀ x : LocIdx, IsClosed (s24cPunctureClosedBall S1 x.1 x.2) := fun x => by
    have hK_cpt : IsCompact (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C x.1).u x.2‖ ≤ (S1.δ x.1).1 x.2}) := by
      have : CompactSpace StandardHandle :=
        @instCompactSpaceProd _ _ _ _
          (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
          (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1))
      exact (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        continuous_const).isCompact.image
        (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
    exact (hK_cpt.image (s24c_baseF_continuous S1 x.1)).isClosed
  let U₃ : Set M := {y : M | dist (r p₀) (r y) < (3 / 10 : ℝ) * R}
  have hU₃_open : IsOpen U₃ := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hInd : ∀ done : Finset LocIdx, done ⊆ S_loc →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv K_par ∪ ⋃ x ∈ done, s24cPunctureClosedBall S1 x.1 x.2) ∧
        (∀ x ∈ S_loc \ done, ctr x ∉ f '' parabLens2D) ∧
        (∀ x ∈ S_loc \ done, ∀ y ∈ f '' parabLens2D ∩ s24cPunctureClosedBall S1 x.1 x.2,
          dist (r p₀) (r y) < (26 / 100 : ℝ) * R) ∧
        f '' parabLens2D ⊆ U₃ := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₀, hf₀_c, hf₀_b, ?_, fun x hx hmem => ?_, fun x _ y hy => ?_, ?_⟩
      · simpa using hf₀_d.mono_right Set.subset_union_left
      · exact Set.disjoint_left.mp hf₀_d hmem
          (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr (Finset.mem_sdiff.mp hx).1)))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf₀_s p hp
      · rintro _ ⟨p, hp, rfl⟩; exact (hf₀_s p hp).trans (by dsimp only [R]; linarith)
    | @insert a s ha_not ih =>
      intro hsub
      have haS : a ∈ S_loc := hsub (Finset.mem_insert_self a s)
      have hsS : s ⊆ S_loc := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_ctr, hf_far, hf_u⟩ := ih hsS
      by_cases hAlready : Disjoint (f '' parabLens2D) (s24cPunctureClosedBall S1 a.1 a.2)
      · refine ⟨f, hf_c, hf_b, ?_, fun x hx => hf_ctr x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩),
          fun x hx => hf_far x (by
            have := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_u⟩
        rw [Set.disjoint_left]; rintro y hy (hb | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl hb)
        · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Set.disjoint_left.mp hAlready hy hyx
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_a⟩ := Set.not_disjoint_iff.mp hAlready
        have ha_sd : a ∈ S_loc \ s := Finset.mem_sdiff.mpr ⟨haS, ha_not⟩
        have hBa_sub_U : s24cPunctureClosedBall S1 a.1 a.2 ⊆ U₃ :=
          v0d_localFillBall_in_3_10 Qv hLift S1 hy₁_a (hf_far a ha_sd y₁ ⟨hy₁_f, hy₁_a⟩)
        let K_rem_ctr : Set M := ((S_loc \ insert a s).image ctr : Set M)
        let K_rem_far : Set M :=
          (⋃ x ∈ S_loc \ insert a s, s24cPunctureClosedBall S1 x.1 x.2) ∩
            {y : M | (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_av : Set M :=
          (s24cBaseObs Qv K_par ∪ ⋃ x ∈ s, s24cPunctureClosedBall S1 x.1 x.2) ∪
            (K_rem_ctr ∪ K_rem_far)
        have hKav_cl : IsClosed K_av :=
          ((s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl).union
            (s.finite_toSet.isClosed_biUnion fun x _ => hBall_cl x)).union
          ((Finset.finite_toSet _).isClosed.union
            (((S_loc \ insert a s).finite_toSet.isClosed_biUnion fun x _ => hBall_cl x).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r))))
        have hBa_av : Disjoint (s24cPunctureClosedBall S1 a.1 a.2) K_av := by
          rw [Set.disjoint_left]; rintro y hya ((hb | hs') | (hc' | hfar'))
          · exact Set.disjoint_left.mp (hOr.hLoc_disj_baseObs a.1 a.2 (hSloc_notPar a haS)) hya hb
          · rcases Set.mem_iUnion₂.mp hs' with ⟨x, hxs, hyx⟩
            have hne : a ≠ x := fun h => ha_not (h ▸ hxs)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x (hsS hxs)) hne) hya hyx
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x hxsd.1) hne)
              hya (hctr_in_ball x)
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hne : a ≠ x := fun h => hxsd.2 (h ▸ Finset.mem_insert_self a s)
            exact Set.disjoint_left.mp
              (hOr.hLoc_pw a.1 a.2 x.1 x.2 (hSloc_notPar a haS) (hSloc_notPar x hxsd.1) hne) hya hyx
        have hf_av : Disjoint (f '' parabLens2D) K_av := by
          rw [Set.disjoint_left]; rintro y hy (hd' | (hc' | hfar'))
          · exact Set.disjoint_left.mp hf_d hy hd'
          · rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨x, hx, rfl⟩
            have hxsd := Finset.mem_sdiff.mp hx
            exact hf_ctr x (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) hy
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨x, hx, hyx⟩
            have hxsd := Finset.mem_sdiff.mp hx
            have hlt := hf_far x
              (Finset.mem_sdiff.mpr ⟨hxsd.1, fun h => hxsd.2 (Finset.mem_insert_of_mem h)⟩) y ⟨hy, hyx⟩
            have hge : (26 / 100 : ℝ) * R ≤ dist (r p₀) (r y) := hfar'.2
            linarith
        have hf_bdry_a : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 a.1 a.2) := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hya
          rw [hf_b p hp] at hya
          exact Set.disjoint_left.mp hΦ_disj
            ⟨_, Metric.self_subset_thickening hρc0 _ ⟨rfl, rfl, hp.1, hp.2⟩, rfl⟩
            (Or.inr (hBall_in_union a haS hya))
        obtain ⟨U_loc, hUloc_open, hB0_sub, hF_cd, hF_bij, hF_inj⟩ :=
          hOr.hLoc_chart a.1 a.2 (hSloc_notPar a haS)
        obtain ⟨_, f', _, hf'_c, hf'_b, hf'_d, hf'_u⟩ :=
          v0d_clear_localFill_puncture_noUF S1 a.1 a.2 (hSloc_notPar a haS)
            hUloc_open hB0_sub hF_cd hF_bij hF_inj
            hKav_cl hU₃_open hBa_av hBa_sub_U
            hf_c hf_av hf_u hf_bdry_a (hf_ctr a ha_sd)
        refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hf_b p hp), ?_, ?_, ?_, hf'_u⟩
        · rw [Set.disjoint_left]; rintro y hy (hb | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl hb))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨x, hx, hyx⟩
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hyx))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩)))))
        · intro x hx hmem
          exact Set.disjoint_left.mp hf'_d hmem
            (Or.inl (Or.inl (Or.inr (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem ctr hx))))))
        · intro x hx y ⟨hyf, hyx⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x, hx, hyx⟩, hge⟩))))
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, _, _, hf₁_u⟩ := hInd S_loc (Finset.Subset.refl _)
  refine ⟨f₁, hf₁_c, hf₁_b, ?_, fun p hp => hf₁_u ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]; rintro y hy (hb | hloc)
  · exact Set.disjoint_left.mp hf₁_d hy (Or.inl hb)
  · rcases Set.mem_iUnion.mp hloc with ⟨l, hl⟩
    rcases Set.mem_iUnion.mp hl with ⟨j, hj⟩
    cases hk : S1.kind l j with
    | parallelTorus => simp [hk] at hj
    | localFill =>
      simp only [hk] at hj
      have hl_mem : l ∈ L_fin :=
        (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (3 / 10)).mem_toFinset.mpr
          ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨j, by simp only [hk]; exact hj⟩),
            le_of_lt (show dist (r p₀) (r y) < (3 / 10 : ℝ) * R from hf₁_u hy)⟩
      have hnp : ¬ S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hxS : (⟨l, j⟩ : LocIdx) ∈ S_loc :=
        Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hl_mem, Finset.mem_univ j⟩, hnp⟩
      exact Set.disjoint_left.mp hf₁_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨l, j⟩, hxS, hj⟩))

/-- Obstruction-17A-free Pass 2: clears ALL Stage-1 thickenings inside `< (2/5) * R`. -/
theorem v0d_stepC_pass2_clear_stage1_noUF
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅}
    {K_par : Set M}
    (hOr : V0Sub24StepCOracleNoUF η_fill Qv hLift S1 sph K_par)
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₁ : Euc 2 → M}
    (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_bdry : ∀ p ∈ parabLensBdry2D, f₁ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D) (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1))
    (hf₁_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₁ p)) < (3 / 10 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₂ '' parabLens2D) (s24cStage1Obs Qv hLift S1 K_par) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₂ p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).toFinset
  have hK0_cl : IsClosed (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull hOr.hKpar_cl).union (s24cLocalFillUnion_isClosed S1)
  have hK0_sub_big : s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ⊆
      s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
    rintro y (hb | hl)
    · exact Or.inl (Or.inl (hb.imp_right fun hp => hOr.hKpar_sub hp))
    · exact Or.inr hl
  have hSph_disj_K0 : ∀ l : Qv.Q.S.κ,
      Disjoint (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1) (Set.range (sph l).sphere.core) := fun l => by
    rw [Set.disjoint_right]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp (hOr.hKpar_sub hP) with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph l).clear_parTorusShell m) hy hm
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk : S1.kind m j with
      | parallelTorus => simp [hk] at hj
      | localFill =>
        simp only [hk] at hj
        exact Set.disjoint_left.mp ((sph l).clear_allLocalFill m j
          (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk])) hy hj
  have hSph_disj_T : ∀ l m : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.T m).stage.toThickened.thickening (Set.range (sph l).sphere.core) := fun l m hne => by
    rw [S1.stage1_thickening_eq m, Set.disjoint_right]; rintro y hy (hret | htor)
    · exact Set.disjoint_left.mp ((sph l).clear_foreignRetBase m hne.symm) hy hret
    · rcases Set.mem_iUnion.mp htor with ⟨j, hj⟩
      exact Set.disjoint_left.mp ((sph l).clear_stage1Tor m j) hy hj
  have hT_cl : ∀ m : Qv.Q.S.κ, IsClosed (S1.T m).stage.toThickened.thickening := fun m =>
    (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  have hTor_cl : ∀ l (j : Fin (S1.C l).g), IsClosed ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    fun l j => (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hInd : ∀ done : Finset Qv.Q.S.κ, done ⊆ L_fin →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ∪
            ⋃ m ∈ done, (S1.T m).stage.toThickened.thickening) ∧
        (∀ m ∈ L_fin \ done, ∀ y ∈ f '' parabLens2D ∩ (S1.T m).stage.toThickened.thickening,
          dist (r p₀) (r y) < (7 / 20 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * R) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₁, hf₁_cont, hf₁_bdry, by simpa using hf₁_disj, fun m _ y hy => ?_, fun p hp => ?_⟩
      · rcases hy.1 with ⟨p, hp, rfl⟩
        exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
      · exact (hf₁_shell p hp).trans (by dsimp only [R]; linarith)
    | @insert l s hl_not ih =>
      intro hsub
      have hlL : l ∈ L_fin := hsub (Finset.mem_insert_self l s)
      have hsL : s ⊆ L_fin := fun m hm => hsub (Finset.mem_insert_of_mem hm)
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih hsL
      by_cases hAlready : Disjoint (f '' parabLens2D) (S1.T l).stage.toThickened.thickening
      · refine ⟨f, hf_c, hf_b, ?_, fun m hm => hf_far m (by
            have := Finset.mem_sdiff.mp hm
            exact Finset.mem_sdiff.mpr ⟨this.1, fun h => this.2 (Finset.mem_insert_of_mem h)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy (h0 | hu)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl h0)
        · rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Set.disjoint_left.mp hAlready hy hym
          · exact Set.disjoint_left.mp hf_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_T⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := s24c_stage1_localFill_and_sphere_in_shell Qv hLift S1 sph l
          ⟨y₁, Or.inl hy₁_T, hf_far l (Finset.mem_sdiff.mpr ⟨hlL, hl_not⟩) y₁ ⟨hy₁_f, hy₁_T⟩⟩
        let K_far : Set M :=
          (⋃ m ∈ L_fin \ insert l s, (S1.T m).stage.toThickened.thickening) ∩
            {y : M | (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_cur : Set M :=
          (s24cBaseObs Qv K_par ∪ s24cLocalFillUnion S1 ∪
            ⋃ m ∈ s, (S1.T m).stage.toThickened.thickening) ∪ K_far
        have hKcur_cl : IsClosed K_cur :=
          (hK0_cl.union (s.finite_toSet.isClosed_biUnion fun m _ => hT_cl m)).union
            (((L_fin \ insert l s).finite_toSet.isClosed_biUnion fun m _ => hT_cl m).inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hKcur_sub_big : K_cur ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
          rintro y ((h0 | hs') | hfar')
          · exact hK0_sub_big h0
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, _, hm⟩
            exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        have hKcur_sph : Disjoint K_cur (Set.range (sph l).sphere.core) := by
          refine Disjoint.union_left (Disjoint.union_left (hSph_disj_K0 l) ?_) ?_
          · exact disjoint_iUnion₂_left.mpr fun m hm => hSph_disj_T l m (fun h => hl_not (h ▸ hm))
          · exact (disjoint_iUnion₂_left.mpr fun m hm =>
              hSph_disj_T l m (fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s))).mono_left
              Set.inter_subset_left
        have hKcur_ret : K_cur ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
            s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l := by
          have hRet_T : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
          rintro y ⟨((hb | hloc) | hs') | hfar', hyR⟩
          · exact Or.inl hb
          · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
            by_cases hml : m = l
            · subst hml; exact Or.inr hm
            · rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
              cases hk : S1.kind m j with
              | parallelTorus => simp [hk] at hj
              | localFill =>
                simp only [hk] at hj
                have hnp : ¬ S1.isParTorus m j := by
                  simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                exact False.elim (Set.disjoint_left.mp
                  (hOr.hLoc_disj_foreign_stage1 m j l hnp (Ne.symm hml)) hj (hRet_T hyR))
          · rcases Set.mem_iUnion₂.mp hs' with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => hl_not (h ▸ hm)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hRet_T hyR))
          · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, hm, hym⟩
            have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hRet_T hyR))
        have hf_kcur : Disjoint (f '' parabLens2D) K_cur := by
          refine Disjoint.union_right hf_d ?_
          rw [Set.disjoint_left]; rintro y hy ⟨hmu, hge⟩
          rcases Set.mem_iUnion₂.mp hmu with ⟨m, hm, hym⟩
          have hmsd := Finset.mem_sdiff.mp hm
          have hlt := hf_far m (Finset.mem_sdiff.mpr ⟨hmsd.1, fun h => hmsd.2 (Finset.mem_insert_of_mem h)⟩)
            y ⟨hy, hym⟩
          change (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y) at hge
          linarith
        obtain ⟨fb, hfb_c, hfb_b, hfb_d, hfb_s⟩ :=
          hOr.hBase_step l p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
            hSh.1 hSh.2.2 hKcur_cl (Set.subset_union_left.trans Set.subset_union_left)
            hKcur_sub_big hKcur_sph hKcur_ret hf_c hf_b hf_kcur hf_s
        have hTor_ind : ∀ n : ℕ, n ≤ (S1.C l).g →
            ∃ ft : Euc 2 → M,
              ContinuousOn ft parabLens2D ∧
              (∀ p ∈ parabLensBdry2D, ft p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
              Disjoint (ft '' parabLens2D)
                (K_cur ∪ S1.B.swarmRetainedBase S1.ρ l ∪
                  ⋃ (j : Fin (S1.C l).g) (_ : j.1 < n), (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
              (∀ p ∈ parabLens2D, dist (r p₀) (r (ft p)) < (2 / 5 : ℝ) * R) := by
          intro n
          induction n with
          | zero =>
            intro _; exact ⟨fb, hfb_c, hfb_b, by simpa using hfb_d, hfb_s⟩
          | succ n ihn =>
            intro hn
            obtain ⟨ft, hft_c, hft_b, hft_d, hft_s⟩ := ihn (Nat.le_of_succ_le hn)
            let j : Fin (S1.C l).g := ⟨n, hn⟩
            let K_ext_j : Set M := K_cur ∪
              ⋃ (j' : Fin (S1.C l).g) (_ : j'.1 < n), (S1.t l).torusMap j' '' modelPuncturedTorus4D
            by_cases hpar : S1.isParTorus l j
            · have hKej_cl : IsClosed K_ext_j :=
                hKcur_cl.union
                  (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ => hTor_cl l j')
              have hKej_sub_big : K_ext_j ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := by
                rintro y (hk | ht)
                · exact hKcur_sub_big hk
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', _, hj'⟩
                  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by
                    rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j', hj'⟩)⟩))
              have hKej_sph : Disjoint K_ext_j (Set.range (sph l).sphere.core) :=
                Disjoint.union_left hKcur_sph
                  (disjoint_iUnion₂_left.mpr fun j' _ => ((sph l).clear_stage1Tor l j').symm)
              have hKej_ret : K_ext_j ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
                  s24cBaseObs Qv K_par ∪ s24cLocalFillAt S1 l ∪
                    ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j},
                      (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D := by
                rintro y ⟨hk | ht, hyR⟩
                · exact Or.inl (hKcur_ret ⟨hk, hyR⟩)
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hj'⟩
                  exact Or.inr (Set.mem_iUnion.mpr
                    ⟨⟨j', fun h => by subst h; exact Nat.lt_irrefl _ hj'lt⟩, hj'⟩)
              have hTor_T : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
                  (S1.T l).stage.toThickened.thickening := by
                rw [S1.stage1_thickening_eq l]
                exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)
              have hKej_tor : K_ext_j ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆
                  s24cBaseObs Qv K_par := by
                rintro y ⟨(((hb | hloc) | hs') | hfar') | ht, hyJ⟩
                · exact hb
                · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
                  rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
                  cases hk : S1.kind m j' with
                  | parallelTorus => simp [hk] at hj'
                  | localFill =>
                    simp only [hk] at hj'
                    have hnp : ¬ S1.isParTorus m j' := by
                      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
                    by_cases hml : m = l
                    · subst hml
                      exact False.elim (Set.disjoint_left.mp
                        (hOr.hLoc_disj_own_parTor m j' j hnp hpar) hj' hyJ)
                    · exact False.elim (Set.disjoint_left.mp
                        (hOr.hLoc_disj_foreign_stage1 m j' l hnp (Ne.symm hml)) hj' (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp hs' with ⟨m, hm, hym⟩
                  have hne : m ≠ l := fun h => hl_not (h ▸ hm)
                  exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp hfar'.1 with ⟨m, hm, hym⟩
                  have hne : m ≠ l := fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ Finset.mem_insert_self l s)
                  exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hne) hym (hTor_T hyJ))
                · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                  have hne : j' ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hj'lt
                  exact False.elim (Set.disjoint_left.mp ((S1.t l).htor_pw hne) hyj' hyJ)
              have hft_d' : Disjoint (ft '' parabLens2D) (K_ext_j ∪ S1.B.swarmRetainedBase S1.ρ l) := by
                refine hft_d.mono_right ?_
                rintro y ((hk | ht) | hr)
                · exact Or.inl (Or.inl hk)
                · exact Or.inr ht
                · exact Or.inl (Or.inr hr)
              obtain ⟨ft', hft'_c, hft'_b, hft'_d, hft'_s⟩ :=
                hOr.hParTor_step l j hpar p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
                  hSh.1 hSh.2.2 hKej_cl
                  ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
                  hKej_sub_big hKej_sph hKej_ret hKej_tor hft_c hft_b hft_d' hft_s
              refine ⟨ft', hft'_c, hft'_b, ?_, hft'_s⟩
              rw [Set.disjoint_left]; rintro y hy ((hk | hr) | ht)
              · exact Set.disjoint_left.mp hft'_d hy (Or.inl (Or.inl (Or.inl hk)))
              · exact Set.disjoint_left.mp hft'_d hy (Or.inl (Or.inr hr))
              · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj'lt with hlt | heq
                · exact Set.disjoint_left.mp hft'_d hy
                    (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hlt, hyj'⟩))))
                · have hjeq : j' = j := Fin.ext heq; subst hjeq
                  exact Set.disjoint_left.mp hft'_d hy (Or.inr hyj')
            · have hsub_loc : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cLocalFillUnion S1 := by
                cases hk : S1.kind l j with
                | parallelTorus =>
                  exact False.elim (hpar (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
                | localFill _ fill hteq _ _ _ _ _ =>
                  intro y hy; rw [hteq] at hy
                  refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
                  simp only [hk]; exact fill.htor_sub hy
              refine ⟨ft, hft_c, hft_b, ?_, hft_s⟩
              rw [Set.disjoint_left]; rintro y hy (h0 | ht)
              · exact Set.disjoint_left.mp hft_d hy (Or.inl h0)
              · rcases Set.mem_iUnion₂.mp ht with ⟨j', hj'lt, hyj'⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj'lt with hlt | heq
                · exact Set.disjoint_left.mp hft_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨j', hlt, hyj'⟩))
                · have hjeq : j' = j := Fin.ext heq; subst hjeq
                  exact Set.disjoint_left.mp hft_d hy
                    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hsub_loc hyj'))))))
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := hTor_ind (S1.C l).g le_rfl
        refine ⟨f', hf'_c, hf'_b, ?_, ?_, hf'_s⟩
        · rw [Set.disjoint_left]; rintro y hy (h0 | hu)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl h0))))
          · rcases Set.mem_iUnion₂.mp hu with ⟨m, hm, hym⟩
            rcases Finset.mem_insert.mp hm with rfl | hms
            · rw [S1.stage1_thickening_eq m] at hym
              rcases hym with hr | ht
              · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inr hr))
              · rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
                exact Set.disjoint_left.mp hf'_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨j, j.2, hj⟩))
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hms, hym⟩)))))
        · intro m hm y ⟨hyf, hym⟩
          by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hyf
            (Or.inl (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨m, hm, hym⟩, hge⟩)))
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, _, hf₂_s⟩ := hInd L_fin (Finset.Subset.refl _)
  refine ⟨f₂, hf₂_c, hf₂_b, ?_, hf₂_s⟩
  rw [Set.disjoint_left]; rintro y hy ((hb | hT) | hloc)
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inl hb))
  · rcases Set.mem_iUnion.mp hT with ⟨l, hl⟩
    have hlL : l ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).mem_toFinset.mpr
      ⟨y, Or.inl hl, (by rcases hy with ⟨p, hp, rfl⟩; exact (hf₂_s p hp).le)⟩
    exact Set.disjoint_left.mp hf₂_d hy (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlL, hl⟩))
  · exact Set.disjoint_left.mp hf₂_d hy (Or.inl (Or.inr hloc))

/-- **Obstruction-17A-Free Global Round-1 Step-C Driver (`v0d_stepC_clear_all_noUF`)**:
Outputs literal `S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par`! -/
theorem v0d_stepC_clear_all_noUF
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅}
    {K_par : Set M}
    (hOr : V0Sub24StepCOracleNoUF η_fill Qv hLift S1 sph K_par) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D) (s24cStage1Obs Qv hLift S1 K_par) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    have hρc1 : B.ρ_c i < 1 / 4 := (B.hρc_lt_hi i).trans (B.hρhi_lt i)
    have hR : 0 < extra05_r1SlabClearRadius η_fill
        (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) :=
      (extra05_r1SlabClearRadius η_fill).pos _
    obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ :=
      v0d_stepC_pass1_clear_localFill_noUF Qv hLift hFull S1 hOr
        (B.hρc0 i) hρc1 ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
        (fun z hz => B.hΦ_bij i z (hth_sub hz))
        ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
        (fun y hy => B.hCol_shell i y (Set.image_mono hth_sub hy))
        (B.hf_raw_cont i) (B.hf_raw_bdry i)
        ((B.hf_raw_disj_bodyNeckSlab i).mono_right
          (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift hOr.hKpar_sub))
        (B.hf_raw_shell i)
    obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
      v0d_stepC_pass2_clear_stage1_noUF Qv hLift hFull S1 hOr
        (B.hρc0 i) hρc1 ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
        (fun z hz => B.hΦ_bij i z (hth_sub hz))
        ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
        (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by linarith))
        hf₁_c hf₁_b hf₁_d hf₁_s
    exact ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩
  choose f_core hf_c hf_b hf_d hf_s using hEach
  exact ⟨{ f_core := f_core, hf_cont := hf_c, hf_bdry := hf_b, hf_disj := hf_d, hf_shell := hf_s }⟩

end NoUFTwoPassDriver

/-! ## Section 4: `K_par = ∅` Full Step-C + Step-D + Step-E.1 Reduction to Single `.parallelTorus` Step -/

section EmptyKParSingleStepReduction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- The SINGLE remaining `K_par = ∅` Round-1 Step-C step: clearing one `.parallelTorus` Stage-1
torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` inside `< (2/5) * R_W`. -/
def V0Sub24ParTorStepEmpty
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅) : Prop :=
  ∀ (l : Qv.Q.S.κ) (j : Fin (S1.C l).g), S1.isParTorus l j →
    ∀ (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M},
    0 < ρ_c → ρ_c < 1 / 4 →
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) →
    (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) →
    Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)) →
    (∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) →
    (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} →
    Set.range (sph l).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} →
    ∀ {K_ext : Set M}, IsClosed K_ext →
      s24cBaseObs Qv ∅ ∪ s24cLocalFillUnion S1 ⊆ K_ext →
      K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) →
      Disjoint K_ext (Set.range (sph l).sphere.core) →
      K_ext ∩ S1.B.swarmRetainedBase S1.ρ l ⊆
        s24cBaseObs Qv ∅ ∪ s24cLocalFillAt S1 l ∪
          ⋃ j' : {j' : Fin (S1.C l).g // j' ≠ j}, (S1.t l).torusMap j'.1 '' modelPuncturedTorus4D →
      K_ext ∩ ((S1.t l).torusMap j '' modelPuncturedTorus4D) ⊆ s24cBaseObs Qv ∅ →
      ∀ {f : Euc 2 → M}, ContinuousOn f parabLens2D →
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) →
        Disjoint (f '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l) →
        (∀ p ∈ parabLens2D,
          dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) →
        ∃ f' : Euc 2 → M,
          ContinuousOn f' parabLens2D ∧
          (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
          Disjoint (f' '' parabLens2D)
            (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪ (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
          (∀ p ∈ parabLens2D,
            dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))

/-- **Assembles ALL 8/9 clauses of `V0Sub24StepCOracleNoUF ... ∅` unconditionally** from
`V0Stage1ClearV3_ClosedLoc` + `Sub24_05C1` (`hLoc_disj_baseObs_empty` + `hBase_step_empty`),
leaving ONLY `V0Sub24ParTorStepEmpty`! -/
theorem v0d_stepC_oracleNoUF_empty_of_parTorStep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hParTor : V0Sub24ParTorStepEmpty η_fill Qv hLift S1 sph) :
    V0Sub24StepCOracleNoUF η_fill Qv hLift S1 sph ∅ := by
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3.1.2.2.2
  have hCL := hClearV3.2
  exact {
    hKpar_cl := isClosed_empty
    hKpar_sub := Set.empty_subset _
    hLoc_chart := hCL.hLoc_chart
    hLoc_pw := hCL.hLoc_pw
    hLoc_disj_baseObs := fun l j hnot =>
      sub24_stepC_hLoc_disj_baseObs_empty Qv hLift hCresc_sub S1 hClearV3.1.1 l j hnot
    hLoc_disj_foreign_stage1 := hCL.hLoc_disj_foreign_stage1
    hLoc_disj_own_parTor := hCL.hLoc_disj_own_parTor
    hBase_step := fun l p₀ _ _ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hS1_sh hSph_sh
        _ hK_cl hBase_K hK_obs hSph_av hK_ret _ hf_c hf_b hf_d hf_s =>
      sub24_stepC_hBase_step_empty Qv hLift outCaps probe ownProbe
        hCar_sub hProbe_sub hCresc_sub S1 hClearV3.1.1 hS1_own sph l
        (hCL.hLoc_disj_ret l) p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
        hS1_sh hSph_sh hK_cl hBase_K hK_obs hSph_av hK_ret hf_c hf_b hf_d hf_s
    hParTor_step := hParTor
  }

/-- **Full Step C (`K_par = ∅`) from `V0Sub24ParTorStepEmpty` alone**! -/
theorem v0d_stepC_clear_all_empty_of_parTorStep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hParTor : V0Sub24ParTorStepEmpty η_fill Qv hLift S1 sph) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) :=
  v0d_stepC_clear_all_noUF Qv hLift hFull outCaps S1 C0 B
    (v0d_stepC_oracleNoUF_empty_of_parTorStep Qv hLift outCaps probe
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3 sph hParTor)

/-- **Full Steps C + D + E.1 (`K_par = ∅`) from `V0Sub24ParTorStepEmpty` alone**:
Executes `v0d_stepC_clear_all_empty_of_parTorStep` → `S24C_04B2.s24c_stepD_finWhitney_sweep` →
`Sub24_05A.sub24_pullIn_outerAnnulus_hits` to produce literal
`Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅`! -/
theorem v0d_stepE1_innerHits_empty_of_parTorStep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClearV3 : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (hParTor : V0Sub24ParTorStepEmpty η_fill Qv hLift S1 sph) :
    Nonempty (Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) := by
  obtain ⟨SC⟩ := v0d_stepC_clear_all_empty_of_parTorStep Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3 C0 B sph hParTor
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull outCaps S1 C0 B isClosed_empty SC
  exact sub24_pullIn_outerAnnulus_hits Qv hLift hFull outCaps S1
    (extra05E_stage1Clear_mono_Z hCar_sub hClearV3.1.1) C0 B isClosed_empty (Set.empty_subset _) SD

end EmptyKParSingleStepReduction

/-! ## Section 5: Direct Wiring into Untouched Frozen `Poincare4DModern.Core.hP1A_v3` -/

section ClosedLocHP1AWiring

/-- `Sub2.4` V3 leaf additionally receiving `V0Stage1ClosedLocalFillClear S1`. -/
def V0Sub2_4_Round1CapSeparation_V3_ClosedLoc : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift),
      ∃ Z_sub24 : Set M,
        IsClosed Z_sub24 ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_sub24) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_sub24) ∧
        ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
          (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4),
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (hClearV3 : V0Stage1ClearV3_ClosedLoc ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClearV3.1.1.1 x).2.2.2.1, (hClearV3.1.1.1 x).2.2.2.2⟩)
            ∀ (pair : ∀ a b : F.Idx,
                SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
                  (F.cap a).disc.core (F.cap b).disc.core
                  {p : ClosedD2 × ClosedD2 |
                    (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                    (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                  (fun p => manifoldTransverseSign4D P.orient
                    (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
              (Z_slab : Set M),
              IsClosed Z_slab →
              Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
              (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                ∃ D' : C(ClosedD2, M),
                  (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                    whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                      p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                      ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                  Set.range D' ⊆ Z_slab ∧
                  HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) →
              Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

/-- **Direct 2-Leaf Pillar 1A Closure (`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` + `Sub2.5_V3` → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`)**:
Plugs unconditionally closed `v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond`, `Sub2.1..2.3`,
`v0_f3_sub3_v3_uncond` (`F3-Sub3`, `k = 0`), and `Sub4..6` directly into frozen `Poincare4DModern.Core.hP1A_v3`! -/
theorem v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swarmP1AExtra_hP1A_v3_of_extra swarmP1AExtra_exists_v5_and_extraFull ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    h24 η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
        exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
          (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  let Z_core : Set M :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right
      (hZ24_col k)
  obtain ⟨S1, hClearV3_CL⟩ :=
    v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond η_fill Qv hLift ε (fun i => (hε_bounds i).1)
      Z_extra hZextra_cl hZextra_whit hZextra_col
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearV3_CL.1.1.1 x).2.2.2.1, (hClearV3_CL.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨sep⟩ := h24_build hε_bounds hε_capA S1 hClearV3_CL pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨S2_r1, hInv2⟩ :=
    h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA S1
      (v0Stage1ClearV3_mono_Z subset_union_left hClearV3_CL.1) sep
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3_CL.1.2.2.2
  obtain ⟨U⟩ :=
    v0_f3_sub3_v3_uncond η_fill Qv hLift hFull ownProbe S1 hS1_own
      hClearV3_CL.1.1.2.1 hClearV3_CL.1.1.2.2.1 hClearV3_CL.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

end ClosedLocHP1AWiring

#print axioms v0Stage1ClearV3_closedLoc_mono_Z
#print axioms v0d_stage1_exactClear_avoiding_closed_extSplit_closedLoc
#print axioms v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond
#print axioms v0d_clear_localFill_puncture_noUF
#print axioms v0d_stepC_pass1_clear_localFill_noUF
#print axioms v0d_stepC_pass2_clear_stage1_noUF
#print axioms v0d_stepC_clear_all_noUF
#print axioms v0d_stepC_oracleNoUF_empty_of_parTorStep
#print axioms v0d_stepC_clear_all_empty_of_parTorStep
#print axioms v0d_stepE1_innerHits_empty_of_parTorStep
#print axioms v0d_hP1A_v3_of_sub24ClosedLoc_sub25V3_extraFull

end Poincare4DModern.Core
