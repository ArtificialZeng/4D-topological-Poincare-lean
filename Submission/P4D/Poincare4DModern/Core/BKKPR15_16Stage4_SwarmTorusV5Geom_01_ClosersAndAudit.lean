import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_01_OutwardCapA4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusClose3_04A_CapMoveAndPushOff
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAcrossCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v5_canon` Geometric Closer — Module 01: V5 Co-Import Seal, Outward A-Cap V5 Clearance & Obstruction-6/7A-Free V5 Closers
(`BKKPR15_16Stage4_SwarmTorusV5Geom_01_ClosersAndAudit`)

Foundation for AGY #62's Obstruction-6-free geometric closer targeting literal
`Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`:

1. **Zero-Clash Co-Import Verification**: Simultaneously imports W4's gated V5 closer chain
   (`SwarmTorusOblig2B_04A_RepairedClosers_V5`), `#57`'s outward A-cap engine
   (`SwarmTorusGeom2B_01_OutwardCapA4D`), `#31`'s Whitney/finger-move engine
   (`SwarmTorusClose3_04A_CapMoveAndPushOff`), and `BKKPR17_18PushDownAcrossCaps4D`.
2. **V5 Outward A-Cap Clearance (`swarmV5Geom_capA_outwardCollar_disj_ownBody_and_parTorus`)**:
   Lifts `swarmOutwardMeridianA`'s Obstruction-5A/5B clearance directly onto
   `P1APreparedStage3Output_v5` + `SwarmCliffordModelLiftEq_v5` + `SwarmV5.swarmLiftParTorus`.
3. **Obstruction-7A-Free Stage-1 Handoff (`swarmV5Geom_stage1_exactClear_avoiding_closed`)**:
   Unlike `SwarmV5.swarm_oblig2B_torus_v4_canon_of_repaired_oblig2B` (which freezes `S1` with
   `Z_neck = ∅` before outward A-cap collar re-bending, leaving `K_n` unconstrained outside
   `Z_exact ∪ Z_caps`), accepts ANY closed set `Z_extra` disjoint from
   `⋃ k, Set.range (Qv.Q.S.whitney k).core ∪ Set.range (Qv.Q.S.outerCollar k).collarMap`
   (such as outward-repaired caps `C_A^*, C_B^*`) and produces `S1` whose retained bases,
   `.localFill` closed balls/tori, and `.parallelTorus` neck compacta `K_n` ALL avoid `Z_extra`!
4. **Obstruction-6/7A-Free Outward-Cap-Aware V5 Closer
   (`swarmV5Geom_torus_v5_canon_of_outward_stage1_and_stage2`)**:
   Plugs `swarmV5Geom_stage1_exactClear_avoiding_closed` directly into
   `SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches` +
   `SwarmV5.swarm_round2Prod_replaceTopCaps_and_exactContraction` +
   `SwarmV5.swarm_twoRound_torus_v4_canon_of_disjoint_spheres` →
   literal `Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Geom

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V5OutwardCapClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **V5 Manifold-Level Outward A-Cap Outer-Half Clearance
(`swarmV5Geom_capA_outwardCollar_disj_ownBody_and_parTorus`)**:
For ANY `Qv : P1APreparedStage3Output_v5 η P`, `hLift : SwarmCliffordModelLiftEq_v5 Qv`, and any
smooth A-cap `C_A` matching `scaledEmbed ∘ swarmOutwardMeridianA` on `{1/2 ≤ ‖p.1‖}`, BOTH `C_A`
and EVERY parallel subcap `C_A.swarmParSubCap` are unconditionally disjoint on `{1/2 ≤ ‖p.1‖ < 1}`
from BOTH `(Qv.Q.transverseSurface k).body.thickening` AND every lifted parallel torus
`(SwarmV5.swarmLiftParTorus Qv hLift k sgn' α ρ).torusMap '' swarmFullThickTorus4D`. -/
theorem swarmV5Geom_capA_outwardCollar_disj_ownBody_and_parTorus
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ)
    (C_A : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C_A.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmOutwardMeridianA.disc.framing p)) :
    Disjoint
      (C_A.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening ∧
    (∀ (sgn sgn' : Bool) {offset ρ₀ α ρ : ℝ}
      (ho : |offset| ≤ 1 / 2) (hρ₀0 : 0 < ρ₀) (hρ₀ : ρ₀ ≤ 1 / 32)
      (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      Disjoint
        ((C_A.swarmParSubCap sgn ho hρ₀0 hρ₀).disc.framing ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
        ((SwarmV5.swarmLiftParTorus Qv hLift k sgn' hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)) := by
  have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
  have hSub4 : ∀ p : StandardHandle,
      swarmOutwardMeridianA.disc.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
    fun p => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarm_geom2B_outwardMeridianA_clearances.1 ⟨p, rfl⟩))
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ hy
    rw [hColA p hp_half, hLift.body_thickening_eq k] at hy
    rcases hy with ⟨z, hz, hEq⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelStage_thickening_subset_ball2 hz))
    exact Set.disjoint_left.mp swarm_geom2B_outwardMeridianA_open_disj_thickening
      ⟨p, hp_open, rfl⟩ (hInj4 hz4 (hSub4 p) hEq ▸ hz)
  · intro sgn sgn' offset ρ₀ α ρ ho hρ₀0 hρ₀ hα hρ0 hρ
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ ⟨z, hz, hEq⟩
    obtain ⟨e, _, he, hn, _, _⟩ := C_A.swarmParSubCap_handle_control_v5 sgn ho hρ₀0 hρ₀
    have hep_half : (1 / 2 : ℝ) ≤ ‖((e p).1 : Euc 2)‖ := by rw [hn p]; exact hp_half
    have hep_open : ((e p).1 : Euc 2) ∈ OpenD2 :=
      mem_ball_zero_iff.mpr (by rw [hn p]; exact mem_ball_zero_iff.mp hp_open)
    rw [he p, hColA (e p) hep_half] at hEq
    change (Qv.Q.cornerChart k).chart.scaledEmbed (swarmParTorusMap sgn' α ρ z) =
      (Qv.Q.cornerChart k).chart.scaledEmbed (swarmOutwardMeridianA.disc.framing (e p)) at hEq
    have hz4 : swarmParTorusMap sgn' α ρ z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn' hα hρ0 hρ hz)
    have hpeq := hInj4 hz4 (hSub4 (e p)) hEq
    have hgt := swarm_geom2B_outwardMeridianAExt_open_norm_sq_gt (mem_ball_zero_iff.mp hep_open)
    have hle := swarm_geom2B_parTorusMap_norm_sq_le sgn' hα hρ0 hρ hz
    rw [hpeq] at hle
    change (‖euc4FstCLM (swarmOutwardMeridianAExt (handleToEuc4 (e p)))‖ - 1) ^ 2 +
      (‖euc4SndCLM (swarmOutwardMeridianAExt (handleToEuc4 (e p)))‖ - 1) ^ 2 ≤ 2 / 64 ^ 2 at hle
    linarith

end V5OutwardCapClearance

section OutwardAwareStage1AndClosers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma v5geom_exists_band_and_thin_avoids_closed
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
  -- Step 1: Outer half `{1/2 ≤ ‖p.1‖}` lands inside `Set.range (outerCollar k).collarMap`, disjoint from `Z`.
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
    have hcol_mem : (Qv.Q.S.whitney k).framing p ∈ Set.range (Qv.Q.S.outerCollar k).collarMap := by
      refine ⟨q, ?_⟩
      rw [Qv.Q.inner_match k q hq_le, hprep]
    exact Set.disjoint_left.mp hZ_col hcol_mem
  -- Step 2: By compactness of `preimage Z`, find `a_min < 1/2` so `{a_min ≤ ‖p.1‖}` avoids `Z`.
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
      have : p ∈ S_pre := hZ
      rw [hne] at this; exact this
  obtain ⟨a_min, _, ha_lt, ha_disj⟩ := ha_ex
  -- Step 3: By compactness of `S_pre`, find `ρ_cap > 0` so `{‖p.2‖ ≤ ρ_cap}` avoids `Z`.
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
      have : p ∈ S_pre := hZ
      rw [hne] at this; exact this
  obtain ⟨ρ_cap, hρ_pos, hρ_disj⟩ := hρ_ex
  -- Step 4: Combine via `preparedThinMap_product_eq_v3`!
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
    unfold handleToEuc4 q s
    exact preparedThinMap_product_eq_v3 ρ a p.1.1 p.2.1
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

/-- Extra-closed-set Stage-1 clearance predicate (`SwarmV5GeomStage1ExtraClear`):
asserts that every `.localFill` closed puncture ball and full torus, and every `.parallelTorus`
neck compactum `K_n`, avoids `Z_extra ∪ Z_exact ∪ Z_caps`. -/
def SwarmV5GeomStage1ExtraClear
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (Z_extra : Set M) : Prop :=
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  ∀ k j, match S1.kind k j with
    | .localFill .. =>
        Disjoint
          ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C k).u j‖ ≤ (S1.δ k).1 j}))
          (Z_extra ∪ Z_exact ∪ Z_caps) ∧
        Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
          (Z_extra ∪ Z_exact ∪ Z_caps)
    | .parallelTorus l sgn _ _ hα hρ0 hρ _ _ =>
        ∃ K_n : Set M, IsCompact K_n ∧
          (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
            K_n ∪ (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ∧
          Disjoint K_n (Z_extra ∪ Z_exact ∪ Z_caps)

/-- **Obstruction-7A-Free Stage-1 Handoff Avoiding Arbitrary Extra Closed Set
(`swarmV5Geom_stage1_exactClear_avoiding_closed`)**:
Given ANY closed set `Z_extra ⊆ M` disjoint from every Whitney core `(Qv.Q.S.whitney k).core` and
every outer collar `(Qv.Q.S.outerCollar k).collarMap` (e.g., the union of outward-repaired caps
`C_A^*, C_B^*`), unconditionally produces `S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift`
within `ε` whose:
- retained bases `S1.B.swarmRetainedBase S1.ρ k` avoid `Z_extra ∪ Z_caps`,
- `.localFill` closed puncture balls & full tori avoid `Z_extra ∪ Z_exact ∪ Z_caps`,
- `.parallelTorus` neck compacta `K_n` avoid `Z_extra ∪ Z_exact ∪ Z_caps`, and
- full Stage-1 tori avoid `Z_exact` and all foreign original cap framings! -/
theorem swarmV5Geom_stage1_exactClear_avoiding_closed
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
    let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
      Set.range (Qv.capSmooth m c).disc.framing
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      (∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
        let l := S1.parTorusLabel x.1 x.2.1 x.2.2
        let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
        let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
        0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
        |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
        |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) ∧
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      SwarmV5.SwarmOblig2BStage1KindClear S1 ∧
      SwarmV5GeomStage1ExtraClear S1 Z_extra ∧
      (∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_extra) ∧
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) := by
  classical
  intro Z_exact Z_caps
  have hBT (k : Qv.Q.S.κ) := v5geom_exists_band_and_thin_avoids_closed Qv k hZ_cl (hZ_whit k) (hZ_col k)
  choose a_min ρ_min_cap ha_lt hρ_pos hAvoid using hBT
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hα_pos : ∀ l, 0 < α_cap l := fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)
  have hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_extra :=
    fun l x _ _ => Set.disjoint_left.mp (hZ_whit l) ⟨x, rfl⟩
  obtain ⟨S1, ha_ge, hρ_le, hkind, hBaseCaps⟩ :=
    SwarmV5.exists_swarmTorusStage1NeckHandoff_exactDual_clear Qv hLift
      α_cap (fun _ => 1 / 32) hα_pos (fun _ => by norm_num)
      a_min ha_lt ρ_min_cap hρ_pos hZ_cl hZ_clear
  refine ⟨S1, ?_, ?_, ?_, ?_, ?_, hBaseCaps⟩
  · intro x
    have hk := hkind x.1 x.2.1
    cases h : S1.kind x.1 x.2.1 with
    | localFill =>
      have hx := x.2.2
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [h] at hk
      obtain ⟨hα0, hαle, hα200, _, hρ8, _, _, _⟩ := hk
      obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
      dsimp only
      rw [hl, hαe, hρe]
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
      obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj⟩, _, hFor⟩ := hk
      exact ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, hFor⟩
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill =>
      rw [h] at hk; exact hk
    | parallelTorus =>
      rw [h] at hk; exact hk.2.2.2.2.2.1
  · intro k
    have hbase_sub : S1.B.swarmRetainedBase S1.ρ k ⊆
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ) := by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
    have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
    exact (hAvoid k (S1.B.a k) (S1.ρ k).1 (ha_ge k) (S1.B.a_room k).2 (S1.ρ k).2.1
      (hρ_le k) hρ1).mono_left hbase_sub

/-- **Obstruction-6/7A-Free Outward-Cap-Aware V5 Master Closer
(`swarmV5Geom_torus_v5_canon_of_outward_stage1_and_stage2`)**:
Directly discharges literal **`Poincare4DModern.Core.P1AStage4TorusAttachments_v5_canon`** from:
1. A closed extra clearance set `Z_extra` (avoiding Whitney cores & outer collars, e.g., outward-bent
   repaired caps `C_A^*, C_B^*`),
2. Stage-2 branch resolution `R : SwarmV5.SwarmOblig2BBranchResolution S1 _` over the `Z_extra`-clear
   Stage-1 handoff `S1` (plus `F, pair, Z_fill, hFresh` from `swarm_twoRound_combined_filled_and_fresh_tori`),
3. Round-2 exact core update `SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1`! -/
theorem swarmV5Geom_torus_v5_canon_of_outward_stage1_and_stage2
    (hGeom : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      ∃ Z_extra : Set M,
        IsClosed Z_extra ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) ∧
        ∀ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
          (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
          (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
            (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
          SwarmV5.SwarmOblig2BStage1KindClear S1 →
          SwarmV5GeomStage1ExtraClear S1 Z_extra →
          (∀ k, Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z_extra) →
          (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
            (Set.range (Qv.capSmooth m c).disc.framing)) →
          ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
            (_hIdx : F.Idx = SwarmV5.SwarmCombinedCapIdx S1)
            (pair : ∀ a b : F.Idx,
              SwarmV5.SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
                (F.cap a).disc.core (F.cap b).disc.core
                {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                (fun p => manifoldTransverseSign4D P.orient
                  (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
            (Z_fill : Set M),
            IsClosed Z_fill →
            Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
            (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
              ∃ D : C(ClosedD2, M),
                (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                  whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                    p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                    ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                Set.range D ⊆ Z_fill ∧
                HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
            (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
              ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
                (∀ l, 0 < w l) ∧
                (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
                ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
                  (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
                  ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
                    (t : ∀ l i, SwarmV5.SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                      (hα l i) (hρ0 l i) (hρ l i)),
                    Pairwise (fun a b : Σ l, Fin (n l) =>
                      Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                        ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
                    (∀ l i (x : SwarmV5.SwarmStage1ParPunctureIdx S1)
                        (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                        (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                        (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                      Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                        ((SwarmV5.swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                          (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                            swarmFullThickTorus4D)) ∧
                    (∀ l i (η_n : ℝ),
                      Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                        ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                          (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
                    (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
            ∃ R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill),
              ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
                (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
                (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
                (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
                (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
                Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
                  (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
                  (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
                  S2_r1)) :
    P1AStage4TorusAttachments_v5_canon := by
  refine SwarmV5.swarm_twoRound_torus_v4_canon_of_disjoint_spheres
    fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨Z_extra, hZ_cl, hZ_whit, hZ_col, hStage2⟩ := hGeom η_fill Qv hLift
  obtain ⟨ε, hε, hCtx⟩ := SwarmV5.swarm_twoRound_combined_filled_and_fresh_tori Qv
  obtain ⟨S1, hOff, hExactClear, hKindClear, hExtraClear, hRetExtra, hRetCaps⟩ :=
    swarmV5Geom_stage1_exactClear_avoiding_closed Qv hLift ε (fun i => (hε i).1)
      hZ_cl hZ_whit hZ_col
  obtain ⟨F, pair, Z_fill, hIdx, hZfill_cl, hZfill_disj, hFill, hFresh⟩ := hCtx S1 hOff
  obtain ⟨R, hRound2⟩ := hStage2 ε S1 hExactClear hKindClear hExtraClear hRetExtra hRetCaps
    F hIdx pair Z_fill hZfill_cl hZfill_disj hFill hFresh
  obtain ⟨S2_r1, hBA, hBB, hOA, hOB⟩ :=
    SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches S1
      (SwarmV5.swarmGuide_twoRound_loopFill_le_pieceRadius η_fill) R
  obtain ⟨U⟩ := hRound2 S2_r1 hBA hBB hOA hOB
  obtain ⟨S2', -, D_round2, -, -, -, -, -, hTor, hS2c⟩ :=
    SwarmV5.swarm_round2Prod_replaceTopCaps_and_exactContraction S2_r1 U
  exact ⟨S1, S2', D_round2, hTor, hS2c⟩

end OutwardAwareStage1AndClosers

#print axioms swarmV5Geom_capA_outwardCollar_disj_ownBody_and_parTorus
#print axioms swarmV5Geom_stage1_exactClear_avoiding_closed
#print axioms swarmV5Geom_torus_v5_canon_of_outward_stage1_and_stage2

end SwarmV5Geom

end Poincare4DModern.Core
