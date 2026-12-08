import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_105_Pass01BoxGuardAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_104A2_TwoShellRawAndV3_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C2_NarrowShellPass2A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02D_Pass2BFamilySep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_50_LocalPunctureOpenRoom4D

/-!
# Frontier #3 `Sub2.4` Closure — Module 105B: Case-3 Sectors & Full Three-Pass Monotone Assembly
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx24_105B_ThreePassAssembly4D`)

Completes the pre-Stage-1 radial-sector construction for Case-3 carrier-boundary punctures and
invokes `Cdx24_104A2.cdx24_exists_twoShell_stage1_v3` to return the complete three-pass bundle
(`S1`, `V0Stage1ClearV3_ClosedLoc`, upgraded `sph`, `boxSpec`, `Sub24Pass1BoxLocalClass`,
`G_all : Sub24Pass2ANarrowGuardData`, `G_base : Sub24TrimConvexBaseGuard`, `hLo_clear`, `hHi_in_out`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section SectorPrep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Sector data attached to each Case-3 boundary puncture `(l, j)` before Stage-1 handoff. -/
private structure Cdx24Case3SectorData
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (Z_bdry B_box B_box_ann : Set M)
    (l : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv l).g) : Type where
  ε_r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  D_dir : Set Euc4
  hε0 : 0 < ε_r
  hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16
  hD_cl : IsClosed D_dir
  O_sec : Set M
  hOsec_open : IsOpen O_sec
  hCtr_in_Osec : (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ O_sec
  hOsec_sub_Sbox : O_sec ⊆ (Qv.Q.cornerChart l).chart.scaledEmbed ''
    sub24CliffordSectorBox (cliffR0 + ε_r) a b c d D_dir
  hSout_cl : IsClosed ((Qv.Q.cornerChart l).chart.scaledEmbed ''
    sub24CliffordSectorBoxOut ε_r a b c d D_dir)
  hSout_img : (Qv.Q.cornerChart l).chart.scaledEmbed ''
    sub24CliffordSectorBoxOut ε_r a b c d D_dir ⊆ (Qv.Q.cornerChart l).chart.imgBall
  hSout_disj_static : Disjoint
    ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir)
    (sub24BodyNeckObsWithoutCarrier Qv l ∪ B_box_ann ∪ Z_bdry)
  hSout_disj_forWhit : ∀ m : Qv.Q.S.κ, m ≠ l →
    Disjoint ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir)
      (Set.range (Qv.Q.S.whitney m).core)
  hSout_disj_collar : ∀ m : Qv.Q.S.κ,
    Disjoint ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir)
      (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hSout_disj_ownNonCov : ∀ j' : Fin (SwarmV5.swarmS1Choice Qv l).g, j' ≠ j →
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j'⟩) ∉
      interior (Qv.swarmClosedTorusCarrier l) ∪ interior B_box →
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j'⟩) ∉
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24CliffordSectorBoxOut ε_r a b c d D_dir

private lemma cdx24_sectorBoxOut_mono_eta {ε_r a₀ c₀ η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    sub24CliffordSectorBoxOut ε_r (a₀ - η₁) (a₀ + η₁) (c₀ - η₁) (c₀ + η₁) (Metric.closedBall cdx24Dir0 η₁) ⊆
    sub24CliffordSectorBoxOut ε_r (a₀ - η₂) (a₀ + η₂) (c₀ - η₂) (c₀ + η₂) (Metric.closedBall cdx24Dir0 η₂) := by
  intro z ⟨hr, ha, hb, hc, hd, hdir⟩
  have hsq : 0 ≤ Real.sqrt (cliffRhoSq z) := Real.sqrt_nonneg _
  exact ⟨hr, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    Metric.closedBall_subset_closedBall hη hdir⟩

set_option maxHeartbeats 1600000 in
private lemma cdx24_exists_case3_sector
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (PG : ∀ m, Cdx24PreCornerGuards Qv hLift oc.toF3S2.clean.carrierUnion
      (fun k => Set.range (sph₀ k).sphere.core) (sph₀ m).x_hit.1 m)
    (l : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv l).g)
    (hCar : (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ Qv.swarmClosedTorusCarrier l)
    (hNotInt : (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉
      interior (Qv.swarmClosedTorusCarrier l))
    (hNotBox : (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ (PG l).boxSpec.B_box) :
    Nonempty (Cdx24Case3SectorData Qv oc.toF3S2.clean.carrierUnion
      (PG l).boxSpec.B_box (PG l).boxSpec.B_box_ann l j) := by
  classical
  let W_l := Qv.Q.S.whitney l
  let C_l := (Qv.Q.cornerChart l).chart
  have hR4 := (Qv.Q.cornerChart l).scale_four
  let D_q := (PG l).D_q
  let p_j := SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩
  obtain ⟨hp_open, hu0_le⟩ := (PG l).hDq_cov p_j hCar
  let u₀ : Euc 2 := D_q.φ_inv p_j.1
  have hu0_b2 : u₀ ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by nlinarith [hu0_le, norm_nonneg u₀])
  have hφu0 : D_q.φ u₀ = p_j.1 := D_q.right_inv p_j.1 hp_open
  have hctr_eq : W_l.core p_j = C_l.scaledEmbed (cdx24P2QuarterModel u₀) := by
    rw [← discCoreMap4D_eq_core W_l p_j, ← hφu0]; exact (PG l).hDq_chart u₀ hu0_b2
  have hu0_sq : ‖u₀‖ ^ 2 = 25 / 128 := by
    refine le_antisymm hu0_le (le_of_not_gt fun hlt => ?_)
    have hrho_lt : cliffRhoSq (cdx24P2QuarterModel u₀) < cliffR0 ^ 2 := by
      rw [cdx24_quarterModel_cliffRhoSq (mem_ball_zero_iff.mp hu0_b2), cliffR0_sq]; nlinarith
    exact hNotInt (by rw [hctr_eq]; exact cdx24_carrier_open_lt_cliffR0 Qv hLift l hrho_lt)
  let x₁₀ : ℝ := (1 / 20 : ℝ) * u₀ 0
  let x₂₀ : ℝ := (1 / 20 : ℝ) * u₀ 1
  let a₀ : ℝ := (x₁₀ - x₂₀) / cliffR0
  let c₀ : ℝ := (x₁₀ + x₂₀) / cliffR0
  have hsep_box : (PG l).boxSpec.y_hi / cliffR0 < a₀ ∨ a₀ < (PG l).boxSpec.y_lo / cliffR0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms (mem_ball_zero_iff.mp hu0_b2)
    have hdiff_eq : ‖euc4FstCLM (cdx24P2QuarterModel u₀)‖ - ‖euc4SndCLM (cdx24P2QuarterModel u₀)‖ = x₁₀ - x₂₀ := by
      rw [hF, hS]; dsimp only [x₁₀, x₂₀]; ring
    have hlo : (PG l).boxSpec.y_lo ≤ x₁₀ - x₂₀ := by
      have h1 := (div_le_iff₀ cliffR0_pos).mp hnot.2
      have h2 : a₀ * cliffR0 = x₁₀ - x₂₀ := div_mul_cancel₀ _ cliffR0_pos.ne'
      linarith
    have hhi : x₁₀ - x₂₀ ≤ (PG l).boxSpec.y_hi := by
      have h1 := (le_div_iff₀ cliffR0_pos).mp hnot.1
      have h2 : a₀ * cliffR0 = x₁₀ - x₂₀ := div_mul_cancel₀ _ cliffR0_pos.ne'
      linarith
    have hrho_eq : cliffRhoSq (cdx24P2QuarterModel u₀) = cliffR0 ^ 2 := by
      rw [cdx24_quarterModel_cliffRhoSq (mem_ball_zero_iff.mp hu0_b2), hu0_sq, cliffR0_sq]; ring
    have hmem_box : cdx24P2QuarterModel u₀ ∈
        sub24CliffordRadBox (cliffR0 + (PG l).boxSpec.ε_r) (PG l).boxSpec.y_lo (PG l).boxSpec.y_hi
          (PG l).boxSpec.D_dir :=
      ⟨by rw [hrho_eq]; nlinarith [cliffR0_pos, (PG l).boxSpec.hε0],
       by rw [hdiff_eq]; exact hlo, by rw [hdiff_eq]; exact hhi,
       by rw [cdx24_quarterModel_dir (mem_ball_zero_iff.mp hu0_b2)]; exact (PG l).hDir0_mem⟩
    exact hNotBox (by rw [hctr_eq]; exact ⟨cdx24P2QuarterModel u₀, hmem_box, rfl⟩)
  -- Radial segment `Seg` avoiding all static/foreign/collar/other-noncov obstacles
  let Seg : Set Euc4 := (fun t : ℝ => cdx24P2QuarterModel (t • u₀)) '' Set.Icc (0 : ℝ) 1
  have hSeg_cpt : IsCompact Seg :=
    isCompact_Icc.image (cdx24_quarterModel_continuous.comp (continuous_id.smul continuous_const))
  have hSeg_b4 : Seg ⊆ Metric.ball (0 : Euc4) 4 := by
    rintro _ ⟨t, ht, rfl⟩
    have htu2 : ‖t • u₀‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [hu0_sq, norm_nonneg u₀, ht.2]
    have hrho : cliffRhoSq (cdx24P2QuarterModel (t • u₀)) ≤ cliffR0 ^ 2 := by
      rw [cdx24_quarterModel_cliffRhoSq htu2, norm_smul, mul_pow, Real.norm_of_nonneg ht.1, hu0_sq, cliffR0_sq]
      nlinarith [ht.1, ht.2]
    exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hrho).2.2.2.2
  let Z_ownOther : Set M :=
    (fun j' : Fin (SwarmV5.swarmS1Choice Qv l).g => W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j'⟩)) ''
      {j' : Fin (SwarmV5.swarmS1Choice Qv l).g | j' ≠ j ∧
        W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j'⟩) ∉
          interior (Qv.swarmClosedTorusCarrier l) ∪ interior (PG l).boxSpec.B_box}
  have hZown_cl : IsClosed Z_ownOther := ((Set.toFinite _).image _).isClosed
  let Bad_sec : Set M :=
    sub24BodyNeckObsWithoutCarrier Qv l ∪
    oc.toF3S2.clean.carrierUnion ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, Set.range (Qv.Q.S.whitney m.1).core) ∪
    (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
    Z_ownOther
  have hBad_cl : IsClosed Bad_sec :=
    ((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf l).union
      oc.toF3S2.carrierUnion_closed).union
      (cdx24_forWhitCores_isClosed Qv l)).union
      (cdx24_allOuterCollars_isClosed Qv)).union
      hZown_cl
  have hSeg_disj_Bad : Disjoint (C_l.scaledEmbed '' Seg) Bad_sec := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ ((((hObs | hCap) | hForW) | hCol) | hOwn)
    · have htu_b2 : t • u₀ ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [hu0_sq, norm_nonneg u₀, ht.2])
      have hlt1 : ‖D_q.φ (t • u₀)‖ < 1 :=
        (mem_ball_zero_iff.mp ((PG l).hDq_small (D_q.maps_to ▸ ⟨t • u₀, htu_b2, rfl⟩))).trans (by norm_num)
      let x_t : ClosedD2 := ⟨D_q.φ (t • u₀), mem_closedBall_zero_iff.mpr hlt1.le⟩
      have hEq : W_l.core x_t = C_l.scaledEmbed (cdx24P2QuarterModel (t • u₀)) := by
        rw [← discCoreMap4D_eq_core W_l x_t]; exact (PG l).hDq_chart (t • u₀) htu_b2
      exact Set.disjoint_left.mp (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift l)
        ⟨x_t, hlt1, hEq⟩ hObs
    · have htu_b2 : t • u₀ ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [hu0_sq, norm_nonneg u₀, ht.2])
      have hlt1 : ‖D_q.φ (t • u₀)‖ < 1 :=
        (mem_ball_zero_iff.mp ((PG l).hDq_small (D_q.maps_to ▸ ⟨t • u₀, htu_b2, rfl⟩))).trans (by norm_num)
      let x_t : ClosedD2 := ⟨D_q.φ (t • u₀), mem_closedBall_zero_iff.mpr hlt1.le⟩
      have hEq : W_l.core x_t = C_l.scaledEmbed (cdx24P2QuarterModel (t • u₀)) := by
        rw [← discCoreMap4D_eq_core W_l x_t]; exact (PG l).hDq_chart (t • u₀) htu_b2
      rcases Set.mem_iUnion.mp hCap with ⟨m, hmA | hmB⟩
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_whitney m l) hmA ⟨x_t, hEq⟩
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_whitney m l) hmB ⟨x_t, hEq⟩
    · have htu2 : ‖t • u₀‖ < 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [hu0_sq, norm_nonneg u₀, ht.2]
      have hCar_t : C_l.scaledEmbed (cdx24P2QuarterModel (t • u₀)) ∈ Qv.swarmClosedTorusCarrier l := by
        rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
        refine ⟨cdx24P2QuarterModel (t • u₀), ?_, rfl⟩
        rw [cdx24_quarterModel_cliffRhoSq htu2, norm_smul, mul_pow, Real.norm_of_nonneg ht.1, hu0_sq, cliffR0_sq]
        nlinarith [ht.1, ht.2]
      rcases Set.mem_iUnion.mp hForW with ⟨⟨m, hml⟩, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l m hml.symm) hCar_t hm
    · have htu2 : ‖t • u₀‖ < 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [hu0_sq, norm_nonneg u₀, ht.2]
      have hCar_t : C_l.scaledEmbed (cdx24P2QuarterModel (t • u₀)) ∈ Qv.swarmClosedTorusCarrier l := by
        rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
        refine ⟨cdx24P2QuarterModel (t • u₀), ?_, rfl⟩
        rw [cdx24_quarterModel_cliffRhoSq htu2, norm_smul, mul_pow, Real.norm_of_nonneg ht.1, hu0_sq, cliffR0_sq]
        nlinarith [ht.1, ht.2]
      rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l m) hCar_t hm
    · rcases hOwn with ⟨j', ⟨hjj', hNotCov⟩, hEq⟩
      dsimp only at hEq
      by_cases ht1 : t < 1
      · have htu2 : ‖t • u₀‖ < 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]; nlinarith [hu0_sq, norm_nonneg u₀, ht.2]
        have hrho_lt : cliffRhoSq (cdx24P2QuarterModel (t • u₀)) < cliffR0 ^ 2 := by
          rw [cdx24_quarterModel_cliffRhoSq htu2, norm_smul, mul_pow, Real.norm_of_nonneg ht.1, hu0_sq, cliffR0_sq]
          nlinarith [ht.1, ht1]
        exact hNotCov (Or.inl (by rw [hEq]; exact cdx24_carrier_open_lt_cliffR0 Qv hLift l hrho_lt))
      · have ht_eq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
        rw [ht_eq, one_smul] at hEq
        have hCoreEq : W_l.core p_j = W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j'⟩) := hctr_eq.trans hEq.symm
        have hp_eq := hEx.body_own_core_inj l p_j (SwarmV5.swarmS1PuncPt Qv ⟨l, j'⟩) hCar hCoreEq
        exact hjj' (SwarmV5.swarmS1_u_injective Qv l (congrArg Subtype.val hp_eq).symm)
  let U_s : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ C_l.scaledEmbed ⁻¹' Bad_secᶜ
  have hUs_open : IsOpen U_s :=
    ((C_l.scaledEmbed_continuousOn hR4.le).mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball hBad_cl.isOpen_compl
  obtain ⟨η_s, hηs0, hηs_sub⟩ := hSeg_cpt.exists_thickening_subset_open hUs_open
    fun z hz => ⟨hSeg_b4 hz, fun hB => Set.disjoint_left.mp hSeg_disj_Bad ⟨z, hz, rfl⟩ hB⟩
  obtain ⟨ε_r, η, hεr0, hεr16, hη0, hSecOut_sub⟩ := cdx24_sectorBoxOut_subset_thickening_seg hu0_sq hηs0
  let η_gap : ℝ := if (PG l).boxSpec.y_hi / cliffR0 < a₀
    then (a₀ - (PG l).boxSpec.y_hi / cliffR0) / 2
    else ((PG l).boxSpec.y_lo / cliffR0 - a₀) / 2
  have hηgap0 : 0 < η_gap := by
    dsimp only [η_gap]; split_ifs with h
    · linarith
    · rcases hsep_box with h1 | h2
      · exact absurd h1 h
      · linarith
  let η_eff : ℝ := min η η_gap
  have hηeff0 : 0 < η_eff := lt_min hη0 hηgap0
  have hsep_eff : (PG l).boxSpec.y_hi / cliffR0 < a₀ - η_eff ∨ a₀ + η_eff < (PG l).boxSpec.y_lo / cliffR0 := by
    have hle : η_eff ≤ η_gap := min_le_right _ _
    dsimp only [η_gap] at hle
    split_ifs at hle with h
    · exact Or.inl (by linarith)
    · rcases hsep_box with h1 | h2
      · exact absurd h1 h
      · exact Or.inr (by linarith)
  have hlam_r_pos : 0 ≤ ((cliffR0 + 2 * ε_r) / cliffR0) * (cliffR0 + ε_r) :=
    mul_nonneg (div_nonneg (by linarith [cliffR0_pos, hεr0]) cliffR0_pos.le) (by linarith [cliffR0_pos, hεr0])
  have hlam_r_le4 : ((cliffR0 + 2 * ε_r) / cliffR0) * (cliffR0 + ε_r) ≤ 1 / 4 := by
    have hlam_le3 : (cliffR0 + 2 * ε_r) / cliffR0 ≤ 3 := by
      rw [div_le_iff₀ cliffR0_pos]
      have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
      have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
      linarith
    nlinarith [cliffR0_pos, hεr0, hεr16]
  have hSout_b4 : sub24CliffordSectorBoxOut ε_r (a₀ - η_eff) (a₀ + η_eff) (c₀ - η_eff) (c₀ + η_eff)
      (Metric.closedBall cdx24Dir0 η_eff) ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (sub24_cliffordSectorBox_subset_ball2 hlam_r_pos hlam_r_le4 hz))
  have hSout_cpt : IsCompact (sub24CliffordSectorBoxOut ε_r (a₀ - η_eff) (a₀ + η_eff) (c₀ - η_eff) (c₀ + η_eff)
      (Metric.closedBall cdx24Dir0 η_eff)) :=
    isCompact_sub24CliffordSectorBox hlam_r_pos hlam_r_le4 Metric.isClosed_closedBall
  have hSout_disj_Bad : Disjoint
      (C_l.scaledEmbed '' sub24CliffordSectorBoxOut ε_r (a₀ - η_eff) (a₀ + η_eff) (c₀ - η_eff) (c₀ + η_eff)
        (Metric.closedBall cdx24Dir0 η_eff)) Bad_sec := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hB
    exact (hηs_sub (hSecOut_sub (cdx24_sectorBoxOut_mono_eta (min_le_left η η_gap) hz))).2 hB
  have hSout_disj_ann : Disjoint
      (C_l.scaledEmbed '' sub24CliffordSectorBoxOut ε_r (a₀ - η_eff) (a₀ + η_eff) (c₀ - η_eff) (c₀ + η_eff)
        (Metric.closedBall cdx24Dir0 η_eff)) (PG l).boxSpec.B_box_ann := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₂4 : z₂ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (sub24_cliffordRadBox_subset_ball2 (by linarith [cliffR0_pos, (PG l).boxSpec.hε0])
          (by linarith [(PG l).boxSpec.hε0, (PG l).boxSpec.hε16]) hz₂.1))
    have hz_eq : z₁ = z₂ := C_l.scaledEmbed_injOn hR4.le (hSout_b4 hz₁) hz₂4 hEq.symm
    exact Set.disjoint_left.mp
      (sub24_radBoxAnn_disjoint_sectorBox (PG l).boxSpec.hylo (PG l).boxSpec.hyhi hsep_eff)
      hz₂ (hz_eq ▸ hz₁)
  obtain ⟨O_sec, hOsec_open, hCtr_in_Osec, hOsec_sub⟩ :=
    cdx24_sectorBox_exists_openCore C_l hR4 hu0_sq hεr0 hεr16 hηeff0
  exact ⟨{
    ε_r := ε_r
    a := a₀ - η_eff
    b := a₀ + η_eff
    c := c₀ - η_eff
    d := c₀ + η_eff
    D_dir := Metric.closedBall cdx24Dir0 η_eff
    hε0 := hεr0
    hε16 := hεr16
    hD_cl := Metric.isClosed_closedBall
    O_sec := O_sec
    hOsec_open := hOsec_open
    hCtr_in_Osec := by rw [hctr_eq]; exact hCtr_in_Osec
    hOsec_sub_Sbox := hOsec_sub
    hSout_cl := (hSout_cpt.image_of_continuousOn
      ((C_l.scaledEmbed_continuousOn hR4.le).mono hSout_b4)).isClosed
    hSout_img := fun _ ⟨z, hz, hEq⟩ =>
      C_l.scaledEmbed_subset_imgBall hR4.le ⟨z, hSout_b4 hz, hEq⟩
    hSout_disj_static := Disjoint.union_right
      (Disjoint.union_right
        (hSout_disj_Bad.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))))
        hSout_disj_ann)
      (hSout_disj_Bad.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))))
    hSout_disj_forWhit := fun m hml =>
      hSout_disj_Bad.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, h⟩))))
    hSout_disj_collar := fun m =>
      hSout_disj_Bad.mono_right (fun _ h => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, h⟩)))
    hSout_disj_ownNonCov := fun j' hjj' hNotCov hmem =>
      Set.disjoint_left.mp hSout_disj_Bad hmem (Or.inr ⟨j', ⟨hjj', hNotCov⟩, rfl⟩) }⟩

end SectorPrep

/-! ## Full Monotone Stage-1 & Three-Pass Guard Bundle -/

section ThreePassAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 2400000 in
/-- **Master Pre-to-Post-Stage-1 Three-Pass Bundle (`cdx24_exists_monotone_threePass_data`)**:
Simultaneously constructs `S1` (`V0Stage1ClearV3_ClosedLoc`), upgraded Round-1 spheres `sph`,
Pass-0 boxes `boxSpec`, Pass-1 classification `hClass`, Pass-2A guards `G_all` (`B_box = boxSpec.B_box`),
Pass-2B convex guards `G_base`, and halfway angular clearance (`hLo_clear`, `hHi_in_out`)! -/
theorem cdx24_exists_monotone_threePass_data
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i) :
    let Z_extra : Set M := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
    ∃ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
      ∃ (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
        (boxSpec : ∀ m : Qv.Q.S.κ, Sub24Pass0BoxSpec Qv oc.toF3S2.clean.carrierUnion m)
        (G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l
          (sph l).x_hit.1 (Set.range (sph l).sphere.core))
        (G_base : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
          (Set.range (sph l).sphere.core) (sph l).x_hit.1
          (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)))),
        (∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
          Sub24Pass1BoxLocalClass Qv hLift S1 boxSpec l j) ∧
        (∀ m : Qv.Q.S.κ, (G_all m).B_box = (boxSpec m).B_box) ∧
        (∀ l m : Qv.Q.S.κ, m ≠ l →
          Disjoint (G_all m).B_box (S1.B.swarmRetainedBase S1.ρ l)) ∧
        (∀ l m : Qv.Q.S.κ, m ≠ l →
          Disjoint (G_all m).B_box (Set.range (sph l).sphere.core)) ∧
        (∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
          ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
            ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
            (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
        (∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
          (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv (1 / 256)) := by
  classical
  intro Z_extra
  -- Step 1: Pre-Stage-1 contraction spheres and corner guards
  have hSph0_ne : ∀ m, Nonempty (Sub24ProtPreSphereOne Qv hLift oc m) :=
    fun m => sub24Prot_exists_preSphere_one Qv hLift hEx.toFull oc m
  let sph₀ : ∀ m, Sub24ProtPreSphereOne Qv hLift oc m := fun m => Classical.choice (hSph0_ne m)
  have hPG_ne : ∀ m, Nonempty (Cdx24PreCornerGuards Qv hLift oc.toF3S2.clean.carrierUnion
      (fun k => Set.range (sph₀ k).sphere.core) (sph₀ m).x_hit.1 m) :=
    fun m => cdx24_exists_preCornerGuards Qv hLift hEx oc sph₀ m
  let PG : ∀ m, Cdx24PreCornerGuards Qv hLift oc.toF3S2.clean.carrierUnion
      (fun k => Set.range (sph₀ k).sphere.core) (sph₀ m).x_hit.1 m := fun m => Classical.choice (hPG_ne m)
  let boxSpec : ∀ m, Sub24Pass0BoxSpec Qv oc.toF3S2.clean.carrierUnion m := fun m => (PG m).boxSpec
  let ctr (l : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv l).g) : M :=
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩)
  -- Step 2: Case-3 radial sectors for boundary punctures
  let IsCase3 (l : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv l).g) : Prop :=
    ctr l j ∈ Qv.swarmClosedTorusCarrier l ∧
    ctr l j ∉ interior (Qv.swarmClosedTorusCarrier l) ∧
    ctr l j ∉ (boxSpec l).B_box
  let Sec (l : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv l).g) (h : IsCase3 l j) :
      Cdx24Case3SectorData Qv oc.toF3S2.clean.carrierUnion (boxSpec l).B_box (boxSpec l).B_box_ann l j :=
    Classical.choice (cdx24_exists_case3_sector Qv hLift hEx oc sph₀ PG l j h.1 h.2.1 h.2.2)
  let S_out (l : Qv.Q.S.κ) (j : {j : Fin (SwarmV5.swarmS1Choice Qv l).g // IsCase3 l j}) : Set M :=
    (Qv.Q.cornerChart l).chart.scaledEmbed ''
      sub24CliffordSectorBoxOut (Sec l j.1 j.2).ε_r (Sec l j.1 j.2).a (Sec l j.1 j.2).b
        (Sec l j.1 j.2).c (Sec l j.1 j.2).d (Sec l j.1 j.2).D_dir
  -- Step 3: Open puncture neighborhoods `O_punc l j`
  have hBbox_union_cl : IsClosed (⋃ m : Qv.Q.S.κ, (boxSpec m).B_box) :=
    (hEx.toFull.cornerChart_lf.subset fun m => (boxSpec m).B_box_sub_imgBall).isClosed_iUnion
      fun m => (boxSpec m).B_box_isClosed
  have hBodyBoxes_cl : IsClosed (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box) :=
    (extra05_isClosed_bodyAndNeckSlabObs Qv hLift).union hBbox_union_cl
  let OwnSecAvoid (l : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv l).g) : Set M :=
    ⋂ j_sec : {j_sec : {j' : Fin (SwarmV5.swarmS1Choice Qv l).g // IsCase3 l j'} // j_sec.1 ≠ j},
      (S_out l j_sec.1)ᶜ
  have hOwnSecAvoid_open : ∀ l j, IsOpen (OwnSecAvoid l j) := fun l j =>
    isOpen_iInter_of_finite fun j_sec => (Sec l j_sec.1.1 j_sec.1.2).hSout_cl.isOpen_compl
  let O_punc (l : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv l).g) : Set M :=
    if ctr l j ∈ interior (Qv.swarmClosedTorusCarrier l) ∪ interior (boxSpec l).B_box then
      interior (Qv.swarmClosedTorusCarrier l) ∪ interior (boxSpec l).B_box
    else if h3 : IsCase3 l j then
      (Sec l j h3).O_sec ∩ OwnSecAvoid l j
    else
      (extra05_bodyAndNeckSlabObs Qv ∪ ⋃ m : Qv.Q.S.κ, (boxSpec m).B_box)ᶜ ∩ OwnSecAvoid l j
  have hOpunc_open : ∀ l j, IsOpen (O_punc l j) := fun l j => by
    dsimp only [O_punc]
    split_ifs with h1 h3
    · exact isOpen_interior.union isOpen_interior
    · exact (Sec l j h3).hOsec_open.inter (hOwnSecAvoid_open l j)
    · exact hBodyBoxes_cl.isOpen_compl.inter (hOwnSecAvoid_open l j)
  have hOpunc_ctr : ∀ l j, ctr l j ∈ O_punc l j := fun l j => by
    dsimp only [O_punc]
    split_ifs with h1 h3
    · exact h1
    · refine ⟨(Sec l j h3).hCtr_in_Osec, Set.mem_iInter.mpr fun j_sec => ?_⟩
      exact (Sec l j_sec.1.1 j_sec.1.2).hSout_disj_ownNonCov j j_sec.2.symm h1
    · have hNotCar : ctr l j ∉ Qv.swarmClosedTorusCarrier l := by
        intro hCar
        rcases (PG l).hCar_box_dichot j hCar with hIntB | hNotB
        · exact h1 (Or.inr hIntB)
        · exact h3 ⟨hCar, fun hIntC => h1 (Or.inl hIntC), hNotB⟩
      refine ⟨?_, Set.mem_iInter.mpr fun j_sec => ?_⟩
      · rintro (hObs | hBoxes)
        · rcases sub24_extra05_bodyAndNeckSlabObs_subset_split Qv hLift l hObs with hNoCar | hCar
          · have hlt1 : ‖(SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩ : Euc 2)‖ < 1 :=
              (lt_trans (by linarith [(SwarmV5.swarmS1Choice Qv l).half j,
                (SwarmV5.swarmS1Choice Qv l).radiusMax_pos j]) (by norm_num : (1 / 2 : ℝ) < 1))
            exact Set.disjoint_left.mp (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift l)
              ⟨SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩, hlt1, rfl⟩ hNoCar
          · exact hNotCar hCar
        · rcases Set.mem_iUnion.mp hBoxes with ⟨m, hm⟩
          by_cases hml : m = l
          · subst hml
            exact (PG m).hBout_disj_ownExtPunc j hNotCar ((boxSpec m).B_box_sub_B_out hm)
          · exact Set.disjoint_left.mp ((PG m).hBout_disj_forWhit l (Ne.symm hml))
              ((boxSpec m).B_box_sub_B_out hm) ⟨SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩, rfl⟩
      · exact (Sec l j_sec.1.1 j_sec.1.2).hSout_disj_ownNonCov j j_sec.2.symm h1
  have hLocRoom (l : Qv.Q.S.κ) :=
    cdx24P2_exists_localPuncture_open_room (Qv := Qv) l (O_punc l) (hOpunc_open l) (hOpunc_ctr l)
  choose a_loc ρ_loc δ_loc haloc_lt hρloc0 hδloc_pos hLocInOpen using hLocRoom
  -- Step 4: Foreign closed sets `Z_for k` covering all foreign `B_box` and all foreign Case-3 `S_out`
  let Z_for (k : Qv.Q.S.κ) : Set M :=
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (boxSpec m.1).B_box) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ k}, ⋃ j : {j : Fin (SwarmV5.swarmS1Choice Qv m.1).g // IsCase3 m.1 j}, S_out m.1 j)
  have hZfor_cl : ∀ k, IsClosed (Z_for k) := fun k => by
    refine IsClosed.union ?_ ?_
    · exact ((hEx.toFull.cornerChart_lf.comp_injective Subtype.val_injective).subset
        fun m => (boxSpec m.1).B_box_sub_imgBall).isClosed_iUnion fun m => (boxSpec m.1).B_box_isClosed
    · exact ((hEx.toFull.cornerChart_lf.comp_injective Subtype.val_injective).subset
        fun m => Set.iUnion_subset fun j => (Sec m.1 j.1 j.2).hSout_img).isClosed_iUnion
        fun m => isClosed_iUnion_of_finite fun j => (Sec m.1 j.1 j.2).hSout_cl
  have hZfor_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z_for k) := fun k => by
    refine Disjoint.union_right ?_ ?_
    · rw [Set.disjoint_iUnion_right]; intro m
      exact (((PG m.1).hBout_disj_forWhit k m.2.symm).mono_left (boxSpec m.1).B_box_sub_B_out).symm
    · rw [Set.disjoint_iUnion_right]; intro m; rw [Set.disjoint_iUnion_right]; intro j
      exact ((Sec m.1 j.1 j.2).hSout_disj_forWhit k m.2.symm).symm
  have hZfor_col : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z_for k) := fun k => by
    refine Disjoint.union_right ?_ ?_
    · rw [Set.disjoint_iUnion_right]; intro m
      exact (((PG m.1).hBout_disj_collar k).mono_left (boxSpec m.1).B_box_sub_B_out).symm
    · rw [Set.disjoint_iUnion_right]; intro m; rw [Set.disjoint_iUnion_right]; intro j
      exact ((Sec m.1 j.1 j.2).hSout_disj_collar k).symm
  -- Step 5: `Z_extra` closedness, Whitney-core clearance, and outer-collar clearance
  have hZextra_cl : IsClosed Z_extra :=
    (oc.toF3S2.carrierUnion_closed.union probe.hZ_closed).union
      (extra05E_crescentUnion_isClosed Qv hLift hEx.toFull)
  have hZextra_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k => by
    refine Disjoint.union_right (Disjoint.union_right ?_ (probe.hZ_whitney k))
      (extra05E_crescentUnion_disj_whitney Qv hLift k)
    rw [Set.disjoint_iUnion_right]; intro m
    exact Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
      (oc.toF3S2.clean.capB_disj_whitney m k).symm
  have hZextra_col : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k => by
    refine Disjoint.union_right (Disjoint.union_right ?_ (probe.hZ_collar k))
      (extra05E_crescentUnion_disj_collar Qv hLift k)
    rw [Set.disjoint_iUnion_right]; intro m
    exact Disjoint.union_right (oc.toF3S2.clean.capA_disj_outerCollar m k).symm
      (oc.toF3S2.clean.capB_disj_outerCollar m k).symm
  -- Step 6: Build protected two-shell Stage-1 handoff `S1`
  obtain ⟨S1, hClearCL, ha_ge, hρ_le, hδ_le, hZfor_disj, hSphTor, hSphForRet, hSphLoc,
      hLo_clear, hHi_in_out, hPar_notCar⟩ :=
    cdx24_exists_twoShell_stage1_v3 η_fill Qv hLift hEx oc sph₀ ε hε
      (fun l => max (PG l).a_own (a_loc l)) (fun l => min (PG l).ρ_own (ρ_loc l))
      (fun l => max_lt (PG l).haown_lt (haloc_lt l)) (fun l => lt_min (PG l).hρown0 (hρloc0 l))
      (fun l j => min ((PG l).δ_guard j) (δ_loc l j))
      (fun l j => lt_min ((PG l).hδguard0 j) (hδloc_pos l j).1)
      Z_extra hZextra_cl hZextra_whit hZextra_col
      Z_for hZfor_cl hZfor_whit hZfor_col
  have ha_own_ge : ∀ l, (PG l).a_own ≤ S1.B.a l := fun l => (le_max_left _ _).trans (ha_ge l)
  have ha_loc_ge : ∀ l, a_loc l ≤ S1.B.a l := fun l => (le_max_right _ _).trans (ha_ge l)
  have hρ_own_le : ∀ l, (S1.ρ l).1 ≤ (PG l).ρ_own := fun l => (hρ_le l).trans (min_le_left _ _)
  have hρ_loc_le : ∀ l, (S1.ρ l).1 ≤ ρ_loc l := fun l => (hρ_le l).trans (min_le_right _ _)
  have hδ_g_le : ∀ l j, (S1.δ l).1 j ≤ (PG l).δ_guard j := fun l j => (hδ_le l j).trans (min_le_left _ _)
  have hδ_loc_le : ∀ l j, (S1.δ l).1 j ≤ δ_loc l j := fun l j => (hδ_le l j).trans (min_le_right _ _)
  have hBall_in_Opunc : ∀ l (j : Fin (S1.C l).g), s24cPunctureClosedBall S1 l j ⊆ O_punc l j := by
    rintro l j _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact hLocInOpen l (S1.B.a l) (S1.ρ l).1 (ha_loc_ge l) (S1.B.a_room l).2 (S1.ρ l).2.1
      (hρ_loc_le l) j p (hp.trans (hδ_loc_le l j))
  -- Step 7: Upgrade pre-spheres `sph₀` to `S24CRound1SphereOne`
  let sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅ := fun m =>
    (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  -- Step 8: Pass-1 local-fill classification `hClass`
  have hClass : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Sub24Pass1BoxLocalClass Qv hLift S1 boxSpec l j := fun l j _ => by
    have hBsub := hBall_in_Opunc l j
    dsimp only [O_punc] at hBsub
    split_ifs at hBsub with h1 h3
    · exact Sub24Pass1BoxLocalClass.interior_covered
        (hBsub.trans (Set.union_subset_union interior_subset interior_subset))
    · refine Sub24Pass1BoxLocalClass.sector_boundary
        (Sec l j h3).ε_r (Sec l j h3).a (Sec l j h3).b (Sec l j h3).c (Sec l j h3).d (Sec l j h3).D_dir
        (Sec l j h3).hε0 (Sec l j h3).hε16 (Sec l j h3).hD_cl
        (hBsub.trans (Set.inter_subset_left.trans (Sec l j h3).hOsec_sub_Sbox))
        (Sec l j h3).hSout_disj_static ?_
      intro l' j' _ hne hNotCov
      by_cases hll' : l' = l
      · subst hll'
        have hjj' : j ≠ j' := fun h => hne (by rw [h])
        have hB' := hBall_in_Opunc l' j'
        dsimp only [O_punc] at hB'
        have hNotInt1 : ctr l' j' ∉ interior (Qv.swarmClosedTorusCarrier l') ∪ interior (boxSpec l').B_box := by
          intro hInt
          rw [ite_eq_left hInt] at hB'
          exact hNotCov (hB'.trans (Set.union_subset_union interior_subset interior_subset))
        rw [ite_eq_right hNotInt1] at hB'
        have hInAv : s24cPunctureClosedBall S1 l' j' ⊆ OwnSecAvoid l' j' := by
          split_ifs at hB'
          · exact hB'.trans Set.inter_subset_right
          · exact hB'.trans Set.inter_subset_right
        rw [Set.disjoint_right]
        intro y hy hyS
        exact Set.mem_iInter.mp (hInAv hy) ⟨⟨j, h3⟩, hjj'⟩ hyS
      · have hThin_disj := hZfor_disj l'
        have hBall_sub_thin : s24cPunctureClosedBall S1 l' j' ⊆
            ((Qv.Q.S.whitney l').extMap ∘ preparedThinMap (S1.ρ l').1 (S1.B.a l')) ''
              (handleToEuc4 '' Set.univ) := by
          rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
        have hSout_sub_Zfor : S_out l ⟨j, h3⟩ ⊆ Z_for l' := fun _ hx =>
          Or.inr (Set.mem_iUnion.mpr ⟨⟨l, Ne.symm hll'⟩, Set.mem_iUnion.mpr ⟨⟨j, h3⟩, hx⟩⟩)
        exact (hThin_disj.mono hBall_sub_thin hSout_sub_Zfor).symm
    · exact Sub24Pass1BoxLocalClass.exterior
        (Set.disjoint_compl_left.mono_left (hBsub.trans Set.inter_subset_left))
  -- Step 9: Pass-2A guards `G_all`
  let G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l
      (sph l).x_hit.1 (Set.range (sph l).sphere.core) := fun l =>
    { D_nar := (PG l).D_nar
      hNar_sub := (PG l).hDnar_sub
      hNar_punc_dichot := fun j => by
        rcases (PG l).hPunc_dichot j with ⟨hsub, _⟩ | ⟨hdisj, _⟩
        · exact Or.inl ((Metric.closedBall_subset_closedBall (hδ_g_le l j)).trans hsub)
        · exact Or.inr (hdisj.mono_right (Metric.closedBall_subset_closedBall (hδ_g_le l j)))
      B_box := (boxSpec l).B_box
      hBbox_cl := (boxSpec l).B_box_isClosed
      r_nar := (PG l).r_nar
      ε_box := 1 / 2
      hrnar0 := (PG l).hrnar0
      hεbox0 := by norm_num
      hNar_in_box := fun u hu v hv =>
        (PG l).hNar_in_box (S1.B.a l) (S1.ρ l).1 (ha_own_ge l) (S1.B.a_room l).2 (S1.ρ l).2.1
          (hρ_own_le l) u hu v (by linarith)
      hBbox_disj_sph := ((PG l).hBout_disj_sph l).mono_left (boxSpec l).B_box_sub_B_out
      hOutside_Bnar_clear := fun u hu1 _ hunot v =>
        (PG l).hOutside_nar_clear (S1.B.a l) (S1.ρ l).1 (ha_own_ge l) (S1.B.a_room l).2 (S1.ρ l).2.1
          (hρ_own_le l) ((S1.ρ l).2.2.trans (S1.B.base l).ρmax_le)
          ⟨u, mem_closedBall_zero_iff.mpr hu1⟩ hunot v
      hx_not_Bnar := (PG l).hx_not_nar }
  -- Step 10: Pass-2B convex guards `G_base`
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    Set.subset_union_left.trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    Set.subset_union_right.trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra := Set.subset_union_right
  let G_base : ∀ l : Qv.Q.S.κ, Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256))) := fun l =>
    { D_body := (PG l).D_q
      hDsmall := (PG l).hDq_small
      S_w := (PG l).S_w
      hSw_cpt := (PG l).hSw_cpt
      hSw_conv := (PG l).hSw_conv
      hSw_sub := (PG l).hSw_sub
      hPunc_part := fun j => by
        rcases (PG l).hPunc_dichot j with ⟨_, hsub⟩ | ⟨_, hdisj⟩
        · exact Or.inl ((Metric.closedBall_subset_closedBall (hδ_g_le l j)).trans hsub)
        · exact Or.inr (hdisj.mono_left (Metric.closedBall_subset_closedBall (hδ_g_le l j)))
      hPar_disj := fun j hPar =>
        ((PG l).hPar_disj_guard j (hPar_notCar l j hPar)).mono_left
          (Metric.closedBall_subset_closedBall (hδ_g_le l j))
      hBex_miss_sph := by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨_, huSw⟩, hv⟩, rfl⟩, rfl⟩ hS
        have hB := (PG l).hSw_in_box (S1.B.a l) (S1.ρ l).1 (ha_own_ge l) (S1.B.a_room l).2 (S1.ρ l).2.1
          (hρ_own_le l) u huSw v (mem_closedBall_zero_iff.mp hv)
        exact Set.disjoint_left.mp ((PG l).hBout_disj_sph l) ((boxSpec l).B_box_sub_B_out hB) hS
      hBase_avoid := fun u hu1 huret hunot v hK => by
        let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
        have hy_ret : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ l :=
          ⟨handleToEuc4 p_u, ⟨p_u, fun j => (huret j).le, rfl⟩, rfl⟩
        have hS1_for := probe.hForce_retBase S1
          (fun m => (hClearCL.1.1.2.2.2.2.1 m).mono_right hProbe_sub) l
        rcases hK with (((((hW | hCol) | hCap) | hNS) | hCr) | hNar)
        · exact Set.disjoint_left.mp ((S1.B.base l).chartOK (S1.ρ l)).2.2.2.2.2.1 hy_ret hW
        · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
          by_cases hml : m = l
          · subst hml; exact (((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p_u hu1) hm
          · exact (((S1.B.base l).collarOK (S1.ρ l).1 (S1.ρ l).2.1 (S1.ρ l).2.2).2 m (Ne.symm hml) p_u)
              (Set.image_subset_range _ _ hm)
        · rcases Set.mem_iUnion.mp hCap with ⟨m, ⟨pa, hpa⟩ | ⟨pa, hpa⟩⟩
          · exact Set.disjoint_left.mp (hClearCL.1.1.2.2.2.2.1 l) hy_ret (hCar_sub
              (Set.mem_iUnion.mpr ⟨m, Or.inl ⟨pa.1, ((oc.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩))
          · exact Set.disjoint_left.mp (hClearCL.1.1.2.2.2.2.1 l) hy_ret (hCar_sub
              (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨pa.1, ((oc.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩))
        · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
          by_cases hml : m = l
          · subst hml
            exact (PG m).hOutside_sw_clear (S1.B.a m) (S1.ρ m).1 (ha_own_ge m) (S1.B.a_room m).2 (S1.ρ m).2.1
              (hρ_own_le m) ((S1.ρ m).2.2.trans (S1.B.base m).ρmax_le)
              ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hunot v (Or.inr hm)
          · exact Set.disjoint_left.mp hS1_for hy_ret (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inr hm⟩)
        · exact Set.disjoint_left.mp (hClearCL.1.1.2.2.2.2.1 l) hy_ret (hCresc_sub hCr)
        · rcases Set.mem_iUnion.mp hNar with ⟨m, z, hz, hEq⟩
          by_cases hml : m = l
          · subst hml
            exact (PG m).hOutside_sw_clear (S1.B.a m) (S1.ρ m).1 (ha_own_ge m) (S1.B.a_room m).2 (S1.ρ m).2.1
              (hρ_own_le m) ((S1.ρ m).2.2.trans (S1.B.base m).ρmax_le)
              ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hunot v (Or.inl ⟨z, hz, hEq⟩)
          · exact Set.disjoint_left.mp hS1_for hy_ret
              (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inl (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hEq⟩)⟩)
      hx_notS := (PG l).hx_not_sw }
  refine ⟨S1, hClearCL, sph, boxSpec, G_all, G_base, hClass, fun _ => rfl, ?_, ?_, hLo_clear, hHi_in_out⟩
  · intro l m hml
    have hRetSub : S1.B.swarmRetainedBase S1.ρ l ⊆
        ((Qv.Q.S.whitney l).extMap ∘ preparedThinMap (S1.ρ l).1 (S1.B.a l)) ''
          (handleToEuc4 '' Set.univ) := by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
    have hBsub : (boxSpec m).B_box ⊆ Z_for l := fun _ hx =>
      Or.inl (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hx⟩)
    exact ((hZfor_disj l).mono hRetSub hBsub).symm
  · intro l m _
    exact ((PG m).hBout_disj_sph l).mono_left (boxSpec m).B_box_sub_B_out

end ThreePassAssembly

#print axioms cdx24_exists_monotone_threePass_data

end Poincare4DModern.Core
