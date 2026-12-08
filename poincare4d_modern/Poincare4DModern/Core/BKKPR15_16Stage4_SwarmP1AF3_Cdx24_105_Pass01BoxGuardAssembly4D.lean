import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_103_NarrowGuardDisc2D4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_104_Pass0BoxAndSectorPrep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01B_PreStage1Round1Spheres4D

/-!
# Frontier #3 `Sub2.4` Closure — Module 105: Pre-Stage-1 Pass-0 Box & Dual Narrow Guards
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx24_105_Pass01BoxGuardAssembly4D`)

Constructs simultaneously BEFORE Stage-1 handoff `S1` at every corner `l`:
1. Pass-0 Clifford radial box `boxSpec : Sub24Pass0BoxSpec Qv oc.toF3S2.clean.carrierUnion l`
   with `cdx24Dir0 ∈ boxSpec.D_dir`, avoiding all static obstacles, pre-spheres, foreign Whitney
   cores, all outer collars, and all own exterior puncture centers, AND cleanly separating
   every own carrier puncture center into `interior boxSpec.B_box` or `∉ boxSpec.B_box`;
2. Smooth narrow guard disc `D_nar : EmbeddedDisc2D` (for Pass 2A) and compact convex guard
   `S_w ⊆ D_q` (for Pass 2B), simultaneously achieving exact puncture dichotomy, mapping into
   `boxSpec.B_box`, and band/thinning clearance outside `D_nar` and `D_q.φ '' S_w`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma cdx24_forWhitCores_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) :
    IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, Set.range (Qv.Q.S.whitney m.1).core) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact ((Qv.Q.S.whitney_lf.subset fun m => (Qv.Q.S.whitney m).range_core_subset).comp_injective
    Subtype.val_injective).isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.whitney m.1).core.continuous).isClosed

lemma cdx24_allOuterCollars_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAnn_cpt : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnn_cpt
  exact Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
    (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed

private lemma cdx24_ownNarrowOrNeck_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) :
    IsClosed (((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) := by
  have hNar_cl : IsClosed ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) :=
    ((isCompact_sub24ModelNarrowClosedShellC (1 / 256)).image_of_continuousOn
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
        fun _ hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hz.1)))).isClosed
  have hNS_cl : IsClosed (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) := by
    unfold SwarmV5.swarmRound2ModelExactNeckAndSlab
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hCN_cpt : IsCompact swarmContractionNeck :=
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        continuous_subtype_val).abs continuous_const).isCompact
    have hNeck_cpt : IsCompact ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) :=
      hCN_cpt.image_of_continuousOn
        (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).comp
          ((contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
            (continuous_subtype_val.prodMk continuous_const)).continuousOn fun u hu =>
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelExactNeck_fst_snd hu).2.2.2.2.2))
    have hSlab_cpt : IsCompact ((Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) := by
      have hP_cpt : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
        ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
          (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact
      exact (hP_cpt.image swarmModelMeridianB.framing.continuous).image_of_continuousOn
        (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
          fun _ hz => by
            rcases hz with ⟨p, _, rfl⟩
            exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)))
    exact hNeck_cpt.isClosed.union hSlab_cpt.isClosed
  exact hNar_cl.union hNS_cl

private lemma cdx24_ownNarrowOrNeck_disj_collar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap)
      (((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l) := by
  rw [Set.disjoint_left]
  rintro y hy (⟨z, hz, rfl⟩ | (hNeck | ⟨z, ⟨p, hp, rfl⟩, rfl⟩))
  · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l l)
      (s24cParTorusShell_sub_carrier Qv hLift l ⟨z, hz.1, rfl⟩) hy
  · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l l)
      (sub24_exactNeck_subset_carrier Qv hLift l hNeck) hy
  · let MB0 := Qv.capSmooth l (extra05_capBIdx Qv l)
    have hcol : ∀ q : StandardHandle, (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
        MB0.disc.framing q = (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing q) :=
      fun q hq => by dsimp only [MB0]; rw [Qv.capSmooth_eq]; exact Qv.capB_matches_model_collar l q hq
    exact Set.disjoint_left.mp (SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv l MB0 hcol)
      ⟨p, hp.1, hcol p hp.1⟩ (Or.inl (Set.mem_iUnion.mpr ⟨l, hy⟩))

lemma cdx24_carrier_open_lt_cliffR0
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) {z : Euc4} (hz : cliffRhoSq z < cliffR0 ^ 2) :
    (Qv.Q.cornerChart l).chart.scaledEmbed z ∈ interior (Qv.swarmClosedTorusCarrier l) := by
  let W : Set Euc4 := {w : Euc4 | cliffRhoSq w < cliffR0 ^ 2} ∩ Metric.ball (0 : Euc4) 4
  have hW_open : IsOpen W := (isOpen_lt continuous_cliffRhoSq continuous_const).inter Metric.isOpen_ball
  have hW_img_open : IsOpen ((Qv.Q.cornerChart l).chart.scaledEmbed '' W) :=
    isOpen_scaledEmbed_image (Qv.Q.cornerChart l).scale_four hW_open inter_subset_right
  have hW_sub : (Qv.Q.cornerChart l).chart.scaledEmbed '' W ⊆ Qv.swarmClosedTorusCarrier l := by
    rw [sub24_swarmClosedTorusCarrier_eq_cliffRhoSq_le Qv hLift l]
    rintro _ ⟨w, ⟨hw, _⟩, rfl⟩
    have hw' : cliffRhoSq w < cliffR0 ^ 2 := hw
    exact ⟨w, hw'.le, rfl⟩
  have hz4 : z ∈ Metric.ball (0 : Euc4) 4 :=
    Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.le).2.2.2.2
  exact interior_maximal hW_sub hW_img_open ⟨z, ⟨hz, hz4⟩, rfl⟩

end Helpers

/-! ## Pre-Stage-1 Pass-0 Box & Dual Guards (`D_nar` + `S_w`) at Corner `l` -/

section CornerBoxAndGuards

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Pre-Stage-1 Pass-0 box and dual narrow guards (`D_nar` for Pass 2A + convex `S_w` for Pass 2B)
at corner `l`. -/
structure Cdx24PreCornerGuards
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (Z_bdry : Set M)
    (S_core : Qv.Q.S.κ → Set M)
    (x_hit : Euc 2)
    (l : Qv.Q.S.κ) : Type where
  boxSpec : Sub24Pass0BoxSpec Qv Z_bdry l
  hDir0_mem : cdx24Dir0 ∈ boxSpec.D_dir
  hBout_disj_sph : ∀ m : Qv.Q.S.κ, Disjoint boxSpec.B_out (S_core m)
  hBout_disj_forWhit : ∀ m : Qv.Q.S.κ, m ≠ l → Disjoint boxSpec.B_out (Set.range (Qv.Q.S.whitney m).core)
  hBout_disj_collar : ∀ m : Qv.Q.S.κ, Disjoint boxSpec.B_out (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hBout_disj_ownExtPunc : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ Qv.swarmClosedTorusCarrier l →
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ boxSpec.B_out
  hCar_box_dichot : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ Qv.swarmClosedTorusCarrier l →
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ interior boxSpec.B_box ∨
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ boxSpec.B_box
  D_q : EmbeddedDisc2D
  hDq_small : D_q.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16)
  hDq_cov : ∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
    x.1 ∈ D_q.openImg ∧ ‖D_q.φ_inv x.1‖ ^ 2 ≤ 25 / 128
  hDq_chart : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
    discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) = (Qv.Q.cornerChart l).chart.scaledEmbed (cdx24P2QuarterModel u)
  D_nar : EmbeddedDisc2D
  hDnar_sub : D_nar.disc ⊆ OpenD2
  S_w : Set (Euc 2)
  hSw_cpt : IsCompact S_w
  hSw_conv : Convex ℝ S_w
  hSw_sub : S_w ⊆ Metric.closedBall (0 : Euc 2) (1 / 2)
  hx_not_nar : x_hit ∉ D_nar.disc
  hx_not_sw : x_hit ∉ D_q.φ '' S_w
  r_nar : ℝ
  hrnar0 : 0 < r_nar
  a_own : ℝ
  haown_lt : a_own < 1 / 2
  ρ_own : ℝ
  hρown0 : 0 < ρ_own
  δ_guard : Fin (SwarmV5.swarmS1Choice Qv l).g → ℝ
  hδguard0 : ∀ j, 0 < δ_guard j
  hPunc_dichot : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_guard j) ⊆ D_nar.disc ∧
      Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_guard j) ⊆ D_q.φ '' S_w) ∨
    (Disjoint D_nar.disc (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_guard j)) ∧
      Disjoint (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_guard j)) (D_q.φ '' S_w))
  hPar_disj_guard : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
    (Qv.Q.S.whitney l).core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ Qv.swarmClosedTorusCarrier l →
    Disjoint (Metric.closedBall ((SwarmV5.swarmS1Choice Qv l).u j) (δ_guard j)) (D_q.φ '' S_w)
  hNar_in_box : ∀ (a ρ : ℝ), a_own ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_own →
    ∀ u : Euc 2, Metric.infDist u D_nar.disc ≤ 2 * r_nar →
    ∀ v : Euc 2, ‖v‖ ≤ 2 →
      (Qv.Q.S.whitney l).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u, v))) ∈ boxSpec.B_box
  hSw_in_box : ∀ (a ρ : ℝ), a_own ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_own →
    ∀ u ∈ D_q.φ '' S_w, ∀ v : Euc 2, ‖v‖ ≤ 1 →
      (Qv.Q.S.whitney l).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u, v))) ∈ boxSpec.B_box
  hOutside_nar_clear : ∀ (a ρ : ℝ), a_own ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_own → ρ ≤ 1 →
    ∀ (u : ClosedD2), u.1 ∉ D_nar.disc → ∀ (v : ClosedD2),
      (Qv.Q.S.whitney l).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u.1, v.1))) ∉
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l
  hOutside_sw_clear : ∀ (a ρ : ℝ), a_own ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_own → ρ ≤ 1 →
    ∀ (u : ClosedD2), u.1 ∉ D_q.φ '' S_w → ∀ (v : ClosedD2),
      (Qv.Q.S.whitney l).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u.1, v.1))) ∉
        ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24ModelNarrowClosedShellC (1 / 256)) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l

set_option maxHeartbeats 1800000 in
/-- Unconditional pre-Stage-1 construction of `Cdx24PreCornerGuards` at any corner `l`. -/
theorem cdx24_exists_preCornerGuards
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (l : Qv.Q.S.κ) :
    Nonempty (Cdx24PreCornerGuards Qv hLift oc.toF3S2.clean.carrierUnion
      (fun m => Set.range (sph₀ m).sphere.core) (sph₀ l).x_hit.1 l) := by
  classical
  obtain ⟨D_q, hDq_small, _hDq_zero, hDq_cov, hDq_chart⟩ := hEx.body_quarter_chart l
  let C_l := (Qv.Q.cornerChart l).chart
  have hR4 := (Qv.Q.cornerChart l).scale_four
  let W_l := Qv.Q.S.whitney l
  let G₀ : Set (Euc 2) := D_q.φ '' cdx24P2ConvexQuarterGuard
  -- Step 1: Compactness of `cdx24ModelQuarterSlab` avoiding static obstacles, pre-spheres, foreign cores, collars, and own exterior punctures
  let Z_extPunc : Set M :=
    (fun j : Fin (SwarmV5.swarmS1Choice Qv l).g => W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩)) ''
      {j : Fin (SwarmV5.swarmS1Choice Qv l).g |
        W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ Qv.swarmClosedTorusCarrier l}
  have hZextPunc_cl : IsClosed Z_extPunc := ((Set.toFinite _).image _).isClosed
  let Bad_l : Set M :=
    sub24BodyNeckObsWithoutCarrier Qv l ∪
    oc.toF3S2.clean.carrierUnion ∪
    (⋃ m : Qv.Q.S.κ, Set.range (sph₀ m).sphere.core) ∪
    (⋃ m : {m : Qv.Q.S.κ // m ≠ l}, Set.range (Qv.Q.S.whitney m.1).core) ∪
    (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
    Z_extPunc
  have hBad_cl : IsClosed Bad_l :=
    (((((sub24_bodyNeckObsWithoutCarrier_isClosed Qv hLift hEx.toFull.cornerChart_lf l).union
      oc.toF3S2.carrierUnion_closed).union
      (sub24Prot_preSphereCoreUnion_isClosed Qv hLift hEx.toFull oc sph₀)).union
      (cdx24_forWhitCores_isClosed Qv l)).union
      (cdx24_allOuterCollars_isClosed Qv)).union
      hZextPunc_cl
  have hSlab_in_ball4 : cdx24ModelQuarterSlab ⊆ Metric.ball (0 : Euc4) 4 := by
    rintro _ ⟨u, hu, rfl⟩
    exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 (cdx24ModelQuarterSlab_subset_narrowShell ⟨u, hu, rfl⟩).1)
  have hSlab_disj_Bad : Disjoint (C_l.scaledEmbed '' cdx24ModelQuarterSlab) Bad_l := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ (((((hObs | hCar) | hSph) | hForW) | hCol) | hExtP)
    · have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by nlinarith [hu.1, norm_nonneg u])
      have hlt1 : ‖D_q.φ u‖ < 1 := (mem_ball_zero_iff.mp (hDq_small (D_q.maps_to ▸ ⟨u, hu2, rfl⟩))).trans (by norm_num)
      let x_u : ClosedD2 := ⟨D_q.φ u, mem_closedBall_zero_iff.mpr hlt1.le⟩
      have hEq : W_l.core x_u = C_l.scaledEmbed (cdx24P2QuarterModel u) := by
        rw [← discCoreMap4D_eq_core W_l x_u]; exact hDq_chart u hu2
      exact Set.disjoint_left.mp (sub24_bodyNeckObsWithoutCarrier_disj_whitney_open Qv hLift l)
        ⟨x_u, hlt1, hEq⟩ hObs
    · have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by nlinarith [hu.1, norm_nonneg u])
      have hlt1 : ‖D_q.φ u‖ < 1 := (mem_ball_zero_iff.mp (hDq_small (D_q.maps_to ▸ ⟨u, hu2, rfl⟩))).trans (by norm_num)
      let x_u : ClosedD2 := ⟨D_q.φ u, mem_closedBall_zero_iff.mpr hlt1.le⟩
      have hEq : W_l.core x_u = C_l.scaledEmbed (cdx24P2QuarterModel u) := by
        rw [← discCoreMap4D_eq_core W_l x_u]; exact hDq_chart u hu2
      rcases Set.mem_iUnion.mp hCar with ⟨m, hmA | hmB⟩
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_whitney m l) hmA ⟨x_u, hEq⟩
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_whitney m l) hmB ⟨x_u, hEq⟩
    · rcases Set.mem_iUnion.mp hSph with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph₀ m).clear_parTorusShell l) hm
        ⟨cdx24P2QuarterModel u, (cdx24ModelQuarterSlab_subset_narrowShell ⟨u, hu, rfl⟩).1, rfl⟩
    · rcases Set.mem_iUnion.mp hForW with ⟨⟨m, hml⟩, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear l m hml.symm)
        (s24cParTorusShell_sub_carrier Qv hLift l
          ⟨cdx24P2QuarterModel u, (cdx24ModelQuarterSlab_subset_narrowShell ⟨u, hu, rfl⟩).1, rfl⟩) hm
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear l m)
        (s24cParTorusShell_sub_carrier Qv hLift l
          ⟨cdx24P2QuarterModel u, (cdx24ModelQuarterSlab_subset_narrowShell ⟨u, hu, rfl⟩).1, rfl⟩) hm
    · rcases hExtP with ⟨j, hjNot, hEq⟩
      dsimp only at hEq
      apply hjNot; rw [hEq]
      exact s24cParTorusShell_sub_carrier Qv hLift l
        ⟨cdx24P2QuarterModel u, (cdx24ModelQuarterSlab_subset_narrowShell ⟨u, hu, rfl⟩).1, rfl⟩
  let U_m : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ C_l.scaledEmbed ⁻¹' Bad_lᶜ
  have hUm_open : IsOpen U_m :=
    ((C_l.scaledEmbed_continuousOn hR4.le).mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball hBad_cl.isOpen_compl
  obtain ⟨η_m, hηm0, hηm_sub⟩ := isCompact_cdx24ModelQuarterSlab.exists_thickening_subset_open hUm_open
    fun z hz => ⟨hSlab_in_ball4 hz, fun hB => Set.disjoint_left.mp hSlab_disj_Bad ⟨z, hz, rfl⟩ hB⟩
  obtain ⟨ε_r, η_y0, η_dir, hεr0, hεr16, hηy0_pos, hηd0, hRadOut_sub0⟩ := cdx24_radBoxOut_subset_thickening_M hηm0
  -- Shrink `η_y ≤ η_y0` to keep non-slab own carrier punctures strictly outside `B_box`
  let valY (j : Fin (SwarmV5.swarmS1Choice Qv l).g) : ℝ :=
    if _h : W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ Qv.swarmClosedTorusCarrier l ∧
            W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ C_l.scaledEmbed '' cdx24ModelQuarterSlab then
      let u := D_q.φ_inv (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩).1
      if (1 / 20 : ℝ) * (u 0 - u 1) < 0 then -((1 / 20 : ℝ) * (u 0 - u 1)) / 2
      else ((1 / 20 : ℝ) * (u 0 - u 1) - 1 / 256) / 2
    else η_y0
  have hvalY_pos' : ∀ j, 0 < valY j := fun j => by
    dsimp only [valY]
    by_cases h : W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ Qv.swarmClosedTorusCarrier l ∧
        W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ C_l.scaledEmbed '' cdx24ModelQuarterSlab
    · rw [dite_eq_left h]
      let u := D_q.φ_inv (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩).1
      by_cases hneg : (1 / 20 : ℝ) * (u 0 - u 1) < 0
      · rw [ite_eq_left hneg]; linarith
      · rw [ite_eq_right hneg]; push Not at hneg
        obtain ⟨hOp, hu_le⟩ := hDq_cov (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) h.1
        have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by nlinarith [hu_le, norm_nonneg u])
        have hEq : W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) = C_l.scaledEmbed (cdx24P2QuarterModel u) := by
          rw [← discCoreMap4D_eq_core W_l, ← D_q.right_inv _ hOp]; exact hDq_chart u hu2
        have hNotG : u ∉ cdx24P2ConvexQuarterGuard := fun hG =>
          h.2 ⟨cdx24P2QuarterModel u, ⟨u, hG, rfl⟩, hEq.symm⟩
        have hgt : 5 / 64 < u 0 - u 1 := by
          by_contra hle; push Not at hle; exact hNotG ⟨hu_le, by linarith, hle⟩
        linarith
    · rw [dite_eq_right h]; exact hηy0_pos
  have hne_fin : (Finset.univ : Finset (Fin (SwarmV5.swarmS1Choice Qv l).g)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (SwarmV5.swarmS1Choice Qv l).hg⟩, Finset.mem_univ _⟩
  let η_y : ℝ := min η_y0 (Finset.univ.inf' hne_fin valY)
  have hηy0 : 0 < η_y := lt_min hηy0_pos ((Finset.lt_inf'_iff hne_fin).mpr fun j _ => hvalY_pos' j)
  have hηy_le0 : η_y ≤ η_y0 := min_le_left _ _
  have hηy_le_val : ∀ j, η_y ≤ valY j := fun j =>
    (min_le_right _ _).trans (Finset.inf'_le valY (Finset.mem_univ j))
  have hRadOut_sub : sub24CliffordRadBoxOut ε_r (-η_y) (1 / 256 + η_y) (Metric.closedBall cdx24Dir0 η_dir) ⊆
      Metric.thickening η_m cdx24ModelQuarterSlab := fun z hz => by
    apply hRadOut_sub0
    have hlam0 : 0 < (cliffR0 + 2 * ε_r) / cliffR0 := div_pos (by linarith [cliffR0_pos, hεr0]) cliffR0_pos
    exact ⟨hz.1, by nlinarith [hz.2.1], by nlinarith [hz.2.2.1], hz.2.2.2⟩
  have hBout_disj_Bad : Disjoint
      (C_l.scaledEmbed '' sub24CliffordRadBoxOut ε_r (-η_y) (1 / 256 + η_y) (Metric.closedBall cdx24Dir0 η_dir))
      Bad_l := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hB
    exact (hηm_sub (hRadOut_sub hz)).2 hB
  let boxSpec : Sub24Pass0BoxSpec Qv oc.toF3S2.clean.carrierUnion l := {
    ε_r := ε_r
    y_lo := -η_y
    y_hi := 1 / 256 + η_y
    D_dir := Metric.closedBall cdx24Dir0 η_dir
    hε0 := hεr0
    hε16 := hεr16
    hylo := by linarith
    hyhi := by linarith
    hD_cl := Metric.isClosed_closedBall
    hBout_disj_static := hBout_disj_Bad.mono_right (fun _ h =>
      Or.inl (Or.inl (Or.inl (Or.inl h)))) }
  obtain ⟨O_box, hObox_open, hSlab_Obox, hObox_Bbox⟩ :=
    cdx24_radBox_exists_openCore C_l hR4 hεr0 hεr16 hηy0 hηd0
  have hCar_box_dichot : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
      W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ Qv.swarmClosedTorusCarrier l →
      W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ interior boxSpec.B_box ∨
      W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∉ boxSpec.B_box := fun j hCar => by
    by_cases hSl : W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) ∈ C_l.scaledEmbed '' cdx24ModelQuarterSlab
    · exact Or.inl (interior_maximal hObox_Bbox hObox_open (hSlab_Obox hSl))
    · refine Or.inr fun hB => ?_
      rcases hB with ⟨z, hz, hzeq⟩
      obtain ⟨hOp, hu_le⟩ := hDq_cov (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) hCar
      let u := D_q.φ_inv (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩).1
      have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by nlinarith [hu_le, norm_nonneg u])
      have hEq : W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) = C_l.scaledEmbed (cdx24P2QuarterModel u) := by
        rw [← discCoreMap4D_eq_core W_l, ← D_q.right_inv _ hOp]; exact hDq_chart u hu2
      have hmu4 : cdx24P2QuarterModel u ∈ Metric.closedBall (0 : Euc4) 4 := by
        have hr : cliffRhoSq (cdx24P2QuarterModel u) ≤ cliffR0 ^ 2 := by
          rw [cdx24_quarterModel_cliffRhoSq (mem_ball_zero_iff.mp hu2), cliffR0_sq]; nlinarith
        exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hr).2.2.2.2)
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (sub24_cliffordRadBox_subset_ball2 (by linarith [cliffR0_pos, hεr0]) (by linarith [hεr0, hεr16]) hz))
      have hz_eq : z = cdx24P2QuarterModel u :=
        C_l.scaledEmbed_injOn hR4.le hz4 hmu4 (hzeq.trans hEq)
      rw [hz_eq] at hz
      obtain ⟨hF, hS⟩ := cdx24P2_quarterModel_norms (mem_ball_zero_iff.mp hu2)
      have hdiff : ‖euc4FstCLM (cdx24P2QuarterModel u)‖ - ‖euc4SndCLM (cdx24P2QuarterModel u)‖ =
          (1 / 20 : ℝ) * (u 0 - u 1) := by rw [hF, hS]; ring
      have hlo : -η_y ≤ (1 / 20 : ℝ) * (u 0 - u 1) := by rw [← hdiff]; exact hz.2.1
      have hhi : (1 / 20 : ℝ) * (u 0 - u 1) ≤ 1 / 256 + η_y := by rw [← hdiff]; exact hz.2.2.1
      have hval := hηy_le_val j
      dsimp only [valY] at hval
      rw [dite_eq_left ⟨hCar, hSl⟩] at hval
      by_cases hneg : (1 / 20 : ℝ) * (u 0 - u 1) < 0
      · rw [ite_eq_left hneg] at hval; linarith
      · rw [ite_eq_right hneg] at hval; push Not at hneg
        have hNotG : u ∉ cdx24P2ConvexQuarterGuard := fun hG =>
          hSl ⟨cdx24P2QuarterModel u, ⟨u, hG, rfl⟩, hEq.symm⟩
        have hgt : 5 / 64 < u 0 - u 1 := by
          by_contra hle; push Not at hle; exact hNotG ⟨hu_le, by linarith, hle⟩
        linarith
  -- Step 2: Construct `D_nar` and `S_w` inside `D_q` avoiding `x_hit` and non-`G₀` puncture centers, mapping into `O_box`
  let c_l := (SwarmV5.swarmS1Choice Qv l).u
  let Z_fin : Set (Euc 2) := {(sph₀ l).x_hit.1} ∪ (Set.range c_l \ G₀)
  have hZfin_cl : IsClosed Z_fin :=
    ((Set.finite_singleton _).union ((Set.finite_range c_l).subset Set.sdiff_subset)).isClosed
  have hWcore_cont : Continuous (discCoreMap4D W_l) :=
    W_l.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  let V_disc : Set (Euc 2) :=
    Metric.ball (0 : Euc 2) 1 ∩ D_q.φ ⁻¹' (Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W_l ⁻¹' O_box) ∩ Z_finᶜ)
  have hVdisc_open : IsOpen V_disc :=
    (D_q.cd_φ.continuousOn.mono (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))).isOpen_inter_preimage
      Metric.isOpen_ball ((Metric.isOpen_ball.inter (hObox_open.preimage hWcore_cont)).inter hZfin_cl.isOpen_compl)
  have hGuard_sub_Vdisc : cdx24P2ConvexQuarterGuard ⊆ V_disc := fun u hu => by
    have hu1 : ‖u‖ < 1 := by nlinarith [hu.1, norm_nonneg u]
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by linarith)
    refine ⟨mem_ball_zero_iff.mpr hu1, ⟨hDq_small (D_q.maps_to ▸ ⟨u, hu2, rfl⟩), ?_⟩, ?_⟩
    · change discCoreMap4D W_l (D_q.φ u) ∈ O_box
      rw [hDq_chart u hu2]
      exact hSlab_Obox ⟨cdx24P2QuarterModel u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro (hh | hne)
      · have hHit : D_q.φ u = (sph₀ l).x_hit.1 := Set.mem_singleton_iff.mp hh
        have hEq : W_l.core (sph₀ l).x_hit = C_l.scaledEmbed (cdx24P2QuarterModel u) := by
          rw [← discCoreMap4D_eq_core W_l (sph₀ l).x_hit, ← hHit]; exact hDq_chart u hu2
        exact (sph₀ l).x_hit_not_mem_narrowShell
          (Set.mem_iUnion.mpr ⟨l, cdx24P2QuarterModel u,
            cdx24ModelQuarterSlab_subset_narrowShell ⟨u, hu, rfl⟩, hEq.symm⟩)
      · exact hne.2 ⟨u, hu, rfl⟩
  obtain ⟨δ_v, hδv0, hδv_sub⟩ :=
    cdx24P2_convexQuarterGuard_compact.exists_thickening_subset_open hVdisc_open hGuard_sub_Vdisc
  let ε_nar : ℝ := min (1 / 16 : ℝ) (δ_v / 4)
  have hεnar0 : 0 < ε_nar := lt_min (by norm_num) (by positivity)
  have hεnar16 : ε_nar ≤ 1 / 16 := min_le_left _ _
  let D_slab : EmbeddedDisc2D := cdx24QuarterSlabDisc ε_nar hεnar0 hεnar16
  have hDslab_b2 : D_slab.openImg ⊆ Metric.ball (0 : Euc 2) 2 :=
    (cdx24_quarterSlabDisc_openImg_subset_ball1 hεnar0 hεnar16).trans (Metric.ball_subset_ball (by norm_num))
  let D_nar : EmbeddedDisc2D := cdx24ComposeEmbeddedDisc2D D_q D_slab hDslab_b2
  have hDslab_V : D_slab.disc ⊆ V_disc :=
    (cdx24_quarterSlabDisc_disc_subset hεnar0 hεnar16).trans
      ((cdx24_quarterSlab_subset_thickening hεnar0 (by linarith [min_le_right (1 / 16 : ℝ) (δ_v / 4)])).trans hδv_sub)
  have hDnar_sub716 : D_nar.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) := by
    rw [cdx24_composeEmbeddedDisc2D_disc]; rintro _ ⟨u, hu, rfl⟩; exact (hDslab_V hu).2.1.1
  have hDnar_sub_Obox : ∀ u ∈ D_nar.disc, discCoreMap4D W_l u ∈ O_box := by
    rw [cdx24_composeEmbeddedDisc2D_disc]; rintro _ ⟨u, hu, rfl⟩; exact (hDslab_V hu).2.1.2
  have hDnar_disj_Zfin : Disjoint D_nar.disc Z_fin := by
    rw [cdx24_composeEmbeddedDisc2D_disc, Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hz; exact (hDslab_V hu).2.2 hz
  have hG0_in_int_nar : G₀ ⊆ interior D_nar.disc :=
    (Set.image_mono (cdx24_quarterSlabDisc_guard_subset_interior hεnar0 hεnar16)).trans
      (cdx24_composeEmbeddedDisc2D_interior_subset D_q D_slab hDslab_b2)
  let d_sw : ℝ := min (1 / 32 : ℝ) (δ_v / 2)
  have hdsw0 : 0 < d_sw := lt_min (by norm_num) (by positivity)
  let S_w : Set (Euc 2) := Metric.cthickening d_sw cdx24P2ConvexQuarterGuard
  have hSw_cpt : IsCompact S_w := cdx24P2_convexQuarterGuard_compact.cthickening
  have hSw_conv : Convex ℝ S_w := cdx24P2_convexQuarterGuard_convex.cthickening d_sw
  have hSw_V : S_w ⊆ V_disc :=
    (Metric.cthickening_subset_thickening' hδv0 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδv0)) _).trans hδv_sub
  have hSw_sub_half : S_w ⊆ Metric.closedBall (0 : Euc 2) (1 / 2) := by
    intro x hx
    dsimp only [S_w] at hx
    rw [cdx24P2_convexQuarterGuard_compact.cthickening_eq_biUnion_closedBall hdsw0.le] at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨u, hu, hxu⟩
    have hu' : ‖u‖ ≤ 15 / 32 := by nlinarith [hu.1, norm_nonneg u]
    have hd' : ‖x - u‖ ≤ d_sw := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxu
    have htri := norm_add_le (x - u) u; rw [sub_add_cancel] at htri
    rw [mem_closedBall_zero_iff]; linarith [min_le_left (1 / 32 : ℝ) (δ_v / 2)]
  have hSw_b2 : S_w ⊆ Metric.ball (0 : Euc 2) 2 :=
    hSw_sub_half.trans (Metric.closedBall_subset_ball (by norm_num))
  let B_sw : Set (Euc 2) := D_q.φ '' S_w
  have hBsw_cpt : IsCompact B_sw := hSw_cpt.image_of_continuousOn (D_q.cd_φ.continuousOn.mono hSw_b2)
  have hBsw_sub716 : B_sw ⊆ Metric.ball (0 : Euc 2) (7 / 16) := by
    rintro _ ⟨u, hu, rfl⟩; exact (hSw_V hu).2.1.1
  have hBsw_sub_Obox : ∀ u ∈ B_sw, discCoreMap4D W_l u ∈ O_box := by
    rintro _ ⟨u, hu, rfl⟩; exact (hSw_V hu).2.1.2
  have hBsw_disj_Zfin : Disjoint B_sw Z_fin := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hz; exact (hSw_V hu).2.2 hz
  have hG0_in_int_sw : G₀ ⊆ interior B_sw := by
    let T_sw := Metric.thickening d_sw cdx24P2ConvexQuarterGuard
    have hT_sub_Sw : T_sw ⊆ S_w := Metric.thickening_subset_cthickening _ _
    have hT_open : IsOpen (D_q.φ '' T_sw) := by
      have hEq : D_q.φ '' T_sw = D_q.openImg ∩ D_q.φ_inv ⁻¹' T_sw := by
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩
          have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := hSw_b2 (hT_sub_Sw hu)
          exact ⟨D_q.maps_to ▸ ⟨u, hu2, rfl⟩, by rw [Set.mem_preimage, D_q.left_inv u hu2]; exact hu⟩
        · rintro ⟨hy, hy'⟩; exact ⟨D_q.φ_inv y, hy', D_q.right_inv y hy⟩
      rw [hEq]
      exact D_q.cd_inv.continuousOn.isOpen_inter_preimage D_q.isOpen_img Metric.isOpen_thickening
    exact (Set.image_mono (Metric.self_subset_thickening hdsw0 _)).trans
      (interior_maximal (Set.image_mono hT_sub_Sw) hT_open)
  -- Step 3: Puncture dichotomy caps `δ_guard`
  have hDnar_cpt : IsCompact D_nar.disc :=
    (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (D_nar.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))
  have hδg_ex (j : Fin (SwarmV5.swarmS1Choice Qv l).g) : ∃ δ : ℝ, 0 < δ ∧
      ((Metric.closedBall (c_l j) δ ⊆ D_nar.disc ∧ Metric.closedBall (c_l j) δ ⊆ B_sw) ∨
       (Disjoint D_nar.disc (Metric.closedBall (c_l j) δ) ∧ Disjoint (Metric.closedBall (c_l j) δ) B_sw)) := by
    by_cases hj : c_l j ∈ G₀
    · have hmem : c_l j ∈ interior D_nar.disc ∩ interior B_sw := ⟨hG0_in_int_nar hj, hG0_in_int_sw hj⟩
      obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_interior) _ hmem
      refine ⟨e / 2, half_pos he, Or.inl ⟨?_, ?_⟩⟩
      · exact ((Metric.closedBall_subset_ball (half_lt_self he)).trans hsub).trans (inter_subset_left.trans interior_subset)
      · exact ((Metric.closedBall_subset_ball (half_lt_self he)).trans hsub).trans (inter_subset_right.trans interior_subset)
    · have hnot : c_l j ∉ D_nar.disc ∪ B_sw := by
        rintro (h1 | h2)
        · exact Set.disjoint_left.mp hDnar_disj_Zfin h1 (Or.inr ⟨⟨j, rfl⟩, hj⟩)
        · exact Set.disjoint_left.mp hBsw_disj_Zfin h2 (Or.inr ⟨⟨j, rfl⟩, hj⟩)
      obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp (hDnar_cpt.isClosed.union hBsw_cpt.isClosed).isOpen_compl _ hnot
      refine ⟨e / 2, half_pos he, Or.inr ⟨?_, ?_⟩⟩
      · rw [Set.disjoint_right]; intro y hy h1
        exact hsub (Metric.closedBall_subset_ball (half_lt_self he) hy) (Or.inl h1)
      · rw [Set.disjoint_left]; intro y hy h2
        exact hsub (Metric.closedBall_subset_ball (half_lt_self he) hy) (Or.inr h2)
  choose δ_guard hδguard0 hPunc_dichot using hδg_ex
  -- Step 4: `r_nar` and thinning room `ρ_box` mapping thickened `D_nar.disc` and `B_sw` into `O_box`
  obtain ⟨r_u, hru0, hru_sub⟩ := hDnar_cpt.exists_thickening_subset_open
    (Metric.isOpen_ball.inter (hObox_open.preimage hWcore_cont))
    fun u hu => ⟨hDnar_sub716 hu, hDnar_sub_Obox u hu⟩
  let r_nar : ℝ := r_u / 4
  have hrnar0 : 0 < r_nar := by positivity
  let K_u : Set (Euc 2) := Metric.cthickening (2 * r_nar) D_nar.disc ∪ B_sw
  have hKu_cpt : IsCompact K_u := hDnar_cpt.cthickening.union hBsw_cpt
  have hKu_sub716 : K_u ⊆ Metric.ball (0 : Euc 2) (7 / 16) := by
    rintro u (h1 | h2)
    · exact (hru_sub (Metric.cthickening_subset_thickening' hru0 (by dsimp only [r_nar]; linarith) _ h1)).1
    · exact hBsw_sub716 h2
  have hKu_Obox : ∀ u ∈ K_u, discCoreMap4D W_l u ∈ O_box := by
    rintro u (h1 | h2)
    · exact (hru_sub (Metric.cthickening_subset_thickening' hru0 (by dsimp only [r_nar]; linarith) _ h1)).2
    · exact hBsw_sub_Obox u h2
  have hg_cont : Continuous (fun p : Euc 2 × Euc 2 => W_l.extMap (euc2ProdToEuc4 p)) :=
    W_l.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
  obtain ⟨η_box, hηbox0, hηbox_sub⟩ := (hKu_cpt.prod (isCompact_singleton (x := (0 : Euc 2)))).exists_thickening_subset_open
    (hObox_open.preimage hg_cont) (by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hv0 : v = 0 := Set.mem_singleton_iff.mp hv
      subst hv0; exact hKu_Obox u hu)
  -- Step 5: Band & thinning room outside `interior D_nar.disc ∩ interior B_sw` avoiding own narrow shell & exactNeckAndSlab
  obtain ⟨a_k, ρ_k, hak_lt, hρk0, hAvoid_own⟩ :=
    cdx24P2_exists_band_and_thin_avoids_on_closed Qv l
      ((isOpen_interior.inter isOpen_interior).isClosed_compl.preimage continuous_subtype_val)
      (cdx24_ownNarrowOrNeck_isClosed Qv l)
      (by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hmem
        have hxG := (cdx24_core_mem_ownNarrowOrNeck_iff hLift l D_q (fun y hy => (hDq_cov y hy).1) hDq_chart x).mp hmem
        exact hx ⟨hG0_in_int_nar hxG, hG0_in_int_sw hxG⟩)
      (cdx24_ownNarrowOrNeck_disj_collar Qv hLift l)
  let a_own : ℝ := max (7 / 16 : ℝ) a_k
  let ρ_own : ℝ := min (η_box / 4) ρ_k
  have haown_lt : a_own < 1 / 2 := max_lt (by norm_num) hak_lt
  have hρown0 : 0 < ρ_own := lt_min (by positivity) hρk0
  have hMap_Ku : ∀ (a ρ : ℝ), a_own ≤ a → a < 1 / 2 → 0 < ρ → ρ ≤ ρ_own →
      ∀ u ∈ K_u, ∀ v : Euc 2, ‖v‖ ≤ 2 →
        W_l.extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u, v))) ∈ boxSpec.B_box := fun a ρ ha ha1 hρ0 hρle u hu v hv => by
    have hu_lt : ‖u‖ < a := (mem_ball_zero_iff.mp (hKu_sub716 hu)).trans_le ((le_max_left _ _).trans ha)
    have hscale : thinNormalScale ρ (2 * a) (2 * ‖u‖) = ρ :=
      thinNormalScale_eq_rho (by linarith) (by linarith)
    rw [preparedThinMap_product_eq_v3, hscale]
    apply hObox_Bbox
    apply hηbox_sub
    refine Metric.mem_thickening_iff.mpr ⟨(u, 0), ⟨hu, Set.mem_singleton _⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hρ0.le]
    have hρ4 : ρ ≤ η_box / 4 := hρle.trans (min_le_left _ _)
    nlinarith
  exact ⟨{
    boxSpec := boxSpec
    hDir0_mem := Metric.mem_closedBall_self hηd0.le
    hBout_disj_sph := fun m => hBout_disj_Bad.mono_right (fun _ h =>
      Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, h⟩)))))
    hBout_disj_forWhit := fun m hml => hBout_disj_Bad.mono_right (fun _ h =>
      Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, h⟩))))
    hBout_disj_collar := fun m => hBout_disj_Bad.mono_right (fun _ h =>
      Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, h⟩)))
    hBout_disj_ownExtPunc := fun j hjNot hmem =>
      Set.disjoint_left.mp hBout_disj_Bad hmem (Or.inr ⟨j, hjNot, rfl⟩)
    hCar_box_dichot := hCar_box_dichot
    D_q := D_q
    hDq_small := hDq_small
    hDq_cov := hDq_cov
    hDq_chart := hDq_chart
    D_nar := D_nar
    hDnar_sub := hDnar_sub716.trans (Metric.ball_subset_ball (by norm_num))
    S_w := S_w
    hSw_cpt := hSw_cpt
    hSw_conv := hSw_conv
    hSw_sub := hSw_sub_half
    hx_not_nar := fun h => Set.disjoint_left.mp hDnar_disj_Zfin h (Or.inl rfl)
    hx_not_sw := fun h => Set.disjoint_left.mp hBsw_disj_Zfin h (Or.inl rfl)
    r_nar := r_nar
    hrnar0 := hrnar0
    a_own := a_own
    haown_lt := haown_lt
    ρ_own := ρ_own
    hρown0 := hρown0
    δ_guard := δ_guard
    hδguard0 := hδguard0
    hPunc_dichot := hPunc_dichot
    hPar_disj_guard := fun j hnot => by
      rcases hPunc_dichot j with ⟨_, hsub⟩ | ⟨_, hdisj⟩
      · exfalso
        have hcj : c_l j ∈ B_sw := hsub (Metric.mem_closedBall_self (hδguard0 j).le)
        have hcj_G0 : c_l j ∈ G₀ := by
          by_contra hng
          exact Set.disjoint_left.mp hBsw_disj_Zfin hcj (Or.inr ⟨⟨j, rfl⟩, hng⟩)
        rcases hcj_G0 with ⟨u, hu, huEq⟩
        have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := mem_ball_zero_iff.mpr (by nlinarith [hu.1, norm_nonneg u])
        have hEq : W_l.core (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩) = C_l.scaledEmbed (cdx24P2QuarterModel u) := by
          rw [← discCoreMap4D_eq_core W_l (SwarmV5.swarmS1PuncPt Qv ⟨l, j⟩)]
          change discCoreMap4D W_l (c_l j) = _
          rw [← huEq]; exact hDq_chart u hu2
        exact hnot (s24cParTorusShell_sub_carrier Qv hLift l
          ⟨cdx24P2QuarterModel u, (cdx24ModelQuarterSlab_subset_narrowShell ⟨u, hu, rfl⟩).1, hEq.symm⟩)
      · exact hdisj
    hNar_in_box := fun a ρ ha ha1 hρ0 hρle u hu v hv => by
      have hne_nar : D_nar.disc.Nonempty := ⟨D_nar.φ 0, 0, mem_closedBall_self zero_le_one, rfl⟩
      have hu_cth : u ∈ Metric.cthickening (2 * r_nar) D_nar.disc := by
        rw [Metric.mem_cthickening_iff, ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne_nar)]
        exact ENNReal.ofReal_le_ofReal hu
      exact hMap_Ku a ρ ha ha1 hρ0 hρle u (Or.inl hu_cth) v hv
    hSw_in_box := fun a ρ ha ha1 hρ0 hρle u hu v hv =>
      hMap_Ku a ρ ha ha1 hρ0 hρle u (Or.inr hu) v (hv.trans (by norm_num))
    hOutside_nar_clear := fun a ρ ha ha1 hρ0 hρle hρ1 u hu v hmem =>
      Set.disjoint_left.mp (hAvoid_own a ρ ((le_max_right _ _).trans ha) ha1 hρ0 (hρle.trans (min_le_right _ _)) hρ1)
        ⟨handleToEuc4 (u, v), ⟨(u, v), fun hU => hu (interior_subset hU.1), rfl⟩, rfl⟩ hmem
    hOutside_sw_clear := fun a ρ ha ha1 hρ0 hρle hρ1 u hu v hmem =>
      Set.disjoint_left.mp (hAvoid_own a ρ ((le_max_right _ _).trans ha) ha1 hρ0 (hρle.trans (min_le_right _ _)) hρ1)
        ⟨handleToEuc4 (u, v), ⟨(u, v), fun hU => hu (interior_subset hU.2), rfl⟩, rfl⟩ hmem }⟩

end CornerBoxAndGuards

#print axioms cdx24_exists_preCornerGuards

end Poincare4DModern.Core
