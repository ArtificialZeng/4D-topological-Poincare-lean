import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_02B_InnerHalfBBElim4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_34_CaseAConditionalRound1Closure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D

/-!
# Sub25BInj Module 05: BKKPR Ch. 16 Prop. 16.2 Fig. 16.12 Push-Down Geometry, Diameter Budget & Relative-Whitney Bridge

Directly formalizes the positive geometric building blocks of **BKKPR Ch. 16 Prop. 16.2 Fig. 16.12**
(pushing B–B cap intersections down into Stage-1 base surfaces `S1.T k` and tubing into parallel
copies of the embedded Stage-0 transverse surfaces `{Σ_l}`, with Stage-2 top caps `{C''_p}` taken as
parallel copies of `{C_ℓ}` = `sep.M_A1 / sep.M_B1`), together with the exact control-radius budget
and the `CdxAstra25RelativeWhitneyData` adapter:

1. **Section 1 — Outer Shifted Clifford Tori `T(R₁, R₂)` (BKKPR Fig. 16.12 Parallel-`Σ_l` Bank)**:
   - For ANY `1 + 1/32 < R₁ ≤ 5/4` and `1 + 1/32 < R₂ ≤ 5/4`, `sub25BInjOuterCliffordTorus R₁ R₂`
     lies in `Metric.ball 0 2`, is pairwise disjoint across distinct `(R₁, R₂)`, meets
     `DiffTop.ModelWhitneyQuarter` in the UNIQUE point `(R₁, 0, R₂, 0)` (exact parallel copy of `Σ_l`),
     and is **100% algebraically disjoint** from ALL five Stage-0/Stage-1/V3 corner-chart barriers:
     `b_B l`, `b_A l`, `v0ModelArchedCrescent`, `v0ModelNeckAndSlab`, and every Stage-1 parallel
     torus `swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D`!
2. **Section 2 — Zero-Radius-Loss BKKPR Fig. 16.12 3-Link Star & Top-Cap Diameter Budgets**:
   - `sub25BInj_fig16_12_star_diameter_le_etaBody`: the full 3-link Fig. 16.12 star union
     `C'_x ∪ ⋃ p, (C'_{y_p} ∪ (S1.T (y_p).1).thickening ∪ S_sigma p)` satisfies
     `HasControlDiameter r (extra05E_r1BodyRadius η_fill)` — literally frozen `V0Round1WitnessV3.hBody_small`
     with ZERO control-radius loss!
   - `sub25BInj_fig16_12_parCopy_topCap_small`: parallel-copy Stage-2 top caps inside `sep.M_A1 l` or
     `sep.M_B1 l` satisfy `HasControlDiameter r (extra05_r1CapRadius η_fill)` (`V0Round1WitnessV3.hTop_small`)
     with `12×` headroom!
3. **Section 3 — `CdxAstra25RelativeWhitneyData` Upgrade Adapter**:
   - Upgrades `Sub25BInj_02B`'s `Sub25BInjCleanBBWhitneyData` pipeline (which `CdxAstra25_InnerObstruction4D`
     showed required initial slab clearance) to `CdxAstra25RelativeWhitneyData`, plugging directly into
     `CdxUltra25_34` to deliver literal frozen `V0Round1WitnessV3`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Outer Shifted Clifford Tori `T(R₁, R₂)` (BKKPR Fig. 16.12 Parallel-`Σ_l` Bank) -/

section OuterCliffordTorusBank

/-- Outer shifted Clifford torus `T(R₁, R₂) := {z ∈ Euc4 | ‖fst z‖ = R₁ ∧ ‖snd z‖ = R₂}`. -/
def sub25BInjOuterCliffordTorus (R₁ R₂ : ℝ) : Set Euc4 :=
  {z : Euc4 | ‖euc4FstCLM z‖ = R₁ ∧ ‖euc4SndCLM z‖ = R₂}

lemma sub25BInj_outerCliffordTorus_subset_ball2 {R₁ R₂ : ℝ}
    (hR1_0 : 0 ≤ R₁) (hR1_le : R₁ ≤ 5 / 4) (hR2_0 : 0 ≤ R₂) (hR2_le : R₂ ≤ 5 / 4) :
    sub25BInjOuterCliffordTorus R₁ R₂ ⊆ Metric.ball (0 : Euc4) 2 := by
  intro z ⟨h1, h2⟩
  rw [mem_ball_zero_iff]
  have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    ring
  rw [h1, h2] at hsq
  nlinarith [norm_nonneg z]

lemma sub25BInj_outerCliffordTorus_pairwise_disjoint {R₁ R₂ R₁' R₂' : ℝ}
    (hne : (R₁, R₂) ≠ (R₁', R₂')) :
    Disjoint (sub25BInjOuterCliffordTorus R₁ R₂) (sub25BInjOuterCliffordTorus R₁' R₂') := by
  rw [Set.disjoint_left]
  rintro z ⟨h1, h2⟩ ⟨h1', h2'⟩
  exact hne (Prod.ext (h1.symm.trans h1') (h2.symm.trans h2'))

/-- Every outer shifted Clifford torus `T(R₁, R₂)` (`R₁, R₂ > 0`) meets `ModelWhitneyQuarter` in the
unique point `(R₁, 0, R₂, 0)` (exact BKKPR Fig. 16.12 parallel copy of `Σ_l`). -/
theorem sub25BInj_outerCliffordTorus_inter_whitneyQuarter {R₁ R₂ : ℝ}
    (hR1 : 0 < R₁) (hR2 : 0 < R₂) :
    sub25BInjOuterCliffordTorus R₁ R₂ ∩ DiffTop.ModelWhitneyQuarter =
      {WithLp.toLp 2 ![R₁, (0 : ℝ), R₂, (0 : ℝ)]} := by
  ext z; constructor
  · rintro ⟨⟨h1, h2⟩, ⟨hz0, hz1, hz2, hz3⟩⟩
    have hsq1 : ‖euc4FstCLM z‖ ^ 2 = z 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4ToEuc2Prod, hz1, Real.norm_eq_abs, sq_abs]
    have hsq2 : ‖euc4SndCLM z‖ ^ 2 = z 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, hz3, Real.norm_eq_abs, sq_abs]
    rw [h1] at hsq1; rw [h2] at hsq2
    have h0eq : z 0 = R₁ := by nlinarith
    have h2eq : z 2 = R₂ := by nlinarith
    simp only [Set.mem_singleton_iff]
    ext i; fin_cases i <;> simp [h0eq, hz1, h2eq, hz3]
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ⟨hR1.le, rfl, hR2.le, rfl⟩⟩
    · have hsq : ‖euc4FstCLM (WithLp.toLp 2 ![R₁, (0 : ℝ), R₂, (0 : ℝ)])‖ ^ 2 = R₁ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4FstCLM (WithLp.toLp 2 ![R₁, (0 : ℝ), R₂, (0 : ℝ)]))]
    · have hsq : ‖euc4SndCLM (WithLp.toLp 2 ![R₁, (0 : ℝ), R₂, (0 : ℝ)])‖ ^ 2 = R₂ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4SndCLM (WithLp.toLp 2 ![R₁, (0 : ℝ), R₂, (0 : ℝ)]))]

private lemma sub25BInj_meridianB_fst_le (p : StandardHandle) :
    ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ ≤ 1 + 1 / 32 := by
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hc := Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8)
  have hs := Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8)
  have hpos : 0 ≤ 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [(abs_le.mp hc).2, (abs_le.mp hs).2]
  have hfst : ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ =
      1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    change ‖euc4FstCLM (swarmMeridianBExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [norm_smul, Real.norm_of_nonneg hpos, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  rw [hfst]
  linarith [(abs_le.mp hc).1, (abs_le.mp hs).1, hw1]

private lemma sub25BInj_meridianA_fst_le (p : StandardHandle) :
    ‖euc4FstCLM (swarmModelMeridianA.framing p)‖ ≤ 1 + 1 / 32 := by
  have hc := Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8)
  have hs := Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8)
  have hpos : 0 ≤ 1 + (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
    linarith [(abs_le.mp hc).1, (abs_le.mp hs).1]
  have hfst : ‖euc4FstCLM (swarmModelMeridianA.framing p)‖ =
      (1 + (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) *
        ‖(p.1 : Euc 2)‖ := by
    change ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 p))‖ = _
    unfold swarmMeridianAExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [norm_smul, Real.norm_of_nonneg hpos, norm_swarmDiskShift2D, norm_neg]
  rw [hfst]
  have hu : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  have hfac : 1 + (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 ≤ 1 + 1 / 32 := by
    linarith [(abs_le.mp hc).2, (abs_le.mp hs).2]
  nlinarith [norm_nonneg (p.1 : Euc 2)]

/-- **Model-Level Algebraic Disjointness of Outer Shifted Clifford Tori**:
Whenever `1 + 1/32 < R₁`, `sub25BInjOuterCliffordTorus R₁ R₂` is 100% disjoint from `swarmModelMeridianB`,
`swarmModelMeridianA`, `v0ModelArchedCrescent`, `v0ModelNeckAndSlab`, AND every Stage-1 parallel
torus `swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D` (`|α| ≤ 1/16`, `0 < ρ ≤ 1/32`)! -/
theorem sub25BInj_outerCliffordTorus_disj_all_V3_model_barriers {R₁ R₂ : ℝ}
    (hR1 : 1 + 1 / 32 < R₁) :
    Disjoint (sub25BInjOuterCliffordTorus R₁ R₂)
      (Set.range swarmModelMeridianB.framing ∪
       Set.range swarmModelMeridianA.framing ∪
       v0ModelArchedCrescent ∪
       v0ModelNeckAndSlab) ∧
    ∀ (sgn : Bool) {α ρ : ℝ}, |α| ≤ 1 / 16 → 0 < ρ → ρ ≤ 1 / 32 →
      Disjoint (sub25BInjOuterCliffordTorus R₁ R₂)
        (swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D) := by
  constructor
  · rw [Set.disjoint_left]
    rintro z ⟨hz1, _⟩ (((⟨p, rfl⟩ | ⟨p, rfl⟩) | hCr) | (⟨u, hu, rfl⟩ | ⟨p, _, rfl⟩))
    · linarith [sub25BInj_meridianB_fst_le p]
    · linarith [sub25BInj_meridianA_fst_le p]
    · have hb := v0ModelArchedCrescent_bounds hCr
      linarith [hb.2.1, hb.2.2.1]
    · obtain ⟨_, hnf, _, _, _, _⟩ := v0ModelExactNeck_fst_snd hu
      linarith [(swarmR1_bounds (u.1 2)).2]
    · linarith [sub25BInj_meridianB_fst_le p]
  · intro sgn α ρ hα hρ0 hρ
    rw [Set.disjoint_left]
    rintro _ ⟨hz1, _⟩ ⟨_, ⟨θ, φ, v, hθ, hφ, hv, rfl⟩, rfl⟩
    obtain ⟨hn1, _⟩ := swarmParTorusMap_norms sgn hα hρ0 hρ hθ hφ hv
    let vn := normalStripMap α ρ (swarmParFlipV1 sgn v)
    have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα hρ0 hρ (by rw [norm_swarmParFlipV1]; exact hv)
    have hvn0 : |vn 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 0).trans hvn
    have hvn1 : |vn 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vn 1).trans hvn
    linarith [(abs_le.mp hvn0).2, (abs_le.mp hvn1).2]

/-- Manifold lift of `sub25BInjOuterCliffordTorus R₁ R₂` into `(Qv.Q.cornerChart l).chart`. -/
def sub25BInjLiftedOuterCliffordTorus
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) (R₁ R₂ : ℝ) : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed '' sub25BInjOuterCliffordTorus R₁ R₂

/-- **Manifold-Lifted Outer Clifford Torus Disjointness & Control Diameter**:
For `1 + 1/32 < R₁ ≤ 5/4` and `1 + 1/32 < R₂ ≤ 5/4`, `sub25BInjLiftedOuterCliffordTorus Qv l R₁ R₂`:
1. Lies inside `(Qv.Q.cornerChart l).chart.imgBall` and has `HasControlDiameter r (stage4PieceRadius_A3 η)`,
2. Is 100% disjoint from `b_B l`, `b_A l`, `swarmRound2ModelExactNeckAndSlab Qv l`,
   `(Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent`, AND every
   `swarmLiftParTorus Qv hLift l sgn ... '' swarmFullThickTorus4D`! -/
theorem sub25BInj_liftedOuterCliffordTorus_props
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) {R₁ R₂ : ℝ}
    (hR1_lo : 1 + 1 / 32 < R₁) (hR1_hi : R₁ ≤ 5 / 4)
    (hR2_lo : 1 + 1 / 32 < R₂) (hR2_hi : R₂ ≤ 5 / 4) :
    let T := sub25BInjLiftedOuterCliffordTorus Qv l R₁ R₂
    T ⊆ (Qv.Q.cornerChart l).chart.imgBall ∧
    HasControlDiameter r (stage4PieceRadius_A3 η) T ∧
    Disjoint T
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map ∪
       SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ∪
       ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
    ∀ (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      Disjoint T
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) := by
  intro T
  have hB2 := sub25BInj_outerCliffordTorus_subset_ball2 (by linarith) hR1_hi (by linarith) hR2_hi
  have hSubImg : T ⊆ (Qv.Q.cornerChart l).chart.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hB2 hz)), rfl⟩
  have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
  obtain ⟨hModDisj, hModPar⟩ := sub25BInj_outerCliffordTorus_disj_all_V3_model_barriers (R₂ := R₂) hR1_lo
  have hTo4 : ∀ z ∈ Metric.ball (0 : Euc4) 2, z ∈ Metric.closedBall (0 : Euc4) 4 := fun _ hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz)
  refine ⟨hSubImg, (Qv.Q.cornerChart l).imgBall_small.mono hSubImg, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ (((⟨p, hp⟩ | ⟨p, hp⟩) | hNS) | ⟨w, hw, hwEq⟩)
    · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map p =
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
        rw [← (Qv.capSmooth l (extra05_capBIdx Qv l)).disc.agrees_boundary p,
          Qv.capSmooth_eq l (extra05_capBIdx Qv l)]
        exact Qv.capB_matches_model_collar l p.1 (by
          rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
      rw [hp_eq] at hp
      have hEq := hInj4 (hTo4 _ (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)) (hTo4 _ (hB2 hz)) hp
      exact Set.disjoint_left.mp hModDisj hz (Or.inl (Or.inl (Or.inl ⟨p.1, hEq⟩)))
    · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capAIdx Qv l)).map p =
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
        rw [hLift.basisA_map_eq l p, ← swarmModelMeridianA.agrees_boundary p]
      rw [hp_eq] at hp
      have hEq := hInj4 (hTo4 _ (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩)) (hTo4 _ (hB2 hz)) hp
      exact Set.disjoint_left.mp hModDisj hz (Or.inl (Or.inl (Or.inr ⟨p.1, hEq⟩)))
    · rcases hNS with ⟨u, hu, huEq⟩ | ⟨w, ⟨p, hp, rfl⟩, hpEq⟩
      · have hEq := hInj4 (hTo4 _ (v0ModelExactNeck_fst_snd hu).2.2.2.2.2) (hTo4 _ (hB2 hz)) huEq
        exact Set.disjoint_left.mp hModDisj hz (Or.inr (Or.inl ⟨u, hu, hEq⟩))
      · have hEq := hInj4 (hTo4 _ (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)) (hTo4 _ (hB2 hz)) hpEq
        exact Set.disjoint_left.mp hModDisj hz (Or.inr (Or.inr ⟨p, hp, hEq⟩))
    · have hEq := hInj4 (hTo4 _ (v0ModelArchedCrescent_bounds hw).2.2.2.2.2.1) (hTo4 _ (hB2 hz)) hwEq
      exact Set.disjoint_left.mp hModDisj hz (Or.inl (Or.inr (hEq ▸ hw)))
  · intro sgn α ρ hα hρ0 hρ
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwEq⟩
    have hEq := hInj4
      (Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn hα hρ0 hρ hw))
      (hTo4 _ (hB2 hz)) hwEq
    exact Set.disjoint_left.mp (hModPar sgn hα hρ0 hρ) hz ⟨w, hw, hEq⟩

end OuterCliffordTorusBank

/-! ## Section 2: Zero-Radius-Loss BKKPR Fig. 16.12 3-Link Star & Top-Cap Diameter Budgets -/

section Fig16_12DiameterBudgets

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **BKKPR Ch. 16 Prop. 16.2 Fig. 16.12 3-Link Star Diameter Budget (Zero Radius Loss!)**:
For ANY branch `x`, pushing B–B / cap–cap intersections down along partner caps `y p` into Stage-1
base surfaces `(S1.T (y p).1).stage.toThickened.thickening` and tubing into parallel copies `S_sigma p`
of Stage-0 transverse surfaces `{Σ_l}` (with `HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S_sigma p)`)
stays strictly inside frozen `V0Round1WitnessV3`'s `extra05E_r1BodyRadius η_fill` (`η_body`)! -/
theorem sub25BInj_fig16_12_star_diameter_le_etaBody
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {ι_p : Type*}
    (y : ι_p → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (S_sigma : ι_p → Set M)
    (hHit : ∀ p, (Set.range (extra05E_sub25_initCap sep x).disc.framing ∩
      Set.range (extra05E_sub25_initCap sep (y p)).disc.framing).Nonempty)
    (hSigma_small : ∀ p, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S_sigma p))
    (hSigma_meet : ∀ p, ((S1.T (y p).1).stage.toThickened.thickening ∩ S_sigma p).Nonempty) :
    HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (Set.range (extra05E_sub25_initCap sep x).disc.framing ∪
        ⋃ p : ι_p, (Set.range (extra05E_sub25_initCap sep (y p)).disc.framing ∪
          ((S1.T (y p).1).stage.toThickened.thickening ∪ S_sigma p))) := by
  have hInitSmall (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      HasControlDiameter r (extra05_r1WhitRadius η_fill)
        (Set.range (extra05E_sub25_initCap sep z).disc.framing) := by
    rcases z with ⟨k, ⟨j | j, h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  have hInitMeetBase (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      (Set.range (extra05E_sub25_initCap sep z).disc.framing ∩
        (S1.T z.1).stage.toThickened.thickening).Nonempty := by
    let a₀ : attachingRegion :=
      ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    rcases z with ⟨k, ⟨j | j, h⟩⟩
    · exact ⟨((S1.T k).stage.toThickened.basisA j).map a₀,
        ⟨a₀.1, (sep.C_parA k j h).disc.agrees_boundary a₀⟩,
        (S1.T k).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
    · exact ⟨((S1.T k).stage.toThickened.basisB j).map a₀,
        ⟨a₀.1, (sep.C_parB k j h).disc.agrees_boundary a₀⟩,
        (S1.T k).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
  let R_sub : ControlRadius := chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)
  have hRsub_lip : ∀ a b : HalfLine, |R_sub a - R_sub b| ≤ dist a b :=
    chainControlRadius_one_lipschitz _ (by omega)
  have hC_sub : HasControlDiameter r R_sub (Set.range (extra05E_sub25_initCap sep x).disc.framing) :=
    hasControlDiameter_mono_radius (fun t => by
      rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]
      linarith [R_sub.pos t]) (hInitSmall x)
  have hStage1_small (k : Qv.Q.S.κ) :
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T k).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius (extra05E_capSep_twoRoundEta_le η_fill) (S1.stage1_small_capSep k)
  let R_two : ControlRadius := chainControlRadius (extra05_r1WhitRadius η_fill) 3 (by omega)
  have hRtwo_lip : ∀ a b : HalfLine, |R_two a - R_two b| ≤ dist a b :=
    chainControlRadius_one_lipschitz _ (by omega)
  have hTwoRound_le_half_Rtwo (t : HalfLine) :
      stage4TwoRoundEta_v4 η_fill t ≤ (1 / 4 : ℝ) * R_two t := by
    have h1 := extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t
    have h2 : R_two t = extra05_r1WhitRadius η_fill t / 12 := by
      dsimp only [R_two]
      rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1WhitRadius_one_lipschitz η_fill)]
      norm_num
    rw [h2]; linarith [(extra05_r1WhitRadius η_fill).pos t]
  have hRtwo_le_tenth_Rsub (t : HalfLine) : R_two t ≤ (1 / 10 : ℝ) * R_sub t := by
    have h2 : R_two t = extra05_r1WhitRadius η_fill t / 12 := by
      dsimp only [R_two]
      rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1WhitRadius_one_lipschitz η_fill)]
      norm_num
    rw [h2, extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]
    linarith [R_sub.pos t]
  have hBaseSig_small (p : ι_p) :
      HasControlDiameter r R_two ((S1.T (y p).1).stage.toThickened.thickening ∪ S_sigma p) :=
    extra05E_hasControlDiameter_union_weighted hRtwo_lip (c₁ := 1 / 4) (c₂ := 1 / 4)
      (by norm_num) (by norm_num) hTwoRound_le_half_Rtwo hTwoRound_le_half_Rtwo (by norm_num)
      (hStage1_small (y p).1) (hSigma_small p) (hSigma_meet p)
  have hArm_sub (p : ι_p) :
      HasControlDiameter r R_sub
        (Set.range (extra05E_sub25_initCap sep (y p)).disc.framing ∪
          ((S1.T (y p).1).stage.toThickened.thickening ∪ S_sigma p)) := by
    refine extra05E_hasControlDiameter_union_weighted hRsub_lip (c₁ := 2 / 3) (c₂ := 1 / 10)
      (by norm_num) (by norm_num)
      (fun t => le_of_eq (extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t))
      hRtwo_le_tenth_Rsub (by norm_num) (hInitSmall (y p)) (hBaseSig_small p) ?_
    rcases hInitMeetBase (y p) with ⟨z, hz1, hz2⟩
    exact ⟨z, hz1, Or.inl hz2⟩
  exact hasControlDiameter_star_union hC_sub hArm_sub fun p => by
    rcases hHit p with ⟨z, hz1, hz2⟩
    exact ⟨z, hz1, Or.inl hz2⟩

/-- **BKKPR Ch. 16 Prop. 16.2 p. 236 Parallel-Copy Stage-2 Top-Cap Diameter Budget**:
Any Stage-2 top cap `C''` carried inside `Set.range (sep.M_A1 l).disc.framing` or
`Set.range (sep.M_B1 l).disc.framing` satisfies `HasControlDiameter r (extra05_r1CapRadius η_fill)`
(exact `V0Round1WitnessV3.hTop_small`) with `12×` headroom! -/
theorem sub25BInj_fig16_12_parCopy_topCap_small
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) {S_cap : Set M}
    (hSub : S_cap ⊆ Set.range (sep.M_A1 l).disc.framing ∨
      S_cap ⊆ Set.range (sep.M_B1 l).disc.framing) :
    HasControlDiameter r (extra05_r1CapRadius η_fill) S_cap := by
  rcases hSub with hA | hB
  · exact extra05E_sub25_childA_small η_fill (sep.hMA1_small l) hA
  · exact extra05E_sub25_childA_small η_fill (sep.validMB1.hSmall l) hB

end Fig16_12DiameterBudgets

/-! ## Section 3: `CdxAstra25RelativeWhitneyData` Upgrade Adapter into `Sub25BInj` Pipeline -/

section RelativeWhitneyAdapter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Upgraded Relative-Whitney Bridge into Literal Frozen `V0Round1WitnessV3`**:
Replaces `Sub25BInjCleanBBWhitneyData` (whose swept-slab exclusion forced initial slab clearance)
with `CdxAstra25RelativeWhitneyData`, plugging directly into `CdxUltra25_34`! -/
theorem sub25BInj_round1_of_relativeWhitney_closedLoc_children
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hClosed : V0Stage1ClosedLocalFillClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (D : CdxAstra25RelativeWhitneyData sep)
    (hChildA : Extra05ESub25_ChildACapFactory)
    (hChildB : Extra05ESub25_ChildBCapFactory) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨sep', _, _, _, hB_core⟩ := cdxAstra25_fresh_separator_of_relative_whitney sep hFull D
  exact cdxUltra25_round1_of_initial_B_cores_closedLoc_children (sep := sep') hFull probe
    hε hεA hClear hClosed hB_core hChildA hChildB

end RelativeWhitneyAdapter

#print axioms sub25BInj_outerCliffordTorus_inter_whitneyQuarter
#print axioms sub25BInj_outerCliffordTorus_disj_all_V3_model_barriers
#print axioms sub25BInj_liftedOuterCliffordTorus_props
#print axioms sub25BInj_fig16_12_star_diameter_le_etaBody
#print axioms sub25BInj_fig16_12_parCopy_topCap_small
#print axioms sub25BInj_round1_of_relativeWhitney_closedLoc_children

end Poincare4DModern.Core
