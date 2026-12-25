/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_04A_BalancedGapGenericAndDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C2_MonotoneStage1Handoff4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Clifford-Core-Clear Stage-1 Supply & Thin-Full-Donor Clearance Threshold (`Sub24_08F1`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_08F1_ClifClearStage1AndThinDonorThresh4D`)

Closes Gap 2 (`#456/#457`) cleanly atop `SwV3BSub32_04A` and `Sub24Prot_02C2` (`≤ 16 KB`):
1. **`sub24_08F1_cliffordCoreUnion Qv`**: global union `⋃ l, (Qv.Q.clifford l).torus`, closed,
   contained in `swV3BSub32BalancedLocus Qv`, and meeting `(Qv.Q.S.whitney l).core` exclusively
   at the unique transverse pole `Qv.Q.q l`.
2. **`sub24_08F1_thinFullDonors_clear_closed_of_clifford_clear`**: compact threshold `b > 0`
   guaranteeing that for ANY closed obstacle `Z` disjoint from `C.scaledEmbed '' CliffordTorus 1`,
   every thin full donor `C.scaledEmbed '' (swarmParTorusMap s a w '' (torusNormalScale d '' swarmFullThickTorus4D))`
   with `0 < a < b`, `0 < w ≤ a/8`, and `0 ≤ d < b` (including `d = 0` and ALL `0 ≤ ‖q‖ < r_res`!)
   is 100% disjoint from `Z`.
3. **`sub24_08F1_clifClear_stage1_supply`**: upgrades `SwV3BSub32_04A.swV3BSub32_04A_monotoneExtAngularSupply_balancedClear_uncond`
   so that:
   - ALL `(S1.t m).torusMap j '' modelPuncturedTorus4D` (`.localFill`, `.parallelTorus` necks `K_n`,
     and `.parallelTorus` bodies), ALL `s24cLocalFillUnion S1`, and ALL `outerCollar` ranges are
     disjoint from `sub24_08F1_cliffordCoreUnion Qv` (yielding a per-corner positive threshold `b_clif l`!),
   - ALL foreign retained bases `S1.B.swarmRetainedBase S1.ρ m` (`m ≠ l`) are disjoint from
     `Qv.swarmClosedTorusCarrier l` (hence from EVERY full donor `T` at corner `l`, even at `d = 1`!).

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

open private sub24Prot_exists_eps_ext_of_extEq sub24Prot_exists_band_and_thin_avoids_closed from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C2_MonotoneStage1Handoff4D

/-! ## Section 1: Clifford-Core Union & Thin-Full-Donor Compactness Threshold -/

section CliffordClearPrimitives

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global union of all corner Clifford tori `⋃ l, (Qv.Q.clifford l).torus`. -/
def sub24_08F1_cliffordCoreUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, (Qv.Q.clifford l).torus

private lemma sub24_08F1_cliffordTorus_norms {z : Euc4} (hz : z ∈ DiffTop.CliffordTorus 1) :
    ‖euc4FstCLM z‖ = 1 ∧ ‖euc4SndCLM z‖ = 1 := by
  constructor
  · have hsq : ‖euc4FstCLM z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (euc4FstCLM z) 0 = z 0 := rfl; have h1 : (euc4FstCLM z) 1 = z 1 := rfl
      simp only [h0, h1, Real.norm_eq_abs, sq_abs]; linarith [hz.1]
    nlinarith [norm_nonneg (euc4FstCLM z)]
  · have hsq : ‖euc4SndCLM z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h2 : (euc4SndCLM z) 0 = z 2 := rfl; have h3 : (euc4SndCLM z) 1 = z 3 := rfl
      simp only [h2, h3, Real.norm_eq_abs, sq_abs]; linarith [hz.2]
    nlinarith [norm_nonneg (euc4SndCLM z)]

lemma sub24_08F1_cliffordTorus_sub_balancedLocus :
    DiffTop.CliffordTorus 1 ⊆ swV3BSub32ModelBalancedLocus := fun z hz => by
  obtain ⟨h1, h2⟩ := sub24_08F1_cliffordTorus_norms hz
  refine ⟨⟨⟨?_, by rw [h1, h2], by rw [h1]; norm_num⟩, by rw [h1, h2]; norm_num⟩, by rw [h1, h2]⟩
  rw [SwarmV5Geom.v5geom_cliffordTorus_rho0 hz]; exact sq_nonneg _

lemma sub24_08F1_cliffordCoreUnion_sub_balancedLocus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    sub24_08F1_cliffordCoreUnion Qv ⊆ swV3BSub32BalancedLocus Qv := by
  rintro _ hy
  rcases Set.mem_iUnion.mp hy with ⟨l, hl⟩
  rw [Qv.Q.clifford_torus l] at hl
  rcases hl with ⟨z, hz, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, z, sub24_08F1_cliffordTorus_sub_balancedLocus hz, rfl⟩

lemma sub24_08F1_cliffordTorus_sub_closedTorusCarrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ) :
    (Qv.Q.clifford l).torus ⊆ Qv.swarmClosedTorusCarrier l := by
  rw [Qv.Q.clifford_torus l]
  exact (Set.image_mono fun z hz => (sub24_08F1_cliffordTorus_sub_balancedLocus hz).1.1).trans
    (s24cParTorusShell_sub_carrier Qv hLift l)

/-- `sub24_08F1_cliffordCoreUnion Qv` is closed and meets `(Qv.Q.S.whitney l).core` exclusively
at the unique transverse pole `Qv.Q.q l`. -/
theorem sub24_08F1_cliffordCoreUnion_closed_and_clear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall) :
    IsClosed (sub24_08F1_cliffordCoreUnion Qv) ∧
    (∀ l (x : ClosedD2), (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l →
      (Qv.Q.S.whitney l).core x ∉ sub24_08F1_cliffordCoreUnion Qv) := by
  refine ⟨?_, ?_⟩
  · refine (hCorner_lf.subset fun l => ?_).isClosed_iUnion
      (fun l => SwarmV5Geom.v5geom_isClosed_clifford_torus Qv l)
    rw [Qv.Q.clifford_torus l]
    exact (Set.image_mono (by
    exact fun z hz =>
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (SwarmV5Geom.v5geom_cliffordTorus_subset_ball2 hz)))).trans
      ((Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le)
  · intro l x hneq hmem
    rcases Set.mem_iUnion.mp hmem with ⟨m, hm⟩
    have hcar : (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier m :=
      sub24_08F1_cliffordTorus_sub_closedTorusCarrier Qv hLift m hm
    have hlm : l = m := by
      by_contra hne
      exact Set.disjoint_left.mp
        (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l (Ne.symm hne)) hcar ⟨x, rfl⟩
    subst hlm
    rw [Qv.Q.clifford_torus l] at hm
    rcases hm with ⟨z, hzCT, hzEq⟩
    obtain ⟨w, ⟨hwQ, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model l ⟨⟨x, rfl⟩, hcar⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (SwarmV5Geom.v5geom_cliffordTorus_subset_ball2 hzCT))
    have hzw : z = w :=
      (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le hz4 hw4
        (hzEq.trans hwEq.symm)
    subst hzw
    have hz0 : z = DiffTop.cliffordParam 1 (0, 0) := by
      have h0 : z 0 = 1 := by nlinarith [hzCT.1, hwQ.1, hwQ.2.1]
      have h2 : z 2 = 1 := by nlinarith [hzCT.2, hwQ.2.2.1, hwQ.2.2.2]
      ext i; fin_cases i
      · simpa [DiffTop.cliffordParam] using h0
      · simpa [DiffTop.cliffordParam] using hwQ.2.1
      · simpa [DiffTop.cliffordParam] using h2
      · simpa [DiffTop.cliffordParam] using hwQ.2.2.2
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse l
    exact hneq (by rw [← hzEq, hz0, ← hq_eq])

/-- Foreign union `⋃ m ≠ k, Qv.swarmClosedTorusCarrier m` is closed and disjoint from both
`(Qv.Q.S.whitney k).core` and `(Qv.Q.S.outerCollar k).collarMap`. -/
lemma sub24_08F1_foreignClosedCarrier_admissible
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    let Z_for := ⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k), Qv.swarmClosedTorusCarrier m
    IsClosed Z_for ∧
    Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_for ∧
    Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_for := by
  intro Z_for
  have hlf : LocallyFinite fun m : Qv.Q.S.κ => ⋃ (_ : m ≠ k), Qv.swarmClosedTorusCarrier m :=
    Qv.swarm_corner_balls_lf.subset fun m =>
      (Set.iUnion_subset fun _ => Subset.rfl).trans
        ((Set.union_subset (Qv.Q.body_chart m) (Qv.Q.puncture_chart m)).trans
          ((Qv.Q.clifford m).tubNhd_subset.trans
            ((Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le)))
  refine ⟨hlf.isClosed_iUnion fun m => ?_, ?_, ?_⟩
  · by_cases hmk : m = k
    · simp [hmk]
    · simp [hmk, (Qv.swarm_closed_torus_carrier_compact m).isClosed]
  · refine Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hmk => ?_
    exact (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m k hmk).symm
  · refine Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun _ => ?_
    exact (Qv.swarm_closed_torus_carrier_collar_clear m k).symm

omit [SecondCountableTopology M] in
/-- **Thin-Full-Donor Clifford-Core Clearance Threshold (`sub24_08F1_thinFullDonors_clear_closed_of_clifford_clear`)**:
For ANY closed obstacle `Z` disjoint from `C.scaledEmbed '' DiffTop.CliffordTorus 1`, there exists
`b > 0` such that EVERY thin full donor with `0 < a < b`, `0 < w ≤ a/8`, and `0 ≤ d < b`
(including `d = 0` and ALL `0 ≤ ‖q‖ ≤ 1`!) is completely disjoint from `Z`. -/
theorem sub24_08F1_thinFullDonors_clear_closed_of_clifford_clear
    (C : SmoothChart4D M K) (hR : 4 * C.scale ≤ C.radius)
    {Z : Set M} (hZ : IsClosed Z)
    (hDisj : Disjoint (C.scaledEmbed '' DiffTop.CliffordTorus 1) Z) :
    ∃ b : ℝ, 0 < b ∧
      ∀ (s : Bool) (a w d : ℝ), 0 < a → a ≤ 1 / 200 → 0 < w → w ≤ a / 8 →
        0 ≤ d → d ≤ 1 → a < b → d < b →
        Disjoint (C.scaledEmbed '' (swarmParTorusMap s a w ''
          (torusNormalScale d '' swarmFullThickTorus4D))) Z := by
  let Shell := sub24ModelNarrowClosedShellC (1 / 5120)
  have hShell : IsCompact Shell := isCompact_sub24ModelNarrowClosedShellC _
  have hShellBall : Shell ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelParTorusShell_subset_ball2 hz.1))
  let Bad : Set Euc4 := Shell ∩ C.scaledEmbed ⁻¹' Z
  have hBadCl : IsClosed Bad :=
    ((C.scaledEmbed_continuousOn hR).mono hShellBall).preimage_isClosed_of_isClosed hShell.isClosed hZ
  have hBadCpt : IsCompact Bad := hShell.of_isClosed_subset hBadCl (fun _ h => h.1)
  let f : Euc4 → ℝ := fun z => |‖euc4FstCLM z‖ - 1| + |‖euc4SndCLM z‖ - 1|
  have hf : Continuous f :=
    (euc4FstCLM.continuous.norm.sub continuous_const).abs.add
      (euc4SndCLM.continuous.norm.sub continuous_const).abs
  have hPos : ∀ z ∈ Bad, 0 < f z := fun z hz => by
    have hnn : 0 ≤ f z := add_nonneg (abs_nonneg _) (abs_nonneg _)
    refine lt_of_le_of_ne hnn fun heq => ?_
    have h1 : ‖euc4FstCLM z‖ = 1 := sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (‖euc4FstCLM z‖ - 1), abs_nonneg (‖euc4SndCLM z‖ - 1)]))
    have h2 : ‖euc4SndCLM z‖ = 1 := sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (‖euc4FstCLM z‖ - 1), abs_nonneg (‖euc4SndCLM z‖ - 1)]))
    have hCT : z ∈ DiffTop.CliffordTorus 1 := by
      have hs1 : ‖euc4FstCLM z‖ ^ 2 = 1 := by rw [h1]; norm_num
      have hs2 : ‖euc4SndCLM z‖ ^ 2 = 1 := by rw [h2]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hs1 hs2
      have h00 : (euc4FstCLM z) 0 = z 0 := rfl; have h01 : (euc4FstCLM z) 1 = z 1 := rfl
      have h02 : (euc4SndCLM z) 0 = z 2 := rfl; have h03 : (euc4SndCLM z) 1 = z 3 := rfl
      simp only [h00, h01, h02, h03, Real.norm_eq_abs, sq_abs] at hs1 hs2
      exact ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hDisj ⟨z, hCT, rfl⟩ hz.2
  have hScaleMem {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {x : Euc4} (hx : x ∈ swarmFullThickTorus4D) :
      torusNormalScale d x ∈ swarmFullThickTorus4D := by
    rcases hx with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
    rw [torusNormalScale_torusThickMap hθ hφ hv]
    exact ⟨θ, φ, d • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg hd0]; nlinarith [norm_nonneg v], rfl⟩
  have hFbound (s : Bool) {a w d : ℝ} (ha : 0 < a) (ha200 : a ≤ 1 / 200)
      (hw : 0 < w) (hw8 : w ≤ a / 8) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
      {x : Euc4} (hx : x ∈ swarmFullThickTorus4D) :
      f (swarmParTorusMap s a w (torusNormalScale d x)) ≤ (a + d) / 16 := by
    rcases hx with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
    rw [torusNormalScale_torusThickMap hθ hφ hv]
    have hdv : ‖d • v‖ ≤ d := by rw [norm_smul, Real.norm_of_nonneg hd0]; nlinarith [norm_nonneg v]
    have hdv1 : ‖d • v‖ ≤ 1 := hdv.trans hd1
    have ha16 : |a| ≤ 1 / 16 := by rw [abs_of_pos ha]; linarith
    have hw32 : w ≤ 1 / 32 := by linarith
    obtain ⟨hn1, hn2⟩ := swarmParTorusMap_norms s ha16 hw hw32 hθ hφ hdv1
    set vf := swarmParFlipV1 s (d • v)
    set vn := normalStripMap a w vf
    have hvf_n : ‖vf‖ ≤ d := by rw [norm_swarmParFlipV1]; exact hdv
    have hvf0 : |vf 0| ≤ d := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 0).trans hvf_n
    have hvf1 : |vf 1| ≤ 1 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vf 1).trans hvf_n).trans hd1
    have hsq2 : Real.sqrt 2 < 2 := by
      have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
    have hsd := stripDeriv_bounds (vf 1)
    have hvn0 : |vn 0| ≤ 2 * d := by
      change |vf 0 * Real.cos (a + w * stripAngle (vf 1)) * stripDeriv (vf 1)| ≤ 2 * d
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < stripDeriv (vf 1) by linarith [hsd.1])]
      have h1 : |vf 0| * |Real.cos (a + w * stripAngle (vf 1))| ≤ d := by
        nlinarith [Real.abs_cos_le_one (a + w * stripAngle (vf 1)), abs_nonneg (vf 0)]
      nlinarith [hsd.2, hsq2, abs_nonneg (vf 0), abs_nonneg (Real.cos (a + w * stripAngle (vf 1)))]
    have hsa : |stripAngle (vf 1)| ≤ 2 := by
      have h1 := abs_stripAngle_le (vf 1)
      have h2 : Real.sqrt 2 * |vf 1| ≤ Real.sqrt 2 := mul_le_of_le_one_right (Real.sqrt_nonneg 2) hvf1
      linarith
    have hvn1 : |vn 1| ≤ 2 * a := by
      change |Real.sin (a + w * stripAngle (vf 1))| ≤ 2 * a
      have htri : |a + w * stripAngle (vf 1)| ≤ a + w * |stripAngle (vf 1)| := by
        calc |a + w * stripAngle (vf 1)| ≤ |a| + |w * stripAngle (vf 1)| := abs_add_le _ _
          _ = a + w * |stripAngle (vf 1)| := by rw [abs_of_pos ha, abs_mul, abs_of_pos hw]
      exact Real.abs_sin_le_abs.trans (htri.trans (by nlinarith))
    dsimp only [f]
    rw [hn1, hn2]
    have hsub1 : 1 + (vn 0 + vn 1) / 64 - 1 = (vn 0 + vn 1) / 64 := by ring
    have hsub2 : 1 + (vn 0 - vn 1) / 64 - 1 = (vn 0 - vn 1) / 64 := by ring
    rw [hsub1, hsub2, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    have htri1 : |vn 0 + vn 1| ≤ |vn 0| + |vn 1| := abs_add_le _ _
    have htri2 : |vn 0 - vn 1| ≤ |vn 0| + |vn 1| := abs_sub _ _
    linarith
  by_cases hne : Bad.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hBadCpt.exists_isMinOn hne hf.continuousOn
    refine ⟨8 * f z₀, by linarith [hPos z₀ hz₀], fun s a w d ha ha200 hw hw8 hd0 hd1 hab hdb => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ hm
    have hmem : swarmParTorusMap s a w (torusNormalScale d x) ∈ Bad :=
      ⟨sub24_parTorus_subset_narrowClosedShellC le_rfl s ha ha200 hw hw8 ⟨_, hScaleMem hd0 hd1 hx, rfl⟩, hm⟩
    have h1 : f z₀ ≤ f (swarmParTorusMap s a w (torusNormalScale d x)) := hmin hmem
    have h2 := hFbound s ha ha200 hw hw8 hd0 hd1 hx
    linarith
  · refine ⟨1, zero_lt_one, fun s a w d ha ha200 hw hw8 hd0 hd1 _ _ => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ hm
    exact hne ⟨_, sub24_parTorus_subset_narrowClosedShellC le_rfl s ha ha200 hw hw8 ⟨_, hScaleMem hd0 hd1 hx, rfl⟩, hm⟩

end CliffordClearPrimitives

/-! ## Section 2: Clifford-Core-Clear Monotone Stage-1 Supply & `sep` -/

section ClifClearStage1Supply

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Clifford-core-clear upgrade of `sub24Prot_exists_monotone_stage1_handoff_V3`: produces `S1`
whose Stage-1 tori (`.localFill`, `.parallelTorus` necks `K_n`, and `.parallelTorus` bodies),
closed `.localFill` balls, and outer collars ALL avoid `sub24_08F1_cliffordCoreUnion Qv`, AND whose
foreign retained bases `S1.B.swarmRetainedBase S1.ρ m` (`m ≠ l`) avoid `Qv.swarmClosedTorusCarrier l`. -/
theorem sub24_08F1_exists_clifClear_stage1_handoff_V3
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift outCaps m)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z_extra : Set M) (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra)
    (Z_for : Qv.Q.S.κ → Set M)
    (hZfor_cl : ∀ k, IsClosed (Z_for k))
    (hZfor_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z_for k))
    (hZfor_col : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z_for k))
    (ρ_cap_extra : Qv.Q.S.κ → ℝ) (hρ_cap_extra : ∀ k, 0 < ρ_cap_extra k)
    (δ_cap : ∀ k : Qv.Q.S.κ, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_cap : ∀ k j, 0 < δ_cap k j) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      (∀ m l j, Disjoint (Set.range (sph₀ m).sphere.core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ m l, m ≠ l → Disjoint (Set.range (sph₀ m).sphere.core) (S1.B.swarmRetainedBase S1.ρ l)) ∧
      (∀ m l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
        Disjoint (Set.range (sph₀ m).sphere.core)
          ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))) ∧
      (∀ k, (S1.ρ k).1 ≤ ρ_cap_extra k) ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_cap k j) ∧
      (∀ k, Disjoint
        (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ))
        (Z_for k)) ∧
      Disjoint
        ((⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
          s24cLocalFillUnion S1 ∪
          (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap))
        (sub24_08F1_cliffordCoreUnion Qv) ∧
      (∀ m l : Qv.Q.S.κ, m ≠ l →
        Disjoint (S1.B.swarmRetainedBase S1.ρ m) (Qv.swarmClosedTorusCarrier l)) := by
  classical
  have : CompactSpace SphereS2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨ownProbe⟩ := s2b_exists_ownBaseProbe Qv hLift
  have hFull := hEx.toFull
  have hSph_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sph₀ m).sphere.core :=
    sub24Prot_preSphereCore_lf Qv hLift hFull outCaps sph₀
  obtain ⟨hClif_cl, hClif_clear⟩ :=
    sub24_08F1_cliffordCoreUnion_closed_and_clear Qv hLift hFull.cornerChart_lf
  let Z_base : Set M := Z_extra ∪ ownProbe.Z_own_probe
  let Z_raw : Set M := Z_base ∪ sub24_08F1_cliffordCoreUnion Qv
  let Z_sphFor (k : Qv.Q.S.κ) : Set M :=
    ⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k), Set.range (sph₀ m).sphere.core
  have hZsphFor_cl : ∀ k, IsClosed (Z_sphFor k) := fun k => by
    refine (hSph_lf.subset fun m => Set.iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun m => ?_
    by_cases hmk : m = k
    · simp [hmk]
    · simp [hmk, (isCompact_range (sph₀ m).sphere.core.continuous).isClosed]
  have hZsphFor_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z_sphFor k) := fun k =>
    Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hmk =>
      ((sph₀ m).clear_foreignWhit k hmk).symm
  have hZsphFor_col : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z_sphFor k) := fun k =>
    Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun _ =>
      ((sph₀ m).clear_outerCollar k).symm
  let Z_carFor (k : Qv.Q.S.κ) : Set M :=
    ⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k), Qv.swarmClosedTorusCarrier m
  let Z_comb (k : Qv.Q.S.κ) : Set M := Z_base ∪ Z_sphFor k ∪ (Z_for k ∪ Z_carFor k)
  have hBT (k : Qv.Q.S.κ) :=
    sub24Prot_exists_band_and_thin_avoids_closed Qv k
      (((hZ_cl.union ownProbe.hZ_closed).union (hZsphFor_cl k)).union
        ((hZfor_cl k).union (sub24_08F1_foreignClosedCarrier_admissible Qv k).1))
      (Disjoint.union_right
        (Disjoint.union_right (Disjoint.union_right (hZ_whit k) (ownProbe.hZ_whitney k)) (hZsphFor_whit k))
        (Disjoint.union_right (hZfor_whit k) (sub24_08F1_foreignClosedCarrier_admissible Qv k).2.1))
      (Disjoint.union_right
        (Disjoint.union_right (Disjoint.union_right (hZ_col k) (ownProbe.hZ_collar k)) (hZsphFor_col k))
        (Disjoint.union_right (hZfor_col k) (sub24_08F1_foreignClosedCarrier_admissible Qv k).2.2))
  choose a_min ρ_min_cap ha_lt hρ_pos hAvoid using hBT
  let ρ_cap_eff (k : Qv.Q.S.κ) : ℝ := min (ρ_min_cap k) (ρ_cap_extra k)
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hZraw_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_raw :=
    fun l x _ hnq hmem => hmem.elim
      (fun hb => hb.elim (Set.disjoint_left.mp (hZ_whit l) ⟨x, rfl⟩)
        (Set.disjoint_left.mp (ownProbe.hZ_whitney l) ⟨x, rfl⟩))
      (hClif_clear l x hnq)
  obtain ⟨S1, ha_ge, hρ_le, hδ_le, hkind, hBaseCaps, hClosedLoc, hHalfway, hSphTor, hSphLoc⟩ :=
    SwarmV5.sub24Prot_exists_stage1_monotone_raw Qv hLift hEx sph₀ hSph_lf
      α_cap (fun _ => 1 / 32) (fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num))
      (fun _ => by norm_num) a_min ha_lt ρ_cap_eff (fun k => lt_min (hρ_pos k) (hρ_cap_extra k))
      δ_cap hδ_cap ((hZ_cl.union ownProbe.hZ_closed).union hClif_cl) hZraw_clear
  have hThinDisj (k : Qv.Q.S.κ) : Disjoint
      (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
        (handleToEuc4 '' Set.univ))
      (Z_comb k) :=
    hAvoid k (S1.B.a k) (S1.ρ k).1 (ha_ge k) (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρ_le k).trans (min_le_left _ _)) ((S1.ρ k).2.2.trans (S1.B.base k).ρmax_le)
  have hRetSubThin (k : Qv.Q.S.κ) : S1.B.swarmRetainedBase S1.ρ k ⊆
      ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
        (handleToEuc4 '' Set.univ) := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  have hZextra_sub_raw : Z_extra ⊆ Z_raw := Set.subset_union_left.trans Set.subset_union_left
  have hClear : P1AStage4Stage1Clear ε Z_extra S1 := by
    refine ⟨?_, ?_, ?_, ?_, fun k => (hThinDisj k).mono (hRetSubThin k)
      ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left), hBaseCaps⟩
    · intro x
      have hk := hkind x.1 x.2.1
      cases h : S1.kind x.1 x.2.1 with
      | localFill =>
        have hx := x.2.2; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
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
        dsimp only; rw [hαe, hρe, hcapA, hcapB]
        have hmin : 0 < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
            (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := lt_min (hε _) (hε _)
        have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
            (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
          dsimp only [α_cap] at hαle; linarith
        exact ⟨hα0, hα200, hρ8, by rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _),
          by rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)⟩
    · intro k l j; have hk := hkind l j
      cases h : S1.kind l j with
      | localFill =>
        rw [h] at hk
        exact hk.2.mono_right (((subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
          subset_union_right).trans subset_union_left)
      | parallelTorus =>
        rw [h] at hk; exact hk.2.2.2.2.2.2.1.mono_right (subset_iUnion _ k)
    · intro k j; have hk := hkind k j
      have hsub_u : Z_exact ∪ Z_caps ⊆ Z_raw ∪ Z_exact ∪ Z_caps :=
        union_subset (subset_union_right.trans subset_union_left) subset_union_right
      cases h : S1.kind k j with
      | localFill => rw [h] at hk; exact ⟨hk.1.mono_right hsub_u, hk.2.mono_right hsub_u⟩
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        rw [h] at hk
        obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, hFor, _⟩ := hk
        exact ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, hFor⟩
    · intro k j; have hk := hkind k j
      have hsub_e : Z_extra ∪ Z_exact ∪ Z_caps ⊆ Z_raw ∪ Z_exact ∪ Z_caps :=
        Set.union_subset_union_left _ (Set.union_subset_union_left _ hZextra_sub_raw)
      cases h : S1.kind k j with
      | localFill => rw [h] at hk; exact ⟨hk.1.mono_right hsub_e, hk.2.mono_right hsub_e⟩
      | parallelTorus =>
        rw [h] at hk
        obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, _, _⟩ := hk
        exact ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_e⟩
  have hExt : V0Stage1ExtClear S1 := fun k j => by
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; exact sub24Prot_exists_eps_ext_of_extEq hk.2.2.2.2.2.2.2.2
  have hSplit : V0Stage1NeckSplit516 Z_extra S1 := fun k j => by
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, _, hKn_disj, hKn_split⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt,
        hKn_disj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ hZextra_sub_raw)),
        hKn_split⟩
  have hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe := fun m =>
    (hThinDisj m).mono (hRetSubThin m)
      ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left)
  have hClifSubRaw : sub24_08F1_cliffordCoreUnion Qv ⊆ Z_raw ∪ Z_exact ∪ Z_caps :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have hClifStage1 : Disjoint
      ((⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
        s24cLocalFillUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap))
      (sub24_08F1_cliffordCoreUnion Qv) := by
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · refine Set.disjoint_iUnion_left.mpr fun m => Set.disjoint_iUnion_left.mpr fun j => ?_
      have hk := hkind m j
      cases h : S1.kind m j with
      | localFill => rw [h] at hk; exact hk.2.mono_right hClifSubRaw
      | parallelTorus l' sgn' α' ρ' hα' hρ0' hρ' _ _ =>
        rw [h] at hk
        obtain ⟨hα0', _, hα200', _, hρ8', ⟨K_n, _, hsub, hKn_disj, _⟩, _, _, _⟩ := hk
        exact Disjoint.mono_left hsub (Disjoint.union_left (hKn_disj.mono_right hClifSubRaw)
          ((swV3BSub32BalancedLocus_disj_parTorus Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
            l' sgn' hα0' hα200' hρ0' hρ8').mono_right (sub24_08F1_cliffordCoreUnion_sub_balancedLocus Qv)))
    · refine Set.disjoint_iUnion_left.mpr fun m => Set.disjoint_iUnion_left.mpr fun j => ?_
      have hk := hkind m j
      cases h : S1.kind m j with
      | parallelTorus => exact Set.empty_disjoint _
      | localFill => rw [h] at hk; exact hk.1.mono_right hClifSubRaw
    · refine Set.disjoint_iUnion_left.mpr fun m => Set.disjoint_iUnion_right.mpr fun l => ?_
      exact (Qv.swarm_closed_torus_carrier_collar_clear l m).symm.mono_right
        (sub24_08F1_cliffordTorus_sub_closedTorusCarrier Qv hLift l)
  exact ⟨S1, ⟨⟨hClear, hExt, hSplit, ownProbe, hOwn⟩, hClosedLoc⟩, hHalfway,
    fun m l j => (hSphTor l j).mono_left (Set.subset_iUnion (fun m' => Set.range (sph₀ m').sphere.core) m),
    fun m l hml => ((hThinDisj l).mono (hRetSubThin l)
      ((Set.subset_iUnion₂ m hml).trans (Set.subset_union_right.trans Set.subset_union_left))).symm,
    fun m l j hnot => (hSphLoc l j hnot).mono_left (Set.subset_iUnion (fun m' => Set.range (sph₀ m').sphere.core) m),
    fun k => (hρ_le k).trans (min_le_right _ _), hδ_le,
    fun k => (hThinDisj k).mono_right (Set.subset_union_left.trans Set.subset_union_right),
    hClifStage1,
    fun m l hml => (hThinDisj m).mono (hRetSubThin m)
      ((Set.subset_iUnion₂ (s := fun l' (_ : l' ≠ m) => Qv.swarmClosedTorusCarrier l') l hml.symm).trans
        (Set.subset_union_right.trans Set.subset_union_right))⟩

/-- **Clifford-Clear + Balanced-Clear Stage-1 Supply (`sub24_08F1_clifClear_stage1_supply`)**:
Exact upgrade of `swV3BSub32_04A_monotoneExtAngularSupply_balancedClear_uncond` also delivering
`b_clif : Qv.Q.S.κ → ℝ` (`0 < b_clif l`) clearing ALL Stage-1 tori, `.localFill`, and outer collars
for thin full donors (`0 ≤ d < b_clif l`, `0 < α < b_clif l`) PLUS foreign retained-base clearance
at full `d = 1`! -/
theorem sub24_08F1_clifClear_stage1_supply
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (r_res : Qv.Q.S.κ → ℝ) (hr_pos : ∀ l, 0 < r_res l) (hr_le : ∀ l, r_res l ≤ 1 / 4)
    (ρ_user : Qv.Q.S.κ → ℝ) (hρ_user : ∀ k, 0 < ρ_user k) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (Z_res : Set M)
      (b_clif : Qv.Q.S.κ → ℝ),
      cdxUltra25B_angularReserveUnion Qv ⊆ Z_res ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      SwM1DonorSepExtra sep ∧
      (∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ ρ_user k) ∧
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res) ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w : ℝ} (_hα0 : 0 < α) (_hα_hi : α ≤ 1 / 200)
        (hw0 : 0 < w) (_hw_le : w ≤ α / 8)
        (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32)
        {z : Euc4}, r_res l ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T.torusMap (torusChordMap z) ∈ Z_res) ∧
      (∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Disjoint (Set.range (s2bInitCap sep x).disc.core) (swV3BSub32BalancedLocus Qv)) ∧
      (∀ l, 0 < b_clif l) ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w d : ℝ} (_hα0 : 0 < α) (_hα200 : α ≤ 1 / 200)
        (hw0 : 0 < w) (_hw8 : w ≤ α / 8) (_hd0 : 0 ≤ d) (_hd1 : d ≤ 1)
        (_hα_lt : α < b_clif l) (_hd_lt : d < b_clif l)
        {hα16 : |α| ≤ 1 / 16} {hw32 : w ≤ 1 / 32}
        (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32),
        Disjoint (T.torusMap '' (torusNormalScale d '' swarmFullThickTorus4D))
          ((⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
            s24cLocalFillUnion S1 ∪
            (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap))) ∧
      (∀ m l : Qv.Q.S.κ, m ≠ l →
        Disjoint (S1.B.swarmRetainedBase S1.ρ m) (Qv.swarmClosedTorusCarrier l)) := by
  classical
  have hFull := hEx.toFull
  obtain ⟨Z_res, hZcl, hZsub, hZwhit, hZcol, hZcont⟩ :=
    swP1MidJ_exists_extAngularReserveUnion Qv hLift hFull r_res hr_pos hr_le
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by cases c <;> [exact min_le_left _ _; exact le_rfl]
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun _ => min_le_right _ _
  let Z_core : Set M := oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_res
  have hZextra_cl : IsClosed Z_extra :=
    ((oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)).union hZcl
  have hZcar_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) oc.toF3S2.clean.carrierUnion :=
    fun k => disjoint_iUnion_right.mpr fun m =>
      Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm (oc.toF3S2.clean.capB_disj_whitney m k).symm
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((hZcar_whit k).union_right (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right (hZwhit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    ((((disjoint_iUnion_right.mpr fun m => Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
        (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right (hZcol k))
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  have hSphUnion_cl := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph₀
  obtain ⟨bundle⟩ := sub24_exists_preS1_narrowBundle Qv hLift hEx
    oc.toF3S2.carrierUnion_closed (fun k => (hZcar_whit k).symm) sph₀ hSphUnion_cl
  let ρ_eff : Qv.Q.S.κ → ℝ := fun k => min (bundle.ρ_cap k) (ρ_user k)
  obtain ⟨S1, hClearV3_CL, hHalfway, hSphTor, hSphForRet, hSphLoc, hρ_le_eff, hδ_le, hZfor_disj,
      hClifStage1, hForRetCar⟩ :=
    sub24_08F1_exists_clifClear_stage1_handoff_V3 η_fill Qv hLift hEx oc sph₀
      ε (fun i => (hε_bounds i).1) Z_extra hZextra_cl hZextra_whit hZextra_col
      bundle.Z_for bundle.hZfor_cl bundle.hZfor_whit bundle.hZfor_col
      ρ_eff (fun k => lt_min (bundle.hρ_cap k) (hρ_user k)) bundle.δ_cap bundle.hδ_cap
  have hρ_le : ∀ k, (S1.ρ k).1 ≤ bundle.ρ_cap k := fun k => (hρ_le_eff k).trans (min_le_left _ _)
  have hρ_user_le : ∀ k, (S1.ρ k).1 ≤ ρ_user k := fun k => (hρ_le_eff k).trans (min_le_right _ _)
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearV3_CL.1.1.1 x).2.2.2.1, (hClearV3_CL.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx, label := F.label, sgn := F.sgn, offset := F.offset, width := F.width,
    offset_le := F.offset_le, width_pos := F.width_pos, width_le := F.width_le,
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a)),
    finite_fiber := F.finite_fiber }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z_extra :=
    (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z_extra :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra := Set.subset_union_right.trans Set.subset_union_left
  have hClear_car : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClearV3_CL.1.1
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε_bounds hε_capA
    S1 hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClear_car C0
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    sub24_pass012A_rawFamily_narrowShell_256 Qv hLift hEx oc probe sph₀ bundle
      hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.2
      hSphTor hSphForRet hSphLoc hρ_le hδ_le hZfor_disj C0 B
  let sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅ := fun m =>
    (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  let G_all := fun l : Qv.Q.S.κ => sub24_mk_pass2A_narrowGuardData hEx bundle S1 hρ_le hδ_le hZfor_disj l
  have hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)) :=
    fun k j hpar => sub24_guardData_nar_disj_notCar hEx bundle S1 hρ_le hδ_le hZfor_disj k j
      (hHalfway.parTorus_not_mem_carrier k j hpar)
  obtain ⟨SC⟩ := sub24Prot_pass2B_stepC_of_pass2A Qv hLift hFull oc probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3_CL.1.1 hClearV3_CL.1.2.2.1 hClearV3_CL.2
    hHalfway sph G_all hPar_disj_Dnar C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s
  have hKcl : IsClosed (sub24NarrowClosedShellUnionC Qv (1 / 512)) :=
    sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hFull.cornerChart_lf
  have hKsub : sub24NarrowClosedShellUnionC Qv (1 / 512) ⊆ s24cParTorusShellUnion Qv :=
    sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 512)
  obtain ⟨SD⟩ := s24c_stepD_finWhitney_sweep Qv hLift hFull oc S1 C0 B hKcl SC
  obtain ⟨D_sub⟩ := sub24_pullIn_outerAnnulus_hits Qv hLift hFull oc S1 hClear_car C0 B hKcl hKsub SD
  let D := sub24_innerHits_to_s24c D_sub
  obtain ⟨E2⟩ := sub24_stepE2_paired_pushOff_baseCaps_param Qv hLift hFull oc S1 Z_slab
    hZsl_cl hZsl_disj C0 B hKcl D
  obtain ⟨sep, hExtra, hBal⟩ :=
    swV3BSub32_04A_stepF_exact_with_extra_and_balanced Qv hLift hFull oc S1 hClear_car C0 B D E2
  -- Closedness of `Z_s1NoBase` for `sub24_08F1_thinFullDonors_clear_closed_of_clifford_clear`:
  let Z_s1NoBase : Set M :=
    (⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) ∪
      s24cLocalFillUnion S1 ∪
      (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hTor_cl : IsClosed (⋃ m : Qv.Q.S.κ, ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D) := by
    have hlf : LocallyFinite fun m : Qv.Q.S.κ =>
        ⋃ j : Fin (S1.C m).g, (S1.t m).torusMap j '' modelPuncturedTorus4D :=
      (s2b_stage1_thickening_lf S1).subset fun m => by
        rw [S1.stage1_thickening_eq m]; exact Set.subset_union_right
    refine hlf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun j => ?_
    exact (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t m).htor_cd j).continuousOn.mono ((S1.t m).htor_dom j))).isClosed
  have hCol_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed
  have hZs1_cl : IsClosed Z_s1NoBase := (hTor_cl.union (s24cLocalFillUnion_isClosed S1)).union hCol_cl
  choose b_clif hbclif0 hbclif_disj using fun l =>
    sub24_08F1_thinFullDonors_clear_closed_of_clifford_clear
      (Qv.Q.cornerChart l).chart (Qv.Q.cornerChart l).scale_four.le hZs1_cl
      ((hClifStage1.mono_right
        ((Qv.Q.clifford_torus l).symm.subset.trans (Set.subset_iUnion (fun m => (Qv.Q.clifford m).torus) l))).symm)
  have hRetClear : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res := fun m =>
    (hClearV3_CL.1.1.2.2.2.2.1 m).mono_right Set.subset_union_right
  refine ⟨oc, probe, ε, hε_bounds, hε_capA, S1, sep, Z_res, b_clif,
    hZsub, hClearV3_CL, hHalfway, hExtra, hρ_user_le, hRetClear, hZcont, hBal, hbclif0, ?_, hForRetCar⟩
  intro l sgn α w d hα0 hα200 hw0 hw8 hd0 hd1 hαlt hdlt hα16 hw32 T
  refine (hbclif_disj l sgn α w d hα0 hα200 hw0 hw8 hd0 hd1 hαlt hdlt).mono_left ?_
  rintro _ ⟨z, hz, rfl⟩; rw [T.torusMap_eq]; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩

end ClifClearStage1Supply

#print axioms Poincare4DModern.Core.sub24_08F1_cliffordCoreUnion_closed_and_clear
#print axioms Poincare4DModern.Core.sub24_08F1_thinFullDonors_clear_closed_of_clifford_clear
#print axioms Poincare4DModern.Core.sub24_08F1_exists_clifClear_stage1_handoff_V3
#print axioms Poincare4DModern.Core.sub24_08F1_clifClear_stage1_supply

end Poincare4DModern.Core
