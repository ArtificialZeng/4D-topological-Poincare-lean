import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01_SecondSphereFactory4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_01_OutwardCapsAndProbe4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.4` Accelerator — Module 01A: Angular Zone & Norm-Preserving `b_B` Slide Diffeo
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_01A_AngSlideDiffeo4D`)

Provides the self-contained model-space geometry and compactly supported `C^∞` norm-preserving
first-factor angular slide diffeomorphism `s24c_exists_angSlide_diffeo` needed to build
`v0Stage4Obs`-clear, `v0ModelArchedCrescent`-clear, and `swarmLiftParTorus`-clear Round-1
contraction spheres `S_r1 m` in `S24C_01B`:

1. **Angular Support Zone `s24cModelAngZone` & Global Closed Union `s24cAngZoneUnion Qv`**:
   - `s24cModelAngZone := {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 ∧ 1 / 200 ≤ z 1}`.
   - Compact subset of `body.thickening m ∪ range puncture m` disjoint from `ModelWhitneyQuarter`
     (`z 1 = 0`), so `s24cAngZoneUnion Qv` is closed and disjoint from every Whitney core and every
     outer collar — safe to place in `Z_extra` before Stage-1 `S1`.
2. **Norm-Preserving First-Factor Angular Slide `s24c_exists_angSlide_diffeo`**:
   - Given `0 < δ < 1 / 256` and `0 < ε ≤ 1 / 256` (`δ < ε`), builds `ψ_ang : SmoothEucDiffeo 4`
     iterating a small `banachContractionDiffeoEuc` step `F_step`.
   - Leaves `‖euc4FstCLM z‖` and `euc4SndCLM z` identically fixed everywhere.
   - Supported strictly inside `{z | cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ 1 / 200 ≤ z 1 ∧ ‖fst z‖ ≤ 63 / 64 - δ / 4}`,
     so it is `id` on `{‖fst z‖ ≥ 63 / 64 - δ / 4}` (including the shifted hit pole and
     `ModelWhitneyQuarter`) and outside `Metric.ball 0 (7 / 2)`.
3. **Exact Algebraic Clearances of `ψ_ang ∘ v0Scale1 δ` on `v0ModelNeckAndSlab`**:
   - Disjoint from `v0ModelNeckAndSlab`, `v0ModelArchedCrescent`, every `swarmParTorusMap`
     (`0 < α ≤ 1 / 200`, `0 < ρ ≤ α / 8`), AND both attaching boundaries `b_A ∪ b_B`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Angular Support Zone `s24cModelAngZone` & Global Closed Union `s24cAngZoneUnion` -/

section AngZone

/-- Compact model angular zone inside `cliffRhoSq ≤ cliffR0 ^ 2` bounded strictly away from
`ModelWhitneyQuarter` (`z 1 = 0`). -/
def s24cModelAngZone : Set Euc4 :=
  {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 ∧ (1 / 200 : ℝ) ≤ z 1}

lemma s24cModelAngZone_sub_ball2 : s24cModelAngZone ⊆ Metric.ball (0 : Euc4) 2 := fun z hz =>
  (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.1).2.2.2.2

lemma isCompact_s24cModelAngZone : IsCompact s24cModelAngZone := by
  have hcl : IsClosed s24cModelAngZone :=
    (isClosed_le continuous_cliffRhoSq continuous_const).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous)
  exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl
    (s24cModelAngZone_sub_ball2.trans Metric.ball_subset_closedBall)

lemma s24cModelAngZone_disj_whitneyQuarter :
    Disjoint s24cModelAngZone DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  intro z hz hW
  have hz1 : z 1 = 0 := hW.2.1
  linarith [hz.2]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global closed union of lifted `s24cModelAngZone` across all Stage-3 corner charts, suitable for
inclusion in Stage-1 `Z_extra`. -/
def s24cAngZoneUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ m : Qv.Q.S.κ, (Qv.Q.cornerChart m).chart.scaledEmbed '' s24cModelAngZone

lemma s24cAngZone_sub_carrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) :
    (Qv.Q.cornerChart m).chart.scaledEmbed '' s24cModelAngZone ⊆ Qv.swarmClosedTorusCarrier m := by
  rintro _ ⟨z, hz, rfl⟩
  rcases cliffRhoSq_le_mem_stage_union_puncture hz.1 with hD | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq m]; exact ⟨z, hD, rfl⟩
  · right; exact ⟨p, by rw [hLift.puncture_framing_eq m p, hp]⟩

lemma s24cAngZone_sub_imgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    (Qv.Q.cornerChart m).chart.scaledEmbed '' s24cModelAngZone ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
    ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (s24cModelAngZone_sub_ball2 hz)), rfl⟩

lemma s24cAngZoneUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall) :
    IsClosed (s24cAngZoneUnion Qv) := by
  refine (hCorner_lf.subset fun m => s24cAngZone_sub_imgBall Qv m).isClosed_iUnion fun m => ?_
  have hcont : ContinuousOn (Qv.Q.cornerChart m).chart.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    (Qv.Q.cornerChart m).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart m).scale_four.le
  exact (isCompact_s24cModelAngZone.image_of_continuousOn
    (hcont.mono fun z hz => Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (s24cModelAngZone_sub_ball2 hz)))).isClosed

lemma s24cAngZoneUnion_disj_whitney
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.whitney k).core) (s24cAngZoneUnion Qv) := by
  refine disjoint_iUnion_right.mpr fun m => ?_
  by_cases hkm : k = m
  · subst hkm
    rw [Set.disjoint_left]
    rintro x hxW ⟨z, hz, rfl⟩
    have hcar : (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ Qv.swarmClosedTorusCarrier k :=
      s24cAngZone_sub_carrier Qv hLift k ⟨z, hz, rfl⟩
    obtain ⟨w, ⟨hwQ, hw4⟩, hwEq⟩ := Qv.body_own_whitney_model k ⟨hxW, hcar⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (s24cModelAngZone_sub_ball2 hz))
    have hzw : z = w :=
      (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le hz4 hw4 hwEq.symm
    exact Set.disjoint_left.mp s24cModelAngZone_disj_whitneyQuarter hz (hzw ▸ hwQ)
  · exact (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m k (Ne.symm hkm)).symm.mono_right
      (s24cAngZone_sub_carrier Qv hLift m)

lemma s24cAngZoneUnion_disj_collar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (s24cAngZoneUnion Qv) :=
  disjoint_iUnion_right.mpr fun m =>
    (Qv.swarm_closed_torus_carrier_collar_clear m k).symm.mono_right
      (s24cAngZone_sub_carrier Qv hLift m)

end AngZone

/-! ## Section 2: Globally `C^∞` Norm-Preserving First-Factor Angular Slide `s24cAngSlide` -/

section AngSlideDiffeo

private lemma contDiff_norm_sq_euc2 : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
  have heq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => ∑ i : Fin 2, (v i) ^ 2 := by
    funext v; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2

/-- Globally `C^∞` regularized 2D norm equal to `‖v‖` on `‖v‖² ≥ 1/2` and strictly positive everywhere. -/
private def s24cRegNorm2D (v : Euc 2) : ℝ :=
  Real.sqrt (‖v‖ ^ 2 + (1 / 16 : ℝ) ^ 2 * (1 - Real.smoothTransition ((‖v‖ ^ 2 - 1 / 4) / (1 / 4))))

private lemma s24cRegNorm2D_rad_pos (v : Euc 2) :
    0 < ‖v‖ ^ 2 + (1 / 16 : ℝ) ^ 2 * (1 - Real.smoothTransition ((‖v‖ ^ 2 - 1 / 4) / (1 / 4))) := by
  by_cases h : ‖v‖ ^ 2 ≤ 1 / 4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; nlinarith [sq_nonneg ‖v‖]
  · push Not at h
    have hle := Real.smoothTransition.le_one ((‖v‖ ^ 2 - 1 / 4) / (1 / 4))
    nlinarith

private lemma contDiff_s24cRegNorm2D : ContDiff ℝ ∞ s24cRegNorm2D :=
  (contDiff_norm_sq_euc2.add
    (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq_euc2.sub contDiff_const).div_const _))))).sqrt
    fun v => (s24cRegNorm2D_rad_pos v).ne'

private lemma s24cRegNorm2D_eq_norm {v : Euc 2} (hv : (1 / 2 : ℝ) ≤ ‖v‖ ^ 2) :
    s24cRegNorm2D v = ‖v‖ := by
  unfold s24cRegNorm2D
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, add_zero,
    Real.sqrt_sq (norm_nonneg v)]

private lemma s24cRegNorm2D_rotAngle2D (t : ℝ) (v : Euc 2) :
    s24cRegNorm2D (rotAngle2D t v) = s24cRegNorm2D v := by
  unfold s24cRegNorm2D; rw [norm_rotAngle2D]

/-- Globally `C^∞` regularized `cliffRhoSq` agreeing identically with `cliffRhoSq` whenever
`‖fst z‖² ≥ 1/2` and `‖snd z‖² ≥ 1/2`. -/
private def s24cRegRhoSq (z : Euc4) : ℝ :=
  (1 - s24cRegNorm2D (euc4FstCLM z)) ^ 2 + (1 - s24cRegNorm2D (euc4SndCLM z)) ^ 2

private lemma contDiff_s24cRegRhoSq : ContDiff ℝ ∞ s24cRegRhoSq :=
  ((contDiff_const.sub (contDiff_s24cRegNorm2D.comp euc4FstCLM.contDiff)).pow 2).add
    ((contDiff_const.sub (contDiff_s24cRegNorm2D.comp euc4SndCLM.contDiff)).pow 2)

private lemma s24cRegRhoSq_eq_cliffRhoSq {z : Euc4}
    (h1 : (1 / 2 : ℝ) ≤ ‖euc4FstCLM z‖ ^ 2) (h2 : (1 / 2 : ℝ) ≤ ‖euc4SndCLM z‖ ^ 2) :
    s24cRegRhoSq z = cliffRhoSq z := by
  unfold s24cRegRhoSq cliffRhoSq
  rw [s24cRegNorm2D_eq_norm h1, s24cRegNorm2D_eq_norm h2]; ring

private lemma s24cRegRhoSq_ge_half_of_le {z : Euc4} (hz : s24cRegRhoSq z ≤ 1 / 100) :
    (3 / 4 : ℝ) ≤ ‖euc4FstCLM z‖ ∧ (3 / 4 : ℝ) ≤ ‖euc4SndCLM z‖ ∧
    s24cRegRhoSq z = cliffRhoSq z := by
  have h1sq : (1 - s24cRegNorm2D (euc4FstCLM z)) ^ 2 ≤ 1 / 100 := by
    unfold s24cRegRhoSq at hz; nlinarith [sq_nonneg (1 - s24cRegNorm2D (euc4SndCLM z))]
  have h2sq : (1 - s24cRegNorm2D (euc4SndCLM z)) ^ 2 ≤ 1 / 100 := by
    unfold s24cRegRhoSq at hz; nlinarith [sq_nonneg (1 - s24cRegNorm2D (euc4FstCLM z))]
  have hr1 : (9 / 10 : ℝ) ≤ s24cRegNorm2D (euc4FstCLM z) := by nlinarith
  have hr2 : (9 / 10 : ℝ) ≤ s24cRegNorm2D (euc4SndCLM z) := by nlinarith
  have hnorm_ge (v : Euc 2) (h : (9 / 10 : ℝ) ≤ s24cRegNorm2D v) : (3 / 4 : ℝ) ≤ ‖v‖ := by
    have hrad : (9 / 10 : ℝ) ^ 2 ≤ ‖v‖ ^ 2 + (1 / 16 : ℝ) ^ 2 *
        (1 - Real.smoothTransition ((‖v‖ ^ 2 - 1 / 4) / (1 / 4))) := by
      have hsq := Real.sq_sqrt (s24cRegNorm2D_rad_pos v).le
      unfold s24cRegNorm2D at h; nlinarith [Real.sqrt_nonneg (‖v‖ ^ 2 + (1 / 16 : ℝ) ^ 2 *
        (1 - Real.smoothTransition ((‖v‖ ^ 2 - 1 / 4) / (1 / 4))))]
    have h0 := Real.smoothTransition.nonneg ((‖v‖ ^ 2 - 1 / 4) / (1 / 4))
    nlinarith [norm_nonneg v]
  have hf := hnorm_ge (euc4FstCLM z) hr1
  have hs := hnorm_ge (euc4SndCLM z) hr2
  exact ⟨hf, hs, s24cRegRhoSq_eq_cliffRhoSq (by nlinarith) (by nlinarith)⟩

/-- Globally `C^∞` positive denominator equal to `x` for `x ≥ 1/8`. -/
private def s24cSafeDenom (x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + (1 / 16 : ℝ) ^ 2 * (1 - Real.smoothTransition ((x - 1 / 16) / (1 / 16))))

private lemma s24cSafeDenom_rad_pos (x : ℝ) :
    0 < x ^ 2 + (1 / 16 : ℝ) ^ 2 * (1 - Real.smoothTransition ((x - 1 / 16) / (1 / 16))) := by
  by_cases h : x ≤ 1 / 16
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; nlinarith [sq_nonneg x]
  · push Not at h
    have hle := Real.smoothTransition.le_one ((x - 1 / 16) / (1 / 16))
    nlinarith

private lemma contDiff_s24cSafeDenom : ContDiff ℝ ∞ s24cSafeDenom :=
  ((contDiff_id.pow 2).add
    (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))).sqrt
    fun x => (s24cSafeDenom_rad_pos x).ne'

private lemma s24cSafeDenom_pos (x : ℝ) : 0 < s24cSafeDenom x :=
  Real.sqrt_pos.mpr (s24cSafeDenom_rad_pos x)

private lemma s24cSafeDenom_eq_self {x : ℝ} (hx : (1 / 8 : ℝ) ≤ x) : s24cSafeDenom x = x := by
  unfold s24cSafeDenom
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, add_zero,
    Real.sqrt_sq (by linarith)]

private def s24cAngBump (u : ℝ) : ℝ :=
  1 - Real.smoothTransition ((u ^ 2 - (1 / 32 : ℝ) ^ 2) / ((1 / 20 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2))

private lemma contDiff_s24cAngBump : ContDiff ℝ ∞ s24cAngBump :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

private lemma s24cAngBump_bounds (u : ℝ) : 0 ≤ s24cAngBump u ∧ s24cAngBump u ≤ 1 := by
  unfold s24cAngBump
  constructor <;> linarith [Real.smoothTransition.nonneg
      ((u ^ 2 - (1 / 32 : ℝ) ^ 2) / ((1 / 20 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2)),
    Real.smoothTransition.le_one
      ((u ^ 2 - (1 / 32 : ℝ) ^ 2) / ((1 / 20 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2))]

private lemma s24cAngBump_eq_one {u : ℝ} (hu : |u| ≤ 1 / 32) : s24cAngBump u = 1 := by
  unfold s24cAngBump
  have hsq : u ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
  ring

private lemma s24cAngBump_eq_zero {u : ℝ} (hu : (1 / 20 : ℝ) ≤ |u|) : s24cAngBump u = 0 := by
  unfold s24cAngBump
  have hsq : (1 / 20 : ℝ) ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
  have hge : 1 ≤ (u ^ 2 - (1 / 32 : ℝ) ^ 2) / ((1 / 20 : ℝ) ^ 2 - (1 / 32 : ℝ) ^ 2) :=
    (one_le_div (by norm_num)).mpr (by linarith)
  rw [Real.smoothTransition.one_of_one_le hge]; ring

private def s24cPos0Cut (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - 1 / 8) / (1 / 8))

private lemma contDiff_s24cPos0Cut : ContDiff ℝ ∞ s24cPos0Cut :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma s24cPos0Cut_eq_zero {x : ℝ} (hx : x ≤ 1 / 8) : s24cPos0Cut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma s24cPos0Cut_eq_one {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) : s24cPos0Cut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private def s24cRadCut (δ ε : ℝ) (z : Euc4) : ℝ :=
  (1 - Real.smoothTransition ((s24cRegRhoSq z - (cliffR0 ^ 2 + ε / 2)) / (ε / 2))) *
  (1 - Real.smoothTransition ((‖euc4FstCLM z‖ ^ 2 - ((1 - δ) * (63 / 64 : ℝ)) ^ 2) /
    ((63 / 64 - δ / 4) ^ 2 - ((1 - δ) * (63 / 64 : ℝ)) ^ 2)))

private lemma contDiff_s24cRadCut (δ ε : ℝ) : ContDiff ℝ ∞ (s24cRadCut δ ε) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_s24cRegRhoSq.sub contDiff_const).div_const _))).mul
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq_euc2.comp euc4FstCLM.contDiff).sub contDiff_const).div_const _)))

private lemma s24cRadCut_rotAngle2D (δ ε t : ℝ) (z : Euc4) :
    s24cRadCut δ ε (euc2ProdToEuc4 (rotAngle2D t (euc4FstCLM z), euc4SndCLM z)) =
      s24cRadCut δ ε z := by
  unfold s24cRadCut s24cRegRhoSq
  have hf : euc4FstCLM (euc2ProdToEuc4 (rotAngle2D t (euc4FstCLM z), euc4SndCLM z)) =
      rotAngle2D t (euc4FstCLM z) := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hs : euc4SndCLM (euc2ProdToEuc4 (rotAngle2D t (euc4FstCLM z), euc4SndCLM z)) =
      euc4SndCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hf, hs, s24cRegNorm2D_rotAngle2D, norm_rotAngle2D]

private lemma s24cRadCut_eq_one {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 < ε) {z : Euc4}
    (hrho : cliffRhoSq z ≤ cliffR0 ^ 2 + ε / 2) (hε1 : ε ≤ 1 / 256)
    (hf : ‖euc4FstCLM z‖ ≤ (1 - δ) * (63 / 64 : ℝ)) :
    s24cRadCut δ ε z = 1 := by
  have hrho_lt : cliffRhoSq z ≤ (cliffR0 + 1 / 16) ^ 2 := by
    have hpos := cliffR0_pos
    nlinarith
  have hb := cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16]) hrho_lt
  have hreg : s24cRegRhoSq z = cliffRhoSq z :=
    s24cRegRhoSq_eq_cliffRhoSq (by nlinarith [hb.1, cliffR0_lt_16]) (by nlinarith [hb.2.2.1, cliffR0_lt_16])
  have hden_pos : 0 < (63 / 64 - δ / 4) ^ 2 - ((1 - δ) * (63 / 64 : ℝ)) ^ 2 := by nlinarith
  have hnum_le : ‖euc4FstCLM z‖ ^ 2 - ((1 - δ) * (63 / 64 : ℝ)) ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (euc4FstCLM z)]
  unfold s24cRadCut
  rw [hreg,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum_le hden_pos.le)]
  ring

private lemma s24cRadCut_eq_zero_of_not_supp {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) {z : Euc4}
    (h : ¬ (cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ ‖euc4FstCLM z‖ ≤ 63 / 64 - δ / 4)) :
    s24cRadCut δ ε z = 0 := by
  by_cases hreg : s24cRegRhoSq z ≥ cliffR0 ^ 2 + ε
  · unfold s24cRadCut
    have h1 : 1 ≤ (s24cRegRhoSq z - (cliffR0 ^ 2 + ε / 2)) / (ε / 2) :=
      (one_le_div (by linarith)).mpr (by linarith)
    rw [Real.smoothTransition.one_of_one_le h1, sub_self, zero_mul]
  · push Not at hreg
    have hsmall : s24cRegRhoSq z ≤ 1 / 100 := by
      have hcr : cliffR0 ^ 2 = 2 / 64 ^ 2 := by
        unfold cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have heq := (s24cRegRhoSq_ge_half_of_le hsmall).2.2
    rw [heq] at hreg
    have hfgt : 63 / 64 - δ / 4 < ‖euc4FstCLM z‖ := by
      by_contra hle; exact h ⟨hreg.le, not_lt.mp hle⟩
    have hden_pos : 0 < (63 / 64 - δ / 4) ^ 2 - ((1 - δ) * (63 / 64 : ℝ)) ^ 2 := by nlinarith
    have hge1 : 1 ≤ (‖euc4FstCLM z‖ ^ 2 - ((1 - δ) * (63 / 64 : ℝ)) ^ 2) /
        ((63 / 64 - δ / 4) ^ 2 - ((1 - δ) * (63 / 64 : ℝ)) ^ 2) :=
      (one_le_div hden_pos).mpr (by nlinarith [norm_nonneg (euc4FstCLM z)])
    unfold s24cRadCut
    rw [Real.smoothTransition.one_of_one_le hge1, sub_self, mul_zero]

/-- Smooth angular drift rate `g(z)` supported on `s24cRadCut δ ε z > 0 ∧ z 0 > 1/8 ∧ |arctan(z 1/z 0) - 1/16| < 1/20`. -/
private def s24cAngDrift (δ ε : ℝ) (z : Euc4) : ℝ :=
  let v := euc4FstCLM z
  let u := Real.arctan (v 1 / s24cSafeDenom (v 0)) - 1 / 16
  s24cRadCut δ ε z * s24cPos0Cut (v 0) * (u * s24cAngBump u)

private lemma contDiff_s24cAngDrift (δ ε : ℝ) : ContDiff ℝ ∞ (s24cAngDrift δ ε) := by
  have hv0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4FstCLM z) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have hv1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4FstCLM z) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have hu : ContDiff ℝ ∞ (fun z : Euc4 =>
      Real.arctan ((euc4FstCLM z) 1 / s24cSafeDenom ((euc4FstCLM z) 0)) - 1 / 16) :=
    (Real.contDiff_arctan.comp (hv1.div (contDiff_s24cSafeDenom.comp hv0)
      fun z => (s24cSafeDenom_pos _).ne')).sub contDiff_const
  exact ((contDiff_s24cRadCut δ ε).mul (contDiff_s24cPos0Cut.comp hv0)).mul
    (hu.mul (contDiff_s24cAngBump.comp hu))

private lemma s24cAngDrift_supp {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) {z : Euc4} (hne : s24cAngDrift δ ε z ≠ 0) :
    cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1 ∧
    ‖euc4FstCLM z‖ ≤ 63 / 64 - δ / 4 ∧ (1 / 4 : ℝ) ≤ z 0 ∧
    |Real.arctan (z 1 / z 0) - 1 / 16| < 1 / 20 := by
  have hrad : s24cRadCut δ ε z ≠ 0 := fun h => hne (by simp [s24cAngDrift, h])
  have hpos0 : s24cPos0Cut ((euc4FstCLM z) 0) ≠ 0 := fun h => hne (by simp [s24cAngDrift, h])
  have hbmp : s24cAngBump (Real.arctan ((euc4FstCLM z) 1 / s24cSafeDenom ((euc4FstCLM z) 0)) - 1 / 16) ≠ 0 :=
    fun h => hne (by dsimp only [s24cAngDrift]; rw [h]; ring)
  have hrf : cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ ‖euc4FstCLM z‖ ≤ 63 / 64 - δ / 4 := by
    by_contra h; exact hrad (s24cRadCut_eq_zero_of_not_supp hδ0 hδ1 hε0 hε1 h)
  have hz0_gt : (1 / 8 : ℝ) < z 0 := by
    by_contra hle
    exact hpos0 (s24cPos0Cut_eq_zero (not_lt.mp hle))
  have hden : s24cSafeDenom (z 0) = z 0 := s24cSafeDenom_eq_self hz0_gt.le
  have hu_lt : |Real.arctan (z 1 / z 0) - 1 / 16| < 1 / 20 := by
    by_contra hge
    have h0 := s24cAngBump_eq_zero (not_lt.mp hge)
    change s24cAngBump (Real.arctan (z 1 / s24cSafeDenom (z 0)) - 1 / 16) ≠ 0 at hbmp
    rw [hden] at hbmp; exact hbmp h0
  set θ := Real.arctan (z 1 / z 0)
  have hθ_lo : (1 / 80 : ℝ) < θ := by linarith [(abs_lt.mp hu_lt).1]
  have hθ_hi : θ < 9 / 80 := by linarith [(abs_lt.mp hu_lt).2]
  have hpi := Real.two_le_pi
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htan : Real.tan θ = z 1 / z 0 := Real.tan_arctan _
  have htan_lo : (1 / 80 : ℝ) < Real.tan θ := by
    have hsin : (1 / 80 : ℝ) - (1 / 80 : ℝ) ^ 3 / 6 < Real.sin (1 / 80) :=
      Real.sin_gt_sub_cube (by norm_num)
    have hsin_lt : Real.sin (1 / 80) < Real.sin θ :=
      Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hθ_lo
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsin_gt : (1 / 80 : ℝ) - (1 / 80 : ℝ) ^ 3 / 6 < Real.sin θ := by linarith
    have hcos_lt : Real.cos θ < 1 - (1 / 80 : ℝ) ^ 2 / 4 := by
      have h1 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
      nlinarith [hcos_pos, hsin_gt]
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos]
    nlinarith [hsin_gt, hcos_lt]
  have htan_hi : Real.tan θ < 1 / 4 := by
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin_le : Real.sin θ ≤ θ := Real.sin_le (by linarith)
    have hcos_ge : (3 / 4 : ℝ) ≤ Real.cos θ := by
      have h1 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
      nlinarith [hcos_pos, hsin_nn, hsin_le, hθ_hi]
    rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
    nlinarith [hsin_le, hcos_ge, hθ_hi]
  have hrho_lt : cliffRhoSq z ≤ (cliffR0 + 1 / 16) ^ 2 := by
    have hpos := cliffR0_pos; nlinarith [hrf.1]
  have hf_ge : (7 / 8 : ℝ) ≤ ‖euc4FstCLM z‖ := by
    have hb := (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16]) hrho_lt).1
    have hlt := cliffR0_lt_16; linarith
  have hsq : z 0 ^ 2 + z 1 ^ 2 = ‖euc4FstCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
  have hz1_pos : (1 / 80 : ℝ) * z 0 < z 1 := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < z 0)).mp (htan ▸ htan_lo); linarith
  have hz1_hi : z 1 < (1 / 4 : ℝ) * z 0 := by
    have h := (div_lt_iff₀ (by linarith : (0 : ℝ) < z 0)).mp (htan ▸ htan_hi); linarith
  have hz0_ge : (3 / 4 : ℝ) ≤ z 0 := by nlinarith [hz0_gt, hz1_pos, hz1_hi, hsq, hf_ge]
  refine ⟨hrf.1, by nlinarith, hrf.2, by linarith, hu_lt⟩

/-- Single norm-preserving angular slide step in `Euc4`. -/
private def s24cAngStep (δ ε c : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (rotAngle2D (c * s24cAngDrift δ ε z) (euc4FstCLM z), euc4SndCLM z)

private lemma contDiff_s24cAngStep_joint (δ ε : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc4 => s24cAngStep δ ε p.1 p.2) := by
  have hrot : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => rotAngle2D q.1 q.2) := by
    have hEq : (fun q : ℝ × Euc 2 => rotAngle2D q.1 q.2) = fun q =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => match i with
          | ⟨0, _⟩ => Real.cos q.1 * q.2 0 - Real.sin q.1 * q.2 1
          | ⟨1, _⟩ => Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) := by
      funext q; ext i; fin_cases i <;> simp [rotAngle2D]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    have hq0 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => q.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
    have hq1 : ContDiff ℝ ∞ (fun q : ℝ × Euc 2 => q.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    fin_cases i
    · exact ((Real.contDiff_cos.comp contDiff_fst).mul hq0).sub
        ((Real.contDiff_sin.comp contDiff_fst).mul hq1)
    · exact ((Real.contDiff_sin.comp contDiff_fst).mul hq0).add
        ((Real.contDiff_cos.comp contDiff_fst).mul hq1)
  exact euc2ProdToEuc4CLM.contDiff.comp
    ((hrot.comp ((contDiff_fst.mul ((contDiff_s24cAngDrift δ ε).comp contDiff_snd)).prodMk
      (euc4FstCLM.contDiff.comp contDiff_snd))).prodMk (euc4SndCLM.contDiff.comp contDiff_snd))

private lemma s24cAngStep_norms (δ ε c : ℝ) (z : Euc4) :
    ‖euc4FstCLM (s24cAngStep δ ε c z)‖ = ‖euc4FstCLM z‖ ∧
    euc4SndCLM (s24cAngStep δ ε c z) = euc4SndCLM z := by
  unfold s24cAngStep
  have hf : euc4FstCLM (euc2ProdToEuc4 (rotAngle2D (c * s24cAngDrift δ ε z) (euc4FstCLM z), euc4SndCLM z)) =
      rotAngle2D (c * s24cAngDrift δ ε z) (euc4FstCLM z) := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hs : euc4SndCLM (euc2ProdToEuc4 (rotAngle2D (c * s24cAngDrift δ ε z) (euc4FstCLM z), euc4SndCLM z)) =
      euc4SndCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [hf, hs, norm_rotAngle2D]; exact ⟨rfl, rfl⟩

private lemma s24cAngStep_eq_self_of_zero (δ ε c : ℝ) {z : Euc4} (h : s24cAngDrift δ ε z = 0) :
    s24cAngStep δ ε c z = z := by
  unfold s24cAngStep
  rw [h, mul_zero, rotAngle2D_zero]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma s24cAngStep_zero_c (δ ε : ℝ) (z : Euc4) : s24cAngStep δ ε 0 z = z := by
  unfold s24cAngStep; rw [zero_mul, rotAngle2D_zero]; exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma s24cAngStep_eq_self_of_ge3 {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) (c : ℝ) {z : Euc4} (hz : 3 ≤ ‖z‖) :
    s24cAngStep δ ε c z = z := by
  refine s24cAngStep_eq_self_of_zero δ ε c ?_
  by_contra hne
  have hrho := (s24cAngDrift_supp hδ0 hδ1 hε0 hε1 hne).1
  have hlt := (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16])
    (show cliffRhoSq z ≤ (cliffR0 + 1 / 16) ^ 2 by nlinarith [cliffR0_pos])).2.2.2.2
  rw [mem_ball_zero_iff] at hlt; linarith

private lemma exists_s24cAngStep_diffeo_thresh {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 16 ∧
      ∀ c : ℝ, 0 ≤ c → c ≤ c₀ →
        ∃ ψ : SmoothEucDiffeo 4, ∀ z : Euc4, ψ.toEquiv z = s24cAngStep δ ε c z := by
  let H : ℝ × Euc4 → Euc4 := fun p => s24cAngStep δ ε p.1 p.2 - p.2
  have hH_cd : ContDiff ℝ ∞ H := (contDiff_s24cAngStep_joint δ ε).sub contDiff_snd
  let g : ℝ × Euc4 → ℝ := fun p => ‖(fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ Euc4)‖
  have hg_cont : Continuous g :=
    (((ContinuousLinearMap.compL ℝ Euc4 (ℝ × Euc4) Euc4).flip
      (ContinuousLinearMap.inr ℝ ℝ Euc4)).continuous.comp
      (hH_cd.continuous_fderiv (by simp))).norm
  have hg_zero : ∀ z : Euc4, g (0, z) = 0 := fun z => by
    have hcomp : (fderiv ℝ H (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ Euc4) =
        fderiv ℝ (fun w : Euc4 => H (0, w)) z := by
      have hd1 : DifferentiableAt ℝ H (0, z) := (hH_cd.differentiable (by simp)) (0, z)
      have hd2 : HasFDerivAt (fun w : Euc4 => ((0 : ℝ), w)) (ContinuousLinearMap.inr ℝ ℝ Euc4) z := by
        have h : HasFDerivAt (fun w : Euc4 => ((0 : ℝ), w))
            ((0 : Euc4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Euc4)) z :=
          (hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z)
        have heq : ((0 : Euc4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Euc4)) =
            ContinuousLinearMap.inr ℝ ℝ Euc4 :=
          ContinuousLinearMap.ext fun _ => Prod.ext rfl rfl
        exact heq ▸ h
      exact (hd1.hasFDerivAt.comp z hd2).fderiv.symm
    have h0 : (fun w : Euc4 => H (0, w)) = fun _ => (0 : Euc4) := by
      funext w; simp [H, s24cAngStep_zero_c]
    dsimp only [g]; rw [hcomp, h0, fderiv_const_apply, norm_zero]
  -- Tube lemma on `{0} × closedBall 0 3`:
  have hopen : IsOpen {p : ℝ × Euc4 | g p < 1 / 2} := isOpen_lt hg_cont continuous_const
  have hcov : ∀ z : Euc4, ∃ r_z > 0,
      Metric.ball (0 : ℝ) r_z ×ˢ Metric.ball z r_z ⊆ {p : ℝ × Euc4 | g p < 1 / 2} := fun z => by
    obtain ⟨r_z, hr0, hsub⟩ := Metric.isOpen_iff.mp hopen (0, z) (by change g (0, z) < 1 / 2; rw [hg_zero z]; norm_num)
    exact ⟨r_z, hr0, fun p hp => hsub (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hp.1, Metric.mem_ball.mp hp.2⟩)⟩
  choose r_z hr_pos hr_sub using hcov
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Euc4) 3).elim_finite_subcover
    (fun z => Metric.ball z (r_z z)) (fun z => Metric.isOpen_ball)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hr_pos z)⟩)
  have hs_ne : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 := hs (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 3))
    simp [hemp] at h0
  let r_min : ℝ := s.inf' hs_ne r_z
  have hrmin_pos : 0 < r_min := (Finset.lt_inf'_iff hs_ne).mpr fun z _ => hr_pos z
  refine ⟨min (1 / 16) (r_min / 2), lt_min (by norm_num) (half_pos hrmin_pos), min_le_left _ _,
    fun c hc0 hcle => ?_⟩
  have hbd : ∀ z : Euc4, ‖fderiv ℝ (fun w => s24cAngStep δ ε c w - w) z‖ ≤ 1 / 2 := fun z => by
    by_cases hz : ‖z‖ ≤ 3
    · have hmem := hs (mem_closedBall_zero_iff.mpr hz)
      rcases Set.mem_iUnion₂.mp hmem with ⟨z₀, hz₀s, hzz₀⟩
      have hc_lt : c < r_z z₀ := by
        have h1 : c ≤ r_min / 2 := hcle.trans (min_le_right _ _)
        have h2 : r_min ≤ r_z z₀ := Finset.inf'_le r_z hz₀s
        linarith
      have hcz : (c, z) ∈ Metric.ball (0 : ℝ) (r_z z₀) ×ˢ Metric.ball z₀ (r_z z₀) :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hc0]; exact hc_lt, hzz₀⟩
      have hg_lt : g (c, z) < 1 / 2 := hr_sub z₀ hcz
      have hcomp : (fderiv ℝ H (c, z)).comp (ContinuousLinearMap.inr ℝ ℝ Euc4) =
          fderiv ℝ (fun w : Euc4 => H (c, w)) z := by
        have hd1 : DifferentiableAt ℝ H (c, z) := (hH_cd.differentiable (by simp)) (c, z)
        have hd2 : HasFDerivAt (fun w : Euc4 => (c, w)) (ContinuousLinearMap.inr ℝ ℝ Euc4) z := by
          have h : HasFDerivAt (fun w : Euc4 => (c, w))
              ((0 : Euc4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Euc4)) z :=
            (hasFDerivAt_const c z).prodMk (hasFDerivAt_id z)
          have heq : ((0 : Euc4 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Euc4)) =
              ContinuousLinearMap.inr ℝ ℝ Euc4 :=
            ContinuousLinearMap.ext fun _ => Prod.ext rfl rfl
          exact heq ▸ h
        exact (hd1.hasFDerivAt.comp z hd2).fderiv.symm
      exact (show ‖fderiv ℝ (fun w => H (c, w)) z‖ = g (c, z) by dsimp only [g]; rw [hcomp]).symm ▸
        hg_lt.le
    · have hev : (fun w => s24cAngStep δ ε c w - w) =ᶠ[𝓝 z] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hz)]
          with w hw
        rw [s24cAngStep_eq_self_of_ge3 hδ0 hδ1 hε0 hε1 c hw.le, sub_self]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
  have hcd_pert : ContDiff ℝ ∞ (fun w => s24cAngStep δ ε c w - w) :=
    ((contDiff_s24cAngStep_joint δ ε).comp (contDiff_const.prodMk contDiff_id)).sub contDiff_id
  let ψ : SmoothEucDiffeo 4 := banachContractionDiffeoEuc _ hcd_pert hbd
  refine ⟨ψ, fun z => ?_⟩
  change z + (s24cAngStep δ ε c z - z) = s24cAngStep δ ε c z; abel

private lemma euc2_eq_norm_rotAngle2D_arctan {v : Euc 2} (hv0 : 0 < v 0) :
    v = ‖v‖ • rotAngle2D (Real.arctan (v 1 / v 0)) torusBaseE0 := by
  have hsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm_pos : 0 < ‖v‖ := by
    have : 0 < ‖v‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg v]
  have hrt : Real.sqrt (1 + (v 1 / v 0) ^ 2) = ‖v‖ / v 0 := by
    have h1 : 1 + (v 1 / v 0) ^ 2 = (‖v‖ / v 0) ^ 2 := by
      field_simp [hv0.ne']; linarith
    rw [h1, Real.sqrt_sq (div_nonneg hnorm_pos.le hv0.le)]
  ext i; fin_cases i
  · simp [rotAngle2D, torusBaseE0, Real.cos_arctan, hrt]
    field_simp [hv0.ne', hnorm_pos.ne']
  · simp [rotAngle2D, torusBaseE0, Real.sin_arctan, hrt]
    field_simp [hv0.ne', hnorm_pos.ne']

private lemma rotAngle2D_add_base (α β : ℝ) :
    rotAngle2D α (rotAngle2D β torusBaseE0) = rotAngle2D (α + β) torusBaseE0 := by
  ext i; fin_cases i
  · simp [rotAngle2D, torusBaseE0, Real.cos_add]
  · simp [rotAngle2D, torusBaseE0, Real.sin_add]

private lemma rotAngle2D_smul_vec (t r : ℝ) (v : Euc 2) :
    rotAngle2D t (r • v) = r • rotAngle2D t v := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma s24cAngStep_rev_step {δ ε c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 256) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 16)
    {z : Euc4} (hrad : s24cRadCut δ ε z = 1) (hf : (7 / 8 : ℝ) ≤ ‖euc4FstCLM z‖)
    (hz'_pos : 0 < (s24cAngStep δ ε c z) 0)
    (hz'_ang : |Real.arctan ((s24cAngStep δ ε c z) 1 / (s24cAngStep δ ε c z) 0) - 1 / 16| ≤ 1 / 60) :
    0 < z 0 ∧ |Real.arctan (z 1 / z 0) - 1 / 16| ≤ 1 / 60 ∧
      Real.arctan ((s24cAngStep δ ε c z) 1 / (s24cAngStep δ ε c z) 0) - 1 / 16 =
        (1 + c) * (Real.arctan (z 1 / z 0) - 1 / 16) := by
  by_cases hdr : s24cAngDrift δ ε z = 0
  · have hfix : s24cAngStep δ ε c z = z := s24cAngStep_eq_self_of_zero δ ε c hdr
    rw [hfix] at hz'_pos hz'_ang ⊢
    set θ := Real.arctan (z 1 / z 0)
    have hθ_lo : (1 / 32 : ℝ) < θ := by linarith [(abs_le.mp hz'_ang).1]
    have hθ_hi : θ < 1 / 12 := by linarith [(abs_le.mp hz'_ang).2]
    have hpi := Real.two_le_pi
    have hcos_ge : (3 / 4 : ℝ) ≤ Real.cos θ := by
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hsin : Real.sin θ ≤ θ := Real.sin_le (by linarith)
      have hpos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hsq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
      nlinarith
    have hz0_eq : z 0 = ‖euc4FstCLM z‖ * Real.cos θ := by
      have hv := congrArg (fun w : Euc 2 => w 0) (euc2_eq_norm_rotAngle2D_arctan (v := euc4FstCLM z) hz'_pos)
      simpa [rotAngle2D, torusBaseE0, euc4FstCLM, euc4ToEuc2Prod] using hv
    have hz0_ge : (1 / 4 : ℝ) ≤ z 0 := by nlinarith
    have hden : s24cSafeDenom (z 0) = z 0 := s24cSafeDenom_eq_self (by linarith)
    have hpos1 : s24cPos0Cut (z 0) = 1 := s24cPos0Cut_eq_one hz0_ge
    have hbmp1 : s24cAngBump (θ - 1 / 16) = 1 := s24cAngBump_eq_one (by linarith [hz'_ang])
    have hu0 : θ - 1 / 16 = 0 := by
      dsimp only [s24cAngDrift] at hdr
      change s24cRadCut δ ε z * s24cPos0Cut (z 0) *
        ((Real.arctan (z 1 / s24cSafeDenom (z 0)) - 1 / 16) *
          s24cAngBump (Real.arctan (z 1 / s24cSafeDenom (z 0)) - 1 / 16)) = 0 at hdr
      rw [hrad, hpos1, hden, hbmp1] at hdr
      simpa [θ] using hdr
    exact ⟨hz'_pos, hz'_ang, by rw [hu0, mul_zero]⟩
  · obtain ⟨-, -, -, hz0_ge, hu_lt⟩ := s24cAngDrift_supp hδ0 hδ1 hε0 hε1 hdr
    set θ := Real.arctan (z 1 / z 0)
    set u := θ - 1 / 16
    have hz0_pos : 0 < z 0 := by linarith
    have hden : s24cSafeDenom (z 0) = z 0 := s24cSafeDenom_eq_self (by linarith)
    have hpos1 : s24cPos0Cut (z 0) = 1 := s24cPos0Cut_eq_one hz0_ge
    have hdr_eq : s24cAngDrift δ ε z = u * s24cAngBump u := by
      dsimp only [s24cAngDrift]
      change s24cRadCut δ ε z * s24cPos0Cut (z 0) *
        ((Real.arctan (z 1 / s24cSafeDenom (z 0)) - 1 / 16) *
          s24cAngBump (Real.arctan (z 1 / s24cSafeDenom (z 0)) - 1 / 16)) = _
      rw [hrad, hpos1, hden]; simp [θ, u]
    have hfst_z : euc4FstCLM z = ‖euc4FstCLM z‖ • rotAngle2D θ torusBaseE0 :=
      euc2_eq_norm_rotAngle2D_arctan (v := euc4FstCLM z) hz0_pos
    have hfst_z' : euc4FstCLM (s24cAngStep δ ε c z) =
        ‖euc4FstCLM z‖ • rotAngle2D (θ + c * (u * s24cAngBump u)) torusBaseE0 := by
      unfold s24cAngStep
      have h1 : euc4FstCLM (euc2ProdToEuc4 (rotAngle2D (c * s24cAngDrift δ ε z) (euc4FstCLM z), euc4SndCLM z)) =
          rotAngle2D (c * s24cAngDrift δ ε z) (euc4FstCLM z) := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, hdr_eq]
      conv_lhs => rw [hfst_z]
      rw [rotAngle2D_smul_vec, rotAngle2D_add_base, add_comm]
    set θ' := θ + c * (u * s24cAngBump u)
    have hbmp_b := s24cAngBump_bounds u
    have hfac_ge : 1 ≤ 1 + c * s24cAngBump u := by nlinarith
    have hfac_le : 1 + c * s24cAngBump u ≤ 17 / 16 := by nlinarith
    have hu'_eq : θ' - 1 / 16 = u * (1 + c * s24cAngBump u) := by dsimp only [θ', u]; ring
    have hθ'_bounds : -(Real.pi / 2) < θ' ∧ θ' < Real.pi / 2 := by
      have hpi := Real.two_le_pi
      have hcu : |c * (u * s24cAngBump u)| ≤ (1 / 16) * (1 / 20) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hbmp_b.1]
        have h1 : |u| * s24cAngBump u ≤ 1 / 20 := by nlinarith [abs_nonneg u, hu_lt]
        nlinarith
      constructor <;> linarith [(abs_lt.mp hu_lt).1, (abs_lt.mp hu_lt).2, (abs_le.mp hcu).1, (abs_le.mp hcu).2]
    have hcos'_pos : 0 < Real.cos θ' := Real.cos_pos_of_mem_Ioo hθ'_bounds
    have hnorm_pos : 0 < ‖euc4FstCLM z‖ := by linarith
    have hz'0 : (s24cAngStep δ ε c z) 0 = ‖euc4FstCLM z‖ * Real.cos θ' := by
      have h := congrArg (fun w : Euc 2 => w 0) hfst_z'
      simpa [rotAngle2D, torusBaseE0, euc4FstCLM, euc4ToEuc2Prod] using h
    have hz'1 : (s24cAngStep δ ε c z) 1 = ‖euc4FstCLM z‖ * Real.sin θ' := by
      have h := congrArg (fun w : Euc 2 => w 1) hfst_z'
      simpa [rotAngle2D, torusBaseE0, euc4FstCLM, euc4ToEuc2Prod] using h
    have harctan' : Real.arctan ((s24cAngStep δ ε c z) 1 / (s24cAngStep δ ε c z) 0) = θ' := by
      rw [hz'1, hz'0, mul_div_mul_left _ _ hnorm_pos.ne', ← Real.tan_eq_sin_div_cos,
        Real.arctan_tan hθ'_bounds.1 hθ'_bounds.2]
    rw [harctan'] at hz'_ang ⊢
    have hu_le : |u| ≤ 1 / 60 := by
      have hmul : |u| * (1 + c * s24cAngBump u) = |θ' - 1 / 16| := by
        rw [hu'_eq, abs_mul, abs_of_nonneg (show 0 ≤ 1 + c * s24cAngBump u by linarith)]
      nlinarith [abs_nonneg u]
    have hbmp1 : s24cAngBump u = 1 := s24cAngBump_eq_one (by linarith)
    refine ⟨hz0_pos, hu_le, ?_⟩
    rw [hu'_eq, hbmp1, mul_one, mul_comm]

private lemma swarmShiftAngle_dev_bounds_eighth {t : ℝ} (ht : |t| ≤ 1 / 8) :
    |swarmShiftAngle t - 1 / 16| < 1 / 60 := by
  have hodd : ∀ x : ℝ, swarmShiftAngle (-x) - 1 / 16 = -(swarmShiftAngle x - 1 / 16) := fun x => by
    unfold swarmShiftAngle; rw [Real.sin_neg]; ring
  have hhi : swarmShiftAngle (1 / 8) - 1 / 16 < 1 / 60 := by
    have hsin : (1 / 8 : ℝ) - (1 / 8 : ℝ) ^ 3 / 6 < Real.sin (1 / 8) :=
      Real.sin_gt_sub_cube (by norm_num)
    unfold swarmShiftAngle; linarith
  have hlo : -(1 / 60 : ℝ) < swarmShiftAngle (-(1 / 8)) - 1 / 16 := by
    rw [hodd]; linarith
  have hm1 := strictMono_swarmShiftAngle.monotone (abs_le.mp ht).1
  have hm2 := strictMono_swarmShiftAngle.monotone (abs_le.mp ht).2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma swarmShiftAngle_preLong_outside_128 (s : ℝ) :
    ∀ k : ℤ, (1 / 128 : ℝ) < |swarmShiftAngle (swarmThetaPreLong s) + k * (2 * Real.pi) - 1 / 16| := by
  intro k
  have hodd : swarmShiftAngle (-(1 / 16)) - 1 / 16 = -(swarmShiftAngle (1 / 16) - 1 / 16) := by
    unfold swarmShiftAngle; rw [Real.sin_neg]; ring
  have h16_gt : (1 / 128 : ℝ) < swarmShiftAngle (1 / 16) - 1 / 16 := by
    have hsin : Real.sin (1 / 16) < 1 / 16 := Real.sin_lt (by norm_num)
    unfold swarmShiftAngle; linarith
  have hm16_lt : swarmShiftAngle (-(1 / 16)) - 1 / 16 < -(1 / 128 : ℝ) := by
    rw [hodd]; linarith
  have hlo := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s).1
  have hhi := strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s).2
  have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
    have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi); rw [sub_add_cancel] at h; linarith
  rw [hper] at hlo
  have hpi := Real.two_le_pi
  have hcases : k ≤ 0 ∨ 1 ≤ k := by omega
  rcases hcases with hk0 | hk1
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    have hneg : swarmShiftAngle (swarmThetaPreLong s) + k * (2 * Real.pi) - 1 / 16 < -(1 / 128 : ℝ) := by
      nlinarith
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hpos : (1 / 128 : ℝ) < swarmShiftAngle (swarmThetaPreLong s) + k * (2 * Real.pi) - 1 / 16 := by
      nlinarith
    exact lt_of_lt_of_le hpos (le_abs_self _)

private def s24cIterDiffeo (ψ : SmoothEucDiffeo 4) : ℕ → SmoothEucDiffeo 4
  | 0 => SmoothEucDiffeo.refl 4
  | n + 1 => (s24cIterDiffeo ψ n).trans ψ

private lemma s24c_cos_sub_sin_gt_half {t : ℝ} (ht : |t| ≤ 1 / 8) :
    (1 / 2 : ℝ) < Real.cos t - Real.sin t := by
  have hpi := Real.two_le_pi
  have hsin : |Real.sin t| ≤ 1 / 8 := (Real.abs_sin_le_abs).trans ht
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hcos_sq : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
  have hsin_sq : Real.sin t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs (Real.sin t)]; nlinarith [abs_nonneg (Real.sin t)]
  have hcos_ge : (3 / 4 : ℝ) ≤ Real.cos t := by nlinarith
  linarith [(abs_le.mp hsin).2]

set_option maxHeartbeats 600000 in
/-- **Norm-Preserving First-Factor Angular Slide Diffeomorphism (`s24c_exists_angSlide_diffeo`)**:
Given `0 < δ < 1 / 256` and `0 < ε ≤ 1 / 256` with `δ < ε`, produces `ψ_ang : SmoothEucDiffeo 4`
that:
1. Preserves `‖euc4FstCLM z‖` and `euc4SndCLM z` identically everywhere;
2. Moves only points inside `{z | cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ 1 / 200 ≤ z 1 ∧ ‖fst z‖ ≤ 63 / 64 - δ / 4}`
   (and maps that set into itself, fixing `{‖fst z‖ ≥ 63 / 64 - δ / 4}` and `{‖z‖ ≥ 3}`);
3. Separates `v0Scale1 δ '' v0ModelNeckAndSlab` completely from `v0ModelNeckAndSlab`,
   `v0ModelArchedCrescent`, all `swarmParTorusMap` (`0 < α ≤ 1/200, 0 < ρ ≤ α/8`), and BOTH
   attaching boundaries `b_A ∪ b_B`! -/
theorem s24c_exists_angSlide_diffeo {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ256 : δ < 1 / 256) (hε0 : 0 < ε) (hε256 : ε ≤ 1 / 256) (hδε : δ < ε) :
    ∃ ψ_ang : SmoothEucDiffeo 4,
      (∀ z : Euc4, ‖euc4FstCLM (ψ_ang.toEquiv z)‖ = ‖euc4FstCLM z‖ ∧
        euc4SndCLM (ψ_ang.toEquiv z) = euc4SndCLM z) ∧
      (∀ z : Euc4, ψ_ang.toEquiv z ≠ z →
        cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1 ∧
        ‖euc4FstCLM z‖ ≤ 63 / 64 - δ / 4) ∧
      (∀ z : Euc4, ψ_ang.toEquiv z ≠ z →
        cliffRhoSq (ψ_ang.toEquiv z) ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ (ψ_ang.toEquiv z) 1 ∧
        ‖euc4FstCLM (ψ_ang.toEquiv z)‖ ≤ 63 / 64 - δ / 4) ∧
      (∀ z : Euc4, 3 ≤ ‖z‖ → ψ_ang.toEquiv z = z) ∧
      (∀ z : Euc4, 63 / 64 - δ / 4 < ‖euc4FstCLM z‖ → ψ_ang.toEquiv z = z) ∧
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab) v0ModelNeckAndSlab ∧
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab) v0ModelArchedCrescent ∧
      (∀ (sgn : Bool) {α ρ : ℝ}, 0 < α → α ≤ 1 / 200 → 0 < ρ → ρ ≤ α / 8 →
        Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab)
          (swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D)) ∧
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab)
        (Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map ∪
         Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) := by
  have hδ1 : δ < 1 := by linarith
  obtain ⟨c₀, hc0_pos, hc0_le16, hc0_mk⟩ := exists_s24cAngStep_diffeo_thresh hδ0 hδ1 hε0 hε256
  obtain ⟨ψ_step, hψ_step⟩ := hc0_mk c₀ hc0_pos.le le_rfl
  let K : ℕ := Nat.ceil (3 / c₀) + 1
  have hK : (3 : ℝ) < (1 + c₀) ^ K := by
    have hbern : 1 + (K : ℝ) * c₀ ≤ (1 + c₀) ^ K := one_add_mul_le_pow (by linarith) K
    have hceil : 3 / c₀ ≤ (Nat.ceil (3 / c₀) : ℝ) := Nat.le_ceil _
    have hKcast : (K : ℝ) = (Nat.ceil (3 / c₀) : ℝ) + 1 := by simp [K]
    have hmul : 3 ≤ (Nat.ceil (3 / c₀) : ℝ) * c₀ := (div_le_iff₀ hc0_pos).mp hceil
    nlinarith
  let iter : ℕ → SmoothEucDiffeo 4 := s24cIterDiffeo ψ_step
  have hiter_eq : ∀ n z, (iter n).toEquiv z = (s24cAngStep δ ε c₀)^[n] z := fun n => by
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      change ψ_step.toEquiv ((iter n).toEquiv z) = _
      rw [hψ_step, ih, Function.iterate_succ_apply']
  have hiter_norms : ∀ n z, ‖euc4FstCLM ((iter n).toEquiv z)‖ = ‖euc4FstCLM z‖ ∧
      euc4SndCLM ((iter n).toEquiv z) = euc4SndCLM z := fun n => by
    induction n with
    | zero => intro z; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro z
      change ‖euc4FstCLM (ψ_step.toEquiv ((iter n).toEquiv z))‖ = _ ∧
        euc4SndCLM (ψ_step.toEquiv ((iter n).toEquiv z)) = _
      rw [hψ_step, (s24cAngStep_norms δ ε c₀ _).1, (s24cAngStep_norms δ ε c₀ _).2]
      exact ih z
  have hiter_radCut : ∀ n z, s24cRadCut δ ε ((iter n).toEquiv z) = s24cRadCut δ ε z := fun n => by
    induction n with
    | zero => intro z; rfl
    | succ n ih =>
      intro z
      change s24cRadCut δ ε (ψ_step.toEquiv ((iter n).toEquiv z)) = _
      rw [hψ_step, s24cAngStep, s24cRadCut_rotAngle2D, ih]
  let S_supp : Set Euc4 := {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1 ∧
    ‖euc4FstCLM z‖ ≤ 63 / 64 - δ / 4}
  have hstep_fix_out : ∀ z, z ∉ S_supp → ψ_step.toEquiv z = z := fun z hz => by
    rw [hψ_step]
    refine s24cAngStep_eq_self_of_zero δ ε c₀ ?_
    by_contra hne
    have hs := s24cAngDrift_supp hδ0 hδ1 hε0 hε256 hne
    exact hz ⟨hs.1, hs.2.1, hs.2.2.1⟩
  have hiter_fix_out : ∀ n z, z ∉ S_supp → (iter n).toEquiv z = z := fun n => by
    induction n with
    | zero => intro z _; rfl
    | succ n ih =>
      intro z hz
      change ψ_step.toEquiv ((iter n).toEquiv z) = z
      rw [ih z hz, hstep_fix_out z hz]
  let ψ_ang := iter K
  have hsupp_in : ∀ z, ψ_ang.toEquiv z ≠ z → z ∈ S_supp := fun z hne => by
    by_contra hnot; exact hne (hiter_fix_out K z hnot)
  have hsupp_out : ∀ z, ψ_ang.toEquiv z ≠ z → ψ_ang.toEquiv z ∈ S_supp := fun z hne => by
    by_contra hnot
    have hfix := hiter_fix_out K (ψ_ang.toEquiv z) hnot
    exact hne (ψ_ang.toEquiv.injective hfix)
  -- Reverse induction across `K` steps on `s24cRadCut = 1 ∧ 7/8 ≤ ‖fst‖`:
  have hrev_K : ∀ n z, s24cRadCut δ ε z = 1 → (7 / 8 : ℝ) ≤ ‖euc4FstCLM z‖ →
      0 < ((iter n).toEquiv z) 0 →
      |Real.arctan (((iter n).toEquiv z) 1 / ((iter n).toEquiv z) 0) - 1 / 16| ≤ 1 / 60 →
      0 < z 0 ∧ |Real.arctan (z 1 / z 0) - 1 / 16| ≤ 1 / 60 ∧
        Real.arctan (((iter n).toEquiv z) 1 / ((iter n).toEquiv z) 0) - 1 / 16 =
          (1 + c₀) ^ n * (Real.arctan (z 1 / z 0) - 1 / 16) := fun n => by
    induction n with
    | zero => intro z _ _ h0 h1; exact ⟨h0, h1, by simp [iter, s24cIterDiffeo, SmoothEucDiffeo.refl]⟩
    | succ n ih =>
      intro z hrad hf hpos hang
      have hstep_eq : (iter (n + 1)).toEquiv z = s24cAngStep δ ε c₀ ((iter n).toEquiv z) := by
        change ψ_step.toEquiv ((iter n).toEquiv z) = _; rw [hψ_step]
      rw [hstep_eq] at hpos hang ⊢
      have hrad_n : s24cRadCut δ ε ((iter n).toEquiv z) = 1 := (hiter_radCut n z).trans hrad
      have hf_n : (7 / 8 : ℝ) ≤ ‖euc4FstCLM ((iter n).toEquiv z)‖ := (hiter_norms n z).1 ▸ hf
      obtain ⟨hpos_n, hang_n, hmul_n⟩ :=
        s24cAngStep_rev_step hδ0 hδ1 hε0 hε256 hc0_pos.le hc0_le16 hrad_n hf_n hpos hang
      obtain ⟨hpos_0, hang_0, hmul_0⟩ := ih z hrad hf hpos_n hang_n
      exact ⟨hpos_0, hang_0, by rw [hmul_n, hmul_0, pow_succ']; ring⟩
  -- Key helper: `ψ_ang (v0Scale1 δ z) = v0Scale1 δ z` whenever `63/64 - δ/4 < ‖fst (v0Scale1 δ z)‖`:
  have hfix_gt : ∀ z : Euc4, 63 / 64 - δ / 4 < ‖euc4FstCLM z‖ → ψ_ang.toEquiv z = z := fun z hgt =>
    hiter_fix_out K z fun hs => not_le_of_gt hgt hs.2.2
  have hfix_ge3 : ∀ z : Euc4, 3 ≤ ‖z‖ → ψ_ang.toEquiv z = z := fun z hz3 =>
    hiter_fix_out K z fun hs => by
      have hlt := (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16])
        (show cliffRhoSq z ≤ (cliffR0 + 1 / 16) ^ 2 by nlinarith [cliffR0_pos, hs.1])).2.2.2.2
      rw [mem_ball_zero_iff] at hlt; linarith
  -- Auxiliary norm comparison for `v0Scale1 δ z` on `v0ModelNeckAndSlab`:
  have hsc_fst_lt_self : ∀ z ∈ v0ModelNeckAndSlab,
      ‖euc4FstCLM (ψ_ang.toEquiv (v0Scale1 δ z))‖ = (1 - δ) * ‖euc4FstCLM z‖ ∧
      euc4SndCLM (ψ_ang.toEquiv (v0Scale1 δ z)) = euc4SndCLM z := fun z hz => by
    have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp (v0ModelNeckAndSlab_subset_ball2 hz)).le
    rw [(hiter_norms K _).1, (hiter_norms K _).2, v0Scale1_fst_of_le2 δ hz2, v0Scale1_snd,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    exact ⟨rfl, rfl⟩
  -- Disjointness from `v0ModelNeckAndSlab`:
  have hdisj_ns : Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab) v0ModelNeckAndSlab := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hw
    dsimp only at hw
    have hw_f : (63 / 64 : ℝ) ≤ ‖euc4FstCLM (ψ_ang.toEquiv (v0Scale1 δ z))‖ :=
      (v0ModelNeckAndSlab_norm_bounds hw).1
    by_cases hgt : 63 / 64 - δ / 4 < ‖euc4FstCLM (v0Scale1 δ z)‖
    · rw [hfix_gt _ hgt] at hw
      exact Set.disjoint_left.mp (v0Scale1_neckAndSlab_disjoint_self hδ0 hδ1) ⟨z, hz, rfl⟩ hw
    · push Not at hgt
      rw [(hiter_norms K _).1] at hw_f; linarith
  -- Disjointness from `v0ModelArchedCrescent`:
  have hdisj_cresc : Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab) v0ModelArchedCrescent := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hw
    dsimp only at hw
    obtain ⟨hw_f, -, -, -, -, -, hw_cases⟩ := v0ModelArchedCrescent_bounds hw
    by_cases hgt : 63 / 64 - δ / 4 < ‖euc4FstCLM (v0Scale1 δ z)‖
    · rw [hfix_gt _ hgt] at hw hw_f hw_cases
      have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp (v0ModelNeckAndSlab_subset_ball2 hz)).le
      rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨_, hp2⟩, rfl⟩
      · obtain ⟨hfst_u, hfst_n, hsnd_n, _, _, _⟩ := v0ModelExactNeck_fst_snd hu
        by_cases hs_gt : (235 / 1000 : ℝ) < (u.1 2) ^ 2
        · have hr1 : swarmR1 (u.1 2) = 63 / 64 := swarmR1_eq_63_64 (by linarith)
          rw [v0Scale1_fst_of_le2 δ hz2, norm_smul, Real.norm_of_nonneg (by linarith), hfst_n, hr1] at hw_f
          linarith
        · have hsnd1 : ‖euc4SndCLM (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0)))‖ = 1 := by
            rw [v0Scale1_snd, hsnd_n, swarmBeta_eq_zero (not_lt.mp hs_gt)]; norm_num
          rcases hw_cases with hlt1 | ⟨s', hs', hfst_s', _⟩
          · linarith
          · have hsc := v0Scale1_fst_of_le2 δ hz2
            rw [hfst_u, smul_smul] at hsc
            have hEq_f : ((1 - δ) * swarmR1 (u.1 2)) •
                rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 =
                swarmR1 s' • rotAngle2D (swarmShiftAngle (swarmThetaPreLong s')) torusBaseE0 :=
              hsc.symm.trans hfst_s'
            have hnorm_eq : (1 - δ) * swarmR1 (u.1 2) = swarmR1 s' := by
              have h := congrArg norm hEq_f
              have hr1_nn : 0 ≤ swarmR1 (u.1 2) := by linarith [(swarmR1_bounds (u.1 2)).1]
              have hr1'_nn : 0 ≤ swarmR1 s' := by linarith [(swarmR1_bounds s').1]
              have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
                rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
              simpa [norm_smul, hrot1, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 - δ by linarith),
                abs_of_nonneg hr1_nn, abs_of_nonneg hr1'_nn] using h
            have hrot_eq : rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 =
                rotAngle2D (swarmShiftAngle (swarmThetaPreLong s')) torusBaseE0 := by
              rw [hnorm_eq] at hEq_f
              have hr1'_pos : 0 < swarmR1 s' := by linarith [(swarmR1_bounds s').1]
              exact smul_right_injective (Euc 2) hr1'_pos.ne' hEq_f
            -- Equal angles ⇒ equal `swarmR1`:
            have hαβ : swarmShiftAngle (swarmThetaPreLong (u.1 2)) = swarmShiftAngle (swarmThetaPreLong s') := by
              set α := swarmShiftAngle (swarmThetaPreLong (u.1 2))
              set β := swarmShiftAngle (swarmThetaPreLong s')
              have hcos : Real.cos α = Real.cos β := by
                simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hrot_eq
              have hsin : Real.sin α = Real.sin β := by
                simpa [rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hrot_eq
              have hss : Real.sin (α - β) = 0 := by rw [Real.sin_sub, hsin, hcos]; ring
              have hcc : Real.cos (α - β) = 1 := by rw [Real.cos_sub, hcos, hsin]; linarith [Real.cos_sq_add_sin_sq β]
              have hper : swarmShiftAngle (1 / 16 - 2 * Real.pi) = swarmShiftAngle (1 / 16) - 2 * Real.pi := by
                have h := swarmShiftAngle_add_two_pi (1 / 16 - 2 * Real.pi); rw [sub_add_cancel] at h; linarith
              have hlt_a := strictMono_swarmShiftAngle (by norm_num : -(1 / 16 : ℝ) < 1 / 16)
              have hdiff : |α - β| < 2 * Real.pi := abs_lt.mpr ⟨
                by linarith [strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds (u.1 2)).1,
                  strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s').2],
                by linarith [strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds (u.1 2)).2,
                  strictMono_swarmShiftAngle.monotone (swarmThetaPreLong_bounds s').1]⟩
              obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hss
              have hpi := Real.pi_pos
              have hkl : |(k : ℝ)| < 2 := by
                have : |(k : ℝ) * Real.pi| < 2 * Real.pi := hk ▸ hdiff
                rw [abs_mul, abs_of_pos hpi] at this; nlinarith
              have hki : k = -1 ∨ k = 0 ∨ k = 1 := by
                have h1 : (-2 : ℤ) < k := by exact_mod_cast (abs_lt.mp hkl).1
                have h2 : k < (2 : ℤ) := by exact_mod_cast (abs_lt.mp hkl).2
                omega
              rcases hki with rfl | rfl | rfl
              · rw [← hk] at hcc; simp at hcc; linarith
              · linarith [show α - β = 0 by rw [← hk]; simp]
              · rw [← hk] at hcc; simp at hcc; linarith
            have hpre := strictMono_swarmShiftAngle.injective hαβ
            have hanti : StrictAntiOn swarmThetaPreLong (Set.Icc (-(495 / 1000 : ℝ)) (495 / 1000)) :=
              strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_swarmThetaPreLong.continuous.continuousOn
                fun t ht => by rw [interior_Icc] at ht; exact deriv_swarmThetaPreLong_neg (abs_lt.mpr ht)
            have hr1_eq : swarmR1 (u.1 2) = swarmR1 s' := by
              by_cases h1 : 495 / 1000 ≤ |u.1 2|
              · by_cases h2 : 495 / 1000 ≤ |s'|
                · rw [swarmR1_eq_63_64 (by rw [← sq_abs]; nlinarith [abs_nonneg (u.1 2)]),
                    swarmR1_eq_63_64 (by rw [← sq_abs]; nlinarith [abs_nonneg s'])]
                · push Not at h2
                  rcases le_abs.mp h1 with hp | hn
                  · rw [swarmThetaPreLong_eq_pos (s := u.1 2) hp] at hpre
                    have hlt := hanti ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩ ⟨by norm_num, by norm_num⟩ (abs_lt.mp h2).2
                    rw [swarmThetaPreLong_eq_pos (s := (495 / 1000 : ℝ)) le_rfl] at hlt; linarith
                  · rw [swarmThetaPreLong_eq_neg (s := u.1 2) (by linarith)] at hpre
                    have hlt := hanti ⟨by norm_num, by norm_num⟩ ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩ (abs_lt.mp h2).1
                    rw [swarmThetaPreLong_eq_neg (s := -(495 / 1000 : ℝ)) le_rfl] at hlt; linarith
              · push Not at h1
                by_cases h2 : 495 / 1000 ≤ |s'|
                · rcases le_abs.mp h2 with hp | hn
                  · rw [swarmThetaPreLong_eq_pos (s := s') hp] at hpre
                    have hlt := hanti ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩ ⟨by norm_num, by norm_num⟩ (abs_lt.mp h1).2
                    rw [swarmThetaPreLong_eq_pos (s := (495 / 1000 : ℝ)) le_rfl] at hlt; linarith
                  · rw [swarmThetaPreLong_eq_neg (s := s') (by linarith)] at hpre
                    have hlt := hanti ⟨by norm_num, by norm_num⟩ ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩ (abs_lt.mp h1).1
                    rw [swarmThetaPreLong_eq_neg (s := -(495 / 1000 : ℝ)) le_rfl] at hlt; linarith
                · push Not at h2
                  have hEqs : u.1 2 = s' := hanti.injOn ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩
                    ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩ hpre
                  rw [hEqs]
            have hr1_pos : 0 < swarmR1 (u.1 2) := by linarith [(swarmR1_bounds (u.1 2)).1]
            nlinarith
      · rw [v0Scale1_fst_of_le2 δ hz2, norm_smul, Real.norm_of_nonneg (by linarith),
          SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2] at hw_f
        linarith
    · push Not at hgt
      rw [(hiter_norms K _).1] at hw_f; linarith
  -- Disjointness from every `swarmParTorusMap` (`0 < α ≤ 1/200, 0 < ρ ≤ α/8`):
  have hdisj_par : ∀ (sgn : Bool) {α ρ : ℝ}, 0 < α → α ≤ 1 / 200 → 0 < ρ → ρ ≤ α / 8 →
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab)
        (swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D) := fun sgn α ρ hα0 hα hρ0 hρ => by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    have hb := swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw
    dsimp only at hb
    rw [hEq] at hb
    obtain ⟨hf_eq, hs_eq⟩ := hsc_fst_lt_self z hz
    rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨_, hp2⟩, rfl⟩
    · obtain ⟨-, hfn, hsn, hr2_ge, _, _⟩ := v0ModelExactNeck_fst_snd hu
      have hr1_le_r2 : swarmR1 (u.1 2) ≤ 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) := by
        by_cases hlo : (235 / 1000 : ℝ) < (u.1 2) ^ 2
        · rw [swarmR1_eq_63_64 (by linarith)]; exact hr2_ge
        · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; linarith [(swarmR1_bounds (u.1 2)).2]
      have h1 : ‖euc4FstCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))))‖ <
          ‖euc4SndCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))))‖ := by
        rw [hf_eq, hs_eq, hfn, hsn]
        have hr1_pos : 0 < swarmR1 (u.1 2) := by linarith [(swarmR1_bounds (u.1 2)).1]
        nlinarith
      linarith [hb.2.2.2.1]
    · rw [hf_eq, SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2] at hb
      linarith [hb.2.2.2.2]
  -- Disjointness from `b_A ∪ b_B`:
  have hdisj_bAB : Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab)
      (Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map ∪
       Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ (⟨p, hpEq⟩ | ⟨p, hpEq⟩)
    · -- `b_A`: `‖snd‖ > 1` while `‖snd (ψ_ang (v0Scale1 δ z))‖ = ‖snd z‖ ≤ 1`!
      have hAp : (swarmModelStage.toThickened.basisA swarmModelIdx0).map p =
          swarmModelMeridianA.framing p.1 := (swarmModelMeridianA.agrees_boundary p).symm
      rw [hAp] at hpEq
      have hsnd_A : 1 < ‖euc4SndCLM (swarmModelMeridianA.framing p.1)‖ := by
        have hw1 : |(p.1.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
          have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans
            (mem_closedBall_zero_iff.mp p.1.2.2)
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        have hgt := s24c_cos_sub_sin_gt_half hw1
        have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
          rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
        change 1 < ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 p.1))‖
        unfold swarmMeridianAExt
        simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hrot1, mul_one,
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 + (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64)]
        linarith
      have hsnd_le1 : ‖euc4SndCLM (ψ_ang.toEquiv (v0Scale1 δ z))‖ ≤ 1 := by
        rw [(hsc_fst_lt_self z hz).2]
        rcases hz with ⟨u, hu, rfl⟩ | ⟨q, ⟨_, hq2⟩, rfl⟩
        · rw [(v0ModelExactNeck_fst_snd hu).2.2.1]; exact (v0ModelExactNeck_fst_snd hu).2.2.2.2.1
        · rw [v0ModelMeridianB_w1Zero_snd_norm q hq2]
          nlinarith [mem_closedBall_zero_iff.mp q.1.2]
      dsimp only at hpEq; rw [← hpEq] at hsnd_le1; linarith
    · -- `b_B`: `(1 - r₁)² + (1 - r₂)² = 2 / 64²`, `r₂ < 1`, and `|arctan(z 1/z 0) - 1/16| < 1/60`!
      have hBp : (swarmModelStage.toThickened.basisB swarmModelIdx0).map p =
          swarmModelMeridianB.framing p.1 := (swarmModelMeridianB.agrees_boundary p).symm
      rw [hBp] at hpEq
      have hw0 : |(p.1.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans
          (mem_closedBall_zero_iff.mp p.1.2.2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hw1 : |(p.1.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans
          (mem_closedBall_zero_iff.mp p.1.2.2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hrot1 (t : ℝ) : ‖rotAngle2D t torusBaseE0‖ = 1 := by
        rw [norm_rotAngle2D]; simp [torusBaseE0, EuclideanSpace.norm_eq]
      have hp1_norm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hB_fst : euc4FstCLM (swarmModelMeridianB.framing p.1) =
          (1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64) •
            rotAngle2D (swarmShiftAngle ((p.1.2 : Euc 2) 0 / 8)) torusBaseE0 := by
        change euc4FstCLM (swarmMeridianBExt (handleToEuc4 p.1)) = _
        unfold swarmMeridianBExt
        simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hB_snd : euc4SndCLM (swarmModelMeridianB.framing p.1) =
          (1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64) •
            swarmDiskShift2D (-(p.1.1 : Euc 2)) := by
        change euc4SndCLM (swarmMeridianBExt (handleToEuc4 p.1)) = _
        unfold swarmMeridianBExt
        simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hB_r1_pos : 0 < 1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
        linarith [(abs_le.mp (Real.abs_cos_le_one ((p.1.2 : Euc 2) 1 / 8))).2,
          (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).2]
      have hB_r2_pos : 0 < 1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
        linarith [(abs_le.mp (Real.abs_cos_le_one ((p.1.2 : Euc 2) 1 / 8))).2,
          (abs_le.mp (Real.abs_sin_le_one ((p.1.2 : Euc 2) 1 / 8))).1]
      have hB_n1 : ‖euc4FstCLM (swarmModelMeridianB.framing p.1)‖ =
          1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
        rw [hB_fst, norm_smul, Real.norm_of_nonneg hB_r1_pos.le, hrot1, mul_one]
      have hB_n2 : ‖euc4SndCLM (swarmModelMeridianB.framing p.1)‖ =
          1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) - Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64 := by
        rw [hB_snd, norm_smul, Real.norm_of_nonneg hB_r2_pos.le, norm_swarmDiskShift2D, norm_neg, hp1_norm, mul_one]
      have hB_rho : cliffRhoSq (swarmModelMeridianB.framing p.1) = 2 / 64 ^ 2 := by
        unfold cliffRhoSq; rw [hB_n1, hB_n2]
        have hcs := Real.cos_sq_add_sin_sq ((p.1.2 : Euc 2) 1 / 8)
        nlinarith
      have hB_r2_lt1 : ‖euc4SndCLM (swarmModelMeridianB.framing p.1)‖ < 1 := by
        rw [hB_n2]; linarith [s24c_cos_sub_sin_gt_half hw1]
      dsimp only at hpEq
      rcases hz with ⟨u, hu, rfl⟩ | ⟨q, ⟨_, hq2⟩, rfl⟩
      · obtain ⟨hfst_u, hfn, hsn, hr2_ge, hr2_le, hb2⟩ := v0ModelExactNeck_fst_snd hu
        have hz2 : ‖swarmBlendNeckShifted (1 / 16) (u.1, 0)‖ ≤ 2 := (mem_ball_zero_iff.mp hb2).le
        by_cases hs_gt : (235 / 1000 : ℝ) < (u.1 2) ^ 2
        · -- `235/1000 < s² ≤ 1/4`: `swarmR1 s = 63/64`, so `s24cRadCut = 1` and reverse induction applies!
          have hr1_63 : swarmR1 (u.1 2) = 63 / 64 := swarmR1_eq_63_64 (by linarith)
          set z₀ := v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))
          have hz0_fst : euc4FstCLM z₀ = ((1 - δ) * (63 / 64 : ℝ)) •
              rotAngle2D (swarmShiftAngle (swarmThetaPreLong (u.1 2))) torusBaseE0 := by
            dsimp only [z₀]; rw [v0Scale1_fst_of_le2 δ hz2, hfst_u, hr1_63, smul_smul]
          have hz0_n1 : ‖euc4FstCLM z₀‖ = (1 - δ) * (63 / 64 : ℝ) := by
            rw [hz0_fst, norm_smul, Real.norm_of_nonneg (by linarith), hrot1, mul_one]
          have hz0_n2 : ‖euc4SndCLM z₀‖ = 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) := by
            dsimp only [z₀]; rw [v0Scale1_snd, hsn]
          have hz0_rho : cliffRhoSq z₀ ≤ cliffR0 ^ 2 + ε / 2 := by
            unfold cliffRhoSq cliffR0
            rw [hz0_n1, hz0_n2, div_pow, Real.sq_sqrt (by norm_num)]
            have h2sq : (1 - (1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)))) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by
              nlinarith [hr2_ge, hr2_le]
            nlinarith
          have hrad0 : s24cRadCut δ ε z₀ = 1 :=
            s24cRadCut_eq_one hδ0 hδ1 hε0 hz0_rho hε256 hz0_n1.le
          have hf0 : (7 / 8 : ℝ) ≤ ‖euc4FstCLM z₀‖ := by rw [hz0_n1]; linarith
          -- On `b_B`, `z_K 0 > 0` and `|arctan(z_K 1 / z_K 0) - 1/16| ≤ 1/60`:
          set θ_B := swarmShiftAngle ((p.1.2 : Euc 2) 0 / 8)
          have hθB_b := swarmShiftAngle_bounds_on_eighth hw0
          have hpi := Real.two_le_pi
          have hcosB_pos : 0 < Real.cos θ_B := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          have hzK0 : (ψ_ang.toEquiv z₀) 0 =
              (1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64) * Real.cos θ_B := by
            have h := congrArg (fun w : Euc 2 => w 0) (hpEq ▸ hB_fst)
            simpa [rotAngle2D, torusBaseE0, euc4FstCLM, euc4ToEuc2Prod] using h
          have hzK1 : (ψ_ang.toEquiv z₀) 1 =
              (1 - (Real.cos ((p.1.2 : Euc 2) 1 / 8) + Real.sin ((p.1.2 : Euc 2) 1 / 8)) / 64) * Real.sin θ_B := by
            have h := congrArg (fun w : Euc 2 => w 1) (hpEq ▸ hB_fst)
            simpa [rotAngle2D, torusBaseE0, euc4FstCLM, euc4ToEuc2Prod] using h
          have hzK_pos : 0 < (ψ_ang.toEquiv z₀) 0 := by rw [hzK0]; positivity
          have hzK_arc : Real.arctan ((ψ_ang.toEquiv z₀) 1 / (ψ_ang.toEquiv z₀) 0) = θ_B := by
            rw [hzK1, hzK0, mul_div_mul_left _ _ hB_r1_pos.ne', ← Real.tan_eq_sin_div_cos,
              Real.arctan_tan (by linarith) (by linarith)]
          have hzK_ang : |Real.arctan ((ψ_ang.toEquiv z₀) 1 / (ψ_ang.toEquiv z₀) 0) - 1 / 16| ≤ 1 / 60 := by
            rw [hzK_arc]; exact (swarmShiftAngle_dev_bounds_eighth hw0).le
          obtain ⟨hz0_pos, hz0_ang, hmul_K⟩ := hrev_K K z₀ hrad0 hf0 hzK_pos hzK_ang
          -- Show `|arctan(z₀ 1 / z₀ 0) - 1/16| > 1/128`:
          set α := swarmShiftAngle (swarmThetaPreLong (u.1 2))
          set φ₀ := Real.arctan (z₀ 1 / z₀ 0)
          have hcos0_eq : Real.cos α = Real.cos φ₀ := by
            have h1 := congrArg (fun w : Euc 2 => w 0) (hz0_fst.symm.trans
              (euc2_eq_norm_rotAngle2D_arctan (v := euc4FstCLM z₀) hz0_pos))
            rw [hz0_n1] at h1
            have hpos1 : (0 : ℝ) < (1 - δ) * (63 / 64) := by linarith
            have h2 : (1 - δ) * (63 / 64 : ℝ) * Real.cos α = (1 - δ) * (63 / 64 : ℝ) * Real.cos φ₀ := by
              simpa [rotAngle2D, torusBaseE0, euc4FstCLM, euc4ToEuc2Prod, φ₀] using h1
            exact mul_left_cancel₀ hpos1.ne' h2
          have hsin0_eq : Real.sin α = Real.sin φ₀ := by
            have h1 := congrArg (fun w : Euc 2 => w 1) (hz0_fst.symm.trans
              (euc2_eq_norm_rotAngle2D_arctan (v := euc4FstCLM z₀) hz0_pos))
            rw [hz0_n1] at h1
            have hpos1 : (0 : ℝ) < (1 - δ) * (63 / 64) := by linarith
            have h2 : (1 - δ) * (63 / 64 : ℝ) * Real.sin α = (1 - δ) * (63 / 64 : ℝ) * Real.sin φ₀ := by
              simpa [rotAngle2D, torusBaseE0, euc4FstCLM, euc4ToEuc2Prod, φ₀] using h1
            exact mul_left_cancel₀ hpos1.ne' h2
          have hsub_sin : Real.sin (φ₀ - α) = 0 := by rw [Real.sin_sub, hsin0_eq, hcos0_eq]; ring
          have hsub_cos : Real.cos (φ₀ - α) = 1 := by
            rw [Real.cos_sub, hcos0_eq, hsin0_eq]; linarith [Real.cos_sq_add_sin_sq φ₀]
          obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsub_sin
          have hm_even : Even m := by
            rcases Int.even_or_odd m with he | ⟨j, rfl⟩
            · exact he
            · exfalso
              rw [← hm] at hsub_cos
              have hval : ((2 * j + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (j : ℝ) * (2 * Real.pi) := by
                push_cast; ring
              rw [hval, Real.cos_add_int_mul_two_pi, Real.cos_pi] at hsub_cos; linarith
          rcases hm_even with ⟨k, rfl⟩
          have hφ0_eq : φ₀ = α + (k : ℝ) * (2 * Real.pi) := by
            have : (k + k : ℤ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by push_cast; ring
            linarith [hm, this]
          have hgt128 : (1 / 128 : ℝ) < |φ₀ - 1 / 16| := by
            rw [hφ0_eq]; exact swarmShiftAngle_preLong_outside_128 (u.1 2) k
          have hK_abs : |Real.arctan ((ψ_ang.toEquiv z₀) 1 / (ψ_ang.toEquiv z₀) 0) - 1 / 16| =
              (1 + c₀) ^ K * |φ₀ - 1 / 16| := by
            rw [hmul_K, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) K)]
          have hbig : (1 / 60 : ℝ) < (1 + c₀) ^ K * |φ₀ - 1 / 16| := by
            have hpow_pos : (0 : ℝ) < (1 + c₀) ^ K := pow_pos (by linarith) K
            have h1 : (3 : ℝ) * (1 / 128 : ℝ) < (1 + c₀) ^ K * (1 / 128 : ℝ) :=
              mul_lt_mul_of_pos_right hK (by norm_num)
            have h2 : (1 + c₀) ^ K * (1 / 128 : ℝ) < (1 + c₀) ^ K * |φ₀ - 1 / 16| :=
              mul_lt_mul_of_pos_left hgt128 hpow_pos
            linarith only [h1, h2]
          linarith only [hK_abs, hzK_ang, hbig]
        · -- `s² ≤ 235/1000`: `‖snd‖ = 1`, contradicting `‖snd‖ < 1` on `b_B`!
          have hs1 : ‖euc4SndCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))))‖ = 1 := by
            rw [(hsc_fst_lt_self _ (Or.inl ⟨u, hu, rfl⟩)).2, hsn, swarmBeta_eq_zero (not_lt.mp hs_gt)]; norm_num
          rw [← hpEq] at hs1; linarith
      · -- `v0ModelOuterSlab`: `r₁ < 63/64` and `r₂ ≤ 63/64`, so `cliffRhoSq > 2 / 64² = cliffRhoSq b_B`!
        have hn1 : ‖euc4FstCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing q)))‖ < 63 / 64 := by
          rw [(hsc_fst_lt_self _ (Or.inr ⟨q, ⟨by assumption, hq2⟩, rfl⟩)).1,
            SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm q hq2]
          linarith
        have hn2 : ‖euc4SndCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing q)))‖ ≤ 63 / 64 := by
          rw [(hsc_fst_lt_self _ (Or.inr ⟨q, ⟨by assumption, hq2⟩, rfl⟩)).2,
            v0ModelMeridianB_w1Zero_snd_norm q hq2]
          nlinarith [mem_closedBall_zero_iff.mp q.1.2]
        have hrho_gt : 2 / 64 ^ 2 < cliffRhoSq (ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing q))) := by
          unfold cliffRhoSq
          have h1 : (1 / 64 : ℝ) < 1 - ‖euc4FstCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing q)))‖ := by linarith
          have h2 : (1 / 64 : ℝ) ≤ 1 - ‖euc4SndCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing q)))‖ := by linarith
          nlinarith
        rw [← hpEq] at hrho_gt; linarith
  exact ⟨ψ_ang, hiter_norms K, hsupp_in, hsupp_out, hfix_ge3, hfix_gt,
    hdisj_ns, hdisj_cresc, hdisj_par, hdisj_bAB⟩

/-- Compact model-space shell containing EVERY parallel punctured torus
`swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D` (`0 < α ≤ 1/200, 0 < ρ ≤ α/8`) while remaining
100% disjoint from `ψ_ang ∘ v0Scale1 δ '' v0ModelNeckAndSlab` and contained in
`swarmModelStage.toThickened.thickening ∪ Set.range swarmModelPuncture.framing`. -/
def s24cModelParTorusShell : Set Euc4 :=
  {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2 ∧
    ‖euc4SndCLM z‖ ≤ ‖euc4FstCLM z‖ ∧ (63 / 64 : ℝ) ≤ ‖euc4FstCLM z‖}

lemma isCompact_s24cModelParTorusShell : IsCompact s24cModelParTorusShell := by
  have hcl : IsClosed s24cModelParTorusShell :=
    (isClosed_le continuous_cliffRhoSq continuous_const).inter
      ((isClosed_le euc4SndCLM.continuous.norm euc4FstCLM.continuous.norm).inter
        (isClosed_le continuous_const euc4FstCLM.continuous.norm))
  refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl fun z hz =>
    Metric.ball_subset_closedBall
      (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.1).2.2.2.2

lemma s24cModelParTorusShell_subset_ball2 : s24cModelParTorusShell ⊆ Metric.ball (0 : Euc4) 2 :=
  fun _ hz => (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.1).2.2.2.2

lemma s24cModelParTorusShell_snd_gt_63_128 {z : Euc4} (hz : z ∈ s24cModelParTorusShell) :
    (63 / 128 : ℝ) < ‖euc4SndCLM z‖ := by
  have h := (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.1).2.2.1
  linarith [cliffR0_lt_16]

lemma s24c_parTorus_subset_modelParTorusShell (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ⊆ s24cModelParTorusShell := by
  rintro _ ⟨w, hw, rfl⟩
  have hb := swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  rcases hw with ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
  obtain ⟨hn1, hn2⟩ := swarmParTorusMap_norms sgn hα16 hρ0 hρ32 hθ hφ hv
  have hvn_le : ‖normalStripMap α ρ (swarmParFlipV1 sgn v)‖ ≤ 1 :=
    normalStripMap_maps_closedD2 hα16 hρ0 hρ32 (by rw [norm_swarmParFlipV1]; exact hv)
  have hvn_sq : (normalStripMap α ρ (swarmParFlipV1 sgn v) 0) ^ 2 +
      (normalStripMap α ρ (swarmParFlipV1 sgn v) 1) ^ 2 ≤ 1 := by
    have hsq : ‖normalStripMap α ρ (swarmParFlipV1 sgn v)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (normalStripMap α ρ (swarmParFlipV1 sgn v))]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hrho : cliffRhoSq (swarmParTorusMap sgn α ρ (torusThickMap θ φ v)) ≤ cliffR0 ^ 2 := by
    unfold cliffRhoSq cliffR0; rw [hn1, hn2, div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  exact ⟨hrho, hb.2.2.2.1.le, hb.2.2.2.2.le⟩

lemma s24c_exists_angSlide_diffeo_disj_shell {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ256 : δ < 1 / 256) (hε0 : 0 < ε) (hε256 : ε ≤ 1 / 256) (hδε : δ < ε) :
    ∃ ψ_ang : SmoothEucDiffeo 4,
      (∀ z : Euc4, ‖euc4FstCLM (ψ_ang.toEquiv z)‖ = ‖euc4FstCLM z‖ ∧
        euc4SndCLM (ψ_ang.toEquiv z) = euc4SndCLM z) ∧
      (∀ z : Euc4, ψ_ang.toEquiv z ≠ z →
        cliffRhoSq z ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ z 1 ∧
        ‖euc4FstCLM z‖ ≤ 63 / 64 - δ / 4) ∧
      (∀ z : Euc4, ψ_ang.toEquiv z ≠ z →
        cliffRhoSq (ψ_ang.toEquiv z) ≤ cliffR0 ^ 2 + ε ∧ (1 / 200 : ℝ) ≤ (ψ_ang.toEquiv z) 1 ∧
        ‖euc4FstCLM (ψ_ang.toEquiv z)‖ ≤ 63 / 64 - δ / 4) ∧
      (∀ z : Euc4, 3 ≤ ‖z‖ → ψ_ang.toEquiv z = z) ∧
      (∀ z : Euc4, 63 / 64 - δ / 4 < ‖euc4FstCLM z‖ → ψ_ang.toEquiv z = z) ∧
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab) v0ModelNeckAndSlab ∧
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab) v0ModelArchedCrescent ∧
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab) s24cModelParTorusShell ∧
      Disjoint ((fun z => ψ_ang.toEquiv (v0Scale1 δ z)) '' v0ModelNeckAndSlab)
        (Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map ∪
         Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map) := by
  obtain ⟨ψ_ang, h1, h2, h3, h4, h5, h6, h7, _, h9⟩ :=
    s24c_exists_angSlide_diffeo hδ0 hδ256 hε0 hε256 hδε
  refine ⟨ψ_ang, h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
  rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hS
  have hδ1 : δ < 1 := by linarith
  have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.mp (v0ModelNeckAndSlab_subset_ball2 hz)).le
  have hf_eq : ‖euc4FstCLM (ψ_ang.toEquiv (v0Scale1 δ z))‖ = (1 - δ) * ‖euc4FstCLM z‖ := by
    rw [(h1 _).1, v0Scale1_fst_of_le2 δ hz2, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hs_eq : ‖euc4SndCLM (ψ_ang.toEquiv (v0Scale1 δ z))‖ = ‖euc4SndCLM z‖ := by
    rw [(h1 _).2, v0Scale1_snd]
  rcases hz with ⟨u, hu, rfl⟩ | ⟨p, ⟨_, hp2⟩, rfl⟩
  · obtain ⟨-, hfn, hsn, hr2_ge, _, _⟩ := v0ModelExactNeck_fst_snd hu
    have hr1_le_r2 : swarmR1 (u.1 2) ≤ 1 - swarmBeta (u.1 2) * (1 - swarmG (u.1 2)) := by
      by_cases hlo : (235 / 1000 : ℝ) < (u.1 2) ^ 2
      · rw [swarmR1_eq_63_64 (by linarith)]; exact hr2_ge
      · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; linarith [(swarmR1_bounds (u.1 2)).2]
    have hr1_pos : 0 < swarmR1 (u.1 2) := by linarith [(swarmR1_bounds (u.1 2)).1]
    have hlt : ‖euc4FstCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))))‖ <
        ‖euc4SndCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (u.1, 0))))‖ := by
      rw [hf_eq, hs_eq, hfn, hsn]; nlinarith
    linarith [hS.2.1]
  · have hS2 : (63 / 64 : ℝ) ≤ ‖euc4FstCLM (ψ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing p)))‖ := hS.2.2
    rw [hf_eq, SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hp2] at hS2
    linarith

end AngSlideDiffeo

section ParTorusShellUnion

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global closed union of lifted parallel-torus shells across all `k : Qv.Q.S.κ`. -/
def s24cParTorusShellUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ k : Qv.Q.S.κ, (Qv.Q.cornerChart k).chart.scaledEmbed '' s24cModelParTorusShell

lemma s24cParTorusShell_sub_carrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) :
    (Qv.Q.cornerChart k).chart.scaledEmbed '' s24cModelParTorusShell ⊆ Qv.swarmClosedTorusCarrier k := by
  rintro _ ⟨z, hz, rfl⟩
  rcases cliffRhoSq_le_mem_stage_union_puncture hz.1 with hD | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq k]; exact ⟨z, hD, rfl⟩
  · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩

lemma s24cParTorusShellUnion_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hCorner_lf : LocallyFinite fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall) :
    IsClosed (s24cParTorusShellUnion Qv) := by
  refine (hCorner_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (s24cModelParTorusShell_subset_ball2 hz)), rfl⟩
  · exact (isCompact_s24cModelParTorusShell.image_of_continuousOn
      (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono
        fun z hz => Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2 hz)))).isClosed

end ParTorusShellUnion

#print axioms s24cAngZoneUnion_isClosed
#print axioms s24cAngZoneUnion_disj_whitney
#print axioms s24cAngZoneUnion_disj_collar
#print axioms s24c_exists_angSlide_diffeo
#print axioms s24cParTorusShellUnion_isClosed
#print axioms s24c_exists_angSlide_diffeo_disj_shell

end Poincare4DModern.Core
