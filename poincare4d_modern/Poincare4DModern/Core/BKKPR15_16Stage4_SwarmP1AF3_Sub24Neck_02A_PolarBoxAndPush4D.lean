import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_01B_Stage3ExtraExt4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 02A: Polar Boxes & Uniform Polar Gap
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_02A_PolarBoxAndPush4D`)

Zero-edit model geometry for the polar-box separation around `ModelWhitneyQuarter`:
1. Defines `sub24NeckNarrowModelShell` (directly on frozen `Cdx24_40`), `sub24NeckThetaNorm`,
   and the compact/open polar boxes `sub24NeckPolarBox` / `sub24NeckPolarBoxOpen`.
2. Proves the uniform polar gap `sub24Neck_exists_polar_gap_theta`: there exists `θ_ns ∈ (0, 1/200)`
   such that inside `sub24NeckPosQuad ∩ {sub24NeckThetaNorm ≤ θ_ns}`:
   - `v0ModelNeckAndSlab ⊆ sub24NeckNarrowModelShell`;
   - `basisA ∪ basisB` (`preparedCapBoundary`), `v0ModelArchedCrescent`, and `s24cModelAngZone`
     are 100% DISJOINT!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section NarrowShellAndPolarCoords

/-- Compact narrow parallel-torus shell in model `Euc4` (`0 ≤ ‖fst‖ - ‖snd‖ ≤ 1/256`). -/
def sub24NeckNarrowModelShell : Set Euc4 :=
  {z ∈ s24cModelParTorusShell | ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ (1 / 256 : ℝ)}

lemma isCompact_sub24NeckNarrowModelShell : IsCompact sub24NeckNarrowModelShell :=
  isCompact_s24cModelParTorusShell.inter_right
    (isClosed_le (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)

lemma sub24NeckNarrowModelShell_sub_ball2 :
    sub24NeckNarrowModelShell ⊆ Metric.ball (0 : Euc4) 2 :=
  fun _ hz => s24cModelParTorusShell_subset_ball2 hz.1

lemma sub24NeckNarrowModelShell_of_unit_norms {z : Euc4}
    (h1 : ‖euc4FstCLM z‖ = 1) (h2 : ‖euc4SndCLM z‖ = 1) :
    z ∈ sub24NeckNarrowModelShell := by
  refine ⟨⟨?_, by linarith, by linarith⟩, by linarith⟩
  unfold cliffRhoSq; rw [h1, h2]; norm_num [cliffR0_sq]

lemma sub24NeckNarrowModelShell_iff_norms {z z' : Euc4}
    (h1 : ‖euc4FstCLM z'‖ = ‖euc4FstCLM z‖) (h2 : ‖euc4SndCLM z'‖ = ‖euc4SndCLM z‖) :
    z' ∈ sub24NeckNarrowModelShell ↔ z ∈ sub24NeckNarrowModelShell := by
  simp only [sub24NeckNarrowModelShell, s24cModelParTorusShell, cliffRhoSq, Set.mem_ofPred_eq, h1, h2]

lemma sub24Neck_parTorus_subset_narrowModelShell (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ⊆ sub24NeckNarrowModelShell :=
  fun _ hz => let h := cdx24_parTorus_subset_narrowShell sgn hα0 hα hρ0 hρ hz
    ⟨h.1, h.2.2.trans (by norm_num)⟩

/-- Positive-quadrant domain `{z 0 > 0 ∧ z 2 > 0}` where `(θ₁, θ₂) = (arctan(z₁/z₀), arctan(z₃/z₂))`
is smooth and global without branch cuts. -/
def sub24NeckPosQuad : Set Euc4 :=
  {z : Euc4 | 0 < z 0 ∧ 0 < z 2}

lemma isOpen_sub24NeckPosQuad : IsOpen sub24NeckPosQuad :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)

def sub24NeckTheta1 (z : Euc4) : ℝ := Real.arctan (z 1 / z 0)
def sub24NeckTheta2 (z : Euc4) : ℝ := Real.arctan (z 3 / z 2)
def sub24NeckThetaNorm (z : Euc4) : ℝ :=
  Real.sqrt (sub24NeckTheta1 z ^ 2 + sub24NeckTheta2 z ^ 2)

lemma sub24NeckThetaNorm_nonneg (z : Euc4) : 0 ≤ sub24NeckThetaNorm z := Real.sqrt_nonneg _

lemma continuousOn_sub24NeckTheta1 : ContinuousOn sub24NeckTheta1 sub24NeckPosQuad :=
  Real.continuous_arctan.continuousOn.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.continuousOn.div
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousOn
      fun _ hz => hz.1.ne') (Set.mapsTo_univ _ _)

lemma continuousOn_sub24NeckTheta2 : ContinuousOn sub24NeckTheta2 sub24NeckPosQuad :=
  Real.continuous_arctan.continuousOn.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.continuousOn.div
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.continuousOn
      fun _ hz => hz.2.ne') (Set.mapsTo_univ _ _)

lemma continuousOn_sub24NeckThetaNorm : ContinuousOn sub24NeckThetaNorm sub24NeckPosQuad :=
  ((continuousOn_sub24NeckTheta1.pow 2).add (continuousOn_sub24NeckTheta2.pow 2)).sqrt

lemma abs_sub24NeckTheta1_le_norm (z : Euc4) : |sub24NeckTheta1 z| ≤ sub24NeckThetaNorm z := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (sub24NeckTheta2 z)])

lemma abs_sub24NeckTheta2_le_norm (z : Euc4) : |sub24NeckTheta2 z| ≤ sub24NeckThetaNorm z := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (sub24NeckTheta1 z)])

lemma sub24NeckThetaNorm_eq_zero_iff {z : Euc4} (hz : z ∈ sub24NeckPosQuad) :
    sub24NeckThetaNorm z = 0 ↔ z ∈ DiffTop.ModelWhitneyQuarter := by
  constructor
  · intro h0
    have hsq : sub24NeckTheta1 z ^ 2 + sub24NeckTheta2 z ^ 2 = 0 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ sub24NeckTheta1 z ^ 2 + sub24NeckTheta2 z ^ 2)
      unfold sub24NeckThetaNorm at h0; rw [h0] at this; linarith
    have ht1 : sub24NeckTheta1 z = 0 := by nlinarith [sq_nonneg (sub24NeckTheta2 z)]
    have ht2 : sub24NeckTheta2 z = 0 := by nlinarith [sq_nonneg (sub24NeckTheta1 z)]
    have hz1 : z 1 = 0 := by
      have hdiv : z 1 / z 0 = 0 := Real.arctan_strictMono.injective (ht1.trans Real.arctan_zero.symm)
      exact (div_eq_zero_iff.mp hdiv).resolve_right hz.1.ne'
    have hz3 : z 3 = 0 := by
      have hdiv : z 3 / z 2 = 0 := Real.arctan_strictMono.injective (ht2.trans Real.arctan_zero.symm)
      exact (div_eq_zero_iff.mp hdiv).resolve_right hz.2.ne'
    exact ⟨hz.1.le, hz1, hz.2.le, hz3⟩
  · intro hQ
    unfold sub24NeckThetaNorm sub24NeckTheta1 sub24NeckTheta2
    rw [hQ.2.1, hQ.2.2.2, zero_div, zero_div, Real.arctan_zero]; simp

/-- Closed polar box around `ModelWhitneyQuarter`: `{z ∈ PosQuad | cliffRhoSq z ≤ ρ_sq ∧ θNorm z ≤ θ_max}`. -/
def sub24NeckPolarBox (ρ_sq θ_max : ℝ) : Set Euc4 :=
  {z : Euc4 | z ∈ sub24NeckPosQuad ∧ cliffRhoSq z ≤ ρ_sq ∧ sub24NeckThetaNorm z ≤ θ_max}

/-- Open interior polar box `{z ∈ PosQuad | cliffRhoSq z < ρ_sq ∧ θNorm z < θ_max}`. -/
def sub24NeckPolarBoxOpen (ρ_sq θ_max : ℝ) : Set Euc4 :=
  {z : Euc4 | z ∈ sub24NeckPosQuad ∧ cliffRhoSq z < ρ_sq ∧ sub24NeckThetaNorm z < θ_max}

lemma isOpen_sub24NeckPolarBoxOpen (ρ_sq θ_max : ℝ) : IsOpen (sub24NeckPolarBoxOpen ρ_sq θ_max) := by
  have h1 : IsOpen (sub24NeckPosQuad ∩ {z : Euc4 | cliffRhoSq z < ρ_sq}) :=
    isOpen_sub24NeckPosQuad.inter (isOpen_lt continuous_cliffRhoSq continuous_const)
  have h2 : IsOpen (sub24NeckPosQuad ∩ sub24NeckThetaNorm ⁻¹' Set.Iio θ_max) :=
    continuousOn_sub24NeckThetaNorm.isOpen_inter_preimage isOpen_sub24NeckPosQuad isOpen_Iio
  have hEq : sub24NeckPolarBoxOpen ρ_sq θ_max =
      (sub24NeckPosQuad ∩ {z : Euc4 | cliffRhoSq z < ρ_sq}) ∩
        (sub24NeckPosQuad ∩ sub24NeckThetaNorm ⁻¹' Set.Iio θ_max) := by
    ext z; simp [sub24NeckPolarBoxOpen]
  rw [hEq]; exact h1.inter h2

lemma sub24NeckPolarBox_sub_ball2 {ρ_sq θ_max : ℝ} (hρ0 : 0 ≤ ρ_sq) (hρ : ρ_sq ≤ (1 / 4 : ℝ) ^ 2) :
    sub24NeckPolarBox ρ_sq θ_max ⊆ Metric.ball (0 : Euc4) 2 := fun _ hz =>
  (cliffRhoSq_lt_bounds (Real.sqrt_nonneg ρ_sq)
    ((Real.sqrt_le_sqrt hρ).trans_eq (Real.sqrt_sq (by norm_num)))
    (by rw [Real.sq_sqrt hρ0]; exact hz.2.1)).2.2.2.2

lemma isCompact_sub24NeckPolarBox {ρ_sq θ_max : ℝ} (hρ0 : 0 ≤ ρ_sq) (hρ : ρ_sq ≤ (1 / 4 : ℝ) ^ 2)
    (hθ : θ_max < Real.pi / 4) : IsCompact (sub24NeckPolarBox ρ_sq θ_max) := by
  have hcl : IsClosed (sub24NeckPolarBox ρ_sq θ_max) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u z hu hz_lim
    have hrho_z : cliffRhoSq z ≤ ρ_sq :=
      isClosed_le continuous_cliffRhoSq continuous_const |>.mem_of_tendsto hz_lim
        (Filter.Eventually.of_forall fun n => (hu n).2.1)
    have hpos_of_mem : ∀ w ∈ sub24NeckPolarBox ρ_sq θ_max, (1 / 2 : ℝ) ≤ w 0 ∧ (1 / 2 : ℝ) ≤ w 2 := by
      intro w hw
      have hbw := cliffRhoSq_lt_bounds (Real.sqrt_nonneg ρ_sq)
        ((Real.sqrt_le_sqrt hρ).trans_eq (Real.sqrt_sq (by norm_num)))
        (by rw [Real.sq_sqrt hρ0]; exact hw.2.1)
      have ht1 : |Real.arctan (w 1 / w 0)| < Real.pi / 4 :=
        (abs_sub24NeckTheta1_le_norm w).trans_lt (hw.2.2.trans_lt hθ)
      have ht2 : |Real.arctan (w 3 / w 2)| < Real.pi / 4 :=
        (abs_sub24NeckTheta2_le_norm w).trans_lt (hw.2.2.trans_lt hθ)
      have hdiv1 : |w 1 / w 0| ≤ 1 := by
        rw [abs_le]; constructor
        · exact ((Real.arctan_strictMono.lt_iff_lt).mp (show Real.arctan (-1) < Real.arctan (w 1 / w 0) by
            rw [Real.arctan_neg, Real.arctan_one]; linarith [(abs_lt.mp ht1).1])).le
        · exact ((Real.arctan_strictMono.lt_iff_lt).mp (show Real.arctan (w 1 / w 0) < Real.arctan 1 by
            rw [Real.arctan_one]; linarith [(abs_lt.mp ht1).2])).le
      have hdiv2 : |w 3 / w 2| ≤ 1 := by
        rw [abs_le]; constructor
        · exact ((Real.arctan_strictMono.lt_iff_lt).mp (show Real.arctan (-1) < Real.arctan (w 3 / w 2) by
            rw [Real.arctan_neg, Real.arctan_one]; linarith [(abs_lt.mp ht2).1])).le
        · exact ((Real.arctan_strictMono.lt_iff_lt).mp (show Real.arctan (w 3 / w 2) < Real.arctan 1 by
            rw [Real.arctan_one]; linarith [(abs_lt.mp ht2).2])).le
      have h1le : |w 1| ≤ w 0 := by
        rw [abs_div, abs_of_pos hw.1.1, div_le_one hw.1.1] at hdiv1; exact hdiv1
      have h3le : |w 3| ≤ w 2 := by
        rw [abs_div, abs_of_pos hw.1.2, div_le_one hw.1.2] at hdiv2; exact hdiv2
      have hsq1 : ‖euc4FstCLM w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have hsq2 : ‖euc4SndCLM w‖ ^ 2 = w 2 ^ 2 + w 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      have hsq_le : Real.sqrt ρ_sq ≤ 1 / 4 := (Real.sqrt_le_sqrt hρ).trans_eq (Real.sqrt_sq (by norm_num))
      have hr1_ge : 3 / 4 ≤ ‖euc4FstCLM w‖ := by linarith [hbw.1]
      have hr2_ge : 3 / 4 ≤ ‖euc4SndCLM w‖ := by linarith [hbw.2.2.1]
      have hw1sq : w 1 ^ 2 ≤ w 0 ^ 2 := by rw [← sq_abs (w 1)]; nlinarith [abs_nonneg (w 1), hw.1.1]
      have hw3sq : w 3 ^ 2 ≤ w 2 ^ 2 := by rw [← sq_abs (w 3)]; nlinarith [abs_nonneg (w 3), hw.1.2]
      exact ⟨by nlinarith [hw.1.1], by nlinarith [hw.1.2]⟩
    have hz0 : (1 / 2 : ℝ) ≤ z 0 :=
      ge_of_tendsto ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.continuousAt.tendsto.comp hz_lim)
        (Filter.Eventually.of_forall fun n => (hpos_of_mem _ (hu n)).1)
    have hz2 : (1 / 2 : ℝ) ≤ z 2 :=
      ge_of_tendsto ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.continuousAt.tendsto.comp hz_lim)
        (Filter.Eventually.of_forall fun n => (hpos_of_mem _ (hu n)).2)
    have hzQ : z ∈ sub24NeckPosQuad := ⟨by linarith, by linarith⟩
    have hθ_z : sub24NeckThetaNorm z ≤ θ_max :=
      le_of_tendsto ((continuousOn_sub24NeckThetaNorm.continuousAt
        (isOpen_sub24NeckPosQuad.mem_nhds hzQ)).tendsto.comp hz_lim)
        (Filter.Eventually.of_forall fun n => (hu n).2.2)
    exact ⟨hzQ, hrho_z, hθ_z⟩
  exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl
    ((sub24NeckPolarBox_sub_ball2 hρ0 hρ).trans Metric.ball_subset_closedBall)

end NarrowShellAndPolarCoords

section UniformPolarGap

/-- **Uniform Polar Gap (`sub24Neck_exists_polar_gap_theta`)**:
There exists `θ_ns ∈ (0, 1 / 200)` such that inside `sub24NeckPosQuad ∩ {sub24NeckThetaNorm ≤ θ_ns}`:
1. Every point of `v0ModelNeckAndSlab` lies in `sub24NeckNarrowModelShell`;
2. `basisA ∪ basisB`, `v0ModelArchedCrescent`, and `s24cModelAngZone` are 100% disjoint! -/
theorem sub24Neck_exists_polar_gap_theta :
    ∃ θ_ns : ℝ, 0 < θ_ns ∧ θ_ns < 1 / 200 ∧
      (∀ z ∈ v0ModelNeckAndSlab, z ∈ sub24NeckPosQuad → sub24NeckThetaNorm z ≤ θ_ns →
        z ∈ sub24NeckNarrowModelShell) ∧
      (∀ z ∈ Set.range (swarmModelStage.toThickened.basisA swarmModelIdx0).map ∪
          Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map,
        z ∈ sub24NeckPosQuad → θ_ns < sub24NeckThetaNorm z) ∧
      (∀ z ∈ v0ModelArchedCrescent, z ∉ sub24NeckPosQuad) ∧
      (∀ z ∈ s24cModelAngZone, z ∈ sub24NeckPosQuad → θ_ns < sub24NeckThetaNorm z) := by
  let S_far : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (-(2 / 5)) ∪ Set.Icc (2 / 5) (1 / 2)
  have hSfar_cpt : IsCompact S_far := isCompact_Icc.union isCompact_Icc
  have hSfar_ne : S_far.Nonempty := ⟨1 / 2, Or.inr ⟨by norm_num, le_rfl⟩⟩
  let φ : ℝ → ℝ := fun s =>
    (Real.cos (swarmShiftAngle (swarmThetaPreLong s)) - 1) ^ 2 +
      (Real.sin (swarmShiftAngle (swarmThetaPreLong s))) ^ 2
  have hφ_cont : Continuous φ := by
    have hθ : Continuous (fun s => swarmShiftAngle (swarmThetaPreLong s)) :=
      contDiff_swarmShiftAngle.continuous.comp contDiff_swarmThetaPreLong.continuous
    exact (((Real.continuous_cos.comp hθ).sub continuous_const).pow 2).add
      ((Real.continuous_sin.comp hθ).pow 2)
  obtain ⟨s₀, hs₀, hs₀_min⟩ := hSfar_cpt.exists_isMinOn hSfar_ne hφ_cont.continuousOn
  have hc_pos : 0 < φ s₀ := by
    have hnn : 0 ≤ φ s₀ := by unfold φ; positivity
    refine lt_of_le_of_ne hnn fun heq => ?_
    have hcos : Real.cos (swarmShiftAngle (swarmThetaPreLong s₀)) = 1 := by
      unfold φ at heq; nlinarith [sq_nonneg (Real.sin (swarmShiftAngle (swarmThetaPreLong s₀)))]
    have hsin : Real.sin (swarmShiftAngle (swarmThetaPreLong s₀)) = 0 := by
      unfold φ at heq; nlinarith [sq_nonneg (Real.cos (swarmShiftAngle (swarmThetaPreLong s₀)) - 1)]
    have hs0_eq : s₀ = 0 := swarmShiftAngle_swarmThetaPreLong_hit_iff.mp ⟨hsin, by linarith⟩
    rcases hs₀ with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
  set c_neck := φ s₀
  let θ_ns : ℝ := min (1 / 400 : ℝ) (min (Real.arctan (1 / 400)) (Real.arctan (Real.sqrt (c_neck / 2)) / 2))
  have hθ_pos : 0 < θ_ns := by
    refine lt_min (by norm_num) (lt_min ?_ ?_)
    · rw [← Real.arctan_zero]; exact Real.arctan_strictMono (by norm_num)
    · have : 0 < Real.arctan (Real.sqrt (c_neck / 2)) := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono (Real.sqrt_pos.mpr (by linarith))
      linarith
  have hθ_lt : θ_ns < 1 / 200 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ_le_a400 : θ_ns ≤ Real.arctan (1 / 400) := (min_le_right _ _).trans (min_le_left _ _)
  have hθ_lt_neck : θ_ns < Real.arctan (Real.sqrt (c_neck / 2)) := by
    have h1 : θ_ns ≤ Real.arctan (Real.sqrt (c_neck / 2)) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < Real.arctan (Real.sqrt (c_neck / 2)) := by
      rw [← Real.arctan_zero]; exact Real.arctan_strictMono (Real.sqrt_pos.mpr (by linarith))
    linarith
  have hshift_gt : ∀ {t : ℝ}, |t| ≤ 1 / 8 →
      θ_ns < Real.arctan (Real.sin (swarmShiftAngle t) / Real.cos (swarmShiftAngle t)) := by
    intro t ht
    obtain ⟨hlo, hhi⟩ := swarmShiftAngle_bounds_on_eighth ht
    have hcos_pos : 0 < Real.cos (swarmShiftAngle t) := cos_swarmShiftAngle_pos_of_abs_le ht
    have hcos_le1 : Real.cos (swarmShiftAngle t) ≤ 1 := (abs_le.mp (Real.abs_cos_le_one _)).2
    have hsin_gt : (1 / 64 : ℝ) < Real.sin (swarmShiftAngle t) := by
      have hgt := Real.sin_gt_sub_cube (by linarith : (0 : ℝ) < swarmShiftAngle t)
      have hcube : swarmShiftAngle t ^ 3 ≤ (1 / 12 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi.le 3
      linarith
    have hdiv_gt : (1 / 400 : ℝ) < Real.sin (swarmShiftAngle t) / Real.cos (swarmShiftAngle t) := by
      rw [lt_div_iff₀ hcos_pos]; nlinarith
    exact hθ_le_a400.trans_lt (Real.arctan_strictMono hdiv_gt)
  have hMerB_div : ∀ (p : StandardHandle),
      swarmModelMeridianB.framing p 1 / swarmModelMeridianB.framing p 0 =
        Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) / Real.cos (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
    intro p
    have hr1_pos : (0 : ℝ) < 1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
      have := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).2
      have := (abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))).2; linarith
    have hfst : euc4FstCLM (swarmModelMeridianB.framing p) =
        (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0 := by
      change euc4FstCLM (swarmMeridianBExt (handleToEuc4 p)) = _
      unfold swarmMeridianBExt
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h0 : swarmModelMeridianB.framing p 0 =
        (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) *
          Real.cos (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
      simpa [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hfst
    have h1 : swarmModelMeridianB.framing p 1 =
        (1 - (Real.cos ((p.2 : Euc 2) 1 / 8) + Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) *
          Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
      simpa [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hfst
    rw [h0, h1, mul_div_mul_left _ _ hr1_pos.ne']
  have hMerA_div : ∀ (p : StandardHandle),
      swarmModelMeridianA.framing p 3 / swarmModelMeridianA.framing p 2 =
        Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) / Real.cos (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
    intro p
    have hr2_pos : (0 : ℝ) < 1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64 := by
      have := (abs_le.mp (Real.abs_cos_le_one ((p.2 : Euc 2) 1 / 8))).1
      have := (abs_le.mp (Real.abs_sin_le_one ((p.2 : Euc 2) 1 / 8))).2; linarith
    have hsnd : euc4SndCLM (swarmModelMeridianA.framing p) =
        (1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) •
          rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0 := by
      change euc4SndCLM (swarmMeridianAExt (handleToEuc4 p)) = _
      unfold swarmMeridianAExt
      simp [handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : swarmModelMeridianA.framing p 2 =
        (1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) *
          Real.cos (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
      simpa [euc4SndCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hsnd
    have h3 : swarmModelMeridianA.framing p 3 =
        (1 + (Real.cos ((p.2 : Euc 2) 1 / 8) - Real.sin ((p.2 : Euc 2) 1 / 8)) / 64) *
          Real.sin (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) := by
      simpa [euc4SndCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hsnd
    rw [h2, h3, mul_div_mul_left _ _ hr2_pos.ne']
  have hp20_le : ∀ p : StandardHandle, |(p.2 : Euc 2) 0 / 8| ≤ 1 / 8 := fun p => by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  refine ⟨θ_ns, hθ_pos, hθ_lt, ?_, ?_, ?_, ?_⟩
  · -- (1) `v0ModelNeckAndSlab`
    rintro z (⟨u, hu, rfl⟩ | ⟨p, ⟨_, _⟩, rfl⟩) hzQ hθz
    · set s := u.1 2
      obtain ⟨hfst_eq, hn1, hn2, _, _, _⟩ := v0ModelExactNeck_fst_snd hu
      by_cases hs : s ^ 2 ≤ 16 / 100
      · exact sub24NeckNarrowModelShell_of_unit_norms
          (by rw [hn1, swarmR1_eq_one hs])
          (by rw [hn2, swarmBeta_eq_zero (by linarith)]; ring)
      · exfalso
        push Not at hs
        have habs_ge : 2 / 5 ≤ |s| := by
          have : (2 / 5 : ℝ) ^ 2 < |s| ^ 2 := by rw [sq_abs]; linarith
          nlinarith [abs_nonneg s]
        have hs_far : s ∈ S_far := by
          rcases le_abs.mp habs_ge with hpos | hneg
          · exact Or.inr ⟨hpos, (abs_le.mp hu).2⟩
          · exact Or.inl ⟨(abs_le.mp hu).1, by linarith⟩
        have hφ_ge : c_neck ≤ φ s := hs₀_min hs_far
        have hz0_eq : swarmBlendNeckShifted (1 / 16) (u.1, 0) 0 =
            swarmR1 s * Real.cos (swarmShiftAngle (swarmThetaPreLong s)) := by
          simpa [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 0) hfst_eq
        have hz1_eq : swarmBlendNeckShifted (1 / 16) (u.1, 0) 1 =
            swarmR1 s * Real.sin (swarmShiftAngle (swarmThetaPreLong s)) := by
          simpa [euc4FstCLM, euc4ToEuc2Prod, rotAngle2D, torusBaseE0] using congrArg (fun v : Euc 2 => v 1) hfst_eq
        have hr1_pos : 0 < swarmR1 s := by linarith [(swarmR1_bounds s).1]
        have hcos_pos : 0 < Real.cos (swarmShiftAngle (swarmThetaPreLong s)) :=
          pos_of_mul_pos_right (hz0_eq ▸ hzQ.1) hr1_pos.le
        have hdiv : swarmBlendNeckShifted (1 / 16) (u.1, 0) 1 / swarmBlendNeckShifted (1 / 16) (u.1, 0) 0 =
            Real.sin (swarmShiftAngle (swarmThetaPreLong s)) / Real.cos (swarmShiftAngle (swarmThetaPreLong s)) := by
          rw [hz0_eq, hz1_eq, mul_div_mul_left _ _ hr1_pos.ne']
        have ht1_lt : |sub24NeckTheta1 (swarmBlendNeckShifted (1 / 16) (u.1, 0))| <
            Real.arctan (Real.sqrt (c_neck / 2)) :=
          (abs_sub24NeckTheta1_le_norm _).trans_lt (hθz.trans_lt hθ_lt_neck)
        have hdiv_lt : |Real.sin (swarmShiftAngle (swarmThetaPreLong s)) /
            Real.cos (swarmShiftAngle (swarmThetaPreLong s))| < Real.sqrt (c_neck / 2) := by
          rw [← hdiv, abs_lt]
          constructor
          · exact Real.arctan_strictMono.lt_iff_lt.mp (by rw [Real.arctan_neg]; exact (abs_lt.mp ht1_lt).1)
          · exact Real.arctan_strictMono.lt_iff_lt.mp (abs_lt.mp ht1_lt).2
        have hsin_sq : Real.sin (swarmShiftAngle (swarmThetaPreLong s)) ^ 2 < c_neck / 2 := by
          have h1 : (Real.sin (swarmShiftAngle (swarmThetaPreLong s)) /
              Real.cos (swarmShiftAngle (swarmThetaPreLong s))) ^ 2 < c_neck / 2 := by
            have := sq_lt_sq' (by linarith [abs_nonneg (Real.sin (swarmShiftAngle (swarmThetaPreLong s)) /
                Real.cos (swarmShiftAngle (swarmThetaPreLong s)))]) hdiv_lt
            rwa [sq_abs, Real.sq_sqrt (by linarith)] at this
          have hcos_le1 : Real.cos (swarmShiftAngle (swarmThetaPreLong s)) ^ 2 ≤ 1 := by
            have := Real.cos_sq_add_sin_sq (swarmShiftAngle (swarmThetaPreLong s))
            nlinarith [sq_nonneg (Real.sin (swarmShiftAngle (swarmThetaPreLong s)))]
          have hmul : Real.sin (swarmShiftAngle (swarmThetaPreLong s)) ^ 2 =
              (Real.sin (swarmShiftAngle (swarmThetaPreLong s)) /
                Real.cos (swarmShiftAngle (swarmThetaPreLong s))) ^ 2 *
                Real.cos (swarmShiftAngle (swarmThetaPreLong s)) ^ 2 := by
            field_simp [hcos_pos.ne']
          nlinarith [sq_nonneg (Real.sin (swarmShiftAngle (swarmThetaPreLong s)) /
            Real.cos (swarmShiftAngle (swarmThetaPreLong s)))]
        have hcos_sq : (Real.cos (swarmShiftAngle (swarmThetaPreLong s)) - 1) ^ 2 ≤
            Real.sin (swarmShiftAngle (swarmThetaPreLong s)) ^ 2 := by
          have hcs := Real.cos_sq_add_sin_sq (swarmShiftAngle (swarmThetaPreLong s))
          have hle1 : Real.cos (swarmShiftAngle (swarmThetaPreLong s)) ≤ 1 := (abs_le.mp (Real.abs_cos_le_one _)).2
          nlinarith
        dsimp only [φ] at hφ_ge; linarith
    · exfalso
      have hgt : θ_ns < sub24NeckTheta1 (swarmModelMeridianB.framing p) := by
        unfold sub24NeckTheta1; rw [hMerB_div p]; exact hshift_gt (hp20_le p)
      have := (le_abs_self _).trans (abs_sub24NeckTheta1_le_norm (swarmModelMeridianB.framing p))
      linarith
  · -- (2) `basisA ∪ basisB`
    rintro z (⟨p, rfl⟩ | ⟨p, rfl⟩) _
    · rw [(swarmModelMeridianA.agrees_boundary p).symm]
      have hgt : θ_ns < sub24NeckTheta2 (swarmModelMeridianA.framing p.1) := by
        unfold sub24NeckTheta2; rw [hMerA_div p.1]; exact hshift_gt (hp20_le p.1)
      exact hgt.trans_le ((le_abs_self _).trans (abs_sub24NeckTheta2_le_norm _))
    · rw [(swarmModelMeridianB.agrees_boundary p).symm]
      have hgt : θ_ns < sub24NeckTheta1 (swarmModelMeridianB.framing p.1) := by
        unfold sub24NeckTheta1; rw [hMerB_div p.1]; exact hshift_gt (hp20_le p.1)
      exact hgt.trans_le ((le_abs_self _).trans (abs_sub24NeckTheta1_le_norm _))
  · -- (3) `v0ModelArchedCrescent`
    intro z hz hQ; linarith [(v0ModelArchedCrescent_bounds hz).2.2.2.2.1, hQ.2]
  · -- (4) `s24cModelAngZone`
    intro z hz hQ
    have hbd := cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hz.1
    have hz0_lt2 : z 0 < 2 := by
      have h1 : |z 0| ≤ ‖euc4FstCLM z‖ := by
        have h := PiLp.norm_apply_le (euc4FstCLM z) 0
        simpa [euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs] using h
      linarith [(abs_le.mp h1).2, hbd.2.1, cliffR0_lt_16]
    have hdiv_gt : (1 / 400 : ℝ) < z 1 / z 0 := by
      rw [lt_div_iff₀ hQ.1]; linarith [hz.2, hQ.1]
    exact (hθ_le_a400.trans_lt (Real.arctan_strictMono hdiv_gt)).trans_le
      ((le_abs_self _).trans (abs_sub24NeckTheta1_le_norm z))

end UniformPolarGap

#print axioms sub24Neck_exists_polar_gap_theta

end Poincare4DModern.Core
