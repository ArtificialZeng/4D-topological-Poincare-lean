import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02A_PolarPushOut4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v5_canon` Geometric Closer — Module 02B: Manifold-Level Clifford Radial Push-Out Diffeomorphisms
(`BKKPR15_16Stage4_SwarmTorusV5Geom_02B_ManifoldPushOut4D`)

Lifts the pure Euclidean radial push-out diffeomorphism from Module `02A` into `M`:

1. **`v5geomClamp2D`**: Closed-form global `C^∞` radial clamp `Euc 2 → Euc 2` equal to `id` on
   `closedBall 0 R₁` and bounded in norm by `R₂` everywhere on `Euc 2` (for `0 < R₁ < R₂`).
2. **`swarmModelMeridianB_cliffRhoSq_ge`**: For ALL `p : StandardHandle`, `2 / 64² ≤ cliffRhoSq (swarmModelMeridianB.framing p)`.
3. **`exists_delta_clifford_nhd_disj_closed`**: Any closed `Z ⊆ M` disjoint from
   `D_thick k ∪ Set.range (torusPuncture k).framing` is disjoint from `scaledEmbed '' {cliffRhoSq < (cliffR0 + δ)²}`
   for some `0 < δ ≤ 1 / 16`.
4. **`v5geom_whitney_covers_modelQuarter_in_thickening`**: Connectedness + IFT proof that
   `(Qv.Q.S.whitney k).core` covers ALL of `ModelWhitneyQuarter ∩ {cliffRhoSq ≤ cliffR0²}`.
5. **`exists_v5geom_clifford_radial_pushOut_manifold`**: Lifts `Ψ` via `SmoothDiffeo4D.ofChartDiffeo`
   to a global `Φ : SmoothDiffeo4D M` supported inside `scaledEmbed '' {cliffRhoSq < (cliffR0 + δ)²}`
   fixing `(Qv.Q.clifford k).torus`, `Set.range (Qv.Q.torusPuncture k).framing`, and
   `Set.range (Qv.Q.S.whitney k).core` pointwise, preserving `D_thick kᶜ`, and pushing ANY compact `X`
   avoiding those three sets strictly outside `D_thick k` AND strictly outside EVERY `swarmLiftParTorus k`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Geom

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Closed-Form `C^∞` 2D Radial Clamp & Meridian-B Lower Bound -/

section Helpers2D

/-- Global `C^∞` radial clamp in `Euc 2`: equals `id` on `‖v‖ ≤ R₁` and satisfies `‖·‖ ≤ R₂`
everywhere on `Euc 2` (for `0 < R₁ < R₂`). -/
def v5geomClamp2D (R₁ R₂ : ℝ) (v : Euc 2) : Euc 2 :=
  let t := (v 0) ^ 2 + (v 1) ^ 2
  let s := Real.smoothTransition ((t - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
  ((1 - s) + s * (R₂ / Real.sqrt (t + R₂ ^ 2))) • v

lemma contDiff_v5geomClamp2D {R₁ R₂ : ℝ} (hR₂ : 0 < R₂) :
    ContDiff ℝ ∞ (v5geomClamp2D R₁ R₂) := by
  unfold v5geomClamp2D
  have ht : ContDiff ℝ ∞ (fun v : Euc 2 => (v 0) ^ 2 + (v 1) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hs : ContDiff ℝ ∞ (fun v : Euc 2 =>
      Real.smoothTransition (((v 0) ^ 2 + (v 1) ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))) :=
    Real.smoothTransition.contDiff.comp ((ht.sub contDiff_const).div_const _)
  have hsq : ContDiff ℝ ∞ (fun v : Euc 2 => Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + R₂ ^ 2)) :=
    (ht.add contDiff_const).sqrt fun v => by positivity
  have hdiv : ContDiff ℝ ∞ (fun v : Euc 2 => R₂ / Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + R₂ ^ 2)) :=
    contDiff_const.div hsq fun v => ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  exact ((contDiff_const.sub hs).add (hs.mul hdiv)).smul contDiff_id

lemma v5geomClamp2D_eq_self {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hlt : R₁ < R₂) {v : Euc 2}
    (hv : ‖v‖ ≤ R₁) : v5geomClamp2D R₁ R₂ v = v := by
  unfold v5geomClamp2D
  have ht : (v 0) ^ 2 + (v 1) ^ 2 ≤ R₁ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    nlinarith [norm_nonneg v]
  have hs0 : Real.smoothTransition (((v 0) ^ 2 + (v 1) ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))
  simp [hs0]

lemma norm_v5geomClamp2D_le {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hlt : R₁ < R₂) (v : Euc 2) :
    ‖v5geomClamp2D R₁ R₂ v‖ ≤ R₂ := by
  unfold v5geomClamp2D
  have hR₂ : 0 < R₂ := hR₁.trans hlt
  have hnorm_sq : (v 0) ^ 2 + (v 1) ^ 2 = ‖v‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; exact h.symm
  set t := (v 0) ^ 2 + (v 1) ^ 2
  set s := Real.smoothTransition ((t - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have hrt_ge : R₂ ≤ Real.sqrt (t + R₂ ^ 2) := by
    have : R₂ ^ 2 ≤ t + R₂ ^ 2 := by dsimp only [t]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    calc R₂ = Real.sqrt (R₂ ^ 2) := (Real.sqrt_sq hR₂.le).symm
      _ ≤ Real.sqrt (t + R₂ ^ 2) := Real.sqrt_le_sqrt this
  have hrt_pos : 0 < Real.sqrt (t + R₂ ^ 2) := lt_of_lt_of_le hR₂ hrt_ge
  have hq_nn : 0 ≤ R₂ / Real.sqrt (t + R₂ ^ 2) := div_nonneg hR₂.le hrt_pos.le
  have hq_le1 : R₂ / Real.sqrt (t + R₂ ^ 2) ≤ 1 := (div_le_one hrt_pos).mpr hrt_ge
  have hfac_nn : 0 ≤ (1 - s) + s * (R₂ / Real.sqrt (t + R₂ ^ 2)) := by nlinarith
  have hfac_le1 : (1 - s) + s * (R₂ / Real.sqrt (t + R₂ ^ 2)) ≤ 1 := by nlinarith
  rw [norm_smul, Real.norm_of_nonneg hfac_nn]
  by_cases hv : ‖v‖ ≤ R₂
  · nlinarith [norm_nonneg v]
  · push Not at hv
    have hs_eq1 : s = 1 := Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by nlinarith), hnorm_sq]; nlinarith)
    rw [hs_eq1, sub_self, zero_add, one_mul, div_mul_eq_mul_div, div_le_iff₀ hrt_pos]
    have hnorm_le_rt : ‖v‖ ≤ Real.sqrt (t + R₂ ^ 2) := by
      have : ‖v‖ ^ 2 ≤ t + R₂ ^ 2 := by rw [← hnorm_sq]; nlinarith
      calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        _ ≤ Real.sqrt (t + R₂ ^ 2) := Real.sqrt_le_sqrt this
    nlinarith

/-- For ALL `p : StandardHandle`, `2 / 64² ≤ cliffRhoSq (swarmModelMeridianB.framing p)`. -/
lemma swarmModelMeridianB_cliffRhoSq_ge (p : StandardHandle) :
    2 / 64 ^ 2 ≤ cliffRhoSq (swarmModelMeridianB.framing p) := by
  by_cases hp : (p.1 : Euc 2) ∈ OpenD2
  · exact (swarmModelMeridianB_cliffRhoSq_gt hp).le
  · obtain ⟨hn1, hn2⟩ := swarmModelMeridianB_norms p
    have hu1 : ‖(p.1 : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hp))
    set β := (p.2 : Euc 2) 1 / 8
    have hcs := Real.cos_sq_add_sin_sq β
    unfold cliffRhoSq; rw [hn1, hn2, hu1, mul_one]
    have : ((1 - (Real.cos β + Real.sin β) / 64) - 1) ^ 2 +
        ((1 - (Real.cos β - Real.sin β) / 64) - 1) ^ 2 =
        2 * (Real.cos β ^ 2 + Real.sin β ^ 2) / 64 ^ 2 := by ring
    rw [this, hcs, mul_one]

end Helpers2D

/-! ## Section 2: Neighborhood Separation & Whitney Cover of `ModelWhitneyQuarter` -/

section ManifoldCliffordPushOut

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Any closed set `Z ⊆ M` disjoint from `D_thick k ∪ Set.range (torusPuncture k).framing` is
disjoint from `scaledEmbed '' {cliffRhoSq < (cliffR0 + δ)²}` for some `0 < δ ≤ 1 / 16`. -/
lemma exists_delta_clifford_nhd_disj_closed
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z : Set M} (hZ_cl : IsClosed Z)
    (hdisj : Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪
      Set.range (Qv.Q.torusPuncture k).framing) Z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧
      Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed ''
        {z : Euc4 | cliffRhoSq z < (cliffR0 + δ) ^ 2}) Z := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  let B : Set Euc4 := {z : Euc4 | cliffRhoSq z ≤ (cliffR0 + 1 / 16) ^ 2}
  have hB_sub2 : B ⊆ Metric.ball (0 : Euc4) 2 := fun z hz =>
    (cliffRhoSq_lt_bounds (by linarith [cliffR0_pos]) (by linarith [cliffR0_lt_16]) hz).2.2.2.2
  have hB_cpt : IsCompact B :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      (isClosed_le continuous_cliffRhoSq continuous_const)
      fun z hz => Metric.ball_subset_closedBall (hB_sub2 hz)
  have hCB_cont : ContinuousOn C.scaledEmbed B :=
    (OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.mono
      fun z hz => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hB_sub2 hz)
  let S : Set Euc4 := {z : Euc4 | z ∈ B ∧ C.scaledEmbed z ∈ Z}
  have hS_cpt : IsCompact S :=
    hB_cpt.of_isClosed_subset
      (hCB_cont.preimage_isClosed_of_isClosed hB_cpt.isClosed hZ_cl) fun _ hz => hz.1
  by_cases hne : S.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := hS_cpt.exists_isMinOn hne continuous_cliffRhoSq.continuousOn
    have hz₀_gt : cliffR0 ^ 2 < cliffRhoSq z₀ := by
      refine lt_of_not_ge fun hle => ?_
      have hmem : C.scaledEmbed z₀ ∈ (Qv.Q.transverseSurface k).body.thickening ∪
          Set.range (Qv.Q.torusPuncture k).framing := by
        rcases cliffRhoSq_le_mem_stage_union_puncture hle with hD | ⟨p, hp⟩
        · left; rw [hLift.body_thickening_eq k]; exact ⟨z₀, hD, rfl⟩
        · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
      exact Set.disjoint_left.mp hdisj hmem hz₀.2
    have hrt_gt : cliffR0 < Real.sqrt (cliffRhoSq z₀) := by
      have h1 : cliffR0 ^ 2 < Real.sqrt (cliffRhoSq z₀) ^ 2 := by
        rw [Real.sq_sqrt (cliffRhoSq_nonneg z₀)]; exact hz₀_gt
      nlinarith [cliffR0_pos, Real.sqrt_nonneg (cliffRhoSq z₀)]
    let δ : ℝ := min (1 / 16) ((Real.sqrt (cliffRhoSq z₀) - cliffR0) / 2)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ16 : δ ≤ 1 / 16 := min_le_left _ _
    refine ⟨δ, hδ0, hδ16, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzZ
    have hzB : z ∈ B := show cliffRhoSq z ≤ (cliffR0 + 1 / 16) ^ 2 from
      (le_of_lt hz).trans (by nlinarith [cliffR0_pos, hδ0, hδ16])
    have hle : cliffRhoSq z₀ ≤ cliffRhoSq z := hmin ⟨hzB, hzZ⟩
    have hlt : cliffR0 + δ < Real.sqrt (cliffRhoSq z₀) := by
      have : δ ≤ (Real.sqrt (cliffRhoSq z₀) - cliffR0) / 2 := min_le_right _ _
      linarith
    have hz_lt : cliffRhoSq z < (cliffR0 + δ) ^ 2 := hz
    have hlt_sq : (cliffR0 + δ) ^ 2 < cliffRhoSq z₀ := by
      have h := mul_self_lt_mul_self (by linarith [cliffR0_pos]) hlt
      rwa [← sq, ← sq, Real.sq_sqrt (cliffRhoSq_nonneg z₀)] at h
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 16, by norm_num, le_rfl, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzZ
    have : z ∈ S := ⟨show cliffRhoSq z ≤ (cliffR0 + 1 / 16) ^ 2 from le_of_lt hz, hzZ⟩
    rw [hne] at this; exact this

omit [SecondCountableTopology M] in
/-- Helper: `C.scaledEmbed '' U` is open in `M` whenever `U ⊆ Metric.ball 0 4` is open in `Euc4`. -/
lemma isOpen_scaledEmbed_image {C : SmoothChart4D M K} (hR4 : 4 * C.scale < C.radius)
    {U : Set Euc4} (hU_open : IsOpen U) (hU_sub : U ⊆ Metric.ball (0 : Euc4) 4) :
    IsOpen (C.scaledEmbed '' U) := by
  have hsc0 : 0 < C.scale := C.scale_pos
  let f : Euc4 → Euc4 := fun w => C.scale⁻¹ • (w - C.center)
  have hf_cont : Continuous f := (continuous_id.sub continuous_const).const_smul C.scale⁻¹
  have hEq : C.scaledEmbed '' U = C.e.source ∩ C.e ⁻¹' (f ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨z, hzU, rfl⟩
      have hbz : C.center + C.scale • z ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsc0.le]
        have h4 : ‖z‖ < 4 := mem_ball_zero_iff.mp (hU_sub hzU)
        nlinarith
      have hzt : C.center + C.scale • z ∈ C.e.target :=
        C.closedBall_subset_target (Metric.ball_subset_closedBall hbz)
      have hsrc : C.scaledEmbed z ∈ C.e.source := C.e.map_target hzt
      refine ⟨hsrc, ?_⟩
      change f (C.e (C.e.symm (C.center + C.scale • z))) ∈ U
      rw [C.e.right_inv hzt]
      dsimp only [f]; rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsc0.ne', one_smul]
    · rintro ⟨hx_src, hx_U⟩
      refine ⟨f (C.e x), hx_U, ?_⟩
      change C.e.symm (C.center + C.scale • (C.scale⁻¹ • (C.e x - C.center))) = x
      rw [smul_smul, mul_inv_cancel₀ hsc0.ne', one_smul, add_sub_cancel, C.e.left_inv hx_src]
  rw [hEq]
  exact C.e.continuousOn.isOpen_inter_preimage C.e.open_source (hU_open.preimage hf_cont)

/-- **Connectedness/IFT Lemma (`v5geom_whitney_covers_modelQuarter_in_thickening`)**:
Because `(Qv.Q.S.whitney k).core` passes through `q k = scaledEmbed (1, 0, 1, 0)` and stays inside
`ModelWhitneyQuarter` throughout `D_thick k ∪ torusPuncture k`, it covers the ENTIRE 2-disk
`ModelWhitneyQuarter ∩ {cliffRhoSq ≤ cliffR0²}`! -/
lemma v5geom_whitney_covers_modelQuarter_in_thickening
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {z : Euc4} (hz_rho : cliffRhoSq z ≤ cliffR0 ^ 2)
    (hz_W : z ∈ DiffTop.ModelWhitneyQuarter) :
    (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ Set.range (Qv.Q.S.whitney k).core := by
  classical
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hsc0 : 0 < C.scale := C.scale_pos
  have hInj4 := C.scaledEmbed_injOn hR4.le
  let g : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![1 + u 0, 0, 1 + u 1, 0]
  have hg_cont : Continuous g := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    · exact continuous_const
    · exact continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    · exact continuous_const
  have hg_rho : ∀ u : Euc 2, ‖u‖ ≤ cliffR0 → cliffRhoSq (g u) = ‖u‖ ^ 2 := fun u hu => by
    have h0 : |u 0| ≤ cliffR0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans hu
    have h1 : |u 1| ≤ cliffR0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans hu
    have hp0 : 0 ≤ 1 + u 0 := by linarith [(abs_le.mp h0).1, cliffR0_lt_16]
    have hp1 : 0 ≤ 1 + u 1 := by linarith [(abs_le.mp h1).1, cliffR0_lt_16]
    have hn1 : ‖euc4FstCLM (g u)‖ = 1 + u 0 := by
      have hsq : ‖euc4FstCLM (g u)‖ ^ 2 = (1 + u 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [g, euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4FstCLM (g u))]
    have hn2 : ‖euc4SndCLM (g u)‖ = 1 + u 1 := by
      have hsq : ‖euc4SndCLM (g u)‖ ^ 2 = (1 + u 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [g, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4SndCLM (g u))]
    unfold cliffRhoSq; rw [hn1, hn2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hg_ball2 : ∀ u : Euc 2, ‖u‖ ≤ cliffR0 → g u ∈ Metric.ball (0 : Euc4) 2 := fun u hu =>
    (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16])
      (by rw [hg_rho u hu]; nlinarith [norm_nonneg u])).2.2.2.2
  have hg_mem_BP : ∀ u : Euc 2, ‖u‖ ≤ cliffR0 →
      C.scaledEmbed (g u) ∈ (Qv.Q.transverseSurface k).body.thickening ∪
        Set.range (Qv.Q.torusPuncture k).framing := fun u hu => by
    have hmem := cliffRhoSq_le_mem_stage_union_puncture (w := g u)
      (by rw [hg_rho u hu]; nlinarith [norm_nonneg u])
    rcases hmem with hB | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq k]; exact ⟨g u, hB, rfl⟩
    · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
  let U : Set (Euc 2) := Metric.ball (0 : Euc 2) cliffR0
  let S : Set (Euc 2) := {u : Euc 2 | u ∈ U ∧ C.scaledEmbed (g u) ∈ Set.range (Qv.Q.S.whitney k).core}
  have h0_S : (0 : Euc 2) ∈ S := by
    refine ⟨Metric.mem_ball_self cliffR0_pos, ?_⟩
    obtain ⟨x, hx_eq, hq_eq, _⟩ := Qv.Q.body_transverse k
    have hg0 : g 0 = DiffTop.cliffordParam 1 (0, 0) := by
      ext i; fin_cases i <;> simp [g, DiffTop.cliffordParam]
    rw [hg0, ← hq_eq, ← hx_eq]; exact ⟨x, rfl⟩
  have hW_cpt : IsCompact (Set.range (Qv.Q.S.whitney k).core) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    exact isCompact_range (Qv.Q.S.whitney k).core.continuous
  have hCg_cont : ContinuousOn (fun u : Euc 2 => C.scaledEmbed (g u)) (Metric.closedBall (0 : Euc 2) cliffR0) :=
    ((OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.continuousOn.comp hg_cont.continuousOn
      fun u hu => Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (hg_ball2 u (mem_closedBall_zero_iff.mp hu)))
  have hS_closed : IsClosed (S ∪ Uᶜ) := by
    have hEq : S ∪ Uᶜ = {u : Euc 2 | u ∈ Metric.closedBall (0 : Euc 2) cliffR0 ∧
        C.scaledEmbed (g u) ∈ Set.range (Qv.Q.S.whitney k).core} ∪ Uᶜ := by
      ext u; simp only [mem_union, mem_compl_iff, Set.mem_ofPred_eq, S, U]
      by_cases hu : u ∈ Metric.ball (0 : Euc 2) cliffR0
      · simp [hu, Metric.ball_subset_closedBall hu]
      · simp [hu]
    rw [hEq]
    exact (hCg_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hW_cpt.isClosed).union
      Metric.isOpen_ball.isClosed_compl
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro u₀ ⟨hu₀U, ⟨x₀, hx₀⟩⟩
    have hu₀_lt : ‖u₀‖ < cliffR0 := mem_ball_zero_iff.mp hu₀U
    have hx₀_open : (x₀ : Euc 2) ∈ OpenD2 := by
      rw [OpenD2, mem_ball_zero_iff]
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp x₀.2) fun h1 => ?_
      let u_half : ClosedD2 := ⟨(1 / 2 : ℝ) • x₀.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num⟩
      have hu_norm : ‖(u_half : Euc 2)‖ = 1 / 2 := by
        change ‖(1 / 2 : ℝ) • x₀.1‖ = _; rw [norm_smul, Real.norm_of_nonneg (by norm_num), h1]; norm_num
      let p_c : outerCollarAnnulus :=
        ⟨(u_half, ⟨0, mem_closedBall_self zero_le_one⟩), by change (1 / 4 : ℝ) ≤ ‖(u_half : Euc 2)‖; linarith⟩
      have hp_le : ‖(p_c.1.1 : Euc 2)‖ ≤ 1 / 2 := by change ‖(u_half : Euc 2)‖ ≤ 1 / 2; linarith
      have hpc_eq : preparedInnerHandle p_c hp_le = (x₀, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext (Subtype.ext (by change (2 : ℝ) • ((1 / 2 : ℝ) • x₀.1) = x₀.1; rw [smul_smul]; norm_num)) rfl
      have hmem_col : (Qv.Q.S.whitney k).core x₀ ∈ Set.range (Qv.Q.S.outerCollar k).collarMap :=
        ⟨p_c, by rw [Qv.Q.inner_match k p_c hp_le, hpc_eq]; rfl⟩
      have hdisj_col : Disjoint ((Qv.Q.transverseSurface k).body.thickening ∪
          Set.range (Qv.Q.torusPuncture k).framing) (Set.range (Qv.Q.S.outerCollar k).collarMap) :=
        Disjoint.union_left
          ((Qv.Q.transverse_full_collar_clear k k).mono_left (subset_union_left.trans subset_union_left))
          (Qv.torusPuncture_collar_clear k k)
      exact Set.disjoint_left.mp hdisj_col (hx₀ ▸ hg_mem_BP u₀ hu₀_lt.le) hmem_col
    let V_open : Set Euc4 := {w : Euc4 | cliffRhoSq w < cliffR0 ^ 2}
    have hV_open : IsOpen V_open := isOpen_lt continuous_cliffRhoSq continuous_const
    have hV_sub_ball4 : V_open ⊆ Metric.ball (0 : Euc4) 4 := fun w hw =>
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hw.le).2.2.2.2
    have hV_img_open : IsOpen (C.scaledEmbed '' V_open) :=
      isOpen_scaledEmbed_image hR4 hV_open hV_sub_ball4
    have hcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (Qv.Q.S.whitney k)) :=
      (Qv.Q.S.whitney k).contMDiff_extMap.comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hx₀_V : discCoreMap4D (Qv.Q.S.whitney k) x₀.1 ∈ C.scaledEmbed '' V_open := by
      refine ⟨g u₀, ?_, hx₀.symm.trans (discCoreMap4D_eq_core (Qv.Q.S.whitney k) x₀).symm⟩
      change cliffRhoSq (g u₀) < cliffR0 ^ 2
      rw [hg_rho u₀ hu₀_lt.le]; nlinarith [norm_nonneg u₀]
    let D_nbhd : Set (Euc 2) := OpenD2 ∩ (discCoreMap4D (Qv.Q.S.whitney k) ⁻¹' (C.scaledEmbed '' V_open))
    have hD_open : IsOpen D_nbhd :=
      Metric.isOpen_ball.inter (hV_img_open.preimage hcore_sm.continuous)
    have hx₀_D : x₀.1 ∈ D_nbhd := ⟨hx₀_open, hx₀_V⟩
    let scaledInv : M → Euc4 := fun y => C.scale⁻¹ • (C.e y - C.center)
    let π : Euc4 →L[ℝ] Euc 2 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          if i = 0 then EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
          else EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))
    let ψ : Euc 2 → Euc 2 := fun x =>
      π (scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x)) - WithLp.toLp 2 ![(1 : ℝ), 1]
    have hinv_eq : ∀ w ∈ Metric.ball (0 : Euc4) 4, scaledInv (C.scaledEmbed w) = w := fun w hw => by
      dsimp only [scaledInv, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
      have hbw : C.center + C.scale • w ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsc0.le]
        have h4 : ‖w‖ < 4 := mem_ball_zero_iff.mp hw
        nlinarith
      rw [C.e.right_inv (C.closedBall_subset_target (Metric.ball_subset_closedBall hbw)),
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsc0.ne', one_smul]
    have hD_in_g : ∀ x ∈ D_nbhd, ∃ u : Euc 2, u ∈ U ∧ discCoreMap4D (Qv.Q.S.whitney k) x = C.scaledEmbed (g u) := by
      intro x hx
      rcases hx.2 with ⟨w, hwV, hwEq⟩
      have hxC : x ∈ ClosedD2 := Metric.ball_subset_closedBall hx.1
      have hmem_core : C.scaledEmbed w ∈ Set.range (Qv.Q.S.whitney k).core :=
        ⟨⟨x, hxC⟩, (discCoreMap4D_eq_core _ _).symm.trans hwEq.symm⟩
      have hmem_BP : C.scaledEmbed w ∈ (Qv.Q.transverseSurface k).body.thickening ∪
          Set.range (Qv.Q.torusPuncture k).framing := by
        rcases cliffRhoSq_le_mem_stage_union_puncture hwV.le with hB | ⟨p, hp⟩
        · left; rw [hLift.body_thickening_eq k]; exact ⟨w, hB, rfl⟩
        · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
      obtain ⟨w', ⟨hw'W, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model k ⟨hmem_core, hmem_BP⟩
      have hww' : w = w' := hInj4 (Metric.ball_subset_closedBall (hV_sub_ball4 hwV)) hw'4 hw'Eq.symm
      rw [← hww'] at hw'W
      let u : Euc 2 := WithLp.toLp 2 ![w 0 - 1, w 2 - 1]
      have hgu : g u = w := by
        ext i; fin_cases i
        · simp [g, u]
        · simp [g, hw'W.2.1]
        · simp [g, u]
        · simp [g, hw'W.2.2.2]
      have hu_lt : ‖u‖ < cliffR0 := by
        have hsq : ‖u‖ ^ 2 < cliffR0 ^ 2 := by
          have hn1 : ‖euc4FstCLM w‖ = w 0 := by
            have h : ‖euc4FstCLM w‖ ^ 2 = w 0 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [euc4FstCLM, euc4ToEuc2Prod, hw'W.2.1, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (euc4FstCLM w), hw'W.1]
          have hn2 : ‖euc4SndCLM w‖ = w 2 := by
            have h : ‖euc4SndCLM w‖ ^ 2 = w 2 ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [euc4SndCLM, euc4ToEuc2Prod, hw'W.2.2.2, Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (euc4SndCLM w), hw'W.2.2.1]
          have hu_sq : ‖u‖ ^ 2 = cliffRhoSq w := by
            unfold cliffRhoSq; rw [hn1, hn2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [u, Real.norm_eq_abs, sq_abs]
          rw [hu_sq]; exact hwV
        nlinarith [norm_nonneg u, cliffR0_pos]
      exact ⟨u, mem_ball_zero_iff.mpr hu_lt, hwEq.symm.trans (by rw [hgu])⟩
    have hψ_eq_g : ∀ x ∈ D_nbhd, g (ψ x) = scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x) := by
      intro x hx
      obtain ⟨u, huU, huEq⟩ := hD_in_g x hx
      have hgu4 : g u ∈ Metric.ball (0 : Euc4) 4 :=
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hg_ball2 u (mem_ball_zero_iff.mp huU).le)
      have hsc_eq : scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x) = g u := by
        rw [huEq, hinv_eq (g u) hgu4]
      have hψu : ψ x = u := by
        dsimp only [ψ]; rw [hsc_eq]; ext i; fin_cases i <;> simp [π, g]
      rw [hψu, hsc_eq]
    have hψ_x0 : ψ x₀.1 = u₀ := by
      have hgu4 : g u₀ ∈ Metric.ball (0 : Euc4) 4 :=
        Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hg_ball2 u₀ hu₀_lt.le)
      dsimp only [ψ]; rw [discCoreMap4D_eq_core, hx₀, hinv_eq (g u₀) hgu4]
      ext i; fin_cases i <;> simp [π, g]
    have hC_sub_src : C.scaledEmbed '' V_open ⊆ C.e.source := by
      rintro _ ⟨w, hwV, rfl⟩
      exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg hsc0.le]
        have h4 : ‖w‖ < 4 := mem_ball_zero_iff.mp (hV_sub_ball4 hwV)
        nlinarith)))
    have hscInv_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x₀.1) := by
      have hsrc := C.e.open_source.mem_nhds (hC_sub_src hx₀_V)
      have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (discCoreMap4D (Qv.Q.S.whitney k) x₀.1) :=
        (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt hsrc
      exact (((contDiff_id.sub contDiff_const).const_smul C.scale⁻¹).contMDiff.contMDiffAt).comp _ he_sm
    have hF_sm : ContDiffAt ℝ ∞ (fun x : Euc 2 => scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x)) x₀.1 :=
      contMDiffAt_iff_contDiffAt.mp (hscInv_sm.comp x₀.1 (hcore_sm x₀.1))
    have hψ_sm : ContDiffAt ℝ ∞ ψ x₀.1 :=
      (π.contDiff.contDiffAt.comp x₀.1 hF_sm).sub contDiffAt_const
    have hF_inj : Function.Injective
        (fderiv ℝ (fun x : Euc 2 => scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x)) x₀.1) := by
      have hbij4 := Qv.Q.S.whitney_bij_fderiv k (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
      let y₀ := (Qv.Q.S.whitney k).extMap (handleToEuc4 (x₀, ⟨0, mem_closedBall_self zero_le_one⟩))
      have hy₀_eq : y₀ = discCoreMap4D (Qv.Q.S.whitney k) x₀.1 := rfl
      have hy₀_t : chartAt Euc4 y₀ y₀ ∈ (chartAt Euc4 y₀).target :=
        (chartAt Euc4 y₀).map_source (mem_chart_source _ _)
      have hC_ch : ContDiffAt ℝ ∞ (scaledInv ∘ (chartAt Euc4 y₀).symm) (chartAt Euc4 y₀ y₀) := by
        have hsym : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 y₀).symm (chartAt Euc4 y₀ y₀) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := y₀)).contMDiffAt
            ((chartAt Euc4 y₀).open_target.mem_nhds hy₀_t)
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ scaledInv ((chartAt Euc4 y₀).symm (chartAt Euc4 y₀ y₀)) := by
          rw [(chartAt Euc4 y₀).left_inv (mem_chart_source _ _), hy₀_eq]; exact hscInv_sm
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp _ hsym)
      have hinv_ch : ContDiffAt ℝ ∞ (chartAt Euc4 y₀ ∘ C.scaledEmbed) (scaledInv y₀) := by
        have hsy4 : scaledInv y₀ ∈ Metric.ball (0 : Euc4) 4 := by
          rcases hx₀_V with ⟨w, hwV, hwEq⟩
          rw [hy₀_eq, ← hwEq, hinv_eq w (hV_sub_ball4 hwV)]; exact hV_sub_ball4 hwV
        have hmem_src : C.scaledEmbed (scaledInv y₀) ∈ (chartAt Euc4 y₀).source := by
          rcases hx₀_V with ⟨w, hwV, hwEq⟩
          rw [hy₀_eq, ← hwEq, hinv_eq w (hV_sub_ball4 hwV), hwEq, ← hy₀_eq]; exact mem_chart_source _ _
        have hse_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (scaledInv y₀) :=
          (OpenChart4D_A4.ofSmoothChart4D C hR4).smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hsy4)
        exact contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y₀)).contMDiffAt
            ((chartAt Euc4 y₀).open_source.mem_nhds hmem_src)).comp _ hse_sm)
      have hleft_ev : (chartAt Euc4 y₀ ∘ C.scaledEmbed) ∘ (scaledInv ∘ (chartAt Euc4 y₀).symm) =ᶠ[𝓝 (chartAt Euc4 y₀ y₀)] id := by
        have h1 : (chartAt Euc4 y₀).symm ⁻¹' (C.scaledEmbed '' V_open) ∈ 𝓝 (chartAt Euc4 y₀ y₀) := by
          have hmem : (chartAt Euc4 y₀).symm (chartAt Euc4 y₀ y₀) ∈ C.scaledEmbed '' V_open := by
            rw [(chartAt Euc4 y₀).left_inv (mem_chart_source _ _), hy₀_eq]; exact hx₀_V
          have hcont_symm : ContinuousAt (chartAt Euc4 y₀).symm (chartAt Euc4 y₀ y₀) :=
            (chartAt Euc4 y₀).continuousOn_symm.continuousAt ((chartAt Euc4 y₀).open_target.mem_nhds hy₀_t)
          exact hcont_symm.preimage_mem_nhds (hV_img_open.mem_nhds hmem)
        have h2 : (chartAt Euc4 y₀).target ∈ 𝓝 (chartAt Euc4 y₀ y₀) :=
          (chartAt Euc4 y₀).open_target.mem_nhds hy₀_t
        filter_upwards [h1, h2] with z ⟨w, hwV, hwEq⟩ hzt
        simp only [Function.comp_apply, id_eq]
        rw [← hwEq, hinv_eq w (hV_sub_ball4 hwV), hwEq, (chartAt Euc4 y₀).right_inv hzt]
      have hch_inj : Function.Injective (fderiv ℝ (scaledInv ∘ (chartAt Euc4 y₀).symm) (chartAt Euc4 y₀ y₀)) := by
        have hcomp : fderiv ℝ ((chartAt Euc4 y₀ ∘ C.scaledEmbed) ∘ (scaledInv ∘ (chartAt Euc4 y₀).symm)) (chartAt Euc4 y₀ y₀) =
            ContinuousLinearMap.id ℝ Euc4 := by rw [hleft_ev.fderiv_eq, fderiv_id]
        have hsc_y : (scaledInv ∘ (chartAt Euc4 y₀).symm) (chartAt Euc4 y₀ y₀) = scaledInv y₀ := by
          simp [(chartAt Euc4 y₀).left_inv (mem_chart_source _ _)]
        rw [fderiv_comp _ (by rw [hsc_y]; exact hinv_ch.differentiableAt (by simp))
          (hC_ch.differentiableAt (by simp))] at hcomp
        intro a b hab
        have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
        have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [← ha, ← hb, hab]
      let emb : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)
      have hemb_inj : Function.Injective emb := fun a b hab => by
        have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 (a, (0 : Euc 2)))).1 =
            (euc4ToEuc2Prod (euc2ProdToEuc4 (b, (0 : Euc 2)))).1 := congrArg euc4FstCLM hab
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1
      have hev_ext : (fun x : Euc 2 => scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x)) =ᶠ[𝓝 x₀.1]
          ((scaledInv ∘ (chartAt Euc4 y₀).symm) ∘ (chartAt Euc4 y₀ ∘ (Qv.Q.S.whitney k).extMap)) ∘ emb := by
        have hcont : ContinuousAt (fun x : Euc 2 => (Qv.Q.S.whitney k).extMap (emb x)) x₀.1 :=
          ((Qv.Q.S.whitney k).contMDiff_extMap.continuous.comp emb.continuous).continuousAt
        have hmem : (Qv.Q.S.whitney k).extMap (emb x₀.1) ∈ (chartAt Euc4 y₀).source := by
          change y₀ ∈ (chartAt Euc4 y₀).source; exact mem_chart_source _ _
        filter_upwards [hcont.preimage_mem_nhds ((chartAt Euc4 y₀).open_source.mem_nhds hmem)] with x hx
        simp only [Function.comp_apply, (chartAt Euc4 y₀).left_inv hx]; rfl
      rw [hev_ext.fderiv_eq]
      have hW_cd : ContDiffAt ℝ ∞ (chartAt Euc4 y₀ ∘ (Qv.Q.S.whitney k).extMap) (emb x₀.1) := by
        have hmem : (Qv.Q.S.whitney k).extMap (emb x₀.1) ∈ (chartAt Euc4 y₀).source := by
          change y₀ ∈ (chartAt Euc4 y₀).source; exact mem_chart_source _ _
        exact contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y₀)).contMDiffAt
            ((chartAt Euc4 y₀).open_source.mem_nhds hmem)).comp _ ((Qv.Q.S.whitney k).contMDiff_extMap _))
      have h1 : fderiv ℝ (((scaledInv ∘ (chartAt Euc4 y₀).symm) ∘ (chartAt Euc4 y₀ ∘ (Qv.Q.S.whitney k).extMap)) ∘ emb) x₀.1 =
          (fderiv ℝ (scaledInv ∘ (chartAt Euc4 y₀).symm) (chartAt Euc4 y₀ y₀)).comp
            ((fderiv ℝ (chartAt Euc4 y₀ ∘ (Qv.Q.S.whitney k).extMap) (emb x₀.1)).comp emb) := by
        have hA := (hC_ch.differentiableAt (by simp)).hasFDerivAt
        have hB := (hW_cd.differentiableAt (by simp)).hasFDerivAt
        exact ((hA.comp (emb x₀.1) hB).comp x₀.1 emb.hasFDerivAt).fderiv
      rw [h1]
      exact hch_inj.comp (hbij4.1.comp hemb_inj)
    have hψ_inj : Function.Injective (fderiv ℝ ψ x₀.1) := by
      let gL : Euc 2 →L[ℝ] Euc4 :=
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 4 =>
            match i with
            | ⟨0, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
            | ⟨1, _⟩ => 0
            | ⟨2, _⟩ => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
            | ⟨3, _⟩ => 0)
      have hg_aff : ∀ u : Euc 2, g u = g 0 + gL u := fun u => by
        ext i; fin_cases i <;> simp [g, gL]
      have hev_gψ : (fun x : Euc 2 => scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x)) =ᶠ[𝓝 x₀.1]
          (fun x => g 0 + gL (ψ x)) :=
        Filter.eventually_of_mem (hD_open.mem_nhds hx₀_D) fun x hx => by
          dsimp only; rw [← hg_aff, hψ_eq_g x hx]
      have hfd_gψ : fderiv ℝ (fun x : Euc 2 => scaledInv (discCoreMap4D (Qv.Q.S.whitney k) x)) x₀.1 =
          gL.comp (fderiv ℝ ψ x₀.1) := by
        rw [hev_gψ.fderiv_eq]
        exact ((gL.hasFDerivAt.comp x₀.1 (hψ_sm.differentiableAt (by simp)).hasFDerivAt).const_add (g 0)).fderiv
      intro a b hab
      apply hF_inj; rw [hfd_gψ]; simp [hab]
    have hψ_bij : Function.Bijective (fderiv ℝ ψ x₀.1) :=
      ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hψ_inj⟩
    let L_eq : Euc 2 ≃L[ℝ] Euc 2 :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ x₀.1)
        (LinearMap.ker_eq_bot.mpr hψ_bij.1) (LinearMap.range_eq_top.mpr hψ_bij.2)
    have hstrict : HasStrictFDerivAt ψ (L_eq : Euc 2 →L[ℝ] Euc 2) x₀.1 :=
      (hψ_sm.hasStrictFDerivAt_fderiv (by simp)).congr_fderiv rfl
    have hnhds : ψ '' D_nbhd ∈ 𝓝 u₀ := by
      rw [← hψ_x0, ← hstrict.map_nhds_eq_of_equiv]
      exact Filter.image_mem_map (hD_open.mem_nhds hx₀_D)
    obtain ⟨ε, hε0, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨ε, hε0, fun u hu => ?_⟩
    obtain ⟨x, hxD, hψx⟩ := hε_sub hu
    obtain ⟨u', hu'U, hu'Eq⟩ := hD_in_g x hxD
    have hgu'4 : g u' ∈ Metric.ball (0 : Euc4) 4 :=
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (hg_ball2 u' (mem_ball_zero_iff.mp hu'U).le)
    have huu' : u' = u := by
      rw [← hψx]; dsimp only [ψ]; rw [hu'Eq, hinv_eq (g u') hgu'4]
      ext i; fin_cases i <;> simp [π, g]
    rw [← huu']
    exact ⟨hu'U, ⟨⟨x, Metric.ball_subset_closedBall hxD.1⟩, (discCoreMap4D_eq_core _ _).symm.trans hu'Eq⟩⟩
  have hU_sub_S : U ⊆ S := by
    have hU_conn : IsPreconnected U := (convex_ball (0 : Euc 2) cliffR0).isPreconnected
    have hcov : U ⊆ S ∪ (U \ S) := fun u hu => by
      by_cases h : u ∈ S; exact Or.inl h; exact Or.inr ⟨hu, h⟩
    have hS_ne : (U ∩ S).Nonempty := ⟨0, Metric.mem_ball_self cliffR0_pos, h0_S⟩
    have hUS_open : IsOpen (U \ S) := by
      have : U \ S = U ∩ (S ∪ Uᶜ)ᶜ := by ext u; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union]; tauto
      rw [this]; exact Metric.isOpen_ball.inter hS_closed.isOpen_compl
    have h_empty : U ∩ (U \ S) = ∅ := by
      by_contra hne
      obtain ⟨u, _, huS, huNS⟩ := hU_conn S (U \ S) hS_open hUS_open hcov hS_ne
        (Set.nonempty_iff_ne_empty.mpr hne)
      exact huNS.2 huS
    intro u hu
    by_contra hns
    have : u ∈ U ∩ (U \ S) := ⟨hu, hu, hns⟩
    rw [h_empty] at this; exact this
  let u_z : Euc 2 := WithLp.toLp 2 ![z 0 - 1, z 2 - 1]
  have hguz : g u_z = z := by
    ext i; fin_cases i
    · simp [g, u_z]
    · simp [g, hz_W.2.1]
    · simp [g, u_z]
    · simp [g, hz_W.2.2.2]
  have huz_cb : u_z ∈ Metric.closedBall (0 : Euc 2) cliffR0 := by
    rw [mem_closedBall_zero_iff]
    have hn1 : ‖euc4FstCLM z‖ = z 0 := by
      have h : ‖euc4FstCLM z‖ ^ 2 = z 0 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4FstCLM, euc4ToEuc2Prod, hz_W.2.1, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4FstCLM z), hz_W.1]
    have hn2 : ‖euc4SndCLM z‖ = z 2 := by
      have h : ‖euc4SndCLM z‖ ^ 2 = z 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod, hz_W.2.2.2, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc4SndCLM z), hz_W.2.2.1]
    have hsq : ‖u_z‖ ^ 2 = cliffRhoSq z := by
      unfold cliffRhoSq; rw [hn1, hn2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [u_z, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg u_z, cliffR0_pos]
  have hcl_sub : closure U ⊆ {u : Euc 2 | u ∈ Metric.closedBall (0 : Euc 2) cliffR0 ∧
      C.scaledEmbed (g u) ∈ Set.range (Qv.Q.S.whitney k).core} :=
    closure_minimal (fun u hu => ⟨Metric.ball_subset_closedBall hu, (hU_sub_S hu).2⟩)
      (hCg_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hW_cpt.isClosed)
  have huz_cl : u_z ∈ closure U := by rwa [closure_ball (0 : Euc 2) cliffR0_pos.ne']
  rw [← hguz]; exact (hcl_sub huz_cl).2

end ManifoldCliffordPushOut

end SwarmV5Geom

end Poincare4DModern.Core
