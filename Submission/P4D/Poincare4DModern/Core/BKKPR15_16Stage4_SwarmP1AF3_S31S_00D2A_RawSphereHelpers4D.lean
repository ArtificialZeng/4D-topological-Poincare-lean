import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00D1_ObstaclePack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00B2_ConstInnerThin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00D2A: Raw Sphere Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2A_RawSphereHelpers4D`)

Modular geometric helpers feeding `S31S_00D2B_LocalizedRawSphere4D`:
1. `s31s_sphere_cases`: partitions `SphereS2` into open neck `{|q 2| < 1/2}` vs
   `swarmContractionCapParam s u`;
2. `s31s_dm_dp_and_outer_clear`: localizes all double points of `D_m.sphere.core` strictly inside
   `O_in := ⋃ s, swarmContractionCapParam s '' {‖u‖ < 1/2 - r₀}`, proves finiteness of double points,
   and certifies `Disjoint (D_m.sphere.core '' O_inᶜ) (Obs.Z_MB_for ∪ Set.range (sep.M_B1 k).disc.core)`;
3. `s31s_neck_whitney_hit_pole`: proves that if `Ψ_δ (D_m.sphere.core q)` lands in
   `Set.range (Qv.Q.S.whitney k).core` with `q ∈ U_pole`, then `q = swarmContractionHitPole`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section S31SRawSphereHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Partition every point of `SphereS2` into open equatorial neck `{|q 2| < 1/2}` or one of the
two closed contraction caps `swarmContractionCapParam s u`. -/
lemma s31s_sphere_cases (q : SphereS2) :
    |q.1 2| < 1 / 2 ∨ ∃ (s : Bool) (u : ClosedD2), q = swarmContractionCapParam s u := by
  by_cases h : |q.1 2| < 1 / 2
  · exact Or.inl h
  · right
    have hge : 1 / 2 ≤ |q.1 2| := not_lt.mp h
    by_cases hle : |q.1 2| ≤ 1 / 2
    · have habs : |q.1 2| = 1 / 2 := le_antisymm hle hge
      have hxy_sq : q.1 0 ^ 2 + q.1 1 ^ 2 = 3 / 4 := by
        have h1 : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 = 1 := by
          have hn := mem_sphere_zero_iff_norm.mp q.2
          have hsq : ‖q.1‖ ^ 2 = 1 := by rw [hn, one_pow]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq
        have h2 : q.1 2 ^ 2 = 1 / 4 := by rw [← sq_abs, habs]; norm_num
        linarith only [h1, h2]
      have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      let u0 : Euc 2 := WithLp.toLp 2 ![-(2 / Real.sqrt 3) * q.1 0, -(2 / Real.sqrt 3) * q.1 1]
      have hu0_sq : ‖u0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u0, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hdiv : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, h3sq]; norm_num
        calc (-(2 / Real.sqrt 3) * q.1 0) ^ 2 + (-(2 / Real.sqrt 3) * q.1 1) ^ 2
            = (2 / Real.sqrt 3) ^ 2 * (q.1 0 ^ 2 + q.1 1 ^ 2) := by ring
          _ = (4 / 3) * (3 / 4) := by rw [hdiv, hxy_sq]
          _ = 1 := by norm_num
      have hu0_n : ‖u0‖ = 1 := by nlinarith only [hu0_sq, norm_nonneg u0]
      let uD : ClosedD2 := ⟨u0, mem_closedBall_zero_iff.mpr hu0_n.le⟩
      have hsqrt : Real.sqrt (1 - (3 / 4 : ℝ) * ‖(uD : Euc 2)‖ ^ 2) = 1 / 2 := by
        change Real.sqrt (1 - (3 / 4 : ℝ) * ‖u0‖ ^ 2) = 1 / 2
        rw [hu0_sq]
        rw [show (1 : ℝ) - 3 / 4 * 1 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      refine ⟨decide (0 ≤ q.1 2), uD, Subtype.ext (by
        ext i; fin_cases i
        · change q.1 0 = -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * q.1 0); field_simp [h3pos.ne']
        · change q.1 1 = -(Real.sqrt 3 / 2) * (-(2 / Real.sqrt 3) * q.1 1); field_simp [h3pos.ne']
        · change q.1 2 = if decide (0 ≤ q.1 2) then Real.sqrt (1 - (3 / 4 : ℝ) * ‖(uD : Euc 2)‖ ^ 2)
            else -Real.sqrt (1 - (3 / 4 : ℝ) * ‖(uD : Euc 2)‖ ^ 2)
          rw [hsqrt]
          by_cases hpos : 0 ≤ q.1 2
          · simp only [decide_eq_true_eq.mpr hpos, ↓reduceIte]; rwa [abs_of_nonneg hpos] at habs
          · simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]; push Not at hpos; rw [abs_of_neg hpos] at habs; linarith)⟩
    · have hcov : q ∈ swarmContractionNeck ∪ Set.range (swarmContractionCapParam true) ∪
          Set.range (swarmContractionCapParam false) := by
        rw [swarmContraction_param_cover]; trivial
      rcases hcov with (hneck | ⟨u, hu⟩) | ⟨u, hu⟩
      · exact (hle hneck).elim
      · exact ⟨true, u, hu.symm⟩
      · exact ⟨false, u, hu.symm⟩

/-- Openness of the two inner contraction caps `O_in(r₀)` on `SphereS2`. -/
lemma s31s_isOpen_innerCaps {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀_lt : r₀ < 1 / 4) :
    IsOpen (⋃ s : Bool, (swarmContractionCapParam s) '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 - r₀}) := by
  have hEq : (⋃ s : Bool, (swarmContractionCapParam s) '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 - r₀}) =
      {q : SphereS2 | Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2) < |q.1 2|} := by
    ext q; constructor
    · intro hmem
      rcases Set.mem_iUnion.mp hmem with ⟨s, u, hu, rfl⟩
      change Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2) < |(swarmContractionCapParam s u).1 2|
      have hval : |(swarmContractionCapParam s u).1 2| = Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) := by
        cases s <;> simp [swarmContractionCapParam, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hval]
      refine Real.sqrt_lt_sqrt (by nlinarith) ?_
      have hu' : ‖(u : Euc 2)‖ < 1 / 2 - r₀ := hu
      have hsq : ‖(u : Euc 2)‖ ^ 2 < (1 / 2 - r₀) ^ 2 := by nlinarith [norm_nonneg (u : Euc 2)]
      linarith
    · intro hgt
      change Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2) < |q.1 2| at hgt
      have hgt12 : 1 / 2 < |q.1 2| := by
        have h1 : 1 / 2 < Real.sqrt (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
        linarith
      rcases s31s_sphere_cases q with hneck | ⟨s, u, rfl⟩
      · linarith
      · refine Set.mem_iUnion.mpr ⟨s, u, ?_, rfl⟩
        have hval : |(swarmContractionCapParam s u).1 2| = Real.sqrt (1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2) := by
          cases s <;> simp [swarmContractionCapParam, abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [hval] at hgt
        have hsq : 1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2 < 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by
          have ha : 0 ≤ 1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2 := by nlinarith
          have hb : 0 ≤ 1 - (3 / 4 : ℝ) * ‖(u : Euc 2)‖ ^ 2 := by
            have hu1 : ‖(u : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
            nlinarith [norm_nonneg (u : Euc 2)]
          nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (1 - (3 / 4 : ℝ) * (1 / 2 - r₀) ^ 2)]
        change ‖(u : Euc 2)‖ < 1 / 2 - r₀
        nlinarith [norm_nonneg (u : Euc 2)]
  rw [hEq]
  exact isOpen_lt continuous_const (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs)

set_option maxHeartbeats 1200000 in
/-- Double-point localization, finiteness, and outer `Z_MB_all` clearance for the exact-neck
contraction sphere `D_m` built from constant-inner thinned `M_B'`. -/
theorem s31s_dm_dp_and_outer_clear
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {Z_body : Set M} (k : Qv.Q.S.κ)
    (Th : S31SSheetPairingThresh η_sixth Qv hLift S1 sep k)
    (Obs : S31SObstaclePack Qv hLift S1 sep Z_body k)
    {M_B' : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    {r_inj r₀ ρ_th : ℝ} (hρ0 : 0 < ρ_th) (hρ1 : ρ_th ≤ 1)
    (hr₀0 : 0 < r₀) (hr₀_lt : r₀ < 1 / 4) (hr₀_le_inj : r₀ ≤ r_inj)
    (hρ_lt : ρ_th / 2 < Th.ε_sheet)
    (hThin_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B'.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMBk_inj_outer : Set.InjOn (sep.M_B1 k).disc.framing {p : StandardHandle | 1 / 2 - r_inj ≤ ‖(p.1 : Euc 2)‖})
    (hThin_const : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
      M_B'.disc.framing (u, swarmContractionOffset s) =
        (sep.M_B1 k).disc.framing (u, s31sConstOffset ρ_th hρ0 hρ1 s))
    (hThin_snd : ∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
      M_B'.disc.framing (u, swarmContractionOffset s) ∈ (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
      ‖euc4SndCLM (v0ChartUnscale (Qv.Q.cornerChart k).chart (M_B'.disc.framing (u, swarmContractionOffset s)))‖ < 63 / 128)
    (hThin_ns_in : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
      M_B'.disc.framing (u, swarmContractionOffset s) ∉ Obs.Z_ns)
    (hThin_mid_MB : Disjoint (M_B'.disc.framing ''
      ({u : ClosedD2 | 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ 1 / 2} ×ˢ
        {swarmContractionOffset true, swarmContractionOffset false}))
      (Obs.Z_MB_for ∪ Set.range (sep.M_B1 k).disc.core))
    (hThin_in_ne_mid : ∀ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2), ‖(u₁ : Euc 2)‖ < 1 / 2 - r₀ →
      1 / 2 - r₀ ≤ ‖(u₂ : Euc 2)‖ → ‖(u₂ : Euc 2)‖ ≤ 1 / 2 →
      M_B'.disc.framing (u₁, swarmContractionOffset s₁) ≠ M_B'.disc.framing (u₂, swarmContractionOffset s₂))
    (hThin_mid_inj : ∀ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2),
      1 / 2 - r₀ ≤ ‖(u₁ : Euc 2)‖ → ‖(u₁ : Euc 2)‖ ≤ 1 / 2 →
      1 / 2 - r₀ ≤ ‖(u₂ : Euc 2)‖ → ‖(u₂ : Euc 2)‖ ≤ 1 / 2 →
      M_B'.disc.framing (u₁, swarmContractionOffset s₁) =
        M_B'.disc.framing (u₂, swarmContractionOffset s₂) → u₁ = u₂ ∧ s₁ = s₂)
    {S_dm : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (hDm_neck : ∀ q ∈ swarmContractionNeck,
      S_dm.core q = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
    (hDm_cap : ∀ (s : Bool) (u : ClosedD2),
      S_dm.core (swarmContractionCapParam s u) = M_B'.disc.framing (u, swarmContractionOffset s)) :
    let O_in : Set SphereS2 :=
      ⋃ s : Bool, (swarmContractionCapParam s) '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 - r₀}
    (∀ p₁ p₂ : SphereS2, p₁ ≠ p₂ → S_dm.core p₁ = S_dm.core p₂ →
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₁ = swarmContractionCapParam s u) ∧
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₂ = swarmContractionCapParam s u)) ∧
    {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_dm.core p.1 = S_dm.core p.2}.Finite ∧
    Disjoint (S_dm.core '' O_inᶜ) (Obs.Z_MB_for ∪ Set.range (sep.M_B1 k).disc.core) := by
  intro O_in
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hNeck_vs_Cap : ∀ (qn : SphereS2) (s : Bool) (u : ClosedD2),
      |qn.1 2| < 1 / 2 → S_dm.core qn ≠ M_B'.disc.framing (u, swarmContractionOffset s) := by
    intro qn s u hqn hHit
    rw [hDm_neck qn hqn.le] at hHit
    by_cases hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · rw [hThin_collar (u, swarmContractionOffset s) hu_half] at hHit
      have hz4_1 : swarmBlendNeckShifted (1 / 16) (qn.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (v0ModelExactNeck_fst_snd hqn.le).2.2.2.2.2)
      have hz4_2 : swarmModelMeridianB.framing (u, swarmContractionOffset s) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
      have hzeq := C.scaledEmbed_injOn hR4.le hz4_1 hz4_2 hHit
      have hs1 := s31s_modelExactNeck_open_snd_gt hqn
      have hs2 := v0ModelMeridianB_w1Zero_snd_norm (u, swarmContractionOffset s)
        (by cases s <;> simp [swarmContractionOffset])
      rw [hzeq, hs2] at hs1; linarith [mem_closedBall_zero_iff.mp u.2]
    · push Not at hu_half
      by_cases hu_mid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
      · obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz0_snd⟩ := hThin_snd s u hu_mid hu_half
        have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
        rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz0_snd
        rw [← hz0_eq] at hHit
        have hz4_1 : swarmBlendNeckShifted (1 / 16) (qn.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelExactNeck_fst_snd hqn.le).2.2.2.2.2)
        have hzeq := C.scaledEmbed_injOn hR4.le hz4_1 hz0_4 hHit
        have hs1 := s31s_modelExactNeck_open_snd_gt hqn
        rw [hzeq] at hs1; linarith
      · push Not at hu_mid
        exact hThin_ns_in s u hu_mid.le (Obs.hZns_eq ▸ Or.inl (Or.inl (hHit ▸ Or.inl ⟨qn, hqn.le, rfl⟩)))
  have hCap_outer_ne_inner : ∀ (s₁ s₂ : Bool) (u₁ u₂ : ClosedD2),
      (1 / 2 : ℝ) ≤ ‖(u₁ : Euc 2)‖ → ‖(u₂ : Euc 2)‖ < 1 / 2 →
      M_B'.disc.framing (u₁, swarmContractionOffset s₁) ≠ M_B'.disc.framing (u₂, swarmContractionOffset s₂) := by
    intro s₁ s₂ u₁ u₂ hu1 hu2 hEq
    rw [hThin_collar (u₁, swarmContractionOffset s₁) hu1] at hEq
    by_cases hu2_mid : 1 / 2 - r₀ ≤ ‖(u₂ : Euc 2)‖
    · obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz0_snd⟩ := hThin_snd s₂ u₂ hu2_mid hu2
      have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
      rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz0_snd
      rw [← hz0_eq] at hEq
      have hz4_1 : swarmModelMeridianB.framing (u₁, swarmContractionOffset s₁) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨(u₁, swarmContractionOffset s₁), rfl⟩))
      have hzeq := C.scaledEmbed_injOn hR4.le hz4_1 hz0_4 hEq
      have hs1 := v0ModelMeridianB_w1Zero_snd_norm (u₁, swarmContractionOffset s₁)
        (by cases s₁ <;> simp [swarmContractionOffset])
      rw [hzeq] at hs1; linarith
    · push Not at hu2_mid
      refine hThin_ns_in s₂ u₂ hu2_mid.le (Obs.hOuterSlab_sub_Zns ?_)
      rw [← hEq]
      exact ⟨swarmModelMeridianB.framing (u₁, swarmContractionOffset s₁),
        ⟨(u₁, swarmContractionOffset s₁), ⟨hu1, by cases s₁ <;> simp [swarmContractionOffset]⟩, rfl⟩, rfl⟩
  have hOneSide : ∀ q₁ q₂ : SphereS2, q₁ ≠ q₂ → S_dm.core q₁ = S_dm.core q₂ →
      ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q₁ = swarmContractionCapParam s u := by
    intro q₁ q₂ hne hEq
    rcases s31s_sphere_cases q₁ with hq1_neck | ⟨s₁, u₁, rfl⟩
    · exfalso
      rcases s31s_sphere_cases q₂ with hq2_neck | ⟨s₂, u₂, rfl⟩
      · rw [hDm_neck q₁ hq1_neck.le, hDm_neck q₂ hq2_neck.le] at hEq
        have hz4 (q : SphereS2) (hq : |q.1 2| ≤ 1 / 2) :
            swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelExactNeck_fst_snd hq).2.2.2.2.2)
        exact hne (s31s_swarmBlendNeckShifted_injOn_neck hq1_neck.le hq2_neck.le
          (C.scaledEmbed_injOn hR4.le (hz4 q₁ hq1_neck.le) (hz4 q₂ hq2_neck.le) hEq))
      · rw [hDm_cap s₂ u₂] at hEq; exact hNeck_vs_Cap q₁ s₂ u₂ hq1_neck hEq
    · by_cases hu1_in : ‖(u₁ : Euc 2)‖ < 1 / 2 - r₀
      · exact ⟨s₁, u₁, hu1_in, rfl⟩
      · exfalso; push Not at hu1_in
        rcases s31s_sphere_cases q₂ with hq2_neck | ⟨s₂, u₂, rfl⟩
        · rw [hDm_cap s₁ u₁] at hEq; exact hNeck_vs_Cap q₂ s₁ u₁ hq2_neck hEq.symm
        · rw [hDm_cap s₁ u₁, hDm_cap s₂ u₂] at hEq
          by_cases hu1_half : (1 / 2 : ℝ) ≤ ‖(u₁ : Euc 2)‖
          · by_cases hu2_half : (1 / 2 : ℝ) ≤ ‖(u₂ : Euc 2)‖
            · let p₁ : StandardHandle := (u₁, swarmContractionOffset s₁)
              let p₂ : StandardHandle := (u₂, swarmContractionOffset s₂)
              have hEq' : (sep.M_B1 k).disc.framing p₁ = (sep.M_B1 k).disc.framing p₂ := by
                rw [sep.validMB1.hCollar k p₁ hu1_half, sep.validMB1.hCollar k p₂ hu2_half,
                  ← hThin_collar p₁ hu1_half, ← hThin_collar p₂ hu2_half]
                exact hEq
              have hpeq := hMBk_inj_outer (show 1 / 2 - r_inj ≤ ‖(p₁.1 : Euc 2)‖ by change 1 / 2 - r_inj ≤ ‖(u₁ : Euc 2)‖; linarith)
                (show 1 / 2 - r_inj ≤ ‖(p₂.1 : Euc 2)‖ by change 1 / 2 - r_inj ≤ ‖(u₂ : Euc 2)‖; linarith) hEq'
              have huEq : u₁ = u₂ := congrArg Prod.fst hpeq
              have hoEq : swarmContractionOffset s₁ = swarmContractionOffset s₂ := congrArg Prod.snd hpeq
              have hsEq : s₁ = s₂ := by
                have h0 := congrArg (fun v : ClosedD2 => (v : Euc 2) 0) hoEq
                cases s₁ <;> cases s₂ <;> simp [swarmContractionOffset] at h0 ⊢ <;> linarith
              subst hsEq; subst huEq; exact hne rfl
            · exact hCap_outer_ne_inner s₁ s₂ u₁ u₂ hu1_half (not_le.mp hu2_half) hEq
          · push Not at hu1_half
            by_cases hu2_half : (1 / 2 : ℝ) ≤ ‖(u₂ : Euc 2)‖
            · exact hCap_outer_ne_inner s₂ s₁ u₂ u₁ hu2_half hu1_half hEq.symm
            · push Not at hu2_half
              by_cases hu2_in : ‖(u₂ : Euc 2)‖ < 1 / 2 - r₀
              · exact hThin_in_ne_mid s₂ s₁ u₂ u₁ hu2_in hu1_in hu1_half.le hEq.symm
              · obtain ⟨huEq, hsEq⟩ := hThin_mid_inj s₁ s₂ u₁ u₂ hu1_in hu1_half.le (not_lt.mp hu2_in) hu2_half.le hEq
                subst hsEq; subst huEq; exact hne rfl
  have hDP_sheets : ∀ p₁ p₂ : SphereS2, p₁ ≠ p₂ → S_dm.core p₁ = S_dm.core p₂ →
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₁ = swarmContractionCapParam s u) ∧
      (∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ p₂ = swarmContractionCapParam s u) :=
    fun p₁ p₂ hne hEq => ⟨hOneSide p₁ p₂ hne hEq, hOneSide p₂ p₁ hne.symm hEq.symm⟩
  have hFinDP : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_dm.core p.1 = S_dm.core p.2}.Finite := by
    let o_s (s : Bool) : ClosedD2 := s31sConstOffset ρ_th hρ0 hρ1 s
    have ho_lt (s : Bool) : ‖(o_s s : Euc 2)‖ < Th.ε_sheet := by
      rw [s31sConstOffset_norm]; exact hρ_lt
    let mapP (s₁ s₂ : Bool) (uv : ClosedD2 × ClosedD2) : SphereS2 × SphereS2 :=
      (swarmContractionCapParam s₁ uv.1, swarmContractionCapParam s₂ uv.2)
    refine (Set.finite_iUnion fun s₁ : Bool => Set.finite_iUnion fun s₂ : Bool =>
      (Th.hSlice_fin_self (o_s s₁) (o_s s₂) (ho_lt s₁) (ho_lt s₂)).image (mapP s₁ s₂)).subset ?_
    rintro ⟨p₁, p₂⟩ ⟨hne, hEq⟩
    obtain ⟨⟨s₁, u₁, hu1, rfl⟩, ⟨s₂, u₂, hu2, rfl⟩⟩ := hDP_sheets p₁ p₂ hne hEq
    refine Set.mem_iUnion.mpr ⟨s₁, Set.mem_iUnion.mpr ⟨s₂, ⟨(u₁, u₂), ⟨?_, ?_⟩, rfl⟩⟩⟩
    · by_cases hs : s₁ = s₂
      · subst hs; left; intro huEq; dsimp only at huEq; subst huEq; exact hne rfl
      · right; intro hoEq
        have h0 := congrArg (fun v : Euc 2 => v 0) hoEq
        cases s₁ <;> cases s₂ <;> simp [o_s, s31sConstOffset] at hs h0 <;> linarith
    · change (sep.M_B1 k).disc.framing (u₁, o_s s₁) = (sep.M_B1 k).disc.framing (u₂, o_s s₂)
      rw [← hThin_const s₁ u₁ hu1.le, ← hThin_const s₂ u₂ hu2.le, ← hDm_cap s₁ u₁, ← hDm_cap s₂ u₂]
      exact hEq
  have hOut_disj : Disjoint (S_dm.core '' O_inᶜ) (Obs.Z_MB_for ∪ Set.range (sep.M_B1 k).disc.core) := by
    have hNS_sub_img (m : Qv.Q.S.κ) :
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ (Qv.Q.cornerChart m).chart.imgBall := by
      rintro _ (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelExactNeck_fst_snd hq).2.2.2.2.2), rfl⟩
      · exact (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (v0ModelNeckAndSlab_subset_ball2 (Or.inr hz))), rfl⟩
    rw [Set.disjoint_left]; rintro _ ⟨q, hqOut, rfl⟩ (hFor | ⟨v, hvEq⟩)
    · rcases s31s_sphere_cases q with hneck | ⟨s, u, rfl⟩
      · rw [hDm_neck q hneck.le] at hFor
        exact Set.disjoint_left.mp Obs.hNS_disj_ZMBfor (Or.inl ⟨q, hneck.le, rfl⟩) hFor
      · have hu_ge : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ := by
          by_contra hlt; push Not at hlt; exact hqOut (Set.mem_iUnion.mpr ⟨s, u, hlt, rfl⟩)
        rw [hDm_cap s u] at hFor
        by_cases hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
        · let pu : StandardHandle := (u, swarmContractionOffset s)
          have hFor' : (sep.M_B1 k).disc.framing pu ∈ Obs.Z_MB_for := by
            rw [sep.validMB1.hCollar k pu hu_half, ← hThin_collar pu hu_half]; exact hFor
          exact Set.disjoint_left.mp Obs.hOuterSlab_disj_ZMBfor
            ⟨pu, ⟨hu_half, by cases s <;> simp [pu, swarmContractionOffset]⟩, rfl⟩ hFor'
        · exact Set.disjoint_left.mp hThin_mid_MB
            ⟨(u, swarmContractionOffset s), ⟨⟨hu_ge, (not_le.mp hu_half).le⟩, by cases s <;> simp⟩, rfl⟩ (Or.inl hFor)
    · rcases s31s_sphere_cases q with hneck | ⟨s, u, rfl⟩
      · rw [hDm_neck q hneck.le] at hvEq
        by_cases hv_half : ‖(v : Euc 2)‖ < 1 / 2
        · exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k k) ⟨v, hv_half, hvEq⟩ (Or.inl ⟨q, hneck.le, rfl⟩)
        · let pv : StandardHandle := (v, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hv_col : (sep.M_B1 k).disc.core v = C.scaledEmbed (swarmModelMeridianB.framing pv) :=
            sep.validMB1.hCollar k pv (not_lt.mp hv_half)
          rw [hv_col] at hvEq
          have hz4_1 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (v0ModelExactNeck_fst_snd hneck.le).2.2.2.2.2)
          have hz4_2 : swarmModelMeridianB.framing pv ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (swarmModelMeridianB_framing_subset_ball2 ⟨pv, rfl⟩))
          have hzeq := C.scaledEmbed_injOn hR4.le hz4_2 hz4_1 hvEq
          have hs1 := s31s_modelExactNeck_open_snd_gt hneck
          have hs2 := v0ModelMeridianB_w1Zero_snd_norm pv rfl
          rw [← hzeq, hs2] at hs1; linarith [mem_closedBall_zero_iff.mp v.2]
      · have hu_ge : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ := by
          by_contra hlt; push Not at hlt; exact hqOut (Set.mem_iUnion.mpr ⟨s, u, hlt, rfl⟩)
        rw [hDm_cap s u] at hvEq
        by_cases hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
        · let pu : StandardHandle := (u, swarmContractionOffset s)
          by_cases hv_half : ‖(v : Euc 2)‖ < 1 / 2
          · rw [hThin_collar pu hu_half] at hvEq
            exact Set.disjoint_left.mp (sep.validMB1.hInner_clear_neckSlab k k) ⟨v, hv_half, hvEq⟩
              (Or.inr ⟨swarmModelMeridianB.framing pu, ⟨pu, ⟨hu_half, by cases s <;> simp [pu, swarmContractionOffset]⟩, rfl⟩, rfl⟩)
          · let pv : StandardHandle := (v, ⟨0, mem_closedBall_self zero_le_one⟩)
            have hEq' : (sep.M_B1 k).disc.framing pv = (sep.M_B1 k).disc.framing pu := by
              change (sep.M_B1 k).disc.core v = (sep.M_B1 k).disc.framing pu
              rw [sep.validMB1.hCollar k pu hu_half, ← hThin_collar pu hu_half]; exact hvEq
            have hpeq := hMBk_inj_outer (show 1 / 2 - r_inj ≤ ‖(pv.1 : Euc 2)‖ by change 1 / 2 - r_inj ≤ ‖(v : Euc 2)‖; linarith [not_lt.mp hv_half])
              (show 1 / 2 - r_inj ≤ ‖(pu.1 : Euc 2)‖ by change 1 / 2 - r_inj ≤ ‖(u : Euc 2)‖; linarith) hEq'
            have h0 := congrArg (fun p : StandardHandle => (p.2 : Euc 2) 0) hpeq
            cases s <;> simp [pv, pu, swarmContractionOffset] at h0
        · exact Set.disjoint_left.mp hThin_mid_MB
            ⟨(u, swarmContractionOffset s), ⟨⟨hu_ge, (not_le.mp hu_half).le⟩, by cases s <;> simp⟩, rfl⟩ (Or.inr ⟨v, hvEq⟩)
  exact ⟨hDP_sheets, hFinDP, hOut_disj⟩

/-- Any neck point `q ∈ U_pole` whose `v0Scale1 δ`-pushed core hits `(Qv.Q.S.whitney k).core` must
equal `swarmContractionHitPole`. -/
lemma s31s_neck_whitney_hit_pole
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδc : δ ≤ cliffR0 / 8)
    {q : SphereS2} (hq_lt : |q.1 2| < 1 / 2)
    (hq_rho : cliffRhoSq (swarmBlendNeckShifted (1 / 16) (q.1, 0)) < (cliffR0 / 2) ^ 2)
    (hHit : (Qv.Q.cornerChart k).chart.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0))) ∈
      Set.range (Qv.Q.S.whitney k).core) :
    q = swarmContractionHitPole := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  let w0 : Euc4 := swarmBlendNeckShifted (1 / 16) (q.1, 0)
  have hw0_b2 : w0 ∈ Metric.ball (0 : Euc4) 2 := (v0ModelExactNeck_fst_snd hq_lt.le).2.2.2.2.2
  have hrho_sc : cliffRhoSq (v0Scale1 δ w0) ≤ cliffR0 ^ 2 := by
    have hw0_n1_le : ‖euc4FstCLM w0‖ ≤ 1 := by rw [(v0ModelExactNeck_fst_snd hq_lt.le).2.1]; exact (swarmR1_bounds _).2
    have hf_n : ‖euc4FstCLM (v0Scale1 δ w0)‖ = (1 - δ) * ‖euc4FstCLM w0‖ := by
      rw [v0Scale1_fst_of_le2 δ (mem_ball_zero_iff.mp hw0_b2).le, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h1_diff : |1 - ‖euc4FstCLM w0‖| ≤ cliffR0 / 2 := by
      have hsq : (1 - ‖euc4FstCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
        unfold cliffRhoSq at hq_rho; nlinarith [sq_nonneg (1 - ‖euc4SndCLM w0‖)]
      rw [← sq_abs] at hsq; nlinarith [abs_nonneg (1 - ‖euc4FstCLM w0‖), cliffR0_pos]
    have h2_diff : (1 - ‖euc4SndCLM w0‖) ^ 2 ≤ (cliffR0 / 2) ^ 2 := by
      unfold cliffRhoSq at hq_rho; nlinarith [sq_nonneg (1 - ‖euc4FstCLM w0‖)]
    have h1_sc : |1 - ‖euc4FstCLM (v0Scale1 δ w0)‖| ≤ 3 * cliffR0 / 4 := by
      rw [hf_n, show 1 - (1 - δ) * ‖euc4FstCLM w0‖ = (1 - ‖euc4FstCLM w0‖) + δ * ‖euc4FstCLM w0‖ by ring]
      have hle_d : δ * ‖euc4FstCLM w0‖ ≤ cliffR0 / 4 := by nlinarith [norm_nonneg (euc4FstCLM w0)]
      rw [abs_le] at h1_diff ⊢; constructor <;> linarith [mul_nonneg hδ0.le (norm_nonneg (euc4FstCLM w0))]
    unfold cliffRhoSq; rw [v0Scale1_snd]
    have h1sq : (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖) ^ 2 ≤ (3 * cliffR0 / 4) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (1 - ‖euc4FstCLM (v0Scale1 δ w0)‖), cliffR0_pos]
    nlinarith [cliffR0_pos]
  have hmem_car : C.scaledEmbed (v0Scale1 δ w0) ∈ Qv.swarmClosedTorusCarrier k := by
    rcases cliffRhoSq_le_mem_stage_union_puncture hrho_sc with hD | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hD, rfl⟩
    · right; refine ⟨p, ?_⟩; rw [hLift.puncture_framing_eq k p, hp]
  obtain ⟨w', ⟨hw'Q, hw'4⟩, hw'Eq⟩ := Qv.body_own_whitney_model k ⟨hHit, hmem_car⟩
  have hsc_w' : v0Scale1 δ w0 = w' := C.scaledEmbed_injOn hR4.le
    (by rw [mem_closedBall_zero_iff]; exact ((v0Scale1_norm_le hδ0.le hδ1.le _).trans (mem_ball_zero_iff.mp hw0_b2).le).trans (by norm_num))
    hw'4 hw'Eq.symm
  have hw0_Q : w0 ∈ DiffTop.ModelWhitneyQuarter :=
    (v0Scale1_mem_modelWhitneyQuarter_iff hδ0 hδ1 (mem_ball_zero_iff.mp hw0_b2).le).mp (hsc_w'.symm ▸ hw'Q)
  exact (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hq_lt.le).mp hw0_Q

end S31SRawSphereHelpers

#print axioms s31s_sphere_cases
#print axioms s31s_isOpen_innerCaps
#print axioms s31s_dm_dp_and_outer_clear
#print axioms s31s_neck_whitney_hit_pole

end Poincare4DModern.Core
