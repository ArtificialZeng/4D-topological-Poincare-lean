import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2A_RawSphereHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00D2B1: Pushed Sphere Core & Hit Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00D2B1_PushedSphereClear4D`)

Free-radii (`{η η_cap η_pre2 η_sep : ControlRadius}`, zero `isDefEq` blowup!) verification of:
1. `s31s_pushed_sphere_clear_Zns`: `Disjoint (Set.range S_fin.core) (exactNeckAndSlab Qv k ∪ v0AllCapBdy Qv)`;
2. `s31s_pushed_sphere_hits_only`: every hit of `S_fin.core` with any `(sep.M_B1 m).disc.core` lies
   strictly inside the two inner contraction caps `O_in(r₀)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

section S31SPushedSphereClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Free-radii proof that `Set.range S_fin.core` avoids `exactNeckAndSlab Qv k ∪ v0AllCapBdy Qv`. -/
theorem s31s_pushed_sphere_clear_Zns
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {Z_body : Set M} (k : Qv.Q.S.κ)
    (Obs : S31SObstaclePack Qv hLift S1 sep Z_body k)
    {M_B' : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    {r₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {χ_NS : Euc4 → ℝ} (hχ_bd : ∀ z, 0 ≤ χ_NS z ∧ χ_NS z ≤ 1)
    {Ψ_δ Ψ_ang : SmoothDiffeo4D M} {φ_ang : SmoothEucDiffeo 4}
    (hΨδ_eq : ∀ x, Ψ_δ x = s31sLocalChartPush (Qv.Q.cornerChart k).chart χ_NS δ x)
    (hΨa_chart : ∀ z ∈ Metric.closedBall (0 : Euc4) 3,
      Ψ_ang ((Qv.Q.cornerChart k).chart.scaledEmbed z) = (Qv.Q.cornerChart k).chart.scaledEmbed (φ_ang.toEquiv z))
    (hφ_norms : ∀ z : Euc4, ‖euc4FstCLM (φ_ang.toEquiv z)‖ = ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM (φ_ang.toEquiv z)‖ = ‖euc4SndCLM z‖)
    (hφ_ns : ∀ z ∈ v0ModelNeckAndSlab, φ_ang.toEquiv (v0Scale1 δ z) ∉ v0ModelNeckAndSlab)
    (hφ_capBdy : ∀ z ∈ v0ModelNeckAndSlab, ∀ p : attachingRegion,
      φ_ang.toEquiv (v0Scale1 δ z) ≠ swarmModelMeridianB.framing p.1 ∧
      φ_ang.toEquiv (v0Scale1 δ z) ≠ swarmModelMeridianA.framing p.1)
    (hPush_NS_eq : ∀ z ∈ v0ModelNeckAndSlab,
      Ψ_ang (Ψ_δ ((Qv.Q.cornerChart k).chart.scaledEmbed z)) =
        (Qv.Q.cornerChart k).chart.scaledEmbed (φ_ang.toEquiv (v0Scale1 δ z)))
    (hFix_Ain : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
      Ψ_ang (Ψ_δ (M_B'.disc.framing (u, swarmContractionOffset s))) = M_B'.disc.framing (u, swarmContractionOffset s))
    (hThin_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B'.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hThin_snd : ∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
      M_B'.disc.framing (u, swarmContractionOffset s) ∈ (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
      ‖euc4SndCLM (v0ChartUnscale (Qv.Q.cornerChart k).chart (M_B'.disc.framing (u, swarmContractionOffset s)))‖ < 63 / 128)
    (hThin_ns_in : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
      M_B'.disc.framing (u, swarmContractionOffset s) ∉ Obs.Z_ns)
    {S_dm S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (hSfin_core : ∀ q : SphereS2, S_fin.core q = Ψ_ang (Ψ_δ (S_dm.core q)))
    (hDm_core_mem : ∀ x ∈ Set.range S_dm.core,
      (∃ u ∈ swarmContractionNeck, (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (u.1, 0)) = x) ∨
      (∃ (s : Bool) (u : ClosedD2), M_B'.disc.framing (u, swarmContractionOffset s) = x)) :
    Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪ v0AllCapBdy Qv) := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hNS_eq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k = C.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩); exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩; exact ⟨_, Or.inr hz, rfl⟩
    · rintro ⟨z, (⟨q, hq, rfl⟩ | hz), rfl⟩; exact Or.inl ⟨q, hq, rfl⟩; exact Or.inr ⟨z, hz, rfl⟩
  have hNS_model_clear : ∀ z ∈ v0ModelNeckAndSlab,
      Ψ_ang (Ψ_δ (C.scaledEmbed z)) ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪ v0AllCapBdy Qv := by
    intro z hz hmem; rw [hPush_NS_eq z hz] at hmem
    set w := φ_ang.toEquiv (v0Scale1 δ z)
    have hz2 : z ∈ Metric.ball (0 : Euc4) 2 := v0ModelNeckAndSlab_subset_ball2 hz
    have hz'_b2 : v0Scale1 δ z ∈ Metric.ball (0 : Euc4) 2 := by
      rw [mem_ball_zero_iff]; exact (v0Scale1_norm_le hδ0.le hδ1.le z).trans_lt (mem_ball_zero_iff.mp hz2)
    have hw_norm : ‖w‖ = ‖v0Scale1 δ z‖ := by
      have h1 := v0_euc4_norm_sq_split w; have h2 := v0_euc4_norm_sq_split (v0Scale1 δ z)
      rw [(hφ_norms _).1, (hφ_norms _).2] at h1; nlinarith [norm_nonneg w, norm_nonneg (v0Scale1 δ z)]
    have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (by rw [mem_ball_zero_iff, hw_norm]; exact mem_ball_zero_iff.mp hz'_b2))
    rcases hmem with hns | hcap
    · obtain ⟨w', hw', hw'Eq⟩ := hNS_eq ▸ hns
      have hw'4 : w' ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 hw'))
      exact hφ_ns z hz (by change w ∈ v0ModelNeckAndSlab; rwa [C.scaledEmbed_injOn hR4.le hw4 hw'4 hw'Eq.symm])
    · rcases Set.mem_iUnion.mp hcap with ⟨m, ⟨p, hp⟩ | ⟨p, hp⟩⟩
      · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map p =
            (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianA.framing p.1) := by
          rw [hLift.basisA_map_eq m p]; exact congrArg _ (swarmModelMeridianA.agrees_boundary p).symm
        have hp4 : swarmModelMeridianA.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianA_framing_subset_ball2 ⟨p.1, rfl⟩))
        by_cases hmk : m = k
        · subst m; exact (hφ_capBdy z hz p).2 (C.scaledEmbed_injOn hR4.le hw4 hp4 (hp.symm.trans hp_eq))
        · exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hmk)) (C.scaledEmbed_subset_imgBall hR4.le ⟨w, hw4, rfl⟩)
            (hp ▸ hp_eq ▸ (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩)
      · have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map p =
            (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
          rw [hLift.basisB_map_eq m p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
        have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
        by_cases hmk : m = k
        · subst m; exact (hφ_capBdy z hz p).1 (C.scaledEmbed_injOn hR4.le hw4 hp4 (hp.symm.trans hp_eq))
        · exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hmk)) (C.scaledEmbed_subset_imgBall hR4.le ⟨w, hw4, rfl⟩)
            (hp ▸ hp_eq ▸ (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hp4, rfl⟩)
  rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hmem; rw [hSfin_core q] at hmem
  rcases hDm_core_mem (S_dm.core q) ⟨q, rfl⟩ with ⟨u, hu, hEq⟩ | ⟨s, u, hEq⟩
  · rw [← hEq] at hmem; exact hNS_model_clear _ (Or.inl ⟨u, hu, rfl⟩) hmem
  · rw [← hEq] at hmem
    by_cases hge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · rw [hThin_collar (u, swarmContractionOffset s) hge] at hmem
      exact hNS_model_clear _ (Or.inr ⟨(u, swarmContractionOffset s), ⟨hge, by cases s <;> simp [swarmContractionOffset]⟩, rfl⟩) hmem
    · push Not at hge
      by_cases hmid : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖
      · obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz0_snd⟩ := hThin_snd s u hmid hge
        have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
        rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz0_snd
        have hsc_b2 : s31sLocalScale1 χ_NS δ z0 ∈ Metric.ball (0 : Euc4) 2 := by
          rw [mem_ball_zero_iff]; exact (s31sLocalScale1_norm_le hχ_bd hδ0.le hδ1.le z0).trans_lt (mem_ball_zero_iff.mp hz0_b2)
        have hsc_3 : s31sLocalScale1 χ_NS δ z0 ∈ Metric.closedBall (0 : Euc4) 3 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hsc_b2)
        rw [← hz0_eq, hΨδ_eq, s31sLocalChartPush_scaledEmbed C hR4 χ_NS δ hz0_4, hΨa_chart _ hsc_3] at hmem
        set w := φ_ang.toEquiv (s31sLocalScale1 χ_NS δ z0)
        have hw_norm : ‖w‖ = ‖s31sLocalScale1 χ_NS δ z0‖ := by
          have h1 := v0_euc4_norm_sq_split w; have h2 := v0_euc4_norm_sq_split (s31sLocalScale1 χ_NS δ z0)
          rw [(hφ_norms _).1, (hφ_norms _).2] at h1; nlinarith [norm_nonneg w, norm_nonneg (s31sLocalScale1 χ_NS δ z0)]
        have hw_b2 : w ∈ Metric.ball (0 : Euc4) 2 := by rw [mem_ball_zero_iff, hw_norm]; exact mem_ball_zero_iff.mp hsc_b2
        have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hw_b2)
        have hw_snd : ‖euc4SndCLM w‖ < 63 / 128 := by rw [(hφ_norms _).2, s31sLocalScale1_snd]; exact hz0_snd
        rcases hmem with hns | hcap
        · obtain ⟨w', hw', hw'Eq⟩ := hNS_eq ▸ hns
          have hw'4 : w' ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 hw'))
          have h63 := (v0ModelNeckAndSlab_norm_bounds hw').2
          rw [← C.scaledEmbed_injOn hR4.le hw4 hw'4 hw'Eq.symm] at h63; linarith
        · rcases Set.mem_iUnion.mp hcap with ⟨m, hm⟩
          have hrho_ne : cliffRhoSq w ≠ cliffR0 ^ 2 := by
            unfold cliffRhoSq cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            have h1 : (65 / 128 : ℝ) < 1 - ‖euc4SndCLM w‖ := by linarith
            nlinarith [sq_nonneg (1 - ‖euc4FstCLM w‖), norm_nonneg (euc4SndCLM w)]
          exact v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne Qv hLift hCorner_pw k hw_b2 hrho_ne m hm
      · push Not at hmid
        rw [hFix_Ain s u hmid.le] at hmem
        exact hThin_ns_in s u hmid.le (Obs.hZns_eq ▸ Or.inl hmem)

/-- Free-radii proof that every hit of `S_fin.core` with any `(sep.M_B1 m).disc.core` lies inside `O_in(r₀)`. -/
theorem s31s_pushed_sphere_hits_only
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    {Z_body : Set M} (k : Qv.Q.S.κ)
    (Obs : S31SObstaclePack Qv hLift S1 sep Z_body k)
    {M_B' : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    {r₀ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {χ_NS : Euc4 → ℝ} (hχ_bd : ∀ z, 0 ≤ χ_NS z ∧ χ_NS z ≤ 1)
    {Ψ_δ Ψ_ang : SmoothDiffeo4D M} {φ_ang : SmoothEucDiffeo 4}
    (hΨδ_eq : ∀ x, Ψ_δ x = s31sLocalChartPush (Qv.Q.cornerChart k).chart χ_NS δ x)
    (hΨa_chart : ∀ z ∈ Metric.closedBall (0 : Euc4) 3,
      Ψ_ang ((Qv.Q.cornerChart k).chart.scaledEmbed z) = (Qv.Q.cornerChart k).chart.scaledEmbed (φ_ang.toEquiv z))
    (hφ_norms : ∀ z : Euc4, ‖euc4FstCLM (φ_ang.toEquiv z)‖ = ‖euc4FstCLM z‖ ∧ ‖euc4SndCLM (φ_ang.toEquiv z)‖ = ‖euc4SndCLM z‖)
    (hPush_NS_eq : ∀ z ∈ v0ModelNeckAndSlab,
      Ψ_ang (Ψ_δ ((Qv.Q.cornerChart k).chart.scaledEmbed z)) =
        (Qv.Q.cornerChart k).chart.scaledEmbed (φ_ang.toEquiv (v0Scale1 δ z)))
    (hFix_MB_for : ∀ x ∈ Obs.Z_MB_for, Ψ_ang x = x)
    (hFix_KMBk : ∀ x ∈ Obs.K_MBk_half, Ψ_ang x = x)
    (hThin_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B'.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hThin_snd : ∀ (s : Bool) (u : ClosedD2), 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ → ‖(u : Euc 2)‖ < 1 / 2 →
      M_B'.disc.framing (u, swarmContractionOffset s) ∈ (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2 ∧
      ‖euc4SndCLM (v0ChartUnscale (Qv.Q.cornerChart k).chart (M_B'.disc.framing (u, swarmContractionOffset s)))‖ < 63 / 128)
    {S_dm S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (hDm_neck : ∀ q ∈ swarmContractionNeck,
      S_dm.core q = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
    (hDm_cap : ∀ (s : Bool) (u : ClosedD2),
      S_dm.core (swarmContractionCapParam s u) = M_B'.disc.framing (u, swarmContractionOffset s))
    (hSfin_core : ∀ q : SphereS2, S_fin.core q = Ψ_ang (Ψ_δ (S_dm.core q)))
    (hOut_clear : Disjoint
      (s31sLocalChartPush (Qv.Q.cornerChart k).chart χ_NS δ ''
        (S_dm.core '' (⋃ s : Bool, (swarmContractionCapParam s) '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 - r₀})ᶜ))
      (Obs.Z_MB_for ∪ Set.range (sep.M_B1 k).disc.core)) :
    ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2),
      S_fin.core q = (sep.M_B1 m).disc.core v →
        ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q = swarmContractionCapParam s u := by
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  intro m q v hEq
  by_contra hnot
  have hqOut : q ∈ (⋃ s : Bool, (swarmContractionCapParam s) '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2 - r₀})ᶜ := fun hO => by
    rcases Set.mem_iUnion.mp hO with ⟨s, u, hu, rfl⟩; exact hnot ⟨s, u, hu, rfl⟩
  have hSmid_not_MBall : Ψ_δ (S_dm.core q) ∉ Obs.Z_MB_for ∪ Set.range (sep.M_B1 k).disc.core := fun hZ =>
    Set.disjoint_left.mp hOut_clear ⟨S_dm.core q, ⟨q, hqOut, rfl⟩, (hΨδ_eq _).symm⟩ hZ
  rw [hSfin_core q] at hEq
  by_cases hmk : m = k
  · subst m
    by_cases hv_half : ‖(v : Euc 2)‖ ≤ 1 / 2
    · have hfix := hFix_KMBk ((sep.M_B1 k).disc.core v) (Obs.hKMBk_eq ▸ ⟨v, hv_half, rfl⟩)
      have hmid_eq := Ψ_ang.toHomeomorph.injective (hEq.trans hfix.symm)
      exact hSmid_not_MBall (Or.inr ⟨v, hmid_eq.symm⟩)
    · push Not at hv_half
      let pv : StandardHandle := (v, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hv_col : (sep.M_B1 k).disc.core v = C.scaledEmbed (swarmModelMeridianB.framing pv) :=
        sep.validMB1.hCollar k pv hv_half.le
      rw [hv_col] at hEq
      have hv4 : swarmModelMeridianB.framing pv ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨pv, rfl⟩))
      have hv_fst : ‖euc4FstCLM (swarmModelMeridianB.framing pv)‖ = 63 / 64 :=
        SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm pv rfl
      have hv_snd : ‖euc4SndCLM (swarmModelMeridianB.framing pv)‖ = (63 / 64 : ℝ) * ‖(v : Euc 2)‖ :=
        v0ModelMeridianB_w1Zero_snd_norm pv rfl
      rcases s31s_sphere_cases q with hneck | ⟨s, u, rfl⟩
      · rw [hDm_neck q hneck.le, hPush_NS_eq _ (Or.inl ⟨q, hneck.le, rfl⟩)] at hEq
        have hz2 : swarmBlendNeckShifted (1 / 16) (q.1, 0) ∈ Metric.ball (0 : Euc4) 2 :=
          (v0ModelExactNeck_fst_snd hneck.le).2.2.2.2.2
        have hw4 : φ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0))) ∈ Metric.closedBall (0 : Euc4) 4 := by
          rw [mem_closedBall_zero_iff]
          have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0))))
          have h2 := v0_euc4_norm_sq_split (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
          rw [(hφ_norms _).1, (hφ_norms _).2] at h1
          have hle := (v0Scale1_norm_le hδ0.le hδ1.le _).trans (mem_ball_zero_iff.mp hz2).le
          nlinarith [norm_nonneg (φ_ang.toEquiv (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))),
            norm_nonneg (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) (q.1, 0)))]
        have hs_eq := congrArg (fun z => ‖euc4SndCLM z‖) (C.scaledEmbed_injOn hR4.le hw4 hv4 hEq)
        rw [(hφ_norms _).2, v0Scale1_snd, hv_snd] at hs_eq
        have hgt := s31s_modelExactNeck_open_snd_gt hneck
        have hv1 : ‖(v : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        nlinarith
      · have hu_ge : 1 / 2 - r₀ ≤ ‖(u : Euc 2)‖ := by
          by_contra hlt; push Not at hlt; exact hnot ⟨s, u, hlt, rfl⟩
        rw [hDm_cap s u] at hEq
        by_cases hu_half : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
        · rw [hThin_collar (u, swarmContractionOffset s) hu_half,
            hPush_NS_eq _ (Or.inr ⟨(u, swarmContractionOffset s), ⟨hu_half, by cases s <;> simp [swarmContractionOffset]⟩, rfl⟩)] at hEq
          have hz2 : swarmModelMeridianB.framing (u, swarmContractionOffset s) ∈ Metric.ball (0 : Euc4) 2 :=
            swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩
          have hw4 : φ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s))) ∈ Metric.closedBall (0 : Euc4) 4 := by
            rw [mem_closedBall_zero_iff]
            have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s))))
            have h2 := v0_euc4_norm_sq_split (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s)))
            rw [(hφ_norms _).1, (hφ_norms _).2] at h1
            have hle := (v0Scale1_norm_le hδ0.le hδ1.le _).trans (mem_ball_zero_iff.mp hz2).le
            nlinarith [norm_nonneg (φ_ang.toEquiv (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s)))),
              norm_nonneg (v0Scale1 δ (swarmModelMeridianB.framing (u, swarmContractionOffset s)))]
          have hf_eq := congrArg (fun z => ‖euc4FstCLM z‖) (C.scaledEmbed_injOn hR4.le hw4 hv4 hEq)
          rw [(hφ_norms _).1, v0Scale1_fst_of_le2 δ (mem_ball_zero_iff.mp hz2).le, norm_smul,
            Real.norm_of_nonneg (by linarith : 0 ≤ 1 - δ),
            SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm _ (by cases s <;> simp [swarmContractionOffset]),
            hv_fst] at hf_eq
          linarith
        · push Not at hu_half
          obtain ⟨⟨z0, hz0_b2, hz0_eq⟩, hz0_snd⟩ := hThin_snd s u hu_ge hu_half
          have hz0_4 : z0 ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz0_b2)
          rw [← hz0_eq, v0ChartUnscale_scaledEmbed C hR4.le hz0_4] at hz0_snd
          have hsc_b2 : s31sLocalScale1 χ_NS δ z0 ∈ Metric.ball (0 : Euc4) 2 := by
            rw [mem_ball_zero_iff]; exact (s31sLocalScale1_norm_le hχ_bd hδ0.le hδ1.le z0).trans_lt (mem_ball_zero_iff.mp hz0_b2)
          have hsc_3 : s31sLocalScale1 χ_NS δ z0 ∈ Metric.closedBall (0 : Euc4) 3 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hsc_b2)
          rw [← hz0_eq, hΨδ_eq, s31sLocalChartPush_scaledEmbed C hR4 χ_NS δ hz0_4, hΨa_chart _ hsc_3] at hEq
          have hw4 : φ_ang.toEquiv (s31sLocalScale1 χ_NS δ z0) ∈ Metric.closedBall (0 : Euc4) 4 := by
            rw [mem_closedBall_zero_iff]
            have h1 := v0_euc4_norm_sq_split (φ_ang.toEquiv (s31sLocalScale1 χ_NS δ z0))
            have h2 := v0_euc4_norm_sq_split (s31sLocalScale1 χ_NS δ z0)
            rw [(hφ_norms _).1, (hφ_norms _).2] at h1
            have hle := (mem_ball_zero_iff.mp hsc_b2).le
            nlinarith [norm_nonneg (φ_ang.toEquiv (s31sLocalScale1 χ_NS δ z0)), norm_nonneg (s31sLocalScale1 χ_NS δ z0)]
          have hs_eq := congrArg (fun z => ‖euc4SndCLM z‖) (C.scaledEmbed_injOn hR4.le hw4 hv4 hEq)
          rw [(hφ_norms _).2, s31sLocalScale1_snd, hv_snd] at hs_eq
          linarith
  · have hfix := hFix_MB_for ((sep.M_B1 m).disc.core v) (Obs.hZMBfor_eq ▸ Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, v, rfl⟩)
    have hmid_eq := Ψ_ang.toHomeomorph.injective (hEq.trans hfix.symm)
    exact hSmid_not_MBall (Or.inl (Obs.hZMBfor_eq ▸ Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, v, hmid_eq.symm⟩))

end S31SPushedSphereClear

#print axioms s31s_pushed_sphere_clear_Zns
#print axioms s31s_pushed_sphere_hits_only

end Poincare4DModern.Core
