import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00C2_StraightenAndNeckMap4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4A_StraightenedStage1Caps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00C3: Shifted Straightened Base Chart
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00C3_StraightenShiftedNeck4D`)

Exports `s31s_exists_straightened_shifted_neck`, combining `r2b_stage1_str_baseChart`,
`r2b_injOn_open_nhds_of_compact`, `s31s_exists_shifted_baseGraph_thresh` (`S31S_00C1`),
`s2b_exists_2d_graph_shear4D`, `s31s_straight_fiber_avoids_outerSlab`, and
`s31s_neck_pullback_smooth_immersion` (`S31S_00C2`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section S31SStraightenShiftedNeck

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 800000 in
/-- **Shifted Straightened Base Chart & Smooth Embedded Neck Disk (`s31s_exists_straightened_shifted_neck`)**. -/
theorem s31s_exists_straightened_shifted_neck
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (k : Qv.Q.S.κ)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    (hχ_NS : ∀ z ∈ v0ModelNeckAndSlab, χ z = 1)
    {Obs_ref : Set M} (S_ref : CInfFramedSphere M Obs_ref)
    (hSref_neck : ∀ q ∈ swarmContractionNeck,
      S_ref.core q = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0)))
    (hSref_capBdy : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ = 1 →
      S_ref.core (swarmContractionCapParam s u) =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing (u, swarmContractionOffset s)))
    (hSref_reg : ∀ q : SphereS2,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (S_ref.core q) ∘ sphereLocalFramedMap4D S_ref q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q, 0)))) :
    let A_ret : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖}
    ∃ (K_fib0 : Set M) (δ_str : ℝ), IsCompact K_fib0 ∧
      Disjoint K_fib0 ((Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelOuterSlab) ∧
      0 < δ_str ∧ δ_str ≤ 1 / 64 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ_str →
        ∃ (x_hit : ClosedD2) (Φ_str : SmoothEucDiffeo 4) (r_str_box ε_punc : ℝ)
          (U_ret : Set Euc4) (W_v : Set (Euc 2)) (q_v : Euc 2 → SphereS2),
          ‖(x_hit : Euc 2)‖ < 1 / 2 ∧
          (∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖) ∧
          (∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z) ∧
          0 < r_str_box ∧
          (∀ u v : Euc 2, u ∉ Metric.ball x_hit.1 r_str_box →
            Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
          (∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
            ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖) ∧
          0 < ε_punc ∧ ε_punc < 1 / 4 ∧
          IsOpen U_ret ∧
          euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret ∧
          (∀ z ∈ U_ret, Function.Bijective (fderiv ℝ
            (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
              ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z)) ∧
          Set.InjOn ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret ∧
          (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
              (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
            S1.B.swarmRetainedBase S1.ρ k) ∧
          IsOpen W_v ∧ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc) ⊆ W_v ∧
          (∀ v ∈ W_v, |((q_v v).1 2)| < 1 / 2) ∧
          ContDiffOn ℝ ∞ (fun v : Euc 2 => (q_v v).1) W_v ∧
          (∀ v ∈ W_v, Function.Injective (fderiv ℝ (fun w : Euc 2 => (q_v w).1) v)) ∧
          Set.InjOn q_v W_v ∧
          (∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc →
            S_ref.core (q_v v) ∈ K_fib0 ∧
            ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) =
              s31sLocalChartPush (Qv.Q.cornerChart k).chart χ δ (S_ref.core (q_v v)) ∧
            ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∈
              (Qv.Q.cornerChart k).chart.imgOpenBall ∧
            ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∉
              SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∧
          (∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc →
            (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) ∈
              s31sLocalChartPush (Qv.Q.cornerChart k).chart χ δ ''
                SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = x_hit.1)) := by
  intro A_ret
  have hfst (u v : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (u, v)) = u := by ext i; fin_cases i <;> rfl
  have hsnd (u v : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (u, v)) = v := by ext i; fin_cases i <;> rfl
  let C := (Qv.Q.cornerChart k).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart k).scale_four
  have hNS_eq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k = C.scaledEmbed '' v0ModelNeckAndSlab := by
    ext x; constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩); exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩; exact ⟨_, Or.inr hz, rfl⟩
    · rintro ⟨z, (⟨q, hq, rfl⟩ | hz), rfl⟩; exact Or.inl ⟨q, hq, rfl⟩; exact Or.inr ⟨z, hz, rfl⟩
  have hNS_cpt : IsCompact (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
    rw [hNS_eq]
    exact s31s_v0ModelNeckAndSlab_isCompact.image_of_continuousOn ((C.scaledEmbed_continuousOn hR4.le).mono fun z hz =>
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 hz)))
  obtain ⟨Φ₀, ε_max, hεm0, _, hΦ0_snd, hΦ0_out, hΦ0_iff, hBall0_in, _, _, _, _,
    hU0_open, hF0_cd, hF0_bij, hKret_sub, hF0_injK, hF0_img⟩ :=
    r2b_stage1_str_baseChart Qv hLift ownProbe S1 hS1_own k
  let F₀ : Euc4 → M := (S1.B.base k).F (S1.ρ k) ∘ Φ₀.toEquiv
  have hA_eq : A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩
      ⋂ j : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} := by
    ext u; simp [A_ret]
  have hA_cl : IsClosed A_ret := by
    rw [hA_eq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hA_cpt : IsCompact A_ret :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hA_cl fun u hu => mem_closedBall_zero_iff.mpr hu.1
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret := (hA_cpt.prod (isCompact_closedBall _ _)).image continuous_euc2ProdToEuc4
  obtain ⟨r_inj_F, hrinjF0, hTh_sub, hTh_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hU0_open hKret_cpt hKret_sub hF0_cd hF0_bij hF0_injK
  let U_F0 : Set Euc4 := Metric.thickening r_inj_F K_ret
  let ε_1 : ℝ := min ε_max (min (r_inj_F / 4) (1 / 8))
  have hε1_pos : 0 < ε_1 := lt_min hεm0 (lt_min (by positivity) (by norm_num))
  have hε1_le_m : ε_1 ≤ ε_max := min_le_left _ _
  have hε1_le8 : ε_1 ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hDom_F0 : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)) ⊆ U_F0 := by
    rintro _ ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩
    rw [Metric.mem_thickening_iff]
    by_cases hv1 : ‖v‖ ≤ 1
    · exact ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨huA, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩, by simp [hrinjF0]⟩
    · push Not at hv1
      let v' : Euc 2 := ‖v‖⁻¹ • v
      have hv'_n : ‖v'‖ = 1 := by
        dsimp only [v']; rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (by linarith only [hv1])]
      refine ⟨euc2ProdToEuc4 (u, v'), ⟨(u, v'), ⟨huA, mem_closedBall_zero_iff.mpr hv'_n.le⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')‖ ^ 2 = ‖v - v'‖ ^ 2 := by
        rw [v0_euc4_norm_sq_split]
        have hf : euc4FstCLM (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')) = 0 := by rw [map_sub, hfst, hfst, sub_self]
        have hs : euc4SndCLM (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')) = v - v' := by rw [map_sub, hsnd, hsnd]
        rw [hf, hs, norm_zero, zero_pow two_ne_zero, zero_add]
      have hvv' : ‖v - v'‖ = ‖v‖ - 1 := by
        have heq : v - v' = (1 - ‖v‖⁻¹) • v := by dsimp only [v']; module
        have hpos : 0 ≤ 1 - ‖v‖⁻¹ := by have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1.le; linarith only [this]
        rw [heq, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul, inv_mul_cancel₀ (by linarith only [hv1])]
      have hdist_eq : ‖euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')‖ = ‖v‖ - 1 := by
        nlinarith only [hsq, hvv', norm_nonneg (euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v')), hv1]
      have hle_r : ε_1 ≤ r_inj_F / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [hdist_eq, mem_closedBall_zero_iff.mp hv, hle_r, hrinjF0]
  have hδ₀_pos : 0 < ownProbe.δ₀ k := ownProbe.hδ₀_pos k
  let x₀ := (ownProbe.x₀ k).1
  have hBall_A : Metric.closedBall x₀ (2 * ownProbe.δ₀ k) ⊆ A_ret := fun u hu => by
    have hb : u ∈ Metric.ball x₀ (3 * ownProbe.δ₀ k) :=
      Metric.closedBall_subset_ball (by linarith only [hδ₀_pos]) hu
    have h1 := hBall0_in u hb
    exact ⟨h1.1.le, fun j => by linarith only [h1.2 j, hδ₀_pos]⟩
  obtain ⟨c_max, hcmax0, hShear⟩ := s2b_exists_2d_graph_shear4D x₀ (δ := ownProbe.δ₀ k / 2)
    (R_mid := 1 + ε_1) (R_out := 1 + (3 / 2) * ε_1) (half_pos hδ₀_pos) (by linarith only [hε1_pos]) (by linarith only [hε1_pos])
  let r_lim : ℝ := min (c_max / 2) (ownProbe.δ₀ k / 4)
  have hrlim0 : 0 < r_lim := lt_min (half_pos hcmax0) (by positivity)
  have hGraph0 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_1 →
      (F₀ (euc2ProdToEuc4 (u, v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = x₀) :=
    fun u hu v hv => hΦ0_iff u v hu.1 (by linarith only [hv, hε1_le_m])
  obtain ⟨δ_graph, hδg0, hδgle, hGraph_δ⟩ :=
    s31s_exists_shifted_baseGraph_thresh C hR4 hχ_cd hχ_bd Metric.isOpen_thickening
      (hF0_cd.mono hTh_sub) (fun z hz => hF0_bij z (hTh_sub hz)) hTh_inj hA_cpt
      (r_box := 2 * ownProbe.δ₀ k) (r_lim := r_lim) (ε_1 := ε_1) (by positivity) hrlim0 hε1_pos
      hBall_A hDom_F0 hNS_cpt hGraph0
  let K_fib0 : Set M := F₀ '' (euc2ProdToEuc4 '' ({x₀} ×ˢ Metric.closedBall (0 : Euc 2) (1 + (3 / 2) * ε_1)))
  have hKfib0_cpt : IsCompact K_fib0 := by
    refine ((isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) (1 + (3 / 2) * ε_1))).image
      continuous_euc2ProdToEuc4).image_of_continuousOn ((hF0_cd.mono hTh_sub).continuousOn.mono ?_)
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    rcases Set.mem_singleton_iff.mp hu with rfl
    exact hDom_F0 ⟨(x₀, w), ⟨hBall_A (Metric.mem_closedBall_self (by positivity)),
      mem_closedBall_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hε1_pos])⟩, rfl⟩
  have hKfib0_disj : Disjoint K_fib0 (C.scaledEmbed '' v0ModelOuterSlab) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩, rfl⟩
    rcases Set.mem_singleton_iff.mp hu with rfl
    exact s31s_straight_fiber_avoids_outerSlab C (Qv.capSmooth k (extra05_capBIdx Qv k))
      (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp])
      (hF0_cd.mono hTh_sub) (fun z hz => hF0_bij z (hTh_sub hz)) hTh_inj
      (by positivity) hBall_A hDom_F0 (fun u hu w' hw' => hNS_eq ▸ hGraph0 u hu w' hw')
      (show ‖w‖ < 1 + 2 * ε_1 by linarith only [mem_closedBall_zero_iff.mp hw, hε1_pos])
  refine ⟨K_fib0, δ_graph, hKfib0_cpt, hKfib0_disj, hδg0, hδgle, fun δ hδ0 hδle => ?_⟩
  obtain ⟨V_δ, a_δ, ha_cd, ha_bd, hVinv_norm, hF0_eq_push, hGraph_iff_δ⟩ := hGraph_δ δ hδ0.le hδle
  let xh_vec : Euc 2 := a_δ 0
  have hxh_dist : ‖xh_vec - x₀‖ ≤ ownProbe.δ₀ k / 4 := (ha_bd 0).trans (min_le_right _ _)
  have hxh_lt_half : ‖xh_vec‖ < 1 / 2 := by
    have htri := norm_add_le (xh_vec - x₀) x₀; rw [sub_add_cancel] at htri
    linarith only [htri, hxh_dist, ownProbe.hx₀_band k, Qv.Q.bandStart_lt_half k, hδ₀_pos]
  have hxh_ret (j : Fin (S1.C k).g) : (S1.δ k).1 j < ‖xh_vec - (S1.C k).u j‖ := by
    have hb : xh_vec ∈ Metric.ball x₀ (3 * ownProbe.δ₀ k) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith only [hxh_dist, hδ₀_pos]
    linarith only [(hBall0_in xh_vec hb).2 j, hδ₀_pos]
  let x_hit : ClosedD2 := ⟨xh_vec, mem_closedBall_zero_iff.mpr (by linarith only [hxh_lt_half])⟩
  let Δ : Euc 2 → Euc 2 := fun v => a_δ v - xh_vec
  have hΔ_bd (v : Euc 2) (_ : ‖v‖ ≤ 1 + (3 / 2) * ε_1) : ‖Δ v‖ ≤ c_max := by
    have hsub : Δ v = (a_δ v - x₀) - (xh_vec - x₀) := by dsimp only [Δ]; abel
    have h1 : ‖a_δ v - x₀‖ ≤ c_max / 2 := (ha_bd v).trans (min_le_left _ _)
    have h2 : ‖xh_vec - x₀‖ ≤ c_max / 2 := (ha_bd 0).trans (min_le_left _ _)
    rw [hsub]; linarith only [norm_sub_le (a_δ v - x₀) (xh_vec - x₀), h1, h2]
  obtain ⟨Ψ_sh, hΨsh_snd, hΨsh_out, hΨsh_in⟩ := hShear (ha_cd.sub contDiff_const) hΔ_bd
  let Φ_str : SmoothEucDiffeo 4 := Ψ_sh.trans Φ₀
  let r_str_box : ℝ := (7 / 2) * ownProbe.δ₀ k
  let ε_punc : ℝ := ε_1 / 2
  have hΨsh_out_ball (u v : Euc 2) (hu : u ∉ Metric.ball x₀ (3 * ownProbe.δ₀ k)) :
      Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v) := by
    apply hΨsh_out; intro ⟨h0, h1, _⟩
    have hc0 : (euc2ProdToEuc4 (u, v)) 0 = u 0 := rfl
    have hc1 : (euc2ProdToEuc4 (u, v)) 1 = u 1 := rfl
    rw [hc0] at h0; rw [hc1] at h1
    apply hu; rw [Metric.mem_ball, dist_eq_norm]
    have ha0 : |u 0 - x₀ 0| < (3 / 2) * ownProbe.δ₀ k := abs_lt.mpr ⟨by linarith only [h0.1], by linarith only [h0.2]⟩
    have ha1 : |u 1 - x₀ 1| < (3 / 2) * ownProbe.δ₀ k := abs_lt.mpr ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have hsq : ‖u - x₀‖ ^ 2 = (u 0 - x₀ 0) ^ 2 + (u 1 - x₀ 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hs0 : (u 0 - x₀ 0) ^ 2 < ((3 / 2) * ownProbe.δ₀ k) ^ 2 := by
      rw [← sq_abs]; nlinarith only [ha0, abs_nonneg (u 0 - x₀ 0), hδ₀_pos]
    have hs1 : (u 1 - x₀ 1) ^ 2 < ((3 / 2) * ownProbe.δ₀ k) ^ 2 := by
      rw [← sq_abs]; nlinarith only [ha1, abs_nonneg (u 1 - x₀ 1), hδ₀_pos]
    nlinarith only [hsq, hs0, hs1, norm_nonneg (u - x₀), hδ₀_pos]
  have hΨsh_pres_ball (z : Euc4) :
      euc4FstCLM (Ψ_sh.toEquiv z) ∈ Metric.ball x₀ (3 * ownProbe.δ₀ k) ↔
        euc4FstCLM z ∈ Metric.ball x₀ (3 * ownProbe.δ₀ k) := by
    constructor
    · intro h'; by_contra hnot
      have hfix : Ψ_sh.toEquiv z = z := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]; exact hΨsh_out_ball _ _ hnot
      rw [hfix] at h'; exact hnot h'
    · intro h; by_contra hnot'
      have hfix : Ψ_sh.toEquiv (Ψ_sh.toEquiv z) = Ψ_sh.toEquiv z := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Ψ_sh.toEquiv z)]; exact hΨsh_out_ball _ _ hnot'
      exact hnot' (congrArg euc4FstCLM (Ψ_sh.toEquiv.injective hfix) ▸ h)
  have hΨsh_pres_A (u v : Euc 2) : u ∈ A_ret ↔ euc4FstCLM (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))) ∈ A_ret := by
    by_cases hb : u ∈ Metric.ball x₀ (3 * ownProbe.δ₀ k)
    · have hb' := (hΨsh_pres_ball (euc2ProdToEuc4 (u, v))).mpr (by rwa [hfst])
      have h1 := hBall0_in u hb; have h2 := hBall0_in _ hb'
      exact iff_of_true ⟨h1.1.le, fun j => by linarith only [h1.2 j, hδ₀_pos]⟩
        ⟨h2.1.le, fun j => by linarith only [h2.2 j, hδ₀_pos]⟩
    · rw [hΨsh_out_ball u v hb, hfst]
  have hΨsh_xhit (v : Euc 2) (hv : ‖v‖ ≤ 1 + ε_1) :
      Ψ_sh.toEquiv (euc2ProdToEuc4 (xh_vec, v)) = euc2ProdToEuc4 (a_δ v, v) := by
    have h0 : |xh_vec 0 - x₀ 0| ≤ ownProbe.δ₀ k / 4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (xh_vec - x₀) 0).trans hxh_dist
    have h1 : |xh_vec 1 - x₀ 1| ≤ ownProbe.δ₀ k / 4 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (xh_vec - x₀) 1).trans hxh_dist
    have heq := hΨsh_in xh_vec v ⟨by linarith only [(abs_le.mp h0).1], by linarith only [(abs_le.mp h0).2]⟩
      ⟨by linarith only [(abs_le.mp h1).1], by linarith only [(abs_le.mp h1).2]⟩ hv
    simpa [Δ, add_sub_cancel] using heq
  let U_ret : Set Euc4 := Ψ_sh.toEquiv ⁻¹' U_F0
  have hUret_open : IsOpen U_ret := Metric.isOpen_thickening.preimage Ψ_sh.contDiff_toFun.continuous
  have hUret_dom : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret := by
    rintro _ ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩
    change Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v)) ∈ U_F0
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v)))]
    have hf : euc4FstCLM (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))) ∈ A_ret := (hΨsh_pres_A u v).mp huA
    have hs : euc4SndCLM (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))) = v := by
      rw [hΨsh_snd]; ext i; fin_cases i <;> rfl
    refine hDom_F0 ⟨(euc4FstCLM (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))), v), ⟨hf, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff] at hv ⊢; dsimp only [ε_punc] at hv; linarith only [hv, hε1_pos]
    · congr 1; exact Prod.ext rfl hs.symm
  have hFstr_eq : ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) = F₀ ∘ Ψ_sh.toEquiv := rfl
  have hFstr_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret :=
    (hF0_cd.mono hTh_sub).comp Ψ_sh.contDiff_toFun.contMDiff.contMDiffOn fun _ hz => hz
  have hFstr_bij : ∀ z ∈ U_ret, Function.Bijective (fderiv ℝ
      (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
        ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z) := fun z hz => by
    have h1 := hF0_bij (Ψ_sh.toEquiv z) (hTh_sub hz)
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (F₀ (Ψ_sh.toEquiv z)) ∘ F₀) (Ψ_sh.toEquiv z) := by
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (F₀ (Ψ_sh.toEquiv z))) (F₀ (Ψ_sh.toEquiv z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          (mem_chart_source Euc4 (F₀ (Ψ_sh.toEquiv z)))
      exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp (Ψ_sh.toEquiv z)
        ((hF0_cd.mono hTh_sub).contMDiffAt (Metric.isOpen_thickening.mem_nhds hz)))).differentiableAt (by simp)
    have hΨ_bij : Function.Bijective (fderiv ℝ Ψ_sh.toEquiv z) := by
      have hc1 := ((Ψ_sh.contDiff_invFun.differentiable (by simp) _).hasFDerivAt.comp z
        (Ψ_sh.contDiff_toFun.differentiable (by simp) z).hasFDerivAt).fderiv
      have hc2 := ((Ψ_sh.contDiff_toFun.differentiable (by simp) _).hasFDerivAt.comp (Ψ_sh.toEquiv z)
        (Ψ_sh.contDiff_invFun.differentiable (by simp) _).hasFDerivAt).fderiv
      have hid1 : (Ψ_sh.toEquiv.symm ∘ Ψ_sh.toEquiv) = id := funext Ψ_sh.toEquiv.symm_apply_apply
      have hid2 : (Ψ_sh.toEquiv ∘ Ψ_sh.toEquiv.symm) = id := funext Ψ_sh.toEquiv.apply_symm_apply
      rw [hid1, fderiv_id] at hc1; rw [hid2, fderiv_id, Ψ_sh.toEquiv.symm_apply_apply] at hc2
      refine ⟨fun a b hab => ?_, fun y => ⟨fderiv ℝ Ψ_sh.toEquiv.symm (Ψ_sh.toEquiv z) y, ?_⟩⟩
      · have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hc1
        have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hc1
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [ha, hb, hab]
      · have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hc2
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hy
        exact hy.symm
    have hcomp : fderiv ℝ (chartAt Euc4 (F₀ (Ψ_sh.toEquiv z)) ∘ (F₀ ∘ Ψ_sh.toEquiv)) z =
        (fderiv ℝ (chartAt Euc4 (F₀ (Ψ_sh.toEquiv z)) ∘ F₀) (Ψ_sh.toEquiv z)).comp (fderiv ℝ Ψ_sh.toEquiv z) :=
      (hF_diff.hasFDerivAt.comp z (Ψ_sh.contDiff_toFun.differentiable (by simp) z).hasFDerivAt).fderiv
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ (Ψ_sh.toEquiv z)) ∘ (F₀ ∘ Ψ_sh.toEquiv)) z)
    rw [hcomp]; exact h1.comp hΨ_bij
  let W_v : Set (Euc 2) := {v : Euc 2 | ‖V_δ.toEquiv.symm v‖ < 1 + 2 * ε_1}
  have hWv_open : IsOpen W_v := isOpen_lt (V_δ.contDiff_invFun.continuous.norm) continuous_const
  have hWv_sub : Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc) ⊆ W_v := fun v hv => by
    have hle := hVinv_norm v (by dsimp only [ε_punc] at hv; linarith only [mem_closedBall_zero_iff.mp hv])
    change ‖V_δ.toEquiv.symm v‖ < 1 + 2 * ε_1; linarith only [hle, hε1_pos]
  let γ : Euc 2 → M := fun v => F₀ (euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v))
  have hγ_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ γ W_v :=
    (hF0_cd.mono hTh_sub).comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk V_δ.contDiff_invFun)).contMDiff.contMDiffOn
      fun v hv => hDom_F0 ⟨(x₀, V_δ.toEquiv.symm v), ⟨hBall_A (Metric.mem_closedBall_self (by positivity)),
        mem_closedBall_zero_iff.mpr (le_of_lt hv)⟩, rfl⟩
  have hγ_imm (v : Euc 2) (hv : v ∈ W_v) : Function.Injective (fderiv ℝ (chartAt Euc4 (γ v) ∘ γ) v) := by
    let z := euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v)
    have hz_U : z ∈ U_F0 := hDom_F0 ⟨(x₀, V_δ.toEquiv.symm v), ⟨hBall_A (Metric.mem_closedBall_self (by positivity)),
      mem_closedBall_zero_iff.mpr (le_of_lt hv)⟩, rfl⟩
    have hF_diff : DifferentiableAt ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z := by
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F₀ z)) (F₀ z) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 (F₀ z))
      exact (contMDiffAt_iff_contDiffAt.mp (he_at.comp z ((hF0_cd.mono hTh_sub).contMDiffAt
        (Metric.isOpen_thickening.mem_nhds hz_U)))).differentiableAt (by simp)
    have hmap_diff : DifferentiableAt ℝ (fun w : Euc 2 => euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm w)) v :=
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk V_δ.contDiff_invFun)).differentiable (by simp) v
    have hcomp : fderiv ℝ (chartAt Euc4 (γ v) ∘ γ) v =
        (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z).comp (fderiv ℝ (fun w : Euc 2 => euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm w)) v) :=
      (hF_diff.hasFDerivAt.comp v hmap_diff.hasFDerivAt).fderiv
    rw [hcomp]
    have hVinv_inj : Function.Injective (fderiv ℝ V_δ.toEquiv.symm v) := by
      have hc := ((V_δ.contDiff_toFun.differentiable (by simp) _).hasFDerivAt.comp v
        (V_δ.contDiff_invFun.differentiable (by simp) v).hasFDerivAt).fderiv
      have hid : (V_δ.toEquiv ∘ V_δ.toEquiv.symm) = id := funext V_δ.toEquiv.apply_symm_apply
      rw [hid, fderiv_id] at hc
      intro a b hab
      have ha := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hc
      have hb := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [ha, hb, hab]
    have hm_fd : fderiv ℝ (fun w : Euc 2 => euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm w)) v =
        euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (fderiv ℝ V_δ.toEquiv.symm v)) :=
      (euc2ProdToEuc4CLM.hasFDerivAt.comp v ((hasFDerivAt_const x₀ v).prodMk
        (V_δ.contDiff_invFun.differentiable (by simp) v).hasFDerivAt)).fderiv
    refine (hF0_bij z (hTh_sub hz_U)).1.comp fun a b hab => hVinv_inj ?_
    rw [hm_fd] at hab
    have h2 := congrArg euc4SndCLM hab
    exact (hsnd _ _).symm.trans (h2.trans (hsnd _ _))
  have hγ_inj : Set.InjOn γ W_v := fun v₁ hv₁ v₂ hv₂ hEq => by
    have h1 : euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v₁) ∈ U_F0 :=
      hDom_F0 ⟨(x₀, V_δ.toEquiv.symm v₁), ⟨hBall_A (Metric.mem_closedBall_self (by positivity)), mem_closedBall_zero_iff.mpr (le_of_lt hv₁)⟩, rfl⟩
    have h2 : euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v₂) ∈ U_F0 :=
      hDom_F0 ⟨(x₀, V_δ.toEquiv.symm v₂), ⟨hBall_A (Metric.mem_closedBall_self (by positivity)), mem_closedBall_zero_iff.mpr (le_of_lt hv₂)⟩, rfl⟩
    have h4 := hTh_inj h1 h2 hEq
    have hs := congrArg euc4SndCLM h4
    simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at hs
    exact V_δ.toEquiv.symm.injective hs
  have hγ_mem (v : Euc 2) (hv : v ∈ W_v) :
      ∃ q : SphereS2, |q.1 2| < 1 / 2 ∧ γ v = C.scaledEmbed (swarmBlendNeckShifted (1 / 16) (q.1, 0)) := by
    have hNS : γ v ∈ C.scaledEmbed '' v0ModelNeckAndSlab := by
      rw [← hNS_eq]; exact (hGraph0 x₀ (hBall_A (Metric.mem_closedBall_self (by positivity))) _ (le_of_lt hv)).mpr rfl
    have hnotSlab : γ v ∉ C.scaledEmbed '' v0ModelOuterSlab :=
      s31s_straight_fiber_avoids_outerSlab C (Qv.capSmooth k (extra05_capBIdx Qv k))
        (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp])
        (hF0_cd.mono hTh_sub) (fun z hz => hF0_bij z (hTh_sub hz)) hTh_inj
        (by positivity) hBall_A hDom_F0 (fun u hu w hw => hNS_eq ▸ hGraph0 u hu w hw) hv
    rcases hNS with ⟨z, (⟨q, hqN, rfl⟩ | hzS), hEq⟩
    · refine ⟨q, lt_of_le_of_ne hqN fun heq => hnotSlab (hEq ▸ s31s_neck_bdy_mem_outerSlab C S_ref hSref_neck hSref_capBdy heq), hEq.symm⟩
    · exact False.elim (hnotSlab ⟨z, hzS, hEq⟩)
  obtain ⟨q_v, hqv_lt, hqv_eq, hqv_cd, hqv_imm, hqv_inj⟩ :=
    s31s_neck_pullback_smooth_immersion C hR4 S_ref hSref_neck hSref_reg hWv_open hγ_cd hγ_imm hγ_inj hγ_mem
  refine ⟨x_hit, Φ_str, r_str_box, ε_punc, U_ret, W_v, q_v, hxh_lt_half, hxh_ret,
    fun z => (hΦ0_snd (Ψ_sh.toEquiv z)).trans (hΨsh_snd z), by positivity, ?_, ?_,
    half_pos hε1_pos, by dsimp only [ε_punc]; linarith only [hε1_le8],
    hUret_open, hUret_dom, hFstr_cd, hFstr_bij, fun z₁ hz₁ z₂ hz₂ hEq => Ψ_sh.toEquiv.injective (hTh_inj hz₁ hz₂ hEq),
    ?_, hWv_open, hWv_sub, hqv_lt, hqv_cd, hqv_imm, hqv_inj, ?_, ?_⟩
  · intro u v hu
    have hnot0 : u ∉ Metric.ball x₀ (3 * ownProbe.δ₀ k) := fun hb => by
      apply hu; rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
      have htri := norm_sub_le (u - x₀) (xh_vec - x₀)
      rw [show (u - x₀) - (xh_vec - x₀) = u - xh_vec by abel] at htri
      dsimp only [r_str_box]; linarith only [htri, hb, hxh_dist, hδ₀_pos]
    change Φ₀.toEquiv (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))) = euc2ProdToEuc4 (u, v)
    rw [hΨsh_out_ball u v hnot0, hΦ0_out u v fun h => hnot0 h.1]
  · intro u hu
    have hdu : ‖u - x₀‖ ≤ (15 / 4) * ownProbe.δ₀ k := by
      have h1 : ‖u - xh_vec‖ ≤ r_str_box := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have htri := norm_add_le (u - xh_vec) (xh_vec - x₀); rw [sub_add_sub_cancel] at htri
      dsimp only [r_str_box] at h1; linarith only [htri, h1, hxh_dist]
    refine ⟨?_, fun j => ?_⟩
    · have htri := norm_add_le (u - x₀) x₀; rw [sub_add_cancel] at htri
      linarith only [htri, hdu, ownProbe.hx₀_band k, Qv.Q.bandStart_lt_half k, hδ₀_pos]
    · have htri := norm_sub_norm_le (x₀ - (S1.C k).u j) (x₀ - u)
      rw [show (x₀ - (S1.C k).u j) - (x₀ - u) = u - (S1.C k).u j by abel, norm_sub_rev x₀ u] at htri
      linarith only [htri, hdu, ownProbe.hx₀_punc k j, ((S1.δ k).2 j).2, hδ₀_pos]
  · have hΨ_K : Ψ_sh.toEquiv '' K_ret = K_ret := by
      ext z; constructor
      · rintro ⟨_, ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩, rfl⟩
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v)))]
        have hs : euc4SndCLM (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))) = v := by rw [hΨsh_snd]; ext i; fin_cases i <;> rfl
        exact ⟨(_, v), ⟨(hΨsh_pres_A u v).mp huA, hv⟩, by congr 1; exact Prod.ext rfl hs.symm⟩
      · rintro ⟨⟨u, v⟩, ⟨huA, hv⟩, rfl⟩
        let z' := Ψ_sh.toEquiv.symm (euc2ProdToEuc4 (u, v))
        refine ⟨z', ?_, Ψ_sh.toEquiv.apply_symm_apply _⟩
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z']
        have hEq := Ψ_sh.toEquiv.apply_symm_apply (euc2ProdToEuc4 (u, v))
        have hs : euc4SndCLM z' = v := by
          have h1 := (hΨsh_snd z').symm.trans (congrArg euc4SndCLM hEq)
          rwa [hsnd] at h1
        have hf : euc4FstCLM z' ∈ A_ret := (hΨsh_pres_A (euc4FstCLM z') (euc4SndCLM z')).mpr (by
          have hzeq : euc2ProdToEuc4 (euc4FstCLM z', euc4SndCLM z') = z' := euc2ProdToEuc4_euc4ToEuc2Prod z'
          rw [hzeq, hEq, hfst]; exact huA)
        exact ⟨(euc4FstCLM z', v), ⟨hf, hv⟩, by congr 1; exact Prod.ext rfl hs.symm⟩
    rw [hFstr_eq, Set.image_comp, hΨ_K, hF0_img]
  · intro v hv
    have hv1 : ‖v‖ ≤ 1 + ε_1 := by dsimp only [ε_punc] at hv; linarith only [hv]
    have hvW : v ∈ W_v := hWv_sub (mem_closedBall_zero_iff.mpr hv)
    have hEq_push : ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) =
        s31sLocalChartPush C χ δ (S_ref.core (q_v v)) := by
      change F₀ (Ψ_sh.toEquiv (euc2ProdToEuc4 (xh_vec, v))) = _
      rw [hΨsh_xhit v hv1]; dsimp only [F₀]
      rw [hF0_eq_push v hv1, hSref_neck (q_v v) (hqv_lt v hvW).le]
      exact congrArg (s31sLocalChartPush C χ δ) (hqv_eq v hvW)
    have hz_mod : swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0) ∈ v0ModelNeckAndSlab :=
      Or.inl ⟨q_v v, (hqv_lt v hvW).le, rfl⟩
    have hSref_eq := hSref_neck (q_v v) (hqv_lt v hvW).le
    have hPush_v0 : s31sLocalChartPush C χ δ (S_ref.core (q_v v)) =
        C.scaledEmbed (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))) := by
      rw [hSref_eq, s31sLocalChartPush_scaledEmbed C hR4 χ δ (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 hz_mod)))]
      congr 1; unfold s31sLocalScale1 v0Scale1; rw [hχ_NS _ hz_mod, one_smul]
    have hsc_b4 : v0Scale1 δ (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0)) ∈ Metric.ball (0 : Euc4) 4 := by
      have hlt2 := mem_ball_zero_iff.mp (v0ModelNeckAndSlab_subset_ball2 hz_mod)
      have h1 := v0Scale1_fst δ (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))
      have h2 := v0Scale1_snd δ (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))
      have hb := v0BumpSq_bounds (‖swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0)‖ ^ 2)
      have hδ64 : δ ≤ 1 / 64 := hδle.trans hδgle
      have hsq : ‖v0Scale1 δ (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))‖ ^ 2 < 16 := by
        rw [v0_euc4_norm_sq_split, h1, h2, norm_smul, Real.norm_eq_abs, mul_pow]
        have hco : |1 - δ * v0BumpSq (‖swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0)‖ ^ 2)| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith only [hδ0, hδ64, hb.1, hb.2]
        have hwsq : ‖euc4FstCLM (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))‖ ^ 2 +
            ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))‖ ^ 2 < 4 := by
          rw [← v0_euc4_norm_sq_split]; nlinarith only [hlt2, norm_nonneg (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))]
        nlinarith only [hco, hwsq, sq_nonneg ‖euc4FstCLM (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))‖,
          sq_nonneg ‖euc4SndCLM (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0))‖,
          abs_nonneg (1 - δ * v0BumpSq (‖swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0)‖ ^ 2))]
      rw [mem_ball_zero_iff]; nlinarith only [hsq, norm_nonneg (v0Scale1 δ (swarmBlendNeckShifted (1 / 16) ((q_v v).1, 0)))]
    refine ⟨?_, hEq_push, ?_, ?_⟩
    · have hSref_eq_γ : S_ref.core (q_v v) = γ v := hSref_eq.trans (hqv_eq v hvW).symm
      rw [hSref_eq_γ]
      exact ⟨euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v), ⟨(x₀, V_δ.toEquiv.symm v),
        ⟨rfl, mem_closedBall_zero_iff.mpr (hVinv_norm v hv1)⟩, rfl⟩, rfl⟩
    · rw [hEq_push, hPush_v0]
      refine ⟨C.scaledAffine _, ?_, rfl⟩
      rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith only [mem_ball_zero_iff.mp hsc_b4, hR4, C.scale_pos]
    · rw [hEq_push, hPush_v0, hNS_eq]; rintro ⟨z', hz', hEq'⟩
      have hz'_c4 : z' ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (v0ModelNeckAndSlab_subset_ball2 hz'))
      have heqz := C.scaledEmbed_injOn hR4.le hz'_c4 (Metric.ball_subset_closedBall hsc_b4) hEq'
      exact Set.disjoint_left.mp (v0Scale1_neckAndSlab_disjoint_self hδ0 (by linarith only [hδle, hδgle]))
        ⟨_, hz_mod, rfl⟩ (heqz ▸ hz')
  · intro u huA v hv
    have hv1 : ‖v‖ ≤ 1 + ε_1 := by dsimp only [ε_punc] at hv; linarith only [hv]
    change F₀ (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))) ∈ _ ↔ u = xh_vec
    have hdecomp : Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v)) =
        euc2ProdToEuc4 (euc4FstCLM (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))), v) := by
      have hs : euc4SndCLM (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v))) = v := (hΨsh_snd _).trans (hsnd u v)
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v)))]
      congr 1; exact Prod.ext rfl hs
    rw [hdecomp, hGraph_iff_δ _ ((hΨsh_pres_A u v).mp huA) v hv1]
    constructor
    · intro hEq
      have h4 : Ψ_sh.toEquiv (euc2ProdToEuc4 (u, v)) = Ψ_sh.toEquiv (euc2ProdToEuc4 (xh_vec, v)) := by
        rw [hdecomp, hEq, hΨsh_xhit v hv1]
      have h4' := Ψ_sh.toEquiv.injective h4
      have h1 := congrArg euc4FstCLM h4'
      rwa [hfst, hfst] at h1
    · rintro rfl
      have h1 := congrArg euc4FstCLM (hΨsh_xhit v hv1)
      rwa [hfst] at h1

end S31SStraightenShiftedNeck

#print axioms s31s_exists_straightened_shifted_neck

end Poincare4DModern.Core
