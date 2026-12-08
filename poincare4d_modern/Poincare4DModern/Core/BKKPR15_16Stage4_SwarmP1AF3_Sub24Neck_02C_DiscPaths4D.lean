import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_02B_PolarPushAndBridge4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 02C: Chart Polar Push & Clean Disc Paths
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_02C_DiscPaths4D`)

Zero-edit helpers for Pass-2 single-label clearing:
1. `sub24Neck_chart_polarPush_clear_mid`: chart-lifted constant-`(r₁, r₂)` polar pushout clearing
   `C_l '' sub24NeckPolarBox ρ_mid θ_mid` while preserving `K_cur`, `W_l.coreᶜ`, boundary, and `U_shell`.
2. `sub24Neck_linear_escape_narrowShell`: elementary 4-case linear-segment escape from any
   `v ∈ closedBall 0 1` outside `sub24NeckNarrowModelShell` to `sphere 0 1`.
3. `sub24Neck_exists_clean_path_openD2`: connects any two points `a b ∈ OpenD2` avoiding
   `W_l.core⁻¹(C_l '' sub24NeckNarrowModelShell)` and finitely many disjoint closed double-point
   discs `D_dp` (strictly disjoint from `D_ext.disc`) by a continuous path `γ : C(unitInterval, Euc 2)`
   staying in `OpenD2 \ (W_l.core⁻¹(K_par_l) ∪ ⋃ r, (D_dp r).disc)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section ChartPolarPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Chart-Lifted Polar Pushout (`sub24Neck_chart_polarPush_clear_mid`)**:
Given continuous `f₁` on `parabLens2D` avoiding `K_cur ∪ W_l.core`, pushes `f₁` off the middle polar
box `C_l '' sub24NeckPolarBox ρ_mid θ_mid` using `sub24Neck_exists_polar_pushout` while fixing
`parabLensBdry2D`, staying in `U_shell`, and preserving avoidance of `K_cur ∪ W_l.core`! -/
theorem sub24Neck_chart_polarPush_clear_mid
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    (l : Qv.Q.S.κ) {r_ext : ℝ} {D_ext : EmbeddedDisc2D}
    (hr0 : 0 < r_ext) (hrle : r_ext ≤ 9 / 64)
    (hD_sub : D_ext.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    (hParam : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney l) (D_ext.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt r_ext u))
    (hOwn : ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext ^ 2 →
      (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z → x.1 ∈ D_ext.disc)
    {ρ_mid ρ_big θ_mid θ_big : ℝ}
    (hρ0 : 0 < ρ_mid) (hρmb : ρ_mid < ρ_big) (hρ_rext : ρ_big ≤ r_ext ^ 2)
    (hθm0 : 0 < θ_mid) (hθmb : θ_mid < θ_big) (hθb_lt : θ_big < Real.pi / 4)
    {K_cur U_shell : Set M}
    (hNar_sub_Kcur : (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell ⊆ K_cur)
    (hKcur_in_big : K_cur ∩ ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckPolarBox ρ_big θ_big) ⊆
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell)
    (hBig_shell : (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckPolarBox ρ_big θ_big ⊆ U_shell)
    {f₁ : Euc 2 → M} (hf₁_cont : ContinuousOn f₁ parabLens2D)
    (hf₁_shell : f₁ '' parabLens2D ⊆ U_shell)
    (hf₁_bdry : Disjoint (f₁ '' parabLensBdry2D)
      ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckPolarBox ρ_big θ_big))
    (hf₁_disj : Disjoint (f₁ '' parabLens2D) (K_cur ∪ Set.range (Qv.Q.S.whitney l).core)) :
    ∃ f₂ : Euc 2 → M,
      ContinuousOn f₂ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₂ p = f₁ p) ∧
      f₂ '' parabLens2D ⊆ U_shell ∧
      Disjoint (f₂ '' parabLens2D)
        (K_cur ∪ Set.range (Qv.Q.S.whitney l).core ∪
          ((Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckPolarBox ρ_mid θ_mid)) := by
  let C := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart l).scale_four
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR4.le
  have hρ_le14 : ρ_big ≤ (1 / 4 : ℝ) ^ 2 := hρ_rext.trans (by nlinarith)
  let B := sub24NeckPolarBox ρ_big θ_big
  have hB_cpt : IsCompact B := isCompact_sub24NeckPolarBox (hρ0.trans hρmb).le hρ_le14 hθb_lt
  have hB_sub2 : B ⊆ Metric.ball (0 : Euc4) 2 := sub24NeckPolarBox_sub_ball2 (hρ0.trans hρmb).le hρ_le14
  have hB_sub4 : B ⊆ Metric.ball (0 : Euc4) 4 := hB_sub2.trans (Metric.ball_subset_ball (by norm_num))
  have hC_contB : ContinuousOn C.scaledEmbed B :=
    (C.scaledEmbed_continuousOn hR4.le).mono (hB_sub4.trans Metric.ball_subset_closedBall)
  have hf1_cl : IsClosed (f₁ '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hf₁_cont).isClosed
  let K_hits : Set Euc4 := B ∩ C.scaledEmbed ⁻¹' (f₁ '' parabLens2D)
  have hKhits_cpt : IsCompact K_hits :=
    hB_cpt.of_isClosed_subset (hC_contB.preimage_isClosed_of_isClosed hB_cpt.isClosed hf1_cl) Set.inter_subset_left
  have hKhits_pos : ∀ z ∈ K_hits, 0 < sub24NeckThetaNorm z := fun z ⟨hzB, hzf⟩ => by
    refine lt_of_le_of_ne (sub24NeckThetaNorm_nonneg z) fun h0 => ?_
    have hzQ : z ∈ DiffTop.ModelWhitneyQuarter := (sub24NeckThetaNorm_eq_zero_iff hzB.1).mp h0.symm
    obtain ⟨x, _, hxEq⟩ := sub24Neck_extDisc_covers_quarter l hr0 hD_sub hParam hzQ (hzB.2.1.trans hρ_rext)
    exact Set.disjoint_left.mp hf₁_disj hzf (Or.inr ⟨x, hxEq⟩)
  have hη_ex : ∃ η_θ : ℝ, 0 < η_θ ∧ η_θ < θ_mid ∧ ∀ z ∈ K_hits, η_θ ≤ sub24NeckThetaNorm z := by
    by_cases hne : K_hits.Nonempty
    · obtain ⟨zmin, hzmin, hmin⟩ := hKhits_cpt.exists_isMinOn hne
        (continuousOn_sub24NeckThetaNorm.mono fun _ hz => hz.1.1)
      exact ⟨min (θ_mid / 2) (sub24NeckThetaNorm zmin), lt_min (half_pos hθm0) (hKhits_pos zmin hzmin),
        (min_le_left _ _).trans_lt (half_lt_self hθm0), fun z hz => (min_le_right _ _).trans (hmin hz)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨θ_mid / 2, half_pos hθm0, half_lt_self hθm0, fun z hz => by rw [hne] at hz; exact hz.elim⟩
  obtain ⟨η_θ, hη0, hηm, hη_le⟩ := hη_ex
  obtain ⟨Φ, hΦ_cont, hΦ_out, hΦ_inB, hΦ_norms, hΦ_rho, hΦ_pos, hΦ_clear⟩ :=
    sub24Neck_exists_polar_pushout hρ0 hρmb hρ_le14 hη0 hηm hθmb hθb_lt
  let affInv : Euc4 → Euc4 := fun v => C.scale⁻¹ • (v - C.center)
  let cInv : M → Euc4 := fun m => affInv (C.e m)
  have hC_tgt : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledAffine z ∈ C.e.target := fun z hz =>
    C.closedBall_subset_target (by
      rw [Metric.mem_closedBall, dist_eq_norm, SmoothChart4D.scaledAffine, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos])
  have hC_src : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledEmbed z ∈ C.e.source :=
    fun z hz => C.e.map_target (hC_tgt z hz)
  have hcInv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, cInv (C.scaledEmbed z) = z := fun z hz => by
    dsimp only [cInv, affInv, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv (hC_tgt z hz), SmoothChart4D.scaledAffine, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ C.scale_pos.ne', one_smul]
  let imgB4 : Set M := C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  have himgB4_open : IsOpen imgB4 := by
    have hsub : imgB4 = C.e.source ∩ C.e ⁻¹' (affInv ⁻¹' Metric.ball (0 : Euc4) 4) := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hC_src z hz, by change cInv (C.scaledEmbed z) ∈ Metric.ball (0 : Euc4) 4; rw [hcInv_left z hz]; exact hz⟩
      · rintro ⟨hms, hmz⟩
        refine ⟨cInv m, hmz, ?_⟩
        dsimp only [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, cInv, affInv]
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]; exact C.e.left_inv hms
    rw [hsub]
    exact C.e.isOpen_inter_preimage
      (isOpen_ball.preimage ((continuous_id.sub continuous_const).const_smul C.scale⁻¹))
  let Φ_M : M → M := fun m => if m ∈ C.scaledEmbed '' B then C.scaledEmbed (Φ (cInv m)) else m
  have hΦM_on_imgB4 : ∀ m ∈ imgB4, Φ_M m = C.scaledEmbed (Φ (cInv m)) := by
    rintro _ ⟨z, hz4, rfl⟩
    by_cases hzB : z ∈ B
    · have hmB : C.scaledEmbed z ∈ C.scaledEmbed '' B := ⟨z, hzB, rfl⟩
      simp only [Φ_M, hmB, ite_true]
    · have hmNot : C.scaledEmbed z ∉ C.scaledEmbed '' B := by
        rintro ⟨w, hwB, hwEq⟩
        exact hzB ((hC_inj4 (Metric.ball_subset_closedBall (hB_sub4 hwB))
          (Metric.ball_subset_closedBall hz4) hwEq) ▸ hwB)
      simp only [Φ_M, hmNot, ite_false, hcInv_left z hz4, hΦ_out z hzB]
  have hΦM_cont : Continuous Φ_M := by
    have hCB_cl : IsClosed (C.scaledEmbed '' B) := (hB_cpt.image_of_continuousOn hC_contB).isClosed
    have hcont_in : ContinuousOn (fun m => C.scaledEmbed (Φ (cInv m))) imgB4 := by
      have hcInv_cont : ContinuousOn cInv imgB4 :=
        ((continuous_id.sub continuous_const).const_smul C.scale⁻¹).comp_continuousOn
          (C.e.continuousOn.mono fun _ ⟨z, hz, hze⟩ => hze ▸ hC_src z hz)
      refine (C.scaledEmbed_continuousOn hR4.le).comp (hΦ_cont.comp_continuousOn hcInv_cont) ?_
      rintro _ ⟨z, hz4, rfl⟩
      dsimp only
      rw [hcInv_left z hz4]
      by_cases hzB : z ∈ B
      · exact Metric.ball_subset_closedBall (hB_sub4 (hΦ_inB z hzB))
      · rw [hΦ_out z hzB]; exact Metric.ball_subset_closedBall hz4
    rw [continuous_iff_continuousAt]
    intro m
    by_cases hmB : m ∈ C.scaledEmbed '' B
    · rcases hmB with ⟨z, hzB, rfl⟩
      have hm4 : C.scaledEmbed z ∈ imgB4 := ⟨z, hB_sub4 hzB, rfl⟩
      exact (hcont_in.continuousAt (himgB4_open.mem_nhds hm4)).congr
        (Filter.eventually_of_mem (himgB4_open.mem_nhds hm4) fun y hy => (hΦM_on_imgB4 y hy).symm)
    · exact continuousAt_id.congr
        (Filter.eventually_of_mem (hCB_cl.isOpen_compl.mem_nhds hmB) fun y hy => by
          change y ∉ C.scaledEmbed '' B at hy; simp only [Φ_M, hy, ite_false]; rfl)
  refine ⟨Φ_M ∘ f₁, hΦM_cont.comp_continuousOn hf₁_cont, ?_, ?_, ?_⟩
  · intro p hp
    have hnot : f₁ p ∉ C.scaledEmbed '' B := Set.disjoint_left.mp hf₁_bdry ⟨p, hp, rfl⟩
    change Φ_M (f₁ p) = f₁ p
    simp only [Φ_M, hnot, ite_false]
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hmB : f₁ p ∈ C.scaledEmbed '' B
    · rcases hmB with ⟨z, hzB, hze⟩
      change Φ_M (f₁ p) ∈ U_shell
      rw [← hze, hΦM_on_imgB4 _ ⟨z, hB_sub4 hzB, rfl⟩, hcInv_left z (hB_sub4 hzB)]
      exact hBig_shell ⟨Φ z, hΦ_inB z hzB, rfl⟩
    · simp only [Function.comp_apply, Φ_M, hmB, ite_false]; exact hf₁_shell ⟨p, hp, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hBad
    by_cases hmB : f₁ p ∈ C.scaledEmbed '' B
    · rcases hmB with ⟨z, hzB, hze⟩
      have hΦp : Φ_M (f₁ p) = C.scaledEmbed (Φ z) := by
        rw [← hze, hΦM_on_imgB4 _ ⟨z, hB_sub4 hzB, rfl⟩, hcInv_left z (hB_sub4 hzB)]
      have hzKh : z ∈ K_hits := ⟨hzB, show C.scaledEmbed z ∈ f₁ '' parabLens2D from hze ▸ ⟨p, hp, rfl⟩⟩
      have hΦzB : Φ z ∈ B := hΦ_inB z hzB
      change Φ_M (f₁ p) ∈ _ at hBad; rw [hΦp] at hBad
      rcases hBad with (hK | ⟨x, hxW⟩) | ⟨w, hwMid, hwEq⟩
      · have hNar := hKcur_in_big ⟨hK, ⟨Φ z, hΦzB, rfl⟩⟩
        rcases hNar with ⟨w, hwN, hwEq⟩
        have hw_eq : w = Φ z := hC_inj4
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (sub24NeckNarrowModelShell_sub_ball2 hwN)))
          (Metric.ball_subset_closedBall (hB_sub4 hΦzB)) hwEq
        have hzN : z ∈ sub24NeckNarrowModelShell :=
          (sub24NeckNarrowModelShell_iff_norms (hΦ_norms z).1 (hΦ_norms z).2).mp (hw_eq ▸ hwN)
        exact Set.disjoint_left.mp hf₁_disj ⟨p, hp, rfl⟩ (Or.inl (hNar_sub_Kcur (hze ▸ ⟨z, hzN, rfl⟩)))
      · have hxD : x.1 ∈ D_ext.disc := hOwn x (Φ z) (Metric.ball_subset_closedBall (hB_sub2 hΦzB))
          (hΦ_rho z ▸ hzB.2.1.trans hρ_rext) hxW
        rcases hxD with ⟨u, hu, hux⟩
        have hWq : (Qv.Q.S.whitney l).core x = C.scaledEmbed (sub24NeckQuarterPt r_ext u) := by
          rw [← discCoreMap4D_eq_core, ← hux]; exact hParam u hu
        have hΦq : Φ z = sub24NeckQuarterPt r_ext u := hC_inj4
          (Metric.ball_subset_closedBall (hB_sub4 hΦzB))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (sub24NeckQuarterPt_props hr0 hrle ((mem_closedBall_zero_iff.mp hu).trans (by norm_num))).2.1))
          (hxW.symm.trans hWq)
        have h0 : sub24NeckThetaNorm (Φ z) = 0 :=
          (sub24NeckThetaNorm_eq_zero_iff hΦzB.1).mpr
            (hΦq ▸ (sub24NeckQuarterPt_props hr0 hrle ((mem_closedBall_zero_iff.mp hu).trans (by norm_num))).1)
        exact (hΦ_pos z hzB (hKhits_pos z hzKh)).ne' h0
      · have hw_eq : w = Φ z := hC_inj4
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (sub24NeckPolarBox_sub_ball2 hρ0.le (hρmb.le.trans hρ_le14) hwMid)))
          (Metric.ball_subset_closedBall (hB_sub4 hΦzB)) hwEq
        exact hΦ_clear z hzB (hη_le z hzKh) (hw_eq ▸ hwMid)
    · simp only [Function.comp_apply, Φ_M, hmB, ite_false] at hBad
      rcases hBad with (hK | hW) | ⟨w, hwMid, hwEq⟩
      · exact Set.disjoint_left.mp hf₁_disj ⟨p, hp, rfl⟩ (Or.inl hK)
      · exact Set.disjoint_left.mp hf₁_disj ⟨p, hp, rfl⟩ (Or.inr hW)
      · exact hmB ⟨w, ⟨hwMid.1, hwMid.2.1.trans hρmb.le, hwMid.2.2.trans hθmb.le⟩, hwEq⟩

end ChartPolarPush

section CleanDiscPaths

private lemma sub24NeckQuarterPt_norms {r_ext : ℝ} (hr0 : 0 < r_ext) (hrle : r_ext ≤ 9 / 64)
    {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    ‖euc4FstCLM (sub24NeckQuarterPt r_ext v)‖ = 1 + r_ext * v 0 ∧
    ‖euc4SndCLM (sub24NeckQuarterPt r_ext v)‖ = 1 + r_ext * v 1 := by
  have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  have hp0 : 0 ≤ 1 + r_ext * v 0 := by nlinarith [(abs_le.mp hv0).1]
  have hp1 : 0 ≤ 1 + r_ext * v 1 := by nlinarith [(abs_le.mp hv1).1]
  constructor
  · have hsq : ‖euc4FstCLM (sub24NeckQuarterPt r_ext v)‖ ^ 2 = (1 + r_ext * v 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sub24NeckQuarterPt, euc4FstCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc4FstCLM (sub24NeckQuarterPt r_ext v))]
  · have hsq : ‖euc4SndCLM (sub24NeckQuarterPt r_ext v)‖ ^ 2 = (1 + r_ext * v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [sub24NeckQuarterPt, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (euc4SndCLM (sub24NeckQuarterPt r_ext v))]

private lemma exists_ray_hit_unit_sphere {v d : Euc 2} (hv : ‖v‖ ≤ 1) (hd : d ≠ 0) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ‖v + t₁ • d‖ = 1 := by
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t_max : ℝ := 2 / ‖d‖
  have htmax_nn : 0 ≤ t_max := by positivity
  let f : ℝ → ℝ := fun t => ‖v + t • d‖
  have hf_cont : Continuous f := (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hf0 : f 0 ≤ 1 := by simpa [f] using hv
  have hf1 : 1 ≤ f t_max := by
    have htri := norm_sub_norm_le (t_max • d) (-v)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_of_nonneg htmax_nn] at htri
    have hmul : t_max * ‖d‖ = 2 := div_mul_cancel₀ 2 hd_pos.ne'
    dsimp only [f]; linarith
  obtain ⟨t₁, ht₁, hft₁⟩ := intermediate_value_Icc htmax_nn hf_cont.continuousOn ⟨hf0, hf1⟩
  exact ⟨t₁, ht₁.1, hft₁⟩

/-- Elementary 4-case linear-segment escape from any `v ∈ closedBall 0 1` outside
`sub24NeckNarrowModelShell` to `sphere 0 1` staying in `closedBall 0 1 \ narrowShell`. -/
lemma sub24Neck_linear_escape_narrowShell {r_ext : ℝ} (hgt : cliffR0 < r_ext) (hle : r_ext ≤ 9 / 64)
    {v : Euc 2} (hv : ‖v‖ ≤ 1) (hnot : sub24NeckQuarterPt r_ext v ∉ sub24NeckNarrowModelShell) :
    ∃ w : Euc 2, ‖w‖ = 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - t) • v + t • w‖ ≤ 1 ∧
      sub24NeckQuarterPt r_ext ((1 - t) • v + t • w) ∉ sub24NeckNarrowModelShell := by
  have hr0 : 0 < r_ext := cliffR0_pos.trans hgt
  obtain ⟨hn1, hn2⟩ := sub24NeckQuarterPt_norms hr0 hle hv
  have hrho_v := (sub24NeckQuarterPt_props hr0 hle (hv.trans (by norm_num))).2.2
  have hcases : cliffR0 ^ 2 < r_ext ^ 2 * ‖v‖ ^ 2 ∨ v 0 < v 1 ∨
      r_ext * v 0 < -(1 / 64 : ℝ) ∨ (1 / 256 : ℝ) < r_ext * (v 0 - v 1) := by
    by_contra hall; push Not at hall
    refine hnot ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hrho_v]; exact hall.1
    · rw [hn1, hn2]; nlinarith [hall.2.1]
    · rw [hn1]; linarith [hall.2.2.1]
    · rw [hn1, hn2]; linarith [hall.2.2.2]
  have hseg_norm : ∀ {w : Euc 2} (_ : ‖w‖ = 1) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      ‖(1 - t) • v + t • w‖ ≤ 1 := fun {w} hw {t} ht => by
    have h1 := norm_add_le ((1 - t) • v) (t • w)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
      Real.norm_of_nonneg ht.1, hw, mul_one] at h1
    nlinarith [ht.1, ht.2]
  rcases hcases with h1 | h2 | h3 | h4
  · have hv_pos : 0 < ‖v‖ := by
      refine lt_of_le_of_ne (norm_nonneg v) fun h0 => ?_
      rw [← h0] at h1; norm_num at h1; linarith [sq_nonneg cliffR0]
    let w : Euc 2 := ‖v‖⁻¹ • v
    have hw1 : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    refine ⟨w, hw1, fun t ht => ⟨hseg_norm hw1 ht, fun hmem => ?_⟩⟩
    have hcomb : (1 - t) • v + t • w = ((1 - t) + t * ‖v‖⁻¹) • v := by
      dsimp only [w]; rw [smul_smul, add_smul]
    have hsc_pos : 0 ≤ (1 - t) + t * ‖v‖⁻¹ := add_nonneg (by linarith [ht.2]) (mul_nonneg ht.1 (inv_nonneg.mpr hv_pos.le))
    have hnorm_ge : ‖v‖ ≤ ‖(1 - t) • v + t • w‖ := by
      rw [hcomb, norm_smul, Real.norm_of_nonneg hsc_pos, add_mul, mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
      nlinarith [ht.1]
    have hrho_t := (sub24NeckQuarterPt_props hr0 hle ((hseg_norm hw1 ht).trans (by norm_num))).2.2
    have hsq_ge : ‖v‖ ^ 2 ≤ ‖(1 - t) • v + t • w‖ ^ 2 := by nlinarith [norm_nonneg v]
    have := hmem.1.1; rw [hrho_t] at this; nlinarith [sq_pos_of_pos hr0]
  · let d : Euc 2 := WithLp.toLp 2 ![-(1 : ℝ), 1]
    have hd : d ≠ 0 := fun h => by
      have := congrArg (fun u : Euc 2 => u 1) h; simp [d] at this
    obtain ⟨t₁, ht₁0, hwt₁⟩ := exists_ray_hit_unit_sphere hv hd
    refine ⟨v + t₁ • d, hwt₁, fun t ht => ⟨hseg_norm hwt₁ ht, fun hmem => ?_⟩⟩
    obtain ⟨hm1, hm2⟩ := sub24NeckQuarterPt_norms hr0 hle (hseg_norm hwt₁ ht)
    have hcomb : (1 - t) • v + t • (v + t₁ • d) = v + (t * t₁) • d := by module
    have h0 : ((1 - t) • v + t • (v + t₁ • d)) 0 = v 0 - t * t₁ := by rw [hcomb]; simp [d]; ring
    have h1' : ((1 - t) • v + t • (v + t₁ • d)) 1 = v 1 + t * t₁ := by rw [hcomb]; simp [d]
    have hle' := hmem.1.2.1; rw [hm1, hm2, h0, h1'] at hle'
    nlinarith [mul_nonneg ht.1 ht₁0]
  · let d : Euc 2 := WithLp.toLp 2 ![-(1 : ℝ), 0]
    have hd : d ≠ 0 := fun h => by
      have := congrArg (fun u : Euc 2 => u 0) h; simp [d] at this
    obtain ⟨t₁, ht₁0, hwt₁⟩ := exists_ray_hit_unit_sphere hv hd
    refine ⟨v + t₁ • d, hwt₁, fun t ht => ⟨hseg_norm hwt₁ ht, fun hmem => ?_⟩⟩
    obtain ⟨hm1, _⟩ := sub24NeckQuarterPt_norms hr0 hle (hseg_norm hwt₁ ht)
    have hcomb : (1 - t) • v + t • (v + t₁ • d) = v + (t * t₁) • d := by module
    have h0 : ((1 - t) • v + t • (v + t₁ • d)) 0 = v 0 - t * t₁ := by rw [hcomb]; simp [d]; ring
    have hge' := hmem.1.2.2; rw [hm1, h0] at hge'
    nlinarith [mul_nonneg ht.1 ht₁0]
  · let d : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), -(1 : ℝ)]
    have hd : d ≠ 0 := fun h => by
      have := congrArg (fun u : Euc 2 => u 0) h; simp [d] at this
    obtain ⟨t₁, ht₁0, hwt₁⟩ := exists_ray_hit_unit_sphere hv hd
    refine ⟨v + t₁ • d, hwt₁, fun t ht => ⟨hseg_norm hwt₁ ht, fun hmem => ?_⟩⟩
    obtain ⟨hm1, hm2⟩ := sub24NeckQuarterPt_norms hr0 hle (hseg_norm hwt₁ ht)
    have hcomb : (1 - t) • v + t • (v + t₁ • d) = v + (t * t₁) • d := by module
    have h0 : ((1 - t) • v + t • (v + t₁ • d)) 0 = v 0 + t * t₁ := by rw [hcomb]; simp [d]
    have h1' : ((1 - t) • v + t • (v + t₁ • d)) 1 = v 1 - t * t₁ := by rw [hcomb]; simp [d]; ring
    have hle' := hmem.2; rw [hm1, hm2, h0, h1'] at hle'
    nlinarith [mul_nonneg ht.1 ht₁0]

/-- **Clean Disc-Path Connectivity (`sub24Neck_exists_clean_path_openD2`)**:
Connects any two points `a b ∈ OpenD2` avoiding `W_l.core⁻¹(C_l '' sub24NeckNarrowModelShell)` and
finitely many disjoint closed discs `D_dp` (strictly disjoint from `D_ext.disc`) by a continuous
path `γ : C(unitInterval, Euc 2)` staying in `OpenD2 \ (W_l.core⁻¹(K_par_l) ∪ ⋃ j, (D_dp j).disc)`. -/
theorem sub24Neck_exists_clean_path_openD2
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    (l : Qv.Q.S.κ) {r_ext : ℝ} {D_ext : EmbeddedDisc2D}
    (hgt : cliffR0 < r_ext) (hle : r_ext ≤ 9 / 64)
    (hD_sub : D_ext.disc ⊆ OpenD2)
    (hParam : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney l) (D_ext.φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt r_ext u))
    (hOwn : ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext ^ 2 →
      (Qv.Q.S.whitney l).core x = (Qv.Q.cornerChart l).chart.scaledEmbed z → x.1 ∈ D_ext.disc)
    {N : ℕ} (D_dp : Fin N → EmbeddedDisc2D)
    (hDp_sub : ∀ j, (D_dp j).disc ⊆ OpenD2)
    (hDp_pw : Pairwise fun j₁ j₂ => Disjoint (D_dp j₁).disc (D_dp j₂).disc)
    (hDp_ext : ∀ j, Disjoint (D_dp j).disc D_ext.disc)
    {a b : Euc 2} (ha : a ∈ OpenD2) (hb : b ∈ OpenD2)
    (ha_dp : ∀ j, a ∉ (D_dp j).disc) (hb_dp : ∀ j, b ∉ (D_dp j).disc)
    (ha_nar : discCoreMap4D (Qv.Q.S.whitney l) a ∉
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell)
    (hb_nar : discCoreMap4D (Qv.Q.S.whitney l) b ∉
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell) :
    ∃ γ : C(unitInterval, Euc 2),
      γ 0 = a ∧ γ 1 = b ∧
      ∀ t : unitInterval,
        γ t ∈ OpenD2 ∧ (∀ j, γ t ∉ (D_dp j).disc) ∧
        discCoreMap4D (Qv.Q.S.whitney l) (γ t) ∉
          (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell := by
  classical
  let C := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart l).scale_four
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR4.le
  have hr0 : 0 < r_ext := cliffR0_pos.trans hgt
  let ρ_star : ℝ := cliffR0 / r_ext
  have hρs_pos : 0 < ρ_star := div_pos cliffR0_pos hr0
  have hρs_lt1 : ρ_star < 1 := (div_lt_one hr0).mpr hgt
  let ρ_mid : ℝ := (1 + ρ_star) / 2
  have hρm_gt : ρ_star < ρ_mid := by dsimp only [ρ_mid]; linarith
  have hρm_lt1 : ρ_mid < 1 := by dsimp only [ρ_mid]; linarith
  have hρm_pos : 0 < ρ_mid := hρs_pos.trans hρm_gt
  let D_mid : EmbeddedDisc2D := D_ext.rescale hρm_pos hρm_lt1.le
  have hDmid_sub_ext : D_mid.disc ⊆ D_ext.disc := D_ext.rescale_disc_subset hρm_pos hρm_lt1.le
  let S_ok : Set (Euc 2) :=
    {u : Euc 2 | u ∈ OpenD2 ∧ (∀ j, u ∉ (D_dp j).disc) ∧
      discCoreMap4D (Qv.Q.S.whitney l) u ∉ C.scaledEmbed '' sub24NeckNarrowModelShell}
  -- Any `u ∈ OpenD2 \ D_mid.disc` avoids `C '' sub24NeckNarrowModelShell`.
  have hout_not_nar : ∀ {u : Euc 2}, u ∈ OpenD2 → u ∉ D_mid.disc →
      discCoreMap4D (Qv.Q.S.whitney l) u ∉ C.scaledEmbed '' sub24NeckNarrowModelShell := by
    intro u hu huNot ⟨z, hzN, hzEq⟩
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
    have hz2 : z ∈ Metric.closedBall (0 : Euc4) 2 :=
      Metric.ball_subset_closedBall (sub24NeckNarrowModelShell_sub_ball2 hzN)
    have hrho_z : cliffRhoSq z ≤ r_ext ^ 2 := hzN.1.1.trans (by nlinarith [cliffR0_pos])
    have huExt : u ∈ D_ext.disc :=
      hOwn ⟨u, hu_cl⟩ z hz2 hrho_z ((discCoreMap4D_eq_core _ ⟨u, hu_cl⟩).symm.trans hzEq.symm)
    rcases huExt with ⟨v, hv, rfl⟩
    have hpar := hParam v hv
    have hqp := sub24NeckQuarterPt_props hr0 hle ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))
    have hzv : z = sub24NeckQuarterPt r_ext v := hC_inj4
      (Metric.closedBall_subset_closedBall (by norm_num) hz2)
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hqp.2.1))
      (hzEq.trans hpar)
    have hv_le_star : ‖v‖ ≤ ρ_star := by
      have hsq : r_ext ^ 2 * ‖v‖ ^ 2 ≤ cliffR0 ^ 2 := by rw [← hqp.2.2, ← hzv]; exact hzN.1.1
      have hsq' : ‖v‖ ^ 2 ≤ ρ_star ^ 2 := by
        dsimp only [ρ_star]; rw [div_pow, le_div_iff₀ (sq_pos_of_pos hr0)]; linarith
      nlinarith [norm_nonneg v, hρs_pos]
    refine huNot ⟨ρ_mid⁻¹ • v, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρm_pos.le),
        inv_mul_le_iff₀ hρm_pos]
      linarith
    · change D_ext.φ (ρ_mid • (ρ_mid⁻¹ • v)) = D_ext.φ v
      rw [smul_smul, mul_inv_cancel₀ hρm_pos.ne', one_smul]
  -- Escape lemma: any `u ∈ S_ok` connects by a path in `S_ok` to some `u' ∈ S_ok` with `u' ∉ D_mid.disc`.
  have hescape : ∀ u : S_ok, ∃ u' : S_ok, u'.1 ∉ D_mid.disc ∧ Nonempty (Path u u') := by
    intro u
    by_cases huM : u.1 ∈ D_mid.disc
    · rcases hDmid_sub_ext huM with ⟨v, hv, hvu⟩
      have hnotN : sub24NeckQuarterPt r_ext v ∉ sub24NeckNarrowModelShell := fun hN =>
        u.2.2.2 (by rw [← hvu, hParam v hv]; exact ⟨_, hN, rfl⟩)
      obtain ⟨w, hw1, hseg⟩ := sub24Neck_linear_escape_narrowShell hgt hle (mem_closedBall_zero_iff.mp hv) hnotN
      let seg : unitInterval → Euc 2 := fun t => (1 - (t : ℝ)) • v + (t : ℝ) • w
      have hseg_cl : ∀ t : unitInterval, seg t ∈ Metric.closedBall (0 : Euc 2) 1 :=
        fun t => mem_closedBall_zero_iff.mpr (hseg t t.2).1
      have hseg_ok : ∀ t : unitInterval, D_ext.φ (seg t) ∈ S_ok := fun t => by
        have hmemD : D_ext.φ (seg t) ∈ D_ext.disc := ⟨seg t, hseg_cl t, rfl⟩
        refine ⟨hD_sub hmemD, fun j hdp => Set.disjoint_left.mp (hDp_ext j) hdp hmemD, ?_⟩
        rw [hParam (seg t) (hseg_cl t)]
        rintro ⟨z, hzN, hzEq⟩
        have hqp := sub24NeckQuarterPt_props hr0 hle ((hseg t t.2).1.trans (by norm_num))
        have hzeq := hC_inj4
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (sub24NeckNarrowModelShell_sub_ball2 hzN)))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hqp.2.1)) hzEq
        exact (hseg t t.2).2 (hzeq ▸ hzN)
      let u' : S_ok := ⟨D_ext.φ w, by simpa [seg] using hseg_ok 1⟩
      have hu'_not : u'.1 ∉ D_mid.disc := by
        rintro ⟨y, hy, hyEq⟩
        have hy2 : ρ_mid • y ∈ Metric.ball (0 : Euc 2) 2 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρm_pos.le]
          nlinarith [mem_closedBall_zero_iff.mp hy, norm_nonneg y]
        have hw2 : w ∈ Metric.ball (0 : Euc 2) 2 := by rw [mem_ball_zero_iff, hw1]; norm_num
        have hwy : ρ_mid • y = w := by
          have hinv : D_ext.φ_inv (D_ext.φ (ρ_mid • y)) = D_ext.φ_inv (D_ext.φ w) :=
            congrArg D_ext.φ_inv hyEq
          rwa [D_ext.left_inv _ hy2, D_ext.left_inv _ hw2] at hinv
        have hn : ‖ρ_mid • y‖ ≤ ρ_mid := by
          rw [norm_smul, Real.norm_of_nonneg hρm_pos.le]
          nlinarith [mem_closedBall_zero_iff.mp hy, norm_nonneg y]
        rw [hwy, hw1] at hn; linarith
      have hseg_cont : Continuous (fun t : unitInterval => D_ext.φ (seg t)) :=
        D_ext.cd_φ.continuousOn.comp_continuous
          (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))
          (fun t => Metric.closedBall_subset_ball (by norm_num) (hseg_cl t))
      refine ⟨u', hu'_not, ⟨{
        toFun := fun t => ⟨D_ext.φ (seg t), hseg_ok t⟩
        continuous_toFun := hseg_cont.subtype_mk hseg_ok
        source' := Subtype.ext (by simp [seg, hvu])
        target' := Subtype.ext (by simp [seg, u'])
      }⟩⟩
    · exact ⟨u, huM, ⟨Path.refl u⟩⟩
  let aS : S_ok := ⟨a, ha, ha_dp, ha_nar⟩
  let bS : S_ok := ⟨b, hb, hb_dp, hb_nar⟩
  obtain ⟨a', ha'_not, ⟨γa⟩⟩ := hescape aS
  obtain ⟨b', hb'_not, ⟨γb⟩⟩ := hescape bS
  -- Connect `a'` and `b'` outside `D_mid.disc ∪ ⋃ j, (D_dp j).disc`.
  have hmid : Nonempty (Path a' b') := by
    by_cases heq : a'.1 = b'.1
    · exact ⟨(Subtype.ext heq : a' = b') ▸ Path.refl a'⟩
    · let D_all : Fin (N + 1) → EmbeddedDisc2D := Fin.cons D_mid D_dp
      have hDall_sub : ∀ k, (D_all k).disc ⊆ OpenD2 := Fin.cases (hDmid_sub_ext.trans hD_sub) hDp_sub
      have hDall_pw : Pairwise fun k₁ k₂ => Disjoint (D_all k₁).disc (D_all k₂).disc := by
        intro k₁ k₂
        refine Fin.cases ?_ (fun j₁ => ?_) k₁ <;> refine Fin.cases ?_ (fun j₂ => ?_) k₂ <;> intro hne
        · exact (hne rfl).elim
        · exact ((hDp_ext j₂).mono_right hDmid_sub_ext).symm
        · exact (hDp_ext j₁).mono_right hDmid_sub_ext
        · exact hDp_pw (fun h => hne (congrArg Fin.succ h))
      have hDall_ab : ∀ k, a'.1 ∉ (D_all k).disc ∧ b'.1 ∉ (D_all k).disc :=
        Fin.cases ⟨ha'_not, hb'_not⟩ (fun j => ⟨a'.2.2.1 j, b'.2.2.1 j⟩)
      obtain ⟨Ψ, y_arc, δ, hδ0, _, _, _, hΨa, hΨb, hΨbox⟩ :=
        exists_arc_avoiding_disjoint_closedDiscs_openD2 a'.1 b'.1 heq a'.2.1 b'.2.1
          Set.finite_empty (Set.notMem_empty _) (Set.notMem_empty _)
          D_all hDall_sub hDall_pw hDall_ab (fun _ => Set.disjoint_empty _)
      let segM : unitInterval → Euc 2 := fun t => WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * (t : ℝ), y_arc]
      have hsegM_ok : ∀ t : unitInterval, Ψ (segM t) ∈ S_ok := fun t => by
        have hbox := hΨbox (segM t)
          (by change |-(1 / 4 : ℝ) + (1 / 2 : ℝ) * (t : ℝ)| ≤ 1 / 4 + δ
              rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2, hδ0])
          (by change |y_arc - y_arc| ≤ δ; rw [sub_self, abs_zero]; exact hδ0.le)
        refine ⟨hbox.1, fun j => hbox.2.2 j.succ, hout_not_nar hbox.1 (hbox.2.2 0)⟩
      have hsegM_cont : Continuous (fun t : unitInterval => Ψ (segM t)) :=
        Ψ.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const.add (continuous_const.mul continuous_subtype_val)
          · exact continuous_const))
      exact ⟨{
        toFun := fun t => ⟨Ψ (segM t), hsegM_ok t⟩
        continuous_toFun := hsegM_cont.subtype_mk hsegM_ok
        source' := Subtype.ext (by
          change Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * 0, y_arc]) = a'.1
          simpa using hΨa)
        target' := Subtype.ext (by
          change Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ) + (1 / 2 : ℝ) * 1, y_arc]) = b'.1
          have h1 : -(1 / 4 : ℝ) + (1 / 2 : ℝ) * 1 = 1 / 4 := by norm_num
          rw [h1]; exact hΨb)
      }⟩
  obtain ⟨γm⟩ := hmid
  let γtot : Path aS bS := (γa.trans γm).trans γb.symm
  exact ⟨⟨fun t => (γtot t).1, continuous_subtype_val.comp γtot.continuous⟩,
    congrArg Subtype.val γtot.source, congrArg Subtype.val γtot.target,
    fun t => (γtot t).2⟩

end CleanDiscPaths

#print axioms sub24Neck_chart_polarPush_clear_mid
#print axioms sub24Neck_linear_escape_narrowShell
#print axioms sub24Neck_exists_clean_path_openD2

end Poincare4DModern.Core
