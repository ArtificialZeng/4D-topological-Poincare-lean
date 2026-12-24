import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00B2_ConstInnerThin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00C1: Shifted Graph Pullback
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00C1_ShiftedGraphPullback4D`)

Self-contained smooth local inverse & shifted-neck graph pullback engine:
1. `s31s_localChartPush_joint_contMDiff`: joint `ContMDiffOn ∞` of
   `(δ, z) ↦ s31sLocalChartPush C χ δ (F₀ z)` on `Ioo (-1/32) (1/32) ×ˢ U_F0`.
2. `s31s_exists_open_localInv`: global smooth inverse `F₀_inv : M → Euc4` on the open image
   `F₀ '' U` of any injective regular `ContMDiffOn ∞` map `F₀ : Euc4 → M` on open `U`.
3. `s31s_exists_shifted_baseGraph_thresh`: given any regular injective `F₀` on open
   `U_F0 ⊇ A_ret × closedBall 0 (1 + 2 * ε_1)` straightening compact `S_neck` to `{u = x₀}`,
   produces `δ_graph > 0` such that for every `δ ∈ [0, δ_graph]` there is a global
   `V_δ : SmoothEucDiffeo 2` and globally `C^∞` `a_δ : Euc 2 → Euc 2` (`‖a_δ v - x₀‖ ≤ r_lim`)
   characterizing `F₀ (u, v) ∈ Ψ_δ '' S_neck ↔ u = a_δ v` on `A_ret × closedBall 0 (1 + ε_1)`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section S31SShiftedGraphPullback

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Joint `C^∞` smoothness of `(δ, z) ↦ s31sLocalChartPush C χ δ (F₀ z)` on
`Ioo (-1/32) (1/32) ×ˢ U_F0`. -/
lemma s31s_localChartPush_joint_contMDiff
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    {F₀ : Euc4 → M} {U_F0 : Set Euc4} (hU_open : IsOpen U_F0)
    (hF0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ U_F0) :
    ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun p : ℝ × Euc4 => s31sLocalChartPush C χ p.1 (F₀ p.2))
      (Set.Ioo (-(1 / 32 : ℝ)) (1 / 32) ×ˢ U_F0) := by
  intro ⟨δ₀, z₀⟩ ⟨hδ₀, hz₀⟩
  have hK3_cl : IsClosed (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :=
    ((isCompact_closedBall (0 : Euc4) 3).image_of_continuousOn
      (C.scaledEmbed_continuousOn (by nlinarith [C.scale_pos] : 3 * C.scale ≤ C.radius))).isClosed
  have hU4_open : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) :=
    v0Chart_isOpen_scaledEmbed_ball C (by norm_num) hR.le
  have hU4_sub : C.scaledEmbed '' Metric.ball (0 : Euc4) 4 ⊆ C.imgOpenBall := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨C.scaledAffine w, ?_, rfl⟩
    rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    nlinarith [mem_ball_zero_iff.mp hw, C.scale_pos]
  by_cases hx : F₀ z₀ ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  · have hF0_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ z₀ := hF0_cd.contMDiffAt (hU_open.mem_nhds hz₀)
    have hZ_open : IsOpen (U_F0 ∩ F₀ ⁻¹' (C.scaledEmbed '' Metric.ball (0 : Euc4) 4)) :=
      hF0_cd.continuousOn.isOpen_inter_preimage hU_open hU4_open
    let uF0 : Euc4 → Euc4 := fun z => v0ChartUnscale C (F₀ z)
    have hUn_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ uF0 z₀ := by
      have hxs : F₀ z₀ ∈ C.e.source := by
        rcases hU4_sub hx with ⟨y, hy, hyEq⟩
        rw [← hyEq]
        exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall hy))
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (F₀ z₀) :=
        contMDiffAt_of_mem_maximalAtlas C.e_mem_atlas hxs
      have haff : ContDiff ℝ ∞ (fun y : Euc4 => C.scale⁻¹ • (y - C.center)) :=
        (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
      exact haff.contMDiff.contMDiffAt.comp z₀ (he_at.comp z₀ hF0_at)
    have hUn_cd : ContDiffAt ℝ ∞ uF0 z₀ := contMDiffAt_iff_contDiffAt.mp hUn_sm
    have hsc_cd : ContDiff ℝ ∞ (fun q : ℝ × Euc4 => s31sLocalScale1 χ q.1 q.2) :=
      contDiff_snd.add (contDiff_fst.smul ((hχ_cd.comp contDiff_snd).smul (contDiff_v0Pert.comp contDiff_snd)))
    have hUn_snd : ContDiffAt ℝ ∞ (fun p : ℝ × Euc4 => uF0 p.2) (δ₀, z₀) :=
      hUn_cd.comp (g := uF0) (f := Prod.snd) (δ₀, z₀) contDiffAt_snd
    have hArg_cd : ContDiffAt ℝ ∞
        (fun p : ℝ × Euc4 => s31sLocalScale1 χ p.1 (uF0 p.2)) (δ₀, z₀) :=
      (hsc_cd.contDiffAt (x := (δ₀, uF0 z₀))).comp (f := fun p : ℝ × Euc4 => (p.1, uF0 p.2))
        (δ₀, z₀) (contDiffAt_fst.prodMk hUn_snd)
    have hArg_sm : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
        (fun p : ℝ × Euc4 => s31sLocalScale1 χ p.1 (uF0 p.2)) (δ₀, z₀) := hArg_cd.contMDiffAt
    have hw_b4 : s31sLocalScale1 χ δ₀ (uF0 z₀) ∈ Metric.ball (0 : Euc4) 4 := by
      rcases hx with ⟨w, hw, hwEq⟩
      have hun_eq : uF0 z₀ = w := by
        change v0ChartUnscale C (F₀ z₀) = w
        rw [← hwEq]; exact v0ChartUnscale_scaledEmbed C hR.le (Metric.ball_subset_closedBall hw)
      rw [hun_eq, mem_ball_zero_iff]
      by_cases hw3 : 3 ≤ ‖w‖
      · rw [s31sLocalScale1, v0Pert_eq_zero_of_ge3 hw3, smul_zero, smul_zero, add_zero]
        exact mem_ball_zero_iff.mp hw
      · push Not at hw3
        have h1 := s31sLocalScale1_fst χ δ₀ w
        have h2 := s31sLocalScale1_snd χ δ₀ w
        have hb := v0BumpSq_bounds (‖w‖ ^ 2); have hc := hχ_bd w
        have hcoef : |1 - δ₀ * χ w * v0BumpSq (‖w‖ ^ 2)| ≤ 33 / 32 := by
          have hd : |δ₀| < 1 / 32 := abs_lt.mpr hδ₀
          have hmul : |δ₀ * χ w * v0BumpSq (‖w‖ ^ 2)| ≤ 1 / 32 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg hb.1]
            have h1 : |δ₀| * χ w ≤ 1 / 32 := by nlinarith
            nlinarith
          rw [abs_le]; constructor <;> linarith [(abs_le.mp hmul).1, (abs_le.mp hmul).2]
        have hsq : ‖s31sLocalScale1 χ δ₀ w‖ ^ 2 < 16 := by
          rw [v0_euc4_norm_sq_split, h1, h2, norm_smul, Real.norm_eq_abs, mul_pow]
          have hcsq : |1 - δ₀ * χ w * v0BumpSq (‖w‖ ^ 2)| ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by
            nlinarith [abs_nonneg (1 - δ₀ * χ w * v0BumpSq (‖w‖ ^ 2))]
          have hwsq : ‖euc4FstCLM w‖ ^ 2 + ‖euc4SndCLM w‖ ^ 2 < 9 := by
            rw [← v0_euc4_norm_sq_split]; nlinarith [norm_nonneg w]
          nlinarith [sq_nonneg ‖euc4FstCLM w‖, sq_nonneg ‖euc4SndCLM w‖]
        nlinarith [norm_nonneg (s31sLocalScale1 χ δ₀ w)]
    have hse_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed
        (s31sLocalScale1 χ δ₀ (uF0 z₀)) :=
      (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hw_b4)
    have hComp_sm : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
        (C.scaledEmbed ∘ fun p : ℝ × Euc4 => s31sLocalScale1 χ p.1 (uF0 p.2)) (δ₀, z₀) :=
      hse_sm.comp (δ₀, z₀) hArg_sm
    refine (hComp_sm.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(isOpen_univ.prod hZ_open).mem_nhds ⟨trivial, ⟨hz₀, hx⟩⟩] with p hp
    simp only [s31sLocalChartPush, hU4_sub hp.2.2, ↓reduceIte]; rfl
  · have hZ_open : IsOpen (U_F0 ∩ F₀ ⁻¹' (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3)ᶜ) :=
      hF0_cd.continuousOn.isOpen_inter_preimage hU_open hK3_cl.isOpen_compl
    have hnx : F₀ z₀ ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
      hx (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4)) h3)
    have hF0_snd : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun p : ℝ × Euc4 => F₀ p.2) (δ₀, z₀) :=
      (hF0_cd.contMDiffAt (hU_open.mem_nhds hz₀)).comp (δ₀, z₀) contDiff_snd.contMDiff.contMDiffAt
    refine (hF0_snd.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(isOpen_univ.prod hZ_open).mem_nhds ⟨trivial, ⟨hz₀, hnx⟩⟩] with p hp
    exact s31sLocalChartPush_eq_self_outside C χ p.1 hp.2.2

/-- Smooth inverse `F₀_inv` on the open image `F₀ '' U` of an injective regular `F₀ : Euc4 → M`. -/
lemma s31s_exists_open_localInv
    {F₀ : Euc4 → M} {U : Set Euc4} (hU_open : IsOpen U)
    (hF0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ U)
    (hF0_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z))
    (hF0_inj : Set.InjOn F₀ U) :
    ∃ F_inv : M → Euc4,
      IsOpen (F₀ '' U) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F₀ '' U) ∧
      (∀ z ∈ U, F_inv (F₀ z) = z) ∧
      (∀ x ∈ F₀ '' U, F₀ (F_inv x) = x) := by
  classical
  let F_inv : M → Euc4 := fun x => if hx : x ∈ F₀ '' U then Classical.choose hx else 0
  have hleft (z : Euc4) (hz : z ∈ U) : F_inv (F₀ z) = z := by
    have hm : F₀ z ∈ F₀ '' U := ⟨z, hz, rfl⟩
    simp only [F_inv, hm, ↓reduceDIte]
    exact hF0_inj (Classical.choose_spec hm).1 hz (Classical.choose_spec hm).2
  have hright (x : M) (hx : x ∈ F₀ '' U) : F₀ (F_inv x) = x := by
    simp only [F_inv, hx, ↓reduceDIte]; exact (Classical.choose_spec hx).2
  have hLoc (z₀ : Euc4) (hz₀ : z₀ ∈ U) :
      ∃ W : Set M, IsOpen W ∧ F₀ z₀ ∈ W ∧ W ⊆ F₀ '' U ∧
        ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_inv (F₀ z₀) := by
    let e := chartAt Euc4 (F₀ z₀)
    let g : Euc4 → Euc4 := e ∘ F₀
    have hF0_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ z₀ := hF0_cd.contMDiffAt (hU_open.mem_nhds hz₀)
    have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F₀ z₀) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hg_cd : ContDiffAt ℝ ∞ g z₀ := contMDiffAt_iff_contDiffAt.mp (he_at.comp z₀ hF0_at)
    let L : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ g z₀).toLinearMap (hF0_bij z₀ hz₀)).toContinuousLinearEquiv
    have hL_fd : HasFDerivAt g (L : Euc4 →L[ℝ] Euc4) z₀ := by
      have hL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ g z₀ := ContinuousLinearMap.ext fun _ => rfl
      rw [hL]; exact (hg_cd.differentiableAt (by simp)).hasFDerivAt
    let hPh := hg_cd.toOpenPartialHomeomorph g hL_fd (by simp)
    have hsrc : z₀ ∈ hPh.source := hg_cd.mem_toOpenPartialHomeomorph_source hL_fd (by simp)
    have hPh_coe : ∀ x, hPh x = g x := fun x => congrFun (hg_cd.toOpenPartialHomeomorph_coe hL_fd (by simp)) x
    have hsymm_cd : ContDiffAt ℝ ∞ hPh.symm (g z₀) := hg_cd.to_localInverse hL_fd (by simp)
    let V0 : Set Euc4 := hPh.source ∩ (U ∩ F₀ ⁻¹' e.source)
    have hV0_open : IsOpen V0 :=
      hPh.open_source.inter (hF0_cd.continuousOn.isOpen_inter_preimage hU_open e.open_source)
    have hz0_V0 : z₀ ∈ V0 := ⟨hsrc, hz₀, mem_chart_source Euc4 _⟩
    let W0 : Set Euc4 := hPh.target ∩ hPh.symm ⁻¹' V0
    have hW0_open : IsOpen W0 := hPh.continuousOn_symm.isOpen_inter_preimage hPh.open_target hV0_open
    have hgz0_W0 : e (F₀ z₀) ∈ W0 :=
      ⟨by change g z₀ ∈ hPh.target; rw [← hPh_coe z₀]; exact hPh.map_source hsrc,
       by change hPh.symm (g z₀) ∈ V0; rw [← hPh_coe z₀, hPh.left_inv hsrc]; exact hz0_V0⟩
    let W : Set M := e.source ∩ e ⁻¹' W0
    have hW_open : IsOpen W := e.continuousOn.isOpen_inter_preimage e.open_source hW0_open
    have hW_mem : F₀ z₀ ∈ W := ⟨mem_chart_source Euc4 _, hgz0_W0⟩
    have hW_sub : W ⊆ F₀ '' U := by
      rintro y ⟨hy_src, hy_W0⟩
      let z' := hPh.symm (e y)
      have hz'_V0 : z' ∈ V0 := hy_W0.2
      have hgz' : g z' = e y := (hPh_coe z').symm.trans (hPh.right_inv hy_W0.1)
      exact ⟨z', hz'_V0.2.1, e.injOn hz'_V0.2.2 hy_src hgz'⟩
    have hEv_W : F_inv =ᶠ[𝓝 (F₀ z₀)] (hPh.symm ∘ e) := by
      filter_upwards [hW_open.mem_nhds hW_mem] with y ⟨hy_src, hy_W0⟩
      let z' := hPh.symm (e y)
      have hz'_V0 : z' ∈ V0 := hy_W0.2
      have hy_eq : F₀ z' = y := e.injOn hz'_V0.2.2 hy_src ((hPh_coe z').symm.trans (hPh.right_inv hy_W0.1))
      change F_inv y = hPh.symm (e y)
      rw [← hy_eq, hleft z' hz'_V0.2.1]
      change z' = hPh.symm (g z')
      rw [← hPh_coe z', hPh.left_inv hz'_V0.1]
    have hsm_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (hPh.symm ∘ e) (F₀ z₀) :=
      hsymm_cd.contMDiffAt.comp (F₀ z₀) he_at
    exact ⟨W, hW_open, hW_mem, hW_sub, hsm_at.congr_of_eventuallyEq hEv_W⟩
  refine ⟨F_inv, isOpen_iff_mem_nhds.mpr fun x hx => ?_, fun x hx => ?_, hleft, hright⟩
  · rcases hx with ⟨z₀, hz₀, rfl⟩
    obtain ⟨W, hW_open, hmem, hsub, _⟩ := hLoc z₀ hz₀
    exact Filter.mem_of_superset (hW_open.mem_nhds hmem) hsub
  · rcases hx with ⟨z₀, hz₀, rfl⟩
    obtain ⟨_, _, _, _, hsm⟩ := hLoc z₀ hz₀
    exact hsm.contMDiffWithinAt

/-- Pure Euclidean 1-parameter graph-reparametrization engine (no ambient manifold in context). -/
private lemma s31s_shifted_pullback_tube_diffeo
    {P_map : ℝ × Euc 2 → Euc4} {x₀ : Euc 2} {δ_1 r_lim ε_1 : ℝ}
    (hδ1_pos : 0 < δ_1) (hrlim0 : 0 < r_lim) (hε1_pos : 0 < ε_1)
    (hP_cd : ContDiffOn ℝ ∞ P_map (Set.Ioo (-δ_1) δ_1 ×ˢ Metric.ball (0 : Euc 2) (1 + 2 * ε_1)))
    (hP_zero : ∀ w : Euc 2, ‖w‖ ≤ 1 + 2 * ε_1 → P_map (0, w) = euc2ProdToEuc4 (x₀, w)) :
    ∃ δ_2 : ℝ, 0 < δ_2 ∧ δ_2 < δ_1 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ_2 →
        ∃ (V_δ : SmoothEucDiffeo 2) (a_δ : Euc 2 → Euc 2),
          ContDiff ℝ ∞ a_δ ∧
          (∀ v : Euc 2, ‖a_δ v - x₀‖ ≤ r_lim) ∧
          (∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 → ‖V_δ.toEquiv.symm v‖ ≤ 1 + (3 / 2) * ε_1) ∧
          (∀ w : Euc 2, ‖w‖ ≤ 1 + (3 / 2) * ε_1 →
            P_map (δ, w) = euc2ProdToEuc4 (a_δ (V_δ.toEquiv w), V_δ.toEquiv w)) := by
  let R_a : ℝ := 1 + (3 / 2) * ε_1
  let R_b : ℝ := 1 + (7 / 4) * ε_1
  have hRa_pos : 0 < R_a := by dsimp only [R_a]; linarith only [hε1_pos]
  have hRb_pos : 0 < R_b := by dsimp only [R_b]; linarith only [hε1_pos]
  have hRa_lt_Rb : R_a < R_b := by dsimp only [R_a, R_b]; linarith only [hε1_pos]
  have hDen_pos : 0 < R_b ^ 2 - R_a ^ 2 := by nlinarith only [hRa_pos, hRb_pos, hRa_lt_Rb]
  let β : Euc 2 → ℝ := fun w => Real.smoothTransition ((R_b ^ 2 - ‖w‖ ^ 2) / (R_b ^ 2 - R_a ^ 2))
  have hβ_cd : ContDiff ℝ ∞ β := by
    have hnsq : ContDiff ℝ ∞ (fun w : Euc 2 => ‖w‖ ^ 2) := by
      have heq : (fun w : Euc 2 => ‖w‖ ^ 2) = fun w => ∑ i : Fin 2, (w i) ^ 2 := by
        funext w; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]; exact ContDiff.sum fun i _ => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow 2
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)
  have hβ_one (w : Euc 2) (hw : ‖w‖ ≤ R_a) : β w = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hDen_pos]; nlinarith only [hw, hRa_pos, norm_nonneg w])
  have hβ_zero (w : Euc 2) (hw : R_b ≤ ‖w‖) : β w = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [hw, hRb_pos, norm_nonneg w]) hDen_pos.le)
  let U0 : Set (ℝ × Euc 2) := Set.Ioo (-δ_1) δ_1 ×ˢ Metric.ball (0 : Euc 2) (1 + 2 * ε_1)
  have hU0_open : IsOpen U0 := isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨hV_raw, hhV_def⟩ : ∃ f : ℝ × Euc 2 → Euc 2,
      f = fun p => β p.2 • (euc4SndCLM (P_map p) - p.2) := ⟨_, rfl⟩
  obtain ⟨hU_raw, hhU_def⟩ : ∃ f : ℝ × Euc 2 → Euc 2,
      f = fun p => β p.2 • (euc4FstCLM (P_map p) - x₀) := ⟨_, rfl⟩
  have hhV_cd : ContDiffOn ℝ ∞ hV_raw U0 := by
    rw [hhV_def]
    exact (hβ_cd.comp contDiff_snd).contDiffOn.smul ((euc4SndCLM.contDiff.comp_contDiffOn hP_cd).sub contDiff_snd.contDiffOn)
  have hhU_cd : ContDiffOn ℝ ∞ hU_raw U0 := by
    rw [hhU_def]
    exact (hβ_cd.comp contDiff_snd).contDiffOn.smul ((euc4FstCLM.contDiff.comp_contDiffOn hP_cd).sub contDiff_const.contDiffOn)
  let g_V (t : ℝ) (w : Euc 2) : Euc 2 := if ‖w‖ < 1 + 2 * ε_1 then hV_raw (t, w) else 0
  let g_U (t : ℝ) (w : Euc 2) : Euc 2 := if ‖w‖ < 1 + 2 * ε_1 then hU_raw (t, w) else 0
  have hgV_cd (t : ℝ) (ht : t ∈ Set.Ioo (-δ_1) δ_1) : ContDiff ℝ ∞ (g_V t) := by
    rw [contDiff_iff_contDiffAt]; intro w
    by_cases hw : ‖w‖ < 1 + 2 * ε_1
    · have h1 : ContDiffAt ℝ ∞ hV_raw (t, w) := hhV_cd.contDiffAt (hU0_open.mem_nhds ⟨ht, mem_ball_zero_iff.mpr hw⟩)
      have h2 : ContDiffAt ℝ ∞ (fun y : Euc 2 => hV_raw (t, y)) w :=
        h1.comp (f := fun y : Euc 2 => (t, y)) w (contDiffAt_const.prodMk contDiffAt_id)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with y hy
      simp only [g_V, hy, ↓reduceIte]
    · refine (contDiffAt_const (c := (0 : Euc 2))).congr_of_eventuallyEq ?_
      have hgt : R_b < ‖w‖ := by dsimp only [R_b]; linarith only [not_lt.mp hw, hε1_pos]
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      by_cases hy' : ‖y‖ < 1 + 2 * ε_1
      · simp only [g_V, hy', ↓reduceIte]; rw [hhV_def]; simp [hβ_zero y hy.le]
      · simp only [g_V, hy', ↓reduceIte]
  have hgU_cd (t : ℝ) (ht : t ∈ Set.Ioo (-δ_1) δ_1) : ContDiff ℝ ∞ (g_U t) := by
    rw [contDiff_iff_contDiffAt]; intro w
    by_cases hw : ‖w‖ < 1 + 2 * ε_1
    · have h1 : ContDiffAt ℝ ∞ hU_raw (t, w) := hhU_cd.contDiffAt (hU0_open.mem_nhds ⟨ht, mem_ball_zero_iff.mpr hw⟩)
      have h2 : ContDiffAt ℝ ∞ (fun y : Euc 2 => hU_raw (t, y)) w :=
        h1.comp (f := fun y : Euc 2 => (t, y)) w (contDiffAt_const.prodMk contDiffAt_id)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with y hy
      simp only [g_U, hy, ↓reduceIte]
    · refine (contDiffAt_const (c := (0 : Euc 2))).congr_of_eventuallyEq ?_
      have hgt : R_b < ‖w‖ := by dsimp only [R_b]; linarith only [not_lt.mp hw, hε1_pos]
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
      by_cases hy' : ‖y‖ < 1 + 2 * ε_1
      · simp only [g_U, hy', ↓reduceIte]; rw [hhU_def]; simp [hβ_zero y hy.le]
      · simp only [g_U, hy', ↓reduceIte]
  let i2 : Euc 2 →L[ℝ] ℝ × Euc 2 := ContinuousLinearMap.inr ℝ ℝ (Euc 2)
  have hfd_eq (t : ℝ) (ht : t ∈ Set.Ioo (-δ_1) δ_1) (w : Euc 2) (hw : ‖w‖ < 1 + 2 * ε_1) :
      fderiv ℝ (g_V t) w = (fderiv ℝ hV_raw (t, w)).comp i2 := by
    have hev : g_V t =ᶠ[𝓝 w] fun y => hV_raw (t, y) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with y hy
      simp only [g_V, hy, ↓reduceIte]
    rw [hev.fderiv_eq]
    have h1 : ContDiffAt ℝ ∞ hV_raw (t, w) :=
      hhV_cd.contDiffAt (hU0_open.mem_nhds (show (t, w) ∈ U0 from ⟨ht, mem_ball_zero_iff.mpr hw⟩))
    have hdiff : DifferentiableAt ℝ hV_raw (t, w) := h1.differentiableAt (by simp)
    have hinr : HasFDerivAt (fun y : Euc 2 => (t, y)) i2 w :=
      (hasFDerivAt_const t w).prodMk (hasFDerivAt_id w)
    exact (hdiff.hasFDerivAt.comp w hinr).fderiv
  have hfd_cont : ContinuousOn (fun p : ℝ × Euc 2 => ‖(fderiv ℝ hV_raw p).comp i2‖) U0 := by
    have h1 := hhV_cd.continuousOn_fderivWithin hU0_open.uniqueDiffOn (by simp)
    have h2 : ContinuousOn (fderiv ℝ hV_raw) U0 :=
      h1.congr fun p hp => (fderivWithin_of_isOpen hU0_open hp).symm
    exact (((ContinuousLinearMap.compL ℝ (Euc 2) (ℝ × Euc 2) (Euc 2)).flip i2).continuous.comp_continuousOn h2).norm
  let Ω₂ : Set (ℝ × Euc 2) :=
    U0 ∩ {p | ‖(fderiv ℝ hV_raw p).comp i2‖ < 1 / 2 ∧ ‖hV_raw p‖ < ε_1 / 4 ∧ ‖hU_raw p‖ < r_lim}
  have hΩ2_open : IsOpen Ω₂ := by
    have h1 : IsOpen (U0 ∩ (fun p => ‖(fderiv ℝ hV_raw p).comp i2‖) ⁻¹' Set.Iio (1 / 2 : ℝ)) :=
      hfd_cont.isOpen_inter_preimage hU0_open isOpen_Iio
    have h2 : IsOpen (U0 ∩ (fun p => ‖hV_raw p‖) ⁻¹' Set.Iio (ε_1 / 4)) :=
      hhV_cd.continuousOn.norm.isOpen_inter_preimage hU0_open isOpen_Iio
    have h3 : IsOpen (U0 ∩ (fun p => ‖hU_raw p‖) ⁻¹' Set.Iio r_lim) :=
      hhU_cd.continuousOn.norm.isOpen_inter_preimage hU0_open isOpen_Iio
    have hEq : Ω₂ = (U0 ∩ (fun p => ‖(fderiv ℝ hV_raw p).comp i2‖) ⁻¹' Set.Iio (1 / 2 : ℝ)) ∩
        ((U0 ∩ (fun p => ‖hV_raw p‖) ⁻¹' Set.Iio (ε_1 / 4)) ∩
         (U0 ∩ (fun p => ‖hU_raw p‖) ⁻¹' Set.Iio r_lim)) := by ext p; simp [Ω₂]; tauto
    rw [hEq]; exact h1.inter (h2.inter h3)
  have hSlice2 : ({(0 : ℝ)} : Set ℝ) ×ˢ Metric.closedBall (0 : Euc 2) R_b ⊆ Ω₂ := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩; rcases Set.mem_singleton_iff.mp ht with rfl
    have hwb : ‖w‖ < 1 + 2 * ε_1 := by
      have h1 : ‖w‖ ≤ R_b := mem_closedBall_zero_iff.mp hw; dsimp only [R_b] at h1; linarith only [h1, hε1_pos]
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ_1) δ_1 := ⟨by linarith only [hδ1_pos], hδ1_pos⟩
    have hV0_zero (y : Euc 2) (hy : ‖y‖ < 1 + 2 * ε_1) : g_V 0 y = 0 := by
      simp only [g_V, hy, ↓reduceIte]; rw [hhV_def]
      dsimp only; rw [hP_zero y hy.le]
      have hs : euc4SndCLM (euc2ProdToEuc4 (x₀, y)) = y := by ext i; fin_cases i <;> rfl
      rw [hs, sub_self, smul_zero]
    have hfd0 : (fderiv ℝ hV_raw (0, w)).comp i2 = 0 := by
      rw [← hfd_eq 0 h0_mem w hwb]
      have hev : g_V 0 =ᶠ[𝓝 w] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hwb] with y hy; exact hV0_zero y hy
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hV_val : hV_raw (0, w) = 0 := by
      have := hV0_zero w hwb; simpa only [g_V, hwb, ↓reduceIte] using this
    have hU_val : hU_raw (0, w) = 0 := by
      rw [hhU_def]; dsimp only; rw [hP_zero w hwb.le]
      have hf : euc4FstCLM (euc2ProdToEuc4 (x₀, w)) = x₀ := by ext i; fin_cases i <;> rfl
      rw [hf, sub_self, smul_zero]
    refine ⟨⟨h0_mem, mem_ball_zero_iff.mpr hwb⟩, ?_, ?_, ?_⟩
    · rw [hfd0, norm_zero]; norm_num
    · rw [hV_val, norm_zero]; linarith only [hε1_pos]
    · rw [hU_val, norm_zero]; exact hrlim0
  obtain ⟨U_δ2, _, hUδ2_open, _, h0_Uδ2, hRb_sub, hProd2⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Euc 2) R_b) hΩ2_open hSlice2
  obtain ⟨δ_2_raw, hδ2raw0, hδ2raw_sub⟩ := Metric.isOpen_iff.mp hUδ2_open 0 (h0_Uδ2 rfl)
  let δ_2 : ℝ := min (δ_1 / 2) (δ_2_raw / 2)
  have hδ2_pos : 0 < δ_2 := lt_min (half_pos hδ1_pos) (half_pos hδ2raw0)
  have hδ2_lt : δ_2 < δ_1 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1_pos)
  refine ⟨δ_2, hδ2_pos, hδ2_lt, fun δ hδ0 hδle => ?_⟩
  have hδ_lt2 : δ < δ_2_raw := lt_of_le_of_lt (hδle.trans (min_le_right _ _)) (half_lt_self hδ2raw0)
  have hδ_in1 : δ ∈ Set.Ioo (-δ_1) δ_1 := ⟨by linarith only [hδ0, hδ1_pos], lt_of_le_of_lt hδle hδ2_lt⟩
  have hδ_U2 : δ ∈ U_δ2 := hδ2raw_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hδ0]; exact hδ_lt2)
  have hmem_Ω2 (w : Euc 2) (hw : ‖w‖ ≤ R_b) : (δ, w) ∈ Ω₂ :=
    hProd2 (show (δ, w) ∈ U_δ2 ×ˢ _ from ⟨hδ_U2, hRb_sub (mem_closedBall_zero_iff.mpr hw)⟩)
  have hgv_lip (w : Euc 2) : ‖fderiv ℝ (g_V δ) w‖ ≤ 1 / 2 := by
    by_cases hw : ‖w‖ ≤ R_b
    · have hwb : ‖w‖ < 1 + 2 * ε_1 := by dsimp only [R_b] at hw; linarith only [hw, hε1_pos]
      rw [hfd_eq δ hδ_in1 w hwb]
      exact (hmem_Ω2 w hw).2.1.le
    · have hev : g_V δ =ᶠ[𝓝 w] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hw)] with y hy
        by_cases hy' : ‖y‖ < 1 + 2 * ε_1
        · simp only [g_V, hy', ↓reduceIte]; rw [hhV_def]; simp [hβ_zero y hy.le]
        · simp only [g_V, hy', ↓reduceIte]
      rw [hev.fderiv_eq, fderiv_const_apply]; norm_num
  have hgv_bd (w : Euc 2) : ‖g_V δ w‖ ≤ ε_1 / 4 := by
    by_cases hw : ‖w‖ ≤ R_b
    · have hwb : ‖w‖ < 1 + 2 * ε_1 := by dsimp only [R_b] at hw; linarith only [hw, hε1_pos]
      simp only [g_V, hwb, ↓reduceIte]
      exact (hmem_Ω2 w hw).2.2.1.le
    · have h0 : g_V δ w = 0 := by
        by_cases hw' : ‖w‖ < 1 + 2 * ε_1
        · simp only [g_V, hw', ↓reduceIte]; rw [hhV_def]; simp [hβ_zero w (not_le.mp hw).le]
        · simp only [g_V, hw', ↓reduceIte]
      rw [h0, norm_zero]; linarith only [hε1_pos]
  have hgu_bd (w : Euc 2) : ‖g_U δ w‖ ≤ r_lim := by
    by_cases hw : ‖w‖ ≤ R_b
    · have hwb : ‖w‖ < 1 + 2 * ε_1 := by dsimp only [R_b] at hw; linarith only [hw, hε1_pos]
      simp only [g_U, hwb, ↓reduceIte]
      exact (hmem_Ω2 w hw).2.2.2.le
    · have h0 : g_U δ w = 0 := by
        by_cases hw' : ‖w‖ < 1 + 2 * ε_1
        · simp only [g_U, hw', ↓reduceIte]; rw [hhU_def]; simp [hβ_zero w (not_le.mp hw).le]
        · simp only [g_U, hw', ↓reduceIte]
      rw [h0, norm_zero]; exact hrlim0.le
  let V_δ : SmoothEucDiffeo 2 := banachContractionDiffeoEuc (g_V δ) (hgV_cd δ hδ_in1) hgv_lip
  let a_δ : Euc 2 → Euc 2 := fun v => x₀ + g_U δ (V_δ.toEquiv.symm v)
  refine ⟨V_δ, a_δ, contDiff_const.add ((hgU_cd δ hδ_in1).comp V_δ.contDiff_invFun),
    fun v => by simpa [a_δ] using hgu_bd (V_δ.toEquiv.symm v), fun v hv => ?_, fun w hw => ?_⟩
  · let w := V_δ.toEquiv.symm v
    have heq : w + g_V δ w = v := V_δ.toEquiv.apply_symm_apply v
    have h1 : ‖w‖ ≤ ‖v‖ + ‖g_V δ w‖ := by
      have hsub := norm_sub_le v (g_V δ w)
      rwa [show v - g_V δ w = w by rw [← heq]; abel] at hsub
    linarith only [h1, hv, hgv_bd w, hε1_pos]
  · have hwb : ‖w‖ < 1 + 2 * ε_1 := by linarith only [hw, hε1_pos]
    have hb1 : β w = 1 := hβ_one w hw
    have hf : euc4FstCLM (P_map (δ, w)) = a_δ (V_δ.toEquiv w) := by
      dsimp only [a_δ]; rw [V_δ.toEquiv.symm_apply_apply]
      simp only [g_U, hwb, ↓reduceIte]; rw [hhU_def]
      simp only [hb1, one_smul, add_sub_cancel]
    have hs : euc4SndCLM (P_map (δ, w)) = V_δ.toEquiv w := by
      change euc4SndCLM (P_map (δ, w)) = w + g_V δ w
      simp only [g_V, hwb, ↓reduceIte]; rw [hhV_def]
      simp only [hb1, one_smul, add_sub_cancel]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (P_map (δ, w))]; congr 1
    exact Prod.ext hf hs

/-- **Shifted Base-Graph Pullback (`s31s_exists_shifted_baseGraph_thresh`)**:
Given regular injective `F₀` on open `U_F0 ⊇ A_ret × closedBall 0 (1 + 2 * ε_1)` straightening
compact `S_neck` to `{u = x₀}`, yields `δ_graph > 0` such that for every `δ ∈ [0, δ_graph]` there
exist `V_δ : SmoothEucDiffeo 2` and globally `C^∞` `a_δ : Euc 2 → Euc 2` (`‖a_δ v - x₀‖ ≤ r_lim`)
such that `F₀ (u, v) ∈ s31sLocalChartPush C χ δ '' S_neck ↔ u = a_δ v` on `A_ret × closedBall 0 (1 + ε_1)`! -/
theorem s31s_exists_shifted_baseGraph_thresh
    (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    {F₀ : Euc4 → M} {U_F0 : Set Euc4} (hU_open : IsOpen U_F0)
    (hF0_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₀ U_F0)
    (hF0_bij : ∀ z ∈ U_F0, Function.Bijective (fderiv ℝ (chartAt Euc4 (F₀ z) ∘ F₀) z))
    (hF0_inj : Set.InjOn F₀ U_F0)
    {A_ret : Set (Euc 2)} (hA_cpt : IsCompact A_ret)
    {x₀ : Euc 2} {r_box r_lim ε_1 : ℝ}
    (hrbox0 : 0 < r_box) (hrlim0 : 0 < r_lim) (hε1_pos : 0 < ε_1)
    (hBall_A : Metric.closedBall x₀ r_box ⊆ A_ret)
    (hDom_sub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)) ⊆ U_F0)
    {S_neck : Set M} (hS_cpt : IsCompact S_neck)
    (hGraph0 : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_1 →
      (F₀ (euc2ProdToEuc4 (u, v)) ∈ S_neck ↔ u = x₀)) :
    ∃ δ_graph : ℝ, 0 < δ_graph ∧ δ_graph ≤ 1 / 64 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ_graph →
        ∃ (V_δ : SmoothEucDiffeo 2) (a_δ : Euc 2 → Euc 2),
          ContDiff ℝ ∞ a_δ ∧
          (∀ v : Euc 2, ‖a_δ v - x₀‖ ≤ r_lim) ∧
          (∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 → ‖V_δ.toEquiv.symm v‖ ≤ 1 + (3 / 2) * ε_1) ∧
          (∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 →
            F₀ (euc2ProdToEuc4 (a_δ v, v)) =
              s31sLocalChartPush C χ δ (F₀ (euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v)))) ∧
          (∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_1 →
            (F₀ (euc2ProdToEuc4 (u, v)) ∈ s31sLocalChartPush C χ δ '' S_neck ↔ u = a_δ v)) := by
  classical
  obtain ⟨F_inv, hIm_open, hFinv_cd, hFinv_left, hFinv_right⟩ :=
    s31s_exists_open_localInv hU_open hF0_cd hF0_bij hF0_inj
  let K_fib : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (1 + 2 * ε_1)
  have hFib_sub (w : Euc 2) (hw : w ∈ K_fib) : euc2ProdToEuc4 (x₀, w) ∈ U_F0 :=
    hDom_sub ⟨(x₀, w), ⟨hBall_A (Metric.mem_closedBall_self hrbox0.le), hw⟩, rfl⟩
  let pushF : ℝ × Euc 2 → M := fun p => s31sLocalChartPush C χ p.1 (F₀ (euc2ProdToEuc4 (x₀, p.2)))
  have hU_fib_open : IsOpen {w : Euc 2 | euc2ProdToEuc4 (x₀, w) ∈ U_F0} :=
    hU_open.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
  have hpushF_cd : ContMDiffOn (𝓘(ℝ, ℝ × Euc 2)) (𝓘(ℝ, Euc4)) ∞ pushF
      (Set.Ioo (-(1 / 32 : ℝ)) (1 / 32) ×ˢ {w : Euc 2 | euc2ProdToEuc4 (x₀, w) ∈ U_F0}) := by
    have h1 := s31s_localChartPush_joint_contMDiff C hR hχ_cd hχ_bd hU_open hF0_cd
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => (p.1, euc2ProdToEuc4 (x₀, p.2))) :=
      contDiff_fst.prodMk (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_snd))
    exact h1.comp hmap.contMDiff.contMDiffOn fun _ hp => ⟨hp.1, hp.2⟩
  let Ω₁ : Set (ℝ × Euc 2) :=
    (Set.Ioo (-(1 / 32 : ℝ)) (1 / 32) ×ˢ {w : Euc 2 | euc2ProdToEuc4 (x₀, w) ∈ U_F0}) ∩ pushF ⁻¹' (F₀ '' U_F0)
  have hΩ1_open : IsOpen Ω₁ :=
    hpushF_cd.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod hU_fib_open) hIm_open
  have hSlice1 : ({(0 : ℝ)} : Set ℝ) ×ˢ K_fib ⊆ Ω₁ := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩; rcases Set.mem_singleton_iff.mp ht with rfl
    refine ⟨⟨⟨by norm_num, by norm_num⟩, hFib_sub w hw⟩, ?_⟩
    change s31sLocalChartPush C χ 0 (F₀ (euc2ProdToEuc4 (x₀, w))) ∈ F₀ '' U_F0
    rw [s31sLocalChartPush_zero]; exact ⟨_, hFib_sub w hw, rfl⟩
  obtain ⟨U_δ1, _, hUδ1_open, _, h0_Uδ1, hKfib_sub, hProd1⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) hΩ1_open hSlice1
  obtain ⟨δ_1_raw, hδ1raw0, hδ1raw_sub⟩ := Metric.isOpen_iff.mp hUδ1_open 0 (h0_Uδ1 rfl)
  let δ_1 : ℝ := min (1 / 64) (δ_1_raw / 2)
  have hδ1_pos : 0 < δ_1 := lt_min (by norm_num) (half_pos hδ1raw0)
  have hδ1_sub : Set.Ioo (-δ_1) δ_1 ×ˢ K_fib ⊆ Ω₁ := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    have hle : δ_1 ≤ δ_1_raw / 2 := min_le_right _ _
    have ht_ball : t ∈ Metric.ball (0 : ℝ) δ_1_raw := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith only [ht.1, hle, hδ1raw0], by linarith only [ht.2, hle, hδ1raw0]⟩
    exact hProd1 ⟨hδ1raw_sub ht_ball, hKfib_sub hw⟩
  let P_map : ℝ × Euc 2 → Euc4 := fun p => F_inv (pushF p)
  have hP_cd : ContDiffOn ℝ ∞ P_map (Set.Ioo (-δ_1) δ_1 ×ˢ Metric.ball (0 : Euc 2) (1 + 2 * ε_1)) := by
    have hmd : ContMDiffOn (𝓘(ℝ, ℝ × Euc 2)) (𝓘(ℝ, Euc4)) ∞ P_map Ω₁ :=
      hFinv_cd.comp (hpushF_cd.mono Set.inter_subset_left) Set.inter_subset_right
    exact (contMDiffOn_iff_contDiffOn.mp hmd).mono fun p hp =>
      hδ1_sub ⟨hp.1, Metric.ball_subset_closedBall hp.2⟩
  have hP_zero (w : Euc 2) (hw : ‖w‖ ≤ 1 + 2 * ε_1) : P_map (0, w) = euc2ProdToEuc4 (x₀, w) := by
    change F_inv (s31sLocalChartPush C χ 0 (F₀ (euc2ProdToEuc4 (x₀, w)))) = _
    rw [s31sLocalChartPush_zero, hFinv_left _ (hFib_sub w (mem_closedBall_zero_iff.mpr hw))]
  obtain ⟨δ_2, hδ2_pos, hδ2_lt, hTube⟩ :=
    s31s_shifted_pullback_tube_diffeo hδ1_pos hrlim0 hε1_pos hP_cd hP_zero
  -- Far-neck separation for the `(→)` uniqueness direction:
  let U_near : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball x₀ r_box ×ˢ Metric.ball (0 : Euc 2) (1 + (5 / 4) * ε_1))
  have hUnear_sub : U_near ⊆ U_F0 := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact hDom_sub ⟨(u, w), ⟨hBall_A (Metric.ball_subset_closedBall hu),
      mem_closedBall_zero_iff.mpr (by linarith only [mem_ball_zero_iff.mp hw, hε1_pos])⟩, rfl⟩
  have hUnear_open : IsOpen U_near := by
    have heq : U_near = euc4ToEuc2Prod ⁻¹' (Metric.ball x₀ r_box ×ˢ Metric.ball (0 : Euc 2) (1 + (5 / 4) * ε_1)) := by
      ext z; constructor
      · rintro ⟨⟨u, w⟩, hmem, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hmem
      · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [heq]; exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage continuous_euc4ToEuc2Prod
  have hF0_Unear_open : IsOpen (F₀ '' U_near) :=
    (s31s_exists_open_localInv hUnear_open (hF0_cd.mono hUnear_sub)
      (fun z hz => hF0_bij z (hUnear_sub hz)) (hF0_inj.mono hUnear_sub)).choose_spec.1
  let K_far : Set M := S_neck \ (F₀ '' U_near)
  have hKfar_cpt : IsCompact K_far := hS_cpt.diff hF0_Unear_open
  let K_box : Set M := F₀ '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε_1)))
  have hKbox_sub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε_1)) ⊆ U_F0 :=
    (Set.image_mono (Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (by linarith only [hε1_pos])))).trans hDom_sub
  have hKbox_cl : IsClosed K_box :=
    (((hA_cpt.prod (isCompact_closedBall _ _)).image continuous_euc2ProdToEuc4).image_of_continuousOn
      (hF0_cd.continuousOn.mono hKbox_sub)).isClosed
  have hKfar_disj : Disjoint K_far K_box := by
    rw [Set.disjoint_left]; rintro _ ⟨hyS, hyNot⟩ ⟨_, ⟨⟨u, v⟩, ⟨huA, hv1⟩, rfl⟩, rfl⟩
    have hu_eq : u = x₀ := (hGraph0 u huA v (by linarith only [mem_closedBall_zero_iff.mp hv1, hε1_pos])).mp hyS
    exact hyNot ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨hu_eq ▸ Metric.mem_ball_self hrbox0,
      mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hv1, hε1_pos])⟩, rfl⟩, rfl⟩
  obtain ⟨δ_far, hδfar0, _, hFar_clear⟩ :=
    s31sLocalChartPush_compact_avoids_closed C hR hχ_cd hχ_bd hKfar_cpt hKbox_cl hKfar_disj
  let δ_graph : ℝ := min δ_2 δ_far
  have hδg_pos : 0 < δ_graph := lt_min hδ2_pos hδfar0
  have hδg_le : δ_graph ≤ 1 / 64 :=
    (min_le_left _ _).trans (hδ2_lt.le.trans (min_le_left _ _))
  refine ⟨δ_graph, hδg_pos, hδg_le, fun δ hδ0 hδle => ?_⟩
  have hδ_le2 : δ ≤ δ_2 := hδle.trans (min_le_left _ _)
  have hδ_in1 : δ ∈ Set.Ioo (-δ_1) δ_1 := ⟨by linarith only [hδ0, hδ1_pos], lt_of_le_of_lt hδ_le2 hδ2_lt⟩
  obtain ⟨V_δ, a_δ, ha_cd, ha_bd, hVinv_norm, hP_eq⟩ := hTube δ hδ0 hδ_le2
  have hF0_eq_push (v : Euc 2) (hv : ‖v‖ ≤ 1 + ε_1) :
      F₀ (euc2ProdToEuc4 (a_δ v, v)) =
        s31sLocalChartPush C χ δ (F₀ (euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v))) := by
    let w := V_δ.toEquiv.symm v
    have hw_Ra : ‖w‖ ≤ 1 + (3 / 2) * ε_1 := hVinv_norm v hv
    have hw_Kf : w ∈ K_fib := mem_closedBall_zero_iff.mpr (by linarith only [hw_Ra, hε1_pos])
    have h1 := hP_eq w hw_Ra
    rw [V_δ.toEquiv.apply_symm_apply v] at h1
    have hmem : pushF (δ, w) ∈ F₀ '' U_F0 :=
      (hδ1_sub (show (δ, w) ∈ Set.Ioo (-δ_1) δ_1 ×ˢ K_fib from ⟨hδ_in1, hw_Kf⟩)).2
    rw [← h1]; exact hFinv_right (pushF (δ, w)) hmem
  refine ⟨V_δ, a_δ, ha_cd, ha_bd, hVinv_norm, hF0_eq_push, fun u huA v hv => ⟨fun hmem => ?_, fun huEq => ?_⟩⟩
  · rcases hmem with ⟨y, hyS, hyEq⟩
    have hy_near : y ∈ F₀ '' U_near := by
      by_contra hnot
      exact Set.disjoint_left.mp (hFar_clear δ hδ0 (hδle.trans (min_le_right _ _)))
        ⟨y, ⟨hyS, hnot⟩, hyEq⟩ ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨huA, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, rfl⟩
    rcases hy_near with ⟨_, ⟨⟨u', w⟩, ⟨hu'_b, hw_b⟩, rfl⟩, rfl⟩
    have hu'_eq : u' = x₀ := (hGraph0 u' (hBall_A (Metric.ball_subset_closedBall hu'_b)) w
      (by linarith only [mem_ball_zero_iff.mp hw_b, hε1_pos])).mp hyS
    rw [hu'_eq] at hyEq
    have hw_Ra : ‖w‖ ≤ 1 + (3 / 2) * ε_1 := by linarith only [mem_ball_zero_iff.mp hw_b, hε1_pos]
    have hw_Kf : w ∈ K_fib := mem_closedBall_zero_iff.mpr (by linarith only [hw_Ra, hε1_pos])
    have hpush_mem : pushF (δ, w) ∈ F₀ '' U_F0 :=
      (hδ1_sub (show (δ, w) ∈ Set.Ioo (-δ_1) δ_1 ×ˢ K_fib from ⟨hδ_in1, hw_Kf⟩)).2
    have hF0_P : F₀ (P_map (δ, w)) = F₀ (euc2ProdToEuc4 (u, v)) :=
      (hFinv_right (pushF (δ, w)) hpush_mem).trans hyEq
    have hz_P_mem : P_map (δ, w) ∈ U_F0 := by
      rcases hpush_mem with ⟨z, hzU, hzEq⟩
      change F_inv (pushF (δ, w)) ∈ U_F0; rw [← hzEq, hFinv_left z hzU]; exact hzU
    have hz_uv_mem : euc2ProdToEuc4 (u, v) ∈ U_F0 :=
      hDom_sub ⟨(u, v), ⟨huA, mem_closedBall_zero_iff.mpr (by linarith only [hv, hε1_pos])⟩, rfl⟩
    have hEq4 : euc2ProdToEuc4 (a_δ (V_δ.toEquiv w), V_δ.toEquiv w) = euc2ProdToEuc4 (u, v) :=
      (hP_eq w hw_Ra).symm.trans (hF0_inj hz_P_mem hz_uv_mem hF0_P)
    have hEq_snd : V_δ.toEquiv w = v := by
      have h := congrArg euc4SndCLM hEq4
      simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hEq_fst : a_δ (V_δ.toEquiv w) = u := by
      have h := congrArg euc4FstCLM hEq4
      simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    rw [← hEq_fst, hEq_snd]
  · rw [huEq, hF0_eq_push v hv]
    have hw_Ra := hVinv_norm v hv
    exact ⟨F₀ (euc2ProdToEuc4 (x₀, V_δ.toEquiv.symm v)),
      (hGraph0 x₀ (hBall_A (Metric.mem_closedBall_self hrbox0.le)) _ (by linarith only [hw_Ra, hε1_pos])).mpr rfl, rfl⟩

end S31SShiftedGraphPullback

#print axioms s31s_localChartPush_joint_contMDiff
#print axioms s31s_exists_open_localInv
#print axioms s31s_exists_shifted_baseGraph_thresh

end Poincare4DModern.Core
