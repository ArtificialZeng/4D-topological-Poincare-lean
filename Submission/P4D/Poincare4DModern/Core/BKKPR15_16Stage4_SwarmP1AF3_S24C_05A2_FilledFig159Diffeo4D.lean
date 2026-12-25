import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_05A1_FilledFig159Setup4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step E — Module 05A2: Paired Filled Fig. 15.9 Push-Off & Homotopy
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_05A2_FilledFig159Diffeo4D`)

Consumes `S24C_05A1.s24c_exists_fig15_9_filled_model_setup` to construct the paired filled
Fig. 15.9 lower-sheet finger push-off:
1. **`s24c_exists_fig15_9_lower_diffeo_with_fill_4d`**: produces the compactly supported smooth
   diffeomorphism `Ψ_q : M ≃ₜ M` with ambient homotopy `H_q : C(unitInterval × M, M)` from `id` to
   `Ψ_q` stationary outside `K_supp`, clearing `W.wCore` on `closedBall u_q r_u` and creating
   exact opposite-sign transverse finger pair `(u_pos, q_pos), (u_neg, q_neg)` with BOTH straight
   segments inside the star-convex filling tube `V_fill ⊆ (U_nbhd \ K_avoid) ∩ W.Ψ_W '' thickening`
   plus an unconditional star-convex radial cone filler for any continuous loop in `V_fill`.
2. **`s24c_fig15_9_push_disc_with_fill_4d`**: framed-disc wrapper via
   `replaceDiscByGlobalDiffeoOnBall`, additionally providing the disc-level homotopy
   `H_disc : C(unitInterval × ClosedD2, M)` and automatic `V_fill` invariance `D.core u ∈ V_fill →
   D'.core u ∈ V_fill` (so both distinct-cap and self-cap new pairs are filled inside `V_fill`).
3. **`s24c_update_whitneySegLoop_fill_of_homotopy`**: updates any old `(M_0, M_0)` Whitney
   segment loop filling disc `D_old` under `(H₁, H₂)` into `Set.range D_old ∪ K_supp` via
   `SwarmV5.swarm_glue_disc_and_boundary_homotopy`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace
open Set Filter Topology Metric
open Poincare4DModern.DiffTop Poincare4DModern.Outer

namespace Poincare4DModern.Core

section S24CFig159FilledDiffeo

private lemma s24c_star_cone_fill_in_thickening
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {E_raw : Euc4 → M} {e_arc : OpenPartialHomeomorph M Euc4} {ρ_good ρ_inj : ℝ}
    (hρ0 : 0 < ρ_good) (hρ_le : ρ_good ≤ ρ_inj)
    (K_seg : Set Euc4)
    (hKseg_eq : K_seg = (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1)
    (hEraw_cont : ContinuousOn E_raw (Metric.thickening ρ_good K_seg))
    (hearc_src : e_arc.source = E_raw '' Metric.thickening ρ_inj K_seg)
    (hearc_apply : ∀ z ∈ Metric.thickening ρ_inj K_seg, e_arc (E_raw z) = z)
    (γ : C(BoundaryS1, M))
    (hγ_sub : Set.range γ ⊆ E_raw '' Metric.thickening ρ_good K_seg) :
    ∃ D_fill : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) = γ z) ∧
      Set.range D_fill ⊆ E_raw '' Metric.thickening ρ_good K_seg := by
  have h0_mem : (0 : Euc4) ∈ Metric.thickening ρ_good K_seg := by
    refine Metric.mem_thickening_iff.mpr ⟨0, ?_, by simpa using hρ0⟩
    rw [hKseg_eq]
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    ext i; fin_cases i <;> simp
  have hstar : ∀ (t : ℝ) (w : Euc4), 0 ≤ t → t ≤ 1 →
      w ∈ Metric.thickening ρ_good K_seg → t • w ∈ Metric.thickening ρ_good K_seg := by
    intro t w ht0 ht1 hw
    obtain ⟨k, hk, hdist⟩ := Metric.mem_thickening_iff.mp hw
    rw [hKseg_eq] at hk
    obtain ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩ := hk
    refine Metric.mem_thickening_iff.mpr ⟨t • WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0], ?_, ?_⟩
    · rw [hKseg_eq]
      refine ⟨t * τ, ⟨mul_nonneg ht0 hτ0, by nlinarith⟩, ?_⟩
      ext i; fin_cases i <;> simp
    · rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht0]
      rw [dist_eq_norm] at hdist
      have hnn : 0 ≤ ‖w - WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]‖ := norm_nonneg _
      nlinarith
  have hγ_src : ∀ z : BoundaryS1, γ z ∈ e_arc.source := fun z => by
    rw [hearc_src]
    exact Set.image_mono (Metric.thickening_mono hρ_le K_seg) (hγ_sub ⟨z, rfl⟩)
  have hγ_th : ∀ z : BoundaryS1, e_arc (γ z) ∈ Metric.thickening ρ_good K_seg := fun z => by
    obtain ⟨w, hw, hwEq⟩ := hγ_sub ⟨z, rfl⟩
    rw [← hwEq, hearc_apply w (Metric.thickening_mono hρ_le K_seg hw)]
    exact hw
  have hγ_ret : ∀ z : BoundaryS1, E_raw (e_arc (γ z)) = γ z := fun z => by
    obtain ⟨w, hw, hwEq⟩ := hγ_sub ⟨z, rfl⟩
    rw [← hwEq, hearc_apply w (Metric.thickening_mono hρ_le K_seg hw)]
  have hα_cont : Continuous (fun z : BoundaryS1 => e_arc (γ z)) :=
    e_arc.continuousOn.comp_continuous γ.continuous hγ_src
  -- Uniform norm bound on compact `BoundaryS1`
  have hB_ex : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : BoundaryS1, ‖e_arc (γ z)‖ ≤ B := by
    have hcpt : IsCompact (Set.range (fun z : BoundaryS1 => ‖e_arc (γ z)‖)) :=
      isCompact_range hα_cont.norm
    obtain ⟨B, hB⟩ := hcpt.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
    have hz := hB ⟨z, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hz
    exact hz.trans (le_max_left _ _)
  obtain ⟨B, hB0, hB_le⟩ := hB_ex
  let g_cone : ClosedD2 → Euc4 := fun x =>
    if hx : (x : Euc 2) = 0 then 0
    else ‖(x : Euc 2)‖ • e_arc (γ ⟨‖(x : Euc 2)‖⁻¹ • (x : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩)
  have hg_mem : ∀ x : ClosedD2, g_cone x ∈ Metric.thickening ρ_good K_seg := fun x => by
    dsimp only [g_cone]
    split_ifs with hx
    · exact h0_mem
    · exact hstar ‖(x : Euc 2)‖ _ (norm_nonneg _) (mem_closedBall_zero_iff.mp x.2) (hγ_th _)
  have hg_cont : Continuous g_cone := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : (x : Euc 2) = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (B + 1), div_pos hε (by linarith), fun y hy => ?_⟩
      have hgx : g_cone x = 0 := by simp [g_cone, hx]
      rw [hgx, dist_zero_right]
      have hyn : ‖(y : Euc 2)‖ < ε / (B + 1) := by
        simpa [Subtype.dist_eq, dist_eq_norm, hx] using hy
      dsimp only [g_cone]
      split_ifs with hy0
      · simpa using hε
      · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
        have hle := hB_le ⟨‖(y : Euc 2)‖⁻¹ • (y : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩
        have hlt1 : ‖(y : Euc 2)‖ * (B + 1) < ε := (lt_div_iff₀ (by linarith)).mp hyn
        nlinarith [norm_nonneg (y : Euc 2)]
    · have hU_open : IsOpen {y : ClosedD2 | (y : Euc 2) ≠ 0} :=
        isOpen_ne.preimage continuous_subtype_val
      have hU_mem : x ∈ {y : ClosedD2 | (y : Euc 2) ≠ 0} := hx
      have hnorm_cont : ContinuousAt (fun y : ClosedD2 => ‖(y : Euc 2)‖) x :=
        continuous_subtype_val.norm.continuousAt
      have hinv_cont : ContinuousAt (fun y : ClosedD2 => ‖(y : Euc 2)‖⁻¹) x :=
        hnorm_cont.inv₀ (norm_ne_zero_iff.mpr hx)
      let uDir : ClosedD2 → BoundaryS1 := fun y =>
        if hy : (y : Euc 2) = 0 then ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
          rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
        else ⟨‖(y : Euc 2)‖⁻¹ • (y : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
      have hunit_cont : ContinuousAt uDir x := by
        rw [Topology.IsInducing.subtypeVal'.continuousAt_iff]
        have hEq_ev : (fun y : ClosedD2 => (uDir y : Euc 2)) =ᶠ[𝓝 x]
            (fun y : ClosedD2 => ‖(y : Euc 2)‖⁻¹ • (y : Euc 2)) := by
          filter_upwards [hU_open.mem_nhds hU_mem] with y hy
          simp [uDir, hy]
        exact (hinv_cont.smul continuous_subtype_val.continuousAt).congr hEq_ev.symm
      have hg_ev : g_cone =ᶠ[𝓝 x] (fun y : ClosedD2 => ‖(y : Euc 2)‖ • e_arc (γ (uDir y))) := by
        filter_upwards [hU_open.mem_nhds hU_mem] with y hy
        simp [g_cone, uDir, hy]
      exact (hnorm_cont.smul (hα_cont.continuousAt.comp hunit_cont)).congr hg_ev.symm
  refine ⟨⟨fun x => E_raw (g_cone x), hEraw_cont.comp_continuous hg_cont hg_mem⟩, ?_, ?_⟩
  · intro z
    have hzn : ‖(z : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hzne : (z : Euc 2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; norm_num at hzn
    change E_raw (g_cone (boundaryS1ToD2 z)) = γ z
    have hg_z : g_cone (boundaryS1ToD2 z) = e_arc (γ z) := by
      dsimp only [g_cone, boundaryS1ToD2]
      rw [dite_eq_right hzne]
      have harg : (⟨‖(z : Euc 2)‖⁻¹ • (z : Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzne)]⟩ : BoundaryS1) = z := by
        apply Subtype.ext; change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2)
        rw [hzn, inv_one, one_smul]
      rw [harg, hzn, one_smul]
    rw [hg_z, hγ_ret z]
  · rintro _ ⟨x, rfl⟩
    exact ⟨g_cone x, hg_mem x, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Paired Filled Fig. 15.9 Lower-Sheet Diffeomorphism (`s24c_exists_fig15_9_lower_diffeo_with_fill_4d`)**:
Extends `exists_fig15_9_lower_diffeo_isolated_source_4d` with:
- global ambient homotopy `H_q : C(unitInterval × M, M)` from `id` to `Ψ_q` stationary outside `K_supp`,
- star-convex filling tube `V_fill ⊆ (U_nbhd \ K_avoid) ∩ W.Ψ_W '' Metric.thickening W.r_W parabLens4D`
  invariant under `Ψ_q`, containing `K_supp`, `f_S '' ball u_q r_f`, and the lower segment
  `f_bot '' [φ_F q_pos, φ_F q_neg]`, and
- an unconditional radial-cone disc filler for every continuous loop in `V_fill`. -/
theorem s24c_exists_fig15_9_lower_diffeo_with_fill_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {f_S : Euc 2 → M} (hfS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f_S) {u_q : Euc 2}
    (hEq : W.wCore p_q = f_S u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore f_S p_q u_q)
    (φ_F : Euc 2 ≃ₜ Euc 2) {f_bot : Euc 2 → M} (hfbot_cont : Continuous f_bot)
    {δ_strip : ℝ} (hδs0 : 0 < δ_strip)
    (hfbot_eq : ∀ q : Euc 2, |q 0| ≤ 1 + δ_strip → |q 1| ≤ δ_strip →
      f_bot (φ_F q) = Φ_col (parabSheetF q))
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (hpq_Z : p_q ∉ Z_W)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 →
      W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 →
      p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0)
    (hSrcClean : ∀ u ∈ Metric.closedBall u_q r_u0, ∀ p ∈ parabLens2D,
      f_S u = W.wCore p → u = u_q) :
    ∃ (r_u r_f : ℝ) (Ψ_q : M ≃ₜ M) (H_q : C(unitInterval × M, M))
      (K_supp V_fill : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      0 < r_u ∧ r_u ≤ r_u0 ∧ 0 < r_f ∧ r_f ≤ r_u / 2 ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_q.symm ∧
      (∀ y : M, H_q (0, y) = y) ∧
      (∀ y : M, H_q (1, y) = Ψ_q y) ∧
      (∀ t : unitInterval, ∀ y : M, y ∉ K_supp → H_q (t, y) = y) ∧
      (∀ t : unitInterval, ∀ y : M, y ∈ K_supp → H_q (t, y) ∈ K_supp) ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      K_supp ⊆ V_fill ∧ V_fill ⊆ U_nbhd ∧ Disjoint V_fill K_avoid ∧
      V_fill ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ y ∈ V_fill, Ψ_q y ∈ V_fill) ∧
      (∀ y : M, y ∉ K_supp → Ψ_q y = y ∧ Ψ_q.symm y = y) ∧
      (∀ u ∈ Metric.closedBall u_q r_u0, f_S u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2)) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, Ψ_q (f_S u) ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q r_f ∧ u_neg ∈ Metric.ball u_q r_f ∧ u_pos ≠ u_neg ∧
      (∀ u ∈ Metric.ball u_q r_f, f_S u ∈ V_fill) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f_bot ((1 - t) • φ_F q_pos + t • φ_F q_neg) ∈ V_fill) ∧
      (∀ γ : C(BoundaryS1, M), Set.range γ ⊆ V_fill →
        ∃ D_fill : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) = γ z) ∧
          Set.range D_fill ⊆ V_fill) ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧
      |q_pos 1| < W.r_top / 16 ∧ |q_neg 1| < W.r_top / 16 ∧
      |q_pos 1| < δ_strip ∧ |q_neg 1| < δ_strip ∧ q_pos ≠ q_neg ∧
      Ψ_q (f_S u_pos) = Φ_col (parabSheetF q_pos) ∧
      Ψ_q (f_S u_neg) = Φ_col (parabSheetF q_neg) ∧
      Ψ_q (f_S u_pos) ∈ K_supp ∧ Ψ_q (f_S u_neg) ∈ K_supp ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
        -manifoldTransverseSign4D orient (Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        Ψ_q (f_S u) = Φ_col (parabSheetF q) → Ψ_q (f_S u) ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) := by
  classical
  obtain ⟨S⟩ := s24c_exists_fig15_9_filled_model_setup W hρc0 hρc1 hΦ_inj hpq hpq_nodp hfS_sm
    hEq htr φ_F hfbot_cont hδs0 hfbot_eq hZ_fin hpq_Z hK_cl hK_disj_W hF_disj_W hU_open hU_cov_W
    hru0 hSrcClean
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
  let K_seg : Set Euc4 := (fun τ : ℝ => WithLp.toLp 2 ![(0 : ℝ), 0, τ, 0]) '' Set.Icc (0 : ℝ) 1
  let z_top : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, 1, 0]
  let T_arc4 : Euc4 → Euc4 := fig15_9ArcMap4D (p_q 0) (p_q 1) S.c
  let T_arc4Inv : Euc4 → Euc4 := fig15_9ArcMap4DInv (p_q 0) (p_q 1) S.c
  let E_raw : Euc4 → M := W.Ψ_W ∘ T_arc4
  let S_loc : Euc 2 → Euc4 := S.e_arc ∘ f_S
  let π₁₃ : Euc 2 → Euc 2 := fun u => WithLp.toLp 2 ![S_loc u 1, S_loc u 3]
  let H_str : Euc4 → Euc4 := fig15_9Straighten4D S.gt₀ S.gt₂
  let M_scale : Euc4 → Euc4 := fig15_9Scale4D S.σ S.s_len
  let E_model : Euc4 → Euc4 := H_str ∘ M_scale
  let E_q : Euc4 → M := E_raw ∘ E_model
  let K_supp : Set M := E_q '' Metric.closedBall (0 : Euc4) 36
  let V_fill : Set M := E_raw '' Metric.thickening S.ρ_good K_seg
  -- Step 7: Characterize `f_S u ∈ K_supp` for `u ∈ closedBall u_q S.r_u`
  have hfS_on_Ksupp : ∀ u ∈ Metric.closedBall u_q S.r_u, ∀ z ∈ Metric.closedBall (0 : Euc4) 36,
      f_S u = E_q z → z 0 = 0 ∧ z 2 = 1 ∧ u = S.u_inv (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
    intro u hu z hz hfeq
    have hz40 : z ∈ Metric.closedBall (0 : Euc4) 40 := Metric.closedBall_subset_closedBall (by norm_num) hz
    have hEm_inj : E_model z ∈ Metric.thickening S.ρ_inj K_seg :=
      Metric.thickening_mono S.hρgood_le_inj K_seg (S.hEmodel_maps z hz40)
    have hSloc_eq : S_loc u = E_model z := by
      change S.e_arc (f_S u) = E_model z; rw [hfeq]; exact S.hearc_apply (E_model z) hEm_inj
    have hv13_norm : ‖WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]‖ ≤ 40 * S.σ := by
      have hzn : ‖z‖ ≤ 40 := mem_closedBall_zero_iff.mp hz40
      have hsq : ‖WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]‖ ^ 2 ≤ S.σ ^ 2 * ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have h1 : (S.σ * z 1) ^ 2 + (S.σ * z 3) ^ 2 = S.σ ^ 2 * (z 1 ^ 2 + z 3 ^ 2) := by ring
        rw [h1]; nlinarith only [sq_nonneg (z 0), sq_nonneg (z 2), sq_nonneg S.σ]
      have hz2 : ‖z‖ ^ 2 ≤ 40 ^ 2 := by nlinarith only [norm_nonneg z, hzn]
      have hsq2 : ‖WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]‖ ^ 2 ≤ (40 * S.σ) ^ 2 :=
        calc ‖WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]‖ ^ 2 ≤ S.σ ^ 2 * ‖z‖ ^ 2 := hsq
          _ ≤ S.σ ^ 2 * 40 ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg S.σ)
          _ = (40 * S.σ) ^ 2 := by ring
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]), S.hσ_pos, hsq2]
    have hv13_ball : WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3] ∈ Metric.ball (0 : Euc 2) S.r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hv13_norm, S.h40σ_str, S.hρstr_le_rv1, S.hrv1_le, S.hrv1_pos]
    have hπu_eq : π₁₃ u = WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3] := by
      ext i; fin_cases i <;> simp [π₁₃, hSloc_eq, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D]
    have hu_eq : u = S.u_inv (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
      have hπ_eq' : WithLp.toLp 2 ![S.e_arc (f_S u) 1, S.e_arc (f_S u) 3] = WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3] := hπu_eq
      rw [← hπ_eq']; exact (S.huinv_left u hu (hπ_eq' ▸ hv13_ball)).symm
    have h2_eq : 1 + S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) =
        fig15_9Stretch S.s_len (z 2) + fig15_9CutZ2 (fig15_9Stretch S.s_len (z 2)) *
          S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
      have h := congrArg (fun w : Euc4 => w 2) hSloc_eq
      have hL : S_loc u 2 = 1 + S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
        rw [hu_eq, S.hgt₂_eq _ (hv13_norm.trans S.h40σ_str)]; change _ = 1 + (S_loc _ 2 - 1); ring
      simpa [hL, E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
    have hstr_one : fig15_9Stretch S.s_len (z 2) = 1 := by
      have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t * S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3])) := by
        refine strictMono_of_deriv_pos fun t => ?_
        have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ * S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]))
            (1 + deriv fig15_9CutZ2 t * S.gt₂ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3])) t :=
          (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
        rw [hd.deriv]; linarith only [(abs_le.mp (S.hderiv_small t (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]))).1]
      apply hmono.injective; dsimp only
      rw [fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]; exact h2_eq.symm
    have hz2_eq : z 2 = 1 := (fig15_9Stretch_strictMono S.hslen_pos).injective (hstr_one.trans (fig15_9Stretch_one S.hslen_pos).symm)
    have hz0_eq : z 0 = 0 := by
      have h := congrArg (fun w : Euc4 => w 0) hSloc_eq
      have hL : S_loc u 0 = S.gt₀ (WithLp.toLp 2 ![S.σ * z 1, S.σ * z 3]) := by
        rw [hu_eq, S.hgt₀_eq _ (hv13_norm.trans S.h40σ_str)]; rfl
      simp only [hL, E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, hz2_eq, fig15_9Stretch_one S.hslen_pos,
        fig15_9CutZ2_one (t := 1) (by norm_num), one_mul] at h
      have : S.σ * z 0 = 0 := by linarith only [h]
      exact (mul_eq_zero.mp this).resolve_left S.hσ_pos.ne'
    exact ⟨hz0_eq, hz2_eq, hu_eq⟩
  -- Step 8: Disjointness from `W.wCore` on `closedBall u_q S.r_u`
  have hdisj_W : ∀ u ∈ Metric.closedBall u_q S.r_u, ∀ p ∈ parabLens2D, S.Ψ_q (f_S u) ≠ W.wCore p := by
    intro u hu p hpL hWeq
    by_cases hfuK : f_S u ∈ K_supp
    · rcases hfuK with ⟨z, hz, hfeq⟩
      obtain ⟨hz0, hz2, _⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
      have hΨ_val : S.Ψ_q (f_S u) = E_q (S.Φ15 z) := by
        rw [← hfeq]; exact S.hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
      have hΦz_36 : S.Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
        by_contra hnot
        have := (S.hΦ15_supp (S.Φ15 z) hnot).2; rw [S.Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
      have hWp_in_K : W.wCore p ∈ K_supp := by rw [← hWeq, hΨ_val]; exact ⟨S.Φ15 z, hΦz_36, rfl⟩
      rcases S.hKsupp_no_Wfar (W.wCore p) hWp_in_K p hpL rfl with ⟨w, hw_th, hw_eq⟩
      have hw_Eraw : W.wCore p = E_raw w := by
        change W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
          W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) S.c w)
        rw [hw_eq]
      have hEm_eq_w : E_model (S.Φ15 z) = w :=
        S.hρinj_inj (Metric.thickening_mono S.hρgood_le_inj K_seg
          (S.hEmodel_maps (S.Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
          (hΨ_val.symm.trans (hWeq.trans hw_Eraw))
      have hw1 : w 1 = 0 := by have := congrArg (fun x : Euc4 => x 3) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
      have hw3 : w 3 = 0 := by have := congrArg (fun x : Euc4 => x 0) hw_eq; simpa [T_arc4, fig15_9ArcMap4D] using this
      have hΦ1 : (S.Φ15 z) 1 = 0 := by
        have h := congrArg (fun x : Euc4 => x 1) hEm_eq_w
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_one, hw1] at h
        exact (mul_eq_zero.mp h).resolve_left S.hσ_pos.ne'
      have hΦ3 : (S.Φ15 z) 3 = 0 := by
        have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
        exact (mul_eq_zero.mp h).resolve_left S.hσ_pos.ne'
      have hw2_nonneg : 0 ≤ w 2 := by
        have hinv := congrArg T_arc4Inv hw_eq
        dsimp only [T_arc4Inv, T_arc4] at hinv
        rw [fig15_9ArcMap4D_left_inv hL_pos S.c] at hinv
        have h2 := congrArg (fun x : Euc4 => x 2) hinv
        simp only [fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
        rw [h2]; exact div_nonneg (by linarith only [hpL.2.1]) hL_pos.le
      have hΦ2_nonneg : 0 ≤ (S.Φ15 z) 2 := by
        have h2 := congrArg (fun x : Euc4 => x 2) hEm_eq_w
        have hg2_0 : S.gt₂ (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3]) = 0 := by
          rw [hΦ1, hΦ3, mul_zero]; exact S.hgt₂_zero
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.tail_cons, Matrix.head_cons] at h2
        rw [hg2_0, mul_zero, add_zero] at h2
        rw [← h2] at hw2_nonneg
        exact (fig15_9Stretch_nonneg_iff S.hslen_pos _).mp hw2_nonneg
      exact Set.disjoint_left.mp S.hΦ15_disj ⟨z, ⟨hz0, hz2⟩, rfl⟩ ⟨hΦ1, hΦ2_nonneg, hΦ3⟩
    · rw [(S.hΨq_out (f_S u) hfuK).1] at hWeq
      have hu_eq : u = u_q := S.hfu_hits_W_only_uq u hu p hpL hWeq
      subst hu_eq
      apply hfuK
      refine ⟨z_top, by rw [mem_closedBall_zero_iff]; norm_num [z_top, EuclideanSpace.norm_eq, Fin.sum_univ_four], ?_⟩
      rw [← hEq, ← S.hEraw_ztop]
      change E_raw (E_model z_top) = E_raw z_top
      congr 1; ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        fig15_9Stretch_one S.hslen_pos, fig15_9CutZ2_one (t := 1) (by norm_num), z_top, S.hgt₀_zero, S.hgt₂_zero]
  -- Step 9: Exact 2 opposite-sign transverse intersections with `Φ_col ∘ parabSheetF`
  let u_pos : Euc 2 := S.u_inv (WithLp.toLp 2 ![S.σ * fingerRoot, (0 : ℝ)])
  let u_neg : Euc 2 := S.u_inv (WithLp.toLp 2 ![-(S.σ * fingerRoot), (0 : ℝ)])
  let q_pos : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, S.σ * fingerRoot]
  let q_neg : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, -(S.σ * fingerRoot)]
  have hfr_lt1 : fingerRoot < 1 := by have hsq := fingerRoot_sq; nlinarith [fingerRoot_pos]
  have hfS_u_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let z_s : Euc4 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 1, 0]
      let u_s : Euc 2 := S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, S.σ * (sgn * fingerRoot)]
      u_s ∈ Metric.ball u_q S.r_f ∧
      z_s ∈ Metric.closedBall (0 : Euc4) 36 ∧
      f_S u_s = E_q z_s ∧
      S.Ψ_q (f_S u_s) = Φ_col (parabSheetF q_s) ∧
      S.Ψ_q (f_S u_s) ∈ K_supp := by
    intro sgn hsgn z_s u_s q_s
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hvs_norm : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ≤ 40 * S.σ := by
      have hsq : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 = (S.σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [mul_pow, mul_pow, hs2, one_mul, mul_pow]
      have hsq2 : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * S.σ) ^ 2 := by
        rw [hsq]
        exact sq_le_sq' (by nlinarith only [S.hσ_pos, fingerRoot_pos]) (by nlinarith only [S.hσ_pos, hfr_lt1])
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]), S.hσ_pos, hsq2]
    have hus_ball : u_s ∈ Metric.ball u_q S.r_f :=
      S.hrh_maps _ (mem_closedBall_zero_iff.mpr (hvs_norm.trans S.h40σ_rh))
    have hzs_36 : z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z_s‖ ^ 2 = 3 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg z_s, hsq]
    have hvs_rv : WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) S.r_v := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hvs_norm, S.h40σ_str, S.hρstr_le_rv1, S.hrv1_le, S.hrv1_pos]
    have hEm_zs : E_model z_s = S_loc u_s := by
      have hgt0_s := S.hgt₀_eq _ (hvs_norm.trans S.h40σ_str)
      have hgt2_s := S.hgt₂_eq _ (hvs_norm.trans S.h40σ_str)
      have hright := S.huinv_right _ hvs_rv
      have h1_eq : S_loc u_s 1 = S.σ * (sgn * fingerRoot) := congrArg (fun w : Euc 2 => w 0) hright
      have h3_eq : S_loc u_s 3 = 0 := congrArg (fun w : Euc 2 => w 1) hright
      ext k; fin_cases k
      · change (E_model z_s) 0 = S_loc u_s 0
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one S.hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt0_s]; rfl
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h1_eq]
      · change (E_model z_s) 2 = S_loc u_s 2
        simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          z_s, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, fig15_9Stretch_one S.hslen_pos,
          fig15_9CutZ2_one (t := 1) (by norm_num), one_mul]
        rw [hgt2_s]; change 1 + (S_loc u_s 2 - 1) = S_loc u_s 2; ring
      · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, z_s, h3_eq]
    have hfS_eq : f_S u_s = E_q z_s := by
      have hus_cl : u_s ∈ Metric.closedBall u_q S.r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [S.hrf_le, S.hru_pos]) hus_ball)
      calc f_S u_s = S.e_arc.symm (S_loc u_s) := (S.e_arc.left_inv (S.hfu_cl_src u_s hus_cl)).symm
        _ = S.e_arc.symm (E_model z_s) := by rw [hEm_zs]
        _ = E_raw (E_model z_s) := S.hearc_symm _ (Metric.thickening_mono S.hρgood_le_inj K_seg
            (S.hEmodel_maps z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)))
    have hΦzs : S.Φ15 z_s = WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0] := by
      rw [S.hΦ15_sheet (sgn * fingerRoot) 0]
      ext k; fin_cases k
      · rfl
      · rfl
      · have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        have harg : 1 - ((sgn * fingerRoot) ^ 2 + (0 : ℝ) ^ 2) = 1 / 2 := by
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, harg,
          smoothTransition_half]; norm_num
      · rfl
    have hΦzs_36 : S.Φ15 z_s ∈ Metric.closedBall (0 : Euc4) 36 := by
      rw [hΦzs, mem_closedBall_zero_iff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]‖ ^ 2 = 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]), hsq]
    have hEq_Φzs : E_q (S.Φ15 z_s) = Φ_col (parabSheetF q_s) := by
      rw [hΦzs]
      have hT_eq : T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0])) = parabSheetF q_s := by
        ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero S.hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, q_s]
      change W.Ψ_W (T_arc4 (E_model (WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot, 0, 0]))) = Φ_col (parabSheetF q_s)
      rw [hT_eq]
      have hqs0 : |q_s 0| ≤ 1 + W.r_top / 8 := by change |p_q 0 + S.c| ≤ 1 + W.r_top / 8; linarith only [S.hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| ≤ W.r_top / 8 := by
        change |S.σ * (sgn * fingerRoot)| ≤ W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos S.hσ_pos, hsgn_abs, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [S.h40σ_rtop, hfr_lt1, S.hσ_pos, W.hrtop_pos]
      exact (S.hF_eq_Ψ q_s hqs0 hqs1).symm
    have hΨ_eq : S.Ψ_q (f_S u_s) = E_q (S.Φ15 z_s) := by
      rw [hfS_eq]; exact S.hΨq_on z_s (Metric.closedBall_subset_closedBall (by norm_num) hzs_36)
    exact ⟨hus_ball, hzs_36, hfS_eq, hΨ_eq.trans hEq_Φzs, hΨ_eq ▸ ⟨S.Φ15 z_s, hΦzs_36, rfl⟩⟩
  have hpos_d := hfS_u_sgn 1 (Or.inl rfl)
  have hneg_d := hfS_u_sgn (-1) (Or.inr rfl)
  have hu_pos_eq : S.u_inv (WithLp.toLp 2 ![S.σ * (1 * fingerRoot), (0 : ℝ)]) = u_pos := by simp [u_pos]
  have hu_neg_eq : S.u_inv (WithLp.toLp 2 ![S.σ * (-1 * fingerRoot), (0 : ℝ)]) = u_neg := by simp [u_neg]
  have hq_pos_eq : WithLp.toLp 2 ![p_q 0 + S.c, S.σ * (1 * fingerRoot)] = q_pos := by simp [q_pos]
  have hq_neg_eq : WithLp.toLp 2 ![p_q 0 + S.c, S.σ * (-1 * fingerRoot)] = q_neg := by simp [q_neg]
  rw [hu_pos_eq, hq_pos_eq] at hpos_d
  rw [hu_neg_eq, hq_neg_eq] at hneg_d
  have hv_in_rv : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) S.r_v := fun sgn hsgn => by
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 = (S.σ * fingerRoot) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [mul_pow, mul_pow, hs2, one_mul, mul_pow]
    have hsq2 : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ^ 2 ≤ (40 * S.σ) ^ 2 := by
      rw [hsq]; exact sq_le_sq' (by nlinarith only [S.hσ_pos, fingerRoot_pos]) (by nlinarith only [S.hσ_pos, hfr_lt1])
    have hn : ‖WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]‖ ≤ 40 * S.σ := by
      nlinarith only [norm_nonneg (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)]), S.hσ_pos, hsq2]
    linarith only [hn, S.h40σ_str, S.hρstr_le_rv1, S.hrv1_le, S.hrv1_pos]
  have hvp_arg : WithLp.toLp 2 ![S.σ * (1 * fingerRoot), (0 : ℝ)] = WithLp.toLp 2 ![S.σ * fingerRoot, (0 : ℝ)] := by
    ext i; fin_cases i <;> simp
  have hvn_arg : WithLp.toLp 2 ![S.σ * (-1 * fingerRoot), (0 : ℝ)] = WithLp.toLp 2 ![-(S.σ * fingerRoot), (0 : ℝ)] := by
    ext i; fin_cases i <;> simp
  have hupos_ne : u_pos ≠ u_neg := fun hEq_u => by
    have h1 := congrArg π₁₃ hEq_u
    change WithLp.toLp 2 ![S.e_arc (f_S u_pos) 1, S.e_arc (f_S u_pos) 3] =
      WithLp.toLp 2 ![S.e_arc (f_S u_neg) 1, S.e_arc (f_S u_neg) 3] at h1
    rw [S.huinv_right _ (hvp_arg ▸ hv_in_rv 1 (Or.inl rfl)),
        S.huinv_right _ (hvn_arg ▸ hv_in_rv (-1) (Or.inr rfl))] at h1
    have h0 := congrArg (fun w : Euc 2 => w 0) h1
    change S.σ * fingerRoot = -(S.σ * fingerRoot) at h0
    linarith only [h0, mul_pos S.hσ_pos fingerRoot_pos]
  have hqpos_ne : q_pos ≠ q_neg := fun h => by
    have h1 := congrArg (fun w : Euc 2 => w 1) h
    change S.σ * fingerRoot = -(S.σ * fingerRoot) at h1
    linarith only [h1, mul_pos S.hσ_pos fingerRoot_pos]
  -- Step 10: Opposite `manifoldTransverseSign4D` + ambient homotopy `H_q` via chart `e_Eq`!
  obtain ⟨e_Eq, heEq_max, heEq_src, heEq_tgt, heEq_symm, heEq_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball S.hEq_sm S.hEq_inj S.hEq_bij
  have hcs_eq : orient.chartSign e_Eq (S.Ψ_q (f_S u_pos)) = orient.chartSign e_Eq (S.Ψ_q (f_S u_neg)) := by
    have hS_conn : IsPreconnected (E_q '' Metric.ball (0 : Euc4) 40) :=
      (convex_ball (0 : Euc4) 40).isPreconnected.image E_q S.hEq_sm.continuousOn
    have hsub_src : K_supp ⊆ E_q '' Metric.ball (0 : Euc4) 40 :=
      Set.image_mono (Metric.closedBall_subset_ball (by norm_num))
    exact orient_chartSign_const_of_isPreconnected orient heEq_max hS_conn (by rw [heEq_src])
      (hsub_src hpos_d.2.2.2.2) (hsub_src hneg_d.2.2.2.2)
  have hsign_sgn : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      let u_s : Euc 2 := S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])
      let q_s : Euc 2 := WithLp.toLp 2 ![p_q 0 + S.c, S.σ * (sgn * fingerRoot)]
      manifoldTransverseSign4D orient (S.Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_s q_s =
        orient.chartSign e_Eq (S.Ψ_q (f_S u_s)) *
        (if 0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) *
        (if sgn = 1 then (1 : ℤ) else -1) := by
    intro sgn hsgn u_s q_s
    have hsd := hfS_u_sgn sgn hsgn
    have hu_in_src : S.Ψ_q (f_S u_s) ∈ e_Eq.source := by
      rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hsd.2.2.2.2
    have hF_sm_qs : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ parabSheetF) q_s := by
      have hqs0 : |q_s 0| < 1 + W.r_top / 8 := by change |p_q 0 + S.c| < 1 + W.r_top / 8; linarith only [S.hsc_lt1, W.hrtop_pos]
      have hqs1 : |q_s 1| < W.r_top / 8 := by
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
        change |S.σ * (sgn * fingerRoot)| < W.r_top / 8
        rw [abs_mul, abs_mul, abs_of_pos S.hσ_pos, hs1, one_mul, abs_of_pos fingerRoot_pos]
        nlinarith only [S.h40σ_rtop, hfr_lt1, S.hσ_pos, W.hrtop_pos]
      have hopenF : IsOpen {q : Euc 2 | |q 0| < 1 + W.r_top / 8 ∧ |q 1| < W.r_top / 8} :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      have hΨF_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (W.Ψ_W ∘ parabSheetF) q_s :=
        (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (S.hF_in_thW q_s hqs0.le hqs1.le))).comp q_s parabSheetF_contDiff.contMDiff.contMDiffAt
      exact hΨF_at.congr_of_eventuallyEq (Filter.eventually_of_mem (hopenF.mem_nhds ⟨hqs0, hqs1⟩)
        fun q hq => S.hF_eq_Ψ q hq.1.le hq.2.le)
    rw [manifoldTransverseSign4D_eq_of_chart orient (S.hΨq_sm.comp hfS_sm).contMDiffAt hF_sm_qs hsd.2.2.2.1 heEq_max hu_in_src]
    let pS : Euc 2 := WithLp.toLp 2 ![sgn * fingerRoot, (0 : ℝ)]
    let pF : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), sgn * fingerRoot]
    let T_L : Euc 2 → Euc 2 := fun p => S.u_inv (S.σ • p)
    let T_R : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![p_q 0 + S.c + S.σ * q 0, S.σ * q 1]
    have hTL_pS : T_L pS = u_s := by dsimp only [T_L, u_s, pS]; congr 1; ext i; fin_cases i <;> simp
    have hTR_pF : T_R pF = q_s := by ext i; fin_cases i <;> simp [T_R, pF, q_s]
    have hσpS_eq : S.σ • pS = WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)] := by
      ext i; fin_cases i <;> simp [pS]
    have hσpS_ball : S.σ • pS ∈ Metric.ball (0 : Euc 2) S.r_v := hσpS_eq ▸ hv_in_rv sgn hsgn
    have hTL_diff : DifferentiableAt ℝ T_L pS :=
      ((S.huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).comp pS
        (differentiableAt_id.const_smul S.σ)
    have hdet_TL : LinearMap.det (fderiv ℝ T_L pS).toLinearMap =
        S.σ ^ 2 * LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap := by
      have hfd : fderiv ℝ T_L pS = (fderiv ℝ S.u_inv (S.σ • pS)).comp (S.σ • ContinuousLinearMap.id ℝ (Euc 2)) := by
        have h1 := ((S.huinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hσpS_ball)).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun p : Euc 2 => S.σ • p) (S.σ • ContinuousLinearMap.id ℝ (Euc 2)) pS :=
          (hasFDerivAt_id pS).const_smul S.σ
        exact (h1.comp pS h2).fderiv
      rw [hfd]
      change LinearMap.det ((fderiv ℝ S.u_inv (S.σ • pS)).toLinearMap.comp (S.σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap) = _
      rw [LinearMap.det_comp, hσpS_eq]
      have hdet_smul : LinearMap.det (S.σ • ContinuousLinearMap.id ℝ (Euc 2)).toLinearMap = S.σ ^ 2 := by
        change LinearMap.det (S.σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = S.σ ^ 2
        rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
      rw [hdet_smul, mul_comm]
    have hdet_TL_ne : LinearMap.det (fderiv ℝ T_L pS).toLinearMap ≠ 0 := by
      rw [hdet_TL]; exact mul_ne_zero (pow_ne_zero 2 S.hσ_pos.ne') (S.hdet_ne _ (hσpS_eq ▸ hσpS_ball))
    have hdet_TL_pos_iff : (0 < LinearMap.det (fderiv ℝ T_L pS).toLinearMap) ↔
        (0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap) := by
      rw [hdet_TL, mul_pos_iff_of_pos_left (sq_pos_of_pos S.hσ_pos)]
    have hTR_cd : ContDiff ℝ ∞ T_R := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hdet_TR : LinearMap.det (fderiv ℝ T_R pF).toLinearMap = S.σ ^ 2 := by
      have hfd : fderiv ℝ T_R pF = S.σ • ContinuousLinearMap.id ℝ (Euc 2) := by
        have hEq_TR : T_R = fun q => WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)] + S.σ • q := by
          funext q; ext k; fin_cases k <;> simp [T_R]
        rw [hEq_TR]
        have h1 : HasFDerivAt (fun q : Euc 2 => WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)] + S.σ • q)
            (0 + S.σ • ContinuousLinearMap.id ℝ (Euc 2)) pF :=
          (hasFDerivAt_const (𝕜 := ℝ) (WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)]) pF).fun_add
            ((hasFDerivAt_id (𝕜 := ℝ) pF).const_smul S.σ)
        rw [h1.fderiv, zero_add]
      rw [hfd]; change LinearMap.det (S.σ • (LinearMap.id : Euc 2 →ₗ[ℝ] Euc 2)) = S.σ ^ 2
      rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]; ring
    have hdet_TR_pos : 0 < LinearMap.det (fderiv ℝ T_R pF).toLinearMap := by
      rw [hdet_TR]; exact sq_pos_of_pos S.hσ_pos
    have hL_diff : DifferentiableAt ℝ (e_Eq ∘ (S.Ψ_q ∘ f_S)) (T_L pS) := by
      rw [hTL_pS]
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
        (e_Eq.open_source.mem_nhds hu_in_src)).comp u_s (S.hΨq_sm.comp hfS_sm).contMDiffAt)).differentiableAt (by simp)
    have hR_diff : DifferentiableAt ℝ (e_Eq ∘ (Φ_col ∘ parabSheetF)) (T_R pF) := by
      rw [hTR_pF]
      have hqs_src : (Φ_col ∘ parabSheetF) q_s ∈ e_Eq.source := by
        change Φ_col (parabSheetF q_s) ∈ e_Eq.source; rw [← hsd.2.2.2.1]; exact hu_in_src
      exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heEq_max).contMDiffAt
        (e_Eq.open_source.mem_nhds hqs_src)).comp q_s hF_sm_qs)).differentiableAt (by simp)
    let sheetS : Euc 2 → Euc4 := fun p =>
      WithLp.toLp 2 ![(0 : ℝ), p 0, 1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2)), p 1]
    let sheetF : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]
    have hL_ev : ((e_Eq ∘ (S.Ψ_q ∘ f_S)) ∘ T_L) =ᶠ[𝓝 pS] sheetS := by
      have hpS_lt2 : ‖pS‖ < 2 := by
        have hsq : ‖pS‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pS, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        nlinarith only [norm_nonneg pS, hsq]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpS_lt2))] with p hp
      have hpn : ‖p‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hp
      have hσp_le : ‖S.σ • p‖ ≤ 40 * S.σ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos S.hσ_pos]; nlinarith only [S.hσ_pos, hpn]
      have hσp_rv : S.σ • p ∈ Metric.ball (0 : Euc 2) S.r_v := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith only [hσp_le, S.h40σ_str, S.hρstr_le_rv1, S.hrv1_le, S.hrv1_pos]
      have hzp_38 : WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1] ∈ Metric.closedBall (0 : Euc4) 38 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]‖ ^ 2 = 1 + ‖p‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]; ring
        nlinarith only [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]), norm_nonneg p, hpn, hsq]
      have hEm_p : E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) = S_loc (T_L p) := by
        have hgt0_p := S.hgt₀_eq (S.σ • p) (hσp_le.trans S.h40σ_str)
        have hgt2_p := S.hgt₂_eq (S.σ • p) (hσp_le.trans S.h40σ_str)
        have hright := S.huinv_right (S.σ • p) hσp_rv
        have h1_eq : S_loc (T_L p) 1 = S.σ * p 0 := congrArg (fun w : Euc 2 => w 0) hright
        have h3_eq : S_loc (T_L p) 3 = S.σ * p 1 := congrArg (fun w : Euc 2 => w 1) hright
        have hv13_eq : WithLp.toLp 2 ![S.σ * p 0, S.σ * p 1] = S.σ • p := by ext i; fin_cases i <;> simp
        ext k; fin_cases k
        · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 0 = S_loc (T_L p) 0
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, fig15_9Stretch_one S.hslen_pos,
            fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
          rw [hgt0_p]; rfl
        · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h1_eq]
        · change (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) 2 = S_loc (T_L p) 2
          simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
            WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, fig15_9Stretch_one S.hslen_pos,
            fig15_9CutZ2_one (t := 1) (by norm_num), one_mul, hv13_eq]
          rw [hgt2_p]; change 1 + (S_loc (T_L p) 2 - 1) = S_loc (T_L p) 2; ring
        · simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D, h3_eq]
      have hTL_in_cl : T_L p ∈ Metric.closedBall u_q S.r_u :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith only [S.hrf_le, S.hru_pos])
          (S.hrh_maps (S.σ • p) (mem_closedBall_zero_iff.mpr (hσp_le.trans S.h40σ_rh))))
      have hfS_p : f_S (T_L p) = E_q (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1]) := by
        calc f_S (T_L p) = S.e_arc.symm (S_loc (T_L p)) := (S.e_arc.left_inv (S.hfu_cl_src (T_L p) hTL_in_cl)).symm
          _ = S.e_arc.symm (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) := by rw [hEm_p]
          _ = E_raw (E_model (WithLp.toLp 2 ![(0 : ℝ), p 0, 1, p 1])) :=
              S.hearc_symm _ (Metric.thickening_mono S.hρgood_le_inj K_seg
                (S.hEmodel_maps _ (Metric.closedBall_subset_closedBall (by norm_num) hzp_38)))
      have hΦp_ball40 : sheetS p ∈ Metric.ball (0 : Euc4) 40 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hst : |1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))| ≤ 1 := abs_le.mpr
          ⟨by linarith only [Real.smoothTransition.le_one (1 - (p 0 ^ 2 + p 1 ^ 2))],
           by linarith only [Real.smoothTransition.nonneg (1 - (p 0 ^ 2 + p 1 ^ 2))]⟩
        have hsq : ‖sheetS p‖ ^ 2 = ‖p‖ ^ 2 + (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [sheetS, Real.norm_eq_abs, sq_abs]; ring
        have hst2 : (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith only [abs_nonneg (1 - 2 * Real.smoothTransition (1 - (p 0 ^ 2 + p 1 ^ 2))), hst]
        nlinarith only [norm_nonneg (sheetS p), norm_nonneg p, hpn, hsq, hst2]
      change e_Eq (S.Ψ_q (f_S (T_L p))) = sheetS p
      rw [hfS_p, S.hΨq_on _ hzp_38, S.hΦ15_sheet (p 0) (p 1)]
      exact heEq_apply (sheetS p) hΦp_ball40
    have hR_ev : ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) =ᶠ[𝓝 pF] sheetF := by
      have hpF_lt2 : ‖pF‖ < 2 := by
        have hsq : ‖pF‖ ^ 2 = 1 / 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hs2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          simp only [pF, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Real.norm_eq_abs, sq_abs]
          rw [mul_pow, hs2, one_mul, fingerRoot_sq]; norm_num
        nlinarith only [norm_nonneg pF, hsq]
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hpF_lt2))] with q hq
      have hqn : ‖q‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hq
      have hq0 : |q 0| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 0).trans_lt hqn
      have hq1 : |q 1| < 2 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le q 1).trans_lt hqn
      have hTR0 : |(T_R q) 0| ≤ 1 + W.r_top / 8 := by
        change |p_q 0 + S.c + S.σ * q 0| ≤ 1 + W.r_top / 8
        calc |p_q 0 + S.c + S.σ * q 0| ≤ |p_q 0 + S.c| + |S.σ * q 0| := abs_add_le _ _
          _ = |p_q 0 + S.c| + S.σ * |q 0| := by rw [abs_mul, abs_of_pos S.hσ_pos]
          _ ≤ |p_q 0 + S.c| + 2 * S.σ := by nlinarith only [S.hσ_pos, hq0]
          _ ≤ 1 + W.r_top / 8 := by linarith only [S.h40σ_s, S.hσ_pos, W.hrtop_pos]
      have hTR1 : |(T_R q) 1| ≤ W.r_top / 8 := by
        change |S.σ * q 1| ≤ W.r_top / 8
        rw [abs_mul, abs_of_pos S.hσ_pos]; nlinarith only [S.h40σ_rtop, hq1, S.hσ_pos, W.hrtop_pos]
      have hEq_q : Φ_col (parabSheetF (T_R q)) = E_q (sheetF q) := by
        rw [S.hF_eq_Ψ (T_R q) hTR0 hTR1]
        change W.Ψ_W (parabSheetF (T_R q)) = W.Ψ_W (T_arc4 (E_model (sheetF q)))
        congr 1; ext k; fin_cases k <;> simp [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
          fig15_9Stretch_zero S.hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), T_arc4, fig15_9ArcMap4D,
          parabGuidingArcDiffeo, parabSheetF, T_R, sheetF]
      have hshF_40 : sheetF q ∈ Metric.ball (0 : Euc4) 40 := by
        rw [Metric.mem_ball, dist_zero_right]
        have hsq : ‖sheetF q‖ ^ 2 = ‖q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [sheetF, Real.norm_eq_abs, sq_abs]
        nlinarith only [norm_nonneg (sheetF q), norm_nonneg q, hqn, hsq]
      change e_Eq (Φ_col (parabSheetF (T_R q))) = sheetF q
      rw [hEq_q]; exact heEq_apply (sheetF q) hshF_40
    have hts_sheet : transverseSign (show 2 + 2 = 4 by norm_num)
        ((e_Eq ∘ (S.Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
        if sgn = 1 then (1 : ℤ) else -1 := by
      have hcongr : transverseDiffMap (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (S.Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          transverseDiffMap (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
        ext v; simp [transverseDiffMap, hL_ev.fderiv_eq, hR_ev.fderiv_eq]
      have hEq_ts : transverseSign (show 2 + 2 = 4 by norm_num)
          ((e_Eq ∘ (S.Ψ_q ∘ f_S)) ∘ T_L) ((e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) pS pF =
          transverseSign (show 2 + 2 = 4 by norm_num) sheetS sheetF pS pF := by
        unfold transverseSign; rw [hcongr]
      rw [hEq_ts]; exact transverseSign_fig15_9_sheets sgn hsgn
    have h1 := transverseSign_comp_left_eq (f₁ := e_Eq ∘ (S.Ψ_q ∘ f_S))
      (f₂ := (e_Eq ∘ (Φ_col ∘ parabSheetF)) ∘ T_R) (T := T_L) (x₁ := pS) (x₂ := pF) hL_diff hTL_diff hdet_TL_ne
    have h2 := transverseSign_comp_right_eq (f₁ := e_Eq ∘ (S.Ψ_q ∘ f_S))
      (f₂ := e_Eq ∘ (Φ_col ∘ parabSheetF)) (T := T_R) (x₁ := T_L pS) (x₂ := pF) hR_diff
      (hTR_cd.differentiable (by simp) pF) hdet_TR_pos.ne'
    rw [h1, h2, if_pos hdet_TR_pos, one_mul, hTL_pS, hTR_pF] at hts_sheet
    simp only [hdet_TL_pos_iff] at hts_sheet
    set eps : ℤ := if 0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * (sgn * fingerRoot), (0 : ℝ)])).toLinearMap then 1 else -1
    have heps_sq : eps * eps = 1 := by dsimp [eps]; split_ifs <;> norm_num
    have hts_solve : transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (S.Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s =
        eps * (if sgn = 1 then (1 : ℤ) else -1) := by
      calc _ = (eps * eps) * transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (S.Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s := by rw [heps_sq, one_mul]
        _ = eps * (eps * transverseSign (show 2 + 2 = 4 by norm_num) (e_Eq ∘ (S.Ψ_q ∘ f_S)) (e_Eq ∘ (Φ_col ∘ parabSheetF)) u_s q_s) := by ring
        _ = eps * (if sgn = 1 then (1 : ℤ) else -1) := by rw [hts_sheet]
    rw [hts_solve]; dsimp only [eps, u_s, Function.comp_apply]; ring
  have hsign_pos := hsign_sgn 1 (Or.inl rfl)
  have hsign_neg := hsign_sgn (-1) (Or.inr rfl)
  dsimp only at hsign_pos hsign_neg
  rw [hu_pos_eq, hq_pos_eq, hvp_arg, if_pos rfl] at hsign_pos
  rw [hu_neg_eq, hq_neg_eq, hvn_arg] at hsign_neg
  have hdet_same : (0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * fingerRoot, (0 : ℝ)])).toLinearMap) ↔
      (0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![-(S.σ * fingerRoot), (0 : ℝ)])).toLinearMap) :=
    S.hdet_const _ (hvp_arg ▸ hv_in_rv 1 (Or.inl rfl)) _ (hvn_arg ▸ hv_in_rv (-1) (Or.inr rfl))
  have hsign_pos_ne : manifoldTransverseSign4D orient (S.Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 := by
    rw [hsign_pos]
    have hcs_ne : orient.chartSign e_Eq (S.Ψ_q (f_S u_pos)) ≠ 0 := by
      rcases orient.chartSign_eq_pm_one e_Eq heEq_max _
        (by rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hpos_d.2.2.2.2) with h | h <;> simp [h]
    have he_ne : (if 0 < LinearMap.det (fderiv ℝ S.u_inv (WithLp.toLp 2 ![S.σ * fingerRoot, (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
      split_ifs <;> norm_num
    exact mul_ne_zero (mul_ne_zero hcs_ne he_ne) one_ne_zero
  have hsign_opp : manifoldTransverseSign4D orient (S.Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_pos q_pos =
      -manifoldTransverseSign4D orient (S.Ψ_q ∘ f_S) (Φ_col ∘ parabSheetF) u_neg q_neg := by
    rw [hsign_pos, hsign_neg, ← hcs_eq]
    simp only [← hdet_same]
    rw [if_neg (by norm_num : ¬ ((-1 : ℝ) = 1))]; ring
  -- Step 11: Uniqueness of `(u_pos, q_pos)` and `(u_neg, q_neg)` inside `K_supp`
  have huniq_F : ∀ u ∈ Metric.closedBall u_q S.r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      S.Ψ_q (f_S u) = Φ_col (parabSheetF q) → S.Ψ_q (f_S u) ∈ K_supp →
      (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg) := by
    intro u hu q hq0 hq1 hFeq hInK
    have hfu_in_K : f_S u ∈ K_supp := by
      by_contra hnot; rw [(S.hΨq_out (f_S u) hnot).1] at hInK; exact hnot hInK
    rcases hfu_in_K with ⟨z, hz, hfeq⟩
    obtain ⟨hz0, hz2, hu_eq⟩ := hfS_on_Ksupp u hu z hz hfeq.symm
    have hΨ_val : S.Ψ_q (f_S u) = E_q (S.Φ15 z) := by
      rw [← hfeq]; exact S.hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)
    have hΦz_36 : S.Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
      by_contra hnot
      have := (S.hΦ15_supp (S.Φ15 z) hnot).2; rw [S.Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
    rcases S.hKsupp_no_Ffar _ (hFeq ▸ hInK) q hq0 hq1 rfl with ⟨w, hw_th, hw_eq⟩
    have hF_Eraw : Φ_col (parabSheetF q) = E_raw w := by
      rw [S.hF_eq_Ψ q hq0 hq1]
      change W.Ψ_W (parabSheetF q) = W.Ψ_W (fig15_9ArcMap4D (p_q 0) (p_q 1) S.c w)
      rw [hw_eq]
    have hEm_eq_w : E_model (S.Φ15 z) = w :=
      S.hρinj_inj (Metric.thickening_mono S.hρgood_le_inj K_seg
        (S.hEmodel_maps (S.Φ15 z) (Metric.closedBall_subset_closedBall (by norm_num) hΦz_36))) hw_th
        (hΨ_val.symm.trans (hFeq.trans hF_Eraw))
    have hw_inv : w = T_arc4Inv (parabSheetF q) := by
      have := congrArg T_arc4Inv hw_eq; dsimp only [T_arc4Inv, T_arc4] at this
      rw [fig15_9ArcMap4D_left_inv hL_pos S.c] at this; exact this
    have hw2 : w 2 = 0 := by rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF]
    have hw3 : w 3 = 0 := by rw [hw_inv]; simp [T_arc4Inv, fig15_9ArcMap4DInv, parabSheetF]
    have hΦ3 : (S.Φ15 z) 3 = 0 := by
      have h := congrArg (fun x : Euc4 => x 3) hEm_eq_w
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        WithLp.ofLp_toLp, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, hw3] at h
      exact (mul_eq_zero.mp h).resolve_left S.hσ_pos.ne'
    have hΦ2 : (S.Φ15 z) 2 = 0 := by
      have h := congrArg (fun x : Euc4 => x 2) hEm_eq_w
      have hstr0 : fig15_9Stretch S.s_len ((S.Φ15 z) 2) = 0 := by
        have hmono : StrictMono (fun t : ℝ => t + fig15_9CutZ2 t *
            S.gt₂ (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3])) := by
          refine strictMono_of_deriv_pos fun t => ?_
          have hd : HasDerivAt (fun τ : ℝ => τ + fig15_9CutZ2 τ *
              S.gt₂ (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3]))
              (1 + deriv fig15_9CutZ2 t * S.gt₂ (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3])) t :=
            (hasDerivAt_id t).fun_add (((fig15_9CutZ2_contDiff.differentiable (by simp) t).hasDerivAt).mul_const _)
          rw [hd.deriv]; linarith only [(abs_le.mp (S.hderiv_small t (WithLp.toLp 2 ![S.σ * (S.Φ15 z) 1, S.σ * (S.Φ15 z) 3]))).1]
        apply hmono.injective; dsimp only
        rw [fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero, ← hw2]
        simpa [E_model, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D] using h
      exact (fig15_9Stretch_strictMono S.hslen_pos).injective (hstr0.trans (fig15_9Stretch_zero S.hslen_pos).symm)
    have hΦz_mem : S.Φ15 z ∈ ({WithLp.toLp 2 ![(0 : ℝ), fingerRoot, 0, 0],
        WithLp.toLp 2 ![(0 : ℝ), -fingerRoot, 0, 0]} : Set Euc4) := by
      rw [← S.hΦ15_inter]; exact ⟨⟨z, ⟨hz0, hz2⟩, rfl⟩, ⟨hΦ2, hΦ3⟩⟩
    have hz_coord1 : z 1 = (S.Φ15 z) 1 ∧ z 3 = (S.Φ15 z) 3 := by
      have h := S.hΦ15_sheet (z 1) (z 3)
      have hz_eq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, 1, z 3] := by ext k; fin_cases k <;> simp [hz0, hz2]
      rw [hz_eq, h]; simp
    have hq_from_Φ : q = WithLp.toLp 2 ![p_q 0 + S.c + S.σ * (S.Φ15 z) 0, S.σ * (S.Φ15 z) 1] := by
      have h0 := congrArg (fun x : Euc4 => x 0) hEm_eq_w
      have h1 := congrArg (fun x : Euc4 => x 1) hEm_eq_w
      rw [hw_inv] at h0 h1
      simp only [E_model, Function.comp_apply, H_str, M_scale, fig15_9Straighten4D, fig15_9Scale4D,
        hΦ2, fig15_9Stretch_zero S.hslen_pos, fig15_9CutZ2_zero (t := 0) (by norm_num), zero_mul, add_zero,
        T_arc4Inv, fig15_9ArcMap4DInv, parabGuidingArcDiffeoInv, parabSheetF, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, sub_self, zero_div, sub_zero, mul_one] at h0 h1
      ext k; fin_cases k
      · change q 0 = p_q 0 + S.c + S.σ * (S.Φ15 z) 0; linarith only [h0]
      · change q 1 = S.σ * (S.Φ15 z) 1; linarith only [h1]
    rcases hΦz_mem with hpos_eq | hneg_eq
    · left
      have hz1 : z 1 = fingerRoot := by rw [hz_coord1.1, hpos_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hpos_eq]; rfl
      exact ⟨by rw [hu_eq, hz1, hz3, mul_zero], by rw [hq_from_Φ, hpos_eq]; ext k; fin_cases k <;> simp [q_pos]⟩
    · right
      have hz1 : z 1 = -fingerRoot := by rw [hz_coord1.1, hneg_eq]; rfl
      have hz3 : z 3 = 0 := by rw [hz_coord1.2, hneg_eq]; rfl
      exact ⟨by rw [hu_eq, hz1, hz3, mul_zero, mul_neg], by rw [hq_from_Φ, hneg_eq]; ext k; fin_cases k <;> simp [q_neg]⟩
  -- Step 12: Ambient homotopy `H_q : C(unitInterval × M, M)` from `id` to `S.Ψ_q` supported in `K_supp`!
  have hΦ_36_closed : ∀ z ∈ Metric.closedBall (0 : Euc4) 36, S.Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 := by
    intro z hz; by_contra hnot
    have := (S.hΦ15_supp (S.Φ15 z) hnot).2; rw [S.Φ15.symm_apply_apply] at this; exact hnot (this ▸ hz)
  have hlin_ball40 : ∀ (t : unitInterval) (z : Euc4), z ∈ Metric.ball (0 : Euc4) 40 →
      (1 - (t : ℝ)) • z + (t : ℝ) • S.Φ15 z ∈ Metric.ball (0 : Euc4) 40 := by
    intro t z hz
    by_cases hz36 : z ∈ Metric.closedBall (0 : Euc4) 36
    · have hcomb : (1 - (t : ℝ)) • z + (t : ℝ) • S.Φ15 z ∈ Metric.closedBall (0 : Euc4) 36 :=
        convex_closedBall (0 : Euc4) 36 hz36 (hΦ_36_closed z hz36) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      exact Metric.closedBall_subset_ball (by norm_num) hcomb
    · rw [(S.hΦ15_supp z hz36).1, ← add_smul, sub_add_cancel, one_smul]; exact hz
  let H_fun : unitInterval × M → M := fun p =>
    if p.2 ∈ e_Eq.source then E_q ((1 - (p.1 : ℝ)) • e_Eq p.2 + (p.1 : ℝ) • S.Φ15 (e_Eq p.2)) else p.2
  have hH_out : ∀ t : unitInterval, ∀ y : M, y ∉ K_supp → H_fun (t, y) = y := by
    intro t y hy
    dsimp only [H_fun]
    split_ifs with hsrc
    · have hz_ball : e_Eq y ∈ Metric.ball (0 : Euc4) 40 := by rw [← heEq_tgt]; exact e_Eq.map_source hsrc
      have hEq_inv : E_q (e_Eq y) = y := (heEq_symm (e_Eq y) hz_ball).symm.trans (e_Eq.left_inv hsrc)
      have hz_n36 : e_Eq y ∉ Metric.closedBall (0 : Euc4) 36 := fun h36 =>
        hy ⟨e_Eq y, h36, hEq_inv⟩
      rw [(S.hΦ15_supp (e_Eq y) hz_n36).1, ← add_smul, sub_add_cancel, one_smul, hEq_inv]
    · rfl
  have hH_cont : Continuous H_fun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hsrc : y ∈ e_Eq.source
    · have hU_open : IsOpen (Set.univ ×ˢ e_Eq.source : Set (unitInterval × M)) :=
        isOpen_univ.prod e_Eq.open_source
      have hU_mem : (t, y) ∈ (Set.univ ×ˢ e_Eq.source : Set (unitInterval × M)) := ⟨trivial, hsrc⟩
      have hEv : H_fun =ᶠ[𝓝 (t, y)]
          (fun p : unitInterval × M => E_q ((1 - (p.1 : ℝ)) • e_Eq p.2 + (p.1 : ℝ) • S.Φ15 (e_Eq p.2))) := by
        filter_upwards [hU_open.mem_nhds hU_mem] with p hp; simp [H_fun, hp.2]
      refine (ContinuousOn.continuousAt ?_ (hU_open.mem_nhds hU_mem)).congr hEv.symm
      have he_cont : ContinuousOn (fun p : unitInterval × M => e_Eq p.2) (Set.univ ×ˢ e_Eq.source) :=
        e_Eq.continuousOn.comp continuous_snd.continuousOn (fun _ hp => (by exact hp.2))
      have hcomb_cont : ContinuousOn
          (fun p : unitInterval × M => (1 - (p.1 : ℝ)) • e_Eq p.2 + (p.1 : ℝ) • S.Φ15 (e_Eq p.2))
          (Set.univ ×ˢ e_Eq.source) :=
        ((continuousOn_const.sub (continuous_subtype_val.comp continuous_fst).continuousOn).smul he_cont).add
          ((continuous_subtype_val.comp continuous_fst).continuousOn.smul
            (S.hΦ15_cd.continuous.comp_continuousOn he_cont))
      exact S.hEq_sm.continuousOn.comp hcomb_cont fun p hp =>
        hlin_ball40 p.1 (e_Eq p.2) (by rw [← heEq_tgt]; exact e_Eq.map_source hp.2)
    · have hy_nK : y ∉ K_supp := fun hK =>
        hsrc (by rw [heEq_src]; exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num)) hK)
      have hU_open : IsOpen (Set.univ ×ˢ K_suppᶜ : Set (unitInterval × M)) :=
        isOpen_univ.prod S.hKsupp_cpt.isClosed.isOpen_compl
      have hEv : H_fun =ᶠ[𝓝 (t, y)] Prod.snd := by
        filter_upwards [hU_open.mem_nhds ⟨trivial, hy_nK⟩] with p hp
        exact hH_out p.1 p.2 hp.2
      exact continuous_snd.continuousAt.congr hEv.symm
  let H_q : C(unitInterval × M, M) := ⟨H_fun, hH_cont⟩
  have hHq_0 : ∀ y : M, H_q (0, y) = y := fun y => by
    change H_fun (0, y) = y; dsimp only [H_fun]
    split_ifs with hsrc
    · have hz_ball : e_Eq y ∈ Metric.ball (0 : Euc4) 40 := by rw [← heEq_tgt]; exact e_Eq.map_source hsrc
      have hEq_inv : E_q (e_Eq y) = y := (heEq_symm (e_Eq y) hz_ball).symm.trans (e_Eq.left_inv hsrc)
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact hEq_inv
    · rfl
  have hHq_1 : ∀ y : M, H_q (1, y) = S.Ψ_q y := fun y => by
    change H_fun (1, y) = S.Ψ_q y
    by_cases hyK : y ∈ K_supp
    · rcases hyK with ⟨z, hz, rfl⟩
      have hz40 : z ∈ Metric.ball (0 : Euc4) 40 := Metric.closedBall_subset_ball (by norm_num) hz
      have hsrc : E_q z ∈ e_Eq.source := by rw [heEq_src]; exact ⟨z, hz40, rfl⟩
      have h1 : (1 - ((1 : unitInterval) : ℝ)) • z + ((1 : unitInterval) : ℝ) • S.Φ15 z = S.Φ15 z := by simp
      rw [S.hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)]
      dsimp only [H_fun]; rw [ite_eq_left hsrc, heEq_apply z hz40, h1]
    · rw [hH_out 1 y hyK, (S.hΨq_out y hyK).1]
  have hHq_K : ∀ t : unitInterval, ∀ y : M, y ∈ K_supp → H_q (t, y) ∈ K_supp := by
    rintro t _ ⟨z, hz, rfl⟩
    have hz40 : z ∈ Metric.ball (0 : Euc4) 40 := Metric.closedBall_subset_ball (by norm_num) hz
    have hsrc : E_q z ∈ e_Eq.source := by rw [heEq_src]; exact ⟨z, hz40, rfl⟩
    change H_fun (t, E_q z) ∈ K_supp
    dsimp only [H_fun]; rw [ite_eq_left hsrc, heEq_apply z hz40]
    exact ⟨_, convex_closedBall (0 : Euc4) 36 hz (hΦ_36_closed z hz) (sub_nonneg.mpr t.2.2) t.2.1 (by ring), rfl⟩
  -- Step 13: `V_fill` properties + star-convex cone filler!
  have hKsupp_Vfill : K_supp ⊆ V_fill := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨E_model z, S.hEmodel_maps z (Metric.closedBall_subset_closedBall (by norm_num) hz), rfl⟩
  have hVfill_U : V_fill ⊆ U_nbhd := by rintro _ ⟨w, hw, rfl⟩; exact (S.hVfill_good w hw).2.1
  have hVfill_avoid : Disjoint V_fill K_avoid := Set.disjoint_left.mpr fun _ ⟨w, hw, hwEq⟩ hK => by
    subst hwEq; exact (S.hVfill_good w hw).2.2 hK
  have hVfill_W : V_fill ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨T_arc4 w, (S.hVfill_good w hw).1, rfl⟩
  have hΨq_Vfill : ∀ y ∈ V_fill, S.Ψ_q y ∈ V_fill := fun y hy => by
    by_cases hyK : y ∈ K_supp
    · rcases hyK with ⟨z, hz, rfl⟩
      rw [S.hΨq_on z (Metric.closedBall_subset_closedBall (by norm_num) hz)]
      exact hKsupp_Vfill ⟨S.Φ15 z, hΦ_36_closed z hz, rfl⟩
    · rw [(S.hΨq_out y hyK).1]; exact hy
  have hfbot_seg_Vfill : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f_bot ((1 - t) • φ_F q_pos + t • φ_F q_neg) ∈ V_fill := fun t ht => by
    have hqp_ball : q_pos ∈ Metric.ball (WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)]) S.δ_q := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q_pos - WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)] = WithLp.toLp 2 ![(0 : ℝ), S.σ * fingerRoot] := by
        ext i; fin_cases i <;> simp [q_pos]
      rw [hdiff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), S.σ * fingerRoot]‖ ^ 2 = (S.σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have hn : ‖WithLp.toLp 2 ![(0 : ℝ), S.σ * fingerRoot]‖ = S.σ * fingerRoot := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), S.σ * fingerRoot]), mul_pos S.hσ_pos fingerRoot_pos, hsq]
      rw [hn]; nlinarith only [S.h40σ_q, hfr_lt1, S.hσ_pos]
    have hqn_ball : q_neg ∈ Metric.ball (WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)]) S.δ_q := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : q_neg - WithLp.toLp 2 ![p_q 0 + S.c, (0 : ℝ)] = WithLp.toLp 2 ![(0 : ℝ), -(S.σ * fingerRoot)] := by
        ext i; fin_cases i <;> simp [q_neg]
      rw [hdiff]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), -(S.σ * fingerRoot)]‖ ^ 2 = (S.σ * fingerRoot) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Real.norm_eq_abs, sq_abs, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      have hn : ‖WithLp.toLp 2 ![(0 : ℝ), -(S.σ * fingerRoot)]‖ = S.σ * fingerRoot := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(S.σ * fingerRoot)]), mul_pos S.hσ_pos fingerRoot_pos, hsq]
      rw [hn]; nlinarith only [S.h40σ_q, hfr_lt1, S.hσ_pos]
    exact S.hfbot_Vfill _ (convex_ball _ S.δ_bot (S.hφF_bot q_pos hqp_ball)
      (S.hφF_bot q_neg hqn_ball) (sub_nonneg.mpr ht.2) ht.1 (by ring))
  have hCone_fill : ∀ γ : C(BoundaryS1, M), Set.range γ ⊆ V_fill →
      ∃ D_fill : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) = γ z) ∧
        Set.range D_fill ⊆ V_fill := fun γ hγ =>
    s24c_star_cone_fill_in_thickening S.hρgood_pos S.hρgood_le_inj K_seg rfl
      (W.contMDiffOn_Ψ.continuousOn.comp (fig15_9ArcMap4D_contDiff (p_q 0) (p_q 1) S.c).continuous.continuousOn
        fun z hz => (S.hVfill_good z hz).1)
      S.hearc_src S.hearc_apply γ hγ
  have hqp1_rtop : |q_pos 1| < W.r_top / 16 := by
    change |S.σ * fingerRoot| < W.r_top / 16
    rw [abs_mul, abs_of_pos S.hσ_pos, abs_of_pos fingerRoot_pos]; nlinarith only [S.h40σ_rtop, hfr_lt1, S.hσ_pos]
  have hqn1_rtop : |q_neg 1| < W.r_top / 16 := by
    change |-(S.σ * fingerRoot)| < W.r_top / 16
    rw [abs_neg, abs_mul, abs_of_pos S.hσ_pos, abs_of_pos fingerRoot_pos]; nlinarith only [S.h40σ_rtop, hfr_lt1, S.hσ_pos]
  have hqp1_strip : |q_pos 1| < δ_strip := by
    change |S.σ * fingerRoot| < δ_strip
    rw [abs_mul, abs_of_pos S.hσ_pos, abs_of_pos fingerRoot_pos]; nlinarith only [S.h40σ_strip, hfr_lt1, S.hσ_pos]
  have hqn1_strip : |q_neg 1| < δ_strip := by
    change |-(S.σ * fingerRoot)| < δ_strip
    rw [abs_neg, abs_mul, abs_of_pos S.hσ_pos, abs_of_pos fingerRoot_pos]; nlinarith only [S.h40σ_strip, hfr_lt1, S.hσ_pos]
  exact ⟨S.r_u, S.r_f, S.Ψ_q, H_q, K_supp, V_fill, u_pos, u_neg, q_pos, q_neg,
    S.hru_pos, S.hru_le, S.hrf_pos, S.hrf_le, S.hΨq_sm, S.hΨq_symm_sm,
    hHq_0, hHq_1, hH_out, hHq_K,
    S.hKsupp_cpt, S.hKsupp_U, S.hKsupp_disj_avoid, S.hKsupp_sub_W,
    hKsupp_Vfill, hVfill_U, hVfill_avoid, hVfill_W, hΨq_Vfill,
    S.hΨq_out, S.hKsupp_clean_source, hdisj_W,
    hpos_d.1, hneg_d.1, hupos_ne, S.hfu_Vfill, hfbot_seg_Vfill, hCone_fill,
    S.hsc_lt1, S.hsc_lt1, hqp1_rtop, hqn1_rtop, hqp1_strip, hqn1_strip, hqpos_ne,
    hpos_d.2.2.2.1, hneg_d.2.2.2.1, hpos_d.2.2.2.2, hneg_d.2.2.2.2,
    hsign_pos_ne, hsign_opp, huniq_F⟩

set_option maxHeartbeats 1600000 in
/-- **Framed Disc Wrapper for Paired Filled Fig. 15.9 Push-Off (`s24c_fig15_9_push_disc_with_fill_4d`)**:
Combines `s24c_exists_fig15_9_lower_diffeo_with_fill_4d` with `replaceDiscByGlobalDiffeoOnBall`,
returning `D'`, disc-level homotopy `H_disc : C(unitInterval × ClosedD2, M)`, and the filling tube
`V_fill` (invariant under `D → D'`, handling both distinct-cap and self-cap new finger pairs!). -/
theorem s24c_fig15_9_push_disc_with_fill_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill K_D : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b : FramedDiskBoundary M K_D} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (φ_F : Euc 2 ≃ₜ Euc 2) {f_bot : Euc 2 → M} (hfbot_cont : Continuous f_bot)
    {δ_strip : ℝ} (hδs0 : 0 < δ_strip)
    (hfbot_eq : ∀ q : Euc 2, |q 0| ≤ 1 + δ_strip → |q 1| ≤ δ_strip →
      f_bot (φ_F q) = Φ_col (parabSheetF q))
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite)
    (hKD_cl : IsClosed K_D)
    (hKD_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_D → p ∈ Z_W)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D) (hpq_Z : p_q ∉ Z_W)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {u_q : Euc 2} (huq_lt : ‖u_q‖ < 1)
    (hEq : W.wCore p_q = discCoreMap4D D u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D) p_q u_q)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 → p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0) (hBall0 : Metric.closedBall u_q (2 * r_u0) ⊆ OpenD2)
    (hSrcClean : ∀ u ∈ Metric.closedBall u_q r_u0, ∀ p ∈ parabLens2D,
      discCoreMap4D D u = W.wCore p → u = u_q) :
    ∃ (r_u r_f : ℝ) (D' : CInfFramedDisc b) (H_disc : C(unitInterval × ClosedD2, M))
      (K_supp V_fill : Set M) (u_pos u_neg q_pos q_neg : Euc 2),
      0 < r_u ∧ r_u ≤ r_u0 ∧ 0 < r_f ∧ r_f ≤ r_u / 2 ∧
      IsCompact K_supp ∧ K_supp ⊆ U_nbhd ∧ Disjoint K_supp K_avoid ∧
      K_supp ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      K_supp ⊆ V_fill ∧ V_fill ⊆ U_nbhd ∧ Disjoint V_fill K_avoid ∧
      V_fill ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∧
      (∀ u : ClosedD2, D.core u ∈ V_fill → D'.core u ∈ V_fill) ∧
      (∀ u : ClosedD2, H_disc (0, u) = D.core u) ∧
      (∀ u : ClosedD2, H_disc (1, u) = D'.core u) ∧
      (∀ t : unitInterval, ∀ u : ClosedD2, u.1 ∉ Metric.ball u_q (r_u / 2) → H_disc (t, u) = D.core u) ∧
      (∀ t : unitInterval, ∀ u : ClosedD2, D.core u ∉ K_supp → H_disc (t, u) = D.core u) ∧
      (∀ t : unitInterval, ∀ u : ClosedD2, H_disc (t, u) = D.core u ∨ (D.core u ∈ K_supp ∧ H_disc (t, u) ∈ K_supp)) ∧
      (∀ u ∈ Metric.closedBall u_q r_u0, discCoreMap4D D u ∈ K_supp → u ∈ Metric.ball u_q (r_u / 2)) ∧
      (∀ u : ClosedD2, u.1 ∉ Metric.ball u_q (r_u / 2) → D'.core u = D.core u) ∧
      (∀ p : StandardHandle, p.1.1 ∉ Metric.ball u_q (2 * r_u) → D'.framing p = D.framing p) ∧
      (∀ u : ClosedD2, D'.core u = D.core u ∨ (D.core u ∈ K_supp ∧ D'.core u ∈ K_supp)) ∧
      (Set.range D'.framing ⊆ Set.range D.framing ∪ K_supp) ∧
      (D'.framing '' handleInterior ⊆ D.framing '' handleInterior ∪ K_supp) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, discCoreMap4D D' u ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q r_f ∧ u_neg ∈ Metric.ball u_q r_f ∧ u_pos ≠ u_neg ∧
      (∀ u ∈ Metric.ball u_q r_f, discCoreMap4D D' u ∈ V_fill) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, f_bot ((1 - t) • φ_F q_pos + t • φ_F q_neg) ∈ V_fill) ∧
      (∀ γ : C(BoundaryS1, M), Set.range γ ⊆ V_fill →
        ∃ D_fill : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_fill (boundaryS1ToD2 z) = γ z) ∧
          Set.range D_fill ⊆ V_fill) ∧
      |q_pos 0| < 1 ∧ |q_neg 0| < 1 ∧
      |q_pos 1| < W.r_top / 16 ∧ |q_neg 1| < W.r_top / 16 ∧
      |q_pos 1| < δ_strip ∧ |q_neg 1| < δ_strip ∧ q_pos ≠ q_neg ∧
      discCoreMap4D D' u_pos = Φ_col (parabSheetF q_pos) ∧
      discCoreMap4D D' u_neg = Φ_col (parabSheetF q_neg) ∧
      discCoreMap4D D' u_pos ∈ K_supp ∧ discCoreMap4D D' u_neg ∈ K_supp ∧
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0 ∧
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos =
        -manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_neg q_neg ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
        discCoreMap4D D' u = Φ_col (parabSheetF q) → discCoreMap4D D' u ∈ K_supp →
        (u = u_pos ∧ q = q_pos) ∨ (u = u_neg ∧ q = q_neg)) ∧
      (∀ u v : ClosedD2, u.1 ∈ Metric.closedBall u_q r_u → v.1 ∈ Metric.closedBall u_q r_u →
        D'.core u = D'.core v → D.core u = D.core v) := by
  classical
  have hDcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
    D.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  obtain ⟨r_u, r_f, Ψ_q, H_q, K_supp, V_fill, u_pos, u_neg, q_pos, q_neg,
    hru_pos, hru_le, hrf_pos, hrf_le, hΨ_sm, hΨ_symm_sm,
    hHq_0, hHq_1, hHq_out, hHq_K,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_all, hKsupp_W,
    hKsupp_Vfill, hVfill_U, hVfill_disj_all, hVfill_W, hΨq_Vfill,
    hΨ_out, hKsupp_half, hdisj_W,
    hup_rf, hun_rf, hup_ne, hfu_Vfill, hfbot_seg_Vfill, hCone_fill,
    hqp0, hqn0, hqp1_rtop, hqn1_rtop, hqp1_strip, hqn1_strip, hqp_ne,
    hqp_eq, hqn_eq, hqp_K, hqn_K, hsgn_ne, hsgn_opp, huniq_F⟩ :=
    s24c_exists_fig15_9_lower_diffeo_with_fill_4d W hρc0 hρc1 hΦ_inj orient hpq hpq_nodp hDcore_sm
      hEq htr φ_F hfbot_cont hδs0 hfbot_eq hZ_fin hpq_Z (hK_cl.union hKD_cl)
      (fun p hp hbelow hmem => hmem.elim (hK_disj_W p hp hbelow) (hKD_disj_W p hp))
      hF_disj_W hU_open hU_cov_W hru0 hSrcClean
  have hKsupp_disj_K : Disjoint K_supp K_avoid := Disjoint.mono_right Set.subset_union_left hKsupp_disj_all
  have hKsupp_disj_KD : Disjoint K_supp K_D := Disjoint.mono_right Set.subset_union_right hKsupp_disj_all
  have hVfill_disj_K : Disjoint V_fill K_avoid := Disjoint.mono_right Set.subset_union_left hVfill_disj_all
  have hBall_sub : Metric.closedBall u_q (2 * r_u) ⊆ OpenD2 :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hBall0
  have hAnn_avoid : ∀ u : Euc 2, r_u / 2 ≤ ‖u - u_q‖ → ‖u - u_q‖ ≤ r_u →
      D.extMap (euc2ProdToEuc4 (u, 0)) ∉ K_supp := by
    intro u h1 h2 hmem
    have hlt := Metric.mem_ball.mp (hKsupp_half u
      (Metric.closedBall_subset_closedBall hru_le (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm]))) hmem)
    rw [dist_eq_norm] at hlt; linarith
  obtain ⟨D', hD'_core, hD'_fram, hD'_rng, hD'_int, hD'_bij⟩ :=
    replaceDiscByGlobalDiffeoOnBall D hD_bij hru_pos hBall_sub Ψ_q hΨ_sm hΨ_symm_sm
      hKsupp_cpt.isClosed (fun y hy => (hΨ_out y hy).1) hKsupp_disj_KD hAnn_avoid
  have hcore_eq_disc : ∀ (E : CInfFramedDisc b) (x : ClosedD2), E.core x = discCoreMap4D E x.1 := fun E x => by
    change E.framing (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩) = E.extMap (euc2ProdToEuc4 (x.1, 0))
    exact (E.extMap_eq (x, ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).symm
  have hD'_core_eq_in : ∀ u ∈ Metric.closedBall u_q r_u, discCoreMap4D D' u = Ψ_q (discCoreMap4D D u) := by
    intro u hu
    have hnorm : ‖u - u_q‖ ≤ r_u := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu
    have hu_cl : u ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (hBall_sub (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith)))
    have h1 := hD'_core ⟨u, hu_cl⟩
    rw [hcore_eq_disc D', hcore_eq_disc D] at h1
    rcases lt_or_eq_of_le hnorm with hlt | heq
    · simpa [hlt] using h1
    · have hu_not : discCoreMap4D D u ∉ K_supp := hAnn_avoid u (by linarith) hnorm
      have h1' : discCoreMap4D D' u = discCoreMap4D D u := by simpa [heq] using h1
      rw [h1', (hΨ_out _ hu_not).1]
  have hD'_core_out_half : ∀ u : ClosedD2, u.1 ∉ Metric.ball u_q (r_u / 2) → D'.core u = D.core u := by
    intro u hu_out
    rw [hD'_core u]; split_ifs with hlt
    · have hge : r_u / 2 ≤ ‖u.1 - u_q‖ := by
        by_contra hnot; push Not at hnot
        exact hu_out (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      rw [hcore_eq_disc D u]; exact (hΨ_out _ (hAnn_avoid u.1 hge hlt.le)).1
    · rfl
  -- Disc-level homotopy `H_disc : C(unitInterval × ClosedD2, M)`
  let H_disc_fun : unitInterval × ClosedD2 → M := fun p =>
    if p.2.1 ∈ Metric.ball u_q r_u then H_q (p.1, D.core p.2) else D.core p.2
  have hHdisc_out_half : ∀ (t : unitInterval) (u : ClosedD2),
      u.1 ∉ Metric.ball u_q (r_u / 2) → H_disc_fun (t, u) = D.core u := by
    intro t u hu
    dsimp only [H_disc_fun]
    split_ifs with hin
    · have hlt : ‖u.1 - u_q‖ < r_u := by simpa [dist_eq_norm] using Metric.mem_ball.mp hin
      have hge : r_u / 2 ≤ ‖u.1 - u_q‖ := by
        by_contra hnot; push Not at hnot
        exact hu (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      exact hHq_out t (D.core u) (by rw [hcore_eq_disc D u]; exact hAnn_avoid u.1 hge hlt.le)
    · rfl
  have hHdisc_cont : Continuous H_disc_fun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, u⟩
    by_cases hin : u.1 ∈ Metric.ball u_q r_u
    · have hU_open : IsOpen (Set.univ ×ˢ {v : ClosedD2 | v.1 ∈ Metric.ball u_q r_u} :
          Set (unitInterval × ClosedD2)) :=
        isOpen_univ.prod (Metric.isOpen_ball.preimage continuous_subtype_val)
      have hEv : H_disc_fun =ᶠ[𝓝 (t, u)] (fun p : unitInterval × ClosedD2 => H_q (p.1, D.core p.2)) := by
        filter_upwards [hU_open.mem_nhds ⟨trivial, hin⟩] with p hp
        dsimp only [H_disc_fun]; exact ite_eq_left hp.2
      exact (H_q.continuous.comp (continuous_fst.prodMk (D.core.continuous.comp continuous_snd))).continuousAt.congr hEv.symm
    · have hout_cl : u.1 ∉ Metric.closedBall u_q (r_u / 2) := fun h =>
        hin (Metric.closedBall_subset_ball (by linarith only [hru_pos]) h)
      have hU_open : IsOpen (Set.univ ×ˢ {v : ClosedD2 | v.1 ∉ Metric.closedBall u_q (r_u / 2)} :
          Set (unitInterval × ClosedD2)) :=
        isOpen_univ.prod (Metric.isClosed_closedBall.isOpen_compl.preimage continuous_subtype_val)
      have hEv : H_disc_fun =ᶠ[𝓝 (t, u)] (fun p : unitInterval × ClosedD2 => D.core p.2) := by
        filter_upwards [hU_open.mem_nhds ⟨trivial, hout_cl⟩] with p hp
        exact hHdisc_out_half p.1 p.2 fun h => hp.2 (Metric.ball_subset_closedBall h)
      exact (D.core.continuous.comp continuous_snd).continuousAt.congr hEv.symm
  let H_disc : C(unitInterval × ClosedD2, M) := ⟨H_disc_fun, hHdisc_cont⟩
  have hHdisc_0 : ∀ u : ClosedD2, H_disc (0, u) = D.core u := fun u => by
    change H_disc_fun (0, u) = D.core u; dsimp only [H_disc_fun]; split_ifs <;> [exact hHq_0 _; rfl]
  have hHdisc_1 : ∀ u : ClosedD2, H_disc (1, u) = D'.core u := fun u => by
    change H_disc_fun (1, u) = D'.core u; dsimp only [H_disc_fun]
    rw [hD'_core u]
    by_cases h1 : u.1 ∈ Metric.ball u_q r_u
    · have h2 : ‖u.1 - u_q‖ < r_u := by simpa [dist_eq_norm] using Metric.mem_ball.mp h1
      rw [ite_eq_left h1, ite_eq_left h2]; exact hHq_1 _
    · have h2 : ¬ ‖u.1 - u_q‖ < r_u := fun h => h1 (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      rw [ite_eq_right h1, ite_eq_right h2]
  have hHdisc_out_K : ∀ (t : unitInterval) (u : ClosedD2), D.core u ∉ K_supp → H_disc (t, u) = D.core u :=
    fun t u hK => by
      change H_disc_fun (t, u) = D.core u; dsimp only [H_disc_fun]
      split_ifs <;> [exact hHq_out t _ hK; rfl]
  have hHdisc_cases : ∀ (t : unitInterval) (u : ClosedD2),
      H_disc (t, u) = D.core u ∨ (D.core u ∈ K_supp ∧ H_disc (t, u) ∈ K_supp) := fun t u => by
    by_cases hK : D.core u ∈ K_supp
    · change H_disc_fun (t, u) = D.core u ∨ (D.core u ∈ K_supp ∧ H_disc_fun (t, u) ∈ K_supp)
      dsimp only [H_disc_fun]; split_ifs
      · exact Or.inr ⟨hK, hHq_K t _ hK⟩
      · exact Or.inl rfl
    · exact Or.inl (hHdisc_out_K t u hK)
  have hD'_core_ev_half : ∀ u ∈ Metric.ball u_q (r_u / 2), discCoreMap4D D' =ᶠ[𝓝 u] Ψ_q ∘ discCoreMap4D D := by
    intro u hu
    have hu_in : u ∈ Metric.ball u_q r_u := Metric.ball_subset_ball (by linarith only [hru_pos]) hu
    filter_upwards [Metric.isOpen_ball.mem_nhds hu_in] with w hw
    exact hD'_core_eq_in w (Metric.ball_subset_closedBall hw)
  have hsgn_eq_D' : ∀ u ∈ Metric.ball u_q (r_u / 2), ∀ q : Euc 2,
      manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u q =
        manifoldTransverseSign4D orient (Ψ_q ∘ discCoreMap4D D) (Φ_col ∘ parabSheetF) u q := by
    intro u hu q
    have hval : discCoreMap4D D' u = (Ψ_q ∘ discCoreMap4D D) u :=
      hD'_core_eq_in u (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))
    have hfd_eq : fderiv ℝ (chartAt Euc4 (Ψ_q (discCoreMap4D D u)) ∘ discCoreMap4D D') u =
        fderiv ℝ (chartAt Euc4 (Ψ_q (discCoreMap4D D u)) ∘ (Ψ_q ∘ discCoreMap4D D)) u := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hD'_core_ev_half u hu] with w hw
      exact congrArg (chartAt Euc4 (Ψ_q (discCoreMap4D D u))) hw
    unfold manifoldTransverseSign4D; dsimp only; rw [hval]; congr 1
    unfold transverseSign
    have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ discCoreMap4D D')
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Φ_col ∘ parabSheetF)) u q =
        transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Ψ_q ∘ discCoreMap4D D))
        (chartAt Euc4 ((Ψ_q ∘ discCoreMap4D D) u) ∘ (Φ_col ∘ parabSheetF)) u q := by
      ext v; simp [transverseDiffMap, hfd_eq]
    rw [htd]
  have hup_half : u_pos ∈ Metric.ball u_q (r_u / 2) := Metric.ball_subset_ball hrf_le hup_rf
  have hun_half : u_neg ∈ Metric.ball u_q (r_u / 2) := Metric.ball_subset_ball hrf_le hun_rf
  refine ⟨r_u, r_f, D', H_disc, K_supp, V_fill, u_pos, u_neg, q_pos, q_neg,
    hru_pos, hru_le, hrf_pos, hrf_le,
    hKsupp_cpt, hKsupp_U, hKsupp_disj_K, hKsupp_W,
    hKsupp_Vfill, hVfill_U, hVfill_disj_K, hVfill_W,
    ?_, hHdisc_0, hHdisc_1, hHdisc_out_half, hHdisc_out_K, hHdisc_cases,
    hKsupp_half, hD'_core_out_half, ?_, ?_, hD'_rng, hD'_int, hD'_bij,
    fun u hu p hpL => by rw [hD'_core_eq_in u hu]; exact hdisj_W u hu p hpL,
    hup_rf, hun_rf, hup_ne, ?_, hfbot_seg_Vfill, hCone_fill,
    hqp0, hqn0, hqp1_rtop, hqn1_rtop, hqp1_strip, hqn1_strip, hqp_ne,
    by rw [hD'_core_eq_in u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_half))]; exact hqp_eq,
    by rw [hD'_core_eq_in u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_half))]; exact hqn_eq,
    by rw [hD'_core_eq_in u_pos (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hup_half))]; exact hqp_K,
    by rw [hD'_core_eq_in u_neg (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hun_half))]; exact hqn_K,
    by rw [hsgn_eq_D' u_pos hup_half q_pos]; exact hsgn_ne,
    by rw [hsgn_eq_D' u_pos hup_half q_pos, hsgn_eq_D' u_neg hun_half q_neg]; exact hsgn_opp,
    fun u hu q hq0 hq1 hEq_q hIn_q => huniq_F u hu q hq0 hq1 (hD'_core_eq_in u hu ▸ hEq_q) (hD'_core_eq_in u hu ▸ hIn_q),
    fun u v hu hv hEq => by
      rw [hcore_eq_disc D' u, hcore_eq_disc D' v, hD'_core_eq_in u.1 hu, hD'_core_eq_in v.1 hv] at hEq
      rw [hcore_eq_disc D u, hcore_eq_disc D v]
      exact Ψ_q.injective hEq⟩
  · intro u huV
    rw [hD'_core u]; split_ifs
    · exact hΨq_Vfill _ huV
    · exact huV
  · intro p hp
    exact hD'_fram p (by simpa [Metric.mem_ball, dist_eq_norm] using hp)
  · intro u
    rw [hD'_core u]; split_ifs
    · by_cases hK : D.core u ∈ K_supp
      · right; refine ⟨hK, ?_⟩
        by_contra hnot
        have h := (hΨ_out (Ψ_q (D.core u)) hnot).2
        rw [Ψ_q.symm_apply_apply] at h; exact hnot (h ▸ hK)
      · exact Or.inl (hΨ_out _ hK).1
    · exact Or.inl rfl
  · intro u hu
    rw [hD'_core_eq_in u (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hu))]
    exact hΨq_Vfill _ (hfu_Vfill u hu)

/-- Updates any old `whitneySegLoop f₁ f₂ x₁ x₂ y₁ y₂` filling disc `D_old` under disc homotopies
`H₁ : f₁ → f₁'` and `H₂ : f₂ → f₂'` fixing the endpoints `(x₁, x₂)` and `(y₁, y₂)` and moving
points only inside `K_supp`, emitting a new filling disc `D_new` inside `Set.range D_old ∪ K_supp`! -/
theorem s24c_update_whitneySegLoop_fill_of_homotopy
    {M : Type} [TopologicalSpace M]
    {f₁ f₁' f₂ f₂' : C(ClosedD2, M)}
    {x₁ x₂ y₁ y₂ : ClosedD2}
    {h₁ : f₁ x₁ = f₂ y₁} {h₂ : f₁ x₂ = f₂ y₂}
    {h₁' : f₁' x₁ = f₂' y₁} {h₂' : f₁' x₂ = f₂' y₂}
    (D_old : C(ClosedD2, M))
    (hD_old_bdry : ∀ z : BoundaryS1, D_old (boundaryS1ToD2 z) = whitneySegLoop f₁ f₂ x₁ x₂ y₁ y₂ h₁ h₂ z)
    (H₁ H₂ : C(unitInterval × ClosedD2, M))
    (hH₁_0 : ∀ u, H₁ (0, u) = f₁ u) (hH₁_1 : ∀ u, H₁ (1, u) = f₁' u)
    (hH₂_0 : ∀ u, H₂ (0, u) = f₂ u) (hH₂_1 : ∀ u, H₂ (1, u) = f₂' u)
    (hH₁_x₁ : ∀ t, H₁ (t, x₁) = f₁ x₁) (hH₁_x₂ : ∀ t, H₁ (t, x₂) = f₁ x₂)
    (hH₂_y₁ : ∀ t, H₂ (t, y₁) = f₂ y₁) (hH₂_y₂ : ∀ t, H₂ (t, y₂) = f₂ y₂)
    {K_supp : Set M}
    (hH₁_cases : ∀ t u, H₁ (t, u) = f₁ u ∨ H₁ (t, u) ∈ K_supp)
    (hH₂_cases : ∀ t u, H₂ (t, u) = f₂ u ∨ H₂ (t, u) ∈ K_supp) :
    ∃ D_new : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_new (boundaryS1ToD2 z) = whitneySegLoop f₁' f₂' x₁ x₂ y₁ y₂ h₁' h₂' z) ∧
      Set.range D_new ⊆ Set.range D_old ∪ K_supp := by
  have ht_bounds : ∀ z : BoundaryS1, 0 ≤ (1 - (z : Euc 2) 0) / 2 ∧ (1 - (z : Euc 2) 0) / 2 ≤ 1 := fun z => by
    have h0 : |(z : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
    have h0' := abs_le.mp h0
    exact ⟨by linarith, by linarith⟩
  let segF : BoundaryS1 → ClosedD2 := fun z => closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2) (ht_bounds z).1 (ht_bounds z).2
  let segG : BoundaryS1 → ClosedD2 := fun z => closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) (ht_bounds z).1 (ht_bounds z).2
  have hseg_cont : ∀ (a b : ClosedD2), Continuous (fun z : BoundaryS1 =>
      closedD2Seg a b ((1 - (z : Euc 2) 0) / 2) (ht_bounds z).1 (ht_bounds z).2) := fun a b => by
    refine Continuous.subtype_mk ?_ _
    have ht : Continuous (fun z : BoundaryS1 => (1 - (z : Euc 2) 0) / 2) :=
      (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2
    exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const)
  -- Reverse time so `0 ↦ whitneySegLoop f₁' f₂'` and `1 ↦ whitneySegLoop f₁ f₂`!
  let H_hom : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => if (0 : ℝ) ≤ (p.2 : Euc 2) 1
        then H₁ (unitInterval.symm p.1, segF p.2)
        else H₂ (unitInterval.symm p.1, segG p.2), by
      refine Continuous.if_le
        (H₁.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          ((hseg_cont x₁ x₂).comp continuous_snd)))
        (H₂.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          ((hseg_cont y₁ y₂).comp continuous_snd)))
        continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) ?_
      rintro ⟨t, z⟩ hz
      have hsq : ((z : Euc 2) 0) ^ 2 + ((z : Euc 2) 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
        rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
        simpa [Real.norm_eq_abs, sq_abs] using h.symm
      have h0sq : ((z : Euc 2) 0) ^ 2 = 1 := by nlinarith [hz]
      rcases sq_eq_one_iff.mp h0sq with hpos | hneg
      · have hF : segF z = x₁ := Subtype.ext (by simp [segF, closedD2Seg, hpos])
        have hG : segG z = y₁ := Subtype.ext (by simp [segG, closedD2Seg, hpos])
        rw [hF, hG, hH₁_x₁, hH₂_y₁, h₁]
      · have hF : segF z = x₂ := Subtype.ext (by simp [segF, closedD2Seg, hneg])
        have hG : segG z = y₂ := Subtype.ext (by simp [segG, closedD2Seg, hneg])
        rw [hF, hG, hH₁_x₂, hH₂_y₂, h₂]⟩
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = whitneySegLoop f₁' f₂' x₁ x₂ y₁ y₂ h₁' h₂' z := fun z => by
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H₁ (unitInterval.symm 0, segF z) else H₂ (unitInterval.symm 0, segG z)) = _
    rw [unitInterval.symm_zero, hH₁_1, hH₂_1]; rfl
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_old (boundaryS1ToD2 z) := fun z => by
    rw [hD_old_bdry z]
    change (if (0 : ℝ) ≤ (z : Euc 2) 1 then H₁ (unitInterval.symm 1, segF z) else H₂ (unitInterval.symm 1, segG z)) = _
    rw [unitInterval.symm_one, hH₁_0, hH₂_0]; rfl
  obtain ⟨D_new, hDnew_bdry, hDnew_sub⟩ :=
    SwarmV5.swarm_glue_disc_and_boundary_homotopy D_old (whitneySegLoop f₁' f₂' x₁ x₂ y₁ y₂ h₁' h₂') H_hom hH0 hH1
  refine ⟨D_new, hDnew_bdry, ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hDnew_sub w with h1 | ⟨⟨t, z⟩, hEq⟩
  · exact Or.inl h1
  · rw [← hEq]
    change (if (0 : ℝ) ≤ (z : Euc 2) 1
        then H₁ (unitInterval.symm t, segF z) else H₂ (unitInterval.symm t, segG z)) ∈ Set.range D_old ∪ K_supp
    split_ifs with hz
    · rcases hH₁_cases (unitInterval.symm t) (segF z) with hEq1 | hK
      · left; rw [hEq1]
        refine ⟨boundaryS1ToD2 z, ?_⟩
        rw [hD_old_bdry z]
        change (if (0 : ℝ) ≤ (z : Euc 2) 1 then f₁ (segF z) else f₂ (segG z)) = f₁ (segF z)
        rw [ite_eq_left hz]
      · exact Or.inr hK
    · rcases hH₂_cases (unitInterval.symm t) (segG z) with hEq2 | hK
      · left; rw [hEq2]
        refine ⟨boundaryS1ToD2 z, ?_⟩
        rw [hD_old_bdry z]
        change (if (0 : ℝ) ≤ (z : Euc 2) 1 then f₁ (segF z) else f₂ (segG z)) = f₂ (segG z)
        rw [ite_eq_right hz]
      · exact Or.inr hK

end S24CFig159FilledDiffeo

#print axioms s24c_exists_fig15_9_lower_diffeo_with_fill_4d
#print axioms s24c_fig15_9_push_disc_with_fill_4d
#print axioms s24c_update_whitneySegLoop_fill_of_homotopy

end Poincare4DModern.Core
