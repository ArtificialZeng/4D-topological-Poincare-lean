import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AmbientTransv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Transversality-preserving point avoidance with a restricted open
ambient support. Unlike the generic ambient transversality theorem,
the stationary probe surfaces need not lie entirely inside the
support: they are already transverse. This is needed to perturb an
active Whitney core off a finite foreign self-double-point set without
affecting the original sheets and guiding curves outside that support.

The single-point proof is the existing verified local perturbation in
BKKPR17_18AmbientTransv4D. Its public corollary there only treats the
case where the whole stationary family is in the support. Here its
stronger primitive is reused, followed by finite point avoidance.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

theorem stage3_exists_diffeo_avoid_single_point_preserving_transverse
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {A B : ℕ}
    {α : Fin A → Euc2 → M} {KA UA : Fin A → Set (Euc2)}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α i) (UA i))
    {β : Fin B → Euc2 → M} {KB UB : Fin B → Set (Euc2)}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j)) (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (β j) (UB j))
    (htr : ∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (α i) (β j) x y)
    {S_prev : Set M} (hS_fin : S_prev.Finite)
    (havoid_prev : ∀ (i : Fin A), ∀ x ∈ KA i, α i x ∉ S_prev)
    {Ω : Set M} (hΩ_open : IsOpen Ω) {p : M} (hpΩ : p ∈ Ω) :
    ∃ (K_supp : Set M) (φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      (∀ x ∉ K_supp, φ x = x) ∧
      (∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (φ ∘ α i) (β j) x y) ∧
      (∀ (i : Fin A), ∀ x ∈ KA i, φ (α i x) ∉ S_prev) ∧
      (∀ (i : Fin A), ∀ x ∈ KA i, φ (α i x) ≠ p) := by
  classical
  let e := chartAt Euc4 p
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ e.source := mem_chart_source Euc4 p
  let u₀ : Euc4 := e p
  have hO_tgt : IsOpen (e.target ∩ e.symm ⁻¹' Ω) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hΩ_open
  have hu₀_O : u₀ ∈ e.target ∩ e.symm ⁻¹' Ω :=
    ⟨e.map_source hp_src, by simpa [u₀, e.left_inv hp_src] using hpΩ⟩
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hO_tgt u₀ hu₀_O
  let r : ℝ := r₂ / 3
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hcb2_sub : Metric.closedBall u₀ (2 * r) ⊆ e.target ∩ e.symm ⁻¹' Ω :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hr₂_sub
  let C_ch : SmoothChart4D M (∅ : Set M) :=
    { e := e
      e_mem_atlas := he_max
      center := u₀
      radius := 2 * r
      radius_pos := by positivity
      scale := 1
      scale_pos := zero_lt_one
      closedBall_subset_target := fun z hz => (hcb2_sub hz).1
      disjoint_K := disjoint_empty _ }
  obtain ⟨δ_v, hδv_pos, hδv_diffeo⟩ := ambientBumpShift4D_is_diffeo u₀ hr_pos
  have hbb_cd := contDiff_boxBump4D u₀ r
  obtain ⟨B_b, hB_b⟩ := (isCompact_closedBall u₀ r).exists_bound_of_continuousOn
    (hbb_cd.continuous_fderiv (by simp)).continuousOn
  let M_b : ℝ := max 1 B_b
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbb_fd_le : ∀ z : Euc4, ‖fderiv ℝ (boxBump4D u₀ r) z‖ ≤ M_b := fun z => by
    by_cases hz : z ∈ Metric.closedBall u₀ r
    · exact (hB_b z hz).trans (le_max_right _ _)
    · have hev : boxBump4D u₀ r =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz) fun w hw =>
          boxBump4D_eq_zero_of_not_mem_ball hr_pos fun hb => hw (Metric.ball_subset_closedBall hb)
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp [hMb_pos.le]
  have hbb_le1 : ∀ z : Euc4, |boxBump4D u₀ r z| ≤ 1 := fun z => by
    unfold boxBump4D
    have b0 := smoothBoxBump1D_bounds (u₀ 0 - r / 2) (u₀ 0 + r / 2) (z 0)
    have b1 := smoothBoxBump1D_bounds (u₀ 1 - r / 2) (u₀ 1 + r / 2) (z 1)
    have b2 := smoothBoxBump1D_bounds (u₀ 2 - r / 2) (u₀ 2 + r / 2) (z 2)
    have b3 := smoothBoxBump1D_bounds (u₀ 3 - r / 2) (u₀ 3 + r / 2) (z 3)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg b0.1 b1.1) b2.1) b3.1)]
    have h01 : smoothBoxBump1D (u₀ 0 - r / 2) (u₀ 0 + r / 2) (z 0) *
        smoothBoxBump1D (u₀ 1 - r / 2) (u₀ 1 + r / 2) (z 1) ≤ 1 := by
      nlinarith only [b0.1, b0.2, b1.1, b1.2]
    have h012 : smoothBoxBump1D (u₀ 0 - r / 2) (u₀ 0 + r / 2) (z 0) *
        smoothBoxBump1D (u₀ 1 - r / 2) (u₀ 1 + r / 2) (z 1) *
        smoothBoxBump1D (u₀ 2 - r / 2) (u₀ 2 + r / 2) (z 2) ≤ 1 := by
      nlinarith only [h01, mul_nonneg b0.1 b1.1, b2.1, b2.2]
    nlinarith only [h012, mul_nonneg (mul_nonneg b0.1 b1.1) b2.1, b3.1, b3.2]
  let K_supp : Set M := e.symm '' Metric.closedBall u₀ r
  have hKsupp_cpt : IsCompact K_supp :=
    (isCompact_closedBall u₀ r).image_of_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1)
  have hKsupp_sub : K_supp ⊆ Ω := fun _ ⟨z, hz, hEq⟩ =>
    hEq ▸ (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).2
  let K32 : Set M := e.symm '' Metric.closedBall u₀ (3 * r / 2)
  have hK32_cpt : IsCompact K32 :=
    (isCompact_closedBall u₀ (3 * r / 2)).image_of_continuousOn
      (e.continuousOn_symm.mono fun z hz => (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1)
  -- Margin `δ_prev > 0` keeping `φ_v (α i x) ∉ S_prev`.
  obtain ⟨δ_prev, hδprev_pos, hδprev_ok⟩ : ∃ δ_prev > 0, ∀ v : Euc4, ‖v‖ < δ_prev →
      ∀ (i : Fin A), ∀ x ∈ KA i,
        α i x ∈ e.symm '' Metric.ball u₀ r →
        e.symm (ambientBumpShift4D u₀ r v (e (α i x))) ∉ S_prev := by
    let S_in : Set Euc4 := e '' (S_prev ∩ K32)
    have hSin_closed : IsClosed S_in := ((hS_fin.subset inter_subset_left).image e).isClosed
    let A_in : Set Euc4 := ⋃ i : Fin A, e '' (α i '' KA i ∩ K_supp)
    have hAin_cpt : IsCompact A_in := by
      refine isCompact_iUnion fun i => ?_
      have hc : IsCompact (α i '' KA i ∩ K_supp) :=
        ((hKA_cpt i).image_of_continuousOn ((hα_sm i).continuousOn.mono (hKA_sub i))).inter_right hKsupp_cpt.isClosed
      exact hc.image_of_continuousOn (e.continuousOn.mono fun y hy => by
        rcases hy.2 with ⟨z, hz, rfl⟩
        exact e.map_target (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1)
    have hdisj : A_in ⊆ S_inᶜ := by
      rintro _ hmem ⟨q, ⟨hqS, hqK⟩, hEq⟩
      rcases mem_iUnion.mp hmem with ⟨i, y, ⟨⟨x, hxK, rfl⟩, hyK⟩, hyEq⟩
      have hy_src : α i x ∈ e.source := by
        rcases hyK with ⟨z, hz, hzEq⟩; rw [← hzEq]
        exact e.map_target (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
      have hq_src : q ∈ e.source := by
        rcases hqK with ⟨z, hz, hzEq⟩; rw [← hzEq]
        exact e.map_target (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
      have hαq : α i x = q := e.injOn hy_src hq_src (hyEq.trans hEq.symm)
      exact havoid_prev i x hxK (hαq.symm ▸ hqS)
    obtain ⟨δ, hδ0, hδ_sub⟩ := hAin_cpt.exists_thickening_subset_open hSin_closed.isOpen_compl hdisj
    refine ⟨min δ (r / 4), lt_min hδ0 (by positivity), fun v hv i x hxK hxball hmemS => ?_⟩
    rcases hxball with ⟨z, hz, hzEq⟩
    have hz_tgt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))).1
    have hze : e (α i x) = z := by rw [← hzEq, e.right_inv hz_tgt]
    have hdist_v : dist (ambientBumpShift4D u₀ r v z) z < min δ (r / 4) := by
      rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      calc |boxBump4D u₀ r z| * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbb_le1 z) (norm_nonneg v)
        _ < min δ (r / 4) := by linarith only [hv]
    have hshift_32 : ambientBumpShift4D u₀ r v z ∈ Metric.closedBall u₀ (3 * r / 2) := by
      rw [Metric.mem_closedBall]
      have h1 : dist z u₀ < r := Metric.mem_ball.mp hz
      have h2 : dist (ambientBumpShift4D u₀ r v z) z < r / 4 := lt_of_lt_of_le hdist_v (min_le_right _ _)
      linarith [dist_triangle (ambientBumpShift4D u₀ r v z) z u₀]
    have hsh_tgt : ambientBumpShift4D u₀ r v z ∈ e.target :=
      (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hshift_32)).1
    rw [hze] at hmemS
    exact hδ_sub (Metric.mem_thickening_iff.mpr ⟨z, mem_iUnion.mpr ⟨i, α i x, ⟨⟨x, hxK, rfl⟩, ⟨z, Metric.ball_subset_closedBall hz, hzEq⟩⟩, hze⟩,
      lt_of_lt_of_le hdist_v (min_le_left _ _)⟩)
      ⟨e.symm (ambientBumpShift4D u₀ r v z), ⟨hmemS, ⟨_, hshift_32, rfl⟩⟩, e.right_inv hsh_tgt⟩
  -- Margin `δ_tr > 0` preserving `IsManifoldTransverseAt 4` for ALL `(i, j)`.
  have hδ_pair : ∀ (i : Fin A) (j : Fin B), ∃ δ_ij > 0, ∀ v : Euc4, ‖v‖ < δ_ij →
      ∀ (φ : SmoothDiffeo4D M),
        (∀ y ∈ C_ch.imgOpenBall, φ y = e.symm (ambientBumpShift4D u₀ r v (e y))) →
        (∀ y ∉ e.symm '' Metric.ball u₀ r, φ y = y) →
        ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (φ ∘ α i) (β j) x y := fun i j => by
    let U₁ : Set (Euc2) := UA i ∩ α i ⁻¹' (e.source ∩ e ⁻¹' Metric.ball u₀ (2 * r))
    let K₁ : Set (Euc2) := KA i ∩ α i ⁻¹' K32
    let U₂ : Set (Euc2) := UB j ∩ β j ⁻¹' (e.source ∩ e ⁻¹' Metric.ball u₀ (2 * r))
    let K₂ : Set (Euc2) := KB j ∩ β j ⁻¹' K32
    have hU₁ : IsOpen U₁ := (hα_sm i).continuousOn.isOpen_inter_preimage (hUA_open i)
      (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    have hU₂ : IsOpen U₂ := (hβ_sm j).continuousOn.isOpen_inter_preimage (hUB_open j)
      (e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball)
    have hK₁_cl : IsClosed K₁ :=
      ((hα_sm i).continuousOn.mono (hKA_sub i)).preimage_isClosed_of_isClosed (hKA_cpt i).isClosed hK32_cpt.isClosed
    have hK₂_cl : IsClosed K₂ :=
      ((hβ_sm j).continuousOn.mono (hKB_sub j)).preimage_isClosed_of_isClosed (hKB_cpt j).isClosed hK32_cpt.isClosed
    have hK₁ : IsCompact K₁ := (hKA_cpt i).of_isClosed_subset hK₁_cl inter_subset_left
    have hK₂ : IsCompact K₂ := (hKB_cpt j).of_isClosed_subset hK₂_cl inter_subset_left
    have hKU₁ : K₁ ⊆ U₁ := fun x ⟨hxK, hx32⟩ => by
      rcases hx32 with ⟨z, hz, hzEq⟩
      have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
      refine ⟨hKA_sub i hxK, hzEq ▸ e.map_target hzt, ?_⟩
      rw [mem_preimage, ← hzEq, e.right_inv hzt]
      exact Metric.closedBall_subset_ball (by linarith) hz
    have hKU₂ : K₂ ⊆ U₂ := fun y ⟨hyK, hy32⟩ => by
      rcases hy32 with ⟨z, hz, hzEq⟩
      have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
      refine ⟨hKB_sub j hyK, hzEq ▸ e.map_target hzt, ?_⟩
      rw [mem_preimage, ← hzEq, e.right_inv hzt]
      exact Metric.closedBall_subset_ball (by linarith) hz
    have hf₁_cd : ContDiffOn ℝ ∞ (e ∘ α i) U₁ := by
      have hmd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ α i) U₁ :=
        (contMDiffOn_of_mem_maximalAtlas he_max).comp ((hα_sm i).mono inter_subset_left) fun x hx => hx.2.1
      exact contMDiffOn_iff_contDiffOn.mp hmd
    have hf₂_cd : ContDiffOn ℝ ∞ (e ∘ β j) U₂ := by
      have hmd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ β j) U₂ :=
        (contMDiffOn_of_mem_maximalAtlas he_max).comp ((hβ_sm j).mono inter_subset_left) fun y hy => hy.2.1
      exact contMDiffOn_iff_contDiffOn.mp hmd
    have htr_chart : ∀ x ∈ K₁, ∀ y ∈ K₂, IsTransverseAt (e ∘ α i) (e ∘ β j) x y := fun x hx y hy =>
      (isManifoldTransverseAt_iff_chart
        ((hα_sm i).contMDiffAt ((hUA_open i).mem_nhds (hKA_sub i hx.1)))
        ((hβ_sm j).contMDiffAt ((hUB_open j).mem_nhds (hKB_sub j hy.1)))
        he_max (hKU₁ hx).2.1 (hKU₂ hy).2.1).mp (htr i j x hx.1 y hy.1)
    obtain ⟨η, hη0, hη_ok⟩ := exists_c1_margin_transverse_compact (by omega : 2 + 2 = 4)
      hU₁ hK₁ hKU₁ hU₂ hK₂ hKU₂ (hf₁_cd.of_le (by simp)) (hf₂_cd.of_le (by simp)) htr_chart
    obtain ⟨M_α0, hMα0⟩ := hK₁.exists_bound_of_continuousOn
      ((hf₁_cd.continuousOn_fderiv_of_isOpen hU₁ (by simp)).mono hKU₁)
    let M_α : ℝ := max 1 M_α0
    have hMα_pos : 0 < M_α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ_ij : ℝ := min (r / 4) (min η (η / (2 * M_b * M_α)))
    have hδij_pos : 0 < δ_ij := lt_min (by positivity) (lt_min hη0 (by positivity))
    refine ⟨δ_ij, hδij_pos, fun v hv φ hφ_on hφ_out x hxK y hyK => ?_⟩
    by_cases hx32 : α i x ∈ K32
    · by_cases hy32 : β j y ∈ K32
      · have hx1 : x ∈ K₁ := ⟨hxK, hx32⟩
        have hy2 : y ∈ K₂ := ⟨hyK, hy32⟩
        have hφ_cd_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (φ ∘ α i) x :=
          φ.contMDiff_fwd.contMDiffAt.comp x ((hα_sm i).contMDiffAt ((hUA_open i).mem_nhds (hKA_sub i hxK)))
        have hβ_cd_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (β j) y :=
          (hβ_sm j).contMDiffAt ((hUB_open j).mem_nhds (hKB_sub j hyK))
        have hφα_src : φ (α i x) ∈ e.source := by
          rcases hx32 with ⟨z, hz, hzEq⟩
          have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
          have hz_open : α i x ∈ C_ch.imgOpenBall := ⟨z, Metric.closedBall_subset_ball (by linarith) hz, hzEq⟩
          rw [hφ_on _ hz_open, ← hzEq, e.right_inv hzt]
          have hsh : ambientBumpShift4D u₀ r v z ∈ Metric.closedBall u₀ (2 * r) := by
            rw [Metric.mem_closedBall]
            have h1 : dist z u₀ ≤ 3 * r / 2 := Metric.mem_closedBall.mp hz
            have h2 : dist (ambientBumpShift4D u₀ r v z) z ≤ ‖v‖ := by
              rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg v) (hbb_le1 z)
            have hv4 : ‖v‖ < r / 4 := lt_of_lt_of_le hv (min_le_left _ _)
            linarith [dist_triangle (ambientBumpShift4D u₀ r v z) z u₀]
          exact e.map_target (hcb2_sub hsh).1
        rw [isManifoldTransverseAt_iff_chart hφ_cd_at hβ_cd_at he_max hφα_src (hKU₂ hy2).2.1]
        refine hη_ok (e ∘ (φ ∘ α i)) (fun x' hx' => ?_) x hx1 y hy2
        have hx'U : x' ∈ U₁ := hKU₁ hx'
        have hev : (e ∘ (φ ∘ α i)) =ᶠ[𝓝 x'] (ambientBumpShift4D u₀ r v) ∘ (e ∘ α i) := by
          let W_x : Set (Euc2) := U₁ ∩ (e ∘ α i) ⁻¹' Metric.ball u₀ (7 * r / 4)
          have hWx_open : IsOpen W_x := (hf₁_cd.continuousOn.isOpen_inter_preimage hU₁ Metric.isOpen_ball)
          have hx'Wx : x' ∈ W_x := by
            refine ⟨hx'U, ?_⟩
            rcases hx'.2 with ⟨z, hz, hzEq⟩
            have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) hz)).1
            change e (α i x') ∈ Metric.ball u₀ (7 * r / 4)
            rw [← hzEq, e.right_inv hzt]; exact Metric.closedBall_subset_ball (by linarith) hz
          filter_upwards [hWx_open.mem_nhds hx'Wx] with z hz
          have hz_open : α i z ∈ C_ch.imgOpenBall := by
            refine ⟨e (α i z), Metric.ball_subset_ball (by linarith) hz.2, e.left_inv hz.1.2.1⟩
          have hsh_2r : ambientBumpShift4D u₀ r v (e (α i z)) ∈ Metric.closedBall u₀ (2 * r) := by
            rw [Metric.mem_closedBall]
            have h1 : dist (e (α i z)) u₀ < 7 * r / 4 := Metric.mem_ball.mp hz.2
            have h2 : dist (ambientBumpShift4D u₀ r v (e (α i z))) (e (α i z)) ≤ ‖v‖ := by
              rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg v) (hbb_le1 _)
            have hv4 : ‖v‖ < r / 4 := lt_of_lt_of_le hv (min_le_left _ _)
            linarith [dist_triangle (ambientBumpShift4D u₀ r v (e (α i z))) (e (α i z)) u₀]
          change e (φ (α i z)) = ambientBumpShift4D u₀ r v (e (α i z))
          rw [hφ_on _ hz_open, e.right_inv (hcb2_sub hsh_2r).1]
        constructor
        · rw [hev.eq_of_nhds]; change ‖ambientBumpShift4D u₀ r v (e (α i x')) - e (α i x')‖ < η
          unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          have hvη : ‖v‖ < η := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
          calc |boxBump4D u₀ r (e (α i x'))| * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbb_le1 _) (norm_nonneg v)
            _ < η := by linarith only [hvη]
        · rw [hev.fderiv_eq]
          have hd1 : DifferentiableAt ℝ (e ∘ α i) x' :=
            (hf₁_cd.contDiffAt (hU₁.mem_nhds hx'U)).differentiableAt (by simp)
          have hd2 : HasFDerivAt (ambientBumpShift4D u₀ r v)
              (ContinuousLinearMap.id ℝ Euc4 + (fderiv ℝ (boxBump4D u₀ r) (e (α i x'))).smulRight v) (e (α i x')) :=
            (hasFDerivAt_id _).add ((hbb_cd.differentiable (by simp) _).hasFDerivAt.smul_const v)
          rw [fderiv_comp x' hd2.differentiableAt hd1]
          dsimp only [Function.comp_apply]
          rw [hd2.fderiv, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp, add_sub_cancel_left]
          have hnorm_sm : ‖(fderiv ℝ (boxBump4D u₀ r) (e (α i x'))).smulRight v‖ ≤ M_b * ‖v‖ := by
            rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
            intro ξ
            change ‖(fderiv ℝ (boxBump4D u₀ r) (e (α i x')) ξ) • v‖ ≤ M_b * ‖v‖ * ‖ξ‖
            rw [norm_smul, Real.norm_eq_abs]
            have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (boxBump4D u₀ r) (e (α i x'))) ξ
            rw [Real.norm_eq_abs] at h1
            have h2 := mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right (hbb_fd_le _) (norm_nonneg ξ))) (norm_nonneg v)
            linarith only [h2]
          have hnorm_f : ‖fderiv ℝ (e ∘ α i) x'‖ ≤ M_α := (hMα0 x' hx').trans (le_max_right _ _)
          have hv_m : ‖v‖ < η / (2 * M_b * M_α) := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
          have hprod_lt : (M_b * ‖v‖) * M_α < η := by
            have h1 : M_b * ‖v‖ * M_α < M_b * (η / (2 * M_b * M_α)) * M_α := by
              have hpos : 0 < M_b * M_α := by positivity
              nlinarith only [hv_m, hpos]
            have h2 : M_b * (η / (2 * M_b * M_α)) * M_α = η / 2 := by
              field_simp [hMb_pos.ne', hMα_pos.ne']
            linarith only [h1, h2, hη0]
          calc ‖((fderiv ℝ (boxBump4D u₀ r) (e (α i x'))).smulRight v).comp (fderiv ℝ (e ∘ α i) x')‖
              ≤ ‖(fderiv ℝ (boxBump4D u₀ r) (e (α i x'))).smulRight v‖ * ‖fderiv ℝ (e ∘ α i) x'‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (M_b * ‖v‖) * M_α := mul_le_mul hnorm_sm hnorm_f (norm_nonneg _) (by positivity)
            _ < η := hprod_lt
      · -- `α i x ∈ K32` and `β j y ∉ K32`: impossible for `φ (α i x) = β j y`!
        intro hEq
        dsimp only [Function.comp_apply] at hEq
        by_cases hball : α i x ∈ e.symm '' Metric.ball u₀ r
        · rcases hball with ⟨z, hz, hzEq⟩
          have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))).1
          have hz_open : α i x ∈ C_ch.imgOpenBall := ⟨z, Metric.ball_subset_ball (by linarith) hz, hzEq⟩
          rw [hφ_on _ hz_open, ← hzEq, e.right_inv hzt] at hEq
          have hsh : ambientBumpShift4D u₀ r v z ∈ Metric.closedBall u₀ (3 * r / 2) := by
            rw [Metric.mem_closedBall]
            have h1 : dist z u₀ < r := Metric.mem_ball.mp hz
            have h2 : dist (ambientBumpShift4D u₀ r v z) z ≤ ‖v‖ := by
              rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              exact mul_le_of_le_one_left (norm_nonneg v) (hbb_le1 z)
            have hv4 : ‖v‖ < r / 4 := lt_of_lt_of_le hv (min_le_left _ _)
            linarith [dist_triangle (ambientBumpShift4D u₀ r v z) z u₀]
          exact False.elim (hy32 (hEq ▸ ⟨_, hsh, rfl⟩))
        · rw [hφ_out _ hball] at hEq; exact False.elim (hy32 (hEq ▸ hx32))
    · -- `α i x ∉ K32`: `φ = id` on an open neighborhood of `α i x`!
      have hev_φ : φ =ᶠ[𝓝 (α i x)] id :=
        Filter.eventually_of_mem (hK32_cpt.isClosed.isOpen_compl.mem_nhds hx32) fun y hy =>
          hφ_out y fun hb => hy (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))) hb)
      have hev_α : (φ ∘ α i) =ᶠ[𝓝 x] α i :=
        (((hα_sm i).continuousOn.continuousAt ((hUA_open i).mem_nhds (hKA_sub i hxK))).eventually hev_φ)
      have hEq_x : φ (α i x) = α i x := hev_α.eq_of_nhds
      intro hxy
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (φ (α i x)) ∘ (φ ∘ α i)) x).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (φ (α i x)) ∘ β j) y).toLinearMap = ⊤
      have hfd_eq : fderiv ℝ (chartAt Euc4 (φ (α i x)) ∘ (φ ∘ α i)) x =
          fderiv ℝ (chartAt Euc4 (α i x) ∘ α i) x := by
        rw [hEq_x]
        exact (hev_α.fun_comp (chartAt Euc4 (α i x))).fderiv_eq
      rw [hfd_eq, hEq_x]
      exact htr i j x hxK y hyK (hEq_x ▸ hxy)
  choose δ_ij hδij_pos hδij_ok using hδ_pair
  let S_pair : Finset (Fin A × Fin B) := Finset.univ
  let δ_tr : ℝ := if hne : S_pair.Nonempty then (S_pair.image fun ab => δ_ij ab.1 ab.2).min' (hne.image _) else 1
  have hδtr_pos : 0 < δ_tr := by
    dsimp only [δ_tr]; split_ifs with hne
    · rw [Finset.lt_min'_iff]; intro s hs
      rcases Finset.mem_image.mp hs with ⟨ab, -, rfl⟩; exact hδij_pos ab.1 ab.2
    · exact zero_lt_one
  have hδtr_le : ∀ i j, δ_tr ≤ δ_ij i j := fun i j => by
    dsimp only [δ_tr]
    have hne : S_pair.Nonempty := ⟨(i, j), Finset.mem_univ _⟩
    simp only [hne, ↓reduceDIte]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  let δ_tot : ℝ := min δ_v (min (r / 12) (min δ_prev δ_tr))
  have hδtot_pos : 0 < δ_tot := lt_min hδv_pos (lt_min (by positivity) (lt_min hδprev_pos hδtr_pos))
  -- Forbidden parameter values `Bad_p ⊆ Euc4` (measure zero by lower-to-higher Sard `2 < 4`!).
  let U_i : Fin A → Set (Euc2) := fun i => UA i ∩ α i ⁻¹' e.source
  let F_i : Fin A → Euc2 → Euc4 := fun i x => u₀ - e (α i x)
  have hBad_zero : volume (⋃ i : Fin A, F_i i '' U_i i) = 0 := by
    refine measure_iUnion_null fun i => volume_image_eq_zero_of_lt (by omega : 2 < 4) ?_
    have hUopen : IsOpen (U_i i) := (hα_sm i).continuousOn.isOpen_inter_preimage (hUA_open i) e.open_source
    have hmd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ α i) (U_i i) :=
      (contMDiffOn_of_mem_maximalAtlas he_max).comp ((hα_sm i).mono inter_subset_left) fun x hx => hx.2
    exact (contDiffOn_const.sub (contMDiffOn_iff_contDiffOn.mp hmd)).differentiableOn (by simp)
  have hball_pos : 0 < volume (Metric.ball (0 : Euc4) δ_tot) :=
    Metric.isOpen_ball.measure_pos (volume : Measure Euc4) ⟨0, Metric.mem_ball_self hδtot_pos⟩
  have hne_good : (Metric.ball (0 : Euc4) δ_tot \ ⋃ i : Fin A, F_i i '' U_i i).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Metric.ball (0 : Euc4) δ_tot ⊆ ⋃ i : Fin A, F_i i '' U_i i := Set.sdiff_eq_empty.mp hemp
    have hle : volume (Metric.ball (0 : Euc4) δ_tot) ≤ volume (⋃ i : Fin A, F_i i '' U_i i) := measure_mono hsub
    rw [hBad_zero] at hle; exact absurd (lt_of_lt_of_le hball_pos hle) (lt_irrefl 0)
  obtain ⟨v, hv_ball, hv_not_bad⟩ := hne_good
  have hv_norm : ‖v‖ < δ_tot := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
  have hv_dv : ‖v‖ < δ_v := lt_of_lt_of_le hv_norm (min_le_left _ _)
  have hv_r12 : ‖v‖ < r / 12 := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans (min_le_left _ _))
  have hv_prev : ‖v‖ < δ_prev := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hv_tr : ‖v‖ < δ_tr := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hvd := hδv_diffeo v hv_dv
  obtain ⟨φ, hφ_on, hφ_out⟩ := SmoothDiffeo4D.ofChartDiffeo C_ch hr_pos (show r < 2 * r by linarith)
    (ambientBumpShift4D u₀ r v) (contDiff_ambientBumpShift4D u₀ r v) hvd.1 hvd.2
    (fun z hz => ambientBumpShift4D_eq_id_outside hr_pos v hz)
  refine ⟨K_supp, φ, hKsupp_cpt, hKsupp_sub,
    fun x hx => hφ_out x (fun hb => hx (Set.image_mono Metric.ball_subset_closedBall hb)),
    fun i j x hxK y hyK => hδij_ok i j v (lt_of_lt_of_le hv_tr (hδtr_le i j)) φ hφ_on hφ_out x hxK y hyK,
    fun i x hxK => ?_, fun i x hxK hEq => ?_⟩
  · by_cases hb : α i x ∈ e.symm '' Metric.ball u₀ r
    · have hopen : α i x ∈ C_ch.imgOpenBall := Set.image_mono (Metric.ball_subset_ball (by linarith)) hb
      rw [hφ_on _ hopen]; exact hδprev_ok v hv_prev i x hxK hb
    · rw [hφ_out _ hb]; exact havoid_prev i x hxK
  · by_cases hb : α i x ∈ e.symm '' Metric.ball u₀ r
    · rcases hb with ⟨z, hz, hzEq⟩
      have hzt : z ∈ e.target := (hcb2_sub (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz))).1
      have hopen : α i x ∈ C_ch.imgOpenBall := ⟨z, Metric.ball_subset_ball (by linarith) hz, hzEq⟩
      rw [hφ_on _ hopen, ← hzEq, e.right_inv hzt] at hEq
      have hsh_2r : ambientBumpShift4D u₀ r v z ∈ Metric.closedBall u₀ (2 * r) := by
        rw [Metric.mem_closedBall]
        have h1 : dist z u₀ < r := Metric.mem_ball.mp hz
        have h2 : dist (ambientBumpShift4D u₀ r v z) z ≤ ‖v‖ := by
          rw [dist_eq_norm]; unfold ambientBumpShift4D; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg v) (hbb_le1 z)
        linarith [dist_triangle (ambientBumpShift4D u₀ r v z) z u₀, hv_r12]
      have hzeq := congrArg e hEq
      rw [e.right_inv (hcb2_sub hsh_2r).1] at hzeq
      change ambientBumpShift4D u₀ r v z = u₀ at hzeq
      have hdist_u0 : ‖z - u₀‖ < r / 12 := by
        have h1 : z - u₀ = -(boxBump4D u₀ r z • v) := by
          unfold ambientBumpShift4D at hzeq
          exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hzeq, sub_self])
        rw [h1, norm_neg, norm_smul, Real.norm_eq_abs]
        calc |boxBump4D u₀ r z| * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hbb_le1 z) (norm_nonneg v)
          _ < r / 12 := by linarith only [hv_r12]
      have hcore : boxBump4D u₀ r z = 1 := boxBump4D_eq_one_on_core hr_pos fun k => by
        have hk := PiLp.norm_apply_le (z - u₀) k; rw [Real.norm_eq_abs, PiLp.sub_apply] at hk
        linarith only [hk, hdist_u0, hr_pos]
      unfold ambientBumpShift4D at hzeq; rw [hcore, one_smul] at hzeq
      have hv_eq : v = u₀ - e (α i x) := by
        rw [← hzEq, e.right_inv hzt]; exact eq_sub_of_add_eq' hzeq
      exact hv_not_bad (mem_iUnion.mpr ⟨i, x, ⟨hKA_sub i hxK,
        show α i x ∈ e.source by rw [← hzEq]; exact e.map_target hzt⟩, hv_eq.symm⟩)
    · rw [hφ_out _ hb] at hEq
      exact hb ⟨u₀, Metric.mem_ball_self hr_pos, by rw [hEq]; exact e.left_inv hp_src⟩


/-- Avoid a finite set of bad points while preserving already established
transversality on all compact moving/stationary probe domains. The
support is a compact subset of the chosen open set even though the
stationary probe images may extend outside it. -/
theorem stage3_exists_transverse_preserving_diffeo_avoid_points
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {A B : ℕ}
    {α : Fin A → Euc2 → M} {KA UA : Fin A → Set Euc2}
    (hKA_cpt : ∀ i, IsCompact (KA i)) (hUA_open : ∀ i, IsOpen (UA i)) (hKA_sub : ∀ i, KA i ⊆ UA i)
    (hα_sm : ∀ i, ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (α i) (UA i))
    {β : Fin B → Euc2 → M} {KB UB : Fin B → Set Euc2}
    (hKB_cpt : ∀ j, IsCompact (KB j)) (hUB_open : ∀ j, IsOpen (UB j)) (hKB_sub : ∀ j, KB j ⊆ UB j)
    (hβ_sm : ∀ j, ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (β j) (UB j))
    (htr : ∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (α i) (β j) x y)
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {Ω : Set M} (hΩ_open : IsOpen Ω) (hP_Ω : P_pts ⊆ Ω) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      (∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (Φ ∘ α i) (β j) x y) ∧
      (∀ (i : Fin A), ∀ x ∈ KA i, Φ (α i x) ∉ P_pts) := by
  classical
  have hind : ∀ (s : Finset M), (↑s : Set M) ⊆ Ω →
      ∃ (K_s : Set M) (Ψ : SmoothDiffeo4D M),
        IsCompact K_s ∧ K_s ⊆ Ω ∧
        (∀ x ∉ K_s, Ψ x = x) ∧
        (∀ (i : Fin A) (j : Fin B), ∀ x ∈ KA i, ∀ y ∈ KB j, IsManifoldTransverseAt 4 (Ψ ∘ α i) (β j) x y) ∧
        (∀ (i : Fin A), ∀ x ∈ KA i, Ψ (α i x) ∉ (↑s : Set M)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅,SmoothDiffeo4D.refl M,isCompact_empty,empty_subset _,fun _ _ => rfl,htr,fun _ _ _ => by simp⟩
    | @insert p s hps ih =>
      intro hpsΩ
      have hsΩ : (↑s : Set M) ⊆ Ω := fun q hq => hpsΩ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hq))
      have hpΩ : p ∈ Ω := hpsΩ (Finset.mem_coe.mpr (Finset.mem_insert_self p s))
      obtain ⟨K_s,Ψ_s,hKs_cpt,hKs_sub,hΨs_fix,htr_s,hav_s⟩ := ih hsΩ
      have hα_s : ∀ i, ContMDiffOn (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (Ψ_s ∘ α i) (UA i) :=
        fun i => Ψ_s.contMDiff_fwd.comp_contMDiffOn (hα_sm i)
      obtain ⟨K_p,φ_p,hKp_cpt,hKp_sub,hφp_fix,htr_p,hav_s',hav_p⟩ :=
        stage3_exists_diffeo_avoid_single_point_preserving_transverse hKA_cpt hUA_open hKA_sub hα_s
          hKB_cpt hUB_open hKB_sub hβ_sm htr_s s.finite_toSet hav_s hΩ_open hpΩ
      refine ⟨K_s ∪ K_p,Ψ_s.trans φ_p,hKs_cpt.union hKp_cpt,union_subset hKs_sub hKp_sub,
        fun x hx => by
          have h1 : Ψ_s x = x := hΨs_fix x (fun h => hx (Or.inl h))
          have h2 : φ_p x = x := hφp_fix x (fun h => hx (Or.inr h))
          change φ_p (Ψ_s x) = x
          rw [h1,h2],htr_p,?_⟩
      intro i x hxK hmem
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem) with rfl | hm
      · exact hav_p i x hxK rfl
      · exact hav_s' i x hxK hm
  obtain ⟨K_s,Ψ,hKs_cpt,hKs_sub,hΨ_fix,htr_fin,hav_fin⟩ :=
    hind hP_fin.toFinset (by simpa [Set.Finite.coe_toFinset] using hP_Ω)
  exact ⟨K_s,Ψ,hKs_cpt,hKs_sub,hΨ_fix,htr_fin,fun i x hxK hp =>
    hav_fin i x hxK (by rw [Set.Finite.coe_toFinset]; exact hp)⟩

#print axioms stage3_exists_diffeo_avoid_single_point_preserving_transverse
#print axioms stage3_exists_transverse_preserving_diffeo_avoid_points

end Poincare4DModern.Core
