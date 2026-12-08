import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_01A1_ClampAndTubularPullback4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31S_00E3_MasterStereoPuncture4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 01A2: Normal-Frame Blend Family
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_01A2_NormalFrameBlend4D`)

Constructs the one-parameter global `C^∞` family `G ρ : Euc4 → M` (`0 < ρ ≤ ρ_max`) transitioning
smoothly inside `Set.range S_fin.framing` from `S_fin.extMap (SP.σ u, ρ • A(0) w)` on the inner disc
to `F_str (euc2ProdToEuc4 (x_hit + ρ • w, SP.γ_rad ‖u‖ • (‖u‖⁻¹ • u)))` on the outer collar
`r₄ ≤ ‖u‖ ≤ 1 + SP.δ_σ/4`:
- exact core `G ρ (u, 0) = S_fin.extMap (SP.σ u, 0)` on `‖u‖ ≤ 1 + SP.δ_σ/4`,
- exact global containment `G ρ '' (handleToEuc4 '' StandardHandle) ⊆ Set.range S_fin.framing`,
- immersion regularity (`bij_fderiv`) on ALL of `StandardHandle`,
- outer half-collar embedding (`Set.InjOn (G ρ) {1/2 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1}`),
- joint continuity down to `ρ = 0` (`G 0 (u, w) = S_fin.extMap (SP.σ u, 0)`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

section S31SNormalFrameBlend

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

/-- Helper: positive uniform lower bound for `‖L x v‖ / ‖v‖` of a continuous family of injective
linear maps `L : E → (Euc 2 →L[ℝ] Euc 2)` on a compact set `K_x`. -/
private lemma s31s_exists_linear_coercive_on_compact
    {E : Type*} [MetricSpace E] {K_x : Set E} (hK_cpt : IsCompact K_x)
    {L : E → (Euc 2 →L[ℝ] Euc 2)} (hL_cont : ContinuousOn L K_x)
    (hL_inj : ∀ x ∈ K_x, Function.Injective (L x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K_x, ∀ v : Euc 2, c * ‖v‖ ≤ ‖L x v‖ := by
  by_cases hne : K_x.Nonempty
  · let S1 : Set (Euc 2) := Metric.sphere (0 : Euc 2) 1
    have hS1_cpt : IsCompact S1 := isCompact_sphere (0 : Euc 2) 1
    have hS1_ne : S1.Nonempty := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by rw [s31s_euc2_norm_sq]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]⟩
    let g : E × Euc 2 → ℝ := fun q => ‖L q.1 q.2‖
    have hg_cont : ContinuousOn g (K_x ×ˢ S1) :=
      ((hL_cont.comp continuousOn_fst fun q hq => hq.1).clm_apply continuousOn_snd).norm
    obtain ⟨q₀, hq₀, hmin⟩ := (hK_cpt.prod hS1_cpt).exists_isMinOn (hne.prod hS1_ne) hg_cont
    have hc_pos : 0 < g q₀ := by
      rw [norm_pos_iff]; intro h0
      have hne0 : q₀.2 ≠ 0 := by intro hz; have := mem_sphere_zero_iff_norm.mp hq₀.2; rw [hz, norm_zero] at this; norm_num at this
      exact hne0 (hL_inj q₀.1 hq₀.1 (h0.trans (map_zero _).symm))
    refine ⟨g q₀, hc_pos, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let e : Euc 2 := ‖v‖⁻¹ • v
      have he : e ∈ S1 := by
        rw [mem_sphere_zero_iff_norm]; dsimp only [e]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
      have hle : g q₀ ≤ ‖L x e‖ := isMinOn_iff.mp hmin (x, e) ⟨hx, he⟩
      have hsc : ‖L x e‖ = ‖v‖⁻¹ * ‖L x v‖ := by
        dsimp only [e]; rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le)]
      rw [hsc] at hle
      have := mul_le_mul_of_nonneg_right hle hvn.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hvn.ne'] at this
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun x hx => False.elim (by rw [hne] at hx; exact hx)⟩

set_option maxHeartbeats 1200000 in
/-- Core quantitative lemma for the outer-collar blend
`B_ρ(u, w) = (1 - χ ‖u‖) • (v u, ρ • A(v u) w) + χ ‖u‖ • H(v u, ρ • w)` on compact annulus
`r_lo ≤ ‖u‖ ≤ r_hi` × `closedBall 0 1`: simultaneously certifies bijective `fderiv` AND local
injectivity (`‖u₁ - u₂‖ < δ_u`) for all sufficiently small `ρ > 0`. -/
theorem s31s_annulus_blend_bij_and_inj
    {R_v R_v_big ρ_H r_lo r_hi δ_pad : ℝ}
    (_hRv_pos : 0 < R_v) (hRv_lt : R_v < R_v_big) (hρH_pos : 0 < ρ_H)
    (_hrlo_pos : 0 < r_lo) (_hrlo_lt : r_lo < r_hi) (hδpad_pos : 0 < δ_pad) (hδpad_lt : 2 * δ_pad < r_lo)
    {H : Euc 2 × Euc 2 → Euc 2 × Euc 2}
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball (0 : Euc 2) R_v_big ×ˢ Metric.ball (0 : Euc 2) ρ_H))
    (hH_zero : ∀ y ∈ Metric.ball (0 : Euc 2) R_v_big, H (y, 0) = (y, 0))
    {A : Euc 2 → Euc 2 →L[ℝ] Euc 2}
    (hA_cd : ContDiffOn ℝ ∞ A (Metric.ball (0 : Euc 2) R_v_big))
    (hA_def : ∀ y ∈ Metric.ball (0 : Euc 2) R_v_big,
      A y = (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
        ((fderiv ℝ H (y, 0)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))))
    (hA_bij : ∀ y ∈ Metric.ball (0 : Euc 2) R_v_big, Function.Bijective (A y))
    {v : Euc 2 → Euc 2}
    (hv_cd : ContDiffOn ℝ ∞ v {u : Euc 2 | r_lo - 2 * δ_pad < ‖u‖ ∧ ‖u‖ < r_hi + 2 * δ_pad})
    (hv_in : ∀ u : Euc 2, r_lo - δ_pad ≤ ‖u‖ → ‖u‖ ≤ r_hi + δ_pad → ‖v u‖ ≤ R_v)
    (hv_bij : ∀ u : Euc 2, r_lo - δ_pad ≤ ‖u‖ → ‖u‖ ≤ r_hi + δ_pad → Function.Bijective (fderiv ℝ v u))
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) :
    ∃ (ρ_bi δ_u : ℝ), 0 < ρ_bi ∧ ρ_bi ≤ ρ_H / 2 ∧ 0 < δ_u ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_bi →
        let B : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p =>
          (1 - χ ‖p.1‖) • (v p.1, ρ • A (v p.1) p.2) + χ ‖p.1‖ • H (v p.1, ρ • p.2)
        (∀ u w : Euc 2, r_lo ≤ ‖u‖ → ‖u‖ ≤ r_hi → ‖w‖ ≤ 1 → Function.Bijective (fderiv ℝ B (u, w))) ∧
        (∀ u₁ u₂ w₁ w₂ : Euc 2, r_lo ≤ ‖u₁‖ → ‖u₁‖ ≤ r_hi → r_lo ≤ ‖u₂‖ → ‖u₂‖ ≤ r_hi →
          ‖u₁ - u₂‖ < δ_u → ‖w₁‖ ≤ 1 → ‖w₂‖ ≤ 1 → B (u₁, w₁) = B (u₂, w₂) → u₁ = u₂ ∧ w₁ = w₂) := by
  let Ω_H : Set (Euc 2 × Euc 2) := Metric.ball (0 : Euc 2) R_v_big ×ˢ Metric.ball (0 : Euc 2) ρ_H
  have hΩH_open : IsOpen Ω_H := Metric.isOpen_ball.prod Metric.isOpen_ball
  let Ω_u : Set (Euc 2) := {u : Euc 2 | r_lo - 2 * δ_pad < ‖u‖ ∧ ‖u‖ < r_hi + 2 * δ_pad}
  have hΩu_open : IsOpen Ω_u :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let Ω_u' : Set (Euc 2) := Ω_u ∩ v ⁻¹' Metric.ball (0 : Euc 2) R_v_big
  have hΩu'_open : IsOpen Ω_u' := hv_cd.continuousOn.isOpen_inter_preimage hΩu_open Metric.isOpen_ball
  let K_u : Set (Euc 2) := {u : Euc 2 | r_lo - δ_pad ≤ ‖u‖ ∧ ‖u‖ ≤ r_hi + δ_pad}
  have hKu_cpt : IsCompact K_u :=
    (isCompact_closedBall (0 : Euc 2) (r_hi + δ_pad)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun u hu => mem_closedBall_zero_iff.mpr hu.2
  have hKu_sub : K_u ⊆ Ω_u' := fun u hu =>
    ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, mem_ball_zero_iff.mpr ((hv_in u hu.1 hu.2).trans_lt hRv_lt)⟩
  let K_v : Set (Euc 2) := Metric.closedBall (0 : Euc 2) R_v
  have hKv_cpt : IsCompact K_v := isCompact_closedBall (0 : Euc 2) R_v
  have hKv_sub : K_v ⊆ Metric.ball (0 : Euc 2) R_v_big := Metric.closedBall_subset_ball hRv_lt
  let K_H : Set (Euc 2 × Euc 2) := K_v ×ˢ Metric.closedBall (0 : Euc 2) (ρ_H / 2)
  have hKH_cpt : IsCompact K_H := hKv_cpt.prod (isCompact_closedBall (0 : Euc 2) (ρ_H / 2))
  have hKH_sub : K_H ⊆ Ω_H := Set.prod_mono hKv_sub (Metric.closedBall_subset_ball (by linarith))
  -- Remainder maps `f₁(y, z) = (H(y, z)).1 - y`, `f₂(y, z) = (H(y, z)).2 - A y z` on `Ω_H`!
  let f₁ (q : Euc 2 × Euc 2) : Euc 2 := (H q).1 - q.1
  let f₂ (q : Euc 2 × Euc 2) : Euc 2 := (H q).2 - A q.1 q.2
  have hf₁_cd : ContDiffOn ℝ ∞ f₁ Ω_H := (contDiff_fst.comp_contDiffOn hH_cd).sub contDiffOn_fst
  have hf₂_cd : ContDiffOn ℝ ∞ f₂ Ω_H :=
    (contDiff_snd.comp_contDiffOn hH_cd).sub
      ((hA_cd.comp contDiffOn_fst fun _ h => h.1).clm_apply contDiffOn_snd)
  have hf₁_zero (y : Euc 2) (hy : y ∈ Metric.ball (0 : Euc 2) R_v_big) : f₁ (y, 0) = 0 := by
    dsimp only [f₁]; rw [hH_zero y hy]; simp
  have hf₂_zero (y : Euc 2) (hy : y ∈ Metric.ball (0 : Euc 2) R_v_big) : f₂ (y, 0) = 0 := by
    dsimp only [f₂]; rw [hH_zero y hy, map_zero, sub_self]
  let df₁ (q : Euc 2 × Euc 2) := fderiv ℝ f₁ q
  let df₂ (q : Euc 2 × Euc 2) := fderiv ℝ f₂ q
  have hdf₁_cd : ContDiffOn ℝ ∞ df₁ Ω_H := hf₁_cd.fderiv_of_isOpen hΩH_open (by simp)
  have hdf₂_cd : ContDiffOn ℝ ∞ df₂ Ω_H := hf₂_cd.fderiv_of_isOpen hΩH_open (by simp)
  have h_inl_const (a b : Euc 2) :
      HasFDerivAt (fun x : Euc 2 => (x, b)) (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) a :=
    (((ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).hasFDerivAt (x := a)).add_const ((0 : Euc 2), b)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => Prod.ext (by simp) (by simp))
  have h_inr_const (a b : Euc 2) :
      HasFDerivAt (fun z : Euc 2 => (a, z)) (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) b :=
    (((ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)).hasFDerivAt (x := b)).const_add (a, (0 : Euc 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun z => Prod.ext (by simp) (by simp))
  have hdf₁_inl_zero (y : Euc 2) (hy : y ∈ Metric.ball (0 : Euc 2) R_v_big) :
      (df₁ (y, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) = 0 := by
    have hy0 : (y, (0 : Euc 2)) ∈ Ω_H := ⟨hy, Metric.mem_ball_self hρH_pos⟩
    have hev : (fun x : Euc 2 => f₁ (x, 0)) =ᶠ[𝓝 y] fun _ => (0 : Euc 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx using hf₁_zero x hx
    have h1 : HasFDerivAt (fun x : Euc 2 => f₁ (x, 0)) ((df₁ (y, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) y := by
      simpa only [Function.comp_def] using
        ((hf₁_cd.contDiffAt (hΩH_open.mem_nhds hy0)).differentiableAt (by simp)).hasFDerivAt.comp y (h_inl_const y 0)
    exact (h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const _ _)
  have hdf₂_zero (y : Euc 2) (hy : y ∈ Metric.ball (0 : Euc 2) R_v_big) : df₂ (y, 0) = 0 := by
    have hy0 : (y, (0 : Euc 2)) ∈ Ω_H := ⟨hy, Metric.mem_ball_self hρH_pos⟩
    have hH_at : ContDiffAt ℝ ∞ H (y, 0) := hH_cd.contDiffAt (hΩH_open.mem_nhds hy0)
    have hf₂_at : ContDiffAt ℝ ∞ f₂ (y, 0) := hf₂_cd.contDiffAt (hΩH_open.mem_nhds hy0)
    have hinl : (df₂ (y, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) = 0 := by
      have hev : (fun x : Euc 2 => f₂ (x, 0)) =ᶠ[𝓝 y] fun _ => (0 : Euc 2) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx using hf₂_zero x hx
      have h1 : HasFDerivAt (fun x : Euc 2 => f₂ (x, 0)) ((df₂ (y, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) y := by
        simpa only [Function.comp_def] using (hf₂_at.differentiableAt (by simp)).hasFDerivAt.comp y (h_inl_const y 0)
      exact (h1.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const _ _)
    have hinr : (df₂ (y, 0)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) = 0 := by
      have h1 : HasFDerivAt (fun z : Euc 2 => f₂ (y, z)) ((df₂ (y, 0)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) 0 := by
        simpa only [Function.comp_def] using (hf₂_at.differentiableAt (by simp)).hasFDerivAt.comp 0 (h_inr_const y 0)
      have h2' := ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasFDerivAt.comp 0
        ((hH_at.differentiableAt (by simp)).hasFDerivAt.comp 0 (h_inr_const y 0))).sub (A y).hasFDerivAt
      have h2 : HasFDerivAt (fun z : Euc 2 => f₂ (y, z))
          (((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp ((fderiv ℝ H (y, 0)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))) - A y) 0 :=
        h2'.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      rw [hA_def y hy, sub_self] at h2
      exact h1.unique h2
    refine ContinuousLinearMap.ext fun p => ?_
    rcases p with ⟨a, b⟩
    rw [show (a, b) = (a, (0 : Euc 2)) + ((0 : Euc 2), b) by exact Prod.ext (by simp) (by simp), map_add]
    have ha : df₂ (y, 0) (a, 0) = 0 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hinl
    have hb : df₂ (y, 0) (0, b) = 0 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hinr
    simp [ha, hb]
  -- Uniform `C²` bounds on compact `K_H`!
  obtain ⟨M_f1, hMf1⟩ := hKH_cpt.exists_bound_of_continuousOn (hdf₁_cd.continuousOn.mono hKH_sub)
  have hddf₁_cd : ContDiffOn ℝ ∞ (fderiv ℝ df₁) Ω_H := hdf₁_cd.fderiv_of_isOpen hΩH_open (by simp)
  have hddf₂_cd : ContDiffOn ℝ ∞ (fderiv ℝ df₂) Ω_H := hdf₂_cd.fderiv_of_isOpen hΩH_open (by simp)
  obtain ⟨M_d1, hMd1⟩ := hKH_cpt.exists_bound_of_continuousOn (hddf₁_cd.continuousOn.mono hKH_sub)
  obtain ⟨M_d2, hMd2⟩ := hKH_cpt.exists_bound_of_continuousOn (hddf₂_cd.continuousOn.mono hKH_sub)
  let M : ℝ := max 1 (max M_f1 (max M_d1 M_d2))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_f1 : ∀ q ∈ K_H, ‖df₁ q‖ ≤ M := fun q hq => (hMf1 q hq).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM_d1 : ∀ q ∈ K_H, ‖fderiv ℝ df₁ q‖ ≤ M := fun q hq => (hMd1 q hq).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hM_d2 : ∀ q ∈ K_H, ‖fderiv ℝ df₂ q‖ ≤ M := fun q hq => (hMd2 q hq).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hKH_conv : Convex ℝ K_H := (convex_closedBall (0 : Euc 2) R_v).prod (convex_closedBall (0 : Euc 2) (ρ_H / 2))
  have hf₁_bd (y z : Euc 2) (hy : y ∈ K_v) (hz : ‖z‖ ≤ ρ_H / 2) : ‖f₁ (y, z)‖ ≤ M * ‖z‖ := by
    have hy0 : (y, (0 : Euc 2)) ∈ K_H := ⟨hy, Metric.mem_closedBall_self (by positivity)⟩
    have hyz : (y, z) ∈ K_H := ⟨hy, mem_closedBall_zero_iff.mpr hz⟩
    have hmv := hKH_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hf₁_cd.contDiffAt (hΩH_open.mem_nhds (hKH_sub hq))).differentiableAt (by simp))
      hM_f1 hy0 hyz
    rw [hf₁_zero y (hKv_sub hy), sub_zero] at hmv
    have hn : ‖((y, z) : Euc 2 × Euc 2) - (y, 0)‖ = ‖z‖ := by rw [Prod.norm_def]; simp
    rwa [hn] at hmv
  have hdf₁_inl_bd (y z : Euc 2) (hy : y ∈ K_v) (hz : ‖z‖ ≤ ρ_H / 2) :
      ‖(df₁ (y, z)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))‖ ≤ M * ‖z‖ := by
    have hy0 : (y, (0 : Euc 2)) ∈ K_H := ⟨hy, Metric.mem_closedBall_self (by positivity)⟩
    have hyz : (y, z) ∈ K_H := ⟨hy, mem_closedBall_zero_iff.mpr hz⟩
    have hmv := hKH_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hdf₁_cd.contDiffAt (hΩH_open.mem_nhds (hKH_sub hq))).differentiableAt (by simp))
      hM_d1 hy0 hyz
    have hn : ‖((y, z) : Euc 2 × Euc 2) - (y, 0)‖ = ‖z‖ := by rw [Prod.norm_def]; simp
    rw [hn] at hmv
    have hsub : (df₁ (y, z)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) =
        (df₁ (y, z) - df₁ (y, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) := by
      rw [ContinuousLinearMap.sub_comp, hdf₁_inl_zero y (hKv_sub hy), sub_zero]
    rw [hsub]
    calc ‖(df₁ (y, z) - df₁ (y, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))‖
        ≤ ‖df₁ (y, z) - df₁ (y, 0)‖ * ‖ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖df₁ (y, z) - df₁ (y, 0)‖ * 1 := by
          gcongr; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]
      _ = ‖df₁ (y, z) - df₁ (y, 0)‖ := mul_one _
      _ ≤ M * ‖z‖ := hmv
  have hdf₂_bd (y z : Euc 2) (hy : y ∈ K_v) (hz : ‖z‖ ≤ ρ_H / 2) : ‖df₂ (y, z)‖ ≤ M * ‖z‖ := by
    have hy0 : (y, (0 : Euc 2)) ∈ K_H := ⟨hy, Metric.mem_closedBall_self (by positivity)⟩
    have hyz : (y, z) ∈ K_H := ⟨hy, mem_closedBall_zero_iff.mpr hz⟩
    have hmv := hKH_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun q hq => (hdf₂_cd.contDiffAt (hΩH_open.mem_nhds (hKH_sub hq))).differentiableAt (by simp))
      hM_d2 hy0 hyz
    rw [hdf₂_zero y (hKv_sub hy), sub_zero] at hmv
    have hn : ‖((y, z) : Euc 2 × Euc 2) - (y, 0)‖ = ‖z‖ := by rw [Prod.norm_def]; simp
    rwa [hn] at hmv
  have hf₂_bd (y z : Euc 2) (hy : y ∈ K_v) (hz : ‖z‖ ≤ ρ_H / 2) : ‖f₂ (y, z)‖ ≤ M * ‖z‖ ^ 2 := by
    let g (t : Euc 2) : Euc 2 := f₂ (y, t)
    have hmv := (convex_closedBall (0 : Euc 2) ‖z‖).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := M * ‖z‖)
      (fun t ht => by
        have hyt : (y, t) ∈ K_H := ⟨hy, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp ht).trans hz)⟩
        exact ((hf₂_cd.contDiffAt (hΩH_open.mem_nhds (hKH_sub hyt))).differentiableAt (by simp)).comp t
          (h_inr_const y t).differentiableAt)
      (fun t ht => by
        have ht_le : ‖t‖ ≤ ρ_H / 2 := (mem_closedBall_zero_iff.mp ht).trans hz
        have hyt : (y, t) ∈ K_H := ⟨hy, mem_closedBall_zero_iff.mpr ht_le⟩
        have hfd : fderiv ℝ g t = (df₂ (y, t)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) :=
          (((hf₂_cd.contDiffAt (hΩH_open.mem_nhds (hKH_sub hyt))).differentiableAt (by simp)).hasFDerivAt.comp t
            (h_inr_const y t)).fderiv
        rw [hfd]
        calc ‖(df₂ (y, t)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))‖
            ≤ ‖df₂ (y, t)‖ * ‖ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (M * ‖t‖) * 1 := mul_le_mul (hdf₂_bd y t hy ht_le)
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp [Prod.norm_def]) (norm_nonneg _) (by positivity)
          _ = M * ‖t‖ := mul_one _
          _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp ht) hM_pos.le)
      (Metric.mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.mpr le_rfl)
    dsimp only [g] at hmv; rw [hf₂_zero y (hKv_sub hy), sub_zero, sub_zero] at hmv; nlinarith
  -- Coercivity & derivative bounds for `v`, `Av := A ∘ v`, and `χ_n := χ ∘ ‖·‖` on `K_u`!
  have hdv_cd : ContDiffOn ℝ ∞ (fderiv ℝ v) Ω_u := hv_cd.fderiv_of_isOpen hΩu_open (by simp)
  have hddv_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ v)) Ω_u := hdv_cd.fderiv_of_isOpen hΩu_open (by simp)
  obtain ⟨c_v, hcv_pos, hcv_lb⟩ :=
    s31s_exists_linear_coercive_on_compact hKu_cpt (hdv_cd.continuousOn.mono fun u hu => (hKu_sub hu).1) fun u hu => (hv_bij u hu.1 hu.2).1
  obtain ⟨c_A, hcA_pos, hcA_lb⟩ :=
    s31s_exists_linear_coercive_on_compact hKv_cpt (hA_cd.continuousOn.mono hKv_sub) fun y hy => (hA_bij y (hKv_sub hy)).1
  obtain ⟨M_dv0, hMdv0⟩ := hKu_cpt.exists_bound_of_continuousOn (hdv_cd.continuousOn.mono fun u hu => (hKu_sub hu).1)
  obtain ⟨M_ddv0, hMddv0⟩ := hKu_cpt.exists_bound_of_continuousOn (hddv_cd.continuousOn.mono fun u hu => (hKu_sub hu).1)
  let Av (u : Euc 2) : Euc 2 →L[ℝ] Euc 2 := A (v u)
  have hAv_cd : ContDiffOn ℝ ∞ Av Ω_u' :=
    hA_cd.comp (hv_cd.mono Set.inter_subset_left) fun u hu => hu.2
  have hdAv_cd : ContDiffOn ℝ ∞ (fderiv ℝ Av) Ω_u' := hAv_cd.fderiv_of_isOpen hΩu'_open (by simp)
  obtain ⟨M_dAv0, hMdAv0⟩ := hKu_cpt.exists_bound_of_continuousOn (hdAv_cd.continuousOn.mono hKu_sub)
  let χ_n (u : Euc 2) : ℝ := χ ‖u‖
  have hχn_cd : ContDiffOn ℝ ∞ χ_n Ω_u :=
    hχ_cd.comp_contDiffOn fun u hu => (contDiffAt_norm ℝ (by
      intro h0; have h1 := hu.1; rw [h0, norm_zero] at h1; linarith)).contDiffWithinAt
  have hdχn_cd : ContDiffOn ℝ ∞ (fderiv ℝ χ_n) Ω_u := hχn_cd.fderiv_of_isOpen hΩu_open (by simp)
  obtain ⟨M_dχ0, hMdχ0⟩ := hKu_cpt.exists_bound_of_continuousOn (hdχn_cd.continuousOn.mono fun u hu => (hKu_sub hu).1)
  let M_dv : ℝ := max 1 M_dv0; let M_ddv : ℝ := max 1 M_ddv0
  let M_dAv : ℝ := max 1 M_dAv0; let M_dχ : ℝ := max 1 M_dχ0
  have hMdv (u : Euc 2) (hu : u ∈ K_u) : ‖fderiv ℝ v u‖ ≤ M_dv := (hMdv0 u hu).trans (le_max_right _ _)
  have hMddv (u : Euc 2) (hu : u ∈ K_u) : ‖fderiv ℝ (fderiv ℝ v) u‖ ≤ M_ddv := (hMddv0 u hu).trans (le_max_right _ _)
  have hMdAv (u : Euc 2) (hu : u ∈ K_u) : ‖fderiv ℝ Av u‖ ≤ M_dAv := (hMdAv0 u hu).trans (le_max_right _ _)
  have hMdχ (u : Euc 2) (hu : u ∈ K_u) : ‖fderiv ℝ χ_n u‖ ≤ M_dχ := (hMdχ0 u hu).trans (le_max_right _ _)
  have hMdv_pos : 0 < M_dv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMddv_pos : 0 < M_ddv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMdAv_pos : 0 < M_dAv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMdχ_pos : 0 < M_dχ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Constants `K₁, K₂, K₃`, step `δ_u`, and threshold `ρ_bi`!
  let K₁ : ℝ := M_dχ * M + M * M_dv + M
  let K₂ : ℝ := M_dχ * M * (ρ_H / 2) + M * M_dv + M_dAv
  let K₃ : ℝ := M
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  have hK₃_pos : 0 < K₃ := hM_pos
  let δ_u : ℝ := min (δ_pad / 2) (c_v / (2 * M_ddv))
  have hδu_pos : 0 < δ_u := lt_min (half_pos hδpad_pos) (div_pos hcv_pos (by positivity))
  let ρ_bi : ℝ := min (ρ_H / 2) (min (c_v / (4 * K₁)) (c_A / (2 * (K₂ * (4 * K₁ / c_v) + K₃))))
  have hρbi_pos : 0 < ρ_bi := lt_min (half_pos hρH_pos) (lt_min (div_pos hcv_pos (by positivity)) (div_pos hcA_pos (by positivity)))
  have hρbi_half : ρ_bi ≤ ρ_H / 2 := min_le_left _ _
  refine ⟨ρ_bi, δ_u, hρbi_pos, hρbi_half, hδu_pos, fun ρ hρ0 hρle => ?_⟩
  have hρ_H2 : ρ ≤ ρ_H / 2 := hρle.trans hρbi_half
  have hρ_K1 : K₁ * ρ ≤ c_v / 4 := by
    have h1 : ρ ≤ c_v / (4 * K₁) := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hρ_cA : (K₂ * (4 * K₁ / c_v) + K₃) * ρ < c_A := by
    have h1 : ρ ≤ c_A / (2 * (K₂ * (4 * K₁ / c_v) + K₃)) := hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  -- Remainder maps `R₁, R₂` on `Ω_u' × closedBall 0 1`!
  let R₁ (p : Euc 2 × Euc 2) : Euc 2 := χ_n p.1 • f₁ (v p.1, ρ • p.2)
  let R₂ (p : Euc 2 × Euc 2) : Euc 2 := χ_n p.1 • f₂ (v p.1, ρ • p.2)
  let B (p : Euc 2 × Euc 2) : Euc 2 × Euc 2 :=
    (1 - χ ‖p.1‖) • (v p.1, ρ • A (v p.1) p.2) + χ ‖p.1‖ • H (v p.1, ρ • p.2)
  have hB_eq (p : Euc 2 × Euc 2) : B p = (v p.1 + R₁ p, ρ • Av p.1 p.2 + R₂ p) := by
    ext i <;> simp [B, R₁, R₂, f₁, f₂, Av, χ_n, sub_smul, smul_sub] <;> ring
  -- Partial derivative estimates for `R₁` and `R₂` at every `(u, w) ∈ K_u × closedBall 0 1`!
  have hR_partials (u w : Euc 2) (hu : u ∈ K_u) (hw : ‖w‖ ≤ 1) :
      DifferentiableAt ℝ (fun u' => R₁ (u', w)) u ∧
      ‖fderiv ℝ (fun u' => R₁ (u', w)) u‖ ≤ (M_dχ * M + M * M_dv) * ρ ∧
      DifferentiableAt ℝ (fun w' => R₁ (u, w')) w ∧
      ‖fderiv ℝ (fun w' => R₁ (u, w')) w‖ ≤ M * ρ ∧
      DifferentiableAt ℝ (fun u' => R₂ (u', w)) u ∧
      ‖fderiv ℝ (fun u' => R₂ (u', w)) u‖ ≤ (M_dχ * M * (ρ_H / 2) + M * M_dv) * ρ ∧
      DifferentiableAt ℝ (fun w' => R₂ (u, w')) w ∧
      ‖fderiv ℝ (fun w' => R₂ (u, w')) w‖ ≤ M * ρ ^ 2 := by
    have hvu : v u ∈ K_v := mem_closedBall_zero_iff.mpr (hv_in u hu.1 hu.2)
    have hρw : ‖ρ • w‖ ≤ ρ_H / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith
    have hρw_le : ‖ρ • w‖ ≤ ρ := by rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith
    have hq_mem : (v u, ρ • w) ∈ Ω_H := hKH_sub ⟨hvu, mem_closedBall_zero_iff.mpr hρw⟩
    have hv_at : HasFDerivAt v (fderiv ℝ v u) u := ((hv_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub hu).1)).differentiableAt (by simp)).hasFDerivAt
    have hχ_at : HasFDerivAt χ_n (fderiv ℝ χ_n u) u := ((hχn_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub hu).1)).differentiableAt (by simp)).hasFDerivAt
    have hf1_at : HasFDerivAt f₁ (df₁ (v u, ρ • w)) (v u, ρ • w) := ((hf₁_cd.contDiffAt (hΩH_open.mem_nhds hq_mem)).differentiableAt (by simp)).hasFDerivAt
    have hf2_at : HasFDerivAt f₂ (df₂ (v u, ρ • w)) (v u, ρ • w) := ((hf₂_cd.contDiffAt (hΩH_open.mem_nhds hq_mem)).differentiableAt (by simp)).hasFDerivAt
    have hR1u : HasFDerivAt (fun u' => R₁ (u', w))
        ((fderiv ℝ χ_n u).smulRight (f₁ (v u, ρ • w)) +
          χ_n u • ((df₁ (v u, ρ • w)).comp ((ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).comp (fderiv ℝ v u)))) u := by
      have h1 := hf1_at.comp u ((h_inl_const (v u) (ρ • w)).comp u hv_at)
      have h2 : HasFDerivAt (fun u' => R₁ (u', w)) _ u :=
        (hχ_at.smul h1).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      convert h2 using 1; refine ContinuousLinearMap.ext fun du => ?_; simp [ContinuousLinearMap.comp_apply, add_comm]
    have hR1w : HasFDerivAt (fun w' => R₁ (u, w'))
        (χ_n u • ((df₁ (v u, ρ • w)).comp ((ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)).comp (ρ • ContinuousLinearMap.id ℝ (Euc 2))))) w := by
      have h1 := hf1_at.comp w ((h_inr_const (v u) (ρ • w)).comp w ((ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.const_smul ρ))
      have h2 : HasFDerivAt (fun w' => R₁ (u, w')) _ w :=
        (h1.const_smul (χ_n u)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      convert h2 using 1
    have hR2u : HasFDerivAt (fun u' => R₂ (u', w))
        ((fderiv ℝ χ_n u).smulRight (f₂ (v u, ρ • w)) +
          χ_n u • ((df₂ (v u, ρ • w)).comp ((ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).comp (fderiv ℝ v u)))) u := by
      have h1 := hf2_at.comp u ((h_inl_const (v u) (ρ • w)).comp u hv_at)
      have h2 : HasFDerivAt (fun u' => R₂ (u', w)) _ u :=
        (hχ_at.smul h1).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      convert h2 using 1; refine ContinuousLinearMap.ext fun du => ?_; simp [ContinuousLinearMap.comp_apply, add_comm]
    have hR2w : HasFDerivAt (fun w' => R₂ (u, w'))
        (χ_n u • ((df₂ (v u, ρ • w)).comp ((ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)).comp (ρ • ContinuousLinearMap.id ℝ (Euc 2))))) w := by
      have h1 := hf2_at.comp w ((h_inr_const (v u) (ρ • w)).comp w ((ContinuousLinearMap.id ℝ (Euc 2)).hasFDerivAt.const_smul ρ))
      have h2 : HasFDerivAt (fun w' => R₂ (u, w')) _ w :=
        (h1.const_smul (χ_n u)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      convert h2 using 1
    have hχ01 := hχ_bd ‖u‖
    have hχ_norm : ‖χ_n u‖ ≤ 1 := by rw [Real.norm_of_nonneg hχ01.1]; exact hχ01.2
    refine ⟨hR1u.differentiableAt, ?_, hR1w.differentiableAt, ?_, hR2u.differentiableAt, ?_, hR2w.differentiableAt, ?_⟩
    · rw [hR1u.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun du => ?_
      have h1 : ‖(fderiv ℝ χ_n u du) • f₁ (v u, ρ • w)‖ ≤ M_dχ * M * ρ * ‖du‖ := by
        rw [norm_smul]
        have ha : ‖fderiv ℝ χ_n u du‖ ≤ M_dχ * ‖du‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hMdχ u hu) (norm_nonneg du))
        have hb : ‖f₁ (v u, ρ • w)‖ ≤ M * ρ := (hf₁_bd (v u) (ρ • w) hvu hρw).trans (mul_le_mul_of_nonneg_left hρw_le hM_pos.le)
        nlinarith [norm_nonneg (fderiv ℝ χ_n u du), norm_nonneg (f₁ (v u, ρ • w)), norm_nonneg du]
      have h2 : ‖χ_n u • df₁ (v u, ρ • w) (fderiv ℝ v u du, 0)‖ ≤ M * M_dv * ρ * ‖du‖ := by
        rw [norm_smul]
        have hb : ‖df₁ (v u, ρ • w) (fderiv ℝ v u du, 0)‖ ≤ (M * ρ) * (M_dv * ‖du‖) := by
          have h_in := ContinuousLinearMap.le_opNorm ((df₁ (v u, ρ • w)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) (fderiv ℝ v u du)
          have h_bd := (hdf₁_inl_bd (v u) (ρ • w) hvu hρw).trans (mul_le_mul_of_nonneg_left hρw_le hM_pos.le)
          have h_dv := (ContinuousLinearMap.le_opNorm (fderiv ℝ v u) du).trans (mul_le_mul_of_nonneg_right (hMdv u hu) (norm_nonneg du))
          exact h_in.trans (mul_le_mul h_bd h_dv (norm_nonneg _) (by positivity))
        have hc : ‖χ_n u‖ * ‖df₁ (v u, ρ • w) (fderiv ℝ v u du, 0)‖ ≤ 1 * ((M * ρ) * (M_dv * ‖du‖)) :=
          mul_le_mul hχ_norm hb (norm_nonneg _) zero_le_one
        linarith
      calc ‖((fderiv ℝ χ_n u).smulRight (f₁ (v u, ρ • w)) +
              χ_n u • ((df₁ (v u, ρ • w)).comp ((ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).comp (fderiv ℝ v u)))) du‖
          ≤ ‖(fderiv ℝ χ_n u du) • f₁ (v u, ρ • w)‖ + ‖χ_n u • df₁ (v u, ρ • w) (fderiv ℝ v u du, 0)‖ := norm_add_le _ _
        _ ≤ (M_dχ * M + M * M_dv) * ρ * ‖du‖ := by linarith
    · rw [hR1w.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dw => ?_
      change ‖χ_n u • df₁ (v u, ρ • w) (0, ρ • dw)‖ ≤ M * ρ * ‖dw‖
      rw [norm_smul]
      have hb : ‖df₁ (v u, ρ • w) (0, ρ • dw)‖ ≤ M * (ρ * ‖dw‖) := by
        have h1 := ContinuousLinearMap.le_opNorm (df₁ (v u, ρ • w)) ((0 : Euc 2), ρ • dw)
        have h2 : ‖((0 : Euc 2), ρ • dw)‖ = ρ * ‖dw‖ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_of_nonneg hρ0.le]
        rw [h2] at h1; exact h1.trans (mul_le_mul_of_nonneg_right (hM_f1 _ ⟨hvu, mem_closedBall_zero_iff.mpr hρw⟩) (by positivity))
      have hc := mul_le_mul hχ_norm hb (norm_nonneg _) zero_le_one; linarith
    · rw [hR2u.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun du => ?_
      have h1 : ‖(fderiv ℝ χ_n u du) • f₂ (v u, ρ • w)‖ ≤ M_dχ * M * (ρ_H / 2) * ρ * ‖du‖ := by
        rw [norm_smul]
        have ha : ‖fderiv ℝ χ_n u du‖ ≤ M_dχ * ‖du‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hMdχ u hu) (norm_nonneg du))
        have hb : ‖f₂ (v u, ρ • w)‖ ≤ M * (ρ_H / 2) * ρ := by
          have hsq : ‖ρ • w‖ ^ 2 ≤ (ρ_H / 2) * ρ := by nlinarith [norm_nonneg (ρ • w)]
          exact (hf₂_bd (v u) (ρ • w) hvu hρw).trans (by nlinarith [hM_pos])
        nlinarith [norm_nonneg (fderiv ℝ χ_n u du), norm_nonneg (f₂ (v u, ρ • w)), norm_nonneg du]
      have h2 : ‖χ_n u • df₂ (v u, ρ • w) (fderiv ℝ v u du, 0)‖ ≤ M * M_dv * ρ * ‖du‖ := by
        rw [norm_smul]
        have hb : ‖df₂ (v u, ρ • w) (fderiv ℝ v u du, 0)‖ ≤ (M * ρ) * (M_dv * ‖du‖) := by
          have h_in := ContinuousLinearMap.le_opNorm (df₂ (v u, ρ • w)) (fderiv ℝ v u du, (0 : Euc 2))
          have h_pn : ‖(fderiv ℝ v u du, (0 : Euc 2))‖ = ‖fderiv ℝ v u du‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
          rw [h_pn] at h_in
          have h_bd := (hdf₂_bd (v u) (ρ • w) hvu hρw).trans (mul_le_mul_of_nonneg_left hρw_le hM_pos.le)
          have h_dv := (ContinuousLinearMap.le_opNorm (fderiv ℝ v u) du).trans (mul_le_mul_of_nonneg_right (hMdv u hu) (norm_nonneg du))
          exact h_in.trans (mul_le_mul h_bd h_dv (norm_nonneg _) (by positivity))
        have hc := mul_le_mul hχ_norm hb (norm_nonneg _) zero_le_one; linarith
      calc ‖((fderiv ℝ χ_n u).smulRight (f₂ (v u, ρ • w)) +
              χ_n u • ((df₂ (v u, ρ • w)).comp ((ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).comp (fderiv ℝ v u)))) du‖
          ≤ ‖(fderiv ℝ χ_n u du) • f₂ (v u, ρ • w)‖ + ‖χ_n u • df₂ (v u, ρ • w) (fderiv ℝ v u du, 0)‖ := norm_add_le _ _
        _ ≤ (M_dχ * M * (ρ_H / 2) + M * M_dv) * ρ * ‖du‖ := by linarith
    · rw [hR2w.fderiv]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dw => ?_
      change ‖χ_n u • df₂ (v u, ρ • w) (0, ρ • dw)‖ ≤ M * ρ ^ 2 * ‖dw‖
      rw [norm_smul]
      have hb : ‖df₂ (v u, ρ • w) (0, ρ • dw)‖ ≤ (M * ρ) * (ρ * ‖dw‖) := by
        have h1 := ContinuousLinearMap.le_opNorm (df₂ (v u, ρ • w)) ((0 : Euc 2), ρ • dw)
        have h2 : ‖((0 : Euc 2), ρ • dw)‖ = ρ * ‖dw‖ := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_of_nonneg hρ0.le]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right ((hdf₂_bd (v u) (ρ • w) hvu hρw).trans (mul_le_mul_of_nonneg_left hρw_le hM_pos.le)) (by positivity))
      have hc := mul_le_mul hχ_norm hb (norm_nonneg _) zero_le_one; nlinarith
  constructor
  · -- Part 1: `Bijective (fderiv ℝ B (u, w))` on `{r_lo ≤ ‖u‖ ≤ r_hi} × closedBall 0 1`!
    intro u w hu_lo hu_hi hw1
    have huK : u ∈ K_u := ⟨by linarith, by linarith⟩
    have hvu : v u ∈ K_v := mem_closedBall_zero_iff.mpr (hv_in u huK.1 huK.2)
    have hρw : ‖ρ • w‖ < ρ_H := by rw [norm_smul, Real.norm_of_nonneg hρ0.le]; nlinarith [norm_nonneg w, hρ_H2, hw1, hρ0, hρH_pos]
    have hq_mem : (v u, ρ • w) ∈ Ω_H := ⟨hKv_sub hvu, mem_ball_zero_iff.mpr hρw⟩
    have hR1_cd : ContDiffAt ℝ ∞ R₁ (u, w) :=
      (hχn_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub huK).1) |>.comp (u, w) contDiffAt_fst).smul
        ((hf₁_cd.contDiffAt (hΩH_open.mem_nhds hq_mem)).comp (u, w)
          (((hv_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub huK).1)).comp (u, w) contDiffAt_fst).prodMk (contDiffAt_snd.const_smul ρ)))
    have hR2_cd : ContDiffAt ℝ ∞ R₂ (u, w) :=
      (hχn_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub huK).1) |>.comp (u, w) contDiffAt_fst).smul
        ((hf₂_cd.contDiffAt (hΩH_open.mem_nhds hq_mem)).comp (u, w)
          (((hv_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub huK).1)).comp (u, w) contDiffAt_fst).prodMk (contDiffAt_snd.const_smul ρ)))
    have hAvw_fd : HasFDerivAt (fun p : Euc 2 × Euc 2 => ρ • Av p.1 p.2)
        (ρ • (((fderiv ℝ Av u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).flip w +
          (Av u).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))) (u, w) := by
      have h1 : HasFDerivAt (Av ∘ Prod.fst) ((fderiv ℝ Av u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (u, w) :=
        ((hAv_cd.contDiffAt (hΩu'_open.mem_nhds (hKu_sub huK))).differentiableAt (by simp)).hasFDerivAt.comp (u, w)
          (hasFDerivAt_fst (p := (u, w)))
      have h2 := h1.clm_apply (hasFDerivAt_snd (p := (u, w)))
      have h3 : HasFDerivAt (fun p : Euc 2 × Euc 2 => ρ • Av p.1 p.2) _ (u, w) :=
        (h2.const_smul ρ).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      convert h3 using 1; refine ContinuousLinearMap.ext fun p => ?_; rcases p with ⟨du, dw⟩; simp [add_comm]
    have hv_p_fd : HasFDerivAt (fun p : Euc 2 × Euc 2 => v p.1) ((fderiv ℝ v u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) (u, w) :=
      ((hv_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub huK).1)).differentiableAt (by simp)).hasFDerivAt.comp (u, w)
        (hasFDerivAt_fst (p := (u, w)))
    have hB_fd : HasFDerivAt B
        ((((fderiv ℝ v u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))) + fderiv ℝ R₁ (u, w)).prod
          (ρ • (((fderiv ℝ Av u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).flip w +
            (Av u).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) + fderiv ℝ R₂ (u, w))) (u, w) := by
      rw [show B = fun p => (v p.1 + R₁ p, ρ • Av p.1 p.2 + R₂ p) from funext hB_eq]
      exact (hv_p_fd.add (hR1_cd.differentiableAt (by simp)).hasFDerivAt).prodMk
        (hAvw_fd.add (hR2_cd.differentiableAt (by simp)).hasFDerivAt)
    have hPart := hR_partials u w huK hw1
    have hR1_split (du dw : Euc 2) :
        fderiv ℝ R₁ (u, w) (du, dw) = fderiv ℝ (fun u' => R₁ (u', w)) u du + fderiv ℝ (fun w' => R₁ (u, w')) w dw := by
      have h1 : HasFDerivAt (fun u' => R₁ (u', w)) ((fderiv ℝ R₁ (u, w)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) u := by
        simpa only [Function.comp_def] using (hR1_cd.differentiableAt (by simp)).hasFDerivAt.comp u (h_inl_const u w)
      have h2 : HasFDerivAt (fun w' => R₁ (u, w')) ((fderiv ℝ R₁ (u, w)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) w := by
        simpa only [Function.comp_def] using (hR1_cd.differentiableAt (by simp)).hasFDerivAt.comp w (h_inr_const u w)
      rw [h1.fderiv, h2.fderiv]; simp only [ContinuousLinearMap.comp_apply, ← map_add]; simp
    have hR2_split (du dw : Euc 2) :
        fderiv ℝ R₂ (u, w) (du, dw) = fderiv ℝ (fun u' => R₂ (u', w)) u du + fderiv ℝ (fun w' => R₂ (u, w')) w dw := by
      have h1 : HasFDerivAt (fun u' => R₂ (u', w)) ((fderiv ℝ R₂ (u, w)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) u := by
        simpa only [Function.comp_def] using (hR2_cd.differentiableAt (by simp)).hasFDerivAt.comp u (h_inl_const u w)
      have h2 : HasFDerivAt (fun w' => R₂ (u, w')) ((fderiv ℝ R₂ (u, w)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) w := by
        simpa only [Function.comp_def] using (hR2_cd.differentiableAt (by simp)).hasFDerivAt.comp w (h_inr_const u w)
      rw [h1.fderiv, h2.fderiv]; simp only [ContinuousLinearMap.comp_apply, ← map_add]; simp
    have hinj : Function.Injective (fderiv ℝ B (u, w)) := by
      rw [hB_fd.fderiv, injective_iff_map_eq_zero]; intro ⟨du, dw⟩ h0
      have h01 : fderiv ℝ v u du + fderiv ℝ R₁ (u, w) (du, dw) = 0 := congrArg Prod.fst h0
      have h02 : ρ • (fderiv ℝ Av u du w + Av u dw) + fderiv ℝ R₂ (u, w) (du, dw) = 0 := congrArg Prod.snd h0
      have hdu_bd : (c_v / 2) * ‖du‖ ≤ K₁ * ρ * (‖du‖ + ‖dw‖) := by
        have hcv := hcv_lb u huK du
        have heq : fderiv ℝ v u du = -(fderiv ℝ R₁ (u, w) (du, dw)) := eq_neg_of_add_eq_zero_left h01
        have hnr : ‖fderiv ℝ R₁ (u, w) (du, dw)‖ ≤ K₁ * ρ * (‖du‖ + ‖dw‖) := by
          rw [hR1_split]
          have ha := (ContinuousLinearMap.le_opNorm _ du).trans (mul_le_mul_of_nonneg_right hPart.2.1 (norm_nonneg du))
          have hb := (ContinuousLinearMap.le_opNorm _ dw).trans (mul_le_mul_of_nonneg_right hPart.2.2.2.1 (norm_nonneg dw))
          have htri := norm_add_le (fderiv ℝ (fun u' => R₁ (u', w)) u du) (fderiv ℝ (fun w' => R₁ (u, w')) w dw)
          dsimp only [K₁]
          have hnn1 : 0 ≤ (M_dχ * M + M * M_dv) * ρ * ‖dw‖ := by positivity
          have hnn2 : 0 ≤ M * ρ * ‖du‖ := by positivity
          linarith
        rw [heq, norm_neg] at hcv; nlinarith [norm_nonneg du, hcv_pos]
      have hdu_le : ‖du‖ ≤ (4 * K₁ / c_v) * ρ * ‖dw‖ := by
        have h1 : (c_v / 4) * ‖du‖ ≤ K₁ * ρ * ‖dw‖ := by nlinarith [norm_nonneg du]
        have h2 : (4 * K₁ / c_v) * ρ * ‖dw‖ = (K₁ * ρ * ‖dw‖) / (c_v / 4) := by field_simp [hcv_pos.ne']
        rw [h2, le_div_iff₀ (by positivity)]; linarith
      have hdw_bd : ρ * c_A * ‖dw‖ ≤ ρ * K₂ * ‖du‖ + K₃ * ρ ^ 2 * ‖dw‖ := by
        have hcA := hcA_lb (v u) hvu dw
        have heq : ρ • Av u dw = -(ρ • fderiv ℝ Av u du w + fderiv ℝ R₂ (u, w) (du, dw)) := by
          rw [smul_add] at h02; exact eq_neg_of_add_eq_zero_left (by rw [← h02]; abel)
        have hnl : ‖ρ • Av u dw‖ = ρ * ‖Av u dw‖ := by rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        have hA' : ‖ρ • fderiv ℝ Av u du w‖ ≤ ρ * M_dAv * ‖du‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ Av u du) w
          have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ Av u) du
          have h3 : ‖fderiv ℝ Av u du w‖ ≤ M_dAv * ‖du‖ := by
            have := h1.trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right (hMdAv u huK) (norm_nonneg du))) (norm_nonneg w))
            exact this.trans (mul_le_of_le_one_right (by positivity) hw1)
          nlinarith
        have hnr2 : ‖fderiv ℝ R₂ (u, w) (du, dw)‖ ≤ (M_dχ * M * (ρ_H / 2) + M * M_dv) * ρ * ‖du‖ + K₃ * ρ ^ 2 * ‖dw‖ := by
          rw [hR2_split]
          have ha := (ContinuousLinearMap.le_opNorm _ du).trans (mul_le_mul_of_nonneg_right hPart.2.2.2.2.2.1 (norm_nonneg du))
          have hb := (ContinuousLinearMap.le_opNorm _ dw).trans (mul_le_mul_of_nonneg_right hPart.2.2.2.2.2.2.2 (norm_nonneg dw))
          exact (norm_add_le _ _).trans (by dsimp only [K₃]; linarith)
        have htri := norm_add_le (ρ • fderiv ℝ Av u du w) (fderiv ℝ R₂ (u, w) (du, dw))
        rw [heq, norm_neg] at hnl; dsimp only [K₂]; nlinarith [hcA]
      have hdw0 : ‖dw‖ = 0 := by
        have h1 : c_A * ‖dw‖ ≤ K₂ * ‖du‖ + K₃ * ρ * ‖dw‖ := by nlinarith [hρ0]
        have h2 : c_A * ‖dw‖ ≤ (K₂ * (4 * K₁ / c_v) + K₃) * ρ * ‖dw‖ := by nlinarith [hK₂_pos, hdu_le]
        by_contra hne; have hpos : 0 < ‖dw‖ := lt_of_le_of_ne (norm_nonneg dw) (Ne.symm hne)
        nlinarith [hρ_cA]
      have hdu0 : ‖du‖ = 0 := by rw [hdw0, mul_zero] at hdu_le; exact le_antisymm hdu_le (norm_nonneg du)
      exact Prod.ext (norm_eq_zero.mp hdu0) (norm_eq_zero.mp hdw0)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · -- Part 2: Local injectivity `B (u₁, w₁) = B (u₂, w₂) → u₁ = u₂ ∧ w₁ = w₂` for `‖u₁ - u₂‖ < δ_u`!
    intro u₁ u₂ w₁ w₂ hu₁_lo hu₁_hi hu₂_lo hu₂_hi hdist hw₁ hw₂ hEq
    have hseg_K : ∀ u ∈ segment ℝ u₁ u₂, u ∈ K_u := fun u hu => by
      rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
      have hsub : a • u₁ + b • u₂ - u₁ = b • (u₂ - u₁) := by
        have : a = 1 - b := by linarith
        rw [this, sub_smul, one_smul]; module
      have hdn : ‖a • u₁ + b • u₂ - u₁‖ ≤ δ_pad / 2 := by
        rw [hsub, norm_smul, Real.norm_of_nonneg hb, norm_sub_rev]
        have hb1 : b ≤ 1 := by linarith
        exact (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)).trans
          (by rw [one_mul]; exact hdist.le.trans (min_le_left _ _))
      have htr1 := norm_sub_norm_le (a • u₁ + b • u₂) u₁
      have htr2 := norm_sub_norm_le u₁ (a • u₁ + b • u₂)
      rw [norm_sub_rev] at htr2
      exact ⟨by linarith, by linarith⟩
    have hv_lb : (c_v / 2) * ‖u₁ - u₂‖ ≤ ‖v u₁ - v u₂‖ := by
      let g (u : Euc 2) : Euc 2 := v u - fderiv ℝ v u₁ u
      have hg_mv : ‖g u₂ - g u₁‖ ≤ (M_ddv * δ_u) * ‖u₂ - u₁‖ :=
        (convex_segment u₁ u₂).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := M_ddv * δ_u)
          (fun u hu => ((hv_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub (hseg_K u hu)).1)).differentiableAt (by simp)).sub (fderiv ℝ v u₁).differentiableAt)
          (fun u hu => by
            have hfd : fderiv ℝ g u = fderiv ℝ v u - fderiv ℝ v u₁ :=
              (((hv_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub (hseg_K u hu)).1)).differentiableAt (by simp)).hasFDerivAt.sub
                (fderiv ℝ v u₁).hasFDerivAt).fderiv
            rw [hfd]
            have hmv2 := (convex_segment u₁ u₂).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ v) (C := M_ddv)
              (fun x hx => (hdv_cd.contDiffAt (hΩu_open.mem_nhds (hKu_sub (hseg_K x hx)).1)).differentiableAt (by simp))
              (fun x hx => hMddv x (hseg_K x hx)) (left_mem_segment ℝ u₁ u₂) hu
            have hdu_lt : ‖u - u₁‖ ≤ δ_u := by
              rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
              have hsub : a • u₁ + b • u₂ - u₁ = b • (u₂ - u₁) := by rw [show a = 1 - b by linarith, sub_smul, one_smul]; module
              rw [hsub, norm_smul, Real.norm_of_nonneg hb, norm_sub_rev]
              nlinarith [norm_nonneg (u₁ - u₂)]
            exact hmv2.trans (mul_le_mul_of_nonneg_left hdu_lt hMddv_pos.le))
          (left_mem_segment ℝ u₁ u₂) (right_mem_segment ℝ u₁ u₂)
      have hMd_le : M_ddv * δ_u ≤ c_v / 2 := by
        have h1 : δ_u ≤ c_v / (2 * M_ddv) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at h1; linarith
      have hg_eq : g u₂ - g u₁ = (v u₂ - v u₁) - fderiv ℝ v u₁ (u₂ - u₁) := by dsimp only [g]; rw [map_sub]; abel
      rw [hg_eq, norm_sub_rev u₂ u₁] at hg_mv
      have hcv := hcv_lb u₁ (hseg_K u₁ (left_mem_segment ℝ u₁ u₂)) (u₂ - u₁)
      rw [norm_sub_rev u₂ u₁] at hcv
      have htri := norm_sub_norm_le (fderiv ℝ v u₁ (u₂ - u₁)) (v u₂ - v u₁)
      rw [norm_sub_rev (fderiv ℝ v u₁ (u₂ - u₁)), norm_sub_rev (v u₂) (v u₁)] at htri
      nlinarith [norm_nonneg (u₁ - u₂)]
    have hEq' : B (u₁, w₁) = B (u₂, w₂) := hEq
    have hEq1 : v u₁ + R₁ (u₁, w₁) = v u₂ + R₁ (u₂, w₂) := by
      have := congrArg Prod.fst hEq'; rwa [hB_eq, hB_eq] at this
    have hEq2 : ρ • Av u₁ w₁ + R₂ (u₁, w₁) = ρ • Av u₂ w₂ + R₂ (u₂, w₂) := by
      have := congrArg Prod.snd hEq'; rwa [hB_eq, hB_eq] at this
    have hR1_diff : ‖R₁ (u₁, w₁) - R₁ (u₂, w₂)‖ ≤ K₁ * ρ * (‖u₁ - u₂‖ + ‖w₁ - w₂‖) := by
      have hu1K := hseg_K u₁ (left_mem_segment ℝ u₁ u₂)
      have hdu := (convex_segment u₁ u₂).norm_image_sub_le_of_norm_fderiv_le (f := fun u => R₁ (u, w₂))
        (C := (M_dχ * M + M * M_dv) * ρ)
        (fun u hu => (hR_partials u w₂ (hseg_K u hu) hw₂).1)
        (fun u hu => (hR_partials u w₂ (hseg_K u hu) hw₂).2.1)
        (right_mem_segment ℝ u₁ u₂) (left_mem_segment ℝ u₁ u₂)
      have hdw := (convex_closedBall (0 : Euc 2) 1).norm_image_sub_le_of_norm_fderiv_le (f := fun w => R₁ (u₁, w))
        (C := M * ρ)
        (fun w hw => (hR_partials u₁ w hu1K (mem_closedBall_zero_iff.mp hw)).2.2.1)
        (fun w hw => (hR_partials u₁ w hu1K (mem_closedBall_zero_iff.mp hw)).2.2.2.1)
        (mem_closedBall_zero_iff.mpr hw₂) (mem_closedBall_zero_iff.mpr hw₁)
      have hsp : R₁ (u₁, w₁) - R₁ (u₂, w₂) = (R₁ (u₁, w₁) - R₁ (u₁, w₂)) + (R₁ (u₁, w₂) - R₁ (u₂, w₂)) := by abel
      rw [hsp]; dsimp only [K₁]
      have hnn1 : 0 ≤ (M_dχ * M + M * M_dv) * ρ * ‖w₁ - w₂‖ := by positivity
      have hnn2 : 0 ≤ M * ρ * ‖u₁ - u₂‖ := by positivity
      exact (norm_add_le _ _).trans (by linarith)
    have hdu_le : ‖u₁ - u₂‖ ≤ (4 * K₁ / c_v) * ρ * ‖w₁ - w₂‖ := by
      have hveq : v u₁ - v u₂ = -(R₁ (u₁, w₁) - R₁ (u₂, w₂)) := by
        apply eq_of_sub_eq_zero
        calc v u₁ - v u₂ - -(R₁ (u₁, w₁) - R₁ (u₂, w₂))
            = (v u₁ + R₁ (u₁, w₁)) - (v u₂ + R₁ (u₂, w₂)) := by abel
          _ = 0 := sub_eq_zero.mpr hEq1
      rw [hveq, norm_neg] at hv_lb
      have h1 : (c_v / 4) * ‖u₁ - u₂‖ ≤ K₁ * ρ * ‖w₁ - w₂‖ := by nlinarith [norm_nonneg (u₁ - u₂)]
      have h2 : (4 * K₁ / c_v) * ρ * ‖w₁ - w₂‖ = (K₁ * ρ * ‖w₁ - w₂‖) / (c_v / 4) := by field_simp [hcv_pos.ne']
      rw [h2, le_div_iff₀ (by positivity)]; linarith
    have hR2_diff : ‖R₂ (u₁, w₁) - R₂ (u₂, w₂)‖ ≤ (M_dχ * M * (ρ_H / 2) + M * M_dv) * ρ * ‖u₁ - u₂‖ + K₃ * ρ ^ 2 * ‖w₁ - w₂‖ := by
      have hu1K := hseg_K u₁ (left_mem_segment ℝ u₁ u₂)
      have hdu := (convex_segment u₁ u₂).norm_image_sub_le_of_norm_fderiv_le (f := fun u => R₂ (u, w₂))
        (C := (M_dχ * M * (ρ_H / 2) + M * M_dv) * ρ)
        (fun u hu => (hR_partials u w₂ (hseg_K u hu) hw₂).2.2.2.2.1)
        (fun u hu => (hR_partials u w₂ (hseg_K u hu) hw₂).2.2.2.2.2.1)
        (right_mem_segment ℝ u₁ u₂) (left_mem_segment ℝ u₁ u₂)
      have hdw := (convex_closedBall (0 : Euc 2) 1).norm_image_sub_le_of_norm_fderiv_le (f := fun w => R₂ (u₁, w))
        (C := M * ρ ^ 2)
        (fun w hw => (hR_partials u₁ w hu1K (mem_closedBall_zero_iff.mp hw)).2.2.2.2.2.2.1)
        (fun w hw => (hR_partials u₁ w hu1K (mem_closedBall_zero_iff.mp hw)).2.2.2.2.2.2.2)
        (mem_closedBall_zero_iff.mpr hw₂) (mem_closedBall_zero_iff.mpr hw₁)
      have hsp : R₂ (u₁, w₁) - R₂ (u₂, w₂) = (R₂ (u₁, w₁) - R₂ (u₁, w₂)) + (R₂ (u₁, w₂) - R₂ (u₂, w₂)) := by abel
      rw [hsp]; dsimp only [K₃]; exact (norm_add_le _ _).trans (by linarith)
    have hAv_diff : ‖Av u₁ w₂ - Av u₂ w₂‖ ≤ M_dAv * ‖u₁ - u₂‖ := by
      have hmv := (convex_segment u₁ u₂).norm_image_sub_le_of_norm_fderiv_le (f := Av) (C := M_dAv)
        (fun u hu => (hAv_cd.contDiffAt (hΩu'_open.mem_nhds (hKu_sub (hseg_K u hu)))).differentiableAt (by simp))
        (fun u hu => hMdAv u (hseg_K u hu)) (right_mem_segment ℝ u₁ u₂) (left_mem_segment ℝ u₁ u₂)
      calc ‖Av u₁ w₂ - Av u₂ w₂‖
          = ‖(Av u₁ - Av u₂) w₂‖ := rfl
        _ ≤ ‖Av u₁ - Av u₂‖ * ‖w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M_dAv * ‖u₁ - u₂‖) * 1 := mul_le_mul hmv hw₂ (norm_nonneg _) (by positivity)
        _ = M_dAv * ‖u₁ - u₂‖ := mul_one _
    have hcA := hcA_lb (v u₁) (mem_closedBall_zero_iff.mpr (hv_in u₁ (by linarith) (by linarith))) (w₁ - w₂)
    have hA_eq : ρ • Av u₁ (w₁ - w₂) = -(ρ • (Av u₁ w₂ - Av u₂ w₂) + (R₂ (u₁, w₁) - R₂ (u₂, w₂))) := by
      apply eq_of_sub_eq_zero; rw [map_sub, smul_sub, smul_sub]
      calc ρ • Av u₁ w₁ - ρ • Av u₁ w₂ - -(ρ • Av u₁ w₂ - ρ • Av u₂ w₂ + (R₂ (u₁, w₁) - R₂ (u₂, w₂)))
          = (ρ • Av u₁ w₁ + R₂ (u₁, w₁)) - (ρ • Av u₂ w₂ + R₂ (u₂, w₂)) := by abel
        _ = 0 := sub_eq_zero.mpr hEq2
    have hnl : ‖ρ • Av u₁ (w₁ - w₂)‖ = ρ * ‖Av u₁ (w₁ - w₂)‖ := by rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    have hA_sc : ‖ρ • (Av u₁ w₂ - Av u₂ w₂)‖ ≤ ρ * M_dAv * ‖u₁ - u₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      exact (mul_le_mul_of_nonneg_left hAv_diff hρ0.le).trans_eq (by ring)
    have htri := norm_add_le (ρ • (Av u₁ w₂ - Av u₂ w₂)) (R₂ (u₁, w₁) - R₂ (u₂, w₂))
    rw [hA_eq, norm_neg] at hnl
    have hdw_bd : c_A * ‖w₁ - w₂‖ ≤ K₂ * ‖u₁ - u₂‖ + K₃ * ρ * ‖w₁ - w₂‖ := by
      have h1 : ρ * (c_A * ‖w₁ - w₂‖) ≤ ρ * ‖Av u₁ (w₁ - w₂)‖ := mul_le_mul_of_nonneg_left hcA hρ0.le
      have h2 : ρ * ‖Av u₁ (w₁ - w₂)‖ ≤
          ρ * M_dAv * ‖u₁ - u₂‖ + ((M_dχ * M * (ρ_H / 2) + M * M_dv) * ρ * ‖u₁ - u₂‖ + K₃ * ρ ^ 2 * ‖w₁ - w₂‖) := by
        linarith only [hnl, htri, hA_sc, hR2_diff]
      have h3 : ρ * M_dAv * ‖u₁ - u₂‖ + ((M_dχ * M * (ρ_H / 2) + M * M_dv) * ρ * ‖u₁ - u₂‖ + K₃ * ρ ^ 2 * ‖w₁ - w₂‖) =
          ρ * (K₂ * ‖u₁ - u₂‖ + K₃ * ρ * ‖w₁ - w₂‖) := by dsimp only [K₂]; ring
      exact le_of_mul_le_mul_left (by linarith only [h1, h2, h3]) hρ0
    have hw_eq : w₁ = w₂ := by
      have hmul := mul_le_mul_of_nonneg_left hdu_le hK₂_pos.le
      have heq : K₂ * ((4 * K₁ / c_v) * ρ * ‖w₁ - w₂‖) + K₃ * ρ * ‖w₁ - w₂‖ =
          (K₂ * (4 * K₁ / c_v) + K₃) * ρ * ‖w₁ - w₂‖ := by ring
      have h2 : c_A * ‖w₁ - w₂‖ ≤ (K₂ * (4 * K₁ / c_v) + K₃) * ρ * ‖w₁ - w₂‖ := by linarith only [hdw_bd, hmul, heq]
      by_contra hne
      have hpos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hlt := mul_lt_mul_of_pos_right hρ_cA hpos
      linarith only [h2, hlt]
    have hu_eq : u₁ = u₂ := by
      rw [hw_eq, sub_self, norm_zero, mul_zero] at hdu_le
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hdu_le (norm_nonneg _)))
    exact ⟨hu_eq, hw_eq⟩

end S31SNormalFrameBlend

#print axioms s31s_annulus_blend_bij_and_inj

end Poincare4DModern.Core
