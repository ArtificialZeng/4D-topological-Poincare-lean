import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B2_SingleStepCleanRebase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3AmbientWhitneyPostcomp4D
import Submission.P4D.Poincare4DModern.DiffTop.KupkaSmaleTransversality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 `Sub3.2` Step D (`FinWhitney`) — Ambient Transversality & Finite-Set Postcomposition Engine
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03D2D1_AmbientFinTransvPostcomp4D`)

Provides the two compactly supported `SmoothDiffeo4D M` postcomposition engines needed to add
`hDisc_fin_whitney` (`BdyV2Round2TubedWhitneyFamily`) on top of `03D2B2` with ZERO extra hypotheses
on `topCap0` and ZERO edits to `03D1B`/`03D2B1`/`03D2B2A`/`03D2B2`:

1. **`v6attack_ambient_move_fin_off_surfaces_4d`**:
   Given a finite set `Y ⊆ Ω` (open) and finitely many smooth 2D surfaces `Q_surf : Fin N_Q → Euc 2 → M`,
   produces a compactly supported `SmoothDiffeo4D M` `Φ` (`K_supp ⊆ Ω`) moving every `y ∈ Y` off
   `⋃ q, Q_surf q '' Metric.closedBall (0 : Euc 2) 1` via lower-to-higher Sard (`2 < 4`) +
   `bumpTranslationVF`.
2. **`v6attack_ambient_transverse_preserve_and_localize_4d`**:
   Given a smooth 2D map `α` on compact `KA ⊆ UA`, finitely many already-transverse stationary
   smooth 2D surfaces `T_surf : Fin N_T → Euc 2 → M` on `Metric.closedBall (0 : Euc 2) 1`, finitely
   many new target smooth 2D surfaces `Q_surf : Fin N_Q → Euc 2 → M`, and an open set `Ω` containing
   `α '' KA ∩ (⋃ q, Q_surf q '' Metric.closedBall (0 : Euc 2) 1)`, produces a compactly supported
   `SmoothDiffeo4D M` `Φ` (`K_supp ⊆ Ω`) that simultaneously:
   - preserves manifold transversality of `Φ ∘ α` to ALL `T_surf t` on ALL of `KA × closedBall 0 1`, AND
   - achieves manifold transversality of `Φ ∘ α` to ALL `Q_surf q` on ALL of `KA × closedBall 0 1`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff

section AmbientFinTransv

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

open Classical in
/-- Chart-localized smooth bump-translation isotopy on `M` (public mirror of
`KupkaSmaleTransversality5D.chartBumpFlow`, built from public `bumpTranslationVF`). -/
private def v6ChartBumpFlow
    (e : OpenPartialHomeomorph M Euc4) (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ) (v : Euc4) :
    ℝ → M → M :=
  fun t x =>
    if x ∈ e.source then
      if e x ∈ Metric.closedBall u₀ (3 * ρ / 2) then
        e.symm ((bumpTranslationVF u₀ hρ v).flow t (e x))
      else x
    else x

private lemma v6ChartBumpFlow_mem_closedBall (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ) (v : Euc4)
    (t : ℝ) {u : Euc4} (hu : u ∈ Metric.closedBall u₀ (3 * ρ / 2)) :
    (bumpTranslationVF u₀ hρ v).flow t u ∈ Metric.closedBall u₀ (3 * ρ / 2) := by
  by_contra hnot
  obtain ⟨_, _, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
  have hback := (hW_props v).2.2.1 (-t) ((bumpTranslationVF u₀ hρ v).flow t u) hnot
  rw [(bumpTranslationVF u₀ hρ v).flow_add, neg_add_cancel, (bumpTranslationVF u₀ hρ v).flow_zero] at hback
  exact hnot (hback ▸ hu)

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma v6ChartBumpFlow_props
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target) (v : Euc4) :
    let Ψ := v6ChartBumpFlow e u₀ hρ v
    let W := bumpTranslationVF u₀ hρ v
    (∀ x, Ψ 0 x = x) ∧
    (∀ s t x, Ψ s (Ψ t x) = Ψ (s + t) x) ∧
    (∀ t x, x ∉ e.symm '' Metric.closedBall u₀ (3 * ρ / 2) → Ψ t x = x) ∧
    (∀ t, ∀ x ∈ e.source, e x ∈ Metric.ball u₀ (2 * ρ) →
      Ψ t x ∈ e.source ∧ e (Ψ t x) = W.flow t (e x)) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry Ψ) := by
  intro Ψ W
  have h32_sub : Metric.closedBall u₀ (3 * ρ / 2) ⊆ Metric.ball u₀ (2 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have h2_sub : Metric.ball u₀ (2 * ρ) ⊆ e.target :=
    Metric.ball_subset_closedBall.trans hball
  obtain ⟨_, _, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
  have hW_fix := (hW_props v).2.2.1
  have hK_cpt : IsCompact (e.symm '' Metric.closedBall u₀ (3 * ρ / 2)) :=
    (isCompact_closedBall u₀ (3 * ρ / 2)).image_of_continuousOn
      (e.continuousOn_symm.mono (h32_sub.trans h2_sub))
  have hΨ_eq_chart : ∀ t, ∀ x ∈ e.source, e x ∈ Metric.ball u₀ (2 * ρ) →
      Ψ t x = e.symm (W.flow t (e x)) := fun t x hx hxb => by
    dsimp only [Ψ, W, v6ChartBumpFlow]
    simp only [hx, ↓reduceIte]
    by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
    · simp only [hcb, ↓reduceIte]
    · simp only [hcb, ↓reduceIte]
      rw [hW_fix t (e x) hcb, e.left_inv hx]
  have hΨ_mem_src : ∀ t, ∀ x ∈ e.source, e x ∈ Metric.ball u₀ (2 * ρ) →
      Ψ t x ∈ e.source ∧ e (Ψ t x) = W.flow t (e x) := fun t x hx hxb => by
    rw [hΨ_eq_chart t x hx hxb]
    have htgt : W.flow t (e x) ∈ e.target := by
      by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
      · exact (h32_sub.trans h2_sub) (v6ChartBumpFlow_mem_closedBall u₀ hρ v t hcb)
      · rw [hW_fix t (e x) hcb]; exact h2_sub hxb
    exact ⟨e.map_target htgt, e.right_inv htgt⟩
  refine ⟨?_, ?_, ?_, hΨ_mem_src, ?_⟩
  · intro x
    dsimp only [Ψ, v6ChartBumpFlow]
    by_cases hx : x ∈ e.source
    · by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
      · simp only [hx, hcb, ↓reduceIte]
        rw [(bumpTranslationVF u₀ hρ v).flow_zero, e.left_inv hx]
      · simp only [hx, hcb, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
  · intro s t x
    by_cases hx : x ∈ e.source
    · by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
      · have h1 : Ψ t x = e.symm (W.flow t (e x)) := by
          dsimp only [Ψ, W, v6ChartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
        have hcb_t : W.flow t (e x) ∈ Metric.closedBall u₀ (3 * ρ / 2) :=
          v6ChartBumpFlow_mem_closedBall u₀ hρ v t hcb
        have htgt_t : W.flow t (e x) ∈ e.target := (h32_sub.trans h2_sub) hcb_t
        have hsrc_t : e.symm (W.flow t (e x)) ∈ e.source := e.map_target htgt_t
        rw [h1]
        dsimp only [Ψ, W, v6ChartBumpFlow] at hcb_t htgt_t hsrc_t ⊢
        simp only [hsrc_t, hx, hcb, ↓reduceIte, e.right_inv htgt_t, hcb_t,
          (bumpTranslationVF u₀ hρ v).flow_add]
      · have h1 : Ψ t x = x := by dsimp only [Ψ, v6ChartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
        rw [h1]; dsimp only [Ψ, v6ChartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
    · have h1 : Ψ t x = x := by dsimp only [Ψ, v6ChartBumpFlow]; simp only [hx, ↓reduceIte]
      rw [h1]; dsimp only [Ψ, v6ChartBumpFlow]; simp only [hx, ↓reduceIte]
  · intro t x hxK
    dsimp only [Ψ, v6ChartBumpFlow]
    by_cases hx : x ∈ e.source
    · by_cases hcb : e x ∈ Metric.closedBall u₀ (3 * ρ / 2)
      · exfalso; exact hxK ⟨e x, hcb, e.left_inv hx⟩
      · simp only [hx, hcb, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
  · intro ⟨t₀, x₀⟩
    by_cases hxK : x₀ ∈ e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
    · rcases hxK with ⟨u, hu, rfl⟩
      have hu_tgt : u ∈ e.target := (h32_sub.trans h2_sub) hu
      have hx₀_src : e.symm u ∈ e.source := e.map_target hu_tgt
      let U : Set M := e.source ∩ e ⁻¹' Metric.ball u₀ (2 * ρ)
      have hU_open : IsOpen U :=
        e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hx₀_U : e.symm u ∈ U := ⟨hx₀_src, by rw [Set.mem_preimage, e.right_inv hu_tgt]; exact h32_sub hu⟩
      have hev : Function.uncurry Ψ =ᶠ[𝓝 (t₀, e.symm u)]
          fun p : ℝ × M => e.symm (W.flow p.1 (e p.2)) := by
        filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hx₀_U⟩] with p hp
        exact hΨ_eq_chart p.1 p.2 hp.2.1 hp.2.2
      have hW_mem_tgt : W.flow t₀ (e (e.symm u)) ∈ e.target := by
        rw [e.right_inv hu_tgt]
        exact (h32_sub.trans h2_sub) (v6ChartBumpFlow_mem_closedBall u₀ hρ v t₀ hu)
      have hcomp_in : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, ℝ × Euc4)) ∞
          (fun p : ℝ × M => (p.1, e p.2)) (t₀, e.symm u) :=
        contMDiffAt_fst.prodMk_space
          (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hx₀_src)).comp
            (t₀, e.symm u) contMDiffAt_snd)
      have hflow_md : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
          (fun q : ℝ × Euc4 => W.flow q.1 q.2) (t₀, e (e.symm u)) :=
        W.contDiff_flow_joint.contMDiff.contMDiffAt
      have hsymm_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm
          (W.flow t₀ (e (e.symm u))) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds hW_mem_tgt)
      have hcomp_full : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc4))) (𝓘(ℝ, Euc4)) ∞
          (fun p : ℝ × M => e.symm (W.flow p.1 (e p.2))) (t₀, e.symm u) :=
        hsymm_md.comp (t₀, e.symm u) (hflow_md.comp (t₀, e.symm u) hcomp_in)
      exact hcomp_full.congr_of_eventuallyEq hev
    · have hev : Function.uncurry Ψ =ᶠ[𝓝 (t₀, x₀)] fun p : ℝ × M => p.2 := by
        filter_upwards [(isOpen_univ.prod hK_cpt.isClosed.isOpen_compl).mem_nhds ⟨trivial, hxK⟩] with p hp
        dsimp only [Function.uncurry, Ψ, v6ChartBumpFlow]
        split_ifs with hx hcb
        · exfalso; exact hp.2 ⟨e p.2, hcb, e.left_inv hx⟩
        · rfl
        · rfl
      exact contMDiffAt_snd.congr_of_eventuallyEq hev

/-- Build a global `SmoothDiffeo4D M` from `v6ChartBumpFlow e u₀ hρ v 1`. -/
private def v6ChartBumpDiffeo
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target) (v : Euc4) : SmoothDiffeo4D M :=
  let hP := v6ChartBumpFlow_props he u₀ hρ hball v
  have hsm : ∀ t, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (v6ChartBumpFlow e u₀ hρ v t) := fun t =>
    hP.2.2.2.2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  { toHomeomorph :=
      { toFun := v6ChartBumpFlow e u₀ hρ v 1
        invFun := v6ChartBumpFlow e u₀ hρ v (-1)
        left_inv := fun x => by rw [hP.2.1, neg_add_cancel, hP.1]
        right_inv := fun x => by rw [hP.2.1, add_neg_cancel, hP.1]
        continuous_toFun := (hsm 1).continuous
        continuous_invFun := (hsm (-1)).continuous }
    contMDiff_fwd := hsm 1
    contMDiff_bwd := hsm (-1) }

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Uniform `C^0` displacement bound for `v6ChartBumpFlow e u₀ hρ v 1` as `v → 0`. -/
private lemma v6_chartBumpFlow_exists_c0_margin
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ η > 0, ∀ v : Euc4, ‖v‖ < η → ∀ x : M, dist (v6ChartBumpFlow e u₀ hρ v 1 x) x < δ := by
  have h32_sub : Metric.closedBall u₀ (3 * ρ / 2) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hball
  have huc : UniformContinuousOn e.symm (Metric.closedBall u₀ (3 * ρ / 2)) :=
    (isCompact_closedBall u₀ (3 * ρ / 2)).uniformContinuousOn_of_continuous
      (e.continuousOn_symm.mono h32_sub)
  obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ0
  obtain ⟨_, _, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
  refine ⟨η, hη0, fun v hv x => ?_⟩
  by_cases hxK : x ∈ e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
  · rcases hxK with ⟨u, hu, rfl⟩
    have hu_tgt : u ∈ e.target := h32_sub hu
    have hx_src : e.symm u ∈ e.source := e.map_target hu_tgt
    have hu_b2 : e (e.symm u) ∈ Metric.ball u₀ (2 * ρ) := by
      rw [e.right_inv hu_tgt]; exact Metric.closedBall_subset_ball (by linarith) hu
    have hch := (v6ChartBumpFlow_props he u₀ hρ hball v).2.2.2.1 1 (e.symm u) hx_src hu_b2
    have hmem_fl : (bumpTranslationVF u₀ hρ v).flow 1 u ∈ Metric.closedBall u₀ (3 * ρ / 2) :=
      v6ChartBumpFlow_mem_closedBall u₀ hρ v 1 hu
    have hEq_fl : v6ChartBumpFlow e u₀ hρ v 1 (e.symm u) =
        e.symm ((bumpTranslationVF u₀ hρ v).flow 1 u) := by
      rw [← e.left_inv hch.1, hch.2, e.right_inv hu_tgt]
    rw [hEq_fl]
    refine hη _ hmem_fl _ hu ?_
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (by simpa using (hW_props v).1 1 u) hv
  · rw [(v6ChartBumpFlow_props he u₀ hρ hball v).2.2.1 1 x hxK, dist_self]; exact hδ0

/-- Continuous determinant of a `4 × 4` CLM `Euc4 →L[ℝ] Euc4`. -/
private lemma v6_continuous_clm_det_4 :
    Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
  have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
      fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := by
    funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
  rw [hEq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hentry : (fun L : Euc4 →L[ℝ] Euc4 =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap i j) =
      fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i := by
    funext L; simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
  rw [hentry]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous

/-- `C^1` preservation of manifold transversality under small `v6ChartBumpFlow e u₀ hρ v 1` composition. -/
private lemma v6_exists_chartBump_margin_preserve_transverse
    {α : Euc 2 → M} {KA UA : Set (Euc 2)}
    (hKA_cpt : IsCompact KA) (hUA_open : IsOpen UA) (hKA_sub : KA ⊆ UA)
    (hα_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α UA)
    {β : Euc 2 → M} {D UB : Set (Euc 2)}
    (hD_cpt : IsCompact D) (hUB_open : IsOpen UB) (hD_sub : D ⊆ UB)
    (hβ_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β UB)
    {e_prev : OpenPartialHomeomorph M Euc4}
    (he_prev : e_prev ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hD_src : ∀ y ∈ D, β y ∈ e_prev.source)
    (htr : ∀ x ∈ KA, ∀ y ∈ D, IsManifoldTransverseAt 4 α β x y)
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target) :
    ∃ η > 0, ∀ v : Euc4, ‖v‖ < η →
      ∀ x ∈ KA, ∀ y ∈ D,
        IsManifoldTransverseAt 4 (v6ChartBumpFlow e u₀ hρ v 1 ∘ α) β x y := by
  classical
  have hdim : 2 + 2 = 4 := by norm_num
  by_contra hno
  push Not at hno
  choose v hv_norm x hxK y hyD hnot using fun k : ℕ => hno (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, φ, hφ_mono, hφ_tend⟩ :=
    (hKA_cpt.prod hD_cpt).tendsto_subseq (x := fun k => (x k, y k)) (fun k => ⟨hxK k, hyD k⟩)
  have hx_tend : Tendsto (fun k => x (φ k)) atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hy_tend : Tendsto (fun k => y (φ k)) atTop (𝓝 b) := continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hv_tend : Tendsto (fun k => v (φ k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => (hv_norm (φ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have hα_lim : Tendsto (fun k => α (x (φ k))) atTop (𝓝 (α a)) :=
    (hα_sm.continuousOn.continuousAt (hUA_open.mem_nhds (hKA_sub ha))).tendsto.comp hx_tend
  have hβ_lim : Tendsto (fun k => β (y (φ k))) atTop (𝓝 (β b)) :=
    (hβ_sm.continuousOn.continuousAt (hUB_open.mem_nhds (hD_sub hb))).tendsto.comp hy_tend
  obtain ⟨C, hC_nn, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
  have h32_sub : Metric.closedBall u₀ (3 * ρ / 2) ⊆ Metric.ball u₀ (2 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have h2_sub : Metric.ball u₀ (2 * ρ) ⊆ e.target := Metric.ball_subset_closedBall.trans hball
  have hK_cpt : IsCompact (e.symm '' Metric.closedBall u₀ (3 * ρ / 2)) :=
    (isCompact_closedBall u₀ (3 * ρ / 2)).image_of_continuousOn
      (e.continuousOn_symm.mono (h32_sub.trans h2_sub))
  have hΨ_lim : Tendsto (fun k => v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 (α (x (φ k)))) atTop (𝓝 (α a)) := by
    by_cases haK : α a ∈ e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
    · rcases haK with ⟨u, hu, hua⟩
      have hu_tgt : u ∈ e.target := (h32_sub.trans h2_sub) hu
      have ha_src : α a ∈ e.source := hua ▸ e.map_target hu_tgt
      have ha_ball : e (α a) ∈ Metric.ball u₀ (2 * ρ) := by
        rw [← hua, e.right_inv hu_tgt]; exact h32_sub hu
      let U : Set M := e.source ∩ e ⁻¹' Metric.ball u₀ (2 * ρ)
      have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
      have hev : ∀ᶠ k in atTop, α (x (φ k)) ∈ U := hα_lim.eventually (hU_open.mem_nhds ⟨ha_src, ha_ball⟩)
      have he_lim : Tendsto (fun k => e (α (x (φ k)))) atTop (𝓝 (e (α a))) :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds ha_src)).tendsto.comp hα_lim
      have hflow_diff : Tendsto (fun k =>
          (bumpTranslationVF u₀ hρ (v (φ k))).flow 1 (e (α (x (φ k)))) - e (α (x (φ k))))
          atTop (𝓝 0) :=
        squeeze_zero_norm (fun k => by simpa using (hW_props (v (φ k))).1 1 (e (α (x (φ k)))))
          (by simpa using hv_tend.norm)
      have hflow_lim : Tendsto (fun k =>
          (bumpTranslationVF u₀ hρ (v (φ k))).flow 1 (e (α (x (φ k))))) atTop (𝓝 (e (α a))) := by
        simpa [sub_add_cancel] using hflow_diff.add he_lim
      have hsymm_lim : Tendsto (fun k =>
          e.symm ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1 (e (α (x (φ k)))))) atTop (𝓝 (α a)) := by
        have h1 := (e.continuousOn_symm.continuousAt
          (e.open_target.mem_nhds (e.map_source ha_src))).tendsto.comp hflow_lim
        rwa [e.left_inv ha_src] at h1
      refine hsymm_lim.congr' ?_
      filter_upwards [hev] with k hk
      have hp := (v6ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 _ hk.1 hk.2
      exact ((e.left_inv hp.1).symm.trans (congrArg e.symm hp.2)).symm
    · have hev : ∀ᶠ k in atTop, α (x (φ k)) ∉ e.symm '' Metric.closedBall u₀ (3 * ρ / 2) :=
        hα_lim.eventually (hK_cpt.isClosed.isOpen_compl.mem_nhds haK)
      refine hα_lim.congr' ?_
      filter_upwards [hev] with k hk
      exact ((v6ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.1 1 _ hk).symm
  have heq_k : ∀ k, v6ChartBumpFlow e u₀ hρ (v k) 1 (α (x k)) = β (y k) := fun k => by
    have hn := hnot k; unfold IsManifoldTransverseAt at hn; push Not at hn; exact hn.1
  have hab : α a = β b := tendsto_nhds_unique hΨ_lim (hβ_lim.congr fun k => (heq_k (φ k)).symm)
  have hαa_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α a := hα_sm.contMDiffAt (hUA_open.mem_nhds (hKA_sub ha))
  have hβb_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β b := hβ_sm.contMDiffAt (hUB_open.mem_nhds (hD_sub hb))
  by_cases haK : α a ∈ e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
  · rcases haK with ⟨u, hu, hua⟩
    have hu_tgt : u ∈ e.target := (h32_sub.trans h2_sub) hu
    have ha_src : α a ∈ e.source := hua ▸ e.map_target hu_tgt
    have ha_ball : e (α a) ∈ Metric.ball u₀ (2 * ρ) := by
      rw [← hua, e.right_inv hu_tgt]; exact h32_sub hu
    have hb_src : β b ∈ e.source := hab ▸ ha_src
    let U : Set M := e.source ∩ e ⁻¹' Metric.ball u₀ (2 * ρ)
    have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hUx_open : IsOpen (UA ∩ α ⁻¹' U) := hα_sm.continuousOn.isOpen_inter_preimage hUA_open hU_open
    have hUy_open : IsOpen (UB ∩ β ⁻¹' e.source) := hβ_sm.continuousOn.isOpen_inter_preimage hUB_open e.open_source
    have hev_x : ∀ᶠ k in atTop, x (φ k) ∈ UA ∩ α ⁻¹' U :=
      hx_tend.eventually (hUx_open.mem_nhds ⟨hKA_sub ha, ha_src, ha_ball⟩)
    have hev_y : ∀ᶠ k in atTop, y (φ k) ∈ UB ∩ β ⁻¹' e.source :=
      hy_tend.eventually (hUy_open.mem_nhds ⟨hD_sub hb, hb_src⟩)
    have heα_cd : ContDiffOn ℝ 1 (e ∘ α) (UA ∩ α ⁻¹' U) :=
      (contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he).comp (hα_sm.mono (t := UA ∩ α ⁻¹' U) Set.inter_subset_left) fun _ hz => hz.2.1)).of_le (by simp)
    have heβ_cd : ContDiffOn ℝ 1 (e ∘ β) (UB ∩ β ⁻¹' e.source) :=
      (contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he).comp (hβ_sm.mono Set.inter_subset_left) Set.inter_subset_right)).of_le (by simp)
    have hdf1_lim : Tendsto (fun k => fderiv ℝ (e ∘ α) (x (φ k))) atTop (𝓝 (fderiv ℝ (e ∘ α) a)) :=
      ((heα_cd.continuousOn_fderiv_of_isOpen hUx_open le_rfl).continuousAt
        (hUx_open.mem_nhds ⟨hKA_sub ha, ha_src, ha_ball⟩)).tendsto.comp hx_tend
    have hdf2_lim : Tendsto (fun k => fderiv ℝ (e ∘ β) (y (φ k))) atTop (𝓝 (fderiv ℝ (e ∘ β) b)) :=
      ((heβ_cd.continuousOn_fderiv_of_isOpen hUy_open le_rfl).continuousAt
        (hUy_open.mem_nhds ⟨hD_sub hb, hb_src⟩)).tendsto.comp hy_tend
    have hWfd_lim : Tendsto (fun k =>
        fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k)))) -
          ContinuousLinearMap.id ℝ Euc4) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k => Real.exp (C * ‖v (φ k)‖) - 1) (fun k => ?_) ?_
      · simpa [mul_one] using (hW_props (v (φ k))).2.1 1 ⟨zero_le_one, le_rfl⟩ (e (α (x (φ k))))
      · have hcont_exp : Continuous (fun z : Euc4 => Real.exp (C * ‖z‖) - 1) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub continuous_const
        simpa [Function.comp_def] using hcont_exp.continuousAt.tendsto.comp hv_tend
    have hWfd_id : Tendsto (fun k =>
        fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k))))) atTop
        (𝓝 (ContinuousLinearMap.id ℝ Euc4)) := by
      simpa [sub_add_cancel] using hWfd_lim.add (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ Euc4))
    have hfd_comp_ev : ∀ᶠ k in atTop,
        fderiv ℝ (e ∘ v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)) =
          (fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k))))).comp
            (fderiv ℝ (e ∘ α) (x (φ k))) := by
      filter_upwards [hev_x] with k hxk
      have hev_z : (e ∘ v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) =ᶠ[𝓝 (x (φ k))]
          ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) ∘ (e ∘ α) := by
        filter_upwards [hUx_open.mem_nhds hxk] with z hz
        exact ((v6ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 (α z) hz.2.1 hz.2.2).2
      have h1 : DifferentiableAt ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k)))) :=
        ((bumpTranslationVF u₀ hρ (v (φ k))).contDiff_flow 1).differentiable (by simp) _
      have h2 : DifferentiableAt ℝ (e ∘ α) (x (φ k)) :=
        (heα_cd.differentiableOn one_ne_zero).differentiableAt (hUx_open.mem_nhds hxk)
      exact (hev_z.fderiv_eq).trans (fderiv_comp (x (φ k)) h1 h2)
    have hdet_ev : ∀ᶠ k in atTop,
        LinearMap.det (transverseDiffMap hdim
          (e ∘ v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (e ∘ β) (x (φ k)) (y (φ k))).toLinearMap = 0 := by
      filter_upwards [hev_x, hev_y] with k hxk hyk
      have hΨ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)) :=
        (((v6ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.2.comp
          (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).comp (x (φ k))
          (hα_sm.contMDiffAt (hUA_open.mem_nhds hxk.1))
      have hβ_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β (y (φ k)) :=
        hβ_sm.contMDiffAt (hUB_open.mem_nhds hyk.1)
      have hΨ_src : v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 (α (x (φ k))) ∈ e.source :=
        ((v6ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 _ hxk.2.1 hxk.2.2).1
      have hnt_e : ¬ IsTransverseAt (e ∘ v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (e ∘ β) (x (φ k)) (y (φ k)) := by
        rw [← isManifoldTransverseAt_iff_chart hΨ_sm hβ_at he hΨ_src hyk.2]; exact hnot (φ k)
      unfold IsTransverseAt at hnt_e; push Not at hnt_e
      by_contra hdet; apply hnt_e.2
      rw [← range_add_comp_proj hdim, ← det_ne_zero_iff_range_eq_top]; exact hdet
    have hcomp_lim : Tendsto (fun k => fderiv ℝ (e ∘ v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)))
        atTop (𝓝 (fderiv ℝ (e ∘ α) a)) := by
      have hprod := (ContinuousLinearMap.compL ℝ (Euc 2) Euc4 Euc4).continuous₂.continuousAt.tendsto.comp
        (hWfd_id.prodMk_nhds hdf1_lim)
      have h1 : Tendsto (fun k =>
          (fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k))))).comp
            (fderiv ℝ (e ∘ α) (x (φ k)))) atTop (𝓝 (fderiv ℝ (e ∘ α) a)) := by
        have hprod' : Tendsto (fun k =>
            (fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k))))).comp
              (fderiv ℝ (e ∘ α) (x (φ k)))) atTop
            (𝓝 ((ContinuousLinearMap.id ℝ Euc4).comp (fderiv ℝ (e ∘ α) a))) := hprod
        simpa [ContinuousLinearMap.id_comp] using hprod'
      exact h1.congr' (hfd_comp_ev.mono fun _ hk => hk.symm)
    have htd_lim : Tendsto (fun k => transverseDiffMap hdim
          (e ∘ v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (e ∘ β) (x (φ k)) (y (φ k))) atTop
        (𝓝 (transverseDiffMap hdim (e ∘ α) (e ∘ β) a b)) := by
      unfold transverseDiffMap
      have hcompL : Continuous (fun A : Euc 2 →L[ℝ] Euc4 => A.comp (projLeft hdim)) :=
        ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projLeft hdim)).continuous
      have hcompR : Continuous (fun B : Euc 2 →L[ℝ] Euc4 => B.comp (projRight hdim)) :=
        ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projRight hdim)).continuous
      exact (hcompL.continuousAt.tendsto.comp hcomp_lim).add (hcompR.continuousAt.tendsto.comp hdf2_lim)
    have hdet_a : LinearMap.det (transverseDiffMap hdim (e ∘ α) (e ∘ β) a b).toLinearMap = 0 :=
      tendsto_nhds_unique (v6_continuous_clm_det_4.continuousAt.tendsto.comp htd_lim)
        (tendsto_const_nhds.congr' (hdet_ev.mono fun _ hk => hk.symm))
    have htr_e : IsTransverseAt (e ∘ α) (e ∘ β) a b :=
      (isManifoldTransverseAt_iff_chart hαa_sm hβb_sm he ha_src hb_src).mp (htr a ha b hb)
    have hdet_ne : LinearMap.det (transverseDiffMap hdim (e ∘ α) (e ∘ β) a b).toLinearMap ≠ 0 := by
      rw [det_ne_zero_iff_range_eq_top, transverseDiffMap, range_add_comp_proj]
      exact htr_e (congrArg e hab)
    exact hdet_ne hdet_a
  · have hb_src : β b ∈ e_prev.source := hD_src b hb
    have ha_src : α a ∈ e_prev.source := hab.symm ▸ hb_src
    let U_out : Set M := e_prev.source ∩ (e.symm '' Metric.closedBall u₀ (3 * ρ / 2))ᶜ
    have hUout_open : IsOpen U_out := e_prev.open_source.inter hK_cpt.isClosed.isOpen_compl
    have hUx_open : IsOpen (UA ∩ α ⁻¹' U_out) := hα_sm.continuousOn.isOpen_inter_preimage hUA_open hUout_open
    have hUy_open : IsOpen (UB ∩ β ⁻¹' e_prev.source) :=
      hβ_sm.continuousOn.isOpen_inter_preimage hUB_open e_prev.open_source
    have hev_x : ∀ᶠ k in atTop, x (φ k) ∈ UA ∩ α ⁻¹' U_out :=
      hx_tend.eventually (hUx_open.mem_nhds ⟨hKA_sub ha, ha_src, haK⟩)
    have hev_y : ∀ᶠ k in atTop, y (φ k) ∈ UB ∩ β ⁻¹' e_prev.source :=
      hy_tend.eventually (hUy_open.mem_nhds ⟨hD_sub hb, hb_src⟩)
    have heα_cd : ContDiffOn ℝ 1 (e_prev ∘ α) (UA ∩ α ⁻¹' U_out) :=
      (contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he_prev).comp (hα_sm.mono (t := UA ∩ α ⁻¹' U_out) Set.inter_subset_left)
          fun _ hz => hz.2.1)).of_le (by simp)
    have heβ_cd : ContDiffOn ℝ 1 (e_prev ∘ β) (UB ∩ β ⁻¹' e_prev.source) :=
      (contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas he_prev).comp (hβ_sm.mono Set.inter_subset_left)
          Set.inter_subset_right)).of_le (by simp)
    have hdf1_lim : Tendsto (fun k => fderiv ℝ (e_prev ∘ α) (x (φ k))) atTop (𝓝 (fderiv ℝ (e_prev ∘ α) a)) :=
      ((heα_cd.continuousOn_fderiv_of_isOpen hUx_open le_rfl).continuousAt
        (hUx_open.mem_nhds ⟨hKA_sub ha, ha_src, haK⟩)).tendsto.comp hx_tend
    have hdf2_lim : Tendsto (fun k => fderiv ℝ (e_prev ∘ β) (y (φ k))) atTop (𝓝 (fderiv ℝ (e_prev ∘ β) b)) :=
      ((heβ_cd.continuousOn_fderiv_of_isOpen hUy_open le_rfl).continuousAt
        (hUy_open.mem_nhds ⟨hD_sub hb, hb_src⟩)).tendsto.comp hy_tend
    have hdet_ev : ∀ᶠ k in atTop,
        LinearMap.det (transverseDiffMap hdim (e_prev ∘ α) (e_prev ∘ β) (x (φ k)) (y (φ k))).toLinearMap = 0 := by
      filter_upwards [hev_x, hev_y] with k hxk hyk
      have hev_eq : (v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) =ᶠ[𝓝 (x (φ k))] α := by
        filter_upwards [hUx_open.mem_nhds hxk] with z hz
        exact (v6ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.1 1 (α z) hz.2.2
      have hΨ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)) :=
        (hα_sm.contMDiffAt (hUA_open.mem_nhds hxk.1)).congr_of_eventuallyEq hev_eq
      have hβ_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β (y (φ k)) :=
        hβ_sm.contMDiffAt (hUB_open.mem_nhds hyk.1)
      have hΨ_val : v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 (α (x (φ k))) = α (x (φ k)) := hev_eq.self_of_nhds
      have hnt_ep : ¬ IsTransverseAt (e_prev ∘ v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (e_prev ∘ β)
          (x (φ k)) (y (φ k)) := by
        rw [← isManifoldTransverseAt_iff_chart hΨ_sm hβ_at he_prev
          (by simpa [Function.comp_apply, hΨ_val] using hxk.2.1) hyk.2]
        exact hnot (φ k)
      have hfd_eq : fderiv ℝ (e_prev ∘ v6ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)) =
          fderiv ℝ (e_prev ∘ α) (x (φ k)) :=
        Filter.EventuallyEq.fderiv_eq (hev_eq.mono fun _ hz => congrArg e_prev hz)
      unfold IsTransverseAt at hnt_ep; push Not at hnt_ep
      by_contra hdet; apply hnt_ep.2
      rw [hfd_eq, ← range_add_comp_proj hdim, ← det_ne_zero_iff_range_eq_top]; exact hdet
    have htd_lim : Tendsto (fun k => transverseDiffMap hdim
          (e_prev ∘ α) (e_prev ∘ β) (x (φ k)) (y (φ k))) atTop
        (𝓝 (transverseDiffMap hdim (e_prev ∘ α) (e_prev ∘ β) a b)) := by
      unfold transverseDiffMap
      have hcompL : Continuous (fun A : Euc 2 →L[ℝ] Euc4 => A.comp (projLeft hdim)) :=
        ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projLeft hdim)).continuous
      have hcompR : Continuous (fun B : Euc 2 →L[ℝ] Euc4 => B.comp (projRight hdim)) :=
        ((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip (projRight hdim)).continuous
      exact (hcompL.continuousAt.tendsto.comp hdf1_lim).add (hcompR.continuousAt.tendsto.comp hdf2_lim)
    have hdet_a : LinearMap.det (transverseDiffMap hdim (e_prev ∘ α) (e_prev ∘ β) a b).toLinearMap = 0 :=
      tendsto_nhds_unique (v6_continuous_clm_det_4.continuousAt.tendsto.comp htd_lim)
        (tendsto_const_nhds.congr' (hdet_ev.mono fun _ hk => hk.symm))
    have htr_e : IsTransverseAt (e_prev ∘ α) (e_prev ∘ β) a b :=
      (isManifoldTransverseAt_iff_chart hαa_sm hβb_sm he_prev ha_src hb_src).mp (htr a ha b hb)
    have hdet_ne : LinearMap.det (transverseDiffMap hdim (e_prev ∘ α) (e_prev ∘ β) a b).toLinearMap ≠ 0 := by
      rw [det_ne_zero_iff_range_eq_top, transverseDiffMap, range_add_comp_proj]
      exact htr_e (congrArg e_prev hab)
    exact hdet_ne hdet_a

/-- **Theorem 1 (`v6attack_ambient_move_fin_off_surfaces_4d`)**:
Moves ANY finite set `Y ⊆ Ω` (open) completely off finitely many smooth 2D surfaces
`Q_surf : Fin N_Q → Euc 2 → M` via a compactly supported `SmoothDiffeo4D M` (`K_supp ⊆ Ω`)
with uniform `C^0` displacement `< δ_c0`. -/
theorem v6attack_ambient_move_fin_off_surfaces_4d
    {Y : Set M} (hY_fin : Y.Finite)
    {Ω : Set M} (hΩ_open : IsOpen Ω) (hY_Ω : Y ⊆ Ω)
    {N_Q : ℕ} {Q_surf : Fin N_Q → Euc 2 → M}
    (hQ_sm : ∀ q, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Q_surf q))
    {δ_c0 : ℝ} (hδc0 : 0 < δ_c0) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      (∀ x : M, dist (Φ x) x < δ_c0) ∧
      (∀ y ∈ Y, ∀ q : Fin N_Q, Φ y ∉ Q_surf q '' Metric.closedBall (0 : Euc 2) 1) := by
  classical
  let δ_step : ℝ := δ_c0 / (2 * ((hY_fin.toFinset.card : ℝ) + 1))
  have hδstep0 : 0 < δ_step := by dsimp only [δ_step]; positivity
  have hind : ∀ (s : Finset M), (↑s : Set M) ⊆ Ω →
      ∃ (K_s : Set M) (Ψ : SmoothDiffeo4D M),
        IsCompact K_s ∧ K_s ⊆ Ω ∧
        (∀ x ∉ K_s, Ψ x = x) ∧
        (∀ x : M, dist (Ψ x) x ≤ (s.card : ℝ) * δ_step) ∧
        (∀ y ∈ (↑s : Set M), ∀ q : Fin N_Q, Ψ y ∉ Q_surf q '' Metric.closedBall (0 : Euc 2) 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, SmoothDiffeo4D.refl M, isCompact_empty, empty_subset _, fun _ _ => rfl,
        fun _ => by simp; rfl, fun _ hy => by simp at hy⟩
    | @insert y s hys ih =>
      intro hysΩ
      have hsΩ : (↑s : Set M) ⊆ Ω := fun z hz => hysΩ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz))
      have hyΩ : y ∈ Ω := hysΩ (Finset.mem_coe.mpr (Finset.mem_insert_self y s))
      obtain ⟨K_s, Ψ_s, hKs_cpt, hKs_Ω, hΨs_fix, hΨs_dist, hΨs_off⟩ := ih hsΩ
      let y' : M := Ψ_s y
      have hy'_Ω : y' ∈ Ω := Ψ_s.image_subset_of_supported hΨs_fix hKs_Ω ⟨y, hyΩ, rfl⟩
      have hy'_not_s : y' ∉ Ψ_s '' (↑s : Set M) := by
        rintro ⟨z, hzs, hEq⟩
        exact hys (Ψ_s.injective hEq ▸ Finset.mem_coe.mp hzs)
      let Ω' : Set M := Ω \ (Ψ_s '' (↑s : Set M))
      have hΩ'_open : IsOpen Ω' := hΩ_open.sdiff (s.finite_toSet.image Ψ_s).isClosed
      have hy'_Ω' : y' ∈ Ω' := ⟨hy'_Ω, hy'_not_s⟩
      let e := chartAt Euc4 y'
      have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
        IsManifold.chart_mem_maximalAtlas y'
      have hy'_src : y' ∈ e.source := mem_chart_source Euc4 y'
      let u₀ : Euc4 := e y'
      have hO_tgt : IsOpen (e.target ∩ e.symm ⁻¹' Ω') :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hΩ'_open
      have hu₀_O : u₀ ∈ e.target ∩ e.symm ⁻¹' Ω' :=
        ⟨e.map_source hy'_src, by simpa [u₀, e.left_inv hy'_src] using hy'_Ω'⟩
      obtain ⟨r₂, hr₂0, hr₂_sub⟩ := Metric.isOpen_iff.mp hO_tgt u₀ hu₀_O
      let ρ : ℝ := r₂ / 3
      have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
      have hcb_O : Metric.closedBall u₀ (2 * ρ) ⊆ e.target ∩ e.symm ⁻¹' Ω' :=
        (Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith)).trans hr₂_sub
      have hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target := hcb_O.trans Set.inter_subset_left
      obtain ⟨η_d, hηd0, hηd⟩ := v6_chartBumpFlow_exists_c0_margin he_max u₀ hρ0 hball hδstep0
      let r_pick : ℝ := min (ρ / 2) η_d
      have hrpick0 : 0 < r_pick := lt_min (half_pos hρ0) hηd0
      -- Show `⋃ q, (e ∘ Q_surf q) '' (Q_surf q ⁻¹' e.source)` has Lebesgue measure zero in `Euc4`:
      let Bad : Set Euc4 := ⋃ q : Fin N_Q, (e ∘ Q_surf q) '' (Q_surf q ⁻¹' e.source)
      have hBad_null : volume Bad = 0 := by
        refine measure_iUnion_null fun q => volume_image_eq_zero_of_lt (by norm_num : 2 < 4) ?_
        exact (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas he_max).comp (hQ_sm q).contMDiffOn (fun _ hz => hz))).differentiableOn
            (by simp)
      have hball_pos : (0 : ENNReal) < volume (Metric.ball u₀ r_pick) :=
        Metric.measure_ball_pos volume u₀ hrpick0
      have hne_ball : (Metric.ball u₀ r_pick \ Bad).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hball_pos.ne' (measure_mono_null hemp hBad_null)
      obtain ⟨z', hz'_ball, hz'_not_Bad⟩ := hne_ball
      let v : Euc4 := z' - u₀
      have hv_pick : ‖v‖ < r_pick := by simpa [v, dist_eq_norm] using Metric.mem_ball.mp hz'_ball
      have hv_lt : ‖v‖ < ρ / 2 := lt_of_lt_of_le hv_pick (min_le_left _ _)
      have hv_ηd : ‖v‖ < η_d := lt_of_lt_of_le hv_pick (min_le_right _ _)
      let φ_y : SmoothDiffeo4D M := v6ChartBumpDiffeo he_max u₀ hρ0 hball v
      let K_y : Set M := e.symm '' Metric.closedBall u₀ (3 * ρ / 2)
      have hKy_cpt : IsCompact K_y :=
        (isCompact_closedBall u₀ (3 * ρ / 2)).image_of_continuousOn
          (e.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith)).trans hball))
      have hKy_Ω' : K_y ⊆ Ω' := by
        rintro _ ⟨u, hu, rfl⟩
        exact (hcb_O (Metric.closedBall_subset_closedBall (by linarith) hu)).2
      have hKy_Ω : K_y ⊆ Ω := hKy_Ω'.trans Set.sdiff_subset
      have hφy_fix : ∀ x ∉ K_y, φ_y x = x := (v6ChartBumpFlow_props he_max u₀ hρ0 hball v).2.2.1 1
      have hφy_at_y' : φ_y y' = e.symm z' := by
        have hch := (v6ChartBumpFlow_props he_max u₀ hρ0 hball v).2.2.2.1 1 y' hy'_src
          (by simpa [u₀] using Metric.mem_ball_self (x := u₀) (mul_pos two_pos hρ0))
        obtain ⟨_, _, hW_p⟩ := bumpTranslationVF_properties u₀ hρ0
        have hfl := (hW_p v).2.2.2 hv_lt 1 ⟨zero_le_one, le_rfl⟩ u₀
          (Metric.mem_closedBall_self (x := u₀) (half_pos hρ0).le)
        have hEq_e : e (v6ChartBumpFlow e u₀ hρ0 v 1 y') = z' := by
          rw [hch.2]; simpa [u₀, v, one_smul] using hfl
        exact (e.left_inv hch.1).symm.trans (congrArg e.symm hEq_e)
      refine ⟨K_s ∪ K_y, Ψ_s.trans φ_y, hKs_cpt.union hKy_cpt, Set.union_subset hKs_Ω hKy_Ω,
        fun x hx => by
          change φ_y (Ψ_s x) = x
          rw [hΨs_fix x (fun h => hx (Or.inl h)), hφy_fix x (fun h => hx (Or.inr h))],
        fun x => by
          change dist (v6ChartBumpFlow e u₀ hρ0 v 1 (Ψ_s x)) x ≤ _
          have h1 := dist_triangle (v6ChartBumpFlow e u₀ hρ0 v 1 (Ψ_s x)) (Ψ_s x) x
          have h2 := (hηd v hv_ηd (Ψ_s x)).le
          have h3 := hΨs_dist x
          rw [Finset.card_insert_of_notMem hys]
          push_cast; linarith,
        fun z hz q hmem => ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzs
      · change φ_y y' ∈ _ at hmem
        rw [hφy_at_y'] at hmem
        rcases hmem with ⟨w, _, hEq⟩
        have hz'_tgt : z' ∈ e.target :=
          (hcb_O (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith [min_le_left (ρ / 2) η_d]) hz'_ball))).1
        have hQ_src : Q_surf q w ∈ e.source := hEq ▸ e.map_target hz'_tgt
        exact hz'_not_Bad (Set.mem_iUnion.mpr ⟨q, w, hQ_src, by
          change e (Q_surf q w) = z'; rw [hEq, e.right_inv hz'_tgt]⟩)
      · have hnotKy : Ψ_s z ∉ K_y := fun h => (hKy_Ω' h).2 ⟨z, Finset.mem_coe.mpr hzs, rfl⟩
        change φ_y (Ψ_s z) ∈ _ at hmem
        rw [hφy_fix (Ψ_s z) hnotKy] at hmem
        exact hΨs_off z (Finset.mem_coe.mpr hzs) q hmem
  obtain ⟨K_s, Ψ, hKs_cpt, hKs_Ω, hΨ_fix, hΨ_dist, hΨ_off⟩ :=
    hind hY_fin.toFinset (by simpa [Set.Finite.coe_toFinset] using hY_Ω)
  refine ⟨K_s, Ψ, hKs_cpt, hKs_Ω, hΨ_fix, fun x => ?_,
    fun y hy => hΨ_off y (by simpa [Set.Finite.coe_toFinset] using hy)⟩
  have h1 := hΨ_dist x
  have h2 : (hY_fin.toFinset.card : ℝ) * δ_step < δ_c0 := by
    dsimp only [δ_step]
    have hpos : (0 : ℝ) < 2 * ((hY_fin.toFinset.card : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith
  exact lt_of_le_of_lt h1 h2

set_option maxHeartbeats 1200000 in
/-- **Theorem 2 (`v6attack_ambient_transverse_preserve_and_localize_4d`)**:
Given a smooth 2D map `α` on compact `KA ⊆ UA`, finitely many already-transverse stationary smooth
2D surfaces `T_surf : Fin N_T → Euc 2 → M`, finitely many new target smooth 2D surfaces
`Q_surf : Fin N_Q → Euc 2 → M`, and an open set `Ω` containing
`α '' KA ∩ (⋃ q, Q_surf q '' Metric.closedBall (0 : Euc 2) 1)`, produces a compactly supported
`SmoothDiffeo4D M` `Φ` (`K_supp ⊆ Ω`) that preserves manifold transversality of `Φ ∘ α` to ALL
`T_surf t` on `KA × closedBall 0 1` AND achieves manifold transversality of `Φ ∘ α` to ALL
`Q_surf q` on `KA × closedBall 0 1`! -/
theorem v6attack_ambient_transverse_preserve_and_localize_4d
    {α : Euc 2 → M} {KA UA : Set (Euc 2)}
    (hKA_cpt : IsCompact KA) (hUA_open : IsOpen UA) (hKA_sub : KA ⊆ UA)
    (hα_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α UA)
    {N_T : ℕ} {T_surf : Fin N_T → Euc 2 → M}
    (hT_sm : ∀ t, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (T_surf t))
    (hT_tr : ∀ t, ∀ x ∈ KA, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      IsManifoldTransverseAt 4 α (T_surf t) x u)
    {N_Q : ℕ} {Q_surf : Fin N_Q → Euc 2 → M}
    (hQ_sm : ∀ q, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Q_surf q))
    {Ω : Set M} (hΩ_open : IsOpen Ω)
    (hHit_Ω : α '' KA ∩ (⋃ q : Fin N_Q, Q_surf q '' Metric.closedBall (0 : Euc 2) 1) ⊆ Ω)
    {δ_c0 : ℝ} (hδc0 : 0 < δ_c0) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      (∀ x : M, dist (Φ x) x < δ_c0) ∧
      (∀ t : Fin N_T, ∀ x ∈ KA, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 (Φ ∘ α) (T_surf t) x u) ∧
      (∀ q : Fin N_Q, ∀ x ∈ KA, ∀ w ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 (Φ ∘ α) (Q_surf q) x w) := by
  classical
  have hdim : 2 + 2 = 4 := by norm_num
  let Q_union : Set M := ⋃ q : Fin N_Q, Q_surf q '' Metric.closedBall (0 : Euc 2) 1
  have hQunion_cpt : IsCompact Q_union :=
    isCompact_iUnion fun q => (isCompact_closedBall (0 : Euc 2) 1).image (hQ_sm q).continuous
  have hαKA_cpt : IsCompact (α '' KA) := hKA_cpt.image_of_continuousOn (hα_sm.continuousOn.mono hKA_sub)
  let C_hit : Set M := α '' KA ∩ Q_union
  have hChit_cpt : IsCompact C_hit := hαKA_cpt.inter_right hQunion_cpt.isClosed
  -- Step 1: Cover each `T_surf t` on `closedBall 0 1` by finitely many single-chart compact pieces `D_T`:
  have hTcov : ∀ t : Fin N_T,
      ∃ (M_t : ℕ) (e_t : Fin M_t → OpenPartialHomeomorph M Euc4) (D_t : Fin M_t → Set (Euc 2)),
        (∀ l, e_t l ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M) ∧
        (∀ l, IsCompact (D_t l)) ∧
        (∀ l, D_t l ⊆ Metric.closedBall (0 : Euc 2) 1) ∧
        (Metric.closedBall (0 : Euc 2) 1 ⊆ ⋃ l, D_t l) ∧
        (∀ l, ∀ u ∈ D_t l, T_surf t u ∈ (e_t l).source) := fun t => by
    have hpt : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        ∃ (e : OpenPartialHomeomorph M Euc4) (r : ℝ), 0 < r ∧
          e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
          ∀ u' ∈ Metric.closedBall u r, T_surf t u' ∈ e.source := fun u _ => by
      let e := chartAt Euc4 (T_surf t u)
      have hopen : IsOpen (T_surf t ⁻¹' e.source) := e.open_source.preimage (hT_sm t).continuous
      obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hopen u (mem_chart_source Euc4 _)
      exact ⟨e, r / 2, half_pos hr0, IsManifold.chart_mem_maximalAtlas _, fun u' hu' =>
        hr_sub (Metric.closedBall_subset_ball (half_lt_self hr0) hu')⟩
    choose ef rf hrf0 hef hsub using fun u : Metric.closedBall (0 : Euc 2) 1 => hpt u.1 u.2
    obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : Euc 2) 1).elim_finite_subcover
      (fun u : Metric.closedBall (0 : Euc 2) 1 => Metric.ball u.1 (rf u)) (fun _ => Metric.isOpen_ball)
      (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hrf0 ⟨u, hu⟩)⟩)
    let eS := s.equivFin.symm
    refine ⟨s.card, fun l => ef (eS l).1, fun l => Metric.closedBall (0 : Euc 2) 1 ∩ Metric.closedBall (eS l).1.1 (rf (eS l).1),
      fun l => hef _, fun l => (isCompact_closedBall (0 : Euc 2) 1).inter_right Metric.isClosed_closedBall,
      fun _ => Set.inter_subset_left, fun u hu => ?_, fun l u hu => hsub _ u hu.2⟩
    rcases Set.mem_iUnion₂.mp (hs hu) with ⟨a, has, hua⟩
    exact Set.mem_iUnion.mpr ⟨eS.symm ⟨a, has⟩, ⟨hu, by simpa [eS] using Metric.ball_subset_closedBall hua⟩⟩
  choose M_t e_t D_t het_max hDt_cpt hDt_sub hDt_cov hDt_src using hTcov
  let TIdx := Σ t : Fin N_T, Fin (M_t t)
  let eTIdx : Fin (Fintype.card TIdx) ≃ TIdx := (Fintype.equivFin TIdx).symm
  -- Step 2: Cover compact `C_hit ⊆ Ω` by finitely many chart balls `(e_m, u_m, ρ_m)` (`m : Fin M_cov`):
  have hCcov : ∃ (M_cov : ℕ) (e_m : Fin M_cov → OpenPartialHomeomorph M Euc4)
      (u_m : Fin M_cov → Euc4) (ρ_m : Fin M_cov → ℝ),
      (∀ m, 0 < ρ_m m) ∧
      (∀ m, e_m m ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M) ∧
      (∀ m, Metric.closedBall (u_m m) (2 * ρ_m m) ⊆ (e_m m).target) ∧
      (∀ m, (e_m m).symm '' Metric.closedBall (u_m m) (2 * ρ_m m) ⊆ Ω) ∧
      (C_hit ⊆ ⋃ m : Fin M_cov, (e_m m).symm '' Metric.ball (u_m m) (ρ_m m / 4)) := by
    have hpt : ∀ z ∈ C_hit, ∃ (e : OpenPartialHomeomorph M Euc4) (u₀ : Euc4) (ρ : ℝ),
        0 < ρ ∧ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
        Metric.closedBall u₀ (2 * ρ) ⊆ e.target ∧
        e.symm '' Metric.closedBall u₀ (2 * ρ) ⊆ Ω ∧
        z ∈ e.symm '' Metric.ball u₀ (ρ / 4) := fun z hz => by
      let e := chartAt Euc4 z
      have hsrc : z ∈ e.source := mem_chart_source Euc4 z
      let u₀ : Euc4 := e z
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' Ω) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hΩ_open
      obtain ⟨r₂, hr₂0, hr₂⟩ := Metric.isOpen_iff.mp hO u₀
        ⟨e.map_source hsrc, by simpa [u₀, e.left_inv hsrc] using hHit_Ω hz⟩
      let ρ : ℝ := r₂ / 3
      have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
      have hcb : Metric.closedBall u₀ (2 * ρ) ⊆ e.target ∩ e.symm ⁻¹' Ω :=
        (Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith)).trans hr₂
      exact ⟨e, u₀, ρ, hρ0, IsManifold.chart_mem_maximalAtlas z, hcb.trans Set.inter_subset_left,
        fun _ ⟨u, hu, hEq⟩ => hEq ▸ (hcb hu).2,
        ⟨u₀, Metric.mem_ball_self (by positivity), e.left_inv hsrc⟩⟩
    choose ef uf ρf hρf0 hef hbf hΩf hzf using fun z : C_hit => hpt z.1 z.2
    have hopen_b : ∀ z : C_hit, IsOpen ((ef z).symm '' Metric.ball (uf z) (ρf z / 4)) := fun z => by
      have hsub : Metric.ball (uf z) (ρf z / 4) ⊆ (ef z).target :=
        (Metric.ball_subset_ball (by linarith [hρf0 z])).trans (Metric.ball_subset_closedBall.trans (hbf z))
      have heq : (ef z).symm '' Metric.ball (uf z) (ρf z / 4) =
          (ef z).source ∩ (ef z) ⁻¹' Metric.ball (uf z) (ρf z / 4) := by
        ext x; constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨(ef z).map_target (hsub hu), by rw [Set.mem_preimage, (ef z).right_inv (hsub hu)]; exact hu⟩
        · rintro ⟨hx, hxb⟩; exact ⟨ef z x, hxb, (ef z).left_inv hx⟩
      rw [heq]; exact (ef z).continuousOn.isOpen_inter_preimage (ef z).open_source Metric.isOpen_ball
    obtain ⟨s, hs⟩ := hChit_cpt.elim_finite_subcover
      (fun z : C_hit => (ef z).symm '' Metric.ball (uf z) (ρf z / 4)) hopen_b
      (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzf ⟨z, hz⟩⟩)
    let eS := s.equivFin.symm
    refine ⟨s.card, fun m => ef (eS m).1, fun m => uf (eS m).1, fun m => ρf (eS m).1,
      fun m => hρf0 _, fun m => hef _, fun m => hbf _, fun m => hΩf _, fun z hz => ?_⟩
    rcases Set.mem_iUnion₂.mp (hs hz) with ⟨a, has, haz⟩
    exact Set.mem_iUnion.mpr ⟨eS.symm ⟨a, has⟩, by simpa [eS] using haz⟩
  obtain ⟨M_cov, e_m, u_m, ρ_m, hρm0, hem_max, hball_m, hΩ_m, hChit_cov⟩ := hCcov
  -- Step 3: Open cover `U_cov` and positive separation `δ_out > 0` from `E_out := Q_union \ U_cov`:
  let U_cov : Set M := ⋃ m : Fin M_cov, (e_m m).symm '' Metric.ball (u_m m) (ρ_m m / 4)
  have hUcov_open : IsOpen U_cov := isOpen_iUnion fun m => by
    have hsub : Metric.ball (u_m m) (ρ_m m / 4) ⊆ (e_m m).target :=
      (Metric.ball_subset_ball (by linarith [hρm0 m])).trans (Metric.ball_subset_closedBall.trans (hball_m m))
    have heq : (e_m m).symm '' Metric.ball (u_m m) (ρ_m m / 4) =
        (e_m m).source ∩ (e_m m) ⁻¹' Metric.ball (u_m m) (ρ_m m / 4) := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨(e_m m).map_target (hsub hu), by rw [Set.mem_preimage, (e_m m).right_inv (hsub hu)]; exact hu⟩
      · rintro ⟨hx, hxb⟩; exact ⟨e_m m x, hxb, (e_m m).left_inv hx⟩
    rw [heq]; exact (e_m m).continuousOn.isOpen_inter_preimage (e_m m).open_source Metric.isOpen_ball
  let E_out : Set M := Q_union \ U_cov
  have hEout_cl : IsClosed E_out := hQunion_cpt.isClosed.sdiff hUcov_open
  have hα_disj_Eout : Disjoint (α '' KA) E_out := by
    rw [Set.disjoint_left]; rintro y hy ⟨hyQ, hyU⟩; exact hyU (hChit_cov ⟨hy, hyQ⟩)
  obtain ⟨δ_out, hδout0, hδout⟩ :=
    hαKA_cpt.exists_thickening_subset_open hEout_cl.isOpen_compl
      (Set.subset_compl_iff_disjoint_right.mpr hα_disj_Eout)
  -- Compact target slices `D_Q m q := {w ∈ closedBall 0 1 | Q_surf q w ∈ (e_m m).symm '' closedBall (u_m m) (ρ_m m / 4)}`:
  let D_Q : Fin M_cov → Fin N_Q → Set (Euc 2) := fun m q =>
    Metric.closedBall (0 : Euc 2) 1 ∩ Q_surf q ⁻¹' ((e_m m).symm '' Metric.closedBall (u_m m) (ρ_m m / 4))
  have hDQ_cpt : ∀ m q, IsCompact (D_Q m q) := fun m q => by
    have hK : IsCompact ((e_m m).symm '' Metric.closedBall (u_m m) (ρ_m m / 4)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((e_m m).continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith [hρm0 m])).trans (hball_m m)))
    exact (isCompact_closedBall (0 : Euc 2) 1).inter_right (hK.isClosed.preimage (hQ_sm q).continuous)
  have hDQ_map : ∀ m q, ∀ w ∈ D_Q m q,
      Q_surf q w ∈ (e_m m).source ∧ dist ((e_m m) (Q_surf q w)) (u_m m) ≤ ρ_m m / 4 := fun m q w hw => by
    rcases hw.2 with ⟨u, hu, hEq⟩
    have hut : u ∈ (e_m m).target := (Metric.closedBall_subset_closedBall (by linarith [hρm0 m])).trans (hball_m m) hu
    refine ⟨hEq ▸ (e_m m).map_target hut, ?_⟩
    rw [← hEq, (e_m m).right_inv hut]; exact Metric.mem_closedBall.mp hu
  -- Step 4: Finite induction over `step = 0, ..., M_cov`!
  let δ_step : ℝ := min δ_out δ_c0 / (2 * ((M_cov : ℝ) + 1))
  have hδstep0 : 0 < δ_step := by dsimp only [δ_step]; exact div_pos (lt_min hδout0 hδc0) (by positivity)
  have hind : ∀ step : ℕ, step ≤ M_cov →
      ∃ (K_s : Set M) (Φ_s : SmoothDiffeo4D M),
        IsCompact K_s ∧ K_s ⊆ Ω ∧
        (∀ x ∉ K_s, Φ_s x = x) ∧
        (∀ x : M, dist (Φ_s x) x ≤ (step : ℝ) * δ_step) ∧
        (∀ t : Fin N_T, ∀ x ∈ KA, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 (Φ_s ∘ α) (T_surf t) x u) ∧
        (∀ m : Fin M_cov, m.1 < step → ∀ q : Fin N_Q, ∀ x ∈ KA, ∀ w ∈ D_Q m q,
          IsManifoldTransverseAt 4 (Φ_s ∘ α) (Q_surf q) x w) := by
    intro step
    induction step with
    | zero =>
      intro _
      exact ⟨∅, SmoothDiffeo4D.refl M, isCompact_empty, empty_subset _, fun _ _ => rfl,
        fun _ => by simp; rfl, hT_tr, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ s ih =>
      intro hsM
      obtain ⟨K_s, Φ_s, hKs_cpt, hKs_Ω, hΦs_fix, hΦs_dist, hΦs_T, hΦs_Q⟩ := ih (Nat.le_of_succ_le hsM)
      let m : Fin M_cov := ⟨s, hsM⟩
      let α_s : Euc 2 → M := Φ_s ∘ α
      have hαs_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α_s UA :=
        Φ_s.contMDiff_fwd.comp_contMDiffOn hα_sm
      -- Margin 1: Preserve transversality to ALL `T_surf t` on `KA × closedBall 0 1`!
      have hmarg_T : ∃ η > 0, ∀ v : Euc4, ‖v‖ < η →
          ∀ t : Fin N_T, ∀ x ∈ KA, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
            IsManifoldTransverseAt 4 (v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 ∘ α_s) (T_surf t) x u := by
        have hone : ∀ idx : Fin (Fintype.card TIdx), ∃ η > 0, ∀ v : Euc4, ‖v‖ < η →
            ∀ x ∈ KA, ∀ u ∈ D_t (eTIdx idx).1 (eTIdx idx).2,
              IsManifoldTransverseAt 4 (v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 ∘ α_s)
                (T_surf (eTIdx idx).1) x u := fun idx =>
          v6_exists_chartBump_margin_preserve_transverse hKA_cpt hUA_open hKA_sub hαs_sm
            (hDt_cpt _ _) isOpen_univ (Set.subset_univ _) (hT_sm _).contMDiffOn
            (het_max _ _) (hDt_src _ _)
            (fun x hx u hu => hΦs_T _ x hx u (hDt_sub _ _ hu))
            (hem_max m) (u_m m) (hρm0 m) (hball_m m)
        choose ηf hηf0 hηf using hone
        let S := insert (1 : ℝ) (Finset.univ.image ηf)
        let η := S.min' (Finset.insert_nonempty _ _)
        have hη0 : 0 < η := by
          dsimp only [η, S]; rw [Finset.lt_min'_iff]; intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact zero_lt_one
          · rcases Finset.mem_image.mp hr' with ⟨idx, _, rfl⟩; exact hηf0 idx
        refine ⟨η, hη0, fun v hv t x hx u hu => ?_⟩
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hDt_cov t hu)
        let idx := eTIdx.symm ⟨t, l⟩
        have hle : η ≤ ηf idx := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        have h := hηf idx v (lt_of_lt_of_le hv hle) x hx u
        rw [show eTIdx idx = ⟨t, l⟩ from eTIdx.apply_symm_apply ⟨t, l⟩] at h
        exact h hl
      -- Margin 2: Preserve transversality to ALL previous `D_Q m' q` (`m'.1 < s`)!
      have hmarg_Q : ∃ η > 0, ∀ v : Euc4, ‖v‖ < η →
          ∀ m' : Fin M_cov, m'.1 < s → ∀ q : Fin N_Q, ∀ x ∈ KA, ∀ w ∈ D_Q m' q,
            IsManifoldTransverseAt 4 (v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 ∘ α_s) (Q_surf q) x w := by
        let PrevIdx := Fin s × Fin N_Q
        let ePrev : Fin (Fintype.card PrevIdx) ≃ PrevIdx := (Fintype.equivFin PrevIdx).symm
        have hone : ∀ idx : Fin (Fintype.card PrevIdx), ∃ η > 0, ∀ v : Euc4, ‖v‖ < η →
            ∀ x ∈ KA, ∀ w ∈ D_Q ⟨(ePrev idx).1.1, lt_trans (ePrev idx).1.2 hsM⟩ (ePrev idx).2,
              IsManifoldTransverseAt 4 (v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 ∘ α_s)
                (Q_surf (ePrev idx).2) x w := fun idx =>
          v6_exists_chartBump_margin_preserve_transverse hKA_cpt hUA_open hKA_sub hαs_sm
            (hDQ_cpt _ _) isOpen_univ (Set.subset_univ _) (hQ_sm _).contMDiffOn
            (hem_max _) (fun w hw => (hDQ_map _ _ w hw).1)
            (hΦs_Q ⟨(ePrev idx).1.1, lt_trans (ePrev idx).1.2 hsM⟩ (ePrev idx).1.2 (ePrev idx).2)
            (hem_max m) (u_m m) (hρm0 m) (hball_m m)
        choose ηf hηf0 hηf using hone
        let S := insert (1 : ℝ) (Finset.univ.image ηf)
        let η := S.min' (Finset.insert_nonempty _ _)
        have hη0 : 0 < η := by
          dsimp only [η, S]; rw [Finset.lt_min'_iff]; intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact zero_lt_one
          · rcases Finset.mem_image.mp hr' with ⟨idx, _, rfl⟩; exact hηf0 idx
        refine ⟨η, hη0, fun v hv m' hm' q x hx w hw => ?_⟩
        let idx := ePrev.symm (⟨m'.1, hm'⟩, q)
        have hle : η ≤ ηf idx := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        have h := hηf idx v (lt_of_lt_of_le hv hle) x hx w (by simpa [idx] using hw)
        simpa [idx] using h
      obtain ⟨η_T, hηT0, hηT⟩ := hmarg_T
      obtain ⟨η_Q, hηQ0, hηQ⟩ := hmarg_Q
      obtain ⟨η_d, hηd0, hηd⟩ := v6_chartBumpFlow_exists_c0_margin (hem_max m) (u_m m) (hρm0 m) (hball_m m) hδstep0
      let ε_m : ℝ := min (min η_T η_Q) (min η_d (ρ_m m / 8))
      have hεm0 : 0 < ε_m := lt_min (lt_min hηT0 hηQ0) (lt_min hηd0 (by linarith [hρm0 m]))
      -- Apply multi-target Sard transversality inside chart `e_m m` for ALL `q : Fin N_Q` simultaneously!
      let U₁ : Set (Euc 2) := UA ∩ α_s ⁻¹' ((e_m m).source ∩ (e_m m) ⁻¹' Metric.ball (u_m m) (ρ_m m / 2))
      have hU₁_open : IsOpen U₁ :=
        hαs_sm.continuousOn.isOpen_inter_preimage hUA_open
          ((e_m m).continuousOn.isOpen_inter_preimage (e_m m).open_source Metric.isOpen_ball)
      let U₂ : Fin N_Q → Set (Euc 2) := fun q =>
        Q_surf q ⁻¹' ((e_m m).source ∩ (e_m m) ⁻¹' Metric.ball (u_m m) (ρ_m m / 2))
      have hU₂_open : ∀ q, IsOpen (U₂ q) := fun q =>
        ((e_m m).continuousOn.isOpen_inter_preimage (e_m m).open_source Metric.isOpen_ball).preimage (hQ_sm q).continuous
      have hf₁_diff : DifferentiableOn ℝ (e_m m ∘ α_s) U₁ :=
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (hem_max m)).comp (hαs_sm.mono (t := U₁) Set.inter_subset_left)
            fun _ hz => hz.2.1)).differentiableOn (by simp)
      have hf₂_diff : ∀ q, DifferentiableOn ℝ (e_m m ∘ Q_surf q) (U₂ q) := fun q =>
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (hem_max m)).comp ((hQ_sm q).contMDiffOn (s := U₂ q))
            fun _ hz => hz.1)).differentiableOn (by simp)
      obtain ⟨v, hv_norm, hv_tr⟩ := exists_small_translation_transverse_fin hdim
        (fun _ : Fin 1 => hU₁_open) hU₂_open (fun _ : Fin 1 => hf₁_diff) hf₂_diff hεm0
      have hv_T : ‖v‖ < η_T := lt_of_lt_of_le hv_norm ((min_le_left _ _).trans (min_le_left _ _))
      have hv_Q : ‖v‖ < η_Q := lt_of_lt_of_le hv_norm ((min_le_left _ _).trans (min_le_right _ _))
      have hv_d : ‖v‖ < η_d := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans (min_le_left _ _))
      have hv_ρ8 : ‖v‖ < ρ_m m / 8 := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans (min_le_right _ _))
      have hv_ρ2 : ‖v‖ < ρ_m m / 2 := by linarith [hρm0 m]
      let φ_m : SmoothDiffeo4D M := v6ChartBumpDiffeo (hem_max m) (u_m m) (hρm0 m) (hball_m m) v
      let K_m : Set M := (e_m m).symm '' Metric.closedBall (u_m m) (3 * ρ_m m / 2)
      have hKm_cpt : IsCompact K_m :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((e_m m).continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith [hρm0 m])).trans (hball_m m)))
      have hKm_Ω : K_m ⊆ Ω :=
        (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hρm0 m]))).trans (hΩ_m m)
      have hΨ_p := v6ChartBumpFlow_props (hem_max m) (u_m m) (hρm0 m) (hball_m m) v
      refine ⟨K_s ∪ K_m, Φ_s.trans φ_m, hKs_cpt.union hKm_cpt, Set.union_subset hKs_Ω hKm_Ω,
        fun x hx => by
          change v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 (Φ_s x) = x
          rw [hΦs_fix x (fun h => hx (Or.inl h)), hΨ_p.2.2.1 1 x (fun h => hx (Or.inr h))],
        fun x => by
          change dist (v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 (Φ_s x)) x ≤ _
          have h1 := dist_triangle (v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 (Φ_s x)) (Φ_s x) x
          have h2 := (hηd v hv_d (Φ_s x)).le
          have h3 := hΦs_dist x
          push_cast; linarith,
        fun t x hx u hu => hηT v hv_T t x hx u hu,
        fun m' hm' q x hx w hw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | heq
      · exact hηQ v hv_Q m' hlt q x hx w hw
      · have hmeq : m' = m := Fin.ext heq; subst hmeq
        intro hEq
        have hw_map := hDQ_map m q w hw
        have hw_ball : (e_m m) (Q_surf q w) ∈ Metric.ball (u_m m) (ρ_m m / 2) := by
          rw [Metric.mem_ball]; linarith [hw_map.2, hρm0 m]
        have hw_U2 : w ∈ U₂ q := ⟨hw_map.1, hw_ball⟩
        have hαsx : α_s x ∈ (e_m m).source ∧ (e_m m) (α_s x) ∈ Metric.ball (u_m m) (ρ_m m / 2) := by
          have hinv : α_s x = v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v (-1) (Q_surf q w) := by
            have h1 := congrArg (v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v (-1)) hEq
            change v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v (-1)
              (v6ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 (α_s x)) = _ at h1
            rwa [hΨ_p.2.1, neg_add_cancel, hΨ_p.1] at h1
          have hw_b2 : (e_m m) (Q_surf q w) ∈ Metric.ball (u_m m) (2 * ρ_m m) := by
            rw [Metric.mem_ball]; linarith [hw_map.2, hρm0 m]
          have hback := hΨ_p.2.2.2.1 (-1) (Q_surf q w) hw_map.1 hw_b2
          rw [← hinv] at hback
          obtain ⟨_, _, hW_p⟩ := bumpTranslationVF_properties (u_m m) (hρm0 m)
          have hmove : ‖(bumpTranslationVF (u_m m) (hρm0 m) v).flow (-1) ((e_m m) (Q_surf q w)) -
              (e_m m) (Q_surf q w)‖ ≤ ‖v‖ := by simpa using (hW_p v).1 (-1) ((e_m m) (Q_surf q w))
          refine ⟨hback.1, ?_⟩
          rw [hback.2, Metric.mem_ball]
          calc dist _ (u_m m) ≤ dist _ ((e_m m) (Q_surf q w)) + dist ((e_m m) (Q_surf q w)) (u_m m) := dist_triangle _ _ _
            _ ≤ ‖v‖ + ρ_m m / 4 := add_le_add (by simpa [dist_eq_norm] using hmove) hw_map.2
            _ < ρ_m m / 2 := by linarith
        have hx_U1 : x ∈ U₁ := ⟨hKA_sub hx, hαsx.1, hαsx.2⟩
        have hev_tr : (e_m m ∘ ((Φ_s.trans φ_m) ∘ α)) =ᶠ[𝓝 x] fun z => (e_m m ∘ α_s) z + v := by
          filter_upwards [hU₁_open.mem_nhds hx_U1] with z hz
          have h1 := (hΨ_p.2.2.2.1 1 (α_s z) hz.2.1
            (Metric.ball_subset_ball (by linarith [hρm0 m]) hz.2.2)).2
          obtain ⟨_, _, hW_p⟩ := bumpTranslationVF_properties (u_m m) (hρm0 m)
          have h2 := (hW_p v).2.2.2 hv_ρ2 1 ⟨zero_le_one, le_rfl⟩ ((e_m m) (α_s z))
            (Metric.ball_subset_closedBall hz.2.2)
          simpa [α_s, φ_m, v6ChartBumpDiffeo, SmoothDiffeo4D.trans, Homeomorph.trans_apply, one_smul]
            using h1.trans h2
        have hΦn_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ ((Φ_s.trans φ_m) ∘ α) x :=
          (Φ_s.trans φ_m).contMDiff_fwd.contMDiffAt.comp x (hα_sm.contMDiffAt (hUA_open.mem_nhds (hKA_sub hx)))
        have hQ_at : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Q_surf q) w := (hQ_sm q).contMDiffAt
        have htr_chart : IsTransverseAt (e_m m ∘ ((Φ_s.trans φ_m) ∘ α)) (e_m m ∘ Q_surf q) x w := by
          intro hEq_e
          rw [hev_tr.fderiv_eq]
          have hEq_shift : (e_m m ∘ α_s) x + v = (e_m m ∘ Q_surf q) w := by
            have hEq_at := hev_tr.self_of_nhds
            dsimp only [Function.comp_apply] at hEq_at hEq_e ⊢
            exact hEq_at.symm.trans hEq_e
          exact hv_tr ⟨0, Nat.zero_lt_one⟩ q x hx_U1 w hw_U2 hEq_shift
        exact ((isManifoldTransverseAt_iff_chart hΦn_sm hQ_at (hem_max m) (hEq.symm ▸ hw_map.1) hw_map.1).mpr
          htr_chart) hEq
  obtain ⟨K_supp, Φ, hKs_cpt, hKs_Ω, hΦ_fix, hΦ_dist, hΦ_T, hΦ_Q⟩ := hind M_cov le_rfl
  have hlt_min : ∀ x : M, dist (Φ x) x < min δ_out δ_c0 := fun x => by
    have h1 := hΦ_dist x
    have h2 : (M_cov : ℝ) * δ_step < min δ_out δ_c0 := by
      dsimp only [δ_step]
      have hpos : (0 : ℝ) < 2 * ((M_cov : ℝ) + 1) := by positivity
      have hmin0 : 0 < min δ_out δ_c0 := lt_min hδout0 hδc0
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  refine ⟨K_supp, Φ, hKs_cpt, hKs_Ω, hΦ_fix,
    fun x => lt_of_lt_of_le (hlt_min x) (min_le_right _ _), hΦ_T, fun q x hx w hw hEq => ?_⟩
  -- Since `dist (Φ (α x)) (α x) < δ_out`, `Φ (α x) ∉ E_out`, so `Q_surf q w ∈ U_cov`!
  have hlt_δ : dist (Φ (α x)) (α x) < δ_out :=
    lt_of_lt_of_le (hlt_min (α x)) (min_le_left _ _)
  have hnot_Eout : Φ (α x) ∉ E_out :=
    hδout (Metric.mem_thickening_iff.mpr ⟨α x, ⟨x, hx, rfl⟩, hlt_δ⟩)
  have hmem_Ucov : Q_surf q w ∈ U_cov := by
    by_contra hnotU
    have hEq' : Φ (α x) = Q_surf q w := hEq
    exact hnot_Eout ⟨Set.mem_iUnion.mpr ⟨q, w, hw, hEq'.symm⟩, hEq'.symm ▸ hnotU⟩
  obtain ⟨m, u, hu, hEq_u⟩ := Set.mem_iUnion.mp hmem_Ucov
  have hw_DQ : w ∈ D_Q m q := ⟨hw, ⟨u, Metric.ball_subset_closedBall hu, hEq_u⟩⟩
  exact hΦ_Q m m.2 q x hx w hw_DQ hEq

end AmbientFinTransv

#print axioms v6attack_ambient_move_fin_off_surfaces_4d
#print axioms v6attack_ambient_transverse_preserve_and_localize_4d

end Poincare4DModern.Core
