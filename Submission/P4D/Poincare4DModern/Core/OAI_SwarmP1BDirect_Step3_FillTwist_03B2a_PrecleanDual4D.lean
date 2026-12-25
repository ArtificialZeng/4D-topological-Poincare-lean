import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03A_AmbientSardAndStage2Dual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_02A2_DualSphereNormalPair4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ReciprocalPointClearance4D
import Submission.P4D.Poincare4DModern.DiffTop.KupkaSmaleTransversality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03B2a:
# Localized Ambient Transversality & Stage-2 Dual Pre-Cleaning
(`OAI_SwarmP1BDirect_Step3_FillTwist_03B2a_PrecleanDual4D`)

Self-contained ambient diffeomorphism postcomposition helpers feeding paired sign-preserving
Stage-2 dual clearing (`03B2b`) and height-2 grope push-off (`03C`):
1. **`p1bStep3_ambient_transverse_localize_4d`**: given a smooth 2D map `α` on compact `KA ⊆ UA`,
   finitely many smooth 2D target sheets `Q_surf q` on compact `KQ q ⊆ UQ q`, and ANY open set
   `Ω` containing `α '' KA ∩ ⋃ q, Q_surf q '' KQ q` (both `α` and `Q_surf` may freely exit `Ω`!),
   produces a compactly supported `SmoothDiffeo4D M` `Φ` (`K_supp ⊆ Ω`, `dist (Φ x) x < δ_c0`)
   making `Φ ∘ α` manifold-transverse to EVERY `Q_surf q` on ALL of `KA × KQ q`.
2. **`p1bStep3_stage2Dual_preclean_cap_for_normalShift`**: given ANY
   `S : P1BStep3Stage2DualSphere T6 dec i₁` and ANY generic `C : SmoothCap4D b_C` avoiding
   `S.M0.disc.core 0` and compact `K_keep`, produces a compactly supported `SmoothDiffeo4D M` `Φ`
   inside `U_room \ (OG.obstacleWExt ∪ T6.baseCarrier ∪ K_keep ∪ range b_C.map)` and
   `C' = C.mapDiffeoRel Φ` satisfying ALL 6 pre-cleaning hypotheses of
   `p1bStep3_uniDrv_stage2Dual_normalShift_pair` (`UniDrv_02A2`), while preserving
   `P1BStep2GenericCap`, exact `discSelfInterSignSum`, exact `𝓝ˢ attachingCircle` collar germ,
   `K_keep`-avoidance, and fixing an open neighborhood of `T6.baseCarrier` (hence preserving all
   `r₂`-hits and their transverse signs identically!).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Topology Real

/-! ## Section 1 — Localized Ambient 2D-vs-2D Transversality (`p1bStep3_ambient_transverse_localize_4d`) -/

section LocalizedAmbientTransv

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

open Classical in
private def ft03b2ChartBumpFlow
    (e : OpenPartialHomeomorph M Euc4) (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ) (v : Euc4) :
    ℝ → M → M :=
  fun t x =>
    if x ∈ e.source then
      if e x ∈ Metric.closedBall u₀ (3 * ρ / 2) then
        e.symm ((bumpTranslationVF u₀ hρ v).flow t (e x))
      else x
    else x

private lemma ft03b2ChartBumpFlow_mem_closedBall (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ) (v : Euc4)
    (t : ℝ) {u : Euc4} (hu : u ∈ Metric.closedBall u₀ (3 * ρ / 2)) :
    (bumpTranslationVF u₀ hρ v).flow t u ∈ Metric.closedBall u₀ (3 * ρ / 2) := by
  by_contra hnot
  obtain ⟨_, _, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
  have hback := (hW_props v).2.2.1 (-t) ((bumpTranslationVF u₀ hρ v).flow t u) hnot
  rw [(bumpTranslationVF u₀ hρ v).flow_add, neg_add_cancel,
    (bumpTranslationVF u₀ hρ v).flow_zero] at hback
  exact hnot (hback ▸ hu)

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma ft03b2ChartBumpFlow_props
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target) (v : Euc4) :
    let Ψ := ft03b2ChartBumpFlow e u₀ hρ v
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
    dsimp only [Ψ, W, ft03b2ChartBumpFlow]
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
      · exact (h32_sub.trans h2_sub) (ft03b2ChartBumpFlow_mem_closedBall u₀ hρ v t hcb)
      · rw [hW_fix t (e x) hcb]; exact h2_sub hxb
    exact ⟨e.map_target htgt, e.right_inv htgt⟩
  refine ⟨?_, ?_, ?_, hΨ_mem_src, ?_⟩
  · intro x
    dsimp only [Ψ, ft03b2ChartBumpFlow]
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
          dsimp only [Ψ, W, ft03b2ChartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
        have hcb_t : W.flow t (e x) ∈ Metric.closedBall u₀ (3 * ρ / 2) :=
          ft03b2ChartBumpFlow_mem_closedBall u₀ hρ v t hcb
        have htgt_t : W.flow t (e x) ∈ e.target := (h32_sub.trans h2_sub) hcb_t
        have hsrc_t : e.symm (W.flow t (e x)) ∈ e.source := e.map_target htgt_t
        rw [h1]
        dsimp only [Ψ, W, ft03b2ChartBumpFlow] at hcb_t htgt_t hsrc_t ⊢
        simp only [hsrc_t, hx, hcb, ↓reduceIte, e.right_inv htgt_t, hcb_t,
          (bumpTranslationVF u₀ hρ v).flow_add]
      · have h1 : Ψ t x = x := by dsimp only [Ψ, ft03b2ChartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
        rw [h1]; dsimp only [Ψ, ft03b2ChartBumpFlow]; simp only [hx, hcb, ↓reduceIte]
    · have h1 : Ψ t x = x := by dsimp only [Ψ, ft03b2ChartBumpFlow]; simp only [hx, ↓reduceIte]
      rw [h1]; dsimp only [Ψ, ft03b2ChartBumpFlow]; simp only [hx, ↓reduceIte]
  · intro t x hxK
    dsimp only [Ψ, ft03b2ChartBumpFlow]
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
        exact (h32_sub.trans h2_sub) (ft03b2ChartBumpFlow_mem_closedBall u₀ hρ v t₀ hu)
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
        dsimp only [Function.uncurry, Ψ, ft03b2ChartBumpFlow]
        split_ifs with hx hcb
        · exfalso; exact hp.2 ⟨e p.2, hcb, e.left_inv hx⟩
        · rfl
        · rfl
      exact contMDiffAt_snd.congr_of_eventuallyEq hev

private def ft03b2ChartBumpDiffeo
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target) (v : Euc4) : SmoothDiffeo4D M :=
  let hP := ft03b2ChartBumpFlow_props he u₀ hρ hball v
  have hsm : ∀ t, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ft03b2ChartBumpFlow e u₀ hρ v t) := fun t =>
    hP.2.2.2.2.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  { toHomeomorph :=
      { toFun := ft03b2ChartBumpFlow e u₀ hρ v 1
        invFun := ft03b2ChartBumpFlow e u₀ hρ v (-1)
        left_inv := fun x => by rw [hP.2.1, neg_add_cancel, hP.1]
        right_inv := fun x => by rw [hP.2.1, add_neg_cancel, hP.1]
        continuous_toFun := (hsm 1).continuous
        continuous_invFun := (hsm (-1)).continuous }
    contMDiff_fwd := hsm 1
    contMDiff_bwd := hsm (-1) }

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma ft03b2_chartBumpFlow_exists_c0_margin
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (u₀ : Euc4) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall u₀ (2 * ρ) ⊆ e.target)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ η > 0, ∀ v : Euc4, ‖v‖ < η → ∀ x : M, dist (ft03b2ChartBumpFlow e u₀ hρ v 1 x) x < δ := by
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
    have hch := (ft03b2ChartBumpFlow_props he u₀ hρ hball v).2.2.2.1 1 (e.symm u) hx_src hu_b2
    have hmem_fl : (bumpTranslationVF u₀ hρ v).flow 1 u ∈ Metric.closedBall u₀ (3 * ρ / 2) :=
      ft03b2ChartBumpFlow_mem_closedBall u₀ hρ v 1 hu
    have hEq_fl : ft03b2ChartBumpFlow e u₀ hρ v 1 (e.symm u) =
        e.symm ((bumpTranslationVF u₀ hρ v).flow 1 u) := by
      rw [← e.left_inv hch.1, hch.2, e.right_inv hu_tgt]
    rw [hEq_fl]
    refine hη _ hmem_fl _ hu ?_
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (by simpa using (hW_props v).1 1 u) hv
  · rw [(ft03b2ChartBumpFlow_props he u₀ hρ hball v).2.2.1 1 x hxK, dist_self]; exact hδ0

private lemma ft03b2_continuous_clm_det_4 :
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

private lemma ft03b2_exists_chartBump_margin_preserve_transverse
    {α : Euc2 → M} {KA UA : Set Euc2}
    (hKA_cpt : IsCompact KA) (hUA_open : IsOpen UA) (hKA_sub : KA ⊆ UA)
    (hα_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α UA)
    {β : Euc2 → M} {D UB : Set Euc2}
    (hD_cpt : IsCompact D) (hUB_open : IsOpen UB) (hD_sub : D ⊆ UB)
    (hβ_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β UB)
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
        IsManifoldTransverseAt 4 (ft03b2ChartBumpFlow e u₀ hρ v 1 ∘ α) β x y := by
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
  obtain ⟨C, _, hW_props⟩ := bumpTranslationVF_properties u₀ hρ
  have h32_sub : Metric.closedBall u₀ (3 * ρ / 2) ⊆ Metric.ball u₀ (2 * ρ) :=
    Metric.closedBall_subset_ball (by linarith)
  have h2_sub : Metric.ball u₀ (2 * ρ) ⊆ e.target := Metric.ball_subset_closedBall.trans hball
  have hK_cpt : IsCompact (e.symm '' Metric.closedBall u₀ (3 * ρ / 2)) :=
    (isCompact_closedBall u₀ (3 * ρ / 2)).image_of_continuousOn
      (e.continuousOn_symm.mono (h32_sub.trans h2_sub))
  have hΨ_lim : Tendsto (fun k => ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 (α (x (φ k)))) atTop (𝓝 (α a)) := by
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
      have hp := (ft03b2ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 _ hk.1 hk.2
      exact ((e.left_inv hp.1).symm.trans (congrArg e.symm hp.2)).symm
    · have hev : ∀ᶠ k in atTop, α (x (φ k)) ∉ e.symm '' Metric.closedBall u₀ (3 * ρ / 2) :=
        hα_lim.eventually (hK_cpt.isClosed.isOpen_compl.mem_nhds haK)
      refine hα_lim.congr' ?_
      filter_upwards [hev] with k hk
      exact ((ft03b2ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.1 1 _ hk).symm
  have heq_k : ∀ k, ft03b2ChartBumpFlow e u₀ hρ (v k) 1 (α (x k)) = β (y k) := fun k => by
    have hn := hnot k; unfold IsManifoldTransverseAt at hn; push Not at hn; exact hn.1
  have hab : α a = β b := tendsto_nhds_unique hΨ_lim (hβ_lim.congr fun k => (heq_k (φ k)).symm)
  have hαa_sm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α a := hα_sm.contMDiffAt (hUA_open.mem_nhds (hKA_sub ha))
  have hβb_sm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β b := hβ_sm.contMDiffAt (hUB_open.mem_nhds (hD_sub hb))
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
        fderiv ℝ (e ∘ ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)) =
          (fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k))))).comp
            (fderiv ℝ (e ∘ α) (x (φ k))) := by
      filter_upwards [hev_x] with k hxk
      have hev_z : (e ∘ ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) =ᶠ[𝓝 (x (φ k))]
          ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) ∘ (e ∘ α) := by
        filter_upwards [hUx_open.mem_nhds hxk] with z hz
        exact ((ft03b2ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 (α z) hz.2.1 hz.2.2).2
      have h1 : DifferentiableAt ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k)))) :=
        ((bumpTranslationVF u₀ hρ (v (φ k))).contDiff_flow 1).differentiable (by simp) _
      have h2 : DifferentiableAt ℝ (e ∘ α) (x (φ k)) :=
        (heα_cd.differentiableOn one_ne_zero).differentiableAt (hUx_open.mem_nhds hxk)
      exact (hev_z.fderiv_eq).trans (fderiv_comp (x (φ k)) h1 h2)
    have hdet_ev : ∀ᶠ k in atTop,
        LinearMap.det (transverseDiffMap hdim
          (e ∘ ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (e ∘ β) (x (φ k)) (y (φ k))).toLinearMap = 0 := by
      filter_upwards [hev_x, hev_y] with k hxk hyk
      have hΨ_sm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)) :=
        (((ft03b2ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.2.comp
          (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).comp (x (φ k))
          (hα_sm.contMDiffAt (hUA_open.mem_nhds hxk.1))
      have hβ_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β (y (φ k)) :=
        hβ_sm.contMDiffAt (hUB_open.mem_nhds hyk.1)
      have hΨ_src : ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 (α (x (φ k))) ∈ e.source :=
        ((ft03b2ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.2.1 1 _ hxk.2.1 hxk.2.2).1
      have hnt_e : ¬ IsTransverseAt (e ∘ ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (e ∘ β) (x (φ k)) (y (φ k)) := by
        rw [← isManifoldTransverseAt_iff_chart hΨ_sm hβ_at he hΨ_src hyk.2]; exact hnot (φ k)
      unfold IsTransverseAt at hnt_e; push Not at hnt_e
      by_contra hdet; apply hnt_e.2
      rw [← range_add_comp_proj hdim, ← det_ne_zero_iff_range_eq_top]; exact hdet
    have hcomp_lim : Tendsto (fun k => fderiv ℝ (e ∘ ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)))
        atTop (𝓝 (fderiv ℝ (e ∘ α) a)) := by
      have hprod : Tendsto (fun k =>
          (fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k))))).comp
            (fderiv ℝ (e ∘ α) (x (φ k))))
          atTop (𝓝 ((ContinuousLinearMap.id ℝ Euc4).comp (fderiv ℝ (e ∘ α) a))) :=
        (ContinuousLinearMap.compL ℝ Euc2 Euc4 Euc4).continuous₂.continuousAt.tendsto.comp
          (hWfd_id.prodMk_nhds hdf1_lim)
      have h1 : Tendsto (fun k =>
          (fderiv ℝ ((bumpTranslationVF u₀ hρ (v (φ k))).flow 1) (e (α (x (φ k))))).comp
            (fderiv ℝ (e ∘ α) (x (φ k)))) atTop (𝓝 (fderiv ℝ (e ∘ α) a)) := by
        simpa [ContinuousLinearMap.id_comp] using hprod
      exact h1.congr' (hfd_comp_ev.mono fun _ hk => hk.symm)
    have htd_lim : Tendsto (fun k => transverseDiffMap hdim
          (e ∘ ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (e ∘ β) (x (φ k)) (y (φ k))) atTop
        (𝓝 (transverseDiffMap hdim (e ∘ α) (e ∘ β) a b)) := by
      unfold transverseDiffMap
      have hcompL : Continuous (fun A : Euc2 →L[ℝ] Euc4 => A.comp (projLeft hdim)) :=
        ((ContinuousLinearMap.compL ℝ Euc4 Euc2 Euc4).flip (projLeft hdim)).continuous
      have hcompR : Continuous (fun B : Euc2 →L[ℝ] Euc4 => B.comp (projRight hdim)) :=
        ((ContinuousLinearMap.compL ℝ Euc4 Euc2 Euc4).flip (projRight hdim)).continuous
      exact (hcompL.continuousAt.tendsto.comp hcomp_lim).add (hcompR.continuousAt.tendsto.comp hdf2_lim)
    have hdet_a : LinearMap.det (transverseDiffMap hdim (e ∘ α) (e ∘ β) a b).toLinearMap = 0 :=
      tendsto_nhds_unique (ft03b2_continuous_clm_det_4.continuousAt.tendsto.comp htd_lim)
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
      have hev_eq : (ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) =ᶠ[𝓝 (x (φ k))] α := by
        filter_upwards [hUx_open.mem_nhds hxk] with z hz
        exact (ft03b2ChartBumpFlow_props he u₀ hρ hball (v (φ k))).2.2.1 1 (α z) hz.2.2
      have hΨ_sm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)) :=
        (hα_sm.contMDiffAt (hUA_open.mem_nhds hxk.1)).congr_of_eventuallyEq hev_eq
      have hβ_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β (y (φ k)) :=
        hβ_sm.contMDiffAt (hUB_open.mem_nhds hyk.1)
      have hΨ_val : ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 (α (x (φ k))) = α (x (φ k)) := hev_eq.self_of_nhds
      have hnt_ep : ¬ IsTransverseAt (e_prev ∘ ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (e_prev ∘ β)
          (x (φ k)) (y (φ k)) := by
        rw [← isManifoldTransverseAt_iff_chart hΨ_sm hβ_at he_prev
          (by simpa [Function.comp_apply, hΨ_val] using hxk.2.1) hyk.2]
        exact hnot (φ k)
      have hfd_eq : fderiv ℝ (e_prev ∘ ft03b2ChartBumpFlow e u₀ hρ (v (φ k)) 1 ∘ α) (x (φ k)) =
          fderiv ℝ (e_prev ∘ α) (x (φ k)) :=
        Filter.EventuallyEq.fderiv_eq (hev_eq.mono fun _ hz => congrArg e_prev hz)
      unfold IsTransverseAt at hnt_ep; push Not at hnt_ep
      by_contra hdet; apply hnt_ep.2
      rw [hfd_eq, ← range_add_comp_proj hdim, ← det_ne_zero_iff_range_eq_top]; exact hdet
    have htd_lim : Tendsto (fun k => transverseDiffMap hdim
          (e_prev ∘ α) (e_prev ∘ β) (x (φ k)) (y (φ k))) atTop
        (𝓝 (transverseDiffMap hdim (e_prev ∘ α) (e_prev ∘ β) a b)) := by
      unfold transverseDiffMap
      have hcompL : Continuous (fun A : Euc2 →L[ℝ] Euc4 => A.comp (projLeft hdim)) :=
        ((ContinuousLinearMap.compL ℝ Euc4 Euc2 Euc4).flip (projLeft hdim)).continuous
      have hcompR : Continuous (fun B : Euc2 →L[ℝ] Euc4 => B.comp (projRight hdim)) :=
        ((ContinuousLinearMap.compL ℝ Euc4 Euc2 Euc4).flip (projRight hdim)).continuous
      exact (hcompL.continuousAt.tendsto.comp hdf1_lim).add (hcompR.continuousAt.tendsto.comp hdf2_lim)
    have hdet_a : LinearMap.det (transverseDiffMap hdim (e_prev ∘ α) (e_prev ∘ β) a b).toLinearMap = 0 :=
      tendsto_nhds_unique (ft03b2_continuous_clm_det_4.continuousAt.tendsto.comp htd_lim)
        (tendsto_const_nhds.congr' (hdet_ev.mono fun _ hk => hk.symm))
    have htr_e : IsTransverseAt (e_prev ∘ α) (e_prev ∘ β) a b :=
      (isManifoldTransverseAt_iff_chart hαa_sm hβb_sm he_prev ha_src hb_src).mp (htr a ha b hb)
    have hdet_ne : LinearMap.det (transverseDiffMap hdim (e_prev ∘ α) (e_prev ∘ β) a b).toLinearMap ≠ 0 := by
      rw [det_ne_zero_iff_range_eq_top, transverseDiffMap, range_add_comp_proj]
      exact htr_e (congrArg e_prev hab)
    exact hdet_ne hdet_a

set_option maxHeartbeats 1200000 in
/-- **Localized Ambient 2D-vs-2D Transversality (`p1bStep3_ambient_transverse_localize_4d`)**:
Both `α` and `Q_surf q` may freely exit `Ω`; only their intersection set
`α '' KA ∩ ⋃ q, Q_surf q '' KQ q` is required to lie inside open `Ω`!
Returns a compactly supported `SmoothDiffeo4D M` `Φ` (`K_supp ⊆ Ω`, `dist (Φ x) x < δ_c0`)
such that `Φ ∘ α` is manifold-transverse to every `Q_surf q` on all of `KA × KQ q`. -/
theorem p1bStep3_ambient_transverse_localize_4d
    {α : Euc2 → M} {KA UA : Set Euc2}
    (hKA_cpt : IsCompact KA) (hUA_open : IsOpen UA) (hKA_sub : KA ⊆ UA)
    (hα_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α UA)
    {N_Q : ℕ} {Q_surf : Fin N_Q → Euc2 → M} {KQ UQ : Fin N_Q → Set Euc2}
    (hKQ_cpt : ∀ q, IsCompact (KQ q)) (hUQ_open : ∀ q, IsOpen (UQ q)) (hKQ_sub : ∀ q, KQ q ⊆ UQ q)
    (hQ_sm : ∀ q, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (Q_surf q) (UQ q))
    {Ω : Set M} (hΩ_open : IsOpen Ω)
    (hHit_Ω : α '' KA ∩ (⋃ q : Fin N_Q, Q_surf q '' KQ q) ⊆ Ω)
    {δ_c0 : ℝ} (hδc0 : 0 < δ_c0) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M),
      IsCompact K_supp ∧ K_supp ⊆ Ω ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      (∀ x : M, dist (Φ x) x < δ_c0) ∧
      (∀ q : Fin N_Q, ∀ x ∈ KA, ∀ w ∈ KQ q,
        IsManifoldTransverseAt 4 (Φ ∘ α) (Q_surf q) x w) := by
  classical
  have hdim : 2 + 2 = 4 := by norm_num
  let Q_union : Set M := ⋃ q : Fin N_Q, Q_surf q '' KQ q
  have hQunion_cpt : IsCompact Q_union :=
    isCompact_iUnion fun q => (hKQ_cpt q).image_of_continuousOn ((hQ_sm q).continuousOn.mono (hKQ_sub q))
  have hαKA_cpt : IsCompact (α '' KA) := hKA_cpt.image_of_continuousOn (hα_sm.continuousOn.mono hKA_sub)
  let C_hit : Set M := α '' KA ∩ Q_union
  have hChit_cpt : IsCompact C_hit := hαKA_cpt.inter_right hQunion_cpt.isClosed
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
  let D_Q : Fin M_cov → Fin N_Q → Set Euc2 := fun m q =>
    KQ q ∩ Q_surf q ⁻¹' ((e_m m).symm '' Metric.closedBall (u_m m) (ρ_m m / 4))
  have hDQ_cpt : ∀ m q, IsCompact (D_Q m q) := fun m q => by
    have hK : IsCompact ((e_m m).symm '' Metric.closedBall (u_m m) (ρ_m m / 4)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((e_m m).continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith [hρm0 m])).trans (hball_m m)))
    have hcl_in : IsClosed {w : KQ q | Q_surf q w.1 ∈ (e_m m).symm '' Metric.closedBall (u_m m) (ρ_m m / 4)} :=
      hK.isClosed.preimage (((hQ_sm q).continuousOn.mono (hKQ_sub q)).domRestrict)
    have hsub : D_Q m q = Subtype.val '' {w : KQ q | Q_surf q w.1 ∈ (e_m m).symm '' Metric.closedBall (u_m m) (ρ_m m / 4)} := by
      ext w; constructor
      · rintro ⟨hwK, hw⟩; exact ⟨⟨w, hwK⟩, hw, rfl⟩
      · rintro ⟨⟨w, hwK⟩, hw, rfl⟩; exact ⟨hwK, hw⟩
    rw [hsub]
    have : CompactSpace (KQ q) := isCompact_iff_compactSpace.mp (hKQ_cpt q)
    exact hcl_in.isCompact.image continuous_subtype_val
  have hDQ_map : ∀ m q, ∀ w ∈ D_Q m q,
      Q_surf q w ∈ (e_m m).source ∧ dist ((e_m m) (Q_surf q w)) (u_m m) ≤ ρ_m m / 4 := fun m q w hw => by
    rcases hw.2 with ⟨u, hu, hEq⟩
    have hut : u ∈ (e_m m).target := (Metric.closedBall_subset_closedBall (by linarith [hρm0 m])).trans (hball_m m) hu
    refine ⟨hEq ▸ (e_m m).map_target hut, ?_⟩
    rw [← hEq, (e_m m).right_inv hut]; exact Metric.mem_closedBall.mp hu
  let δ_step : ℝ := min δ_out δ_c0 / (2 * ((M_cov : ℝ) + 1))
  have hδstep0 : 0 < δ_step := by dsimp only [δ_step]; exact div_pos (lt_min hδout0 hδc0) (by positivity)
  have hind : ∀ step : ℕ, step ≤ M_cov →
      ∃ (K_s : Set M) (Φ_s : SmoothDiffeo4D M),
        IsCompact K_s ∧ K_s ⊆ Ω ∧
        (∀ x ∉ K_s, Φ_s x = x) ∧
        (∀ x : M, dist (Φ_s x) x ≤ (step : ℝ) * δ_step) ∧
        (∀ m : Fin M_cov, m.1 < step → ∀ q : Fin N_Q, ∀ x ∈ KA, ∀ w ∈ D_Q m q,
          IsManifoldTransverseAt 4 (Φ_s ∘ α) (Q_surf q) x w) := by
    intro step
    induction step with
    | zero =>
      intro _
      exact ⟨∅, SmoothDiffeo4D.refl M, isCompact_empty, empty_subset _, fun _ _ => rfl,
        fun _ => by simp; rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ s ih =>
      intro hsM
      obtain ⟨K_s, Φ_s, hKs_cpt, hKs_Ω, hΦs_fix, hΦs_dist, hΦs_Q⟩ := ih (Nat.le_of_succ_le hsM)
      let m : Fin M_cov := ⟨s, hsM⟩
      let α_s : Euc2 → M := Φ_s ∘ α
      have hαs_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α_s UA :=
        Φ_s.contMDiff_fwd.comp_contMDiffOn hα_sm
      have hmarg_Q : ∃ η > 0, ∀ v : Euc4, ‖v‖ < η →
          ∀ m' : Fin M_cov, m'.1 < s → ∀ q : Fin N_Q, ∀ x ∈ KA, ∀ w ∈ D_Q m' q,
            IsManifoldTransverseAt 4 (ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 ∘ α_s) (Q_surf q) x w := by
        let PrevIdx := Fin s × Fin N_Q
        let ePrev : Fin (Fintype.card PrevIdx) ≃ PrevIdx := (Fintype.equivFin PrevIdx).symm
        have hone : ∀ idx : Fin (Fintype.card PrevIdx), ∃ η > 0, ∀ v : Euc4, ‖v‖ < η →
            ∀ x ∈ KA, ∀ w ∈ D_Q ⟨(ePrev idx).1.1, lt_trans (ePrev idx).1.2 hsM⟩ (ePrev idx).2,
              IsManifoldTransverseAt 4 (ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 ∘ α_s)
                (Q_surf (ePrev idx).2) x w := fun idx =>
          ft03b2_exists_chartBump_margin_preserve_transverse hKA_cpt hUA_open hKA_sub hαs_sm
            (hDQ_cpt _ _) (hUQ_open _) (inter_subset_left.trans (hKQ_sub _)) (hQ_sm _)
            (hem_max _) (fun w hw => (hDQ_map _ _ w hw).1)
            (hΦs_Q ⟨(ePrev idx).1.1, lt_trans (ePrev idx).1.2 hsM⟩ (ePrev idx).1.2 (ePrev idx).2)
            (hem_max m) (u_m m) (hρm0 m) (hball_m m)
        choose ηf hηf0 hηf using hone
        let Sset := insert (1 : ℝ) (Finset.univ.image ηf)
        let η := Sset.min' (Finset.insert_nonempty _ _)
        have hη0 : 0 < η := by
          dsimp only [η, Sset]; rw [Finset.lt_min'_iff]; intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact zero_lt_one
          · rcases Finset.mem_image.mp hr' with ⟨idx, _, rfl⟩; exact hηf0 idx
        refine ⟨η, hη0, fun v hv m' hm' q x hx w hw => ?_⟩
        let idx := ePrev.symm (⟨m'.1, hm'⟩, q)
        have hle : η ≤ ηf idx := Finset.min'_le Sset _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        have h := hηf idx v (lt_of_lt_of_le hv hle) x hx w (by simpa [idx] using hw)
        simpa [idx] using h
      obtain ⟨η_Q, hηQ0, hηQ⟩ := hmarg_Q
      obtain ⟨η_d, hηd0, hηd⟩ := ft03b2_chartBumpFlow_exists_c0_margin (hem_max m) (u_m m) (hρm0 m) (hball_m m) hδstep0
      let ε_m : ℝ := min η_Q (min η_d (ρ_m m / 8))
      have hεm0 : 0 < ε_m := lt_min hηQ0 (lt_min hηd0 (by linarith [hρm0 m]))
      let U₁ : Set Euc2 := UA ∩ α_s ⁻¹' ((e_m m).source ∩ (e_m m) ⁻¹' Metric.ball (u_m m) (ρ_m m / 2))
      have hU₁_open : IsOpen U₁ :=
        hαs_sm.continuousOn.isOpen_inter_preimage hUA_open
          ((e_m m).continuousOn.isOpen_inter_preimage (e_m m).open_source Metric.isOpen_ball)
      let U₂ : Fin N_Q → Set Euc2 := fun q =>
        UQ q ∩ Q_surf q ⁻¹' ((e_m m).source ∩ (e_m m) ⁻¹' Metric.ball (u_m m) (ρ_m m / 2))
      have hU₂_open : ∀ q, IsOpen (U₂ q) := fun q =>
        (hQ_sm q).continuousOn.isOpen_inter_preimage (hUQ_open q)
          ((e_m m).continuousOn.isOpen_inter_preimage (e_m m).open_source Metric.isOpen_ball)
      have hf₁_diff : DifferentiableOn ℝ (e_m m ∘ α_s) U₁ :=
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (hem_max m)).comp (hαs_sm.mono (t := U₁) Set.inter_subset_left)
            fun _ hz => hz.2.1)).differentiableOn (by simp)
      have hf₂_diff : ∀ q, DifferentiableOn ℝ (e_m m ∘ Q_surf q) (U₂ q) := fun q =>
        (contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (hem_max m)).comp ((hQ_sm q).mono Set.inter_subset_left)
            (by exact fun _ hz => hz.2.1))).differentiableOn (by simp)
      obtain ⟨v, hv_norm, hv_tr⟩ := exists_small_translation_transverse_fin hdim
        (fun _ : Fin 1 => hU₁_open) hU₂_open (fun _ : Fin 1 => hf₁_diff) hf₂_diff hεm0
      have hv_Q : ‖v‖ < η_Q := lt_of_lt_of_le hv_norm (min_le_left _ _)
      have hv_d : ‖v‖ < η_d := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans (min_le_left _ _))
      have hv_ρ8 : ‖v‖ < ρ_m m / 8 := lt_of_lt_of_le hv_norm ((min_le_right _ _).trans (min_le_right _ _))
      have hv_ρ2 : ‖v‖ < ρ_m m / 2 := by linarith [hρm0 m]
      let φ_m : SmoothDiffeo4D M := ft03b2ChartBumpDiffeo (hem_max m) (u_m m) (hρm0 m) (hball_m m) v
      let K_m : Set M := (e_m m).symm '' Metric.closedBall (u_m m) (3 * ρ_m m / 2)
      have hKm_cpt : IsCompact K_m :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((e_m m).continuousOn_symm.mono ((Metric.closedBall_subset_closedBall (by linarith [hρm0 m])).trans (hball_m m)))
      have hKm_Ω : K_m ⊆ Ω :=
        (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith [hρm0 m]))).trans (hΩ_m m)
      have hΨ_p := ft03b2ChartBumpFlow_props (hem_max m) (u_m m) (hρm0 m) (hball_m m) v
      refine ⟨K_s ∪ K_m, Φ_s.trans φ_m, hKs_cpt.union hKm_cpt, Set.union_subset hKs_Ω hKm_Ω,
        fun x hx => by
          change ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 (Φ_s x) = x
          rw [hΦs_fix x (fun h => hx (Or.inl h)), hΨ_p.2.2.1 1 x (fun h => hx (Or.inr h))],
        fun x => by
          change dist (ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 (Φ_s x)) x ≤ _
          have h1 := dist_triangle (ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 (Φ_s x)) (Φ_s x) x
          have h2 := (hηd v hv_d (Φ_s x)).le
          have h3 := hΦs_dist x
          push_cast; linarith,
        fun m' hm' q x hx w hw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | heq
      · exact hηQ v hv_Q m' hlt q x hx w hw
      · have hmeq : m' = m := Fin.ext heq; subst hmeq
        intro hEq
        have hw_map := hDQ_map m q w hw
        have hw_ball : (e_m m) (Q_surf q w) ∈ Metric.ball (u_m m) (ρ_m m / 2) := by
          rw [Metric.mem_ball]; linarith [hw_map.2, hρm0 m]
        have hw_U2 : w ∈ U₂ q := ⟨hKQ_sub q hw.1, hw_map.1, hw_ball⟩
        have hαsx : α_s x ∈ (e_m m).source ∧ (e_m m) (α_s x) ∈ Metric.ball (u_m m) (ρ_m m / 2) := by
          have hinv : α_s x = ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v (-1) (Q_surf q w) := by
            have h1 := congrArg (ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v (-1)) hEq
            change ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v (-1)
              (ft03b2ChartBumpFlow (e_m m) (u_m m) (hρm0 m) v 1 (α_s x)) = _ at h1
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
          simpa [α_s, φ_m, ft03b2ChartBumpDiffeo, SmoothDiffeo4D.trans, Homeomorph.trans_apply, one_smul]
            using h1.trans h2
        have hΦn_sm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ ((Φ_s.trans φ_m) ∘ α) x :=
          (Φ_s.trans φ_m).contMDiff_fwd.contMDiffAt.comp x (hα_sm.contMDiffAt (hUA_open.mem_nhds (hKA_sub hx)))
        have hQ_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (Q_surf q) w :=
          (hQ_sm q).contMDiffAt ((hUQ_open q).mem_nhds (hKQ_sub q hw.1))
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
  obtain ⟨K_supp, Φ, hKs_cpt, hKs_Ω, hΦ_fix, hΦ_dist, hΦ_Q⟩ := hind M_cov le_rfl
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
    fun x => lt_of_lt_of_le (hlt_min x) (min_le_right _ _), fun q x hx w hw hEq => ?_⟩
  have hlt_δ : dist (Φ (α x)) (α x) < δ_out := lt_of_lt_of_le (hlt_min (α x)) (min_le_left _ _)
  have hnot_Eout : Φ (α x) ∉ E_out :=
    hδout (Metric.mem_thickening_iff.mpr ⟨α x, ⟨x, hx, rfl⟩, hlt_δ⟩)
  have hmem_Ucov : Q_surf q w ∈ U_cov := by
    by_contra hnotU
    have hEq' : Φ (α x) = Q_surf q w := hEq
    exact hnot_Eout ⟨Set.mem_iUnion.mpr ⟨q, w, hw, hEq'.symm⟩, hEq'.symm ▸ hnotU⟩
  obtain ⟨m, u, hu, hEq_u⟩ := Set.mem_iUnion.mp hmem_Ucov
  exact hΦ_Q m m.2 q x hx w ⟨hw, ⟨u, Metric.ball_subset_closedBall hu, hEq_u⟩⟩ hEq

end LocalizedAmbientTransv

/-! ## Section 2 — Pre-Cleaning a Generic Cap for `p1bStep3_uniDrv_stage2Dual_normalShift_pair` -/

section Stage2DualPreclean

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Helper: every unit vector in `Euc2` is `(cos (π * t), sin (π * t))` or
`(cos (π * (t + 1)), sin (π * (t + 1)))` for some `t ∈ Icc 0 1`. -/
private lemma ft03b2_unit_euc2_mem_two_arcs {u : Euc2} (hu : ‖u‖ = 1) :
    ∃ (i : Fin 2) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧
      u = WithLp.toLp 2 ![Real.cos (Real.pi * (t + (i.1 : ℝ))),
                          Real.sin (Real.pi * (t + (i.1 : ℝ)))] := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := congrArg (fun x : ℝ => x ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    rw [Complex.norm_def, Complex.normSq_apply]
    change √(u 0 * u 0 + u 1 * u 1) = 1
    rw [show u 0 * u 0 + u 1 * u 1 = 1 by nlinarith, Real.sqrt_one]
  have hz_cos : u 0 = Real.cos z.arg := by
    have h := Complex.cos_arg (show z ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
    rw [hz_norm, div_one] at h; exact h.symm
  have hz_sin : u 1 = Real.sin z.arg := by
    have h := Complex.sin_arg z
    rw [hz_norm, div_one] at h; exact h.symm
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases harg : 0 ≤ z.arg
  · refine ⟨0, z.arg / Real.pi, ⟨div_nonneg harg hpi.le, (div_le_one hpi).mpr (Complex.arg_le_pi z)⟩, ?_⟩
    ext k; fin_cases k
    · simp [hz_cos, mul_div_cancel₀ _ hpi.ne']
    · simp [hz_sin, mul_div_cancel₀ _ hpi.ne']
  · push Not at harg
    have hgt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
    refine ⟨1, (z.arg + Real.pi) / Real.pi,
      ⟨div_nonneg (by linarith) hpi.le, (div_le_one hpi).mpr (by linarith)⟩, ?_⟩
    have hang : Real.pi * ((z.arg + Real.pi) / Real.pi + 1) = z.arg + 2 * Real.pi := by
      field_simp [hpi.ne']; ring
    ext k; fin_cases k
    · change u 0 = Real.cos (Real.pi * ((z.arg + Real.pi) / Real.pi + (1 : ℕ)))
      push_cast; rw [hang, Real.cos_add_two_pi]; exact hz_cos
    · change u 1 = Real.sin (Real.pi * ((z.arg + Real.pi) / Real.pi + (1 : ℕ)))
      push_cast; rw [hang, Real.sin_add_two_pi]; exact hz_sin

/-- Helper: applying a compactly supported `SmoothDiffeo4D M` inside `Ω ⊆ (K_obs ∪ range b.map)ᶜ`
to a generic `SmoothCap4D b` preserves `P1BStep2GenericCap`, `discSelfInterSignSum`, and exact
`𝓝ˢ attachingCircle` collar germ. -/
private lemma ft03b2_apply_diffeo_cap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (hGen : P1BStep2GenericCap P.orient C)
    {Ω K_s : Set M} (hΩ_obs : Disjoint Ω K_obs) (hΩ_bdy : Disjoint Ω (range b.map))
    (hKs_cpt : IsCompact K_s) (hKs_sub : K_s ⊆ Ω)
    (Φ : SmoothDiffeo4D M) (hΦ_fix : ∀ x ∉ K_s, Φ x = x) :
    ∃ C' : SmoothCap4D b,
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_s ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap P.orient C' ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  have hK : Disjoint (Φ '' range C.disc.framing) K_obs := by
    rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKo
    by_cases hyK : y ∈ K_s
    · have hΦK : Φ y ∈ K_s := by
        by_contra hnot; exact hnot ((Φ.injective (hΦ_fix _ hnot)).symm ▸ hyK)
      exact disjoint_left.mp hΩ_obs (hKs_sub hΦK) hKo
    · rw [hΦ_fix y hyK] at hKo; exact disjoint_left.mp C.disc.disjoint_K hy hKo
  have hO_bdy : range b.map ⊆ K_sᶜ := disjoint_right.mp (hΩ_bdy.mono_left hKs_sub)
  obtain ⟨hG', hsi', hgm'⟩ := p1bStep3_mapDiffeoRel_preserves_generic_and_signSum P.orient C Φ
    hKs_cpt.isClosed.isOpen_compl hO_bdy hΦ_fix hK hGen
  let hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p := fun p => hΦ_fix _ (hO_bdy (mem_range_self p))
  let C' := C.mapDiffeoRel Φ hK hfix
  refine ⟨C', by change range (Φ ∘ C.disc.framing) = _; exact Set.range_comp _ _, ?_,
    by change range (Φ ∘ C.disc.core) = _; exact Set.range_comp _ _, fun _ => rfl, hG', hsi', hgm'⟩
  rintro _ ⟨p, rfl⟩
  by_cases hyK : C.disc.framing p ∈ K_s
  · right; by_contra hnot; exact hnot ((Φ.injective (hΦ_fix _ hnot)).symm ▸ hyK)
  · left; change Φ (C.disc.framing p) ∈ _; rw [hΦ_fix _ hyK]; exact mem_range_self p

/-- **Pre-Clean Any Generic Cap for `p1bStep3_uniDrv_stage2Dual_normalShift_pair`
(`p1bStep3_stage2Dual_preclean_cap_for_normalShift`)**:
Combines:
1. `p1bStep3_avoid_smooth1DCurves_by_ambientDiffeo` (`FillTwist_03A`) to clear the 1D seam circle
   `S.b_m.map '' (S¹ × {0})` inside `S.V_seam`, yielding a collar margin `(δ₀, r_col)`,
2. `p1bStep3_ambient_transverse_localize_4d` to achieve global 4D transversality against
   `(S.M0, S.Δ0)` on `ClosedD2 × ClosedD2`,
3. `stage3_exists_reciprocal_point_clearance` to remove all triple points `(C', C', M0)`,
   `(C', C', Δ0)`, and `(C', Δ0, Δ0)` while preserving transversality,
via a single compactly supported `SmoothDiffeo4D M` inside
`U_room \ (OG.obstacleWExt ∪ T6.baseCarrier ∪ K_keep ∪ range b_C.map)`! -/
theorem p1bStep3_stage2Dual_preclean_cap_for_normalShift
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hC_gen : P1BStep2GenericCap P.orient C)
    {U_room K_keep : Set M}
    (hUroom_o : IsOpen U_room) (hUroom_obs : Disjoint U_room OG.obstacleWExt)
    (hS_U : S.closedCarrier ⊆ U_room)
    (hKkeep_cpt : IsCompact K_keep)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ closure S.V_seam)
      (K_keep ∪ range b_C.map))
    (hC_no_M0 : S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∉ range C.disc.core) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C) (δ₀ r_col : ℝ),
      IsCompact K_supp ∧
      K_supp ⊆ U_room \ (OG.obstacleWExt ∪ T6.baseCarrier ∪ K_keep ∪ range b_C.map) ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap P.orient C' ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) K_keep ∧
      0 < δ₀ ∧ 2 / 3 ≤ r_col ∧ r_col < 1 ∧
      (∀ (u v : ClosedD2) (w : Euc2), ‖w‖ ≤ δ₀ → r_col ≤ ‖v.1‖ →
        C'.disc.core u ≠ S.M0.disc.extMap (euc2ProdToEuc4 (v.1, w)) ∧
        C'.disc.core u ≠ S.Δ0.disc.extMap (euc2ProdToEuc4 (v.1, w))) ∧
      (∀ u v : ClosedD2, C'.disc.core u = S.M0.disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D S.M0.disc) u.1 v.1 ≠ 0) ∧
      (∀ u v : ClosedD2, C'.disc.core u = S.Δ0.disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D S.Δ0.disc) u.1 v.1 ≠ 0) ∧
      (∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → C'.disc.core u₁ = C'.disc.core u₂ →
        C'.disc.core u₁ ≠ S.M0.disc.core v) ∧
      (∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → C'.disc.core u₁ = C'.disc.core u₂ →
        C'.disc.core u₁ ≠ S.Δ0.disc.core v) ∧
      (∀ u v₁ v₂ : ClosedD2, v₁ ≠ v₂ → S.Δ0.disc.core v₁ = S.Δ0.disc.core v₂ →
        C'.disc.core u ≠ S.Δ0.disc.core v₁) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hBase_cpt : IsCompact T6.baseCarrier :=
    ((T6.tower.compact_support.union T6.compactL).image_of_continuousOn
      (T6.smooth.continuousOn.mono T6.base_sub)).union
      (isCompact_range T6.collar.isEmbedding.continuous)
  have hBdy_cpt : IsCompact (range b_C.map) := isCompact_range b_C.isEmbedding.continuous
  have hFixed_cl : IsClosed (T6.baseCarrier ∪ K_keep ∪ range b_C.map) :=
    ((hBase_cpt.union hKkeep_cpt).union hBdy_cpt).isClosed
  have hVseam_U : S.V_seam ⊆ U_room :=
    subset_closure.trans ((subset_union_right.trans subset_union_left).trans hS_U)
  -- Step 1: Clear the 1D seam circle `S.b_m.map '' (S¹ × {0})` inside `S.V_seam \ (base ∪ K_keep ∪ b_C)`.
  let Ω₁ : Set M := S.V_seam \ (T6.baseCarrier ∪ K_keep ∪ range b_C.map)
  have hΩ₁_open : IsOpen Ω₁ := S.V_seam_open.sdiff hFixed_cl
  have hΩ₁_obs : Disjoint Ω₁ OG.obstacleWExt :=
    hUroom_obs.mono_left (sdiff_subset.trans hVseam_U)
  have hΩ₁_bdy : Disjoint Ω₁ (range b_C.map) :=
    disjoint_left.mpr fun _ hx hb => hx.2 (Or.inr hb)
  let γ_u : Fin 2 → ℝ → Euc2 := fun i t =>
    WithLp.toLp 2 ![Real.cos (Real.pi * (t + (i.1 : ℝ))),
                    Real.sin (Real.pi * (t + (i.1 : ℝ)))]
  have hγu_norm : ∀ i t, ‖γ_u i t‖ = 1 := fun i t => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [γ_u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hγu_cd : ∀ i, ContDiff ℝ ∞ (γ_u i) := fun i => by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j => ?_)
    fin_cases j
    · exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
    · exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const))
  let γ : Fin 2 → ℝ → M := fun i t => S.M0.disc.extMap (euc2ProdToEuc4 (γ_u i t, 0))
  have hγ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ i) Set.univ := fun i =>
    (S.M0.disc.contMDiff_extMap.comp
      ((euc2ProdToEuc4CLM.contDiff.comp ((hγu_cd i).prodMk contDiff_const)).contMDiff)).contMDiffOn
  have hγ_mem_bm : ∀ i t, γ i t ∈ range S.b_m.map := fun i t => by
    let p : attachingRegion :=
      ⟨(⟨γ_u i t, mem_closedBall_zero_iff.mpr (hγu_norm i t).le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
       mem_sphere_zero_iff_norm.mpr (hγu_norm i t)⟩
    refine ⟨p, ?_⟩
    rw [← S.M0.disc.agrees_boundary p, ← S.M0.disc.extMap_eq p.1]; rfl
  have hγ_Ω₁ : ∀ i, γ i '' Icc (0 : ℝ) 1 ⊆ Ω₁ := fun i => by
    rintro _ ⟨t, _, rfl⟩
    have hbm : γ i t ∈ S.V_seam := S.V_seam_bdy (hγ_mem_bm i t)
    refine ⟨hbm, ?_⟩
    rintro ((hb | hk) | hbc)
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr (subset_closure hbm)) hb
    · exact disjoint_left.mp hS_disj_Kkeep (Or.inr (subset_closure hbm)) (Or.inl hk)
    · exact disjoint_left.mp hS_disj_Kkeep (Or.inr (subset_closure hbm)) (Or.inr hbc)
  obtain ⟨K₁, Φ₁, C₁, hK₁_cpt, hK₁_Ω₁, hΦ₁_fix, hFr₁, _, hCo₁, hCo₁_pt, hGen₁, hsi₁, hgm₁, hC₁_av_γ⟩ :=
    p1bStep3_avoid_smooth1DCurves_by_ambientDiffeo P.orient C hC_gen hΩ₁_open hΩ₁_obs hΩ₁_bdy
      (fun _ => isOpen_univ) (fun _ => subset_univ _) hγ_sm hγ_Ω₁
  -- Step 2: Compactness yields `δ₀ > 0` and `r_col ∈ [2/3, 1)` where `C₁` misses both outer collars!
  let K_S1 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKS1_cpt : IsCompact K_S1 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hC₁_cpt : IsCompact (range C₁.disc.core) := isCompact_range C₁.disc.core.continuous
  have hS1_eq_γ : ∀ z ∈ K_S1,
      S.M0.disc.extMap z ∈ (⋃ i : Fin 2, γ i '' Icc (0 : ℝ) 1) ∧
      S.Δ0.disc.extMap z = S.M0.disc.extMap z := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    obtain ⟨i, t, ht, rfl⟩ := ft03b2_unit_euc2_mem_two_arcs hu1
    let p : attachingRegion :=
      ⟨(⟨γ_u i t, mem_closedBall_zero_iff.mpr (hγu_norm i t).le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
       mem_sphere_zero_iff_norm.mpr (hγu_norm i t)⟩
    refine ⟨mem_iUnion.mpr ⟨i, t, ht, rfl⟩, ?_⟩
    change S.Δ0.disc.extMap (handleToEuc4 p.1) = S.M0.disc.extMap (handleToEuc4 p.1)
    rw [S.Δ0.disc.extMap_eq, S.M0.disc.extMap_eq, S.Δ0.disc.agrees_boundary, S.M0.disc.agrees_boundary]
  obtain ⟨η_M, hηM0, hηM⟩ := hKS1_cpt.exists_thickening_subset_open
    (hC₁_cpt.isClosed.isOpen_compl.preimage S.M0.disc.contMDiff_extMap.continuous)
    (fun z hz => disjoint_right.mp hC₁_av_γ (hS1_eq_γ z hz).1)
  obtain ⟨η_Δ, hηΔ0, hηΔ⟩ := hKS1_cpt.exists_thickening_subset_open
    (hC₁_cpt.isClosed.isOpen_compl.preimage S.Δ0.disc.contMDiff_extMap.continuous)
    (fun z hz => by
      change S.Δ0.disc.extMap z ∉ range C₁.disc.core
      rw [(hS1_eq_γ z hz).2]; exact disjoint_right.mp hC₁_av_γ (hS1_eq_γ z hz).1)
  let η : ℝ := min (1 / 2) (min η_M η_Δ)
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min hηM0 hηΔ0)
  let δ₀ : ℝ := η / 4
  let r_col : ℝ := max (2 / 3) (1 - η / 4)
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hrcol_lo : 2 / 3 ≤ r_col := le_max_left _ _
  have hrcol_hi : r_col < 1 := max_lt (by norm_num) (by linarith)
  let A_col : Set Euc4 :=
    euc2ProdToEuc4 '' ({v : Euc2 | r_col ≤ ‖v‖ ∧ ‖v‖ ≤ 1} ×ˢ Metric.closedBall (0 : Euc2) δ₀)
  have hAcol_cpt : IsCompact A_col :=
    (((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hv => mem_closedBall_zero_iff.mpr hv.2)).prod
      (isCompact_closedBall (0 : Euc2) δ₀)).image euc2ProdToEuc4CLM.continuous
  let K_col : Set M := S.M0.disc.extMap '' A_col ∪ S.Δ0.disc.extMap '' A_col
  have hKcol_cpt : IsCompact K_col :=
    (hAcol_cpt.image S.M0.disc.contMDiff_extMap.continuous).union
      (hAcol_cpt.image S.Δ0.disc.contMDiff_extMap.continuous)
  have hC₁_disj_Kcol : Disjoint (range C₁.disc.core) K_col := by
    rw [disjoint_right]
    rintro y (⟨z, ⟨⟨v, w⟩, ⟨⟨hv_lo, hv_hi⟩, hw⟩, rfl⟩, rfl⟩ | ⟨z, ⟨⟨v, w⟩, ⟨⟨hv_lo, hv_hi⟩, hw⟩, rfl⟩, rfl⟩)
    all_goals
      have hv_pos : 0 < ‖v‖ := by linarith
      let u₀ : Euc2 := ‖v‖⁻¹ • v
      have hu₀_s : u₀ ∈ Metric.sphere (0 : Euc2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos,
          inv_mul_cancel₀ hv_pos.ne']
      have hvu_norm : ‖v - u₀‖ ≤ η / 4 := by
        have heq : v - u₀ = (1 - ‖v‖⁻¹) • v := by simp [u₀, sub_smul]
        rw [heq, norm_smul, Real.norm_eq_abs]
        have hle0 : 1 - ‖v‖⁻¹ ≤ 0 := by
          have : 1 ≤ ‖v‖⁻¹ := (one_le_inv₀ hv_pos).mpr hv_hi; linarith
        rw [abs_of_nonpos hle0, neg_sub, sub_mul, inv_mul_cancel₀ hv_pos.ne', one_mul]
        linarith [le_max_right (2 / 3 : ℝ) (1 - η / 4)]
      have hdist_sq : dist (euc2ProdToEuc4 (v, w)) (euc2ProdToEuc4 (u₀, 0)) < η := by
        rw [dist_eq_norm]
        have hle : ‖euc2ProdToEuc4 (v, w) - euc2ProdToEuc4 (u₀, 0)‖ ≤ ‖v - u₀‖ + ‖w‖ := by
          have h1 : ‖euc2ProdToEuc4 (v, w) - euc2ProdToEuc4 (u₀, 0)‖ ^ 2 = ‖v - u₀‖ ^ 2 + ‖w‖ ^ 2 := by
            simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two,
              PiLp.sub_apply, euc2ProdToEuc4, mkEuc4,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Real.norm_eq_abs, sq_abs, PiLp.zero_apply, sub_zero]
            ring
          nlinarith [norm_nonneg (euc2ProdToEuc4 (v, w) - euc2ProdToEuc4 (u₀, 0)),
            norm_nonneg (v - u₀), norm_nonneg w]
        have hw_le : ‖w‖ ≤ η / 4 := mem_closedBall_zero_iff.mp hw
        linarith
    · exact hηM (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (u₀, 0), ⟨(u₀, 0), ⟨hu₀_s, rfl⟩, rfl⟩,
          lt_of_lt_of_le hdist_sq ((min_le_right _ _).trans (min_le_left _ _))⟩)
    · exact hηΔ (Metric.mem_thickening_iff.mpr
        ⟨euc2ProdToEuc4 (u₀, 0), ⟨(u₀, 0), ⟨hu₀_s, rfl⟩, rfl⟩,
          lt_of_lt_of_le hdist_sq ((min_le_right _ _).trans (min_le_right _ _))⟩)
  -- Step 3: Localized ambient transversality against `(S.M0, S.Δ0)` inside `Ω₂`!
  let Ω₂ : Set M := U_room \ (T6.baseCarrier ∪ K_keep ∪ range b_C.map ∪ K_col)
  have hΩ₂_open : IsOpen Ω₂ := hUroom_o.sdiff (hFixed_cl.union hKcol_cpt.isClosed)
  have hΩ₂_obs : Disjoint Ω₂ OG.obstacleWExt := hUroom_obs.mono_left sdiff_subset
  have hΩ₂_bdy : Disjoint Ω₂ (range b_C.map) := disjoint_left.mpr fun _ hx hb => hx.2 (Or.inl (Or.inr hb))
  have hC₁_no_M0 : S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∉ range C₁.disc.core := by
    rw [hCo₁]; rintro ⟨y, hyC, hEq⟩
    open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles in
    have hm_base : S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ T6.baseCarrier := by
      have h1 : S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
          S.F_patch.core ⟨S.x_end, ball_subset_closedBall S.x_end_open.1⟩ := by
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact S.M_hit_eq
      rw [h1, (S.z_props _).2]
      have hz := (S.z_props ⟨S.x_end, ball_subset_closedBall S.x_end_open.1⟩).1
      have hsrc : S.z_patch ⟨S.x_end, ball_subset_closedBall S.x_end_open.1⟩ ∈
          (dec.r₂ i₁).surface.sites.planeChartSource := by
        rw [HandleSites.planeChartSource, (dec.r₂ i₁).surface.sites.remainingPlane_iff]
        intro p hp hm
        exact (dec.r₂ i₁).surface.sites.remainingPlane_iff.mp hz.2 p hp
          (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
      have hms : (dec.r₂ i₁).surface.sites.planeInclusion _ ∈ (dec.r₂ i₁).surface.sites.surface :=
        ((dec.r₂ i₁).surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
      have h_sub_t6 : ∀ q ∈ (dec.r₂ i₁).surface.image, q ∈ T6.tower.support := fun q hq => by
        have hq1 : q ∈ (dec.h₁ i₁).support :=
          (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inl hq)
        exact (congrArg Tower.support dec.eq₁).symm.subset (Tower.child_subset dec.h₁ i₁ hq1)
      exact Or.inl ⟨_, Or.inl (h_sub_t6 _ ⟨_, hms, rfl⟩), rfl⟩
    have hfix : Φ₁ (S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩) =
        S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
      hΦ₁_fix _ fun hK => (hK₁_Ω₁ hK).2 (Or.inl (Or.inl hm_base))
    exact hC_no_M0 ((Φ₁.injective (hEq.trans hfix.symm)) ▸ hyC)
  let Q_surf : Fin 2 → Euc2 → M := ![discCoreMap4D S.M0.disc, discCoreMap4D S.Δ0.disc]
  have hQ_sm : ∀ q : Fin 2, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (Q_surf q) Set.univ := fun q => by
    fin_cases q
    · exact (S.M0.disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
    · exact (S.Δ0.disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hC₁_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₁.disc) Set.univ :=
    (C₁.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hQ_img_eq : (⋃ q : Fin 2, Q_surf q '' ClosedD2) = range S.M0.disc.core ∪ range S.Δ0.disc.core := by
    ext y; simp only [mem_iUnion, mem_image, mem_union, mem_range, Q_surf]
    constructor
    · rintro ⟨q, w, hw, rfl⟩; fin_cases q
      · left; exact ⟨⟨w, hw⟩, (discCoreMap4D_eq_core S.M0.disc ⟨w, hw⟩).symm⟩
      · right; exact ⟨⟨w, hw⟩, (discCoreMap4D_eq_core S.Δ0.disc ⟨w, hw⟩).symm⟩
    · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · exact ⟨0, w.1, w.2, discCoreMap4D_eq_core S.M0.disc w⟩
      · exact ⟨1, w.1, w.2, discCoreMap4D_eq_core S.Δ0.disc w⟩
  have hC₁_img_eq : discCoreMap4D C₁.disc '' ClosedD2 = range C₁.disc.core := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C₁.disc ⟨u, hu⟩).symm⟩
    · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, discCoreMap4D_eq_core C₁.disc u⟩
  have hHit_Ω₂ : discCoreMap4D C₁.disc '' ClosedD2 ∩ (⋃ q : Fin 2, Q_surf q '' ClosedD2) ⊆ Ω₂ := by
    rw [hC₁_img_eq, hQ_img_eq]
    rintro y ⟨hyC, hyM | hyΔ⟩
    · rcases hyM with ⟨v, rfl⟩
      have hv_fr : S.M0.disc.core v ∈ range S.M0.disc.framing := S.M0.disc.range_core_subset (mem_range_self v)
      refine ⟨hS_U (Or.inl (Or.inl (Or.inr hv_fr))), ?_⟩
      rintro (((hb | hk) | hbc) | hkc)
      · obtain ⟨u, _, huEq⟩ := S.M_base_loc (v, ⟨0, mem_closedBall_self zero_le_one⟩) hb
        have hv0 : v.1 = 0 := (S.M_hit_uniq v u huEq.symm).1
        have hveq : v = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hv0
        exact hC₁_no_M0 (hveq ▸ hyC)
      · exact disjoint_left.mp hS_disj_Kkeep (Or.inl (Or.inr hv_fr)) (Or.inl hk)
      · exact disjoint_left.mp hS_disj_Kkeep (Or.inl (Or.inr hv_fr)) (Or.inr hbc)
      · exact disjoint_left.mp hC₁_disj_Kcol hyC hkc
    · rcases hyΔ with ⟨v, rfl⟩
      have hv_fr : S.Δ0.disc.core v ∈ range S.Δ0.disc.framing := S.Δ0.disc.range_core_subset (mem_range_self v)
      refine ⟨hS_U (Or.inl (Or.inl (Or.inl hv_fr))), ?_⟩
      rintro (((hb | hk) | hbc) | hkc)
      · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl hv_fr) hb
      · exact disjoint_left.mp hS_disj_Kkeep (Or.inl (Or.inl hv_fr)) (Or.inl hk)
      · exact disjoint_left.mp hS_disj_Kkeep (Or.inl (Or.inl hv_fr)) (Or.inr hbc)
      · exact disjoint_left.mp hC₁_disj_Kcol hyC hkc
  obtain ⟨K₂, Φ₂, hK₂_cpt, hK₂_Ω₂, hΦ₂_fix, _, htr₂⟩ :=
    p1bStep3_ambient_transverse_localize_4d (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) hC₁_sm
      (fun _ => isCompact_closedBall 0 1) (fun _ => isOpen_univ) (fun _ => subset_univ _) hQ_sm
      hΩ₂_open hHit_Ω₂ zero_lt_one
  obtain ⟨C₂, hFr₂, _, hCo₂, hCo₂_pt, hGen₂, hsi₂, hgm₂⟩ :=
    ft03b2_apply_diffeo_cap C₁ hGen₁ hΩ₂_obs hΩ₂_bdy hK₂_cpt hK₂_Ω₂ Φ₂ hΦ₂_fix
  -- Step 4: Reciprocal finite-point clearance removes ALL triple points `(C', C', M0/Δ0)` & `(C', Δ0, Δ0)`!
  let P_stat : Set M :=
    (fun p : ClosedD2 × ClosedD2 => S.Δ0.disc.core p.1) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ S.Δ0.disc.core p.1 = S.Δ0.disc.core p.2}
  have hPstat_fin : P_stat.Finite := S.Δ_fin.image _
  let P_mov : Set M :=
    (fun p : ClosedD2 × ClosedD2 => C₂.disc.core p.1) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₂.disc.core p.1 = C₂.disc.core p.2}
  have hPmov_fin : P_mov.Finite := hGen₂.dp_fin.image _
  have hC₂_img_eq : discCoreMap4D C₂.disc '' ClosedD2 = range C₂.disc.core := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C₂.disc ⟨u, hu⟩).symm⟩
    · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, discCoreMap4D_eq_core C₂.disc u⟩
  have hPmov_sub : P_mov ⊆ discCoreMap4D C₂.disc '' ClosedD2 := by
    rw [hC₂_img_eq]; rintro _ ⟨p, _, rfl⟩; exact mem_range_self p.1
  have hC₂_hit_Ω₂ : range C₂.disc.core ∩ (range S.M0.disc.core ∪ range S.Δ0.disc.core) ⊆ Ω₂ := by
    rintro y ⟨hyC₂, hyQ⟩
    by_cases hyK : y ∈ K₂
    · exact hK₂_Ω₂ hyK
    · rw [hCo₂] at hyC₂; rcases hyC₂ with ⟨x, hxC₁, hEq⟩
      have hxy : x = y := Φ₂.injective (hEq.trans (hΦ₂_fix y hyK).symm)
      refine hHit_Ω₂ ?_
      rw [hC₁_img_eq, hQ_img_eq]; exact ⟨hxy ▸ hxC₁, hyQ⟩
  have hC₂_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C₂.disc) Set.univ :=
    (C₂.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have htr₂' : ∀ q : Fin 2, ∀ x ∈ ClosedD2, ∀ w ∈ ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D C₂.disc) (Q_surf q) x w := by
    have heq : discCoreMap4D C₂.disc = Φ₂ ∘ discCoreMap4D C₁.disc := funext hCo₂_pt
    rw [heq]; exact htr₂
  obtain ⟨K₃, Φ₃, hK₃_cpt, hK₃_Ω₂, hΦ₃_fix, htr₃, hav_stat, hav_mov⟩ :=
    stage3_exists_reciprocal_point_clearance
      (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) hC₂_sm
      (fun _ => isCompact_closedBall 0 1) (fun _ => isOpen_univ) (fun _ => subset_univ _) hQ_sm
      htr₂' hPstat_fin hPmov_fin hPmov_sub hΩ₂_open
      (fun p hp hps => by
        rcases hps with ⟨q, _, hqEq⟩
        exact hC₂_hit_Ω₂ ⟨⟨⟨p, hp⟩, (discCoreMap4D_eq_core C₂.disc ⟨p, hp⟩).symm⟩,
          Or.inr ⟨q.1, hqEq⟩⟩)
      (fun q w hw hwm => by
        have hmemC₂ : Q_surf q w ∈ range C₂.disc.core := hC₂_img_eq ▸ hPmov_sub hwm
        have hmemQ : Q_surf q w ∈ range S.M0.disc.core ∪ range S.Δ0.disc.core :=
          hQ_img_eq ▸ mem_iUnion.mpr ⟨q, w, hw, rfl⟩
        exact hC₂_hit_Ω₂ ⟨hmemC₂, hmemQ⟩)
  obtain ⟨C₃, hFr₃, _, hCo₃, hCo₃_pt, hGen₃, hsi₃, hgm₃⟩ :=
    ft03b2_apply_diffeo_cap C₂ hGen₂ hΩ₂_obs hΩ₂_bdy hK₃_cpt hK₃_Ω₂ Φ₃ hΦ₃_fix
  -- Combine `Φ := (Φ₁.trans Φ₂).trans Φ₃` and `K_supp := K₁ ∪ K₂ ∪ K₃`!
  let Φ : SmoothDiffeo4D M := (Φ₁.trans Φ₂).trans Φ₃
  let K_supp : Set M := K₁ ∪ K₂ ∪ K₃
  have hKsupp_cpt : IsCompact K_supp := (hK₁_cpt.union hK₂_cpt).union hK₃_cpt
  have hKsupp_sub : K_supp ⊆ U_room \ (OG.obstacleWExt ∪ T6.baseCarrier ∪ K_keep ∪ range b_C.map) := by
    intro x hx
    have h1 : x ∈ U_room ∧ x ∉ (T6.baseCarrier ∪ K_keep ∪ range b_C.map) := by
      rcases hx with (h | h) | h
      · exact ⟨hVseam_U (hK₁_Ω₁ h).1, (hK₁_Ω₁ h).2⟩
      · exact ⟨(hK₂_Ω₂ h).1, fun hm => (hK₂_Ω₂ h).2 (Or.inl hm)⟩
      · exact ⟨(hK₃_Ω₂ h).1, fun hm => (hK₃_Ω₂ h).2 (Or.inl hm)⟩
    refine ⟨h1.1, ?_⟩
    rintro (((ho | hb) | hk) | hbc)
    · exact disjoint_left.mp hUroom_obs h1.1 ho
    · exact h1.2 (Or.inl (Or.inl hb))
    · exact h1.2 (Or.inl (Or.inr hk))
    · exact h1.2 (Or.inr hbc)
  have hΦ_fix : ∀ x ∉ K_supp, Φ x = x := fun x hx => by
    change Φ₃ (Φ₂ (Φ₁ x)) = x
    rw [hΦ₁_fix x (fun h => hx (Or.inl (Or.inl h))),
        hΦ₂_fix x (fun h => hx (Or.inl (Or.inr h))),
        hΦ₃_fix x (fun h => hx (Or.inr h))]
  have hFr_eq : range C₃.disc.framing = Φ '' range C.disc.framing := by
    rw [hFr₃, hFr₂, hFr₁, ← image_comp, ← image_comp]; rfl
  have hFr_sub : range C₃.disc.framing ⊆ range C.disc.framing ∪ K_supp := by
    rw [hFr_eq]; rintro _ ⟨y, hy, rfl⟩
    by_cases hyK : y ∈ K_supp
    · right; by_contra hnot; exact hnot ((Φ.injective (hΦ_fix _ hnot)).symm ▸ hyK)
    · left; rw [hΦ_fix y hyK]; exact hy
  have hCo_eq : range C₃.disc.core = Φ '' range C.disc.core := by
    rw [hCo₃, hCo₂, hCo₁, ← image_comp, ← image_comp]; rfl
  have hCo_pt : ∀ u : Euc2, discCoreMap4D C₃.disc u = Φ (discCoreMap4D C.disc u) := fun u => by
    change discCoreMap4D C₃.disc u = Φ₃ (Φ₂ (Φ₁ (discCoreMap4D C.disc u)))
    rw [hCo₃_pt, hCo₂_pt, hCo₁_pt]
  have hC₃_Kkeep : Disjoint (range C₃.disc.core) K_keep := by
    rw [hCo_eq, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyK
    have hfix : Φ (Φ y) = Φ y := hΦ_fix _ fun h => (hKsupp_sub h).2 (Or.inl (Or.inr hyK))
    exact disjoint_left.mp hC_disj_Kkeep hyC ((Φ.injective hfix) ▸ hyK)
  have hC₃_Kcol : Disjoint (range C₃.disc.core) K_col := by
    rw [hCo₃, hCo₂, ← image_comp, disjoint_left]; rintro _ ⟨y, hyC₁, rfl⟩ hyK
    dsimp only [Function.comp_apply] at hyK
    have hfix : (Φ₂.trans Φ₃) ((Φ₂.trans Φ₃) y) = (Φ₂.trans Φ₃) y := by
      change Φ₃ (Φ₂ (Φ₃ (Φ₂ y))) = Φ₃ (Φ₂ y)
      rw [hΦ₂_fix (Φ₃ (Φ₂ y)) (fun h => (hK₂_Ω₂ h).2 (Or.inr hyK)),
          hΦ₃_fix (Φ₃ (Φ₂ y)) (fun h => (hK₃_Ω₂ h).2 (Or.inr hyK))]
    exact disjoint_left.mp hC₁_disj_Kcol hyC₁ (((Φ₂.trans Φ₃).injective hfix) ▸ hyK)
  have hC₃_pt_eq : discCoreMap4D C₃.disc = Φ₃ ∘ discCoreMap4D C₂.disc := funext hCo₃_pt
  refine ⟨K_supp, Φ, C₃, δ₀, r_col, hKsupp_cpt, hKsupp_sub, hΦ_fix,
    hFr_eq, hFr_sub, hCo_eq, hCo_pt, hGen₃, hsi₃.trans (hsi₂.trans hsi₁),
    hgm₃.trans (hgm₂.trans hgm₁), hC₃_Kkeep, hδ₀_pos, hrcol_lo, hrcol_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v w hw hv
    have hv_mem : euc2ProdToEuc4 (v.1, w) ∈ A_col :=
      ⟨(v.1, w), ⟨⟨hv, mem_closedBall_zero_iff.mp v.2⟩, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩
    exact ⟨fun h => disjoint_left.mp hC₃_Kcol (mem_range_self u) (h ▸ Or.inl ⟨_, hv_mem, rfl⟩),
           fun h => disjoint_left.mp hC₃_Kcol (mem_range_self u) (h ▸ Or.inr ⟨_, hv_mem, rfl⟩)⟩
  · intro u v hEq
    have hEq_m : discCoreMap4D C₃.disc u.1 = discCoreMap4D S.M0.disc v.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_m).mpr
      (hC₃_pt_eq ▸ htr₃ 0 u.1 u.2 v.1 v.2)
  · intro u v hEq
    have hEq_m : discCoreMap4D C₃.disc u.1 = discCoreMap4D S.Δ0.disc v.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_m).mpr
      (hC₃_pt_eq ▸ htr₃ 1 u.1 u.2 v.1 v.2)
  · intro u₁ u₂ v hne h12 hEq
    have hpt (u : ClosedD2) : C₃.disc.core u = Φ₃ (C₂.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₃.disc u, hCo₃_pt u.1, discCoreMap4D_eq_core C₂.disc u]
    have h12' : C₂.disc.core u₁ = C₂.disc.core u₂ := Φ₃.injective ((hpt u₁).symm.trans (h12.trans (hpt u₂)))
    exact hav_mov 0 v.1 v.2 ⟨C₂.disc.core u₁, ⟨(u₁, u₂), ⟨hne, h12'⟩, rfl⟩,
      (hpt u₁).symm.trans (hEq.trans (discCoreMap4D_eq_core S.M0.disc v).symm)⟩
  · intro u₁ u₂ v hne h12 hEq
    have hpt (u : ClosedD2) : C₃.disc.core u = Φ₃ (C₂.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₃.disc u, hCo₃_pt u.1, discCoreMap4D_eq_core C₂.disc u]
    have h12' : C₂.disc.core u₁ = C₂.disc.core u₂ := Φ₃.injective ((hpt u₁).symm.trans (h12.trans (hpt u₂)))
    exact hav_mov 1 v.1 v.2 ⟨C₂.disc.core u₁, ⟨(u₁, u₂), ⟨hne, h12'⟩, rfl⟩,
      (hpt u₁).symm.trans (hEq.trans (discCoreMap4D_eq_core S.Δ0.disc v).symm)⟩
  · intro u v₁ v₂ hne h12 hEq
    have hpt : Φ₃ (discCoreMap4D C₂.disc u.1) = C₃.disc.core u :=
      (hCo₃_pt u.1).symm.trans (discCoreMap4D_eq_core C₃.disc u)
    exact hav_stat u.1 u.2 ⟨(v₁, v₂), ⟨hne, h12⟩, (hpt.trans hEq).symm⟩

end Stage2DualPreclean

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_ambient_transverse_localize_4d
#print axioms Poincare4DModern.Core.p1bStep3_stage2Dual_preclean_cap_for_normalShift
