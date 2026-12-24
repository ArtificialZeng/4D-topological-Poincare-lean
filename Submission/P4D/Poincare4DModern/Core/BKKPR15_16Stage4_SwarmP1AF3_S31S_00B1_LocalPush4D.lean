import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01_SecondSphereFactory4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Dual Sphere (`S31S`) — Module 00B1: Open Framing & Local Push
(`BKKPR15_16Stage4_SwarmP1AF3_S31S_00B1_LocalPush4D`)

Self-contained geometric primitives for `S31S`:
1. `s31s_isOpen_cap_interior_framing` & `s31s_exists_sphere_normalShrink_in_open`: open interior
   framing of a `SmoothCap4D` and normal-fiber shrinking of any regular `CInfFramedSphere` into any
   open neighborhood of its core.
2. `s31sLocalScale1`, `s31sLocalChartPush`, `s31sLocalChartPush_continuousOn_Icc`,
   `s31sLocalChartPush_compact_avoids_closed`, and `s31s_exists_localScale1_cutoff_and_thresh`:
   locally cut-off first-factor push `Ψ_δ : SmoothDiffeo4D M` matching `v0Scale1 δ` on an open
   neighborhood of `v0ModelNeckAndSlab`, preserving `euc4SndCLM` and `‖·‖ ≤ ‖z‖` everywhere, and
   fixing an open neighborhood of any closed set `A_fix` disjoint from `v0ModelNeckAndSlab`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: Open Interior Framing & Sphere Normal-Fiber Shrinking -/

section S31SOpenFramingAndShrink

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The open interior `{‖p.1‖ < 1 ∧ ‖p.2‖ < 1}` of any `SmoothCap4D` framing is open in `M`. -/
theorem s31s_isOpen_cap_interior_framing
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b) :
    IsOpen (C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ < 1 ∧ ‖(p.2 : Euc 2)‖ < 1}) := by
  let U_int : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1}
  have hUint_open : IsOpen U_int :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hImg_eq : C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2)‖ < 1 ∧ ‖(p.2 : Euc 2)‖ < 1} =
      C.disc.extMap '' U_int := by
    ext y; constructor
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      refine ⟨handleToEuc4 p, ?_, C.disc.extMap_eq p⟩
      change ‖euc4FstCLM (euc2ProdToEuc4 (p.1.1, p.2.1))‖ < 1 ∧ ‖euc4SndCLM (euc2ProdToEuc4 (p.1.1, p.2.1))‖ < 1
      simpa [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using And.intro h1 h2
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      let p : StandardHandle :=
        (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h1.le⟩,
         ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr h2.le⟩)
      have hp_eq : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      refine ⟨p, ⟨h1, h2⟩, (C.disc.extMap_eq p).symm.trans (congrArg C.disc.extMap hp_eq)⟩
  rw [hImg_eq, isOpen_iff_mem_nhds]
  rintro y ⟨z₀, hz₀, rfl⟩
  let p₀ : StandardHandle :=
    (⟨euc4FstCLM z₀, mem_closedBall_zero_iff.mpr hz₀.1.le⟩,
     ⟨euc4SndCLM z₀, mem_closedBall_zero_iff.mpr hz₀.2.le⟩)
  have hp₀_eq : handleToEuc4 p₀ = z₀ := euc2ProdToEuc4_euc4ToEuc2Prod z₀
  let e := chartAt Euc4 (C.disc.extMap z₀)
  let g : Euc4 → Euc4 := e ∘ C.disc.extMap
  have hg_cd : ContDiffAt ℝ ∞ g z₀ := by
    have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (C.disc.extMap z₀) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    exact contMDiffAt_iff_contDiffAt.mp (he_sm.comp z₀ (C.disc.contMDiff_extMap z₀))
  have hbij : Function.Bijective (fderiv ℝ g z₀) := by
    change Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z₀) ∘ C.disc.extMap) z₀)
    rw [← hp₀_eq]; exact C.bij_fderiv p₀
  let L : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ g z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hL_eq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ g z₀ := ContinuousLinearMap.ext fun _ => rfl
  have hsfd : HasStrictFDerivAt g (L : Euc4 →L[ℝ] Euc4) z₀ := by
    rw [hL_eq]; exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
  let hLoc := hsfd.toOpenPartialHomeomorph g
  have hsrc : z₀ ∈ hLoc.source := hsfd.mem_toOpenPartialHomeomorph_source
  have hPre_open : IsOpen (C.disc.extMap ⁻¹' e.source) :=
    e.open_source.preimage C.disc.contMDiff_extMap.continuous
  let V : Set Euc4 := hLoc.source ∩ (U_int ∩ C.disc.extMap ⁻¹' e.source)
  have hV_open : IsOpen V := hLoc.open_source.inter (hUint_open.inter hPre_open)
  have hz₀_V : z₀ ∈ V := ⟨hsrc, hz₀, mem_chart_source Euc4 _⟩
  let W : Set Euc4 := hLoc.target ∩ hLoc.symm ⁻¹' V
  have hW_open : IsOpen W := hLoc.continuousOn_symm.isOpen_inter_preimage hLoc.open_target hV_open
  have hgy_W : e (C.disc.extMap z₀) ∈ W := by
    refine ⟨hLoc.map_source hsrc, ?_⟩
    change hLoc.symm (hLoc z₀) ∈ V
    rwa [hLoc.left_inv hsrc]
  have hN_open : IsOpen (e.source ∩ e ⁻¹' W) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hW_open
  refine Filter.mem_of_superset (hN_open.mem_nhds ⟨mem_chart_source Euc4 _, hgy_W⟩) ?_
  rintro y' ⟨hy'_src, hy'_W⟩
  let z' : Euc4 := hLoc.symm (e y')
  have hz'_V : z' ∈ V := hy'_W.2
  have hgz' : g z' = e y' := hLoc.right_inv hy'_W.1
  have hy'_eq : C.disc.extMap z' = y' := e.injOn hz'_V.2.2 hy'_src hgz'
  exact ⟨z', hz'_V.2.1, hy'_eq⟩

/-- Shrink the normal fibers of a regular `CInfFramedSphere` into any open neighborhood of its core. -/
theorem s31s_exists_sphere_normalShrink_in_open
    {K_obs : Set M} (S : CInfFramedSphere M K_obs)
    (hReg : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.framing (y, v)) ∘ sphereLocalFramedMap4D S y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1))))
    {U : Set M} (hU_open : IsOpen U) (hCore_sub : Set.range S.core ⊆ U) :
    ∃ S' : CInfFramedSphere M K_obs,
      (∀ q : SphereS2, S'.core q = S.core q) ∧
      (∀ q : SphereS2, S'.extMap (q.1, 0) = S.extMap (q.1, 0)) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (S'.framing (y, v)) ∘ sphereLocalFramedMap4D S' y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      Set.range S'.framing ⊆ U := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let hMap : ℝ × (SphereS2 × ClosedD2) → M := fun p => S.extMap (p.2.1.1, p.1 • p.2.2.1)
  have hMap_cont : Continuous hMap := S.contMDiff_extMap.continuous.comp
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  let Ω : Set (ℝ × (SphereS2 × ClosedD2)) := hMap ⁻¹' U
  have hΩ_open : IsOpen Ω := hU_open.preimage hMap_cont
  have hSlice : ({(0 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set (SphereS2 × ClosedD2)) ⊆ Ω := by
    rintro ⟨s, ⟨q, v⟩⟩ ⟨hs, _⟩
    rcases Set.mem_singleton_iff.mp hs with rfl
    change S.extMap (q.1, (0 : ℝ) • v.1) ∈ U
    rw [zero_smul, S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
    exact hCore_sub ⟨q, rfl⟩
  obtain ⟨U_s, V_qv, hUs_open, _, h0_Us, hUniv_V, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hΩ_open hSlice
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hUs_open 0 (h0_Us rfl)
  let s_v : ℝ := min 1 (ε / 2)
  have hsv_pos : 0 < s_v := lt_min zero_lt_one (half_pos hε)
  have hsv_le1 : s_v ≤ 1 := min_le_left _ _
  have hsv_Us : s_v ∈ U_s := hε_sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsv_pos]
    have : s_v ≤ ε / 2 := min_le_right _ _; linarith)
  obtain ⟨S', hS'_fr, hS'_reg⟩ := exists_regular_sphere_normal_reparam_M S
    (swarmNormalScale2D s_v hsv_pos) (swarmNormalScale2D_mapsTo_closedD2 hsv_pos hsv_le1) hReg
  have hS'_core (q : SphereS2) : S'.core q = S.core q := by
    change S'.framing (q, ⟨0, mem_closedBall_self zero_le_one⟩) = S.core q
    rw [hS'_fr]
    change S.framing (q, ⟨(swarmNormalScale2D s_v hsv_pos).toEquiv 0, _⟩) = S.core q
    simp [swarmNormalScale2D, smul_zero]; rfl
  refine ⟨S', hS'_core, fun q => (S'.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩).trans
      ((hS'_core q).trans (S.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩).symm), hS'_reg, ?_⟩
  rintro _ ⟨⟨q, v⟩, rfl⟩
  have hmem : (s_v, (q, v)) ∈ Ω := hProd (Set.mk_mem_prod hsv_Us (hUniv_V trivial))
  have hfr_eq : S'.framing (q, v) = S.extMap (q.1, s_v • v.1) := by
    rw [hS'_fr, ← S.extMap_eq]; rfl
  rw [hfr_eq]; exact hmem

end S31SOpenFramingAndShrink

/-! ## Section 2: Locally Supported First-Factor Push `s31sLocalScale1` / `s31sLocalChartPush` -/

section S31SLocalScale1Push

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

def s31sLocalScale1 (χ : Euc4 → ℝ) (δ : ℝ) (z : Euc4) : Euc4 :=
  z + δ • (χ z • v0Pert z)

lemma s31sLocalScale1_snd (χ : Euc4 → ℝ) (δ : ℝ) (z : Euc4) :
    euc4SndCLM (s31sLocalScale1 χ δ z) = euc4SndCLM z := by
  unfold s31sLocalScale1 v0Pert
  rw [map_add, map_smul, map_smul]
  have h0 : euc4SndCLM (euc2ProdToEuc4 ((-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z, 0)) = 0 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h0, smul_zero, smul_zero, add_zero]

lemma s31sLocalScale1_fst (χ : Euc4 → ℝ) (δ : ℝ) (z : Euc4) :
    euc4FstCLM (s31sLocalScale1 χ δ z) = (1 - δ * χ z * v0BumpSq (‖z‖ ^ 2)) • euc4FstCLM z := by
  unfold s31sLocalScale1 v0Pert
  rw [map_add, map_smul, map_smul]
  have h1 : euc4FstCLM (euc2ProdToEuc4 ((-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z, 0)) =
      (-(v0BumpSq (‖z‖ ^ 2))) • euc4FstCLM z := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [h1, smul_smul, smul_smul, sub_smul, one_smul]
  abel_nf; simp [mul_neg, neg_smul, mul_assoc]

lemma s31sLocalScale1_norm_le {χ : Euc4 → ℝ} (hχ : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : Euc4) :
    ‖s31sLocalScale1 χ δ z‖ ≤ ‖z‖ := by
  have hb := v0BumpSq_bounds (‖z‖ ^ 2)
  have hχz := hχ z
  have hprod0 : 0 ≤ δ * χ z * v0BumpSq (‖z‖ ^ 2) := mul_nonneg (mul_nonneg hδ0 hχz.1) hb.1
  have hprod1 : δ * χ z * v0BumpSq (‖z‖ ^ 2) ≤ 1 := by
    have : δ * χ z ≤ 1 := by nlinarith
    nlinarith
  have hc0 : 0 ≤ 1 - δ * χ z * v0BumpSq (‖z‖ ^ 2) := by linarith
  have hsq : ‖s31sLocalScale1 χ δ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [v0_euc4_norm_sq_split (s31sLocalScale1 χ δ z), v0_euc4_norm_sq_split z,
      s31sLocalScale1_fst, s31sLocalScale1_snd, norm_smul, Real.norm_of_nonneg hc0, mul_pow]
    have hc_sq : (1 - δ * χ z * v0BumpSq (‖z‖ ^ 2)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖euc4FstCLM z‖]
  nlinarith [norm_nonneg (s31sLocalScale1 χ δ z), norm_nonneg z]

def s31sLocalChartPush (C : SmoothChart4D M K) (χ : Euc4 → ℝ) (δ : ℝ) (x : M) : M :=
  if x ∈ C.imgOpenBall then C.scaledEmbed (s31sLocalScale1 χ δ (v0ChartUnscale C x)) else x

lemma s31sLocalChartPush_zero (C : SmoothChart4D M K) (χ : Euc4 → ℝ) (x : M) :
    s31sLocalChartPush C χ 0 x = x := by
  unfold s31sLocalChartPush
  split_ifs with hx
  · simp [s31sLocalScale1, v0Chart_scaledEmbed_unscale C hx]
  · rfl

lemma s31sLocalChartPush_scaledEmbed (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    (χ : Euc4 → ℝ) (δ : ℝ) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4) :
    s31sLocalChartPush C χ δ (C.scaledEmbed z) = C.scaledEmbed (s31sLocalScale1 χ δ z) := by
  have hx : C.scaledEmbed z ∈ C.imgOpenBall := by
    refine ⟨C.scaledAffine z, ?_, rfl⟩
    rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp hz, C.scale_pos]
  simp only [s31sLocalChartPush, hx, ↓reduceIte, v0ChartUnscale_scaledEmbed C hR.le hz]

lemma s31sLocalChartPush_eq_self_outside (C : SmoothChart4D M K) (χ : Euc4 → ℝ) (δ : ℝ)
    {x : M} (hx : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :
    s31sLocalChartPush C χ δ x = x := by
  unfold s31sLocalChartPush
  split_ifs with hmem
  · have hge : 3 ≤ ‖v0ChartUnscale C x‖ := by
      by_contra hlt
      exact hx ⟨v0ChartUnscale C x, mem_closedBall_zero_iff.mpr (not_le.mp hlt).le,
        v0Chart_scaledEmbed_unscale C hmem⟩
    rw [s31sLocalScale1, v0Pert_eq_zero_of_ge3 hge, smul_zero, smul_zero, add_zero,
      v0Chart_scaledEmbed_unscale C hmem]
  · rfl

lemma s31sLocalChartPush_continuousOn_Icc (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1) :
    ContinuousOn (fun p : ℝ × M => s31sLocalChartPush C χ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  intro ⟨δ, x⟩ ⟨hδ, _⟩
  have hK3_cl : IsClosed (C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3) :=
    ((isCompact_closedBall (0 : Euc4) 3).image_of_continuousOn
      (C.scaledEmbed_continuousOn (by nlinarith [C.scale_pos] : 3 * C.scale ≤ C.radius))).isClosed
  by_cases hx : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  · have hU_open : IsOpen (C.scaledEmbed '' Metric.ball (0 : Euc4) 4) :=
      v0Chart_isOpen_scaledEmbed_ball C (by norm_num) hR.le
    have hU_sub : C.scaledEmbed '' Metric.ball (0 : Euc4) 4 ⊆ C.imgOpenBall := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨C.scaledAffine z, ?_, rfl⟩
      rw [Metric.mem_ball, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos]
    have hUn_cont : ContinuousAt (v0ChartUnscale C) x := by
      have hxs : x ∈ C.e.source := by
        rcases hU_sub hx with ⟨y, hy, rfl⟩
        exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall hy))
      exact ((C.e.continuousOn_toFun.continuousAt (C.e.open_source.mem_nhds hxs)).sub
        continuousAt_const).const_smul C.scale⁻¹
    have hz_mem : v0ChartUnscale C x ∈ Metric.ball (0 : Euc4) 4 := by
      rcases hx with ⟨z, hz, rfl⟩
      rwa [v0ChartUnscale_scaledEmbed C hR.le (Metric.ball_subset_closedBall hz)]
    have hz_scaled_mem : s31sLocalScale1 χ δ (v0ChartUnscale C x) ∈ Metric.ball (0 : Euc4) 4 := by
      rw [mem_ball_zero_iff]
      exact (s31sLocalScale1_norm_le hχ_bd hδ.1 hδ.2 _).trans_lt (mem_ball_zero_iff.mp hz_mem)
    have hsc_cd : ContDiff ℝ ∞ (fun q : ℝ × Euc4 => s31sLocalScale1 χ q.1 q.2) :=
      contDiff_snd.add (contDiff_fst.smul ((hχ_cd.comp contDiff_snd).smul (contDiff_v0Pert.comp contDiff_snd)))
    have h1 : ContinuousAt (fun p : ℝ × M => s31sLocalScale1 χ p.1 (v0ChartUnscale C p.2)) (δ, x) :=
      ContinuousAt.comp (g := fun q : ℝ × Euc4 => s31sLocalScale1 χ q.1 q.2)
        (f := fun p : ℝ × M => (p.1, v0ChartUnscale C p.2))
        (hsc_cd.continuous.continuousAt (x := (δ, v0ChartUnscale C x)))
        (continuousAt_fst.prodMk (ContinuousAt.comp (g := v0ChartUnscale C) (f := Prod.snd) hUn_cont continuousAt_snd))
    have hse_at : ContinuousAt C.scaledEmbed (s31sLocalScale1 χ δ (v0ChartUnscale C x)) :=
      (C.scaledEmbed_continuousOn hR.le).continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz_scaled_mem) Metric.ball_subset_closedBall)
    have hF_cont : ContinuousAt (fun p : ℝ × M =>
        C.scaledEmbed (s31sLocalScale1 χ p.1 (v0ChartUnscale C p.2))) (δ, x) :=
      ContinuousAt.comp (g := C.scaledEmbed)
        (f := fun p : ℝ × M => s31sLocalScale1 χ p.1 (v0ChartUnscale C p.2)) hse_at h1
    refine (hF_cont.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_univ.prod hU_open).mem_nhds ⟨trivial, hx⟩] with p hp
    simp only [s31sLocalChartPush, hU_sub hp.2, ↓reduceIte]
  · refine (continuousAt_snd.congr ?_).continuousWithinAt
    have hnx : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
      hx ((Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4))) h3)
    filter_upwards [(isOpen_univ.prod hK3_cl.isOpen_compl).mem_nhds ⟨trivial, hnx⟩] with p hp
    exact (s31sLocalChartPush_eq_self_outside C χ p.1 hp.2).symm

lemma s31sLocalChartPush_compact_avoids_closed (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {χ : Euc4 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bd : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1)
    {A Z : Set M} (hA_cpt : IsCompact A) (hZ_cl : IsClosed Z) (hDisj : Disjoint A Z) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₁ → Disjoint (s31sLocalChartPush C χ δ '' A) Z := by
  let S : Set (ℝ × M) := {p ∈ Set.Icc (0 : ℝ) 1 ×ˢ A | s31sLocalChartPush C χ p.1 p.2 ∈ Z}
  have hS_cpt : IsCompact S := by
    have hcont : ContinuousOn (fun p : ℝ × M => s31sLocalChartPush C χ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ A) :=
      (s31sLocalChartPush_continuousOn_Icc C hR hχ_cd hχ_bd).mono (Set.prod_mono Subset.rfl (subset_univ _))
    exact (isCompact_Icc.prod hA_cpt).of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed (isClosed_Icc.prod hA_cpt.isClosed) hZ_cl) (fun _ hp => hp.1)
  by_cases hne : S.Nonempty
  · obtain ⟨pmin, hpmin, hmin⟩ := hS_cpt.exists_isMinOn hne continuous_fst.continuousOn
    have hp_pos : 0 < pmin.1 := lt_of_le_of_ne hpmin.1.1.1 fun h0 =>
      Set.disjoint_left.mp hDisj hpmin.1.2 (by have := hpmin.2; rwa [← h0, s31sLocalChartPush_zero] at this)
    refine ⟨min 1 (pmin.1 / 2), lt_min zero_lt_one (half_pos hp_pos), min_le_left _ _, fun δ hδ0 hδle => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨a, haA, rfl⟩ hZ
    have hle := hmin (show (δ, a) ∈ S from ⟨⟨⟨hδ0, hδle.trans (min_le_left _ _)⟩, haA⟩, hZ⟩)
    exact not_lt_of_ge hle (lt_of_le_of_lt (hδle.trans (min_le_right _ _)) (by linarith))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, le_rfl, fun δ hδ0 hδ1 => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨a, haA, rfl⟩ hZ
    have hm : (δ, a) ∈ S := ⟨⟨⟨hδ0, hδ1⟩, haA⟩, hZ⟩; rw [hne] at hm; exact hm

lemma s31s_v0ModelNeckAndSlab_isCompact : IsCompact v0ModelNeckAndSlab := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hN_cpt : IsCompact v0ModelExactNeck := by
    have hcl : IsClosed swarmContractionNeck :=
      isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs) continuous_const
    have hcont : Continuous (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const)
    exact hcl.isCompact.image hcont
  have hS_cpt : IsCompact v0ModelOuterSlab := by
    have hcl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
    exact hcl.isCompact.image swarmModelMeridianB.framing.continuous
  exact hN_cpt.union hS_cpt

/-- **Locally Supported First-Factor Push (`s31s_exists_localScale1_cutoff_and_thresh`)**:
Given closed `A_fix ⊆ Euc4` disjoint from `v0ModelNeckAndSlab`, constructs `χ_NS`, open neighborhoods
`U_NS ⊇ v0ModelNeckAndSlab` (`χ_NS = 1`) and `U_fix ⊇ A_fix` (`χ_NS = 0`), and `δ_loc ∈ (0, 1/64]`
so `s31sLocalScale1 χ_NS δ` lifts through `C` to a global `SmoothDiffeo4D M` matching `v0Scale1 δ`
on `C.scaledEmbed '' U_NS` and fixing `C.scaledEmbed '' U_fix ∪ (C.scaledEmbed '' closedBall 0 3)ᶜ`! -/
theorem s31s_exists_localScale1_cutoff_and_thresh
    (A_fix : Set Euc4) (hA_cl : IsClosed A_fix)
    (hDisj : Disjoint v0ModelNeckAndSlab A_fix) :
    ∃ (χ_NS : Euc4 → ℝ) (U_NS U_fix : Set Euc4) (δ_loc : ℝ),
      ContDiff ℝ ∞ χ_NS ∧ (∀ z, 0 ≤ χ_NS z ∧ χ_NS z ≤ 1) ∧
      IsOpen U_NS ∧ v0ModelNeckAndSlab ⊆ U_NS ∧ (∀ z ∈ U_NS, χ_NS z = 1) ∧
      IsOpen U_fix ∧ A_fix ⊆ U_fix ∧ (∀ z ∈ U_fix, χ_NS z = 0) ∧
      (∀ z : Euc4, 5 / 2 ≤ ‖z‖ → χ_NS z = 0) ∧
      0 < δ_loc ∧ δ_loc ≤ 1 / 64 ∧
      (∀ (C : SmoothChart4D M K) (_hR : 4 * C.scale < C.radius) (δ : ℝ),
        0 ≤ δ → δ ≤ δ_loc →
        ∃ Ψ : SmoothDiffeo4D M,
          (∀ x : M, Ψ x = s31sLocalChartPush C χ_NS δ x) ∧
          (∀ z ∈ U_NS, z ∈ Metric.closedBall (0 : Euc4) 4 →
            Ψ (C.scaledEmbed z) = C.scaledEmbed (v0Scale1 δ z)) ∧
          (∀ z ∈ U_fix, z ∈ Metric.closedBall (0 : Euc4) 4 →
            Ψ (C.scaledEmbed z) = C.scaledEmbed z) ∧
          (∀ x : M, x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 → Ψ x = x) ∧
          (∀ x ∈ C.imgBall, Ψ x ∈ C.imgBall)) := by
  classical
  have hBall_ex : ∀ z : v0ModelNeckAndSlab, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.closedBall z.1 (2 * ρ) ⊆ A_fixᶜ ∩ Metric.ball (0 : Euc4) (5 / 2) := fun z => by
    have hz_open : IsOpen (A_fixᶜ ∩ Metric.ball (0 : Euc4) (5 / 2)) :=
      hA_cl.isOpen_compl.inter Metric.isOpen_ball
    have hz_mem : z.1 ∈ A_fixᶜ ∩ Metric.ball (0 : Euc4) (5 / 2) :=
      ⟨Set.disjoint_left.mp hDisj z.2,
       Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 5 / 2) (v0ModelNeckAndSlab_subset_ball2 z.2)⟩
    obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hz_open z.1 hz_mem
    exact ⟨r / 3, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hr_sub⟩
  choose ρ hρ0 hρ_sub using hBall_ex
  obtain ⟨s, hs⟩ := s31s_v0ModelNeckAndSlab_isCompact.elim_finite_subcover
    (fun z : v0ModelNeckAndSlab => Metric.ball z.1 (ρ z))
    (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ0 _)⟩)
  let ψ (z : v0ModelNeckAndSlab) (w : Euc4) : ℝ :=
    Real.smoothTransition ((4 * (ρ z) ^ 2 - ‖w - z.1‖ ^ 2) / (3 * (ρ z) ^ 2))
  have hψ_cd (z : v0ModelNeckAndSlab) : ContDiff ℝ ∞ (ψ z) := by
    have hnsq : ContDiff ℝ ∞ (fun w : Euc4 => ‖w - z.1‖ ^ 2) :=
      contDiff_norm_sq_euc4.comp (contDiff_id.sub contDiff_const)
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq).div_const _)
  have hψ_bd (z : v0ModelNeckAndSlab) (w : Euc4) : 0 ≤ ψ z w ∧ ψ z w ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let χ_NS : Euc4 → ℝ := fun w => 1 - ∏ z ∈ s, (1 - ψ z w)
  have hχ_cd : ContDiff ℝ ∞ χ_NS := by
    have hprod : ∀ t : Finset v0ModelNeckAndSlab, ContDiff ℝ ∞ (fun w : Euc4 => ∏ z ∈ t, (1 - ψ z w)) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc4 => (1 : ℝ)))
      | insert a t' ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (contDiff_const.sub (hψ_cd a)).mul ih
    exact contDiff_const.sub (hprod s)
  have hχ_bd (w : Euc4) : 0 ≤ χ_NS w ∧ χ_NS w ≤ 1 := by
    have hprod_bd : ∀ t : Finset v0ModelNeckAndSlab,
        0 ≤ ∏ z ∈ t, (1 - ψ z w) ∧ ∏ z ∈ t, (1 - ψ z w) ≤ 1 := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t' ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 := (hψ_bd a w).1; have ha1 := (hψ_bd a w).2
        exact ⟨mul_nonneg (by linarith) ih.1, by nlinarith⟩
    exact ⟨by dsimp only [χ_NS]; linarith [(hprod_bd s).2], by dsimp only [χ_NS]; linarith [(hprod_bd s).1]⟩
  let U_NS : Set Euc4 := ⋃ z ∈ s, Metric.ball z.1 (ρ z)
  let K_supp : Set Euc4 := ⋃ z ∈ s, Metric.closedBall z.1 (2 * ρ z)
  let U_fix : Set Euc4 := K_suppᶜ
  have hUNS_open : IsOpen U_NS := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hUfix_open : IsOpen U_fix := (isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall).isOpen_compl
  have hχ_one : ∀ w ∈ U_NS, χ_NS w = 1 := fun w hw => by
    rcases Set.mem_iUnion₂.mp hw with ⟨z, hzs, hwb⟩
    have hlt : ‖w - z.1‖ < ρ z := by simpa [Metric.mem_ball, dist_eq_norm] using hwb
    have hψ1 : ψ z w = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos (hρ0 z)))]
      nlinarith [norm_nonneg (w - z.1), hρ0 z])
    have hprod0 : ∏ z' ∈ s, (1 - ψ z' w) = 0 := Finset.prod_eq_zero hzs (by rw [hψ1, sub_self])
    simp [χ_NS, hprod0]
  have hχ_zero_Ufix : ∀ w ∈ U_fix, χ_NS w = 0 := fun w hw => by
    have hprod1 : ∏ z' ∈ s, (1 - ψ z' w) = 1 := Finset.prod_eq_one fun z' hz' => by
      have hgt : 2 * ρ z' < ‖w - z'.1‖ := by
        have hnot : w ∉ Metric.closedBall z'.1 (2 * ρ z') := fun hm => hw (Set.mem_iUnion₂.mpr ⟨z', hz', hm⟩)
        simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
      have hψ0 : ψ z' w = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [norm_nonneg (w - z'.1), hρ0 z']) (by positivity))
      rw [hψ0, sub_zero]
    simp [χ_NS, hprod1]
  have hA_sub_Ufix : A_fix ⊆ U_fix := fun w hw hK => by
    rcases Set.mem_iUnion₂.mp hK with ⟨z, _, hwb⟩; exact (hρ_sub z hwb).1 hw
  have hχ_zero_out : ∀ w : Euc4, 5 / 2 ≤ ‖w‖ → χ_NS w = 0 := fun w hw =>
    hχ_zero_Ufix w fun hK => by
      rcases Set.mem_iUnion₂.mp hK with ⟨z, _, hwb⟩
      linarith [mem_ball_zero_iff.mp (hρ_sub z hwb).2]
  let f_pert : Euc4 → Euc4 := fun w => χ_NS w • v0Pert w
  have hf_cd : ContDiff ℝ ∞ f_pert := hχ_cd.smul contDiff_v0Pert
  have hf_zero3 (w : Euc4) (hw : 3 ≤ ‖w‖) : f_pert w = 0 := by
    simp [f_pert, v0Pert_eq_zero_of_ge3 hw]
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall (0 : Euc4) 3).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) (hf_cd.continuous_fderiv (by simp)).norm.continuousOn
  let L : ℝ := max 1 ‖fderiv ℝ f_pert zmax‖
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (w : Euc4) : ‖fderiv ℝ f_pert w‖ ≤ L := by
    by_cases hw : ‖w‖ ≤ 3
    · exact (hzmax (mem_closedBall_zero_iff.mpr hw)).trans (le_max_right _ _)
    · have hev : f_pert =ᶠ[𝓝 w] fun _ => (0 : Euc4) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hw)] with y hy
        exact hf_zero3 y hy.le
      rw [hev.fderiv_eq, fderiv_fun_const]; simp [hL0.le]
  let δ_loc : ℝ := min (1 / 64) (1 / (2 * L))
  refine ⟨χ_NS, U_NS, U_fix, δ_loc, hχ_cd, hχ_bd, hUNS_open, hs, hχ_one, hUfix_open, hA_sub_Ufix,
    hχ_zero_Ufix, hχ_zero_out, lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun C hR δ hδ0 hδle => ?_⟩
  have hδ1 : δ ≤ 1 := hδle.trans ((min_le_left _ _).trans (by norm_num))
  have hpert_bd (w : Euc4) : ‖fderiv ℝ (fun y => δ • f_pert y) w‖ ≤ 1 / 2 := by
    rw [fderiv_fun_const_smul (hf_cd.differentiable (by simp) w), norm_smul, Real.norm_of_nonneg hδ0]
    have h1 : δ ≤ 1 / (2 * L) := hδle.trans (min_le_right _ _)
    have h2 : δ * L ≤ 1 / 2 := by
      calc δ * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right h1 hL0.le
      _ = 1 / 2 := by field_simp [hL0.ne']
    exact (mul_le_mul_of_nonneg_left (hbound w) hδ0).trans h2
  let ψ_d : SmoothEucDiffeo 4 := banachContractionDiffeoEuc (fun y => δ • f_pert y) (hf_cd.const_smul δ) hpert_bd
  let ch := OpenChart4D_A4.ofSmoothChart4D C hR
  obtain ⟨Ψ, hΨ_K, hΨ_out, _⟩ := SwarmV5.exists_smoothDiffeo4D_of_compact_supported (Φ := C.scaledEmbed)
    Metric.isOpen_ball Metric.isOpen_ball (isCompact_closedBall (0 : Euc4) (7 / 2))
    Metric.ball_subset_closedBall (Metric.closedBall_subset_ball (by norm_num))
    ch.smooth_on ch.regular ((C.scaledEmbed_injOn hR.le).mono Metric.ball_subset_closedBall) ψ_d
    (fun z hz => by
      change z + δ • f_pert z = z
      have hge : (7 / 2 : ℝ) ≤ ‖z‖ := le_of_not_gt (by simpa [mem_ball_zero_iff] using hz)
      rw [hf_zero3 z (by linarith), smul_zero, add_zero])
  have hΨ_eq (x : M) : Ψ x = s31sLocalChartPush C χ_NS δ x := by
    by_cases hx : x ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) (7 / 2)
    · rcases hx with ⟨z, hz, rfl⟩
      have hzK : z ∈ Metric.closedBall (0 : Euc4) (7 / 2) := Metric.ball_subset_closedBall hz
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.closedBall_subset_closedBall (by norm_num) hzK
      rw [hΨ_K z hzK, s31sLocalChartPush_scaledEmbed C hR χ_NS δ hz4]; rfl
    · have hx3 : x ∉ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3 := fun h3 =>
        hx (Set.image_mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 7 / 2)) h3)
      rw [hΨ_out x hx, s31sLocalChartPush_eq_self_outside C χ_NS δ hx3]
  refine ⟨Ψ, hΨ_eq,
    fun z hzU hz4 => by
      rw [hΨ_eq, s31sLocalChartPush_scaledEmbed C hR χ_NS δ hz4]
      simp [s31sLocalScale1, v0Scale1, hχ_one z hzU],
    fun z hzU hz4 => by
      rw [hΨ_eq, s31sLocalChartPush_scaledEmbed C hR χ_NS δ hz4]
      simp [s31sLocalScale1, hχ_zero_Ufix z hzU],
    fun x hx => by rw [hΨ_eq, s31sLocalChartPush_eq_self_outside C χ_NS δ hx],
    fun x hx => ?_⟩
  by_cases h3 : x ∈ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 3
  · rcases h3 with ⟨z, hz, rfl⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := Metric.closedBall_subset_closedBall (by norm_num) hz
    rw [hΨ_eq, s31sLocalChartPush_scaledEmbed C hR χ_NS δ hz4]
    exact C.scaledEmbed_subset_imgBall hR.le
      ⟨_, mem_closedBall_zero_iff.mpr ((s31sLocalScale1_norm_le hχ_bd hδ0 hδ1 z).trans (mem_closedBall_zero_iff.mp hz4)), rfl⟩
  · rwa [hΨ_eq, s31sLocalChartPush_eq_self_outside C χ_NS δ h3]

end S31SLocalScale1Push

#print axioms s31s_isOpen_cap_interior_framing
#print axioms s31s_exists_sphere_normalShrink_in_open
#print axioms s31sLocalChartPush_continuousOn_Icc
#print axioms s31sLocalChartPush_compact_avoids_closed
#print axioms s31s_exists_localScale1_cutoff_and_thresh

end Poincare4DModern.Core
