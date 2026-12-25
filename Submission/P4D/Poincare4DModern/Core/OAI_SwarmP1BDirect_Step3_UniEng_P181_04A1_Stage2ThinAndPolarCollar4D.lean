import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_PolarInvGlue4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_GenPosHitPatches4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A1:
# Stage-2 Dual-Sphere `F_patch` Thinning & Balanced Polar-Collar → Exact-Collar Gluing
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1_Stage2ThinAndPolarCollar4D`)

Provides two clean, interface-independent building blocks for Phase A of BKKPR Prop. 18.1 Step 1:
1. **`p1bStep3_uniEng_stage2DualSphere_thinFpatch`** &
   **`p1bStep3_uniEng_stage2DualSphere_avoid_r2Tori`**:
   Normal-thins `S.F_patch` of any `S : P1BStep3Stage2DualSphere T6 dec i₁` via `scaleV4D ρ` so
   `S'.closedCarrier` avoids ALL handle tori `T6.Φ '' (dec.r₂ i₁).surface.chart '' (torusInclusion p '' puncturedTorus × {0})`,
   while keeping `S'.closedCarrier ⊆ S.closedCarrier`, `S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier`,
   and `S'.Δ0 = S.Δ0`, `S'.M0 = S.M0`, `S'.V_seam = S.V_seam` identically!
2. **`p1bStep3_uniEng_polarCollar_cap_to_exactCollar`**:
   Glues an explicit closed-form radial-normal right inverse `Q` onto ANY balanced, self-transverse,
   finite-DP, triple-free `C_bal : SmoothCap4D b_pol` whose outer collar `{r_col ≤ ‖p.1‖}` matches
   `Φ ∘ g.chart ∘ p1bStep3_polarCollarMap η ρ_base sgn ∘ scaleV4D ρ_thin` (for arbitrary `|sgn| = 1`
   and `ρ_thin ∈ (0, 1]`), returning `C_exact : CInfFramedDisc b_exact` with exact collar germ
   `(Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (C_exact.extMap ∘ complexTwoToEuc4CLE_A8)`,
   regularity `h_reg`, `h_dp_open`, `h_dp_transv`, `h_no_triple`, and **`discSelfInterSignSum = 0`**
   — ready to feed directly into compiled `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D
open private sub1E_clamp2D sub1E_clamp2D_norm_lt_one sub1E_clamp2D_zero sub1E_clamp2D_eq_self
  sub1E_clamp2D_inj sub1E_clamp2D_contDiff sub1E_clamp4D sub1E_clamp4D_contDiff
  sub1E_clamp4D_euc2Prod sub1E_clamp4D_bij_fderiv from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D

/-! ## Section 1 — Normal Thinning of `P1BStep3Stage2DualSphere.F_patch` Off All `r₂` Handle Tori -/

section Stage2DualSphereThinFpatch

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Normal-thins `S.F_patch` via `scaleV4D ρ` so `range S'.F_patch.framing` avoids any closed set
`K_avoid` disjoint from `range S.F_patch.core`, keeping `S'.closedCarrier ⊆ S.closedCarrier`,
`S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier`, and `Δ0, M0, V_seam, z_patch, core` identical! -/
theorem p1bStep3_uniEng_stage2DualSphere_thinFpatch
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hCore_disj : Disjoint (range S.F_patch.core) K_avoid) :
    ∃ S' : P1BStep3Stage2DualSphere T6 dec i₁,
      S'.b_m = S.b_m ∧
      HEq S'.Δ0 S.Δ0 ∧
      HEq S'.M0 S.M0 ∧
      S'.V_seam = S.V_seam ∧
      S'.z_patch = S.z_patch ∧
      (∀ u : ClosedD2, S'.F_patch.core u = S.F_patch.core u) ∧
      discCoreMap4D S'.F_patch = discCoreMap4D S.F_patch ∧
      S'.closedCarrier ⊆ S.closedCarrier ∧
      S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier ∧
      Disjoint (range S'.F_patch.framing) K_avoid := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let D2_4 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hD2_cpt : IsCompact D2_4 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hD2_pre : D2_4 ⊆ S.F_patch.extMap ⁻¹' K_avoidᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hmem : S.F_patch.extMap (euc2ProdToEuc4 (u, 0)) ∈ range S.F_patch.core :=
      ⟨⟨u, hu⟩, (S.F_patch.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
    exact Set.disjoint_left.mp hCore_disj hmem
  obtain ⟨η, hη_pos, hη_sub⟩ := hD2_cpt.exists_thickening_subset_open
    (hK_cl.isOpen_compl.preimage S.F_patch.contMDiff_extMap.continuous) hD2_pre
  let ρ : ℝ := min 1 (η / 2)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (half_pos hη_pos)
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  let Eρ : Euc4 → M := S.F_patch.extMap ∘ scaleV4D ρ
  have hEρ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Eρ :=
    S.F_patch.contMDiff_extMap.comp (contDiff_scaleV4D ρ).contMDiff
  let shrinkH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hsh_inj : Injective shrinkH := fun p q hEq => by
    have hpair := Prod.mk.inj hEq
    have h2 : ρ • p.2.1 = ρ • q.2.1 := congrArg Subtype.val hpair.2
    exact Prod.ext hpair.1 (Subtype.ext (smul_right_injective Euc2 hρ_pos.ne' h2))
  have hsh_eq (p : StandardHandle) : scaleV4D ρ (handleToEuc4 p) = handleToEuc4 (shrinkH p) := by
    unfold scaleV4D handleToEuc4 shrinkH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEρ_eq_fr (p : StandardHandle) : Eρ (handleToEuc4 p) = S.F_patch.framing (shrinkH p) := by
    change S.F_patch.extMap (scaleV4D ρ (handleToEuc4 p)) = _
    rw [hsh_eq p, S.F_patch.extMap_eq]
  have hEρ_inj : Injective (fun p : StandardHandle => Eρ (handleToEuc4 p)) := fun p q hEq => by
    change Eρ (handleToEuc4 p) = Eρ (handleToEuc4 q) at hEq
    rw [hEρ_eq_fr p, hEρ_eq_fr q] at hEq
    exact hsh_inj (S.F_inj hEq)
  have hEρ_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ (handleToEuc4 p)) ∘ Eρ) (handleToEuc4 p)) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (S.F_patch.extMap (scaleV4D ρ (handleToEuc4 p))) ∘ S.F_patch.extMap)
        (scaleV4D ρ (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        S.F_patch.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) ((contDiff_scaleV4D ρ).differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.F_patch.extMap (scaleV4D ρ (handleToEuc4 p))) ∘
      S.F_patch.extMap) ∘ scaleV4D ρ) (handleToEuc4 p))
    rw [hch.fderiv, hsh_eq p]
    exact (S.F_bij (shrinkH p)).comp (scaleV4D_bijective_fderiv hρ_pos.ne' (handleToEuc4 p))
  have hBdy_inj : Injective (fun p : attachingRegion => Eρ (handleToEuc4 p.1)) := fun p q hEq =>
    Subtype.ext (hEρ_inj hEq)
  have hEρ_sub : ∀ p : StandardHandle, Eρ (handleToEuc4 p) ∈ range S.F_patch.framing := fun p =>
    ⟨shrinkH p, (hEρ_eq_fr p).symm⟩
  let b_F' : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := (hEρ_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp
        continuous_subtype_val)).isClosedEmbedding hBdy_inj |>.isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hK =>
        Set.disjoint_left.mp S.F_patch.disjoint_K (hp ▸ hEρ_sub p.1) hK }
  let F_patch' : CInfFramedDisc b_F' :=
    cinfFramedDisc_of_global_smooth_l4 b_F' Eρ hEρ_cd (fun _ => rfl)
      (Set.disjoint_left.mpr fun _ ⟨z, ⟨p, _, hp⟩, hz⟩ hK => by
        subst hz; subst hp; exact Set.disjoint_left.mp S.F_patch.disjoint_K (hEρ_sub p) hK)
      hEρ_bij
  have hFr_sub : range F_patch'.framing ⊆ range S.F_patch.framing := by
    rintro _ ⟨p, rfl⟩; exact hEρ_sub p
  have hFr_disj_K : Disjoint (range F_patch'.framing) K_avoid := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩
    change S.F_patch.extMap (scaleV4D ρ (handleToEuc4 p)) ∉ K_avoid
    apply hη_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩
    rw [show scaleV4D ρ (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, ρ • p.2.1) by
      unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
    rw [dist_eq_norm, show euc2ProdToEuc4 (p.1.1, ρ • p.2.1) - euc2ProdToEuc4 (p.1.1, 0) =
      euc2ProdToEuc4 ((0 : Euc2), ρ • p.2.1) by ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
    have hnorm_eq : ‖euc2ProdToEuc4 ((0 : Euc2), ρ • p.2.1)‖ = ‖ρ • p.2.1‖ := by
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc2), ρ • p.2.1)‖ ^ 2 = ‖ρ • p.2.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc2), ρ • p.2.1)), norm_nonneg (ρ • p.2.1)]
    rw [hnorm_eq, norm_smul, Real.norm_of_nonneg hρ_pos.le]
    have hp2 : ‖(p.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have hρ_half : ρ ≤ η / 2 := min_le_right _ _
    nlinarith
  have hFcm : discCoreMap4D F_patch' = discCoreMap4D S.F_patch := by
    funext u; change S.F_patch.extMap (scaleV4D ρ (euc2ProdToEuc4 (u, 0))) = S.F_patch.extMap (euc2ProdToEuc4 (u, 0))
    congr 1; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hFcore_eq : ∀ u : ClosedD2, F_patch'.core u = S.F_patch.core u := fun u => by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hFcm]
  let S' : P1BStep3Stage2DualSphere T6 dec i₁ :=
    { b_F := b_F'
      F_patch := F_patch'
      z_patch := S.z_patch
      b_m := S.b_m
      Δ0 := S.Δ0
      M0 := S.M0
      V_seam := S.V_seam
      x_end := S.x_end
      r_hit := S.r_hit
      r_z := S.r_z
      x_safe := S.x_safe
      F_inj := hEρ_inj
      F_bij := hEρ_bij
      F_range_sub := hFr_sub.trans S.F_range_sub
      F_disj_other_base := S.F_disj_other_base.mono_left hFr_sub
      z_cont := S.z_cont
      z_inj := S.z_inj
      z_open_img := S.z_open_img
      z_props := fun x => by rw [hFcore_eq x]; exact S.z_props x
      M_clV_sub_W := S.M_clV_sub_W
      V_seam_open := S.V_seam_open
      V_seam_bdy := S.V_seam_bdy
      V_seam_cpt_cl := S.V_seam_cpt_cl
      V_seam_cl_obs := S.V_seam_cl_obs
      M0_inj := S.M0_inj
      Δ_open_disj_M := S.Δ_open_disj_M
      Δ_sign := S.Δ_sign
      Δ_fin := S.Δ_fin
      Δ_nt := S.Δ_nt
      Δ_bal := S.Δ_bal
      Δ_obs := S.Δ_obs
      Δ_clV_disj_base := S.Δ_clV_disj_base
      M_col_disj_base := S.M_col_disj_base
      hr_hit := S.hr_hit
      hr_z := S.hr_z
      x_end_open := S.x_end_open
      M_hit_eq := by rw [hFcm]; exact S.M_hit_eq
      M_hit_transv := by rw [hFcm]; exact S.M_hit_transv
      M_hit_uniq := fun w u hEq => S.M_hit_uniq w u (hEq.trans (hFcore_eq u))
      M_base_loc := fun p hp => by
        obtain ⟨u, hu, hEq⟩ := S.M_base_loc p hp
        exact ⟨u, hu, (hFcore_eq u).trans hEq⟩
      z_ball_sub := S.z_ball_sub
      z_ball_cover := S.z_ball_cover
      hx_safe_open := S.hx_safe_open
      hx_safe_out := S.hx_safe_out }
  refine ⟨S', rfl, HEq.rfl, HEq.rfl, rfl, rfl, hFcore_eq, hFcm, ?_, ?_, hFr_disj_K⟩
  · exact union_subset_union_right _ hFr_sub
  · exact union_subset_union_right _ hFr_sub

/-- Corollary: Normal-thins `S.F_patch` so ALL of `S'.closedCarrier` is 100% disjoint from EVERY
handle torus core `(diskInTorus '' ball 0 (4/3))ᶜ` of `(dec.r₂ i₁).surface`, which in particular
contains EVERY `(dec.r₂ i₁).outletCircle i₂`! -/
theorem p1bStep3_uniEng_stage2DualSphere_avoid_r2Tori
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    let K_tori : Set M :=
      ⋃ p ∈ (dec.r₂ i₁).surface.sites.sites,
        T6.Φ '' ((dec.r₂ i₁).surface.chart ''
          (((dec.r₂ i₁).surface.sites.torusInclusion p '' (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ)))
    ∃ S' : P1BStep3Stage2DualSphere T6 dec i₁,
      S'.closedCarrier ⊆ S.closedCarrier ∧
      S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier ∧
      Disjoint S'.closedCarrier K_tori ∧
      (∀ i₂ : (dec.r₂ i₁).Outlet, T6.Φ '' ((dec.r₂ i₁).outletCircle i₂).support ⊆ K_tori) := by
  classical
  intro K_tori
  let r₂ := dec.r₂ i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W := (r₂.body.trans (Tower.stage (dec.h₂ i₁))).trans hs₂
  let T_core : Set twoTorus := (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ
  have hTcore_sub_pt : T_core ⊆ puncturedTorus :=
    compl_subset_compl.mpr (image_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3)))
  have hTcore_cpt : IsCompact T_core :=
    ((diffeoOn_diskInTorus.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).image
      isOpen_ball).isClosed_compl.isCompact
  have hKtor_sub_r2 : ∀ p ∈ r₂.surface.sites.sites,
      r₂.surface.chart '' ((r₂.surface.sites.torusInclusion p '' T_core) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
        r₂.surface.image := by
    rintro p hp _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨r₂.surface.sites.torusInclusion p t, r₂.surface.sites.torus_mem_surface hp t (hTcore_sub_pt ht), rfl⟩
  have hKtori_cl : IsClosed K_tori := by
    refine (r₂.surface.sites.finite.isCompact_biUnion fun p hp => ?_).isClosed
    have hc1 : IsCompact (r₂.surface.sites.torusInclusion p '' T_core) :=
      hTcore_cpt.image_of_continuousOn
        ((r₂.surface.sites.diffeoOn_torusInclusion hp).cont.mono (hTcore_sub_pt.trans puncturedTorus_subset_chart))
    have hc2 : IsCompact (r₂.surface.chart ''
        ((r₂.surface.sites.torusInclusion p '' T_core) ×ˢ ({(0 : ℂ)} : Set ℂ))) :=
      (hc1.prod isCompact_singleton).image_of_continuousOn
        (r₂.surface.diffeoOn.cont.mono fun ⟨s, w⟩ ⟨⟨t, ht, hst⟩, hw⟩ =>
          ⟨hst ▸ r₂.surface.sites.torus_mem_surface hp t (hTcore_sub_pt ht), hw⟩)
    exact hc2.image_of_continuousOn (T6.smooth.continuousOn.mono ((hKtor_sub_r2 p hp).trans hr₂_W))
  have hCore_disj : Disjoint (range S.F_patch.core) K_tori := by
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
    rcases mem_iUnion₂.mp hmem with ⟨p, hp, _, ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩, hEq⟩
    have hw0 : w = 0 := hw; subst hw0
    have hzp := S.z_props u
    rw [hzp.2] at hEq
    have hz_src : S.z_patch u ∈ r₂.surface.sites.planeChartSource := by
      rw [HandleSites.planeChartSource, r₂.surface.sites.remainingPlane_iff]
      intro q hq hm
      exact r₂.surface.sites.remainingPlane_iff.mp hzp.1.2 q hq
        (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
    have hz_surf : r₂.surface.sites.planeInclusion (S.z_patch u) ∈ r₂.surface.sites.surface :=
      (r₂.surface.sites.planeInclusion_mem_surface_iff hz_src).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hzp.1.1).le)
    have h1 : r₂.surface.parametrization (r₂.surface.sites.planeInclusion (S.z_patch u)) ∈ T6.W :=
      hr₂_W ⟨_, hz_surf, rfl⟩
    have h2 : r₂.surface.chart (r₂.surface.sites.torusInclusion p t, 0) ∈ T6.W :=
      hr₂_W (hKtor_sub_r2 p hp ⟨(r₂.surface.sites.torusInclusion p t, 0), ⟨⟨t, ht, rfl⟩, rfl⟩, rfl⟩)
    have hEq_c := T6.injective h2 h1 hEq
    have hEq_s := congrArg Prod.fst (r₂.surface.diffeoOn.injOn
      (x₁ := (r₂.surface.sites.torusInclusion p t, (0 : ℂ)))
      (x₂ := (r₂.surface.sites.planeInclusion (S.z_patch u), (0 : ℂ)))
      ⟨r₂.surface.sites.torus_mem_surface hp t (hTcore_sub_pt ht), Set.mem_singleton _⟩
      ⟨hz_surf, Set.mem_singleton _⟩ hEq_c)
    obtain ⟨x, hx_ann, hzx, htx⟩ := r₂.surface.sites.exists_seam_coordinates hp hz_src
      (puncturedTorus_subset_chart (hTcore_sub_pt ht)) hEq_s.symm
    have hx_gt : (3 / 4 : ℝ) < ‖x‖ := by
      by_contra hle; push Not at hle
      have hmem_cd : p.inverse.parametrize (S.z_patch u) ∈ closedDisk (3 / 4) := by
        rw [hzx, ScaledDisk.op_parametrize, closedDisk_mem]; exact hle
      exact r₂.surface.sites.remainingPlane_iff.mp hzp.1.2 p hp hmem_cd
    have hinv_lt : ‖sphereInversion x‖ < 4 / 3 := by
      rw [norm_inversion]
      have hx_pos : (0 : ℝ) < ‖x‖ := by linarith
      rw [inv_lt_iff_one_lt_mul₀ hx_pos]; linarith
    exact ht ⟨sphereInversion x, mem_ball_zero_iff.mpr hinv_lt, htx.symm⟩
  obtain ⟨S', -, -, -, -, -, hFcore_eq, -, hCl_sub, hMvf_sub, hF_disj⟩ :=
    p1bStep3_uniEng_stage2DualSphere_thinFpatch S hKtori_cl hCore_disj
  have hKtori_sub_base : K_tori ⊆ T6.baseCarrier := by
    refine iUnion₂_subset fun p hp => ?_
    have hsub : r₂.surface.chart '' ((r₂.surface.sites.torusInclusion p '' T_core) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
        T6.tower.support := fun x hx => by
      rw [dec.eq₁]
      exact Tower.child_subset dec.h₁ i₁ (by rw [dec.eq₂ i₁]; exact Tower.stage (dec.h₂ i₁) (r₂.body (hKtor_sub_r2 p hp hx)))
    exact (image_mono (hsub.trans subset_union_left)).trans subset_union_left
  refine ⟨S', hCl_sub, hMvf_sub, ?_, ?_⟩
  · refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) hF_disj
    · exact (S'.Δ_clV_disj_base.mono_left subset_union_left).mono_right hKtori_sub_base
    · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hKt
      have hmem := S'.M_base_loc p (hKtori_sub_base hKt)
      rcases hmem with ⟨u, -, huEq⟩
      exact Set.disjoint_left.mp hCore_disj ⟨u, (hFcore_eq u).symm.trans huEq⟩ hKt
    · exact (S'.Δ_clV_disj_base.mono_left subset_union_right).mono_right hKtori_sub_base
  · intro i₂
    rintro _ ⟨w, hw, rfl⟩
    rw [(r₂.outletCircle i₂).image_eq_range_circle] at hw
    rcases hw with ⟨u, rfl⟩
    change T6.Φ ((r₂.surface.outgoingBoundary i₂.1).circle u) ∈ K_tori
    rw [FramedSurface.circle_outgoingBoundary]
    refine mem_iUnion₂.mpr ⟨i₂.1.1.1, i₂.1.1.2, ?_⟩
    refine ⟨r₂.surface.parametrization (r₂.surface.sites.generatingCircle i₂.1.1 i₂.1.2 u), ?_, rfl⟩
    refine ⟨(r₂.surface.sites.generatingCircle i₂.1.1 i₂.1.2 u, 0), ⟨?_, rfl⟩, rfl⟩
    exact ⟨i₂.1.2.coordinateCircle u, fun ⟨x, hx, hEq⟩ =>
      diskInTorus_not_mem_axes ((mem_ball_zero_iff.mp hx).le.trans (by norm_num))
        (hEq ▸ coordinateCircle_axes i₂.1.2 u), rfl⟩

end Stage2DualSphereThinFpatch

/-! ## Section 2 — Balanced Polar-Collar Cap → Exact OAI Collar `CInfFramedDisc` -/

section PolarCollarCapToExactCollar

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Positive-determinant check for a smooth local diffeomorphism `h : Euc2 → Euc2` on `OpenD2`
matching `id` near `0`. -/
private lemma uniEng04A1_det_pos_of_bij_near_zero
    {h : Euc2 → Euc2} (hh_cd : ContDiffOn ℝ ∞ h OpenD2)
    (hh_bij : ∀ u ∈ OpenD2, Function.Bijective (fderiv ℝ h u))
    (hh_zero : h =ᶠ[𝓝 (0 : Euc2)] id) :
    ∀ u ∈ OpenD2, 0 < LinearMap.det (fderiv ℝ h u).toLinearMap := by
  let φ : Euc2 → ℝ := fun u => LinearMap.det (fderiv ℝ h u).toLinearMap
  have hφ_cont : ContinuousOn φ OpenD2 := by
    have hfd_cont : ContinuousOn (fderiv ℝ h) OpenD2 :=
      (hh_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp))
    have hto : Continuous (fun L : Euc2 →L[ℝ] Euc2 => LinearMap.det L.toLinearMap) := by
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have heq : (fun L : Euc2 →L[ℝ] Euc2 => LinearMap.det L.toLinearMap) =
          (fun L : Euc2 →L[ℝ] Euc2 => Matrix.det (LinearMap.toMatrix b2 b2 L.toLinearMap)) := by
        funext L; exact (LinearMap.det_toMatrix b2 L.toLinearMap).symm
      rw [heq]
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have hcoord : (fun L : Euc2 →L[ℝ] Euc2 => LinearMap.toMatrix b2 b2 L.toLinearMap i j) =
          fun L => (L (b2 j)) i := by
        funext L; simp [LinearMap.toMatrix_apply, b2]
      rw [hcoord]
      exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp
        (ContinuousLinearMap.apply ℝ Euc2 (b2 j)).continuous
    exact hto.comp_continuousOn hfd_cont
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ]
    rw [hh_zero.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  have hφ_ne : ∀ u ∈ OpenD2, φ u ≠ 0 := fun u hu => by
    dsimp only [φ]
    let e := LinearEquiv.ofBijective (fderiv ℝ h u).toLinearMap (hh_bij u hu)
    intro h0
    have h1 : LinearMap.det (e.toLinearMap.comp e.symm.toLinearMap) = 1 := by
      rw [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; exact LinearMap.det_id
    rw [LinearMap.det_comp] at h1
    change LinearMap.det (fderiv ℝ h u).toLinearMap * _ = 1 at h1
    rw [h0, zero_mul] at h1; norm_num at h1
  intro u hu
  by_contra hle
  push Not at hle
  have hlt : φ u < 0 := lt_of_le_of_ne hle (hφ_ne u hu)
  have hconn : IsPreconnected (OpenD2 : Set Euc2) := (convex_ball (0 : Euc2) 1).isPreconnected
  have h0_in : (0 : Euc2) ∈ OpenD2 := mem_ball_self zero_lt_one
  have h0_mem : (0 : ℝ) ∈ Icc (φ u) (φ 0) := ⟨hlt.le, by linarith⟩
  obtain ⟨w, hw, hw0⟩ := hconn.intermediate_value hu h0_in hφ_cont h0_mem
  exact hφ_ne w hw hw0

set_option maxHeartbeats 2400000 in
/-- **Balanced Polar-Collar Cap → Exact OAI Collar `CInfFramedDisc`**:
Given a balanced, self-transverse, finite-DP, triple-free `C_bal : SmoothCap4D b_pol` in `M \ K_obs`
agreeing on `{r_col ≤ ‖p.1‖}` with
`Φ ∘ g.chart ∘ p1bStep3_polarCollarMap η ρ_base sgn ∘ scaleV4D ρ_thin`
(arbitrary `|sgn| = 1`, `ρ_thin ∈ (0, 1]`), glues `Φ ∘ g.chart` via explicit radial-normal map `Q`
to return `C_exact : CInfFramedDisc b_exact` with exact collar germ
`(Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (C_exact.extMap ∘ complexTwoToEuc4CLE_A8)` and
**`discSelfInterSignSum orient C_exact = 0`**, ready for `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets`! -/
theorem p1bStep3_uniEng_polarCollar_cap_to_exactCollar
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    (g : FramedCircle) {W_amb : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W_amb)
    (hΦ_bij : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W_amb)
    (_hg_W : g.support ⊆ W_amb)
    (hW_obs : Disjoint (Φ '' W_amb) K_obs)
    {η ρ_base sgn ρ_thin r_col : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hρ0 : 0 < ρ_base) (hρ_small : ρ_base < min (η / 16) ((1 - r_col) / 4))
    (hsgn : |sgn| = 1)
    (hρt0 : 0 < ρ_thin) (hρt1 : ρ_thin ≤ 1)
    (_hrcol_lt : r_col < 1)
    {b_pol : FramedDiskBoundary M K_obs}
    (C_bal : SmoothCap4D b_pol)
    (hC_col : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      C_bal.disc.framing p =
        Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (scaleV4D ρ_thin (handleToEuc4 p)))))
    (hC_dp_open : ∀ u v : ClosedD2, u ≠ v → C_bal.disc.core u = C_bal.disc.core v →
      ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1)
    (hC_transv : ∀ u v : ClosedD2, u ≠ v → C_bal.disc.core u = C_bal.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D C_bal.disc) (discCoreMap4D C_bal.disc) u.1 v.1)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_bal.disc.core p.1 = C_bal.disc.core p.2}.Finite)
    (hC_nt : ∀ u v w : ClosedD2, C_bal.disc.core u = C_bal.disc.core v →
      C_bal.disc.core u = C_bal.disc.core w → u = v ∨ u = w ∨ v = w)
    (hC_bal : discSelfInterSignSum orient C_bal.disc = 0)
    (hg_ann_dif : DiffeoOn g.chart (closedUnitAnnulus (1 - 2 * ρ_base) ×ˢ ({(0 : ℂ)} : Set ℂ)))
    (hg_ann_W : g.chart '' (closedUnitAnnulus (1 - 2 * ρ_base) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_amb)
    (hC_disj_outer : Disjoint (C_bal.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
      (Φ '' (g.chart '' ({z : ℂ | 1 - ρ_base ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    {Ω_int : Set M} (_hΩint_o : IsOpen Ω_int)
    (hC_in_Ω : C_bal.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ Ω_int)
    (hg_in_Ω : Φ '' (g.chart '' ({z : ℂ | 1 - 2 * ρ_base ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆ Ω_int) :
    ∃ (b_ex : FramedDiskBoundary M K_obs) (C_ex : CInfFramedDisc b_ex),
      (Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (C_ex.extMap ∘ complexTwoToEuc4CLE_A8) ∧
      (∀ u ∈ ClosedD2, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C_ex.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_ex.extMap) (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_ex u = discCoreMap4D C_ex v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_ex u = discCoreMap4D C_ex v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_ex) (discCoreMap4D C_ex) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C_ex u = discCoreMap4D C_ex v →
        discCoreMap4D C_ex u = discCoreMap4D C_ex w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum orient C_ex = 0 ∧
      (∀ u : Euc2, ‖u‖ < 1 → C_ex.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_int) ∧
      range C_ex.core ⊆ range C_bal.disc.core ∪
        Φ '' (g.chart '' (closedUnitAnnulus (1 - 2 * ρ_base) ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hρ_η : ρ_base < η / 16 := lt_of_lt_of_le hρ_small (min_le_left _ _)
  have hρ_rc : ρ_base < (1 - r_col) / 4 := lt_of_lt_of_le hρ_small (min_le_right _ _)
  have hρ32 : ρ_base < 1 / 32 := by linarith
  have hsgn_sq : sgn * sgn = 1 := by
    have : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
    nlinarith
  have hsgn_ne : sgn ≠ 0 := by intro h0; rw [h0, abs_zero] at hsgn; norm_num at hsgn
  -- Step 1: Closed-form right inverse `Q(z, w) = (u_Q(z, w), v_Q(w))` of `polarCollarMap η ρ_base sgn ∘ scaleV4D ρ_thin`!
  let a_lo : ℝ := 1 / 4
  let a_hi : ℝ := 1 - 2 * ρ_base
  have ha_lt : a_lo < a_hi := by dsimp [a_lo, a_hi]; linarith
  let ψ_rad : ℝ → ℝ := fun r => Real.smoothTransition ((r - a_lo) / (a_hi - a_lo))
  have hψ_cd : ContDiff ℝ ∞ ψ_rad :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ_zero : ∀ r, r ≤ a_lo → ψ_rad r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hψ_one : ∀ r, a_hi ≤ r → ψ_rad r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
  have hψ_nonneg : ∀ r, 0 ≤ ψ_rad r := fun r => Real.smoothTransition.nonneg _
  have hψ_le_one : ∀ r, ψ_rad r ≤ 1 := fun r => Real.smoothTransition.le_one _
  have hψ_mono : Monotone ψ_rad := fun _ _ hle =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hψ_deriv_nn : ∀ r, 0 ≤ deriv ψ_rad r := fun r => hψ_mono.deriv_nonneg
  let u_Q : complexTwoSpace → Euc2 := fun p =>
    if ‖p.1‖ ≤ a_lo then euc2ToComplex_A9.symm p.1
    else (1 + ψ_rad ‖p.1‖ * Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) / ‖p.1‖) • euc2ToComplex_A9.symm p.1
  let v_Q : ℂ → Euc2 := fun w =>
    WithLp.toLp 2 ![(8 / (ρ_thin * ρ_base)) * w.re, (8 / ρ_thin) * Real.arcsin ((sgn * w.im) / ρ_base)]
  let Q : complexTwoSpace → Euc4 := fun p => euc2ProdToEuc4 (u_Q p, v_Q p.2)
  have huQ_eq_pos : ∀ p : complexTwoSpace, 0 < ‖p.1‖ →
      u_Q p = (1 + ψ_rad ‖p.1‖ * Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) / ‖p.1‖) • euc2ToComplex_A9.symm p.1 := by
    intro p hpos; unfold u_Q; split_ifs with hle
    · rw [hψ_zero _ hle, zero_mul, zero_div, add_zero, one_smul]
    · rfl
  have huQ_norm : ∀ p : complexTwoSpace, |p.2.im| ≤ ρ_base →
      ‖u_Q p‖ = ‖p.1‖ + ψ_rad ‖p.1‖ * Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
    intro p hw
    by_cases hle : ‖p.1‖ ≤ a_lo
    · unfold u_Q; rw [ite_eq_left hle, hψ_zero _ hle, zero_mul, add_zero, LinearIsometryEquiv.norm_map]
    · push Not at hle
      have hpos : 0 < ‖p.1‖ := lt_trans (by positivity : (0 : ℝ) < a_lo) hle
      rw [huQ_eq_pos p hpos, norm_smul, LinearIsometryEquiv.norm_map]
      have hfac : 0 ≤ 1 + ψ_rad ‖p.1‖ * Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) / ‖p.1‖ :=
        add_nonneg zero_le_one (div_nonneg (mul_nonneg (hψ_nonneg _) (Real.sqrt_nonneg _)) hpos.le)
      rw [Real.norm_of_nonneg hfac, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  have hQ_rightInv : ∀ p : complexTwoSpace,
      1 - 2 * ρ_base ≤ ‖p.1‖ → |p.2.im| < ρ_thin * ρ_base / 16 → |p.2.re| < ρ_thin * ρ_base / 16 →
      p1bStep3_polarCollarMap η ρ_base sgn (scaleV4D ρ_thin (Q p)) = p := by
    intro p hz hw_im hw_re
    have hw_im_r : |p.2.im| < ρ_base / 16 := lt_of_lt_of_le hw_im (by nlinarith)
    have hw_le : |p.2.im| ≤ ρ_base := by linarith
    have hsq_pos : 0 ≤ ρ_base ^ 2 - p.2.im ^ 2 := by
      have : p.2.im ^ 2 ≤ ρ_base ^ 2 := by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im]
      linarith
    have hsqrt_gt : ρ_base / 2 < Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]
      have h1 : p.2.im ^ 2 ≤ (ρ_base / 16) ^ 2 := by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im]
      nlinarith
    have hu_norm : ‖u_Q p‖ = ‖p.1‖ + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [huQ_norm p hw_le, hψ_one _ hz, one_mul]
    have hu_ge : 1 - η / 8 ≤ ‖u_Q p‖ := by linarith
    have hu_gt_half : 1 - η / 2 < ‖(euc4ToEuc2Prod (scaleV4D ρ_thin (Q p))).1‖ := by
      simp only [scaleV4D, Q, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
    have hdiv_le : |(sgn * p.2.im) / ρ_base| ≤ 1 := by
      rw [abs_div, abs_mul, hsgn, one_mul, abs_of_pos hρ0]; exact (div_le_one hρ0).mpr hw_le
    have hv1_eq : (ρ_thin • v_Q p.2) 1 / 8 = Real.arcsin ((sgn * p.2.im) / ρ_base) := by
      simp only [PiLp.smul_apply, smul_eq_mul, v_Q, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hρt0.ne']
    have hsin : Real.sin ((ρ_thin • v_Q p.2) 1 / 8) = (sgn * p.2.im) / ρ_base := by
      rw [hv1_eq, Real.sin_arcsin (abs_le.mp hdiv_le).1 (abs_le.mp hdiv_le).2]
    have hcos : ρ_base * Real.cos ((ρ_thin • v_Q p.2) 1 / 8) = Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [hv1_eq, Real.cos_arcsin]
      have h1 : 1 - ((sgn * p.2.im) / ρ_base) ^ 2 = (ρ_base ^ 2 - p.2.im ^ 2) / ρ_base ^ 2 := by
        have hsq : (sgn * p.2.im) ^ 2 = p.2.im ^ 2 := by nlinarith [hsgn_sq]
        rw [div_pow, hsq]; field_simp [hρ0.ne']
      rw [h1, Real.sqrt_div hsq_pos, Real.sqrt_sq hρ0.le]; field_simp [hρ0.ne']
    rw [p1bStep3_polarCollarMap_eq_outer hu_gt_half]
    simp only [scaleV4D, Q, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D,
      p1bStep3_collarChi_one hη0 hu_ge, mul_one, sub_self, zero_mul, zero_add, one_mul, hcos, hsin]
    apply Prod.ext
    · rw [hu_norm, add_sub_cancel_right]
      have hpos1 : 0 < ‖p.1‖ := by linarith
      rw [huQ_eq_pos p hpos1, hψ_one _ hz, one_mul, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]
      have hfac : (‖p.1‖ / (‖p.1‖ + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2))) *
          (1 + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) / ‖p.1‖) = 1 := by
        field_simp [hpos1.ne', (by linarith : ‖p.1‖ + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) ≠ 0)]
      rw [hfac, one_smul]
    · apply Complex.ext
      · simp only [PiLp.smul_apply, smul_eq_mul, v_Q, Matrix.cons_val_zero]
        field_simp [hρ0.ne', hρt0.ne']
      · simp only; field_simp [hρ0.ne']
        have hsq : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
        rw [hsq, one_mul]
  -- Smoothness & bijective Jacobian of `Q` on `U_Q := {p | |p.2.im| < ρ_base / 2}`!
  let U_Q : Set complexTwoSpace := {p : complexTwoSpace | |p.2.im| < ρ_base / 2}
  have hUQ_open : IsOpen U_Q :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const
  have hvQ_cd : ContDiffOn ℝ ∞ v_Q {w : ℂ | |w.im| < ρ_base / 2} := by
    have hre : ContDiff ℝ ∞ (fun w : ℂ => (8 / (ρ_thin * ρ_base)) * w.re) :=
      contDiff_const.mul Complex.reCLM.contDiff
    have him : ContDiffOn ℝ ∞ (fun w : ℂ => (8 / ρ_thin) * Real.arcsin ((sgn * w.im) / ρ_base))
        {w : ℂ | |w.im| < ρ_base / 2} := by
      intro w hw; change |w.im| < ρ_base / 2 at hw
      have hlt1 : |(sgn * w.im) / ρ_base| < 1 := by
        rw [abs_div, abs_mul, hsgn, one_mul, abs_of_pos hρ0, div_lt_one hρ0]; linarith
      have hne1 : (sgn * w.im) / ρ_base ≠ -1 := fun h => by rw [h] at hlt1; norm_num at hlt1
      have hne2 : (sgn * w.im) / ρ_base ≠ 1 := fun h => by rw [h] at hlt1; norm_num at hlt1
      have ha : ContDiffAt ℝ ∞ Real.arcsin ((sgn * w.im) / ρ_base) :=
        Real.contDiffAt_arcsin (n := ∞) hne1 hne2
      exact (contDiffAt_const.mul (ha.comp w
        ((contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt).div_const ρ_base))).contDiffWithinAt
    intro w hw
    have hfin : ContDiffAt ℝ ∞
        (fun y : ℂ => ![(8 / (ρ_thin * ρ_base)) * y.re, (8 / ρ_thin) * Real.arcsin ((sgn * y.im) / ρ_base)]) w := by
      refine contDiffAt_pi.mpr fun i => ?_
      fin_cases i
      · exact hre.contDiffAt
      · exact him.contDiffAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hw)
    exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hfin).contDiffWithinAt
  have hQ_cd : ContDiffOn ℝ ∞ Q U_Q := by
    intro p hp
    have hu_at : ContDiffAt ℝ ∞ u_Q p := by
      by_cases hlt : ‖p.1‖ < a_lo
      · have hev : u_Q =ᶠ[𝓝 p] fun q : complexTwoSpace => euc2ToComplex_A9.symm q.1 := by
          filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hlt] with q hq
          unfold u_Q; exact ite_eq_left hq.le
        exact (euc2ToComplex_A9.symm.contDiff.contDiffAt.comp p contDiffAt_fst).congr_of_eventuallyEq hev
      · push Not at hlt
        have hpos : 0 < ‖p.1‖ := lt_of_lt_of_le (by positivity : (0 : ℝ) < a_lo) hlt
        have hev : u_Q =ᶠ[𝓝 p] fun q : complexTwoSpace =>
            (1 + ψ_rad ‖q.1‖ * Real.sqrt (ρ_base ^ 2 - q.2.im ^ 2) / ‖q.1‖) • euc2ToComplex_A9.symm q.1 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hpos] with q hq
          exact huQ_eq_pos q hq
        have hnz : p.1 ≠ 0 := norm_pos_iff.mp hpos
        have hnorm_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => ‖q.1‖) p :=
          (contDiffAt_norm (𝕜 := ℝ) hnz).comp p contDiffAt_fst
        have hp' : |p.2.im| < ρ_base / 2 := hp
        have hsq_pos : ρ_base ^ 2 - p.2.im ^ 2 ≠ 0 := by
          have : p.2.im ^ 2 ≤ (ρ_base / 2) ^ 2 := by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im, hp']
          nlinarith
        have hsqrt_cd : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => Real.sqrt (ρ_base ^ 2 - q.2.im ^ 2)) p :=
          ContDiffAt.sqrt (contDiffAt_const.sub ((Complex.imCLM.contDiff.contDiffAt.comp p contDiffAt_snd).pow 2)) hsq_pos
        have hscal : ContDiffAt ℝ ∞ (fun q : complexTwoSpace =>
            1 + ψ_rad ‖q.1‖ * Real.sqrt (ρ_base ^ 2 - q.2.im ^ 2) / ‖q.1‖) p :=
          contDiffAt_const.add (((hψ_cd.contDiffAt.comp p hnorm_cd).mul hsqrt_cd).div hnorm_cd hpos.ne')
        exact (hscal.smul (euc2ToComplex_A9.symm.contDiff.contDiffAt.comp p contDiffAt_fst)).congr_of_eventuallyEq hev
    have hv_at : ContDiffAt ℝ ∞ (fun q : complexTwoSpace => v_Q q.2) p :=
      (hvQ_cd.contDiffAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds hp)).comp p contDiffAt_snd
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hu_at.prodMk hv_at)).contDiffWithinAt
  -- 2D radial core map `h_rad : Euc2 → Euc2 := fun u => u_Q (euc2ToComplex_A9 u, 0)`!
  let h_rad : Euc2 → Euc2 := fun u => u_Q (euc2ToComplex_A9 u, 0)
  have hhrad_cd : ContDiff ℝ ∞ h_rad := by
    have h1 : ContDiffOn ℝ ∞ (fun p : complexTwoSpace => u_Q p) U_Q :=
      (euc4FstCLM.contDiff.comp_contDiffOn hQ_cd).congr fun p _ => by simp [Q, euc4FstCLM]
    rw [contDiff_iff_contDiffAt]; intro u
    exact (h1.contDiffAt (hUQ_open.mem_nhds (by simp [U_Q, hρ0]))).comp u
      (euc2ToComplex_A9.contDiff.contDiffAt.prodMk contDiffAt_const)
  have hhrad_norm : ∀ u : Euc2, ‖h_rad u‖ = ‖u‖ + ψ_rad ‖u‖ * ρ_base := fun u => by
    have h := huQ_norm (euc2ToComplex_A9 u, 0) (by simp [hρ0.le])
    simpa [h_rad, Real.sqrt_sq hρ0.le] using h
  have hhrad_zero_nhd : h_rad =ᶠ[𝓝 (0 : Euc2)] id := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [a_lo] : ‖(0 : Euc2)‖ < a_lo)] with u hu
    change u_Q (euc2ToComplex_A9 u, 0) = u
    unfold u_Q; rw [LinearIsometryEquiv.norm_map, ite_eq_left hu.le, LinearIsometryEquiv.symm_apply_apply]
  have hhrad_inj : Injective h_rad := fun u₁ u₂ hEq => by
    have hnr : ‖u₁‖ + ψ_rad ‖u₁‖ * ρ_base = ‖u₂‖ + ψ_rad ‖u₂‖ * ρ_base := by
      rw [← hhrad_norm u₁, ← hhrad_norm u₂, hEq]
    have hne : ‖u₁‖ = ‖u₂‖ := by
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have := hψ_mono hlt.le; nlinarith
      · have := hψ_mono hgt.le; nlinarith
    by_cases h0 : ‖u₁‖ = 0
    · have hu1 : u₁ = 0 := norm_eq_zero.mp h0
      have hu2 : u₂ = 0 := norm_eq_zero.mp (by linarith)
      rw [hu1, hu2]
    · have hp1 : 0 < ‖u₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hp2 : 0 < ‖u₂‖ := hne ▸ hp1
      have h1 : h_rad u₁ = (1 + ψ_rad ‖u₁‖ * ρ_base / ‖u₁‖) • u₁ := by
        have := huQ_eq_pos (euc2ToComplex_A9 u₁, 0) (by simpa using hp1)
        simpa [h_rad, Real.sqrt_sq hρ0.le] using this
      have h2 : h_rad u₂ = (1 + ψ_rad ‖u₂‖ * ρ_base / ‖u₂‖) • u₂ := by
        have := huQ_eq_pos (euc2ToComplex_A9 u₂, 0) (by simpa using hp2)
        simpa [h_rad, Real.sqrt_sq hρ0.le] using this
      rw [h1, h2, hne] at hEq
      have hc_pos : 0 < 1 + ψ_rad ‖u₂‖ * ρ_base / ‖u₂‖ :=
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (hψ_nonneg _) hρ0.le) hp2.le)
      exact smul_right_injective Euc2 hc_pos.ne' hEq
  have hhrad_bij : ∀ u : Euc2, Function.Bijective (fderiv ℝ h_rad u) := by
    intro u
    have hinj : Injective (fderiv ℝ h_rad u).toLinearMap := by
      intro v₁ v₂ hEq
      have h0 : fderiv ℝ h_rad u (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hEq
      set v := v₁ - v₂
      suffices hv0 : v = 0 by exact sub_eq_zero.mp hv0
      by_cases hlt : ‖u‖ < a_lo
      · have hev : h_rad =ᶠ[𝓝 u] id := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w hw
          change u_Q (euc2ToComplex_A9 w, 0) = w
          unfold u_Q; rw [LinearIsometryEquiv.norm_map, ite_eq_left hw.le, LinearIsometryEquiv.symm_apply_apply]
        rw [hev.fderiv_eq, fderiv_id] at h0; exact h0
      · push Not at hlt
        have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity : (0 : ℝ) < a_lo) hlt
        let γ : ℝ → Euc2 := fun t => h_rad (u + t • v)
        have hline_u := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
        have hline_u' : HasDerivAt (fun t : ℝ => u + t • v) v (0 : ℝ) := by
          simpa only [id_eq, one_smul] using hline_u
        have hγ0_raw := ((show u + (0 : ℝ) • v = u by simp) ▸
          (hhrad_cd.differentiable (by simp) u).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline_u'
        have hγ0 : HasDerivAt γ 0 (0 : ℝ) := by
          simp only [zero_smul, add_zero, h0] at hγ0_raw; exact hγ0_raw
        have hnr0 : HasDerivAt (fun t : ℝ => ‖u + t • v‖) (inner ℝ u v / ‖u‖) (0 : ℝ) := by
          have hsq_eq : (fun t : ℝ => ‖u + t • v‖ ^ 2) = fun t : ℝ => ‖u‖ ^ 2 + 2 * inner ℝ u v * t + ‖v‖ ^ 2 * t ^ 2 := by
            funext t
            rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
          have hsq_d : HasDerivAt (fun t : ℝ => ‖u + t • v‖ ^ 2) (2 * inner ℝ u v) (0 : ℝ) := by
            rw [hsq_eq]
            have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ u v)).const_add (‖u‖ ^ 2)
            have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖v‖ ^ 2)
            convert h1.add h2 using 1
            · funext t; rfl
            · norm_num
          have hrt := hsq_d.sqrt (by rw [zero_smul, add_zero]; exact (sq_pos_of_pos hu_pos).ne')
          have hrt_eq : (fun t : ℝ => Real.sqrt (‖u + t • v‖ ^ 2)) = fun t : ℝ => ‖u + t • v‖ :=
            funext fun t => Real.sqrt_sq (norm_nonneg _)
          rw [hrt_eq] at hrt
          convert hrt using 1
          simp only [zero_smul, add_zero, Real.sqrt_sq hu_pos.le]
          field_simp [hu_pos.ne']
        have hnorm_γ : (fun t : ℝ => ‖γ t‖) = fun t : ℝ => ‖u + t • v‖ + ψ_rad ‖u + t • v‖ * ρ_base :=
          funext fun t => hhrad_norm (u + t • v)
        have hγ0_pos : 0 < ‖γ 0‖ := by
          have := hhrad_norm u
          simp only [γ, zero_smul, add_zero]
          linarith [mul_nonneg (hψ_nonneg ‖u‖) hρ0.le]
        have hd_norm_zero : HasDerivAt (fun t : ℝ => ‖γ t‖) 0 (0 : ℝ) := by
          have hsq_d : HasDerivAt (fun t : ℝ => ‖γ t‖ ^ 2) 0 (0 : ℝ) := by
            have h1 := hγ0_raw.inner ℝ hγ0_raw
            have heq : (fun t : ℝ => inner ℝ ((h_rad ∘ fun s => u + s • v) t) ((h_rad ∘ fun s => u + s • v) t)) =
                fun t : ℝ => ‖γ t‖ ^ 2 := funext fun t => real_inner_self_eq_norm_sq (γ t)
            rw [heq] at h1; simpa [h0] using h1
          have hrt := hsq_d.sqrt (sq_pos_of_pos hγ0_pos).ne'
          have hrt_eq : (fun t : ℝ => Real.sqrt (‖γ t‖ ^ 2)) = fun t : ℝ => ‖γ t‖ :=
            funext fun t => Real.sqrt_sq (norm_nonneg _)
          rw [hrt_eq] at hrt; simpa using hrt
        have hd_rhs : HasDerivAt (fun t : ℝ => ‖u + t • v‖ + ψ_rad ‖u + t • v‖ * ρ_base)
            ((1 + deriv ψ_rad ‖u‖ * ρ_base) * (inner ℝ u v / ‖u‖)) (0 : ℝ) := by
          have hψ_d : HasDerivAt ψ_rad (deriv ψ_rad ‖u‖) ‖u + (0 : ℝ) • v‖ := by
            simp only [zero_smul, add_zero]; exact (hψ_cd.differentiable (by simp) ‖u‖).hasDerivAt
          have hc := hnr0.add ((hψ_d.comp (0 : ℝ) hnr0).mul_const ρ_base)
          have hval : (1 + deriv ψ_rad ‖u‖ * ρ_base) * (inner ℝ u v / ‖u‖) =
              inner ℝ u v / ‖u‖ + deriv ψ_rad ‖u‖ * (inner ℝ u v / ‖u‖) * ρ_base := by ring
          rw [hval]; exact hc
        rw [hnorm_γ] at hd_norm_zero
        have heq_d := hd_norm_zero.unique hd_rhs
        have hfac_pos : 0 < 1 + deriv ψ_rad ‖u‖ * ρ_base :=
          add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hψ_deriv_nn ‖u‖) hρ0.le)
        have hinner0 : inner ℝ u v = 0 := by
          have : inner ℝ u v / ‖u‖ = 0 := (mul_eq_zero.mp heq_d.symm).resolve_left hfac_pos.ne'
          exact (div_eq_zero_iff.mp this).resolve_right hu_pos.ne'
        let c_sc : ℝ → ℝ := fun t => 1 + ψ_rad ‖u + t • v‖ * ρ_base / ‖u + t • v‖
        have hc_d : HasDerivAt c_sc 0 (0 : ℝ) := by
          have hψ_d : HasDerivAt ψ_rad (deriv ψ_rad ‖u‖) ‖u + (0 : ℝ) • v‖ := by
            simp only [zero_smul, add_zero]; exact (hψ_cd.differentiable (by simp) ‖u‖).hasDerivAt
          have hnr_z : HasDerivAt (fun t : ℝ => ‖u + t • v‖) 0 (0 : ℝ) := by
            simpa [hinner0] using hnr0
          have hnum : HasDerivAt (fun t : ℝ => ψ_rad ‖u + t • v‖ * ρ_base) 0 (0 : ℝ) := by
            have := (hψ_d.comp (0 : ℝ) hnr_z).mul_const ρ_base
            simpa using this
          have hdiv := hnum.div hnr_z (by simpa using hu_pos.ne')
          simpa [c_sc] using hdiv.const_add 1
        have hγ_ev : γ =ᶠ[𝓝 (0 : ℝ)] fun t => c_sc t • (u + t • v) := by
          filter_upwards [(isOpen_lt continuous_const
            ((continuous_const.add (continuous_id.smul continuous_const)).norm)).mem_nhds
            (by simpa using hu_pos : 0 < ‖u + (0 : ℝ) • v‖)] with t ht
          have ht' : 0 < ‖(euc2ToComplex_A9 (u + t • v), (0 : ℂ)).1‖ := by
            rw [LinearIsometryEquiv.norm_map]; exact ht
          have hq := huQ_eq_pos (euc2ToComplex_A9 (u + t • v), 0) ht'
          change u_Q (euc2ToComplex_A9 (u + t • v), 0) = c_sc t • (u + t • v)
          rw [hq, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply]
          simp [c_sc, Real.sqrt_sq hρ0.le]
        have hprod := hc_d.smul hline_u'
        have hγ_d2 := hprod.congr_of_eventuallyEq hγ_ev
        have heq_v := hγ0.unique hγ_d2
        simp only [zero_smul, add_zero] at heq_v
        have hc0_pos : 0 < c_sc 0 := by
          simp only [c_sc, zero_smul, add_zero]
          exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (hψ_nonneg _) hρ0.le) hu_pos.le)
        exact smul_right_injective Euc2 hc0_pos.ne' (by simpa using heq_v.symm)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hhrad_det_pos : ∀ u ∈ OpenD2, 0 < LinearMap.det (fderiv ℝ h_rad u).toLinearMap :=
    uniEng04A1_det_pos_of_bij_near_zero hhrad_cd.contDiffOn (fun u _ => hhrad_bij u) hhrad_zero_nhd
  -- `Q` has bijective Jacobian at every `(z, 0)`!
  have hQ_bij : ∀ z : ℂ, Function.Bijective (fderiv ℝ Q (z, 0)) := by
    intro z
    have hp_U : (z, (0 : ℂ)) ∈ U_Q := by simp [U_Q, hρ0]
    have hQ_diff : DifferentiableAt ℝ Q (z, 0) := (hQ_cd.contDiffAt (hUQ_open.mem_nhds hp_U)).differentiableAt (by simp)
    have hinj : Injective (fderiv ℝ Q (z, 0)) := by
      intro h₁ h₂ hEq
      have h0 : fderiv ℝ Q (z, 0) (h₁ - h₂) = 0 := by rw [map_sub, hEq, sub_self]
      set h := h₁ - h₂
      have hv_d0 : DifferentiableAt ℝ v_Q 0 :=
        (hvQ_cd.contDiffAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          (by simp [hρ0]))).differentiableAt (by simp)
      have hv_comp : fderiv ℝ v_Q 0 h.2 = 0 := by
        have hcomp : (euc4SndCLM ∘ Q) = (v_Q ∘ Prod.snd) := by ext q i; simp [Q, euc4SndCLM]
        have hfd := fderiv_comp (z, (0 : ℂ)) euc4SndCLM.differentiableAt hQ_diff
        have h1 : fderiv ℝ (v_Q ∘ Prod.snd) (z, 0) h = 0 := by
          rw [← hcomp, hfd, ContinuousLinearMap.comp_apply, h0, map_zero]
        have h2 : HasFDerivAt (v_Q ∘ Prod.snd) ((fderiv ℝ v_Q 0).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, (0 : ℂ)) :=
          hv_d0.hasFDerivAt.comp (z, 0) (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt
        rw [h2.fderiv] at h1; exact h1
      have hh2_zero : h.2 = 0 := by
        have hre_d : HasDerivAt (fun t : ℝ => (v_Q (t • h.2)) 0) ((8 / (ρ_thin * ρ_base)) * h.2.re) 0 := by
          have heq : (fun t : ℝ => (v_Q (t • h.2)) 0) = fun t : ℝ => t * ((8 / (ρ_thin * ρ_base)) * h.2.re) := by
            funext t; simp [v_Q]; ring
          rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).mul_const ((8 / (ρ_thin * ρ_base)) * h.2.re)
        have him_d : HasDerivAt (fun t : ℝ => (v_Q (t • h.2)) 1) ((8 / (ρ_thin * ρ_base)) * (sgn * h.2.im)) (0 : ℝ) := by
          have heq : (fun t : ℝ => (v_Q (t • h.2)) 1) =
              fun t : ℝ => (8 / ρ_thin) * Real.arcsin ((t * (sgn * h.2.im)) / ρ_base) := by
            funext t
            simp only [v_Q, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.smul_im, smul_eq_mul]
            congr 2; ring
          rw [heq]
          have harg : HasDerivAt (fun t : ℝ => (t * (sgn * h.2.im)) / ρ_base) ((sgn * h.2.im) / ρ_base) (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (sgn * h.2.im)).div_const ρ_base
          have harc : HasDerivAt Real.arcsin 1 (((0 : ℝ) * (sgn * h.2.im)) / ρ_base) := by
            simp only [zero_mul, zero_div]
            have := Real.hasDerivAt_arcsin (x := (0 : ℝ)) (by norm_num) (by norm_num)
            simpa using this
          have hc := (harc.comp (0 : ℝ) harg).const_mul (8 / ρ_thin)
          have hval : 8 / (ρ_thin * ρ_base) * (sgn * h.2.im) = 8 / ρ_thin * (1 * (sgn * h.2.im / ρ_base)) := by
            field_simp [hρ0.ne', hρt0.ne']
          rw [hval]; exact hc
        have hline_raw := ((show (0 : ℝ) • h.2 = 0 by simp) ▸ hv_d0.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const h.2)
        have h0_re := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline_raw).unique hre_d
        have h0_im := ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline_raw).unique him_d
        simp only [zero_smul, hv_comp, map_zero] at h0_re h0_im
        have hre0 : h.2.re = 0 := (mul_eq_zero.mp h0_re.symm).resolve_left (by positivity)
        have him0 : h.2.im = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp h0_im.symm).resolve_left (by positivity))).resolve_left hsgn_ne
        exact Complex.ext hre0 him0
      have hh1_zero : h.1 = 0 := by
        have hcomp : (fun u : Euc2 => euc4FstCLM (Q (euc2ToComplex_A9 u, 0))) = h_rad := by
          funext u; simp [Q, euc4FstCLM, h_rad]
        let ι₁ : Euc2 →L[ℝ] complexTwoSpace :=
          (euc2ToComplex_A9.toContinuousLinearMap).prod (0 : Euc2 →L[ℝ] ℂ)
        have hι_eq : (euc4FstCLM ∘ Q ∘ ι₁) = h_rad := by funext u; exact congrFun hcomp u
        have hfd : fderiv ℝ h_rad (euc2ToComplex_A9.symm z) (euc2ToComplex_A9.symm h.1) = 0 := by
          rw [← hι_eq]
          have h1 : HasFDerivAt (euc4FstCLM ∘ Q ∘ ι₁)
              (euc4FstCLM.comp ((fderiv ℝ Q (z, 0)).comp ι₁)) (euc2ToComplex_A9.symm z) := by
            have hιz : ι₁ (euc2ToComplex_A9.symm z) = (z, (0 : ℂ)) := by simp [ι₁]
            exact euc4FstCLM.hasFDerivAt.comp _ ((hιz ▸ hQ_diff.hasFDerivAt).comp _ ι₁.hasFDerivAt)
          rw [h1.fderiv]
          have hιh : ι₁ (euc2ToComplex_A9.symm h.1) = h := Prod.ext (by simp [ι₁]) (by simp [ι₁, hh2_zero])
          simp [hιh, h0]
        have hu0 : euc2ToComplex_A9.symm h.1 = 0 :=
          (hhrad_bij (euc2ToComplex_A9.symm z)).1 (by rw [hfd, map_zero])
        exact euc2ToComplex_A9.symm.injective (hu0.trans (map_zero _).symm)
      exact sub_eq_zero.mp (Prod.ext hh1_zero hh2_zero)
    have hbij_c : Function.Bijective
        ((fderiv ℝ Q (z, 0)).toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap) :=
      have hi : Injective ((fderiv ℝ Q (z, 0)).toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap) :=
        hinj.comp complexTwoToEuc4CLE_A8.symm.injective
      ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    have h1 := hbij_c.comp complexTwoToEuc4CLE_A8.bijective
    simpa [Function.comp_def] using h1
  -- Step 2: Build patched map `F_c : complexTwoSpace → M` switching at `‖z‖ = 1 - (3 / 2) * ρ_base`!
  let F_c : complexTwoSpace → M := fun p =>
    if ‖p.1‖ < 1 - (3 / 2 : ℝ) * ρ_base then C_bal.disc.extMap (Q p) else Φ (g.chart p)
  -- Open neighborhood `O_tot ⊇ zeroSlice closedUnitDisk` on which `F_c` is smooth & regular!
  let K_out_c : Set complexTwoSpace := closedUnitAnnulus (1 - 2 * ρ_base) ×ˢ ({(0 : ℂ)} : Set ℂ)
  have hKout_cpt : IsCompact K_out_c :=
    (isCompact_closedUnitDisk.of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ h => mem_closedUnitDisk_iff.mpr h.2).prod isCompact_singleton
  obtain ⟨O_g, hOg_open, hKout_Og, hOg_diffeo⟩ := hg_ann_dif.extends_to_open hKout_cpt
  let O_gW : Set complexTwoSpace := O_g ∩ g.chart ⁻¹' W_amb
  have hOgW_open : IsOpen O_gW := hOg_diffeo.cont.isOpen_inter_preimage hOg_open hWo
  have hKout_OgW : K_out_c ⊆ O_gW := fun p hp => ⟨hKout_Og hp, hg_ann_W ⟨p, hp, rfl⟩⟩
  have hQ_bij_open : IsOpen {p ∈ U_Q | Function.Bijective (fderiv ℝ Q p)} := by
    rw [isOpen_iff_mem_nhds]; intro p hp
    let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let detQ : complexTwoSpace → ℝ := fun q =>
      LinearMap.det ((fderiv ℝ Q q).toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap)
    have hdetQ_cont : ContinuousAt detQ p := by
      have hfd_c : ContinuousAt (fderiv ℝ Q) p :=
        (hQ_cd.contDiffAt (hUQ_open.mem_nhds hp.1)).continuousAt_fderiv (by simp)
      have hdet_c : Continuous (fun L : complexTwoSpace →L[ℝ] Euc4 =>
          LinearMap.det (L.toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap)) := by
        have heq : (fun L : complexTwoSpace →L[ℝ] Euc4 =>
            LinearMap.det (L.toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap)) =
            fun L => Matrix.det (LinearMap.toMatrix b4 b4 (L.toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap)) := by
          funext L; exact (LinearMap.det_toMatrix b4 _).symm
        rw [heq]; refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have hc : (fun L : complexTwoSpace →L[ℝ] Euc4 =>
            LinearMap.toMatrix b4 b4 (L.toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap) i j) =
            fun L => (L (complexTwoToEuc4CLE_A8.symm (b4 j))) i := by
          funext L; simp [LinearMap.toMatrix_apply, b4]
        rw [hc]
        exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
          (ContinuousLinearMap.apply ℝ Euc4 (complexTwoToEuc4CLE_A8.symm (b4 j))).continuous
      exact hdet_c.continuousAt.comp hfd_c
    have hdet_ne : detQ p ≠ 0 := by
      let L0 : Euc4 →ₗ[ℝ] Euc4 :=
        (fderiv ℝ Q p).toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap
      let e0 := LinearEquiv.ofBijective L0 (hp.2.comp complexTwoToEuc4CLE_A8.symm.bijective)
      intro h0
      have h1 : LinearMap.det (e0.toLinearMap.comp e0.symm.toLinearMap) = 1 := by
        rw [LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; exact LinearMap.det_id
      rw [LinearMap.det_comp] at h1
      change detQ p * _ = 1 at h1
      rw [h0, zero_mul] at h1; norm_num at h1
    filter_upwards [hUQ_open.mem_nhds hp.1, hdetQ_cont.eventually_ne hdet_ne] with q hqU hqd
    refine ⟨hqU, ?_⟩
    let Lq : Euc4 →ₗ[ℝ] Euc4 :=
      (fderiv ℝ Q q).toLinearMap.comp complexTwoToEuc4CLE_A8.symm.toLinearEquiv.toLinearMap
    let Mq := LinearMap.toMatrix b4 b4 Lq
    have hdetM : IsUnit Mq.det := isUnit_iff_ne_zero.mpr (by rw [LinearMap.det_toMatrix]; exact hqd)
    have hLq_inj : Injective Lq := by
      intro x₁ x₂ hEq
      have hmv : Mq.mulVec (b4.repr x₁) = Mq.mulVec (b4.repr x₂) := by
        rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, hEq]
      have hmul := congrArg (Mq⁻¹.mulVec) hmv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mq hdetM,
        Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      exact b4.repr.injective (DFunLike.ext' hmul)
    have hbij_c : Function.Bijective Lq := ⟨hLq_inj, LinearMap.injective_iff_surjective.mp hLq_inj⟩
    have h1 := hbij_c.comp complexTwoToEuc4CLE_A8.bijective
    simpa [Lq, Function.comp_def] using h1
  obtain ⟨U_Cbij, hUCbij_o, hUCbij_sub, hUCbij⟩ := C_bal.exists_open_bij_nhds
  let U_Qbij : Set complexTwoSpace := {p ∈ U_Q | Function.Bijective (fderiv ℝ Q p)}
  have hQ_UC : IsOpen (U_Q ∩ Q ⁻¹' U_Cbij) := hQ_cd.continuousOn.isOpen_inter_preimage hUQ_open hUCbij_o
  let U_in_c : Set complexTwoSpace := U_Qbij ∩ (U_Q ∩ Q ⁻¹' U_Cbij) ∩
    {p : complexTwoSpace | ‖p.1‖ < 1 - (5 / 4 : ℝ) * ρ_base}
  have hUin_c_o : IsOpen U_in_c :=
    (hQ_bij_open.inter hQ_UC).inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
  let U_ovl : Set complexTwoSpace :=
    {p : complexTwoSpace | 1 - 2 * ρ_base < ‖p.1‖ ∧ ‖p.1‖ < 1 - (5 / 4 : ℝ) * ρ_base ∧
      |p.2.im| < ρ_thin * ρ_base / 32 ∧ |p.2.re| < ρ_thin * ρ_base / 32}
  have hUovl_o : IsOpen U_ovl :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const).inter
          (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp continuous_snd)) continuous_const)))
  have hAgree_ovl : ∀ p ∈ U_ovl, C_bal.disc.extMap (Q p) = Φ (g.chart p) := by
    intro p ⟨hlo, hhi, him, hre⟩
    have him16 : |p.2.im| < ρ_thin * ρ_base / 16 := by linarith [mul_pos hρt0 hρ0]
    have hre16 : |p.2.re| < ρ_thin * ρ_base / 16 := by linarith [mul_pos hρt0 hρ0]
    have him_r : |p.2.im| < ρ_base / 16 := lt_of_lt_of_le him16 (by nlinarith)
    have hsq_le : Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) ≤ ρ_base :=
      Real.sqrt_le_iff.mpr ⟨hρ0.le, by nlinarith [sq_nonneg p.2.im]⟩
    have hsq_ge : ρ_base / 2 < Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]
      have h1 : p.2.im ^ 2 ≤ (ρ_base / 16) ^ 2 := by rw [← sq_abs p.2.im]; nlinarith [abs_nonneg p.2.im]
      nlinarith
    have hun : ‖u_Q p‖ = ‖p.1‖ + Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) := by
      rw [huQ_norm p (by linarith), hψ_one _ hlo.le, one_mul]
    have hu_le1 : ‖u_Q p‖ ≤ 1 := by linarith
    have hu_ge_rc : r_col ≤ ‖u_Q p‖ := by linarith
    have hv_le1 : ‖v_Q p.2‖ ≤ 1 := by
      have hv0 : |(v_Q p.2) 0| < 1 / 2 := by
        simp only [v_Q, Matrix.cons_val_zero, abs_mul, abs_of_pos (by positivity : 0 < 8 / (ρ_thin * ρ_base))]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ρ_thin * ρ_base)]; linarith
      have hv1 : |(v_Q p.2) 1| < 1 / 2 := by
        simp only [v_Q, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_of_pos (by positivity : 0 < 8 / ρ_thin)]
        have harc_le : |Real.arcsin ((sgn * p.2.im) / ρ_base)| ≤ 2 * |(sgn * p.2.im) / ρ_base| := by
          have hx : |(sgn * p.2.im) / ρ_base| ≤ 1 / 16 := by
            rw [abs_div, abs_mul, hsgn, one_mul, abs_of_pos hρ0, div_le_iff₀ hρ0]; linarith
          set x := (sgn * p.2.im) / ρ_base
          have hsin_ge : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t / 2 ≤ Real.sin t := fun t ht0 ht1 => by
            by_cases htz : t = 0
            · subst htz; simp
            · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
              have hlt := Real.sin_gt_sub_cube htp
              nlinarith [sq_nonneg t]
          by_cases hx0 : 0 ≤ x
          · have ha0 : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx0
            have ha1 : Real.arcsin x ≤ 1 := by
              have hsin1 : Real.sin (Real.arcsin x) = x := Real.sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])
              by_contra hgt; push Not at hgt
              have := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩)
                (Set.mem_Icc.mpr ⟨by linarith [Real.two_le_pi], Real.arcsin_le_pi_div_two x⟩) hgt
              rw [hsin1] at this
              have hsin1_ge := hsin_ge 1 zero_le_one le_rfl
              linarith [abs_le.mp hx]
            rw [abs_of_nonneg ha0, abs_of_nonneg hx0]
            have hle := hsin_ge (Real.arcsin x) ha0 ha1
            rw [Real.sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])] at hle
            linarith
          · push Not at hx0
            have hneg : 0 ≤ -x := by linarith
            have ha0 : 0 ≤ Real.arcsin (-x) := Real.arcsin_nonneg.mpr hneg
            have ha1 : Real.arcsin (-x) ≤ 1 := by
              have hsin1 : Real.sin (Real.arcsin (-x)) = -x := Real.sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])
              by_contra hgt; push Not at hgt
              have := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩)
                (Set.mem_Icc.mpr ⟨by linarith [Real.two_le_pi], Real.arcsin_le_pi_div_two (-x)⟩) hgt
              rw [hsin1] at this
              have hsin1_ge := hsin_ge 1 zero_le_one le_rfl
              linarith [abs_le.mp hx]
            have hr : |Real.arcsin x| = Real.arcsin (-x) := by
              have h1 : Real.arcsin x = -Real.arcsin (-x) := by rw [Real.arcsin_neg, neg_neg]
              rw [h1, abs_neg, abs_of_nonneg ha0]
            rw [hr, abs_of_neg hx0]
            have hle := hsin_ge (Real.arcsin (-x)) ha0 ha1
            rw [Real.sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])] at hle
            linarith
        have hmul : (8 / ρ_thin) * (2 * |(sgn * p.2.im) / ρ_base|) < 1 / 2 := by
          rw [abs_div, abs_mul, hsgn, one_mul, abs_of_pos hρ0]
          have h1 : (8 / ρ_thin) * (2 * (|p.2.im| / ρ_base)) = 16 * |p.2.im| / (ρ_thin * ρ_base) := by
            field_simp [hρt0.ne', hρ0.ne']; ring
          rw [h1, div_lt_iff₀ (by positivity : 0 < ρ_thin * ρ_base)]; linarith
        have hlt2 : (8 / ρ_thin) * |Real.arcsin ((sgn * p.2.im) / ρ_base)| ≤
            (8 / ρ_thin) * (2 * |(sgn * p.2.im) / ρ_base|) :=
          mul_le_mul_of_nonneg_left harc_le (by positivity)
        linarith
      have hsq : ‖v_Q p.2‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have h0 : (v_Q p.2 0) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v_Q p.2 0)]
        have h1 : (v_Q p.2 1) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v_Q p.2 1)]
        nlinarith
      nlinarith [norm_nonneg (v_Q p.2)]
    let q : StandardHandle :=
      (⟨u_Q p, mem_closedBall_zero_iff.mpr hu_le1⟩, ⟨v_Q p.2, mem_closedBall_zero_iff.mpr hv_le1⟩)
    have hq_eq : handleToEuc4 q = Q p := rfl
    rw [← hq_eq, C_bal.disc.extMap_eq q, hC_col q hu_ge_rc, hq_eq, hQ_rightInv p hlo.le him16 hre16]
  let U_out_c : Set complexTwoSpace :=
    O_gW ∩ {p : complexTwoSpace | 1 - 2 * ρ_base < ‖p.1‖} ∩
      (U_ovl ∪ {p : complexTwoSpace | 1 - (3 / 2 : ℝ) * ρ_base < ‖p.1‖})
  let U_tot : Set complexTwoSpace :=
    (U_in_c ∩ {p : complexTwoSpace | ‖p.1‖ < 1 - (3 / 2 : ℝ) * ρ_base}) ∪ U_out_c
  have hUout_c_o : IsOpen U_out_c :=
    (hOgW_open.inter (isOpen_lt continuous_const (continuous_norm.comp continuous_fst))).inter
      (hUovl_o.union (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)))
  have hUtot_o : IsOpen U_tot :=
    (hUin_c_o.inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)).union hUout_c_o
  have hFc_out_eq : ∀ p ∈ U_out_c, F_c p = Φ (g.chart p) := fun p hp => by
    dsimp only [F_c]; split_ifs with hlt
    · exact hAgree_ovl p (hp.2.resolve_right fun h => by linarith [show 1 - (3 / 2 : ℝ) * ρ_base < ‖p.1‖ from h])
    · rfl
  have hFc_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ F_c U_tot := by
    intro p hp
    rcases hp with hpi | hpo
    · have hmd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (C_bal.disc.extMap ∘ Q) p :=
        C_bal.disc.contMDiff_extMap.contMDiffAt.comp p (hQ_cd.contDiffAt (hUQ_open.mem_nhds hpi.1.1.1.1)).contMDiffAt
      exact (hmd.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hpi.2) fun q hq => by
          dsimp only [F_c]; split_ifs; rfl; exact absurd hq ‹_›)).contMDiffWithinAt
    · have hmd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ g.chart) p :=
        (hΦ_cd.contMDiffAt (hWo.mem_nhds hpo.1.1.2)).comp p (hOg_diffeo.localDiffeoAt p hpo.1.1.1).smoothAt.contDiffAt.contMDiffAt
      exact (hmd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUout_c_o.mem_nhds hpo) hFc_out_eq)).contMDiffWithinAt
  have hFc_bij : ∀ p ∈ U_tot, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_c p) ∘ F_c) p) := by
    intro p hp
    rcases hp with hpi | hpo
    · have hpi_eq : F_c p = C_bal.disc.extMap (Q p) := by
        dsimp only [F_c]; split_ifs; rfl; exact absurd hpi.2 ‹_›
      have hev : (chartAt Euc4 (F_c p) ∘ F_c) =ᶠ[𝓝 p]
          ((chartAt Euc4 (C_bal.disc.extMap (Q p)) ∘ C_bal.disc.extMap) ∘ Q) := by
        filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hpi.2] with q hq
        have hq_eq : F_c q = C_bal.disc.extMap (Q q) := by
          dsimp only [F_c]; split_ifs; rfl; exact absurd hq ‹_›
        simp only [Function.comp_def, hpi_eq, hq_eq]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (C_bal.disc.extMap (Q p)) ∘ C_bal.disc.extMap) (Q p) :=
        contMDiffAt_iff_contDiffAt.mp <|
          (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            C_bal.disc.contMDiff_extMap.contMDiffAt
      rw [hev.fderiv_eq, fderiv_comp p (hcd1.differentiableAt (by simp))
        ((hQ_cd.contDiffAt (hUQ_open.mem_nhds hpi.1.1.1.1)).differentiableAt (by simp))]
      exact (hUCbij (Q p) hpi.1.1.2.2).comp hpi.1.1.1.2
    · have hev : (chartAt Euc4 (F_c p) ∘ F_c) =ᶠ[𝓝 p] ((chartAt Euc4 (Φ (g.chart p)) ∘ Φ) ∘ g.chart) := by
        filter_upwards [hUout_c_o.mem_nhds hpo] with q hq
        simp only [Function.comp_def, hFc_out_eq q hq, hFc_out_eq p hpo]
      have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (Φ (g.chart p)) ∘ Φ) (g.chart p) :=
        contMDiffAt_iff_contDiffAt.mp <|
          (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hΦ_cd.contMDiffAt (hWo.mem_nhds hpo.1.1.2))
      have hld := hOg_diffeo.localDiffeoAt p hpo.1.1.1
      have hld_bij : Function.Bijective (fderiv ℝ g.chart p) := by
        rw [← differential_eq_fderiv]; exact hld.iso.bijective
      rw [hev.fderiv_eq, fderiv_comp p (hcd1.differentiableAt (by simp))
        (hld.smoothAt.contDiffAt.differentiableAt (by simp))]
      exact (hΦ_bij (g.chart p) hpo.1.1.2).comp hld_bij
  -- `zeroSlice closedUnitDisk ⊆ U_tot`!
  have hZero_sub_Utot : zeroSlice closedUnitDisk ⊆ U_tot := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    by_cases hlt : ‖z‖ < 1 - (3 / 2 : ℝ) * ρ_base
    · left
      have hQu : ‖u_Q (z, 0)‖ ≤ 1 := by
        rw [huQ_norm (z, 0) (by simp [hρ0.le])]
        simp only [Complex.zero_im, sq, zero_mul, sub_zero, Real.sqrt_mul_self hρ0.le]
        have := hψ_le_one ‖z‖; nlinarith
      have hQv : v_Q 0 = 0 := by ext i; fin_cases i <;> simp [v_Q]
      have hQ_mem : Q (z, 0) ∈ U_Cbij := by
        apply hUCbij_sub
        refine ⟨(⟨u_Q (z, 0), mem_closedBall_zero_iff.mpr hQu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, ?_⟩
        simp [Q, handleToEuc4, hQv]
      exact ⟨⟨⟨⟨by simp [U_Q, hρ0], hQ_bij z⟩, ⟨by simp [U_Q, hρ0], hQ_mem⟩⟩, by change ‖z‖ < _; linarith⟩, hlt⟩
    · push Not at hlt; right
      have hmem_K : (z, (0 : ℂ)) ∈ K_out_c := ⟨⟨by linarith, hz1⟩, rfl⟩
      refine ⟨⟨hKout_OgW hmem_K, by change 1 - 2 * ρ_base < ‖z‖; linarith⟩, ?_⟩
      by_cases hgt : 1 - (3 / 2 : ℝ) * ρ_base < ‖z‖
      · exact Or.inr hgt
      · left; exact ⟨by change 1 - 2 * ρ_base < ‖z‖; linarith, by change ‖z‖ < _; linarith,
          by simp [hρt0, hρ0], by simp [hρt0, hρ0]⟩
  -- `F_c` maps `zeroSlice closedUnitDisk` into `M \ K_obs`, and `attachingCircle` is injective & matches `Φ ∘ g.chart`!
  have hAtt_sub_Uout : attachingCircle ⊆ U_out_c := by
    rintro ⟨z, w⟩ hzw
    obtain ⟨hz1, hw0⟩ := attachingCircle_iff.mp hzw; subst hw0
    refine ⟨⟨hKout_OgW ⟨⟨by linarith, hz1.le⟩, rfl⟩, by change 1 - 2 * ρ_base < ‖z‖; linarith⟩,
      Or.inr (by change 1 - (3 / 2 : ℝ) * ρ_base < ‖z‖; linarith)⟩
  have hZero_disj_K : ∀ p ∈ zeroSlice closedUnitDisk, F_c p ∉ K_obs := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    by_cases hlt : ‖z‖ < 1 - (3 / 2 : ℝ) * ρ_base
    · have hQu : ‖u_Q (z, 0)‖ ≤ 1 := by
        rw [huQ_norm (z, 0) (by simp [hρ0.le])]
        simp only [Complex.zero_im, sq, zero_mul, sub_zero, Real.sqrt_mul_self hρ0.le]
        have := hψ_le_one ‖z‖; nlinarith
      have hQv : v_Q 0 = 0 := by ext i; fin_cases i <;> simp [v_Q]
      dsimp only [F_c]; rw [ite_eq_left hlt]
      have hmem : C_bal.disc.extMap (Q (z, 0)) ∈ range C_bal.disc.framing := by
        refine ⟨(⟨u_Q (z, 0), mem_closedBall_zero_iff.mpr hQu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
        rw [← C_bal.disc.extMap_eq]; congr 1; simp [Q, handleToEuc4, hQv]
      exact Set.disjoint_left.mp C_bal.disc.disjoint_K hmem
    · push Not at hlt
      dsimp only [F_c]; rw [ite_eq_right (not_lt.mpr hlt)]
      exact Set.disjoint_left.mp hW_obs ⟨g.chart (z, 0), hg_ann_W ⟨(z, 0), ⟨⟨by linarith, hz1⟩, rfl⟩, rfl⟩, rfl⟩
  -- Step 3: Build a `CInfFramedDisc` on `ClosedD2 × ClosedD2` via global smooth extension of `F_c`
  -- on `closedUnitDisk × closedBall 0 ρ_n` (with tiny `ρ_n` so `F_c` stays in `U_tot`, avoids `K_obs`,
  -- and matches `Φ ∘ g.chart` identically on a full open neighborhood of `attachingCircle`!)!
  -- Wait: to keep `(Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (C_ex.extMap ∘ complexTwoToEuc4CLE_A8)` WITHOUT
  -- rescaling `w` near `attachingCircle`, we use a radial-normal smooth bump `ρ_ex` ONLY for `b_ex`?
  -- NO! `C_ex.extMap` is a GLOBAL `ContMDiff` map `Euc4 → M`, so we simply use a `C^∞` radially-clamped
  -- smooth retraction `clampV` (Wait: `clampV = id` on `‖v‖ ≤ ρ_ex`, and `‖clampV v‖ ≤ 2 * ρ_ex` everywhere!)
  -- so on `‖v‖ < ρ_ex` (a FULL open 4D neighborhood of `attachingCircle`!) `C_ex.extMap (complexTwoToEuc4CLE_A8 p) = F_c p = Φ (g.chart p)`!
  have hK0_cpt : IsCompact (zeroSlice closedUnitDisk) := isCompact_closedUnitDisk.prod isCompact_singleton
  obtain ⟨δ_U, hδU_pos, hδU_thick⟩ := hK0_cpt.exists_thickening_subset_open hUtot_o hZero_sub_Utot
  -- Ensure `‖w‖ ≤ ρ_n` implies `Q(z, w) ∈ range handleToEuc4` (for `‖z‖ ≤ 1 - (3/2) * ρ_base`) and `(z, w) ∈ U_tot`!
  let ρ_n : ℝ := min (δ_U / 4) (min (ρ_thin * ρ_base / 128) (1 / 4))
  have hρn_pos : 0 < ρ_n := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hρn_δ : ρ_n ≤ δ_U / 4 := min_le_left _ _
  have hρn_th : ρ_n ≤ ρ_thin * ρ_base / 128 := (min_le_right _ _).trans (min_le_left _ _)
  have hρn_4 : ρ_n ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- Also ensure `F_c` on `{‖z‖ ≤ 1 + ρ_n, ‖w‖ ≤ 2 * ρ_n}` stays in `U_tot` and avoids `K_obs`!
  -- Check: for `‖z‖ < 1 - (3/2) * ρ_base` and `‖w‖ ≤ 2 * ρ_n`, `‖u_Q(z, w)‖ ≤ 1` and `‖v_Q w‖ ≤ 1`,
  -- so `F_c (z, w) = C_bal.disc.extMap (Q (z, w)) ∈ range C_bal.disc.framing`, hence `∉ K_obs`!
  -- For `‖z‖ ≥ 1 - (3/2) * ρ_base` and `‖z‖ ≤ 1 + ρ_n, ‖w‖ ≤ 2 * ρ_n`, `(z, w) ∈ U_out_c ⊆ O_gW`,
  -- so `F_c (z, w) = Φ (g.chart (z, w)) ∈ Φ '' W_amb`, hence `∉ K_obs`!
  have hBox_in_Utot : ∀ p : complexTwoSpace, ‖p.1‖ ≤ 1 + ρ_n → ‖p.2‖ ≤ 2 * ρ_n → p ∈ U_tot := by
    intro p hz hw
    apply hδU_thick
    rw [Metric.mem_thickening_iff]
    by_cases hz1 : ‖p.1‖ ≤ 1
    · refine ⟨(p.1, 0), ⟨mem_closedUnitDisk_iff.mpr hz1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
      linarith
    · push Not at hz1
      have hp1_pos : 0 < ‖p.1‖ := by linarith
      let z1 : ℂ := (‖p.1‖⁻¹ : ℝ) • p.1
      have hz1_norm : ‖z1‖ = 1 := by
        dsimp [z1]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hp1_pos, inv_mul_cancel₀ hp1_pos.ne']
      refine ⟨(z1, 0), ⟨mem_closedUnitDisk_iff.mpr hz1_norm.le, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_zero_right]
      have hd1 : dist p.1 z1 < δ_U := by
        rw [dist_eq_norm, show p.1 - z1 = ((1 - ‖p.1‖⁻¹ : ℝ) : ℂ) * p.1 by dsimp [z1]; push_cast; ring]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hz1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ hp1_pos.ne']
        linarith
      exact max_lt hd1 (by linarith)
  have hBox_not_K : ∀ p : complexTwoSpace, ‖p.1‖ ≤ 1 + ρ_n → ‖p.2‖ ≤ 2 * ρ_n → F_c p ∉ K_obs := by
    intro p hz hw
    by_cases hlt : ‖p.1‖ < 1 - (3 / 2 : ℝ) * ρ_base
    · dsimp only [F_c]; rw [ite_eq_left hlt]
      have him : |p.2.im| ≤ 2 * ρ_n := (Complex.abs_im_le_norm p.2).trans hw
      have hre : |p.2.re| ≤ 2 * ρ_n := (Complex.abs_re_le_norm p.2).trans hw
      have him_th : |p.2.im| < ρ_thin * ρ_base / 48 := by linarith [mul_pos hρt0 hρ0]
      have hre_th : |p.2.re| < ρ_thin * ρ_base / 48 := by linarith [mul_pos hρt0 hρ0]
      have hsq_le : Real.sqrt (ρ_base ^ 2 - p.2.im ^ 2) ≤ ρ_base :=
        Real.sqrt_le_iff.mpr ⟨hρ0.le, by nlinarith [sq_nonneg p.2.im]⟩
      have hu_le1 : ‖u_Q p‖ ≤ 1 := by
        have him_r : |p.2.im| ≤ ρ_base := by nlinarith [mul_pos hρt0 hρ0]
        rw [huQ_norm p him_r]
        nlinarith [hψ_le_one ‖p.1‖, hψ_nonneg ‖p.1‖, hsq_le, Real.sqrt_nonneg (ρ_base ^ 2 - p.2.im ^ 2)]
      have hv_le1 : ‖v_Q p.2‖ ≤ 1 := by
        have hv0 : |(v_Q p.2) 0| < 1 / 2 := by
          simp only [v_Q, Matrix.cons_val_zero, abs_mul, abs_of_pos (by positivity : 0 < 8 / (ρ_thin * ρ_base))]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ρ_thin * ρ_base)]; linarith
        have hv1 : |(v_Q p.2) 1| < 1 / 2 := by
          simp only [v_Q, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_of_pos (by positivity : 0 < 8 / ρ_thin)]
          have hx : |(sgn * p.2.im) / ρ_base| ≤ 1 / 24 := by
            rw [abs_div, abs_mul, hsgn, one_mul, abs_of_pos hρ0, div_le_iff₀ hρ0]; nlinarith
          have harc_le : |Real.arcsin ((sgn * p.2.im) / ρ_base)| ≤ 2 * |(sgn * p.2.im) / ρ_base| := by
            set x := (sgn * p.2.im) / ρ_base
            have hsin_ge : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t / 2 ≤ Real.sin t := fun t ht0 ht1 => by
              by_cases htz : t = 0
              · subst htz; simp
              · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htz)
                have hlt := Real.sin_gt_sub_cube htp; nlinarith [sq_nonneg t]
            by_cases hx0 : 0 ≤ x
            · have ha0 : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx0
              have ha1 : Real.arcsin x ≤ 1 := by
                have hsin1 : Real.sin (Real.arcsin x) = x := Real.sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])
                by_contra hgt; push Not at hgt
                have := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩)
                  (Set.mem_Icc.mpr ⟨by linarith [Real.two_le_pi], Real.arcsin_le_pi_div_two x⟩) hgt
                rw [hsin1] at this; have := hsin_ge 1 zero_le_one le_rfl; linarith [abs_le.mp hx]
              rw [abs_of_nonneg ha0, abs_of_nonneg hx0]
              have hle := hsin_ge (Real.arcsin x) ha0 ha1
              rw [Real.sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])] at hle; linarith
            · push Not at hx0
              have hneg : 0 ≤ -x := by linarith
              have ha0 : 0 ≤ Real.arcsin (-x) := Real.arcsin_nonneg.mpr hneg
              have ha1 : Real.arcsin (-x) ≤ 1 := by
                have hsin1 : Real.sin (Real.arcsin (-x)) = -x := Real.sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])
                by_contra hgt; push Not at hgt
                have := Real.strictMonoOn_sin (Set.mem_Icc.mpr ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩)
                  (Set.mem_Icc.mpr ⟨by linarith [Real.two_le_pi], Real.arcsin_le_pi_div_two (-x)⟩) hgt
                rw [hsin1] at this; have := hsin_ge 1 zero_le_one le_rfl; linarith [abs_le.mp hx]
              have hr : |Real.arcsin x| = Real.arcsin (-x) := by
                have h1 : Real.arcsin x = -Real.arcsin (-x) := by rw [Real.arcsin_neg, neg_neg]
                rw [h1, abs_neg, abs_of_nonneg ha0]
              rw [hr, abs_of_neg hx0]
              have hle := hsin_ge (Real.arcsin (-x)) ha0 ha1
              rw [Real.sin_arcsin (by linarith [abs_le.mp hx]) (by linarith [abs_le.mp hx])] at hle; linarith
          have hmul : (8 / ρ_thin) * (2 * |(sgn * p.2.im) / ρ_base|) < 1 / 2 := by
            rw [abs_div, abs_mul, hsgn, one_mul, abs_of_pos hρ0]
            have h1 : (8 / ρ_thin) * (2 * (|p.2.im| / ρ_base)) = 16 * |p.2.im| / (ρ_thin * ρ_base) := by
              field_simp [hρt0.ne', hρ0.ne']; ring
            rw [h1, div_lt_iff₀ (by positivity : 0 < ρ_thin * ρ_base)]; nlinarith [mul_pos hρt0 hρ0]
          have hlt2 := mul_le_mul_of_nonneg_left harc_le (by positivity : (0 : ℝ) ≤ 8 / ρ_thin)
          linarith
        have hsq : ‖v_Q p.2‖ ^ 2 ≤ 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
          have h0 : (v_Q p.2 0) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v_Q p.2 0)]
          have h1 : (v_Q p.2 1) ^ 2 < (1 / 2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (v_Q p.2 1)]
          nlinarith
        nlinarith [norm_nonneg (v_Q p.2)]
      let q : StandardHandle := (⟨u_Q p, mem_closedBall_zero_iff.mpr hu_le1⟩, ⟨v_Q p.2, mem_closedBall_zero_iff.mpr hv_le1⟩)
      have hmem : C_bal.disc.extMap (Q p) ∈ range C_bal.disc.framing :=
        ⟨q, (C_bal.disc.extMap_eq q).symm⟩
      exact Set.disjoint_left.mp C_bal.disc.disjoint_K hmem
    · push Not at hlt
      dsimp only [F_c]; rw [ite_eq_right (not_lt.mpr hlt)]
      have hp_Utot := hBox_in_Utot p hz hw
      rcases hp_Utot with hpi | hpo
      · exfalso; exact absurd hpi.2 (not_lt.mpr hlt)
      · exact Set.disjoint_left.mp hW_obs ⟨g.chart p, hpo.1.1.2, rfl⟩
  -- Smooth globally bounded radial clamp on `u` (`id` on `‖u‖ ≤ 1 + ρ_n / 2`, `≤ 1 + ρ_n` everywhere)
  -- paired with strictly-monotone globally injective smooth clamp on `v` (`id` on `‖v‖ ≤ ρ_n / 2`, `< 2 * ρ_n` everywhere)!
  let radClamp (R₁ R₂ : ℝ) (x : Euc2) : Euc2 :=
    let t : ℝ := Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
    let denom : ℝ := Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2))
    denom⁻¹ • x
  have hrc_cd : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ → ContDiff ℝ ∞ (radClamp R₁ R₂) := by
    intro R₁ R₂ hR1 hR12
    have hden_pos : ∀ x : Euc2, 0 < 1 + Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) * (‖x‖ ^ 2 / R₂ ^ 2) := fun x =>
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hnsq : ContDiff ℝ ∞ (fun x : Euc2 => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
    have ht_cd : ContDiff ℝ ∞ (fun x : Euc2 => Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))) :=
      Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)
    have harg_cd : ContDiff ℝ ∞ (fun x : Euc2 =>
        1 + Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) * (‖x‖ ^ 2 / R₂ ^ 2)) :=
      contDiff_const.add (ht_cd.mul (hnsq.div_const _))
    have hsq_cd : ContDiff ℝ ∞ (fun x : Euc2 =>
        Real.sqrt (1 + Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2)) * (‖x‖ ^ 2 / R₂ ^ 2))) :=
      harg_cd.sqrt fun x => (hden_pos x).ne'
    exact (hsq_cd.inv fun x => (Real.sqrt_pos.mpr (hden_pos x)).ne').smul contDiff_id
  have hrc_eq : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ → ∀ x : Euc2, ‖x‖ ≤ R₁ → radClamp R₁ R₂ x = x := by
    intro R₁ R₂ hR1 hR12 x hx
    have hnp : (‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) (by nlinarith)
    simp only [radClamp, Real.smoothTransition.zero_of_nonpos hnp, zero_mul, add_zero, Real.sqrt_one, inv_one, one_smul]
  have hrc_le : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ → ∀ x : Euc2, ‖radClamp R₁ R₂ x‖ ≤ R₂ := by
    intro R₁ R₂ hR1 hR12 x
    have hR2 : 0 < R₂ := lt_trans hR1 hR12
    set t := Real.smoothTransition ((‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2))
    have ht0 : 0 ≤ t := Real.smoothTransition.nonneg _
    have harg_ge1 : 1 ≤ 1 + t * (‖x‖ ^ 2 / R₂ ^ 2) := by
      linarith [mul_nonneg ht0 (div_nonneg (sq_nonneg ‖x‖) (sq_nonneg R₂))]
    have hden_ge1 : 1 ≤ Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2)) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2)) := Real.sqrt_le_sqrt harg_ge1
    have hden_pos : 0 < Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2)) := by linarith
    change ‖(Real.sqrt (1 + t * (‖x‖ ^ 2 / R₂ ^ 2)))⁻¹ • x‖ ≤ R₂
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hden_pos, inv_mul_eq_div, div_le_iff₀ hden_pos]
    by_cases hx : ‖x‖ ≤ R₂
    · nlinarith [norm_nonneg x]
    · push Not at hx
      have hge1 : 1 ≤ (‖x‖ ^ 2 - R₁ ^ 2) / (R₂ ^ 2 - R₁ ^ 2) :=
        (one_le_div (by nlinarith)).mpr (by nlinarith)
      have ht1 : t = 1 := Real.smoothTransition.one_of_one_le hge1
      rw [ht1, one_mul]
      have hsq : ‖x‖ ^ 2 ≤ (R₂ * Real.sqrt (1 + ‖x‖ ^ 2 / R₂ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one, mul_div_cancel₀ _ (sq_pos_of_pos hR2).ne']
        nlinarith [sq_nonneg R₂]
      nlinarith [norm_nonneg x, mul_nonneg hR2.le (Real.sqrt_nonneg (1 + ‖x‖ ^ 2 / R₂ ^ 2))]
  let cV : ℝ := 2 * ρ_n
  have hcV_pos : 0 < cV := by dsimp [cV]; linarith
  let clampV : Euc2 → Euc2 := fun v => cV • sub1E_clamp2D (cV⁻¹ • v)
  have hclV_cd : ContDiff ℝ ∞ clampV :=
    (sub1E_clamp2D_contDiff.comp (contDiff_id.const_smul cV⁻¹)).const_smul cV
  have hclV_lt : ∀ v : Euc2, ‖clampV v‖ < 2 * ρ_n := fun v => by
    dsimp only [clampV, cV]
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [sub1E_clamp2D_norm_lt_one ((2 * ρ_n)⁻¹ • v)]
  have hclV_zero : clampV 0 = 0 := by simp [clampV, sub1E_clamp2D_zero]
  have hclV_eq : ∀ v : Euc2, ‖v‖ ≤ ρ_n / 2 → clampV v = v := fun v hv => by
    dsimp only [clampV]
    have hnorm : ‖cV⁻¹ • v‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcV_pos.le), inv_mul_le_iff₀ hcV_pos]
      dsimp [cV]; linarith
    rw [sub1E_clamp2D_eq_self hnorm, smul_smul, mul_inv_cancel₀ hcV_pos.ne', one_smul]
  have hclV_inj : Injective clampV := fun v₁ v₂ hEq => by
    have h1 := smul_right_injective Euc2 hcV_pos.ne' hEq
    exact smul_right_injective Euc2 (inv_ne_zero hcV_pos.ne') (sub1E_clamp2D_inj h1)
  let Φ_cl : Euc4 → complexTwoSpace := fun z =>
    (euc2ToComplex_A9 (radClamp (1 + ρ_n / 2) (1 + ρ_n) (euc4ToEuc2Prod z).1),
     euc2ToComplex_A9 (clampV (euc4ToEuc2Prod z).2))
  have hΦcl_cd : ContDiff ℝ ∞ Φ_cl :=
    (euc2ToComplex_A9.contDiff.comp ((hrc_cd (by linarith) (by linarith)).comp euc4FstCLM.contDiff)).prodMk
      (euc2ToComplex_A9.contDiff.comp (hclV_cd.comp euc4SndCLM.contDiff))
  have hΦcl_box : ∀ z : Euc4, ‖(Φ_cl z).1‖ ≤ 1 + ρ_n ∧ ‖(Φ_cl z).2‖ ≤ 2 * ρ_n := fun z => by
    simp only [Φ_cl, LinearIsometryEquiv.norm_map]
    exact ⟨hrc_le (by linarith) (by linarith) _, (hclV_lt _).le⟩
  have hΦcl_eq : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ρ_n / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_n / 2 →
      Φ_cl z = complexTwoToEuc4CLE_A8.symm z := fun z h1 h2 => by
    have hrc1 : radClamp (1 + ρ_n / 2) (1 + ρ_n) (euc4ToEuc2Prod z).1 = (euc4ToEuc2Prod z).1 :=
      hrc_eq (by linarith) (by linarith) _ h1
    simp only [Φ_cl, hrc1, hclV_eq _ h2]
    apply complexTwoToEuc4CLE_A8.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, complexTwoToEuc4CLE_A8_apply]
    have hinv : ∀ u : Euc2, complexToEuc2CLE_A8 (euc2ToComplex_A9 u) = u := fun u => by
      apply PiLp.ext; intro i; fin_cases i <;> simp [complexToEuc2CLE_A8, mkEuc2, euc2ToComplex_A9]
    rw [hinv, hinv, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΦcl_euc2Prod_symm : ∀ u v : Euc2,
      complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, v)) = (euc2ToComplex_A9 u, euc2ToComplex_A9 v) := by
    intro u v
    apply complexTwoToEuc4CLE_A8.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, complexTwoToEuc4CLE_A8_apply]
    have hinv : ∀ w : Euc2, complexToEuc2CLE_A8 (euc2ToComplex_A9 w) = w := fun w => by
      apply PiLp.ext; intro i; fin_cases i <;> simp [complexToEuc2CLE_A8, mkEuc2, euc2ToComplex_A9]
    rw [hinv, hinv]
  let E_ex : Euc4 → M := F_c ∘ Φ_cl
  have hEex_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_ex := by
    intro z
    exact (hFc_cd.contMDiffAt (hUtot_o.mem_nhds (hBox_in_Utot _ (hΦcl_box z).1 (hΦcl_box z).2))).comp z
      hΦcl_cd.contMDiff.contMDiffAt
  have hEex_not_K : ∀ z : Euc4, E_ex z ∉ K_obs := fun z => hBox_not_K _ (hΦcl_box z).1 (hΦcl_box z).2
  -- Bijective `fderiv` of `Φ_cl` on `{‖(euc4ToEuc2Prod z).1‖ < 1 + ρ_n / 2}` (which contains ALL `StandardHandle`!).
  have hscaleV_bij : ∀ c : ℝ, c ≠ 0 → ∀ z : Euc4, Function.Bijective (fderiv ℝ (scaleV4D c) z) := by
    intro c hc z
    let L : Euc4 ≃L[ℝ] Euc4 :=
      { toFun := scaleV4D c
        invFun := scaleV4D c⁻¹
        map_add' := fun x y => by ext i; fin_cases i <;> simp [scaleV4D, euc4ToEuc2Prod, euc2ProdToEuc4, mul_add]
        map_smul' := fun r x => by ext i; fin_cases i <;> simp [scaleV4D, euc4ToEuc2Prod, euc2ProdToEuc4] <;> ring
        left_inv := fun x => by ext i; fin_cases i <;> simp [scaleV4D, euc4ToEuc2Prod, euc2ProdToEuc4, inv_mul_cancel_left₀ hc]
        right_inv := fun x => by ext i; fin_cases i <;> simp [scaleV4D, euc4ToEuc2Prod, euc2ProdToEuc4, mul_inv_cancel_left₀ hc]
        continuous_toFun := (contDiff_scaleV4D c).continuous
        continuous_invFun := (contDiff_scaleV4D c⁻¹).continuous }
    change Function.Bijective (fderiv ℝ L.toContinuousLinearMap z)
    rw [L.toContinuousLinearMap.fderiv]; exact L.bijective
  have hΦcl_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ Φ_cl (handleToEuc4 p)) := by
    intro p
    let Ψ_loc : Euc4 → complexTwoSpace := fun z =>
      complexTwoToEuc4CLE_A8.symm (scaleV4D cV (sub1E_clamp4D (scaleV4D cV⁻¹ z)))
    have hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 + ρ_n / 2 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.1.2]
    have hev : Φ_cl =ᶠ[𝓝 (handleToEuc4 p)] Ψ_loc := by
      filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hlt] with z hz
      have h1 : radClamp (1 + ρ_n / 2) (1 + ρ_n) (euc4ToEuc2Prod z).1 = (euc4ToEuc2Prod z).1 :=
        hrc_eq (by linarith) (by linarith) _ hz.le
      dsimp only [Φ_cl, Ψ_loc]
      rw [h1]
      have hsc : scaleV4D cV (sub1E_clamp4D (scaleV4D cV⁻¹ z)) =
          euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, clampV (euc4ToEuc2Prod z).2) := by
        simp only [scaleV4D, sub1E_clamp4D_euc2Prod, euc4ToEuc2Prod_euc2ProdToEuc4, clampV]
      rw [hsc, hΦcl_euc2Prod_symm]
    rw [hev.fderiv_eq]
    have hfd : fderiv ℝ Ψ_loc (handleToEuc4 p) =
        (complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap).comp
          ((fderiv ℝ (scaleV4D cV) (sub1E_clamp4D (scaleV4D cV⁻¹ (handleToEuc4 p)))).comp
            ((fderiv ℝ sub1E_clamp4D (scaleV4D cV⁻¹ (handleToEuc4 p))).comp
              (fderiv ℝ (scaleV4D cV⁻¹) (handleToEuc4 p)))) := by
      have hd1 := ((contDiff_scaleV4D cV⁻¹).differentiable (by simp) (handleToEuc4 p)).hasFDerivAt
      have hd2 := (sub1E_clamp4D_contDiff.differentiable (by simp) (scaleV4D cV⁻¹ (handleToEuc4 p))).hasFDerivAt
      have hd3 := ((contDiff_scaleV4D cV).differentiable (by simp) (sub1E_clamp4D (scaleV4D cV⁻¹ (handleToEuc4 p)))).hasFDerivAt
      have hd4 := complexTwoToEuc4CLE_A8.symm.toContinuousLinearMap.hasFDerivAt
        (x := scaleV4D cV (sub1E_clamp4D (scaleV4D cV⁻¹ (handleToEuc4 p))))
      exact (hd4.comp (handleToEuc4 p) (hd3.comp (handleToEuc4 p) (hd2.comp (handleToEuc4 p) hd1))).fderiv
    rw [hfd]
    exact complexTwoToEuc4CLE_A8.symm.bijective.comp ((hscaleV_bij cV hcV_pos.ne' _).comp
      ((sub1E_clamp4D_bij_fderiv _).comp (hscaleV_bij cV⁻¹ (inv_ne_zero hcV_pos.ne') _)))
  have hEex_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_ex (handleToEuc4 p)) ∘ E_ex) (handleToEuc4 p)) := by
    intro p
    have hp_Utot : Φ_cl (handleToEuc4 p) ∈ U_tot := hBox_in_Utot _ (hΦcl_box _).1 (hΦcl_box _).2
    have hcd_fc : ContDiffAt ℝ ∞ (chartAt Euc4 (F_c (Φ_cl (handleToEuc4 p))) ∘ F_c) (Φ_cl (handleToEuc4 p)) :=
      contMDiffAt_iff_contDiffAt.mp <|
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFc_cd.contMDiffAt (hUtot_o.mem_nhds hp_Utot))
    have hcomp : (chartAt Euc4 (E_ex (handleToEuc4 p)) ∘ E_ex) =
        (chartAt Euc4 (F_c (Φ_cl (handleToEuc4 p))) ∘ F_c) ∘ Φ_cl := rfl
    rw [hcomp, fderiv_comp _ (hcd_fc.differentiableAt (by simp)) (hΦcl_cd.differentiable (by simp) _)]
    exact (hFc_bij _ hp_Utot).comp (hΦcl_bij p)
  -- Exact collar germ near `attachingCircle`!
  have hEex_collar : (Φ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (E_ex ∘ complexTwoToEuc4CLE_A8) := by
    let V_col : Set complexTwoSpace :=
      U_out_c ∩ {p : complexTwoSpace | ‖p.1‖ < 1 + ρ_n / 2} ∩ {p : complexTwoSpace | ‖p.2‖ < ρ_n / 2}
    have hVcol_o : IsOpen V_col :=
      (hUout_c_o.inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    have hAtt_Vcol : attachingCircle ⊆ V_col := fun p hp => by
      obtain ⟨hz1, hw0⟩ := attachingCircle_iff.mp hp
      have hz_n : ‖p.1‖ = 1 := hz1
      exact ⟨⟨hAtt_sub_Uout hp, by change ‖p.1‖ < _; linarith⟩, by change ‖p.2‖ < _; rw [hw0, norm_zero]; positivity⟩
    refine Filter.eventually_of_mem (hVcol_o.mem_nhdsSet.mpr hAtt_Vcol) fun p hp => ?_
    change Φ (g.chart p) = F_c (Φ_cl (complexTwoToEuc4CLE_A8 p))
    have h1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).1‖ ≤ 1 + ρ_n / 2 := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
      have hlt : ‖p.1‖ < 1 + ρ_n / 2 := hp.1.2
      exact hlt.le
    have h2 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).2‖ ≤ ρ_n / 2 := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
      have hlt : ‖p.2‖ < ρ_n / 2 := hp.2
      exact hlt.le
    rw [hΦcl_eq _ h1 h2, ContinuousLinearEquiv.symm_apply_apply, hFc_out_eq p hp.1.1]
  -- Construct `b_ex : FramedDiskBoundary M K_obs` and `C_ex : CInfFramedDisc b_ex`!
  have hb_att_in_Uout : ∀ p : attachingRegion, Φ_cl (handleToEuc4 p.1) ∈ U_out_c := by
    intro p
    have hu1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrc1 : radClamp (1 + ρ_n / 2) (1 + ρ_n) p.1.1.1 = p.1.1.1 :=
      hrc_eq (by linarith) (by linarith) _ (by linarith)
    have hp_norm1 : ‖(Φ_cl (handleToEuc4 p.1)).1‖ = 1 := by
      simp only [Φ_cl, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hrc1, LinearIsometryEquiv.norm_map, hu1]
    have hp_Utot := hBox_in_Utot _ (hΦcl_box (handleToEuc4 p.1)).1 (hΦcl_box (handleToEuc4 p.1)).2
    rcases hp_Utot with hpi | hpo
    · exfalso; have hlt := hpi.2; change ‖(Φ_cl (handleToEuc4 p.1)).1‖ < _ at hlt; linarith
    · exact hpo
  have hb_inj : Injective (fun p : attachingRegion => E_ex (handleToEuc4 p.1)) := by
    intro p₁ p₂ hEq
    have h1 := hb_att_in_Uout p₁; have h2 := hb_att_in_Uout p₂
    have hEq' : Φ (g.chart (Φ_cl (handleToEuc4 p₁.1))) = Φ (g.chart (Φ_cl (handleToEuc4 p₂.1))) := by
      simpa only [E_ex, Function.comp_def, hFc_out_eq _ h1, hFc_out_eq _ h2] using hEq
    have hgEq := hΦ_inj h1.1.1.2 h2.1.1.2 hEq'
    have hΦEq := hOg_diffeo.injOn h1.1.1.1 h2.1.1.1 hgEq
    have hrc1 : radClamp (1 + ρ_n / 2) (1 + ρ_n) p₁.1.1.1 = p₁.1.1.1 :=
      hrc_eq (by linarith) (by linarith) _ (by linarith [mem_sphere_zero_iff_norm.mp p₁.2])
    have hrc2 : radClamp (1 + ρ_n / 2) (1 + ρ_n) p₂.1.1.1 = p₂.1.1.1 :=
      hrc_eq (by linarith) (by linarith) _ (by linarith [mem_sphere_zero_iff_norm.mp p₂.2])
    have hfst : p₁.1.1.1 = p₂.1.1.1 := by
      have := congrArg Prod.fst hΦEq
      simp only [Φ_cl, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hrc1, hrc2] at this
      exact euc2ToComplex_A9.injective this
    have hsnd : p₁.1.2.1 = p₂.1.2.1 := by
      have := congrArg Prod.snd hΦEq
      simp only [Φ_cl, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at this
      exact hclV_inj (euc2ToComplex_A9.injective this)
    exact Subtype.ext (Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd))
  let b_ex : FramedDiskBoundary M K_obs :=
    { map := fun p : attachingRegion => E_ex (handleToEuc4 p.1)
      isEmbedding := (hEex_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hb_inj |>.isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ => by subst hp; exact hEex_not_K _ }
  let C_ex : CInfFramedDisc b_ex :=
    cinfFramedDisc_of_global_smooth_l4 b_ex E_ex hEex_cd (fun _ => rfl)
      (Set.disjoint_left.mpr fun _ ⟨z, _, hz⟩ => by subst hz; exact hEex_not_K z) hEex_bij
  -- Step 4: Exact core formulas on `‖u‖ < 1 - ρ_base` and `1 - ρ_base ≤ ‖u‖ ≤ 1`, and double-point bijection via `h_rad`!
  have hCore_Fc : ∀ u : Euc2, ‖u‖ ≤ 1 → discCoreMap4D C_ex u = F_c (euc2ToComplex_A9 u, 0) := by
    intro u hu
    change F_c (Φ_cl (euc2ProdToEuc4 (u, 0))) = F_c (euc2ToComplex_A9 u, 0)
    have hrc_u : radClamp (1 + ρ_n / 2) (1 + ρ_n) u = u := hrc_eq (by linarith) (by linarith) u (by linarith)
    congr 1
    simp only [Φ_cl, euc4ToEuc2Prod_euc2ProdToEuc4, hrc_u, hclV_zero, map_zero]
  have hCore_in : ∀ u : Euc2, ‖u‖ < 1 - ρ_base →
      discCoreMap4D C_ex u = discCoreMap4D C_bal.disc (h_rad u) := by
    intro u hu
    rw [hCore_Fc u (by linarith)]
    have hQv0 : v_Q 0 = 0 := by ext i; fin_cases i <;> simp [v_Q]
    by_cases hlt : ‖u‖ < 1 - (3 / 2 : ℝ) * ρ_base
    · dsimp only [F_c]; rw [LinearIsometryEquiv.norm_map, ite_eq_left hlt]
      change C_bal.disc.extMap (euc2ProdToEuc4 (h_rad u, v_Q 0)) = C_bal.disc.extMap (euc2ProdToEuc4 (h_rad u, 0))
      rw [hQv0]
    · push Not at hlt
      dsimp only [F_c]; rw [LinearIsometryEquiv.norm_map, ite_eq_right (not_lt.mpr hlt)]
      have hhi : 1 - 2 * ρ_base ≤ ‖euc2ToComplex_A9 u‖ := by rw [LinearIsometryEquiv.norm_map]; linarith
      have hhn : ‖h_rad u‖ = ‖u‖ + ρ_base := by
        rw [hhrad_norm, hψ_one _ (by linarith), one_mul]
      have hhu_le1 : ‖h_rad u‖ ≤ 1 := by linarith
      have hhu_rc : r_col ≤ ‖h_rad u‖ := by linarith
      let q : StandardHandle := (⟨h_rad u, mem_closedBall_zero_iff.mpr hhu_le1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hq_eq : handleToEuc4 q = Q (euc2ToComplex_A9 u, 0) := by
        change euc2ProdToEuc4 (h_rad u, 0) = euc2ProdToEuc4 (h_rad u, v_Q 0); rw [hQv0]
      change Φ (g.chart (euc2ToComplex_A9 u, 0)) = C_bal.disc.extMap (handleToEuc4 q)
      rw [C_bal.disc.extMap_eq q, hC_col q hhu_rc, hq_eq,
        hQ_rightInv (euc2ToComplex_A9 u, 0) hhi (by simp [hρt0, hρ0]) (by simp [hρt0, hρ0])]
  have hCore_out : ∀ u : Euc2, 1 - ρ_base ≤ ‖u‖ → ‖u‖ ≤ 1 →
      discCoreMap4D C_ex u = Φ (g.chart (euc2ToComplex_A9 u, 0)) := by
    intro u hlo hhi
    rw [hCore_Fc u hhi]
    dsimp only [F_c]
    rw [LinearIsometryEquiv.norm_map, ite_eq_right (by linarith : ¬ ‖u‖ < 1 - (3 / 2 : ℝ) * ρ_base)]
  have hhrad_lt1 : ∀ u : Euc2, ‖u‖ < 1 - ρ_base → ‖h_rad u‖ < 1 := fun u hu => by
    rw [hhrad_norm]; nlinarith [hψ_le_one ‖u‖]
  have hhrad_surj : ∀ y ∈ OpenD2, ∃ u : Euc2, ‖u‖ < 1 - ρ_base ∧ h_rad u = y := by
    intro y hy
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    by_cases hy0 : y = 0
    · refine ⟨0, by rw [norm_zero]; linarith, ?_⟩
      rw [hy0]; exact hhrad_zero_nhd.self_of_nhds
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let fr : ℝ → ℝ := fun r => r + ψ_rad r * ρ_base
      have hfr_cont : ContinuousOn fr (Icc 0 (1 - ρ_base)) :=
        (continuous_id.add (hψ_cd.continuous.mul continuous_const)).continuousOn
      have hfr0 : fr 0 = 0 := by simp [fr, hψ_zero 0 (by positivity)]
      have hfr1 : fr (1 - ρ_base) = 1 := by
        dsimp [fr]; rw [hψ_one (1 - ρ_base) (by linarith)]; ring
      have hmem_iv : ‖y‖ ∈ Icc (fr 0) (fr (1 - ρ_base)) := ⟨by rw [hfr0]; exact hy_pos.le, by rw [hfr1]; exact hy1.le⟩
      obtain ⟨r, ⟨hr0, hr1⟩, hfr_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 1 - ρ_base) hfr_cont hmem_iv
      have hr_pos : 0 < r := by
        by_contra hle; push Not at hle
        have hr_z : r = 0 := le_antisymm hle hr0
        rw [hr_z, hfr0] at hfr_eq; linarith
      have hr_lt : r < 1 - ρ_base := by
        by_contra hge; push Not at hge
        have hr_e : r = 1 - ρ_base := le_antisymm hr1 hge
        rw [hr_e, hfr1] at hfr_eq; linarith
      let u : Euc2 := (r / ‖y‖) • y
      have hu_norm : ‖u‖ = r := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hy_pos.le),
          div_mul_cancel₀ _ hy_pos.ne']
      refine ⟨u, by rw [hu_norm]; exact hr_lt, ?_⟩
      have huQ := huQ_eq_pos (euc2ToComplex_A9 u, 0) (by rw [LinearIsometryEquiv.norm_map, hu_norm]; exact hr_pos)
      change u_Q (euc2ToComplex_A9 u, 0) = y
      rw [huQ, LinearIsometryEquiv.norm_map, hu_norm, LinearIsometryEquiv.symm_apply_apply]
      simp only [Complex.zero_im, sq, zero_mul, sub_zero, Real.sqrt_mul_self hρ0.le, u, smul_smul]
      have hfac : (1 + ψ_rad r * ρ_base / r) * (r / ‖y‖) = 1 := by
        have h1 : (1 + ψ_rad r * ρ_base / r) * (r / ‖y‖) = fr r / ‖y‖ := by
          dsimp only [fr]; field_simp [hr_pos.ne', hy_pos.ne']
        rw [h1, hfr_eq, div_self hy_pos.ne']
      rw [hfac, one_smul]
  have hDP_in : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_ex u = discCoreMap4D C_ex v → ‖u‖ < 1 - ρ_base ∧ ‖v‖ < 1 - ρ_base := by
    intro u hu v hv huv hEq
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    by_cases hu_in : ‖u‖ < 1 - ρ_base
    · refine ⟨hu_in, ?_⟩
      by_contra hv_ge; push Not at hv_ge
      rw [hCore_in u hu_in, hCore_out v hv_ge hv1] at hEq
      have hmemL : discCoreMap4D C_bal.disc (h_rad u) ∈ C_bal.disc.core '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2} :=
        ⟨⟨h_rad u, mem_closedBall_zero_iff.mpr (hhrad_lt1 u hu_in).le⟩, mem_ball_zero_iff.mpr (hhrad_lt1 u hu_in),
          (discCoreMap4D_eq_core C_bal.disc _).symm⟩
      have hmemR : Φ (g.chart (euc2ToComplex_A9 v, 0)) ∈
          Φ '' (g.chart '' ({z : ℂ | 1 - ρ_base ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) :=
        ⟨g.chart (euc2ToComplex_A9 v, 0), ⟨(euc2ToComplex_A9 v, 0),
          ⟨⟨by rw [LinearIsometryEquiv.norm_map]; exact hv_ge, by rw [LinearIsometryEquiv.norm_map]; exact hv1⟩, rfl⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hC_disj_outer hmemL (hEq ▸ hmemR)
    · push Not at hu_in
      exfalso
      by_cases hv_in : ‖v‖ < 1 - ρ_base
      · rw [hCore_out u hu_in hu1, hCore_in v hv_in] at hEq
        have hmemL : discCoreMap4D C_bal.disc (h_rad v) ∈ C_bal.disc.core '' {x : ClosedD2 | (x : Euc2) ∈ OpenD2} :=
          ⟨⟨h_rad v, mem_closedBall_zero_iff.mpr (hhrad_lt1 v hv_in).le⟩, mem_ball_zero_iff.mpr (hhrad_lt1 v hv_in),
            (discCoreMap4D_eq_core C_bal.disc _).symm⟩
        have hmemR : Φ (g.chart (euc2ToComplex_A9 u, 0)) ∈
            Φ '' (g.chart '' ({z : ℂ | 1 - ρ_base ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) :=
          ⟨g.chart (euc2ToComplex_A9 u, 0), ⟨(euc2ToComplex_A9 u, 0),
            ⟨⟨by rw [LinearIsometryEquiv.norm_map]; exact hu_in, by rw [LinearIsometryEquiv.norm_map]; exact hu1⟩, rfl⟩, rfl⟩, rfl⟩
        exact Set.disjoint_left.mp hC_disj_outer hmemL (hEq.symm ▸ hmemR)
      · push Not at hv_in
        rw [hCore_out u hu_in hu1, hCore_out v hv_in hv1] at hEq
        have hm1 : (euc2ToComplex_A9 u, (0 : ℂ)) ∈ K_out_c :=
          ⟨⟨by rw [LinearIsometryEquiv.norm_map]; linarith, by rw [LinearIsometryEquiv.norm_map]; exact hu1⟩, rfl⟩
        have hm2 : (euc2ToComplex_A9 v, (0 : ℂ)) ∈ K_out_c :=
          ⟨⟨by rw [LinearIsometryEquiv.norm_map]; linarith, by rw [LinearIsometryEquiv.norm_map]; exact hv1⟩, rfl⟩
        have hgEq := hΦ_inj (hKout_OgW hm1).2 (hKout_OgW hm2).2 hEq
        have hpEq := hOg_diffeo.injOn (hKout_OgW hm1).1 (hKout_OgW hm2).1 hgEq
        exact huv (euc2ToComplex_A9.injective (congrArg Prod.fst hpEq))
  have hSign_eq : ∀ u v : Euc2, ‖u‖ < 1 - ρ_base → ‖v‖ < 1 - ρ_base →
      discCoreMap4D C_ex u = discCoreMap4D C_ex v →
      manifoldTransverseSign4D orient (discCoreMap4D C_ex) (discCoreMap4D C_ex) u v =
        manifoldTransverseSign4D orient (discCoreMap4D C_bal.disc) (discCoreMap4D C_bal.disc) (h_rad u) (h_rad v) := by
    intro u v hu hv hEq
    have hev_u : discCoreMap4D C_ex =ᶠ[𝓝 u] (discCoreMap4D C_bal.disc ∘ h_rad) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hu) fun w hw => hCore_in w hw
    have hev_v : discCoreMap4D C_ex =ᶠ[𝓝 v] (discCoreMap4D C_bal.disc ∘ h_rad) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hv) fun w hw => hCore_in w hw
    rw [manifoldTransverseSign4D_congr_nhds orient hev_u hev_v]
    have hcore_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_bal.disc) :=
      C_bal.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C_bal.disc (h_rad u)) ∘ discCoreMap4D C_bal.disc) (h_rad u) :=
      (contMDiffAt_iff_contDiffAt.mp <|
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          hcore_cd.contMDiffAt).differentiableAt (by simp)
    have hEq_bal : discCoreMap4D C_bal.disc (h_rad u) = discCoreMap4D C_bal.disc (h_rad v) := by
      rw [← hCore_in u hu, ← hCore_in v hv]; exact hEq
    have hβ_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D C_bal.disc (h_rad u)) ∘ discCoreMap4D C_bal.disc) (h_rad v) := by
      rw [hEq_bal]
      exact (contMDiffAt_iff_contDiffAt.mp <|
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          hcore_cd.contMDiffAt).differentiableAt (by simp)
    have hdet_u : 0 < LinearMap.det (fderiv ℝ h_rad u).toLinearMap :=
      hhrad_det_pos u (mem_ball_zero_iff.mpr (by linarith))
    have hdet_v : 0 < LinearMap.det (fderiv ℝ h_rad v).toLinearMap :=
      hhrad_det_pos v (mem_ball_zero_iff.mpr (by linarith))
    rw [manifoldTransverseSign4D_comp_diffeo_left orient hα_diff (hhrad_cd.differentiable (by simp) u) hdet_u.ne',
      ite_eq_left hdet_u, one_mul,
      manifoldTransverseSign4D_comp_diffeo_right orient hβ_diff (hhrad_cd.differentiable (by simp) v) hdet_v.ne',
      ite_eq_left hdet_v, one_mul]
  have hDP_fin_bal : (orderedDPSet4D (discCoreMap4D C_bal.disc)).Finite := by
    refine (hC_fin.image fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)).subset ?_
    rintro ⟨a, b⟩ ⟨ha, hb, hab, hEq⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), ⟨fun h => hab (congrArg Subtype.val h),
      by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
  have hDP_fin_ex : (orderedDPSet4D (discCoreMap4D C_ex)).Finite := by
    have hinj2 : Injective (fun p : Euc2 × Euc2 => (h_rad p.1, h_rad p.2)) :=
      fun p₁ p₂ hEq => Prod.ext (hhrad_inj (congrArg Prod.fst hEq)) (hhrad_inj (congrArg Prod.snd hEq))
    refine hDP_fin_bal.preimage hinj2.injOn |>.subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    obtain ⟨hur, hvr⟩ := hDP_in u hu v hv huv hEq
    refine ⟨mem_closedBall_zero_iff.mpr (hhrad_lt1 u hur).le,
      mem_closedBall_zero_iff.mpr (hhrad_lt1 v hvr).le,
      fun h => huv (hhrad_inj h), ?_⟩
    rw [← hCore_in u hur, ← hCore_in v hvr]; exact hEq
  have hSum_zero : discSelfInterSignSum orient C_ex = 0 := by
    rw [← hC_bal]
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x => C_ex.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C_ex from rfl,
      show (fun x => C_bal.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C_bal.disc from rfl]
    simp only [hDP_fin_ex, hDP_fin_bal, ↓reduceDIte]; congr 1
    refine Finset.sum_bij (fun p _ => (h_rad p.1, h_rad p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hDP_fin_ex.mem_toFinset.mp hp
      obtain ⟨hur, hvr⟩ := hDP_in p.1 hu p.2 hv huv hEq
      exact hDP_fin_bal.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (hhrad_lt1 p.1 hur).le,
        mem_closedBall_zero_iff.mpr (hhrad_lt1 p.2 hvr).le,
        fun h => huv (hhrad_inj h),
        by rw [← hCore_in p.1 hur, ← hCore_in p.2 hvr]; exact hEq⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (hhrad_inj (congrArg Prod.fst hEq)) (hhrad_inj (congrArg Prod.snd hEq))
    · intro q hq
      obtain ⟨ha, hb, hab, hEq⟩ := hDP_fin_bal.mem_toFinset.mp hq
      have hopen := hC_dp_open ⟨q.1, ha⟩ ⟨q.2, hb⟩ (fun h => hab (congrArg Subtype.val h))
        (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq)
      obtain ⟨u, hur, huEq⟩ := hhrad_surj q.1 (mem_ball_zero_iff.mpr hopen.1)
      obtain ⟨v, hvr, hvEq⟩ := hhrad_surj q.2 (mem_ball_zero_iff.mpr hopen.2)
      refine ⟨(u, v), hDP_fin_ex.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (by linarith),
        mem_closedBall_zero_iff.mpr (by linarith),
        fun h => hab (by have huv : u = v := h; rw [← huEq, ← hvEq, huv]), ?_⟩, Prod.ext huEq hvEq⟩
      rw [hCore_in u hur, hCore_in v hvr, huEq, hvEq]; exact hEq
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hDP_fin_ex.mem_toFinset.mp hp
      obtain ⟨hur, hvr⟩ := hDP_in p.1 hu p.2 hv huv hEq
      exact hSign_eq p.1 p.2 hur hvr hEq
  refine ⟨b_ex, C_ex, hEex_collar,
    fun u hu => hEex_bij (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
    fun u hu v hv huv hEq => let ⟨hur, hvr⟩ := hDP_in u hu v hv huv hEq; ⟨by linarith, by linarith⟩,
    fun u hu v hv huv hEq => ?_,
    fun u hu v hv w hw h12 h13 => ?_,
    hSum_zero, ?_, ?_⟩
  · obtain ⟨hur, hvr⟩ := hDP_in u hu v hv huv hEq
    have hEq_bal : discCoreMap4D C_bal.disc (h_rad u) = discCoreMap4D C_bal.disc (h_rad v) := by
      rw [← hCore_in u hur, ← hCore_in v hvr]; exact hEq
    have htr_bal := hC_transv ⟨h_rad u, mem_closedBall_zero_iff.mpr (hhrad_lt1 u hur).le⟩
      ⟨h_rad v, mem_closedBall_zero_iff.mpr (hhrad_lt1 v hvr).le⟩
      (fun h => huv (hhrad_inj (congrArg Subtype.val h)))
      (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq_bal)
    have hsgn_ne := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_bal).mpr htr_bal
    rw [← hSign_eq u v hur hvr hEq] at hsgn_ne
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsgn_ne
  · by_contra hnot; push Not at hnot
    obtain ⟨hur, hvr⟩ := hDP_in u hu v hv hnot.1 h12
    obtain ⟨_, hwr⟩ := hDP_in u hu w hw hnot.2.1 h13
    have h12' : C_bal.disc.core ⟨h_rad u, mem_closedBall_zero_iff.mpr (hhrad_lt1 u hur).le⟩ =
        C_bal.disc.core ⟨h_rad v, mem_closedBall_zero_iff.mpr (hhrad_lt1 v hvr).le⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, ← hCore_in u hur, ← hCore_in v hvr]; exact h12
    have h13' : C_bal.disc.core ⟨h_rad u, mem_closedBall_zero_iff.mpr (hhrad_lt1 u hur).le⟩ =
        C_bal.disc.core ⟨h_rad w, mem_closedBall_zero_iff.mpr (hhrad_lt1 w hwr).le⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, ← hCore_in u hur, ← hCore_in w hwr]; exact h13
    rcases hC_nt _ _ _ h12' h13' with h | h | h
    · exact hnot.1 (hhrad_inj (congrArg Subtype.val h))
    · exact hnot.2.1 (hhrad_inj (congrArg Subtype.val h))
    · exact hnot.2.2 (hhrad_inj (congrArg Subtype.val h))
  · intro u hu
    change discCoreMap4D C_ex u ∈ Ω_int
    by_cases hur : ‖u‖ < 1 - ρ_base
    · rw [hCore_in u hur]
      exact hC_in_Ω ⟨⟨h_rad u, mem_closedBall_zero_iff.mpr (hhrad_lt1 u hur).le⟩,
        mem_ball_zero_iff.mpr (hhrad_lt1 u hur), (discCoreMap4D_eq_core C_bal.disc _).symm⟩
    · push Not at hur
      rw [hCore_out u hur hu.le]
      exact hg_in_Ω ⟨g.chart (euc2ToComplex_A9 u, 0), ⟨(euc2ToComplex_A9 u, 0),
        ⟨⟨by rw [LinearIsometryEquiv.norm_map]; linarith, by rw [LinearIsometryEquiv.norm_map]; exact hu⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨u, rfl⟩
    rw [← discCoreMap4D_eq_core]
    by_cases hur : ‖(u : Euc2)‖ < 1 - ρ_base
    · left; rw [hCore_in u.1 hur]
      exact ⟨⟨h_rad u.1, mem_closedBall_zero_iff.mpr (hhrad_lt1 u.1 hur).le⟩, (discCoreMap4D_eq_core C_bal.disc _).symm⟩
    · push Not at hur
      right; rw [hCore_out u.1 hur (mem_closedBall_zero_iff.mp u.2)]
      refine ⟨g.chart (euc2ToComplex_A9 u.1, 0), ⟨(euc2ToComplex_A9 u.1, 0), ⟨?_, rfl⟩, rfl⟩, rfl⟩
      change 1 - 2 * ρ_base ≤ ‖euc2ToComplex_A9 u.1‖ ∧ ‖euc2ToComplex_A9 u.1‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map]
      exact ⟨by linarith, mem_closedBall_zero_iff.mp u.2⟩

end PolarCollarCapToExactCollar

#print axioms p1bStep3_uniEng_stage2DualSphere_thinFpatch
#print axioms p1bStep3_uniEng_stage2DualSphere_avoid_r2Tori
#print axioms p1bStep3_uniEng_polarCollar_cap_to_exactCollar

end Poincare4DModern.Core
