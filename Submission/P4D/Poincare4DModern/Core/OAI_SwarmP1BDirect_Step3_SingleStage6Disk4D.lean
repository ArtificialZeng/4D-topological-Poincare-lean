import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_PolarInvGlue4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6OuterContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_LiftHelpers4D
import Submission.P4D.OAI.DifferentialTopology.Handles.BoundaryCollars

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 6A-2a: Embedded Stage-6 Model Disks (Breakthrough A)

Constructs pairwise-disjoint open model rooms `U_priv j` (for `(-)`-side Stage-5 outlets) and
shrunk `U_mod' t` (for `(+)`-side terminals) together with globally embedded model disks
`D_parent j : ambientSelfMap` (`DiffeoOn`, `SameBoundaryGerm`, `D_parent j '' zeroSlice (ball 0 1) ⊆ U_priv j`):
1. **`p1bStep3_single_stage6_embedded_modelDisk`**: contracts any single `r₆ : TowerStage .partiallyCapped`
   along its untwisted `.second` outlets using `D_o` + `p1bStep3_asymContractB_embedded_4d` +
   `p1bStep3_polarCollar_rightInv_glue` (and `surface_of_no_sites` when `r₆.surface.sites.sites = ∅`).
2. **`p1bStep3_stage5_outletCollar_props`**: proves that for any `.uncapped` Stage-5 `r₅`, thin inward
   collars of `r₅.outletCircle i₅` avoid `r₅.support` and avoid sibling inward collars (using
   opposite signs of `TorusFactor.signedDistance (1 - ‖z‖)` on the same handle torus).
3. **`p1bStep3_stage6_embedded_modelDisk`**: applies `exists_separated_open_nbhds_of_closure_disjoint_A8`
   and `p1bStep3_single_stage6_embedded_modelDisk` to produce `(U_priv, U_mod', D_parent)` for all
   `(-)`-side Stage-5 outlets of `T6 : P1BDirectRerootedSixLevel D H5.U k`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Single Stage-6 Embedded Model Disk in `ℂ²` -/

section SingleStage6ModelDisk

private lemma p1bStep3_annulus_mem_image_disj_innerCore
    (r : FramedSurface) {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η) :
    let K_s0 : Set complexTwoSpace := r.chart '' ((r.sites.planeInclusion ''
          (r.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
    let R_half : Set complexTwoSpace := r.attachingBoundary.chart '' (closedUnitAnnulus (1 - η / 16) ×ˢ ({(0 : ℂ)} : Set ℂ))
    R_half ⊆ r.image ∧ Disjoint K_s0 R_half := by
  intro K_s0 R_half
  have hmem_pd : ∀ z : ℂ, 1 - η / 16 ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ r.sites.puncturedDisk := fun z hlo hhi => by
    refine ⟨mem_closedUnitDisk_iff.mpr hhi, fun hmem => ?_⟩
    rcases mem_iUnion₂.mp hmem with ⟨p, hp, x, hx, hzx⟩
    have h1 := hη_sites p hp
    have hdist : ‖z - p.center‖ < p.radius := by
      rw [← hzx]; change ‖(p.center + p.radius • x) - p.center‖ < p.radius
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le]
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      nlinarith [p.radius_pos]
    have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
    linarith [p.radius_pos]
  have hR_sub : R_half ⊆ r.image := by
    rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨r.sites.planeInclusion z, r.sites.plane_mem_surface (hmem_pd z hlo hhi), rfl⟩
  refine ⟨hR_sub, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨⟨s, w₁⟩, ⟨hs, hw₁⟩, rfl⟩ ⟨⟨z, w₂⟩, ⟨⟨hlo, hhi⟩, hw₂⟩, hEq⟩
  have hw1 : w₁ = 0 := hw₁; subst hw1
  have hw2 : w₂ = 0 := hw₂; subst hw2
  have hz_pd : z ∈ r.sites.puncturedDisk := hmem_pd z hlo hhi
  have hs_mem : s ∈ r.sites.surface := by
    rcases hs with ⟨z', ⟨hz'_pd, -⟩, rfl⟩ | htor
    · exact r.sites.plane_mem_surface hz'_pd
    · rcases mem_iUnion₂.mp htor with ⟨p, hp, t, ht, rfl⟩
      exact r.sites.torus_mem_surface hp t ht
  have heq_s : r.sites.planeInclusion z = s :=
    congrArg Prod.fst (r.diffeoOn.injOn (x₁ := (r.sites.planeInclusion z, 0)) (x₂ := (s, 0))
      ⟨r.sites.plane_mem_surface hz_pd, rfl⟩ ⟨hs_mem, rfl⟩ hEq)
  rcases hs with ⟨z', ⟨hz'_pd, hz'_le⟩, rfl⟩ | htor
  · have hzz' : z = z' := r.sites.diffeoOn_planeInclusion.injOn
      (r.sites.puncturedDisk_subset_chart hz_pd) (r.sites.puncturedDisk_subset_chart hz'_pd) heq_s
    subst hzz'
    have : ‖z‖ ≤ 1 - η / 8 := mem_closedBall_zero_iff.mp hz'_le
    linarith
  · rcases mem_iUnion₂.mp htor with ⟨p, hp, t, ht, rfl⟩
    obtain ⟨x, hx_circ, hzx, -⟩ := r.sites.exists_circle_coordinates hp hz_pd.2 ht heq_s
    have hnorm_x : ‖x‖ = 1 := mem_unitCircleSet.mp hx_circ
    have hdist : ‖z - p.center‖ = p.radius := by
      rw [hzx]; change ‖(p.center + p.radius • x) - p.center‖ = p.radius
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg p.radius_pos.le, hnorm_x, mul_one]
    have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
    linarith [hη_sites p hp, p.radius_pos]

set_option maxHeartbeats 1600000 in
/-- **Single Stage-6 Embedded Model Disk (`p1bStep3_single_stage6_embedded_modelDisk`)**:
Given a single `r₆ : TowerStage .partiallyCapped` in `ℂ²` together with pairwise-disjoint embedded
framed `.second`-outlet disks `D_o o` inside open `U_mod o` and an open room `U_priv` containing
`r₆.interiorSupport`, all `D_o o '' zeroSlice (ball 0 1)`, and a thin inward collar of `g.chart`,
builds a globally embedded model disk `D_parent` spanning `g.chart` inside `U_priv`! -/
theorem p1bStep3_single_stage6_embedded_modelDisk
    (r₆ : TowerStage .partiallyCapped)
    (g : FramedCircle)
    (hg_germ : SameBoundaryGerm r₆.surface.attachingBoundary.chart g.chart)
    (D_o : r₆.Outlet → ambientSelfMap)
    (U_mod : r₆.Outlet → Set complexTwoSpace)
    (hD_dif : ∀ o, DiffeoOn (D_o o) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ o, SameBoundaryGerm (D_o o) (r₆.outletCircle o).chart)
    (hU_open : ∀ o, IsOpen (U_mod o))
    (hU_disk : ∀ o, D_o o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod o)
    (hU_avoid : ∀ o, Disjoint (U_mod o) r₆.support)
    (hU_pair : Pairwise fun o₁ o₂ => Disjoint (U_mod o₁) (U_mod o₂))
    {U_priv : Set complexTwoSpace} (hUpriv_open : IsOpen U_priv)
    (hr₆_in_priv : r₆.interiorSupport ⊆ U_priv)
    (hD_in_priv : ∀ o, D_o o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv)
    {δ_col : ℝ} (hδcol_pos : 0 < δ_col)
    (hcol_in_priv : g.chart '' ({z : ℂ | 1 - δ_col ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ball (0 : ℂ) δ_col) ⊆ U_priv) :
    ∃ D_parent : ambientSelfMap,
      DiffeoOn D_parent (zeroSlice closedUnitDisk) ∧
      SameBoundaryGerm D_parent g.chart ∧
      D_parent '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv := by
  classical
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
    obtain ⟨O_g0, hOg0_open, hatt_Og0, hOg0_emb⟩ := g.diffeoOn.embeddingOn.extends_to_open isCompact_attachingCircle
    let O_g : Set complexTwoSpace := {x ∈ O_g0 | LocalDiffeoAt g.chart x}
    have hOg_open : IsOpen O_g := by
      rw [isOpen_iff_mem_nhds]; intro x hx
      filter_upwards [hOg0_open.mem_nhds hx.1, hx.2.near] with y hy hld
      exact ⟨hy, hld⟩
    have hatt_Og : attachingCircle ⊆ O_g := fun x hx => ⟨hatt_Og0 hx, g.diffeoOn.localDiffeoAt x hx⟩
    have hOg_inj : InjOn g.chart O_g := hOg0_emb.injOn.mono fun _ h => h.1
    obtain ⟨V_eq, hVeq_open, hatt_Veq, hVeq⟩ := _root_.mem_nhdsSet_iff_exists.mp hg_germ
    obtain ⟨ε_g, hεg_pos, hεg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open
      (hOg_open.inter hVeq_open) (subset_inter hatt_Og hatt_Veq)
    let δ_g : ℝ := min (δ_col / 8) (min (ε_g / 8) (1 / 16))
    have hδg_pos : 0 < δ_g := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hAnn_sub : closedUnitAnnulus (1 - 4 * δ_g) ×ˢ closedBall (0 : ℂ) (4 * δ_g) ⊆ O_g ∩ V_eq := by
      rintro ⟨z, w⟩ ⟨⟨hlo, hhi⟩, hw⟩
      have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
      have hdist1 : dist z (radialDirection z).val = |‖z‖ - 1| := by
        rw [dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
      refine hεg_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection z).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, hdist1, dist_zero_right, abs_of_nonpos (by linarith)]
      have hδ_ε : δ_g ≤ ε_g / 8 := (min_le_right _ _).trans (min_le_left _ _)
      exact max_lt (by linarith) (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by linarith))
    have hg_ann_eq : ∀ p ∈ closedUnitAnnulus (1 - 4 * δ_g) ×ˢ closedBall (0 : ℂ) (4 * δ_g),
        r₆.surface.attachingBoundary.chart p = g.chart p := fun p hp => hVeq (hAnn_sub hp).2
    let η : ℝ := min (η₀ / 2) (2 * δ_g)
    have hη0 : 0 < η := lt_min (by positivity) (by positivity)
    have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by have : η ≤ η₀ / 2 := min_le_left _ _; linarith [hη₀_sites p hp]
    have hη_δg : η ≤ 2 * δ_g := min_le_right _ _
    have hδg_col : δ_g ≤ δ_col / 8 := min_le_left _ _
    let K_s0 : Set complexTwoSpace := r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
    let R_half : Set complexTwoSpace := g.chart '' (closedUnitAnnulus (1 - η / 16) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hRhalf_eq : R_half = r₆.surface.attachingBoundary.chart '' (closedUnitAnnulus (1 - η / 16) ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
      ext y; constructor <;> rintro ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩
      · have hw0 : w = 0 := hw; subst hw0
        refine ⟨(z, 0), ⟨⟨hlo, hhi⟩, rfl⟩, hg_ann_eq (z, 0) ⟨⟨by linarith, hhi⟩, by simp [hδg_pos.le]⟩⟩
      · have hw0 : w = 0 := hw; subst hw0
        refine ⟨(z, 0), ⟨⟨hlo, hhi⟩, rfl⟩, (hg_ann_eq (z, 0) ⟨⟨by linarith, hhi⟩, by simp [hδg_pos.le]⟩).symm⟩
    obtain ⟨hRhalf_sub_img, hKs0_disj_R⟩ := p1bStep3_annulus_mem_image_disj_innerCore r₆.surface hη0 hη1 hη_sites
    rw [← hRhalf_eq] at hRhalf_sub_img hKs0_disj_R
    have hRhalf_cpt : IsCompact R_half := by
      have hcl : IsCompact (closedUnitAnnulus (1 - η / 16) ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
        (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1)
          ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
          (fun z hz => mem_closedBall_zero_iff.mpr hz.2)).prod isCompact_singleton
      refine hcl.image_of_continuousOn fun p hp => ?_
      exact (hAnn_sub ⟨⟨by linarith [hp.1.1], hp.1.2⟩, by rw [show p.2 = 0 from hp.2]; simp [hδg_pos.le]⟩).1.2.smoothAt.continuousAt.continuousWithinAt
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    let O_v : Set complexTwoSpace := U_priv \ R_half
    have hOv_open : IsOpen O_v := hUpriv_open.sdiff hRhalf_cpt.isClosed
    have hKs0_sub_Ov : K_s0 ⊆ O_v := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hnot_bdy : r₆.surface.chart (s, 0) ∉ r₆.surface.attachingBoundary.support :=
        Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩
      exact ⟨hr₆_in_priv (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩, hnot_bdy⟩),
        Set.disjoint_left.mp hKs0_disj_R ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩
    have hCLE_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (⇑complexTwoToEuc4CLE_A8) univ :=
      complexTwoToEuc4CLE_A8.contDiff.contMDiff.contMDiffOn
    have hCLE_bij : ∀ y ∈ (univ : Set complexTwoSpace),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (complexTwoToEuc4CLE_A8 y) ∘ ⇑complexTwoToEuc4CLE_A8) y) := fun y _ => by
      change Function.Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8.toContinuousLinearMap) y)
      rw [complexTwoToEuc4CLE_A8.toContinuousLinearMap.fderiv]
      exact complexTwoToEuc4CLE_A8.bijective
    obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
      p1bStep3_oaiStage_to_smoothModelSurface (K := (∅ : Set Euc4)) r₆.surface hne
        isOpen_univ hCLE_cd hCLE_bij complexTwoToEuc4CLE_A8.injective.injOn (subset_univ _)
        (disjoint_empty _) hη0 hη1 hη_sites
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    obtain ⟨ρ_V, hρV_pos, hρV_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface isOpen_univ (subset_univ _)
        hKs_cpt hKs_sub hOv_open hKs0_sub_Ov
    let η_c : ℝ := min (1 / 4 : ℝ) (min (ρ_tube / 2) (4 * ρ_V))
    have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hηc1 : η_c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηc_V : η_c ≤ 4 * ρ_V := (min_le_right _ _).trans (min_le_right _ _)
    let K_cl : r₆.Outlet → Set complexTwoSpace := fun o => D_o o '' zeroSlice closedUnitDisk
    have hOut_in_Ks0 : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ K_s0 := by
      intro o
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
      have hrot : r₆.surface.outletRotation o.1 = 1 := r₆.freeFactorUntwisted o.1 o.2
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, hrot]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
      let θw : unitCircle := ⟨w.1, mem_sphere_zero_iff_norm.mpr hw1⟩
      have hrad_eq : radialDirection w.1 = θw := by
        apply Subtype.ext; have hsc := scale_radialDirection w.1; rw [hw1, one_smul] at hsc; exact hsc
      refine ⟨(r₆.surface.sites.torusInclusion o.1.1 (o.1.2.coordinateCircle θw), 0),
        ⟨Or.inr (mem_iUnion₂.mpr ⟨o.1.1, o.1.1.2, _, axes_subset_puncturedTorus (coordinateCircle_axes o.1.2 θw), rfl⟩), rfl⟩, ?_⟩
      congr 1; apply Prod.ext
      · simp only [TorusFactor.outletCoordinates, TorusFactor.coordinateCircle, hrad_eq, hw2,
          Complex.zero_re, circleParam_zero, Prod.map_apply]
      · simp only [TorusFactor.outletCoordinates, hw1, sub_self, hw2, Complex.zero_im, Prod.map_apply, id_eq]
        cases o.1.2 <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;>
          exact (show Complex.equivRealProdCLM.symm (0 : ℝ × ℝ) = 0 from map_zero _).symm
    have hKcl_split : ∀ o : r₆.Outlet, K_cl o ⊆ U_mod o ∪ (r₆.outletCircle o).support := by
      rintro o _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
      · exact Or.inl (hU_disk o ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩)
      · exact Or.inr ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩,
          (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (hD_germ o) (z, 0) (attachingCircle_iff.mpr ⟨heq, rfl⟩))).symm⟩
    have hOut_pw : Pairwise fun o₁ o₂ : r₆.Outlet =>
        Disjoint (r₆.outletCircle o₁).support (r₆.outletCircle o₂).support := by
      intro o₁ o₂ hne
      have hfac1 : o₁.1.2 = .second := by have := o₁.2; simp [IsFreeFactor] at this; exact this
      have hfac2 : o₂.1.2 = .second := by have := o₂.2; simp [IsFreeFactor] at this; exact this
      have hsite_ne : o₁.1.1 ≠ o₂.1.1 := fun h => hne (Subtype.ext (Prod.ext h (hfac1.trans hfac2.symm)))
      rw [Set.disjoint_left]
      rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
      obtain ⟨h11, h12⟩ := attachingCircle_iff.mp hw₁
      obtain ⟨h21, h22⟩ := attachingCircle_iff.mp hw₂
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted o₂.1 o₂.2] at hEq
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted o₁.1 o₁.2] at hEq
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hEq
      have hrad1 : radialDirection w₁.1 = ⟨w₁.1, mem_sphere_zero_iff_norm.mpr h11⟩ := by
        apply Subtype.ext; have hsc := scale_radialDirection w₁.1; rw [h11, one_smul] at hsc; exact hsc
      have hrad2 : radialDirection w₂.1 = ⟨w₂.1, mem_sphere_zero_iff_norm.mpr h21⟩ := by
        apply Subtype.ext; have hsc := scale_radialDirection w₂.1; rw [h21, one_smul] at hsc; exact hsc
      have ht1_pt : (o₁.1.2.outletCoordinates w₁).1 ∈ puncturedTorus := by
        simpa [TorusFactor.outletCoordinates, h12, TorusFactor.coordinateCircle, hrad1] using
          axes_subset_puncturedTorus (coordinateCircle_axes o₁.1.2 ⟨w₁.1, mem_sphere_zero_iff_norm.mpr h11⟩)
      have ht2_pt : (o₂.1.2.outletCoordinates w₂).1 ∈ puncturedTorus := by
        simpa [TorusFactor.outletCoordinates, h22, TorusFactor.coordinateCircle, hrad2] using
          axes_subset_puncturedTorus (coordinateCircle_axes o₂.1.2 ⟨w₂.1, mem_sphere_zero_iff_norm.mpr h21⟩)
      have hzero1 : (r₆.surface.sites.torusInclusion o₁.1.1 (o₁.1.2.outletCoordinates w₁).1,
          (o₁.1.2.outletCoordinates w₁).2) ∈ r₆.surface.sites.zeroSection := by
        refine ⟨r₆.surface.sites.torus_mem_surface o₁.1.1.2 _ ht1_pt, ?_⟩
        simp only [TorusFactor.outletCoordinates, h11, sub_self, h12, Complex.zero_im]
        cases o₁.1.2 <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;> exact map_zero _
      have hzero2 : (r₆.surface.sites.torusInclusion o₂.1.1 (o₂.1.2.outletCoordinates w₂).1,
          (o₂.1.2.outletCoordinates w₂).2) ∈ r₆.surface.sites.zeroSection := by
        refine ⟨r₆.surface.sites.torus_mem_surface o₂.1.1.2 _ ht2_pt, ?_⟩
        simp only [TorusFactor.outletCoordinates, h21, sub_self, h22, Complex.zero_im]
        cases o₂.1.2 <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;> exact map_zero _
      have hpeq := (r₆.surface.sites.torusInclusion_eq o₂.1.1.2 o₁.1.1.2
        (puncturedTorus_subset_chart ht2_pt) (puncturedTorus_subset_chart ht1_pt)
        (congrArg Prod.fst (r₆.surface.diffeoOn.injOn hzero2 hzero1 hEq))).1
      exact hsite_ne (Subtype.ext hpeq.symm)
    have hKcl_cpt : ∀ o : r₆.Outlet, IsCompact (K_cl o) := fun o =>
      (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (hD_dif o).cont
    have hKcl_disj_R : ∀ o : r₆.Outlet, Disjoint (K_cl o) R_half := fun o =>
      (Disjoint.union_left ((hU_avoid o).mono_right (hRhalf_sub_img.trans subset_union_left))
        (hKs0_disj_R.mono_left (hOut_in_Ks0 o))).mono_left (hKcl_split o)
    have hKcl_pw : Pairwise fun o₁ o₂ : r₆.Outlet => Disjoint (K_cl o₁) (K_cl o₂) := fun o₁ o₂ hne =>
      (Disjoint.union_left
        (Disjoint.union_right (hU_pair hne) ((hU_avoid o₁).mono_right ((r₆.tips o₂).trans r₆.nostrict)))
        (Disjoint.union_right ((hU_avoid o₂).mono_right ((r₆.tips o₁).trans r₆.nostrict)).symm
          (hOut_pw hne))).mono (hKcl_split o₁) (hKcl_split o₂)
    obtain ⟨O_D, hOD_open, hKcl_OD, hOD_disj_R, hOD_pw⟩ :=
      exists_separated_open_nbhds_of_closure_disjoint_A8 hRhalf_cpt.isClosed K_cl hKcl_disj_R
        (fun o₁ o₂ hne => by rw [(hKcl_cpt o₁).isClosed.closure_eq]; exact hKcl_pw hne)
    have hOut_prep : ∀ o : r₆.Outlet, ∃ (ρ_o ρ_sep_o : ℝ) (O_in_o : Set complexTwoSpace),
        0 < ρ_o ∧ 0 < ρ_sep_o ∧ IsOpen O_in_o ∧ O_in_o ⊆ U_priv ∧
        Disjoint O_in_o (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o))) ∧
        (∀ p : complexTwoSpace, ‖p.1‖ ≤ 1 → ‖p.2‖ ≤ 2 * ρ_o → D_o o p ∈ O_D o) ∧
        (∀ (ρ_c : ℝ), 0 < ρ_c → ρ_c < ρ_o →
          ∀ {b_c : FramedDiskBoundary Euc4 (∅ : Set Euc4)} {TW_c : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW_c) (_hTW_bij : ∀ z, Function.Bijective (fderiv ℝ TW_c z))
            (_hTW_inj : Function.Injective TW_c)
            (_hTW_norm : ∀ z, ‖(euc4ToEuc2Prod (TW_c z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z, (euc4ToEuc2Prod (TW_c z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_c / 2 → TW_c z = z)
            {sgn_c : ℝ} (_hsgn : |sgn_c| = 1),
            (∀ p : attachingRegion,
              b_c.map p = complexTwoToEuc4CLE_A8 ((r₆.outletCircle o).chart
                (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p.1))))) →
            ∃ CB : SmoothCap4D b_c,
              Function.Injective CB.disc.framing ∧
              (∀ p : StandardHandle, CB.disc.framing p =
                complexTwoToEuc4CLE_A8 (D_o o (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p))))) ∧
              (∀ p : StandardHandle, (p.1 : Euc2) ∈ OpenD2 →
                D_o o (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p))) ∈ O_in_o ∨
                (1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  D_o o (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p))) =
                    (r₆.outletCircle o).chart (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p)))))) := by
      intro o
      obtain ⟨V_do, hVdo_open, hatt_Vdo, hVdo_eq⟩ := _root_.mem_nhdsSet_iff_exists.mp (hD_germ o)
      obtain ⟨ε_do, hεdo_pos, hεdo_thick⟩ :=
        isCompact_attachingCircle.exists_thickening_subset_open hVdo_open hatt_Vdo
      let δ_do : ℝ := min (η_c / 16) (ε_do / 8)
      have hδdo_pos : 0 < δ_do := lt_min (by positivity) (by positivity)
      let K_in_o : Set complexTwoSpace := D_o o '' (closedBall (0 : ℂ) (1 - δ_do) ×ˢ ({(0 : ℂ)} : Set ℂ))
      have hKino_cpt : IsCompact K_in_o :=
        ((isCompact_closedBall _ _).prod isCompact_singleton).image_of_continuousOn
          ((hD_dif o).cont.mono fun ⟨z, w⟩ ⟨hz, hw⟩ =>
            ⟨mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), hw⟩)
      have hKino_sub : K_in_o ⊆ U_priv ∩ U_mod o := by
        rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        have hlt : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
        exact ⟨hD_in_priv o ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩,
          hU_disk o ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩⟩
      obtain ⟨O_in_o, hOino_open, hKino_Oin, hOino_cl_cpt, hOino_cl_sub⟩ :=
        p1bStep3_compact_sub_open_closure hKino_cpt (hUpriv_open.inter (hU_open o)) hKino_sub
      have hDisj_surf : Disjoint (closure O_in_o) r₆.surface.image :=
        (hU_avoid o).mono (hOino_cl_sub.trans inter_subset_right) subset_union_left
      obtain ⟨ρ_sep_o, hρsep_pos, hsep_sub⟩ :=
        p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface isOpen_univ (subset_univ _)
          r₆.surface.sites.isCompact_surface Subset.rfl hOino_cl_cpt.isClosed.isOpen_compl
          (fun x hx => Set.disjoint_right.mp hDisj_surf (by
            rcases hx with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact ⟨s, hs, rfl⟩))
      obtain ⟨O_d0, hOd0_open, hKd_Od0, _⟩ := (hD_dif o).embeddingOn.extends_to_open
        (isCompact_closedUnitDisk.prod isCompact_singleton)
      let O_ds : Set complexTwoSpace := {x ∈ O_d0 | LocalDiffeoAt (D_o o) x}
      have hOds_open : IsOpen O_ds := by
        rw [isOpen_iff_mem_nhds]; intro x hx
        filter_upwards [hOd0_open.mem_nhds hx.1, hx.2.near] with y hy hld; exact ⟨hy, hld⟩
      have hD_cont : ContinuousOn (D_o o) O_ds := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
      have hKd_sub_OD : zeroSlice closedUnitDisk ⊆ O_ds ∩ D_o o ⁻¹' O_D o := fun x hx =>
        ⟨⟨hKd_Od0 hx, (hD_dif o).localDiffeoAt x hx⟩, hKcl_OD o ⟨x, hx, rfl⟩⟩
      obtain ⟨r_OD, hrOD_pos, hrOD_thick⟩ := (isCompact_closedUnitDisk.prod isCompact_singleton).exists_thickening_subset_open
        (hD_cont.isOpen_inter_preimage hOds_open (hOD_open o)) hKd_sub_OD
      have hKdo_sub_Oin : closedBall (0 : ℂ) (1 - δ_do) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ O_ds ∩ D_o o ⁻¹' O_in_o := fun x hx => by
        have hx0 : x ∈ zeroSlice closedUnitDisk := ⟨mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hx.1).trans (by linarith)), hx.2⟩
        exact ⟨⟨hKd_Od0 hx0, (hD_dif o).localDiffeoAt x hx0⟩, hKino_Oin ⟨x, hx, rfl⟩⟩
      obtain ⟨r_in, hrin_pos, hrin_thick⟩ := ((isCompact_closedBall (0 : ℂ) (1 - δ_do)).prod isCompact_singleton).exists_thickening_subset_open
        (hD_cont.isOpen_inter_preimage hOds_open hOino_open) hKdo_sub_Oin
      obtain ⟨ρ_cap, hρcap_pos, hCap⟩ := p1bStep3_embeddedDisk_to_smoothCap (r₆.outletCircle o) (D_o o)
        (hD_dif o) (hD_germ o) (hUpriv_open.inter (hU_open o))
        (fun x hx => ⟨hD_in_priv o hx, hU_disk o hx⟩) hηc0 hηc1
      let ρ_o : ℝ := min ρ_cap (min (r_OD / 4) (min (r_in / 4) (min (δ_do / 4) ((1 - η_c / 2) / 2))))
      have hρo_pos : 0 < ρ_o :=
        lt_min hρcap_pos (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by linarith))))
      refine ⟨ρ_o, ρ_sep_o, O_in_o, hρo_pos, hρsep_pos, hOino_open, subset_closure.trans (hOino_cl_sub.trans inter_subset_left), ?_, ?_, ?_⟩
      · rw [Set.disjoint_left]; intro x hxO hxS; exact hsep_sub hxS (subset_closure hxO)
      · intro p hp1 hp2
        have hlt : 2 * ρ_o < r_OD := by
          have : ρ_o ≤ r_OD / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
        exact (hrOD_thick (Metric.mem_thickening_iff.mpr ⟨(p.1, 0), ⟨mem_closedUnitDisk_iff.mpr hp1, rfl⟩, by
          rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]; linarith⟩)).2
      · intro ρ_c hρc0 hρc_lt b_c TW_c hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn_c hsgn hb_c
        obtain ⟨CB, hCB_inj, hCB_eq, _⟩ := hCap ρ_c hρc0 (lt_of_lt_of_le hρc_lt (min_le_left _ _))
          hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_c
        refine ⟨CB, hCB_inj, hCB_eq, fun p _ => ?_⟩
        have hu_le : ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖ ≤ 1 := by
          rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
        have hv_le : ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2‖ ≤ 1 := by
          rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hρc_rad : ρ_c < (1 - η_c / 2) / 2 := lt_of_lt_of_le hρc_lt
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        have hbd := p1bStep3_polarCollarMap_handle_bounds hηc0 (by linarith) hρc0 hsgn hρc_rad hu_le hv_le
        set w_pol := p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p))
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_c sgn_c
            (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2)) := by
          simp [w_pol, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hw2 : ‖w_pol.2‖ ≤ 2 * ρ_c := by rw [hw_eq]; exact hbd.2.1
        by_cases hlt : ‖(p.1 : Euc2)‖ ≤ 1 - δ_do
        · left
          have hw1 : ‖w_pol.1‖ ≤ 1 - δ_do := by
            rw [hw_eq]; exact hbd.1.trans (by rw [hTW_norm]; simpa [handleToEuc4] using hlt)
          have hrin : 2 * ρ_c < r_in := by
            have : ρ_o ≤ r_in / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
          exact (hrin_thick (Metric.mem_thickening_iff.mpr ⟨(w_pol.1, 0), ⟨mem_closedBall_zero_iff.mpr hw1, rfl⟩, by
            rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]; linarith⟩)).2
        · push Not at hlt
          right
          have hδ_η : δ_do ≤ η_c / 16 := min_le_left _ _
          have hδ_ε : δ_do ≤ ε_do / 8 := min_le_right _ _
          have hρc_δ : ρ_c < δ_do / 4 := lt_of_lt_of_le hρc_lt
            ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          refine ⟨by linarith, hVdo_eq (hεdo_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
            attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, ?_⟩))⟩
          have hu_gt : 1 - η_c / 2 < ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖ := by
            rw [hTW_norm]; simpa [handleToEuc4] using (by linarith : 1 - η_c / 2 < ‖(p.1 : Euc2)‖)
          have hw1_ge : 1 - δ_do - ρ_c ≤ ‖w_pol.1‖ := by
            dsimp only [w_pol]; rw [p1bStep3_polarCollarMap_eq_outer hu_gt]
            have hch := p1bStep3_collarChi_mem_Icc η_c ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖
            have hcos := Real.cos_le_one ((euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2 1 / 8)
            have hprod : p1bStep3_collarChi η_c ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖ *
                Real.cos ((euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2 1 / 8) ≤ 1 := by
              nlinarith [hch.1, hch.2, hcos]
            have hpos_r : 0 < ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖ -
                ρ_c * p1bStep3_collarChi η_c ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖ *
                  Real.cos ((euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2 1 / 8) := by nlinarith [hprod]
            dsimp only [p1bStep3_radNorm2D]
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
            have hnorm_gt : 1 - δ_do < ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖ := by
              rw [hTW_norm]; simpa [handleToEuc4] using hlt
            nlinarith [hprod]
          have hw1_le : ‖w_pol.1‖ ≤ 1 := by rw [hw_eq]; exact hbd.1.trans hu_le
          have hdist1 : dist w_pol.1 (radialDirection w_pol.1).val = |‖w_pol.1‖ - 1| := by
            rw [dist_eq_norm]
            have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
              rw [sub_smul, one_smul, scale_radialDirection]
            rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one]
          rw [Prod.dist_eq, hdist1, dist_zero_right, abs_of_nonpos (by linarith)]
          exact max_lt (by linarith) (by linarith)
    choose ρ_o ρ_sep_o O_in_o hρo_pos hρsep_pos hOino_open hOino_priv hOino_disj hDo_OD hRep using hOut_prep
    obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
    let _instF : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    let R_all : Finset ℝ :=
      insert ρ_surf (insert ρ_V (insert (4 * δ_pt) (insert (ρ_tube / 2)
        (insert (η / 32) (insert (1 / (4 * C_η)) (insert (1 / (2 * Real.pi)) (insert (4 * (1 - η_c / 8))
          ((Finset.univ.image fun o : r₆.Outlet => 8 * ρ_o o) ∪
           (Finset.univ.image fun o : r₆.Outlet => ρ_sep_o o)))))))))
    have hRne : R_all.Nonempty := Finset.insert_nonempty _ _
    have hmin_pos : 0 < R_all.min' hRne := by
      rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
      · exact hρsurf_pos
      · exact hρV_pos
      · positivity
      · positivity
      · positivity
      · positivity
      · positivity
      · linarith
      · linarith [hρo_pos o]
      · exact hρsep_pos o
    let ρ_base : ℝ := (R_all.min' hRne) / 2
    have hρ0 : 0 < ρ_base := half_pos hmin_pos
    have hρ_lt_min : ρ_base < R_all.min' hRne := half_lt_self hmin_pos
    have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_V : ρ_base < ρ_V := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_pt : ρ_base < 4 * δ_pt := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_η32 : ρ_base < η / 32 := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_Cη : ρ_base * C_η ≤ 1 / 4 := by
      have h1 : ρ_base < 1 / (4 * C_η) := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
      have h2 := mul_le_mul_of_nonneg_right h1.le hC_pos.le
      rwa [show (1 / (4 * C_η)) * C_η = 1 / 4 by field_simp [hC_pos.ne']] at h2
    have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_rad : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_o : ∀ o : r₆.Outlet, ρ_base / 8 < ρ_o o := fun o => by
      have h1 : ρ_base < 8 * ρ_o o := lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))))))))))
      linarith
    have hρ_sep : ∀ o : r₆.Outlet, ρ_base < ρ_sep_o o := fun o =>
      lt_of_lt_of_le hρ_lt_min (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩))))))))))
    have hPol_in_ann : ∀ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ →
        p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p) ∈
          closedUnitAnnulus (1 - 4 * δ_g) ×ˢ closedBall (0 : ℂ) (4 * δ_g) ∧
        ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).1‖ < 1 ∧
        ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by
      intro p hge
      have hu_gt : 1 - η / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      have hu_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
        simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
      have hv_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
        simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      have hv1_le : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans hv_le
      have hcos_ge : 1 / 2 < Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) := by
        have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8| < Real.pi / 3 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.pi_gt_three]
        have h2 : Real.cos (Real.pi / 3) < Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) := by
          rw [← Real.cos_abs ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8)]
          exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ h1
        rwa [Real.cos_pi_div_three] at h2
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 (by norm_num : |(1 : ℝ)| = 1)
        (by linarith) hu_le hv_le
      have hpol_eq : p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p) =
          p1bStep3_polarCollarMap η ρ_base 1 (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
            (euc4ToEuc2Prod (handleToEuc4 p)).2)) := by simp [euc2ProdToEuc4_euc4ToEuc2Prod]
      have hw_le : ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by
        rw [hpol_eq]; exact hbd.2.1
      have hnorm1 : ‖(p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p)).1‖ =
          ‖(p.1 : Euc2)‖ - ρ_base * Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) := by
        rw [p1bStep3_polarCollarMap_eq_outer hu_gt]
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_collarChi_one hη0 hge,
          mul_one, p1bStep3_radNorm2D]
        have hpos_r : 0 < ‖(p.1 : Euc2)‖ - ρ_base * Real.cos ((p.2 : Euc2) 1 / 8) := by
          nlinarith [Real.cos_le_one ((p.2 : Euc2) 1 / 8)]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
      have hcos_le1 : Real.cos ((euc4ToEuc2Prod (handleToEuc4 p)).2 1 / 8) ≤ 1 := Real.cos_le_one _
      refine ⟨⟨⟨by rw [hnorm1]; nlinarith, by rw [hnorm1]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]⟩,
        mem_closedBall_zero_iff.mpr (by linarith)⟩, by rw [hnorm1]; nlinarith [mem_closedBall_zero_iff.mp p.1.2], hw_le⟩
    -- Build `b : FramedDiskBoundary Euc4 ∅` on `g.chart ∘ polarCollarMap η ρ_base 1`!
    obtain ⟨hUpol_o, hpol_cd, _, hpol_inj⟩ :=
      p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 (by norm_num : |(1 : ℝ)| = 1)
        hC_pos hC_bd hρ_Cη (by linarith)
    let b_fn : attachingRegion → Euc4 := fun p =>
      complexTwoToEuc4CLE_A8 (g.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1)))
    have hb_cont : Continuous b_fn := by
      refine complexTwoToEuc4CLE_A8.continuous.comp ?_
      have hcont_g : ContinuousOn g.chart O_g := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
      have hpol_c : Continuous (fun p : attachingRegion => p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p.1)) := by
        refine hpol_cd.continuousOn.comp_continuous (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => ?_
        have h1 : |(p.1.2 : Euc2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
        show |(euc4ToEuc2Prod (handleToEuc4 p.1)).2 1| < 3 / 2
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      exact hcont_g.comp_continuous hpol_c fun p =>
        (hAnn_sub (hPol_in_ann p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1).1
    have hb_inj : Function.Injective b_fn := fun p₁ p₂ hEq => by
      have h1 := hOg_inj
        (hAnn_sub (hPol_in_ann p₁.1 (by rw [mem_sphere_zero_iff_norm.mp p₁.2]; linarith)).1).1
        (hAnn_sub (hPol_in_ann p₂.1 (by rw [mem_sphere_zero_iff_norm.mp p₂.2]; linarith)).1).1
        (complexTwoToEuc4CLE_A8.injective hEq)
      have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p₁.1)).2 1| ≤ 3 / 2 := by
        have h : |(p₁.1.2 : Euc2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₁.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p₁.1.2.2)
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      have hv2 : |(euc4ToEuc2Prod (handleToEuc4 p₂.1)).2 1| ≤ 3 / 2 := by
        have h : |(p₂.1.2 : Euc2) 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p₂.1.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p₂.1.2.2)
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
      exact Subtype.ext (isEmbedding_handleToEuc4.injective (hpol_inj hv1 hv2 h1))
    have : CompactSpace attachingRegion := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact isCompact_iff_compactSpace.mp
        (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    let b : FramedDiskBoundary Euc4 (∅ : Set Euc4) :=
      ⟨b_fn, hb_cont.isClosedEmbedding hb_inj |>.isEmbedding, disjoint_empty _⟩
    have hb_match_r₆ : ∀ p : attachingRegion,
        b.map p = complexTwoToEuc4CLE_A8 (r₆.surface.attachingBoundary.chart
          (p1bStep3_polarCollarMap η ρ_base 1 (id (handleToEuc4 p.1)))) := fun p => by
      dsimp only [b, b_fn, id_eq]
      rw [hg_ann_eq _ (hPol_in_ann p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1]
    obtain ⟨e, S₆, hG, _, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis, _, hS₆_col, _⟩ :=
      hSurf ρ_base hρ0 hρ_surf contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
        Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        (by norm_num : |(1 : ℝ)| = 1) hb_match_r₆
    let ρ_tor : ℝ := ρ_base / 8
    let lam_tor : ℝ := 2 * Real.pi * ρ_tor
    have hρtor_pos : 0 < ρ_tor := by positivity
    have hlam0 : 0 < lam_tor := by positivity
    have hlam1 : lam_tor ≤ 1 := by
      dsimp only [lam_tor, ρ_tor]
      have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      rw [show 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 by field_simp [Real.pi_ne_zero]] at h1; linarith
    obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
    let TW_next : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
    obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
      p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    let outOf : Fin S₆.toThickened.genus → r₆.Outlet := fun j => ⟨(e (j.cast hG), .second), Or.inr rfl⟩
    have hOutChart_eq : ∀ j : Fin S₆.toThickened.genus,
        (r₆.outletCircle (outOf j)).chart =
          r₆.surface.chart ∘ r₆.surface.sites.outletChart (e (j.cast hG)).1 .second 1 := fun j => by
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted _ (outOf j).2]
    have hCB_ex : ∀ j : Fin S₆.toThickened.genus, ∃ CB : SmoothCap4D (S₆.toThickened.basisB j),
        Function.Injective CB.disc.framing ∧
        Set.range CB.disc.framing ⊆ complexTwoToEuc4CLE_A8 '' O_D (outOf j) ∧
        CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ complexTwoToEuc4CLE_A8 '' U_priv ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S₆.toThickened.thickening := by
      intro j
      have hb_match : ∀ p : attachingRegion,
          (S₆.toThickened.basisB j).map p =
            complexTwoToEuc4CLE_A8 ((r₆.outletCircle (outOf j)).chart
              (p1bStep3_polarCollarMap η_c ρ_tor (-1) (TW_next (handleToEuc4 p.1)))) := fun p => by
        have h1 := (hS₆_basis (j.cast hG) η_c hηc0 p).2
        have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
        rw [hcast] at h1
        rw [h1, hOutChart_eq j, Function.comp_apply]
        dsimp only [TW_next, lam_tor, ρ_tor]
        rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
      obtain ⟨CB, hCB_inj, hCB_eq, hCB_zone⟩ :=
        hRep (outOf j) ρ_tor hρtor_pos (hρ_o (outOf j))
          hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (by norm_num : |(-1 : ℝ)| = 1) hb_match
      have hCB_col : ∀ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
          let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-1) (TW_next (handleToEuc4 p))
          (TorusFactor.second.outletCoordinates w_pol).1 ∈ puncturedTorus ∧
          ρ_tor < ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ < ρ_tube ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ≤ 2 * ρ_V := by
        intro p hge hplt w_pol
        set u_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1
        set v_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2
        have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
        have hu_lt : ‖u_t‖ < 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using hplt
        have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hv0 : |v_t 0| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (0 : Fin 2)
          linarith
        have hv1 : |v_t 1| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have h1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
            Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)
          linarith
        have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (by norm_num : |(-1 : ℝ)| = 1)
          (by dsimp [ρ_tor]; linarith) hu_lo hu_lt.le hv0 hv1 .second
        have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (by norm_num : |(-1 : ℝ)| = 1)
          (by dsimp [ρ_tor]; linarith) hu_lo hu_lt hv1 .second
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (-1) (euc2ProdToEuc4 (u_t, v_t)) := by
          simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hw_eq]
        refine ⟨hδpt .second _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith)),
          hexit, by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith [hηc_tube],
          by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith [hηc_V]⟩
      refine ⟨CB, hCB_inj, ?_, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩
        rw [hCB_eq p]
        have hu_le : ‖(euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1‖ ≤ 1 := by
          rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
        have hv_le : ‖(euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2‖ ≤ 1 := by
          rw [hTWn_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hbd := p1bStep3_polarCollarMap_handle_bounds hηc0 (by linarith) hρtor_pos (by norm_num : |(-1 : ℝ)| = 1)
          (by dsimp [ρ_tor]; linarith) hu_le hv_le
        have hw_eq : p1bStep3_polarCollarMap η_c ρ_tor (-1) (TW_next (handleToEuc4 p)) =
            p1bStep3_polarCollarMap η_c ρ_tor (-1) (euc2ProdToEuc4
              ((euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2)) := by
          simp [euc2ProdToEuc4_euc4ToEuc2Prod]
        exact mem_image_of_mem _ (hDo_OD (outOf j) _ (by rw [hw_eq]; exact hbd.1.trans hu_le)
          (by rw [hw_eq]; have h1 := hbd.2.1; have h2 := hρ_o (outOf j); dsimp only [ρ_tor] at h1 ⊢; linarith))
      · rintro _ ⟨p, hp, rfl⟩
        rw [hCB_eq p]
        rcases hCB_zone p hp with hOin | ⟨hge, hEq⟩
        · exact mem_image_of_mem _ (hOino_priv (outOf j) hOin)
        · obtain ⟨ht_mem, _, _, hleV⟩ := hCB_col p hge (mem_ball_zero_iff.mp hp)
          rw [hEq, hOutChart_eq j]
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
          exact mem_image_of_mem _ (hρV_sub ⟨(r₆.surface.sites.torusInclusion (e (j.cast hG)).1
            (TorusFactor.second.outletCoordinates _).1, (TorusFactor.second.outletCoordinates _).2),
            ⟨Or.inr (mem_iUnion₂.mpr ⟨(e (j.cast hG)).1, (e (j.cast hG)).2, _, ht_mem, rfl⟩),
             mem_closedBall_zero_iff.mpr hleV⟩, rfl⟩).1
      · rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ hSmem
        rw [hCB_eq p] at hSmem
        rcases hCB_zone p hp with hOin | ⟨hge, hEq⟩
        · have hsub_sep : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
              r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o (outOf j))) :=
            image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sep (outOf j)])))
          have ⟨y, hy, hyeq⟩ := hS₆_tube hSmem
          rw [← complexTwoToEuc4CLE_A8.injective hyeq] at hOin
          exact Set.disjoint_left.mp (hOino_disj (outOf j)) hOin (hsub_sep hy)
        · obtain ⟨ht_mem, hexit, hz_lt, _⟩ := hCB_col p hge (mem_ball_zero_iff.mp hp)
          rw [hEq, hOutChart_eq j] at hSmem
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hSmem
          have hle_tor := hS₆_torNorm (j.cast hG) (TorusFactor.second.outletCoordinates _).1
            (TorusFactor.second.outletCoordinates _).2 ht_mem hSmem hz_lt
          dsimp only [ρ_tor] at hexit; linarith
    choose C_B hCB_inj hCB_OD hCB_priv hCB_disj using hCB_ex
    have hCB_pw : Pairwise fun j l : Fin S₆.toThickened.genus =>
        Disjoint (Set.range (C_B j).disc.framing) (Set.range (C_B l).disc.framing) := fun j l hne => by
      have hout_ne : outOf j ≠ outOf l := fun h => hne (by
        have h1 : e (j.cast hG) = e (l.cast hG) := congrArg (fun o : r₆.Outlet => o.1.1) h
        have h2 := e.injective h1; exact Fin.ext (by simpa using congrArg Fin.val h2))
      exact ((hOD_pw hout_ne).image complexTwoToEuc4CLE_A8.injective.injOn (subset_univ _) (subset_univ _)).mono (hCB_OD j) (hCB_OD l)
    have hVamb_open : IsOpen (complexTwoToEuc4CLE_A8 '' O_v) :=
      complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap O_v hOv_open
    have hVamb_tor : ∀ j : Fin S₆.toThickened.genus, S₆.torusMap j '' modelPuncturedTorus4D ⊆ complexTwoToEuc4CLE_A8 '' O_v := fun j =>
      (hS₆_torSub j).trans (image_mono (fun _ ⟨⟨s, w⟩, ⟨hs, hw⟩, hEq⟩ =>
        hEq ▸ hρV_sub ⟨(s, w), ⟨Or.inr hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩, rfl⟩))
    obtain ⟨C, r_col₁, hrcol₁_lt, hC_base, _, hC_open_sub, hC_inj⟩ :=
      p1bStep3_asymContractB_embedded_4d S₆ C_B hCB_disj hCB_pw hCB_inj
        (complexTwoToEuc4CLE_A8 '' O_v) hVamb_open hVamb_tor (disjoint_empty _)
    obtain ⟨η_col, hηcol_pos, hηcol_le, hS₆_col_eq⟩ := hS₆_col
    let r_col : ℝ := max r_col₁ (1 - min η_col (η / 8))
    have hrcol_lt : r_col < 1 := max_lt hrcol₁_lt (by linarith [lt_min hηcol_pos (by positivity : (0 : ℝ) < η / 8)])
    have hC_col : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = complexTwoToEuc4CLE_A8 (g.chart (p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p))) := by
      intro p hp
      have h1 : r_col₁ ≤ ‖(p.1 : Euc2)‖ := (le_max_left _ _).trans hp
      have h2 : 1 - η_col ≤ ‖(p.1 : Euc2)‖ := by
        have := (le_max_right r_col₁ (1 - min η_col (η / 8))).trans hp; linarith [min_le_left η_col (η / 8)]
      have h3 : 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ := by
        have := (le_max_right r_col₁ (1 - min η_col (η / 8))).trans hp; linarith [min_le_right η_col (η / 8)]
      rw [hC_base p h1, hS₆_col_eq p h2, id_eq, hg_ann_eq _ (hPol_in_ann p h3).1]
    have hS₆_thick_in_priv : complexTwoToEuc4CLE_A8.symm '' S₆.toThickened.thickening ⊆ U_priv := by
      rintro _ ⟨y, hy, rfl⟩
      rcases hS₆_twoZone y hy with ⟨x, hx, rfl⟩ | ⟨p, hge, rfl⟩
      · rw [ContinuousLinearEquiv.symm_apply_apply]
        rcases hx with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (hρV_sub ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩, rfl⟩).1
      · rw [ContinuousLinearEquiv.symm_apply_apply, id_eq, hg_ann_eq _ (hPol_in_ann p hge).1]
        obtain ⟨⟨⟨hlo, _⟩, _⟩, hlt1, hw2⟩ := hPol_in_ann p hge
        exact hcol_in_priv ⟨_, ⟨⟨by linarith, hlt1⟩, mem_ball_zero_iff.mpr (by linarith)⟩, rfl⟩
    have hC_in_priv : complexTwoToEuc4CLE_A8.symm '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ⊆ U_priv := by
      rintro x ⟨y, hy, rfl⟩
      rcases hC_open_sub hy with (⟨hS, _⟩ | hCB) | hV
      · exact hS₆_thick_in_priv ⟨y, hS, rfl⟩
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        obtain ⟨z, hz, rfl⟩ := hCB_priv j hj
        rwa [ContinuousLinearEquiv.symm_apply_apply]
      · obtain ⟨z, hz, rfl⟩ := hV
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact hz.1
    have hC_disj_outer : Disjoint (complexTwoToEuc4CLE_A8.symm '' (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
        (g.chart '' ({z : ℂ | 1 - ρ_base < ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, hy, rfl⟩ ⟨⟨z, w⟩, ⟨⟨hz_lo, hz_hi⟩, hw⟩, hEq⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_R : g.chart (z, 0) ∈ R_half := ⟨(z, 0), ⟨⟨by linarith, hz_hi⟩, rfl⟩, rfl⟩
      rcases hC_open_sub hy with (⟨hS, _⟩ | hCB) | hV
      · rcases hS₆_twoZone y hS with ⟨x, hx, rfl⟩ | ⟨p, hge, rfl⟩
        · rw [ContinuousLinearEquiv.symm_apply_apply] at hEq
          rcases hx with ⟨⟨s, w'⟩, ⟨hs, hw'⟩, rfl⟩
          exact (hρV_sub ⟨(s, w'), ⟨hs, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw'])⟩, rfl⟩).2 (hEq ▸ hz_R)
        · rw [ContinuousLinearEquiv.symm_apply_apply, id_eq, hg_ann_eq _ (hPol_in_ann p hge).1] at hEq
          have hpol_eq_z : p1bStep3_polarCollarMap η ρ_base 1 (handleToEuc4 p) = (z, 0) :=
            hOg_inj (hAnn_sub (hPol_in_ann p hge).1).1
              (hAnn_sub ⟨⟨by linarith, hz_hi⟩, by simp [hδg_pos.le]⟩).1 hEq.symm
          have hu_gt : 1 - η / 2 < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          rw [p1bStep3_polarCollarMap_eq_outer hu_gt] at hpol_eq_z
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_collarChi_one hη0 hge,
            mul_one, p1bStep3_radNorm2D] at hpol_eq_z
          have him0 : ρ_base * Real.sin ((p.2 : Euc2) 1 / 8) = 0 := by
            have h2 := congrArg (fun q : complexTwoSpace => q.2.im) hpol_eq_z
            simpa using h2
          have hsin0 : Real.sin ((p.2 : Euc2) 1 / 8) = 0 := (mul_eq_zero.mp him0).resolve_left hρ0.ne'
          have hv1_bd : |(p.2 : Euc2) 1 / 8| < Real.pi := by
            have h1 : |(p.2 : Euc2) 1| ≤ 1 :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [Real.pi_gt_three]
          have hv1_0 : (p.2 : Euc2) 1 / 8 = 0 := by
            by_contra hne0
            rcases lt_or_gt_of_ne hne0 with hlt | hgt
            · have : Real.sin (-((p.2 : Euc2) 1 / 8)) > 0 :=
                Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_lt.mp hv1_bd).1])
              rw [Real.sin_neg, hsin0, neg_zero] at this; exact lt_irrefl 0 this
            · have : Real.sin ((p.2 : Euc2) 1 / 8) > 0 :=
                Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hv1_bd).2
              linarith
          have hz_eq := congrArg Prod.fst hpol_eq_z
          rw [hv1_0, Real.cos_zero, mul_one] at hz_eq
          dsimp only at hz_eq
          have hnorm_z : ‖z‖ = ‖(p.1 : Euc2)‖ - ρ_base := by
            rw [← hz_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
              LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
          linarith [mem_closedBall_zero_iff.mp p.1.2]
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        rcases hj with ⟨p, -, rfl⟩
        obtain ⟨x, hx, hxe⟩ := hCB_OD j (mem_range_self p)
        rw [← hxe, ContinuousLinearEquiv.symm_apply_apply] at hEq
        exact Set.disjoint_left.mp (hOD_disj_R (outOf j)) hx (hEq ▸ hz_R)
      · obtain ⟨x, hx, rfl⟩ := hV
        rw [ContinuousLinearEquiv.symm_apply_apply] at hEq
        exact hx.2 (hEq ▸ hz_R)
    have hg_ann_dif : DiffeoOn g.chart (closedUnitAnnulus (1 - 2 * ρ_base) ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
      ⟨fun p hp => (hAnn_sub ⟨⟨by linarith [hp.1.1], hp.1.2⟩, by rw [show p.2 = 0 from hp.2]; simp [hδg_pos.le]⟩).1.2,
       hOg_inj.mono fun p hp => (hAnn_sub ⟨⟨by linarith [hp.1.1], hp.1.2⟩, by rw [show p.2 = 0 from hp.2]; simp [hδg_pos.le]⟩).1⟩
    have hg_in_U : g.chart '' ({z : ℂ | 1 - 2 * ρ_base ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_priv := by
      rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hcol_in_priv ⟨(z, 0), ⟨⟨by linarith, hhi⟩, mem_ball_zero_iff.mpr (by simp [hδcol_pos])⟩, rfl⟩
    exact p1bStep3_polarCollar_rightInv_glue g hη0 hη1 hρ0 (by linarith)
      (fun _ => rfl) C hC_inj hrcol_lt hC_col hC_disj_outer hg_ann_dif hC_in_priv hg_in_U
  · -- Empty Stage-6 sites: `D_parent := r₆.surface.chart ∘ r₆.surface.sites.thickenedBase` directly!
    have hempty : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hns := surface_of_no_sites hempty
    let D_parent : ambientSelfMap := r₆.surface.chart ∘ r₆.surface.sites.thickenedBase
    have hD_dif : DiffeoOn D_parent (zeroSlice closedUnitDisk) := by
      have hd1 : DiffeoOn r₆.surface.sites.thickenedBase (zeroSlice closedUnitDisk) := by
        rw [← hns.2.1]; exact r₆.surface.sites.thickenedBase_diffeoOn
      have hm1 : MapsTo r₆.surface.sites.thickenedBase (zeroSlice closedUnitDisk) r₆.surface.sites.zeroSection := by
        rw [← hns.2.1]; exact r₆.surface.sites.thickenedBase_maps
      exact hd1.join r₆.surface.diffeoOn hm1
    refine ⟨D_parent, hD_dif, hg_germ, ?_⟩
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_cl : z ∈ closedUnitDisk := mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz).le
    have hmem_img : D_parent (z, 0) ∈ r₆.surface.image :=
      ⟨r₆.surface.sites.planeInclusion z, r₆.surface.sites.plane_mem_surface (hns.2.1.symm ▸ hz_cl), rfl⟩
    have hnot_bdy : D_parent (z, 0) ∉ r₆.surface.attachingBoundary.support := by
      rintro ⟨⟨u, v⟩, huv, hEq⟩
      obtain ⟨hu1, hv0⟩ := attachingCircle_iff.mp huv
      subst hv0
      have hzu : u = z := congrArg Prod.fst (hD_dif.injOn (x₁ := (u, 0)) (x₂ := (z, 0))
        ⟨mem_closedUnitDisk_iff.mpr hu1.le, rfl⟩ ⟨hz_cl, rfl⟩ hEq)
      have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [← hzu, hu1] at hlt; exact lt_irrefl 1 hlt
    exact hr₆_in_priv (Or.inl ⟨hmem_img, hnot_bdy⟩)

end SingleStage6ModelDisk


end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_single_stage6_embedded_modelDisk
