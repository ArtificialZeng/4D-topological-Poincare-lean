import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_01A_DetourAndNoSites4D
import Poincare4DModern.Core.BKKPR17_18AsymContract4D

/-!
# Pillar 1B Direct V2 Step 3A — Unified Engine Part 1B: Stage-6 Full-Support Detour Cap
(`OAI_SwarmP1BDirect_Step3_UniEng_01B_Stage6CoreSpec4D`)

Proves `uniEng_stage6_fullCoreSpec`: the `d = 0` base case of `UniEngFullCoreSpec` for ANY
Stage-6 `r₆ : TowerStage .partiallyCapped` (both positive-genus and zero-sites), shifting BOTH
`r₆.surface` and all embedded `.first` caps `r₆.cap p` in `w.im > 0`, contracting inside
`(Φ '' U_box) \ (Φ '' r₆.support ∪ K_caps)` via `asymmetricContractSurfaceStageA`, and gluing
back to `r₆.surface.attachingBoundary` via `uniEng_glue_detourCap`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Stage6FullCoreSpec

private lemma uniEng_open_contains_surfaceTube
    (r_f : FramedSurface) {W : Set complexTwoSpace} (hWo : IsOpen W) (hr_W : r_f.image ⊆ W)
    {K_sf : Set r_f.sites.ambientSurface} {O_tgt : Set complexTwoSpace}
    (hKc : IsCompact K_sf) (hKs : K_sf ⊆ r_f.sites.surface)
    (hOo : IsOpen O_tgt) (hSub : r_f.chart '' (K_sf ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O_tgt) :
    ∃ ρ : ℝ, 0 < ρ ∧ r_f.chart '' (K_sf ×ˢ closedBall (0 : ℂ) (2 * ρ)) ⊆ O_tgt :=
  p1bStep3_oai_open_contains_surfaceSliceTube r_f hWo hr_W hKc hKs hOo hSub

set_option maxHeartbeats 3200000 in
/-- **Stage-6 Full-Support Core-Avoiding Detour Cap (`uniEng_stage6_fullCoreSpec`, `d = 0`)**:
For ANY Stage-6 `r₆ : TowerStage .partiallyCapped`, `h₆` (with `∀ o, (h₆ o).support ⊆ r₆.support`),
open `U_box ⊆ W` containing `r₆.interiorSupport` and disjoint from `r₆.surface.attachingBoundary.support`,
and closed `K_caps` avoiding `Φ '' (r₆.support \ B₆)` with `w.im = 0` near `B₆`, produces
`UniEngFullCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ K_caps`! -/
theorem uniEng_stage6_fullCoreSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (hh₆_sub : ∀ o : r₆.Outlet, (h₆ o).support ⊆ r₆.support)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_int : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj : Disjoint U_box r₆.surface.attachingBoundary.support)
    {K_caps : Set M} (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (Φ '' (r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support)) K_caps)
    (hK_real : ∀ (o : r₆.Outlet) (ρ : ℝ), 0 < ρ →
      ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
        (r₆.outletCircle o).support ⊆ V_o ∧
        ∀ y ∈ V_o, Φ y ∈ K_caps →
          ∃ s ∈ r₆.surface.sites.surface, ∃ t : ℝ,
            |t| < ρ ∧ y = r₆.surface.chart (s, (t : ℂ))) :
    UniEngFullCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ K_caps := by
  classical
  have hT_supp_eq : (Tower.attach r₆ h₆).support = r₆.support := by
    apply Subset.antisymm (union_subset Subset.rfl (iUnion_subset hh₆_sub)) (Tower.stage h₆)
  let B₆ : Set complexTwoSpace := ⋃ o : r₆.Outlet, (r₆.outletCircle o).support
  have hr₆_surf_W : r₆.surface.image ⊆ W := (subset_union_left : r₆.surface.image ⊆ r₆.support).trans hr₆_W
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · -- Positive-genus Stage 6: lift `S₆` + `.first` caps `C_A`, shift both in `w.im > 0`,
    -- contract in `(Φ '' U_in_6) \ (Φ '' r₆.support ∪ K_caps)`, glue 4-band detour collar!
    obtain ⟨η_s, hηs0, hηs_half, hηs_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
    refine ⟨η_s, hηs0, hηs_half.le, fun {η} hη0 hη_lt => ?_⟩
    have hη1 : η < 1 / 2 := hη_lt.trans hηs_half
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by linarith [hηs_sites p hp]
    let _instF : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    let _instO : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
      p1bStep3_oaiStage_to_smoothModelSurface r₆.surface hne hWo hΦ_cd hΦ_bij hΦ_inj hr₆_surf_W hW_K
        hη0 hη1 hη_sites
    obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρtube0_pos, htube0_sub,
      _, _, _, _, _, _, _, _⟩ := p1bStep3_oai_stage_openTube r₆.surface hWo hr₆_surf_W
    choose V_o hVo_o hBout_Vo hVo_real using fun o : r₆.Outlet => hK_real o ρ_tube0 hρtube0_pos
    let V_B : Set complexTwoSpace := ⋃ o : r₆.Outlet, V_o o
    have hVB_o : IsOpen V_B := isOpen_iUnion hVo_o
    have hB₆_VB : B₆ ⊆ V_B := iUnion_mono hBout_Vo
    let W_noK : Set complexTwoSpace := W ∩ Φ ⁻¹' K_capsᶜ
    have hWnoK_o : IsOpen W_noK := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl
    have hatt_WnoK : r₆.surface.attachingBoundary.support ⊆ W_noK := fun y hy =>
      ⟨hr₆_surf_W (r₆.surface.attachingBoundary_subset_image hy), fun hK =>
        Set.disjoint_left.mp hK_rest ⟨y, ⟨Or.inl (r₆.surface.attachingBoundary_subset_image hy), fun hB => by
          rcases mem_iUnion.mp hB with ⟨o, ho⟩
          exact (r₆.surface.outgoingBoundary_subset_interior o.1 ho).2 hy⟩, rfl⟩ hK⟩
    obtain ⟨δ_att, hδatt_pos, hδatt_sub⟩ :=
      p1bStep3_polarCollar_mem_open_of_support_sub hWnoK_o hatt_WnoK
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj_att⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    let K_s : Set r₆.surface.sites.ambientSurface :=
      r₆.surface.sites.planeInclusion '' (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus
    have hKs_img_U : r₆.surface.chart '' (K_s ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_box := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hUbox_int (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩, fun ha =>
        Set.disjoint_left.mp hKs_disj_att ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ ha⟩)
    have hCap_in_supp : ∀ p : r₆.surface.sites.sites, (r₆.cap p.1).image ⊆ r₆.support := fun p y hy => by
      by_cases hcb : y ∈ (r₆.cap p.1).attachingBoundary.support
      · rw [(r₆.boundaryMatches rfl p).framedCircle_image_eq] at hcb
        exact Or.inl (r₆.surface.outgoingBoundary_subset_interior (p, .first) hcb).1
      · exact Or.inr ⟨rfl, p.1, p.2, hy, hcb⟩
    have hCap_W : ∀ p : r₆.surface.sites.sites, (r₆.cap p.1).image ⊆ W := fun p y hy =>
      hr₆_W (hCap_in_supp p hy)
    have hCap_U : ∀ p : r₆.surface.sites.sites, (r₆.cap p.1).image ⊆ U_box := fun p y hy => by
      have hnot_att : y ∉ r₆.surface.attachingBoundary.support := by
        intro ha
        by_cases hcb : y ∈ (r₆.cap p.1).attachingBoundary.support
        · rw [(r₆.boundaryMatches rfl p).framedCircle_image_eq] at hcb
          exact (r₆.surface.outgoingBoundary_subset_interior (p, .first) hcb).2 ha
        · exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p.1 p.2)
            (r₆.surface.attachingBoundary_subset_image ha) ⟨hy, hcb⟩
      exact hUbox_int (r₆.interiorSupport_eq ▸ ⟨hCap_in_supp p hy, hnot_att⟩)
    -- `.first` cap germ & polar parameters:
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    choose δ_g hδg_pos hδg_eq using fun p : r₆.surface.sites.sites =>
      p1bStep3_sameBoundaryGerm_polar_eq (r₆.boundaryMatches rfl p)
    choose δ_z hδz_pos _ hδz_eq using fun p : r₆.surface.sites.sites =>
      fplus_sameBoundaryGerm_zero_eq (r₆.boundaryMatches rfl p)
    let S_eta : Finset ℝ :=
      {1 / 4, ρ_tube / 2, ρ_tube0 / 2} ∪
      (Finset.univ.image fun p : r₆.surface.sites.sites => min (δ_g p / 2) (δ_z p / 2))
    let η_cap : ℝ := S_eta.min' (Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _)))
    have hηcap0 : 0 < η_cap := by
      dsimp only [η_cap]; rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl <;> positivity
      · rcases Finset.mem_image.mp hx2 with ⟨p, -, rfl⟩
        exact lt_min (half_pos (hδg_pos p)) (half_pos (hδz_pos p))
    have hηcap_half : η_cap < 1 / 2 :=
      lt_of_le_of_lt (Finset.min'_le S_eta (1 / 4 : ℝ) (Finset.mem_union_left _ (by simp))) (by norm_num)
    have hηcap_t : η_cap ≤ ρ_tube / 2 :=
      Finset.min'_le S_eta (ρ_tube / 2) (Finset.mem_union_left _ (by simp))
    have hηcap_t0 : η_cap ≤ ρ_tube0 / 2 :=
      Finset.min'_le S_eta (ρ_tube0 / 2) (Finset.mem_union_left _ (by simp))
    have hηcap_dg : ∀ p : r₆.surface.sites.sites, η_cap < δ_g p := fun p => by
      have h1 : η_cap ≤ min (δ_g p / 2) (δ_z p / 2) :=
        Finset.min'_le S_eta _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
      linarith [h1.trans (min_le_left _ _), hδg_pos p]
    have hηcap_dz : ∀ p : r₆.surface.sites.sites, η_cap < δ_z p := fun p => by
      have h1 : η_cap ≤ min (δ_g p / 2) (δ_z p / 2) :=
        Finset.min'_le S_eta _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩))
      linarith [h1.trans (min_le_right _ _), hδz_pos p]
    choose ρ_cap _ hρcap_pos _ _ hCapLift using fun p : r₆.surface.sites.sites =>
      uniEng_noSites_cap_lift (K := K) (r₆.cap p.1) (r₆.capsHaveNoSites rfl p.1 p.2)
        hWo hΦ_cd hΦ_bij hΦ_inj (hCap_W p) hW_K hηcap0 hηcap_half
    -- Compact inner part `K_cap_in p` of each `.first` cap (for `‖z‖ ≤ 1 - η_cap / 16`), disjoint from `r₆.surface.image`:
    let K_cap_in (p : r₆.surface.sites.sites) : Set complexTwoSpace :=
      (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - η_cap / 16) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKcapIn_sub_int : ∀ p, K_cap_in p ⊆ (r₆.cap p.1).interiorImage := fun p => by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl p.1 p.2)
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hz_pd : z ∈ (r₆.cap p.1).sites.puncturedDisk := hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z, (r₆.cap p.1).sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
      rintro ⟨⟨u, v⟩, huv, hEq⟩
      obtain ⟨hu1, hv0⟩ := attachingCircle_iff.mp huv; subst hv0
      have hu_pd : u ∈ (r₆.cap p.1).sites.puncturedDisk := hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hu1.le
      have hpl := (r₆.cap p.1).embeddingOn_parametrization.injOn
        ((r₆.cap p.1).sites.plane_mem_surface hu_pd) ((r₆.cap p.1).sites.plane_mem_surface hz_pd) hEq
      have hzu := (r₆.cap p.1).sites.diffeoOn_planeInclusion.injOn
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hu_pd)
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart hz_pd) hpl
      rw [← hzu] at hz_lt1; linarith
    have hKcapIn_cpt : ∀ p, IsCompact (K_cap_in p) := fun p => by
      have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl p.1 p.2)
      have hsub : closedBall (0 : ℂ) (1 - η_cap / 16) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ zeroSlice (r₆.cap p.1).sites.puncturedDisk := by
        rintro ⟨z, w⟩ ⟨hz, hw⟩
        exact ⟨hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), hw⟩
      have hcd : ContinuousOn (r₆.cap p.1).attachingBoundary.chart (zeroSlice (r₆.cap p.1).sites.puncturedDisk) :=
        ((r₆.cap p.1).sites.thickenedBase_diffeoOn.join (r₆.cap p.1).diffeoOn (r₆.cap p.1).sites.thickenedBase_maps).cont
      exact ((isCompact_closedBall (0 : ℂ) (1 - η_cap / 16)).prod isCompact_singleton).image_of_continuousOn (hcd.mono hsub)
    -- Open room `U_in_6` with compact closure `K_body ⊆ U_box` containing `K_s` and all `(r₆.cap p).image`:
    let K_core0 : Set complexTwoSpace :=
      r₆.surface.chart '' (K_s ×ˢ ({(0 : ℂ)} : Set ℂ)) ∪ ⋃ p : r₆.surface.sites.sites, (r₆.cap p.1).image
    have hKcore0_cpt : IsCompact K_core0 :=
      ((hKs_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun x hx => ⟨hKs_sub hx.1, hx.2⟩)).union
        (isCompact_iUnion fun p => (r₆.cap p.1).isCompact_image)
    obtain ⟨U_in_6, hUin6_o, hKcore0_Uin, hUin6_cl_cpt, hUin6_cl_sub⟩ :=
      p1bStep3_compact_sub_open_closure hKcore0_cpt hUbox_o (union_subset hKs_img_U (iUnion_subset hCap_U))
    let K_body : Set complexTwoSpace := closure U_in_6
    -- Surface tube margins:
    obtain ⟨ρ_KsU, hρKsU0, hKsU_sub⟩ :=
      uniEng_open_contains_surfaceTube r₆.surface hWo hr₆_surf_W hKs_cpt hKs_sub hUin6_o
        (subset_union_left.trans hKcore0_Uin)
    let O_surf_clean : Set complexTwoSpace := (V_B ∪ W_noK) \ ⋃ p : r₆.surface.sites.sites, K_cap_in p
    have hOsurfCl_o : IsOpen O_surf_clean :=
      (hVB_o.union hWnoK_o).sdiff (isCompact_iUnion hKcapIn_cpt).isClosed
    have hSurf_Ocl : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O_surf_clean := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      refine ⟨?_, ?_⟩
      · by_cases hB : r₆.surface.parametrization s ∈ B₆
        · exact Or.inl (hB₆_VB hB)
        · exact Or.inr ⟨hr₆_surf_W ⟨s, hs, rfl⟩, fun hK =>
            Set.disjoint_left.mp hK_rest ⟨_, ⟨Or.inl ⟨s, hs, rfl⟩, hB⟩, rfl⟩ hK⟩
      · intro hmem; rcases mem_iUnion.mp hmem with ⟨p, hp⟩
        exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p.1 p.2) ⟨s, hs, rfl⟩ (hKcapIn_sub_int p hp)
    obtain ⟨ρ_surfCl, hρsurfCl0, hSurfCl_sub⟩ :=
      uniEng_open_contains_surfaceTube r₆.surface hWo hr₆_surf_W
        r₆.surface.sites.isCompact_surface Subset.rfl hOsurfCl_o hSurf_Ocl
    -- Per-cap tube margins (staying in `U_in_6 ∩ (V_B ∪ W_noK)`, off other `(r₆.cap q).image`, inner part in `W_noK` and off `r₆.surface` tube):
    have hCapMargin : ∀ p : r₆.surface.sites.sites,
        ∃ ρ_cm : ℝ, 0 < ρ_cm ∧
          (r₆.cap p.1).chart '' ((r₆.cap p.1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_cm)) ⊆
            (U_in_6 ∩ (V_B ∪ W_noK)) \ ⋃ (q : r₆.surface.sites.sites) (_ : q ≠ p), (r₆.cap q.1).image ∧
          Disjoint
            ((r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - η_cap / 8) ×ˢ closedBall (0 : ℂ) (2 * ρ_cm)))
            (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_cm))) ∧
          (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - η_cap / 8) ×ˢ closedBall (0 : ℂ) (2 * ρ_cm)) ⊆ W_noK := by
      intro p
      let O_p : Set complexTwoSpace :=
        (U_in_6 ∩ (V_B ∪ W_noK)) \ ⋃ (q : r₆.surface.sites.sites) (_ : q ≠ p), (r₆.cap q.1).image
      have hOp_o : IsOpen O_p := (hUin6_o.inter (hVB_o.union hWnoK_o)).sdiff
        (isCompact_iUnion fun q => isCompact_iUnion fun _ => (r₆.cap q.1).isCompact_image).isClosed
      have hCap_Op : (r₆.cap p.1).chart '' ((r₆.cap p.1).sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O_p := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        have hym : (r₆.cap p.1).parametrization s ∈ (r₆.cap p.1).image := ⟨s, hs, rfl⟩
        refine ⟨⟨hKcore0_Uin (Or.inr (mem_iUnion.mpr ⟨p, hym⟩)), ?_⟩, fun hq => ?_⟩
        · by_cases hB : (r₆.cap p.1).parametrization s ∈ B₆
          · exact Or.inl (hB₆_VB hB)
          · exact Or.inr ⟨hCap_W p hym, fun hK =>
              Set.disjoint_left.mp hK_rest ⟨_, ⟨hCap_in_supp p hym, hB⟩, rfl⟩ hK⟩
        · rcases mem_iUnion₂.mp hq with ⟨q, hqp, hyq⟩
          exact Set.disjoint_left.mp (r₆.capsPairwiseDisjoint rfl (Subtype.coe_ne_coe.mpr hqp.symm)) hym hyq
      obtain ⟨ρ₁, hρ₁0, hρ₁_sub⟩ :=
        uniEng_open_contains_surfaceTube (r₆.cap p.1) hWo (hCap_W p)
          (r₆.cap p.1).sites.isCompact_surface Subset.rfl hOp_o hCap_Op
      -- Separate compact `K_in8 p := (r₆.cap p).attachingBoundary.chart '' (closedBall 0 (1 - η_cap/8) ×ˢ {0})` from `r₆.surface.image`:
      have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl p.1 p.2)
      let K_sf8 : Set (r₆.cap p.1).sites.ambientSurface :=
        (r₆.cap p.1).sites.planeInclusion '' closedBall (0 : ℂ) (1 - η_cap / 8)
      have hKsf8_sub : K_sf8 ⊆ (r₆.cap p.1).sites.surface := by
        rintro _ ⟨z, hz, rfl⟩
        exact (r₆.cap p.1).sites.plane_mem_surface
          (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)))
      have hKsf8_cpt : IsCompact K_sf8 :=
        (isCompact_closedBall (0 : ℂ) (1 - η_cap / 8)).image_of_continuousOn
          ((r₆.cap p.1).sites.diffeoOn_planeInclusion.cont.mono fun z hz =>
            (r₆.cap p.1).sites.puncturedDisk_subset_chart
              (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))))
      have hKin8_sub : (r₆.cap p.1).chart '' (K_sf8 ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ K_cap_in p := by
        rintro _ ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
        exact ⟨(z, w), ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), hw⟩, rfl⟩
      have hKin8_cpt : IsCompact ((r₆.cap p.1).chart '' (K_sf8 ×ˢ ({(0 : ℂ)} : Set ℂ))) :=
        (hKsf8_cpt.prod isCompact_singleton).image_of_continuousOn
          ((r₆.cap p.1).diffeoOn.cont.mono fun x hx => ⟨hKsf8_sub hx.1, hx.2⟩)
      have hKin8_disj : Disjoint ((r₆.cap p.1).chart '' (K_sf8 ×ˢ ({(0 : ℂ)} : Set ℂ))) r₆.surface.image :=
        (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left (hKin8_sub.trans (hKcapIn_sub_int p))
      have hKin8_WnoK : (r₆.cap p.1).chart '' (K_sf8 ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W_noK := by
        intro y hy
        have hy_int := hKcapIn_sub_int p (hKin8_sub hy)
        refine ⟨hCap_W p hy_int.1, fun hK => Set.disjoint_left.mp hK_rest ⟨y, ⟨hCap_in_supp p hy_int.1, fun hB => ?_⟩, rfl⟩ hK⟩
        rcases mem_iUnion.mp hB with ⟨o, ho⟩
        exact Set.disjoint_left.mp hKin8_disj hy (r₆.surface.outgoingBoundary_subset_interior o.1 ho).1
      obtain ⟨O₁, O₂, hO₁_o, hO₂_o, hSub₁, hSub₂, hDisj_O⟩ :=
        separated_by_open hKin8_cpt r₆.surface.isCompact_image hKin8_disj
      obtain ⟨ρ₂, hρ₂0, hρ₂_sub⟩ :=
        uniEng_open_contains_surfaceTube (r₆.cap p.1) hWo (hCap_W p) hKsf8_cpt hKsf8_sub
          (hO₁_o.inter hWnoK_o) (subset_inter hSub₁ hKin8_WnoK)
      obtain ⟨ρ₃, hρ₃0, hρ₃_sub⟩ :=
        uniEng_open_contains_surfaceTube r₆.surface hWo hr₆_surf_W
          r₆.surface.sites.isCompact_surface Subset.rfl hO₂_o (by
            rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact hSub₂ ⟨s, hs, rfl⟩)
      refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁0 (lt_min hρ₂0 hρ₃0), ?_, ?_, ?_⟩
      · exact (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [min_le_left ρ₁ (min ρ₂ ρ₃)])))).trans hρ₁_sub
      · refine hDisj_O.mono ?_ ((image_mono (Set.prod_mono Subset.rfl
          (closedBall_subset_closedBall (by linarith [(min_le_right ρ₁ (min ρ₂ ρ₃)).trans (min_le_right ρ₂ ρ₃)])))).trans hρ₃_sub)
        rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        exact (hρ₂_sub ⟨((r₆.cap p.1).sites.planeInclusion z, w),
          ⟨⟨z, hz, rfl⟩, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans
            (by linarith [(min_le_right ρ₁ (min ρ₂ ρ₃)).trans (min_le_left ρ₂ ρ₃)]))⟩, rfl⟩).1
      · rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        exact (hρ₂_sub ⟨((r₆.cap p.1).sites.planeInclusion z, w),
          ⟨⟨z, hz, rfl⟩, mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans
            (by linarith [(min_le_right ρ₁ (min ρ₂ ρ₃)).trans (min_le_left ρ₂ ρ₃)]))⟩, rfl⟩).2
    choose ρ_cm hρcm_pos hCapM_sub hCapM_disj hCapM_WnoK using hCapMargin
    let S_rho : Finset ℝ :=
      {ρ_surf, ρ_tube / 4, ρ_tube0 / 4, η / 4, ρ_KsU, ρ_surfCl, δ_att / 2,
        δ_pt / 2, 1 / (2 * Real.pi), (1 - η_cap / 8) * 2} ∪
      (Finset.univ.image fun p : r₆.surface.sites.sites => min (4 * ρ_cap p) (min (4 * δ_g p) (ρ_cm p)))
    let ρ_max : ℝ := S_rho.min' (Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _)))
    have hρmax_pos : 0 < ρ_max := by
      dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hρsurf_pos | positivity | linarith
      · rcases Finset.mem_image.mp hx2 with ⟨p, -, rfl⟩
        exact lt_min (by linarith [hρcap_pos p]) (lt_min (by linarith [hδg_pos p]) (hρcm_pos p))
    have hρ_le : ∀ x ∈ S_rho, ρ_max ≤ x := fun x hx => Finset.min'_le S_rho x hx
    refine ⟨ρ_max, K_body, hρmax_pos, hUin6_cl_cpt, hUin6_cl_sub, ?_⟩
    intro ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq
    have hρ_surf : ρ_base < ρ_surf := hρ_lt.trans_le (hρ_le _ (by simp [S_rho]))
    have hρ_t : 4 * ρ_base < ρ_tube := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_t0 : 4 * ρ_base < ρ_tube0 := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_eta : 4 * ρ_base < η := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_KsU : ρ_base < ρ_KsU := hρ_lt.trans_le (hρ_le _ (by simp [S_rho]))
    have hρ_sCl : ρ_base < ρ_surfCl := hρ_lt.trans_le (hρ_le _ (by simp [S_rho]))
    have hρ_datt : 2 * ρ_base < δ_att := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_dpt : 2 * ρ_base < δ_pt := by have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_pi : ρ_base < 1 / (2 * Real.pi) := hρ_lt.trans_le (hρ_le _ (by simp [S_rho]))
    have hρ_rad_cap : ρ_base / 8 < (1 - η_cap / 8) / 2 := by
      have := hρ_lt.trans_le (hρ_le _ (by simp [S_rho])); linarith
    have hρ_p : ∀ p : r₆.surface.sites.sites, ρ_base / 8 < ρ_cap p ∧ ρ_base / 8 < δ_g p ∧ ρ_base < ρ_cm p := fun p => by
      have hm := hρ_lt.trans_le (hρ_le _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)))
      exact ⟨by linarith [hm.trans_le (min_le_left _ _)],
        by linarith [hm.trans_le ((min_le_right _ _).trans (min_le_left _ _))],
        hm.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    obtain ⟨e, S₆, hG, hS₆_W, hS₆_tube, hS₆_split, _, hS₆_tor_norm, hS₆_bdy, hS₆_tor, ⟨η_col, hηcol0, _, hS₆_col⟩, hS₆_base⟩ :=
      hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    let ρ_tor : ℝ := ρ_base / 8
    let lam_tor : ℝ := 2 * Real.pi * ρ_tor
    have hρtor0 : 0 < ρ_tor := by positivity
    have hlam0 : 0 < lam_tor := by positivity
    have hlam1 : lam_tor ≤ 1 := by
      dsimp only [lam_tor, ρ_tor]
      have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * (1 / (2 * Real.pi) / 8) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h2 : 2 * Real.pi * (1 / (2 * Real.pi) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
      linarith
    obtain ⟨hH_cd, hH_deriv, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
    let TW_c : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_cap (p1bStep3_pinchBridgeLift lam_tor)
    obtain ⟨hTWc_cd, hTWc_bij, hTWc_inj, hTWc_norm, hTWc_snd, hTWc_id⟩ :=
      p1bStep3_collarTwistEuc4_props hηcap0 hηcap_half hH_cd hH_deriv hH_per
    -- Lift each `.first` cap `r₆.cap (e j).1` to `C_A j : SmoothCap4D (S₆.toThickened.basisA j)`:
    have hCA_each : ∀ j : Fin S₆.toThickened.genus,
        let j0 : Fin (Fintype.card r₆.surface.sites.sites) := j.cast hG
        ∃ C_j : SmoothCap4D (S₆.toThickened.basisA j),
          Set.range C_j.disc.framing ⊆
            Φ '' ((r₆.cap (e j0).1).chart '' ((r₆.cap (e j0).1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_tor))) ∧
          Disjoint (C_j.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S₆.toThickened.thickening ∧
          (∀ {α ρ_s : ℝ} (_hα0 : 0 < |α|) (hα16 : |α| ≤ 1 / 16)
            (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin α| / 4),
            let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
            Disjoint (Set.range (C_j.subCap hα16 hρs0 hρ32).disc.framing) (Φ '' r₆.support ∪ K_caps)) := by
      intro j j0
      have hj_eq : j = j0.cast hG.symm := by ext; rfl
      have hbA_eq : ∀ p : attachingRegion,
          (S₆.toThickened.basisA j).map p =
            Φ ((r₆.cap (e j0).1).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p.1)))) := fun p => by
        rw [hj_eq, (hS₆_bdy j0 η_cap hηcap0 p).1]
        have htw_s := p1bStep3_collarTwistEuc4_on_attaching hηcap0 (by linarith) (lam := lam_tor) p
        have hgm := hδg_eq (e j0) hηcap0 (hηcap_dg (e j0)) hρtor0 (hρ_p (e j0)).2.1 hsgn
          hTWc_norm hTWc_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
        dsimp only [TW_c] at hgm ⊢
        rw [htw_s] at hgm ⊢
        exact congrArg Φ hgm.symm
      obtain ⟨C_j, _, _, hCj_tube, hCj_fr, hCj_avoid_self⟩ :=
        hCapLift (e j0) ρ_tor hρtor0 (hρ_p (e j0)).1 hTWc_cd hTWc_bij hTWc_inj hTWc_norm hTWc_snd hTWc_id hsgn hbA_eq
      have hCj_disj_S₆ : Disjoint (C_j.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S₆.toThickened.thickening := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyS
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rw [hCj_fr p] at hyS
        by_cases hge : 1 - η_cap / 8 ≤ ‖(p.1 : Euc2)‖
        · set w_pol := p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))
          have hgm := hδg_eq (e j0) hηcap0 (hηcap_dg (e j0)) hρtor0 (hρ_p (e j0)).2.1 hsgn
            hTWc_norm hTWc_snd p hge
          set u_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1
          set v_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2
          have hu_lo : 1 - η_cap / 8 ≤ ‖u_t‖ := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using hge
          have hu_le : ‖u_t‖ ≤ 1 := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
          have hv0 : |v_t 0| ≤ 3 / 2 := by
            dsimp [v_t]; rw [hTWc_snd]
            have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have hv1 : |v_t 1| ≤ 3 / 2 := by
            dsimp [v_t]; rw [hTWc_snd]
            have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have hw_eq : w_pol = p1bStep3_polarCollarMap η_cap ρ_tor sgn (euc2ProdToEuc4 (u_t, v_t)) := by
            simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
          have hout := p1bStep3_polarCollarMap_outlet_props hηcap0 hηcap_half hρtor0 hsgn
            hρ_rad_cap hu_lo hu_le hv0 hv1 .first
          have hgt_tor : ρ_tor < ‖(TorusFactor.first.outletCoordinates w_pol).2‖ := by
            rw [hw_eq]
            exact p1bStep3_polarCollarMap_exit_norm_gt hηcap0 hηcap_half hρtor0 hsgn
              hρ_rad_cap hu_lo (by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using hplt) hv1 .first
          have ht_pt : (TorusFactor.first.outletCoordinates w_pol).1 ∈ puncturedTorus := by
            rw [hw_eq]; exact hδpt .first _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
          have hw_lt_tube : ‖(TorusFactor.first.outletCoordinates w_pol).2‖ < ρ_tube := by
            rw [hw_eq]; linarith [hout.2.2.1, hηcap_t, hρ_t]
          rw [hgm] at hyS
          have hle_tor := hS₆_tor_norm j0 _ _ ht_pt hyS hw_lt_tube
          linarith
        · push Not at hge
          have hbd := p1bStep3_polarCollarMap_handle_bounds hηcap0 (by linarith) hρtor0 hsgn (by linarith)
            (u := (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW_c (handleToEuc4 p))).2)
            (by rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
            (by rw [hTWc_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
          rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
          have hpc1_le : ‖(p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))).1‖ ≤ 1 - η_cap / 8 := by
            have h1 : ‖(p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))).1‖ ≤
                ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖ := hbd.1
            have hu1 : ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p))).1‖ = ‖(p.1 : Euc2)‖ := by rw [hTWc_norm]; rfl
            linarith
          rcases hS₆_tube hyS with ⟨z_s, hz_s, hEq⟩
          have hz1_W : (r₆.cap (e j0).1).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))) ∈ W := by
            have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl (e j0).1 (e j0).2)
            have hsub1 : (r₆.cap (e j0).1).attachingBoundary.chart
                (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))) ∈
                (r₆.cap (e j0).1).chart '' ((r₆.cap (e j0).1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_cm (e j0))) :=
              ⟨((r₆.cap (e j0).1).sites.planeInclusion _, _),
                ⟨(r₆.cap (e j0).1).sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr (by linarith)),
                 mem_closedBall_zero_iff.mpr (by
                   have hb2 : ‖(p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))).2‖ ≤ 2 * ρ_tor := hbd.2.1
                   dsimp [ρ_tor] at hb2; linarith [(hρ_p (e j0)).2.2])⟩, rfl⟩
            exact hUbox_W (hUin6_cl_sub (subset_closure ((hCapM_sub (e j0)) hsub1).1.1))
          have hz2_W : z_s ∈ W := by
            rcases hz_s with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
            exact (htube0_sub (a := (s, w)) ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw, hρ_t0])⟩).2
          have hEqz := hΦ_inj hz1_W hz2_W hEq.symm
          have hm1 : (r₆.cap (e j0).1).attachingBoundary.chart
              (p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))) ∈
              (r₆.cap (e j0).1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - η_cap / 8) ×ˢ closedBall (0 : ℂ) (2 * ρ_cm (e j0))) :=
            ⟨_, ⟨mem_closedBall_zero_iff.mpr hpc1_le,
              mem_closedBall_zero_iff.mpr (by
                have hb2 : ‖(p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p))).2‖ ≤ 2 * ρ_tor := hbd.2.1
                dsimp [ρ_tor] at hb2; linarith [(hρ_p (e j0)).2.2])⟩, rfl⟩
          have hm2 : z_s ∈ r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_cm (e j0))) :=
            (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [(hρ_p (e j0)).2.2])))) hz_s
          exact Set.disjoint_left.mp (hCapM_disj (e j0)) hm1 (hEqz ▸ hm2)
      refine ⟨C_j, hCj_tube, hCj_disj_S₆, ?_⟩
      intro α ρ_s hα0 hα16 hρs0 hρs
      let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [Set.disjoint_left]; rintro y hyC hyBad
      have hyC_tube : y ∈ Φ '' ((r₆.cap (e j0).1).chart '' ((r₆.cap (e j0).1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_tor))) :=
        hCj_tube ((C_j.subCap_range_subset hα16 hρs0 hρ32) hyC)
      rcases hyC_tube with ⟨z_c, hz_c, rfl⟩
      have hzc_M := hCapM_sub (e j0) ((image_mono (Set.prod_mono Subset.rfl
        (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith [(hρ_p (e j0)).2.2])))) hz_c)
      have hzc_W : z_c ∈ W := hUbox_W (hUin6_cl_sub (subset_closure hzc_M.1.1))
      have hzc_sub_not_zeroIm : ∀ (s_0 : r₆.surface.sites.ambientSurface) (t_0 : ℝ),
          s_0 ∈ r₆.surface.sites.surface → |t_0| < ρ_tube0 →
          z_c = r₆.surface.chart (s_0, (t_0 : ℂ)) →
          (t_0 = 0 ∨ Φ z_c ∈ K_caps) → False := by
        intro s_0 t_0 hs_0 ht0_lt hEq_s hCase
        rcases hyC with ⟨p, hpeq⟩
        set p' : StandardHandle := (p.1, ⟨WithLp.toLp 2 ![ρ_s * p.2.1 0, Real.sin α + ρ_s * p.2.1 1],
          mem_closedBall_zero_iff.mpr (by
            have h1 := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := torusBaseE0)
              (mem_closedBall_zero_iff.mp p.2.2)
            have h2 := normalStripBlendMap_eq_affine (α := α) (ρ := ρ_s) (u := torusBaseE0) (v := p.2.1)
              (by rw [norm_torusBaseE0]; norm_num)
            rwa [h2] at h1)⟩)
        have hsub_eq : (C_j.subCap hα16 hρs0 hρ32).disc.framing p = C_j.disc.framing p' := by
          rw [← (C_j.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C_j.disc.extMap_eq p']; rfl
        rw [hsub_eq, hCj_fr p'] at hpeq
        set w_pol := p1bStep3_polarCollarMap η_cap ρ_tor sgn (TW_c (handleToEuc4 p'))
        have hw_bd := p1bStep3_polarCollarMap_handle_bounds hηcap0 (by linarith) hρtor0 hsgn (by linarith)
          (u := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1) (v := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2)
          (by rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p'.1.2)
          (by rw [hTWc_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p'.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hw_bd
        have hzc_eq : (r₆.cap (e j0).1).attachingBoundary.chart w_pol = z_c := by
          have hns := surface_of_no_sites (r₆.capsHaveNoSites rfl (e j0).1 (e j0).2)
          have hw1 : ‖w_pol.1‖ ≤ 1 := by
            have hb1 : ‖w_pol.1‖ ≤ ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1‖ := hw_bd.1
            have hu1 : ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1‖ = ‖(p'.1 : Euc2)‖ := by rw [hTWc_norm]; rfl
            exact hb1.trans (hu1.le.trans (mem_closedBall_zero_iff.mp p'.1.2))
          have hw2 : ‖w_pol.2‖ ≤ 2 * ρ_cm (e j0) := by
            have hb2 : ‖w_pol.2‖ ≤ 2 * ρ_tor := hw_bd.2.1
            dsimp [ρ_tor] at hb2; linarith [(hρ_p (e j0)).2.2]
          have hsub : (r₆.cap (e j0).1).attachingBoundary.chart w_pol ∈
              (r₆.cap (e j0).1).chart '' ((r₆.cap (e j0).1).sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_cm (e j0))) :=
            ⟨((r₆.cap (e j0).1).sites.planeInclusion w_pol.1, w_pol.2),
              ⟨(r₆.cap (e j0).1).sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hw1),
               mem_closedBall_zero_iff.mpr hw2⟩, rfl⟩
          exact hΦ_inj (hUbox_W (hUin6_cl_sub (subset_closure ((hCapM_sub (e j0)) hsub).1.1))) hzc_W hpeq
        by_cases hge : 1 - η_cap / 8 ≤ ‖(p'.1 : Euc2)‖
        · have hgm := hδg_eq (e j0) hηcap0 (hηcap_dg (e j0)) hρtor0 (hρ_p (e j0)).2.1 hsgn
            hTWc_norm hTWc_snd p' hge
          rw [hgm] at hzc_eq
          set u_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1
          set v_t := (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2
          have hu_lo : 1 - η_cap / 8 ≤ ‖u_t‖ := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using hge
          have hu_le : ‖u_t‖ ≤ 1 := by dsimp [u_t]; rw [hTWc_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p'.1.2
          have hv0 : |v_t 0| ≤ 3 / 2 := by
            dsimp [v_t]; rw [hTWc_snd]
            have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p'.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p'.2.2)
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have hv1 : |v_t 1| ≤ 3 / 2 := by
            dsimp [v_t]; rw [hTWc_snd]
            have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p'.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p'.2.2)
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have hweq : w_pol = p1bStep3_polarCollarMap η_cap ρ_tor sgn (euc2ProdToEuc4 (u_t, v_t)) := by
            simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
          have hout := p1bStep3_polarCollarMap_outlet_props hηcap0 hηcap_half hρtor0 hsgn
            hρ_rad_cap hu_lo hu_le hv0 hv1 .first
          have hw_lt : ‖(TorusFactor.first.outletCoordinates w_pol).2‖ < ρ_tube0 := by
            rw [hweq]; linarith [hout.2.2.1, hηcap_t0, hρ_t0]
          have ht_pt : (TorusFactor.first.outletCoordinates w_pol).1 ∈ puncturedTorus := by
            rw [hweq]; exact hδpt .first _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
          have hs1 := htube0_sub (a := (r₆.surface.sites.torusInclusion (e j0).1 (TorusFactor.first.outletCoordinates w_pol).1,
              (TorusFactor.first.outletCoordinates w_pol).2))
            ⟨hsurf_sub (r₆.surface.sites.torus_mem_surface (e j0).2 _ ht_pt), mem_ball_zero_iff.mpr hw_lt⟩
          have hs2 := htube0_sub (a := (s_0, (t_0 : ℂ)))
            ⟨hsurf_sub hs_0, mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht0_lt)⟩
          have hpEq := e_r.injOn hs1.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hzc_eq.trans hEq_s)
          have him0 : w_pol.2.im = 0 := by
            have h2 := congrArg (fun q : r₆.surface.sites.ambientSurface × ℂ => q.2.im) hpEq
            simpa [TorusFactor.outletCoordinates, toComplex] using h2
          have hv1_ne : (euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2 1 ≠ 0 := by
            rw [hTWc_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p', Matrix.cons_val_one]
            exact fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
          have hv1_bd : |(euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).2 1| ≤ 1 := by
            have hp2 : ‖(p'.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p'.2.2
            rw [hTWc_snd]
            exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((euc4ToEuc2Prod (handleToEuc4 p')).2) (1 : Fin 2)).trans
              (by simpa [handleToEuc4] using hp2)
          exact fplus_polarCollarMap_im_ne_zero hρtor0 hsgn hv1_bd hv1_ne him0
        · push Not at hge
          have hpc1_le : ‖w_pol.1‖ ≤ 1 - η_cap / 8 := by
            have hb1 : ‖w_pol.1‖ ≤ ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1‖ := hw_bd.1
            have hu1 : ‖(euc4ToEuc2Prod (TW_c (handleToEuc4 p'))).1‖ = ‖(p'.1 : Euc2)‖ := by rw [hTWc_norm]; rfl
            linarith
          have hw2 : ‖w_pol.2‖ ≤ 2 * ρ_cm (e j0) := by
            have hb2 : ‖w_pol.2‖ ≤ 2 * ρ_tor := hw_bd.2.1
            dsimp [ρ_tor] at hb2; linarith [(hρ_p (e j0)).2.2]
          have hm1 : z_c ∈ (r₆.cap (e j0).1).attachingBoundary.chart ''
              (closedBall (0 : ℂ) (1 - η_cap / 8) ×ˢ closedBall (0 : ℂ) (2 * ρ_cm (e j0))) :=
            ⟨w_pol, ⟨mem_closedBall_zero_iff.mpr hpc1_le, mem_closedBall_zero_iff.mpr hw2⟩, hzc_eq⟩
          rcases hCase with rfl | hK_in
          · have hm2 : z_c ∈ r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_cm (e j0))) :=
              ⟨(s_0, 0), ⟨hs_0, mem_closedBall_self (by positivity)⟩, by simpa using hEq_s.symm⟩
            exact Set.disjoint_left.mp (hCapM_disj (e j0)) hm1 hm2
          · exact (hCapM_WnoK (e j0) hm1).2 hK_in
      rcases hyBad with ⟨z_b, hz_b, hEq_b⟩ | hK_y
      · have hz_eq : z_c = z_b := hΦ_inj hzc_W (hr₆_W hz_b) hEq_b.symm
        subst hz_eq
        rcases hz_b with hSurf | ⟨_, hCaps⟩
        · rcases hSurf with ⟨s_0, hs_0, hEq_s⟩
          exact hzc_sub_not_zeroIm s_0 0 hs_0 (by simpa using hρtube0_pos) (by simpa using hEq_s.symm) (Or.inl rfl)
        · rcases hCaps with ⟨q, hq, hqim, _⟩
          by_cases hqp : (⟨q, hq⟩ : r₆.surface.sites.sites) = e j0
          · rw [congrArg Subtype.val hqp] at hqim
            exact Set.disjoint_left.mp (hCj_avoid_self hα0 hα16 hρs0 hρs) hyC ⟨z_c, hqim, rfl⟩
          · exact hzc_M.2 (mem_iUnion₂.mpr ⟨⟨q, hq⟩, hqp, hqim⟩)
      · rcases hzc_M.1.2 with hVB | hWnoK
        · rcases mem_iUnion.mp hVB with ⟨o, ho⟩
          obtain ⟨s_0, hs_0, t_0, ht0_lt, hEq_t⟩ := hVo_real o z_c ho hK_y
          exact hzc_sub_not_zeroIm s_0 t_0 hs_0 ht0_lt hEq_t (Or.inr hK_y)
        · exact hWnoK.2 hK_y
    choose C_A hCA_tube hCA_disj hCA_avoid using hCA_each
    -- Shift both `S₆` and `C_A` by fixed `α₀ = 1/400, ρ₀ = sin α₀ / 16` into `w.im > 0`:
    let α₀ : ℝ := 1 / 400
    have hα₀0 : 0 < α₀ := by norm_num
    have hα₀200 : α₀ ≤ 1 / 200 := by norm_num
    have hα₀abs : |α₀| ≤ 1 / 200 := by rw [abs_of_pos hα₀0]; exact hα₀200
    have hα₀16 : |α₀| ≤ 1 / 16 := hα₀abs.trans (by norm_num)
    have hsinα₀_pos : 0 < Real.sin α₀ := Real.sin_pos_of_pos_of_lt_pi hα₀0 (by linarith [Real.two_le_pi])
    let ρ₀ : ℝ := Real.sin α₀ / 16
    have hρ₀0 : 0 < ρ₀ := by positivity
    have hρ₀sin : ρ₀ ≤ Real.sin α₀ / 8 := by dsimp [ρ₀]; linarith
    have hρ₀4 : ρ₀ ≤ |Real.sin α₀| / 4 := by rw [abs_of_pos hsinα₀_pos]; dsimp [ρ₀]; linarith
    have hρ₀32 : ρ₀ ≤ 1 / 32 := fplus_rho_le_32 hα₀16 hρ₀4
    let S₆_sh := S₆.subStage hα₀abs hρ₀0 hρ₀32
    have hαA_abs : |Real.arcsin (8 * α₀)| ≤ 1 / 16 :=
      (abs_arcsin_eight_le_gropeShiftBound (h := 0) (by rw [abs_of_pos hα₀0]; change (1 / 400 : ℝ) ≤ 1 / 200; norm_num)).trans
        (by change (1 / 200 : ℝ) ≤ 1 / 16; norm_num)
    have hαA_0 : 0 < |Real.arcsin (8 * α₀)| := by
      have hpos : 0 < Real.arcsin (8 * α₀) := Real.arcsin_pos.mpr (by positivity)
      rwa [abs_of_pos hpos]
    have hρ₀_A : ρ₀ ≤ |Real.sin (Real.arcsin (8 * α₀))| / 4 := by
      rw [Real.sin_arcsin (by dsimp [α₀]; norm_num) (by dsimp [α₀]; norm_num),
        abs_of_pos (by dsimp [α₀]; norm_num : (0 : ℝ) < 8 * α₀)]
      have hsin_le : Real.sin α₀ ≤ α₀ := Real.sin_le hα₀0.le
      dsimp only [ρ₀]; linarith
    let C_A_sh : ∀ j : Fin S₆_sh.toThickened.genus, SmoothCap4D (S₆_sh.toThickened.basisA j) :=
      fun j => (C_A j).subCap hαA_abs hρ₀0 hρ₀32
    have hS₆sh_disj_bad : Disjoint S₆_sh.toThickened.thickening (Φ '' r₆.support ∪ K_caps) := by
      have hdisj_zero := uniEng_oaiStage_subStage_disj_zeroIm r₆.surface hΦ_inj he_eq hsurf_sub htube0_sub
        hη0 hη1 hρ0 hsgn (by linarith) (by linarith) hTW_norm hTW_snd hTW_id hη_sites hlam1 e S₆ hG
        hS₆_tor hS₆_base (by rwa [abs_of_pos hα₀0]) hα₀abs hρ₀0 hρ₀4
      rw [Set.disjoint_left]; rintro y hyS hyBad
      have hy_t : y ∈ Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) :=
        hS₆_tube (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hyS)
      rcases hy_t with ⟨z_s, hz_s, rfl⟩
      have hzs_clean : z_s ∈ O_surf_clean := hSurfCl_sub ((image_mono (Set.prod_mono Subset.rfl
        (closedBall_subset_closedBall (by linarith)))) hz_s)
      have hzs_W : z_s ∈ W := by
        rcases hz_s with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube0_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      rcases hyBad with ⟨z_b, hz_b, hEq_b⟩ | hK_y
      · have hzeq : z_s = z_b := hΦ_inj hzs_W (hr₆_W hz_b) hEq_b.symm
        subst hzeq
        rcases hz_b with hSurf | ⟨_, hCaps⟩
        · rcases hSurf with ⟨s, hs, rfl⟩
          exact Set.disjoint_left.mp hdisj_zero hyS
            ⟨_, ⟨(s, 0), ⟨hs, by simp [hρtube0_pos], rfl⟩, rfl⟩, rfl⟩
        · rcases hCaps with ⟨p, hp, hpim, _⟩
          have hpin : z_s ∈ (r₆.cap p).attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
            rwa [← uniEng_noSites_image_eq (r₆.cap p) (r₆.capsHaveNoSites rfl p hp)]
          rcases hpin with ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, rfl⟩
          have hw0 : w₀ = 0 := hw₀; subst hw0
          by_cases hlt : ‖z₀‖ ≤ 1 - η_cap / 16
          · exact hzs_clean.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨(z₀, 0), ⟨mem_closedBall_zero_iff.mpr hlt, rfl⟩, rfl⟩⟩)
          · push Not at hlt
            have hEq_g := hδz_eq ⟨p, hp⟩ z₀ (by linarith [hηcap_dz ⟨p, hp⟩]) (mem_closedUnitDisk_iff.mp hz₀)
            rw [hEq_g] at hyS
            change Φ (r₆.surface.chart (r₆.surface.sites.outletChart p .first 1 (z₀, 0))) ∈ _ at hyS
            rw [fplus_outletChart_zero_eq] at hyS
            have h1mz : ‖toComplex (TorusFactor.first.signedDistance (1 - ‖z₀‖)) 0‖ < ρ_tube0 := by
              rw [fplus_signedDistance_norm (mem_closedUnitDisk_iff.mp hz₀)]; linarith [hηcap_t0]
            exact Set.disjoint_left.mp hdisj_zero hyS
              ⟨_, ⟨(_, toComplex (TorusFactor.first.signedDistance (1 - ‖z₀‖)) 0),
                ⟨r₆.surface.sites.torus_mem_surface hp _ (axes_subset_puncturedTorus (coordinateCircle_axes .first _)),
                 h1mz, by simp [toComplex]⟩, rfl⟩, rfl⟩
      · rcases hzs_clean.1 with hVB | hWnoK
        · rcases mem_iUnion.mp hVB with ⟨o, ho⟩
          obtain ⟨s, hs, t, ht_lt, hEq_t⟩ := hVo_real o z_s ho hK_y
          rw [hEq_t] at hyS
          exact Set.disjoint_left.mp hdisj_zero hyS
            ⟨_, ⟨(s, (t : ℂ)), ⟨hs, by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht_lt, by simp⟩, rfl⟩, rfl⟩
        · exact hWnoK.2 hK_y
    have hCAsh_disj_bad : ∀ j : Fin S₆_sh.toThickened.genus,
        Disjoint (Set.range (C_A_sh j).disc.framing) (Φ '' r₆.support ∪ K_caps) :=
      fun j => hCA_avoid j hαA_0 hαA_abs hρ₀0 hρ₀_A
    have hCAsh_disj_S₆sh : ∀ j : Fin S₆_sh.toThickened.genus,
        Disjoint ((C_A_sh j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S₆_sh.toThickened.thickening := fun j =>
      (hCA_disj j).mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩)
        (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32)
    have hb_cpt : IsCompact (Set.range b.map) := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
        ((isClosed_sphere (0 : Euc2) 1).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
      exact isCompact_range b.isEmbedding.continuous
    have hr₆_cpt_M : IsCompact (Φ '' r₆.support) :=
      r₆.isCompact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hr₆_W)
    let V_amb : Set M := (Φ '' U_in_6) \ (Φ '' r₆.support ∪ K_caps ∪ Set.range b.map)
    have hVamb_o : IsOpen V_amb :=
      (p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij hUin6_o
        (subset_closure.trans (hUin6_cl_sub.trans hUbox_W))).sdiff
        ((hr₆_cpt_M.isClosed.union hK_cl).union hb_cpt.isClosed)
    have hVamb_K : Disjoint V_amb K :=
      hW_K.mono_left (diff_subset.trans (image_mono (subset_closure.trans (hUin6_cl_sub.trans hUbox_W))))
    have hVamb_tor : ∀ j : Fin S₆_sh.toThickened.genus, S₆_sh.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := by
      intro j y hy
      have hyS : y ∈ S₆_sh.toThickened.thickening := by rw [S₆_sh.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
      have hyBad : y ∉ Φ '' r₆.support ∪ K_caps := Set.disjoint_left.mp hS₆sh_disj_bad hyS
      have hyB : y ∉ Set.range b.map := by
        rcases hy with ⟨z, hz, rfl⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy S₆ j)
          ⟨_, torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 hz, rfl⟩
      have hyU : y ∈ Φ '' U_in_6 := by
        rcases hy with ⟨z, hz, rfl⟩
        let j0 : Fin (Fintype.card r₆.surface.sites.sites) := j.cast hG
        have hj_eq : j = j0.cast hG.symm := by ext; rfl
        have hst_mpt : torusStripMap α₀ ρ₀ z ∈ modelPuncturedTorus4D :=
          torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 hz
        rcases hst_mpt with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', -⟩, hEq_st⟩
        have hθ' : ‖θ'.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ'.2
        have hφ' : ‖φ'.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ'.2
        have hv' : ‖v'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
        set tw := p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn
          (torusThickMap θ'.1 φ'.1 v'.1)
        have htw1 : tw.1 ∈ puncturedTorus :=
          p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq' v'
        have htw2_le : ‖tw.2‖ ≤ 2 * ρ_KsU := by
          have htw2_eq : tw.2 = p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1) := by
            dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
            rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ' hφ' hv']
          rw [htw2_eq]
          have hns : ‖p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)‖ =
              ‖(ρ_base / 8) • euc2ToComplex_A9 v'.1‖ := by
            have hsq : ‖p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)‖ ^ 2 =
                ‖(ρ_base / 8) • euc2ToComplex_A9 v'.1‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_apply, Complex.normSq_apply]
              have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
              simp only [p1bStep3_normalSign]
              have : (sgn * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im) *
                  (sgn * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im) =
                  ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im := by
                linear_combination ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im ^ 2 * hs2
              linarith
            nlinarith [norm_nonneg (p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)),
              norm_nonneg ((ρ_base / 8) • euc2ToComplex_A9 v'.1)]
          rw [hns, norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
          nlinarith
        change S₆.torusMap j (torusStripMap α₀ ρ₀ z) ∈ _
        rw [← hEq_st, hj_eq, hS₆_tor j0]
        exact ⟨_, hKsU_sub ⟨(r₆.surface.sites.torusInclusion (e j0).1 tw.1, tw.2),
          ⟨Or.inr (mem_biUnion (e j0).2 ⟨tw.1, htw1, rfl⟩), mem_closedBall_zero_iff.mpr htw2_le⟩, rfl⟩, rfl⟩
      exact ⟨hyU, fun h => h.elim hyBad hyB⟩
    obtain ⟨C_sh, r_col, hrcol_lt, hCsh_col, hCsh_rng, hCsh_open⟩ :=
      asymmetricContractSurfaceStageA S₆_sh C_A_sh hCAsh_disj_S₆sh V_amb hVamb_o hVamb_tor hVamb_K
    have hCsh_disj_bad : Disjoint (Set.range C_sh.disc.framing) (Φ '' r₆.support ∪ K_caps) :=
      Disjoint.mono_left hCsh_rng
        (Disjoint.union_left (Disjoint.union_left hS₆sh_disj_bad (disjoint_iUnion_left.mpr hCAsh_disj_bad))
          (Set.disjoint_left.mpr fun _ hV hB => hV.2 (Or.inl hB)))
    have hCsh_open_b : Disjoint (C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
      refine Disjoint.mono_left hCsh_open (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
      · rw [Set.disjoint_left]; rintro y ⟨hyS, hynBsh⟩ ⟨q, rfl⟩
        rw [S₆_sh.thickening_eq] at hyS
        rcases hyS with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyT
        · set v_sh : ClosedD2 := ⟨normalStripBlendMap α₀ ρ₀ p.1.1 p.2.1,
            mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα₀16 hρ₀0 hρ₀32 (mem_closedBall_zero_iff.mp p.2.2))⟩
          have hbe : S₆_sh.baseMap (handleToEuc4 p) = S₆.baseMap (handleToEuc4 (p.1, v_sh)) := by
            change S₆.baseMap (baseStripMap4D α₀ ρ₀ (handleToEuc4 p)) = _
            exact congrArg S₆.baseMap (by simp only [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v_sh])
          rw [hbe, ← S₆.agrees_b q] at hEq
          have hqb_pb : q.1 ∈ puncturedDiscBase S₆.toThickened.genus S₆.genus_pos := fun j => by
            by_contra hlt; push Not at hlt
            have := punctureBall_norm_lt_quarter S₆.genus_pos j hlt.le
            rw [mem_sphere_zero_iff_norm.mp q.2] at this; linarith
          have hInj := isEmbedding_handleToEuc4.injective (S₆.injOn_base ⟨(p.1, v_sh), hp, rfl⟩ ⟨q.1, hqb_pb, rfl⟩ hEq)
          have hp1 : ‖(p.1 : Euc2)‖ = 1 := by
            have hfst : p.1 = q.1.1 := congrArg Prod.fst hInj
            rw [hfst]; exact mem_sphere_zero_iff_norm.mp q.2
          have hSh_b : S₆_sh.toThickened.b.map ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩ = b.map q := by
            rw [← S₆_sh.agrees_b ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbe, hEq, S₆.agrees_b q]
          exact hynBsh ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hSh_b⟩
        · rcases mem_iUnion.mp hyT with ⟨j, z, hz, hEq⟩
          exact Set.disjoint_left.mp (torusMap_disjoint_bdy S₆ j)
            ⟨_, torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 hz, hEq⟩ (mem_range_self q)
      · exact disjoint_iUnion_left.mpr fun j =>
          (hCA_disj j).mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩) S₆.toThickened.bdry_subset
      · exact Set.disjoint_left.mpr fun _ hV hB => hV.2 (Or.inr hB)
    let r_lo : ℝ := max (max r_col (3 / 4)) (max (1 - η_col / 2) (max (1 - η / 8) (1 - δ_att / 2)))
    have hrlo_col : r_col ≤ r_lo := (le_max_left _ _).trans (le_max_left _ _)
    have hrlo_34 : 3 / 4 ≤ r_lo := (le_max_right _ _).trans (le_max_left _ _)
    have hrlo_lt : r_lo < 1 := max_lt (max_lt hrcol_lt (by norm_num))
      (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
    have hrlo_ecol : 1 - η_col ≤ r_lo := le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    have hrlo_eta8 : 1 - η / 8 ≤ r_lo := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hrlo_datt : 1 - δ_att / 2 ≤ r_lo := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    obtain ⟨C_out, hCout_rng, hCout_open, hCout_sub⟩ :=
      uniEng_glue_detourCap S₆ hα₀0 hα₀200 hρ₀0 hρ₀sin hα₀abs hα₀16 hρ₀32 C_sh hrcol_lt hCsh_col
        hrlo_col hrlo_34 hrlo_lt hCsh_open_b
    have hCsh_split : ∀ y ∈ Set.range C_sh.disc.framing,
        y ∈ Φ '' K_body ∨
        ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
      intro y hy
      rcases hCsh_rng hy with (hyS | hyCA) | hyV
      · rcases hS₆_split y (S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32 hyS) with hyIn | hyCol
        · left; rcases hyIn with ⟨z, hz, rfl⟩
          exact ⟨z, subset_closure (hKsU_sub ((image_mono (Set.prod_mono Subset.rfl
            (closedBall_subset_closedBall (by linarith)))) hz)), rfl⟩
        · exact Or.inr hyCol
      · left; rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
        rcases hCA_tube j hj with ⟨z, hz, rfl⟩
        exact ⟨z, subset_closure ((hCapM_sub (e (j.cast hG))) ((image_mono (Set.prod_mono Subset.rfl
          (closedBall_subset_closedBall (by dsimp [ρ_tor]; linarith [(hρ_p (e (j.cast hG))).2.2])))) hz)).1.1, rfl⟩
      · left; rcases hyV.1 with ⟨z, hz, rfl⟩; exact ⟨z, subset_closure hz, rfl⟩
    have hCsh_open_split : ∀ y ∈ C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2},
        y ∈ Φ '' K_body ∨
        ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
          y = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
      intro y hy
      rcases hCsh_split y (by rcases hy with ⟨p, _, rfl⟩; exact mem_range_self p) with hyK | ⟨p, hge, hEq⟩
      · exact Or.inl hyK
      · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
        · exact Or.inr ⟨p, hge, hlt, hEq⟩
        · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
          exact False.elim (Set.disjoint_left.mp hCsh_open_b hy
            ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (hb_eq ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩).trans hEq.symm⟩)
    refine ⟨C_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩; exact hS₆_W (S₆.toThickened.bdry_subset (mem_range_self q))
    · rw [Set.disjoint_left]; rintro y hyC hK
      have hy_fr : y ∈ Set.range C_out.disc.framing := by
        rcases hyC with ⟨q, rfl⟩ | hyR
        · rw [← C_out.disc.agrees_boundary q]; exact mem_range_self q.1
        · exact hyR
      rcases hy_fr with ⟨p, rfl⟩
      rcases hCout_rng p with hCsh | ⟨q, hqlo, _, hqEq⟩
      · exact Set.disjoint_left.mp hCsh_disj_bad hCsh (Or.inr hK)
      · rw [hqEq, hS₆_col q (hrlo_ecol.trans hqlo)] at hK
        exact (hδatt_sub hη0 hη1 hρ0 (by linarith) hsgn hTW_norm hTW_snd q (by linarith [hrlo_datt, hqlo])).2 hK
    · rintro _ ⟨q, rfl⟩
      exact Or.inr ⟨q.1, by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith, hb_eq q⟩
    · rintro _ ⟨p, rfl⟩
      rcases hCout_rng p with hCsh | ⟨q, hqlo, _, hqEq⟩
      · exact hCsh_split _ hCsh
      · exact Or.inr ⟨q, hrlo_eta8.trans hqlo, hqEq.trans (hS₆_col q (hrlo_ecol.trans hqlo))⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases hCout_open p (mem_ball_zero_iff.mp hp) with hCsh | ⟨q, hqlo, hqlt, hqEq⟩
      · exact hCsh_open_split _ hCsh
      · exact Or.inr ⟨q, hrlo_eta8.trans hqlo, hqlt, hqEq.trans (hS₆_col q (hrlo_ecol.trans hqlo))⟩
    · intro α ρ_s hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [hT_supp_eq, Set.disjoint_left]; rintro y hyG hyr₆
      have hy_fr : y ∈ Set.range (C_out.subCap hα16 hρs0 hρ32).disc.framing := by
        rcases hyG with ⟨q, rfl⟩ | hyR
        · rw [← (C_out.subCap hα16 hρs0 hρ32).disc.agrees_boundary q]; exact mem_range_self q.1
        · exact hyR
      rcases hCout_sub hα0 hα16 hρs0 hρs y hy_fr with hCsh | ⟨q, hqlo, hq2_ne, hqEq⟩
      · exact Set.disjoint_left.mp hCsh_disj_bad hCsh (Or.inl hyr₆)
      · rw [hqEq, hS₆_col q (hrlo_ecol.trans hqlo)] at hyr₆
        rcases hyr₆ with ⟨z_b, hz_b, hEq_b⟩
        set pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 q))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 q))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        have hgt_outer : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ := by
          rw [hTW_norm]; simpa [handleToEuc4] using (by linarith [hrlo_eta8, hqlo] : 1 - η / 2 < ‖(q.1 : Euc2)‖)
        have hpc1_norm : 1 - η < ‖pc.1‖ := by
          dsimp only [pc]; rw [p1bStep3_polarCollarMap_eq_outer hgt_outer]
          have hch := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖
          have hcos := Real.cos_le_one ((euc4ToEuc2Prod (TW (handleToEuc4 q))).2 1 / 8)
          have h1 : p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ *
              Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 q))).2 1 / 8) ≤ 1 := by nlinarith [hch.1, hch.2, hcos]
          have hpos_r : 0 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ -
              ρ_base * p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ *
                Real.cos ((euc4ToEuc2Prod (TW (handleToEuc4 q))).2 1 / 8) := by nlinarith
          dsimp only [p1bStep3_radNorm2D]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le (by linarith)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
          nlinarith
        have hpc1_pd : pc.1 ∈ r₆.surface.sites.puncturedDisk := by
          refine ⟨mem_closedUnitDisk_iff.mpr (by
            have hb1 : ‖pc.1‖ ≤ ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ := hbd.1
            have hu1 : ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ = ‖(q.1 : Euc2)‖ := by rw [hTW_norm]; rfl
            exact hb1.trans (hu1.le.trans (mem_closedBall_zero_iff.mp q.1.2))), ?_⟩
          intro hmem; rcases mem_iUnion₂.mp hmem with ⟨p, hp, hpin⟩
          rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hpin
          have hinv : p.inverse.parametrize pc.1 = (p.radius⁻¹ : ℝ) • (pc.1 - p.center) := by
            change (-p.radius⁻¹) • p.center + p.radius⁻¹ • pc.1 = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le)] at hpin
          have hdist : ‖pc.1 - p.center‖ < p.radius := by
            have := mul_lt_mul_of_pos_left hpin p.radius_pos
            rwa [← mul_assoc, mul_inv_cancel₀ p.radius_pos.ne', one_mul, mul_one] at this
          have htri : ‖pc.1‖ ≤ ‖pc.1 - p.center‖ + ‖p.center‖ := by
            have := norm_add_le (pc.1 - p.center) p.center; simpa using this
          linarith [hη_sites p hp, p.radius_pos]
        have hpc_src := htube0_sub (a := r₆.surface.sites.thickenedBase pc)
          ⟨hsurf_sub (r₆.surface.sites.plane_mem_surface hpc1_pd),
           mem_ball_zero_iff.mpr (by have hb2 : ‖pc.2‖ ≤ 2 * ρ_base := hbd.2.1; linarith [hb2, hρ_t0])⟩
        have hz_eq : z_b = r₆.surface.attachingBoundary.chart pc := hΦ_inj (hr₆_W hz_b) hpc_src.2 hEq_b
        have hpc2_ne : pc.2 ≠ 0 := fplus_polarCollarMap_snd_ne_zero hρ0 hsgn
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using hq2_ne)
        rcases hz_b with hSurf | ⟨_, hCaps⟩
        · rcases hSurf with ⟨s, hs, hEqs⟩
          have hs2 := htube0_sub (a := (s, 0)) ⟨hsurf_sub hs, mem_ball_self hρtube0_pos⟩
          have hpEq := e_r.injOn hpc_src.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hz_eq.symm.trans hEqs.symm)
          exact hpc2_ne (congrArg Prod.snd hpEq)
        · rcases hCaps with ⟨p, hp, hpim, _⟩
          have hpc_cl : r₆.surface.attachingBoundary.chart pc ∈ O_surf_clean :=
            hSurfCl_sub ⟨(r₆.surface.sites.planeInclusion pc.1, pc.2),
              ⟨r₆.surface.sites.plane_mem_surface hpc1_pd,
               mem_closedBall_zero_iff.mpr (by have hb2 : ‖pc.2‖ ≤ 2 * ρ_base := hbd.2.1; linarith [hb2, hρ_sCl])⟩, rfl⟩
          have hpin : z_b ∈ (r₆.cap p).attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
            rwa [← uniEng_noSites_image_eq (r₆.cap p) (r₆.capsHaveNoSites rfl p hp)]
          rcases hpin with ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, hEqz0⟩
          have hw0 : w₀ = 0 := hw₀; subst hw0
          by_cases hlt : ‖z₀‖ ≤ 1 - η_cap / 16
          · exact hpc_cl.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨(z₀, 0), ⟨mem_closedBall_zero_iff.mpr hlt, rfl⟩, hEqz0.trans hz_eq⟩⟩)
          · push Not at hlt
            have hEq_g := hδz_eq ⟨p, hp⟩ z₀ (by linarith [hηcap_dz ⟨p, hp⟩]) (mem_closedUnitDisk_iff.mp hz₀)
            rw [hEq_g] at hEqz0
            change r₆.surface.chart (r₆.surface.sites.outletChart p .first 1 (z₀, 0)) = z_b at hEqz0
            rw [fplus_outletChart_zero_eq] at hEqz0
            have h1mz : ‖toComplex (TorusFactor.first.signedDistance (1 - ‖z₀‖)) 0‖ < ρ_tube0 := by
              rw [fplus_signedDistance_norm (mem_closedUnitDisk_iff.mp hz₀)]; linarith [hηcap_t0]
            have hs2 := htube0_sub (a := (r₆.surface.sites.torusInclusion p (TorusFactor.first.coordinateCircle (radialDirection z₀)),
                toComplex (TorusFactor.first.signedDistance (1 - ‖z₀‖)) 0))
              ⟨hsurf_sub (r₆.surface.sites.torus_mem_surface hp _ (axes_subset_puncturedTorus (coordinateCircle_axes .first _))),
               mem_ball_zero_iff.mpr h1mz⟩
            have hpEq := e_r.injOn hpc_src.1 hs2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hz_eq.symm.trans hEqz0.symm)
            exact fplus_planeInclusion_ne_coordinateCircle hp hpc1_pd .first (radialDirection z₀) (congrArg Prod.fst hpEq)
  · -- Empty Stage-6 sites: `r₆.surface.sites.sites = ∅`, so `B₆ = ∅` and `r₆.support = r₆.surface.image`!
    have hempty : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hOutlet_empty : ∀ o : r₆.Outlet, False := fun o =>
      Set.eq_empty_iff_forall_notMem.mp hempty o.1.1.1 o.1.1.2
    have hSupp_eq : r₆.support = r₆.surface.image := by
      ext y; constructor
      · rintro (h | ⟨_, h⟩); exact h
        rcases h with ⟨p, hp, _⟩; exact (Set.eq_empty_iff_forall_notMem.mp hempty p hp).elim
      · exact Or.inl
    have hK_disj_r₆ : Disjoint (Φ '' r₆.surface.image) K_caps :=
      hK_rest.mono_left (image_mono (show r₆.surface.image ⊆ r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support from
        fun y hy => ⟨Or.inl hy, fun hB => by rcases mem_iUnion.mp hB with ⟨o, _⟩; exact hOutlet_empty o⟩))
    let W_noK : Set complexTwoSpace := W ∩ Φ ⁻¹' K_capsᶜ
    have hWnoK_o : IsOpen W_noK := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl
    have hr₆_WnoK : r₆.surface.image ⊆ W_noK := fun y hy =>
      ⟨hr₆_surf_W hy, fun hK => Set.disjoint_left.mp hK_disj_r₆ ⟨y, hy, rfl⟩ hK⟩
    refine ⟨1 / 2, by norm_num, le_rfl, fun {η} hη0 hη1 => ?_⟩
    obtain ⟨ρ_cap, _, hρcap_pos, _, _, hCapLift⟩ :=
      uniEng_noSites_cap_lift (K := K) r₆.surface hempty hWnoK_o
        (hΦ_cd.mono inter_subset_left) (fun y hy => hΦ_bij y hy.1) (hΦ_inj.mono inter_subset_left)
        hr₆_WnoK (hW_K.mono_left (image_mono inter_subset_left)) hη0 hη1
    obtain ⟨e_f, U_sf, _, _, ρ_f, _, _, he_f, _, hsf_sub, hρf0, htf, _, _, _, _, _, _, _, _⟩ :=
      p1bStep3_oai_stage_openTube r₆.surface hWo hr₆_surf_W
    have hns := surface_of_no_sites hempty
    let K_s0 : Set r₆.surface.sites.ambientSurface :=
      r₆.surface.sites.planeInclusion '' closedBall (0 : ℂ) (1 - η / 8)
    have hKs0_sub : K_s0 ⊆ r₆.surface.sites.surface := by
      rintro _ ⟨z, hz, rfl⟩
      exact r₆.surface.sites.plane_mem_surface (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)))
    have hKs0_cpt : IsCompact K_s0 :=
      (isCompact_closedBall (0 : ℂ) (1 - η / 8)).image_of_continuousOn
        (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono fun z hz =>
          r₆.surface.sites.puncturedDisk_subset_chart (hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))))
    have hKs0_U : r₆.surface.chart '' (K_s0 ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_box := by
      rintro _ ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hz_pd : z ∈ r₆.surface.sites.puncturedDisk := hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le
      refine hUbox_int (Or.inl ⟨⟨r₆.surface.sites.planeInclusion z, r₆.surface.sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩)
      rintro ⟨⟨u, v⟩, huv, hEq⟩
      obtain ⟨hu1, hv0⟩ := attachingCircle_iff.mp huv; subst hv0
      have hu_pd : u ∈ r₆.surface.sites.puncturedDisk := hns.2.1.symm ▸ mem_closedUnitDisk_iff.mpr hu1.le
      have hpl := r₆.surface.embeddingOn_parametrization.injOn
        (r₆.surface.sites.plane_mem_surface hu_pd) (r₆.surface.sites.plane_mem_surface hz_pd) hEq
      have hzu := r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedDisk_subset_chart hu_pd) (r₆.surface.sites.puncturedDisk_subset_chart hz_pd) hpl
      rw [← hzu] at hz_lt1; linarith
    obtain ⟨ρ_KsU, hρKsU0, hKsU_sub⟩ :=
      uniEng_open_contains_surfaceTube r₆.surface hWo hr₆_surf_W hKs0_cpt hKs0_sub hUbox_o hKs0_U
    let ρ_body : ℝ := min ρ_KsU (ρ_f / 4)
    have hρbody0 : 0 < ρ_body := lt_min hρKsU0 (by positivity)
    let K_body : Set complexTwoSpace := r₆.surface.chart '' (K_s0 ×ˢ closedBall (0 : ℂ) (2 * ρ_body))
    have hKbody_cpt : IsCompact K_body := by
      have hsub_src : K_s0 ×ˢ closedBall (0 : ℂ) (2 * ρ_body) ⊆ e_f.source := by
        rintro ⟨s, w⟩ ⟨hs, hw⟩
        exact (htf ⟨hsf_sub (hKs0_sub hs), mem_ball_zero_iff.mpr (by
          have h1 : ρ_body ≤ ρ_f / 4 := min_le_right _ _
          linarith [mem_closedBall_zero_iff.mp hw])⟩).1
      exact (hKs0_cpt.prod (isCompact_closedBall (0 : ℂ) (2 * ρ_body))).image_of_continuousOn
        ((he_f ▸ e_f.continuousOn).mono hsub_src)
    have hKbody_U : K_body ⊆ U_box :=
      (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [min_le_left ρ_KsU (ρ_f / 4)])))).trans hKsU_sub
    let ρ_max : ℝ := min ρ_cap (min ρ_body ((1 - η / 2) / 2))
    have hρmax0 : 0 < ρ_max := lt_min hρcap_pos (lt_min hρbody0 (by linarith))
    refine ⟨ρ_max, K_body, hρmax0, hKbody_cpt, hKbody_U, ?_⟩
    intro ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq
    have hρ_cap : ρ_base < ρ_cap := hρ_lt.trans_le (min_le_left _ _)
    have hρ_body : ρ_base < ρ_body := hρ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_rad : ρ_base < (1 - η / 2) / 2 := hρ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨C, _, hC_WnoK, _, hC_fr, hC_avoid⟩ :=
      hCapLift ρ_base hρ0 hρ_cap hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    have hC_pt_split : ∀ p : StandardHandle,
        C.disc.framing p ∈ Φ '' K_body ∨
        (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          C.disc.framing p = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) := by
      intro p
      by_cases hge : 1 - η / 8 ≤ ‖(p.1 : Euc2)‖
      · exact Or.inr ⟨hge, hC_fr p⟩
      · left; push Not at hge
        rw [hC_fr p]
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hbd
        have h1 : ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))).1‖ ≤ 1 - η / 8 := by
          have hb1 : ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))).1‖ ≤
              ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ := hbd.1
          have hu1 : ‖(euc4ToEuc2Prod (TW (handleToEuc4 p))).1‖ = ‖(p.1 : Euc2)‖ := by rw [hTW_norm]; rfl
          linarith
        have h2 : ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))).2‖ ≤ 2 * ρ_body := by
          have hb2 : ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))).2‖ ≤ 2 * ρ_base := hbd.2.1
          linarith [hb2, hρ_body]
        exact ⟨_, ⟨(r₆.surface.sites.planeInclusion _, _),
          ⟨⟨_, mem_closedBall_zero_iff.mpr h1, rfl⟩, mem_closedBall_zero_iff.mpr h2⟩, rfl⟩, rfl⟩
    refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      have h1 : b.map q ∈ Φ '' W_noK := hC_WnoK ⟨q.1, C.disc.agrees_boundary q⟩
      rcases h1 with ⟨z, hz, hzEq⟩; exact ⟨z, hz.1, hzEq⟩
    · rw [Set.disjoint_left]; rintro y hyC hK
      have hy_fr : y ∈ Set.range C.disc.framing := by
        rcases hyC with ⟨q, rfl⟩ | hyR
        · rw [← C.disc.agrees_boundary q]; exact mem_range_self q.1
        · exact hyR
      rcases hC_WnoK hy_fr with ⟨z, hz, rfl⟩; exact hz.2 hK
    · rintro _ ⟨q, rfl⟩
      exact Or.inr ⟨q.1, by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith, hb_eq q⟩
    · rintro _ ⟨p, rfl⟩
      rcases hC_pt_split p with hK | ⟨hge, hEq⟩
      · exact Or.inl hK
      · exact Or.inr ⟨p, hge, hEq⟩
    · rintro _ ⟨p, hp, rfl⟩
      rcases hC_pt_split p with hK | ⟨hge, hEq⟩
      · exact Or.inl hK
      · exact Or.inr ⟨p, hge, mem_ball_zero_iff.mp hp, hEq⟩
    · intro α ρ_s hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      let hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      rw [hT_supp_eq, hSupp_eq, Set.disjoint_left]; rintro y hyG hyr
      have hy_fr : y ∈ Set.range (C.subCap hα16 hρs0 hρ32).disc.framing := by
        rcases hyG with ⟨q, rfl⟩ | hyR
        · rw [← (C.subCap hα16 hρs0 hρ32).disc.agrees_boundary q]; exact mem_range_self q.1
        · exact hyR
      exact Set.disjoint_left.mp (hC_avoid hα0 hα16 hρs0 hρs) hy_fr hyr

end Stage6FullCoreSpec

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniEng_stage6_fullCoreSpec
