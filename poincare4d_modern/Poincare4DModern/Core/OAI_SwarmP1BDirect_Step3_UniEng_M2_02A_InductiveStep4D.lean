import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_M2_01_Stage6CoreAvoid4D

/-!
# Pillar 1B Direct V2 Step 3A — Mode-II Core-Avoiding Tower Lift Part 2A: Split & Inductive Step
(`OAI_SwarmP1BDirect_Step3_UniEng_M2_02A_InductiveStep4D`)

Provides the first two generic building blocks for Mode-II core-avoiding OAI tower lifts:
1. **`uniEng_m2_towerSupport_split`**: splits ANY admissible `Tower` (`.terminal`, `.uncapped`, or
   `.partiallyCapped`) into a compact interior core `K_in ⊆ T.interiorSupport` plus the `(z, 0)`
   collar near `T.attachingBoundary`.
2. **`uniEng_m2_lift_oaiTower_step`**: inductive step `d → d + 1` for `UniEngModeIIFullCoreSpec`,
   handling compact external cap sets `V_ext_c o` disjoint from `Φ '' r.support` and sibling supports
   `Φ '' (h o').support`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Full-Support Tower Splitting (`uniEng_m2_towerSupport_split`) -/

section M2FullSupportSplit

/-- Splits **ALL** of `T.support` (for `.terminal`, `.uncapped`, AND `.partiallyCapped` towers!)
into a compact interior core `K_in ⊆ T.interiorSupport` plus a `(z, 0)` collar near
`T.attachingBoundary`. -/
lemma uniEng_m2_towerSupport_split {T : Tower} (hadm : T.Admissible) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ K_in : Set complexTwoSpace,
      IsCompact K_in ∧ K_in ⊆ T.interiorSupport ∧
      ∀ x ∈ T.support,
        x ∈ K_in ∨ ∃ z : ℂ, 1 - δ < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ x = T.attachingBoundary.chart (z, 0) := by
  classical
  cases T with
  | terminal g =>
      refine ⟨∅, isCompact_empty, empty_subset _, fun x hx => Or.inr ?_⟩
      rcases hx with ⟨⟨z, w⟩, hzw, rfl⟩
      obtain ⟨hz, hw⟩ := attachingCircle_iff.mp hzw
      subst hw
      exact ⟨z, by linarith, hz.le, rfl⟩
  | @attach m r h =>
      obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
      let η : ℝ := min η₀ δ
      have hη0 : 0 < η := lt_min hη₀_pos hδ0
      have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) hη₀_half
      have hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
        fun p hp => by linarith [hη₀_sites p hp, min_le_left η₀ δ]
      obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
        p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
      let K_s0 : Set complexTwoSpace := r.surface.chart ''
        ((r.surface.sites.planeInclusion ''
            (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
          ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ))
      have hKs0_cpt : IsCompact K_s0 :=
        (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
          (r.surface.diffeoOn.cont.mono fun _ hx => ⟨hKs_sub hx.1, hx.2⟩)
      have hKs0_int : K_s0 ⊆ (Tower.attach r h).interiorSupport := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
          Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
      have : Finite r.Outlet := inferInstance
      let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
      let K_caps : Set complexTwoSpace :=
        match m with
        | .uncapped => ∅
        | .partiallyCapped => ⋃ p : r.surface.sites.sites, (r.cap p.1).image
      have hKcaps_cpt : IsCompact K_caps := by
        cases m
        · exact isCompact_empty
        · exact isCompact_iUnion fun p : r.surface.sites.sites => (r.cap p.1).isCompact_image
      have hKcaps_int : K_caps ⊆ (Tower.attach r h).interiorSupport := by
        cases m
        · exact empty_subset _
        · refine iUnion_subset fun p y hy => Tower.stageInterior_subset h ?_
          rw [r.interiorSupport_eq]
          have hnot_att : y ∉ r.surface.attachingBoundary.support := by
            intro ha
            by_cases hcb : y ∈ (r.cap p.1).attachingBoundary.support
            · rw [(r.boundaryMatches rfl p).framedCircle_image_eq] at hcb
              exact (r.surface.outgoingBoundary_subset_interior (p, .first) hcb).2 ha
            · exact Set.disjoint_left.mp (r.disjointFromSurface rfl p.1 p.2)
                (r.surface.attachingBoundary_subset_image ha) ⟨hy, hcb⟩
          refine ⟨?_, hnot_att⟩
          by_cases hcb : y ∈ (r.cap p.1).attachingBoundary.support
          · rw [(r.boundaryMatches rfl p).framedCircle_image_eq] at hcb
            exact Or.inl (r.surface.outgoingBoundary_subset_interior (p, .first) hcb).1
          · exact Or.inr ⟨rfl, p.1, p.2, hy, hcb⟩
      let K_ch : Set complexTwoSpace := ⋃ o : r.Outlet, (h o).support
      have hKch_cpt : IsCompact K_ch := isCompact_iUnion fun o => (h o).compact_support
      have hKch_int : K_ch ⊆ (Tower.attach r h).interiorSupport :=
        iUnion_subset fun o x hx => by
          refine ⟨Tower.child_subset h o hx, fun hb => ?_⟩
          have hr : x ∈ r.support := subset_union_left (r.surface.attachingBoundary_subset_image hb)
          have hc : x ∈ (h o).attachingBoundary.support := (hadm.contact o) ▸ ⟨hr, hx⟩
          rw [(hadm.entry o).framedCircle_image_eq] at hc
          exact (r.surface.outgoingBoundary_subset_interior o.1 hc).2 hb
      refine ⟨K_s0 ∪ K_caps ∪ K_ch, (hKs0_cpt.union hKcaps_cpt).union hKch_cpt,
        union_subset (union_subset hKs0_int hKcaps_int) hKch_int, fun x hx => ?_⟩
      rcases hx with hr | hch
      · rcases hr with hSurf | ⟨hm, hCap⟩
        · rcases hSurf with ⟨s, hs, rfl⟩
          rw [r.surface.sites.mem_surface_iff] at hs
          rcases hs with ⟨z, hz_pd, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
          · by_cases hle : ‖z‖ ≤ 1 - η / 8
            · exact Or.inl (Or.inl (Or.inl ⟨(r.surface.sites.planeInclusion z, 0),
                ⟨Or.inl ⟨z, ⟨hz_pd, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩, rfl⟩))
            · refine Or.inr ⟨z, by linarith [not_le.mp hle, min_le_right η₀ δ],
                mem_closedBall_zero_iff.mp hz_pd.1, ?_⟩
              change r.surface.chart (r.surface.sites.planeInclusion z, 0) =
                r.surface.attachingBoundary.chart (z, 0)
              rw [r.surface.attachingBoundary_eq]; rfl
          · exact Or.inl (Or.inl (Or.inl ⟨(r.surface.sites.torusInclusion p t, 0),
              ⟨Or.inr (mem_iUnion₂.mpr ⟨p, hp, t, ht, rfl⟩), rfl⟩, rfl⟩))
        · cases m with
          | uncapped => cases hm
          | partiallyCapped =>
              rcases hCap with ⟨p, hp, hpim, _⟩
              exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩, hpim⟩)))
      · exact Or.inl (Or.inr hch)

end M2FullSupportSplit

/-! ## Section 2 — Inductive Mode-II Core-Avoiding Step `d → d + 1` (`uniEng_m2_lift_oaiTower_step`) -/

section M2InductiveStep

set_option maxHeartbeats 2800000 in
/-- **Inductive Mode-II Core-Avoiding Tower Step `d → d + 1`**:
Lifts an uncapped OAI stage `r` with children `h o` satisfying `UniEngModeIIFullCoreSpec d` over
per-outlet closed external cap envelopes `V_ext_c o` (avoiding `Φ '' r.support` and every sibling's
`Φ '' (h o').support`), producing `UniEngModeIIFullCoreSpec (d + 1)` over `⋃ o, V_ext_c o`! -/
theorem uniEng_m2_lift_oaiTower_step
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K K_caps Z_ext_avoid : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (h : r.Outlet → Tower)
    (hne : r.surface.sites.sites.Nonempty)
    (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r h).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box)
    (hK_cl : IsClosed K_caps)
    (hK_disj_r : Disjoint (Φ '' r.support) K_caps)
    (hZext_T : Φ '' (Tower.attach r h).support ⊆ Z_ext_avoid)
    (V_ext_c : r.Outlet → Set M)
    (hVext_cl : ∀ o : r.Outlet, IsClosed (V_ext_c o))
    (hVext_disj_r : ∀ o : r.Outlet, Disjoint (V_ext_c o) (Φ '' r.support))
    (hVext_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (V_ext_c o₁) (Φ '' (h o₂).support))
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      UniEngModeIIFullCoreSpec (K := K) d (h o) W U_c Φ K_caps (V_ext_c o) Z_ext_avoid) :
    UniEngModeIIFullCoreSpec (K := K) (d + 1) (Tower.attach r h) W U_box Φ K_caps
      (⋃ o : r.Outlet, V_ext_c o) Z_ext_avoid := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  let W_noK : Set complexTwoSpace := W ∩ Φ ⁻¹' K_capsᶜ
  have hWnoK_o : IsOpen W_noK := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl
  have hr_WnoK : r.surface.image ⊆ W_noK := fun y hy =>
    ⟨hr_W hy, fun hK => Set.disjoint_left.mp hK_disj_r ⟨y, hr_supp_eq.symm ▸ hy, rfl⟩ hK⟩
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  -- Shrink each `U_c0 o` to avoid ALL sibling external cap envelopes `V_ext_c o'` (`o' ≠ o`)!
  let V_other (o : r.Outlet) : Set M := ⋃ o' : {x : r.Outlet // x ≠ o}, V_ext_c o'.1
  have hVother_cl (o : r.Outlet) : IsClosed (V_other o) :=
    isClosed_iUnion_of_finite fun x => hVext_cl x.1
  let U_c (o : r.Outlet) : Set complexTwoSpace := U_c0 o ∩ (W ∩ Φ ⁻¹' (V_other o)ᶜ)
  have hUc_o (o : r.Outlet) : IsOpen (U_c o) :=
    (hUc0_o o).inter (hΦ_cd.continuousOn.isOpen_inter_preimage hWo (hVother_cl o).isOpen_compl)
  have hUc_sub0 (o : r.Outlet) : U_c o ⊆ U_c0 o := inter_subset_left
  have hUc_sub (o : r.Outlet) : U_c o ⊆ U_box := (hUc_sub0 o).trans (hUc0_sub o)
  have hUc_int (o : r.Outlet) : (h o).interiorSupport ⊆ U_c o := fun x hx =>
    ⟨hUc0_int o hx, hT_W (Tower.child_subset h o hx.1), fun hv => by
      rcases mem_iUnion.mp hv with ⟨⟨o', hne'⟩, hvo'⟩
      exact Set.disjoint_left.mp (hVext_disj_sib o' o hne') hvo' ⟨x, hx.1, rfl⟩⟩
  have hUc_disj (o : r.Outlet) : Disjoint (U_c o) r.support := (hUc0_disj o).mono_left (hUc_sub0 o)
  have hUc_pw : Pairwise fun o₁ o₂ : r.Outlet => Disjoint (U_c o₁) (U_c o₂) :=
    fun _ _ hne' => (hUc0_pw hne').mono (hUc_sub0 _) (hUc_sub0 _)
  have hUc_disj_Vext : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (V_ext_c o₁) (Φ '' U_c o₂) := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]
    rintro _ h1 ⟨x, hx, rfl⟩
    exact hx.2.2 (mem_iUnion.mpr ⟨⟨o₁, hne'⟩, h1⟩)
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    uniEng_m2_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube0 / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  -- Closed union of ALL `V_ext_c o` (disjoint from `Φ '' r.surface.image`)!
  let V_ext_all : Set M := ⋃ o : r.Outlet, V_ext_c o
  have hVextAll_cl : IsClosed V_ext_all := isClosed_iUnion_of_finite hVext_cl
  have hVextAll_disj_r : Disjoint V_ext_all (Φ '' r.surface.image) :=
    disjoint_iUnion_left.mpr fun o => hr_supp_eq ▸ hVext_disj_r o
  refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
  have hη1 : η < 1 / 2 := lt_trans hη_lt hη₀_half
  have hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp]
  obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface r.surface hne hWnoK_o
      (hΦ_cd.mono inter_subset_left) (fun y hy => hΦ_bij y hy.1) (hΦ_inj.mono inter_subset_left)
      hr_WnoK (hW_K.mono_left (image_mono inter_subset_left)) hη0 hη1 hη_sites
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ hx => ⟨hKs_sub hx.1, hx.2⟩)
  let U_box_noV : Set complexTwoSpace := U_box ∩ (W ∩ Φ ⁻¹' V_ext_allᶜ)
  have hUbox_noV_o : IsOpen U_box_noV :=
    hUbox_o.inter (hΦ_cd.continuousOn.isOpen_inter_preimage hWo hVextAll_cl.isOpen_compl)
  have hKs0_sub_UnoV : K_s0 ⊆ U_box_noV := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)),
      hr_W ⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_right.mp hVextAll_disj_r ⟨_, ⟨s, hKs_sub hs, rfl⟩, rfl⟩⟩
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub_noV⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_noV_o hKs0_sub_UnoV
  have hOsurf_cl_sub : closure O_surf ⊆ U_box := hOsurf_cl_sub_noV.trans inter_subset_left
  have hOsurf_disj_Vext : Disjoint V_ext_all (Φ '' closure O_surf) := by
    rw [Set.disjoint_left]; rintro _ hV ⟨z, hz, rfl⟩; exact (hOsurf_cl_sub_noV hz).2.2 hV
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  -- Also separate the ENTIRE `r.surface.image` tube from closed `V_ext_all`!
  have hW_noV_open : IsOpen (W ∩ Φ ⁻¹' V_ext_allᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo hVextAll_cl.isOpen_compl
  have hr_W_noV : r.surface.chart '' (r.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' V_ext_allᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr_W ⟨s, hs, rfl⟩, Set.disjoint_right.mp hVextAll_disj_r ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_sep_V, hρsV_pos, hSep_V⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hW_noV_open hr_W_noV
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (ρ_tube0 / 2) (insert (4 * ρ_Os)
      (insert (4 * ρ_side)
        ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
         (Finset.univ.image fun o : r.Outlet => δ_germ o / 2))))))
  let η_c : ℝ := S_η.min' (Finset.insert_nonempty _ _)
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · norm_num
    · positivity
    · positivity
    · positivity
    · positivity
    · linarith [hηc_pos o]
    · linarith [hδg_pos o]
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩))))))
    linarith [hδg_pos o]
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub hKextc_cpt hKextc_V hKextc_Z hGc using
    fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert ρ_sep_V (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt
      (insert (ρ_tube / 2) (insert (ρ_tube0 / 2) (insert ρ_Os (insert ρ_side (insert (4 * (1 - η_c / 8))
        ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
         (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
         (Finset.univ.image ρ_sep_b) ∪
         (Finset.univ.image ρ_sep_ho)))))))))))
  let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        ((⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsurf_pos
    · exact hρsV_pos
    · positivity
    · positivity
    · exact hδpt_pos
    · positivity
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, K_ext, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    isCompact_iUnion hKextc_cpt,
    iUnion_mono hKextc_V,
    disjoint_iUnion_left.mpr hKextc_Z,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_sV : ρ_base < ρ_sep_V := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_eta : ρ_base < η / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩))))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩))))))))))))
  obtain ⟨e, S, hG, hS_WnoK, hS_tube, hS_twoZone, _, hS_torNorm, hS_basis, hS_torus, _, hS_base⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hS_W : S.toThickened.thickening ⊆ Φ '' W := hS_WnoK.trans (image_mono inter_subset_left)
  have hS_disj_Kcaps : Disjoint S.toThickened.thickening K_caps := by
    rw [Set.disjoint_left]; intro y hyS hK
    rcases hS_WnoK hyS with ⟨z, hz, rfl⟩; exact hz.2 hK
  have hS_disj_Vext : Disjoint S.toThickened.thickening V_ext_all := by
    rw [Set.disjoint_left]; intro y hyS hV
    rcases hS_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact (hSep_V ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2 hV
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    dsimp only [lam_tor, ρ_tor]
    have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
    linarith
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  let TW_n : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
  obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
  let outOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → r.Outlet :=
    Sum.elim (fun j => ⟨(e (j.cast hG), .first), Or.inl rfl⟩)
      (fun j => ⟨(e (j.cast hG), .second), Or.inl rfl⟩)
  let sgnOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → ℝ :=
    Sum.elim (fun _ => sgn) (fun _ => -sgn)
  let bdyOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → FramedDiskBoundary M K :=
    Sum.elim S.toThickened.basisA S.toThickened.basisB
  have houtOf_inj : Function.Injective outOf := by
    rintro (j₁ | j₁) (j₂ | j₂) hEq
    · exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact TorusFactor.noConfusion (congrArg (fun o : r.Outlet => o.1.2) hEq)
    · exact congrArg Sum.inr (Fin.ext (by simpa using congrArg Fin.val (e.injective (congrArg (fun o : r.Outlet => o.1.1) hEq))))
  have hsgnOf : ∀ x, |sgnOf x| = 1 := by rintro (j | j) <;> simp [sgnOf, hsgn]
  have hOutChart_eq : ∀ o : r.Outlet,
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
  have hb_match : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : attachingRegion),
      (bdyOf x).map p = Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p.1)))) := by
    rintro (j | j) p
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).1
      rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inl j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inl j))])
        hsgn hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inl]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
    · have h1 := (hS_basis (j.cast hG) η_c hηc0 p).2
      rw [show (j.cast hG).cast hG.symm = j from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inr j)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt (outOf (Sum.inr j))])
        (by rwa [abs_neg]) hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inr]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
  choose G_x hGx_W hGx_Kcaps hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_Os ∧
      ‖w‖ < ρ_tube ∧ ‖w‖ < ρ_tube0 ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro x p hge o w_pol t w
    set u_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    set v_t := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (0 : Fin 2)).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans hp2_le]
    have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (hsgnOf x)
      hρtor_rad hu_lo hu_le hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hgerm_eq : (h o).attachingBoundary.chart w_pol =
        r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hδg_eq o hηc0 (hηc_germ o) hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_g_lt o])
        (hsgnOf x) hTWn_norm hTWn_snd p hge, hOutChart_eq o]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one]; rfl
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith, by linarith,
      by dsimp [w]; rw [hw_eq]; exact hout.1, by dsimp [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (hsgnOf x)
        hρtor_rad hu_lo (by rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  have hCol_in_Osurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))) ∈ O_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, hOs, _, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr hOs⟩, rfl⟩
  have hCol_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η_c / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₁)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₁) (TW_n (handleToEuc4 p₁)))) ≠
        Φ ((h (outOf x₂)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    have h1 := hΦ_inj (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    rw [heq₁, heq₂] at h1
    have h1_src : (r.surface.sites.torusInclusion (outOf x₁).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₁).1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩).1
    have h2_src : (r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩).1
    have h2 := e_r.injOn h1_src h2_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3 := r.surface.sites.torusInclusion_eq (outOf x₁).1.1.2 (outOf x₂).1.1.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h2)
    have hf_ne : (outOf x₁).1.2 ≠ (outOf x₂).1.2 := fun hf =>
      hne' (houtOf_inj (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf)))
    cases hf1 : (outOf x₁).1.2 <;> cases hf2 : (outOf x₂).1.2
    · exact hf_ne (hf1.trans hf2.symm)
    · linarith [hpos₁ hf1, hneg₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · linarith [hneg₁ hf1, hpos₂ hf2, congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · exact hf_ne (hf1.trans hf2.symm)
  have hKc_disj_col : ∀ o₁ x₂ (p₂ : StandardHandle), o₁ ≠ outOf x₂ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₂)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) ∉ Φ '' U_c o₁ := by
    intro o₁ x₂ p₂ hne' hge₂ ⟨y, hy, hEq⟩
    have h1 := hΦ_inj (hUbox_W (hUc_sub _ hy))
      (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
    obtain ⟨heq₂, ht₂, hside₂, _, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc0_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (hUc_sub0 _ (h1 ▸ hy))
  have hChild_inter_stage : ∀ x,
      SmoothModelGrope4D.bodyCarrier (G_x x) ∩ S.toThickened.thickening = Set.range (bdyOf x).map := by
    intro x
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_x x))
      (by rcases x with j | j; exact S.toThickened.basisA_subset j; exact S.toThickened.basisB_subset j))
    rintro y ⟨hy_b, hy_S⟩
    rcases hGx_body x _ hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
        rw [heq] at hy_S
        have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
          (by rcases x with j | j <;> exact hy_S) htube
        have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by simpa [TW_n] using hb_match x ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hChild_pw : Pairwise (fun x₁ x₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_x x₁)) (SmoothModelGrope4D.bodyCarrier (G_x x₂))) := by
    intro x₁ x₂ hne'; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hGx_body x₁ _ hy₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc_pw fun h => hne' (houtOf_inj h)) (hKc_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
      · exact hKc_disj_col (outOf x₁) x₂ p₂ (fun h => hne' (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
    · rcases hGx_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc_disj_col (outOf x₂) x₁ p₁ (fun h => hne'.symm (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
      · exact hCol_pw_disj x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
  have hChild_open_disj_S : ∀ x,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) S.toThickened.thickening := by
    intro x; rw [Set.disjoint_left]; intro y hy_o hy_S
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | hKE | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · exact Set.disjoint_left.mp hS_disj_Vext hy_S (mem_iUnion.mpr ⟨outOf x, hKextc_V _ hKE⟩)
    · obtain ⟨heq, ht, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
      rw [heq] at hy_S
      have hle := hS_torNorm (Sum.elim (fun j => j.cast hG) (fun j => j.cast hG) x) _ _ ht
        (by rcases x with j | j <;> exact hy_S) htube
      have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
  have hChild_open_disj_one : ∀ x y_idx,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_x x)) (SmoothModelGrope4D.bodyCarrier (G_x y_idx)) := by
    intro x y_idx
    by_cases hxy : x = y_idx
    · rw [hxy]; exact p1bStep3_grope_openCaps_disj_body (G_x y_idx)
    · rw [Set.disjoint_left]; intro y hy_o hy_b
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | hKE | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
        · exact Set.disjoint_left.mp (hUc_disj_Vext (outOf x) (outOf y_idx) fun h => hxy (houtOf_inj h))
            (hKextc_V _ hKE) ⟨z₂, hKc_sub _ hz₂, rfl⟩
        · exact Set.disjoint_left.mp hOsurf_disj_Vext (mem_iUnion.mpr ⟨outOf x, hKextc_V _ hKE⟩)
            ⟨_, subset_closure (hCol_in_Osurf y_idx p₂ hge₂), rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact hKc_disj_col (outOf y_idx) x p₁ (fun h => Ne.symm hxy (houtOf_inj h)) hge₁ ⟨z₂, hKc_sub _ hz₂, hEq⟩
        · exact hCol_pw_disj x y_idx p₁ p₂ hxy hge₁ hge₂ hEq
  let G : SmoothModelGrope4D b (d + 1) :=
    { stage := S
      childA := fun j => G_x (Sum.inl j)
      childB := fun j => G_x (Sum.inr j)
      childA_inter_stage := fun j => hChild_inter_stage (Sum.inl j)
      childB_inter_stage := fun j => hChild_inter_stage (Sum.inr j)
      child_body_pw := by rintro (j₁ | j₁) (j₂ | j₂) hne <;> exact hChild_pw hne
      child_openCaps_disj_body := by
        rintro (j | j) <;>
        exact Disjoint.union_right (Disjoint.union_right (hChild_open_disj_S _)
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inl k)))
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inr k)) }
  have hS_zone_K : ∀ y ∈ S.toThickened.thickening, y ∈ Φ '' K_body ∨
      ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ (r.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
    intro y hy
    rcases hS_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
    · refine Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs, ?_⟩, rfl⟩)), rfl⟩
      exact closedBall_subset_closedBall (by linarith) hw
    · exact Or.inr hcol
  have hGx_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hCol_avoid_r : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' r.surface.image := by
    intro x p hge ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    obtain ⟨heq, ht, _, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
    have h1 := hΦ_inj (hr_W ⟨s, hs, rfl⟩) (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
    rw [heq] at h1
    have hs_src : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρt0_pos)⟩).1
    have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
    have h2 := e_r.injOn hs_src ht_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have hre := congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2
    cases hf : (outOf x).1.2
    · linarith [hpos hf, Complex.zero_re]
    · linarith [hneg hf, Complex.zero_re]
  have hCol_avoid_sib : ∀ x (o' : r.Outlet) (p : StandardHandle), outOf x ≠ o' →
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' (h o').support := by
    intro x o' p hne' hge ⟨z_b, hzb, hEq⟩
    rcases hKho_split o' z_b hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
    · exact hKc_disj_col o' x p hne'.symm hge ⟨z_b, hUc_int o' (hKho_int o' hzK), hEq⟩
    · have hg0 : (h o').attachingBoundary.chart (zc, 0) =
          r.surface.chart (r.surface.sites.outletChart o'.1.1.1 o'.1.2 1 (zc, 0)) := by
        rw [hδz_eq o' zc (by linarith [min_le_left (δ_z o') (ρ_tube0 / 2)]) hhi, hOutChart_eq o']; rfl
      rw [hg0, fplus_outletChart_zero_eq] at hEq
      obtain ⟨heq, ht, _, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
      have hpt := axes_subset_puncturedTorus (coordinateCircle_axes o'.1.2 (radialDirection zc))
      have hwn : ‖toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0‖ < ρ_tube0 := by
        rw [fplus_signedDistance_norm hhi]; linarith [min_le_right (δ_z o') (ρ_tube0 / 2)]
      have ho_src : (r.surface.sites.torusInclusion o'.1.1.1 (o'.1.2.coordinateCircle (radialDirection zc)),
          toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface o'.1.1.2 _ hpt), mem_ball_zero_iff.mpr hwn⟩
      have h1 := hΦ_inj ho_src.2 (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
      rw [heq] at h1
      have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
        (htube_sub0 ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
      have h2 := e_r.injOn ho_src.1 ht_src (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      have h3 := r.surface.sites.torusInclusion_eq o'.1.1.2 (outOf x).1.1.2
        (puncturedTorus_subset_chart hpt) (puncturedTorus_subset_chart ht) (congrArg Prod.fst h2)
      have hf_ne : o'.1.2 ≠ (outOf x).1.2 := fun hf =>
        hne'.symm (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf))
      have hre := congrArg (fun q : r.surface.sites.ambientSurface × ℂ => q.2.re) h2
      cases hfo : o'.1.2 <;> cases hfx : (outOf x).1.2
      · exact hf_ne (hfo.trans hfx.symm)
      · have hge0 : 0 ≤ (toComplex (TorusFactor.first.signedDistance (1 - ‖zc‖)) 0).re := by
          simp [TorusFactor.signedDistance, toComplex]; linarith
        rw [hfo] at hre; linarith [hneg hfx]
      · have hle0 : (toComplex (TorusFactor.second.signedDistance (1 - ‖zc‖)) 0).re ≤ 0 := by
          simp [TorusFactor.signedDistance, toComplex]; linarith
        rw [hfo] at hre; linarith [hpos hfx]
      · exact hf_ne (hfo.trans hfx.symm)
  have hGx_avoid_other : ∀ x, Disjoint (SmoothModelGrope4D.carrier (G_x x)) (Φ '' r.support) ∧
      ∀ o', outOf x ≠ o' → Disjoint (SmoothModelGrope4D.carrier (G_x x)) (Φ '' (h o').support) := by
    intro x
    have hmem_case : ∀ y ∈ SmoothModelGrope4D.carrier (G_x x),
        y ∈ Φ '' K_c (outOf x) ∨ y ∈ K_ext_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc)
      · rcases hGx_body x y hb with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hKE | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hKextc_Z (outOf x)) hKE (hZext_T (image_mono (Tower.stage h) hr'))
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hKE | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hKextc_Z (outOf x)) hKE (hZext_T (image_mono (Tower.child_subset h o') ho'))
      · exact hCol_avoid_sib x o' p hne' hge ho'
  have hcarrier_union : ∀ {b' : FramedDiskBoundary M K} (H : SmoothModelGrope4D b' (d + 1)),
      H.carrier ⊆ H.stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.carrier (H.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.carrier (H.childB j)) := by
    intro _ H y hy
    rcases hy with ((h1 | h2) | h3) | (h4 | h5)
    · exact Or.inl (Or.inl h1)
    · rcases mem_iUnion.mp h2 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
    · rcases mem_iUnion.mp h3 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
    · rcases mem_iUnion.mp h4 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
    · rcases mem_iUnion.mp h5 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · exact Disjoint.mono_left (hcarrier_union G)
      (Disjoint.union_left (Disjoint.union_left hS_disj_Kcaps
        (disjoint_iUnion_left.mpr fun j => hGx_Kcaps (Sum.inl j)))
        (disjoint_iUnion_left.mpr fun j => hGx_Kcaps (Sum.inr j)))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_caps _ y hj with hK | hKE | hC
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inl j), hKE⟩))
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr hC))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_caps _ y hj with hK | hKE | hC
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inr j), hKE⟩))
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr hC))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_open _ y hj with hK | hKE | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inl j), hKE⟩))
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hp⟩))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_open _ y hj with hK | hKE | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inr j), hKE⟩))
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr ⟨p, hge, hp⟩))
  · intro α ρ hα0 hα hρs0 hρs
    have hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 (d + 1))
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 (hα200.trans (by norm_num)) hρs
    obtain ⟨hαA0, hαA, hρA⟩ := fplus_arcsin_eight_shift hα0 hα hρs
    have hαB0 : 0 < |-Real.arcsin (8 * α)| := by rwa [abs_neg]
    have hαB : |-Real.arcsin (8 * α)| ≤ gropeShiftBound d := by rwa [abs_neg]
    have hρB : ρ ≤ |Real.sin (-Real.arcsin (8 * α))| / 4 := by rwa [Real.sin_neg, abs_neg]
    have hst := fplus_oaiStage_subStage_avoid r.surface hΦ_inj he_eq hsurf_sub htube_sub0
      hη0 hη1 hρ0 hsgn (by linarith) hρ_eta hTW_norm hTW_snd hTW_id hη_sites hlam1 e S hG
      hS_torus hS_base hα0 hα200 hρs0 hρs
    have hS_disj_Kho : ∀ o, Disjoint S.toThickened.thickening (Φ '' K_ho o) := by
      intro o; rw [Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
      rcases hS_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_ho o)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sho_lt o])))
      exact Set.disjoint_left.mp (hSep_ho o) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hUc_int o (hKho_int o hz)))) hz'W hEq.symm) ▸ hsub hz')
    have hsupp_eq : Φ '' (Tower.attach r h).support =
        Φ '' r.support ∪ ⋃ o : r.Outlet, Φ '' (h o).support := by
      rw [Tower.support, image_union, image_iUnion]
    have hstage_disj_all : Disjoint (S.subStage hα200 hρs0 hρ32).toThickened.thickening
        (Φ '' (Tower.attach r h).support) := by
      rw [hsupp_eq]
      refine Disjoint.union_right (hr_supp_eq ▸ hst.1.1) (disjoint_iUnion_right.mpr fun o => ?_)
      rw [Set.disjoint_left]; rintro y hyS ⟨zb, hzb, rfl⟩
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o)
          (S.subStage_thickening_subset hα200 hρs0 hρ32 hyS) ⟨zb, hzK, rfl⟩
      · have hg0 : (h o).attachingBoundary.chart (zc, 0) =
            r.surface.chart (r.surface.sites.outletChart o.1.1.1 o.1.2 1 (zc, 0)) := by
          rw [hδz_eq o zc (by linarith [min_le_left (δ_z o) (ρ_tube0 / 2)]) hhi, hOutChart_eq o]; rfl
        rw [hg0] at hyS
        exact hst.1.2 o.1.1.1 o.1.1.2 o.1.2 zc (by linarith [min_le_right (δ_z o) (ρ_tube0 / 2)]) hhi hyS
    have hchild_disj_all : ∀ (j : Fin S.toThickened.genus),
        Disjoint ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).1.carrier
          (Φ '' (Tower.attach r h).support) ∧
        Disjoint ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).1.carrier
          (Φ '' (Tower.attach r h).support) := by
      intro j; rw [hsupp_eq]
      have hsubA : ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inl j)).carrier :=
        union_subset_union ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).2.1
          ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).2.2.1
      have hsubB : ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inr j)).carrier :=
        union_subset_union ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).2.1
          ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).2.2.1
      refine ⟨Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubA)
          (disjoint_iUnion_right.mpr fun o' => ?_),
        Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubB)
          (disjoint_iUnion_right.mpr fun o' => ?_)⟩
      · by_cases he : outOf (Sum.inl j) = o'
        · rw [← he]; exact hGx_avoid (Sum.inl j) hαA0 hαA hρs0 hρA
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubA
      · by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact hGx_avoid (Sum.inr j) hαB0 hαB hρs0 hρB
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubB
    refine Disjoint.mono_left (hcarrier_union _) (Disjoint.union_left (Disjoint.union_left hstage_disj_all ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2

end M2InductiveStep

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniEng_m2_towerSupport_split
#print axioms Poincare4DModern.Core.uniEng_m2_lift_oaiTower_step
