import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_01B_Stage6ModeIIDetour4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 2A: Inductive Mode-II Core-Avoiding Lift (`d = 0 → 1 → 2 → 3`)
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_02A_InductiveModeIILift4D`)

Upgrades `FPlus_01B` (`fplus_lift_oaiTower_step_coreAvoid`) and `RouteB_03C1`
(`p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid`) to full `T.support` avoidance (including all
Stage-6 `.first` caps!), global closed obstacle avoidance `Z_avoid`, and external compact cap
carriers `E_ext`, then composes `d = 0 → 1 → 2 → 3` on any Stage-2 child `dec.h₂ i₁ i₂`:
1. **`p1bStep3_p181_towerSupport_split`**: splits the FULL `T.support` (both `.uncapped` and
   `.partiallyCapped`) into a compact `K_in ⊆ T.interiorSupport` plus the attaching collar
   `{1 - δ < ‖z‖ ≤ 1}`.
2. **`p1bStep3_p181_lift_oaiTower_step`**: inductive step `d → d + 1` for
   `P1BStep3P181CoreLiftSpec`.
3. **`p1bStep3_p181_lift_oaiTower_step_extCollar`**: `extCollar` top step `d → d + 1` using
   `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` (`RouteB_03A`).
4. **`p1bStep3_p181_lift_h2_modeII_extCollar`**: complete Mode-II `extCollar` height-3 lift of
   `dec.h₂ i₁ i₂` avoiding `T6.Φ '' (dec.h₂ i₁ i₂).support`, closed `Z_avoid`, and every
   `grope2_horizSlice (G_out t)`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Full `T.support` Collar/Interior Split -/

section TowerSupportSplit

/-- Splits the FULL support `T.support` (including Stage-6 `.first` caps!) of any admissible
OAI `Tower` into a compact `K_in ⊆ T.interiorSupport` and the outer collar `{1 - δ < ‖z‖ ≤ 1}`. -/
lemma p1bStep3_p181_towerSupport_split {T : Tower} (hadm : T.Admissible) {δ : ℝ} (hδ0 : 0 < δ) :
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
          (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
      have hKs0_sub : K_s0 ⊆ (Tower.attach r h).interiorSupport := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
          Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
      have : Finite r.Outlet := inferInstance
      have hCh_sub : (⋃ o : r.Outlet, (h o).support) ⊆ (Tower.attach r h).interiorSupport :=
        iUnion_subset fun o x hx => by
          refine ⟨Tower.child_subset h o hx, fun hb => ?_⟩
          have hr : x ∈ r.support := subset_union_left (r.surface.attachingBoundary_subset_image hb)
          have hc : x ∈ (h o).attachingBoundary.support := (hadm.contact o) ▸ ⟨hr, hx⟩
          rw [(hadm.entry o).framedCircle_image_eq] at hc
          exact (r.surface.outgoingBoundary_subset_interior o.1 hc).2 hb
      have hSurf_split : ∀ x ∈ r.surface.image,
          x ∈ K_s0 ∨ ∃ z : ℂ, 1 - δ < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
            x = (Tower.attach r h).attachingBoundary.chart (z, 0) := by
        rintro _ ⟨s, hs, rfl⟩
        rw [r.surface.sites.mem_surface_iff] at hs
        rcases hs with ⟨z, hz_pd, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
        · by_cases hle : ‖z‖ ≤ 1 - η / 8
          · exact Or.inl ⟨(r.surface.sites.planeInclusion z, 0),
              ⟨Or.inl ⟨z, ⟨hz_pd, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩, rfl⟩
          · refine Or.inr ⟨z, by linarith [not_le.mp hle, min_le_right η₀ δ],
              mem_closedBall_zero_iff.mp hz_pd.1, ?_⟩
            change r.surface.chart (r.surface.sites.planeInclusion z, 0) =
              r.surface.attachingBoundary.chart (z, 0)
            rw [r.surface.attachingBoundary_eq]; rfl
        · exact Or.inl ⟨(r.surface.sites.torusInclusion p t, 0),
            ⟨Or.inr (mem_iUnion₂.mpr ⟨p, hp, t, ht, rfl⟩), rfl⟩, rfl⟩
      cases m with
      | uncapped =>
          let K_in : Set complexTwoSpace := K_s0 ∪ ⋃ o : r.Outlet, (h o).support
          refine ⟨K_in, hKs0_cpt.union (isCompact_iUnion fun o => (h o).compact_support),
            union_subset hKs0_sub hCh_sub, fun x hx => ?_⟩
          rcases hx with (hsurf | ⟨hEq, _⟩) | hch
          · rcases hSurf_split x hsurf with hK | hcol
            · exact Or.inl (Or.inl hK)
            · exact Or.inr hcol
          · cases hEq
          · exact Or.inl (Or.inr hch)
      | partiallyCapped =>
          let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
          let K_caps : Set complexTwoSpace := ⋃ p : r.surface.sites.sites, (r.cap p.1).image
          have hKcaps_cpt : IsCompact K_caps :=
            isCompact_iUnion fun p => (r.cap p.1).isCompact_image
          have hKcaps_sub : K_caps ⊆ (Tower.attach r h).interiorSupport :=
            iUnion_subset fun p => (r.caps rfl p.2).trans (Tower.stageInterior_subset h)
          let K_in : Set complexTwoSpace := K_s0 ∪ K_caps ∪ ⋃ o : r.Outlet, (h o).support
          refine ⟨K_in, (hKs0_cpt.union hKcaps_cpt).union (isCompact_iUnion fun o => (h o).compact_support),
            union_subset (union_subset hKs0_sub hKcaps_sub) hCh_sub, fun x hx => ?_⟩
          rcases hx with (hsurf | hcap) | hch
          · rcases hSurf_split x hsurf with hK | hcol
            · exact Or.inl (Or.inl (Or.inl hK))
            · exact Or.inr hcol
          · rcases hcap with ⟨_, p, hp, hxp⟩
            exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩, hxp.1⟩)))
          · exact Or.inl (Or.inr hch)

end TowerSupportSplit

/-! ## Section 2 — Inductive Step `d → d + 1` for `P1BStep3P181CoreLiftSpec` -/

section ModeIILiftStep

set_option maxHeartbeats 2800000 in
/-- **Inductive Mode-II Lift Step (`d → d + 1`) for `P1BStep3P181CoreLiftSpec`**:
Threads closed `Z_avoid` avoiding `Φ '' r.surface.image` and child external-cap rooms `E_child o`
whose closures avoid `Φ '' r.surface.image` and every sibling `Φ '' (h o').support` (`o' ≠ o`),
guaranteeing full `T.support` avoidance (including all Stage-6 `.first` caps!). -/
theorem p1bStep3_p181_lift_oaiTower_step
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ}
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
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hZ_disj_r : Disjoint Z_avoid (Φ '' r.surface.image))
    (E_child : r.Outlet → Set M)
    (hE_disj_r : ∀ o : r.Outlet, Disjoint (closure (E_child o)) (Φ '' r.surface.image))
    (hE_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (closure (E_child o₁)) (Φ '' (h o₂).support))
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      P1BStep3P181CoreLiftSpec (K := K) d (h o) W U_c Φ Z_avoid (E_child o)) :
    P1BStep3P181CoreLiftSpec (K := K) (d + 1) (Tower.attach r h) W U_box Φ Z_avoid
      (⋃ o : r.Outlet, E_child o) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  obtain ⟨U_c, ρ_side, hρside_pos, hUc_o, hUc_sub, hUc_int, hUc_disj, hUc_pw, hUc_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  -- Shrink each `U_c o` to avoid `Φ ⁻¹' closure (E_child o')` for every sibling `o' ≠ o`:
  let U_c' : r.Outlet → Set complexTwoSpace := fun o =>
    U_c o ∩ Φ ⁻¹' (⋃ o' : {o' : r.Outlet // o' ≠ o}, closure (E_child o'.1))ᶜ
  have hUc'_o : ∀ o, IsOpen (U_c' o) := fun o =>
    (hΦ_cd.continuousOn.mono ((hUc_sub o).trans hUbox_W)).isOpen_inter_preimage (hUc_o o)
      (isClosed_iUnion_of_finite fun _ => isClosed_closure).isOpen_compl
  have hUc'_sub : ∀ o, U_c' o ⊆ U_c o := fun _ => inter_subset_left
  have hUc'_int : ∀ o, (h o).interiorSupport ⊆ U_c' o := fun o x hx =>
    ⟨hUc_int o hx, by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨⟨o', hne'⟩, ho'⟩
      exact Set.disjoint_left.mp (hE_disj_sib o' o hne') ho' ⟨x, hx.1, rfl⟩⟩
  have hE_disj_Uc' : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (closure (E_child o₁)) (Φ '' U_c' o₂) := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; rintro y hyE ⟨x, hx, rfl⟩
    exact hx.2 (mem_iUnion.mpr ⟨⟨o₁, hne'⟩, hyE⟩)
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c' o) (hUc'_o o) ((hUc'_sub o).trans (hUc_sub o)) (hUc'_int o)
      ((hUc_disj_bdy o).mono_left (hUc'_sub o))
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  -- Separate `Z_surf := Z_avoid ∪ ⋃ o, closure (E_child o)` from `r.surface.image` ONCE before `η`:
  let Z_surf : Set M := Z_avoid ∪ ⋃ o : r.Outlet, closure (E_child o)
  have hZsurf_cl : IsClosed Z_surf :=
    hZ_cl.union (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hZsurf_disj_r : Disjoint Z_surf (Φ '' r.surface.image) :=
    Disjoint.union_left hZ_disj_r (disjoint_iUnion_left.mpr hE_disj_r)
  have hOZ_open : IsOpen (W ∩ Φ ⁻¹' Z_surfᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo hZsurf_cl.isOpen_compl
  have hOZ_sub : r.surface.chart '' (r.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' Z_surfᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr_W ⟨s, hs, rfl⟩, Set.disjoint_right.mp hZsurf_disj_r ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_za, hρza_pos, hρza_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hOZ_open hOZ_sub
  -- Split FULL `(h o).support` (including Stage-6 `.first` caps!):
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    p1bStep3_p181_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube0 / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
  have hη1 : η < 1 / 2 := lt_trans hη_lt hη₀_half
  have hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp]
  obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj hr_W hW_K
      hη0 hη1 hη_sites
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (ρ_tube0 / 2) (insert (4 * ρ_Os)
      (insert (4 * ρ_side) (insert (4 * ρ_za)
        ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
         (Finset.univ.image fun o : r.Outlet => δ_germ o / 2)))))))
  let η_c : ℝ := S_η.min' (Finset.insert_nonempty _ _)
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · norm_num
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · linarith [hηc_pos o]
    · linarith [hδg_pos o]
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η (1 / 4 : ℝ) (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η (ρ_tube / 2) (by simp [S_η])
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 := Finset.min'_le S_η (ρ_tube0 / 2) (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η (4 * ρ_Os) (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η (4 * ρ_side) (by simp [S_η])
  have hηc_za : η_c ≤ 4 * ρ_za := Finset.min'_le S_η (4 * ρ_za) (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η (η_max_c o / 2) (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η (δ_germ o / 2) (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))))
    linarith [hδg_pos o]
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub' hKextc_cpt hKextc_sub hGc using fun o : r.Outlet =>
    hLift_c o hηc0 (hηc_max o)
  have hKc_sub : ∀ o, K_c o ⊆ U_c o := fun o => (hKc_sub' o).trans (hUc'_sub o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert (ρ_tube0 / 2) (insert ρ_Os (insert ρ_side (insert ρ_za (insert (4 * (1 - η_c / 8))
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
    · positivity
    · positivity
    · exact hδpt_pos
    · positivity
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · exact hρza_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, K_ext, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    isCompact_iUnion hKextc_cpt, iUnion_mono hKextc_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all ρ_surf (by simp [R_all]))
  have hρ_eta : ρ_base < η / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (η / 2) (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (1 / (2 * Real.pi)) (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all δ_pt (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (ρ_tube / 2) (by simp [R_all]))
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (ρ_tube0 / 2) (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all ρ_Os (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all ρ_side (by simp [R_all]))
  have hρ_za : ρ_base < ρ_za := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all ρ_za (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (4 * (1 - η_c / 8)) (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (8 * ρ_c o) (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩))))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (8 * δ_germ o) (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (ρ_sep_b o) (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (ρ_sep_ho o) (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩))))))))))))
  obtain ⟨e, S, hG, hS_W, hS_tube, hS_twoZone, _, hS_torNorm, hS_basis, hS_torus, _, hS_base⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hS_disj_Zsurf : Disjoint S.toThickened.thickening Z_surf := by
    rw [Set.disjoint_left]; intro y hyS hyZ
    rcases hS_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact (hρza_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2 hyZ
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
  choose G_x hGx_W hGx_Z hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_Os ∧ ‖w‖ ≤ 2 * ρ_za ∧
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
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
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
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith, by linarith, by linarith,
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
    obtain ⟨heq, ht, _, hOs, _, _, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr hOs⟩, rfl⟩
  have hCol_avoid_Zsurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Z_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, _, hza, _, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact (hρza_sub ⟨(r.surface.sites.torusInclusion (outOf x).1.1.1 _, _),
      ⟨r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht, mem_closedBall_zero_iff.mpr hza⟩, rfl⟩).2
  have hCol_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η_c / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η_c / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((h (outOf x₁)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₁) (TW_n (handleToEuc4 p₁)))) ≠
        Φ ((h (outOf x₂)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x₂) (TW_n (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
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
    obtain ⟨heq₂, ht₂, hside₂, _, _, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy)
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
        obtain ⟨heq, ht, _, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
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
    rcases hGx_open x _ hy_o with (⟨z, hz, rfl⟩ | hyE) | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · exact Set.disjoint_left.mp hS_disj_Zsurf hy_S
        (Or.inr (mem_iUnion.mpr ⟨outOf x, subset_closure (hKextc_sub _ hyE)⟩))
    · obtain ⟨heq, ht, _, _, _, htube, _, _, _, hexit⟩ := hCol_props x p hge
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
      rcases hGx_open x _ hy_o with (⟨z₁, hz₁, rfl⟩ | hyE) | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
        · exact Set.disjoint_left.mp (hE_disj_Uc' (outOf x) (outOf y_idx) fun h => hxy (houtOf_inj h))
            (subset_closure (hKextc_sub _ hyE)) ⟨z₂, hKc_sub' _ hz₂, rfl⟩
        · exact hCol_avoid_Zsurf y_idx p₂ hge₂
            (Or.inr (mem_iUnion.mpr ⟨outOf x, subset_closure (hKextc_sub _ hyE)⟩))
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
  have hGx_body_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hGx_cap_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body ∪ K_ext := by
    rintro x y ((⟨z, hz, rfl⟩ | hyE) | ⟨p, hge, rfl⟩)
    · exact Or.inl ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨outOf x, hyE⟩)
    · exact Or.inl ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hCol_avoid_r : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' r.surface.image := by
    intro x p hge ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    obtain ⟨heq, ht, _, _, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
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
      obtain ⟨heq, ht, _, _, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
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
        y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc)
      · rcases hGx_body x y hb with hK | hcol
        · exact Or.inl (Or.inl hK)
        · exact Or.inr hcol
      · exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with (⟨z, hz, rfl⟩ | hyE) | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hE_disj_r (outOf x)) (subset_closure (hKextc_sub _ hyE)) (hr_supp_eq ▸ hr')
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with (⟨z, hz, rfl⟩ | hyE) | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hE_disj_sib (outOf x) o' hne') (subset_closure (hKextc_sub _ hyE)) ho'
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
  · refine Disjoint.mono_left (hcarrier_union G) (Disjoint.union_left (Disjoint.union_left
      (hS_disj_Zsurf.mono_right subset_union_left)
      (disjoint_iUnion_left.mpr fun j => hGx_Z (Sum.inl j)))
      (disjoint_iUnion_left.mpr fun j => hGx_Z (Sum.inr j)))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_body_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_body_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_cap_in_K (Sum.inl j) y (hGx_caps _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_cap_in_K (Sum.inr j) y (hGx_caps _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      refine Or.inl (hGx_cap_in_K (Sum.inl j) y ?_)
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      refine Or.inl (hGx_cap_in_K (Sum.inr j) y ?_)
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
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
      change Φ '' (r.support ∪ ⋃ o, (h o).support) = _
      rw [image_union, image_iUnion]
    have hstage_disj : Disjoint (S.subStage hα200 hρs0 hρ32).toThickened.thickening
        (Φ '' (Tower.attach r h).support) := by
      rw [hsupp_eq]
      refine Disjoint.union_right (hr_supp_eq ▸ hst.1.1) (disjoint_iUnion_right.mpr fun o => ?_)
      rw [Set.disjoint_left]; rintro y hyS ⟨zb, hzb, rfl⟩
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o) (S.subStage_thickening_subset hα200 hρs0 hρ32 hyS) ⟨zb, hzK, rfl⟩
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
    refine Disjoint.mono_left (hcarrier_union _) (Disjoint.union_left (Disjoint.union_left hstage_disj ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2

end ModeIILiftStep

/-! ## Section 3 — `extCollar` Top Step `d → d + 1` with Full `T.support` & `Z_avoid` Avoidance -/

section ModeIIExtCollarStep

private lemma p181_shrinkOuterCollar_stage_props
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    (∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q)) ∧
    (∀ (j : Fin G.stage.toThickened.genus) (z : Euc4), G_cut.stage.torusMap j z = G.stage.torusMap j z) ∧
    G_cut.stage.toThickened.thickening ⊆ G.stage.toThickened.thickening := by
  intro G_cut
  have hbase : ∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q) := by
    intro p hp
    have hcs := (G.shrinkOuterCollar hc0 hc).2.2.2.2 p hp
    have hnf : ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ = collarShrink1D c ‖(p.1 : Euc2)‖ := by
      rw [collarShrink4D_norm_fst hc0.le hc, euc4ToEuc2Prod_handleToEuc4]
    have hle : collarShrink1D c ‖(p.1 : Euc2)‖ ≤ 1 - c := by
      rw [← collarShrink1D_one c]
      exact (strictMono_collarShrink1D hc0.le hc).monotone (mem_closedBall_zero_iff.mp p.1.2)
    let q_h : StandardHandle :=
      (⟨(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2)
    have hq_eq : handleToEuc4 q_h = collarShrink4D c (handleToEuc4 p) := by
      have hsnd : (p.2 : Euc2) = (euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).2 := by
        rw [collarShrink4D_snd, euc4ToEuc2Prod_handleToEuc4]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1, (p.2 : Euc2)) = _
      rw [hsnd]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
    have hq_pb : q_h ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := by
      by_cases hle2 : ‖(p.1 : Euc2)‖ ≤ 1 / 2
      · have hEq : handleToEuc4 q_h = handleToEuc4 p :=
          hq_eq.trans (collarShrink4D_eq_self (by simpa [handleToEuc4] using hle2))
        rwa [isEmbedding_handleToEuc4.injective hEq]
      · intro j; by_contra hlt; push Not at hlt
        have hq := punctureBall_norm_lt_quarter G.stage.genus_pos j hlt.le
        change ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ < 1 / 4 at hq
        rw [hnf] at hq
        have hgt := strictMono_collarShrink1D hc0.le hc (not_le.mp hle2)
        rw [collarShrink1D_eq_self le_rfl] at hgt; linarith
    exact ⟨q_h, hq_pb, rfl, hcs.trans (hq_eq ▸ rfl)⟩
  refine ⟨hbase, fun _ _ => rfl, ?_⟩
  rintro y (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT)
  · obtain ⟨q, hq, _, hEq⟩ := hbase p hp
    rw [G.stage.thickening_eq]; left
    exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, hEq.symm⟩
  · rw [G.stage.thickening_eq]; exact Or.inr hyT

private lemma p181_subGropeRot_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (H : SmoothModelGrope4D b (d + 1))
    {β ρ_s : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρs0 : 0 < ρ_s) (hρ32 : ρ_s ≤ 1 / 32) :
    let hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    let hβA : |Real.arcsin (8 * β)| ≤ gropeShiftBound d := abs_arcsin_eight_le_gropeShiftBound hβ
    let hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    SmoothModelGrope4D.carrier (H.subGropeRot hβ hρs0 hρ32).1 ⊆
      (H.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening ∪
      (⋃ j : Fin H.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (H.childA j) hβA hρs0 hρ32).1) ∪
      (⋃ j : Fin H.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (H.childB j) hβB hρs0 hρ32).1) := by
  intro hβ200 hβA hβB
  have hcarrier_union : ∀ {b' : FramedDiskBoundary M K} (H' : SmoothModelGrope4D b' (d + 1)),
      SmoothModelGrope4D.carrier H' ⊆ H'.stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.carrier (H'.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.carrier (H'.childB j)) := by
    intro _ H' y hy
    rcases hy with ((h1 | h2) | h3) | (h4 | h5)
    · exact Or.inl (Or.inl h1)
    · rcases mem_iUnion.mp h2 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
    · rcases mem_iUnion.mp h3 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
    · rcases mem_iUnion.mp h4 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
    · rcases mem_iUnion.mp h5 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
  unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier
  dsimp only
  rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
  exact hcarrier_union _

private lemma p181_shrinkOuterCollar_subGropeRot_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {d : ℕ}
    (G : SmoothModelGrope4D b (d + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
    {β ρ_s : ℝ} (hβ : |β| ≤ gropeShiftBound (d + 1)) (hρs0 : 0 < ρ_s) (hρ32 : ρ_s ≤ 1 / 32) :
    let hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    let hβA : |Real.arcsin (8 * β)| ≤ gropeShiftBound d := abs_arcsin_eight_le_gropeShiftBound hβ
    let hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    SmoothModelGrope4D.carrier ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1 ⊆
      ((G.shrinkOuterCollar hc0 hc).1.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening ∪
      (⋃ j : Fin G.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childA j) hβA hρs0 hρ32).1) ∪
      (⋃ j : Fin G.stage.toThickened.genus,
        SmoothModelGrope4D.carrier (SmoothModelGrope4D.subGrope (G.childB j) hβB hρs0 hρ32).1) :=
  p181_subGropeRot_carrier_subset (G.shrinkOuterCollar hc0 hc).1 hβ hρs0 hρ32

set_option maxHeartbeats 2800000 in
/-- **`extCollar` Top Step (`d → d + 1`) for Mode-II Prop. 18.1 Lifts**:
Upgrades `p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid` (`RouteB_03C1`) to full `T.support`
avoidance, global closed `Z_avoid` avoidance, and compact external cap carrier `K_ext ⊆ ⋃ o, E_child o`! -/
theorem p1bStep3_p181_lift_oaiTower_step_extCollar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ}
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
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hZ_disj_r : Disjoint Z_avoid (Φ '' r.surface.image))
    (E_child : r.Outlet → Set M)
    (hE_disj_r : ∀ o : r.Outlet, Disjoint (closure (E_child o)) (Φ '' r.surface.image))
    (hE_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (closure (E_child o₁)) (Φ '' (h o₂).support))
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      P1BStep3P181CoreLiftSpec (K := K) d (h o) W U_c Φ Z_avoid (E_child o))
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
      0 < ρ_max ∧
      IsCompact K_body ∧ K_body ⊆ U_box ∧
      IsCompact K_ext ∧ K_ext ⊆ ⋃ o : r.Outlet, E_child o ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = Φ (r.surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b (d + 1)) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
            Disjoint (SmoothModelGrope4D.carrier G) Z_avoid ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ Φ '' K_body ∪ K_ext ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound (d + 1))
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 (d + 1)))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (Φ '' (Tower.attach r h).support)) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  obtain ⟨U_c, ρ_side, hρside_pos, hUc_o, hUc_sub, hUc_int, hUc_disj, hUc_pw, hUc_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  let U_c' : r.Outlet → Set complexTwoSpace := fun o =>
    U_c o ∩ Φ ⁻¹' (⋃ o' : {o' : r.Outlet // o' ≠ o}, closure (E_child o'.1))ᶜ
  have hUc'_o : ∀ o, IsOpen (U_c' o) := fun o =>
    (hΦ_cd.continuousOn.mono ((hUc_sub o).trans hUbox_W)).isOpen_inter_preimage (hUc_o o)
      (isClosed_iUnion_of_finite fun _ => isClosed_closure).isOpen_compl
  have hUc'_sub : ∀ o, U_c' o ⊆ U_c o := fun _ => inter_subset_left
  have hUc'_int : ∀ o, (h o).interiorSupport ⊆ U_c' o := fun o x hx =>
    ⟨hUc_int o hx, by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨⟨o', hne'⟩, ho'⟩
      exact Set.disjoint_left.mp (hE_disj_sib o' o hne') ho' ⟨x, hx.1, rfl⟩⟩
  have hE_disj_Uc' : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (closure (E_child o₁)) (Φ '' U_c' o₂) := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; rintro y hyE ⟨x, hx, rfl⟩
    exact hx.2 (mem_iUnion.mpr ⟨⟨o₁, hne'⟩, hyE⟩)
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c' o) (hUc'_o o) ((hUc'_sub o).trans (hUc_sub o)) (hUc'_int o)
      ((hUc_disj_bdy o).mono_left (hUc'_sub o))
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨e_r, U_surf, ρ_surf, ρ_tube, he_eq, hsurf_sub, htube_sub, hρsurf_pos, hρtube_pos, h2ρ_le, hSurf⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
      hr_W hW_K hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  let Z_surf : Set M := Z_avoid ∪ ⋃ o : r.Outlet, closure (E_child o)
  have hZsurf_cl : IsClosed Z_surf :=
    hZ_cl.union (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have hZsurf_disj_r : Disjoint Z_surf (Φ '' r.surface.image) :=
    Disjoint.union_left hZ_disj_r (disjoint_iUnion_left.mpr hE_disj_r)
  have hOZ_open : IsOpen (W ∩ Φ ⁻¹' Z_surfᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo hZsurf_cl.isOpen_compl
  have hOZ_sub : r.surface.chart '' (r.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' Z_surfᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
    exact ⟨hr_W ⟨s, hs, rfl⟩, Set.disjoint_right.mp hZsurf_disj_r ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
  obtain ⟨ρ_za, hρza_pos, hρza_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hOZ_open hOZ_sub
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    p1bStep3_p181_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (4 * ρ_Os)
      (insert (4 * ρ_side) (insert (4 * ρ_za)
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
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η (1 / 4 : ℝ) (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η (ρ_tube / 2) (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η (4 * ρ_Os) (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η (4 * ρ_side) (by simp [S_η])
  have hηc_za : η_c ≤ 4 * ρ_za := Finset.min'_le S_η (4 * ρ_za) (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η (η_max_c o / 2) (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η (δ_germ o / 2) (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩))))))
    linarith [hδg_pos o]
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub' hKextc_cpt hKextc_sub hGc using fun o : r.Outlet =>
    hLift_c o hηc0 (hηc_max o)
  have hKc_sub : ∀ o, K_c o ⊆ U_c o := fun o => (hKc_sub' o).trans (hUc'_sub o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert ρ_Os (insert ρ_side (insert ρ_za (insert (4 * (1 - η_c / 8))
        ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
         (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
         (Finset.univ.image ρ_sep_b) ∪
         (Finset.univ.image ρ_sep_ho))))))))))
  let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        ((⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsurf_pos
    · positivity
    · positivity
    · exact hδpt_pos
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · exact hρza_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, K_ext, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    isCompact_iUnion hKextc_cpt, iUnion_mono hKextc_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all ρ_surf (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (1 / (2 * Real.pi)) (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all δ_pt (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (ρ_tube / 2) (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all ρ_Os (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all ρ_side (by simp [R_all]))
  have hρ_za : ρ_base < ρ_za := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all ρ_za (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (4 * (1 - η_c / 8)) (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (8 * ρ_c o) (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩)))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (8 * δ_germ o) (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (ρ_sep_b o) (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all (ρ_sep_ho o) (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩)))))))))))
  obtain ⟨_, e, S, hG, hS_W, hS_tube, hS_twoZone, hS_torNorm, hS_basis, _,
      ⟨η_col, hηcol0, hηcol_le, hS_col⟩, hS_base, hS_tor⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hS_disj_Zsurf : Disjoint S.toThickened.thickening Z_surf := by
    rw [Set.disjoint_left]; intro y hyS hyZ
    rcases hS_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact (hρza_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩).2 hyZ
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
  choose G_x hGx_W hGx_Z hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρ_c_lt (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ (x : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) (p : StandardHandle),
      1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h o).attachingBoundary.chart w_pol = r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_Os ∧ ‖w‖ ≤ 2 * ρ_za ∧
      ‖w‖ < ρ_tube ∧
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
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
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
  have hCol_avoid_Zsurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Z_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, _, hza, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact (hρza_sub ⟨(r.surface.sites.torusInclusion (outOf x).1.1.1 _, _),
      ⟨r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht, mem_closedBall_zero_iff.mpr hza⟩, rfl⟩).2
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
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₁).1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩).1
    have h2_src : (r.surface.sites.torusInclusion (outOf x₂).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x₂).1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩).1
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
    exact hUc_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy)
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
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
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
    rcases hGx_open x _ hy_o with (⟨z, hz, rfl⟩ | hyE) | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · exact Set.disjoint_left.mp hS_disj_Zsurf hy_S
        (Or.inr (mem_iUnion.mpr ⟨outOf x, subset_closure (hKextc_sub _ hyE)⟩))
    · obtain ⟨heq, ht, _, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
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
      rcases hGx_open x _ hy_o with (⟨z₁, hz₁, rfl⟩ | hyE) | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
        · exact Set.disjoint_left.mp (hE_disj_Uc' (outOf x) (outOf y_idx) fun h => hxy (houtOf_inj h))
            (subset_closure (hKextc_sub _ hyE)) ⟨z₂, hKc_sub' _ hz₂, rfl⟩
        · exact hCol_avoid_Zsurf y_idx p₂ hge₂
            (Or.inr (mem_iUnion.mpr ⟨outOf x, subset_closure (hKextc_sub _ hyE)⟩))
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
        y = Φ (r.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p)))) := by
    intro y hy
    rcases hS_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
    · refine Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs, ?_⟩, rfl⟩)), rfl⟩
      exact closedBall_subset_closedBall (by linarith) hw
    · exact Or.inr hcol
  have hGx_body_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hGx_cap_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body ∪ K_ext := by
    rintro x y ((⟨z, hz, rfl⟩ | hyE) | ⟨p, hge, rfl⟩)
    · exact Or.inl ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨outOf x, hyE⟩)
    · exact Or.inl ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hCol_avoid_r : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∉ Φ '' r.surface.image := by
    intro x p hge ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    obtain ⟨heq, ht, _, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
    have h1 := hΦ_inj (hr_W ⟨s, hs, rfl⟩) (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
    rw [heq] at h1
    have hs_src : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hρtube_pos)⟩).1
    have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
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
        rw [hδz_eq o' zc (by linarith [min_le_left (δ_z o') (ρ_tube / 2)]) hhi, hOutChart_eq o']; rfl
      rw [hg0, fplus_outletChart_zero_eq] at hEq
      obtain ⟨heq, ht, _, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
      have hpt := axes_subset_puncturedTorus (coordinateCircle_axes o'.1.2 (radialDirection zc))
      have hwn : ‖toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0‖ < ρ_tube := by
        rw [fplus_signedDistance_norm hhi]; linarith [min_le_right (δ_z o') (ρ_tube / 2)]
      have ho_src : (r.surface.sites.torusInclusion o'.1.1.1 (o'.1.2.coordinateCircle (radialDirection zc)),
          toComplex (o'.1.2.signedDistance (1 - ‖zc‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface o'.1.1.2 _ hpt), mem_ball_zero_iff.mpr hwn⟩
      have h1 := hΦ_inj ho_src.2 (hUbox_W (hOsurf_cl_sub (subset_closure (hCol_in_Osurf x p hge)))) hEq
      rw [heq] at h1
      have ht_src : (r.surface.sites.torusInclusion (outOf x).1.1.1 _, _) ∈ e_r.source :=
        (htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩).1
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
        y ∈ Φ '' K_c (outOf x) ∪ K_ext_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc)
      · rcases hGx_body x y hb with hK | hcol
        · exact Or.inl (Or.inl hK)
        · exact Or.inr hcol
      · exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with (⟨z, hz, rfl⟩ | hyE) | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hE_disj_r (outOf x)) (subset_closure (hKextc_sub _ hyE)) (hr_supp_eq ▸ hr')
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with (⟨z, hz, rfl⟩ | hyE) | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hE_disj_sib (outOf x) o' hne') (subset_closure (hKextc_sub _ hyE)) ho'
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
  refine ⟨G, η_col, hηcol0, hηcol_le, hS_col, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · refine Disjoint.mono_left (hcarrier_union G) (Disjoint.union_left (Disjoint.union_left
      (hS_disj_Zsurf.mono_right subset_union_left)
      (disjoint_iUnion_left.mpr fun j => hGx_Z (Sum.inl j)))
      (disjoint_iUnion_left.mpr fun j => hGx_Z (Sum.inr j)))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_body_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_body_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact hGx_cap_in_K (Sum.inl j) y (hGx_caps _ y hj)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact hGx_cap_in_K (Sum.inr j) y (hGx_caps _ y hj)
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      refine hGx_cap_in_K (Sum.inl j) y ?_
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      refine hGx_cap_in_K (Sum.inr j) y ?_
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
  · intro c hc0 hc β ρ_s hβ0 hβ hρs0 hρs
    have hβ_pos : 0 < |β| := abs_pos.mpr hβ0
    have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 (d + 1))
    have hρs4 : ρ_s ≤ |Real.sin β| / 4 := by linarith [abs_nonneg (Real.sin β)]
    have hρ32 : ρ_s ≤ 1 / 32 := fplus_rho_le_32 (hβ200.trans (by norm_num)) hρs4
    obtain ⟨hβA0, hβA, hρA⟩ := fplus_arcsin_eight_shift hβ_pos hβ hρs4
    have hβB0 : 0 < |-Real.arcsin (8 * β)| := by rwa [abs_neg]
    have hβB : |-Real.arcsin (8 * β)| ≤ gropeShiftBound d := by rwa [abs_neg]
    have hρB : ρ_s ≤ |Real.sin (-Real.arcsin (8 * β))| / 4 := by rwa [Real.sin_neg, abs_neg]
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    obtain ⟨hScut_base_rel, hScut_tor_eq, hScut_sub_S⟩ := p181_shrinkOuterCollar_stage_props G hc0 hc
    have hScut_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase G_cut.stage.toThickened.genus G_cut.stage.genus_pos →
        ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.surface.sites.planeChartSource ∧
          let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
          q.1 ∈ r.surface.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
          G_cut.stage.baseMap (handleToEuc4 p) = Φ (r.surface.chart (r.surface.sites.thickenedBase q)) := by
      intro p hp
      obtain ⟨q_h, hq_pb, hq_snd, hbase_eq⟩ := hScut_base_rel p hp
      obtain ⟨u', hu'_src, hq_pd, hq_n, hEq⟩ := hS_base q_h hq_pb
      refine ⟨u', hu'_src, ?_, ?_, ?_⟩
      · rwa [← hq_snd]
      · rwa [← hq_snd]
      · rw [hbase_eq, hEq, hq_snd]
    have hScut_tor : ∀ (j : Fin G_cut.stage.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
        ∃ (s_t : r.surface.sites.sites) (t : twoTorus),
          t ∈ puncturedTorus ∧
          let v := torusThickInvV z
          let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
          ‖w‖ ≤ ρ_base / 4 ∧
          G_cut.stage.torusMap j z = Φ (r.surface.chart (r.surface.sites.torusInclusion s_t.1 t, w)) := fun j z hz => by
      obtain ⟨s_t, t, ht, hw, hEq⟩ := hS_tor j z hz
      exact ⟨s_t, t, ht, hw, (hScut_tor_eq j z).trans hEq⟩
    have hScut_rot_disj_r : Disjoint (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening
        (Φ '' r.surface.image) :=
      p1bStep3A_rotSubStage_disj_oaiImage r.surface hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
        G_cut.stage hη0 hδ0 hρ0 (by linarith) hΛ0 hΛ2 hsgn hTW_norm hTW_snd hScut_base hScut_tor
        hβ0 hβ200 hρs0 hρs
    have hScut_rot_disj_ex : ∀ (p_s : ScaledDisk) (_hp : p_s ∈ r.surface.sites.sites) (f : TorusFactor) (z_c : ℂ),
        1 - ρ_tube < ‖z_c‖ → ‖z_c‖ ≤ 1 →
        Φ (r.surface.chart (r.surface.sites.outletChart p_s f 1 (z_c, 0))) ∉
          (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening := by
      intro p_s hp_s f z_c hzc_lo hzc_hi hyS
      rw [fplus_outletChart_zero_eq] at hyS
      have hpt_c := axes_subset_puncturedTorus (coordinateCircle_axes f (radialDirection z_c))
      have hwn_c : ‖toComplex (f.signedDistance (1 - ‖z_c‖)) 0‖ < ρ_tube := by
        rw [fplus_signedDistance_norm hzc_hi]; linarith
      have hsrc_c : (r.surface.sites.torusInclusion p_s (f.coordinateCircle (radialDirection z_c)),
          toComplex (f.signedDistance (1 - ‖z_c‖)) 0) ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
        htube_sub ⟨hsurf_sub (r.surface.sites.torus_mem_surface hp_s _ hpt_c), mem_ball_zero_iff.mpr hwn_c⟩
      rw [(G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).thickening_eq] at hyS
      rcases hyS with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hyTor
      · let v_strip : Euc2 := normalStripBlendMap β ρ_s p.1.1 p.2.1
        let v_rot_val : Euc2 := (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v_strip)))).2
        have hv_rot_norm : ‖v_rot_val‖ = ‖v_strip‖ := by
          dsimp [v_rot_val, collarRotMap]; simp [norm_rotAngle2D]
        let v' : ClosedD2 := ⟨v_rot_val, mem_closedBall_zero_iff.mpr (hv_rot_norm ▸
          normalStripBlendMap_maps_closedD2 (hβ200.trans (by norm_num)) hρs0 hρ32 (mem_closedBall_zero_iff.mp p.2.2))⟩
        obtain ⟨u', -, hq_pd, hq_n, hbase_eq⟩ := hScut_base (p.1, v') hp
        have harg : collarRotMap (-(Real.pi / 2)) (baseStripMap4D β ρ_s (handleToEuc4 p)) =
            handleToEuc4 (p.1, v') := by
          simp [baseStripMap4D, collarRotMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v', v_rot_val, v_strip]
        change G_cut.stage.baseMap (collarRotMap (-(Real.pi / 2)) (baseStripMap4D β ρ_s (handleToEuc4 p))) = _ at hEq
        rw [harg, hbase_eq] at hEq
        set q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', v')))
        have hsrc_q : r.surface.sites.thickenedBase q ∈ e_r.source ∩ r.surface.chart ⁻¹' W :=
          htube_sub ⟨hsurf_sub (r.surface.sites.plane_mem_surface hq_pd),
            mem_ball_zero_iff.mpr (by change ‖q.2‖ < ρ_tube; linarith)⟩
        have hch := hΦ_inj hsrc_q.2 hsrc_c.2 hEq
        have hpair := e_r.injOn hsrc_q.1 hsrc_c.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
        exact fplus_planeInclusion_ne_coordinateCircle hp_s hq_pd f (radialDirection z_c) (congrArg Prod.fst hpair)
      · have hdisj := p1bStep3A_subStage_disj_zeroImSlice r.surface hWo hΦ_inj hr_W he_eq hsurf_sub htube_sub
          G_cut.stage hη0 hδ0 hρ0 (by linarith) hΛ0 hΛ2 hsgn hTW_norm hTW_snd hScut_base hScut_tor
          hβ0 hβ200 hρs0 hρs
        dsimp only at hdisj
        have hsub : (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).torusMap =
            (G_cut.stage.subStage hβ200 hρs0 hρ32).torusMap := rfl
        exact Set.disjoint_left.mp hdisj
          (by rw [(G_cut.stage.subStage hβ200 hρs0 hρ32).thickening_eq]; exact Or.inr (hsub ▸ hyTor))
          ⟨_, ⟨(_, toComplex (f.signedDistance (1 - ‖z_c‖)) 0),
            ⟨hsurf_sub (r.surface.sites.torus_mem_surface hp_s _ hpt_c), hwn_c, rfl⟩, rfl⟩, rfl⟩
    have hS_disj_Kho : ∀ o, Disjoint S.toThickened.thickening (Φ '' K_ho o) := by
      intro o; rw [Set.disjoint_left]; rintro y hyS ⟨z, hz, rfl⟩
      rcases hS_tube hyS with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_ho o)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sho_lt o])))
      exact Set.disjoint_left.mp (hSep_ho o) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hUc_int o (hKho_int o hz)))) hz'W hEq.symm) ▸ hsub hz')
    have hsupp_eq : Φ '' (Tower.attach r h).support =
        Φ '' r.support ∪ ⋃ o : r.Outlet, Φ '' (h o).support := by
      change Φ '' (r.support ∪ ⋃ o, (h o).support) = _
      rw [image_union, image_iUnion]
    have hstage_disj : Disjoint (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening
        (Φ '' (Tower.attach r h).support) := by
      rw [hsupp_eq]
      refine Disjoint.union_right (hr_supp_eq ▸ hScut_rot_disj_r) (disjoint_iUnion_right.mpr fun o => ?_)
      rw [Set.disjoint_left]; rintro y hyS ⟨zb, hzb, rfl⟩
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o)
          (hScut_sub_S (G_cut.stage.rotNegPiDivTwo.subStage_thickening_subset hβ200 hρs0 hρ32 hyS)) ⟨zb, hzK, rfl⟩
      · have hg0 : (h o).attachingBoundary.chart (zc, 0) =
            r.surface.chart (r.surface.sites.outletChart o.1.1.1 o.1.2 1 (zc, 0)) := by
          rw [hδz_eq o zc (by linarith [min_le_left (δ_z o) (ρ_tube / 2)]) hhi, hOutChart_eq o]; rfl
        rw [hg0] at hyS
        exact hScut_rot_disj_ex o.1.1.1 o.1.1.2 o.1.2 zc (by linarith [min_le_right (δ_z o) (ρ_tube / 2)]) hhi hyS
    have hchild_disj_all : ∀ (j : Fin S.toThickened.genus),
        Disjoint ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1.carrier
          (Φ '' (Tower.attach r h).support) ∧
        Disjoint ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1.carrier
          (Φ '' (Tower.attach r h).support) := by
      intro j; rw [hsupp_eq]
      have hsubA : ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inl j)).carrier :=
        union_subset_union ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).2.1
          ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).2.2.1
      have hsubB : ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inr j)).carrier :=
        union_subset_union ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).2.1
          ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).2.2.1
      refine ⟨Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubA)
          (disjoint_iUnion_right.mpr fun o' => ?_),
        Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubB)
          (disjoint_iUnion_right.mpr fun o' => ?_)⟩
      · by_cases he : outOf (Sum.inl j) = o'
        · rw [← he]; exact hGx_avoid (Sum.inl j) hβA0 hβA hρs0 hρA
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubA
      · by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact hGx_avoid (Sum.inr j) hβB0 hβB hρs0 hρB
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubB
    refine Disjoint.mono_left (p181_shrinkOuterCollar_subGropeRot_carrier G hc0 hc hβ hρs0 hρ32)
      (Disjoint.union_left (Disjoint.union_left hstage_disj ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2

end ModeIIExtCollarStep

/-! ## Section 4 — Concrete Height-3 Mode-II `extCollar` Lift of `dec.h₂ i₁ i₂` -/

section ConcreteH2Lift

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Terminal index type under a single Stage-2 outlet `(i₁, i₂)`. -/
abbrev P1BStep3P181H2TermIdx {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Type :=
  Σ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
    (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet), (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet

set_option maxHeartbeats 2400000 in
/-- **Concrete Height-3 Mode-II `extCollar` Lift of `dec.h₂ i₁ i₂`**:
Composes `p1bStep3_p181_stage6_outerDetour_coreSpec` (`d = 0`), `p1bStep3_p181_lift_oaiTower_step`
(`d = 1, 2`), and `p1bStep3_p181_lift_oaiTower_step_extCollar` (`d = 3`) on `dec.h₂ i₁ i₂`,
yielding a height-3 `extCollar` lift whose `shrinkOuterCollar.subGropeRot` avoids the FULL
`T6.Φ '' (dec.h₂ i₁ i₂).support` (including all Stage-6 `.first` caps!), `Z_avoid`, and every
`p1bStep3_p181_grope2_horizSlice (G_out t)`! -/
theorem p1bStep3_p181_lift_h2_modeII_extCollar
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace}
    (hUo : IsOpen U_box) (hUW : U_box ⊆ T6.W)
    (hSub : (dec.h₂ i₁ i₂).interiorSupport ⊆ U_box)
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hZ_disj_h2 : Disjoint Z_avoid (T6.Φ '' (dec.h₂ i₁ i₂).support))
    {b_out : P1BStep3P181H2TermIdx dec i₁ i₂ → FramedDiskBoundary M OG.obstacleWExt}
    (G_out : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂, SmoothModelGrope4D (b_out t) 2)
    (hOut_collar : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂,
      ((G_out t).stage.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁ i₂ t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).chart))
    (V_out : P1BStep3P181H2TermIdx dec i₁ i₂ → Set M)
    (hVout_open : ∀ t, IsOpen (V_out t))
    (hVout_K : ∀ t, Disjoint (V_out t) OG.obstacleWExt)
    (hVout_Z : ∀ t, Disjoint (V_out t) Z_avoid)
    (hVout_h2 : ∀ t, Disjoint (V_out t) (T6.Φ '' (dec.h₂ i₁ i₂).support))
    (hVout_body : ∀ t, SmoothModelGrope4D.bodyCarrier (G_out t) \ Set.range (b_out t).map ⊆ V_out t)
    (hOpenCaps_disj : ∀ t, Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out t))
      (Z_avoid ∪ T6.Φ '' (dec.h₂ i₁ i₂).support))
    (hGout_pw : Pairwise fun t₁ t₂ : P1BStep3P181H2TermIdx dec i₁ i₂ =>
      Disjoint (V_out t₁ ∪ SmoothModelGrope4D.carrier (G_out t₁))
        (V_out t₂ ∪ SmoothModelGrope4D.carrier (G_out t₂)))
    (hCl_avoid_h2 : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂,
      Disjoint (closure (V_out t ∪ SmoothModelGrope4D.openCapsCarrier (G_out t)))
        (T6.Φ '' ((dec.r₃ i₁ i₂).surface.image ∪
          (dec.r₄ i₁ i₂ t.1).surface.image ∪
          (dec.r₅ i₁ i₂ t.1 t.2.1).surface.image ∪
          (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂ i₃'.1).support) ∪
          (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂ t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂ t.1 i₄'.1).support) ∪
          (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂ t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
            (dec.h₅ i₁ i₂ t.1 t.2.1 i₅'.1).support))))
    (hHoriz_disj_other : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂,
      Disjoint (p1bStep3_p181_grope2_horizSlice (G_out t))
        (T6.Φ '' ((dec.r₃ i₁ i₂).surface.image ∪
          (dec.r₄ i₁ i₂ t.1).surface.image ∪
          (dec.r₅ i₁ i₂ t.1 t.2.1).surface.image ∪
          (⋃ i₃' : {i₃' : (dec.r₃ i₁ i₂).Outlet // i₃' ≠ t.1}, (dec.h₃ i₁ i₂ i₃'.1).support) ∪
          (⋃ i₄' : {i₄' : (dec.r₄ i₁ i₂ t.1).Outlet // i₄' ≠ t.2.1}, (dec.h₄ i₁ i₂ t.1 i₄'.1).support) ∪
          (⋃ i₅' : {i₅' : (dec.r₅ i₁ i₂ t.1 t.2.1).Outlet // i₅' ≠ t.2.2.1},
            (dec.h₅ i₁ i₂ t.1 t.2.1 i₅'.1).support))))
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ (dec.r₃ i₁ i₂).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    let Z_full : Set M := Z_avoid ∪ ⋃ t : P1BStep3P181H2TermIdx dec i₁ i₂, p1bStep3_p181_grope2_horizSlice (G_out t)
    let E_all : Set M := ⋃ t : P1BStep3P181H2TermIdx dec i₁ i₂, (V_out t ∪ SmoothModelGrope4D.openCapsCarrier (G_out t))
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
      0 < ρ_max ∧
      IsCompact K_body ∧ K_body ⊆ U_box ∧
      IsCompact K_ext ∧ K_ext ⊆ E_all ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
        ∀ {b : FramedDiskBoundary M OG.obstacleWExt} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = T6.Φ ((dec.r₃ i₁ i₂).surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b 3) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.r₃ i₁ i₂).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ T6.Φ '' T6.W ∧
            Disjoint (SmoothModelGrope4D.carrier G) Z_full ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.r₃ i₁ i₂).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (T6.Φ '' (dec.h₂ i₁ i₂).support)) := by
  classical
  intro Z_full E_all
  have : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
  have : ∀ i₃, Finite (dec.r₄ i₁ i₂ i₃).Outlet := fun _ => inferInstance
  have : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := fun _ _ => inferInstance
  have : ∀ i₃ i₄ i₅, Finite (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet := fun _ _ _ => inferInstance
  have : Finite (P1BStep3P181H2TermIdx dec i₁ i₂) := inferInstance
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hW_K : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hh₂_W : (dec.h₂ i₁ i₂).support ⊆ T6.W :=
    (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  have hh₃_sub_h2 : ∀ i₃, (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support := fun i₃ => by
    rw [dec.eq₃ i₁ i₂]; exact Tower.child_subset _ i₃
  have hh₄_sub_h2 : ∀ i₃ i₄, (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₂ i₁ i₂).support := fun i₃ i₄ =>
    (by rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset _ i₄ : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support).trans (hh₃_sub_h2 i₃)
  have hh₅_sub_h2 : ∀ i₃ i₄ i₅, (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₂ i₁ i₂).support := fun i₃ i₄ i₅ =>
    (by rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset _ i₅ : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support).trans (hh₄_sub_h2 i₃ i₄)
  have hr₃_sub_h2 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.h₂ i₁ i₂).support := by
    rw [dec.eq₃ i₁ i₂]; exact subset_union_left.trans (Tower.stage _)
  have hr₄_sub_h2 : ∀ i₃, (dec.r₄ i₁ i₂ i₃).surface.image ⊆ (dec.h₂ i₁ i₂).support := fun i₃ =>
    (by rw [dec.eq₄ i₁ i₂ i₃]; exact subset_union_left.trans (Tower.stage _) : _ ⊆ (dec.h₃ i₁ i₂ i₃).support).trans (hh₃_sub_h2 i₃)
  have hr₅_sub_h2 : ∀ i₃ i₄, (dec.r₅ i₁ i₂ i₃ i₄).surface.image ⊆ (dec.h₂ i₁ i₂).support := fun i₃ i₄ =>
    (by rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact subset_union_left.trans (Tower.stage _) : _ ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support).trans (hh₄_sub_h2 i₃ i₄)
  have hr₆_sub_h2 : ∀ i₃ i₄ i₅, (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₂ i₁ i₂).support := fun i₃ i₄ i₅ =>
    (by rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact Tower.stage _ : _ ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support).trans (hh₅_sub_h2 i₃ i₄ i₅)
  have hZfull_cl : IsClosed Z_full :=
    hZ_cl.union (isCompact_iUnion fun t => p1bStep3_p181_isCompact_grope2_horizSlice (G_out t)).isClosed
  -- Define nested external cap unions `E₅`, `E₄`, `E₃`:
  let E_t : P1BStep3P181H2TermIdx dec i₁ i₂ → Set M :=
    fun t => V_out t ∪ SmoothModelGrope4D.openCapsCarrier (G_out t)
  let E₅ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) : Set M :=
    ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet, E_t ⟨i₃, i₄, i₅, o⟩
  let E₄ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) : Set M :=
    ⋃ i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet, E₅ i₃ i₄ i₅
  let E₃ (i₃ : (dec.r₃ i₁ i₂).Outlet) : Set M :=
    ⋃ i₄ : (dec.r₄ i₁ i₂ i₃).Outlet, E₄ i₃ i₄
  have hEall_eq : (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, E₃ i₃) = E_all := by
    ext y; simp only [E_all, E₃, E₄, E₅, E_t, mem_iUnion]
    constructor
    · rintro ⟨i₃, i₄, i₅, o, h⟩; exact ⟨⟨i₃, i₄, i₅, o⟩, h⟩
    · rintro ⟨⟨i₃, i₄, i₅, o⟩, h⟩; exact ⟨i₃, i₄, i₅, o, h⟩
  have hcl_iUnion : ∀ {α : Type} [Finite α] (f : α → Set M), closure (⋃ a, f a) ⊆ ⋃ a, closure (f a) :=
    fun f => closure_minimal (iUnion_mono fun _ => subset_closure) (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  -- Closure bounds for `E₃`, `E₄`, `E₅`:
  have hClE₃_r3 : ∀ i₃, Disjoint (closure (E₃ i₃)) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image) := fun i₃ => by
    refine Disjoint.mono_left ((hcl_iUnion _).trans (iUnion_mono fun i₄ => (hcl_iUnion _).trans (iUnion_mono fun i₅ => hcl_iUnion _))) ?_
    refine disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o => ?_
    exact (hCl_avoid_h2 ⟨i₃, i₄, i₅, o⟩).mono_right (image_mono (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
  have hClE₃_sib : ∀ i₃ i₃', i₃ ≠ i₃' → Disjoint (closure (E₃ i₃)) (T6.Φ '' (dec.h₃ i₁ i₂ i₃').support) := fun i₃ i₃' hne' => by
    refine Disjoint.mono_left ((hcl_iUnion _).trans (iUnion_mono fun i₄ => (hcl_iUnion _).trans (iUnion_mono fun i₅ => hcl_iUnion _))) ?_
    refine disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o => ?_
    exact (hCl_avoid_h2 ⟨i₃, i₄, i₅, o⟩).mono_right (image_mono
      (((subset_iUnion (fun x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃} => (dec.h₃ i₁ i₂ x.1).support)
        ⟨i₃', hne'.symm⟩).trans subset_union_right).trans
        (subset_union_left.trans subset_union_left)))
  have hZfull_r3 : Disjoint Z_full (T6.Φ '' (dec.r₃ i₁ i₂).surface.image) :=
    Disjoint.union_left (hZ_disj_h2.mono_right (image_mono hr₃_sub_h2))
      (disjoint_iUnion_left.mpr fun t => (hHoriz_disj_other t).mono_right (image_mono
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans subset_union_left))))))
  rw [← hEall_eq]
  rw [dec.eq₃ i₁ i₂] at hSub hh₂_W ⊢
  refine p1bStep3_p181_lift_oaiTower_step_extCollar (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)
    (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩) ha₃
    T6.openW T6.smooth T6.regular T6.injective hh₂_W hW_K hUo hUW hSub
    hZfull_cl hZfull_r3 E₃ hClE₃_r3 hClE₃_sib ?_ hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  -- Level `d = 2` (`r₄`, `h₄`):
  intro i₃ U₃ hU₃_o hU₃_sub hU₃_int _
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have hh₃_W : (dec.h₃ i₁ i₂ i₃).support ⊆ T6.W := (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hh₂_W
  have hZfull_r4 : Disjoint Z_full (T6.Φ '' (dec.r₄ i₁ i₂ i₃).surface.image) := by
    refine Disjoint.union_left (hZ_disj_h2.mono_right (image_mono (hr₄_sub_h2 i₃)))
      (disjoint_iUnion_left.mpr fun t => ?_)
    by_cases h3 : t.1 = i₃
    · rcases t with ⟨i₃t, i₄t, i₅t, ot⟩; dsimp only at h3; subst h3
      exact (hHoriz_disj_other ⟨i₃t, i₄t, i₅t, ot⟩).mono_right (image_mono
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans subset_union_left)))))
    · refine (hHoriz_disj_other t).mono_right (image_mono ?_)
      have hsub : (dec.r₄ i₁ i₂ i₃).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support := by
        rw [dec.eq₄ i₁ i₂ i₃]; exact subset_union_left.trans (Tower.stage _)
      exact hsub.trans (((subset_iUnion (fun x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ t.1} => (dec.h₃ i₁ i₂ x.1).support)
        ⟨i₃, fun h => h3 h.symm⟩).trans subset_union_right).trans
        (subset_union_left.trans subset_union_left))
  have hClE₄_r4 : ∀ i₄, Disjoint (closure (E₄ i₃ i₄)) (T6.Φ '' (dec.r₄ i₁ i₂ i₃).surface.image) := fun i₄ => by
    refine Disjoint.mono_left ((hcl_iUnion _).trans (iUnion_mono fun i₅ => hcl_iUnion _)) ?_
    refine disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o => ?_
    exact (hCl_avoid_h2 ⟨i₃, i₄, i₅, o⟩).mono_right (image_mono (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
  have hClE₄_sib : ∀ i₄ i₄', i₄ ≠ i₄' → Disjoint (closure (E₄ i₃ i₄)) (T6.Φ '' (dec.h₄ i₁ i₂ i₃ i₄').support) := fun i₄ i₄' hne' => by
    refine Disjoint.mono_left ((hcl_iUnion _).trans (iUnion_mono fun i₅ => hcl_iUnion _)) ?_
    refine disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o => ?_
    exact (hCl_avoid_h2 ⟨i₃, i₄, i₅, o⟩).mono_right (image_mono
      (((subset_iUnion (fun x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄} => (dec.h₄ i₁ i₂ i₃ x.1).support)
        ⟨i₄', hne'.symm⟩).trans subset_union_right).trans subset_union_left))
  rw [dec.eq₄ i₁ i₂ i₃] at hU₃_int hh₃_W ⊢
  refine p1bStep3_p181_lift_oaiTower_step (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)
    (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂ i₃; exact ⟨x.1, x.2⟩) ha₄
    T6.openW T6.smooth T6.regular T6.injective hh₃_W hW_K
    hU₃_o (hU₃_sub.trans hUW) hU₃_int hZfull_cl hZfull_r4 (E₄ i₃) hClE₄_r4 hClE₄_sib ?_
  -- Level `d = 1` (`r₅`, `h₅`):
  intro i₄ U₄ hU₄_o hU₄_sub hU₄_int _
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have hh₄_W : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ T6.W := (Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans hh₃_W
  have hZfull_r5 : Disjoint Z_full (T6.Φ '' (dec.r₅ i₁ i₂ i₃ i₄).surface.image) := by
    refine Disjoint.union_left (hZ_disj_h2.mono_right (image_mono (hr₅_sub_h2 i₃ i₄)))
      (disjoint_iUnion_left.mpr fun t => ?_)
    by_cases h3 : t.1 = i₃
    · rcases t with ⟨i₃t, i₄t, i₅t, ot⟩; dsimp only at h3; subst h3
      by_cases h4 : i₄t = i₄
      · subst h4
        exact (hHoriz_disj_other ⟨i₃t, i₄t, i₅t, ot⟩).mono_right (image_mono
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      · refine (hHoriz_disj_other ⟨i₃t, i₄t, i₅t, ot⟩).mono_right (image_mono ?_)
        have hsub : (dec.r₅ i₁ i₂ i₃t i₄).surface.image ⊆ (dec.h₄ i₁ i₂ i₃t i₄).support := by
          rw [dec.eq₅ i₁ i₂ i₃t i₄]; exact subset_union_left.trans (Tower.stage _)
        exact hsub.trans (((subset_iUnion (fun x : {x : (dec.r₄ i₁ i₂ i₃t).Outlet // x ≠ i₄t} => (dec.h₄ i₁ i₂ i₃t x.1).support)
          ⟨i₄, fun h => h4 h.symm⟩).trans subset_union_right).trans
          subset_union_left)
    · refine (hHoriz_disj_other t).mono_right (image_mono ?_)
      have hsub : (dec.r₅ i₁ i₂ i₃ i₄).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support := by
        rw [dec.eq₄ i₁ i₂ i₃]
        exact (by rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact subset_union_left.trans (Tower.stage _) : _ ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support).trans
          (Tower.child_subset _ i₄)
      exact hsub.trans (((subset_iUnion (fun x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ t.1} => (dec.h₃ i₁ i₂ x.1).support)
        ⟨i₃, fun h => h3 h.symm⟩).trans subset_union_right).trans
        (subset_union_left.trans subset_union_left))
  have hClE₅_r5 : ∀ i₅, Disjoint (closure (E₅ i₃ i₄ i₅)) (T6.Φ '' (dec.r₅ i₁ i₂ i₃ i₄).surface.image) := fun i₅ => by
    refine Disjoint.mono_left (hcl_iUnion _) (disjoint_iUnion_left.mpr fun o => ?_)
    exact (hCl_avoid_h2 ⟨i₃, i₄, i₅, o⟩).mono_right (image_mono (subset_union_right.trans (subset_union_left.trans
      (subset_union_left.trans subset_union_left))))
  have hClE₅_sib : ∀ i₅ i₅', i₅ ≠ i₅' → Disjoint (closure (E₅ i₃ i₄ i₅)) (T6.Φ '' (dec.h₅ i₁ i₂ i₃ i₄ i₅').support) := fun i₅ i₅' hne' => by
    refine Disjoint.mono_left (hcl_iUnion _) (disjoint_iUnion_left.mpr fun o => ?_)
    exact (hCl_avoid_h2 ⟨i₃, i₄, i₅, o⟩).mono_right (image_mono
      ((subset_iUnion (fun x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅} => (dec.h₅ i₁ i₂ i₃ i₄ x.1).support)
        ⟨i₅', hne'.symm⟩).trans subset_union_right))
  rw [dec.eq₅ i₁ i₂ i₃ i₄] at hU₄_int hh₄_W ⊢
  refine p1bStep3_p181_lift_oaiTower_step (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)
    (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂ i₃ i₄; exact ⟨x.1, x.2⟩) ha₅
    T6.openW T6.smooth T6.regular T6.injective hh₄_W hW_K
    hU₄_o (hU₄_sub.trans (hU₃_sub.trans hUW)) hU₄_int hZfull_cl hZfull_r5 (E₅ i₃ i₄) hClE₅_r5 hClE₅_sib ?_
  -- Level `d = 0` (`r₆`, `h₆`):
  intro i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj
  have ha₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hh₅_W : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.W := (Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans hh₄_W
  have hr₆_W : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.W := by
    rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅] at hh₅_W; exact (Tower.stage _).trans hh₅_W
  have hh₆_sub : ∀ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
      (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).support ⊆ (dec.r₆ i₁ i₂ i₃ i₄ i₅).support := fun o => by
    have hleaf := dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o
    have hsup : (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).support = (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.support := by
      conv_lhs => rw [hleaf]
      rfl
    rw [hsup, (ha₆.entry o).framedCircle_image_eq]
    exact ((dec.r₆ i₁ i₂ i₃ i₄ i₅).tips o).trans (dec.r₆ i₁ i₂ i₃ i₄ i₅).nostrict
  -- Split `Z_full` into `Z_other ∪ ⋃ o, grope2_horizSlice (G_out ⟨i₃, i₄, i₅, o⟩)`:
  let S5Idx := Σ (a : (dec.r₃ i₁ i₂).Outlet) (b : (dec.r₄ i₁ i₂ a).Outlet), (dec.r₅ i₁ i₂ a b).Outlet
  let OtherIdx := {t : P1BStep3P181H2TermIdx dec i₁ i₂ // (⟨t.1, t.2.1, t.2.2.1⟩ : S5Idx) ≠ ⟨i₃, i₄, i₅⟩}
  let Z_other : Set M := Z_avoid ∪ ⋃ t : OtherIdx, p1bStep3_p181_grope2_horizSlice (G_out t.1)
  have hZoth_cl : IsClosed Z_other :=
    hZ_cl.union (isCompact_iUnion fun t : OtherIdx => p1bStep3_p181_isCompact_grope2_horizSlice (G_out t.1)).isClosed
  have hZfull_eq : Z_full = Z_other ∪ ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
      p1bStep3_p181_grope2_horizSlice (G_out ⟨i₃, i₄, i₅, o⟩) := by
    ext y; simp only [Z_full, Z_other, mem_union, mem_iUnion]
    constructor
    · rintro (hZ | ⟨t, ht⟩)
      · exact Or.inl (Or.inl hZ)
      · by_cases hsame : (⟨t.1, t.2.1, t.2.2.1⟩ : S5Idx) = ⟨i₃, i₄, i₅⟩
        · rcases t with ⟨i₃t, i₄t, i₅t, ot⟩
          dsimp only at hsame
          cases hsame
          exact Or.inr ⟨ot, ht⟩
        · exact Or.inl (Or.inr ⟨⟨t, hsame⟩, ht⟩)
    · rintro ((hZ | ⟨⟨t, _⟩, ht⟩) | ⟨o, ho⟩)
      · exact Or.inl hZ
      · exact Or.inr ⟨t, ht⟩
      · exact Or.inr ⟨⟨i₃, i₄, i₅, o⟩, ho⟩
  have hZoth_disj_r6 : Disjoint Z_other (T6.Φ '' (dec.r₆ i₁ i₂ i₃ i₄ i₅).support) := by
    refine Disjoint.union_left (hZ_disj_h2.mono_right (image_mono (hr₆_sub_h2 i₃ i₄ i₅)))
      (disjoint_iUnion_left.mpr fun ⟨t, ht_ne⟩ => ?_)
    by_cases h3 : t.1 = i₃
    · rcases t with ⟨i₃t, i₄t, i₅t, ot⟩; dsimp only at h3 ht_ne; subst h3
      by_cases h4 : i₄t = i₄
      · subst h4
        have h5 : i₅t ≠ i₅ := fun h => ht_ne (by subst h; rfl)
        refine (hHoriz_disj_other ⟨i₃t, i₄t, i₅t, ot⟩).mono_right (image_mono ?_)
        have hsub : (dec.r₆ i₁ i₂ i₃t i₄t i₅).support ⊆ (dec.h₅ i₁ i₂ i₃t i₄t i₅).support := by
          rw [dec.eq₆ i₁ i₂ i₃t i₄t i₅]; exact Tower.stage _
        exact hsub.trans ((subset_iUnion (fun x : {x : (dec.r₅ i₁ i₂ i₃t i₄t).Outlet // x ≠ i₅t} => (dec.h₅ i₁ i₂ i₃t i₄t x.1).support)
          ⟨i₅, fun h => h5 h.symm⟩).trans subset_union_right)
      · refine (hHoriz_disj_other ⟨i₃t, i₄t, i₅t, ot⟩).mono_right (image_mono ?_)
        have hsub : (dec.r₆ i₁ i₂ i₃t i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃t i₄).support := by
          rw [dec.eq₅ i₁ i₂ i₃t i₄]
          exact (by rw [dec.eq₆ i₁ i₂ i₃t i₄ i₅]; exact Tower.stage _ : _ ⊆ (dec.h₅ i₁ i₂ i₃t i₄ i₅).support).trans
            (Tower.child_subset _ i₅)
        exact hsub.trans (((subset_iUnion (fun x : {x : (dec.r₄ i₁ i₂ i₃t).Outlet // x ≠ i₄t} => (dec.h₄ i₁ i₂ i₃t x.1).support)
          ⟨i₄, fun h => h4 h.symm⟩).trans subset_union_right).trans
          subset_union_left)
    · refine (hHoriz_disj_other t).mono_right (image_mono ?_)
      have hsub : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
        rw [dec.eq₄ i₁ i₂ i₃]
        have h1 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := by
          rw [dec.eq₅ i₁ i₂ i₃ i₄]
          exact (by rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact Tower.stage _ : _ ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support).trans
            (Tower.child_subset _ i₅)
        exact h1.trans (Tower.child_subset _ i₄)
      exact hsub.trans (((subset_iUnion (fun x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ t.1} => (dec.h₃ i₁ i₂ x.1).support)
        ⟨i₃, fun h => h3 h.symm⟩).trans subset_union_right).trans
        (subset_union_left.trans subset_union_left))
  have hVout_Zoth : ∀ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
      Disjoint (V_out ⟨i₃, i₄, i₅, o⟩) Z_other := fun o =>
    Disjoint.union_right (hVout_Z _) (disjoint_iUnion_right.mpr fun ⟨t, ht_ne⟩ =>
      (hGout_pw (show (⟨i₃, i₄, i₅, o⟩ : P1BStep3P181H2TermIdx dec i₁ i₂) ≠ t from fun h =>
        ht_ne (by cases h; rfl))).mono subset_union_left
          ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_out t)).trans
            (subset_union_left.trans subset_union_right)))
  have hOpenCaps_Zoth : ∀ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_out ⟨i₃, i₄, i₅, o⟩))
        (Z_other ∪ T6.Φ '' (dec.r₆ i₁ i₂ i₃ i₄ i₅).support) := fun o => by
    have hopen_sub_car : SmoothModelGrope4D.openCapsCarrier (G_out ⟨i₃, i₄, i₅, o⟩) ⊆
        SmoothModelGrope4D.carrier (G_out ⟨i₃, i₄, i₅, o⟩) := by
      have hsub : ∀ {d : ℕ} {b' : FramedDiskBoundary M OG.obstacleWExt} (H : SmoothModelGrope4D b' d),
          SmoothModelGrope4D.openCapsCarrier H ⊆ SmoothModelGrope4D.capsCarrier H := by
        intro d; induction d with
        | zero => intro _ _; exact image_subset_range _ _
        | succ _ ih => intro _ _; exact union_subset_union (iUnion_mono fun _ => ih _) (iUnion_mono fun _ => ih _)
      exact (hsub _).trans subset_union_right
    refine Disjoint.union_right (Disjoint.union_right
      ((hOpenCaps_disj _).mono_right subset_union_left)
      (disjoint_iUnion_right.mpr fun ⟨t, ht_ne⟩ =>
        (hGout_pw (show (⟨i₃, i₄, i₅, o⟩ : P1BStep3P181H2TermIdx dec i₁ i₂) ≠ t from fun h =>
          ht_ne (by cases h; rfl))).mono
          (hopen_sub_car.trans subset_union_right)
          ((p1bStep3_p181_grope2_horizSlice_subset_bodyCarrier (G_out t)).trans
            (subset_union_left.trans subset_union_right))))
      ((hOpenCaps_disj _).mono_right (subset_union_right.trans' (image_mono (hr₆_sub_h2 i₃ i₄ i₅))))
  rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅] at hU₅_int hU₅_disj ⊢
  rw [hZfull_eq]
  exact p1bStep3_p181_stage6_outerDetour_coreSpec
    (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅) hh₆_sub
    T6.openW T6.smooth T6.regular T6.injective hr₆_W hW_K
    hU₅_o (hU₅_sub.trans (hU₄_sub.trans (hU₃_sub.trans hUW)))
    ((Tower.stageInterior_subset _).trans hU₅_int) hU₅_disj
    hZoth_cl hZoth_disj_r6
    (fun o => G_out ⟨i₃, i₄, i₅, o⟩) (fun o => hOut_collar ⟨i₃, i₄, i₅, o⟩)
    (fun o => V_out ⟨i₃, i₄, i₅, o⟩) (fun o => hVout_open ⟨i₃, i₄, i₅, o⟩)
    (fun o => hVout_K ⟨i₃, i₄, i₅, o⟩) hVout_Zoth
    (fun o => (hVout_h2 _).mono_right (image_mono (hr₆_sub_h2 i₃ i₄ i₅)))
    (fun o => hVout_body ⟨i₃, i₄, i₅, o⟩) hOpenCaps_Zoth
    (fun o₁ o₂ hne' => hGout_pw (fun h => hne' (by cases h; rfl)))

end ConcreteH2Lift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181_towerSupport_split
#print axioms Poincare4DModern.Core.p1bStep3_p181_lift_oaiTower_step
#print axioms Poincare4DModern.Core.p1bStep3_p181_lift_oaiTower_step_extCollar
#print axioms Poincare4DModern.Core.p1bStep3_p181_lift_h2_modeII_extCollar
