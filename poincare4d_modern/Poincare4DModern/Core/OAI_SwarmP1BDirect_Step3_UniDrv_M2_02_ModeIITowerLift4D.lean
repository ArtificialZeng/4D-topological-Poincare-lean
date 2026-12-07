import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_04A_ModeIIStage6CoreAvoid4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_01_Lemma182Height24D

/-!
# Pillar 1B Direct V2 Step 3A — Mode-II Core-Avoiding Tower Lift & Height-4 Balanced Contraction
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_02_ModeIITowerLift4D`)

Provides the unobstructed Mode-II (`FPlusModeIIPolarLiftCoreSpec`) inductive tower-lift machinery
avoiding FULL `Φ '' T.support` (including Stage-6 surfaces and arbitrarily twisted `.first` caps)
plus height-4-to-balanced-cap contraction:
1. **`p1bStep3_uniDrv_fullSupport_split`**: splits FULL `T.support` for ANY admissible tower `T`
   (`.terminal`, `.uncapped`, or `.partiallyCapped`) into compact `K_in ⊆ T.interiorSupport` plus
   the boundary collar ray `{T.attachingBoundary.chart (z, 0) | 1 - δ < ‖z‖ ≤ 1}`.
2. **`p1bStep3_uniDrv_modeII_lift_step`**: inductive step `d → d + 1` for
   `FPlusModeIIPolarLiftCoreSpec` over closed external cap families `E_caps o` avoiding
   `Φ '' r.support` and sibling `Φ '' (h o').support`.
3. **`p1bStep3_uniDrv_modeII_lift_extCollar`**: top `extCollar` step `d → d + 1` producing
   `G : SmoothModelGrope4D b (d + 1)` with exact `p1bStep3A_extPolarCollarMap` outer collar and
   `((G.shrinkOuterCollar c).1.subGropeRot β ρ).1.carrier` 100% disjoint from
   `Φ '' (Tower.attach r h).support`.
4. **`p1bStep3_uniDrv_contract_height4_to_balanced_cap`**: contracts any height-4
   `SmoothModelGrope4D b 4` inside `U_open \ Z_avoid` (`4 → 2 → 0`) into a self-transverse,
   finite-DP, triple-free, balanced (`discSelfInterSignSum orient Δ.disc = 0`) `SmoothCap4D b`
   matching `G.stage.baseMap` near the boundary!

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

open private p1bStep3A_shrinkOuterCollar_stage_props p1bStep3A_shrinkOuterCollar_subGropeRot_carrier from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D

/-! ## Section 1 — Full-Support Splitting for Any Admissible OAI Tower -/

section FullSupportSplit

/-- Splits FULL `T.support` (for `.terminal`, `.uncapped`, and `.partiallyCapped` towers,
including Stage-6 `.first` caps!) into a compact interior core `K_in ⊆ T.interiorSupport` and the
collar ray `{T.attachingBoundary.chart (z, 0) | 1 - δ < ‖z‖ ≤ 1}`. -/
lemma p1bStep3_uniDrv_fullSupport_split {T : Tower} (hadm : T.Admissible) {δ : ℝ} (hδ0 : 0 < δ) :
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
      have hKs0_int : K_s0 ⊆ (Tower.attach r h).interiorSupport := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
          Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
      have : Finite r.Outlet := inferInstance
      have hCh_int : (⋃ o : r.Outlet, (h o).support) ⊆ (Tower.attach r h).interiorSupport := by
        refine iUnion_subset fun o x hx => ⟨Tower.child_subset h o hx, fun hb => ?_⟩
        have hr : x ∈ r.support := subset_union_left (r.surface.attachingBoundary_subset_image hb)
        have hc : x ∈ (h o).attachingBoundary.support := (hadm.contact o) ▸ ⟨hr, hx⟩
        rw [(hadm.entry o).framedCircle_image_eq] at hc
        exact (r.surface.outgoingBoundary_subset_interior o.1 hc).2 hb
      have hSurf_split : ∀ x ∈ r.surface.image,
          x ∈ K_s0 ∨ ∃ z : ℂ, 1 - δ < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ x = r.surface.attachingBoundary.chart (z, 0) := by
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
          refine ⟨K_s0 ∪ ⋃ o : r.Outlet, (h o).support,
            hKs0_cpt.union (isCompact_iUnion fun o => (h o).compact_support),
            union_subset hKs0_int hCh_int, fun x hx => ?_⟩
          rcases hx with hr | hch
          · have himg : x ∈ r.surface.image := by
              rcases hr with h1 | ⟨hEq, _⟩
              · exact h1
              · cases hEq
            rcases hSurf_split x himg with hK | hray
            · exact Or.inl (Or.inl hK)
            · exact Or.inr hray
          · exact Or.inl (Or.inr hch)
      | partiallyCapped =>
          let K_caps : Set complexTwoSpace := ⋃ p ∈ r.surface.sites.sites, (r.cap p).image
          have hKcaps_cpt : IsCompact K_caps :=
            r.surface.sites.finite.isCompact_biUnion fun p _ => (r.cap p).isCompact_image
          have hKcaps_int : K_caps ⊆ (Tower.attach r h).interiorSupport := by
            refine iUnion₂_subset fun p hp x hx => ?_
            by_cases hcb : x ∈ (r.cap p).attachingBoundary.support
            · have hout : x ∈ (r.surface.outgoingBoundary (⟨p, hp⟩, .first)).support :=
                (r.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq ▸ hcb
              have hsub := r.surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hout
              exact ⟨Tower.stage h (Or.inl hsub.1), hsub.2⟩
            · exact Tower.stageInterior_subset h (Or.inr ⟨rfl, p, hp, hx, hcb⟩)
          refine ⟨K_s0 ∪ K_caps ∪ ⋃ o : r.Outlet, (h o).support,
            (hKs0_cpt.union hKcaps_cpt).union (isCompact_iUnion fun o => (h o).compact_support),
            union_subset (union_subset hKs0_int hKcaps_int) hCh_int, fun x hx => ?_⟩
          rcases hx with hr | hch
          · rcases hr with himg | ⟨_, p, hp, hxp⟩
            · rcases hSurf_split x himg with hK | hray
              · exact Or.inl (Or.inl (Or.inl hK))
              · exact Or.inr hray
            · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p, hp, hxp.1⟩)))
          · exact Or.inl (Or.inr hch)

end FullSupportSplit

/-! ## Section 2 — Mode-II Inductive Step `d → d + 1` (`FPlusModeIIPolarLiftCoreSpec`) -/

section ModeIIInductiveStep

set_option maxHeartbeats 2800000 in
/-- **Mode-II Core-Avoiding Inductive Step (`d → d + 1`)**:
Lifts `FPlusModeIIPolarLiftCoreSpec d` on the children `h o` (carrying closed external cap families
`E_caps o ⊇ E_open o` disjoint from `Φ '' r.support` and sibling `Φ '' (h o').support`) to
`FPlusModeIIPolarLiftCoreSpec (d + 1)` on `Tower.attach r h`, avoiding **FULL `Φ '' (Tower.attach r h).support`**! -/
theorem p1bStep3_uniDrv_modeII_lift_step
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
    (E_caps E_open : r.Outlet → Set M)
    (hEc_cl : ∀ o : r.Outlet, IsClosed (E_caps o))
    (hEo_sub : ∀ o : r.Outlet, E_open o ⊆ E_caps o)
    (hEc_disj_r : ∀ o : r.Outlet, Disjoint (E_caps o) (Φ '' r.support))
    (hEc_disj_sib : ∀ o o' : r.Outlet, o ≠ o' → Disjoint (E_caps o) (Φ '' (h o').support))
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      FPlusModeIIPolarLiftCoreSpec (K := K) d (h o) W U_c Φ (E_caps o) (E_open o)) :
    FPlusModeIIPolarLiftCoreSpec (K := K) (d + 1) (Tower.attach r h) W U_box Φ
      (⋃ o : r.Outlet, E_caps o) (⋃ o : r.Outlet, E_open o) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  let E_all : Set M := ⋃ o : r.Outlet, E_caps o
  have hEall_cl : IsClosed E_all := isClosed_iUnion_of_finite hEc_cl
  have hEall_disj_r : Disjoint E_all (Φ '' r.surface.image) :=
    disjoint_iUnion_left.mpr fun o => hr_supp_eq ▸ hEc_disj_r o
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  -- Shrink each child box `U_c o` to avoid ALL sibling external caps `E_caps o'` (`o' ≠ o`)!
  let E_sib (o : r.Outlet) : Set M := ⋃ (o' : r.Outlet) (_ : o' ≠ o), E_caps o'
  have hEsib_cl : ∀ o : r.Outlet, IsClosed (E_sib o) := fun o =>
    isClosed_iUnion_of_finite fun o' => isClosed_iUnion_of_finite fun _ => hEc_cl o'
  let U_c (o : r.Outlet) : Set complexTwoSpace := U_c0 o ∩ Φ ⁻¹' (E_sib o)ᶜ
  have hUc_o : ∀ o : r.Outlet, IsOpen (U_c o) := fun o =>
    (hΦ_cd.continuousOn.mono ((hUc0_sub o).trans hUbox_W)).isOpen_inter_preimage
      (hUc0_o o) (hEsib_cl o).isOpen_compl
  have hUc_sub0 : ∀ o : r.Outlet, U_c o ⊆ U_c0 o := fun _ => inter_subset_left
  have hUc_sub : ∀ o : r.Outlet, U_c o ⊆ U_box := fun o => (hUc_sub0 o).trans (hUc0_sub o)
  have hUc_int : ∀ o : r.Outlet, (h o).interiorSupport ⊆ U_c o := by
    intro o x hx
    refine ⟨hUc0_int o hx, ?_⟩
    intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨o', hne', hE⟩
    exact Set.disjoint_left.mp (hEc_disj_sib o' o hne') hE ⟨x, hx.1, rfl⟩
  have hUc_disj : ∀ o : r.Outlet, Disjoint (U_c o) r.support := fun o =>
    (hUc0_disj o).mono_left (hUc_sub0 o)
  have hUc_pw : Pairwise (fun o₁ o₂ => Disjoint (U_c o₁) (U_c o₂)) := fun o₁ o₂ hne' =>
    (hUc0_pw hne').mono (hUc_sub0 o₁) (hUc_sub0 o₂)
  have hUc_side : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → ∀ (t : twoTorus) (w : ℂ),
      t ∈ puncturedTorus → ‖w‖ ≤ ρ_side →
      (o₂.1.2 = .first → 0 < w.re) → (o₂.1.2 = .second → w.re < 0) →
      r.surface.chart (r.surface.sites.torusInclusion o₂.1.1.1 t, w) ∉ U_c o₁ :=
    fun o₁ o₂ hne' t w ht hw hp hn hm => hUc0_side o₁ o₂ hne' t w ht hw hp hn hm.1
  have hUc_disj_E : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (Φ '' U_c o₁) (E_caps o₂) := by
    intro o₁ o₂ hne'
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hE
    exact hx.2 (mem_iUnion₂.mpr ⟨o₂, hne'.symm, hE⟩)
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸ ((r.tips o').trans r.nostrict))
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
  -- Full-support splitting of each child `(h o).support`:
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    p1bStep3_uniDrv_fullSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube0 / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  -- Surface tube avoiding `E_all`:
  let W_nE : Set complexTwoSpace := W ∩ Φ ⁻¹' E_allᶜ
  have hWnE_o : IsOpen W_nE := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hEall_cl.isOpen_compl
  obtain ⟨ρ_sep_E, hρsE_pos, hSep_E⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hWnE_o (by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr_W ⟨s, hs, rfl⟩, Set.disjoint_right.mp hEall_disj_r ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩)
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
  have hKs0_sub_UnE : K_s0 ⊆ U_box ∩ W_nE := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)),
      hr_W ⟨s, hKs_sub hs, rfl⟩, Set.disjoint_right.mp hEall_disj_r ⟨_, ⟨s, hKs_sub hs, rfl⟩, rfl⟩⟩
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_UnE⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt (hUbox_o.inter hWnE_o) hKs0_sub_UnE
  have hOsurf_cl_sub : closure O_surf ⊆ U_box := hOsurf_cl_UnE.trans inter_subset_left
  have hOsurf_cl_disj_E : Disjoint (Φ '' closure O_surf) E_all := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hE
    exact (hOsurf_cl_UnE hz).2.2 hE
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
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
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := by
    intro o
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩))))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := by
    intro o
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩))))))
    linarith [hδg_pos o]
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub hKextc_cpt hKextc_sub hGc using fun o : r.Outlet =>
    hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert (ρ_tube0 / 2) (insert ρ_Os (insert ρ_side (insert ρ_sep_E (insert (4 * (1 - η_c / 8))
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
    · exact hρsE_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, K_ext, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    isCompact_iUnion hKextc_cpt,
    iUnion_mono hKextc_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_eta : ρ_base < η / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_sE : ρ_base < ρ_sep_E := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := by
    intro o; refine lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ ?_)
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := by
    intro o; refine lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ ?_)
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := by
    intro o; refine lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ ?_)
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := by
    intro o; refine lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ ?_)
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩))))))))))
  obtain ⟨e, S, hG, hS_W, hS_tube, hS_twoZone, _, hS_torNorm, hS_basis, hS_torus, _, hS_base⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hS_disj_E : Disjoint S.toThickened.thickening E_all := by
    rw [Set.disjoint_left]; intro y hyS hE
    rcases hS_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    have hmem := hSep_E ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩
    exact hmem.2 hE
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
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    intro o; rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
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
  choose G_x hGx_W hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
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
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | hKext | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · exact Set.disjoint_left.mp hS_disj_E hy_S
        (mem_iUnion.mpr ⟨outOf x, hEo_sub _ (hKextc_sub _ hKext)⟩)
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
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | hKext | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · have hyE : y ∈ E_caps (outOf x) := hEo_sub _ (hKextc_sub _ hKext)
        rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
        · exact Set.disjoint_left.mp (hUc_disj_E (outOf y_idx) (outOf x) (fun h => hxy (houtOf_inj h.symm)))
            ⟨z₂, hKc_sub _ hz₂, rfl⟩ hyE
        · exact Set.disjoint_left.mp hOsurf_cl_disj_E
            ⟨_, subset_closure (hCol_in_Osurf y_idx p₂ hge₂), rfl⟩ (mem_iUnion.mpr ⟨outOf x, hyE⟩)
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
        y ∈ Φ '' K_c (outOf x) ∨ y ∈ E_caps (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc)
      · rcases hGx_body x y hb with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hE | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hEc_disj_r (outOf x)) hE hr'
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hE | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hEc_disj_sib (outOf x) o' hne') hE ho'
      · exact hCol_avoid_sib x o' p hne' hge ho'
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_caps _ y hj with hK | hE | hcol
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inl j), hE⟩))
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr hcol))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_caps _ y hj with hK | hE | hcol
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inr j), hE⟩))
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr hcol))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_open _ y hj with hK | hKe | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inl j), hKe⟩))
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hp⟩))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_open _ y hj with hK | hKe | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inr j), hKe⟩))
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
      change Φ '' (r.support ∪ ⋃ o, (h o).support) = _
      rw [image_union, image_iUnion]
    have hstage_disj_all : ∀ {b' : FramedDiskBoundary M K} (S' : SmoothModelSurfaceStage4D b'),
        S'.toThickened.thickening ⊆ S.toThickened.thickening →
        Disjoint S'.toThickened.thickening (Φ '' r.surface.image) →
        (∀ (p : ScaledDisk) (_hp : p ∈ r.surface.sites.sites) (f : TorusFactor) (z : ℂ),
          1 - ρ_tube0 < ‖z‖ → ‖z‖ ≤ 1 →
          Φ (r.surface.chart (r.surface.sites.outletChart p f 1 (z, 0))) ∉ S'.toThickened.thickening) →
        Disjoint S'.toThickened.thickening (Φ '' (Tower.attach r h).support) := by
      intro _ S' hsub hdisj_r hdisj_ex
      rw [hsupp_eq]
      refine Disjoint.union_right (hr_supp_eq ▸ hdisj_r) (disjoint_iUnion_right.mpr fun o => ?_)
      rw [Set.disjoint_left]; rintro y hyS ⟨zb, hzb, rfl⟩
      rcases hKho_split o zb hzb with hzK | ⟨zc, hlo, hhi, rfl⟩
      · exact Set.disjoint_left.mp (hS_disj_Kho o) (hsub hyS) ⟨zb, hzK, rfl⟩
      · have hg0 : (h o).attachingBoundary.chart (zc, 0) =
            r.surface.chart (r.surface.sites.outletChart o.1.1.1 o.1.2 1 (zc, 0)) := by
          rw [hδz_eq o zc (by linarith [min_le_left (δ_z o) (ρ_tube0 / 2)]) hhi, hOutChart_eq o]; rfl
        rw [hg0] at hyS
        exact hdisj_ex o.1.1.1 o.1.1.2 o.1.2 zc (by linarith [min_le_right (δ_z o) (ρ_tube0 / 2)]) hhi hyS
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
        · rw [← he]; exact (hGx_avoid (Sum.inl j) hαA0 hαA hρs0 hρA).1
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubA
      · by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inr j) hαB0 hαB hρs0 hρB).1
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubB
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
    refine ⟨?_, fun _ => ?_⟩
    · refine Disjoint.mono_left (hcarrier_union _) (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
      · exact hstage_disj_all _ (S.subStage_thickening_subset hα200 hρs0 hρ32) hst.1.1 hst.1.2
      · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
      · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2
    · unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier
      dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
      refine Disjoint.mono_left (hcarrier_union _) (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
      · exact hstage_disj_all _
          (S.rotNegPiDivTwo.subStage_thickening_subset hα200 hρs0 hρ32) hst.2.1 hst.2.2
      · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
      · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2

end ModeIIInductiveStep

/-! ## Section 3 — Mode-II Top `extCollar` Step (`FPlusModeIIPolarLiftCoreSpec → extCollar`) -/

section ModeIIExtCollarStep

set_option maxHeartbeats 2800000 in
/-- **Mode-II `extCollar` Core-Avoiding Lift (`d → d + 1`)**:
Top-stage upgrade of `p1bStep3_uniDrv_modeII_lift_step` using
`p1bStep3A_oaiStage_to_smoothModelSurface_extCollar`, producing `G : SmoothModelGrope4D b (d + 1)`
with exact `extPolarCollarMap` outer collar, `capsCarrier ⊆ Φ '' K_body ∪ ⋃ o, E_caps o`,
`openCapsCarrier ⊆ Φ '' K_body ∪ K_ext`, and
`((G.shrinkOuterCollar c).1.subGropeRot β ρ).1.carrier` **100% disjoint** from
**FULL `Φ '' (Tower.attach r h).support`**! -/
theorem p1bStep3_uniDrv_modeII_lift_extCollar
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
    (E_caps E_open : r.Outlet → Set M)
    (hEc_cl : ∀ o : r.Outlet, IsClosed (E_caps o))
    (hEo_sub : ∀ o : r.Outlet, E_open o ⊆ E_caps o)
    (hEc_disj_r : ∀ o : r.Outlet, Disjoint (E_caps o) (Φ '' r.support))
    (hEc_disj_sib : ∀ o o' : r.Outlet, o ≠ o' → Disjoint (E_caps o) (Φ '' (h o').support))
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      FPlusModeIIPolarLiftCoreSpec (K := K) d (h o) W U_c Φ (E_caps o) (E_open o))
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
      IsCompact K_ext ∧ K_ext ⊆ ⋃ o : r.Outlet, E_open o ∧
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
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ Φ '' K_body ∪ ⋃ o : r.Outlet, E_caps o ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound (d + 1))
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
  let E_all : Set M := ⋃ o : r.Outlet, E_caps o
  have hEall_cl : IsClosed E_all := isClosed_iUnion_of_finite hEc_cl
  have hEall_disj_r : Disjoint E_all (Φ '' r.surface.image) :=
    disjoint_iUnion_left.mpr fun o => hr_supp_eq ▸ hEc_disj_r o
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  let E_sib (o : r.Outlet) : Set M := ⋃ (o' : r.Outlet) (_ : o' ≠ o), E_caps o'
  have hEsib_cl : ∀ o : r.Outlet, IsClosed (E_sib o) := fun o =>
    isClosed_iUnion_of_finite fun o' => isClosed_iUnion_of_finite fun _ => hEc_cl o'
  let U_c (o : r.Outlet) : Set complexTwoSpace := U_c0 o ∩ Φ ⁻¹' (E_sib o)ᶜ
  have hUc_o : ∀ o : r.Outlet, IsOpen (U_c o) := fun o =>
    (hΦ_cd.continuousOn.mono ((hUc0_sub o).trans hUbox_W)).isOpen_inter_preimage
      (hUc0_o o) (hEsib_cl o).isOpen_compl
  have hUc_sub0 : ∀ o : r.Outlet, U_c o ⊆ U_c0 o := fun _ => inter_subset_left
  have hUc_sub : ∀ o : r.Outlet, U_c o ⊆ U_box := fun o => (hUc_sub0 o).trans (hUc0_sub o)
  have hUc_int : ∀ o : r.Outlet, (h o).interiorSupport ⊆ U_c o := by
    intro o x hx
    refine ⟨hUc0_int o hx, ?_⟩
    intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨o', hne', hE⟩
    exact Set.disjoint_left.mp (hEc_disj_sib o' o hne') hE ⟨x, hx.1, rfl⟩
  have hUc_disj : ∀ o : r.Outlet, Disjoint (U_c o) r.support := fun o =>
    (hUc0_disj o).mono_left (hUc_sub0 o)
  have hUc_pw : Pairwise (fun o₁ o₂ => Disjoint (U_c o₁) (U_c o₂)) := fun o₁ o₂ hne' =>
    (hUc0_pw hne').mono (hUc_sub0 o₁) (hUc_sub0 o₂)
  have hUc_side : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → ∀ (t : twoTorus) (w : ℂ),
      t ∈ puncturedTorus → ‖w‖ ≤ ρ_side →
      (o₂.1.2 = .first → 0 < w.re) → (o₂.1.2 = .second → w.re < 0) →
      r.surface.chart (r.surface.sites.torusInclusion o₂.1.1.1 t, w) ∉ U_c o₁ :=
    fun o₁ o₂ hne' t w ht hw hp hn hm => hUc0_side o₁ o₂ hne' t w ht hw hp hn hm.1
  have hUc_disj_E : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (Φ '' U_c o₁) (E_caps o₂) := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hE
    exact hx.2 (mem_iUnion₂.mpr ⟨o₂, hne'.symm, hE⟩)
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸ ((r.tips o').trans r.nostrict))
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
  obtain ⟨e_r, U_surf, ρ_surf, ρ_tube, he_eq, hsurf_sub, htube_sub, hρsurf_pos, hρtube_pos, h2ρ_le, hSurf⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
      hr_W hW_K hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    p1bStep3_uniDrv_fullSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  let W_nE : Set complexTwoSpace := W ∩ Φ ⁻¹' E_allᶜ
  have hWnE_o : IsOpen W_nE := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hEall_cl.isOpen_compl
  obtain ⟨ρ_sep_E, hρsE_pos, hSep_E⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hWnE_o (by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr_W ⟨s, hs, rfl⟩, Set.disjoint_right.mp hEall_disj_r ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩)
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_UnE : K_s0 ⊆ U_box ∩ W_nE := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)),
      hr_W ⟨s, hKs_sub hs, rfl⟩, Set.disjoint_right.mp hEall_disj_r ⟨_, ⟨s, hKs_sub hs, rfl⟩, rfl⟩⟩
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_UnE⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt (hUbox_o.inter hWnE_o) hKs0_sub_UnE
  have hOsurf_cl_sub : closure O_surf ⊆ U_box := hOsurf_cl_UnE.trans inter_subset_left
  have hOsurf_cl_disj_E : Disjoint (Φ '' closure O_surf) E_all := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hE
    exact (hOsurf_cl_UnE hz).2.2 hE
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (4 * ρ_Os)
      (insert (4 * ρ_side)
        ((Finset.univ.image fun o : r.Outlet => η_max_c o / 2) ∪
         (Finset.univ.image fun o : r.Outlet => δ_germ o / 2)))))
  let η_c : ℝ := S_η.min' (Finset.insert_nonempty _ _)
  have hηc0 : 0 < η_c := by
    dsimp only [η_c]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · norm_num
    · positivity
    · positivity
    · positivity
    · linarith [hηc_pos o]
    · linarith [hδg_pos o]
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := by
    intro o
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := by
    intro o
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))
    linarith [hδg_pos o]
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub hKextc_cpt hKextc_sub hGc using fun o : r.Outlet =>
    hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert ρ_Os (insert ρ_side (insert ρ_sep_E (insert (4 * (1 - η_c / 8))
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
    · exact hρsE_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, K_ext, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    isCompact_iUnion hKextc_cpt,
    iUnion_mono hKextc_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_sE : ρ_base < ρ_sep_E := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := by
    intro o; refine lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ ?_)
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩)))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := by
    intro o; refine lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ ?_)
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := by
    intro o; refine lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ ?_)
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := by
    intro o; refine lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ ?_)
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩)))))))))
  obtain ⟨g, e, S, hG, hS_W, hS_tube, hS_twoZone, hS_torNorm, hS_basis, _,
      ⟨η_col, hηcol0, hηcol_le, hS_col⟩, hS_base, hS_tor⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hS_disj_E : Disjoint S.toThickened.thickening E_all := by
    rw [Set.disjoint_left]; intro y hyS hE
    rcases hS_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    have hmem := hSep_E ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩
    exact hmem.2 hE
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
      (r.outletCircle o).chart = r.surface.chart ∘ r.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    intro o; rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq, r.freeFactorUntwisted o.1 o.2]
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
  choose G_x hGx_W hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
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
    refine ⟨hgerm_eq, ?_, by linarith, by linarith, by linarith,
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
    obtain ⟨heq, ht, _, hOs, _, _, _, _⟩ := hCol_props x p hge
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
    obtain ⟨heq₁, ht₁, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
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
    obtain ⟨heq₂, ht₂, hside₂, _, _, hpos₂, hneg₂, _⟩ := hCol_props x₂ p₂ hge₂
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
        obtain ⟨heq, ht, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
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
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | hKext | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · exact Set.disjoint_left.mp hS_disj_E hy_S
        (mem_iUnion.mpr ⟨outOf x, hEo_sub _ (hKextc_sub _ hKext)⟩)
    · obtain ⟨heq, ht, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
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
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | hKext | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · have hyE : y ∈ E_caps (outOf x) := hEo_sub _ (hKextc_sub _ hKext)
        rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
        · exact Set.disjoint_left.mp (hUc_disj_E (outOf y_idx) (outOf x) (fun h => hxy (houtOf_inj h.symm)))
            ⟨z₂, hKc_sub _ hz₂, rfl⟩ hyE
        · exact Set.disjoint_left.mp hOsurf_cl_disj_E
            ⟨_, subset_closure (hCol_in_Osurf y_idx p₂ hge₂), rfl⟩ (mem_iUnion.mpr ⟨outOf x, hyE⟩)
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
    obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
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
      obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hCol_props x p hge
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
        y ∈ Φ '' K_c (outOf x) ∨ y ∈ E_caps (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc)
      · rcases hGx_body x y hb with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hE | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hEc_disj_r (outOf x)) hE hr'
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hE | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hEc_disj_sib (outOf x) o' hne') hE ho'
      · exact hCol_avoid_sib x o' p hne' hge ho'
  refine ⟨G, η_col, hηcol0, hηcol_le, hS_col, ?_, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_caps _ y hj with hK | hE | hcol
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hE⟩)
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr hcol))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_caps _ y hj with hK | hE | hcol
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hE⟩)
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr hcol))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_open _ y hj with hK | hKe | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hKe⟩)
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hp⟩))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_open _ y hj with hK | hKe | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hKe⟩)
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr ⟨p, hge, hp⟩))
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
    obtain ⟨hScut_base_rel, hScut_tor_eq, hScut_sub_S⟩ := p1bStep3A_shrinkOuterCollar_stage_props G hc0 hc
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
          G_cut.stage.torusMap j z = Φ (r.surface.chart (r.surface.sites.torusInclusion s_t.1 t, w)) := by
      intro j z hz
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
        · rw [← he]; exact (hGx_avoid (Sum.inl j) hβA0 hβA hρs0 hρA).1
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubA
      · by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inr j) hβB0 hβB hρs0 hρB).1
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubB
    refine Disjoint.mono_left (p1bStep3A_shrinkOuterCollar_subGropeRot_carrier G hc0 hc hβ hρs0 hρ32)
      (Disjoint.union_left (Disjoint.union_left hstage_disj ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2

end ModeIIExtCollarStep

/-! ## Section 4 — Height-4 Grope Contraction to Balanced Smooth Cap (`4 → 2 → 0`) -/

section Height4BalancedContract

set_option maxHeartbeats 1600000 in
/-- **Height-4 Grope Contraction to Balanced Self-Transverse Smooth Cap**:
Contracts any height-4 `G : SmoothModelGrope4D b 4` with `G.carrier \ range b.map ⊆ U_open \ Z_avoid`
first to height 2 via `asymmetricContractGrope` on every Stage-3 child inside `(U_open \ Z_avoid) \ B_12`,
then to a single balanced, self-transverse, finite-DP, triple-free `Δ : SmoothCap4D b` via
`p1bStep3_height2_family_balanced_contract`, matching `G.stage.baseMap` near the boundary and
keeping `Δ.openInt ⊆ U_open \ Z_avoid`! -/
theorem p1bStep3_uniDrv_contract_height4_to_balanced_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 4)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (Z_avoid : Set M) (hZ_cl : IsClosed Z_avoid)
    (hG_UZ : G.carrier \ Set.range b.map ⊆ U_open \ Z_avoid) :
    ∃ (Δ : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        Δ.disc.framing p = G.stage.baseMap (handleToEuc4 p)) ∧
      Δ.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ Z_avoid ∧
      Set.range Δ.disc.framing ⊆ (U_open \ Z_avoid) ∪ Set.range b.map ∧
      (∀ x y : ClosedD2, x ≠ y → Δ.disc.core x = Δ.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D Δ.disc) (discCoreMap4D Δ.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ.disc.core p.1 = Δ.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        Δ.disc.core x = Δ.disc.core y → Δ.disc.core x ≠ Δ.disc.core z) ∧
      discSelfInterSignSum orient Δ.disc = 0 := by
  classical
  let B_12 : Set M :=
    G.stage.toThickened.thickening ∪
    (⋃ j : Fin G.stage.toThickened.genus, (G.childA j).stage.toThickened.thickening) ∪
    (⋃ j : Fin G.stage.toThickened.genus, (G.childB j).stage.toThickened.thickening)
  have hB12_cl : IsClosed B_12 :=
    ((G.stage.toThickened.isCompact_thickening.isClosed.union
      (isCompact_iUnion fun j => (G.childA j).stage.toThickened.isCompact_thickening).isClosed).union
      (isCompact_iUnion fun j => (G.childB j).stage.toThickened.isCompact_thickening).isClosed)
  have hB12_sub_body : B_12 ⊆ G.bodyCarrier := by
    refine union_subset (union_subset (subset_union_left.trans subset_union_left)
      (iUnion_subset fun j =>
        ((subset_union_left.trans subset_union_left).trans
          (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j)).trans
          (subset_union_right.trans subset_union_left))) ?_
    refine iUnion_subset fun j =>
      ((subset_union_left.trans subset_union_left).trans
        (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) j)).trans subset_union_right
  have hG_open_disj_B12 : Disjoint G.openCapsCarrier B_12 :=
    (p1bStep3_grope_openCaps_disj_body G).mono_right hB12_sub_body
  let V_s3 : Set M := (U_open \ Z_avoid) \ B_12
  have hVs3_open : IsOpen V_s3 := (hU_open.sdiff hZ_cl).sdiff hB12_cl
  have hVs3_K : Disjoint V_s3 K := hU_K.mono_left (sdiff_subset.trans sdiff_subset)
  have hVs3_disj_B12 : Disjoint V_s3 B_12 := disjoint_sdiff_self_left
  -- Helper: contract any height-3 child `H` (Stage-2 of `G`) to height 1, preserving `H.stage`
  -- and keeping open caps disjoint from `B_12` and carrier inside `H.carrier ∪ V_s3`.
  have hContractStage2 : ∀ {b2 : FramedDiskBoundary M K} (H : SmoothModelGrope4D b2 3),
      (H.stage.toThickened.thickening ⊆ B_12) →
      (SmoothModelGrope4D.openCapsCarrier H ⊆ G.openCapsCarrier) →
      (∀ (x : Fin H.stage.toThickened.genus ⊕ Fin H.stage.toThickened.genus),
        let C3 := Sum.elim (fun j' => SmoothModelGrope4D.bodyCarrier (H.childA j'))
                           (fun j' => SmoothModelGrope4D.bodyCarrier (H.childB j')) x
        let b3 := Sum.elim (fun j' => Set.range (H.stage.toThickened.basisA j').map)
                           (fun j' => Set.range (H.stage.toThickened.basisB j').map) x
        C3 \ b3 ⊆ V_s3) →
      ∃ H1 : SmoothModelGrope4D b2 1,
        H1.stage = H.stage ∧
        SmoothModelGrope4D.bodyCarrier H1 = H.stage.toThickened.thickening ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier H1) B_12 ∧
        H1.carrier ⊆ H.carrier ∪ V_s3 := by
    intro b2 H hHs_B12 hHopen_sub hH_s3
    have hHopen_disj_B12 : Disjoint (SmoothModelGrope4D.openCapsCarrier H) B_12 :=
      hG_open_disj_B12.mono_left hHopen_sub
    have hCA_ex : ∀ j' : Fin H.stage.toThickened.genus,
        ∃ CA : SmoothCap4D (H.stage.toThickened.basisA j'),
          Set.range CA.disc.framing ⊆
            SmoothModelGrope4D.bodyCarrier (H.childA j') ∪
            SmoothModelGrope4D.capsCarrier (H.childA j') ∪ V_s3 ∧
          CA.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            (SmoothModelGrope4D.bodyCarrier (H.childA j') \ Set.range (H.stage.toThickened.basisA j').map) ∪
            SmoothModelGrope4D.openCapsCarrier (H.childA j') ∪ V_s3 := by
      intro j'
      exact asymmetricContractGrope (H.childA j') V_s3 hVs3_open (hH_s3 (Sum.inl j')) hVs3_K
    have hCB_ex : ∀ j' : Fin H.stage.toThickened.genus,
        ∃ CB : SmoothCap4D (H.stage.toThickened.basisB j'),
          Set.range CB.disc.framing ⊆
            SmoothModelGrope4D.bodyCarrier (H.childB j') ∪
            SmoothModelGrope4D.capsCarrier (H.childB j') ∪ V_s3 ∧
          CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            (SmoothModelGrope4D.bodyCarrier (H.childB j') \ Set.range (H.stage.toThickened.basisB j').map) ∪
            SmoothModelGrope4D.openCapsCarrier (H.childB j') ∪ V_s3 := by
      intro j'
      exact asymmetricContractGrope (H.childB j') V_s3 hVs3_open (hH_s3 (Sum.inr j')) hVs3_K
    choose CA hCA_rng hCA_open using hCA_ex
    choose CB hCB_rng hCB_open using hCB_ex
    have hOpenA_disj : ∀ j', Disjoint ((CA j').disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) B_12 := by
      intro j'
      refine Disjoint.mono_left (hCA_open j') (Disjoint.union_left (Disjoint.union_left ?_ ?_) hVs3_disj_B12)
      · exact hVs3_disj_B12.mono_left (hH_s3 (Sum.inl j'))
      · exact hHopen_disj_B12.mono_left ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (H.childA l)) j').trans subset_union_left)
    have hOpenB_disj : ∀ j', Disjoint ((CB j').disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) B_12 := by
      intro j'
      refine Disjoint.mono_left (hCB_open j') (Disjoint.union_left (Disjoint.union_left ?_ ?_) hVs3_disj_B12)
      · exact hVs3_disj_B12.mono_left (hH_s3 (Sum.inr j'))
      · exact hHopen_disj_B12.mono_left ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (H.childB l)) j').trans subset_union_right)
    have hCapBdy_inter : ∀ {b3 : FramedDiskBoundary M K} (C : SmoothCap4D b3),
        Set.range b3.map ⊆ H.stage.toThickened.thickening →
        SmoothModelGrope4D.bodyCarrier (h := 0) C ∩ H.stage.toThickened.thickening = Set.range b3.map := by
      intro b3 C hsub
      exact inter_eq_left.mpr hsub
    have hCapBdy_pw : Pairwise (fun x₁ x₂ : Fin H.stage.toThickened.genus ⊕ Fin H.stage.toThickened.genus =>
        Disjoint
          (Sum.elim (fun j' => SmoothModelGrope4D.bodyCarrier (h := 0) (CA j'))
                    (fun j' => SmoothModelGrope4D.bodyCarrier (h := 0) (CB j')) x₁)
          (Sum.elim (fun j' => SmoothModelGrope4D.bodyCarrier (h := 0) (CA j'))
                    (fun j' => SmoothModelGrope4D.bodyCarrier (h := 0) (CB j')) x₂)) := by
      rintro (j₁ | j₁) (j₂ | j₂) hne
      · exact (H.child_body_pw hne).mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (H.childA j₁))
          (SmoothModelGrope4D.bdry_subset_bodyCarrier (H.childA j₂))
      · exact (H.child_body_pw hne).mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (H.childA j₁))
          (SmoothModelGrope4D.bdry_subset_bodyCarrier (H.childB j₂))
      · exact (H.child_body_pw hne).mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (H.childB j₁))
          (SmoothModelGrope4D.bdry_subset_bodyCarrier (H.childA j₂))
      · exact (H.child_body_pw hne).mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (H.childB j₁))
          (SmoothModelGrope4D.bdry_subset_bodyCarrier (H.childB j₂))
    have hBody1_eq : H.stage.toThickened.thickening ∪
        (⋃ j' : Fin H.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (h := 0) (CA j')) ∪
        (⋃ j' : Fin H.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (h := 0) (CB j')) =
        H.stage.toThickened.thickening := by
      refine Subset.antisymm (union_subset (union_subset Subset.rfl ?_) ?_) (subset_union_left.trans subset_union_left)
      · exact iUnion_subset fun j' => H.stage.toThickened.basisA_subset j'
      · exact iUnion_subset fun j' => H.stage.toThickened.basisB_subset j'
    let H1 : SmoothModelGrope4D b2 1 :=
      { stage := H.stage
        childA := CA
        childB := CB
        childA_inter_stage := fun j' => hCapBdy_inter (CA j') (H.stage.toThickened.basisA_subset j')
        childB_inter_stage := fun j' => hCapBdy_inter (CB j') (H.stage.toThickened.basisB_subset j')
        child_body_pw := hCapBdy_pw
        child_openCaps_disj_body := by
          rintro (j' | j')
          · change Disjoint ((CA j').disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) _
            rw [hBody1_eq]; exact (hOpenA_disj j').mono_right hHs_B12
          · change Disjoint ((CB j').disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) _
            rw [hBody1_eq]; exact (hOpenB_disj j').mono_right hHs_B12 }
    refine ⟨H1, rfl, hBody1_eq, ?_, ?_⟩
    · exact Disjoint.union_left (disjoint_iUnion_left.mpr hOpenA_disj) (disjoint_iUnion_left.mpr hOpenB_disj)
    · rintro y (hb | hc)
      · rw [show SmoothModelGrope4D.bodyCarrier H1 = H.stage.toThickened.thickening from hBody1_eq] at hb
        exact Or.inl (Or.inl ((subset_union_left.trans subset_union_left) hb))
      · rcases hc with hA | hB
        · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
          rcases hCA_rng j' hj' with (hb3 | hc3) | hV
          · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', hb3⟩))))
          · exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨j', hc3⟩)))
          · exact Or.inr hV
        · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
          rcases hCB_rng j' hj' with (hb3 | hc3) | hV
          · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', hb3⟩)))
          · exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨j', hc3⟩)))
          · exact Or.inr hV
  -- Check Stage-3 children avoid `B_12` outside their attaching circles and lie in `U_open \ Z_avoid`:
  have hStage3A_in_Vs3 : ∀ (j : Fin G.stage.toThickened.genus)
      (y_idx : Fin (G.childA j).stage.toThickened.genus ⊕ Fin (G.childA j).stage.toThickened.genus),
      let C3 := Sum.elim (fun j' => SmoothModelGrope4D.bodyCarrier ((G.childA j).childA j'))
                         (fun j' => SmoothModelGrope4D.bodyCarrier ((G.childA j).childB j')) y_idx
      let b3 := Sum.elim (fun j' => Set.range ((G.childA j).stage.toThickened.basisA j').map)
                         (fun j' => Set.range ((G.childA j).stage.toThickened.basisB j').map) y_idx
      C3 \ b3 ⊆ V_s3 := by
    intro j y_idx C3 b3 y ⟨hyC, hynb3⟩
    rcases y_idx with j' | j'
    · have hyH : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) :=
        Or.inl (Or.inr (mem_iUnion.mpr ⟨j', hyC⟩))
      have hyG_body : y ∈ G.bodyCarrier :=
        Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyH⟩))
      have hynHst : y ∉ (G.childA j).stage.toThickened.thickening := fun hst =>
        hynb3 (show y ∈ Set.range ((G.childA j).stage.toThickened.basisA j').map from
          ((G.childA j).childA_inter_stage j') ▸ ⟨hyC, hst⟩)
      have hynG_st : y ∉ G.stage.toThickened.thickening := fun hst => by
        have h1 : y ∈ Set.range (G.stage.toThickened.basisA j).map :=
          (G.childA_inter_stage j) ▸ ⟨hyH, hst⟩
        exact hynHst ((G.childA j).stage.toThickened.bdry_subset h1)
      have hyn_b : y ∉ Set.range b.map := fun hb =>
        hynG_st (G.stage.toThickened.bdry_subset hb)
      refine ⟨hG_UZ ⟨Or.inl hyG_body, hyn_b⟩, ?_⟩
      rintro ((hSt | hA) | hB)
      · exact hynG_st hSt
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        by_cases hlj : l = j
        · subst hlj; exact hynHst hl
        · exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inl j ≠ Sum.inl l from fun h => hlj (Sum.inl.inj h).symm))
            hyH ((subset_union_left.trans subset_union_left) hl)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inl j ≠ Sum.inr l from by simp))
          hyH ((subset_union_left.trans subset_union_left) hl)
    · have hyH : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) :=
        Or.inr (mem_iUnion.mpr ⟨j', hyC⟩)
      have hyG_body : y ∈ G.bodyCarrier :=
        Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyH⟩))
      have hynHst : y ∉ (G.childA j).stage.toThickened.thickening := fun hst =>
        hynb3 (show y ∈ Set.range ((G.childA j).stage.toThickened.basisB j').map from
          ((G.childA j).childB_inter_stage j') ▸ ⟨hyC, hst⟩)
      have hynG_st : y ∉ G.stage.toThickened.thickening := fun hst => by
        have h1 : y ∈ Set.range (G.stage.toThickened.basisA j).map :=
          (G.childA_inter_stage j) ▸ ⟨hyH, hst⟩
        exact hynHst ((G.childA j).stage.toThickened.bdry_subset h1)
      have hyn_b : y ∉ Set.range b.map := fun hb =>
        hynG_st (G.stage.toThickened.bdry_subset hb)
      refine ⟨hG_UZ ⟨Or.inl hyG_body, hyn_b⟩, ?_⟩
      rintro ((hSt | hA) | hB)
      · exact hynG_st hSt
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        by_cases hlj : l = j
        · subst hlj; exact hynHst hl
        · exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inl j ≠ Sum.inl l from fun h => hlj (Sum.inl.inj h).symm))
            hyH ((subset_union_left.trans subset_union_left) hl)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inl j ≠ Sum.inr l from by simp))
          hyH ((subset_union_left.trans subset_union_left) hl)
  have hStage3B_in_Vs3 : ∀ (j : Fin G.stage.toThickened.genus)
      (y_idx : Fin (G.childB j).stage.toThickened.genus ⊕ Fin (G.childB j).stage.toThickened.genus),
      let C3 := Sum.elim (fun j' => SmoothModelGrope4D.bodyCarrier ((G.childB j).childA j'))
                         (fun j' => SmoothModelGrope4D.bodyCarrier ((G.childB j).childB j')) y_idx
      let b3 := Sum.elim (fun j' => Set.range ((G.childB j).stage.toThickened.basisA j').map)
                         (fun j' => Set.range ((G.childB j).stage.toThickened.basisB j').map) y_idx
      C3 \ b3 ⊆ V_s3 := by
    intro j y_idx C3 b3 y ⟨hyC, hynb3⟩
    rcases y_idx with j' | j'
    · have hyH : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) :=
        Or.inl (Or.inr (mem_iUnion.mpr ⟨j', hyC⟩))
      have hyG_body : y ∈ G.bodyCarrier :=
        Or.inr (mem_iUnion.mpr ⟨j, hyH⟩)
      have hynHst : y ∉ (G.childB j).stage.toThickened.thickening := fun hst =>
        hynb3 (show y ∈ Set.range ((G.childB j).stage.toThickened.basisA j').map from
          ((G.childB j).childA_inter_stage j') ▸ ⟨hyC, hst⟩)
      have hynG_st : y ∉ G.stage.toThickened.thickening := fun hst => by
        have h1 : y ∈ Set.range (G.stage.toThickened.basisB j).map :=
          (G.childB_inter_stage j) ▸ ⟨hyH, hst⟩
        exact hynHst ((G.childB j).stage.toThickened.bdry_subset h1)
      have hyn_b : y ∉ Set.range b.map := fun hb =>
        hynG_st (G.stage.toThickened.bdry_subset hb)
      refine ⟨hG_UZ ⟨Or.inl hyG_body, hyn_b⟩, ?_⟩
      rintro ((hSt | hA) | hB)
      · exact hynG_st hSt
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inr j ≠ Sum.inl l from by simp))
          hyH ((subset_union_left.trans subset_union_left) hl)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        by_cases hlj : l = j
        · subst hlj; exact hynHst hl
        · exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inr j ≠ Sum.inr l from fun h => hlj (Sum.inr.inj h).symm))
            hyH ((subset_union_left.trans subset_union_left) hl)
    · have hyH : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) :=
        Or.inr (mem_iUnion.mpr ⟨j', hyC⟩)
      have hyG_body : y ∈ G.bodyCarrier :=
        Or.inr (mem_iUnion.mpr ⟨j, hyH⟩)
      have hynHst : y ∉ (G.childB j).stage.toThickened.thickening := fun hst =>
        hynb3 (show y ∈ Set.range ((G.childB j).stage.toThickened.basisB j').map from
          ((G.childB j).childB_inter_stage j') ▸ ⟨hyC, hst⟩)
      have hynG_st : y ∉ G.stage.toThickened.thickening := fun hst => by
        have h1 : y ∈ Set.range (G.stage.toThickened.basisB j).map :=
          (G.childB_inter_stage j) ▸ ⟨hyH, hst⟩
        exact hynHst ((G.childB j).stage.toThickened.bdry_subset h1)
      have hyn_b : y ∉ Set.range b.map := fun hb =>
        hynG_st (G.stage.toThickened.bdry_subset hb)
      refine ⟨hG_UZ ⟨Or.inl hyG_body, hyn_b⟩, ?_⟩
      rintro ((hSt | hA) | hB)
      · exact hynG_st hSt
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inr j ≠ Sum.inl l from by simp))
          hyH ((subset_union_left.trans subset_union_left) hl)
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        by_cases hlj : l = j
        · subst hlj; exact hynHst hl
        · exact Set.disjoint_left.mp (G.child_body_pw (show Sum.inr j ≠ Sum.inr l from fun h => hlj (Sum.inr.inj h).symm))
            hyH ((subset_union_left.trans subset_union_left) hl)
  choose HA hHA_st hHA_body hHA_open hHA_car using fun j : Fin G.stage.toThickened.genus =>
    hContractStage2 (G.childA j)
      ((subset_iUnion (fun l => (G.childA l).stage.toThickened.thickening) j).trans
        (subset_union_right.trans subset_union_left))
      ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G.childA l)) j).trans subset_union_left)
      (hStage3A_in_Vs3 j)
  choose HB hHB_st hHB_body hHB_open hHB_car using fun j : Fin G.stage.toThickened.genus =>
    hContractStage2 (G.childB j)
      ((subset_iUnion (fun l => (G.childB l).stage.toThickened.thickening) j).trans subset_union_right)
      ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G.childB l)) j).trans subset_union_right)
      (hStage3B_in_Vs3 j)
  have hBody2_eq : G.stage.toThickened.thickening ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (HA j)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (HB j)) = B_12 := by
    simp only [B_12, hHA_body, hHB_body]
  let G2 : SmoothModelGrope4D b 2 :=
    { stage := G.stage
      childA := HA
      childB := HB
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (HA j) ∩ G.stage.toThickened.thickening = _
        rw [hHA_body j]
        refine Subset.antisymm ?_
          (subset_inter (G.childA j).stage.toThickened.bdry_subset (G.stage.toThickened.basisA_subset j))
        intro y ⟨hy1, hy2⟩
        exact (G.childA_inter_stage j) ▸ ⟨(subset_union_left.trans subset_union_left) hy1, hy2⟩
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (HB j) ∩ G.stage.toThickened.thickening = _
        rw [hHB_body j]
        refine Subset.antisymm ?_
          (subset_inter (G.childB j).stage.toThickened.bdry_subset (G.stage.toThickened.basisB_subset j))
        intro y ⟨hy1, hy2⟩
        exact (G.childB_inter_stage j) ▸ ⟨(subset_union_left.trans subset_union_left) hy1, hy2⟩
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (HA j₁)) (SmoothModelGrope4D.bodyCarrier (HA j₂))
          rw [hHA_body j₁, hHA_body j₂]
          exact (G.child_body_pw hne).mono (subset_union_left.trans subset_union_left)
            (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (HA j₁)) (SmoothModelGrope4D.bodyCarrier (HB j₂))
          rw [hHA_body j₁, hHB_body j₂]
          exact (G.child_body_pw hne).mono (subset_union_left.trans subset_union_left)
            (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (HB j₁)) (SmoothModelGrope4D.bodyCarrier (HA j₂))
          rw [hHB_body j₁, hHA_body j₂]
          exact (G.child_body_pw hne).mono (subset_union_left.trans subset_union_left)
            (subset_union_left.trans subset_union_left)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (HB j₁)) (SmoothModelGrope4D.bodyCarrier (HB j₂))
          rw [hHB_body j₁, hHB_body j₂]
          exact (G.child_body_pw hne).mono (subset_union_left.trans subset_union_left)
            (subset_union_left.trans subset_union_left)
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (HA j))
            (G.stage.toThickened.thickening ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (HA l)) ∪
              (⋃ l, SmoothModelGrope4D.bodyCarrier (HB l)))
          rw [hBody2_eq]; exact hHA_open j
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (HB j))
            (G.stage.toThickened.thickening ∪ (⋃ l, SmoothModelGrope4D.bodyCarrier (HA l)) ∪
              (⋃ l, SmoothModelGrope4D.bodyCarrier (HB l)))
          rw [hBody2_eq]; exact hHB_open j }
  have hG2_car_sub : G2.carrier ⊆ G.carrier ∪ V_s3 := by
    rintro y (hb | hc)
    · rw [show G2.bodyCarrier = B_12 from hBody2_eq] at hb
      exact Or.inl (Or.inl (hB12_sub_body hb))
    · rcases hc with hA | hB
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        rcases hHA_car j (Or.inr hj) with hG_c | hV
        · rcases hG_c with hb' | hc'
          · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb'⟩))))
          · exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hc'⟩)))
        · exact Or.inr hV
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        rcases hHB_car j (Or.inr hj) with hG_c | hV
        · rcases hG_c with hb' | hc'
          · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb'⟩)))
          · exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hc'⟩)))
        · exact Or.inr hV
  have hG2_UZ : G2.carrier \ Set.range b.map ⊆ U_open \ Z_avoid := by
    rintro y ⟨hy, hynb⟩
    rcases hG2_car_sub hy with hG_y | hV
    · exact hG_UZ ⟨hG_y, hynb⟩
    · exact hV.1
  obtain ⟨Δ_f, r_f, hr_lt, hcol, hopen, hrng, _, htr, hfin, hnt, hbal⟩ :=
    p1bStep3_height2_family_balanced_contract orient (ι := Unit) (fun _ => G2)
      (fun i₁ i₂ hne => (hne (Subsingleton.elim i₁ i₂)).elim)
      (fun _ _ => p1bStep3_grope_openCaps_disj_body G2)
      U_open hU_open hU_K Z_avoid hZ_cl (fun _ => hG2_UZ)
  exact ⟨Δ_f (), r_f (), hr_lt (), hcol (), hopen (), hrng (), htr (), hfin (), hnt (), hbal ()⟩

end Height4BalancedContract

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_fullSupport_split
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_modeII_lift_step
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_modeII_lift_extCollar
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_contract_height4_to_balanced_cap
