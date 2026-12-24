import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_04A_ModeIIStage6CoreAvoid4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_DualPre_01_NormalCompress4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Mode-II Core-Avoiding Tower Lifts (`OAI_SwarmP1BDirect_Step3_FPlus_04B_ModeIITowerLifts4D`)

Upgrades `FPlus_01B` and `RouteB_03C1` from `fplusTowerBody` / Mode I to FULL `Φ '' T.support`
avoidance (including arbitrarily twisted Stage-6 `.first` caps `r₆.cap p`) in Mode II (over
external immersed `.second`-outlet caps):
1. **`fplus_towerSupport_split`**: splits FULL `T.support` (for `.terminal`, `.attach .uncapped`,
   AND `.attach .partiallyCapped`) into compact `K_in ⊆ T.interiorSupport` and outer collar ray
   `{1 - δ < ‖z‖ ≤ 1}` along `T.attachingBoundary.chart (z, 0)`.
2. **`fplus_lift_oaiTower_step_modeII_coreAvoid`**: inductive step `d → d + 1` for
   `FPlusModeIIPolarLiftCoreSpec` with closed external cap carriers `E_caps o ⊇ E_open o`.
3. **`fplus_lift_oaiTower_step_modeII_extCollar_coreAvoid`**: `extCollar` version using compiled
   `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar`, giving both `shrinkOuterCollar.subGropeRot`
   avoidance of ALL `Φ '' (Tower.attach r h).support` AND `Disjoint G_cut.bodyCarrier (range b.map)`.
4. **`fplus_Kproj_disj_towerSupport`**: upgrades `p1bStep3A_Kproj_disj_r3Dual` from `Φ '' r_dual.image`
   to FULL `Φ '' T_dual.support` (for any admissible `T_dual = Tower.attach r_dual h_dual`).
5. Concrete instantiations:
   - **`fplus_lift_stage2_child_modeII_coreAvoid`** (`d = 3` on `dec.h₂ i₁ i₂`),
   - **`fplus_lift_stage1_child_modeII_coreAvoid`** (`d = 4` on `dec.h₁ i₁`),
   - **`fplus_lift_stage2_child_modeII_extCollar_coreAvoid`** (`d = 3`, `extCollar` on `dec.h₂ i₁ i₂`),
   - **`fplus_lift_stage1_child_modeII_extCollar_coreAvoid`** (`d = 4`, `extCollar` on `dec.h₁ i₁`).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Full Tower Support Splitting (`fplus_towerSupport_split`) -/

section TowerSupportSplit

private lemma fplus_stage_surface_split (r : FramedSurface) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ K_s0 : Set complexTwoSpace,
      IsCompact K_s0 ∧ K_s0 ⊆ r.interiorImage ∧
      ∀ x ∈ r.image,
        x ∈ K_s0 ∨ ∃ z : ℂ, 1 - δ < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ x = r.attachingBoundary.chart (z, 0) := by
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.sites
  let η : ℝ := min η₀ δ
  have hη0 : 0 < η := lt_min hη₀_pos hδ0
  have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) hη₀_half
  have hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp, min_le_left η₀ δ]
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ := p1bStep3_oai_surface_innerCore_compact r hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.chart ''
    ((r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  refine ⟨K_s0, hKs0_cpt, ?_, ?_⟩
  · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨⟨s, hKs_sub hs, rfl⟩, Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    rcases r.sites.mem_surface_iff.mp hs with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
    · by_cases hle : ‖z‖ ≤ 1 - η / 8
      · exact Or.inl ⟨(r.sites.planeInclusion z, 0),
          ⟨Or.inl ⟨z, ⟨hz, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩, rfl⟩
      · have hgt : 1 - δ < ‖z‖ := by
          have : η ≤ δ := min_le_right _ _
          linarith [not_le.mp hle]
        exact Or.inr ⟨z, hgt, mem_closedUnitDisk_iff.mp hz.1, rfl⟩
    · exact Or.inl ⟨(r.sites.torusInclusion p t, 0),
        ⟨Or.inr (mem_iUnion₂.mpr ⟨p, hp, t, ht, rfl⟩), rfl⟩, rfl⟩

/-- **Full Tower Support Splitting (`fplus_towerSupport_split`)**:
For ANY admissible `T : Tower` (including `.partiallyCapped` stages with arbitrarily twisted
`.first` caps `r.cap p`!) and `δ > 0`, splits ALL of `T.support` into a compact `K_in ⊆ T.interiorSupport`
and the attaching collar ray `{1 - δ < ‖z‖ ≤ 1}` along `T.attachingBoundary.chart (z, 0)`. -/
theorem fplus_towerSupport_split {T : Tower} (hadm : T.Admissible) {δ : ℝ} (hδ0 : 0 < δ) :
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
      obtain ⟨K_s0, hKs0_cpt, hKs0_int, hKs0_split⟩ := fplus_stage_surface_split r.surface hδ0
      have _ : Finite r.Outlet := inferInstance
      have hChild_sub_int : ∀ o : r.Outlet, (h o).support ⊆ (Tower.attach r h).interiorSupport := by
        intro o x hx
        refine ⟨Tower.child_subset h o hx, fun hb => ?_⟩
        have hr : x ∈ r.support := subset_union_left (r.surface.attachingBoundary_subset_image hb)
        have hc : x ∈ (h o).attachingBoundary.support := (hadm.contact o) ▸ ⟨hr, hx⟩
        rw [(hadm.entry o).framedCircle_image_eq] at hc
        exact (r.surface.outgoingBoundary_subset_interior o.1 hc).2 hb
      cases m with
      | uncapped =>
          let K_in : Set complexTwoSpace := K_s0 ∪ ⋃ o : r.Outlet, (h o).support
          refine ⟨K_in, hKs0_cpt.union (isCompact_iUnion fun o => (h o).compact_support),
            union_subset (fun _ hx => Tower.stageInterior_subset h (Or.inl (hKs0_int hx)))
              (iUnion_subset hChild_sub_int), fun x hx => ?_⟩
          rcases hx with (hr | ⟨hEq, _⟩) | hc
          · rcases hKs0_split x hr with hK | hray
            · exact Or.inl (Or.inl hK)
            · exact Or.inr hray
          · cases hEq
          · rcases mem_iUnion.mp hc with ⟨o, ho⟩
            exact Or.inl (Or.inr (mem_iUnion.mpr ⟨o, ho⟩))
      | partiallyCapped =>
          let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
          let K_caps : Set complexTwoSpace := ⋃ p : r.surface.sites.sites, (r.cap p.1).image
          have hKcaps_cpt : IsCompact K_caps :=
            isCompact_iUnion fun p => (r.cap p.1).isCompact_image
          have hKcaps_int : K_caps ⊆ (Tower.attach r h).interiorSupport := by
            intro x hx
            rcases mem_iUnion.mp hx with ⟨p, hxp⟩
            have hxr : x ∈ r.support := by
              rw [r.support_eq_caps_union rfl]
              exact Or.inr (mem_iUnion₂.mpr ⟨p.1, p.2, hxp⟩)
            refine ⟨Tower.stage h hxr, fun hb => ?_⟩
            by_cases hint : x ∈ (r.cap p.1).interiorImage
            · exact Set.disjoint_left.mp (r.disjointFromSurface rfl p.1 p.2)
                (r.surface.attachingBoundary_subset_image hb) hint
            · have hcb : x ∈ (r.cap p.1).attachingBoundary.support := by
                by_contra hnb; exact hint ⟨hxp, hnb⟩
              rw [(r.boundaryMatches rfl p).framedCircle_image_eq] at hcb
              exact (r.surface.outgoingBoundary_subset_interior (p, .first) hcb).2 hb
          let K_in : Set complexTwoSpace := K_s0 ∪ K_caps ∪ ⋃ o : r.Outlet, (h o).support
          refine ⟨K_in, (hKs0_cpt.union hKcaps_cpt).union (isCompact_iUnion fun o => (h o).compact_support),
            union_subset (union_subset (fun _ hx => Tower.stageInterior_subset h (Or.inl (hKs0_int hx)))
              hKcaps_int) (iUnion_subset hChild_sub_int), fun x hx => ?_⟩
          rcases hx with hr | hc
          · rw [r.support_eq_caps_union rfl] at hr
            rcases hr with hs | hcap
            · rcases hKs0_split x hs with hK | hray
              · exact Or.inl (Or.inl (Or.inl hK))
              · exact Or.inr hray
            · rcases mem_iUnion₂.mp hcap with ⟨p, hp, hxp⟩
              exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩)))
          · rcases mem_iUnion.mp hc with ⟨o, ho⟩
            exact Or.inl (Or.inr (mem_iUnion.mpr ⟨o, ho⟩))

end TowerSupportSplit

/-! ## Section 2 — Mode-II Core-Avoiding Inductive Step (`fplus_lift_oaiTower_step_modeII_coreAvoid`) -/

section ModeIICoreAvoidStep

set_option maxHeartbeats 2400000 in
/-- **Mode-II Core-Avoiding Inductive Step (`d → d + 1`)**:
Upgrades `fplus_lift_oaiTower_step_coreAvoid` to `FPlusModeIIPolarLiftCoreSpec`, carrying closed
external cap carriers `E_caps o ⊇ E_open o` and certifying FULL `Φ '' (Tower.attach r h).support`
avoidance under BOTH `G.subGrope` and `G.subGropeRot`! -/
theorem fplus_lift_oaiTower_step_modeII_coreAvoid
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
    (hEc_cl : ∀ o, IsClosed (E_caps o))
    (hEo_sub : ∀ o, E_open o ⊆ E_caps o)
    (hEc_surf : ∀ o, Disjoint (E_caps o) (Φ '' r.surface.image))
    (hEc_sib : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' (h o').support))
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
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  -- Shrink each child box to avoid all other children's closed external cap carriers `E_caps o`.
  let U_c : r.Outlet → Set complexTwoSpace := fun o' =>
    U_c0 o' ∩ (W ∩ Φ ⁻¹' (⋃ o : {o : r.Outlet // o ≠ o'}, E_caps o.1)ᶜ)
  have hUc_o : ∀ o', IsOpen (U_c o') := fun o' =>
    (hUc0_o o').inter (hΦ_cd.continuousOn.isOpen_inter_preimage hWo
      (isClosed_iUnion_of_finite fun (o : {o : r.Outlet // o ≠ o'}) => hEc_cl o.1).isOpen_compl)
  have hUc_sub : ∀ o', U_c o' ⊆ U_box := fun o' => inter_subset_left.trans (hUc0_sub o')
  have hUc_int : ∀ o', (h o').interiorSupport ⊆ U_c o' := fun o' x hx => by
    refine ⟨hUc0_int o' hx, hT_W (Tower.child_subset h o' ((h o').nostrict hx)), ?_⟩
    intro hmem; rcases mem_iUnion.mp hmem with ⟨⟨o, hne'⟩, ho⟩
    exact Set.disjoint_left.mp (hEc_sib o o' hne') ho ⟨x, (h o').nostrict hx, rfl⟩
  have hUc_disj : ∀ o', Disjoint (U_c o') r.support := fun o' =>
    (hUc0_disj o').mono_left inter_subset_left
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_pw : Pairwise (fun o₁ o₂ => Disjoint (U_c o₁) (U_c o₂)) :=
    fun _ _ hne' => (hUc0_pw hne').mono inter_subset_left inter_subset_left
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  have hEc_disj_Uc : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' U_c o') := by
    intro o o' hne'; rw [Set.disjoint_right]
    rintro _ ⟨x, hx, rfl⟩ hmem
    exact hx.2.2 (mem_iUnion.mpr ⟨⟨o, hne'⟩, hmem⟩)
  -- Separate ALL external caps `⋃ o, E_caps o` from `r.surface` BEFORE choosing `η_c`.
  have hEc_open : IsOpen (W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo (isClosed_iUnion_of_finite hEc_cl).isOpen_compl
  have hEc_surf_sub : r.surface.chart '' (r.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hr_W ⟨s, hs, rfl⟩, fun hmem => ?_⟩
    rcases mem_iUnion.mp hmem with ⟨o, ho⟩
    exact Set.disjoint_left.mp (hEc_surf o) ho ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨ρ_ec, hρec_pos, hρec_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hEc_open hEc_surf_sub
  have hEc_disj_tube : ∀ o : r.Outlet,
      Disjoint (E_caps o) (Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec)))) := by
    intro o; rw [Set.disjoint_right]
    rintro _ ⟨_, hx, rfl⟩ hm
    exact (hρec_sub hx).2 (mem_iUnion.mpr ⟨o, hm⟩)
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    fplus_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube0 / 2))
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
      (insert (4 * ρ_side) (insert (4 * ρ_ec)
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
  have hηc_4 : η_c ≤ 1 / 4 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube : η_c ≤ ρ_tube / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_tube0 : η_c ≤ ρ_tube0 / 2 := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_ec : η_c ≤ 4 * ρ_ec := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))))
    linarith [hδg_pos o]
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub hKextc_cpt hKextc_sub hGc using
    fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert (ρ_tube0 / 2) (insert ρ_Os (insert ρ_side (insert ρ_ec (insert (4 * (1 - η_c / 8))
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
    · exact hρec_pos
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
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_eta : ρ_base < η / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube0 : ρ_base < ρ_tube0 / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_ec : ρ_base < ρ_ec := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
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
  obtain ⟨e, S, hG, hS_W, hS_tube, hS_twoZone, _, hS_torNorm, hS_basis, hS_torus, _, hS_base⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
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
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_Os ∧ ‖w‖ ≤ 2 * ρ_ec ∧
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
  have hCol_in_ecTube : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∈
        Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec))) := by
    intro x p hge
    obtain ⟨heq, ht, _, _, hec, _, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact ⟨_, ⟨_, ⟨r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht,
      mem_closedBall_zero_iff.mpr hec⟩, rfl⟩, rfl⟩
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
    exact hUc0_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy.1)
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
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | hyExt | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · have hsub : Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ⊆
          Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec))) :=
        image_mono (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith))))
      exact Set.disjoint_left.mp (hEc_disj_tube (outOf x)) (hEo_sub _ (hKextc_sub _ hyExt)) (hsub (hS_tube hy_S))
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
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | hyExt | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
        · exact Set.disjoint_left.mp (hEc_disj_Uc (outOf x) (outOf y_idx) (fun h => hxy (houtOf_inj h)))
            (hEo_sub _ (hKextc_sub _ hyExt)) ⟨z₂, hKc_sub _ hz₂, rfl⟩
        · exact Set.disjoint_left.mp (hEc_disj_tube (outOf x)) (hEo_sub _ (hKextc_sub _ hyExt))
            (hCol_in_ecTube y_idx p₂ hge₂)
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
        y ∈ Φ '' K_c (outOf x) ∨ y ∈ E_caps (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc)
      · rcases hGx_body x y hb with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hEc | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hEc_surf (outOf x)) hEc (hr_supp_eq ▸ hr')
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hEc | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hEc_sib (outOf x) o' hne') hEc ho'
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
      rcases hGx_caps (Sum.inl j) y hj with hK | hEc | hCol
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inl j), hEc⟩))
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr hCol))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_caps (Sum.inr j) y hj with hK | hEc | hCol
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inr j), hEc⟩))
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr hCol))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_open (Sum.inl j) y hj with hK | hKe | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf (Sum.inl j), hKe⟩))
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hp⟩))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_open (Sum.inr j) y hj with hK | hKe | ⟨p, hge, _, hp⟩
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

end ModeIICoreAvoidStep

/-! ## Section 3 — `extCollar` Mode-II Core-Avoiding Step & `K_proj` Disjointness -/

section ExtCollarModeIIStep

private lemma fplus_shrinkOuterCollar_stage_props
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelGrope4D b (a + 1)) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let G_cut := (G.shrinkOuterCollar hc0 hc).1
    (∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ ‖(q.1 : Euc2)‖ ≤ 1 - c ∧
        G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q)) ∧
    (∀ (j : Fin G.stage.toThickened.genus) (z : Euc4), G_cut.stage.torusMap j z = G.stage.torusMap j z) ∧
    G_cut.stage.toThickened.thickening ⊆ G.stage.toThickened.thickening ∧
    Disjoint G_cut.bodyCarrier (Set.range b.map) := by
  intro G_cut
  have hbase : ∀ p : StandardHandle, p ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos →
      ∃ q : StandardHandle, q ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos ∧
        q.2 = p.2 ∧ ‖(q.1 : Euc2)‖ ≤ 1 - c ∧
        G_cut.stage.baseMap (handleToEuc4 p) = G.stage.baseMap (handleToEuc4 q) := by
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
    exact ⟨q_h, hq_pb, rfl, by change ‖(euc4ToEuc2Prod (collarShrink4D c (handleToEuc4 p))).1‖ ≤ 1 - c; linarith,
      hcs.trans (hq_eq ▸ rfl)⟩
  have hsub : G_cut.stage.toThickened.thickening ⊆ G.stage.toThickened.thickening := by
    rintro y (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT)
    · obtain ⟨q, hq, _, _, hEq⟩ := hbase p hp
      rw [G.stage.thickening_eq]; left
      exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, hEq.symm⟩
    · rw [G.stage.thickening_eq]; exact Or.inr hyT
  have hdisj_b : Disjoint G_cut.bodyCarrier (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro y ((hyS | hyA) | hyB) ⟨p_b, hpb⟩
    · rcases hyS with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyT
      · obtain ⟨q, hq, _, hq_le, hEq⟩ := hbase p hp
        have hpb_eq : G.stage.baseMap (handleToEuc4 q) = G.stage.baseMap (handleToEuc4 p_b.1) :=
          hEq.symm.trans (hpb.symm.trans (G.stage.agrees_b p_b).symm)
        have hpb_mem : p_b.1 ∈ puncturedDiscBase G.stage.toThickened.genus G.stage.genus_pos := by
          intro j; by_contra hlt; push Not at hlt
          have := punctureBall_norm_lt_quarter G.stage.genus_pos j hlt.le
          have := mem_sphere_zero_iff_norm.mp p_b.2
          linarith
        have hq_eq_pb : handleToEuc4 q = handleToEuc4 p_b.1 :=
          G.stage.injOn_base ⟨q, hq, rfl⟩ ⟨p_b.1, hpb_mem, rfl⟩ hpb_eq
        have h1 : q = p_b.1 := isEmbedding_handleToEuc4.injective hq_eq_pb
        have hnorm1 : ‖(p_b.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p_b.2
        rw [h1] at hq_le; linarith
      · rcases mem_iUnion.mp hyT with ⟨j, hj⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) hj ⟨p_b, hpb⟩
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      have hmem_inter : y ∈ SmoothModelGrope4D.bodyCarrier (G.childA j) ∩ G.stage.toThickened.thickening :=
        ⟨hj, G.stage.toThickened.bdry_subset ⟨p_b, hpb⟩⟩
      rw [G.childA_inter_stage j] at hmem_inter
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j)
        (G.stage.basisA_subset_bdry j hmem_inter).1 ⟨p_b, hpb⟩
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      have hmem_inter : y ∈ SmoothModelGrope4D.bodyCarrier (G.childB j) ∩ G.stage.toThickened.thickening :=
        ⟨hj, G.stage.toThickened.bdry_subset ⟨p_b, hpb⟩⟩
      rw [G.childB_inter_stage j] at hmem_inter
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j)
        (G.stage.basisB_subset_bdry j hmem_inter).1 ⟨p_b, hpb⟩
  exact ⟨hbase, fun _ _ => rfl, hsub, hdisj_b⟩

private lemma fplus_subGropeRot_carrier_subset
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

private lemma fplus_shrinkOuterCollar_subGropeRot_carrier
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
  fplus_subGropeRot_carrier_subset (G.shrinkOuterCollar hc0 hc).1 hβ hρs0 hρ32

set_option maxHeartbeats 3600000 in
/-- **`extCollar` Mode-II Core-Avoiding Tower Step**:
Exact `extCollar` upgrade of `fplus_lift_oaiTower_step_modeII_coreAvoid` using compiled
`p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` (`RouteB_03A`), proving BOTH
`((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier` avoidance of ALL of
`Φ '' (Tower.attach r h).support` AND exact `extPolarCollarMap` outer-collar agreement! -/
theorem fplus_lift_oaiTower_step_modeII_extCollar_coreAvoid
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
    (hEc_cl : ∀ o, IsClosed (E_caps o))
    (hEo_sub : ∀ o, E_open o ⊆ E_caps o)
    (hEc_surf : ∀ o, Disjoint (E_caps o) (Φ '' r.surface.image))
    (hEc_sib : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' (h o').support))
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
            SmoothModelGrope4D.capsCarrier G ⊆ Φ '' K_body ∪ (⋃ o : r.Outlet, E_caps o) ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
              Disjoint (G.shrinkOuterCollar hc0 hc).1.bodyCarrier (Set.range b.map) ∧
              (G.shrinkOuterCollar hc0 hc).1.bodyCarrier ⊆ G.bodyCarrier) ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ}, β ≠ 0 → ∀ (hβ : |β| ≤ gropeShiftBound (d + 1))
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 (d + 1)))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (Φ '' (Tower.attach r h).support) ∧
              ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier ⊆
                (G.shrinkOuterCollar hc0 hc).1.bodyCarrier ∪ G.capsCarrier) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  have hr_supp_eq : r.support = r.surface.image := by
    ext x; constructor
    · rintro (h1 | ⟨hEq, _⟩); exact h1; cases hEq
    · exact Or.inl
  obtain ⟨U_c0, ρ_side, hρside_pos, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  let U_c : r.Outlet → Set complexTwoSpace := fun o' =>
    U_c0 o' ∩ (W ∩ Φ ⁻¹' (⋃ o : {o : r.Outlet // o ≠ o'}, E_caps o.1)ᶜ)
  have hUc_o : ∀ o', IsOpen (U_c o') := fun o' =>
    (hUc0_o o').inter (hΦ_cd.continuousOn.isOpen_inter_preimage hWo
      (isClosed_iUnion_of_finite fun (o : {o : r.Outlet // o ≠ o'}) => hEc_cl o.1).isOpen_compl)
  have hUc_sub : ∀ o', U_c o' ⊆ U_box := fun o' => inter_subset_left.trans (hUc0_sub o')
  have hUc_int : ∀ o', (h o').interiorSupport ⊆ U_c o' := fun o' x hx => by
    refine ⟨hUc0_int o' hx, hT_W (Tower.child_subset h o' ((h o').nostrict hx)), ?_⟩
    intro hmem; rcases mem_iUnion.mp hmem with ⟨⟨o, hne'⟩, ho⟩
    exact Set.disjoint_left.mp (hEc_sib o o' hne') ho ⟨x, (h o').nostrict hx, rfl⟩
  have hUc_disj : ∀ o', Disjoint (U_c o') r.support := fun o' =>
    (hUc0_disj o').mono_left inter_subset_left
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸
      ((r.tips o').trans r.nostrict))
  have hUc_pw : Pairwise (fun o₁ o₂ => Disjoint (U_c o₁) (U_c o₂)) :=
    fun _ _ hne' => (hUc0_pw hne').mono inter_subset_left inter_subset_left
  have hUc_disj_sib : ∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → Disjoint (U_c o₁) (h o₂).support := by
    intro o₁ o₂ hne'; rw [Set.disjoint_left]; intro x hx1 hx2
    by_cases hb : x ∈ (h o₂).attachingBoundary.support
    · exact Set.disjoint_left.mp (hUc_disj o₁) hx1
        (((hadm.entry o₂).framedCircle_image_eq ▸ (r.tips o₂).trans r.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc_pw hne') hx1 (hUc_int o₂ ⟨hx2, hb⟩)
  have hEc_disj_Uc : ∀ o o', o ≠ o' → Disjoint (E_caps o) (Φ '' U_c o') := by
    intro o o' hne'; rw [Set.disjoint_right]
    rintro _ ⟨x, hx, rfl⟩ hmem
    exact hx.2.2 (mem_iUnion.mpr ⟨⟨o, hne'⟩, hmem⟩)
  have hEc_open : IsOpen (W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ) :=
    hΦ_cd.continuousOn.isOpen_inter_preimage hWo (isClosed_iUnion_of_finite hEc_cl).isOpen_compl
  have hEc_surf_sub : r.surface.chart '' (r.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
      W ∩ Φ ⁻¹' (⋃ o : r.Outlet, E_caps o)ᶜ := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hr_W ⟨s, hs, rfl⟩, fun hmem => ?_⟩
    rcases mem_iUnion.mp hmem with ⟨o, ho⟩
    exact Set.disjoint_left.mp (hEc_surf o) ho ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨ρ_ec, hρec_pos, hρec_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W
      r.surface.sites.isCompact_surface Subset.rfl hEc_open hEc_surf_sub
  have hEc_disj_tube : ∀ o : r.Outlet,
      Disjoint (E_caps o) (Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec)))) := by
    intro o; rw [Set.disjoint_right]
    rintro _ ⟨_, hx, rfl⟩ hm
    exact (hρec_sub hx).2 (mem_iUnion.mpr ⟨o, hm⟩)
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨e_r, U_surf, ρ_surf, ρ_tube, he_eq, hsurf_sub, htube_sub, hρsurf_pos, hρtube_pos, _, hSurf⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
      hr_W hW_K hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    fplus_towerSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube / 2))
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
      (insert (4 * ρ_side) (insert (4 * ρ_ec)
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
  have hηc_Os : η_c ≤ 4 * ρ_Os := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_side : η_c ≤ 4 * ρ_side := Finset.min'_le S_η _ (by simp [S_η])
  have hηc_ec : η_c ≤ 4 * ρ_ec := Finset.min'_le S_η _ (by simp [S_η])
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
  choose ρ_c K_c K_ext_c hρc_pos hKc_cpt hKc_sub hKextc_cpt hKextc_sub hGc using
    fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let K_ext : Set M := ⋃ o : r.Outlet, K_ext_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert ρ_Os (insert ρ_side (insert ρ_ec (insert (4 * (1 - η_c / 8))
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
    · exact hρec_pos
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
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_ec : ρ_base < ρ_ec := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩)))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩)))))))))))
  obtain ⟨g, e, S, hG, hS_W, hS_tube, hS_twoZone, hS_torNorm, hS_basis, _,
      ⟨η_col, hηcol0, hηcol_le, hS_col⟩, hS_base, hS_tor⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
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
      t ∈ puncturedTorus ∧ ‖w‖ ≤ ρ_side ∧ ‖w‖ ≤ 2 * ρ_Os ∧ ‖w‖ ≤ 2 * ρ_ec ∧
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
  have hCol_in_ecTube : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      Φ ((h (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) ∈
        Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec))) := by
    intro x p hge
    obtain ⟨heq, ht, _, _, hec, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact ⟨_, ⟨_, ⟨r.surface.sites.torus_mem_surface (outOf x).1.1.2 _ ht,
      mem_closedBall_zero_iff.mpr hec⟩, rfl⟩, rfl⟩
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
    exact hUc0_side o₁ (outOf x₂) hne' _ _ ht₂ hside₂ hpos₂ hneg₂ (h1 ▸ hy.1)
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
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | hyExt | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · have hsub : Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ⊆
          Φ '' (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_ec))) :=
        image_mono (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith))))
      exact Set.disjoint_left.mp (hEc_disj_tube (outOf x)) (hEo_sub _ (hKextc_sub _ hyExt)) (hsub (hS_tube hy_S))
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
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | hyExt | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, rfl⟩ | ⟨p₂, hge₂, rfl⟩
        · exact Set.disjoint_left.mp (hEc_disj_Uc (outOf x) (outOf y_idx) (fun h => hxy (houtOf_inj h)))
            (hEo_sub _ (hKextc_sub _ hyExt)) ⟨z₂, hKc_sub _ hz₂, rfl⟩
        · exact Set.disjoint_left.mp (hEc_disj_tube (outOf x)) (hEo_sub _ (hKextc_sub _ hyExt))
            (hCol_in_ecTube y_idx p₂ hge₂)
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
        y ∈ Φ '' K_c (outOf x) ∨ y ∈ E_caps (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc)
      · rcases hGx_body x y hb with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2)
      · exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hEc | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hEc_surf (outOf x)) hEc (hr_supp_eq ▸ hr')
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | hEc | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact Set.disjoint_left.mp (hEc_sib (outOf x) o' hne') hEc ho'
      · exact hCol_avoid_sib x o' p hne' hge ho'
  refine ⟨G, η_col, hηcol0, hηcol_le, hS_col, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_caps (Sum.inl j) y hj with hK | hEc | hCol
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hEc⟩)
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr hCol))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_caps (Sum.inr j) y hj with hK | hEc | hCol
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hEc⟩)
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr hCol))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGx_open (Sum.inl j) y hj with hK | hKe | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inl j), hKe⟩)
      · exact Or.inl (hGx_in_K (Sum.inl j) y (Or.inr ⟨p, hge, hp⟩))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGx_open (Sum.inr j) y hj with hK | hKe | ⟨p, hge, _, hp⟩
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inl hK))
      · exact Or.inr (mem_iUnion.mpr ⟨outOf (Sum.inr j), hKe⟩)
      · exact Or.inl (hGx_in_K (Sum.inr j) y (Or.inr ⟨p, hge, hp⟩))
  · intro c hc0 hc
    exact ⟨(fplus_shrinkOuterCollar_stage_props G hc0 hc).2.2.2, (G.shrinkOuterCollar hc0 hc).2.1.trans sdiff_subset⟩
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
    obtain ⟨hScut_base_rel, hScut_tor_eq, hScut_sub_S, _⟩ := fplus_shrinkOuterCollar_stage_props G hc0 hc
    have hScut_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase G_cut.stage.toThickened.genus G_cut.stage.genus_pos →
        ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.surface.sites.planeChartSource ∧
          let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
          q.1 ∈ r.surface.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
          G_cut.stage.baseMap (handleToEuc4 p) = Φ (r.surface.chart (r.surface.sites.thickenedBase q)) := by
      intro p hp
      obtain ⟨q_h, hq_pb, hq_snd, _, hbase_eq⟩ := hScut_base_rel p hp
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
        · rw [← he]; exact (hGx_avoid (Sum.inl j) hβA0 hβA hρs0 hρA).1
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubA
      · by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inr j) hβB0 hβB hρs0 hρB).1
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubB
    refine ⟨Disjoint.mono_left (fplus_shrinkOuterCollar_subGropeRot_carrier G hc0 hc hβ hρs0 hρ32)
      (Disjoint.union_left (Disjoint.union_left hstage_disj ?_) ?_), ?_⟩
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2
    · have hsub_rot := (G_cut.subGropeRot hβ hρs0 hρ32).2
      have hcaps_cut : G_cut.capsCarrier ⊆ G.capsCarrier := ((G.shrinkOuterCollar hc0 hc).2.2.1).subset
      exact union_subset_union hsub_rot.1 (hsub_rot.2.1.trans hcaps_cut)

private lemma fplus_sameBoundaryGerm_zero_eq_raw {f g : ambientSelfMap}
    (hGerm : SameBoundaryGerm f g) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ z : ℂ, 1 - δ < ‖z‖ → ‖z‖ ≤ 1 → f (z, 0) = g (z, 0) := by
  obtain ⟨V, hV_nhd, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp hGerm
  obtain ⟨U, hUo, hA_U, hU_V⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_nhd
  obtain ⟨δ, hδ0, hδ_th⟩ := isCompact_attachingCircle.exists_thickening_subset_open hUo hA_U
  refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun z hlo hhi => hV_eq _ (hU_V (hδ_th (Metric.mem_thickening_iff.mpr ?_)))⟩
  have hz_pos : 0 < ‖z‖ := by linarith [min_le_right (δ / 2) (1 / 2)]
  let z1 : ℂ := ((1 / ‖z‖ : ℝ) : ℂ) * z
  have hz1_norm : ‖z1‖ = 1 := by
    dsimp only [z1]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hz_pos.ne']
  refine ⟨(z1, 0), attachingCircle_iff.mpr ⟨hz1_norm, rfl⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
  have hsub : z - z1 = (((‖z‖ - 1) / ‖z‖ : ℝ) : ℂ) * z := by
    dsimp only [z1]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hz_pos.ne']
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hz_pos,
    div_mul_cancel₀ _ hz_pos.ne', abs_of_nonpos (by linarith)]
  linarith [min_le_left (δ / 2) (1 / 2)]

/-- **Full Dual Tower `K_proj` Disjointness (`fplus_Kproj_disj_towerSupport`)**:
Upgrades `p1bStep3A_Kproj_disj_r3Dual` from `Φ '' r_dual.image` to FULL `Φ '' (Tower.attach r_dual h_dual).support`
(including twisted Stage-6 `.first` caps!), plus `Φ '' r_par.surface.image`! -/
theorem fplus_Kproj_disj_towerSupport
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b₂ : FramedDiskBoundary M K}
    (r_par : FramedSurface) (r_dual : TowerStage .uncapped) (h_dual : r_dual.Outlet → Tower)
    (hadm_dual : (Tower.attach r_dual h_dual).Admissible)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ W)
    {e_r2 : OpenPartialHomeomorph (r_par.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf2 : Set r_par.sites.ambientSurface} {ρ_tube2 : ℝ}
    (he2_eq : ⇑e_r2 = r_par.chart)
    (hsurf2_sub : r_par.sites.surface ⊆ U_surf2)
    (htube2_sub : U_surf2 ×ˢ ball (0 : ℂ) ρ_tube2 ⊆ e_r2.source ∩ r_par.chart ⁻¹' W)
    (p_j : r_par.sites.sites) (f_tgt : TorusFactor)
    (hGerm_dual : SameBoundaryGerm r_dual.surface.attachingBoundary.chart
      (r_par.chart ∘ r_par.sites.outletChart p_j.1 (p1bStep3_swapFactor f_tgt) 1))
    (S₂ : SmoothModelSurfaceStage4D b₂) (j : Fin S₂.toThickened.genus)
    {ρ_tor : ℝ} (hρtor0 : 0 < ρ_tor) (hρtor_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtor_tube : ρ_tor < ρ_tube2)
    (hS2_tor : ∀ z : Euc4, S₂.torusMap j z =
      Φ (r_par.chart (Prod.map (r_par.sites.torusInclusion p_j.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    (hKin_disj : ∀ K_in : Set complexTwoSpace, IsCompact K_in →
      K_in ⊆ (Tower.attach r_dual h_dual).interiorSupport →
      Disjoint (Φ '' K_in) S₂.toThickened.thickening)
    {α ρ : ℝ} (hα0 : 0 < α) (hα16 : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 8) :
    let S₂' : SmoothModelSurfaceStage4D (match f_tgt with | .second => b₂ | .first => b₂.p1bStep3A_negV) :=
      match f_tgt with | .second => S₂ | .first => S₂.p1bStep3A_swapAB
    let j' : Fin S₂'.toThickened.genus := j.cast (by cases f_tgt <;> rfl)
    Disjoint (Φ '' (r_par.image ∪ (Tower.attach r_dual h_dual).support))
      (S₂'.torusMap j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α ρ) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  intro S₂' j'
  obtain ⟨δ_z, hδz_pos, _, hδz_eq⟩ := fplus_sameBoundaryGerm_zero_eq_raw hGerm_dual
  obtain ⟨η_d, hηd_pos, _, hηd_sites⟩ := p1bStep3_sites_exists_eta r_dual.surface.sites
  have hρtube2_pos : 0 < ρ_tube2 := lt_trans hρtor0 hρtor_tube
  let δ : ℝ := min δ_z (min (ρ_tube2 / 2) η_d)
  have hδ0 : 0 < δ := lt_min hδz_pos (lt_min (by positivity) hηd_pos)
  obtain ⟨K_in, hKin_cpt, hKin_int, hKin_split⟩ := fplus_towerSupport_split hadm_dual hδ0
  have hRdual_split : ∀ y ∈ Φ '' r_dual.surface.image,
      y ∉ S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - ρ_tube2 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = Φ (r_par.chart (r_par.sites.outletChart p_j.1 (p1bStep3_swapFactor f_tgt) 1 (z_d, 0))) := by
    rintro y ⟨x, hx, rfl⟩
    rcases hKin_split x (Tower.stage h_dual (Or.inl hx)) with hxK | ⟨z_d, hzd_lo, hzd_hi, rfl⟩
    · exact Or.inl (Set.disjoint_left.mp (hKin_disj K_in hKin_cpt hKin_int) ⟨x, hxK, rfl⟩)
    · refine Or.inr ⟨z_d, by linarith [(min_le_right δ_z (min (ρ_tube2 / 2) η_d)).trans (min_le_left _ _), hρtube2_pos], hzd_hi, ?_⟩
      change Φ (r_dual.surface.attachingBoundary.chart (z_d, 0)) = _
      rw [hδz_eq z_d (by linarith [min_le_left δ_z (min (ρ_tube2 / 2) η_d)]) hzd_hi]; rfl
  have hDisj_rd := p1bStep3A_Kproj_disj_r3Dual r_par r_dual.surface hΦ_inj he2_eq hsurf2_sub htube2_sub
    p_j f_tgt S₂ j hρtor0 hρtor_le hρtor_tube hS2_tor hRdual_split hα0 hα16 hρ0 hρ
  dsimp only at hDisj_rd
  have hKproj_mem : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      S₂'.torusMap j' (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) ∈ S₂.toThickened.thickening ∧
      ∃ t_w : twoTorus, t_w ∈ puncturedTorus ∧ ∃ w_c : ℂ, ‖w_c‖ = ρ_tor ∧
        S₂'.torusMap j' (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) =
          Φ (r_par.chart (r_par.sites.torusInclusion p_j.1 t_w, w_c)) := by
    intro z hz1 hz2 hzv
    set u := (euc4ToEuc2Prod z).1; set v := (euc4ToEuc2Prod z).2
    set θ : Euc2 := ‖u‖⁻¹ • u
    set s : ℝ := 2 * (‖u‖ - 1)
    set φ_ang : ℝ := (1 / 8 : ℝ) * s * (Real.sin α + ρ * v 1)
    set ψ_ang : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * v 0
    have hu_pos : 0 < ‖u‖ := by linarith
    have hθ1 : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    have hφ1 : ‖rotAngle2D φ_ang torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hψ1 : ‖rotAngle2D ψ_ang torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
    have hw_eq := p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D hα0 hα16 hρ0 hρ hz1 hz2 hzv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hzv
    have hφ_small : |φ_ang| < 1 := by
      have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
      have hsum : |Real.sin α + ρ * v 1| ≤ 2 := by
        calc |Real.sin α + ρ * v 1| ≤ |Real.sin α| + |ρ * v 1| := abs_add_le _ _
          _ = |Real.sin α| + ρ * |v 1| := by rw [abs_mul, abs_of_pos hρ0]
          _ ≤ 2 := by
            have := Real.abs_sin_le_one α
            have := (Real.sin_le hα0.le).trans hα16
            nlinarith [abs_nonneg (v 1)]
      dsimp only [φ_ang]; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      nlinarith [abs_nonneg s, abs_nonneg (Real.sin α + ρ * v 1)]
    have hφ_pt : (⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩,
        ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2
      have hcos : 1 / 2 ≤ Real.cos φ_ang := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := φ_ang)
        have hsq : φ_ang ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg φ_ang, hφ_small]
        linarith
      have hx : (rotAngle2D φ_ang torusAntiE0) 0 ≤ -(1 / 2) := by
        rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]; linarith
      have hd : (1 : ℝ) ≤ ‖rotAngle2D φ_ang torusAntiE0 - torusBaseE0‖ ^ 2 := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
        nlinarith [sq_nonneg ((rotAngle2D φ_ang torusAntiE0) 1)]
      nlinarith [sq_nonneg ‖θ - torusBaseE0‖]
    have hw_mpt : torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0) ∈
        modelPuncturedTorus4D :=
      ⟨((⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨rotAngle2D φ_ang torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨rotAngle2D ψ_ang torusBaseE0, mem_closedBall_zero_iff.mpr hψ1.le⟩), ⟨hφ_pt, trivial⟩, rfl⟩
    have hlam0 : 0 < 2 * Real.pi * ρ_tor := by positivity
    have hlam1 : 2 * Real.pi * ρ_tor ≤ 1 := by
      have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hρtor_le (by positivity)
      have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
      linarith
    cases f_tgt
    · have hsw_mpt : p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) ∈ modelPuncturedTorus4D := by
        rw [← p1bStep3A_torusSwapInv_image_modelPuncturedTorus4D]; exact ⟨_, hw_eq ▸ hw_mpt, rfl⟩
      refine ⟨by rw [S₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hsw_mpt, rfl⟩), ?_⟩
      change ∃ t_w, t_w ∈ puncturedTorus ∧ ∃ w_c, ‖w_c‖ = ρ_tor ∧
        S₂.torusMap j (p1bStep3A_torusSwapInv (extRadUnitProj (modelLinkingAnnulus4D α ρ z))) = _
      rw [hw_eq, p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith : ‖rotAngle2D ψ_ang torusBaseE0‖ < 4), hS2_tor]
      have hneg0 : |(-(rotAngle2D ψ_ang torusBaseE0)) 0| < 2 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(rotAngle2D ψ_ang torusBaseE0)) 0)
        rw [norm_neg, hψ1] at this; linarith
      have hneg1 : |(-(rotAngle2D ψ_ang torusBaseE0)) 1| < 2 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (-(rotAngle2D ψ_ang torusBaseE0)) 1)
        rw [norm_neg, hψ1] at this; linarith
      have hpt_w : (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
          (torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)))).1 ∈ puncturedTorus := by
        rcases hsw_mpt with ⟨⟨q, v'⟩, ⟨hq_m, -⟩, hEq_sw⟩
        rw [hw_eq, p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith : ‖rotAngle2D ψ_ang torusBaseE0‖ < 4)] at hEq_sw
        rw [← hEq_sw]; exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq_m v'
      refine ⟨_, hpt_w, _, ?_, rfl⟩
      change ‖(p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
        (torusThickMap (rotAngle2D φ_ang torusAntiE0) θ (-(rotAngle2D ψ_ang torusBaseE0)))).2‖ = ρ_tor
      rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hφ1 hθ1 hneg0 hneg1]
      simp only [p1bStep3_normalSign, one_mul]
      change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (-(rotAngle2D ψ_ang torusBaseE0))‖ = ρ_tor
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, euc2ToComplex_A9.norm_map, norm_neg, hψ1, mul_one]
    · refine ⟨by rw [S₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hw_eq ▸ hw_mpt, rfl⟩), ?_⟩
      change ∃ t_w, t_w ∈ puncturedTorus ∧ ∃ w_c, ‖w_c‖ = ρ_tor ∧
        S₂.torusMap j (extRadUnitProj (modelLinkingAnnulus4D α ρ z)) = _
      rw [hw_eq, hS2_tor]
      have hv0' : |(rotAngle2D ψ_ang torusBaseE0) 0| < 2 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ψ_ang torusBaseE0) 0)
        rw [hψ1] at this; linarith
      have hv1' : |(rotAngle2D ψ_ang torusBaseE0) 1| < 2 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (rotAngle2D ψ_ang torusBaseE0) 1)
        rw [hψ1] at this; linarith
      have hpt_w : (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
          (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0))).1 ∈ puncturedTorus := by
        rcases hw_mpt with ⟨⟨q, v'⟩, ⟨hq_m, -⟩, hEq_w⟩
        rw [← hEq_w]; exact p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq_m v'
      refine ⟨_, hpt_w, _, ?_, rfl⟩
      change ‖(p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1
        (torusThickMap θ (rotAngle2D φ_ang torusAntiE0) (rotAngle2D ψ_ang torusBaseE0))).2‖ = ρ_tor
      rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hθ1 hφ1 hv0' hv1']
      simp only [p1bStep3_normalSign, one_mul]
      change ‖(ρ_tor : ℝ) • euc2ToComplex_A9 (rotAngle2D ψ_ang torusBaseE0)‖ = ρ_tor
      rw [norm_smul, Real.norm_of_nonneg hρtor0.le, euc2ToComplex_A9.norm_map, hψ1, mul_one]
  rw [image_union]
  refine Disjoint.union_left ?_ ?_
  · rw [Set.disjoint_left]
    rintro y ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨w, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
    obtain ⟨_, t_w, htw_pt, w_c, hwc_n, hEq_w⟩ := hKproj_mem z hz1 hz2 hzv
    have hsrc1 : (s, (0 : ℂ)) ∈ e_r2.source ∩ r_par.chart ⁻¹' W :=
      htube2_sub ⟨hsurf2_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact lt_trans hρtor0 hρtor_tube)⟩
    have hsrc2 : (r_par.sites.torusInclusion p_j.1 t_w, w_c) ∈ e_r2.source ∩ r_par.chart ⁻¹' W :=
      htube2_sub ⟨hsurf2_sub (r_par.sites.torus_mem_surface p_j.2 _ htw_pt), mem_ball_zero_iff.mpr (by rw [hwc_n]; exact hρtor_tube)⟩
    have hch := hΦ_inj hsrc2.2 hsrc1.2 (hEq_w.symm.trans hEq)
    have hpair := e_r2.injOn hsrc2.1 hsrc1.1 (by rw [congrFun he2_eq, congrFun he2_eq]; exact hch)
    have hw0 : w_c = 0 := congrArg Prod.snd hpair
    rw [hw0, norm_zero] at hwc_n; linarith
  · rw [Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ hyK
    rcases hyK with ⟨w, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
    obtain ⟨hyS, _⟩ := hKproj_mem z hz1 hz2 hzv
    rcases hKin_split x hx with hxK | ⟨z_d, hzd_lo, hzd_hi, rfl⟩
    · exact Set.disjoint_left.mp (hKin_disj K_in hKin_cpt hKin_int) ⟨x, hxK, rfl⟩ (hEq ▸ hyS)
    · have hzd_pd : z_d ∈ r_dual.surface.sites.puncturedDisk := by
        refine ⟨mem_closedUnitDisk_iff.mpr hzd_hi, r_dual.surface.sites.mem_puncturedPlane_iff.mpr fun q hq => ?_⟩
        exact q.not_mem_openDisk_iff.mp fun hmem => by
          rcases q.openDisk_subset_closedDisk hmem with ⟨u, hu, rfl⟩
          have h1 : ‖q.parametrize u‖ ≤ ‖q.center‖ + 2 * q.radius := by
            calc ‖q.center + q.radius • u‖ ≤ ‖q.center‖ + ‖q.radius • u‖ := norm_add_le _ _
              _ = ‖q.center‖ + q.radius * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg q.radius_pos.le]
              _ ≤ ‖q.center‖ + 2 * q.radius := by nlinarith [mem_closedUnitDisk_iff.mp hu, q.radius_pos]
          have hδ_le : δ ≤ η_d := (min_le_right _ _).trans (min_le_right _ _)
          linarith [hηd_sites q hq]
      have hmem_rd : r_dual.surface.attachingBoundary.chart (z_d, 0) ∈ r_dual.surface.image :=
        ⟨r_dual.surface.sites.planeInclusion z_d, r_dual.surface.sites.plane_mem_surface hzd_pd, rfl⟩
      cases f_tgt
      · exact Set.disjoint_left.mp hDisj_rd ⟨_, hmem_rd, rfl⟩ ⟨_, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩
      · exact Set.disjoint_left.mp hDisj_rd ⟨_, hmem_rd, rfl⟩ ⟨_, ⟨z, ⟨hz1, hz2, hzv⟩, rfl⟩, hEq⟩

end ExtCollarModeIIStep

/-! ## Section 4 — Concrete Height-3 (`h₂`) & Height-4 (`h₁`) Mode-II Core-Avoiding Lifts -/

section ConcreteModeIILifts

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma fplus_attach_child_interior_disj
    {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
    (hadm : (Tower.attach r h).Admissible) (o : r.Outlet) :
    Disjoint (h o).interiorSupport r.surface.image ∧
    (∀ o' : r.Outlet, o ≠ o' → Disjoint (h o).interiorSupport (h o').support) :=
  ⟨(hadm.interior_disjoint o).mono_right subset_union_left,
   fun _ hne => hadm.sibling_interior_disjoint hne⟩

private lemma fplus_child_int_sub_parent_int
    {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
    (hadm : (Tower.attach r h).Admissible) (o : r.Outlet) :
    (h o).interiorSupport ⊆ (Tower.attach r h).interiorSupport := by
  intro x hx
  refine ⟨Tower.child_subset h o ((h o).nostrict hx), fun hb => ?_⟩
  exact Set.disjoint_left.mp (hadm.interior_disjoint o) hx
    (subset_union_left (r.surface.attachingBoundary_subset_image hb))

private lemma fplus_stage6_outlet_sub_int (r₆ : TowerStage .partiallyCapped) (o : r₆.Outlet) :
    (r₆.outletCircle o).support ⊆ r₆.interiorSupport := by
  intro x hx
  have h1 := r₆.surface.outgoingBoundary_subset_interior o.1 hx
  exact Or.inl ⟨h1.1, h1.2⟩

private lemma fplus_stage6_leaf_sub_support
    {T : Tower} (dec : SixLevelTowerDecomp T) (hadm : T.Admissible)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
    (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet)
    (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet) :
    (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).support ⊆ (dec.r₆ i₁ i₂ i₃ i₄ i₅).support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hadm
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  rw [dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o]
  change (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.support ⊆ (dec.r₆ i₁ i₂ i₃ i₄ i₅).support
  rw [(ha₆.entry o).framedCircle_image_eq]
  exact ((dec.r₆ i₁ i₂ i₃ i₄ i₅).tips o).trans (dec.r₆ i₁ i₂ i₃ i₄ i₅).nostrict

set_option maxHeartbeats 1200000 in
/-- **Unconditional Height-3 Mode-II Core-Avoiding Lift (`fplus_lift_stage2_child_modeII_coreAvoid`)**:
Lifts any Stage-2 child `dec.h₂ i₁ i₂` to `FPlusModeIIPolarLiftCoreSpec 3`, avoiding ALL of
`T6.Φ '' (dec.h₂ i₁ i₂).support` (including twisted Stage-6 `.first` caps!). -/
theorem fplus_lift_stage2_child_modeII_coreAvoid
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace}
    (hU_o : IsOpen U_box) (hU_W : U_box ⊆ T6.W)
    (hU_int : (dec.h₂ i₁ i₂).interiorSupport ⊆ U_box)
    (C_ext : ∀ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
        (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet),
      let t := dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    {V_ext : Set M} (hV_o : IsOpen V_ext)
    (hC_core_V : ∀ i₃ i₄ i₅ o, Set.range (C_ext i₃ i₄ i₅ o).disc.disc.core ⊆ V_ext)
    (hC_open_h2 : ∀ i₃ i₄ i₅ o,
      Disjoint ((C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (T6.Φ '' (dec.h₂ i₁ i₂).support)) :
    ∃ E_caps E_open : Set M,
      IsClosed E_caps ∧ E_open ⊆ E_caps ∧
      E_caps ⊆ V_ext ∧
      E_caps ⊆ (⋃ (i₃) (i₄) (i₅) (o), Set.range (C_ext i₃ i₄ i₅ o).disc.disc.framing) ∧
      E_open ⊆ (⋃ (i₃) (i₄) (i₅) (o),
        (C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      FPlusModeIIPolarLiftCoreSpec (K := OG.obstacleWExt) 3 (dec.h₂ i₁ i₂) T6.W U_box T6.Φ E_caps E_open := by
  classical
  have : CompactSpace StandardHandle := inferInstance
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ (i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₃).sub i₄
  have ha₆ (i₃ i₄ i₅) : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (ha₅ i₃ i₄).sub i₅
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hs₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support ⊆ T6.W :=
    dec.eq₃ i₁ i₂ ▸ (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  let K_av (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) : Set complexTwoSpace :=
    (dec.r₃ i₁ i₂).surface.image ∪
    (⋃ i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}, (dec.h₃ i₁ i₂ i₃'.1).support) ∪
    (dec.r₄ i₁ i₂ i₃).surface.image ∪
    (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}, (dec.h₄ i₁ i₂ i₃ i₄'.1).support) ∪
    (dec.r₅ i₁ i₂ i₃ i₄).surface.image ∪
    (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}, (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support)
  have hKav_sub (i₃ i₄ i₅) : K_av i₃ i₄ i₅ ⊆ (dec.h₂ i₁ i₂).support := by
    rw [dec.eq₃ i₁ i₂]
    have h4 : (dec.h₃ i₁ i₂ i₃).support ⊆ (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support :=
      Tower.child_subset _ i₃
    have h5 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset _ i₄
    have hr4 : (dec.r₄ i₁ i₂ i₃).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact subset_union_left.trans (Tower.stage _)
    have hsib4 : (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄},
        (dec.h₄ i₁ i₂ i₃ i₄'.1).support) ⊆ (dec.h₃ i₁ i₂ i₃).support :=
      iUnion_subset fun i₄' => by rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset _ i₄'.1
    have hr5 : (dec.r₅ i₁ i₂ i₃ i₄).surface.image ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact subset_union_left.trans (Tower.stage _)
    have hsib5 : (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅},
        (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support) ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
      iUnion_subset fun i₅' => by rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset _ i₅'.1
    refine union_subset (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_
    · exact subset_union_left.trans (Tower.stage _)
    · exact iUnion_subset fun (i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}) => Tower.child_subset _ i₃'.1
    · exact hr4.trans h4
    · exact hsib4.trans h4
    · exact (hr5.trans h5).trans h4
    · exact (hsib5.trans h5).trans h4
  have hKav_cpt (i₃ i₄ i₅) : IsCompact (K_av i₃ i₄ i₅) := by
    have _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
    have _ : Finite (dec.r₄ i₁ i₂ i₃).Outlet := inferInstance
    have _ : Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := inferInstance
    exact (((((dec.r₃ i₁ i₂).surface.isCompact_image.union
      (isCompact_iUnion fun (x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}) => (dec.h₃ i₁ i₂ x.1).compact_support)).union
      (dec.r₄ i₁ i₂ i₃).surface.isCompact_image).union
      (isCompact_iUnion fun (x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}) => (dec.h₄ i₁ i₂ i₃ x.1).compact_support)).union
      (dec.r₅ i₁ i₂ i₃ i₄).surface.isCompact_image).union
      (isCompact_iUnion fun (x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}) => (dec.h₅ i₁ i₂ i₃ i₄ x.1).compact_support)
  have hOut_disj_Kav (i₃ i₄ i₅ o) :
      Disjoint ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support (K_av i₃ i₄ i₅) := by
    have h6_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
      intro x hx
      have h' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸ fplus_stage6_outlet_sub_int _ o hx
      rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact ⟨Tower.stage _ h'.1, h'.2⟩
    have h5_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact h6_int.trans (fplus_child_int_sub_parent_int (ha₅ i₃ i₄) i₅)
    have h4_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₃ i₁ i₂ i₃).interiorSupport := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact h5_int.trans (fplus_child_int_sub_parent_int (ha₄ i₃) i₄)
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_
    · exact (fplus_attach_child_interior_disj ha₃ i₃).1.mono_left h4_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}) =>
        (fplus_attach_child_interior_disj ha₃ i₃).2 x.1 x.2.symm |>.mono_left h4_int
    · exact (fplus_attach_child_interior_disj (ha₄ i₃) i₄).1.mono_left h5_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}) =>
        (fplus_attach_child_interior_disj (ha₄ i₃) i₄).2 x.1 x.2.symm |>.mono_left h5_int
    · exact (fplus_attach_child_interior_disj (ha₅ i₃ i₄) i₅).1.mono_left h6_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}) =>
        (fplus_attach_child_interior_disj (ha₅ i₃ i₄) i₅).2 x.1 x.2.symm |>.mono_left h6_int
  have hThin_ex : ∀ i₃ i₄ i₅ o,
      ∃ (b' : FramedDiskBoundary M OG.obstacleWExt) (C' : SmoothCap4D b'),
        Set.range C'.disc.framing ⊆ V_ext ∧
        Disjoint (Set.range C'.disc.framing) (T6.Φ '' K_av i₃ i₄ i₅) ∧
        Set.range C'.disc.framing ⊆ Set.range (C_ext i₃ i₄ i₅ o).disc.disc.framing ∧
        C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (T6.Φ ∘ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).chart)) := by
    intro i₃ i₄ i₅ o
    have hKimg_cl : IsClosed (T6.Φ '' K_av i₃ i₄ i₅) :=
      ((hKav_cpt i₃ i₄ i₅).image_of_continuousOn
        (T6.smooth.continuousOn.mono ((hKav_sub i₃ i₄ i₅).trans (dec.eq₃ i₁ i₂ ▸ hs₃)))).isClosed
    have hcore_sub : Set.range (C_ext i₃ i₄ i₅ o).disc.disc.core ⊆
        V_ext \ (T6.Φ '' K_av i₃ i₄ i₅) := by
      rintro y ⟨u, rfl⟩
      refine ⟨hC_core_V i₃ i₄ i₅ o ⟨u, rfl⟩, fun hyK => ?_⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hC_open_h2 i₃ i₄ i₅ o)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
          (image_mono (hKav_sub i₃ i₄ i₅) hyK)
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
        have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
          ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, hu1], rfl⟩
        have hcol := (C_ext i₃ i₄ i₅ o).collar.self_of_nhdsSet hp_att
        have hp_euc : complexTwoToEuc4CLE_A8 p =
            handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        change T6.Φ ((T6.tower.terminalBoundary _).chart p) =
          (C_ext i₃ i₄ i₅ o).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
        rw [hp_euc, (C_ext i₃ i₄ i₅ o).disc.disc.extMap_eq] at hcol
        have hmem_out : (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p ∈
            ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support := by
          rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
          rw [← ((ha₆ i₃ i₄ i₅).entry o).framedCircle_image_eq]
          exact ⟨p, hp_att, rfl⟩
        rcases hyK with ⟨x, hxK, hxEq⟩
        have hsubW : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ T6.W :=
          (((dec.r₆ i₁ i₂ i₃ i₄ i₅).tips o).trans (dec.r₆ i₁ i₂ i₃ i₄ i₅).nostrict).trans
            ((Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)).trans
              ((dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans
                ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans
                  ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃))))
        have hEqx : x = (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p :=
          T6.injective ((dec.eq₃ i₁ i₂ ▸ hs₃) (hKav_sub i₃ i₄ i₅ hxK))
            (hsubW hmem_out) (hxEq.trans hcol.symm)
        exact Set.disjoint_left.mp (hOut_disj_Kav i₃ i₄ i₅ o) hmem_out (hEqx ▸ hxK)
    obtain ⟨b', C', hsub, hRsub, hOsub, _, _, _, hgerm⟩ :=
      p1bStep3_cap_compressNormal_into_open (C_ext i₃ i₄ i₅ o).disc (hV_o.sdiff hKimg_cl) hcore_sub
    have hEntry_germ :
        (T6.Φ ∘ (T6.tower.terminalBoundary
          (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).chart) := by
      rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
      exact ((ha₆ i₃ i₄ i₅).entry o).fun_comp T6.Φ
    exact ⟨b', C', hsub.trans sdiff_subset,
      Set.disjoint_left.mpr fun _ hy hK => (hsub hy).2 hK,
      hRsub, hOsub, hgerm.trans ((C_ext i₃ i₄ i₅ o).collar.symm.trans hEntry_germ)⟩
  choose b_th C_th hth_V hth_Kav hth_R hth_O hth_col using hThin_ex
  let E5c (i₃ i₄ i₅) : Set M := ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
    Set.range (C_th i₃ i₄ i₅ o).disc.framing
  let E5o (i₃ i₄ i₅) : Set M := ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
    (C_th i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  let E4c (i₃ i₄) : Set M := ⋃ i₅, E5c i₃ i₄ i₅
  let E4o (i₃ i₄) : Set M := ⋃ i₅, E5o i₃ i₄ i₅
  let E3c (i₃) : Set M := ⋃ i₄, E4c i₃ i₄
  let E3o (i₃) : Set M := ⋃ i₄, E4o i₃ i₄
  have hE5c_cl (i₃ i₄ i₅) : IsClosed (E5c i₃ i₄ i₅) := by
    have _ : Finite (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet := inferInstance
    exact isClosed_iUnion_of_finite fun o =>
      (isCompact_range (C_th i₃ i₄ i₅ o).disc.framing.continuous).isClosed
  have hE4c_cl (i₃ i₄) : IsClosed (E4c i₃ i₄) := by
    have _ : Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := inferInstance
    exact isClosed_iUnion_of_finite (hE5c_cl i₃ i₄)
  have hE3c_cl (i₃) : IsClosed (E3c i₃) := by
    have _ : Finite (dec.r₄ i₁ i₂ i₃).Outlet := inferInstance
    exact isClosed_iUnion_of_finite (hE4c_cl i₃)
  have hE2c_cl : IsClosed (⋃ i₃, E3c i₃) := by
    have _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
    exact isClosed_iUnion_of_finite hE3c_cl
  have hStep3 := fplus_lift_oaiTower_step_modeII_coreAvoid (K := OG.obstacleWExt) (d := 2)
    (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂) (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
    ha₃ T6.openW T6.smooth T6.regular T6.injective hs₃ hW_obs
    hU_o hU_W (dec.eq₃ i₁ i₂ ▸ hU_int)
    E3c E3o hE3c_cl
    (fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => image_subset_range _ _)
    (fun i₃ => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
      disjoint_iUnion_left.mpr fun o => (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans subset_union_left))))))
    (fun i₃ i₃' hne => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
      disjoint_iUnion_left.mpr fun o => (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
        ((subset_iUnion (fun x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃} =>
          (dec.h₃ i₁ i₂ x.1).support) ⟨i₃', hne.symm⟩).trans
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left)))))))
    (fun i₃ U₃ hU₃_o hU₃_sub hU₃_int _ => by
      have hs₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).support ⊆ T6.W :=
        dec.eq₄ i₁ i₂ i₃ ▸ (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃
      have hStep4 := fplus_lift_oaiTower_step_modeII_coreAvoid (K := OG.obstacleWExt) (d := 1)
        (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃) (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂ i₃; exact ⟨x.1, x.2⟩)
        (ha₄ i₃) T6.openW T6.smooth T6.regular T6.injective hs₄ hW_obs
        hU₃_o (hU₃_sub.trans hU_W) (dec.eq₄ i₁ i₂ i₃ ▸ hU₃_int)
        (E4c i₃) (E4o i₃) (hE4c_cl i₃)
        (fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => image_subset_range _ _)
        (fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
          (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
            (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
        (fun i₄ i₄' hne => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
          (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
            ((subset_iUnion (fun x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄} =>
              (dec.h₄ i₁ i₂ i₃ x.1).support) ⟨i₄', hne.symm⟩).trans
              (subset_union_right.trans (subset_union_left.trans subset_union_left)))))
        (fun i₄ U₄ hU₄_o hU₄_sub hU₄_int _ => by
          have hs₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).support ⊆ T6.W :=
            dec.eq₅ i₁ i₂ i₃ i₄ ▸ (Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans hs₄
          have hStep5 := fplus_lift_oaiTower_step_modeII_coreAvoid (K := OG.obstacleWExt) (d := 0)
            (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄) (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂ i₃ i₄; exact ⟨x.1, x.2⟩)
            (ha₅ i₃ i₄) T6.openW T6.smooth T6.regular T6.injective hs₅ hW_obs
            hU₄_o (hU₄_sub.trans (hU₃_sub.trans hU_W))
            (dec.eq₅ i₁ i₂ i₃ i₄ ▸ hU₄_int)
            (E5c i₃ i₄) (E5o i₃ i₄) (hE5c_cl i₃ i₄)
            (fun i₅ => iUnion_mono fun o => image_subset_range _ _)
            (fun i₅ => disjoint_iUnion_left.mpr fun o =>
              (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono (subset_union_right.trans subset_union_left)))
            (fun i₅ i₅' hne => disjoint_iUnion_left.mpr fun o =>
              (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
                ((subset_iUnion (fun x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅} =>
                  (dec.h₅ i₁ i₂ i₃ i₄ x.1).support) ⟨i₅', hne.symm⟩).trans subset_union_right)))
            (fun i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj => by
              have hEq6 := dec.eq₆ i₁ i₂ i₃ i₄ i₅
              have hr₆_W : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.W :=
                (Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)).trans
                  ((hEq6 ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans hs₅)
              have hr₆_int : (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ U₅ := by
                intro x hx
                have hx' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸ hx
                apply hU₅_int; rw [hEq6]; exact ⟨Tower.stage _ hx'.1, hx'.2⟩
              have hr₆_h2 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₂ i₁ i₂).support := by
                rw [dec.eq₃ i₁ i₂]
                have s6 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := by
                  rw [hEq6]; exact Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)
                have s5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := by
                  rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅
                have s4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
                  rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄
                exact ((s6.trans s5).trans s4).trans (Tower.child_subset (dec.h₃ i₁ i₂) i₃)
              have hres := fplus_lift_oaiStage6_outer_coreAvoid (K := OG.obstacleWExt)
                (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)
                (fplus_stage6_leaf_sub_support dec T6.admissible i₁ i₂ i₃ i₄ i₅)
                T6.openW T6.smooth T6.regular T6.injective hr₆_W hW_obs
                hU₅_o (hU₅_sub.trans (hU₄_sub.trans (hU₃_sub.trans hU_W))) hr₆_int
                (by simpa [hEq6] using hU₅_disj)
                (C_th i₃ i₄ i₅) (hth_col i₃ i₄ i₅)
                (fun o => (hC_open_h2 i₃ i₄ i₅ o).mono (hth_O i₃ i₄ i₅ o) (image_mono hr₆_h2))
              simpa [hEq6, E5c, E5o] using hres)
          simpa [dec.eq₅ i₁ i₂ i₃ i₄] using hStep5)
      simpa [dec.eq₄ i₁ i₂ i₃] using hStep4)
  refine ⟨⋃ i₃, E3c i₃, ⋃ i₃, E3o i₃, hE2c_cl,
    iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ =>
      image_subset_range _ _,
    iUnion_subset fun i₃ => iUnion_subset fun i₄ => iUnion_subset fun i₅ => iUnion_subset fun o =>
      hth_V i₃ i₄ i₅ o,
    iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
      hth_R i₃ i₄ i₅ o,
    iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
      hth_O i₃ i₄ i₅ o,
    by simpa [dec.eq₃ i₁ i₂] using hStep3⟩

set_option maxHeartbeats 1200000 in
/-- **Unconditional Height-3 `extCollar` Mode-II Core-Avoiding Lift (`fplus_lift_stage2_child_modeII_extCollar_coreAvoid`)**:
`extCollar` version of `fplus_lift_stage2_child_modeII_coreAvoid` on `dec.h₂ i₁ i₂` (used for Prop. 18.1 Half-2 `F_-^2`!). -/
theorem fplus_lift_stage2_child_modeII_extCollar_coreAvoid
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace}
    (hU_o : IsOpen U_box) (hU_W : U_box ⊆ T6.W)
    (hU_int : (dec.h₂ i₁ i₂).interiorSupport ⊆ U_box)
    (C_ext : ∀ (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
        (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet),
      let t := dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    {V_ext : Set M} (hV_o : IsOpen V_ext)
    (hC_core_V : ∀ i₃ i₄ i₅ o, Set.range (C_ext i₃ i₄ i₅ o).disc.disc.core ⊆ V_ext)
    (hC_open_h2 : ∀ i₃ i₄ i₅ o,
      Disjoint ((C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (T6.Φ '' (dec.h₂ i₁ i₂).support))
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ (dec.r₃ i₁ i₂).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (E_caps E_open : Set M) (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
      IsClosed E_caps ∧ E_open ⊆ E_caps ∧ E_caps ⊆ V_ext ∧
      E_caps ⊆ (⋃ (i₃) (i₄) (i₅) (o), Set.range (C_ext i₃ i₄ i₅ o).disc.disc.framing) ∧
      E_open ⊆ (⋃ (i₃) (i₄) (i₅) (o),
        (C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧ IsCompact K_ext ∧ K_ext ⊆ E_open ∧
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
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.r₃ i₁ i₂).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∪ E_caps ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
              Disjoint (G.shrinkOuterCollar hc0 hc).1.bodyCarrier (Set.range b.map) ∧
              (G.shrinkOuterCollar hc0 hc).1.bodyCarrier ⊆ G.bodyCarrier) ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ}, β ≠ 0 → ∀ (hβ : |β| ≤ gropeShiftBound 3)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (T6.Φ '' (dec.h₂ i₁ i₂).support) ∧
              ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier ⊆
                (G.shrinkOuterCollar hc0 hc).1.bodyCarrier ∪ G.capsCarrier) := by
  classical
  have : CompactSpace StandardHandle := inferInstance
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ (i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
    dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₃).sub i₄
  have ha₆ (i₃ i₄ i₅) : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (ha₅ i₃ i₄).sub i₅
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hs₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support ⊆ T6.W :=
    dec.eq₃ i₁ i₂ ▸ (Tower.child_subset (dec.h₂ i₁) i₂).trans hs₂
  let K_av (i₃ : (dec.r₃ i₁ i₂).Outlet) (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) : Set complexTwoSpace :=
    (dec.r₃ i₁ i₂).surface.image ∪
    (⋃ i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}, (dec.h₃ i₁ i₂ i₃'.1).support) ∪
    (dec.r₄ i₁ i₂ i₃).surface.image ∪
    (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}, (dec.h₄ i₁ i₂ i₃ i₄'.1).support) ∪
    (dec.r₅ i₁ i₂ i₃ i₄).surface.image ∪
    (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}, (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support)
  have hKav_sub (i₃ i₄ i₅) : K_av i₃ i₄ i₅ ⊆ (dec.h₂ i₁ i₂).support := by
    rw [dec.eq₃ i₁ i₂]
    have h4 : (dec.h₃ i₁ i₂ i₃).support ⊆ (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support :=
      Tower.child_subset _ i₃
    have h5 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset _ i₄
    have hr4 : (dec.r₄ i₁ i₂ i₃).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact subset_union_left.trans (Tower.stage _)
    have hsib4 : (⋃ i₄' : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄},
        (dec.h₄ i₁ i₂ i₃ i₄'.1).support) ⊆ (dec.h₃ i₁ i₂ i₃).support :=
      iUnion_subset fun i₄' => by rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset _ i₄'.1
    have hr5 : (dec.r₅ i₁ i₂ i₃ i₄).surface.image ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact subset_union_left.trans (Tower.stage _)
    have hsib5 : (⋃ i₅' : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅},
        (dec.h₅ i₁ i₂ i₃ i₄ i₅'.1).support) ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
      iUnion_subset fun i₅' => by rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset _ i₅'.1
    refine union_subset (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_
    · exact subset_union_left.trans (Tower.stage _)
    · exact iUnion_subset fun (i₃' : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}) => Tower.child_subset _ i₃'.1
    · exact hr4.trans h4
    · exact hsib4.trans h4
    · exact (hr5.trans h5).trans h4
    · exact (hsib5.trans h5).trans h4
  have hKav_cpt (i₃ i₄ i₅) : IsCompact (K_av i₃ i₄ i₅) := by
    have _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
    have _ : Finite (dec.r₄ i₁ i₂ i₃).Outlet := inferInstance
    have _ : Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := inferInstance
    exact (((((dec.r₃ i₁ i₂).surface.isCompact_image.union
      (isCompact_iUnion fun (x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}) => (dec.h₃ i₁ i₂ x.1).compact_support)).union
      (dec.r₄ i₁ i₂ i₃).surface.isCompact_image).union
      (isCompact_iUnion fun (x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}) => (dec.h₄ i₁ i₂ i₃ x.1).compact_support)).union
      (dec.r₅ i₁ i₂ i₃ i₄).surface.isCompact_image).union
      (isCompact_iUnion fun (x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}) => (dec.h₅ i₁ i₂ i₃ i₄ x.1).compact_support)
  have hOut_disj_Kav (i₃ i₄ i₅ o) :
      Disjoint ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support (K_av i₃ i₄ i₅) := by
    have h6_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
      intro x hx
      have h' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸ fplus_stage6_outlet_sub_int _ o hx
      rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact ⟨Tower.stage _ h'.1, h'.2⟩
    have h5_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
      rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact h6_int.trans (fplus_child_int_sub_parent_int (ha₅ i₃ i₄) i₅)
    have h4_int : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆
        (dec.h₃ i₁ i₂ i₃).interiorSupport := by
      rw [dec.eq₄ i₁ i₂ i₃]; exact h5_int.trans (fplus_child_int_sub_parent_int (ha₄ i₃) i₄)
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_
    · exact (fplus_attach_child_interior_disj ha₃ i₃).1.mono_left h4_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}) =>
        (fplus_attach_child_interior_disj ha₃ i₃).2 x.1 x.2.symm |>.mono_left h4_int
    · exact (fplus_attach_child_interior_disj (ha₄ i₃) i₄).1.mono_left h5_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}) =>
        (fplus_attach_child_interior_disj (ha₄ i₃) i₄).2 x.1 x.2.symm |>.mono_left h5_int
    · exact (fplus_attach_child_interior_disj (ha₅ i₃ i₄) i₅).1.mono_left h6_int
    · exact disjoint_iUnion_right.mpr fun (x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}) =>
        (fplus_attach_child_interior_disj (ha₅ i₃ i₄) i₅).2 x.1 x.2.symm |>.mono_left h6_int
  have hThin_ex : ∀ i₃ i₄ i₅ o,
      ∃ (b' : FramedDiskBoundary M OG.obstacleWExt) (C' : SmoothCap4D b'),
        Set.range C'.disc.framing ⊆ V_ext ∧
        Disjoint (Set.range C'.disc.framing) (T6.Φ '' K_av i₃ i₄ i₅) ∧
        Set.range C'.disc.framing ⊆ Set.range (C_ext i₃ i₄ i₅ o).disc.disc.framing ∧
        C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (C_ext i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (T6.Φ ∘ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).chart)) := by
    intro i₃ i₄ i₅ o
    have hKimg_cl : IsClosed (T6.Φ '' K_av i₃ i₄ i₅) :=
      ((hKav_cpt i₃ i₄ i₅).image_of_continuousOn
        (T6.smooth.continuousOn.mono ((hKav_sub i₃ i₄ i₅).trans (dec.eq₃ i₁ i₂ ▸ hs₃)))).isClosed
    have hcore_sub : Set.range (C_ext i₃ i₄ i₅ o).disc.disc.core ⊆
        V_ext \ (T6.Φ '' K_av i₃ i₄ i₅) := by
      rintro y ⟨u, rfl⟩
      refine ⟨hC_core_V i₃ i₄ i₅ o ⟨u, rfl⟩, fun hyK => ?_⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hC_open_h2 i₃ i₄ i₅ o)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
          (image_mono (hKav_sub i₃ i₄ i₅) hyK)
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
        have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
          ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, hu1], rfl⟩
        have hcol := (C_ext i₃ i₄ i₅ o).collar.self_of_nhdsSet hp_att
        have hp_euc : complexTwoToEuc4CLE_A8 p =
            handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        change T6.Φ ((T6.tower.terminalBoundary _).chart p) =
          (C_ext i₃ i₄ i₅ o).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
        rw [hp_euc, (C_ext i₃ i₄ i₅ o).disc.disc.extMap_eq] at hcol
        have hmem_out : (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p ∈
            ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support := by
          rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
          rw [← ((ha₆ i₃ i₄ i₅).entry o).framedCircle_image_eq]
          exact ⟨p, hp_att, rfl⟩
        rcases hyK with ⟨x, hxK, hxEq⟩
        have hsubW : ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support ⊆ T6.W :=
          (((dec.r₆ i₁ i₂ i₃ i₄ i₅).tips o).trans (dec.r₆ i₁ i₂ i₃ i₄ i₅).nostrict).trans
            ((Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)).trans
              ((dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans
                ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans
                  ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃))))
        have hEqx : x = (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p :=
          T6.injective ((dec.eq₃ i₁ i₂ ▸ hs₃) (hKav_sub i₃ i₄ i₅ hxK))
            (hsubW hmem_out) (hxEq.trans hcol.symm)
        exact Set.disjoint_left.mp (hOut_disj_Kav i₃ i₄ i₅ o) hmem_out (hEqx ▸ hxK)
    obtain ⟨b', C', hsub, hRsub, hOsub, _, _, _, hgerm⟩ :=
      p1bStep3_cap_compressNormal_into_open (C_ext i₃ i₄ i₅ o).disc (hV_o.sdiff hKimg_cl) hcore_sub
    have hEntry_germ :
        (T6.Φ ∘ (T6.tower.terminalBoundary
          (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).chart) := by
      rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
      exact ((ha₆ i₃ i₄ i₅).entry o).fun_comp T6.Φ
    exact ⟨b', C', hsub.trans sdiff_subset,
      Set.disjoint_left.mpr fun _ hy hK => (hsub hy).2 hK,
      hRsub, hOsub, hgerm.trans ((C_ext i₃ i₄ i₅ o).collar.symm.trans hEntry_germ)⟩
  choose b_th C_th hth_V hth_Kav hth_R hth_O hth_col using hThin_ex
  let E5c (i₃ i₄ i₅) : Set M := ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
    Set.range (C_th i₃ i₄ i₅ o).disc.framing
  let E5o (i₃ i₄ i₅) : Set M := ⋃ o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet,
    (C_th i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  let E4c (i₃ i₄) : Set M := ⋃ i₅, E5c i₃ i₄ i₅
  let E4o (i₃ i₄) : Set M := ⋃ i₅, E5o i₃ i₄ i₅
  let E3c (i₃) : Set M := ⋃ i₄, E4c i₃ i₄
  let E3o (i₃) : Set M := ⋃ i₄, E4o i₃ i₄
  have hE5c_cl (i₃ i₄ i₅) : IsClosed (E5c i₃ i₄ i₅) := by
    have _ : Finite (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet := inferInstance
    exact isClosed_iUnion_of_finite fun o =>
      (isCompact_range (C_th i₃ i₄ i₅ o).disc.framing.continuous).isClosed
  have hE4c_cl (i₃ i₄) : IsClosed (E4c i₃ i₄) := by
    have _ : Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := inferInstance
    exact isClosed_iUnion_of_finite (hE5c_cl i₃ i₄)
  have hE3c_cl (i₃) : IsClosed (E3c i₃) := by
    have _ : Finite (dec.r₄ i₁ i₂ i₃).Outlet := inferInstance
    exact isClosed_iUnion_of_finite (hE4c_cl i₃)
  have hE2c_cl : IsClosed (⋃ i₃, E3c i₃) := by
    have _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
    exact isClosed_iUnion_of_finite hE3c_cl
  obtain ⟨ρ_max, K_body, K_ext, hρmax0, hKb_cpt, hKb_sub, hKe_cpt, hKe_sub, hLift⟩ :=
    fplus_lift_oaiTower_step_modeII_extCollar_coreAvoid (K := OG.obstacleWExt) (d := 2)
      (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂) (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂; exact ⟨x.1, x.2⟩)
      ha₃ T6.openW T6.smooth T6.regular T6.injective hs₃ hW_obs
      hU_o hU_W (dec.eq₃ i₁ i₂ ▸ hU_int)
      E3c E3o hE3c_cl
      (fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => image_subset_range _ _)
      (fun i₃ => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        disjoint_iUnion_left.mpr fun o => (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left))))))
      (fun i₃ i₃' hne => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        disjoint_iUnion_left.mpr fun o => (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
          ((subset_iUnion (fun x : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃} =>
            (dec.h₃ i₁ i₂ x.1).support) ⟨i₃', hne.symm⟩).trans
            (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
              (subset_union_left.trans subset_union_left)))))))
      (fun i₃ U₃ hU₃_o hU₃_sub hU₃_int _ => by
        have hs₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).support ⊆ T6.W :=
          dec.eq₄ i₁ i₂ i₃ ▸ (Tower.child_subset (dec.h₃ i₁ i₂) i₃).trans hs₃
        have hStep4 := fplus_lift_oaiTower_step_modeII_coreAvoid (K := OG.obstacleWExt) (d := 1)
          (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃) (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂ i₃; exact ⟨x.1, x.2⟩)
          (ha₄ i₃) T6.openW T6.smooth T6.regular T6.injective hs₄ hW_obs
          hU₃_o (hU₃_sub.trans hU_W) (dec.eq₄ i₁ i₂ i₃ ▸ hU₃_int)
          (E4c i₃) (E4o i₃) (hE4c_cl i₃)
          (fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => image_subset_range _ _)
          (fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
            (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
              (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
          (fun i₄ i₄' hne => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
            (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
              ((subset_iUnion (fun x : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄} =>
                (dec.h₄ i₁ i₂ i₃ x.1).support) ⟨i₄', hne.symm⟩).trans
                (subset_union_right.trans (subset_union_left.trans subset_union_left)))))
          (fun i₄ U₄ hU₄_o hU₄_sub hU₄_int _ => by
            have hs₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).support ⊆ T6.W :=
              dec.eq₅ i₁ i₂ i₃ i₄ ▸ (Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄).trans hs₄
            have hStep5 := fplus_lift_oaiTower_step_modeII_coreAvoid (K := OG.obstacleWExt) (d := 0)
              (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄) (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂ i₃ i₄; exact ⟨x.1, x.2⟩)
              (ha₅ i₃ i₄) T6.openW T6.smooth T6.regular T6.injective hs₅ hW_obs
              hU₄_o (hU₄_sub.trans (hU₃_sub.trans hU_W))
              (dec.eq₅ i₁ i₂ i₃ i₄ ▸ hU₄_int)
              (E5c i₃ i₄) (E5o i₃ i₄) (hE5c_cl i₃ i₄)
              (fun i₅ => iUnion_mono fun o => image_subset_range _ _)
              (fun i₅ => disjoint_iUnion_left.mpr fun o =>
                (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono (subset_union_right.trans subset_union_left)))
              (fun i₅ i₅' hne => disjoint_iUnion_left.mpr fun o =>
                (hth_Kav i₃ i₄ i₅ o).mono_right (image_mono
                  ((subset_iUnion (fun x : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅} =>
                    (dec.h₅ i₁ i₂ i₃ i₄ x.1).support) ⟨i₅', hne.symm⟩).trans subset_union_right)))
              (fun i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj => by
                have hEq6 := dec.eq₆ i₁ i₂ i₃ i₄ i₅
                have hr₆_W : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.W :=
                  (Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)).trans
                    ((hEq6 ▸ Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅).trans hs₅)
                have hr₆_int : (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ U₅ := by
                  intro x hx
                  have hx' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸ hx
                  apply hU₅_int; rw [hEq6]; exact ⟨Tower.stage _ hx'.1, hx'.2⟩
                have hr₆_h2 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₂ i₁ i₂).support := by
                  rw [dec.eq₃ i₁ i₂]
                  have s6 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := by
                    rw [hEq6]; exact Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅)
                  have s5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := by
                    rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅
                  have s4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
                    rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄
                  exact ((s6.trans s5).trans s4).trans (Tower.child_subset (dec.h₃ i₁ i₂) i₃)
                have hres := fplus_lift_oaiStage6_outer_coreAvoid (K := OG.obstacleWExt)
                  (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)
                  (fplus_stage6_leaf_sub_support dec T6.admissible i₁ i₂ i₃ i₄ i₅)
                  T6.openW T6.smooth T6.regular T6.injective hr₆_W hW_obs
                  hU₅_o (hU₅_sub.trans (hU₄_sub.trans (hU₃_sub.trans hU_W))) hr₆_int
                  (by simpa [hEq6] using hU₅_disj)
                  (C_th i₃ i₄ i₅) (hth_col i₃ i₄ i₅)
                  (fun o => (hC_open_h2 i₃ i₄ i₅ o).mono (hth_O i₃ i₄ i₅ o) (image_mono hr₆_h2))
                simpa [hEq6, E5c, E5o] using hres)
            simpa [dec.eq₅ i₁ i₂ i₃ i₄] using hStep5)
        simpa [dec.eq₄ i₁ i₂ i₃] using hStep4)
      hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  refine ⟨⋃ i₃, E3c i₃, ⋃ i₃, E3o i₃, ρ_max, K_body, K_ext, hE2c_cl,
    iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ =>
      image_subset_range _ _,
    iUnion_subset fun i₃ => iUnion_subset fun i₄ => iUnion_subset fun i₅ => iUnion_subset fun o =>
      hth_V i₃ i₄ i₅ o,
    iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
      hth_R i₃ i₄ i₅ o,
    iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
      hth_O i₃ i₄ i₅ o,
    hρmax0, hKb_cpt, hKb_sub, hKe_cpt, hKe_sub,
    fun ρ_base hρ0 hρ_lt {b TW} h1 h2 h3 h4 h5 h6 {sgn} hs hb => ?_⟩
  obtain ⟨G, η_col, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ :=
    hLift ρ_base hρ0 hρ_lt h1 h2 h3 h4 h5 h6 hs hb
  exact ⟨G, η_col, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    fun {c} hc0 hc {β ρ_s} hβ0 hβ hρs0 hρs => by
      rw [dec.eq₃ i₁ i₂]; exact hc9 hc0 hc hβ0 hβ hρs0 hρs⟩

set_option maxHeartbeats 1200000 in
/-- **Unconditional Height-4 `extCollar` Mode-II Core-Avoiding Lift (`fplus_lift_stage1_child_modeII_extCollar_coreAvoid`)**:
`extCollar` height-4 Mode-II lift on ANY Stage-1 child `dec.h₁ i₁` over external `cap7` pre-compressed
into `V_ext`, avoiding ALL of `T6.Φ '' (dec.h₁ i₁).support` (used for Prop. 18.1 Step 0 `S_raw`!). -/
theorem fplus_lift_stage1_child_modeII_extCollar_coreAvoid
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet)
    {U_box : Set complexTwoSpace}
    (hU_o : IsOpen U_box) (hU_W : U_box ⊆ T6.W)
    (hU_int : (dec.h₁ i₁).interiorSupport ⊆ U_box)
    (cap7 : ∀ t : T6.tower.Terminal,
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    {V_ext : Set M} (hV_o : IsOpen V_ext)
    (hC_core_V : ∀ (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
      (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet)
      (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet),
      Set.range (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.core ⊆ V_ext)
    (hC_open_h1 : ∀ (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
      (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet)
      (o : (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet),
      Disjoint ((cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing ''
        {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (T6.Φ '' (dec.h₁ i₁).support))
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ (dec.r₂ i₁).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (E_caps E_open : Set M) (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
      IsClosed E_caps ∧ E_open ⊆ E_caps ∧ E_caps ⊆ V_ext ∧
      E_caps ⊆ (⋃ (i₂ : (dec.r₂ i₁).Outlet) (i₃) (i₄) (i₅) (o),
        Set.range (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing) ∧
      E_open ⊆ (⋃ (i₂ : (dec.r₂ i₁).Outlet) (i₃) (i₄) (i₅) (o),
        (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing ''
          {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧ IsCompact K_ext ∧ K_ext ⊆ E_open ∧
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
            b.map p = T6.Φ ((dec.r₂ i₁).surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b 4) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.r₂ i₁).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ T6.Φ '' T6.W ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.r₂ i₁).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∪ E_caps ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∪ K_ext ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32),
              Disjoint (G.shrinkOuterCollar hc0 hc).1.bodyCarrier (Set.range b.map) ∧
              (G.shrinkOuterCollar hc0 hc).1.bodyCarrier ⊆ G.bodyCarrier) ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ}, β ≠ 0 → ∀ (hβ : |β| ≤ gropeShiftBound 4)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 4))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (T6.Φ '' (dec.h₁ i₁).support) ∧
              ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier ⊆
                (G.shrinkOuterCollar hc0 hc).1.bodyCarrier ∪ G.capsCarrier) := by
  classical
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext k (T6.image_sub hx)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  let K_av2 (i₂ : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
    (dec.r₂ i₁).surface.image ∪
    (⋃ i₂' : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}, (dec.h₂ i₁ i₂'.1).support)
  have hKav2_sub (i₂) : K_av2 i₂ ⊆ (dec.h₁ i₁).support := by
    rw [dec.eq₂ i₁]
    exact union_subset (subset_union_left.trans (Tower.stage _))
      (iUnion_subset fun (x : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}) => Tower.child_subset _ x.1)
  have hKav2_cl (i₂) : IsClosed (T6.Φ '' K_av2 i₂) := by
    have _ : Finite (dec.r₂ i₁).Outlet := inferInstance
    exact (((dec.r₂ i₁).surface.isCompact_image.union
      (isCompact_iUnion fun (x : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}) =>
        (dec.h₂ i₁ x.1).compact_support)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((hKav2_sub i₂).trans (dec.eq₂ i₁ ▸ hs₂)))).isClosed
  have hSub_ex : ∀ i₂ : (dec.r₂ i₁).Outlet,
      ∃ (Ec Eo : Set M),
        IsClosed Ec ∧ Eo ⊆ Ec ∧ Ec ⊆ V_ext \ (T6.Φ '' K_av2 i₂) ∧
        Ec ⊆ (⋃ (i₃) (i₄) (i₅) (o),
          Set.range (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing) ∧
        Eo ⊆ (⋃ (i₃) (i₄) (i₅) (o),
          (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.framing ''
            {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
        (∀ U₂ : Set complexTwoSpace, IsOpen U₂ → U₂ ⊆ U_box →
          (dec.h₂ i₁ i₂).interiorSupport ⊆ U₂ →
          Disjoint U₂ (dec.h₂ i₁ i₂).attachingBoundary.support →
          FPlusModeIIPolarLiftCoreSpec (K := OG.obstacleWExt) 3
            (dec.h₂ i₁ i₂) T6.W U₂ T6.Φ Ec Eo) := by
    intro i₂
    have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
    have ha₄ (i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible :=
      dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
    have ha₅ (i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
      dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₃).sub i₄
    have ha₆ (i₃ i₄ i₅) : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
      dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (ha₅ i₃ i₄).sub i₅
    have hCore2 : ∀ i₃ i₄ i₅ o,
        Set.range (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).disc.disc.core ⊆
          V_ext \ (T6.Φ '' K_av2 i₂) := by
      rintro i₃ i₄ i₅ o y ⟨u, rfl⟩
      refine ⟨hC_core_V i₂ i₃ i₄ i₅ o ⟨u, rfl⟩, fun hyK => ?_⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hC_open_h1 i₂ i₃ i₄ i₅ o)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
          (image_mono (hKav2_sub i₂) hyK)
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp fun h => hu (mem_ball_zero_iff.mpr h))
        let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
        have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
          ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, hu1], rfl⟩
        let t_cur : T6.tower.Terminal := dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩
        have hcol := (cap7 t_cur).collar.self_of_nhdsSet hp_att
        have hp_euc : complexTwoToEuc4CLE_A8 p =
            handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        change T6.Φ ((T6.tower.terminalBoundary t_cur).chart p) =
          (cap7 t_cur).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
        rw [hp_euc, (cap7 t_cur).disc.disc.extMap_eq] at hcol
        have hmem_out : (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p ∈
            (dec.h₂ i₁ i₂).interiorSupport := by
          rw [dec.terminalBoundary_symm ⟨i₁, i₂, i₃, i₄, i₅⟩ o]
          let y6 : complexTwoSpace := (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary.chart p
          have hm6 : y6 ∈ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support := by
            rw [← ((ha₆ i₃ i₄ i₅).entry o).framedCircle_image_eq]; exact ⟨p, hp_att, rfl⟩
          have h' := (dec.r₆ i₁ i₂ i₃ i₄ i₅).interiorSupport_eq ▸
            fplus_stage6_outlet_sub_int _ o hm6
          have hm5 : y6 ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
            rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact ⟨Tower.stage _ h'.1, h'.2⟩
          have hm4 : y6 ∈ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
            rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact fplus_child_int_sub_parent_int (ha₅ i₃ i₄) i₅ hm5
          have hm3 : y6 ∈ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
            rw [dec.eq₄ i₁ i₂ i₃]; exact fplus_child_int_sub_parent_int (ha₄ i₃) i₄ hm4
          rw [dec.eq₃ i₁ i₂]; exact fplus_child_int_sub_parent_int ha₃ i₃ hm3
        rcases hyK with ⟨x, hxK, hxEq⟩
        have hEqx : x = (T6.tower.terminalBoundary
            (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩)).chart p :=
          T6.injective ((dec.eq₂ i₁ ▸ hs₂) (hKav2_sub i₂ hxK))
            (hs₂ (Tower.child_subset _ i₂ ((dec.h₂ i₁ i₂).nostrict hmem_out)))
            (hxEq.trans hcol.symm)
        have hdisj : Disjoint (dec.h₂ i₁ i₂).interiorSupport (K_av2 i₂) :=
          Disjoint.union_right (fplus_attach_child_interior_disj ha₂ i₂).1
            (disjoint_iUnion_right.mpr fun (z : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}) =>
              (fplus_attach_child_interior_disj ha₂ i₂).2 z.1 z.2.symm)
        exact Set.disjoint_left.mp hdisj hmem_out (hEqx ▸ hxK)
    have hPre := fun i₃ i₄ i₅ o =>
      p1bStep3_outletDisk_compressNormal_into_open
        (cap7 (dec.terminalToSigma.symm ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, o⟩))
        (hV_o.sdiff (hKav2_cl i₂)) (hCore2 i₃ i₄ i₅ o)
    choose D_pre hDp_V hDp_R hDp_O _ _ using hPre
    let Ec : Set M := ⋃ (i₃) (i₄) (i₅) (o), Set.range (D_pre i₃ i₄ i₅ o).disc.disc.framing
    let Eo : Set M := ⋃ (i₃) (i₄) (i₅) (o),
      (D_pre i₃ i₄ i₅ o).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
    have hEc_cl : IsClosed Ec := by
      have _ : CompactSpace StandardHandle := inferInstance
      have _ : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
      have _ : ∀ i₃, Finite (dec.r₄ i₁ i₂ i₃).Outlet := fun _ => inferInstance
      have _ : ∀ i₃ i₄, Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := fun _ _ => inferInstance
      have _ : ∀ i₃ i₄ i₅, Finite (dec.r₆ i₁ i₂ i₃ i₄ i₅).Outlet := fun _ _ _ => inferInstance
      exact isClosed_iUnion_of_finite fun i₃ => isClosed_iUnion_of_finite fun i₄ =>
        isClosed_iUnion_of_finite fun i₅ => isClosed_iUnion_of_finite fun o =>
          (isCompact_range (D_pre i₃ i₄ i₅ o).disc.disc.framing.continuous).isClosed
    refine ⟨Ec, Eo, hEc_cl,
      iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ =>
        image_subset_range _ _,
      iUnion_subset fun i₃ => iUnion_subset fun i₄ => iUnion_subset fun i₅ => iUnion_subset fun o =>
        hDp_V i₃ i₄ i₅ o,
      iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
        hDp_R i₃ i₄ i₅ o,
      iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o =>
        hDp_O i₃ i₄ i₅ o,
      fun U₂ hU₂_o hU₂_sub hU₂_int _ => ?_⟩
    obtain ⟨Ec', Eo', _, _, _, hEc'_sub, hEo'_sub, hSpec⟩ :=
      fplus_lift_stage2_child_modeII_coreAvoid T6 dec i₁ i₂ hU₂_o (hU₂_sub.trans hU_W) hU₂_int
        D_pre (hV_o.sdiff (hKav2_cl i₂))
        (fun i₃ i₄ i₅ o => (D_pre i₃ i₄ i₅ o).disc.disc.range_core_subset.trans (hDp_V i₃ i₄ i₅ o))
        (fun i₃ i₄ i₅ o => (hC_open_h1 i₂ i₃ i₄ i₅ o).mono (hDp_O i₃ i₄ i₅ o)
          (image_mono (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂)))
    exact fplus_modeII_polarLiftCoreSpec_mono hEc'_sub hEo'_sub hSpec
  choose E2c E2o hE2c_cl hE2o_sub hE2c_V hE2c_R hE2o_O hE2_lift using hSub_ex
  obtain ⟨ρ_max, K_body, K_ext, hρmax0, hKb_cpt, hKb_sub, hKe_cpt, hKe_sub, hLift⟩ :=
    fplus_lift_oaiTower_step_modeII_extCollar_coreAvoid (K := OG.obstacleWExt) (d := 3)
      (dec.r₂ i₁) (dec.h₂ i₁) (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      ha₂ T6.openW T6.smooth T6.regular T6.injective hs₂ hW_obs
      hU_o hU_W (dec.eq₂ i₁ ▸ hU_int)
      E2c E2o hE2c_cl hE2o_sub
      (fun i₂ => Set.disjoint_left.mpr fun _ hy hr =>
        (hE2c_V i₂ hy).2 (image_mono subset_union_left hr))
      (fun i₂ i₂' hne => Set.disjoint_left.mpr fun _ hy hh =>
        (hE2c_V i₂ hy).2 (image_mono ((subset_iUnion (fun x : {x : (dec.r₂ i₁).Outlet // x ≠ i₂} =>
          (dec.h₂ i₁ x.1).support) ⟨i₂', hne.symm⟩).trans subset_union_right) hh))
      hE2_lift hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  have _ : Finite (dec.r₂ i₁).Outlet := inferInstance
  refine ⟨⋃ i₂, E2c i₂, ⋃ i₂, E2o i₂, ρ_max, K_body, K_ext, isClosed_iUnion_of_finite hE2c_cl,
    iUnion_mono hE2o_sub,
    iUnion_subset fun i₂ => (hE2c_V i₂).trans sdiff_subset,
    iUnion_mono hE2c_R, iUnion_mono hE2o_O,
    hρmax0, hKb_cpt, hKb_sub, hKe_cpt, hKe_sub,
    fun ρ_base hρ0 hρ_lt {b TW} h1 h2 h3 h4 h5 h6 {sgn} hs hb => ?_⟩
  obtain ⟨G, η_col, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ :=
    hLift ρ_base hρ0 hρ_lt h1 h2 h3 h4 h5 h6 hs hb
  exact ⟨G, η_col, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8,
    fun {c} hc0 hc {β ρ_s} hβ0 hβ hρs0 hρs => by
      rw [dec.eq₂ i₁]; exact hc9 hc0 hc hβ0 hβ hρs0 hρs⟩

end ConcreteModeIILifts

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_towerSupport_split
#print axioms Poincare4DModern.Core.fplus_lift_oaiTower_step_modeII_coreAvoid
#print axioms Poincare4DModern.Core.fplus_lift_oaiTower_step_modeII_extCollar_coreAvoid
#print axioms Poincare4DModern.Core.fplus_Kproj_disj_towerSupport
#print axioms Poincare4DModern.Core.fplus_lift_stage2_child_modeII_coreAvoid
#print axioms Poincare4DModern.Core.fplus_lift_stage2_child_modeII_extCollar_coreAvoid
#print axioms Poincare4DModern.Core.fplus_lift_stage1_child_modeII_extCollar_coreAvoid
