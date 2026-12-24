import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_01_Stage6Lift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — UniDual Part 2A: Full-Support & `K_caps`-Avoiding Tower Lift
(`OAI_SwarmP1BDirect_Step3_UniDual_02A_FullAvoidLift4D`)

Upgrades `FPlus_01B` (`fplus_lift_oaiTower_step_coreAvoid`) and `RouteB_03C1`
(`p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid`) from `fplusTowerBody` (which excluded Stage-6
interiors and external `K_caps`) to **FULL `T.support ∪ K_caps`** avoidance:
1. **`uniDual_fullSupport_split`**: splits FULL `T.support` for ANY admissible tower `T`
   (`.terminal`, `.uncapped`, AND `.partiallyCapped`, including Stage-6 `.first` caps!) into a
   compact `K_in ⊆ T.interiorSupport` plus the collar ray `{T.attachingBoundary.chart (z, 0) | 1 - δ < ‖z‖ ≤ 1}`.
2. **`UniDualFullAvoidSpec` & `UniDualStage6AvoidSpec.toFullAvoid`**: height-`d` polar-lift spec
   with unshifted `Disjoint G.carrier K_caps`, `Disjoint (Φ '' K_body) K_caps`, AND
   `subGrope` / `subGropeRot` 100% disjoint from `Φ '' T.support ∪ K_caps`.
3. **`p1bStep3_uniDual_lift_oaiTower_step_fullAvoid`**: inductive step `d → d + 1` for `.uncapped`
   stages avoiding FULL `T.support ∪ K_caps`.
4. **`p1bStep3_uniDual_lift_oaiTower_step_extCollar_fullAvoid`**: top `extCollar` step producing
   `G : SmoothModelGrope4D b (d + 1)` with exact `extPolarCollarMap` outer collar, unshifted
   `Disjoint G.carrier K_caps`, and `((G.shrinkOuterCollar c).1.subGropeRot β ρ).1.carrier`
   **100% disjoint from `Φ '' (Tower.attach r h).support ∪ K_caps`** (including ALL Stage-6
   surfaces and `.first` caps!).
5. **`p1bStep3_uniDual_lift_stage2_child_extCollar_fullAvoid`**: 3-step tower lift on
   `dec.h₂ i₁ i₂d` parametric over ANY Stage-6 `UniDualStage6AvoidSpec` family (working identically
   for Mode-I untwisted AND unconditional Mode-II!).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Full-Support Splitting & `UniDualFullAvoidSpec` -/

section FullSupportSplit

/-- Splits FULL `T.support` (including `.partiallyCapped` Stage-6 surfaces AND `.first` caps!)
into a compact interior core `K_in ⊆ T.interiorSupport` and the collar ray
`{T.attachingBoundary.chart (z, 0) | 1 - δ < ‖z‖ ≤ 1}`. -/
lemma uniDual_fullSupport_split {T : Tower} (hadm : T.Admissible) {δ : ℝ} (hδ0 : 0 < δ) :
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
      cases m with
      | uncapped =>
          let K_in : Set complexTwoSpace := K_s0 ∪ ⋃ o : r.Outlet, (h o).support
          refine ⟨K_in, hKs0_cpt.union (isCompact_iUnion fun o => (h o).compact_support),
            union_subset hKs0_int hCh_int, fun x hx => ?_⟩
          rcases hx with hr | hch
          · have himg : x ∈ r.surface.image := by
              rcases hr with h1 | ⟨hEq, _⟩
              · exact h1
              · cases hEq
            rcases himg with ⟨s, hs, rfl⟩
            rw [r.surface.sites.mem_surface_iff] at hs
            rcases hs with ⟨z, hz_pd, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · by_cases hle : ‖z‖ ≤ 1 - η / 8
              · exact Or.inl (Or.inl ⟨(r.surface.sites.planeInclusion z, 0),
                  ⟨Or.inl ⟨z, ⟨hz_pd, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩, rfl⟩)
              · refine Or.inr ⟨z, by linarith [not_le.mp hle, min_le_right η₀ δ],
                  mem_closedBall_zero_iff.mp hz_pd.1, ?_⟩
                change r.surface.chart (r.surface.sites.planeInclusion z, 0) =
                  r.surface.attachingBoundary.chart (z, 0)
                rw [r.surface.attachingBoundary_eq]; rfl
            · exact Or.inl (Or.inl ⟨(r.surface.sites.torusInclusion p t, 0),
                ⟨Or.inr (mem_iUnion₂.mpr ⟨p, hp, t, ht, rfl⟩), rfl⟩, rfl⟩)
          · exact Or.inl (Or.inr hch)
      | partiallyCapped =>
          let K_caps_r : Set complexTwoSpace := ⋃ p ∈ r.surface.sites.sites, (r.cap p).image
          have hKcaps_r_cpt : IsCompact K_caps_r :=
            r.surface.sites.finite.isCompact_biUnion fun p _ => (r.cap p).isCompact_image
          have hKcaps_r_int : K_caps_r ⊆ (Tower.attach r h).interiorSupport := by
            refine iUnion₂_subset fun p hp x hx => ?_
            by_cases hcb : x ∈ (r.cap p).attachingBoundary.support
            · rw [(r.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq] at hcb
              exact Tower.stageInterior_subset h (Or.inl (r.surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hcb))
            · exact Tower.stageInterior_subset h (Or.inr ⟨rfl, p, hp, hx, hcb⟩)
          let K_in : Set complexTwoSpace := K_s0 ∪ K_caps_r ∪ ⋃ o : r.Outlet, (h o).support
          refine ⟨K_in, (hKs0_cpt.union hKcaps_r_cpt).union (isCompact_iUnion fun o => (h o).compact_support),
            union_subset (union_subset hKs0_int hKcaps_r_int) hCh_int, fun x hx => ?_⟩
          rcases hx with hr | hch
          · rcases hr with himg | ⟨_, p, hp, hcap_int⟩
            · rcases himg with ⟨s, hs, rfl⟩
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
            · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p, hp, hcap_int.1⟩)))
          · exact Or.inl (Or.inr hch)

/-- Full-support & `K_caps`-avoiding polar lift specification for a tower `T` of height `d`:
- unshifted `G.carrier` avoids `K_caps`,
- `Φ '' K_body` avoids `K_caps`,
- EVERY nonzero `subGrope` AND `subGropeRot` avoids ALL of `Φ '' T.support ∪ K_caps`! -/
def UniDualFullAvoidSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower)
    (W U_box : Set complexTwoSpace) (Φ : complexTwoSpace → M) (K_caps : Set M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        Disjoint (Φ '' K_body) K_caps ∧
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
              b.map p = Φ (T.attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ G : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              Disjoint (SmoothModelGrope4D.carrier G) K_caps ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.capsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound d)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4),
                have hρ32 : ρ ≤ 1 / 32 :=
                  fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' T.support ∪ K_caps) ∧
                Disjoint (G.subGropeRot hα hρs0 hρ32).1.carrier (Φ '' T.support ∪ K_caps))

/-- Base case `d = 0`: every `UniDualStage6AvoidSpec` lifts directly to `UniDualFullAvoidSpec 0`
whenever each Stage-6 outlet child lies in `r₆.support` (automatic for terminal Stage-6 children!). -/
lemma UniDualStage6AvoidSpec.toFullAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {r₆ : TowerStage .partiallyCapped} {h₆ : r₆.Outlet → Tower}
    (hh₆_sub : ∀ o : r₆.Outlet, (h₆ o).support ⊆ r₆.support)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
    (hSpec : UniDualStage6AvoidSpec (K := K) r₆ h₆ W U_box Φ K_caps) :
    UniDualFullAvoidSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ K_caps := by
  have hT_eq : (Tower.attach r₆ h₆).support = r₆.support :=
    Subset.antisymm (union_subset Subset.rfl (iUnion_subset hh₆_sub)) (Tower.stage h₆)
  obtain ⟨η_max, hη0, hη1, hBody⟩ := hSpec
  refine ⟨η_max, hη0, hη1, fun {η} hη_pos hη_lt => ?_⟩
  obtain ⟨ρ_max, K_body, hρ0, hK_cpt, hK_sub, hK_disj, hRun⟩ := hBody hη_pos hη_lt
  refine ⟨ρ_max, K_body, hρ0, hK_cpt, hK_sub, hK_disj,
    fun ρ_base hρb0 hρb_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  obtain ⟨G, _, hW, hG_disjK, hB, hC, hO, hAv⟩ :=
    hRun ρ_base hρb0 hρb_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hG_car_disj : Disjoint (SmoothModelGrope4D.carrier G) K_caps := by
    have hsub : SmoothModelGrope4D.carrier G ⊆ Set.range G.disc.framing := by
      rintro y (hb | hc)
      · rcases hb with ⟨p, rfl⟩; exact ⟨p.1, G.disc.agrees_boundary p⟩
      · exact hc
    exact hG_disjK.mono_left hsub
  refine ⟨G, hW, hG_car_disj, hB, hC, hO, fun hα0 hα hρs0 hρs => ?_⟩
  rw [hT_eq]
  exact hAv hα0 hα hρs0 hρs

end FullSupportSplit

/-! ## Section 2 — Inductive Step `d → d + 1` for `UniDualFullAvoidSpec` -/

section FullAvoidInductiveStep

set_option maxHeartbeats 2800000 in
/-- Inductive Step `d → d + 1` for `UniDualFullAvoidSpec`: lifts any `.uncapped` stage `r` whose
surface avoids `K_caps` over children satisfying `UniDualFullAvoidSpec d`, guaranteeing unshifted
`Disjoint G.carrier K_caps` AND `subGrope` / `subGropeRot` disjoint from FULL
`Φ '' (Tower.attach r h).support ∪ K_caps`! -/
theorem p1bStep3_uniDual_lift_oaiTower_step_fullAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (h : r.Outlet → Tower)
    (hne : r.surface.sites.sites.Nonempty)
    (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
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
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      UniDualFullAvoidSpec (K := K) d (h o) W U_c Φ K_caps) :
    UniDualFullAvoidSpec (K := K) (d + 1) (Tower.attach r h) W U_box Φ K_caps := by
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
  have hWnoK_sub : W_noK ⊆ W := inter_subset_left
  have hr_WnoK : r.surface.image ⊆ W_noK := fun y hy =>
    ⟨hr_W hy, fun hK => Set.disjoint_left.mp hK_disj_r ⟨y, hr_supp_eq.symm ▸ hy, rfl⟩ hK⟩
  let U_noK : Set complexTwoSpace := U_box ∩ Φ ⁻¹' K_capsᶜ
  have hUnoK_o : IsOpen U_noK :=
    (hΦ_cd.continuousOn.mono hUbox_W).isOpen_inter_preimage hUbox_o hK_cl.isOpen_compl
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
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    uniDual_fullSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube0 / 2))
  choose ρ_sep_ho hρsho_pos hSep_ho using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKho_cpt o)
      ((hUc_disj o).mono ((hKho_int o).trans (hUc_int o)) subset_union_left)
  refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
  have hη1 : η < 1 / 2 := lt_trans hη_lt hη₀_half
  have hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp]
  obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface r.surface hne hWnoK_o
      (hΦ_cd.mono hWnoK_sub) (fun y hy => hΦ_bij y hy.1) (hΦ_inj.mono hWnoK_sub)
      hr_WnoK (hW_K.mono_left (image_mono hWnoK_sub)) hη0 hη1 hη_sites
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r.surface.chart ''
    ((r.surface.sites.planeInclusion '' (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_noK := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)), fun hK =>
      Set.disjoint_left.mp hK_disj_r ⟨_, hr_supp_eq.symm ▸ ⟨s, hKs_sub hs, rfl⟩, rfl⟩ hK⟩
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUnoK_o hKs0_sub_U
  have hOsurf_cl_Ubox : closure O_surf ⊆ U_box := hOsurf_cl_sub.trans inter_subset_left
  have hOsurf_cl_disjK : Disjoint (Φ '' closure O_surf) K_caps := by
    rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hK; exact (hOsurf_cl_sub hy).2 hK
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
  choose ρ_c K_c hρc_pos hKc_cpt hKc_sub hKc_disjK hGc using fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert (ρ_tube0 / 2) (insert ρ_Os (insert ρ_side (insert (4 * (1 - η_c / 8))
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
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_Ubox (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    by rw [image_union, image_iUnion]; exact Disjoint.union_left hOsurf_cl_disjK (disjoint_iUnion_left.mpr hKc_disjK),
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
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
  obtain ⟨e, S, hG, hS_WnoK, hS_tube, hS_twoZone, _, hS_torNorm, hS_basis, hS_torus, _, hS_base⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hS_W : S.toThickened.thickening ⊆ Φ '' W := hS_WnoK.trans (image_mono hWnoK_sub)
  have hS_disjK : Disjoint S.toThickened.thickening K_caps := by
    rw [Set.disjoint_left]; intro y hy hK; rcases hS_WnoK hy with ⟨z, hz, rfl⟩; exact hz.2 hK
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
  choose G_x hGx_W hGx_disjK hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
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
    have h1 := hΦ_inj (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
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
      (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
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
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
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
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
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
  have hG_disjK : Disjoint (SmoothModelGrope4D.carrier G) K_caps :=
    Disjoint.mono_left (hcarrier_union G) (Disjoint.union_left (Disjoint.union_left hS_disjK
      (disjoint_iUnion_left.mpr fun j => hGx_disjK (Sum.inl j)))
      (disjoint_iUnion_left.mpr fun j => hGx_disjK (Sum.inr j)))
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
    have h1 := hΦ_inj (hr_W ⟨s, hs, rfl⟩) (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x p hge)))) hEq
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
      have h1 := hΦ_inj ho_src.2 (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x p hge)))) hEq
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
        y ∈ Φ '' K_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc); exact hGx_body x y hb; exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_sib x o' p hne' hge ho'
  refine ⟨G, ?_, hG_disjK, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_caps _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_caps _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      refine Or.inl (hGx_in_K (Sum.inl j) y ?_)
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      refine Or.inl (hGx_in_K (Sum.inr j) y ?_)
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
    have hbody_eq : Φ '' (Tower.attach r h).support =
        Φ '' r.support ∪ ⋃ o : r.Outlet, Φ '' (h o).support := by
      change Φ '' (r.support ∪ ⋃ o, (h o).support) = _
      rw [image_union, image_iUnion]
    have hstage_disj_all : ∀ {b' : FramedDiskBoundary M K} (S' : SmoothModelSurfaceStage4D b'),
        S'.toThickened.thickening ⊆ S.toThickened.thickening →
        Disjoint S'.toThickened.thickening (Φ '' r.surface.image) →
        (∀ (p : ScaledDisk) (_hp : p ∈ r.surface.sites.sites) (f : TorusFactor) (z : ℂ),
          1 - ρ_tube0 < ‖z‖ → ‖z‖ ≤ 1 →
          Φ (r.surface.chart (r.surface.sites.outletChart p f 1 (z, 0))) ∉ S'.toThickened.thickening) →
        Disjoint S'.toThickened.thickening (Φ '' (Tower.attach r h).support ∪ K_caps) := by
      intro _ S' hsub hdisj_r hdisj_ex
      refine Disjoint.union_right ?_ (hS_disjK.mono_left hsub)
      rw [hbody_eq]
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
          (Φ '' (Tower.attach r h).support ∪ K_caps) ∧
        Disjoint ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).1.carrier
          (Φ '' (Tower.attach r h).support ∪ K_caps) := by
      intro j
      have hsubA : ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inl j)).carrier :=
        union_subset_union ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).2.1
          ((G_x (Sum.inl j)).subGrope hαA hρs0 hρ32).2.2.1
      have hsubB : ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inr j)).carrier :=
        union_subset_union ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).2.1
          ((G_x (Sum.inr j)).subGrope hαB hρs0 hρ32).2.2.1
      refine ⟨Disjoint.union_right ?_ ((hGx_disjK (Sum.inl j)).mono_left hsubA),
        Disjoint.union_right ?_ ((hGx_disjK (Sum.inr j)).mono_left hsubB)⟩
      · rw [hbody_eq]
        refine Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubA)
          (disjoint_iUnion_right.mpr fun o' => ?_)
        by_cases he : outOf (Sum.inl j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inl j) hαA0 hαA hρs0 hρA).1.mono_right subset_union_left
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubA
      · rw [hbody_eq]
        refine Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubB)
          (disjoint_iUnion_right.mpr fun o' => ?_)
        by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inr j) hαB0 hαB hρs0 hρB).1.mono_right subset_union_left
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubB
    constructor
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

end FullAvoidInductiveStep

/-! ## Section 3 — `extCollar` Full-Support & `K_caps`-Avoiding Step -/

section ExtCollarFullAvoidStep

private lemma uniDual_shrinkOuterCollar_stage_props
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

private lemma uniDual_subGropeRot_carrier_subset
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

private lemma uniDual_shrinkOuterCollar_subGropeRot_carrier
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
  uniDual_subGropeRot_carrier_subset (G.shrinkOuterCollar hc0 hc).1 hβ hρs0 hρ32

set_option maxHeartbeats 2800000 in
/-- **`extCollar` Full-Support & `K_caps`-Avoiding Tower Step**:
Upgrades `p1bStep3A_lift_oaiTower_step_extCollar_coreAvoid` (`RouteB_03C1`) to avoid FULL
`Φ '' (Tower.attach r h).support ∪ K_caps` (including ALL Stage-6 interiors & `.first` caps!)
while guaranteeing unshifted `Disjoint G.carrier K_caps` and `Disjoint (Φ '' K_body) K_caps`! -/
theorem p1bStep3_uniDual_lift_oaiTower_step_extCollar_fullAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ}
    (r : TowerStage .uncapped) (h : r.Outlet → Tower)
    (hne : r.surface.sites.sites.Nonempty)
    (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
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
    (hChild : ∀ (o : r.Outlet) (U_c : Set complexTwoSpace),
      IsOpen U_c → U_c ⊆ U_box → (h o).interiorSupport ⊆ U_c →
      Disjoint U_c (h o).attachingBoundary.support →
      UniDualFullAvoidSpec (K := K) d (h o) W U_c Φ K_caps)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧ Disjoint (Φ '' K_body) K_caps ∧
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
            Disjoint (SmoothModelGrope4D.carrier G) K_caps ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ Φ '' K_body ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ Φ '' K_body ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (_hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound (d + 1))
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 (d + 1)))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (Φ '' (Tower.attach r h).support ∪ K_caps)) := by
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
  have hWnoK_sub : W_noK ⊆ W := inter_subset_left
  have hr_WnoK : r.surface.image ⊆ W_noK := fun y hy =>
    ⟨hr_W hy, fun hK => Set.disjoint_left.mp hK_disj_r ⟨y, hr_supp_eq.symm ▸ hy, rfl⟩ hK⟩
  let U_noK : Set complexTwoSpace := U_box ∩ Φ ⁻¹' K_capsᶜ
  have hUnoK_o : IsOpen U_noK :=
    (hΦ_cd.continuousOn.mono hUbox_W).isOpen_inter_preimage hUbox_o hK_cl.isOpen_compl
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
  choose η_max_c hηc_pos _ hLift_c using fun o : r.Outlet =>
    hChild o (U_c o) (hUc_o o) (hUc_sub o) (hUc_int o) (hUc_disj_bdy o)
  choose δ_germ hδg_pos hδg_eq using fun o : r.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  choose δ_z hδz_pos _ hδz_eq using fun o : r.Outlet => fplus_sameBoundaryGerm_zero_eq (hadm.entry o)
  obtain ⟨e_r, U_surf, ρ_surf, ρ_tube, he_eq, hsurf_sub, htube_sub_noK, hρsurf_pos, hρtube_pos, h2ρ_le, hSurf⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r.surface hne hWnoK_o
      (hΦ_cd.mono hWnoK_sub) (fun y hy => hΦ_bij y hy.1) (hΦ_inj.mono hWnoK_sub)
      hr_WnoK (hW_K.mono_left (image_mono hWnoK_sub)) hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  have htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r.surface.chart ⁻¹' W :=
    htube_sub_noK.trans (inter_subset_inter_right _ (preimage_mono hWnoK_sub))
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  choose K_ho hKho_cpt hKho_int hKho_split using fun o : r.Outlet =>
    uniDual_fullSupport_split (hadm.sub o) (lt_min (hδz_pos o) (by positivity : 0 < ρ_tube / 2))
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
  have hKs0_sub_U : K_s0 ⊆ U_noK := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hUbox_sub (Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)), fun hK =>
      Set.disjoint_left.mp hK_disj_r ⟨_, hr_supp_eq.symm ▸ ⟨s, hKs_sub hs, rfl⟩, rfl⟩ hK⟩
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUnoK_o hKs0_sub_U
  have hOsurf_cl_Ubox : closure O_surf ⊆ U_box := hOsurf_cl_sub.trans inter_subset_left
  have hOsurf_cl_disjK : Disjoint (Φ '' closure O_surf) K_caps := by
    rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hK; exact (hOsurf_cl_sub hy).2 hK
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
  have hηc_max : ∀ o : r.Outlet, η_c < η_max_c o := fun o => by
    have h1 : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r.Outlet, η_c < δ_germ o := fun o => by
    have h1 : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by
      simp only [S_η, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))
    linarith [hδg_pos o]
  choose ρ_c K_c hρc_pos hKc_cpt hKc_sub hKc_disjK hGc using fun o : r.Outlet => hLift_c o hηc0 (hηc_max o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r.Outlet, K_c o
  let R_all : Finset ℝ :=
    insert ρ_surf (insert (η / 2) (insert (1 / (2 * Real.pi)) (insert δ_pt (insert (ρ_tube / 2)
      (insert ρ_Os (insert ρ_side (insert (4 * (1 - η_c / 8))
        ((Finset.univ.image fun o : r.Outlet => 8 * ρ_c o) ∪
         (Finset.univ.image fun o : r.Outlet => 8 * δ_germ o) ∪
         (Finset.univ.image ρ_sep_b) ∪
         (Finset.univ.image ρ_sep_ho)))))))))
  let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
  have hρmax_pos : 0 < ρ_max := by
    dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        ((⟨o, rfl⟩ | ⟨o, rfl⟩) | ⟨o, rfl⟩) | ⟨o, rfl⟩
    · exact hρsurf_pos
    · positivity
    · positivity
    · exact hδpt_pos
    · positivity
    · exact hρOs_pos
    · exact hρside_pos
    · linarith
    · linarith [hρc_pos o]
    · linarith [hδg_pos o]
    · exact hρsb_pos o
    · exact hρsho_pos o
  refine ⟨ρ_max, K_body, hρmax_pos,
    hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt),
    union_subset hOsurf_cl_Ubox (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o)),
    by rw [image_union, image_iUnion]; exact Disjoint.union_left hOsurf_cl_disjK (disjoint_iUnion_left.mpr hKc_disjK),
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_pt : ρ_base < δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_side : ρ_base < ρ_side := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
  have hρ_c_lt : ∀ o, ρ_base < 8 * ρ_c o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inl ⟨o, rfl⟩))))))))))))
  have hρ_g_lt : ∀ o, ρ_base < 8 * δ_germ o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inl (Or.inr ⟨o, rfl⟩))))))))))))
  have hρ_sb_lt : ∀ o, ρ_base < ρ_sep_b o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Or.inr ⟨o, rfl⟩)))))))))))
  have hρ_sho_lt : ∀ o, ρ_base < ρ_sep_ho o := fun o => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
    simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨o, rfl⟩))))))))))
  obtain ⟨_, e, S, hG, hS_WnoK, hS_tube, hS_twoZone, hS_torNorm, hS_basis, _,
      ⟨η_col, hηcol0, hηcol_le, hS_col⟩, hS_base, hS_tor⟩ :=
    hSurf ρ_base hρ0 hρ_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hS_W : S.toThickened.thickening ⊆ Φ '' W := hS_WnoK.trans (image_mono hWnoK_sub)
  have hS_disjK : Disjoint S.toThickened.thickening K_caps := by
    rw [Set.disjoint_left]; intro y hy hK; rcases hS_WnoK hy with ⟨z, hz, rfl⟩; exact hz.2 hK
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
  choose G_x hGx_W hGx_disjK hGx_body hGx_caps hGx_open hGx_avoid using fun x =>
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
    have h1 := hΦ_inj (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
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
      (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x₂ p₂ hge₂)))) hEq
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
    rcases hGx_open x _ hy_o with ⟨z, hz, rfl⟩ | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sb_lt (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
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
      rcases hGx_open x _ hy_o with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, _, rfl⟩
      · rcases hGx_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
        · exact Set.disjoint_left.mp (hUc_pw fun h => hxy (houtOf_inj h)) (hKc_sub _ hz₁)
            ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz₁))) (hUbox_W (hUc_sub _ (hKc_sub _ hz₂))) hEq.symm) ▸ hKc_sub _ hz₂)
        · exact hKc_disj_col (outOf x) y_idx p₂ (fun h => hxy (houtOf_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc_sub _ hz₁, rfl⟩)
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
  have hG_disjK : Disjoint (SmoothModelGrope4D.carrier G) K_caps := by
    have hcar : SmoothModelGrope4D.carrier G ⊆ S.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.carrier (G.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.carrier (G.childB j)) := by
      rintro y (((h1 | h2) | h3) | (h4 | h5))
      · exact Or.inl (Or.inl h1)
      · rcases mem_iUnion.mp h2 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩))
      · rcases mem_iUnion.mp h3 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl hj⟩)
      · rcases mem_iUnion.mp h4 with ⟨j, hj⟩; exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩))
      · rcases mem_iUnion.mp h5 with ⟨j, hj⟩; exact Or.inr (mem_iUnion.mpr ⟨j, Or.inr hj⟩)
    exact Disjoint.mono_left hcar (Disjoint.union_left (Disjoint.union_left hS_disjK
      (disjoint_iUnion_left.mpr fun j => hGx_disjK (Sum.inl j)))
      (disjoint_iUnion_left.mpr fun j => hGx_disjK (Sum.inr j)))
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
    have h1 := hΦ_inj (hr_W ⟨s, hs, rfl⟩) (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x p hge)))) hEq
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
      have h1 := hΦ_inj ho_src.2 (hUbox_W (hOsurf_cl_Ubox (subset_closure (hCol_in_Osurf x p hge)))) hEq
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
        y ∈ Φ '' K_c (outOf x) ∨
        ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ ((h (outOf x)).attachingBoundary.chart
            (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p)))) := by
      rintro y (hb | hc); exact hGx_body x y hb; exact hGx_caps x y hc
    refine ⟨Set.disjoint_left.mpr fun y hy hr' => ?_, fun o' hne' => Set.disjoint_left.mpr fun y hy ho' => ?_⟩
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases hr' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj (outOf x)) (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.stage h hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_r x p hge (hr_supp_eq ▸ hr')
    · rcases hmem_case y hy with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · rcases ho' with ⟨w, hw, hEq⟩
        exact Set.disjoint_left.mp (hUc_disj_sib (outOf x) o' hne') (hKc_sub _ hz)
          ((hΦ_inj (hT_W (Tower.child_subset h o' hw)) (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hEq) ▸ hw)
      · exact hCol_avoid_sib x o' p hne' hge ho'
  refine ⟨G, η_col, hηcol0, hηcol_le, hS_col, ?_, hG_disjK, ?_, ?_, ?_, ?_⟩
  · refine union_subset (union_subset hS_W (iUnion_subset fun j => hGx_W (Sum.inl j)))
      (iUnion_subset fun j => hGx_W (Sum.inr j))
  · rintro y ((hyS | hA) | hB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inl j) y (hGx_body _ y hj))
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact Or.inl (hGx_in_K (Sum.inr j) y (hGx_body _ y hj))
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact hGx_in_K (Sum.inl j) y (hGx_caps _ y hj)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact hGx_in_K (Sum.inr j) y (hGx_caps _ y hj)
  · rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      refine hGx_in_K (Sum.inl j) y ?_
      rcases hGx_open _ y hj with hK | ⟨p, hge, _, hp⟩; exact Or.inl hK; exact Or.inr ⟨p, hge, hp⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      refine hGx_in_K (Sum.inr j) y ?_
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
    obtain ⟨hScut_base_rel, hScut_tor_eq, hScut_sub_S⟩ := uniDual_shrinkOuterCollar_stage_props G hc0 hc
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
    have hbody_eq : Φ '' (Tower.attach r h).support =
        Φ '' r.support ∪ ⋃ o : r.Outlet, Φ '' (h o).support := by
      change Φ '' (r.support ∪ ⋃ o, (h o).support) = _
      rw [image_union, image_iUnion]
    have hstage_disj : Disjoint (G_cut.stage.rotNegPiDivTwo.subStage hβ200 hρs0 hρ32).toThickened.thickening
        (Φ '' (Tower.attach r h).support ∪ K_caps) := by
      refine Disjoint.union_right ?_
        (hS_disjK.mono_left ((G_cut.stage.rotNegPiDivTwo.subStage_thickening_subset hβ200 hρs0 hρ32).trans hScut_sub_S))
      rw [hbody_eq]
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
          (Φ '' (Tower.attach r h).support ∪ K_caps) ∧
        Disjoint ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1.carrier
          (Φ '' (Tower.attach r h).support ∪ K_caps) := by
      intro j
      have hsubA : ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inl j)).carrier :=
        union_subset_union ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).2.1
          ((G_x (Sum.inl j)).subGrope hβA hρs0 hρ32).2.2.1
      have hsubB : ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).1.carrier ⊆ (G_x (Sum.inr j)).carrier :=
        union_subset_union ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).2.1
          ((G_x (Sum.inr j)).subGrope hβB hρs0 hρ32).2.2.1
      refine ⟨Disjoint.union_right ?_ ((hGx_disjK (Sum.inl j)).mono_left hsubA),
        Disjoint.union_right ?_ ((hGx_disjK (Sum.inr j)).mono_left hsubB)⟩
      · rw [hbody_eq]
        refine Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubA)
          (disjoint_iUnion_right.mpr fun o' => ?_)
        by_cases he : outOf (Sum.inl j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inl j) hβA0 hβA hρs0 hρA).1.mono_right subset_union_left
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubA
      · rw [hbody_eq]
        refine Disjoint.union_right ((hGx_avoid_other _).1.mono_left hsubB)
          (disjoint_iUnion_right.mpr fun o' => ?_)
        by_cases he : outOf (Sum.inr j) = o'
        · rw [← he]; exact (hGx_avoid (Sum.inr j) hβB0 hβB hρs0 hρB).1.mono_right subset_union_left
        · exact ((hGx_avoid_other _).2 o' he).mono_left hsubB
    refine Disjoint.mono_left (uniDual_shrinkOuterCollar_subGropeRot_carrier G hc0 hc hβ hρs0 hρ32)
      (Disjoint.union_left (Disjoint.union_left hstage_disj ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).1
    · exact disjoint_iUnion_left.mpr fun j => (hchild_disj_all j).2

end ExtCollarFullAvoidStep

/-! ## Section 4 — Concrete Height-3 `extCollar` Full-Support Lift on `dec.h₂ i₁ i₂d` -/

section ConcreteStage2ChildLift

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 800000 in
/-- **Full-Support & `K_caps`-Avoiding Height-3 `extCollar` Lift of `dec.h₂ i₁ i₂d`**:
Given ANY Stage-6 `UniDualStage6AvoidSpec` family `hS6` on `dec.h₂ i₁ i₂d` and closed `K_caps`
disjoint from `T6.Φ '' ((dec.h₂ i₁ i₂d).support \ B₆d)`, composes Stages 6 → 5 → 4 → 3 (`extCollar`)
to produce `G_A : SmoothModelGrope4D b 3` whose:
- `G_A.carrier` is **100% disjoint from `K_caps`** (even unshifted!),
- `((G_A.shrinkOuterCollar c).1.subGropeRot β ρ).1.carrier` is **100% disjoint from ALL of
  `T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ K_caps`** (including EVERY Stage 3, 4, 5, AND Stage 6 surface + `.first` cap!),
- outer collar matches `p1bStep3A_extPolarCollarMap` verbatim! -/
theorem p1bStep3_uniDual_lift_stage2_child_extCollar_fullAvoid
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂d : (dec.r₂ i₁).Outlet)
    {U_box : Set complexTwoSpace} {K_caps : Set M}
    (hUo : IsOpen U_box) (hUW : U_box ⊆ T6.W)
    (hSub : (dec.h₂ i₁ i₂d).interiorSupport ⊆ U_box)
    (hK_cl : IsClosed K_caps)
    (hK_disj_rest : Disjoint (T6.Φ '' ((dec.h₂ i₁ i₂d).support \
      ⋃ (i₃ : (dec.r₃ i₁ i₂d).Outlet) (i₄ : (dec.r₄ i₁ i₂d i₃).Outlet)
        (i₅ : (dec.r₅ i₁ i₂d i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet),
        ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support)) K_caps)
    (hS6 : ∀ (i₃ : (dec.r₃ i₁ i₂d).Outlet) (i₄ : (dec.r₄ i₁ i₂d i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂d i₃ i₄).Outlet) (U₅ : Set complexTwoSpace),
      IsOpen U₅ → U₅ ⊆ U_box →
      (dec.r₆ i₁ i₂d i₃ i₄ i₅).interiorSupport ⊆ U₅ →
      Disjoint U₅ (dec.r₆ i₁ i₂d i₃ i₄ i₅).surface.attachingBoundary.support →
      UniDualStage6AvoidSpec (K := OG.obstacleWExt)
        (dec.r₆ i₁ i₂d i₃ i₄ i₅) (dec.h₆ i₁ i₂d i₃ i₄ i₅) T6.W U₅ T6.Φ K_caps)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ (dec.r₃ i₁ i₂d).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
      0 < ρ_max ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧ Disjoint (T6.Φ '' K_body) K_caps ∧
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
            b.map p = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G : SmoothModelGrope4D b 3) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G ⊆ T6.Φ '' T6.W ∧
            Disjoint (SmoothModelGrope4D.carrier G) K_caps ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
              y ∈ T6.Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.h₂ i₁ i₂d).attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G ⊆ T6.Φ '' K_body ∧
            SmoothModelGrope4D.openCapsCarrier G ⊆ T6.Φ '' K_body ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 3))
                linarith
              Disjoint ((G.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1.carrier
                (T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ K_caps)) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hW_K : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hh₂_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W :=
    (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  -- Helper: child `interiorSupport` embeds into parent `interiorSupport`.
  have hChildInt : ∀ {m} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower}
      (_hp : (Tower.attach r_p h_p).Admissible) (o : r_p.Outlet),
      (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := by
    intro m r_p h_p hp o x hx
    refine ⟨Tower.child_subset h_p o hx.1, fun hb => ?_⟩
    have hr : x ∈ r_p.support := subset_union_left (r_p.surface.attachingBoundary_subset_image hb)
    exact hx.2 ((hp.contact o) ▸ ⟨hr, hx.1⟩)
  -- Helper: every Stage-6 `.second` circle `B₆d` lies inside `(dec.h₅ ...).interiorSupport`, hence disjoint from Stages 3, 4, 5!
  let B₆d : Set complexTwoSpace :=
    ⋃ (i₃ : (dec.r₃ i₁ i₂d).Outlet) (i₄ : (dec.r₄ i₁ i₂d i₃).Outlet)
      (i₅ : (dec.r₅ i₁ i₂d i₃ i₄).Outlet) (o : (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet),
      ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support
  have hB₆d_disj_r3 : Disjoint (dec.r₃ i₁ i₂d).support B₆d := by
    refine disjoint_iUnion_right.mpr fun i₃ => disjoint_iUnion_right.mpr fun i₄ =>
      disjoint_iUnion_right.mpr fun i₅ => disjoint_iUnion_right.mpr fun o => ?_
    have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)).Admissible := dec.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)).Admissible := dec.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
    have hsub6 : ((dec.r₆ i₁ i₂d i₃ i₄ i₅).outletCircle o).support ⊆ (dec.h₅ i₁ i₂d i₃ i₄ i₅).interiorSupport := by
      rw [dec.eq₆ i₁ i₂d i₃ i₄ i₅]
      intro x hx
      exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ i₁ i₂d i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hx))
    have hsub5 : (dec.h₅ i₁ i₂d i₃ i₄ i₅).interiorSupport ⊆ (dec.h₄ i₁ i₂d i₃ i₄).interiorSupport := by
      rw [dec.eq₅ i₁ i₂d i₃ i₄]; exact hChildInt ha₅ i₅
    have hsub4 : (dec.h₄ i₁ i₂d i₃ i₄).interiorSupport ⊆ (dec.h₃ i₁ i₂d i₃).interiorSupport := by
      rw [dec.eq₄ i₁ i₂d i₃]; exact hChildInt ha₄ i₄
    exact (ha₃.interior_disjoint i₃).symm.mono_right (hsub6.trans (hsub5.trans hsub4))
  have hB₆d_disj_r4 : ∀ i₃, Disjoint (dec.r₄ i₁ i₂d i₃).support B₆d := fun i₃ => by
    have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)).Admissible := dec.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
    refine disjoint_iUnion_right.mpr fun i₃' => disjoint_iUnion_right.mpr fun i₄' =>
      disjoint_iUnion_right.mpr fun i₅' => disjoint_iUnion_right.mpr fun o' => ?_
    have ha₄' : (Tower.attach (dec.r₄ i₁ i₂d i₃') (dec.h₄ i₁ i₂d i₃')).Admissible := dec.eq₄ i₁ i₂d i₃' ▸ ha₃.sub i₃'
    have ha₅' : (Tower.attach (dec.r₅ i₁ i₂d i₃' i₄') (dec.h₅ i₁ i₂d i₃' i₄')).Admissible := dec.eq₅ i₁ i₂d i₃' i₄' ▸ ha₄'.sub i₄'
    have hsub6 : ((dec.r₆ i₁ i₂d i₃' i₄' i₅').outletCircle o').support ⊆ (dec.h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport := by
      rw [dec.eq₆ i₁ i₂d i₃' i₄' i₅']
      intro x hx; exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ i₁ i₂d i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 hx))
    have hsub5 : (dec.h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport ⊆ (dec.h₄ i₁ i₂d i₃' i₄').interiorSupport := by
      rw [dec.eq₅ i₁ i₂d i₃' i₄']; exact hChildInt ha₅' i₅'
    by_cases h3 : i₃ = i₃'
    · subst h3
      exact (ha₄.interior_disjoint i₄').symm.mono_right (hsub6.trans hsub5)
    · have hsub4' : (dec.h₄ i₁ i₂d i₃' i₄').interiorSupport ⊆ (dec.h₃ i₁ i₂d i₃').interiorSupport := by
        rw [dec.eq₄ i₁ i₂d i₃']; exact hChildInt ha₄' i₄'
      have hr4_sub : (dec.r₄ i₁ i₂d i₃).support ⊆ (dec.h₃ i₁ i₂d i₃).support := by
        rw [dec.eq₄ i₁ i₂d i₃]; exact Tower.stage _
      exact (ha₃.sibling_interior_disjoint (Ne.symm h3)).symm.mono hr4_sub (hsub6.trans (hsub5.trans hsub4'))
  have hK_disj_r3 : Disjoint (T6.Φ '' (dec.r₃ i₁ i₂d).support) K_caps := by
    have hsub : (dec.r₃ i₁ i₂d).support ⊆ (dec.h₂ i₁ i₂d).support \ B₆d := by
      intro x hx
      refine ⟨?_, Set.disjoint_left.mp hB₆d_disj_r3 hx⟩
      rw [dec.eq₃ i₁ i₂d]; exact Tower.stage _ hx
    exact hK_disj_rest.mono_left (image_mono hsub)
  rw [dec.eq₃ i₁ i₂d] at hSub hh₂_W ⊢
  refine p1bStep3_uniDual_lift_oaiTower_step_extCollar_fullAvoid (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)
    (by obtain ⟨x⟩ := dec.ne₃ i₁ i₂d; exact ⟨x.1, x.2⟩) ha₃
    T6.openW T6.smooth T6.regular T6.injective hh₂_W hW_K hUo hUW hSub hK_cl hK_disj_r3 ?_
    hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  intro i₃ U₃ hU₃_o hU₃_sub hU₃_int _
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)).Admissible := dec.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
  have hh₃_W : (dec.h₃ i₁ i₂d i₃).support ⊆ T6.W := (Tower.child_subset (dec.h₃ i₁ i₂d) i₃).trans hh₂_W
  have hK_disj_r4 : Disjoint (T6.Φ '' (dec.r₄ i₁ i₂d i₃).support) K_caps := by
    have hsub : (dec.r₄ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support \ B₆d := by
      intro x hx
      refine ⟨?_, Set.disjoint_left.mp (hB₆d_disj_r4 i₃) hx⟩
      rw [dec.eq₃ i₁ i₂d]
      refine Tower.child_subset (dec.h₃ i₁ i₂d) i₃ ?_
      rw [dec.eq₄ i₁ i₂d i₃]; exact Tower.stage _ hx
    exact hK_disj_rest.mono_left (image_mono hsub)
  rw [dec.eq₄ i₁ i₂d i₃] at hU₃_int hh₃_W ⊢
  refine p1bStep3_uniDual_lift_oaiTower_step_fullAvoid (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)
    (by obtain ⟨x⟩ := dec.ne₄ i₁ i₂d i₃; exact ⟨x.1, x.2⟩) ha₄
    T6.openW T6.smooth T6.regular T6.injective hh₃_W hW_K hU₃_o (hU₃_sub.trans hUW) hU₃_int
    hK_cl hK_disj_r4 ?_
  intro i₄ U₄ hU₄_o hU₄_sub hU₄_int _
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)).Admissible := dec.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
  have hh₄_W : (dec.h₄ i₁ i₂d i₃ i₄).support ⊆ T6.W := (Tower.child_subset (dec.h₄ i₁ i₂d i₃) i₄).trans hh₃_W
  have hB₆d_disj_r5 : Disjoint (dec.r₅ i₁ i₂d i₃ i₄).support B₆d := by
    refine disjoint_iUnion_right.mpr fun i₃' => disjoint_iUnion_right.mpr fun i₄' =>
      disjoint_iUnion_right.mpr fun i₅' => disjoint_iUnion_right.mpr fun o' => ?_
    have ha₄' : (Tower.attach (dec.r₄ i₁ i₂d i₃') (dec.h₄ i₁ i₂d i₃')).Admissible := dec.eq₄ i₁ i₂d i₃' ▸ ha₃.sub i₃'
    have ha₅' : (Tower.attach (dec.r₅ i₁ i₂d i₃' i₄') (dec.h₅ i₁ i₂d i₃' i₄')).Admissible := dec.eq₅ i₁ i₂d i₃' i₄' ▸ ha₄'.sub i₄'
    have hsub6 : ((dec.r₆ i₁ i₂d i₃' i₄' i₅').outletCircle o').support ⊆ (dec.h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport := by
      rw [dec.eq₆ i₁ i₂d i₃' i₄' i₅']
      intro x hx; exact Tower.stageInterior_subset _ (Or.inl ((dec.r₆ i₁ i₂d i₃' i₄' i₅').surface.outgoingBoundary_subset_interior o'.1 hx))
    by_cases h3 : i₃ = i₃'
    · subst h3
      by_cases h4 : i₄ = i₄'
      · subst h4
        exact (ha₅.interior_disjoint i₅').symm.mono_right hsub6
      · have hsub5' : (dec.h₅ i₁ i₂d i₃ i₄' i₅').interiorSupport ⊆ (dec.h₄ i₁ i₂d i₃ i₄').interiorSupport := by
          rw [dec.eq₅ i₁ i₂d i₃ i₄']; exact hChildInt ha₅' i₅'
        have hr5_sub : (dec.r₅ i₁ i₂d i₃ i₄).support ⊆ (dec.h₄ i₁ i₂d i₃ i₄).support := by
          rw [dec.eq₅ i₁ i₂d i₃ i₄]; exact Tower.stage _
        exact (ha₄.sibling_interior_disjoint (Ne.symm h4)).symm.mono hr5_sub (hsub6.trans hsub5')
    · have hsub5' : (dec.h₅ i₁ i₂d i₃' i₄' i₅').interiorSupport ⊆ (dec.h₄ i₁ i₂d i₃' i₄').interiorSupport := by
        rw [dec.eq₅ i₁ i₂d i₃' i₄']; exact hChildInt ha₅' i₅'
      have hsub4' : (dec.h₄ i₁ i₂d i₃' i₄').interiorSupport ⊆ (dec.h₃ i₁ i₂d i₃').interiorSupport := by
        rw [dec.eq₄ i₁ i₂d i₃']; exact hChildInt ha₄' i₄'
      have hr5_sub : (dec.r₅ i₁ i₂d i₃ i₄).support ⊆ (dec.h₃ i₁ i₂d i₃).support := by
        rw [dec.eq₄ i₁ i₂d i₃]; exact (dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.stage _).trans (Tower.child_subset _ i₄)
      exact (ha₃.sibling_interior_disjoint (Ne.symm h3)).symm.mono hr5_sub
        (hsub6.trans (hsub5'.trans hsub4'))
  have hK_disj_r5 : Disjoint (T6.Φ '' (dec.r₅ i₁ i₂d i₃ i₄).support) K_caps := by
    have hsub : (dec.r₅ i₁ i₂d i₃ i₄).support ⊆ (dec.h₂ i₁ i₂d).support \ B₆d := by
      intro x hx
      refine ⟨?_, Set.disjoint_left.mp hB₆d_disj_r5 hx⟩
      rw [dec.eq₃ i₁ i₂d]
      refine Tower.child_subset (dec.h₃ i₁ i₂d) i₃ ?_
      rw [dec.eq₄ i₁ i₂d i₃]
      refine Tower.child_subset (dec.h₄ i₁ i₂d i₃) i₄ ?_
      rw [dec.eq₅ i₁ i₂d i₃ i₄]; exact Tower.stage _ hx
    exact hK_disj_rest.mono_left (image_mono hsub)
  rw [dec.eq₅ i₁ i₂d i₃ i₄] at hU₄_int hh₄_W ⊢
  refine p1bStep3_uniDual_lift_oaiTower_step_fullAvoid (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)
    (by obtain ⟨x⟩ := dec.ne₅ i₁ i₂d i₃ i₄; exact ⟨x.1, x.2⟩) ha₅
    T6.openW T6.smooth T6.regular T6.injective hh₄_W hW_K hU₄_o (hU₄_sub.trans (hU₃_sub.trans hUW)) hU₄_int
    hK_cl hK_disj_r5 ?_
  intro i₅ U₅ hU₅_o hU₅_sub hU₅_int hU₅_disj
  have ha₆ : (Tower.attach (dec.r₆ i₁ i₂d i₃ i₄ i₅) (dec.h₆ i₁ i₂d i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hh₆_sub : ∀ o : (dec.r₆ i₁ i₂d i₃ i₄ i₅).Outlet,
      (dec.h₆ i₁ i₂d i₃ i₄ i₅ o).support ⊆ (dec.r₆ i₁ i₂d i₃ i₄ i₅).support := fun o => by
    have hsup : (dec.h₆ i₁ i₂d i₃ i₄ i₅ o).support = (dec.h₆ i₁ i₂d i₃ i₄ i₅ o).attachingBoundary.support := by
      conv_lhs => rw [dec.leaf₆ i₁ i₂d i₃ i₄ i₅ o]
      rfl
    rw [hsup, (ha₆.entry o).framedCircle_image_eq]
    exact ((dec.r₆ i₁ i₂d i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1).trans
      (sdiff_subset.trans subset_union_left)
  rw [dec.eq₆ i₁ i₂d i₃ i₄ i₅] at hU₅_int hU₅_disj ⊢
  exact (hS6 i₃ i₄ i₅ U₅ hU₅_o (hU₅_sub.trans (hU₄_sub.trans hU₃_sub))
    ((Tower.stageInterior_subset _).trans hU₅_int) hU₅_disj).toFullAvoid hh₆_sub

end ConcreteStage2ChildLift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniDual_fullSupport_split
#print axioms Poincare4DModern.Core.UniDualStage6AvoidSpec.toFullAvoid
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_lift_oaiTower_step_fullAvoid
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_lift_oaiTower_step_extCollar_fullAvoid
#print axioms Poincare4DModern.Core.p1bStep3_uniDual_lift_stage2_child_extCollar_fullAvoid
