import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03C1_ExtCollarLiftAndKproj4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6OuterContract4D

/-!
# Pillar 1B Direct V2 Step 3A — Step 0 / Step 3 Shared Shifted Outer Lift Base (`03A1`)
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_03A1_Stage6ShiftedBase4D`)

Provides the core-avoiding Stage-6 `.second` outer-contraction base case (`d = 0`) and height-`4 → 2`
contraction shared by BOTH BKKPR Prop. 18.1 **Step 0** (`S_raw` on `dec.h₁ i₁d` using `S0.cap7_gp`)
and **Step 3** (`F_-^2` on `dec₂.h₂ i₁ i₂⁺` using contracted `G7_pos₂`):

1. **`p1bStep3_towerSupport_split`**: splits ANY admissible `T.support` (including Stage-6 `.first`
   caps!) into compact `K_in ⊆ T.interiorSupport` plus the outer collar `T.attachingBoundary.chart (z, 0)`.
2. **`P1BStep3ShiftedOuterLiftSpec`**: inductive specification pairing an unshifted `G_body` with a
   shifted-grope factory `mkShifted (β, ρ)` whose `bodyCarrier = (G_body.subGrope β ρ).1.bodyCarrier`
   and whose entire `carrier` avoids `Z_avoid` (with zero `.first`-cap twist obstruction!).
3. **`p1bStep3_shiftedOuter_stage6_base`**: proves `P1BStep3ShiftedOuterLiftSpec 0` for any
   `r₆ : TowerStage .partiallyCapped` + external caps `C_out o` on `.second` avoiding `Z_avoid`
   (handling both `r₆.surface.sites.sites.Nonempty` via shift-then-`asymmetricContractSurfaceStageB`
   and `r₆.surface.sites.sites = ∅` via direct `thickenedBase` polar cap!).
4. **`p1bStep3_contract_height4_to_height2_avoid`**: contracts any height-4 `SmoothModelGrope4D b 4`
   down to height-2 `SmoothModelGrope4D b 2` via `asymmetricContractGrope` on Stage-3 children,
   preserving Stage-1 & Stage-2 `bodyCarrier` and avoiding `Z_avoid`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Full `T.support` Splitting, Collar Bounds & `P1BStep3ShiftedOuterLiftSpec` -/

section SupportSplitAndSpec

/-- Splits ANY admissible `T.support` (including Stage-6 `.first` caps!) into compact
`K_in ⊆ T.interiorSupport` plus the outer collar `1 - δ < ‖z‖ ≤ 1` on `T.attachingBoundary`. -/
lemma p1bStep3_towerSupport_split {T : Tower} (hadm : T.Admissible) {δ : ℝ} (hδ0 : 0 < δ) :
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
      have : Finite r.Outlet := inferInstance
      let K_caps : Set complexTwoSpace :=
        match m with
        | .uncapped => ∅
        | .partiallyCapped => ⋃ p ∈ r.surface.sites.sites, (r.cap p).image
      have hKcaps_cpt : IsCompact K_caps := by
        cases m
        · exact isCompact_empty
        · exact r.surface.sites.finite.isCompact_biUnion fun p _ => (r.cap p).isCompact_image
      have hKcaps_int : K_caps ⊆ (Tower.attach r h).interiorSupport := by
        cases m
        · exact empty_subset _
        · intro x hx
          rcases mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
          refine ⟨?_, fun hb => ?_⟩
          · by_cases hcb : x ∈ (r.cap p).attachingBoundary.support
            · rw [(r.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq] at hcb
              exact Tower.stage h (Or.inl (r.surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hcb).1)
            · exact Tower.stage h (Or.inr ⟨rfl, ⟨p, hp, ⟨hxp, hcb⟩⟩⟩)
          · by_cases hcb : x ∈ (r.cap p).attachingBoundary.support
            · rw [(r.boundaryMatches rfl ⟨p, hp⟩).framedCircle_image_eq] at hcb
              exact (r.surface.outgoingBoundary_subset_interior (⟨p, hp⟩, .first) hcb).2 hb
            · exact Set.disjoint_left.mp (r.disjointFromSurface rfl p hp)
                (r.surface.attachingBoundary_subset_image hb) ⟨hxp, hcb⟩
      let K_in : Set complexTwoSpace := K_s0 ∪ K_caps ∪ ⋃ o : r.Outlet, (h o).support
      refine ⟨K_in, (hKs0_cpt.union hKcaps_cpt).union (isCompact_iUnion fun o => (h o).compact_support), ?_, ?_⟩
      · refine union_subset (union_subset ?_ hKcaps_int) (iUnion_subset fun o x hx => ?_)
        · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          exact Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
            Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
        · refine ⟨Tower.child_subset h o hx, fun hb => ?_⟩
          have hr : x ∈ r.support := subset_union_left (r.surface.attachingBoundary_subset_image hb)
          have hc : x ∈ (h o).attachingBoundary.support := (hadm.contact o) ▸ ⟨hr, hx⟩
          rw [(hadm.entry o).framedCircle_image_eq] at hc
          exact (r.surface.outgoingBoundary_subset_interior o.1 hc).2 hb
      · intro x hx
        rcases hx with hr | hch
        · rcases hr with ⟨s, hs, rfl⟩ | ⟨hm, hcap⟩
          · rcases hs with ⟨z, hz, rfl⟩ | htor
            · by_cases hle : ‖z‖ ≤ 1 - η / 8
              · left; left; left
                exact ⟨(r.surface.sites.planeInclusion z, 0),
                  ⟨Or.inl ⟨z, ⟨hz, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩, rfl⟩
              · right; push Not at hle
                refine ⟨z, by linarith [min_le_right η₀ δ], mem_closedUnitDisk_iff.mp hz.1, ?_⟩
                rw [Tower.attachingBoundary, r.surface.attachingBoundary_eq]; rfl
            · left; left; left
              exact ⟨(s, 0), ⟨Or.inr htor, rfl⟩, rfl⟩
          · subst hm; left; left; right
            rcases hcap with ⟨p, hp, hxp⟩
            exact mem_iUnion₂.mpr ⟨p, hp, hxp.1⟩
        · rcases mem_iUnion.mp hch with ⟨o, ho⟩
          left; right; exact mem_iUnion.mpr ⟨o, ho⟩

/-- Outer-band radial bound for `p1bStep3_polarCollarMap`: if `1 - η / 2 < ‖u‖ ≤ 1` and `‖v‖ ≤ 1`,
then `|‖w.1‖ - 1| ≤ η / 2 + ρ` and `‖w.2‖ ≤ 2 * ρ`. -/
lemma p1bStep3_polarCollarMap_outerBand_dist {η ρ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) (hρ_rad : ρ < (1 - η / 2) / 2)
    {z : Euc4} (hu_gt : 1 - η / 2 < ‖(euc4ToEuc2Prod z).1‖)
    (hu_le : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hv_le : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    let w := p1bStep3_polarCollarMap η ρ sgn z
    |‖w.1‖ - 1| ≤ η / 2 + ρ ∧ ‖w.2‖ ≤ 2 * ρ := by
  intro w
  have hz_eq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
    (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 hη1 hρ0 hsgn hρ_rad hu_le hv_le
  rw [← hz_eq] at hbd
  refine ⟨?_, hbd.2.1⟩
  have houter := p1bStep3_polarCollarMap_eq_outer (η := η) (ρ := ρ) (sgn := sgn) hu_gt
  set u := (euc4ToEuc2Prod z).1
  set v := (euc4ToEuc2Prod z).2
  set rn := p1bStep3_radNorm2D η ρ sgn ‖u‖ (v 1)
  have hu_pos : 0 < ‖u‖ := by linarith
  have hχ1 : p1bStep3_collarChi η ‖u‖ ≤ 1 := Real.smoothTransition.le_one _
  have hχ0 : 0 ≤ p1bStep3_collarChi η ‖u‖ := Real.smoothTransition.nonneg _
  have hcos1 : Real.cos (v 1 / 8) ≤ 1 := Real.cos_le_one _
  have hrn_ge : 1 - η / 2 - ρ ≤ rn.1 := by
    dsimp only [rn, p1bStep3_radNorm2D]
    have hmul : ρ * p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) ≤ ρ := by
      have h1 : p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8) ≤ 1 := by
        calc p1bStep3_collarChi η ‖u‖ * Real.cos (v 1 / 8)
            ≤ p1bStep3_collarChi η ‖u‖ * 1 := mul_le_mul_of_nonneg_left hcos1 hχ0
          _ ≤ 1 := by linarith
      nlinarith
    linarith
  have hrn_pos : 0 < rn.1 := by linarith
  have hw1_norm : ‖w.1‖ = rn.1 := by
    have h1 : w.1 = (rn.1 / ‖u‖) • euc2ToComplex_A9 u := congrArg Prod.fst houter
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hrn_pos hu_pos), euc2ToComplex_A9.norm_map]
    field_simp [hu_pos.ne']
  rw [hw1_norm, abs_le]
  have hw1_le : rn.1 ≤ 1 := by rw [← hw1_norm]; exact hbd.1.trans hu_le
  constructor <;> linarith

/-- Splits a Stage-6 `.first` cap `(r₆.cap p).image` into compact `K_in ⊆ (r₆.cap p).interiorImage`
(disjoint from `r₆.surface.image`) plus the zero-section `.first` outlet collar
`r₆.surface.chart (r₆.surface.sites.outletChart p .first 1 (z, 0))` (`1 - δ < ‖z‖ ≤ 1`),
uniformly for ANY normal-bundle twist `outletRotation (p, .first) ∈ ℤ` (since `rotateNormal a (z, 0) = (z, 0)`)! -/
lemma p1bStep3_stage6_cap_split_collar (r₆ : TowerStage .partiallyCapped)
    (p : r₆.surface.sites.sites) {δ_lim : ℝ} (hδ_lim : 0 < δ_lim) :
    ∃ K_in : Set complexTwoSpace,
      IsCompact K_in ∧ Disjoint K_in r₆.surface.image ∧
      ∀ y ∈ (r₆.cap p.1).image,
        y ∈ K_in ∨
        ∃ z : ℂ, 1 - δ_lim < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
          y = r₆.surface.chart (r₆.surface.sites.outletChart p.1 .first 1 (z, 0)) := by
  classical
  have hgerm : SameBoundaryGerm (r₆.cap p.1).attachingBoundary.chart
      (r₆.surface.outgoingBoundary (p, .first)).chart := r₆.boundaryMatches rfl p
  obtain ⟨V_g, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
  obtain ⟨V_g', hVg'_open, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
  obtain ⟨δ_g, hδg_pos, hδg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg'_open hVg'_sub
  let δ : ℝ := min (δ_g / 2) (min δ_lim (1 / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min hδ_lim (by norm_num))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hCap_empty : (r₆.cap p.1).sites.sites = ∅ := r₆.capsHaveNoSites rfl p.1 p.2
  have hpd_eq : (r₆.cap p.1).sites.puncturedDisk = closedUnitDisk := by
    ext z; simp [HandleSites.puncturedDisk, HandleSites.puncturedPlane, HandleSites.remainingPlane, hCap_empty]
  let K_in : Set complexTwoSpace :=
    (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKin_sub_int : K_in ⊆ (r₆.cap p.1).interiorImage := by
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
    have hz_pd : z ∈ (r₆.cap p.1).sites.puncturedDisk := hpd_eq.symm ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le
    refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z, (r₆.cap p.1).sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
    rintro ⟨u, hu, hEq⟩
    rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
    have hu_pd : u.1 ∈ (r₆.cap p.1).sites.puncturedDisk := hpd_eq.symm ▸ mem_closedUnitDisk_iff.mpr hu1.le
    have hEq' : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion u.1) =
        (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) := by
      have hEq0 : (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion u.1, u.2) =
          (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion z, 0) := hEq
      rwa [hu2] at hEq0
    have hpl := (r₆.cap p.1).embeddingOn_parametrization.injOn
      ((r₆.cap p.1).sites.plane_mem_surface hu_pd) ((r₆.cap p.1).sites.plane_mem_surface hz_pd) hEq'
    have hz_eq := (r₆.cap p.1).sites.diffeoOn_planeInclusion.injOn
      ((r₆.cap p.1).sites.puncturedDisk_subset_chart hu_pd)
      ((r₆.cap p.1).sites.puncturedDisk_subset_chart hz_pd) hpl
    rw [← hz_eq] at hz_lt1; linarith
  have hKin_cpt : IsCompact K_in := by
    have hcont : ContinuousOn (r₆.cap p.1).attachingBoundary.chart
        (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
      have heq : (r₆.cap p.1).attachingBoundary.chart = (r₆.cap p.1).chart ∘ (r₆.cap p.1).sites.thickenedBase := rfl
      rw [heq]
      refine (r₆.cap p.1).diffeoOn.cont.comp ((r₆.cap p.1).sites.thickenedBase_diffeoOn.cont.mono ?_) ?_
      · rintro ⟨z, w⟩ ⟨hz, hw⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hpd_eq.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), rfl⟩
      · rintro ⟨z, w⟩ ⟨hz, hw⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨(r₆.cap p.1).sites.plane_mem_surface
          (hpd_eq.symm ▸ mem_closedUnitDisk_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by linarith))), rfl⟩
    exact ((isCompact_closedBall (0 : ℂ) (1 - δ)).prod isCompact_singleton).image_of_continuousOn hcont
  have hKin_disj : Disjoint K_in r₆.surface.image :=
    (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left hKin_sub_int
  refine ⟨K_in, hKin_cpt, hKin_disj, fun y hy => ?_⟩
  by_cases hyK : y ∈ K_in
  · exact Or.inl hyK
  · right
    rcases hy with ⟨s, hs, rfl⟩
    rcases hs with ⟨z, hz, rfl⟩ | htor
    · have hz_gt : 1 - δ < ‖z‖ := by
        by_contra hle; push Not at hle
        exact hyK ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩
      have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz.1
      have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
      have hz_Vg : (z, (0 : ℂ)) ∈ V_g := hVg'_mem (hδg_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have hsc := scale_radialDirection z
          have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
            rw [sub_smul, one_smul, hsc]
          rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
          have hδ_g2 : δ ≤ δ_g / 2 := min_le_left _ _
          linarith⟩))
      have hEq_ch := hVg_eq (z, 0) hz_Vg
      have hrot_eq : r₆.surface.sites.outletChart p.1 .first (r₆.surface.outletRotation (p, .first)) (z, 0) =
          r₆.surface.sites.outletChart p.1 .first 1 (z, 0) := by
        simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_base]
      refine ⟨z, lt_of_le_of_lt (by linarith [(min_le_right (δ_g / 2) _).trans (min_le_left δ_lim (1 / 2))]) hz_gt,
        hz_le, ?_⟩
      change (r₆.cap p.1).attachingBoundary.chart (z, 0) = _
      rw [hEq_ch, FramedSurface.outgoingBoundary_eq, Function.comp_apply, hrot_eq]
    · rcases mem_iUnion₂.mp htor with ⟨q, hq, _⟩
      rw [hCap_empty] at hq; exact hq.elim

/-- **Shifted Outer-Contracted Polar Lift Specification (`P1BStep3ShiftedOuterLiftSpec`)**:
Pairs an unshifted `G_body : SmoothModelGrope4D b d` (for Stages `1..d` body tracking) with a
shifted-grope factory producing for EVERY nonzero `(β, ρ)` (`0 < |β| ≤ gropeShiftBound d`,
`0 < ρ ≤ |Real.sin β| / 4`) a `G_sh : SmoothModelGrope4D (b.subDisc β ρ) d` whose `bodyCarrier`
equals `(G_body.subGrope β ρ).1.bodyCarrier` identically and whose entire `carrier` avoids `Z_avoid`! -/
def P1BStep3ShiftedOuterLiftSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) (E_caps E_open Z_avoid : Set M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        IsCompact K_ext ∧ K_ext ⊆ E_open ∧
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
            ∃ G_body : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G_body ⊆ Φ '' W ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G_body,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G_body,
                y ∈ Φ '' K_body ∪ K_ext ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {β ρ : ℝ} (hβ0 : 0 < |β|) (hβ : |β| ≤ gropeShiftBound d)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin β| / 4),
                have hβ16 : |β| ≤ 1 / 16 := (hβ.trans (gropeShiftBound_le_200 d)).trans (by norm_num)
                have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hβ16 hρs
                ∃ G_sh : SmoothModelGrope4D (b.subDisc hβ16 hρs0 hρ32) d,
                  SmoothModelGrope4D.bodyCarrier G_sh =
                    SmoothModelGrope4D.bodyCarrier (G_body.subGrope hβ hρs0 hρ32).1 ∧
                  SmoothModelGrope4D.capsCarrier G_sh ⊆
                    Φ '' K_body ∪ E_caps ∪
                    (Φ '' (T.attachingBoundary.chart ''
                      (p1bStep3_polarCollarMap η ρ_base sgn ''
                        (TW '' (handleToEuc4 '' {p : StandardHandle | 1 - η / 8 ≤ ‖(p.1 : Euc2)‖}))))) ∧
                  SmoothModelGrope4D.openCapsCarrier G_sh ⊆
                    Φ '' K_body ∪ K_ext ∪
                    (Φ '' (T.attachingBoundary.chart ''
                      (p1bStep3_polarCollarMap η ρ_base sgn ''
                        (TW '' (handleToEuc4 '' {p : StandardHandle | 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1}))))) ∧
                  Disjoint G_sh.carrier Z_avoid ∧
                  Disjoint (SmoothModelGrope4D.openCapsCarrier G_sh) (SmoothModelGrope4D.bodyCarrier G_body))

end SupportSplitAndSpec

/-! ## Section 2 — Stage-6 Base Case (`d = 0`, Empty & Nonempty Sites) -/

section Stage6ShiftedBase

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Direct smooth cap on an empty-sites Stage-6 `r₆` (`r₆.surface.sites.sites = ∅`), whose framing
equals `Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))`
at **every** `p : StandardHandle` (so `C.subCap β ρ` automatically avoids `Φ '' r₆.surface.image`
and any collar-avoiding `Z_avoid`!). -/
private theorem p1bStep3_stage6_empty_directCap
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (hEmpty : r₆.surface.sites.sites = ∅)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    ∃ (K_in : Set complexTwoSpace) (ρ_max : ℝ),
      IsCompact K_in ∧ K_in ⊆ U_box ∧ 0 < ρ_max ∧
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
            b.map p = Φ (r₆.surface.attachingBoundary.chart
              (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C : SmoothCap4D b,
            (∀ p : StandardHandle,
              C.disc.framing p =
                Φ (r₆.surface.attachingBoundary.chart
                  (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
            (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 - η / 8 → C.disc.framing p ∈ Φ '' K_in) ∧
            (∀ p : StandardHandle, p.2.1 1 ≠ 0 → C.disc.framing p ∉ Φ '' r₆.surface.image) := by
  classical
  have hr₆_img_W : r₆.surface.image ⊆ W := subset_union_left.trans hr₆_W
  obtain ⟨e_r, U_surf, O_base, _, ρ_tube, _, he_dif, he_eq, _, hsurf_sub, hρt_pos, htube_sub,
      hOb_open, hOb_pd, hOb_pcs, hOb_surf, _, _, _, _⟩ :=
    p1bStep3_oai_stage_openTube r₆.surface hWo hr₆_img_W
  have hpd_eq : r₆.surface.sites.puncturedDisk = closedUnitDisk := by
    ext z; simp [HandleSites.puncturedDisk, HandleSites.puncturedPlane, HandleSites.remainingPlane, hEmpty]
  have hcb1_Ob : closedBall (0 : ℂ) 1 ⊆ O_base := fun z hz => hOb_pd (hpd_eq.symm ▸ hz)
  obtain ⟨ε_d, hεd_pos, hεd_thick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hOb_open hcb1_Ob
  let K_c0 : Set complexTwoSpace := r₆.surface.attachingBoundary.chart ''
    (closedBall (0 : ℂ) (1 - η / 8) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKc0_sub_U : K_c0 ⊆ U_box := by
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_lt1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)
    have hz_pd : z ∈ r₆.surface.sites.puncturedDisk := hpd_eq.symm ▸ mem_closedUnitDisk_iff.mpr hz_lt1.le
    refine hUbox_sub (Or.inl ⟨⟨r₆.surface.sites.planeInclusion z, r₆.surface.sites.plane_mem_surface hz_pd, ?_⟩, ?_⟩)
    · rw [r₆.surface.attachingBoundary_eq]; rfl
    · intro hb
      rw [r₆.surface.attachingBoundary.image_eq_range_circle] at hb
      rcases hb with ⟨u, hu⟩
      have hu_eq : r₆.surface.attachingBoundary.circle u =
          r₆.surface.chart (r₆.surface.sites.planeInclusion u.1, 0) := by
        rw [FramedSurface.circle_attachingBoundary, HandleSites.boundaryCircle]; rfl
      rw [hu_eq, r₆.surface.attachingBoundary_eq] at hu
      have hsrc1 : (r₆.surface.sites.planeInclusion u.1, (0 : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hsurf_sub (r₆.surface.sites.plane_mem_surface (hpd_eq.symm ▸
          mem_closedUnitDisk_iff.mpr (unitSphere.unit u).le)), mem_ball_zero_iff.mpr (by simpa using hρt_pos)⟩).1
      have hsrc2 : (r₆.surface.sites.planeInclusion z, (0 : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hsurf_sub (r₆.surface.sites.plane_mem_surface hz_pd),
          mem_ball_zero_iff.mpr (by simpa using hρt_pos)⟩).1
      have hpair := e_r.injOn hsrc1 hsrc2 (by rw [congrFun he_eq, congrFun he_eq]; exact hu)
      have hz_eq := r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedDisk_subset_chart (hpd_eq.symm ▸
          mem_closedUnitDisk_iff.mpr (unitSphere.unit u).le))
        (r₆.surface.sites.puncturedDisk_subset_chart hz_pd) (congrArg Prod.fst hpair)
      have hnu : ‖u.1‖ = 1 := unitSphere.unit u
      rw [hz_eq] at hnu; linarith
  have hKc0_cont : ContinuousOn r₆.surface.attachingBoundary.chart (O_base ×ˢ ball (0 : ℂ) ρ_tube) := by
    rw [r₆.surface.attachingBoundary_eq]
    have h1 : ContinuousOn r₆.surface.sites.thickenedBase (O_base ×ˢ ball (0 : ℂ) ρ_tube) :=
      (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono hOb_pcs).prodMap continuousOn_id
    have h2 : MapsTo r₆.surface.sites.thickenedBase (O_base ×ˢ ball (0 : ℂ) ρ_tube) e_r.source :=
      fun ⟨z, w⟩ ⟨hz, hw⟩ => (htube_sub ⟨hOb_surf ⟨z, hz, rfl⟩, hw⟩).1
    exact (he_eq ▸ e_r.continuousOn).comp h1 h2
  have hU_pre : IsOpen ((O_base ×ˢ ball (0 : ℂ) ρ_tube) ∩ r₆.surface.attachingBoundary.chart ⁻¹' U_box) :=
    hKc0_cont.isOpen_inter_preimage (hOb_open.prod isOpen_ball) hUbox_o
  have hsub_pre : closedBall (0 : ℂ) (1 - η / 8) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆
      (O_base ×ˢ ball (0 : ℂ) ρ_tube) ∩ r₆.surface.attachingBoundary.chart ⁻¹' U_box := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨⟨hcb1_Ob (closedBall_subset_closedBall (by linarith) hz), mem_ball_zero_iff.mpr (by simpa using hρt_pos)⟩,
      hKc0_sub_U ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩⟩
  obtain ⟨U₁, V₁, _, hV₁_o, hsub₁, h0V₁, hUV₁⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : ℂ) (1 - η / 8)) isCompact_singleton hU_pre hsub_pre
  obtain ⟨ρ_in, hρin_pos, hρin_sub⟩ := Metric.isOpen_iff.mp hV₁_o (0 : ℂ) (h0V₁ rfl)
  let K_in : Set complexTwoSpace := r₆.surface.attachingBoundary.chart ''
    (closedBall (0 : ℂ) (1 - η / 8) ×ˢ closedBall (0 : ℂ) (ρ_in / 2))
  have hKin_sub_pre : closedBall (0 : ℂ) (1 - η / 8) ×ˢ closedBall (0 : ℂ) (ρ_in / 2) ⊆
      (O_base ×ˢ ball (0 : ℂ) ρ_tube) ∩ r₆.surface.attachingBoundary.chart ⁻¹' U_box := fun ⟨z, w⟩ ⟨hz, hw⟩ =>
    hUV₁ ⟨hsub₁ hz, hρin_sub (mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (half_lt_self hρin_pos)))⟩
  have hKin_cpt : IsCompact K_in :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (hKc0_cont.mono (hKin_sub_pre.trans inter_subset_left))
  have hKin_sub : K_in ⊆ U_box := by rintro _ ⟨p, hp, rfl⟩; exact (hKin_sub_pre hp).2
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  let ε_g : ℝ := min (ε_d / 4) (η / 32)
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (by positivity)
  have hεg_lt : ε_g < η / 16 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let ρ_max : ℝ := min (min (ρ_tube / 4) (ρ_in / 6)) (min (ε_g / 4) (1 / (32 * (C_η + 1))))
  have hρmax_pos : 0 < ρ_max := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  refine ⟨K_in, ρ_max, hKin_cpt, hKin_sub, hρmax_pos,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_t4 : ρ_base < ρ_tube / 4 := lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_in6 : ρ_base < ρ_in / 6 := lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_eg4 : ρ_base < ε_g / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_C : ρ_base < 1 / (32 * (C_η + 1)) := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hρ_rad : ρ_base < (1 - η / 2) / 2 := by
    have : ε_g ≤ η / 32 := min_le_right _ _
    linarith
  have hρ_Cη : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base * (C_η + 1) < 1 / 32 := (lt_div_iff₀ (by positivity : (0 : ℝ) < C_η + 1)).mp
      (by convert hρ_C using 1; field_simp)
    nlinarith
  obtain ⟨hU_pol_open, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρ_Cη hρ_rad
  let U_dom : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + ε_g / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
  have hUdom_open : IsOpen U_dom :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hHandle_sub : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, -, rfl⟩
    refine ⟨by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith),
      by simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num)⟩
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
  let F : Euc4 → M := fun z => Φ (r₆.surface.attachingBoundary.chart (baseCoord z))
  have hbc_reg : ∀ z ∈ U_dom,
      ContDiffAt ℝ ∞ baseCoord z ∧ Function.Bijective (fderiv ℝ baseCoord z) ∧
      baseCoord z ∈ O_base ×ˢ ball (0 : ℂ) ρ_tube := by
    intro z hz
    have hTW_pol : |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2 := by
      rw [hTW_snd]
      have h1 : |(euc4ToEuc2Prod z).2 1| ≤ ‖(euc4ToEuc2Prod z).2‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)
      linarith [hz.2]
    have hcd : ContDiffAt ℝ ∞ baseCoord z :=
      (hpol_cd.contDiffAt (hU_pol_open.mem_nhds hTW_pol)).comp z hTW_cd.contDiffAt
    have hbij : Function.Bijective (fderiv ℝ baseCoord z) := by
      change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
      rw [fderiv_comp z ((hpol_cd.contDiffAt (hU_pol_open.mem_nhds hTW_pol)).differentiableAt (by simp))
        (hTW_cd.contDiffAt.differentiableAt (by simp))]
      exact (hpol_bij _ hTW_pol).comp (hTW_bij z)
    have hbd := p1bStep3_polarCollarMap_ext_bounds hη0 hη1 hρ0 hsgn hεg_pos hεg_lt hρ_eg4
      (u := (euc4ToEuc2Prod (TW z)).1) (v := (euc4ToEuc2Prod (TW z)).2)
      (by rw [hTW_norm]; exact hz.1) (by rw [hTW_snd]; exact hz.2)
    have hbc_eq : baseCoord z = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW z)).1, (euc4ToEuc2Prod (TW z)).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hw2 : ‖(baseCoord z).2‖ < ρ_tube := by
      have h1 := hbd.1; rw [← hbc_eq] at h1; linarith
    have hw1 : (baseCoord z).1 ∈ O_base := by
      by_cases hlt : ‖(euc4ToEuc2Prod (TW z)).1‖ < 1 - ε_g / 2
      · have h1 := hbd.2.1 hlt; rw [← hbc_eq] at h1
        exact hcb1_Ob (mem_closedBall_zero_iff.mpr (by linarith))
      · push Not at hlt
        have h1 := (hbd.2.2 hlt).1; rw [← hbc_eq] at h1
        have hrad1 : ‖(radialDirection (baseCoord z).1).val‖ = 1 := unitSphere.unit _
        refine hεd_thick (Metric.mem_thickening_iff.mpr ⟨(radialDirection (baseCoord z).1).val,
          mem_closedBall_zero_iff.mpr hrad1.le, ?_⟩)
        rw [dist_eq_norm]
        have hsc := scale_radialDirection (baseCoord z).1
        have hsub : (baseCoord z).1 - (radialDirection (baseCoord z).1).val =
            (‖(baseCoord z).1‖ - 1) • (radialDirection (baseCoord z).1).val := by
          rw [sub_smul, one_smul, hsc]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
        have hε_le : ε_g ≤ ε_d / 4 := min_le_left _ _
        linarith
    exact ⟨hcd, hbij, hw1, mem_ball_zero_iff.mpr hw2⟩
  have hF_reg : ∀ z ∈ U_dom,
      ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) ∧
      r₆.surface.attachingBoundary.chart (baseCoord z) ∈ W := by
    intro z hz
    obtain ⟨hcd, hbij, hw1, hw2⟩ := hbc_reg z hz
    have htb_mem : r₆.surface.sites.thickenedBase (baseCoord z) ∈ e_r.source ∩ r₆.surface.chart ⁻¹' W :=
      htube_sub ⟨hOb_surf ⟨_, hw1, rfl⟩, hw2⟩
    have hld_tb : LocalDiffeoAt (r₆.surface.chart ∘ r₆.surface.sites.thickenedBase) (baseCoord z) := by
      have h1 : LocalDiffeoAt r₆.surface.sites.thickenedBase (baseCoord z) :=
        (r₆.surface.sites.diffeoOn_planeInclusion.localDiffeoAt _ (hOb_pcs hw1)).prodMap (LocalDiffeoAt.id _)
      have h2 : LocalDiffeoAt r₆.surface.chart (r₆.surface.sites.thickenedBase (baseCoord z)) := by
        rw [← he_eq]; exact he_dif.localDiffeoAt _ htb_mem.1
      exact h1.join h2
    obtain ⟨hmid_cd, hmid_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hld_tb
    have hch_eq : r₆.surface.attachingBoundary.chart = r₆.surface.chart ∘ r₆.surface.sites.thickenedBase :=
      r₆.surface.attachingBoundary_eq
    have hcomp_cd : ContDiffAt ℝ ∞ (r₆.surface.attachingBoundary.chart ∘ baseCoord) z := by
      rw [hch_eq]; exact hmid_cd.comp z hcd
    have hcomp_bij : Function.Bijective (fderiv ℝ (r₆.surface.attachingBoundary.chart ∘ baseCoord) z) := by
      rw [hch_eq, fderiv_comp z (hmid_cd.differentiableAt (by simp)) (hcd.differentiableAt (by simp))]
      exact hmid_bij.comp hbij
    have hyW : r₆.surface.attachingBoundary.chart (baseCoord z) ∈ W := by
      rw [hch_eq]; exact htb_mem.2
    have hΦ_at : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ
        (r₆.surface.attachingBoundary.chart (baseCoord z)) :=
      hΦ_cd.contMDiffAt (hWo.mem_nhds hyW)
    have hF_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z :=
      hΦ_at.comp z hcomp_cd.contMDiffAt
    have hF_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
      let e := chartAt Euc4 (F z)
      have heΦ_cd : ContDiffAt ℝ ∞ (e ∘ Φ) (r₆.surface.attachingBoundary.chart (baseCoord z)) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp
              (r₆.surface.attachingBoundary.chart (baseCoord z)) hΦ_at)
      change Function.Bijective (fderiv ℝ ((e ∘ Φ) ∘ (r₆.surface.attachingBoundary.chart ∘ baseCoord)) z)
      rw [fderiv_comp z (heΦ_cd.differentiableAt (by simp)) (hcomp_cd.differentiableAt (by simp))]
      exact (hΦ_bij _ hyW).comp hcomp_bij
    exact ⟨hF_md, hF_bij, hyW⟩
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_open hHandle_sub
      (fun z hz => (hF_reg z hz).1.contMDiffWithinAt)
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]
    exact (hF_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2.1
  have hE_inj_handle : Function.Injective (fun p : StandardHandle => E_glob (handleToEuc4 p)) := by
    intro p q hEq
    dsimp only at hEq
    rw [hE_eq p, hE_eq q] at hEq
    have hpU := hHandle_sub ⟨p, mem_univ _, rfl⟩
    have hqU := hHandle_sub ⟨q, mem_univ _, rfl⟩
    have h1 := hΦ_inj (hF_reg _ hpU).2.2 (hF_reg _ hqU).2.2 hEq
    have hbp := (hbc_reg _ hpU).2.2
    have hbq := (hbc_reg _ hqU).2.2
    have hsrc_p : r₆.surface.sites.thickenedBase (baseCoord (handleToEuc4 p)) ∈ e_r.source :=
      (htube_sub ⟨hOb_surf ⟨_, hbp.1, rfl⟩, hbp.2⟩).1
    have hsrc_q : r₆.surface.sites.thickenedBase (baseCoord (handleToEuc4 q)) ∈ e_r.source :=
      (htube_sub ⟨hOb_surf ⟨_, hbq.1, rfl⟩, hbq.2⟩).1
    rw [r₆.surface.attachingBoundary_eq] at h1
    have h2 := e_r.injOn hsrc_p hsrc_q (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3_1 := r₆.surface.sites.diffeoOn_planeInclusion.injOn
      (hOb_pcs hbp.1) (hOb_pcs hbq.1) (congrArg Prod.fst h2)
    have h3_2 : (baseCoord (handleToEuc4 p)).2 = (baseCoord (handleToEuc4 q)).2 :=
      congrArg (fun x : r₆.surface.sites.ambientSurface × ℂ => x.2) h2
    have h3 : baseCoord (handleToEuc4 p) = baseCoord (handleToEuc4 q) := Prod.ext h3_1 h3_2
    have hp2 : |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 3 / 2 := by
      rw [hTW_snd]
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      linarith
    have hq2 : |(euc4ToEuc2Prod (TW (handleToEuc4 q))).2 1| ≤ 3 / 2 := by
      rw [hTW_snd]
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 q)).2 (1 : Fin 2)).trans
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2)
      linarith
    exact isEmbedding_handleToEuc4.injective (hTW_inj (hpol_inj hp2 hq2 h3))
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq p.1, hb_eq p]
      disjoint_K := hW_K.mono_left (by
        rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ Φ '' W
        rw [hE_eq p]; exact mem_image_of_mem Φ (hF_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2.2)
      locally_injective := fun p => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => hE_inj_handle h⟩
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  have hopen_disj : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : E_glob (handleToEuc4 p) = E_glob (handleToEuc4 q.1) := by
      change b.map q = E_glob (handleToEuc4 p) at hq
      rw [← hq, hb_eq q, hE_eq q.1]
    have hpq : p = q.1 := hE_inj_handle hEq
    have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    rw [hpq, heq1] at hlt1; exact lt_irrefl 1 hlt1
  refine ⟨⟨D, hE_bij, hopen_disj⟩, fun p => hE_eq p, fun p hp => ?_, fun p hpv => ?_⟩
  · change E_glob (handleToEuc4 p) ∈ Φ '' K_in
    rw [hE_eq p]
    refine mem_image_of_mem Φ ⟨baseCoord (handleToEuc4 p), ⟨?_, ?_⟩, rfl⟩
    · have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
        (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
        (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
          (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
        simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [mem_closedBall_zero_iff, hbc_eq]
      have hle := hbd.1; rw [hTW_norm] at hle
      exact hle.trans (by simpa [handleToEuc4] using hp.le)
    · have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
        (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
        (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
        (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
          (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
        simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [mem_closedBall_zero_iff, hbc_eq]
      exact hbd.2.1.trans (by linarith)
  · intro hmem
    change E_glob (handleToEuc4 p) ∈ Φ '' r₆.surface.image at hmem
    rw [hE_eq p] at hmem
    rcases hmem with ⟨y, ⟨s, hs, rfl⟩, hEq⟩
    have hpU := hHandle_sub ⟨p, mem_univ _, rfl⟩
    have hbp := (hbc_reg _ hpU).2.2
    have h1 := hΦ_inj (hF_reg _ hpU).2.2 (hr₆_img_W ⟨s, hs, rfl⟩) hEq.symm
    rw [r₆.surface.attachingBoundary_eq] at h1
    have hsrc1 : r₆.surface.sites.thickenedBase (baseCoord (handleToEuc4 p)) ∈ e_r.source :=
      (htube_sub ⟨hOb_surf ⟨_, hbp.1, rfl⟩, hbp.2⟩).1
    have hsrc2 : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by simpa using hρt_pos)⟩).1
    have h2 := e_r.injOn hsrc1 hsrc2 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have hw0 : (baseCoord (handleToEuc4 p)).2 = 0 := congrArg Prod.snd h2
    have him : (baseCoord (handleToEuc4 p)).2.im ≠ 0 :=
      fplus_polarCollarMap_im_ne_zero hρ0 hsgn
        (by rw [hTW_snd]
            exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans
              (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2))
        (by rw [hTW_snd]; simpa [handleToEuc4] using hpv)
    exact him (by rw [hw0]; rfl)

set_option maxHeartbeats 1600000 in
/-- **Shifted Outer-Contracted Stage-6 Base Case (`d = 0`, `p1bStep3_shiftedOuter_stage6_base`)**:
For ANY Stage-6 `r₆ : TowerStage .partiallyCapped` with terminal/subset children `h₆`
(`∀ o, (h₆ o).support ⊆ r₆.support`), external caps `C_out o` on `.second` outlets whose open
interiors avoid `Φ '' r₆.surface.image` and `Z_avoid`, and closed `Z_avoid` satisfying
`Z_avoid ∩ Φ '' U_box ⊆ Φ '' r₆.support` + real-normal collar avoidance `hZ_collar`,
proves `P1BStep3ShiftedOuterLiftSpec 0 (Tower.attach r₆ h₆)`! -/
theorem p1bStep3_shiftedOuter_stage6_base
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped)
    (h₆ : r₆.Outlet → Tower)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hZ_in_U : Z_avoid ∩ Φ '' U_box ⊆ Φ '' r₆.support)
    (hZ_collar : ∃ δ_z > 0, ∀ w : complexTwoSpace,
      |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 →
      Φ (r₆.surface.attachingBoundary.chart w) ∉ Z_avoid)
    {b_out : r₆.Outlet → FramedDiskBoundary M K}
    (C_out : ∀ o : r₆.Outlet, SmoothCap4D (b_out o))
    (hOut_collar : ∀ o : r₆.Outlet,
      ((C_out o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ (r₆.outletCircle o).chart))
    (hOut_disj : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Φ '' r₆.surface.image))
    (hOut_disj_Z : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_avoid) :
    P1BStep3ShiftedOuterLiftSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ
      (⋃ o : r₆.Outlet, Set.range (C_out o).disc.framing)
      (⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      Z_avoid := by
  classical
  obtain ⟨δ_z, hδz_pos, hZ_col⟩ := hZ_collar
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
  obtain ⟨ρ_w, hρw_pos, hρw_mem⟩ := p1bStep3_polarCollar_mem_open_of_support_sub hWo
    (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans hr₆_W))
  let η_max : ℝ := min η₀ (δ_z / 2)
  have hηmax_pos : 0 < η_max := lt_min hη₀_pos (by positivity)
  have hηmax_le : η_max ≤ 1 / 2 := (min_le_left _ _).trans hη₀_half.le
  refine ⟨η_max, hηmax_pos, hηmax_le, fun {η} hη0 hη_lt => ?_⟩
  have hη_lt₀ : η < η₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_ltz : η < δ_z / 2 := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hη1 : η < 1 / 2 := lt_trans hη_lt₀ hη₀_half
  have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
    fun p hp => by linarith [hη₀_sites p hp]
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · -- Nonempty Stage-6 sites: shift `S₆` & `C_B` FIRST, then `asymmetricContractSurfaceStageB` inside `(Φ '' O_v) \ Z_avoid`!
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    let K_s0 : Set complexTwoSpace := r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ))
    have hKs0_cpt : IsCompact K_s0 :=
      (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
    have hKs0_sub_U : K_s0 ⊆ U_box := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hUbox_sub (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩, Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
    obtain ⟨O_v, hOv_o, hKs0_Ov, hOv_cl_cpt, hOv_cl_sub⟩ :=
      p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
    have hOv_W : O_v ⊆ W := subset_closure.trans (hOv_cl_sub.trans hUbox_W)
    have hOv_cl_W : closure O_v ⊆ W := hOv_cl_sub.trans hUbox_W
    obtain ⟨ρ_cl, hρcl_pos, hρcl_mem⟩ := p1bStep3_polarCollar_mem_open_of_support_sub
      (hWo.sdiff isClosed_closure)
      (fun x hx => ⟨(r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans hr₆_W)) hx,
        fun hcl => Set.disjoint_left.mp hUbox_disj_bdy (hOv_cl_sub hcl) hx⟩)
    have hVamb_o : IsOpen (Φ '' O_v) := p1bStep3_open_image_of_contMDiff_bij hWo hΦ_cd hΦ_bij hOv_o hOv_W
    have hVamb_K : Disjoint (Φ '' O_v) K := hW_K.mono_left (image_mono hOv_W)
    obtain ⟨ρ_V, hρV_pos, hρV_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
        hKs_cpt hKs_sub hOv_o hKs0_Ov
    -- Open tube for `fplus_oaiStage_subStage_avoid` and `.first`-cap interior separation:
    obtain ⟨e_r, U_surf, _, _, ρ_tube0, _, _, he_eq, _, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
      p1bStep3_oai_stage_openTube r₆.surface hWo (subset_union_left.trans hr₆_W)
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    choose K_cap hKcap_cpt hKcap_disj hKcap_split using
      fun p : r₆.surface.sites.sites => p1bStep3_stage6_cap_split_collar r₆ p hρt0_pos
    let K_cap_all : Set complexTwoSpace := ⋃ p : r₆.surface.sites.sites, K_cap p
    have hKcapAll_cl : IsClosed K_cap_all := (isCompact_iUnion hKcap_cpt).isClosed
    have hSurf_off_cap : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
        W ∩ K_cap_allᶜ := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      refine ⟨(subset_union_left.trans hr₆_W) ⟨s, hs, rfl⟩, fun hmem => ?_⟩
      rcases mem_iUnion.mp hmem with ⟨p, hp⟩
      exact Set.disjoint_left.mp (hKcap_disj p) hp ⟨s, hs, rfl⟩
    obtain ⟨ρ_cap, hρcap_pos, hρcap_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
        r₆.surface.sites.isCompact_surface Subset.rfl (hWo.inter hKcapAll_cl.isOpen_compl) hSurf_off_cap
    -- Lift `r₆.surface` and reparametrize `C_out o` onto `.second` outlets:
    obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ := p1bStep3_oaiStage_to_smoothModelSurface r₆.surface hne
      hWo hΦ_cd hΦ_bij hΦ_inj (subset_union_left.trans hr₆_W) hW_K hη0 hη1 hη_sites
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    let η_c : ℝ := min (1 / 4 : ℝ) (min (ρ_tube / 2) (4 * ρ_V))
    have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hηc1 : η_c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hOut_supp_sub : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ r₆.surface.image := fun o =>
      (r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
    have hRep_ex : ∀ o : r₆.Outlet, ∃ (K_o : Set M) (ρ_o ρ_sep_o : ℝ),
        IsCompact K_o ∧ K_o ⊆ (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        0 < ρ_o ∧ 0 < ρ_sep_o ∧
        Disjoint K_o (Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o)))) ∧
        ∀ (ρ_c : ℝ), 0 < ρ_c → ρ_c < ρ_o →
          ∀ {b_c : FramedDiskBoundary M K} {TW_c : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW_c)
            (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW_c z))
            (_hTW_inj : Function.Injective TW_c)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW_c z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW_c z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_c / 2 → TW_c z = z)
            {sgn_c : ℝ} (_hsgn_c : |sgn_c| = 1),
            (∀ p : attachingRegion,
              b_c.map p = Φ ((r₆.outletCircle o).chart
                (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p.1))))) →
            ∃ C' : SmoothCap4D b_c,
              Set.range C'.disc.framing ⊆ Set.range (C_out o).disc.framing ∧
              C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
                (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
              ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < 1 →
                C'.disc.framing p ∈ K_o ∨
                (1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  C'.disc.framing p = Φ ((r₆.outletCircle o).chart
                    (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p))))) := fun o => by
      obtain ⟨K_o, ρ_o, hKo_cpt, hKo_sub, hρo_pos, hRep⟩ :=
        p1bStep3_outletCap_reparam_to_polar (C_out o) (r₆.outletCircle o) hWo hΦ_inj
          ((hOut_supp_sub o).trans (subset_union_left.trans hr₆_W)) (hOut_collar o)
          ((hOut_disj o).mono_right (image_mono (hOut_supp_sub o))) hηc0 hηc1
      have hOo_open : IsOpen (W ∩ Φ ⁻¹' K_oᶜ) :=
        hΦ_cd.continuousOn.isOpen_inter_preimage hWo hKo_cpt.isClosed.isOpen_compl
      have hOo_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' K_oᶜ := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨(subset_union_left.trans hr₆_W) ⟨s, hs, rfl⟩,
          Set.disjoint_right.mp ((hOut_disj o).mono_left hKo_sub) ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
      obtain ⟨ρ_sep_o, hρsep_pos, hsep_sub⟩ :=
        p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (subset_union_left.trans hr₆_W)
          r₆.surface.sites.isCompact_surface Subset.rfl hOo_open hOo_sub
      refine ⟨K_o, ρ_o, ρ_sep_o, hKo_cpt, hKo_sub, hρo_pos, hρsep_pos, ?_, hRep⟩
      rw [Set.disjoint_right]; rintro _ ⟨y, hy, rfl⟩ hmem; exact (hsep_sub hy).2 hmem
    choose K_o ρ_o ρ_sep_o hKo_cpt hKo_sub hρo_pos hρsep_pos hKo_disj hRep using hRep_ex
    let _instF : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    let K_ext : Set M := ⋃ o : r₆.Outlet, K_o o
    have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKo_cpt
    have hKext_sub : K_ext ⊆ ⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      iUnion_mono hKo_sub
    let R_all : Finset ℝ :=
      insert ρ_surf (insert ρ_V (insert ρ_cap (insert (ρ_tube0 / 2) (insert ρ_w (insert ρ_cl (insert (η / 4)
        (insert (δ_z / 4) (insert (4 * δ_pt) (insert (ρ_tube / 2) (insert (4 * (1 - η_c / 8))
          (insert (1 / (2 * Real.pi))
            ((Finset.univ.image fun o : r₆.Outlet => 8 * ρ_o o) ∪
             (Finset.univ.image fun o : r₆.Outlet => ρ_sep_o o)))))))))))))
    have hRne : R_all.Nonempty := Finset.insert_nonempty _ _
    let ρ_max : ℝ := R_all.min' hRne
    have hρmax_pos : 0 < ρ_max := by
      dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ <;>
        first | exact hρsurf_pos | exact hρV_pos | exact hρcap_pos | exact hρcl_pos | positivity |
          linarith | linarith [hρo_pos o] | exact hρsep_pos o
    refine ⟨ρ_max, closure O_v, K_ext, hρmax_pos, hOv_cl_cpt, hOv_cl_sub, hKext_cpt, hKext_sub,
      fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
    have hρ_le : ∀ x ∈ R_all, ρ_base < x := fun x hx => lt_of_lt_of_le hρ_lt (Finset.min'_le R_all x hx)
    have hρ_surf : ρ_base < ρ_surf := hρ_le _ (by simp [R_all])
    have hρ_V : ρ_base < ρ_V := hρ_le _ (by simp [R_all])
    have hρ_cap : ρ_base < ρ_cap := hρ_le _ (by simp [R_all])
    have hρ_t0 : 2 * ρ_base < ρ_tube0 := by have := hρ_le (ρ_tube0 / 2) (by simp [R_all]); linarith
    have hρ_wlt : ρ_base < ρ_w := hρ_le _ (by simp [R_all])
    have hρ_cl : ρ_base < ρ_cl := hρ_le _ (by simp [R_all])
    have hρ_η4 : ρ_base < η / 4 := hρ_le _ (by simp [R_all])
    have hρ_z4 : ρ_base < δ_z / 4 := hρ_le _ (by simp [R_all])
    have hρ_pt : ρ_base < 4 * δ_pt := hρ_le _ (by simp [R_all])
    have hρ_tube : ρ_base < ρ_tube / 2 := hρ_le _ (by simp [R_all])
    have hρ_rad_c : ρ_base < 4 * (1 - η_c / 8) := hρ_le _ (by simp [R_all])
    have hρ_pi : ρ_base < 1 / (2 * Real.pi) := hρ_le _ (by simp [R_all])
    have hρ_o_lt : ∀ o : r₆.Outlet, ρ_base / 8 < ρ_o o := fun o => by
      have h1 := hρ_le (8 * ρ_o o) (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))))))))))
      linarith
    have hρ_sep_lt : ∀ o : r₆.Outlet, ρ_base < ρ_sep_o o := fun o => hρ_le (ρ_sep_o o) (by
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))))))))))
    obtain ⟨e, S₆, hG, _, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis, hS₆_torEq, _, hS₆_base⟩ :=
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
    let TW_next : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor)
    obtain ⟨hTWn_cd, hTWn_bij, hTWn_inj, hTWn_norm, hTWn_snd, hTWn_id⟩ :=
      p1bStep3_collarTwistEuc4_props hηc0 (by linarith) hH_cd hH_pos hH_per
    let outOf : Fin S₆.toThickened.genus → r₆.Outlet := fun j => ⟨(e (j.cast hG), .second), Or.inr rfl⟩
    have hOutChart_eq : ∀ j : Fin S₆.toThickened.genus,
        (r₆.outletCircle (outOf j)).chart =
          r₆.surface.chart ∘ r₆.surface.sites.outletChart (e (j.cast hG)).1 .second 1 := fun j => by
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted _ (outOf j).2]
    have hC_B_ex : ∀ j : Fin S₆.toThickened.genus, ∃ CB : SmoothCap4D (S₆.toThickened.basisB j),
        Set.range CB.disc.framing ⊆ Set.range (C_out (outOf j)).disc.framing ∧
        CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (C_out (outOf j)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ K_o (outOf j) ∪ Φ '' O_v ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S₆.toThickened.thickening := by
      intro j
      have hb_match : ∀ p : attachingRegion,
          (S₆.toThickened.basisB j).map p =
            Φ ((r₆.outletCircle (outOf j)).chart
              (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p.1)))) := fun p => by
        have h1 := (hS₆_basis (j.cast hG) η_c hηc0 p).2
        have hcast : (j.cast hG).cast hG.symm = j := Fin.ext rfl
        rw [hcast] at h1
        rw [h1, hOutChart_eq j, Function.comp_apply]
        dsimp only [TW_next, lam_tor, ρ_tor]
        rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]
      obtain ⟨CB, hCBrng, hCBopen_sub, hCBzone⟩ :=
        hRep (outOf j) ρ_tor hρtor_pos (hρ_o_lt (outOf j))
          hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (by rwa [abs_neg]) hb_match
      have hCB_collar_props : ∀ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
          let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p))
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
          have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (0 : Fin 2)).trans hp2_le
          linarith
        have hv1 : |v_t 1| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans hp2_le
          linarith
        have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
        have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt.le hv0 hv1 .second
        have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt hv1 .second
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (euc2ProdToEuc4 (u_t, v_t)) := by
          simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hw_eq]
        have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hηc_V : η_c ≤ 4 * ρ_V := (min_le_right _ _).trans (min_le_right _ _)
        refine ⟨hδpt .second _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith)),
          hexit, by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith,
          by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith⟩
      refine ⟨CB, hCBrng, hCBopen_sub, ?_, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone p hplt with hKo_mem | ⟨hge, hEq⟩
        · exact Or.inl hKo_mem
        · obtain ⟨ht_mem, _, _, hleV⟩ := hCB_collar_props p hge hplt
          rw [hEq, hOutChart_eq j]
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
          exact Or.inr (mem_image_of_mem Φ (hρV_sub ⟨(r₆.surface.sites.torusInclusion (e (j.cast hG)).1
            (TorusFactor.second.outletCoordinates _).1, (TorusFactor.second.outletCoordinates _).2),
            ⟨Or.inr (mem_iUnion₂.mpr ⟨(e (j.cast hG)).1, (e (j.cast hG)).2, ⟨_, ht_mem, rfl⟩⟩),
              mem_closedBall_zero_iff.mpr hleV⟩, rfl⟩))
      · rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ hth
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone p hplt with hKo_mem | ⟨hge, hEq⟩
        · exact Set.disjoint_left.mp (hKo_disj (outOf j)) hKo_mem
            (image_mono (image_mono (Set.prod_mono Subset.rfl
              (closedBall_subset_closedBall (by linarith [hρ_sep_lt (outOf j)])))) (hS₆_tube hth))
        · obtain ⟨ht_mem, hgt_tor, hlt_tube, _⟩ := hCB_collar_props p hge hplt
          rw [hEq, hOutChart_eq j] at hth
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hth
          have hle_tor := hS₆_torNorm (j.cast hG) _ _ ht_mem hth hlt_tube
          change ‖(TorusFactor.second.outletCoordinates _).2‖ ≤ ρ_tor at hle_tor
          linarith only [hgt_tor, hle_tor]
    choose C_B hCB_rng hCB_openSub hCB_zone hCB_disj using hC_B_ex
    -- Torus maps of `S₆` lie inside `Φ '' O_v`:
    have hS₆_tor_Ov : ∀ j : Fin S₆.toThickened.genus, S₆.torusMap j '' modelPuncturedTorus4D ⊆ Φ '' O_v := by
      intro j y hy
      rcases hS₆_torSub j hy with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      exact mem_image_of_mem Φ (hρV_sub ⟨(s, w), ⟨Or.inr hs,
        closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩)
    -- Unshifted `G_body` via `asymmetricContractSurfaceStageB`:
    obtain ⟨C_body, _, _, _, _, hCb_open⟩ :=
      asymmetricContractSurfaceStageB S₆ C_B hCB_disj (Φ '' O_v) hVamb_o hS₆_tor_Ov hVamb_K
    have hS₆_sub_Ov_col : ∀ y ∈ S₆.toThickened.thickening,
        y ∈ Φ '' closure O_v ∨
        ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
      intro y hy
      rcases hS₆_twoZone y hy with hin | hcol
      · rcases hin with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
        exact Or.inl (mem_image_of_mem Φ (subset_closure (hρV_sub ⟨(s, w),
          ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩)))
      · exact Or.inr hcol
    refine ⟨C_body, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      rw [hb_eq p]; exact mem_image_of_mem Φ (hρw_mem hη0 hη1 hρ0 hρ_wlt hsgn hTW_norm hTW_snd p)
    · rintro _ ⟨p, rfl⟩
      exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
    · intro y hy
      rcases hCb_open hy with (⟨hth, hnb⟩ | hcb) | hov
      · rcases hS₆_sub_Ov_col y hth with hcl | ⟨p, hge, hEq⟩
        · exact Or.inl (Or.inl hcl)
        · have hp_lt : ‖(p.1 : Euc2)‖ < 1 := by
            by_contra hnot; push Not at hnot
            have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hnot
            exact hnb ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, by rw [hb_eq]; exact hEq.symm⟩
          exact Or.inr ⟨p, hge, hp_lt, hEq⟩
      · rcases mem_iUnion.mp hcb with ⟨j, hj⟩
        rcases hCB_zone j hj with hko | hov
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf j, hko⟩))
        · exact Or.inl (Or.inl (image_mono subset_closure hov))
      · exact Or.inl (Or.inl (image_mono subset_closure hov))
    · -- Shifted factory: shift `S₆` & `C_B` FIRST, then contract inside `(Φ '' O_v) \ Z_avoid`!
      intro β ρ hβ0 hβ hρs0 hρs
      have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 0)
      have hβ16 : |β| ≤ 1 / 16 := hβ200.trans (by norm_num)
      have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hβ16 hρs
      let S₆' : SmoothModelSurfaceStage4D (b.subDisc hβ16 hρs0 hρ32) := S₆.subStage hβ200 hρs0 hρ32
      have hS₆'_sub : S₆'.toThickened.thickening ⊆ S₆.toThickened.thickening :=
        S₆.subStage_thickening_subset hβ200 hρs0 hρ32
      -- Step A: `S₆'.thickening` avoids ALL of `Φ '' r₆.support` (surface + `.first` caps)!
      have hAvoid := (fplus_oaiStage_subStage_avoid r₆.surface hΦ_inj he_eq hsurf_sub htube_sub0
        hη0 hη1 hρ0 hsgn hρ_t0 (by linarith) hTW_norm hTW_snd hTW_id hη_sites hlam1
        e S₆ hG hS₆_torEq hS₆_base hβ0 hβ200 hρs0 hρs).1
      have hS₆'_disj_supp : Disjoint S₆'.toThickened.thickening (Φ '' r₆.support) := by
        rw [Set.disjoint_left]; intro y hyS hyR
        rcases hyR with ⟨x, hx, rfl⟩
        rcases hx with hsurf | ⟨_, hcap⟩
        · exact Set.disjoint_left.mp hAvoid.1 hyS ⟨x, hsurf, rfl⟩
        · rcases hcap with ⟨p, hp, hxp⟩
          rcases hKcap_split ⟨p, hp⟩ x hxp.1 with hKin | ⟨z, hz1, hz2, hEq⟩
          · have hth := hS₆_tube (hS₆'_sub hyS)
            rcases hth with ⟨x', hx', hΦeq⟩
            have hx_eq : x' = x := hΦ_inj
              ((hρcap_sub (Set.image_mono (Set.prod_mono Subset.rfl
                (closedBall_subset_closedBall (by linarith))) hx')).1)
              (hr₆_W (Or.inr ⟨rfl, ⟨p, hp, hxp⟩⟩)) hΦeq
            subst hx_eq
            exact (hρcap_sub (Set.image_mono (Set.prod_mono Subset.rfl
              (closedBall_subset_closedBall (by linarith))) hx')).2 (mem_iUnion.mpr ⟨⟨p, hp⟩, hKin⟩)
          · rw [hEq] at hyS
            exact hAvoid.2 p hp .first z hz1 hz2 hyS
      -- Step B: `S₆'.thickening` avoids ALL of `Z_avoid` (by `hZ_in_U` + `hZ_collar`)!
      have hS₆'_disj_Z : Disjoint S₆'.toThickened.thickening Z_avoid := by
        rw [Set.disjoint_left]; intro y hyS hyZ
        have hth_eq := S₆'.thickening_eq
        rw [hth_eq] at hyS
        rcases hyS with hbase | htor
        · rcases hbase with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          have hv'_ne : normalStripBlendMap β ρ p.1.1 p.2.1 1 ≠ 0 :=
            fplus_normalStripBlend_y_ne_zero hβ0 hβ16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
          let v' : ClosedD2 := ⟨normalStripBlendMap β ρ p.1.1 p.2.1,
            mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hβ16 hρs0 hρ32
              (mem_closedBall_zero_iff.mp p.2.2))⟩
          have hy_eq : S₆'.baseMap (handleToEuc4 p) = S₆.baseMap (handleToEuc4 (p.1, v')) := by
            change S₆.baseMap (baseStripMap4D β ρ (handleToEuc4 p)) = _
            congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
          obtain ⟨u', hu'_rad, hu'_eq⟩ := hS₆_base (p.1, v') hp
          have hy_w : S₆'.baseMap (handleToEuc4 p) =
              Φ (r₆.surface.attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v'))))) := by
            rw [hy_eq, hu'_eq, r₆.surface.attachingBoundary_eq]; rfl
          by_cases hle : ‖(u' : Euc2)‖ ≤ 1 - η / 2
          · have hTW_eq : TW (handleToEuc4 (u', v')) = handleToEuc4 (u', v') :=
              hTW_id _ (by simpa [handleToEuc4] using hle)
            have hpol_in := p1bStep3_polarCollarMap_eq_inner (η := η) (ρ := ρ_base) (sgn := sgn)
              (z := handleToEuc4 (u', v')) (by simpa [handleToEuc4] using hle)
            have hw_norm2 : ‖(p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v')))).2‖ ≤ 2 * ρ_V := by
              have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
                (u := u'.1) (v := v'.1) (mem_closedBall_zero_iff.mp u'.2) (mem_closedBall_zero_iff.mp v'.2)
              rw [hTW_eq]; exact hbd.2.1.trans (by linarith)
            have hu'_pd : euc2ToComplex_A9 u'.1 ∈ r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8) := by
              refine ⟨⟨mem_closedUnitDisk_iff.mpr (by rw [euc2ToComplex_A9.norm_map]; exact mem_closedBall_zero_iff.mp u'.2),
                ?_⟩, mem_closedBall_zero_iff.mpr (by rw [euc2ToComplex_A9.norm_map]; linarith)⟩
              rw [r₆.surface.sites.mem_puncturedPlane_iff]
              intro q hq
              have hsub : q.radius • q.inverse.parametrize (euc2ToComplex_A9 u'.1) = euc2ToComplex_A9 u'.1 - q.center :=
                eq_sub_of_add_eq' (ScaledDisk.parametrize_op q (euc2ToComplex_A9 u'.1))
              have hnorm := congrArg norm hsub
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos q.radius_pos] at hnorm
              have hrad := hu'_rad (e.symm ⟨q, hq⟩)
              rw [e.apply_symm_apply] at hrad
              nlinarith [q.radius_pos]
            have hy_Ov : S₆'.baseMap (handleToEuc4 p) ∈ Φ '' U_box := by
              rw [hy_w, r₆.surface.attachingBoundary_eq]
              refine mem_image_of_mem Φ (hOv_cl_sub (subset_closure (hρV_sub
                ⟨(r₆.surface.sites.planeInclusion (euc2ToComplex_A9 u'.1),
                  (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v')))).2),
                  ⟨Or.inl ⟨euc2ToComplex_A9 u'.1, hu'_pd, rfl⟩,
                    mem_closedBall_zero_iff.mpr hw_norm2⟩, ?_⟩)))
              congr 1; apply Prod.ext
              · change r₆.surface.sites.planeInclusion (euc2ToComplex_A9 u'.1) =
                  r₆.surface.sites.planeInclusion (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v')))).1
                rw [hTW_eq, hpol_in]; simp [handleToEuc4]
              · rfl
            exact Set.disjoint_left.mp hS₆'_disj_supp
              (hth_eq ▸ Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩) (hZ_in_U ⟨hyZ, hy_Ov⟩)
          · push Not at hle
            have hbd_out := p1bStep3_polarCollarMap_outerBand_dist hη0 (by linarith) hρ0 hsgn (by linarith)
              (z := TW (handleToEuc4 (u', v')))
              (by rw [hTW_norm]; simpa [handleToEuc4] using hle)
              (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp u'.2)
              (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v'.2)
            have him_ne : (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v')))).2.im ≠ 0 :=
              fplus_polarCollarMap_im_ne_zero hρ0 hsgn
                (by rw [hTW_snd]
                    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 (u', v'))).2 (1 : Fin 2)).trans
                      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v'.2))
                (by rw [hTW_snd]; simpa [handleToEuc4, v'] using hv'_ne)
            rw [hy_w] at hyZ
            exact hZ_col _ (by linarith [hbd_out.1]) (by linarith [hbd_out.2]) him_ne hyZ
        · rcases mem_iUnion.mp htor with ⟨j, hj⟩
          have hj_Ov : y ∈ Φ '' O_v := by
            have hj' : y ∈ S₆.torusMap j '' modelPuncturedTorus4D := by
              change y ∈ (S₆.torusMap j ∘ torusStripMap β ρ) '' modelPuncturedTorus4D at hj
              rw [Set.image_comp] at hj
              exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hβ16 hρs0 hρ32) hj
            exact hS₆_tor_Ov j hj'
          exact Set.disjoint_left.mp hS₆'_disj_supp (hth_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hj⟩))
            (hZ_in_U ⟨hyZ, image_mono (subset_closure.trans hOv_cl_sub) hj_Ov⟩)
      -- Step C: Shift `C_B j` to `C_B' j := (C_B j).subCap (-arcsin (8*β)) ρ` and contract inside `(Φ '' O_v) \ Z_avoid`!
      have hαB_abs : |-(Real.arcsin (8 * β))| ≤ 1 / 16 := by
        rw [abs_neg]; exact (abs_arcsin_eight_mul_le hβ200).1
      let C_B' : ∀ j : Fin S₆'.toThickened.genus, SmoothCap4D (S₆'.toThickened.basisB j) :=
        fun j => (C_B j).subCap hαB_abs hρs0 hρ32
      have hCB'_disj_S : ∀ j : Fin S₆'.toThickened.genus,
          Disjoint ((C_B' j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            S₆'.toThickened.thickening := fun j =>
        (hCB_disj j).mono ((C_B j).subCap_open_subset hαB_abs hρs0 hρ32) hS₆'_sub
      have hCB'_disj_Z : ∀ j : Fin S₆'.toThickened.genus,
          Disjoint (Set.range (C_B' j).disc.framing) Z_avoid := fun j => by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyZ
        by_cases hp : ‖(p.1 : Euc2)‖ < 1
        · exact Set.disjoint_left.mp (hOut_disj_Z (outOf j))
            (hCB_openSub j ((C_B j).subCap_open_subset hαB_abs hρs0 hρ32 ⟨p, mem_ball_zero_iff.mpr hp, rfl⟩)) hyZ
        · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hp)
          let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
          rw [(C_B' j).disc.agrees_boundary q] at hyZ
          exact Set.disjoint_left.mp hS₆'_disj_Z (S₆'.toThickened.basisB_subset j ⟨q, rfl⟩) hyZ
      let V_amb' : Set M := (Φ '' O_v) \ Z_avoid
      have hVamb'_o : IsOpen V_amb' := hVamb_o.sdiff hZ_cl
      have hVamb'_tor : ∀ j : Fin S₆'.toThickened.genus, S₆'.torusMap j '' modelPuncturedTorus4D ⊆ V_amb' := fun j y hy => by
        refine ⟨hS₆_tor_Ov j ?_, Set.disjoint_left.mp hS₆'_disj_Z (S₆'.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hy⟩))⟩
        change y ∈ (S₆.torusMap j ∘ torusStripMap β ρ) '' modelPuncturedTorus4D at hy
        rw [Set.image_comp] at hy
        exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hβ16 hρs0 hρ32) hy
      obtain ⟨C_sh, _, _, _, hCsh_rng, hCsh_open⟩ :=
        asymmetricContractSurfaceStageB S₆' C_B' hCB'_disj_S V_amb' hVamb'_o hVamb'_tor (hVamb_K.mono_left sdiff_subset)
      have hClOv_disj_bdy : Disjoint (Φ '' closure O_v) (Set.range b.map) := by
        rw [Set.disjoint_left]; rintro _ ⟨x, hxcl, rfl⟩ ⟨q, hq⟩
        have hmem_cl := hρcl_mem hη0 hη1 hρ0 hρ_cl hsgn hTW_norm hTW_snd q
        have hEq_x : x = r₆.surface.attachingBoundary.chart
            (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q.1))) :=
          hΦ_inj (hOv_cl_W hxcl) hmem_cl.1 (hq.symm.trans (hb_eq q))
        exact hmem_cl.2 (hEq_x ▸ hxcl)
      refine ⟨C_sh, rfl, ?_, ?_, ?_, ?_⟩
      · intro y hy
        rcases hCsh_rng hy with (hth | hcb) | hv
        · rcases hS₆_sub_Ov_col y (hS₆'_sub hth) with hcl | ⟨p, hge, hEq⟩
          · exact Or.inl (Or.inl hcl)
          · exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p, hge, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq.symm⟩
        · rcases mem_iUnion.mp hcb with ⟨j, hj⟩
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf j, hCB_rng j ((C_B j).subCap_range_subset hαB_abs hρs0 hρ32 hj)⟩))
        · exact Or.inl (Or.inl (image_mono subset_closure hv.1))
      · intro y hy
        rcases hCsh_open hy with (⟨hth, hnb⟩ | hcb) | hv
        · rw [S₆'.thickening_eq] at hth
          rcases hth with hbase | htor
          · rcases hbase with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := by
              by_contra hnot; push Not at hnot
              have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hnot
              let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
              exact hnb ⟨q, (S₆'.agrees_b q).symm⟩
            let v' : ClosedD2 := ⟨normalStripBlendMap β ρ p.1.1 p.2.1,
              mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hβ16 hρs0 hρ32
                (mem_closedBall_zero_iff.mp p.2.2))⟩
            have hy_eq : S₆'.baseMap (handleToEuc4 p) = S₆.baseMap (handleToEuc4 (p.1, v')) := by
              change S₆.baseMap (baseStripMap4D β ρ (handleToEuc4 p)) = _
              congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
            have hy_S₆ : S₆'.baseMap (handleToEuc4 p) ∈ S₆.toThickened.thickening :=
              S₆.thickening_eq ▸ Or.inl ⟨handleToEuc4 (p.1, v'), ⟨(p.1, v'), hp, rfl⟩, hy_eq.symm⟩
            rcases hS₆_sub_Ov_col _ hy_S₆ with hcl | ⟨p₀, hge, hEq⟩
            · exact Or.inl (Or.inl hcl)
            · have hp₀_lt : ‖(p₀.1 : Euc2)‖ < 1 := by
                by_contra hnot; push Not at hnot
                have hp₀1 : ‖(p₀.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p₀.1.2) hnot
                let q₀ : attachingRegion := ⟨p₀, mem_sphere_zero_iff_norm.mpr hp₀1⟩
                have hEqS : S₆.baseMap (handleToEuc4 (p.1, v')) = S₆.baseMap (handleToEuc4 p₀) := by
                  rw [← hy_eq, hEq]
                  exact (hb_eq q₀).symm.trans (S₆.agrees_b q₀).symm
                have hmem_p : handleToEuc4 (p.1, v') ∈ handleToEuc4 '' puncturedDiscBase S₆.toThickened.genus S₆.genus_pos :=
                  ⟨(p.1, v'), hp, rfl⟩
                have hmem_p₀ : handleToEuc4 p₀ ∈ handleToEuc4 '' puncturedDiscBase S₆.toThickened.genus S₆.genus_pos :=
                  ⟨p₀, outerAnnulus_subset_puncturedDiscBase S₆.toThickened.genus S₆.genus_pos
                    (show (1 / 4 : ℝ) ≤ ‖(p₀.1 : Euc2)‖ by linarith), rfl⟩
                have hp_eq : (p.1, v') = p₀ :=
                  isEmbedding_handleToEuc4.injective (S₆.injOn_base hmem_p hmem_p₀ hEqS)
                rcases p₀ with ⟨u₀, v₀⟩
                have h1 : p.1 = u₀ := (Prod.mk.inj hp_eq).1
                subst h1
                rw [hp₀1] at hp_lt1; exact lt_irrefl 1 hp_lt1
              exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨p₀, ⟨hge, hp₀_lt⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hEq.symm⟩
          · rcases mem_iUnion.mp htor with ⟨j, hj⟩
            have hj' : y ∈ S₆.torusMap j '' modelPuncturedTorus4D := by
              change y ∈ (S₆.torusMap j ∘ torusStripMap β ρ) '' modelPuncturedTorus4D at hj
              rw [Set.image_comp] at hj
              exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hβ16 hρs0 hρ32) hj
            exact Or.inl (Or.inl (image_mono subset_closure (hS₆_tor_Ov j hj')))
        · rcases mem_iUnion.mp hcb with ⟨j, hj⟩
          rcases hCB_zone j ((C_B j).subCap_open_subset hαB_abs hρs0 hρ32 hj) with hko | hov
          · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨outOf j, hko⟩))
          · exact Or.inl (Or.inl (image_mono subset_closure hov))
        · exact Or.inl (Or.inl (image_mono subset_closure hv.1))
      · rw [Set.disjoint_left]
        intro y hy hyZ
        have hy_rng : y ∈ Set.range C_sh.disc.framing := by
          rcases hy with hb | hc
          · rcases hb with ⟨p, rfl⟩; exact ⟨p.1, C_sh.disc.agrees_boundary p⟩
          · exact hc
        rcases hCsh_rng hy_rng with (hth | hcb) | hv
        · exact Set.disjoint_left.mp hS₆'_disj_Z hth hyZ
        · rcases mem_iUnion.mp hcb with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hCB'_disj_Z j) hj hyZ
        · exact hv.2 hyZ
      · rw [Set.disjoint_left]
        intro y hy hyB
        change y ∈ Set.range b.map at hyB
        rcases hCsh_open hy with (⟨hth, hnb⟩ | hcb) | hv
        · rw [S₆'.thickening_eq] at hth
          rcases hth with hbase | htor
          · rcases hbase with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := by
              by_contra hnot; push Not at hnot
              have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hnot
              let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
              exact hnb ⟨q, (S₆'.agrees_b q).symm⟩
            let v' : ClosedD2 := ⟨normalStripBlendMap β ρ p.1.1 p.2.1,
              mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hβ16 hρs0 hρ32
                (mem_closedBall_zero_iff.mp p.2.2))⟩
            have hy_eq : S₆'.baseMap (handleToEuc4 p) = S₆.baseMap (handleToEuc4 (p.1, v')) := by
              change S₆.baseMap (baseStripMap4D β ρ (handleToEuc4 p)) = _
              congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
            rcases hyB with ⟨q₀, hq₀⟩
            have hEqS : S₆.baseMap (handleToEuc4 (p.1, v')) = S₆.baseMap (handleToEuc4 q₀.1) := by
              rw [← hy_eq, ← hq₀, S₆.agrees_b q₀]
            have hmem_p : handleToEuc4 (p.1, v') ∈ handleToEuc4 '' puncturedDiscBase S₆.toThickened.genus S₆.genus_pos :=
              ⟨(p.1, v'), hp, rfl⟩
            have hmem_q₀ : handleToEuc4 q₀.1 ∈ handleToEuc4 '' puncturedDiscBase S₆.toThickened.genus S₆.genus_pos :=
              ⟨q₀.1, outerAnnulus_subset_puncturedDiscBase S₆.toThickened.genus S₆.genus_pos
                (show (1 / 4 : ℝ) ≤ ‖(q₀.1.1 : Euc2)‖ by rw [mem_sphere_zero_iff_norm.mp q₀.2]; norm_num), rfl⟩
            have hp_eq : (p.1, v') = q₀.1 :=
              isEmbedding_handleToEuc4.injective (S₆.injOn_base hmem_p hmem_q₀ hEqS)
            have h1 : p.1 = q₀.1.1 := (Prod.mk.inj hp_eq).1
            rw [h1, mem_sphere_zero_iff_norm.mp q₀.2] at hp_lt1
            exact lt_irrefl 1 hp_lt1
          · rcases mem_iUnion.mp htor with ⟨j, hj⟩
            have hj' : y ∈ S₆.torusMap j '' modelPuncturedTorus4D := by
              change y ∈ (S₆.torusMap j ∘ torusStripMap β ρ) '' modelPuncturedTorus4D at hj
              rw [Set.image_comp] at hj
              exact Set.image_mono (torusStripMap_maps_modelPuncturedTorus4D hβ16 hρs0 hρ32) hj
            exact Set.disjoint_left.mp hClOv_disj_bdy (image_mono subset_closure (hS₆_tor_Ov j hj')) hyB
        · rcases mem_iUnion.mp hcb with ⟨j, hj⟩
          exact Set.disjoint_left.mp (hCB_disj j)
            ((C_B j).subCap_open_subset hαB_abs hρs0 hρ32 hj) (S₆.toThickened.bdry_subset hyB)
        · exact Set.disjoint_left.mp hClOv_disj_bdy (image_mono subset_closure hv.1) hyB
  · -- Empty Stage-6 sites (`r₆.surface.sites.sites = ∅`): direct `thickenedBase` polar cap!
    have hEmpty : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨K_in, ρ_dir, hKin_cpt, hKin_sub, hρdir_pos, hDir⟩ :=
      p1bStep3_stage6_empty_directCap r₆ hEmpty hWo hΦ_cd hΦ_bij hΦ_inj hr₆_W hW_K hUbox_o hUbox_sub hη0 hη1
    let ρ_max : ℝ := min (min ρ_dir ρ_w) (min (η / 4) (δ_z / 4))
    have hρmax_pos : 0 < ρ_max := lt_min (lt_min hρdir_pos hρw_pos) (lt_min (by positivity) (by positivity))
    refine ⟨ρ_max, K_in, ∅, hρmax_pos, hKin_cpt, hKin_sub, isCompact_empty, empty_subset _,
      fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
    have hρ_dir : ρ_base < ρ_dir := lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (min_le_left _ _))
    have hρ_wlt : ρ_base < ρ_w := lt_of_lt_of_le hρ_lt ((min_le_left _ _).trans (min_le_right _ _))
    have hρ_η4 : ρ_base < η / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_z4 : ρ_base < δ_z / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨C, hC_fr, hC_in, hC_avoid⟩ :=
      hDir ρ_base hρ0 hρ_dir hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      rw [hb_eq p]; exact mem_image_of_mem Φ (hρw_mem hη0 hη1 hρ0 hρ_wlt hsgn hTW_norm hTW_snd p)
    · rintro _ ⟨p, rfl⟩
      exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
    · rintro _ ⟨p, hp, rfl⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - η / 8
      · exact Or.inl (Or.inl (hC_in p hlt))
      · exact Or.inr ⟨p, not_lt.mp hlt, mem_ball_zero_iff.mp hp, hC_fr p⟩
    · intro β ρ hβ0 hβ hρs0 hρs
      have hβ200 : |β| ≤ 1 / 200 := hβ.trans (gropeShiftBound_le_200 0)
      have hβ16 : |β| ≤ 1 / 16 := hβ200.trans (by norm_num)
      have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hβ16 hρs
      let C_sh : SmoothCap4D (b.subDisc hβ16 hρs0 hρ32) := C.subCap hβ16 hρs0 hρ32
      have hCsh_pt : ∀ p : StandardHandle, ∃ v' : ClosedD2,
          v'.1 1 ≠ 0 ∧ C_sh.disc.framing p = C.disc.framing (p.1, v') := fun p => by
        have hv'_ne : (WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin β + ρ * (p.2 : Euc2) 1] : Euc2) 1 ≠ 0 := by
          simpa using fplus_affine_y_ne_zero hβ0 hβ16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
        have hv'_mem : WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0, Real.sin β + ρ * (p.2 : Euc2) 1] ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff]
          have h1 := normalStripBlendMap_maps_closedD2 hβ16 hρs0 hρ32 (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
          rwa [normalStripBlendMap_eq_affine (by rw [norm_torusBaseE0]; norm_num)] at h1
        exact ⟨⟨_, hv'_mem⟩, hv'_ne, rfl⟩
      refine ⟨C_sh, rfl, ?_, ?_, ?_, C.open_disj_bdy.mono_left (C.subCap_open_subset hβ16 hρs0 hρ32)⟩
      · rintro _ ⟨p, rfl⟩
        obtain ⟨v', _, hEq⟩ := hCsh_pt p
        rw [hEq]
        by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - η / 8
        · exact Or.inl (Or.inl (hC_in (p.1, v') hlt))
        · exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨(p.1, v'), not_lt.mp hlt, rfl⟩, rfl⟩, rfl⟩, rfl⟩, (hC_fr (p.1, v')).symm⟩
      · rintro _ ⟨p, hp, rfl⟩
        obtain ⟨v', _, hEq⟩ := hCsh_pt p
        rw [hEq]
        by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - η / 8
        · exact Or.inl (Or.inl (hC_in (p.1, v') hlt))
        · exact Or.inr ⟨_, ⟨_, ⟨_, ⟨_, ⟨(p.1, v'), ⟨not_lt.mp hlt, mem_ball_zero_iff.mp hp⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
            (hC_fr (p.1, v')).symm⟩
      · rw [Set.disjoint_left]
        intro y hy hyZ
        have hy_rng : y ∈ Set.range C_sh.disc.framing := by
          rcases hy with hb | hc
          · rcases hb with ⟨p, rfl⟩; exact ⟨p.1, C_sh.disc.agrees_boundary p⟩
          · exact hc
        rcases hy_rng with ⟨p, rfl⟩
        obtain ⟨v', hv'_ne, hEq⟩ := hCsh_pt p
        rw [hEq] at hyZ
        by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - η / 8
        · have hyU : C.disc.framing (p.1, v') ∈ Φ '' U_box := image_mono hKin_sub (hC_in (p.1, v') hlt)
          rcases hZ_in_U ⟨hyZ, hyU⟩ with ⟨x, hx, hΦx⟩
          rcases hx with hsurf | ⟨_, hcap⟩
          · exact hC_avoid (p.1, v') hv'_ne ⟨x, hsurf, hΦx⟩
          · rcases hcap with ⟨q, hq, _⟩; rw [hEmpty] at hq; exact hq.elim
        · push Not at hlt
          have hbd_out := p1bStep3_polarCollarMap_outerBand_dist hη0 (by linarith) hρ0 hsgn (by linarith)
            (z := TW (handleToEuc4 (p.1, v')))
            (by rw [hTW_norm]; simpa [handleToEuc4] using lt_of_lt_of_le (by linarith) hlt)
            (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
            (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v'.2)
          have him_ne : (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (p.1, v')))).2.im ≠ 0 :=
            fplus_polarCollarMap_im_ne_zero hρ0 hsgn
              (by rw [hTW_snd]
                  exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 (p.1, v'))).2 (1 : Fin 2)).trans
                    (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp v'.2))
              (by rw [hTW_snd]; simpa [handleToEuc4] using hv'_ne)
          rw [hC_fr (p.1, v')] at hyZ
          exact hZ_col _ (by linarith [hbd_out.1]) (by linarith [hbd_out.2]) him_ne hyZ

end Stage6ShiftedBase

/-! ## Section 3 — Height `4 → 2` Contraction Avoiding `Z_avoid` -/

section Contract4To2

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Contracts any height-4 `SmoothModelGrope4D b 4` down to height-2 `SmoothModelGrope4D b 2`
by calling `asymmetricContractGrope` on every Stage-3 child (height `2 → 0`) inside
`V_clean \ B_12`, preserving the Stage-1 & Stage-2 surfaces identically and keeping the entire
output carrier inside `G.carrier ∪ V_clean` (hence disjoint from `Z_avoid`)! -/
theorem p1bStep3_contract_height4_to_height2_avoid
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 4)
    {V_clean Z_avoid : Set M}
    (hV_open : IsOpen V_clean)
    (hV_K : Disjoint V_clean K)
    (hV_Z : Disjoint V_clean Z_avoid)
    (hG_Z : Disjoint G.carrier Z_avoid)
    (hV_body : SmoothModelGrope4D.bodyCarrier G \
      (G.stage.toThickened.thickening ∪
        (⋃ j : Fin G.stage.toThickened.genus, (G.childA j).stage.toThickened.thickening) ∪
        (⋃ j : Fin G.stage.toThickened.genus, (G.childB j).stage.toThickened.thickening)) ⊆ V_clean) :
    ∃ G2 : SmoothModelGrope4D b 2,
      G2.stage = G.stage ∧
      SmoothModelGrope4D.bodyCarrier G2 ⊆ SmoothModelGrope4D.bodyCarrier G ∧
      SmoothModelGrope4D.openCapsCarrier G2 ⊆
        (SmoothModelGrope4D.bodyCarrier G \ SmoothModelGrope4D.bodyCarrier G2) ∪
        SmoothModelGrope4D.openCapsCarrier G ∪ V_clean ∧
      G2.carrier ⊆ G.carrier ∪ V_clean ∧
      Disjoint G2.carrier Z_avoid := by
  classical
  let B_12 : Set M :=
    G.stage.toThickened.thickening ∪
    (⋃ j : Fin G.stage.toThickened.genus, (G.childA j).stage.toThickened.thickening) ∪
    (⋃ j : Fin G.stage.toThickened.genus, (G.childB j).stage.toThickened.thickening)
  have hB12_cl : IsClosed B_12 :=
    ((G.stage.toThickened.isCompact_thickening.isClosed.union
      (isCompact_iUnion fun j => (G.childA j).stage.toThickened.isCompact_thickening).isClosed).union
      (isCompact_iUnion fun j => (G.childB j).stage.toThickened.isCompact_thickening).isClosed)
  let V_s3 : Set M := V_clean \ B_12
  have hVs3_open : IsOpen V_s3 := hV_open.sdiff hB12_cl
  have hVs3_K : Disjoint V_s3 K := hV_K.mono_left sdiff_subset
  -- Helper: contract one Stage-2 grope `H : SmoothModelGrope4D b2 3` to height 1,
  -- avoiding `B_12` on its open caps and staying inside `H.carrier ∪ V_s3`.
  have hContractStage2 : ∀ {b2 : FramedDiskBoundary M K} (H : SmoothModelGrope4D b2 3),
      (H.stage.toThickened.thickening ⊆ B_12) →
      (∀ (x : Fin H.stage.toThickened.genus ⊕ Fin H.stage.toThickened.genus),
        let C3 := Sum.elim (fun j' => SmoothModelGrope4D.bodyCarrier (H.childA j'))
                           (fun j' => SmoothModelGrope4D.bodyCarrier (H.childB j')) x
        let b3 := Sum.elim (fun j' => Set.range (H.stage.toThickened.basisA j').map)
                           (fun j' => Set.range (H.stage.toThickened.basisB j').map) x
        C3 \ b3 ⊆ V_s3 ∧
        Disjoint (Sum.elim (fun j' => SmoothModelGrope4D.openCapsCarrier (H.childA j'))
                           (fun j' => SmoothModelGrope4D.openCapsCarrier (H.childB j')) x) B_12) →
      ∃ H1 : SmoothModelGrope4D b2 1,
        H1.stage = H.stage ∧
        SmoothModelGrope4D.bodyCarrier H1 = H.stage.toThickened.thickening ∧
        SmoothModelGrope4D.openCapsCarrier H1 ⊆
          (SmoothModelGrope4D.bodyCarrier H \ H.stage.toThickened.thickening) ∪
          SmoothModelGrope4D.openCapsCarrier H ∪ V_s3 ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier H1) B_12 ∧
        H1.carrier ⊆ H.carrier ∪ V_s3 := by
    intro b2 H hHs_B12 hH_props
    have hCA_ex : ∀ j' : Fin H.stage.toThickened.genus,
        ∃ CA : SmoothCap4D (H.stage.toThickened.basisA j'),
          Set.range CA.disc.framing ⊆
            SmoothModelGrope4D.bodyCarrier (H.childA j') ∪
            SmoothModelGrope4D.capsCarrier (H.childA j') ∪ V_s3 ∧
          CA.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            (SmoothModelGrope4D.bodyCarrier (H.childA j') \ Set.range (H.stage.toThickened.basisA j').map) ∪
            SmoothModelGrope4D.openCapsCarrier (H.childA j') ∪ V_s3 := fun j' =>
      asymmetricContractGrope (H.childA j') V_s3 hVs3_open (hH_props (Sum.inl j')).1 hVs3_K
    have hCB_ex : ∀ j' : Fin H.stage.toThickened.genus,
        ∃ CB : SmoothCap4D (H.stage.toThickened.basisB j'),
          Set.range CB.disc.framing ⊆
            SmoothModelGrope4D.bodyCarrier (H.childB j') ∪
            SmoothModelGrope4D.capsCarrier (H.childB j') ∪ V_s3 ∧
          CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            (SmoothModelGrope4D.bodyCarrier (H.childB j') \ Set.range (H.stage.toThickened.basisB j').map) ∪
            SmoothModelGrope4D.openCapsCarrier (H.childB j') ∪ V_s3 := fun j' =>
      asymmetricContractGrope (H.childB j') V_s3 hVs3_open (hH_props (Sum.inr j')).1 hVs3_K
    choose CA hCA_rng hCA_open using hCA_ex
    choose CB hCB_rng hCB_open using hCB_ex
    have hOpenA_disj : ∀ j', Disjoint ((CA j').disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) B_12 :=
      fun j' => Disjoint.mono_left (hCA_open j')
        (Disjoint.union_left
          (Disjoint.union_left (disjoint_sdiff_left.mono_left (hH_props (Sum.inl j')).1)
            (hH_props (Sum.inl j')).2)
          disjoint_sdiff_left)
    have hOpenB_disj : ∀ j', Disjoint ((CB j').disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) B_12 :=
      fun j' => Disjoint.mono_left (hCB_open j')
        (Disjoint.union_left
          (Disjoint.union_left (disjoint_sdiff_left.mono_left (hH_props (Sum.inr j')).1)
            (hH_props (Sum.inr j')).2)
          disjoint_sdiff_left)
    have hBody1_eq : H.stage.toThickened.thickening ∪
        (⋃ j', Set.range (H.stage.toThickened.basisA j').map) ∪
        (⋃ j', Set.range (H.stage.toThickened.basisB j').map) = H.stage.toThickened.thickening := by
      refine subset_antisymm (union_subset (union_subset Subset.rfl
        (iUnion_subset fun j' => H.stage.toThickened.basisA_subset j'))
        (iUnion_subset fun j' => H.stage.toThickened.basisB_subset j'))
        (subset_union_left.trans subset_union_left)
    let H1 : SmoothModelGrope4D b2 1 :=
      { stage := H.stage
        childA := CA
        childB := CB
        childA_inter_stage := fun j' => inter_eq_left.mpr (H.stage.toThickened.basisA_subset j')
        childB_inter_stage := fun j' => inter_eq_left.mpr (H.stage.toThickened.basisB_subset j')
        child_body_pw := fun x y hxy => by
          refine (H.child_body_pw hxy).mono ?_ ?_
          · rcases x with j' | j'
            · change Set.range (H.stage.toThickened.basisA j').map ⊆ SmoothModelGrope4D.bodyCarrier (H.childA j')
              rw [← H.childA_inter_stage j']; exact inter_subset_left
            · change Set.range (H.stage.toThickened.basisB j').map ⊆ SmoothModelGrope4D.bodyCarrier (H.childB j')
              rw [← H.childB_inter_stage j']; exact inter_subset_left
          · rcases y with j' | j'
            · change Set.range (H.stage.toThickened.basisA j').map ⊆ SmoothModelGrope4D.bodyCarrier (H.childA j')
              rw [← H.childA_inter_stage j']; exact inter_subset_left
            · change Set.range (H.stage.toThickened.basisB j').map ⊆ SmoothModelGrope4D.bodyCarrier (H.childB j')
              rw [← H.childB_inter_stage j']; exact inter_subset_left
        child_openCaps_disj_body := fun x => by
          change Disjoint _ (H.stage.toThickened.thickening ∪
            (⋃ j', Set.range (H.stage.toThickened.basisA j').map) ∪
            (⋃ j', Set.range (H.stage.toThickened.basisB j').map))
          rw [hBody1_eq]
          rcases x with j' | j'
          · exact (hOpenA_disj j').mono_right hHs_B12
          · exact (hOpenB_disj j').mono_right hHs_B12 }
    refine ⟨H1, rfl, hBody1_eq, ?_, ?_, ?_⟩
    · refine union_subset (iUnion_subset fun j' => (hCA_open j').trans ?_)
        (iUnion_subset fun j' => (hCB_open j').trans ?_)
      · refine union_subset (union_subset ?_ ?_) subset_union_right
        · intro y hy
          refine Or.inl (Or.inl ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j', hy.1⟩)), fun hth =>
            hy.2 (H.childA_inter_stage j' ▸ ⟨hy.1, hth⟩)⟩)
        · exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier (H.childA k)) j').trans
            (subset_union_left.trans (subset_union_right.trans subset_union_left))
      · refine union_subset (union_subset ?_ ?_) subset_union_right
        · intro y hy
          refine Or.inl (Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨j', hy.1⟩), fun hth =>
            hy.2 (H.childB_inter_stage j' ▸ ⟨hy.1, hth⟩)⟩)
        · exact (subset_iUnion (fun k => SmoothModelGrope4D.openCapsCarrier (H.childB k)) j').trans
            (subset_union_right.trans (subset_union_right.trans subset_union_left))
    · exact Disjoint.union_left (disjoint_iUnion_left.mpr hOpenA_disj) (disjoint_iUnion_left.mpr hOpenB_disj)
    · have hH1_body : SmoothModelGrope4D.bodyCarrier H1 = H.stage.toThickened.thickening := hBody1_eq
      rw [SmoothModelGrope4D.carrier, hH1_body]
      refine union_subset (fun y hy => Or.inl (Or.inl (Or.inl (Or.inl hy))))
        (union_subset (iUnion_subset fun j' => (hCA_rng j').trans ?_)
          (iUnion_subset fun j' => (hCB_rng j').trans ?_))
      · refine union_subset (union_subset ?_ ?_) subset_union_right
        · intro y hy; exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', hy⟩))))
        · intro y hy; exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨j', hy⟩)))
      · refine union_subset (union_subset ?_ ?_) subset_union_right
        · intro y hy; exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', hy⟩)))
        · intro y hy; exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨j', hy⟩)))
  -- Verify `hH_props` for every Stage-2 child `G.childA j` and `G.childB j`:
  have hB12_sub_bodyG : B_12 ⊆ SmoothModelGrope4D.bodyCarrier G := by
    intro y hy
    rcases hy with (hyS | hyA) | hyB
    · exact Or.inl (Or.inl hyS)
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hj)⟩))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hj)⟩)
  have hDisj_stage2_B12 : ∀ {b2 : FramedDiskBoundary M K} (H : SmoothModelGrope4D b2 3)
      (side : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus),
      SmoothModelGrope4D.bodyCarrier H =
        Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (G.childA j))
                 (fun j => SmoothModelGrope4D.bodyCarrier (G.childB j)) side →
      SmoothModelGrope4D.openCapsCarrier H =
        Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (G.childA j))
                 (fun j => SmoothModelGrope4D.openCapsCarrier (G.childB j)) side →
      SmoothModelGrope4D.bodyCarrier H ∩ G.stage.toThickened.thickening = Set.range b2.map →
      H.stage.toThickened.thickening =
        Sum.elim (fun j => (G.childA j).stage.toThickened.thickening)
                 (fun j => (G.childB j).stage.toThickened.thickening) side →
      ∀ (x : Fin H.stage.toThickened.genus ⊕ Fin H.stage.toThickened.genus),
        let C3 := Sum.elim (fun j' => SmoothModelGrope4D.bodyCarrier (H.childA j'))
                           (fun j' => SmoothModelGrope4D.bodyCarrier (H.childB j')) x
        let b3 := Sum.elim (fun j' => Set.range (H.stage.toThickened.basisA j').map)
                           (fun j' => Set.range (H.stage.toThickened.basisB j').map) x
        C3 \ b3 ⊆ V_s3 ∧
        Disjoint (Sum.elim (fun j' => SmoothModelGrope4D.openCapsCarrier (H.childA j'))
                           (fun j' => SmoothModelGrope4D.openCapsCarrier (H.childB j')) x) B_12 := by
    intro b2 H side hHb hHo hHinter hHst x
    have hH_inter_B12 : SmoothModelGrope4D.bodyCarrier H ∩ B_12 ⊆ H.stage.toThickened.thickening := by
      rintro z ⟨hzH, hzB⟩
      rcases hzB with (hzS | hzA) | hzB'
      · exact H.stage.toThickened.bdry_subset (hHinter ▸ ⟨hzH, hzS⟩)
      · rcases mem_iUnion.mp hzA with ⟨j', hj'⟩
        by_cases hEq : side = Sum.inl j'
        · subst hEq; simpa [hHst] using hj'
        · exfalso
          exact Set.disjoint_left.mp (G.child_body_pw hEq) (hHb ▸ hzH) (Or.inl (Or.inl hj'))
      · rcases mem_iUnion.mp hzB' with ⟨j', hj'⟩
        by_cases hEq : side = Sum.inr j'
        · subst hEq; simpa [hHst] using hj'
        · exfalso
          exact Set.disjoint_left.mp (G.child_body_pw hEq) (hHb ▸ hzH) (Or.inl (Or.inl hj'))
    have hH_oc_B12 : Disjoint (SmoothModelGrope4D.openCapsCarrier H) B_12 := by
      rw [hHo]; exact (G.child_openCaps_disj_body side).mono_right hB12_sub_bodyG
    constructor
    · rintro y ⟨hyC3, hynb3⟩
      have hyH : y ∈ SmoothModelGrope4D.bodyCarrier H := by
        rcases x with j' | j'
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j', hyC3⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨j', hyC3⟩)
      have hy_not_Hs : y ∉ H.stage.toThickened.thickening := fun hth => by
        rcases x with j' | j'
        · exact hynb3 (by change y ∈ Set.range (H.stage.toThickened.basisA j').map
                          rw [← H.childA_inter_stage j']; exact ⟨hyC3, hth⟩)
        · exact hynb3 (by change y ∈ Set.range (H.stage.toThickened.basisB j').map
                          rw [← H.childB_inter_stage j']; exact ⟨hyC3, hth⟩)
      have hy_not_B12 : y ∉ B_12 := fun hB => hy_not_Hs (hH_inter_B12 ⟨hyH, hB⟩)
      have hyG : y ∈ SmoothModelGrope4D.bodyCarrier G := by
        have hyS := hHb ▸ hyH
        rcases side with j | j
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyS⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨j, hyS⟩)
      exact ⟨hV_body ⟨hyG, hy_not_B12⟩, hy_not_B12⟩
    · rw [Set.disjoint_left]; intro y hyOC
      have hyH_oc : y ∈ SmoothModelGrope4D.openCapsCarrier H := by
        rcases x with j' | j'
        · exact Or.inl (mem_iUnion.mpr ⟨j', hyOC⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨j', hyOC⟩)
      exact Set.disjoint_left.mp hH_oc_B12 hyH_oc
  have hA_ex : ∀ j : Fin G.stage.toThickened.genus,
      ∃ HA : SmoothModelGrope4D (G.stage.toThickened.basisA j) 1,
        HA.stage = (G.childA j).stage ∧
        SmoothModelGrope4D.bodyCarrier HA = (G.childA j).stage.toThickened.thickening ∧
        SmoothModelGrope4D.openCapsCarrier HA ⊆
          (SmoothModelGrope4D.bodyCarrier (G.childA j) \ (G.childA j).stage.toThickened.thickening) ∪
          SmoothModelGrope4D.openCapsCarrier (G.childA j) ∪ V_s3 ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier HA) B_12 ∧
        SmoothModelGrope4D.carrier HA ⊆ SmoothModelGrope4D.carrier (G.childA j) ∪ V_s3 := fun j =>
    hContractStage2 (G.childA j)
      (fun y hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
      (hDisj_stage2_B12 (G.childA j) (Sum.inl j) rfl rfl (G.childA_inter_stage j) rfl)
  have hB_ex : ∀ j : Fin G.stage.toThickened.genus,
      ∃ HB : SmoothModelGrope4D (G.stage.toThickened.basisB j) 1,
        HB.stage = (G.childB j).stage ∧
        SmoothModelGrope4D.bodyCarrier HB = (G.childB j).stage.toThickened.thickening ∧
        SmoothModelGrope4D.openCapsCarrier HB ⊆
          (SmoothModelGrope4D.bodyCarrier (G.childB j) \ (G.childB j).stage.toThickened.thickening) ∪
          SmoothModelGrope4D.openCapsCarrier (G.childB j) ∪ V_s3 ∧
        Disjoint (SmoothModelGrope4D.openCapsCarrier HB) B_12 ∧
        SmoothModelGrope4D.carrier HB ⊆ SmoothModelGrope4D.carrier (G.childB j) ∪ V_s3 := fun j =>
    hContractStage2 (G.childB j)
      (fun y hy => Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
      (hDisj_stage2_B12 (G.childB j) (Sum.inr j) rfl rfl (G.childB_inter_stage j) rfl)
  choose HA _ hHA_body hHA_oc_sub hHA_oc hHA_car using hA_ex
  choose HB _ hHB_body hHB_oc_sub hHB_oc hHB_car using hB_ex
  let G2 : SmoothModelGrope4D b 2 :=
    { stage := G.stage
      childA := HA
      childB := HB
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (HA j) ∩ G.stage.toThickened.thickening =
          Set.range (G.stage.toThickened.basisA j).map
        rw [hHA_body j]
        refine subset_antisymm ?_ (subset_inter (G.childA j).stage.toThickened.bdry_subset (G.stage.toThickened.basisA_subset j))
        rw [← G.childA_inter_stage j]
        exact inter_subset_inter_left _ (fun y hy => Or.inl (Or.inl hy))
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (HB j) ∩ G.stage.toThickened.thickening =
          Set.range (G.stage.toThickened.basisB j).map
        rw [hHB_body j]
        refine subset_antisymm ?_ (subset_inter (G.childB j).stage.toThickened.bdry_subset (G.stage.toThickened.basisB_subset j))
        rw [← G.childB_inter_stage j]
        exact inter_subset_inter_left _ (fun y hy => Or.inl (Or.inl hy))
      child_body_pw := fun x y hxy => by
        refine (G.child_body_pw hxy).mono ?_ ?_
        · rcases x with j | j
          · change SmoothModelGrope4D.bodyCarrier (HA j) ⊆ SmoothModelGrope4D.bodyCarrier (G.childA j)
            rw [hHA_body j]; exact fun z hz => Or.inl (Or.inl hz)
          · change SmoothModelGrope4D.bodyCarrier (HB j) ⊆ SmoothModelGrope4D.bodyCarrier (G.childB j)
            rw [hHB_body j]; exact fun z hz => Or.inl (Or.inl hz)
        · rcases y with j | j
          · change SmoothModelGrope4D.bodyCarrier (HA j) ⊆ SmoothModelGrope4D.bodyCarrier (G.childA j)
            rw [hHA_body j]; exact fun z hz => Or.inl (Or.inl hz)
          · change SmoothModelGrope4D.bodyCarrier (HB j) ⊆ SmoothModelGrope4D.bodyCarrier (G.childB j)
            rw [hHB_body j]; exact fun z hz => Or.inl (Or.inl hz)
      child_openCaps_disj_body := fun x => by
        have hEqB : G.stage.toThickened.thickening ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (HA j)) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (HB j)) = B_12 := by
          simp only [hHA_body, hHB_body, B_12]
        change Disjoint _ (G.stage.toThickened.thickening ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (HA j)) ∪
          (⋃ j, SmoothModelGrope4D.bodyCarrier (HB j)))
        rw [hEqB]
        rcases x with j | j
        · exact hHA_oc j
        · exact hHB_oc j }
  have hG2_body_eq : SmoothModelGrope4D.bodyCarrier G2 = B_12 := by
    change G.stage.toThickened.thickening ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (HA j)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (HB j)) = B_12
    simp only [hHA_body, hHB_body, B_12]
  have hG2_car_sub : G2.carrier ⊆ G.carrier ∪ V_clean := by
    rw [SmoothModelGrope4D.carrier, hG2_body_eq]
    refine union_subset (hB12_sub_bodyG.trans (subset_union_left.trans subset_union_left)) ?_
    refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · intro y hy
      have hyH : y ∈ (HA j).carrier := Or.inr hy
      rcases hHA_car j hyH with hGc | hVs
      · left; rcases hGc with hb | hc
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩)))
        · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hc⟩))
      · exact Or.inr hVs.1
    · intro y hy
      have hyH : y ∈ (HB j).carrier := Or.inr hy
      rcases hHB_car j hyH with hGc | hVs
      · left; rcases hGc with hb | hc
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩))
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hc⟩))
      · exact Or.inr hVs.1
  have hG2_oc_sub : SmoothModelGrope4D.openCapsCarrier G2 ⊆
      (SmoothModelGrope4D.bodyCarrier G \ SmoothModelGrope4D.bodyCarrier G2) ∪
      SmoothModelGrope4D.openCapsCarrier G ∪ V_clean := by
    rw [hG2_body_eq]
    refine union_subset (iUnion_subset fun j => fun y hy => ?_) (iUnion_subset fun j => fun y hy => ?_)
    · have hnotB : y ∉ B_12 := Set.disjoint_left.mp (hHA_oc j) hy
      rcases hHA_oc_sub j hy with (hb | hoc) | hv
      · exact Or.inl (Or.inl ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb.1⟩)), hnotB⟩)
      · exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hoc⟩)))
      · exact Or.inr hv.1
    · have hnotB : y ∉ B_12 := Set.disjoint_left.mp (hHB_oc j) hy
      rcases hHB_oc_sub j hy with (hb | hoc) | hv
      · exact Or.inl (Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨j, hb.1⟩), hnotB⟩)
      · exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hoc⟩)))
      · exact Or.inr hv.1
  exact ⟨G2, rfl, hG2_body_eq ▸ hB12_sub_bodyG, hG2_oc_sub, hG2_car_sub,
    Disjoint.mono_left hG2_car_sub (Disjoint.union_left hG_Z hV_Z)⟩

end Contract4To2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_towerSupport_split
#print axioms Poincare4DModern.Core.p1bStep3_stage6_cap_split_collar
#print axioms Poincare4DModern.Core.p1bStep3_shiftedOuter_stage6_base
#print axioms Poincare4DModern.Core.p1bStep3_contract_height4_to_height2_avoid
