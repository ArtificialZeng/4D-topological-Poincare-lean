import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_01A_DetourAndNoSites4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6OuterContract4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03A_Stage6ShiftLift4D

/-!
# Pillar 1B Direct V2 Step 3A — Mode-II Core-Avoiding Stage-6 Lift (`UniEng_M2_01`)
(`OAI_SwarmP1BDirect_Step3_UniEng_M2_01_Stage6CoreAvoid4D`)

Proves the 100% obstruction-free, arbitrary-`.first`-twist **Mode-II Stage-6 core-avoiding lift**
used by BOTH Prop. 18.1 Step 0 (`S_raw` over `S0.cap7_gp`) AND Prop. 18.1 Step 3 (`F_-^2` over
`G7_pos₂`):
1. **`UniEngModeIIFullCoreSpec`**: full-support (`T.support`) + external-`K_caps`-avoiding Mode-II
   core lift specification carrying an ambient open room `V_ext` and closed `Z_ext_avoid` avoided by
   the compact external cap core `K_ext`.
2. **`uniEng_m2_stage6_realNormal_nbhd_full`**: upgrades `p1bStep3_sub1E_stage6_realNormal_nbhd` so
   `r₆.surface.image ⊆ V_supp_K` and EVERY point of `r₆.support ∪ (W ∩ Φ ⁻¹' K_caps)` inside
   `V_supp_K` has `(e_r.symm y).2.im = 0`.
3. **`uniEng_m2_outletCap_reparam_to_polar_v1ne`**: strengthens `p1bStep3_outletCap_reparam_to_polar`
   by certifying that `((p.2 : Euc2) 1 ≠ 0) → ((p'.2 : Euc2) 1 ≠ 0)` on the inner compact core.
4. **`uniEng_m2_stage6_coreAvoid`**: unconditional Mode-II Stage-6 (`d = 0`) core-avoiding lift
   over arbitrary immersed `.second` outlet caps `C_out o` (works for ANY `.first`-cap twist `k_p ∈ ℤ`!).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — `UniEngModeIIFullCoreSpec` Definition -/

section ModeIISpecDef

/-- Full-support (`T.support`) + external-`K_caps`-avoiding Mode-II core lift specification for a
`d`-stage OAI tower `T`:
- Every lifted grope `G` has `bodyCarrier G ⊆ Φ '' W` and avoids `K_caps` globally (`Disjoint G.carrier K_caps`);
- External Stage-7 cap cores live inside a fixed compact `K_ext ⊆ V_ext` disjoint from `Z_ext_avoid`;
- Every nonzero normal shift `(G.subGrope α ρ).1.carrier` (`α ≠ 0`, `ρ ≤ |sin α| / 4`) avoids ALL of
  `Φ '' T.support` (including Stage-6 surfaces and arbitrarily twisted Stage-6 `.first` caps `r₆.cap p`!). -/
def UniEngModeIIFullCoreSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) (K_caps V_ext Z_ext_avoid : Set M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace) (K_ext : Set M),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        IsCompact K_ext ∧ K_ext ⊆ V_ext ∧ Disjoint K_ext Z_ext_avoid ∧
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
                y ∈ Φ '' K_body ∨ y ∈ K_ext ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∨ y ∈ K_ext ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound d)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4),
                have hρ32 : ρ ≤ 1 / 32 :=
                  fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' T.support))

end ModeIISpecDef

/-! ## Section 2 — Full Surface `w.im = 0` Neighborhood for `r₆.support ∪ Φ⁻¹(K_caps)` -/

section Stage6RealNormalFull

/-- Strengthens `p1bStep3_sub1E_stage6_realNormal_nbhd`: produces an open neighborhood `V_supp_K`
covering the ENTIRE `r₆.surface.image` (inside `e_r '' (U_surf ×ˢ ball 0 (ρ_tube / 2))`) such that
EVERY point `y ∈ V_supp_K` lying in `r₆.support` OR with `Φ y ∈ K_caps` satisfies
`(e_r.symm y).2.im = 0`! -/
lemma uniEng_m2_stage6_realNormal_nbhd_full
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r₆ : TowerStage .partiallyCapped)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M} {K_caps : Set M}
    (hWo : IsOpen W)
    (hΦ_cont : ContinuousOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (Φ '' (r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support)) K_caps)
    (hK_real : ∀ (o : r₆.Outlet) (ρ : ℝ), 0 < ρ → ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
      (r₆.outletCircle o).support ⊆ V_o ∧
      ∀ y ∈ V_o, Φ y ∈ K_caps → ∃ s ∈ r₆.surface.sites.surface, ∃ t : ℝ,
        |t| < ρ ∧ y = r₆.surface.chart (s, (t : ℂ))) :
    ∃ (e_r : OpenPartialHomeomorph (r₆.surface.sites.ambientSurface × ℂ) complexTwoSpace)
      (U_surf : Set r₆.surface.sites.ambientSurface) (ρ_tube : ℝ) (V_supp_K : Set complexTwoSpace),
      r₆.surface.sites.zeroSection ⊆ e_r.source ∧
      DiffeoOn (⇑e_r) e_r.source ∧
      (⇑e_r = r₆.surface.chart) ∧
      IsOpen U_surf ∧ r₆.surface.sites.surface ⊆ U_surf ∧ 0 < ρ_tube ∧
      U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r₆.surface.chart ⁻¹' W ∧
      IsOpen V_supp_K ∧ r₆.surface.image ⊆ V_supp_K ∧
      V_supp_K ⊆ e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2)) ∧
      (∀ y ∈ V_supp_K, y ∈ r₆.support → (e_r.symm y).2.im = 0) ∧
      (∀ y ∈ V_supp_K, Φ y ∈ K_caps → (e_r.symm y).2.im = 0) := by
  classical
  obtain ⟨e_r, U_surf, _, _, ρ_tube, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₆.surface hWo (r₆.body.trans hr₆_W)
  let W_half : Set complexTwoSpace := e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2))
  have hWhalf_open : IsOpen W_half :=
    e_r.isOpen_image_of_subset_source (hU_open.prod isOpen_ball)
      ((Set.prod_mono Subset.rfl (ball_subset_ball (by linarith))).trans (htube_sub.trans inter_subset_left))
  have hWhalf_sub_W : W_half ⊆ W := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    rw [congrFun he_eq]
    exact (htube_sub ⟨hs, ball_subset_ball (by linarith) hw⟩).2
  have hSurf_Whalf : r₆.surface.image ⊆ W_half := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(s, 0), ⟨hU_sub hs, mem_ball_self (by positivity)⟩, ?_⟩
    rw [congrFun he_eq]; rfl
  -- Part 1: Exclude compact inner cores of all `.first` caps `r₆.cap p`.
  have hCap_split (p : r₆.surface.sites.sites) :
      ∃ K_in : Set complexTwoSpace, IsCompact K_in ∧ Disjoint K_in r₆.surface.image ∧
        ∀ y ∈ (r₆.cap p.1).image, y ∉ K_in →
          y ∈ W_half ∧ (e_r.symm y).2.im = 0 := by
    have hgerm : SameBoundaryGerm (r₆.cap p.1).attachingBoundary.chart
        (r₆.surface.outgoingBoundary (p, .first)).chart := r₆.boundaryMatches rfl p
    obtain ⟨V_g, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
    obtain ⟨V_g', hVg'_open, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
    obtain ⟨δ_g, hδg_pos, hδg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg'_open hVg'_sub
    let δ : ℝ := min (δ_g / 2) (min (ρ_tube / 4) (1 / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    let K_in : Set complexTwoSpace :=
      (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hnoSites : (r₆.cap p.1).sites.sites = ∅ := r₆.capsHaveNoSites rfl p.1 p.2
    have hpd_all : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∈ (r₆.cap p.1).sites.puncturedDisk := fun z hz =>
      ⟨mem_closedUnitDisk_iff.mpr hz, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
        intro q hq; rw [hnoSites] at hq; exact hq.elim⟩
    have hKin_sub_int : K_in ⊆ (r₆.cap p.1).interiorImage := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z,
        (r₆.cap p.1).sites.plane_mem_surface (hpd_all z hz_lt1.le), rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
      have hEq' : (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion u.1) =
          (r₆.cap p.1).parametrization ((r₆.cap p.1).sites.planeInclusion z) := by
        have hEq0 : (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion u.1, u.2) =
            (r₆.cap p.1).chart ((r₆.cap p.1).sites.planeInclusion z, 0) := hEq
        rwa [hu2] at hEq0
      have hpl := (r₆.cap p.1).embeddingOn_parametrization.injOn
        ((r₆.cap p.1).sites.plane_mem_surface (hpd_all u.1 hu1.le))
        ((r₆.cap p.1).sites.plane_mem_surface (hpd_all z hz_lt1.le)) hEq'
      have hz_eq := (r₆.cap p.1).sites.diffeoOn_planeInclusion.injOn
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart (hpd_all u.1 hu1.le))
        ((r₆.cap p.1).sites.puncturedDisk_subset_chart (hpd_all z hz_lt1.le)) hpl
      rw [← hz_eq] at hz_lt1; linarith
    have hKin_cpt : IsCompact K_in :=
      ((isCompact_closedBall (0 : ℂ) (1 - δ)).prod isCompact_singleton).image_of_continuousOn
        ((r₆.cap p.1).diffeoOn.cont.comp ((r₆.cap p.1).sites.thickenedBase_diffeoOn.cont.mono
          fun ⟨z, w⟩ ⟨hz, hw⟩ => ⟨hpd_all z ((mem_closedBall_zero_iff.mp hz).trans (by linarith)), hw⟩)
          (fun ⟨z, w⟩ ⟨hz, hw⟩ => ⟨(r₆.cap p.1).sites.plane_mem_surface
            (hpd_all z ((mem_closedBall_zero_iff.mp hz).trans (by linarith))), hw⟩))
    refine ⟨K_in, hKin_cpt, (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left hKin_sub_int, fun y hy hy_nK => ?_⟩
    rw [uniEng_noSites_image_eq (r₆.cap p.1) hnoSites] at hy
    rcases hy with ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_gt : 1 - δ < ‖z‖ := by
      by_contra hle; push Not at hle
      exact hy_nK ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩
    have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
    have hz_Vg : (z, (0 : ℂ)) ∈ V_g := hVg'_mem (hδg_thick (Metric.mem_thickening_iff.mpr
      ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection z]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        have : δ ≤ δ_g / 2 := min_le_left _ _; linarith⟩))
    have hEq_ch := hVg_eq (z, 0) hz_Vg
    rw [FramedSurface.outgoingBoundary_eq, Function.comp_apply, HandleSites.outletChart_base] at hEq_ch
    have hgen_mem : r₆.surface.sites.generatingCircle p.1 .first (radialDirection z) ∈ r₆.surface.sites.surface :=
      (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles p.2 .first _)).1
    have ht_lt : ‖((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, TorusFactor.signedDistance, id_eq, abs_of_nonneg (by linarith)]
      have : δ ≤ ρ_tube / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
    have hpt_mem : (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
        ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) ∈ U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2) :=
      ⟨hU_sub hgen_mem, mem_ball_zero_iff.mpr ht_lt⟩
    have hpt_src : (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
        ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hpt_mem.1, ball_subset_ball (by linarith) hpt_mem.2⟩).1
    have hEq_er : (r₆.cap p.1).attachingBoundary.chart (z, 0) =
        e_r (r₆.surface.sites.generatingCircle p.1 .first (radialDirection z),
          ((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)) := by
      rw [hEq_ch, congrFun he_eq]
    refine ⟨⟨_, hpt_mem, hEq_er.symm⟩, ?_⟩
    rw [hEq_er, e_r.left_inv hpt_src]; simp
  let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
  let _instO : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
  choose K_in hKin_cpt hKin_disj hKin_prop using hCap_split
  let K_bad : Set complexTwoSpace := ⋃ p : r₆.surface.sites.sites, K_in p
  have hKbad_cl : IsClosed K_bad := (isCompact_iUnion hKin_cpt).isClosed
  let V_supp : Set complexTwoSpace := W_half \ K_bad
  have hVsupp_open : IsOpen V_supp := hWhalf_open.sdiff hKbad_cl
  have hSurf_Vsupp : r₆.surface.image ⊆ V_supp := fun y hy =>
    ⟨hSurf_Whalf hy, fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨p, hp⟩
      exact Set.disjoint_left.mp (hKin_disj p) hp hy⟩
  -- Part 2: Intersect with `(⋃ o, V_o) ∪ (W ∩ Φ⁻¹(K_capsᶜ))` to enforce `w.im = 0` on `Φ⁻¹(K_caps)`.
  choose V_o hVo_open hVo_sub hVo_real using fun o : r₆.Outlet => hK_real o (ρ_tube / 2) (by positivity)
  let V_K : Set complexTwoSpace := (⋃ o : r₆.Outlet, V_o o) ∪ (W ∩ Φ ⁻¹' K_capsᶜ)
  have hVK_open : IsOpen V_K :=
    (isOpen_iUnion hVo_open).union (hΦ_cont.isOpen_inter_preimage hWo hK_cl.isOpen_compl)
  have hSurf_VK : r₆.surface.image ⊆ V_K := fun y hy => by
    by_cases hb : y ∈ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support
    · rcases mem_iUnion.mp hb with ⟨o, ho⟩
      exact Or.inl (mem_iUnion.mpr ⟨o, hVo_sub o ho⟩)
    · refine Or.inr ⟨hr₆_W (r₆.body hy), fun hK => ?_⟩
      exact Set.disjoint_left.mp hK_rest ⟨y, ⟨r₆.body hy, hb⟩, rfl⟩ hK
  refine ⟨e_r, U_surf, ρ_tube, V_supp ∩ V_K, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, hVsupp_open.inter hVK_open,
    subset_inter hSurf_Vsupp hSurf_VK, inter_subset_left.trans sdiff_subset, ?_, ?_⟩
  · intro y hy hy_sup
    rw [r₆.support_eq_caps_union rfl] at hy_sup
    rcases hy_sup with hyS | hyC
    · rcases hyS with ⟨s, hs, rfl⟩
      have hmem_src : (s, (0 : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub hs, mem_ball_self hρ_pos⟩).1
      have heq_e : r₆.surface.parametrization s = e_r (s, 0) := by
        rw [congrFun he_eq]; rfl
      rw [heq_e, e_r.left_inv hmem_src]; simp
    · rcases mem_iUnion₂.mp hyC with ⟨p, hp, hyp⟩
      have hnot : y ∉ K_in ⟨p, hp⟩ := fun h => hy.1.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, h⟩)
      exact (hKin_prop ⟨p, hp⟩ y hyp hnot).2
  · intro y hy hyK
    rcases hy.2 with hVo | hnotK
    · rcases mem_iUnion.mp hVo with ⟨o, hyo⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := hVo_real o y hyo hyK
      have hmem_src : (s, (t : ℂ)) ∈ e_r.source :=
        (htube_sub ⟨hU_sub hs, mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith)⟩).1
      have heq_e : r₆.surface.chart (s, (t : ℂ)) = e_r (s, (t : ℂ)) := by
        rw [congrFun he_eq]
      rw [heq_e, e_r.left_inv hmem_src]; simp
    · exact absurd hyK hnotK.2

end Stage6RealNormalFull

/-! ## Section 3 — `v 1 ≠ 0`-Preserving Outlet-Cap Polar Reparametrization -/

section OutletCapReparamV1Ne

set_option maxHeartbeats 1200000 in
/-- Upgrade of `p1bStep3_outletCap_reparam_to_polar` (`Stage6OuterContract4D`): preserves
`(p.2 : Euc2) 1 ≠ 0` on the inner compact core (via `fplus_polarCollarMap_im_ne_zero`), so any
normal-shifted subcap `C'.subCap` lands exclusively in `{q | ‖q.1‖ ≤ 1 - ε_g / 2 ∧ (q.2 : Euc2) 1 ≠ 0}`
or on the exact polar collar `{1 - η / 8 ≤ ‖p.1‖ ≤ 1}`! -/
theorem uniEng_m2_outletCap_reparam_to_polar_v1ne
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_orig : FramedDiskBoundary M K}
    (C : SmoothCap4D b_orig) (g : FramedCircle)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W) (hΦ_inj : InjOn Φ W) (hgW : g.support ⊆ W)
    (hCollar : (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ g.chart))
    (hC_disj_g : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Φ '' g.support))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {ρ_v : ℝ} (hρv_pos : 0 < ρ_v) :
    ∃ (K_in : Set M) (ρ_max : ℝ),
      IsCompact K_in ∧
      K_in ⊆ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ‖(p.2 : Euc2)‖ ≤ ρ_v} ∧
      0 < ρ_max ∧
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
            b.map p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
          ∃ C' : SmoothCap4D b,
            Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
            C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
              C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
            (∀ p : StandardHandle,
              (C'.disc.framing p ∈ K_in ∧
                ((p.2 : Euc2) 1 ≠ 0 →
                  C'.disc.framing p ∈
                    C.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2 ∧ (q.2 : Euc2) 1 ≠ 0})) ∨
              (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                C'.disc.framing p = Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))))) := by
  classical
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨V_col, hVcol_nhds, hVcol_eq⟩ := Filter.eventually_iff_exists_mem.mp hCollar
  obtain ⟨V_col', hVcol'_open, hVcol'_sub, hVcol'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVcol_nhds
  have hVcol'_agree : ∀ w ∈ V_col', C.disc.extMap (complexTwoToEuc4CLE_A8 w) = Φ (g.chart w) :=
    fun w hw => hVcol_eq w (hVcol'_mem hw)
  let V₀ : Set complexTwoSpace := V_col' ∩ (e_g.source ∩ g.chart ⁻¹' W)
  have hV₀_open : IsOpen V₀ :=
    hVcol'_open.inter ((hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hWo)
  have hV₀_sub : attachingCircle ⊆ V₀ := fun w hw => ⟨hVcol'_sub hw, hg_src hw, hgW ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV₀_open hV₀_sub
  let ε_g : ℝ := min (ε₀ / 4) (η / 32)
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (by positivity)
  have hεg_lt : ε_g < η / 16 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hball_V₀ : ∀ w : complexTwoSpace, |‖w.1‖ - 1| < 2 * ε_g → ‖w.2‖ < 2 * ε_g → w ∈ V₀ := by
    intro w h1 h2
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection w.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₀_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    have hlt0 : 2 * ε_g < ε₀ := by have : ε_g ≤ ε₀ / 4 := min_le_left _ _; linarith
    exact max_lt (h1.trans hlt0) (h2.trans hlt0)
  let K_in : Set M := C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - ε_g / 2 ∧ ‖(p.2 : Euc2)‖ ≤ ρ_v}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - ε_g / 2 ∧ ‖(p.2 : Euc2)‖ ≤ ρ_v} :=
      (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).inter
        (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const)
    exact hcl.isCompact.image C.disc.framing.continuous
  have hKin_sub : K_in ⊆ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ‖(p.2 : Euc2)‖ ≤ ρ_v} := by
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
    exact ⟨p, ⟨mem_ball_zero_iff.mpr (by linarith [hp1, hεg_pos]), hp2⟩, rfl⟩
  have hΦ_cont_V₀ : ContinuousOn (Φ ∘ g.chart) V₀ := by
    intro w hw
    have hev : (Φ ∘ g.chart) =ᶠ[𝓝 w] (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) :=
      Filter.eventually_of_mem (hVcol'_open.mem_nhds hw.1) fun y hy => (hVcol'_agree y hy).symm
    exact ((C.disc.contMDiff_extMap.continuous.comp complexTwoToEuc4CLE_A8.continuous).continuousAt.congr
      hev.symm).continuousWithinAt
  have hO₂_open : IsOpen (V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ) :=
    hΦ_cont_V₀.isOpen_inter_preimage hV₀_open hKin_cpt.isClosed.isOpen_compl
  have hO₂_sub : attachingCircle ⊆ V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ := fun w hw =>
    ⟨hV₀_sub hw, Set.disjoint_right.mp (hC_disj_g.mono_left (hKin_sub.trans (image_mono fun _ h => h.1)))
      ⟨g.chart w, ⟨w, hw, rfl⟩, rfl⟩⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hO₂_open hO₂_sub
  let ρ_max : ℝ := min (1 / (4 * C_η)) (min (ε_g / 4) (min (1 / 4) (min (ε₁ / 4) (ρ_v / 4))))
  have hρ_max_pos : 0 < ρ_max :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨K_in, ρ_max, hKin_cpt, hKin_sub, hρ_max_pos,
    fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd _hTW_id sgn hsgn hb_eq => ?_⟩
  have hρC : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base ≤ 1 / (4 * C_η) := le_of_lt (lt_of_lt_of_le hρ_lt (min_le_left _ _))
    have h2 : ρ_base * C_η ≤ (1 / (4 * C_η)) * C_η := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : (1 / (4 * C_η)) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
    linarith
  have hρε : ρ_base < ε_g / 4 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ_base < 1 / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρε1 : ρ_base < ε₁ / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρv_lt : ρ_base < ρ_v / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ_rad : ρ_base < (1 - η / 2) / 2 := by linarith
  obtain ⟨hU_pol_open, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
  let Q : Euc4 → Euc4 := fun z => complexTwoToEuc4CLE_A8 (baseCoord z)
  let F : Euc4 → M := C.disc.extMap ∘ Q
  let U_dom : Set Euc4 := {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2}
  have hUdom_open : IsOpen U_dom :=
    isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous))) continuous_const
  have hHandle_sub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, -, rfl⟩
    change |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 3 / 2
    have h1 : |(p.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) (1 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.2.2)
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
  have hQ_reg : ∀ z ∈ U_dom, ContDiffAt ℝ ∞ Q z ∧ Function.Bijective (fderiv ℝ Q z) := by
    intro z hz
    have hv1 : |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2 := by rw [hTW_snd]; exact hz
    have h1 : ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η ρ_base sgn) (TW z) :=
      (hpol_cd _ hv1).contDiffAt (hU_pol_open.mem_nhds hv1)
    have hbc_cd : ContDiffAt ℝ ∞ baseCoord z := h1.comp z hTW_cd.contDiffAt
    have hbc_bij : Function.Bijective (fderiv ℝ baseCoord z) := by
      change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
      rw [fderiv_comp z (h1.differentiableAt (by simp)) (hTW_cd.differentiable (by simp) z)]
      exact (hpol_bij _ hv1).comp (hTW_bij z)
    have hQcd : ContDiffAt ℝ ∞ Q z := complexTwoToEuc4CLE_A8.contDiff.contDiffAt.comp z hbc_cd
    have hQbij : Function.Bijective (fderiv ℝ Q z) := by
      change Function.Bijective (fderiv ℝ (complexTwoToEuc4CLE_A8 ∘ baseCoord) z)
      rw [fderiv_comp z complexTwoToEuc4CLE_A8.differentiableAt (hbc_cd.differentiableAt (by simp)),
        ContinuousLinearEquiv.fderiv]
      exact complexTwoToEuc4CLE_A8.bijective.comp hbc_bij
    exact ⟨hQcd, hQbij⟩
  have hQ_handle : ∀ p : StandardHandle, ∃ p' : StandardHandle,
      Q (handleToEuc4 p) = handleToEuc4 p' ∧
      ‖(p'.1 : Euc2)‖ ≤ ‖(p.1 : Euc2)‖ ∧
      ‖(p'.2 : Euc2)‖ ≤ ρ_v ∧
      ((p.2 : Euc2) 1 ≠ 0 → (p'.2 : Euc2) 1 ≠ 0) := by
    intro p
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h1 : ‖(baseCoord (handleToEuc4 p)).1‖ ≤ ‖(p.1 : Euc2)‖ := by
      have h := hbd.1; rw [← hbc_eq, hTW_norm] at h; simpa [handleToEuc4] using h
    have h2 : ‖(baseCoord (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := by rw [hbc_eq]; exact hbd.2.1
    let u' : ClosedD2 := ⟨complexToEuc2CLE_A8 (baseCoord (handleToEuc4 p)).1, by
      rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm]
      exact h1.trans (mem_closedBall_zero_iff.mp p.1.2)⟩
    let v' : ClosedD2 := ⟨complexToEuc2CLE_A8 (baseCoord (handleToEuc4 p)).2, by
      rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm]; linarith⟩
    refine ⟨(u', v'), rfl, by simp [u', complexToEuc2CLE_A8_norm, h1],
      by simp [v', complexToEuc2CLE_A8_norm]; linarith, fun hv1 => ?_⟩
    have hv1_tw : (euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1 ≠ 0 := by
      rw [hTW_snd]; simpa [handleToEuc4] using hv1
    have hv1_bd : |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 1 := by
      rw [hTW_snd]
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) (1 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp p.2.2)
      simpa [handleToEuc4] using hle
    have him := fplus_polarCollarMap_im_ne_zero (η := η) hρ0 hsgn hv1_bd hv1_tw
    have hmk : (complexToEuc2CLE_A8 (baseCoord (handleToEuc4 p)).2) 1 = (baseCoord (handleToEuc4 p)).2.im := by
      simp [complexToEuc2CLE_A8, mkEuc2]
    change (complexToEuc2CLE_A8 (baseCoord (handleToEuc4 p)).2) 1 ≠ 0
    rw [hmk]; exact him
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_open hHandle_sub
      (fun z hz => C.disc.contMDiff_extMap.contMDiffAt.comp z (hQ_reg z hz).1.contMDiffAt |>.contMDiffWithinAt)
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]; rfl
    rw [hev.fderiv_eq]
    obtain ⟨p', hp', -, -, -⟩ := hQ_handle p
    let e := chartAt Euc4 (C.disc.extMap (handleToEuc4 p'))
    have hcd1 : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (handleToEuc4 p') :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ C.disc.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (Q (handleToEuc4 p))) ∘ C.disc.extMap) ∘ Q)
      (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) (by rw [hp']; exact hcd1.differentiableAt (by simp))
        ((hQ_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).1.differentiableAt (by simp)), hp']
    exact (C.bij_fderiv p').comp (hQ_reg _ (hHandle_sub ⟨p, mem_univ _, rfl⟩)).2
  have hE_loc_inj : ∀ p : StandardHandle,
      ∃ V ∈ 𝓝 p, InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) V := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hOuter_V₀ : ∀ p : StandardHandle, 1 - ε_g / 2 ≤ ‖(p.1 : Euc2)‖ →
      baseCoord (handleToEuc4 p) ∈ V₀ ∧
      F (handleToEuc4 p) = Φ (g.chart (baseCoord (handleToEuc4 p))) := by
    intro p hge
    have hbd := p1bStep3_polarCollarMap_ext_bounds hη0 hη1 hρ0 hsgn hεg_pos hεg_lt hρε
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.1.2) (by linarith))
      (by rw [hTW_snd]; simpa [handleToEuc4] using lt_of_le_of_lt (mem_closedBall_zero_iff.mp p.2.2) (by norm_num))
    have hbc_eq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h3 := hbd.2.2 (by rw [hTW_norm]; simpa [handleToEuc4] using hge)
    have hwV₀ : baseCoord (handleToEuc4 p) ∈ V₀ := hball_V₀ _ (by simpa [hbc_eq] using h3.1)
      (by simpa [hbc_eq] using h3.2)
    exact ⟨hwV₀, hVcol'_agree _ hwV₀.1⟩
  have hBdy_O₂ : ∀ q : attachingRegion, baseCoord (handleToEuc4 q.1) ∈ V₀ ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ := by
    intro q
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.1.2)
      (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2)
    have hu1 : ‖(euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1‖ = 1 := by
      rw [hTW_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
    have hbc_eq : baseCoord (handleToEuc4 q.1) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 q.1))).1, (euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    have h1 : |‖(baseCoord (handleToEuc4 q.1)).1‖ - 1| ≤ ρ_base := by rw [hbc_eq]; exact hbd.2.2 hu1
    have h2 : ‖(baseCoord (handleToEuc4 q.1)).2‖ ≤ 2 * ρ_base := by rw [hbc_eq]; exact hbd.2.1
    have hrad1 : ‖(radialDirection (baseCoord (handleToEuc4 q.1)).1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist (baseCoord (handleToEuc4 q.1)).1 (radialDirection (baseCoord (handleToEuc4 q.1)).1).val =
        |‖(baseCoord (handleToEuc4 q.1)).1‖ - 1| := by
      rw [dist_eq_norm]
      have hsub : (baseCoord (handleToEuc4 q.1)).1 - (radialDirection (baseCoord (handleToEuc4 q.1)).1).val =
          (‖(baseCoord (handleToEuc4 q.1)).1‖ - 1) • (radialDirection (baseCoord (handleToEuc4 q.1)).1).val := by
        rw [sub_smul, one_smul, scale_radialDirection]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₁_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection (baseCoord (handleToEuc4 q.1)).1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    exact max_lt (by linarith) (by linarith)
  have hRng_sub : ∀ p : StandardHandle, E_glob (handleToEuc4 p) ∈ Set.range C.disc.framing := by
    intro p; rw [hE_eq p]
    obtain ⟨p', hp', -, -, -⟩ := hQ_handle p
    exact ⟨p', by rw [← C.disc.extMap_eq p']; exact congrArg C.disc.extMap hp'.symm⟩
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq p.1, hb_eq p]
        exact (hOuter_V₀ p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).2
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact hRng_sub p)
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  have hopen_sub : D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    obtain ⟨p', hp', hle, -, -⟩ := hQ_handle p
    exact ⟨p', mem_ball_zero_iff.mpr (lt_of_le_of_lt hle (mem_ball_zero_iff.mp hp)),
      by rw [← C.disc.extMap_eq p']; exact congrArg C.disc.extMap hp'.symm⟩
  have hopen_disj : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hEq' : E_glob (handleToEuc4 p) = b.map q := hEq.symm
    rw [hE_eq p, hb_eq q] at hEq'
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - ε_g / 2
    · obtain ⟨p', hp', hle, hle_v, -⟩ := hQ_handle p
      have hmem : F (handleToEuc4 p) ∈ K_in :=
        ⟨p', ⟨le_trans hle hlt.le, hle_v⟩, by rw [← C.disc.extMap_eq p']; exact congrArg C.disc.extMap hp'.symm⟩
      exact (hBdy_O₂ q).2 (show Φ (g.chart (baseCoord (handleToEuc4 q.1))) ∈ K_in from hEq' ▸ hmem)
    · push Not at hlt
      have hp_out := hOuter_V₀ p hlt
      have hq_out := hOuter_V₀ q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith)
      change F (handleToEuc4 p) = _ at hEq'
      rw [hp_out.2] at hEq'
      have h1 := hΦ_inj hp_out.1.2.2 hq_out.1.2.2 hEq'
      have h2 := e_g.injOn hp_out.1.2.1 hq_out.1.2.1 (by rw [congrFun hg_eq, congrFun hg_eq]; exact h1)
      have hp2 : |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 3 / 2 := by
        rw [hTW_snd]
        have hle1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hle2 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)
        linarith
      have hq2 : |(euc4ToEuc2Prod (TW (handleToEuc4 q.1))).2 1| ≤ 3 / 2 := by
        rw [hTW_snd]
        have hle1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2
        have hle2 : |(euc4ToEuc2Prod (handleToEuc4 q.1)).2 1| ≤ ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).2‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 q.1)).2 (1 : Fin 2)
        linarith
      have h3 := hpol_inj hp2 hq2 h2
      have h4 : p = q.1 := isEmbedding_handleToEuc4.injective (hTW_inj h3)
      have hlt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [h4, heq1] at hlt1; exact lt_irrefl 1 hlt1
  let C' : SmoothCap4D b := ⟨D, hE_bij, hopen_disj⟩
  have hC'_eq (p : StandardHandle) : C'.disc.framing p = F (handleToEuc4 p) := hE_eq p
  refine ⟨C', by rintro _ ⟨p, rfl⟩; exact hRng_sub p, hopen_sub, fun p => ?_⟩
  rw [hC'_eq p]
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - ε_g / 2
  · obtain ⟨p', hp', hle, hle_v, hv1ne⟩ := hQ_handle p
    have hEq_p' : F (handleToEuc4 p) = C.disc.framing p' := by
      have h1 : C.disc.extMap (Q (handleToEuc4 p)) = C.disc.extMap (handleToEuc4 p') := congrArg C.disc.extMap hp'
      exact h1.trans (C.disc.extMap_eq p')
    refine Or.inl ⟨⟨p', ⟨le_trans hle hlt.le, hle_v⟩, hEq_p'.symm⟩, fun hv1 => ?_⟩
    exact ⟨p', ⟨mem_ball_zero_iff.mpr (by linarith), hv1ne hv1⟩, hEq_p'.symm⟩
  · push Not at hlt
    exact Or.inr ⟨by linarith, (hOuter_V₀ p hlt).2⟩

end OutletCapReparamV1Ne

/-! ## Section 4 — Unconditional Mode-II Stage-6 Core-Avoiding Lift (`d = 0`) -/

section Stage6ModeIICoreAvoid

private def uniEng_m2_subStage_basisB_subCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (j : Fin (S.subStage hα hρ0 hρ).toThickened.genus)
    (CB : SmoothCap4D (S.toThickened.basisB j)) :
    SmoothCap4D ((S.subStage hα hρ0 hρ).toThickened.basisB j) :=
  CB.subCap (by rw [abs_neg]; exact (abs_arcsin_eight_mul_le hα).1) hρ0 hρ

private lemma uniEng_m2_subStage_basisB_subCap_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α ρ : ℝ} (hα : |α| ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (j : Fin (S.subStage hα hρ0 hρ).toThickened.genus)
    (CB : SmoothCap4D (S.toThickened.basisB j))
    (p : StandardHandle) :
    ∃ v_sh : ClosedD2,
      (v_sh : Euc2) 1 = Real.sin (-Real.arcsin (8 * α)) + ρ * (p.2 : Euc2) 1 ∧
      (uniEng_m2_subStage_basisB_subCap S hα hρ0 hρ j CB).disc.framing p =
        CB.disc.framing (p.1, v_sh) := by
  have hαB : |-Real.arcsin (8 * α)| ≤ 1 / 16 := by
    rw [abs_neg]; exact (abs_arcsin_eight_mul_le hα).1
  refine ⟨⟨WithLp.toLp 2 ![ρ * (p.2 : Euc2) 0,
      Real.sin (-Real.arcsin (8 * α)) + ρ * (p.2 : Euc2) 1], by
    rw [mem_closedBall_zero_iff]
    have h1 := normalStripBlendMap_maps_closedD2 hαB hρ0 hρ (u := torusBaseE0)
      (mem_closedBall_zero_iff.mp p.2.2)
    rwa [normalStripBlendMap_eq_affine (by rw [norm_torusBaseE0]; norm_num)] at h1⟩,
    rfl, rfl⟩

set_option maxHeartbeats 2800000 in
/-- **Unconditional Mode-II Stage-6 Core-Avoiding Lift (`uniEng_m2_stage6_coreAvoid`)**:
Works for ANY `r₆ : TowerStage .partiallyCapped` (arbitrary `.first`-cap twists `k_p ∈ ℤ`, untwisted
`.second` outlets `r₆.freeFactorUntwisted`), arbitrary closed `K_caps` (avoiding `r₆.support \ B_out`
and real-normal near `B_out`), and arbitrary immersed `.second` caps `C_out o`! -/
theorem uniEng_m2_stage6_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (h₆_sub : ∀ o : r₆.Outlet, (h₆ o).support ⊆ r₆.support)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    {K_caps V_ext Z_ext_avoid : Set M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    (hK_cl : IsClosed K_caps)
    (hK_rest : Disjoint (Φ '' (r₆.support \ ⋃ o : r₆.Outlet, (r₆.outletCircle o).support)) K_caps)
    (hK_real : ∀ (o : r₆.Outlet) (ρ : ℝ), 0 < ρ → ∃ V_o : Set complexTwoSpace, IsOpen V_o ∧
      (r₆.outletCircle o).support ⊆ V_o ∧
      ∀ y ∈ V_o, Φ y ∈ K_caps → ∃ s ∈ r₆.surface.sites.surface, ∃ t : ℝ,
        |t| < ρ ∧ y = r₆.surface.chart (s, (t : ℂ)))
    (hZext_cl : IsClosed Z_ext_avoid)
    {b_out : r₆.Outlet → FramedDiskBoundary M K}
    (C_out : ∀ o : r₆.Outlet, SmoothCap4D (b_out o))
    (hOut_collar : ∀ o : r₆.Outlet,
      ((C_out o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ (r₆.outletCircle o).chart))
    (hOut_open_Vext : ∀ o : r₆.Outlet, ∃ ρ_v : ℝ, 0 < ρ_v ∧
      (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ ‖(p.2 : Euc2)‖ ≤ ρ_v} ⊆ V_ext)
    (hOut_open_disj_Zext : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_ext_avoid)
    (hOut_open_disj_r6 : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Φ '' r₆.support))
    (hOut_v1ne_disj_Kcaps : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2 ∧ (p.2 : Euc2) 1 ≠ 0})
        K_caps) :
    UniEngModeIIFullCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ K_caps V_ext Z_ext_avoid := by
  classical
  have hT_supp_eq : (Tower.attach r₆ h₆).support = r₆.support := by
    rw [Tower.support]; exact union_eq_left.mpr (iUnion_subset h₆_sub)
  have hT_att_eq : (Tower.attach r₆ h₆).attachingBoundary = r₆.surface.attachingBoundary := rfl
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · -- Nonempty sites: shift `S₆` by `α₀ = 1 / 400`, attach shifted `.second` caps `CB_sh`, contract via B-side,
    -- and glue back onto `S₆.baseMap` with `uniEng_glue_detourCap`!
    obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
    refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
    have hη1 : η < 1 / 2 := lt_of_lt_of_le hη_lt hη₀_half.le
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by linarith [hη₀_sites p hp, hη_lt]
    obtain ⟨e_r, U_surf, ρ_tube, V_supp_K, _, _, he_eq, _, hU_sub, hρt_pos, htube_sub,
      hVsupp_open, hSurf_Vsupp, hVsupp_sub_half, hVsupp_r6, hVsupp_K⟩ :=
      uniEng_m2_stage6_realNormal_nbhd_full r₆ hWo hΦ_cd.continuousOn hr₆_W hK_cl hK_rest hK_real
    obtain ⟨ρ_surf, ρ_tube_s, hρsurf_pos, hρtubes_pos, hSurf⟩ :=
      p1bStep3_oaiStage_to_smoothModelSurface r₆.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
        (r₆.body.trans hr₆_W) hW_K hη0 hη1 hη_sites
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    -- Open tube around `r₆.surface.image` inside `V_supp_K`!
    have hSurf0_Vsupp : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ V_supp_K := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact hSurf_Vsupp ⟨s, hs, rfl⟩
    obtain ⟨ρ_vs, hρvs_pos, hρvs_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
        r₆.surface.sites.isCompact_surface Subset.rfl hVsupp_open hSurf0_Vsupp
    -- Open tube around `K_s` inside `U_box ∩ V_supp_K`!
    have hKs_U : r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ)) ⊆ U_box ∩ V_supp_K := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      refine ⟨hUbox_sub (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
        Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩), hSurf_Vsupp ⟨s, hKs_sub hs, rfl⟩⟩
    obtain ⟨ρ_U, hρU_pos, hρU_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
        hKs_cpt hKs_sub (hUbox_o.inter hVsupp_open) hKs_U
    -- Outer collar ring domain (`1 - η/4 ≤ ‖z‖ ≤ 1`, strictly away from all torus sites `p`)!
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    let _instO : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    let K_ring_dom : Set ℂ := {z : ℂ | 1 - η / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
    have hKring_dom_cpt : IsCompact K_ring_dom :=
      (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
    have hKring_dom_pd : K_ring_dom ⊆ r₆.surface.sites.puncturedDisk := fun z hz => by
      refine ⟨mem_closedUnitDisk_iff.mpr hz.2, ?_⟩
      intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨p, hp, hpin⟩
      rw [ScaledDisk.mem_image_iff, mem_ball_zero_iff] at hpin
      have hnorm : ‖z‖ < ‖p.center‖ + p.radius := by
        have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
          simp [ScaledDisk.inverse, ScaledDisk.parametrize]; ring
        rw [hinv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos p.radius_pos,
          inv_mul_lt_iff₀ p.radius_pos, mul_one] at hpin
        have htri : ‖z‖ ≤ ‖z - p.center‖ + ‖p.center‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - p.center) p.center
        linarith
      linarith [hη_sites p hp, p.radius_pos, hz.1]
    let K_ring_s : Set r₆.surface.sites.ambientSurface := r₆.surface.sites.planeInclusion '' K_ring_dom
    have hKring_s_cpt : IsCompact K_ring_s :=
      hKring_dom_cpt.image_of_continuousOn
        (r₆.surface.sites.diffeoOn_planeInclusion.cont.mono (hKring_dom_pd.trans r₆.surface.sites.puncturedDisk_subset_chart))
    have hKring_s_sub : K_ring_s ⊆ r₆.surface.sites.surface := by
      rintro _ ⟨z, hz, rfl⟩; exact r₆.surface.sites.plane_mem_surface (hKring_dom_pd hz)
    let K_ring_0 : Set complexTwoSpace := r₆.surface.chart '' (K_ring_s ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKring0_cpt : IsCompact K_ring_0 :=
      (hKring_s_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun ⟨s, w⟩ ⟨hs, hw⟩ => ⟨hKring_s_sub hs, hw⟩)
    -- Compact `K_body ⊆ U_box ∩ V_supp_K` + open `U_tor ⊆ K_tor_cl ⊆ K_body` disjoint from `K_ring_0`!
    let K_s : Set r₆.surface.sites.ambientSurface :=
      r₆.surface.sites.planeInclusion '' (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus
    let K_tor_s : Set r₆.surface.sites.ambientSurface :=
      ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus
    have hKtor_s_cpt : IsCompact K_tor_s :=
      r₆.surface.sites.finite.isCompact_biUnion fun p hp =>
        isCompact_puncturedTorus.image_of_continuousOn
          ((r₆.surface.sites.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart)
    have hKtor_s_sub : K_tor_s ⊆ r₆.surface.sites.surface :=
      iUnion₂_subset fun p hp => by rintro _ ⟨t, ht, rfl⟩; exact r₆.surface.sites.torus_mem_surface hp t ht
    let K_tor_0 : Set complexTwoSpace := r₆.surface.chart '' (K_tor_s ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKtor0_cpt : IsCompact K_tor_0 :=
      (hKtor_s_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun ⟨s, w⟩ ⟨hs, hw⟩ => ⟨hKtor_s_sub hs, hw⟩)
    have hKtor0_disj_ring0 : Disjoint K_tor_0 K_ring_0 := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨s₁, w₁⟩, ⟨hs₁, hw₁⟩, rfl⟩ ⟨⟨s₂, w₂⟩, ⟨⟨z, hz, rfl⟩, hw₂⟩, hEq⟩
      have hw10 : w₁ = 0 := hw₁; have hw20 : w₂ = 0 := hw₂; subst hw10; subst hw20
      have hs_eq : r₆.surface.sites.planeInclusion z = s₁ :=
        congrArg Prod.fst (r₆.surface.diffeoOn.injOn
          (show (r₆.surface.sites.planeInclusion z, (0 : ℂ)) ∈ r₆.surface.sites.zeroSection from
            ⟨r₆.surface.sites.plane_mem_surface (hKring_dom_pd hz), mem_singleton 0⟩)
          (show (s₁, (0 : ℂ)) ∈ r₆.surface.sites.zeroSection from ⟨hKtor_s_sub hs₁, mem_singleton 0⟩) hEq)
      rcases mem_iUnion₂.mp hs₁ with ⟨p, hp, t, ht, rfl⟩
      obtain ⟨x, hx_u, hx_eq, _⟩ := r₆.surface.sites.exists_circle_coordinates hp (hKring_dom_pd hz).2 ht hs_eq
      have hnorm : ‖z‖ < 1 - η := by
        rw [hx_eq, ScaledDisk.parametrize]
        calc ‖p.center + p.radius • x‖ ≤ ‖p.center‖ + ‖p.radius • x‖ := norm_add_le _ _
          _ = ‖p.center‖ + p.radius := by rw [norm_smul, Real.norm_of_nonneg p.radius_pos.le,
              mem_unitCircleSet.mp hx_u, mul_one]
          _ < 1 - η := by linarith [hη_sites p hp, p.radius_pos]
      linarith [hz.1]
    have hKtor0_sub : K_tor_0 ⊆ (U_box ∩ V_supp_K) \ K_ring_0 := fun y hy =>
      ⟨by rcases hy with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; exact hKs_U ⟨(s, w), ⟨Or.inr hs, hw⟩, rfl⟩,
       Set.disjoint_left.mp hKtor0_disj_ring0 hy⟩
    obtain ⟨ε_tor, hεtor_pos, hεtor_cth⟩ :=
      hKtor0_cpt.exists_cthickening_subset_open ((hUbox_o.inter hVsupp_open).sdiff hKring0_cpt.isClosed) hKtor0_sub
    let K_tor_cl : Set complexTwoSpace := Metric.cthickening ε_tor K_tor_0
    let U_tor : Set complexTwoSpace := Metric.thickening ε_tor K_tor_0
    have hKtor_cl_cpt : IsCompact K_tor_cl := hKtor0_cpt.cthickening
    have hUtor_open : IsOpen U_tor := Metric.isOpen_thickening
    have hKtor0_Utor : K_tor_0 ⊆ U_tor := Metric.self_subset_thickening hεtor_pos _
    have hUtor_sub_Kcl : U_tor ⊆ K_tor_cl := Metric.thickening_subset_cthickening _ _
    obtain ⟨ρ_torV, hρtorV_pos, hρtorV_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
        hKtor_s_cpt hKtor_s_sub hUtor_open hKtor0_Utor
    let ρ_K : ℝ := min ρ_U (min ρ_torV (ρ_tube / 4))
    have hρK_pos : 0 < ρ_K := lt_min hρU_pos (lt_min hρtorV_pos (by positivity))
    let K_body : Set complexTwoSpace :=
      r₆.surface.chart '' (K_s ×ˢ closedBall (0 : ℂ) (2 * ρ_K)) ∪ K_tor_cl
    have hKbody_sub_UV : K_body ⊆ U_box ∩ V_supp_K :=
      union_subset
        ((image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by
          have : ρ_K ≤ ρ_U := min_le_left _ _; linarith)))).trans hρU_sub)
        (hεtor_cth.trans sdiff_subset)
    have hKbody_sub_U : K_body ⊆ U_box := hKbody_sub_UV.trans inter_subset_left
    have hKbody_cpt : IsCompact K_body := by
      have hsrc : K_s ×ˢ closedBall (0 : ℂ) (2 * ρ_K) ⊆ e_r.source := by
        rintro ⟨s, w⟩ ⟨hs, hw⟩
        have hlt : ‖w‖ < ρ_tube := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by
          have : ρ_K ≤ ρ_tube / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith)
        exact (htube_sub ⟨hU_sub (hKs_sub hs), mem_ball_zero_iff.mpr hlt⟩).1
      have h1 : IsCompact (r₆.surface.chart '' (K_s ×ˢ closedBall (0 : ℂ) (2 * ρ_K))) := by
        rw [← he_eq]
        exact (hKs_cpt.prod (isCompact_closedBall (0 : ℂ) (2 * ρ_K))).image_of_continuousOn
          (e_r.continuousOn.mono hsrc)
      exact h1.union hKtor_cl_cpt
    -- Outer collar ring tube avoiding `Φ⁻¹(K_caps)`, all `.first` caps `r₆.cap p`, AND `K_tor_cl`!
    let Caps_cl : Set complexTwoSpace := ⋃ p : r₆.surface.sites.sites, (r₆.cap p.1).image
    have hCaps_cl : IsClosed Caps_cl :=
      (isCompact_iUnion fun p : r₆.surface.sites.sites => (r₆.cap p.1).isCompact_image).isClosed
    let O_ring : Set complexTwoSpace := ((W ∩ Φ ⁻¹' K_capsᶜ) \ Caps_cl) \ K_tor_cl
    have hOring_open : IsOpen O_ring :=
      ((hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl).sdiff hCaps_cl).sdiff hKtor_cl_cpt.isClosed
    have hKring_in_Oring : r₆.surface.chart '' (K_ring_s ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ O_ring := by
      rintro _ ⟨⟨s, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hSurf_pt : r₆.surface.chart (r₆.surface.sites.planeInclusion z, 0) ∈ r₆.surface.image :=
        ⟨r₆.surface.sites.planeInclusion z, r₆.surface.sites.plane_mem_surface (hKring_dom_pd hz), rfl⟩
      have hnot_tor : ∀ (p : r₆.surface.sites.sites) (f : TorusFactor),
          r₆.surface.chart (r₆.surface.sites.planeInclusion z, 0) ∉
            (r₆.surface.outgoingBoundary (p, f)).support := by
        intro p f hmem
        rw [FramedCircle.image_eq_range_circle] at hmem
        rcases hmem with ⟨θ, hEq⟩
        rw [FramedSurface.circle_outgoingBoundary] at hEq
        have hpl := r₆.surface.embeddingOn_parametrization.injOn
          (r₆.surface.sites.axisCircles_subset_interior (r₆.surface.sites.generatingCircle_axisCircles p.2 f θ)).1
          (r₆.surface.sites.plane_mem_surface (hKring_dom_pd hz)) hEq
        have hne_pt := fplus_planeInclusion_ne_coordinateCircle p.2 (hKring_dom_pd hz) f θ
        exact hne_pt hpl.symm
      refine ⟨⟨⟨hr₆_W (r₆.body hSurf_pt), fun hK => ?_⟩, fun hCap => ?_⟩, fun hKcl => ?_⟩
      · refine Set.disjoint_left.mp hK_rest ⟨_, ⟨r₆.body hSurf_pt, ?_⟩, rfl⟩ hK
        intro hb; rcases mem_iUnion.mp hb with ⟨o, ho⟩
        exact hnot_tor o.1.1 o.1.2 ho
      · rcases mem_iUnion.mp hCap with ⟨p, hp⟩
        by_cases hb : r₆.surface.chart (r₆.surface.sites.planeInclusion z, 0) ∈ (r₆.cap p.1).attachingBoundary.support
        · rw [(r₆.boundaryMatches rfl p).framedCircle_image_eq] at hb
          exact hnot_tor p .first hb
        · exact Set.disjoint_left.mp (r₆.disjointFromSurface rfl p.1 p.2) hSurf_pt ⟨hp, hb⟩
      · exact (hεtor_cth hKcl).2 ⟨(r₆.surface.sites.planeInclusion z, 0), ⟨⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨ρ_ring, hρring_pos, hρring_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
        hKring_s_cpt hKring_s_sub hOring_open hKring_in_Oring
    -- Outlet-cap polar reparametrization (`uniEng_m2_outletCap_reparam_to_polar_v1ne`)!
    let η_c : ℝ := min (1 / 4 : ℝ) (min (ρ_tube / 2) (min (ρ_tube_s / 2) (4 * ρ_K)))
    have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have hηc1 : η_c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηc_tubes : η_c ≤ ρ_tube_s / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hηc_K : η_c ≤ 4 * ρ_K := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hOut_supp_sub : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ r₆.surface.image := fun o =>
      (r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
    have hRep_ex : ∀ o : r₆.Outlet, ∃ (K_o : Set M) (ρ_o ρ_sep_o : ℝ),
        IsCompact K_o ∧
        K_o ⊆ (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        K_o ⊆ V_ext ∧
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
              (∀ p : StandardHandle,
                (C'.disc.framing p ∈ K_o ∧
                  ((p.2 : Euc2) 1 ≠ 0 →
                    C'.disc.framing p ∈
                      (C_out o).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2 ∧ (q.2 : Euc2) 1 ≠ 0})) ∨
                (1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  C'.disc.framing p = Φ ((r₆.outletCircle o).chart
                    (p1bStep3_polarCollarMap η_c ρ_c sgn_c (TW_c (handleToEuc4 p)))))) := fun o => by
      obtain ⟨ρ_v, hρv_pos, hVext_o⟩ := hOut_open_Vext o
      obtain ⟨K_o, ρ_o, hKo_cpt, hKo_sub_v, hρo_pos, hRep⟩ :=
        uniEng_m2_outletCap_reparam_to_polar_v1ne (C_out o) (r₆.outletCircle o) hWo hΦ_inj
          ((hOut_supp_sub o).trans (r₆.body.trans hr₆_W)) (hOut_collar o)
          ((hOut_open_disj_r6 o).mono_right (image_mono ((hOut_supp_sub o).trans r₆.body))) hηc0 hηc1 hρv_pos
      have hKo_sub : K_o ⊆ (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        hKo_sub_v.trans (image_mono fun _ h => h.1)
      have hOo_open : IsOpen (W ∩ Φ ⁻¹' K_oᶜ) :=
        hΦ_cd.continuousOn.isOpen_inter_preimage hWo hKo_cpt.isClosed.isOpen_compl
      have hOo_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' K_oᶜ := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr₆_W (r₆.body ⟨s, hs, rfl⟩),
          Set.disjoint_right.mp ((hOut_open_disj_r6 o).mono_left hKo_sub) ⟨_, r₆.body ⟨s, hs, rfl⟩, rfl⟩⟩
      obtain ⟨ρ_sep_o, hρsep_pos, hsep_sub⟩ :=
        p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
          r₆.surface.sites.isCompact_surface Subset.rfl hOo_open hOo_sub
      refine ⟨K_o, ρ_o, ρ_sep_o, hKo_cpt, hKo_sub, hKo_sub_v.trans hVext_o, hρo_pos, hρsep_pos, ?_, hRep⟩
      rw [Set.disjoint_right]; rintro _ ⟨y, hy, rfl⟩ hmem; exact (hsep_sub hy).2 hmem
    choose K_o ρ_o ρ_sep_o hKo_cpt hKo_sub hKo_Vext hρo_pos hρsep_pos hKo_disj hRep using hRep_ex
    let K_ext : Set M := ⋃ o : r₆.Outlet, K_o o
    have hKext_cpt : IsCompact K_ext := isCompact_iUnion hKo_cpt
    have hKext_Vext : K_ext ⊆ V_ext := iUnion_subset hKo_Vext
    have hKext_Zext : Disjoint K_ext Z_ext_avoid :=
      disjoint_iUnion_left.mpr fun o => (hOut_open_disj_Zext o).mono_left (hKo_sub o)
    -- Uniform `ρ_max` combining all tube/collar bounds!
    let R_all : Finset ℝ :=
      insert ρ_surf (insert ρ_K (insert ρ_torV (insert ρ_vs (insert ρ_ring
        (insert (η / 16) (insert (4 * δ_pt) (insert (ρ_tube / 4) (insert (ρ_tube_s / 2)
          (insert (4 * (1 - η_c / 8)) (insert (1 / (2 * Real.pi))
            ((Finset.univ.image fun o : r₆.Outlet => 8 * ρ_o o) ∪
             (Finset.univ.image fun o : r₆.Outlet => ρ_sep_o o))))))))))))
    have hRne : R_all.Nonempty := Finset.insert_nonempty _ _
    let ρ_max : ℝ := R_all.min' hRne
    have hρmax_pos : 0 < ρ_max := by
      dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
      · exact hρsurf_pos
      · exact hρK_pos
      · exact hρtorV_pos
      · exact hρvs_pos
      · exact hρring_pos
      · positivity
      · positivity
      · positivity
      · positivity
      · linarith
      · positivity
      · linarith [hρo_pos o]
      · exact hρsep_pos o
    refine ⟨ρ_max, K_body, K_ext, hρmax_pos, hKbody_cpt, hKbody_sub_U, hKext_cpt, hKext_Vext, hKext_Zext,
      fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
    have hρ_le_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_K : ρ_base < ρ_K := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_torV : ρ_base < ρ_torV := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_vs : ρ_base < ρ_vs := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_ring : ρ_base < ρ_ring := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_eta16 : ρ_base < η / 16 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_pt : ρ_base < 4 * δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_tube : ρ_base < ρ_tube / 4 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_tubes : ρ_base < ρ_tube_s / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_rad : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_le_o : ∀ o : r₆.Outlet, ρ_base / 8 < ρ_o o := fun o => by
      have h1 : ρ_base < 8 * ρ_o o := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o, rfl⟩)))))))))))))
      linarith
    have hρ_le_sep : ∀ o : r₆.Outlet, ρ_base < ρ_sep_o o := fun o =>
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o, rfl⟩)))))))))))))
    obtain ⟨e, S₆, hG, hS₆_W, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis,
        hS₆_torus, ⟨η_col, hηcol_pos, hηcol_le, hS₆_col⟩, hS₆_base⟩ :=
      hSurf ρ_base hρ0 hρ_le_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    -- Shift `S₆` to `S_sh := S₆.subStage α₀ ρ₀` with `α₀ = 1/400`, `ρ₀ = Real.sin α₀ / 8`!
    let α₀ : ℝ := 1 / 400
    have hα₀0 : 0 < α₀ := by norm_num [α₀]
    have hα₀200 : α₀ ≤ 1 / 200 := by norm_num [α₀]
    have hα₀abs : |α₀| ≤ 1 / 200 := by rw [abs_of_pos hα₀0]; exact hα₀200
    have hα₀16 : |α₀| ≤ 1 / 16 := hα₀abs.trans (by norm_num)
    have hsinα₀_pos : 0 < Real.sin α₀ :=
      Real.sin_pos_of_pos_of_lt_pi hα₀0 (by dsimp [α₀]; linarith [Real.two_le_pi])
    let ρ₀ : ℝ := Real.sin α₀ / 8
    have hρ₀0 : 0 < ρ₀ := by positivity
    have hρ₀sin : ρ₀ ≤ Real.sin α₀ / 8 := le_rfl
    have hρ₀32 : ρ₀ ≤ 1 / 32 := by
      have h1 : Real.sin α₀ ≤ α₀ := Real.sin_le hα₀0.le
      dsimp [ρ₀, α₀] at *; linarith
    let S_sh : SmoothModelSurfaceStage4D (b.subDisc hα₀16 hρ₀0 hρ₀32) :=
      S₆.subStage hα₀abs hρ₀0 hρ₀32
    -- `S_sh.toThickened.thickening` avoids BOTH `Φ '' r₆.support` AND `K_caps`!
    have hSsh_disj_zeroIm : Disjoint S_sh.toThickened.thickening
        (Φ '' (r₆.surface.chart '' {x : r₆.surface.sites.ambientSurface × ℂ |
          x.1 ∈ r₆.surface.sites.surface ∧ ‖x.2‖ < ρ_tube ∧ x.2.im = 0})) :=
      uniEng_oaiStage_subStage_disj_zeroIm r₆.surface hΦ_inj he_eq hU_sub htube_sub
        hη0 hη1 hρ0 hsgn (by linarith) (by linarith) hTW_norm hTW_snd hTW_id hη_sites
        (by
          have h1 : 2 * Real.pi * (ρ_base / 8) < 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
          have h2 : 2 * Real.pi * ((1 / (2 * Real.pi)) / 8) = 1 / 8 := by field_simp [Real.pi_ne_zero]
          linarith)
        e S₆ hG hS₆_torus hS₆_base (by rwa [abs_of_pos hα₀0]) hα₀abs hρ₀0 (by
          rw [abs_of_pos hsinα₀_pos]; dsimp [ρ₀]; linarith)
    have hSsh_sub_S6 : S_sh.toThickened.thickening ⊆ S₆.toThickened.thickening :=
      S₆.subStage_thickening_subset hα₀abs hρ₀0 hρ₀32
    have hSsh_disj_r6K : Disjoint S_sh.toThickened.thickening (Φ '' r₆.support ∪ K_caps) := by
      rw [Set.disjoint_left]; intro y hyS hyRK
      have hy_tube := hS₆_tube (hSsh_sub_S6 hyS)
      rcases hy_tube with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      have hw_vs : w ∈ closedBall (0 : ℂ) (2 * ρ_vs) := closedBall_subset_closedBall (by linarith) hw
      have hx_Vsupp : r₆.surface.chart (s, w) ∈ V_supp_K := hρvs_sub ⟨(s, w), ⟨hs, hw_vs⟩, rfl⟩
      have hw_lt_t : ‖w‖ < ρ_tube := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by linarith)
      have hsw_src : (s, w) ∈ e_r.source := (htube_sub ⟨hU_sub hs, mem_ball_zero_iff.mpr hw_lt_t⟩).1
      have hsw_W : r₆.surface.chart (s, w) ∈ W := (htube_sub ⟨hU_sub hs, mem_ball_zero_iff.mpr hw_lt_t⟩).2
      have hw_im : w.im = 0 := by
        have hinv : (e_r.symm (r₆.surface.chart (s, w))).2 = w := by
          have : r₆.surface.chart (s, w) = e_r (s, w) := by rw [congrFun he_eq]
          rw [this, e_r.left_inv hsw_src]
        rw [← hinv]
        rcases hyRK with ⟨x', hx'_r6, hx'_eq⟩ | hyK
        · have hxEq : x' = r₆.surface.chart (s, w) := hΦ_inj (hr₆_W hx'_r6) hsw_W hx'_eq
          exact hVsupp_r6 _ hx_Vsupp (hxEq ▸ hx'_r6)
        · exact hVsupp_K _ hx_Vsupp hyK
      exact Set.disjoint_left.mp hSsh_disj_zeroIm hyS
        ⟨r₆.surface.chart (s, w), ⟨(s, w), ⟨hs, hw_lt_t, hw_im⟩, rfl⟩, rfl⟩
    -- Build shifted `.second` caps `CB_sh j : SmoothCap4D (S_sh.toThickened.basisB j)`!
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
    let outOf : Fin S₆.toThickened.genus → r₆.Outlet := fun j =>
      ⟨(e (j.cast hG), .second), Or.inr rfl⟩
    have hOutChart_eq : ∀ j : Fin S₆.toThickened.genus,
        (r₆.outletCircle (outOf j)).chart =
          r₆.surface.chart ∘ r₆.surface.sites.outletChart (e (j.cast hG)).1 .second 1 := fun j => by
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq, r₆.freeFactorUntwisted _ (outOf j).2]
    have hαAB := abs_arcsin_eight_mul_le hα₀abs
    have hαB : |-Real.arcsin (8 * α₀)| ≤ 1 / 16 := by rw [abs_neg]; exact hαAB.1
    have h8α_le1 : |8 * α₀| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num), abs_of_pos hα₀0]; dsimp [α₀]; norm_num
    have hsinαB_eq : Real.sin (-Real.arcsin (8 * α₀)) = -(8 * α₀) := by
      rw [Real.sin_neg, Real.sin_arcsin (abs_le.mp h8α_le1).1 (abs_le.mp h8α_le1).2]
    have hCB_sh_ex : ∀ j : Fin S_sh.toThickened.genus,
        ∃ CB_sh : SmoothCap4D (S_sh.toThickened.basisB j),
          Set.range CB_sh.disc.framing ⊆ Φ '' K_tor_cl ∪ K_ext ∧
          Disjoint (Set.range CB_sh.disc.framing) (Φ '' r₆.support ∪ K_caps) ∧
          Disjoint (CB_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            S_sh.toThickened.thickening := by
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
      obtain ⟨CB, _, _, hCBzone⟩ :=
        hRep (outOf j) ρ_tor hρtor_pos (hρ_le_o (outOf j))
          hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (by rwa [abs_neg]) hb_match
      let CB_sh : SmoothCap4D (S_sh.toThickened.basisB j) :=
        uniEng_m2_subStage_basisB_subCap S₆ hα₀abs hρ₀0 hρ₀32 j CB
      have hCBsh_apply : ∀ p : StandardHandle, ∃ v_sh : ClosedD2,
          (v_sh : Euc2) 1 ≠ 0 ∧
          CB_sh.disc.framing p = CB.disc.framing (p.1, v_sh) := fun p => by
        obtain ⟨v_sh, hv1_eq, hfr_eq⟩ :=
          uniEng_m2_subStage_basisB_subCap_framing S₆ hα₀abs hρ₀0 hρ₀32 j CB p
        have hv1_neg : (v_sh : Euc2) 1 < 0 := by
          rw [hv1_eq, hsinαB_eq]
          have hp2 : |(p.2 : Euc2) 1| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) (1 : Fin 2)).trans
              (mem_closedBall_zero_iff.mp p.2.2)
          have hρ₀_le : ρ₀ ≤ α₀ / 8 :=
            div_le_div_of_nonneg_right (Real.sin_le hα₀0.le) (by norm_num)
          have hmul : ρ₀ * (p.2 : Euc2) 1 ≤ α₀ / 8 := by nlinarith [(abs_le.mp hp2).2, hρ₀0]
          dsimp [α₀] at *; linarith
        exact ⟨v_sh, hv1_neg.ne, hfr_eq⟩
      have hCB_collar_props : ∀ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
          let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p))
          (TorusFactor.second.outletCoordinates w_pol).1 ∈ puncturedTorus ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ < ρ_tube ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ≤ 2 * ρ_K ∧
          (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ∧
            ‖(TorusFactor.second.outletCoordinates w_pol).2‖ < ρ_tube_s) := by
        intro p hge w_pol
        set u_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1
        set v_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2
        have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
        have hu_le : ‖u_t‖ ≤ 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
        have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hv0 : |v_t 0| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (0 : Fin 2)).trans hp2_le
          linarith
        have hv1 : |v_t 1| ≤ 3 / 2 := by
          dsimp only [v_t]; rw [hTWn_snd]
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans hp2_le
          linarith
        have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
        have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_le hv0 hv1 .second
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (euc2ProdToEuc4 (u_t, v_t)) := by
          simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hw_eq]
        refine ⟨hδpt .second _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith)),
          by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith,
          by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith, fun hplt => ?_⟩
        have hu_lt : ‖u_t‖ < 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using hplt
        have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt hv1 .second
        exact ⟨hexit, by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith⟩
      refine ⟨CB_sh, ?_, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩
        obtain ⟨v_sh, _, hEq_sh⟩ := hCBsh_apply p
        rw [hEq_sh]
        rcases hCBzone (p.1, v_sh) with ⟨hKo, _⟩ | ⟨hge, hEq⟩
        · exact Or.inr (mem_iUnion.mpr ⟨outOf j, hKo⟩)
        · obtain ⟨ht_mem, _, hleK, _⟩ := hCB_collar_props (p.1, v_sh) hge
          rw [hEq, hOutChart_eq j]
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
          have hleTorV : ‖(TorusFactor.second.outletCoordinates
              (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 (p.1, v_sh))))).2‖ ≤ 2 * ρ_torV := by
            have : ρ_K ≤ ρ_torV := (min_le_right _ _).trans (min_le_left _ _); linarith
          exact Or.inl (mem_image_of_mem Φ (hUtor_sub_Kcl (hρtorV_sub
            ⟨(r₆.surface.sites.torusInclusion (e (j.cast hG)).1
              (TorusFactor.second.outletCoordinates _).1, (TorusFactor.second.outletCoordinates _).2),
             ⟨mem_iUnion₂.mpr ⟨(e (j.cast hG)).1, (e (j.cast hG)).2, _, ht_mem, rfl⟩,
              mem_closedBall_zero_iff.mpr hleTorV⟩, rfl⟩)))
      · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyRK
        obtain ⟨v_sh, hv1_ne, hEq_sh⟩ := hCBsh_apply p
        rw [hEq_sh] at hyRK
        rcases hCBzone (p.1, v_sh) with ⟨_, hv1_in⟩ | ⟨hge, hEq⟩
        · have hmem := hv1_in hv1_ne
          rcases hyRK with hyr6 | hyK
          · exact Set.disjoint_left.mp (hOut_open_disj_r6 (outOf j))
              (by rcases hmem with ⟨q, hq, hEq⟩; exact ⟨q, hq.1, hEq⟩) hyr6
          · exact Set.disjoint_left.mp (hOut_v1ne_disj_Kcaps (outOf j)) hmem hyK
        · obtain ⟨ht_mem, hlt_t, hleK, _⟩ := hCB_collar_props (p.1, v_sh) hge
          set w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 (p.1, v_sh)))
          set oc := TorusFactor.second.outletCoordinates w_pol
          set s_pt := r₆.surface.sites.torusInclusion (e (j.cast hG)).1 oc.1
          have hEq' : CB.disc.framing (p.1, v_sh) = Φ (r₆.surface.chart (s_pt, oc.2)) := by
            rw [hEq, hOutChart_eq j]
            simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
            rfl
          rw [hEq'] at hyRK
          have hs_mem : s_pt ∈ r₆.surface.sites.surface :=
            r₆.surface.sites.torus_mem_surface (e (j.cast hG)).2 _ ht_mem
          have hsw_src : (s_pt, oc.2) ∈ e_r.source :=
            (htube_sub ⟨hU_sub hs_mem, mem_ball_zero_iff.mpr hlt_t⟩).1
          have hsw_W : r₆.surface.chart (s_pt, oc.2) ∈ W :=
            (htube_sub ⟨hU_sub hs_mem, mem_ball_zero_iff.mpr hlt_t⟩).2
          have hsw_Vsupp : r₆.surface.chart (s_pt, oc.2) ∈ V_supp_K :=
            (hKbody_sub_UV (Or.inl ⟨(s_pt, oc.2),
              ⟨Or.inr (mem_iUnion₂.mpr ⟨(e (j.cast hG)).1, (e (j.cast hG)).2, _, ht_mem, rfl⟩),
               mem_closedBall_zero_iff.mpr hleK⟩, rfl⟩)).2
          have hoc_im_zero : oc.2.im = 0 := by
            have hinv : (e_r.symm (r₆.surface.chart (s_pt, oc.2))).2 = oc.2 := by
              have : r₆.surface.chart (s_pt, oc.2) = e_r (s_pt, oc.2) := by rw [congrFun he_eq]
              rw [this, e_r.left_inv hsw_src]
            rw [← hinv]
            rcases hyRK with ⟨x', hx'_r6, hx'_eq⟩ | hyK
            · have hxEq : x' = r₆.surface.chart (s_pt, oc.2) := hΦ_inj (hr₆_W hx'_r6) hsw_W hx'_eq
              exact hVsupp_r6 _ hsw_Vsupp (hxEq ▸ hx'_r6)
            · exact hVsupp_K _ hsw_Vsupp hyK
          have hv1_tw_bd : |(euc4ToEuc2Prod (TW_next (handleToEuc4 (p.1, v_sh)))).2 1| ≤ 1 := by
            rw [hTWn_snd]
            have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v_sh : Euc2) (1 : Fin 2)).trans
              (mem_closedBall_zero_iff.mp v_sh.2)
            simpa [handleToEuc4] using hle
          have hv1_tw_ne : (euc4ToEuc2Prod (TW_next (handleToEuc4 (p.1, v_sh)))).2 1 ≠ 0 := by
            rw [hTWn_snd]; simpa [handleToEuc4] using hv1_ne
          have hwpol_im_ne : w_pol.2.im ≠ 0 :=
            fplus_polarCollarMap_im_ne_zero (η := η_c) hρtor_pos (by rwa [abs_neg]) hv1_tw_bd hv1_tw_ne
          have hoc_im_eq : oc.2.im = w_pol.2.im := by
            simp [oc, TorusFactor.outletCoordinates, toComplex]
          exact hwpol_im_ne (hoc_im_eq.symm.trans hoc_im_zero)
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hSmem
        have hS6mem : CB_sh.disc.framing p ∈ S₆.toThickened.thickening := hSsh_sub_S6 hSmem
        obtain ⟨v_sh, _, hEq_sh⟩ := hCBsh_apply p
        rw [hEq_sh] at hS6mem
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone (p.1, v_sh) with ⟨hKo, _⟩ | ⟨hge, hEq⟩
        · have hsub_sep : Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ⊆
              Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o (outOf j)))) :=
            image_mono (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_le_sep (outOf j)]))))
          exact Set.disjoint_left.mp (hKo_disj (outOf j)) hKo (hsub_sep (hS₆_tube hS6mem))
        · obtain ⟨ht_mem, _, _, hexit_s⟩ := hCB_collar_props (p.1, v_sh) hge
          obtain ⟨hexit, hlt_ts⟩ := hexit_s hplt
          rw [hEq, hOutChart_eq j] at hS6mem
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hS6mem
          have hle_tor := hS₆_torNorm (j.cast hG) _ _ ht_mem hS6mem hlt_ts
          exact not_le_of_gt hexit hle_tor
    choose CB_sh hCBsh_rng hCBsh_disj_r6K hCBsh_disj_Ssh using hCB_sh_ex
    -- Open room `V_amb := (Φ '' U_tor) \ (Φ '' r₆.support ∪ K_caps)` for `asymmetricContractSurfaceStageB`!
    have hΦ_Utor_open : IsOpen (Φ '' U_tor) := by
      let ψ : Euc4 → M := Φ ∘ complexTwoToEuc4CLE_A8.symm
      let W4 : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' W
      have hW4_o : IsOpen W4 := hWo.preimage complexTwoToEuc4CLE_A8.symm.continuous
      have hψ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ W4 :=
        hΦ_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz)
      have hψ_bij : ∀ z ∈ W4, Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z) := fun z hz => by
        have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (Φ (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ)
            (complexTwoToEuc4CLE_A8.symm z) := by
          let ch := chartAt Euc4 (Φ (complexTwoToEuc4CLE_A8.symm z))
          have hmd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (ch ∘ Φ)
              (complexTwoToEuc4CLE_A8.symm z) :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ (hΦ_cd.contMDiffAt (hWo.mem_nhds hz))
          exact contMDiffAt_iff_contDiffAt.mp hmd
        change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ) ∘
          complexTwoToEuc4CLE_A8.symm) z)
        rw [fderiv_comp z (hcd1.differentiableAt (by simp))
          complexTwoToEuc4CLE_A8.symm.differentiableAt,
          ContinuousLinearEquiv.fderiv]
        exact (hΦ_bij _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
      have hEq_im : Φ '' U_tor = ψ '' (complexTwoToEuc4CLE_A8.symm ⁻¹' U_tor) := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨complexTwoToEuc4CLE_A8 x, by simpa [mem_preimage] using hx, by simp [ψ]⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨complexTwoToEuc4CLE_A8.symm z, hz, rfl⟩
      rw [hEq_im]
      exact isOpen_image_of_contMDiffOn_bijective_fderiv hW4_o hψ_cd hψ_bij
        (hUtor_open.preimage complexTwoToEuc4CLE_A8.symm.continuous)
        (preimage_mono ((hUtor_sub_Kcl.trans (hεtor_cth.trans (sdiff_subset.trans inter_subset_left))).trans hUbox_W))
    have hr6_im_cl : IsClosed (Φ '' r₆.support) :=
      (r₆.compact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hr₆_W)).isClosed
    let V_amb : Set M := (Φ '' U_tor) \ (Φ '' r₆.support ∪ K_caps)
    have hVamb_open : IsOpen V_amb := hΦ_Utor_open.sdiff (hr6_im_cl.union hK_cl)
    have hVamb_K : Disjoint V_amb K :=
      hW_K.mono_left (sdiff_subset.trans (image_mono ((hUtor_sub_Kcl.trans (hεtor_cth.trans (sdiff_subset.trans inter_subset_left))).trans hUbox_W)))
    have hVamb_tor : ∀ j : Fin S_sh.toThickened.genus, S_sh.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := fun j y hy => by
      have hy_Ssh : y ∈ S_sh.toThickened.thickening := by
        rw [S_sh.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
      have hy_S6_tor : y ∈ S₆.torusMap j '' modelPuncturedTorus4D := by
        rcases hy with ⟨z, hz, rfl⟩
        exact ⟨torusStripMap α₀ ρ₀ z, torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 ⟨z, hz, rfl⟩, rfl⟩
      rcases hS₆_torSub j hy_S6_tor with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      have hw_torV : w ∈ closedBall (0 : ℂ) (2 * ρ_torV) := closedBall_subset_closedBall (by linarith) hw
      exact ⟨mem_image_of_mem Φ (hρtorV_sub ⟨(s, w), ⟨hs, hw_torV⟩, rfl⟩),
        Set.disjoint_left.mp hSsh_disj_r6K hy_Ssh⟩
    -- Contract shifted Stage-6 surface `S_sh` along `.second` caps `CB_sh`!
    obtain ⟨C_sh, r_col, hrcol_lt, hCsh_col, hCsh_rng, _⟩ :=
      asymmetricContractSurfaceStageB S_sh CB_sh hCBsh_disj_Ssh V_amb hVamb_open hVamb_tor hVamb_K
    have hCsh_disj_r6K : Disjoint (Set.range C_sh.disc.framing) (Φ '' r₆.support ∪ K_caps) := by
      refine (Disjoint.union_left (Disjoint.union_left hSsh_disj_r6K
        (disjoint_iUnion_left.mpr hCBsh_disj_r6K)) disjoint_sdiff_self_left).mono_left hCsh_rng
    have hCsh_sub_BK : Set.range C_sh.disc.framing ⊆ Φ '' K_body ∪ K_ext ∪
        {y | ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))} := by
      intro y hy
      rcases hCsh_rng hy with (hTh | hCB) | hV
      · rcases hS₆_twoZone y (hSsh_sub_S6 hTh) with hInner | hCol
        · rcases hInner with ⟨x, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
          exact Or.inl (Or.inl (mem_image_of_mem Φ (Or.inl ⟨(s, w),
            ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩)))
        · exact Or.inr hCol
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        rcases hCBsh_rng j hj with hKtor | hKE
        · exact Or.inl (Or.inl (image_mono subset_union_right hKtor))
        · exact Or.inl (Or.inr hKE)
      · exact Or.inl (Or.inl (image_mono (hUtor_sub_Kcl.trans subset_union_right) hV.1))
    -- Outer-ring helper: for `1 - η / 8 ≤ ‖q.1‖`, `r₆.surface.attachingBoundary.chart (polarCollarMap ...)` lands in `O_ring`!
    have hRing_pt : ∀ q : StandardHandle, 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ →
        let pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))
        r₆.surface.attachingBoundary.chart pc ∈
          r₆.surface.chart '' (K_ring_s ×ˢ closedBall (0 : ℂ) (2 * ρ_ring)) ∧
        r₆.surface.attachingBoundary.chart pc ∈ O_ring ∧
        ((q.2 : Euc2) ≠ 0 → Φ (r₆.surface.attachingBoundary.chart pc) ∉ Φ '' r₆.support) := by
      intro q hge pc
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
        (u := (euc4ToEuc2Prod (TW (handleToEuc4 q))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 q))).2)
        (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2)
        (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2)
      have hpc_eq : pc = p1bStep3_polarCollarMap η ρ_base sgn
          (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 q))).1, (euc4ToEuc2Prod (TW (handleToEuc4 q))).2)) := by
        simp [pc, euc2ProdToEuc4_euc4ToEuc2Prod]
      have h1le : ‖pc.1‖ ≤ 1 := by
        have := hbd.1; rw [← hpc_eq, hTW_norm] at this
        exact this.trans (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2)
      have h1ge : 1 - η / 4 ≤ ‖pc.1‖ := by
        have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW (handleToEuc4 q))).1‖ := by
          rw [hTW_norm]; simpa [handleToEuc4] using (show 1 - η / 2 < ‖(q.1 : Euc2)‖ by linarith)
        have houter := p1bStep3_polarCollarMap_eq_outer (η := η) (ρ := ρ_base) (sgn := sgn) hgt
        set u_t := (euc4ToEuc2Prod (TW (handleToEuc4 q))).1
        set v_t := (euc4ToEuc2Prod (TW (handleToEuc4 q))).2
        set r_out : ℝ := ‖u_t‖ - ρ_base * p1bStep3_collarChi η ‖u_t‖ * Real.cos (v_t 1 / 8)
        have hchi_le : p1bStep3_collarChi η ‖u_t‖ ≤ 1 := Real.smoothTransition.le_one _
        have hchi_nn : 0 ≤ p1bStep3_collarChi η ‖u_t‖ := Real.smoothTransition.nonneg _
        have hcos_le : Real.cos (v_t 1 / 8) ≤ 1 := Real.cos_le_one _
        have hρchi_le : ρ_base * p1bStep3_collarChi η ‖u_t‖ ≤ ρ_base :=
          mul_le_of_le_one_right hρ0.le hchi_le
        have hρchi_nn : 0 ≤ ρ_base * p1bStep3_collarChi η ‖u_t‖ := mul_nonneg hρ0.le hchi_nn
        have hsub_le : ρ_base * p1bStep3_collarChi η ‖u_t‖ * Real.cos (v_t 1 / 8) ≤ ρ_base := by nlinarith
        have hr_pos : 0 < r_out := by dsimp [r_out]; linarith
        have hu_pos : 0 < ‖u_t‖ := by linarith
        have hnorm_pc1 : ‖pc.1‖ = r_out := by
          have h1eq : pc.1 = (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q))).1 := rfl
          rw [h1eq, houter]
          change ‖(r_out / ‖u_t‖) • euc2ToComplex_A9 u_t‖ = r_out
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hu_pos.le), LinearIsometryEquiv.norm_map,
            div_mul_cancel₀ r_out hu_pos.ne']
        have hu_ge : 1 - η / 8 ≤ ‖u_t‖ := by
          dsimp [u_t]; rw [hTW_norm]; simpa [handleToEuc4] using hge
        dsimp [r_out] at hnorm_pc1; linarith
      have h2le : ‖pc.2‖ ≤ 2 * ρ_base := by rw [hpc_eq]; exact hbd.2.1
      have hmem_ring : r₆.surface.attachingBoundary.chart pc ∈
          r₆.surface.chart '' (K_ring_s ×ˢ closedBall (0 : ℂ) (2 * ρ_ring)) := by
        rw [r₆.surface.attachingBoundary_eq]
        exact ⟨(r₆.surface.sites.planeInclusion pc.1, pc.2),
          ⟨⟨pc.1, ⟨h1ge, h1le⟩, rfl⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
      have hmem_Oring : r₆.surface.attachingBoundary.chart pc ∈ O_ring := hρring_sub hmem_ring
      refine ⟨hmem_ring, hmem_Oring, fun hq2_ne hmem_r6 => ?_⟩
      rcases hmem_r6 with ⟨x, hx_r6, hx_eq⟩
      have hx_eq' : x = r₆.surface.attachingBoundary.chart pc :=
        hΦ_inj (hr₆_W hx_r6) hmem_Oring.1.1.1 hx_eq
      rw [hx_eq', r₆.support_eq_caps_union rfl] at hx_r6
      rcases hx_r6 with ⟨s, hs, hs_eq⟩ | hCap
      · have hpc2_ne : pc.2 ≠ 0 :=
          fplus_polarCollarMap_snd_ne_zero (η := η) hρ0 hsgn
            (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2)
            (by rw [hTW_snd]; simpa [handleToEuc4] using hq2_ne)
        have hsrc1 : (s, (0 : ℂ)) ∈ e_r.source := (htube_sub ⟨hU_sub hs, mem_ball_self hρt_pos⟩).1
        have hsrc2 : (r₆.surface.sites.planeInclusion pc.1, pc.2) ∈ e_r.source :=
          (htube_sub ⟨hU_sub (r₆.surface.sites.plane_mem_surface (hKring_dom_pd ⟨h1ge, h1le⟩)),
            mem_ball_zero_iff.mpr (by linarith)⟩).1
        have heq_e : e_r (s, (0 : ℂ)) = e_r (r₆.surface.sites.planeInclusion pc.1, pc.2) := by
          rw [congrFun he_eq, congrFun he_eq]
          exact hs_eq.trans (by rw [r₆.surface.attachingBoundary_eq]; rfl)
        have hp2_eq : (0 : ℂ) = pc.2 := congrArg Prod.snd (e_r.injOn hsrc1 hsrc2 heq_e)
        exact hpc2_ne hp2_eq.symm
      · rcases mem_iUnion₂.mp hCap with ⟨p, hp, hp_mem⟩
        exact hmem_Oring.1.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, hp_mem⟩)
    -- Glue `C_sh` back onto `S₆.baseMap` with `uniEng_glue_detourCap`!
    let r_lo : ℝ := max r_col (max (3 / 4 : ℝ) (max (1 - η_col) (1 - η / 8)))
    have hrlo_lt : r_lo < 1 :=
      max_lt hrcol_lt (max_lt (by norm_num) (max_lt (by linarith) (by linarith)))
    have hCsh_open_b : Disjoint (C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Set.range b.map) := by
      rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ ⟨q, hEq⟩
      have hy_in := hCsh_rng (mem_range_self p)
      have hbq_base : b.map q = S₆.baseMap (handleToEuc4 q.1) := (S₆.agrees_b q).symm
      have hq_punc : q.1 ∈ puncturedDiscBase S₆.toThickened.genus S₆.genus_pos := fun j => by
        by_contra hlt; push Not at hlt
        have h1 := punctureBall_norm_lt_quarter S₆.genus_pos j hlt.le
        rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
      have hq_ge : 1 - η / 8 ≤ ‖(q.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith
      have hbq_Oring := (hRing_pt q.1 hq_ge).2.1
      rcases hy_in with (hTh | hCB) | hV
      · rw [S_sh.thickening_eq] at hTh
        rcases hTh with ⟨_, ⟨p', hp', rfl⟩, hEq'⟩ | hT
        · let v' : ClosedD2 := ⟨normalStripBlendMap α₀ ρ₀ p'.1.1 p'.2.1,
            mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα₀16 hρ₀0 hρ₀32
              (mem_closedBall_zero_iff.mp p'.2.2))⟩
          have hbase_eq : S_sh.baseMap (handleToEuc4 p') = S₆.baseMap (handleToEuc4 (p'.1, v')) := by
            change S₆.baseMap (baseStripMap4D α₀ ρ₀ (handleToEuc4 p')) = _
            congr 1; simp [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']
          have hp'_eq := S₆.injOn_base ⟨(p'.1, v'), hp', rfl⟩ ⟨q.1, hq_punc, rfl⟩
            (hbase_eq.symm.trans (hEq'.trans (hEq.symm.trans hbq_base)))
          have hp'1 : ‖(p'.1 : Euc2)‖ = 1 := by
            have := congrArg (fun x : StandardHandle => ‖(x.1 : Euc2)‖) (isEmbedding_handleToEuc4.injective hp'_eq)
            exact this.trans (mem_sphere_zero_iff_norm.mp q.2)
          let p'Att : attachingRegion := ⟨p', mem_sphere_zero_iff_norm.mpr hp'1⟩
          exact Set.disjoint_left.mp C_sh.open_disj_bdy ⟨p, hp, rfl⟩
            ⟨p'Att, (S_sh.agrees_b p'Att).symm.trans hEq'⟩
        · rcases mem_iUnion.mp hT with ⟨j, z, hz, hEq'⟩
          have hmem : b.map q ∈ (S₆.baseMap '' (handleToEuc4 '' puncturedDiscBase S₆.toThickened.genus S₆.genus_pos)) ∩
              (S₆.torusMap j '' modelPuncturedTorus4D) :=
            ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_punc, rfl⟩, hbq_base.symm⟩,
             ⟨torusStripMap α₀ ρ₀ z, torusStripMap_maps_modelPuncturedTorus4D hα₀16 hρ₀0 hρ₀32 ⟨z, hz, rfl⟩,
              hEq'.trans hEq.symm⟩⟩
          rw [S₆.base_inter_torus j] at hmem
          rcases hmem with ⟨_, ⟨q', hq'_seam, rfl⟩, hEq_s⟩
          have hq'_eq := isEmbedding_handleToEuc4.injective
            (S₆.injOn_base ⟨q', punctureSeam_subset_puncturedDiscBase S₆.genus_pos j hq'_seam, rfl⟩
              ⟨q.1, hq_punc, rfl⟩ (hEq_s.trans hbq_base))
          have hlt := punctureBall_norm_lt_quarter S₆.genus_pos j (le_of_eq hq'_seam)
          rw [hq'_eq, mem_sphere_zero_iff_norm.mp q.2] at hlt; linarith
      · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
        rcases hCBsh_rng j hj with ⟨x, hx_Kcl, hx_eq⟩ | hKE
        · have hxW : x ∈ W := hUbox_W ((hεtor_cth hx_Kcl).1.1)
          have hEqW := hΦ_inj hxW hbq_Oring.1.1.1 (hx_eq.trans (hEq.symm.trans (hb_eq q)))
          exact hbq_Oring.2 (hEqW ▸ hx_Kcl)
        · have hbq_S6 : b.map q ∈ S₆.toThickened.thickening := by
            rw [S₆.thickening_eq]; exact Or.inl ⟨handleToEuc4 q.1, ⟨q.1, hq_punc, rfl⟩, hbq_base.symm⟩
          rcases mem_iUnion.mp hKE with ⟨o, ho⟩
          have hsub_sep : Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ⊆
              Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o o))) :=
            image_mono (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_le_sep o]))))
          exact Set.disjoint_left.mp (hKo_disj o) ho (hsub_sep (hS₆_tube (hEq ▸ hbq_S6)))
      · rcases hV.1 with ⟨x, hx_Utor, hx_eq⟩
        have hxW : x ∈ W := hUbox_W ((hεtor_cth (hUtor_sub_Kcl hx_Utor)).1.1)
        have hEqW := hΦ_inj hxW hbq_Oring.1.1.1 (hx_eq.trans (hEq.symm.trans (hb_eq q)))
        exact hbq_Oring.2 (hEqW ▸ hUtor_sub_Kcl hx_Utor)
    obtain ⟨C_fin, hCfin_all, hCfin_open, hCfin_subCap⟩ :=
      uniEng_glue_detourCap S₆ hα₀0 hα₀200 hρ₀0 hρ₀sin hα₀abs hα₀16 hρ₀32 C_sh hrcol_lt hCsh_col
        (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hrlo_lt hCsh_open_b
    have hCfin_body_W : SmoothModelGrope4D.bodyCarrier (h := 0) C_fin ⊆ Φ '' W := by
      rintro _ ⟨q, rfl⟩
      rw [hb_eq q]
      exact mem_image_of_mem Φ (hRing_pt q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith)).2.1.1.1.1
    have hCfin_disj_K : Disjoint (SmoothModelGrope4D.carrier (h := 0) C_fin) K_caps := by
      have hb_sub_fr : Set.range b.map ⊆ Set.range C_fin.disc.framing := by
        rintro _ ⟨q, rfl⟩; exact ⟨q.1, C_fin.disc.agrees_boundary q⟩
      have hcar : SmoothModelGrope4D.carrier (h := 0) C_fin = Set.range C_fin.disc.framing := by
        change Set.range b.map ∪ Set.range C_fin.disc.framing = Set.range C_fin.disc.framing
        exact union_eq_right.mpr hb_sub_fr
      rw [hcar, Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
      rcases hCfin_all p with hSh | ⟨q, hq_lo, _, hq_eq⟩
      · exact Set.disjoint_left.mp hCsh_disj_r6K hSh (Or.inr hyK)
      · have hq_col : 1 - η_col ≤ ‖(q.1 : Euc2)‖ :=
          le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hq_lo
        have hq_eta : 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ :=
          le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hq_lo
        rw [hq_eq, hS₆_col q hq_col] at hyK
        exact (hRing_pt q hq_eta).2.1.1.1.2 hyK
    refine ⟨C_fin, hCfin_body_W, hCfin_disj_K, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact Or.inr ⟨q.1, by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith, hb_eq q⟩
    · rintro _ ⟨p, rfl⟩
      rcases hCfin_all p with hSh | ⟨q, hq_lo, _, hq_eq⟩
      · rcases hCsh_sub_BK hSh with (hKB | hKE) | hCol
        · exact Or.inl hKB
        · exact Or.inr (Or.inl hKE)
        · exact Or.inr (Or.inr hCol)
      · have hq_col : 1 - η_col ≤ ‖(q.1 : Euc2)‖ :=
          le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hq_lo
        have hq_eta : 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ :=
          le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hq_lo
        exact Or.inr (Or.inr ⟨q, hq_eta, hq_eq.trans (hS₆_col q hq_col)⟩)
    · rintro _ ⟨p, hp, rfl⟩
      rcases hCfin_open p (mem_ball_zero_iff.mp hp) with hSh | ⟨q, hq_lo, hq_lt, hq_eq⟩
      · rcases hCsh_sub_BK (image_subset_range _ _ hSh) with (hKB | hKE) | ⟨q', hq'_ge, hq'_eq⟩
        · exact Or.inl hKB
        · exact Or.inr (Or.inl hKE)
        · have hq'_lt : ‖(q'.1 : Euc2)‖ < 1 := by
            by_contra hnot; push Not at hnot
            have hq'1 : ‖(q'.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q'.1.2) hnot
            exact Set.disjoint_left.mp hCsh_open_b hSh
              ⟨⟨q', mem_sphere_zero_iff_norm.mpr hq'1⟩, (hb_eq ⟨q', mem_sphere_zero_iff_norm.mpr hq'1⟩).trans hq'_eq.symm⟩
          exact Or.inr (Or.inr ⟨q', hq'_ge, hq'_lt, hq'_eq⟩)
      · have hq_col : 1 - η_col ≤ ‖(q.1 : Euc2)‖ :=
          le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hq_lo
        have hq_eta : 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ :=
          le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hq_lo
        exact Or.inr (Or.inr ⟨q, hq_eta, hq_lt, hq_eq.trans (hS₆_col q hq_col)⟩)
    · intro α ρ_s hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      have hsub_b : Set.range (b.subDisc hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).map ⊆
          Set.range (C_fin.subCap hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).disc.framing := by
        rintro _ ⟨q, rfl⟩; exact ⟨q.1, (C_fin.subCap hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).disc.agrees_boundary q⟩
      show Disjoint (Set.range (b.subDisc hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).map ∪
          Set.range (C_fin.subCap hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).disc.framing)
          (Φ '' (Tower.attach r₆ h₆).support)
      rw [union_eq_right.mpr hsub_b, hT_supp_eq, Set.disjoint_left]
      intro y hy hy_r6
      rcases hCfin_subCap hα0 hα16 hρs0 hρs y hy with hSh | ⟨q, hq_lo, hq2_ne, hq_eq⟩
      · exact Set.disjoint_left.mp hCsh_disj_r6K hSh (Or.inl hy_r6)
      · have hq_col : 1 - η_col ≤ ‖(q.1 : Euc2)‖ :=
          le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hq_lo
        have hq_eta : 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ :=
          le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hq_lo
        rw [hq_eq, hS₆_col q hq_col] at hy_r6
        exact (hRing_pt q hq_eta).2.2 hq2_ne hy_r6
  · -- Empty sites (`r₆.surface.sites.sites = ∅`): use compiled `uniEng_noSites_cap_lift` directly!
    have hempty : r₆.surface.sites.sites = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hr6_supp_eq : r₆.support = r₆.surface.image := by
      ext x; rw [r₆.support_eq_caps_union rfl]; simp [hempty]
    have hK_disj_surf : Disjoint (Φ '' r₆.surface.image) K_caps := by
      have hB_empty : (⋃ o : r₆.Outlet, (r₆.outletCircle o).support) = ∅ := by
        ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        intro o; exact (hempty ▸ o.1.1.2 : o.1.1.1 ∈ (∅ : Set ScaledDisk)).elim
      simpa [hr6_supp_eq, hB_empty] using hK_rest
    let W_noK : Set complexTwoSpace := W ∩ Φ ⁻¹' K_capsᶜ
    have hWnoK_o : IsOpen W_noK := hΦ_cd.continuousOn.isOpen_inter_preimage hWo hK_cl.isOpen_compl
    have hr6_WnoK : r₆.surface.image ⊆ W_noK := fun y hy =>
      ⟨hr₆_W (r₆.body hy), fun hK => Set.disjoint_left.mp hK_disj_surf ⟨y, hy, rfl⟩ hK⟩
    refine ⟨1 / 4, by norm_num, by norm_num, fun {η} hη0 hη_lt => ?_⟩
    have hη1 : η < 1 / 2 := by linarith
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η := fun p hp => by
      rw [hempty] at hp; exact hp.elim
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ := p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    have hKs_U : r₆.surface.chart '' ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
          ({(0 : ℂ)} : Set ℂ)) ⊆ U_box := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hUbox_sub (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
        Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
    obtain ⟨ρ_U, hρU_pos, hρU_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo (r₆.body.trans hr₆_W)
        hKs_cpt hKs_sub hUbox_o hKs_U
    obtain ⟨e_r, U_surf, _, _, ρ_tube, _, _, he_eq, _, hU_sub, hρt_pos, htube_sub, _⟩ :=
      p1bStep3_oai_stage_openTube r₆.surface hWo (r₆.body.trans hr₆_W)
    obtain ⟨ρ_ns, _, hρns_pos, _, _, hLift⟩ :=
      uniEng_noSites_cap_lift r₆.surface hempty hWnoK_o (hΦ_cd.mono inter_subset_left)
        (fun y hy => hΦ_bij y hy.1) (hΦ_inj.mono inter_subset_left) hr6_WnoK
        (hW_K.mono_left (image_mono inter_subset_left)) hη0 hη1
    let K_s : Set r₆.surface.sites.ambientSurface :=
      r₆.surface.sites.planeInclusion '' (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus
    let ρ_K : ℝ := min ρ_U (ρ_tube / 4)
    have hρK_pos : 0 < ρ_K := lt_min hρU_pos (by positivity)
    let K_body : Set complexTwoSpace := r₆.surface.chart '' (K_s ×ˢ closedBall (0 : ℂ) (2 * ρ_K))
    have hKbody_sub_U : K_body ⊆ U_box :=
      (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by
        have : ρ_K ≤ ρ_U := min_le_left _ _; linarith)))).trans hρU_sub
    have hKbody_cpt : IsCompact K_body := by
      have hsrc : K_s ×ˢ closedBall (0 : ℂ) (2 * ρ_K) ⊆ e_r.source := by
        rintro ⟨s, w⟩ ⟨hs, hw⟩
        have hlt : ‖w‖ < ρ_tube := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by
          have : ρ_K ≤ ρ_tube / 4 := min_le_right _ _; linarith)
        exact (htube_sub ⟨hU_sub (hKs_sub hs), mem_ball_zero_iff.mpr hlt⟩).1
      dsimp only [K_body]; rw [← he_eq]
      exact (hKs_cpt.prod (isCompact_closedBall (0 : ℂ) (2 * ρ_K))).image_of_continuousOn
        (e_r.continuousOn.mono hsrc)
    let ρ_max : ℝ := min ρ_ns (min ρ_K ((1 - η / 2) / 4))
    have hρmax_pos : 0 < ρ_max := lt_min hρns_pos (lt_min hρK_pos (by linarith))
    refine ⟨ρ_max, K_body, ∅, hρmax_pos, hKbody_cpt, hKbody_sub_U, isCompact_empty, empty_subset _, empty_disjoint _,
      fun ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq => ?_⟩
    have hρ_ns_lt : ρ_base < ρ_ns := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_K_lt : ρ_base < ρ_K := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
    have hρ_rad : ρ_base < (1 - η / 2) / 2 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
    obtain ⟨C, _, hC_WnoK, _, hC_eq, hC_subCap⟩ :=
      hLift ρ_base hρ0 hρ_ns_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
    have hb_sub_C : Set.range b.map ⊆ Set.range C.disc.framing := by
      rintro _ ⟨q, rfl⟩; exact ⟨q.1, C.disc.agrees_boundary q⟩
    have hC_body_W : SmoothModelGrope4D.bodyCarrier (h := 0) C ⊆ Φ '' W :=
      (hb_sub_C.trans hC_WnoK).trans (image_mono inter_subset_left)
    have hC_disj_K : Disjoint (SmoothModelGrope4D.carrier (h := 0) C) K_caps := by
      have hcar : SmoothModelGrope4D.carrier (h := 0) C = Set.range C.disc.framing := by
        change Set.range b.map ∪ Set.range C.disc.framing = Set.range C.disc.framing
        exact union_eq_right.mpr hb_sub_C
      rw [hcar, Set.disjoint_left]; intro y hy hyK
      rcases hC_WnoK hy with ⟨z, hz, rfl⟩
      exact hz.2 hyK
    have hC_pt_split : ∀ p : StandardHandle,
        C.disc.framing p ∈ Φ '' K_body ∨
        (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          C.disc.framing p = Φ (r₆.surface.attachingBoundary.chart
            (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) := fun p => by
      by_cases hge : 1 - η / 8 ≤ ‖(p.1 : Euc2)‖
      · exact Or.inr ⟨hge, hC_eq p⟩
      · push Not at hge
        left; rw [hC_eq p]
        set pc := p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))
        have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
          (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
          (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        have hpc_eq : pc = p1bStep3_polarCollarMap η ρ_base sgn
            (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
          simp [pc, euc2ProdToEuc4_euc4ToEuc2Prod]
        have h1 : ‖pc.1‖ ≤ 1 - η / 8 := by
          have := hbd.1; rw [← hpc_eq, hTW_norm] at this
          exact this.trans (by simpa [handleToEuc4] using hge.le)
        have h2 : ‖pc.2‖ ≤ 2 * ρ_K := by
          have := hbd.2.1; rw [← hpc_eq] at this; linarith
        have hpd : pc.1 ∈ r₆.surface.sites.puncturedDisk :=
          ⟨mem_closedUnitDisk_iff.mpr (by linarith), by simp [HandleSites.puncturedPlane, HandleSites.remainingPlane, hempty]⟩
        rw [r₆.surface.attachingBoundary_eq]
        exact mem_image_of_mem Φ ⟨(r₆.surface.sites.planeInclusion pc.1, pc.2),
          ⟨Or.inl ⟨pc.1, ⟨hpd, mem_closedBall_zero_iff.mpr h1⟩, rfl⟩, mem_closedBall_zero_iff.mpr h2⟩, rfl⟩
    refine ⟨C, hC_body_W, hC_disj_K, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact Or.inr ⟨q.1, by rw [mem_sphere_zero_iff_norm.mp q.2]; linarith, hb_eq q⟩
    · rintro _ ⟨p, rfl⟩
      rcases hC_pt_split p with hKB | ⟨hge, hEq⟩
      · exact Or.inl hKB
      · exact Or.inr (Or.inr ⟨p, hge, hEq⟩)
    · rintro _ ⟨p, hp, rfl⟩
      rcases hC_pt_split p with hKB | ⟨hge, hEq⟩
      · exact Or.inl hKB
      · exact Or.inr (Or.inr ⟨p, hge, mem_ball_zero_iff.mp hp, hEq⟩)
    · intro α ρ_s hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      have hsub := hC_subCap hα0 hα16 hρs0 hρs
      have hsub_b : Set.range (b.subDisc hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).map ⊆
          Set.range (C.subCap hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).disc.framing := by
        rintro _ ⟨q, rfl⟩; exact ⟨q.1, (C.subCap hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).disc.agrees_boundary q⟩
      show Disjoint (Set.range (b.subDisc hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).map ∪
          Set.range (C.subCap hα16 hρs0 (fplus_rho_le_32 hα16 hρs)).disc.framing)
          (Φ '' (Tower.attach r₆ h₆).support)
      rw [union_eq_right.mpr hsub_b, hT_supp_eq, hr6_supp_eq]
      exact hsub

end Stage6ModeIICoreAvoid

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniEng_m2_stage6_realNormal_nbhd_full
#print axioms Poincare4DModern.Core.uniEng_m2_outletCap_reparam_to_polar_v1ne
#print axioms Poincare4DModern.Core.uniEng_m2_stage6_coreAvoid
