import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6OuterContract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03A_Stage6ShiftLift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Mode-II Core-Avoiding Stage-6 Lift (`OAI_SwarmP1BDirect_Step3_FPlus_04A_ModeIIStage6CoreAvoid4D`)

Provides the unobstructed Mode-II (`k_p' = 0` on `.second` outlets, arbitrary twist `k_p ∈ ℤ` on
`.first` caps `r₆.cap p`) Stage-6 core-avoiding polar lift:
1. **`FPlusModeIIPolarLiftCoreSpec`**: Mode-II generalization of `FPlusPolarLiftCoreSpec` carrying
   `(E_caps, E_open)` and certifying that every nonzero shift `(G.subGrope α ρ).1.carrier` (and for
   `d ≥ 1` also `(G.subGropeRot α ρ).1.carrier`) is **100% disjoint** from ALL of `Φ '' T.support`
   (including Stage-6 surfaces AND arbitrarily twisted Stage-6 `.first` caps `r₆.cap p`!).
2. **`fplus_stage6_realNormal_nbhd_full`**: strengthens `p1bStep3_sub1E_stage6_realNormal_nbhd` by
   recording `r₆.surface.image ⊆ V_supp` and the torus-axis dichotomy on `V_supp ∩ r₆.support`.
3. **`fplus_glue_detourCap_4band`**: glues any contracted shifted cap
   `C_sh : SmoothCap4D (S.subStage α₀ ρ₀).b` onto `S.baseMap` via a 4-band normal-plane detour
   collar satisfying `v 1 ≠ 0 → detourV α₀ ρ₀ t v ≠ 0` for BOTH `v 1 > 0` and `v 1 < 0`.
4. **`fplus_noSites_stage6_coreAvoid`**: direct zero-sites Stage-6 core-avoiding lift (`sites = ∅`).
5. **`fplus_lift_oaiStage6_outer_coreAvoid`**: full Mode-II Stage-6 (`d = 0`) core-avoiding lift
   over arbitrary immersed external `.second` caps `C_out o` avoiding `Φ '' r₆.support`.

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

/-! ## Section 1 — `FPlusModeIIPolarLiftCoreSpec` Definition & Monotonicity -/

section ModeIISpec

/-- **Mode-II Core-Avoiding Polar Lift Specification (`FPlusModeIIPolarLiftCoreSpec`)**:
Generalizes `FPlusPolarLiftCoreSpec` to external caps `(E_caps, E_open)` and certifies that EVERY
nonzero normal shift `(G.subGrope α ρ).1.carrier` (and for `d ≥ 1`, also
`(G.subGropeRot α ρ).1.carrier`) is **100% disjoint** from ALL of `Φ '' T.support` (including
Stage-6 surfaces and arbitrarily twisted Stage-6 `.first` caps `r₆.cap p`!). -/
def FPlusModeIIPolarLiftCoreSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) (E_caps E_open : Set M) : Prop :=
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
            ∃ G : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.capsCarrier G,
                y ∈ Φ '' K_body ∨ y ∈ E_caps ∨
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
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' T.support) ∧
                (1 ≤ d → Disjoint (G.subGropeRot hα hρs0 hρ32).1.carrier (Φ '' T.support)))

lemma fplus_modeII_polarLiftCoreSpec_mono
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {d : ℕ} {T : Tower} {W U_box : Set complexTwoSpace}
    {Φ : complexTwoSpace → M} {Ec₁ Eo₁ Ec₂ Eo₂ : Set M}
    (hEc : Ec₁ ⊆ Ec₂) (hEo : Eo₁ ⊆ Eo₂)
    (hSpec : FPlusModeIIPolarLiftCoreSpec (K := K) d T W U_box Φ Ec₁ Eo₁) :
    FPlusModeIIPolarLiftCoreSpec (K := K) d T W U_box Φ Ec₂ Eo₂ := by
  rcases hSpec with ⟨η_max, hη0, hη1, hBody⟩
  refine ⟨η_max, hη0, hη1, fun {η} h0 h1 => ?_⟩
  rcases hBody h0 h1 with ⟨ρ_max, Kb, Ke, hρ0, hKb_c, hKb_s, hKe_c, hKe_s, hLift⟩
  refine ⟨ρ_max, Kb, Ke, hρ0, hKb_c, hKb_s, hKe_c, hKe_s.trans hEo,
    fun ρ hρp hρl {b TW} c1 c2 c3 c4 c5 c6 {sgn} hs hb => ?_⟩
  rcases hLift ρ hρp hρl c1 c2 c3 c4 c5 c6 hs hb with ⟨G, hG1, hG2, hG3, hG4, hG5⟩
  refine ⟨G, hG1, hG2, fun y hy => ?_, hG4, hG5⟩
  rcases hG3 y hy with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl (hEc h2))
  · exact Or.inr (Or.inr h3)

end ModeIISpec

/-! ## Section 2 — Full Stage-6 Real-Normal Neighborhood (Arbitrary `.first`-Cap Twist `k_p ∈ ℤ`) -/

section Stage6RealNormalFull

private lemma fplus_noSites_image_eq (S : FramedSurface) (hempty : S.sites.sites = ∅) :
    S.image = S.attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rcases S.sites.mem_surface_iff.mp hx with ⟨z, hz, rfl⟩ | ⟨p, hp, _, _, _⟩
    · exact ⟨(z, 0), ⟨hz.1, rfl⟩, rfl⟩
    · rw [hempty] at hp; exact hp.elim
  · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_pd : z ∈ S.sites.puncturedDisk := ⟨hz, by
      rw [HandleSites.puncturedPlane, S.sites.remainingPlane_iff]
      intro p hp; rw [hempty] at hp; exact hp.elim⟩
    exact ⟨S.sites.planeInclusion z, S.sites.plane_mem_surface hz_pd, rfl⟩

/-- **Full Stage-6 Real-Normal Neighborhood**:
For ANY `r₆ : TowerStage .partiallyCapped` (with arbitrary `.first`-cap twist `k_p ∈ ℤ`), gives an
open neighborhood `V_supp ⊇ r₆.surface.image` inside the half-radius global surface tube chart `e_r`
such that every `y ∈ V_supp ∩ r₆.support` satisfies `(e_r.symm y).2.im = 0`, and moreover EITHER
`(e_r.symm y).2 = 0` (when `y ∈ r₆.surface.image`) OR `(e_r.symm y).1` lies on a `.first`
coordinate circle of some handle torus `p ∈ r₆.surface.sites.sites`! -/
theorem fplus_stage6_realNormal_nbhd_full (r₆ : TowerStage .partiallyCapped)
    {W : Set complexTwoSpace} (hWo : IsOpen W) (hr₆_W : r₆.support ⊆ W) :
    ∃ (e_r : OpenPartialHomeomorph (r₆.surface.sites.ambientSurface × ℂ) complexTwoSpace)
      (U_surf : Set r₆.surface.sites.ambientSurface) (ρ_tube : ℝ) (V_supp : Set complexTwoSpace),
      r₆.surface.sites.zeroSection ⊆ e_r.source ∧
      DiffeoOn (⇑e_r) e_r.source ∧
      (⇑e_r = r₆.surface.chart) ∧
      IsOpen U_surf ∧ r₆.surface.sites.surface ⊆ U_surf ∧ 0 < ρ_tube ∧
      U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r₆.surface.chart ⁻¹' W ∧
      IsOpen V_supp ∧ r₆.surface.image ⊆ V_supp ∧
      V_supp ⊆ e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2)) ∧
      (∀ y ∈ V_supp, y ∈ r₆.support →
        (e_r.symm y).2.im = 0 ∧
        ((e_r.symm y).2 = 0 ∨
          ∃ p ∈ r₆.surface.sites.sites, ∃ θ : unitCircle,
            (e_r.symm y).1 = r₆.surface.sites.torusInclusion p (TorusFactor.first.coordinateCircle θ))) := by
  classical
  obtain ⟨e_r, U_surf, _, _, ρ_tube, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₆.surface hWo (r₆.body.trans hr₆_W)
  let W_half : Set complexTwoSpace := e_r '' (U_surf ×ˢ ball (0 : ℂ) (ρ_tube / 2))
  have hWhalf_open : IsOpen W_half :=
    e_r.isOpen_image_of_subset_source (hU_open.prod isOpen_ball)
      ((Set.prod_mono Subset.rfl (ball_subset_ball (by linarith))).trans (htube_sub.trans inter_subset_left))
  have hSurf_Whalf : r₆.surface.image ⊆ W_half := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(s, 0), ⟨hU_sub hs, mem_ball_self (by positivity)⟩, ?_⟩
    rw [congrFun he_eq]; rfl
  have hCap_split (p : r₆.surface.sites.sites) :
      ∃ K_in : Set complexTwoSpace, IsCompact K_in ∧ Disjoint K_in r₆.surface.image ∧
        ∀ y ∈ (r₆.cap p.1).image, y ∉ K_in →
          y ∈ W_half ∧ (e_r.symm y).2.im = 0 ∧
          ∃ θ : unitCircle, (e_r.symm y).1 = r₆.surface.sites.torusInclusion p.1 (TorusFactor.first.coordinateCircle θ) := by
    have hgerm : SameBoundaryGerm (r₆.cap p.1).attachingBoundary.chart
        (r₆.surface.outgoingBoundary (p, .first)).chart := r₆.boundaryMatches rfl p
    obtain ⟨V_g, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
    obtain ⟨V_g', hVg'_open, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
    obtain ⟨δ_g, hδg_pos, hδg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg'_open hVg'_sub
    let δ : ℝ := min (δ_g / 2) (min (ρ_tube / 4) (1 / 2))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    let K_in : Set complexTwoSpace :=
      (r₆.cap p.1).attachingBoundary.chart '' (closedBall (0 : ℂ) (1 - δ) ×ˢ ({(0 : ℂ)} : Set ℂ))
    have hKin_sub_int : K_in ⊆ (r₆.cap p.1).interiorImage := by
      rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
      have hz_pd : z ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hz_lt1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
        intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z, (r₆.cap p.1).sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
      have hu_pd : u.1 ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hu1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
        intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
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
          have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
          exact ⟨⟨mem_closedUnitDisk_iff.mpr hz_le, by
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
            intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
        · rintro ⟨z, w⟩ ⟨hz, hw⟩
          have hw0 : w = 0 := hw; subst hw0
          have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
          exact ⟨(r₆.cap p.1).sites.plane_mem_surface ⟨mem_closedUnitDisk_iff.mpr hz_le, by
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]
            intro q hq; rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
      exact ((isCompact_closedBall (0 : ℂ) (1 - δ)).prod isCompact_singleton).image_of_continuousOn hcont
    have hKin_disj : Disjoint K_in r₆.surface.image :=
      (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left hKin_sub_int
    refine ⟨K_in, hKin_cpt, hKin_disj, fun y hy hy_nK => ?_⟩
    rw [fplus_noSites_image_eq (r₆.cap p.1) (r₆.capsHaveNoSites rfl p.1 p.2)] at hy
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
        have hsc := scale_radialDirection z
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, hsc]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
        have hδ_g2 : δ ≤ δ_g / 2 := min_le_left _ _
        linarith⟩))
    have hEq_ch := hVg_eq (z, 0) hz_Vg
    rw [FramedSurface.outgoingBoundary_eq, Function.comp_apply, HandleSites.outletChart_base] at hEq_ch
    have hgen_mem : r₆.surface.sites.generatingCircle p.1 .first (radialDirection z) ∈ r₆.surface.sites.surface :=
      (r₆.surface.sites.axisCircles_subset_interior
        (r₆.surface.sites.generatingCircle_axisCircles p.2 .first _)).1
    have ht_lt : ‖((TorusFactor.first.signedDistance (1 - ‖z‖) : ℝ) : ℂ)‖ < ρ_tube / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, TorusFactor.signedDistance, id_eq, abs_of_nonneg (by linarith)]
      have hδ_r : δ ≤ ρ_tube / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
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
    refine ⟨⟨_, hpt_mem, hEq_er.symm⟩, ?_, radialDirection z, ?_⟩
    · rw [hEq_er, e_r.left_inv hpt_src]; simp
    · rw [hEq_er, e_r.left_inv hpt_src]; rfl
  let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
  choose K_in hKin_cpt hKin_disj hKin_prop using hCap_split
  let K_bad : Set complexTwoSpace := ⋃ p : r₆.surface.sites.sites, K_in p
  have hKbad_cl : IsClosed K_bad := (isCompact_iUnion hKin_cpt).isClosed
  let V_supp : Set complexTwoSpace := W_half \ K_bad
  have hVsupp_open : IsOpen V_supp := hWhalf_open.sdiff hKbad_cl
  have hSurf_Vsupp : r₆.surface.image ⊆ V_supp := fun y hy =>
    ⟨hSurf_Whalf hy, by
      intro hmem; rcases mem_iUnion.mp hmem with ⟨p, hp⟩
      exact Set.disjoint_left.mp (hKin_disj p) hp hy⟩
  refine ⟨e_r, U_surf, ρ_tube, V_supp, hzero_src, he_dif, he_eq,
    hU_open, hU_sub, hρ_pos, htube_sub, hVsupp_open, hSurf_Vsupp, sdiff_subset, ?_⟩
  intro y hy hy_sup
  rw [r₆.support_eq_caps_union rfl] at hy_sup
  rcases hy_sup with hyS | hyC
  · rcases hyS with ⟨s, hs, rfl⟩
    have hmem_src : (s, (0 : ℂ)) ∈ e_r.source :=
      (htube_sub ⟨hU_sub hs, mem_ball_self hρ_pos⟩).1
    have heq_e : r₆.surface.parametrization s = e_r (s, 0) := by
      rw [congrFun he_eq]; rfl
    rw [heq_e, e_r.left_inv hmem_src]
    exact ⟨by simp, Or.inl rfl⟩
  · rcases mem_iUnion₂.mp hyC with ⟨p, hp, hyp⟩
    have hnot : y ∉ K_in ⟨p, hp⟩ := fun h => hy.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, h⟩)
    obtain ⟨_, him, θ, htor⟩ := hKin_prop ⟨p, hp⟩ y hyp hnot
    exact ⟨him, Or.inr ⟨p, hp, θ, htor⟩⟩

end Stage6RealNormalFull

/-! ## Section 3 — 4-Band Normal-Plane Detour Collar & Shifted-Cap Gluer -/

section DetourCapGlue

private def fp_s01 (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

private lemma fp_s01_contDiff (a b : ℝ) : ContDiff ℝ ∞ (fp_s01 a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

private lemma fp_s01_mem_Icc (a b t : ℝ) : 0 ≤ fp_s01 a b t ∧ fp_s01 a b t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma fp_s01_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : fp_s01 a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma fp_s01_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : fp_s01 a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

private def fp_sSh (t : ℝ) : ℝ := 1 - (3 / 4 : ℝ) * (1 - fp_s01 (3 / 4) (7 / 8) t)
private def fp_aIn (ρ₀ t : ℝ) : ℝ := 1 - (1 - ρ₀) * (1 - fp_s01 (3 / 8) (1 / 2) t)
private def fp_c0 (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - fp_s01 (1 / 2) (5 / 8) t) * fp_s01 (1 / 8) (1 / 4) t
private def fp_c1 (α₀ t : ℝ) : ℝ := Real.sin α₀ * (1 - fp_s01 (1 / 4) (3 / 8) t)

private def fp_detourV (α₀ ρ₀ t : ℝ) (v : Euc2) : Euc2 :=
  (fp_aIn ρ₀ t * fp_sSh t) • v + WithLp.toLp 2 ![fp_c0 t, fp_c1 α₀ t]

private def fp_detourH (r₀ r₁ α₀ ρ₀ : ℝ) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  let t := (‖u‖ - r₀) / (r₁ - r₀)
  euc2ProdToEuc4 (u, fp_detourV α₀ ρ₀ t v)

private lemma fp_detourV_contDiff (α₀ ρ₀ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fp_detourV α₀ ρ₀ p.1 p.2) := by
  have hsSh : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fp_sSh p.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      ((fp_s01_contDiff _ _).comp contDiff_fst)))
  have haIn : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fp_aIn ρ₀ p.1) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.sub
      ((fp_s01_contDiff _ _).comp contDiff_fst)))
  have hc0 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fp_c0 p.1) :=
    (contDiff_const.mul (contDiff_const.sub ((fp_s01_contDiff _ _).comp contDiff_fst))).mul
      ((fp_s01_contDiff _ _).comp contDiff_fst)
  have hc1 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fp_c1 α₀ p.1) :=
    contDiff_const.mul (contDiff_const.sub ((fp_s01_contDiff _ _).comp contDiff_fst))
  have hvec : ContDiff ℝ ∞ (fun p : ℝ × Euc2 =>
      (WithLp.toLp 2 ![fp_c0 p.1, fp_c1 α₀ p.1] : Euc2)) := by
    have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fun i : Fin 2 => ![fp_c0 p.1, fp_c1 α₀ p.1] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact hc0
      · exact hc1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  exact ((haIn.mul hsSh).smul contDiff_snd).add hvec

private lemma fp_aTot_bounds {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1) (t : ℝ) :
    ρ₀ / 4 ≤ fp_aIn ρ₀ t * fp_sSh t ∧ fp_aIn ρ₀ t * fp_sSh t ≤ 1 := by
  have hs := fp_s01_mem_Icc (3 / 4) (7 / 8) t
  have ha := fp_s01_mem_Icc (3 / 8) (1 / 2) t
  have hs_lo : 1 / 4 ≤ fp_sSh t := by unfold fp_sSh; nlinarith
  have hs_hi : fp_sSh t ≤ 1 := by unfold fp_sSh; nlinarith
  have ha_lo : ρ₀ ≤ fp_aIn ρ₀ t := by unfold fp_aIn; nlinarith
  have ha_hi : fp_aIn ρ₀ t ≤ 1 := by unfold fp_aIn; nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma fp_detourV_eq_id {α₀ ρ₀ t : ℝ} (ht : 7 / 8 ≤ t) (v : Euc2) :
    fp_detourV α₀ ρ₀ t v = v := by
  have h1 : fp_sSh t = 1 := by unfold fp_sSh; rw [fp_s01_one (by norm_num) ht]; ring
  have h2 : fp_aIn ρ₀ t = 1 := by unfold fp_aIn; rw [fp_s01_one (by norm_num) (by linarith)]; ring
  have h3 : fp_c0 t = 0 := by unfold fp_c0; rw [fp_s01_one (by norm_num) (by linarith)]; ring
  have h4 : fp_c1 α₀ t = 0 := by unfold fp_c1; rw [fp_s01_one (by norm_num) (by linarith)]; ring
  unfold fp_detourV; rw [h1, h2, h3, h4]
  ext i; fin_cases i <;> simp

private lemma fp_detourV_eq_sub {α₀ ρ₀ t : ℝ} (ht : t ≤ 1 / 8) (v : Euc2) :
    fp_detourV α₀ ρ₀ t v =
      WithLp.toLp 2 ![ρ₀ * ((1 / 4 : ℝ) • v) 0, Real.sin α₀ + ρ₀ * ((1 / 4 : ℝ) • v) 1] := by
  have h1 : fp_sSh t = 1 / 4 := by unfold fp_sSh; rw [fp_s01_zero (by norm_num) (by linarith)]; ring
  have h2 : fp_aIn ρ₀ t = ρ₀ := by unfold fp_aIn; rw [fp_s01_zero (by norm_num) (by linarith)]; ring
  have h3 : fp_c0 t = 0 := by unfold fp_c0; rw [fp_s01_zero (by norm_num) ht]; ring
  have h4 : fp_c1 α₀ t = Real.sin α₀ := by unfold fp_c1; rw [fp_s01_zero (by norm_num) (by linarith)]; ring
  unfold fp_detourV; rw [h1, h2, h3, h4]
  ext i; fin_cases i <;> simp [PiLp.smul_apply] <;> ring

private lemma fp_detourV_norm_le_one {α₀ ρ₀ : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1)
    (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1) :
    ‖fp_detourV α₀ ρ₀ t v‖ ≤ 1 := by
  unfold fp_detourV
  have hat := fp_aTot_bounds hρ0 hρ1 t
  by_cases ht : 5 / 8 ≤ t
  · have hc0 : fp_c0 t = 0 := by unfold fp_c0; rw [fp_s01_one (by norm_num) ht]; ring
    have hc1 : fp_c1 α₀ t = 0 := by unfold fp_c1; rw [fp_s01_one (by norm_num) (by linarith)]; ring
    have hzero : (WithLp.toLp 2 ![fp_c0 t, fp_c1 α₀ t] : Euc2) = 0 := by
      rw [hc0, hc1]; ext i; fin_cases i <;> simp
    rw [hzero, add_zero, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg v]
  · push Not at ht
    have hs : fp_sSh t = 1 / 4 := by unfold fp_sSh; rw [fp_s01_zero (by norm_num) (by linarith)]; ring
    have ha_hi : fp_aIn ρ₀ t ≤ 1 := by unfold fp_aIn; nlinarith [fp_s01_mem_Icc (3 / 8) (1 / 2) t]
    have ha_lo : 0 ≤ fp_aIn ρ₀ t := by unfold fp_aIn; nlinarith [fp_s01_mem_Icc (3 / 8) (1 / 2) t]
    have h_at : fp_aIn ρ₀ t * fp_sSh t ≤ 1 / 4 := by rw [hs]; nlinarith
    have hc0_bd : 0 ≤ fp_c0 t ∧ fp_c0 t ≤ 1 / 2 := by
      unfold fp_c0
      have h1 := fp_s01_mem_Icc (1 / 2) (5 / 8) t
      have h2 := fp_s01_mem_Icc (1 / 8) (1 / 4) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hsin_pos : 0 < Real.sin α₀ :=
      Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
    have hsin_le : Real.sin α₀ ≤ 1 / 200 := (Real.sin_le hα0.le).trans hα200
    have hc1_bd : 0 ≤ fp_c1 α₀ t ∧ fp_c1 α₀ t ≤ 1 / 200 := by
      unfold fp_c1
      have h1 := fp_s01_mem_Icc (1 / 4) (3 / 8) t
      exact ⟨by nlinarith, by nlinarith⟩
    have hvec_le : ‖(WithLp.toLp 2 ![fp_c0 t, fp_c1 α₀ t] : Euc2)‖ ≤ 3 / 4 := by
      have hsq : ‖(WithLp.toLp 2 ![fp_c0 t, fp_c1 α₀ t] : Euc2)‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [hc0_bd.1, hc0_bd.2, hc1_bd.1, hc1_bd.2]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![fp_c0 t, fp_c1 α₀ t] : Euc2)]
    calc ‖(fp_aIn ρ₀ t * fp_sSh t) • v + WithLp.toLp 2 ![fp_c0 t, fp_c1 α₀ t]‖
        ≤ ‖(fp_aIn ρ₀ t * fp_sSh t) • v‖ + ‖(WithLp.toLp 2 ![fp_c0 t, fp_c1 α₀ t] : Euc2)‖ := norm_add_le _ _
      _ = (fp_aIn ρ₀ t * fp_sSh t) * ‖v‖ + ‖(WithLp.toLp 2 ![fp_c0 t, fp_c1 α₀ t] : Euc2)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      _ ≤ 1 / 4 * 1 + 3 / 4 := by nlinarith [norm_nonneg v]
      _ = 1 := by norm_num

private lemma fp_detourV_ne_zero {α₀ ρ₀ : ℝ}
    (hα0 : 0 < α₀) (hα200 : α₀ ≤ 1 / 200) (hρ0 : 0 < ρ₀) (hρ_sin : ρ₀ ≤ Real.sin α₀ / 8)
    (t : ℝ) {v : Euc2} (hv : ‖v‖ ≤ 1) (hv1_ne : v 1 ≠ 0) :
    fp_detourV α₀ ρ₀ t v ≠ 0 := by
  have hsin_pos : 0 < Real.sin α₀ :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  have hρ1 : ρ₀ ≤ 1 := by
    have := (Real.sin_le hα0.le).trans hα200; linarith
  have hat := fp_aTot_bounds hρ0 hρ1 t
  have hv0_le : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hv1_le : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  by_cases ht1 : t ≤ 1 / 4
  · intro h0
    have h1 := congrFun (congrArg (fun w : Euc2 => (w : Fin 2 → ℝ)) h0) 1
    simp only [fp_detourV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hs : fp_sSh t = 1 / 4 := by unfold fp_sSh; rw [fp_s01_zero (by norm_num) (by linarith)]; ring
    have ha : fp_aIn ρ₀ t = ρ₀ := by unfold fp_aIn; rw [fp_s01_zero (by norm_num) (by linarith)]; ring
    have hc1 : fp_c1 α₀ t = Real.sin α₀ := by unfold fp_c1; rw [fp_s01_zero (by norm_num) ht1]; ring
    rw [hs, ha, hc1] at h1
    rcases abs_le.mp hv1_le with ⟨hlo, _⟩
    nlinarith
  · push Not at ht1
    by_cases ht2 : t ≤ 1 / 2
    · intro h0
      have h0c := congrFun (congrArg (fun w : Euc2 => (w : Fin 2 → ℝ)) h0) 0
      simp only [fp_detourV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_zero] at h0c
      have hs : fp_sSh t = 1 / 4 := by unfold fp_sSh; rw [fp_s01_zero (by norm_num) (by linarith)]; ring
      have ha_hi : fp_aIn ρ₀ t ≤ 1 := by unfold fp_aIn; nlinarith [fp_s01_mem_Icc (3 / 8) (1 / 2) t]
      have ha_lo : 0 ≤ fp_aIn ρ₀ t := by unfold fp_aIn; nlinarith [fp_s01_mem_Icc (3 / 8) (1 / 2) t]
      have hc0 : fp_c0 t = 1 / 2 := by
        unfold fp_c0
        rw [fp_s01_zero (by norm_num) ht2, fp_s01_one (by norm_num) ht1.le]; ring
      rw [hs, hc0] at h0c
      rcases abs_le.mp hv0_le with ⟨hlo, _⟩
      nlinarith
    · push Not at ht2
      intro h0
      have h1 := congrFun (congrArg (fun w : Euc2 => (w : Fin 2 → ℝ)) h0) 1
      simp only [fp_detourV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      have hc1 : fp_c1 α₀ t = 0 := by unfold fp_c1; rw [fp_s01_one (by norm_num) (by linarith)]; ring
      rw [hc1, add_zero] at h1
      exact mul_ne_zero (by linarith) hv1_ne h1

private lemma fp_radialAff_contDiffAt_and_bij {a : ℝ → ℝ} {c : ℝ → Euc2} {z : Euc4}
    (hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖)
    (ha_cd : ContDiffAt ℝ ∞ a ‖(euc4ToEuc2Prod z).1‖)
    (hc_cd : ContDiffAt ℝ ∞ c ‖(euc4ToEuc2Prod z).1‖)
    (ha_ne : a ‖(euc4ToEuc2Prod z).1‖ ≠ 0) :
    let F : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a ‖(euc4ToEuc2Prod w).1‖ • (euc4ToEuc2Prod w).2 + c ‖(euc4ToEuc2Prod w).1‖)
    ContDiffAt ℝ ∞ F z ∧ Function.Bijective (fderiv ℝ F z) := by
  intro F
  have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_pos_iff.mp hu_pos
  have hnorm_cd : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
    (contDiffAt_norm ℝ hu_ne).comp z (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt
  have hv_cd : ContDiffAt ℝ ∞ (fun w : Euc4 =>
      a ‖(euc4ToEuc2Prod w).1‖ • (euc4ToEuc2Prod w).2 + c ‖(euc4ToEuc2Prod w).1‖) z :=
    ((ha_cd.comp z hnorm_cd).smul (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffAt).add
      (hc_cd.comp z hnorm_cd)
  have hF_cd : ContDiffAt ℝ ∞ F z :=
    contDiff_euc2ProdToEuc4.contDiffAt.comp z
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt.prodMk hv_cd)
  refine ⟨hF_cd, ?_⟩
  have hdiff_F : DifferentiableAt ℝ F z := hF_cd.differentiableAt (by simp)
  let p1CLM : Euc4 →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap
  let p2CLM : Euc4 →L[ℝ] Euc2 :=
    (ContinuousLinearMap.snd ℝ Euc2 Euc2).comp euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap
  have hinj : Function.Injective (fderiv ℝ F z) := by
    rw [injective_iff_map_eq_zero]
    intro dz hdz
    have hcomp1 : (p1CLM ∘ F) = (p1CLM : Euc4 → Euc2) := by
      funext w; change (euc4ToEuc2Prod (F w)).1 = (euc4ToEuc2Prod w).1
      simp only [F, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hdu : (euc4ToEuc2Prod dz).1 = 0 := by
      have hfc := fderiv_comp z p1CLM.differentiableAt hdiff_F
      rw [hcomp1, p1CLM.fderiv] at hfc
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc2 => L dz) hfc
      simp only [ContinuousLinearMap.comp_apply, hdz, map_zero] at h1
      exact h1
    let g_v : Euc2 → Euc2 := fun v' => a ‖(euc4ToEuc2Prod z).1‖ • v' + c ‖(euc4ToEuc2Prod z).1‖
    let emb : Euc2 → Euc4 := fun v' => euc2ProdToEuc4CLE_A8 ((euc4ToEuc2Prod z).1, v')
    have hemb_dz : emb ((euc4ToEuc2Prod z).2) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hcomp2 : (p2CLM ∘ F ∘ emb) = g_v := by
      funext v'; change (euc4ToEuc2Prod (F (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v')))).2 = _
      simp only [F, euc4ToEuc2Prod_euc2ProdToEuc4, g_v]
    have hemb_has : HasFDerivAt emb
        (euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2))
        (euc4ToEuc2Prod z).2 :=
      euc2ProdToEuc4CLE_A8.hasFDerivAt.comp _ ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have hdz_eq : fderiv ℝ emb (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod dz).2 = dz := by
      rw [hemb_has.fderiv]
      change euc2ProdToEuc4 (0, (euc4ToEuc2Prod dz).2) = dz
      rw [← hdu]; exact euc2ProdToEuc4_euc4ToEuc2Prod dz
    have hgv_deriv : HasFDerivAt g_v (a ‖(euc4ToEuc2Prod z).1‖ • ContinuousLinearMap.id ℝ Euc2)
        (euc4ToEuc2Prod z).2 := by
      simpa [g_v] using ((hasFDerivAt_id (euc4ToEuc2Prod z).2).const_smul (a ‖(euc4ToEuc2Prod z).1‖)).add_const
        (c ‖(euc4ToEuc2Prod z).1‖)
    have h2 : fderiv ℝ g_v (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod dz).2 = 0 := by
      rw [← hcomp2]
      have hcomp_diff : DifferentiableAt ℝ (F ∘ emb) (euc4ToEuc2Prod z).2 :=
        (hemb_dz ▸ hdiff_F).comp _ hemb_has.differentiableAt
      have hfc1 := fderiv_comp (euc4ToEuc2Prod z).2 p2CLM.differentiableAt hcomp_diff
      have hfc2 := fderiv_comp (euc4ToEuc2Prod z).2 (hemb_dz ▸ hdiff_F) hemb_has.differentiableAt
      have h1 := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L (euc4ToEuc2Prod dz).2) hfc1
      simp only [ContinuousLinearMap.comp_apply, p2CLM.fderiv] at h1
      rw [h1, hfc2, hemb_dz]
      simp only [ContinuousLinearMap.comp_apply, hdz_eq, hdz, map_zero]
    rw [hgv_deriv.fderiv] at h2
    simp only [smul_apply, ContinuousLinearMap.id_apply] at h2
    have hdv : (euc4ToEuc2Prod dz).2 = 0 := (smul_eq_zero.mp h2).resolve_left ha_ne
    calc dz = euc2ProdToEuc4CLE_A8 (euc4ToEuc2Prod dz) := (euc2ProdToEuc4_euc4ToEuc2Prod dz).symm
      _ = euc2ProdToEuc4CLE_A8 (0, 0) := congrArg euc2ProdToEuc4CLE_A8 (Prod.ext hdu hdv)
      _ = 0 := map_zero _
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma fp_detourH_contDiffAt_and_bij {r₀ r₁ α₀ ρ₀ : ℝ}
    (_hr01 : r₀ < r₁) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 1)
    {z : Euc4} (hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖) :
    ContDiffAt ℝ ∞ (fp_detourH r₀ r₁ α₀ ρ₀) z ∧
    Function.Bijective (fderiv ℝ (fp_detourH r₀ r₁ α₀ ρ₀) z) := by
  let tFun : ℝ → ℝ := fun r => (r - r₀) / (r₁ - r₀)
  have ht_cd : ContDiff ℝ ∞ tFun := (contDiff_id.sub contDiff_const).div_const _
  let aFun : ℝ → ℝ := fun r => fp_aIn ρ₀ (tFun r) * fp_sSh (tFun r)
  let cFun : ℝ → Euc2 := fun r => WithLp.toLp 2 ![fp_c0 (tFun r), fp_c1 α₀ (tFun r)]
  have ha_cd : ContDiff ℝ ∞ aFun := by
    have ha1 : ContDiff ℝ ∞ (fun t : ℝ => fp_aIn ρ₀ t) :=
      contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (fp_s01_contDiff _ _)))
    have hs1 : ContDiff ℝ ∞ (fun t : ℝ => fp_sSh t) :=
      contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (fp_s01_contDiff _ _)))
    exact (ha1.comp ht_cd).mul (hs1.comp ht_cd)
  have hc_cd : ContDiff ℝ ∞ cFun := by
    have hc0 : ContDiff ℝ ∞ (fun t : ℝ => fp_c0 t) :=
      (contDiff_const.mul (contDiff_const.sub (fp_s01_contDiff _ _))).mul (fp_s01_contDiff _ _)
    have hc1 : ContDiff ℝ ∞ (fun t : ℝ => fp_c1 α₀ t) :=
      contDiff_const.mul (contDiff_const.sub (fp_s01_contDiff _ _))
    have hpi : ContDiff ℝ ∞ (fun r : ℝ => fun i : Fin 2 => ![fp_c0 (tFun r), fp_c1 α₀ (tFun r)] i) := by
      refine contDiff_pi.mpr fun i => ?_; fin_cases i
      · exact hc0.comp ht_cd
      · exact hc1.comp ht_cd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hEq : fp_detourH r₀ r₁ α₀ ρ₀ = fun w =>
      euc2ProdToEuc4 ((euc4ToEuc2Prod w).1,
        aFun ‖(euc4ToEuc2Prod w).1‖ • (euc4ToEuc2Prod w).2 + cFun ‖(euc4ToEuc2Prod w).1‖) := rfl
  rw [hEq]
  have hpos := (fp_aTot_bounds hρ0 hρ1 (tFun ‖(euc4ToEuc2Prod z).1‖)).1
  exact fp_radialAff_contDiffAt_and_bij hu_pos ha_cd.contDiffAt hc_cd.contDiffAt (by linarith)

private lemma fp_detourH_continuous (r₀ r₁ α₀ ρ₀ : ℝ) :
    Continuous (fp_detourH r₀ r₁ α₀ ρ₀) := by
  have h1 : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
    continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous
  have h2 : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
    continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous
  have ht : Continuous (fun z : Euc4 => (‖(euc4ToEuc2Prod z).1‖ - r₀) / (r₁ - r₀)) :=
    (h1.norm.sub continuous_const).div_const _
  have hs : Continuous (fun z : Euc4 => fp_aIn ρ₀ ((‖(euc4ToEuc2Prod z).1‖ - r₀) / (r₁ - r₀)) *
      fp_sSh ((‖(euc4ToEuc2Prod z).1‖ - r₀) / (r₁ - r₀))) := by
    have ha : Continuous (fun t : ℝ => fp_aIn ρ₀ t) :=
      continuous_const.sub (continuous_const.mul (continuous_const.sub (fp_s01_contDiff _ _).continuous))
    have hb : Continuous (fun t : ℝ => fp_sSh t) :=
      continuous_const.sub (continuous_const.mul (continuous_const.sub (fp_s01_contDiff _ _).continuous))
    exact (ha.comp ht).mul (hb.comp ht)
  have hc : Continuous (fun z : Euc4 => WithLp.toLp 2 ![fp_c0 ((‖(euc4ToEuc2Prod z).1‖ - r₀) / (r₁ - r₀)),
      fp_c1 α₀ ((‖(euc4ToEuc2Prod z).1‖ - r₀) / (r₁ - r₀))]) := by
    have hc0 : Continuous (fun t : ℝ => fp_c0 t) :=
      (continuous_const.mul (continuous_const.sub (fp_s01_contDiff _ _).continuous)).mul
        (fp_s01_contDiff _ _).continuous
    have hc1 : Continuous (fun t : ℝ => fp_c1 α₀ t) :=
      continuous_const.mul (continuous_const.sub (fp_s01_contDiff _ _).continuous)
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hc0.comp ht
    · exact hc1.comp ht
  unfold fp_detourH fp_detourV
  exact contDiff_euc2ProdToEuc4.continuous.comp (h1.prodMk ((hs.smul h2).add hc))

set_option maxHeartbeats 1200000 in
/-- **4-Band Detour Shifted-Cap Gluer (`fplus_glue_detourCap_4band`)**:
Glues any shifted cap `C_sh : SmoothCap4D (b.subDisc α₀ ρ₀)` agreeing with
`(S.subStage α₀ ρ₀).baseMap` on `{r₀ ≤ ‖p.1‖ ≤ 1}` (`3/4 ≤ r₀ < 1`) onto `S.baseMap` via the
4-band normal-plane detour collar `fp_detourH`, producing a genuine `SmoothCap4D b` whose collar
branch satisfies `v 1 ≠ 0 → v' ≠ 0` (both signs!). -/
theorem fplus_glue_detourCap_4band
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    {α₀ ρ₀ : ℝ} (hα₀ : 0 < α₀) (hα₀_le : α₀ ≤ 1 / 200)
    (hρ₀ : 0 < ρ₀) (hρ₀_sin : ρ₀ ≤ Real.sin α₀ / 8)
    (hα16 : |α₀| ≤ 1 / 16 := by rw [abs_of_pos hα₀]; linarith)
    (hα200 : |α₀| ≤ 1 / 200 := by rw [abs_of_pos hα₀]; exact hα₀_le)
    (hρ32 : ρ₀ ≤ 1 / 32 := by have := (Real.sin_le hα₀.le).trans hα₀_le; linarith)
    (C_sh : SmoothCap4D (b.subDisc hα16 hρ₀ hρ32))
    {r₀ : ℝ} (hr₀_lo : 3 / 4 ≤ r₀) (hr₀_lt : r₀ < 1)
    (hCsh_agree : ∀ p : StandardHandle, r₀ ≤ ‖(p.1 : Euc2)‖ →
      C_sh.disc.framing p = (S.subStage hα200 hρ₀ hρ32).baseMap (handleToEuc4 p))
    (hCsh_open_disj_b : Disjoint (C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b.map)) :
    ∃ C_fin : SmoothCap4D b,
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < r₀ + (1 - r₀) / 32 →
        ∃ q : StandardHandle, q.1 = p.1 ∧ C_fin.disc.framing p = C_sh.disc.framing q) ∧
      (∀ p : StandardHandle, r₀ + (1 - r₀) / 32 ≤ ‖(p.1 : Euc2)‖ →
        ∃ v' : ClosedD2, (p.2.1 1 ≠ 0 → v'.1 ≠ 0) ∧
          C_fin.disc.framing p = S.baseMap (handleToEuc4 (p.1, v'))) := by
  classical
  have hρ1 : ρ₀ ≤ 1 := by linarith
  let r₁ : ℝ := (r₀ + 1) / 2
  have hr₀_r₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁_1 : r₁ < 1 := by dsimp [r₁]; linarith
  let r_mid : ℝ := r₀ + (1 - r₀) / 32
  let r_hi : ℝ := r₀ + (1 - r₀) / 16
  have hr₀_mid : r₀ < r_mid := by dsimp [r_mid]; linarith
  have hmid_hi : r_mid < r_hi := by dsimp [r_mid, r_hi]; linarith
  have hhi_1 : r_hi < 1 := by dsimp [r_hi]; linarith
  let shrink4 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 4 : ℝ) • (euc4ToEuc2Prod z).2)
  have hsh4_cd : ContDiff ℝ ∞ shrink4 :=
    contDiff_euc2ProdToEuc4.comp
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).const_smul (1 / 4 : ℝ)))
  have hsh4_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ shrink4 z) := fun z => by
    let L : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp
      (((ContinuousLinearMap.fst ℝ Euc2 Euc2).prod
        ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ Euc2 Euc2)).comp
          euc2ProdToEuc4CLE_A8.symm.toContinuousLinearMap)
    have hEq : shrink4 = L := by funext w; rfl
    rw [hEq, ContinuousLinearMap.fderiv]
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]; intro w hw
      have hw' : ((euc4ToEuc2Prod w).1, (1 / 4 : ℝ) • (euc4ToEuc2Prod w).2) = (0, 0) :=
        euc2ProdToEuc4CLE_A8.injective (hw.trans (map_zero _).symm)
      have h1 : (euc4ToEuc2Prod w).1 = 0 := congrArg Prod.fst hw'
      have h2 : (euc4ToEuc2Prod w).2 = 0 :=
        (smul_eq_zero.mp (congrArg Prod.snd hw')).resolve_left (by norm_num)
      calc w = euc2ProdToEuc4CLE_A8 (euc4ToEuc2Prod w) := (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
        _ = euc2ProdToEuc4CLE_A8 (0, 0) := congrArg euc2ProdToEuc4CLE_A8 (Prod.ext h1 h2)
        _ = 0 := map_zero _
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let F_in : Euc4 → M := C_sh.disc.extMap ∘ shrink4
  let F_out : Euc4 → M := S.baseMap ∘ fp_detourH r₀ r₁ α₀ ρ₀
  let F_glue : Euc4 → M := fun z => if ‖(euc4ToEuc2Prod z).1‖ < r_mid then F_in z else F_out z
  have hoverlap : ∀ z : Euc4, r₀ < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r_hi →
      ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 → F_in z = F_out z := by
    intro z hlo hhi hv
    have hu_le : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by linarith
    have hv4_le : ‖(1 / 4 : ℝ) • (euc4ToEuc2Prod z).2‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    let q : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu_le⟩,
      ⟨(1 / 4 : ℝ) • (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv4_le⟩)
    have hsh_eq : shrink4 z = handleToEuc4 q := rfl
    have hFin_eq : F_in z = (S.subStage hα200 hρ₀ hρ32).baseMap (handleToEuc4 q) := by
      change C_sh.disc.extMap (shrink4 z) = _
      rw [hsh_eq, C_sh.disc.extMap_eq q, hCsh_agree q hlo.le]
    rw [hFin_eq]
    change S.baseMap (baseStripMap4D α₀ ρ₀ (handleToEuc4 q)) = S.baseMap (fp_detourH r₀ r₁ α₀ ρ₀ z)
    congr 1
    have ht_le : (‖(euc4ToEuc2Prod z).1‖ - r₀) / (r₁ - r₀) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]
      have : r₁ - r₀ = (1 - r₀) / 2 := by dsimp [r₁]; ring
      dsimp [r_hi] at hhi; linarith
    unfold baseStripMap4D fp_detourH handleToEuc4
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, q]
    rw [normalStripBlendMap_eq_affine (by linarith : 3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖),
      fp_detourV_eq_sub ht_le]
  let W_in : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < r_hi ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let W_out : Set Euc4 := {z : Euc4 | r_mid < ‖(euc4ToEuc2Prod z).1‖ ∧
      fp_detourH r₀ r₁ α₀ ρ₀ z ∈ S.baseOpenDom}
  let W_glue : Set Euc4 := W_in ∪ W_out
  have hWin_open : IsOpen W_in :=
    (isOpen_lt (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const)
  have hH_cont : Continuous (fp_detourH r₀ r₁ α₀ ρ₀) := fp_detourH_continuous r₀ r₁ α₀ ρ₀
  have hWout_open : IsOpen W_out :=
    (isOpen_lt continuous_const (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm).inter
      (S.isOpen_baseOpenDom.preimage hH_cont)
  have hWglue_open : IsOpen W_glue := hWin_open.union hWout_open
  have hFglue_eq_in : ∀ z ∈ W_in, F_glue z = F_in z := fun z hz => by
    dsimp only [F_glue]
    split_ifs with hlt
    · rfl
    · exact (hoverlap z (by linarith [not_lt.mp hlt]) hz.1 hz.2).symm
  have hFglue_eq_out : ∀ z ∈ W_out, F_glue z = F_out z := fun z hz => by
    dsimp only [F_glue]; simp only [not_lt.mpr hz.1.le, ↓reduceIte]
  have hWglue_sub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ W_glue := by
    rintro _ ⟨p, -, rfl⟩
    have hv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 3 / 2 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith [mem_closedBall_zero_iff.mp p.2.2]
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_hi
    · exact Or.inl ⟨by simpa [handleToEuc4] using hlt, hv⟩
    · push Not at hlt
      refine Or.inr ⟨by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith, ?_⟩
      let v' : ClosedD2 := ⟨fp_detourV α₀ ρ₀ ((‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)) p.2.1,
        mem_closedBall_zero_iff.mpr (fp_detourV_norm_le_one hα₀ hα₀_le hρ₀ hρ1 _
          (mem_closedBall_zero_iff.mp p.2.2))⟩
      have hdet_eq : fp_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) = handleToEuc4 (p.1, v') := by
        simp [fp_detourH, handleToEuc4, v']
      rw [hdet_eq]
      exact S.base_subset_dom ⟨(p.1, v'), outerAnnulus_subset_puncturedDiscBase _ S.genus_pos
        (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith), rfl⟩
  have hFglue_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue W_glue := by
    intro z hz
    rcases hz with hzin | hzout
    · have hev : F_glue =ᶠ[𝓝 z] F_in :=
        Filter.eventually_of_mem (hWin_open.mem_nhds hzin) hFglue_eq_in
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in z :=
        C_sh.disc.contMDiff_extMap.contMDiffAt.comp z (hsh4_cd.contMDiff.contMDiffAt)
      exact (hcd.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hev : F_glue =ᶠ[𝓝 z] F_out :=
        Filter.eventually_of_mem (hWout_open.mem_nhds hzout) hFglue_eq_out
      have hH_reg := fp_detourH_contDiffAt_and_bij (α₀ := α₀) (z := z) hr₀_r₁ hρ₀ hρ1 (by linarith [hzout.1])
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out z :=
        (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hzout.2)).comp z
          hH_reg.1.contMDiffAt
      exact (hcd.congr_of_eventuallyEq hev).contMDiffWithinAt
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hWglue_open hWglue_sub hFglue_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev1 : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_glue (handleToEuc4 p)) ∘ F_glue) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev1.fderiv_eq]
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_hi
    · have hzin : handleToEuc4 p ∈ W_in :=
        ⟨by simpa [handleToEuc4] using hlt, by
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
      have hev2 : (chartAt Euc4 (F_glue (handleToEuc4 p)) ∘ F_glue) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (F_in (handleToEuc4 p)) ∘ F_in) := by
        filter_upwards [hWin_open.mem_nhds hzin] with w hw
        simp only [Function.comp_def, hFglue_eq_in w hw, hFglue_eq_in _ hzin]
      rw [hev2.fderiv_eq]
      let q : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have hshq : shrink4 (handleToEuc4 p) = handleToEuc4 q := rfl
      let e := chartAt Euc4 (C_sh.disc.extMap (handleToEuc4 q))
      have hcd1 : ContDiffAt ℝ ∞ (e ∘ C_sh.disc.extMap) (handleToEuc4 q) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ C_sh.disc.contMDiff_extMap.contMDiffAt)
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C_sh.disc.extMap (shrink4 (handleToEuc4 p))) ∘
        C_sh.disc.extMap) ∘ shrink4) (handleToEuc4 p))
      rw [fderiv_comp (handleToEuc4 p) (by rw [hshq]; exact hcd1.differentiableAt (by simp))
        (hsh4_cd.differentiable (by simp) _), hshq]
      exact (C_sh.bij_fderiv q).comp (hsh4_bij (handleToEuc4 p))
    · push Not at hlt
      let v' : ClosedD2 := ⟨fp_detourV α₀ ρ₀ ((‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)) p.2.1,
        mem_closedBall_zero_iff.mpr (fp_detourV_norm_le_one hα₀ hα₀_le hρ₀ hρ1 _
          (mem_closedBall_zero_iff.mp p.2.2))⟩
      have hdet_eq : fp_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) = handleToEuc4 (p.1, v') := by
        simp [fp_detourH, handleToEuc4, v']
      have hdom : fp_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p) ∈ S.baseOpenDom := by
        rw [hdet_eq]
        exact S.base_subset_dom ⟨(p.1, v'), outerAnnulus_subset_puncturedDiscBase _ S.genus_pos
          (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith), rfl⟩
      have hzout : handleToEuc4 p ∈ W_out :=
        ⟨by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith, hdom⟩
      have hev2 : (chartAt Euc4 (F_glue (handleToEuc4 p)) ∘ F_glue) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (F_out (handleToEuc4 p)) ∘ F_out) := by
        filter_upwards [hWout_open.mem_nhds hzout] with w hw
        simp only [Function.comp_def, hFglue_eq_out w hw, hFglue_eq_out _ hzout]
      rw [hev2.fderiv_eq]
      have hH_reg := fp_detourH_contDiffAt_and_bij (α₀ := α₀) (z := handleToEuc4 p) hr₀_r₁ hρ₀ hρ1
        (by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      let e := chartAt Euc4 (S.baseMap (fp_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)))
      have hcd1 : ContDiffAt ℝ ∞ (e ∘ S.baseMap) (fp_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hdom)))
      change Function.Bijective (fderiv ℝ ((e ∘ S.baseMap) ∘ fp_detourH r₀ r₁ α₀ ρ₀) (handleToEuc4 p))
      rw [fderiv_comp (handleToEuc4 p) (hcd1.differentiableAt (by simp))
        (hH_reg.1.differentiableAt (by simp))]
      exact (S.bij_fderiv_baseMap _ hdom).comp hH_reg.2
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
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hBranch1 : ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ < r_mid →
      ∃ q : StandardHandle, q.1 = p.1 ∧ E_glob (handleToEuc4 p) = C_sh.disc.framing q := by
    intro p hlt
    let q : StandardHandle := (p.1, ⟨(1 / 4 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    refine ⟨q, rfl, ?_⟩
    rw [hE_eq p]; dsimp only [F_glue]
    simp only [show ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < r_mid by simpa [handleToEuc4] using hlt, ↓reduceIte]
    exact C_sh.disc.extMap_eq q
  have hBranch2 : ∀ p : StandardHandle, r_mid ≤ ‖(p.1 : Euc2)‖ →
      ∃ v' : ClosedD2, (p.2.1 1 ≠ 0 → v'.1 ≠ 0) ∧
        E_glob (handleToEuc4 p) = S.baseMap (handleToEuc4 (p.1, v')) := by
    intro p hge
    let t : ℝ := (‖(p.1 : Euc2)‖ - r₀) / (r₁ - r₀)
    let v' : ClosedD2 := ⟨fp_detourV α₀ ρ₀ t p.2.1,
      mem_closedBall_zero_iff.mpr (fp_detourV_norm_le_one hα₀ hα₀_le hρ₀ hρ1 t
        (mem_closedBall_zero_iff.mp p.2.2))⟩
    refine ⟨v', fun hv1 => fp_detourV_ne_zero hα₀ hα₀_le hρ₀ hρ₀_sin t
      (mem_closedBall_zero_iff.mp p.2.2) hv1, ?_⟩
    rw [hE_eq p]; dsimp only [F_glue]
    simp only [show ¬‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < r_mid by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith, ↓reduceIte]
    change S.baseMap (fp_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p)) = _
    congr 1; simp [fp_detourH, handleToEuc4, v', t]
  have hagrees : ∀ p : attachingRegion, E_glob (handleToEuc4 p.1) = b.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    rw [hE_eq p.1]; dsimp only [F_glue]
    simp only [show ¬‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ < r_mid by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp1]; linarith, ↓reduceIte]
    have ht : 7 / 8 ≤ (‖(p.1.1 : Euc2)‖ - r₀) / (r₁ - r₀) := by
      rw [hp1, le_div_iff₀ (by linarith)]; dsimp [r₁]; linarith
    have hdet : fp_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      unfold fp_detourH handleToEuc4; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [fp_detourV_eq_id ht]
    change S.baseMap (fp_detourH r₀ r₁ α₀ ρ₀ (handleToEuc4 p.1)) = b.map p
    rw [hdet, S.agrees_b p]
  have hdisjK : Disjoint (Set.range (fun p : StandardHandle => E_glob (handleToEuc4 p))) K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩
    dsimp only
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
    · obtain ⟨q, -, hEq⟩ := hBranch1 p hlt
      rw [hEq]; exact Set.disjoint_left.mp C_sh.disc.disjoint_K ⟨q, rfl⟩
    · obtain ⟨v', -, hEq⟩ := hBranch2 p (not_lt.mp hlt)
      rw [hEq]
      have hmem : S.baseMap (handleToEuc4 (p.1, v')) ∈ S.toThickened.thickening := by
        rw [S.thickening_eq]
        exact Or.inl ⟨handleToEuc4 (p.1, v'), ⟨(p.1, v'),
          outerAnnulus_subset_puncturedDiscBase _ S.genus_pos (by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith),
          rfl⟩, rfl⟩
      exact Set.disjoint_left.mp S.toThickened.disjoint_K hmem
  have hopen_disj : Disjoint ((fun p : StandardHandle => E_glob (handleToEuc4 p)) ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q_att, hqb⟩
    have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    by_cases hlt : ‖(p.1 : Euc2)‖ < r_mid
    · obtain ⟨q, hq1, hEq⟩ := hBranch1 p hlt
      have hq_open : (q.1 : Euc2) ∈ OpenD2 := by rw [hq1]; exact hp
      exact Set.disjoint_left.mp hCsh_open_disj_b ⟨q, hq_open, hEq.symm⟩ ⟨q_att, hqb⟩
    · obtain ⟨v', -, hEq⟩ := hBranch2 p (not_lt.mp hlt)
      have hEq' : S.baseMap (handleToEuc4 (p.1, v')) = S.baseMap (handleToEuc4 q_att.1) :=
        hEq.symm.trans (hqb.symm.trans (S.agrees_b q_att).symm)
      have hp_punc : (p.1, v') ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
        outerAnnulus_subset_puncturedDiscBase _ S.genus_pos (by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith)
      have hq_punc : q_att.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
        outerAnnulus_subset_puncturedDiscBase _ S.genus_pos
          (by change (1 / 4 : ℝ) ≤ ‖(q_att.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q_att.2]; norm_num)
      have hzEq := S.injOn_base ⟨(p.1, v'), hp_punc, rfl⟩ ⟨q_att.1, hq_punc, rfl⟩ hEq'
      have huEq : (p.1 : Euc2) = q_att.1.1 := by
        simpa [handleToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
      rw [huEq, mem_sphere_zero_iff_norm.mp q_att.2] at hplt
      exact lt_irrefl 1 hplt
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := hagrees
      disjoint_K := hdisjK
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  exact ⟨⟨D, hE_bij, hopen_disj⟩, hBranch1, hBranch2⟩

end DetourCapGlue

/-! ## Section 4 — Zero-Sites Stage-6 Core-Avoiding Lift (`sites = ∅`) -/

section NoSitesStage6

set_option maxHeartbeats 1200000 in
/-- Direct core-avoiding lift for a zero-sites Stage-6 `r₆ : TowerStage .partiallyCapped`
(`r₆.surface.sites.sites = ∅`, so `r₆.support = r₆.surface.image`). -/
theorem fplus_noSites_stage6_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (hempty : r₆.surface.sites.sites = ∅)
    (h₆_sub : ∀ o : r₆.Outlet, (h₆ o).support ⊆ r₆.support)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (_hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (E_caps E_open : Set M) :
    FPlusModeIIPolarLiftCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ E_caps E_open := by
  classical
  have hr₆_supp_eq : r₆.support = r₆.surface.image := by
    rw [r₆.support_eq_caps_union rfl]
    ext x; simp [hempty]
  have hT_supp_eq : (Tower.attach r₆ h₆).support = r₆.surface.image := by
    apply Subset.antisymm
    · rw [← hr₆_supp_eq]
      exact union_subset Subset.rfl (iUnion_subset h₆_sub)
    · exact subset_union_left.trans (Tower.stage h₆)
  have hr_W : r₆.surface.image ⊆ W := hr₆_supp_eq ▸ hr₆_W
  obtain ⟨e_r, U_surf, O_base, _, ρ_tube, _, he_dif, he_eq,
    _, hU_sub, hρt_pos, htube_sub, hOb_open, hOb_pd, hOb_chart, hOb_surf, _⟩ :=
    p1bStep3_oai_stage_openTube r₆.surface hWo hr_W
  refine ⟨1 / 2, by norm_num, le_rfl, fun {η} hη0 hη1 => ?_⟩
  have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η := by
    intro p hp; rw [hempty] at hp; exact hp.elim
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r₆.surface.chart ''
    ((r₆.surface.sites.planeInclusion ''
        (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
      ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r₆.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  obtain ⟨C_η, hC_pos, hC_bd⟩ := p1bStep3_collarChi_deriv_bound hη0
  let ρ_max : ℝ := min (1 / (4 * C_η)) (min ((1 - η / 2) / 2) (min (ρ_tube / 4) ρ_Os))
  have hρmax_pos : 0 < ρ_max :=
    lt_min (by positivity) (lt_min (by linarith) (lt_min (by positivity) hρOs_pos))
  refine ⟨ρ_max, closure O_surf, ∅, hρmax_pos, hOsurf_cl_cpt, hOsurf_cl_sub, isCompact_empty, empty_subset _,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρC : ρ_base * C_η ≤ 1 / 4 := by
    have h1 : ρ_base ≤ 1 / (4 * C_η) := le_of_lt (lt_of_lt_of_le hρ_lt (min_le_left _ _))
    have h2 : ρ_base * C_η ≤ (1 / (4 * C_η)) * C_η := mul_le_mul_of_nonneg_right h1 hC_pos.le
    have h3 : (1 / (4 * C_η)) * C_η = 1 / 4 := by field_simp [hC_pos.ne']
    linarith
  have hρ_rad : ρ_base < (1 - η / 2) / 2 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_tube4 : ρ_base < ρ_tube / 4 :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ_Os : ρ_base < ρ_Os :=
    lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hU_pol_open, hpol_cd, hpol_bij, hpol_inj⟩ :=
    p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_pos hC_bd hρC hρ_rad
  let baseCoord : Euc4 → complexTwoSpace := fun z => p1bStep3_polarCollarMap η ρ_base sgn (TW z)
  let F : Euc4 → M := fun z => Φ (r₆.surface.chart (r₆.surface.sites.thickenedBase (baseCoord z)))
  let U_pol : Set Euc4 := {z : Euc4 | |(euc4ToEuc2Prod z).2 1| < 3 / 2}
  have hbc_cd : ContDiffOn ℝ ∞ baseCoord U_pol :=
    hpol_cd.comp hTW_cd.contDiffOn fun z hz => by
      show |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz
  have hbc_bij : ∀ z ∈ U_pol, Function.Bijective (fderiv ℝ baseCoord z) := fun z hz => by
    have hTW_in : TW z ∈ U_pol := by show |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz
    change Function.Bijective (fderiv ℝ (p1bStep3_polarCollarMap η ρ_base sgn ∘ TW) z)
    rw [fderiv_comp z ((hpol_cd.contDiffAt (hU_pol_open.mem_nhds hTW_in)).differentiableAt (by simp))
      (hTW_cd.differentiable (by simp) z)]
    exact (hpol_bij (TW z) hTW_in).comp (hTW_bij z)
  let UF : Set Euc4 := U_pol ∩ baseCoord ⁻¹' (O_base ×ˢ ball (0 : ℂ) ρ_tube)
  have hUF_open : IsOpen UF :=
    hbc_cd.continuousOn.isOpen_inter_preimage hU_pol_open (hOb_open.prod isOpen_ball)
  have hpd_of_norm : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∈ r₆.surface.sites.puncturedDisk := fun z hz =>
    ⟨mem_closedUnitDisk_iff.mpr hz, by
      rw [HandleSites.puncturedPlane, r₆.surface.sites.remainingPlane_iff]
      intro p hp; rw [hempty] at hp; exact hp.elim⟩
  have hbc_handle : ∀ p : StandardHandle,
      ‖(baseCoord (handleToEuc4 p)).1‖ ≤ ‖(p.1 : Euc2)‖ ∧
      ‖(baseCoord (handleToEuc4 p)).2‖ ≤ 2 * ρ_base := fun p => by
    have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad
      (u := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1) (v := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)
      (by rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
    have hEq : baseCoord (handleToEuc4 p) = p1bStep3_polarCollarMap η ρ_base sgn
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (TW (handleToEuc4 p))).1, (euc4ToEuc2Prod (TW (handleToEuc4 p))).2)) := by
      simp [baseCoord, euc2ProdToEuc4_euc4ToEuc2Prod]
    refine ⟨?_, by rw [hEq]; exact hbd.2.1⟩
    have h1 := hbd.1; rw [← hEq, hTW_norm] at h1; simpa [handleToEuc4] using h1
  have hbase_src : ∀ p : StandardHandle,
      r₆.surface.sites.thickenedBase (baseCoord (handleToEuc4 p)) ∈ e_r.source ∩ r₆.surface.chart ⁻¹' W := fun p => by
    have hb := hbc_handle p
    have hpd := hpd_of_norm _ (hb.1.trans (mem_closedBall_zero_iff.mp p.1.2))
    exact htube_sub ⟨hOb_surf (mem_image_of_mem _ (hOb_pd hpd)),
      mem_ball_zero_iff.mpr (by change ‖(baseCoord (handleToEuc4 p)).2‖ < ρ_tube; linarith [hb.2])⟩
  have hF_dom : handleToEuc4 '' (univ : Set StandardHandle) ⊆ UF := by
    rintro _ ⟨p, -, rfl⟩
    have hv1 : |(p.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hb := hbc_handle p
    exact ⟨by change |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| < 3 / 2; simp [handleToEuc4]; linarith,
      hOb_pd (hpd_of_norm _ (hb.1.trans (mem_closedBall_zero_iff.mp p.1.2))),
      mem_ball_zero_iff.mpr (by linarith [hb.2])⟩
  have hF_reg : ∀ z ∈ UF, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z ⟨hz_pol, hz_ob, hz_ball⟩
    have htb_mem : r₆.surface.sites.thickenedBase (baseCoord z) ∈ e_r.source ∩ r₆.surface.chart ⁻¹' W :=
      htube_sub ⟨hOb_surf (mem_image_of_mem _ hz_ob), hz_ball⟩
    have hld_tb : LocalDiffeoAt (r₆.surface.chart ∘ r₆.surface.sites.thickenedBase) (baseCoord z) := by
      have h1 : LocalDiffeoAt r₆.surface.sites.thickenedBase (baseCoord z) :=
        (r₆.surface.sites.diffeoOn_planeInclusion.localDiffeoAt _ (hOb_chart hz_ob)).prodMap (LocalDiffeoAt.id _)
      have h2 : LocalDiffeoAt r₆.surface.chart (r₆.surface.sites.thickenedBase (baseCoord z)) := by
        rw [← he_eq]; exact he_dif.localDiffeoAt _ htb_mem.1
      exact h1.join h2
    obtain ⟨hmid_cd, hmid_bij⟩ := localDiffeoAt_euc_contDiffAt_and_bij_A9 hld_tb
    have hcomp_cd : ContDiffAt ℝ ∞ ((r₆.surface.chart ∘ r₆.surface.sites.thickenedBase) ∘ baseCoord) z :=
      hmid_cd.comp z (hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz_pol))
    have hcomp_bij : Function.Bijective (fderiv ℝ ((r₆.surface.chart ∘ r₆.surface.sites.thickenedBase) ∘ baseCoord) z) := by
      rw [fderiv_comp z (hmid_cd.differentiableAt (by simp))
        ((hbc_cd.contDiffAt (hU_pol_open.mem_nhds hz_pol)).differentiableAt (by simp))]
      exact hmid_bij.comp (hbc_bij z hz_pol)
    exact p1bStep3_contMDiff_comp_chart hWo hΦ_cd hΦ_bij hcomp_cd hcomp_bij htb_mem.2
  have hF_inj : Function.Injective (fun p : StandardHandle => F (handleToEuc4 p)) := by
    intro p₁ p₂ hEq
    have hm1 := hbase_src p₁; have hm2 := hbase_src p₂
    have h1 := hΦ_inj hm1.2 hm2.2 hEq
    have h2 : (r₆.surface.sites.planeInclusion (baseCoord (handleToEuc4 p₁)).1, (baseCoord (handleToEuc4 p₁)).2) =
        (r₆.surface.sites.planeInclusion (baseCoord (handleToEuc4 p₂)).1, (baseCoord (handleToEuc4 p₂)).2) :=
      e_r.injOn hm1.1 hm2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have h3 : baseCoord (handleToEuc4 p₁) = baseCoord (handleToEuc4 p₂) :=
      Prod.ext (r₆.surface.sites.diffeoOn_planeInclusion.injOn
        (r₆.surface.sites.puncturedDisk_subset_chart (hpd_of_norm _ ((hbc_handle p₁).1.trans (mem_closedBall_zero_iff.mp p₁.1.2))))
        (r₆.surface.sites.puncturedDisk_subset_chart (hpd_of_norm _ ((hbc_handle p₂).1.trans (mem_closedBall_zero_iff.mp p₂.1.2))))
        (congrArg Prod.fst h2)) (@congrArg (r₆.surface.sites.ambientSurface × ℂ) ℂ _ _ Prod.snd h2)
    have hv_le : ∀ p : StandardHandle, |(euc4ToEuc2Prod (TW (handleToEuc4 p))).2 1| ≤ 3 / 2 := fun p => by
      rw [hTW_snd]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hle := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
      linarith
    exact isEmbedding_handleToEuc4.injective (hTW_inj (hpol_inj (hv_le p₁) (hv_le p₂) h3))
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUF_open hF_dom fun z hz => (hF_reg z hz).1.contMDiffWithinAt
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]
    exact (hF_reg _ (hF_dom ⟨p, mem_univ _, rfl⟩)).2
  let D : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change E_glob (handleToEuc4 p.1) = b.map p
        rw [hE_eq p.1, hb_eq p]; rfl
      disjoint_K := hW_K.mono_left (by
        rintro _ ⟨p, rfl⟩; change E_glob (handleToEuc4 p) ∈ Φ '' W
        rw [hE_eq p]; exact ⟨_, (hbase_src p).2, rfl⟩)
      locally_injective := fun p => ⟨univ, Filter.univ_mem, fun q₁ _ q₂ _ hEq => by
        change E_glob (handleToEuc4 q₁) = E_glob (handleToEuc4 q₂) at hEq
        rw [hE_eq q₁, hE_eq q₂] at hEq
        exact hF_inj hEq⟩
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  have hopen_disj : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hEq' : F (handleToEuc4 p) = F (handleToEuc4 q.1) := by
      rw [← hE_eq p, ← hE_eq q.1]; exact hEq.symm.trans (D.agrees_boundary q).symm
    have hpq := hF_inj hEq'
    have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    rw [hpq, mem_sphere_zero_iff_norm.mp q.2] at hlt
    exact lt_irrefl 1 hlt
  let C : SmoothCap4D b := ⟨D, hE_bij, hopen_disj⟩
  have hzone : ∀ p : StandardHandle,
      C.disc.framing p ∈ Φ '' closure O_surf ∨
      (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        C.disc.framing p = Φ (r₆.surface.attachingBoundary.chart (baseCoord (handleToEuc4 p)))) := fun p => by
    change E_glob (handleToEuc4 p) ∈ _ ∨
      (1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        E_glob (handleToEuc4 p) = Φ (r₆.surface.attachingBoundary.chart (baseCoord (handleToEuc4 p))))
    rw [hE_eq p]
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1 - η / 8
    · left
      have hb := hbc_handle p
      have hmem_Ks : r₆.surface.sites.planeInclusion (baseCoord (handleToEuc4 p)).1 ∈
          r₆.surface.sites.planeInclusion '' (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
          ⋃ q ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion q '' puncturedTorus :=
        Or.inl ⟨(baseCoord (handleToEuc4 p)).1,
          ⟨hpd_of_norm _ (hb.1.trans (mem_closedBall_zero_iff.mp p.1.2)),
           mem_closedBall_zero_iff.mpr (hb.1.trans hlt.le)⟩, rfl⟩
      have hmem_O : r₆.surface.chart (r₆.surface.sites.thickenedBase (baseCoord (handleToEuc4 p))) ∈ O_surf :=
        hρOs_sub ⟨(r₆.surface.sites.planeInclusion (baseCoord (handleToEuc4 p)).1, (baseCoord (handleToEuc4 p)).2),
          ⟨hmem_Ks, mem_closedBall_zero_iff.mpr (by linarith [hb.2])⟩, rfl⟩
      exact ⟨_, subset_closure hmem_O, rfl⟩
    · exact Or.inr ⟨not_lt.mp hlt, by rw [r₆.surface.attachingBoundary_eq]; rfl⟩
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; rw [hb_eq p]; exact ⟨_, (hbase_src p.1).2, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
  · rintro _ ⟨p, rfl⟩
    rcases hzone p with hK | ⟨hge, hEq⟩
    · exact Or.inl hK
    · exact Or.inr (Or.inr ⟨p, hge, hEq⟩)
  · rintro _ ⟨p, hp, rfl⟩
    rcases hzone p with hK | ⟨hge, hEq⟩
    · exact Or.inl hK
    · exact Or.inr (Or.inr ⟨p, hge, mem_ball_zero_iff.mp hp, hEq⟩)
  · intro α ρ hα0 hα hρs0 hρs
    have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    refine ⟨?_, fun h1 => by omega⟩
    have hcarrier_sub : ∀ {b' : FramedDiskBoundary M K} (D' : SmoothCap4D b'),
        SmoothModelGrope4D.carrier (h := 0) D' = Set.range D'.disc.framing := fun D' => by
      change Set.range _ ∪ Set.range _ = _
      exact union_eq_right.mpr (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, D'.disc.agrees_boundary p⟩)
    change Disjoint (SmoothModelGrope4D.carrier (h := 0) (C.subCap hα16 hρs0 hρ32)) _
    rw [hcarrier_sub, hT_supp_eq, Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    let v' : ClosedD2 := ⟨WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1],
      mem_closedBall_zero_iff.mpr (by
        have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
          (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
        rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this)⟩
    have hv'_ne : v'.1 ≠ 0 := fun h0 =>
      fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
        (by simpa [v'] using congrFun (congrArg (fun w : Euc2 => (w : Fin 2 → ℝ)) h0) 1)
    have heq_p : (C.subCap hα16 hρs0 hρ32).disc.framing p = F (handleToEuc4 (p.1, v')) := by
      rw [← (C.subCap hα16 hρs0 hρ32).disc.extMap_eq p]
      change C.disc.extMap (handleToEuc4 (p.1, v')) = F (handleToEuc4 (p.1, v'))
      exact hE_eq (p.1, v')
    rw [heq_p] at hEq
    have hm1 := hbase_src (p.1, v')
    have hm2 : (s, (0 : ℂ)) ∈ e_r.source ∩ r₆.surface.chart ⁻¹' W :=
      htube_sub ⟨hU_sub hs, mem_ball_self hρt_pos⟩
    have h1 := hΦ_inj hm1.2 hm2.2 hEq.symm
    have h2 := e_r.injOn hm1.1 hm2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
    have hpc2_ne : (baseCoord (handleToEuc4 (p.1, v'))).2 ≠ 0 := by
      have hv_eq : (euc4ToEuc2Prod (TW (handleToEuc4 (p.1, v')))).2 = v'.1 := by
        rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact fplus_polarCollarMap_snd_ne_zero hρ0 hsgn
        (by rw [hv_eq]; exact mem_closedBall_zero_iff.mp v'.2) (hv_eq ▸ hv'_ne)
    exact hpc2_ne (congrArg Prod.snd h2)

end NoSitesStage6

/-! ## Section 5 — General Mode-II Stage-6 Core-Avoiding Lift (`fplus_lift_oaiStage6_outer_coreAvoid`) -/

section Stage6OuterCoreAvoid

private lemma fplus_polarCollar_outer_mem_puncturedDisk
    (C : HandleSites) {η ρ_base sgn : ℝ} (_hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ_base) (hρ_eta : ρ_base < η / 2)
    (hη_sites : ∀ p ∈ C.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    {ztw : Euc4} (hu_lo : 1 - η / 2 < ‖(euc4ToEuc2Prod ztw).1‖)
    (hu_le : ‖(euc4ToEuc2Prod ztw).1‖ ≤ 1) (hv_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1) :
    (p1bStep3_polarCollarMap η ρ_base sgn ztw).1 ∈ C.puncturedDisk := by
  set ut := (euc4ToEuc2Prod ztw).1; set vt := (euc4ToEuc2Prod ztw).2
  rw [p1bStep3_polarCollarMap_eq_outer hu_lo]
  have hv1_le : |vt 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vt (1 : Fin 2)).trans hv_le
  have hcos_pos : 0 ≤ Real.cos (vt 1 / 8) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := vt 1 / 8)
    have h2 : (vt 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (vt 1)]
    nlinarith
  have hχ := p1bStep3_collarChi_mem_Icc η ‖ut‖
  have hrn1_gt : 1 - η < (p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 := by
    dsimp [p1bStep3_radNorm2D]
    have hmul : ρ_base * p1bStep3_collarChi η ‖ut‖ * Real.cos (vt 1 / 8) ≤ ρ_base :=
      calc ρ_base * p1bStep3_collarChi η ‖ut‖ * Real.cos (vt 1 / 8)
          ≤ ρ_base * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hχ.2 hρ0.le) (Real.cos_le_one _) hcos_pos (by positivity)
        _ = ρ_base := by ring
    linarith
  have hrn1_le : (p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 ≤ 1 := by
    dsimp [p1bStep3_radNorm2D]
    have hnn : 0 ≤ ρ_base * p1bStep3_collarChi η ‖ut‖ * Real.cos (vt 1 / 8) :=
      mul_nonneg (mul_nonneg hρ0.le hχ.1) hcos_pos
    linarith
  have hnorm_pc1 : ‖((p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 / ‖ut‖) • euc2ToComplex_A9 ut‖ =
      (p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
  refine ⟨mem_closedBall_zero_iff.mpr (by rw [hnorm_pc1]; exact hrn1_le), ?_⟩
  intro hmem; rcases mem_iUnion₂.mp hmem with ⟨q, hq, zq, hzq, hzq_eq⟩
  have hlt_q : ‖((p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 / ‖ut‖) • euc2ToComplex_A9 ut - q.center‖ < q.radius := by
    dsimp only at hzq_eq; rw [← hzq_eq]; simp only [ScaledDisk.parametrize, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg q.radius_pos.le]; nlinarith [mem_ball_zero_iff.mp hzq, q.radius_pos]
  have htri := norm_add_le
    (((p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 / ‖ut‖) • euc2ToComplex_A9 ut - q.center) q.center
  simp only [sub_add_cancel, hnorm_pc1] at htri
  linarith [hη_sites q hq, q.radius_pos]

set_option maxHeartbeats 2400000 in
/-- **Unconditional Mode-II Stage-6 Core-Avoiding Lift (`fplus_lift_oaiStage6_outer_coreAvoid`)**:
For ANY Stage-6 `r₆ : TowerStage .partiallyCapped` (with ARBITRARY `.first`-cap twist `k_p ∈ ℤ`!),
any terminal attachment `h₆` (`∀ o, (h₆ o).support ⊆ r₆.support`), and ANY immersed external
`.second`-outlet caps `C_out o` whose open interiors avoid `Φ '' r₆.support`, constructs
`FPlusModeIIPolarLiftCoreSpec 0 (Tower.attach r₆ h₆)` avoiding ALL of `Φ '' (Tower.attach r₆ h₆).support`! -/
theorem fplus_lift_oaiStage6_outer_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (h₆_sub : ∀ o : r₆.Outlet, (h₆ o).support ⊆ r₆.support)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    {b_out : r₆.Outlet → FramedDiskBoundary M K}
    (C_out : ∀ o : r₆.Outlet, SmoothCap4D (b_out o))
    (hOut_collar : ∀ o : r₆.Outlet,
      ((C_out o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (Φ ∘ (r₆.outletCircle o).chart))
    (hOut_disj : ∀ o : r₆.Outlet,
      Disjoint ((C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (Φ '' r₆.support)) :
    FPlusModeIIPolarLiftCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ
      (⋃ o : r₆.Outlet, Set.range (C_out o).disc.framing)
      (⋃ o : r₆.Outlet, (C_out o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  by_cases hne : r₆.surface.sites.sites.Nonempty
  · have hT_supp_eq : (Tower.attach r₆ h₆).support = r₆.support :=
      Subset.antisymm (union_subset Subset.rfl (iUnion_subset h₆_sub)) (Tower.stage h₆)
    have hr_W : r₆.surface.image ⊆ W := (subset_union_left.trans hr₆_W)
    obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r₆.surface.sites
    obtain ⟨e_r, U_surf, ρ_tube0, V_supp, _, _, he_eq,
      _, hU_sub, hρt0_pos, htube_sub0, hVsupp_open, hSurf_Vsupp, hVsupp_half, hVsupp_prop⟩ :=
      fplus_stage6_realNormal_nbhd_full r₆ hWo hr₆_W
    obtain ⟨ρ_Vsupp, hρVsupp_pos, hρVsupp_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo hr_W
        r₆.surface.sites.isCompact_surface Subset.rfl hVsupp_open (by
          rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          exact hSurf_Vsupp ⟨s, hs, rfl⟩)
    obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
    have hΦ_r6_cl : IsClosed (Φ '' r₆.support) :=
      (r₆.compact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hr₆_W)).isClosed
    have hOut_supp_sub : ∀ o : r₆.Outlet, (r₆.outletCircle o).support ⊆ r₆.surface.image := fun o =>
      (r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
    refine ⟨η₀, hη₀_pos, hη₀_half.le, fun {η} hη0 hη_lt => ?_⟩
    have hη1 : η < 1 / 2 := lt_trans hη_lt hη₀_half
    have hη_sites : ∀ p ∈ r₆.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
      fun p hp => by linarith [hη₀_sites p hp]
    obtain ⟨ρ_surf, ρ_tube, hρsurf_pos, hρtube_pos, hSurf⟩ :=
      p1bStep3_oaiStage_to_smoothModelSurface r₆.surface hne
        hWo hΦ_cd hΦ_bij hΦ_inj hr_W hW_K hη0 hη1 hη_sites
    obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
      p1bStep3_oai_surface_innerCore_compact r₆.surface hη0 hη1 hη_sites
    let K_s0 : Set complexTwoSpace := r₆.surface.chart ''
      ((r₆.surface.sites.planeInclusion ''
          (r₆.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
        ⋃ p ∈ r₆.surface.sites.sites, r₆.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
        ({(0 : ℂ)} : Set ℂ))
    have hKs0_cpt : IsCompact K_s0 :=
      (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₆.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
    have hKs0_U : K_s0 ⊆ U_box := by
      rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hUbox_sub (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
        Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
    obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
      p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_U
    obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
      p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo hr_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
    -- Separate `r₆.surface.attachingBoundary.support` from compact `closure O_surf ⊆ U_box`!
    obtain ⟨e_bdy, hbdy_src, _, hbdy_eq⟩ :=
      r₆.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
    have hObdy_open : IsOpen (e_bdy.source ∩ r₆.surface.attachingBoundary.chart ⁻¹' (W \ closure O_surf)) :=
      (hbdy_eq ▸ e_bdy.continuousOn).isOpen_inter_preimage e_bdy.open_source
        (hWo.sdiff hOsurf_cl_cpt.isClosed)
    have hObdy_sub : attachingCircle ⊆
        e_bdy.source ∩ r₆.surface.attachingBoundary.chart ⁻¹' (W \ closure O_surf) := fun w hw =>
      ⟨hbdy_src hw, hr_W (r₆.surface.attachingBoundary_subset_image ⟨w, hw, rfl⟩),
        Set.disjoint_right.mp (hUbox_disj_bdy.mono_left hOsurf_cl_sub) ⟨w, hw, rfl⟩⟩
    obtain ⟨ε_bdy, hεbdy_pos, hεbdy_thick⟩ :=
      isCompact_attachingCircle.exists_thickening_subset_open hObdy_open hObdy_sub
    let η_c : ℝ := min (1 / 4 : ℝ) (min (ρ_tube / 2) (4 * ρ_Os))
    have hηc0 : 0 < η_c := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hηc1 : η_c < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hηc_tube : η_c ≤ ρ_tube / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηc_Os : η_c ≤ 4 * ρ_Os := (min_le_right _ _).trans (min_le_right _ _)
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
          ((hOut_supp_sub o).trans hr_W) (hOut_collar o)
          ((hOut_disj o).mono_right (image_mono ((hOut_supp_sub o).trans subset_union_left))) hηc0 hηc1
      have hOo_open : IsOpen (W ∩ Φ ⁻¹' K_oᶜ) :=
        hΦ_cd.continuousOn.isOpen_inter_preimage hWo hKo_cpt.isClosed.isOpen_compl
      have hOo_sub : r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ W ∩ Φ ⁻¹' K_oᶜ := by
        rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        exact ⟨hr_W ⟨s, hs, rfl⟩,
          Set.disjoint_right.mp ((hOut_disj o).mono hKo_sub (image_mono subset_union_left)) ⟨_, ⟨s, hs, rfl⟩, rfl⟩⟩
      obtain ⟨ρ_sep_o, hρsep_pos, hsep_sub⟩ :=
        p1bStep3_oai_open_contains_surfaceSliceTube r₆.surface hWo hr_W
          r₆.surface.sites.isCompact_surface Subset.rfl hOo_open hOo_sub
      refine ⟨K_o, ρ_o, ρ_sep_o, hKo_cpt, hKo_sub, hρo_pos, hρsep_pos, ?_, hRep⟩
      rw [Set.disjoint_right]; rintro _ ⟨y, hy, rfl⟩ hmem; exact (hsep_sub hy).2 hmem
    choose K_o ρ_o ρ_sep_o hKo_cpt hKo_sub hρo_pos hρsep_pos hKo_disj hRep using hRep_ex
    let _instF : Fintype r₆.Outlet := Fintype.ofFinite r₆.Outlet
    let K_ext : Set M := ⋃ o : r₆.Outlet, K_o o
    let R_all : Finset ℝ :=
      insert ρ_surf (insert ρ_Os (insert ρ_Vsupp (insert (4 * δ_pt) (insert (ρ_tube / 2)
        (insert (ρ_tube0 / 4) (insert (η / 2) (insert (ε_bdy / 4)
          (insert (4 * (1 - η_c / 8)) (insert (1 / (2 * Real.pi))
            ((Finset.univ.image fun o : r₆.Outlet => 8 * ρ_o o) ∪
             (Finset.univ.image fun o : r₆.Outlet => ρ_sep_o o)))))))))))
    let ρ_max : ℝ := R_all.min' (Finset.insert_nonempty _ _)
    have hρmax_pos : 0 < ρ_max := by
      dsimp only [ρ_max]; rw [Finset.lt_min'_iff]; intro x hx
      simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩
      · exact hρsurf_pos
      · exact hρOs_pos
      · exact hρVsupp_pos
      · positivity
      · positivity
      · positivity
      · positivity
      · positivity
      · linarith
      · positivity
      · linarith [hρo_pos o]
      · exact hρsep_pos o
    refine ⟨ρ_max, closure O_surf, K_ext, hρmax_pos, hOsurf_cl_cpt, hOsurf_cl_sub,
      isCompact_iUnion hKo_cpt, iUnion_mono hKo_sub,
      fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
    have hρ_surf : ρ_base < ρ_surf := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_Os : ρ_base < ρ_Os := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_Vsupp : ρ_base < ρ_Vsupp := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_pt : ρ_base < 4 * δ_pt := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_tube : ρ_base < ρ_tube / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_tube0 : ρ_base < ρ_tube0 / 4 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_eta : ρ_base < η / 2 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_bdy : ρ_base < ε_bdy / 4 := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_rad : ρ_base < 4 * (1 - η_c / 8) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_pi : ρ_base < 1 / (2 * Real.pi) := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by simp [R_all]))
    have hρ_o_lt : ∀ o : r₆.Outlet, ρ_base / 8 < ρ_o o := fun o => by
      have h1 : ρ_base < 8 * ρ_o o := lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨o, rfl⟩))))))))))))
      linarith
    have hρ_sep_lt : ∀ o : r₆.Outlet, ρ_base < ρ_sep_o o := fun o =>
      lt_of_lt_of_le hρ_lt (Finset.min'_le R_all _ (by
        simp only [R_all, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨o, rfl⟩))))))))))))
    obtain ⟨e, S₆, hG, hS₆_W, hS₆_tube, hS₆_twoZone, hS₆_torSub, hS₆_torNorm, hS₆_basis,
      hS₆_torus, ⟨η_col, hηcol_pos, _, hS₆_col⟩, hS₆_base⟩ :=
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
    have hsgn_ne : sgn ≠ 0 := by intro h0; rw [h0, abs_zero] at hsgn; norm_num at hsgn
    -- Key Fact A: `S₆.toThickened.thickening ⊆ Φ '' V_supp`
    have hS₆_Vsupp : S₆.toThickened.thickening ⊆ Φ '' V_supp :=
      hS₆_tube.trans (image_mono ((image_mono (Set.prod_mono Subset.rfl
        (closedBall_subset_closedBall (by linarith)))).trans hρVsupp_sub))
    let _instS : Fintype r₆.surface.sites.sites := r₆.surface.sites.finite.fintype
    -- Key Fact B: Fixed shift `(α₀, ρ₀)` produces `S₆_sh` 100% disjoint from `Φ '' r₆.support`!
    let α₀ : ℝ := 1 / 200
    let ρ₀ : ℝ := Real.sin α₀ / 8
    have hα₀_pos : 0 < α₀ := by norm_num [α₀]
    have hα₀_le : α₀ ≤ 1 / 200 := le_rfl
    have hα₀_200 : |α₀| ≤ 1 / 200 := by rw [abs_of_pos hα₀_pos]
    have hα₀_16 : |α₀| ≤ 1 / 16 := by rw [abs_of_pos hα₀_pos]; norm_num [α₀]
    have hsinα₀_pos : 0 < Real.sin α₀ :=
      Real.sin_pos_of_pos_of_lt_pi hα₀_pos (by dsimp [α₀]; linarith [Real.two_le_pi])
    have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
    have hρ₀_sin4 : ρ₀ ≤ |Real.sin α₀| / 4 := by dsimp [ρ₀]; rw [abs_of_pos hsinα₀_pos]; linarith
    have hρ₀_32 : ρ₀ ≤ 1 / 32 := fplus_rho_le_32 hα₀_16 hρ₀_sin4
    let S₆_sh := S₆.subStage hα₀_200 hρ₀_pos hρ₀_32
    have hS₆sh_disj_r6 : Disjoint S₆_sh.toThickened.thickening (Φ '' r₆.support) := by
      rw [Set.disjoint_left]; rintro y hyS ⟨x, hx_r6, rfl⟩
      have hyV : Φ x ∈ Φ '' V_supp := hS₆_Vsupp (S₆.subStage_thickening_subset hα₀_200 hρ₀_pos hρ₀_32 hyS)
      rcases hyV with ⟨x', hx'_V, hEqx⟩
      have hx'_W : x' ∈ W := by
        rcases hVsupp_half hx'_V with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        rw [congrFun he_eq]; exact (htube_sub0 ⟨hs, ball_subset_ball (by linarith) hw⟩).2
      have hx_eq : x' = x := hΦ_inj hx'_W (hr₆_W hx_r6) hEqx
      have hx_im0 : (e_r.symm x).2.im = 0 := (hVsupp_prop x (hx_eq ▸ hx'_V) hx_r6).1
      rw [S₆_sh.thickening_eq] at hyS
      rcases hyS with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | htor
      · let v' : ClosedD2 := ⟨normalStripBlendMap α₀ ρ₀ p.1.1 p.2.1,
          mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα₀_16 hρ₀_pos hρ₀_32
            (mem_closedBall_zero_iff.mp p.2.2))⟩
        have hv1_ne : v'.1 1 ≠ 0 := fplus_normalStripBlend_y_ne_zero (by rw [abs_of_pos hα₀_pos]; exact hα₀_pos)
          hα₀_16 hρ₀_pos hρ₀_sin4 (mem_closedBall_zero_iff.mp p.2.2)
        obtain ⟨u', hrad, hbeq⟩ := hS₆_base (p.1, v') hp
        have hbe : S₆_sh.baseMap (handleToEuc4 p) = S₆.baseMap (handleToEuc4 (p.1, v')) := by
          change S₆.baseMap (baseStripMap4D α₀ ρ₀ (handleToEuc4 p)) = _
          exact congrArg S₆.baseMap (by simp only [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v'])
        rw [hbe, hbeq] at hEq
        set ztw := TW (handleToEuc4 (u', v'))
        set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
        have hv_eq : (euc4ToEuc2Prod ztw).2 = v'.1 := by
          dsimp [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hv_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1 := by rw [hv_eq]; exact mem_closedBall_zero_iff.mp v'.2
        have hv1_bd : |(euc4ToEuc2Prod ztw).2 1| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod ztw).2 (1 : Fin 2)).trans hv_le
        have hpc2_im : pc.2.im ≠ 0 := fplus_polarCollarMap_im_ne_zero hρ0 hsgn hv1_bd (hv_eq ▸ hv1_ne)
        have hpc2_lt : ‖pc.2‖ < ρ_tube0 :=
          lt_of_le_of_lt (fplus_polarCollarMap_snd_norm_le hρ0 hsgn hv_le) (by linarith)
        have hpc1_pd : pc.1 ∈ r₆.surface.sites.puncturedDisk := by
          by_cases hle : ‖(euc4ToEuc2Prod ztw).1‖ ≤ 1 - η / 2
          · change (p1bStep3_polarCollarMap η ρ_base sgn ztw).1 ∈ _
            rw [p1bStep3_polarCollarMap_eq_inner hle]
            have htw_id : ztw = handleToEuc4 (u', v') := hTW_id _ (by rw [← hTW_norm]; exact hle)
            rw [htw_id]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
            refine ⟨mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp u'.2), ?_⟩
            intro hmem; rcases mem_iUnion₂.mp hmem with ⟨q, hq, zq, hzq, hzq_eq⟩
            have hlt : ‖euc2ToComplex_A9 u'.1 - q.center‖ < q.radius := by
              rw [← hzq_eq]; simp only [ScaledDisk.parametrize, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg q.radius_pos.le]; nlinarith [mem_ball_zero_iff.mp hzq, q.radius_pos]
            have hge := hrad (e.symm ⟨q, hq⟩); rw [Equiv.apply_symm_apply] at hge; linarith
          · exact fplus_polarCollar_outer_mem_puncturedDisk r₆.surface.sites hη0 (by linarith only [hη1]) hρ0 hρ_eta hη_sites
              (lt_of_not_ge hle) (by dsimp [ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp u'.2)
              hv_le
        have hsrc : (r₆.surface.sites.planeInclusion pc.1, pc.2) ∈ e_r.source ∩ r₆.surface.chart ⁻¹' W :=
          htube_sub0 ⟨hU_sub (r₆.surface.sites.plane_mem_surface hpc1_pd), mem_ball_zero_iff.mpr hpc2_lt⟩
        have hx_is : r₆.surface.chart (r₆.surface.sites.planeInclusion pc.1, pc.2) = x :=
          hΦ_inj hsrc.2 (hr₆_W hx_r6) hEq
        have heq_e : x = e_r (r₆.surface.sites.planeInclusion pc.1, pc.2) := by
          rw [← hx_is, congrFun he_eq]
        rw [heq_e, e_r.left_inv hsrc.1] at hx_im0
        exact hpc2_im hx_im0
      · rcases mem_iUnion.mp htor with ⟨j, z, hz, hEq⟩
        rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
        have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
        have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
        have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        have hstrip_mem : torusStripMap α₀ ρ₀ (torusThickMap θ.1 φ.1 v.1) ∈ modelPuncturedTorus4D :=
          torusStripMap_maps_modelPuncturedTorus4D hα₀_16 hρ₀_pos hρ₀_32 ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩
        change S₆.torusMap j (torusStripMap α₀ ρ₀ (torusThickMap θ.1 φ.1 v.1)) = Φ x at hEq
        rw [torusStripMap_on_thick hθ hφ hv] at hstrip_mem hEq
        rcases hstrip_mem with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', -⟩, hEq_st⟩
        have hv_eq : v'.1 = normalStripMap α₀ ρ₀ v.1 := by
          have h1 := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ'.2)
            (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp v'.2)).2.2
          dsimp only at hEq_st; rw [hEq_st] at h1
          have hnv : ‖normalStripMap α₀ ρ₀ v.1‖ ≤ 1 := by
            have := normalStripBlendMap_maps_closedD2 hα₀_16 hρ₀_pos hρ₀_32 (u := 0) hv
            rwa [normalStripBlendMap_eq_strip (by simp)] at this
          have h2 := (torusThickInv_leftInverse ((norm_circlePinchMap (thetaPinchScale ρ₀ v.1) θ.1).trans hθ)
            ((norm_circlePinchMap (phiPinchScale ρ₀ v.1) φ.1).trans hφ) hnv).2.2
          exact h1.symm.trans h2
        let jc : Fin (Fintype.card r₆.surface.sites.sites) := j.cast hG
        have hj_eq : S₆.torusMap j (torusThickMap θ'.1 φ'.1 v'.1) =
            Φ (r₆.surface.chart (Prod.map (r₆.surface.sites.torusInclusion (e jc).1) id
              (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn (torusThickMap θ'.1 φ'.1 v'.1)))) := by
          have hc : jc.cast hG.symm = j := Fin.ext rfl
          rw [← hc]; exact hS₆_torus jc _
        rw [← hEq_st, hj_eq] at hEq
        set tw := p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor sgn (torusThickMap θ'.1 φ'.1 v'.1)
        have htw1 : tw.1 ∈ puncturedTorus := p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hlam1 hq' v'
        have htw2_eq : tw.2 = p1bStep3_normalSign sgn (ρ_tor • euc2ToComplex_A9 v'.1) := by
          dsimp [tw, p1bStep3_oaiTorusPinchedMapSigned]
          rw [p1bStep3_oaiTorusPinchedMap_torusThickMap (mem_sphere_zero_iff_norm.mp θ'.2)
            (mem_sphere_zero_iff_norm.mp φ'.2) (mem_closedBall_zero_iff.mp v'.2)]
          rfl
        have htw2_lt : ‖tw.2‖ < ρ_tube0 := by
          rw [htw2_eq]
          have hns : ‖p1bStep3_normalSign sgn (ρ_tor • euc2ToComplex_A9 v'.1)‖ = ‖ρ_tor • euc2ToComplex_A9 v'.1‖ := by
            have hsq : ‖p1bStep3_normalSign sgn (ρ_tor • euc2ToComplex_A9 v'.1)‖ ^ 2 =
                ‖ρ_tor • euc2ToComplex_A9 v'.1‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                Complex.normSq_apply, Complex.normSq_apply]
              have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
              simp only [p1bStep3_normalSign]
              linear_combination ((ρ_tor • euc2ToComplex_A9 v'.1).im ^ 2) * hs2
            nlinarith [norm_nonneg (p1bStep3_normalSign sgn (ρ_tor • euc2ToComplex_A9 v'.1)),
              norm_nonneg (ρ_tor • euc2ToComplex_A9 v'.1)]
          rw [hns, norm_smul, Real.norm_of_nonneg hρtor_pos.le, LinearIsometryEquiv.norm_map]
          have hv'le : ‖v'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
          dsimp [ρ_tor]; nlinarith
        have htw2_im : tw.2.im ≠ 0 := by
          rw [htw2_eq, hv_eq]
          have hy_ne := fplus_normalStrip_y_ne_zero (by rw [abs_of_pos hα₀_pos]; exact hα₀_pos)
            hα₀_16 hρ₀_pos hρ₀_sin4 hv
          simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          exact mul_ne_zero hsgn_ne (mul_ne_zero hρtor_pos.ne' hy_ne)
        have hsrc : (r₆.surface.sites.torusInclusion (e jc).1 tw.1, tw.2) ∈ e_r.source ∩ r₆.surface.chart ⁻¹' W :=
          htube_sub0 ⟨hU_sub (r₆.surface.sites.torus_mem_surface (e jc).2 _ htw1), mem_ball_zero_iff.mpr htw2_lt⟩
        have hx_is : r₆.surface.chart (r₆.surface.sites.torusInclusion (e jc).1 tw.1, tw.2) = x :=
          hΦ_inj hsrc.2 (hr₆_W hx_r6) hEq
        have heq_e : x = e_r (r₆.surface.sites.torusInclusion (e jc).1 tw.1, tw.2) := by
          rw [← hx_is, congrFun he_eq]
        rw [heq_e, e_r.left_inv hsrc.1] at hx_im0
        exact htw2_im hx_im0
    -- Key Fact C: Reparametrize `C_out o` onto `S₆.basisB j` and restrict to `S₆_sh.basisB j`!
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
        CB.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ K_o (outOf j) ∪ Φ '' O_surf ∧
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
      obtain ⟨CB, hCBrng, hCBop, hCBzone⟩ :=
        hRep (outOf j) ρ_tor hρtor_pos (hρ_o_lt (outOf j))
          hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (by rwa [abs_neg]) hb_match
      have hCB_col : ∀ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ < 1 →
          let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p))
          (TorusFactor.second.outletCoordinates w_pol).1 ∈ puncturedTorus ∧
          ρ_tor < ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ < ρ_tube ∧
          ‖(TorusFactor.second.outletCoordinates w_pol).2‖ ≤ 2 * ρ_Os := by
        intro p hge hplt
        dsimp only
        set w_pol := p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p))
        set u_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).1
        set v_t := (euc4ToEuc2Prod (TW_next (handleToEuc4 p))).2
        have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by rw [hTWn_norm]; simpa [handleToEuc4] using hge
        have hu_lt : ‖u_t‖ < 1 := by rw [hTWn_norm]; simpa [handleToEuc4] using hplt
        have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
          simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
        have hv0 : |v_t 0| ≤ 3 / 2 := by
          dsimp [v_t]; rw [hTWn_snd]
          linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (0 : Fin 2)).trans hp2_le]
        have hv1 : |v_t 1| ≤ 3 / 2 := by
          dsimp [v_t]; rw [hTWn_snd]
          linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 (1 : Fin 2)).trans hp2_le]
        have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp [ρ_tor]; linarith
        have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt.le hv0 hv1 .second
        have hexit := p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (by rwa [abs_neg])
          hρtor_rad hu_lo hu_lt hv1 .second
        have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (euc2ProdToEuc4 (u_t, v_t)) := by
          simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
        rw [hw_eq]
        refine ⟨hδpt .second _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith)),
          hexit, by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith,
          by have h1 := hout.2.2.1; dsimp [ρ_tor] at h1; linarith⟩
      refine ⟨CB, hCBrng, hCBop, ?_, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone p hplt with hKo_mem | ⟨hge, hEq⟩
        · exact Or.inl hKo_mem
        · obtain ⟨ht_mem, _, _, hleOs⟩ := hCB_col p hge hplt
          rw [hEq, hOutChart_eq j]
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
          exact Or.inr ⟨_, hρOs_sub ⟨(r₆.surface.sites.torusInclusion (e (j.cast hG)).1
            (TorusFactor.second.outletCoordinates _).1, (TorusFactor.second.outletCoordinates _).2),
            ⟨Or.inr (mem_iUnion₂.mpr ⟨(e (j.cast hG)).1, (e (j.cast hG)).2, _, ht_mem, rfl⟩),
             mem_closedBall_zero_iff.mpr hleOs⟩, rfl⟩, rfl⟩
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hSmem
        have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        rcases hCBzone p hplt with hKo_mem | ⟨hge, hEq⟩
        · have hsub_sep :
              Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base))) ⊆
                Φ '' (r₆.surface.chart '' (r₆.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_o (outOf j)))) :=
            image_mono (image_mono (Set.prod_mono Subset.rfl
              (closedBall_subset_closedBall (by linarith only [hρ_sep_lt (outOf j)]))))
          exact Set.disjoint_left.mp (hKo_disj (outOf j)) hKo_mem (hsub_sep (hS₆_tube hSmem))
        · obtain ⟨ht_mem, hexit, hz_lt, _⟩ := hCB_col p hge hplt
          rw [hEq, hOutChart_eq j] at hSmem
          simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq] at hSmem
          have hle_tor := hS₆_torNorm (j.cast hG)
            (TorusFactor.second.outletCoordinates (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p)))).1
            (TorusFactor.second.outletCoordinates (p1bStep3_polarCollarMap η_c ρ_tor (-sgn) (TW_next (handleToEuc4 p)))).2
            ht_mem hSmem hz_lt
          dsimp [ρ_tor] at hexit
          linarith
    choose C_B hCB_rng hCB_op hCB_zone hCB_disj using hC_B_ex
    have hαB₀ : |-Real.arcsin (8 * α₀)| ≤ 1 / 16 := by
      rw [abs_neg]; exact (abs_arcsin_eight_mul_le hα₀_200).1
    let C_B_sh : ∀ j : Fin S₆_sh.toThickened.genus, SmoothCap4D (S₆_sh.toThickened.basisB j) :=
      fun j => (C_B j).subCap hαB₀ hρ₀_pos hρ₀_32
    have hCBsh_rng_sub : ∀ j, Set.range (C_B_sh j).disc.framing ⊆ Set.range (C_B j).disc.framing := by
      intro j; rintro _ ⟨p, rfl⟩
      let v' : ClosedD2 := ⟨WithLp.toLp 2 ![ρ₀ * p.2.1 0, Real.sin (-Real.arcsin (8 * α₀)) + ρ₀ * p.2.1 1],
        mem_closedBall_zero_iff.mpr (by
          have := normalStripBlendMap_maps_closedD2 hαB₀ hρ₀_pos hρ₀_32
            (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
          rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this)⟩
      exact ⟨(p.1, v'), rfl⟩
    have hCBsh_open_sub : ∀ j,
        (C_B_sh j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      intro j; rintro _ ⟨p, hp, rfl⟩
      let v' : ClosedD2 := ⟨WithLp.toLp 2 ![ρ₀ * p.2.1 0, Real.sin (-Real.arcsin (8 * α₀)) + ρ₀ * p.2.1 1],
        mem_closedBall_zero_iff.mpr (by
          have := normalStripBlendMap_maps_closedD2 hαB₀ hρ₀_pos hρ₀_32
            (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
          rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this)⟩
      exact ⟨(p.1, v'), hp, rfl⟩
    have hCBsh_disj_S : ∀ j,
        Disjoint ((C_B_sh j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S₆_sh.toThickened.thickening := fun j =>
      (hCB_disj j).mono (hCBsh_open_sub j) (S₆.subStage_thickening_subset hα₀_200 hρ₀_pos hρ₀_32)
    have hCBsh_disj_r6 : ∀ j, Disjoint (Set.range (C_B_sh j).disc.framing) (Φ '' r₆.support) := by
      intro j; rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp (hOut_disj (outOf j)) (hCB_op j (hCBsh_open_sub j ⟨p, hp, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        rw [(C_B_sh j).disc.agrees_boundary q]
        have hmem_sh : (S₆_sh.toThickened.basisB j).map q ∈ S₆_sh.toThickened.thickening := by
          rw [S₆_sh.thickening_eq]
          exact Or.inr (mem_iUnion.mpr ⟨j, (S₆_sh.basisB_subset_bdry j ⟨q, rfl⟩).1⟩)
        exact Set.disjoint_left.mp hS₆sh_disj_r6 hmem_sh
    -- Key Fact D: Contract `S₆_sh` along `C_B_sh` inside open `V_amb_sh := (Φ '' O_surf) \ (Φ '' r₆.support)`!
    have hΦOsurf_open : IsOpen (Φ '' O_surf) := by
      have hEq : Φ '' O_surf = (Φ ∘ complexTwoToEuc4CLE_A8.symm) '' (complexTwoToEuc4CLE_A8 '' O_surf) := by
        rw [Set.image_comp]; ext y; simp
      rw [hEq]
      refine isOpen_image_of_contMDiffOn_bijective_fderiv
        (complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ hWo)
        (hΦ_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn fun z hz => by
          rcases hz with ⟨w, hw, rfl⟩; simpa using hw)
        (fun z hz => by
          rcases hz with ⟨w, hw, rfl⟩
          have hw_eq : complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 w) = w :=
            complexTwoToEuc4CLE_A8.symm_apply_apply w
          have hcd1 : ContDiffAt ℝ ∞ (chartAt Euc4 (Φ w) ∘ Φ) w :=
            contMDiffAt_iff_contDiffAt.mp
              (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                ((chartAt Euc4 (Φ w)).open_source.mem_nhds (mem_chart_source Euc4 _))).comp w
                (hΦ_cd.contMDiffAt (hWo.mem_nhds hw)))
          change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ (complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 w))) ∘ Φ) ∘
            complexTwoToEuc4CLE_A8.symm) (complexTwoToEuc4CLE_A8 w))
          rw [fderiv_comp _ (by rw [hw_eq]; exact hcd1.differentiableAt (by simp))
            complexTwoToEuc4CLE_A8.symm.differentiableAt, hw_eq, ContinuousLinearEquiv.fderiv]
          exact (hΦ_bij w hw).comp complexTwoToEuc4CLE_A8.symm.bijective)
        (complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ hOsurf_o)
        (image_mono (subset_closure.trans (hOsurf_cl_sub.trans hUbox_W)))
    let V_amb_sh : Set M := (Φ '' O_surf) \ (Φ '' r₆.support)
    have hVamb_open : IsOpen V_amb_sh := hΦOsurf_open.sdiff hΦ_r6_cl
    have hVamb_K : Disjoint V_amb_sh K :=
      hW_K.mono_left (sdiff_subset.trans (image_mono (subset_closure.trans (hOsurf_cl_sub.trans hUbox_W))))
    have hVamb_tor : ∀ j : Fin S₆_sh.toThickened.genus, S₆_sh.torusMap j '' modelPuncturedTorus4D ⊆ V_amb_sh := fun j y hy => by
      have hy_sh : y ∈ S₆_sh.toThickened.thickening := by
        rw [S₆_sh.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)
      have hy_S : y ∈ S₆.torusMap j '' modelPuncturedTorus4D := by
        rcases hy with ⟨z, hz, rfl⟩
        exact ⟨torusStripMap α₀ ρ₀ z, torusStripMap_maps_modelPuncturedTorus4D hα₀_16 hρ₀_pos hρ₀_32 ⟨z, hz, rfl⟩, rfl⟩
      rcases hS₆_torSub j hy_S with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
      refine ⟨⟨_, hρOs_sub ⟨(s, w), ⟨Or.inr hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩, rfl⟩,
        Set.disjoint_left.mp hS₆sh_disj_r6 hy_sh⟩
    obtain ⟨C_sh, r_col, hrcol_lt, hCsh_agree, hCsh_rng, hCsh_open⟩ :=
      asymmetricContractSurfaceStageB S₆_sh C_B_sh hCBsh_disj_S V_amb_sh hVamb_open hVamb_tor hVamb_K
    have hCsh_disj_r6 : Disjoint (Set.range C_sh.disc.framing) (Φ '' r₆.support) :=
      (Disjoint.union_left (Disjoint.union_left hS₆sh_disj_r6
        (disjoint_iUnion_left.mpr hCBsh_disj_r6)) disjoint_sdiff_self_left).mono_left hCsh_rng
    -- Verify `Disjoint (openInt C_sh) (Set.range b.map)` so we can apply `fplus_glue_detourCap_4band`!
    have hΦOsurf_disj_b : Disjoint (Φ '' closure O_surf) (Set.range b.map) := by
      rw [Set.disjoint_left]; rintro _ ⟨x, hxO, rfl⟩ ⟨q, hEq⟩
      rw [hb_eq q] at hEq
      set ztw := TW (handleToEuc4 q.1)
      set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
      have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn (by linarith)
        (u := (euc4ToEuc2Prod ztw).1) (v := (euc4ToEuc2Prod ztw).2)
        (by dsimp [ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.1.2)
        (by dsimp [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
      have hu1 : ‖(euc4ToEuc2Prod ztw).1‖ = 1 := by
        dsimp [ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp q.2
      have hpc_eq : pc = p1bStep3_polarCollarMap η ρ_base sgn (euc2ProdToEuc4 ((euc4ToEuc2Prod ztw).1, (euc4ToEuc2Prod ztw).2)) := by
        simp [pc, euc2ProdToEuc4_euc4ToEuc2Prod]
      have h1 : |‖pc.1‖ - 1| ≤ ρ_base := by rw [hpc_eq]; exact hbd.2.2 hu1
      have h2 : ‖pc.2‖ ≤ 2 * ρ_base := by rw [hpc_eq]; exact hbd.2.1
      have hrad1 : ‖(radialDirection pc.1).val‖ = 1 := unitSphere.unit _
      have hdist1 : dist pc.1 (radialDirection pc.1).val = |‖pc.1‖ - 1| := by
        rw [dist_eq_norm]
        have hsub : pc.1 - (radialDirection pc.1).val = (‖pc.1‖ - 1) • (radialDirection pc.1).val := by
          rw [sub_smul, one_smul, scale_radialDirection pc.1]
        rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
      have hpc_mem := hεbdy_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection pc.1).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, hdist1, dist_zero_right]; exact max_lt (by linarith) (by linarith)⟩)
      have hxEq := hΦ_inj (hUbox_W (hOsurf_cl_sub hxO)) hpc_mem.2.1 hEq.symm
      exact hpc_mem.2.2 (hxEq ▸ hxO)
    have hS₆sh_sdiff_disj_b :
        Disjoint (S₆_sh.toThickened.thickening \ Set.range (b.subDisc hα₀_16 hρ₀_pos hρ₀_32).map)
          (Set.range b.map) := by
      rw [Set.disjoint_left]; rintro y ⟨hy_sh, hy_nb⟩ ⟨q_att, hqb⟩
      rw [S₆_sh.thickening_eq] at hy_sh
      rcases hy_sh with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | htor
      · let v' : ClosedD2 := ⟨normalStripBlendMap α₀ ρ₀ p.1.1 p.2.1,
          mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα₀_16 hρ₀_pos hρ₀_32
            (mem_closedBall_zero_iff.mp p.2.2))⟩
        have hEq_b : S₆.baseMap (handleToEuc4 (p.1, v')) = S₆.baseMap (handleToEuc4 q_att.1) := by
          have h1 : S₆_sh.baseMap (handleToEuc4 p) = S₆.baseMap (handleToEuc4 (p.1, v')) := by
            change S₆.baseMap (baseStripMap4D α₀ ρ₀ (handleToEuc4 p)) = _
            exact congrArg S₆.baseMap (by simp only [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v'])
          exact h1.symm.trans (hqb.symm.trans (S₆.agrees_b q_att).symm)
        have hq_punc : q_att.1 ∈ puncturedDiscBase S₆.toThickened.genus S₆.genus_pos :=
          outerAnnulus_subset_puncturedDiscBase _ S₆.genus_pos
            (by change (1 / 4 : ℝ) ≤ ‖(q_att.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q_att.2]; norm_num)
        have hzEq := S₆.injOn_base ⟨(p.1, v'), hp, rfl⟩ ⟨q_att.1, hq_punc, rfl⟩ hEq_b
        have huEq : (p.1 : Euc2) = q_att.1.1 := by
          simpa [handleToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hzEq
        have hp_sph : (p.1 : Euc2) ∈ Metric.sphere (0 : Euc2) 1 := by rw [huEq]; exact q_att.2
        exact hy_nb ⟨⟨p, hp_sph⟩, (S₆_sh.agrees_b ⟨p, hp_sph⟩).symm⟩
      · rcases mem_iUnion.mp htor with ⟨j, z, hz, rfl⟩
        have hmem_tor : S₆_sh.torusMap j z ∈ S₆.torusMap j '' modelPuncturedTorus4D :=
          ⟨torusStripMap α₀ ρ₀ z, torusStripMap_maps_modelPuncturedTorus4D hα₀_16 hρ₀_pos hρ₀_32 ⟨z, hz, rfl⟩, rfl⟩
        have hq_punc : q_att.1 ∈ puncturedDiscBase S₆.toThickened.genus S₆.genus_pos :=
          outerAnnulus_subset_puncturedDiscBase _ S₆.genus_pos
            (by change (1 / 4 : ℝ) ≤ ‖(q_att.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q_att.2]; norm_num)
        have hmem_base : S₆_sh.torusMap j z ∈ S₆.baseMap '' (handleToEuc4 '' puncturedDiscBase S₆.toThickened.genus S₆.genus_pos) :=
          ⟨handleToEuc4 q_att.1, ⟨q_att.1, hq_punc, rfl⟩, (S₆.agrees_b q_att).trans hqb⟩
        have hinter : S₆_sh.torusMap j z ∈ S₆.baseMap '' (handleToEuc4 '' punctureSeam S₆.toThickened.genus j) := by
          rw [← S₆.base_inter_torus j]; exact ⟨hmem_base, hmem_tor⟩
        rcases hinter with ⟨_, ⟨p_s, hp_s, rfl⟩, hEq_s⟩
        have hzEq := S₆.injOn_base ⟨p_s, punctureSeam_subset_puncturedDiscBase S₆.genus_pos j hp_s, rfl⟩
          ⟨q_att.1, hq_punc, rfl⟩ (hEq_s.trans (hqb.symm.trans (S₆.agrees_b q_att).symm))
        have huEq : (p_s.1 : Euc2) = q_att.1.1 := by
          simpa [handleToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hzEq
        have hlt := punctureBall_norm_lt_quarter S₆.genus_pos j (le_of_eq hp_s)
        rw [huEq, mem_sphere_zero_iff_norm.mp q_att.2] at hlt; norm_num at hlt
    have hCsh_open_disj_b : Disjoint (C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
      refine Disjoint.mono_left hCsh_open (Disjoint.union_left (Disjoint.union_left hS₆sh_sdiff_disj_b ?_) ?_)
      · refine disjoint_iUnion_left.mpr fun j => ?_
        have hsub : (C_B_sh j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            K_o (outOf j) ∪ Φ '' closure O_surf :=
          (hCBsh_open_sub j).trans ((hCB_zone j).trans (union_subset_union_right _ (image_mono subset_closure)))
        have hb_S6 : Set.range b.map ⊆ S₆.toThickened.thickening := by
          rintro _ ⟨q, rfl⟩; rw [← S₆.agrees_b q, S₆.thickening_eq]
          exact Or.inl ⟨handleToEuc4 q.1, ⟨q.1, outerAnnulus_subset_puncturedDiscBase _ S₆.genus_pos
            (by change (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num), rfl⟩, rfl⟩
        have hKo_b : Disjoint (K_o (outOf j)) (Set.range b.map) :=
          (hKo_disj (outOf j)).mono_right (hb_S6.trans (hS₆_tube.trans (image_mono (image_mono
            (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ_sep_lt (outOf j)])))))))
        exact (Disjoint.union_left hKo_b hΦOsurf_disj_b).mono_left hsub
      · exact hΦOsurf_disj_b.mono_left (sdiff_subset.trans (image_mono subset_closure))
    -- Key Fact E: Glue `C_sh` onto `S₆.baseMap` via 4-band detour collar!
    let r₀ : ℝ := max (max r_col (1 - η_col)) (max (1 - η / 8) (3 / 4))
    have hr₀_lo : 3 / 4 ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
    have hr₀_lt : r₀ < 1 := max_lt (max_lt hrcol_lt (by linarith)) (max_lt (by linarith) (by norm_num))
    have hr₀_rcol : r_col ≤ r₀ := (le_max_left _ _).trans (le_max_left _ _)
    have hr₀_ηcol : 1 - η_col ≤ r₀ := (le_max_right _ _).trans (le_max_left _ _)
    have hr₀_η8 : 1 - η / 8 ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨C_fin, hBranch1, hBranch2⟩ :=
      fplus_glue_detourCap_4band S₆ hα₀_pos hα₀_le hρ₀_pos le_rfl hα₀_16 hα₀_200 hρ₀_32 C_sh
        hr₀_lo hr₀_lt (fun p hp => hCsh_agree p (hr₀_rcol.trans hp)) hCsh_open_disj_b
    -- Helper: two-zone decomposition of `S₆_sh.toThickened.thickening \ range S₆_sh.b.map`!
    have hS₆sh_open_zone : ∀ y ∈ S₆_sh.toThickened.thickening \ Set.range (b.subDisc hα₀_16 hρ₀_pos hρ₀_32).map,
        y ∈ Φ '' closure O_surf ∨
        ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
          y = Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p)))) := by
      intro y ⟨hy_sh, hy_nb⟩
      rcases hS₆_twoZone y (S₆.subStage_thickening_subset hα₀_200 hρ₀_pos hρ₀_32 hy_sh) with hIn | ⟨p, hge, hEq⟩
      · rcases hIn with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
        exact Or.inl ⟨_, subset_closure (hρOs_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩), rfl⟩
      · have hplt : ‖(p.1 : Euc2)‖ < 1 := by
          by_contra hnot; push Not at hnot
          have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) hnot
          exact Set.disjoint_left.mp hS₆sh_sdiff_disj_b ⟨hy_sh, hy_nb⟩
            ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (hb_eq _).trans hEq.symm⟩
        exact Or.inr ⟨p, hge, hplt, hEq⟩
    refine ⟨C_fin, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      rw [← S₆.agrees_b p]
      exact hS₆_W (by
        rw [S₆.thickening_eq]
        exact Or.inl ⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase _ S₆.genus_pos
          (by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩, rfl⟩)
    · rintro _ ⟨p, rfl⟩
      exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
    · rintro _ ⟨p, rfl⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < r₀ + (1 - r₀) / 32
      · obtain ⟨q, -, hEq⟩ := hBranch1 p hlt
        rw [hEq]
        rcases hCsh_rng ⟨q, rfl⟩ with (hTh | hCB) | hV
        · rcases hS₆_twoZone _ (S₆.subStage_thickening_subset hα₀_200 hρ₀_pos hρ₀_32 hTh) with hIn | ⟨q', hge, hEq'⟩
          · rcases hIn with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, hEq_in⟩
            rw [← hEq_in]
            exact Or.inl ⟨_, subset_closure (hρOs_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρ_Os]) hw⟩, rfl⟩), rfl⟩
          · exact Or.inr (Or.inr ⟨q', hge, hEq'⟩)
        · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
          exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf j, hCB_rng j (hCBsh_rng_sub j hj)⟩))
        · exact Or.inl (image_mono subset_closure hV.1)
      · obtain ⟨v', -, hEq⟩ := hBranch2 p (not_lt.mp hlt)
        have hp_ge : 1 - η_col ≤ ‖(p.1 : Euc2)‖ := by linarith only [not_lt.mp hlt, hr₀_ηcol, hr₀_lt]
        refine Or.inr (Or.inr ⟨(p.1, v'), by linarith only [not_lt.mp hlt, hr₀_η8, hr₀_lt], ?_⟩)
        rw [hEq, hS₆_col (p.1, v') hp_ge]; rfl
    · rintro _ ⟨p, hp, rfl⟩
      have hplt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      by_cases hlt : ‖(p.1 : Euc2)‖ < r₀ + (1 - r₀) / 32
      · obtain ⟨q, hq1, hEq⟩ := hBranch1 p hlt
        rw [hEq]
        have hq_open : (q.1 : Euc2) ∈ OpenD2 := by rw [hq1]; exact hp
        rcases hCsh_open ⟨q, hq_open, rfl⟩ with (hTh | hCB) | hV
        · rcases hS₆sh_open_zone _ hTh with hK | ⟨q', hge, hlt', hEq'⟩
          · exact Or.inl hK
          · exact Or.inr (Or.inr ⟨q', hge, hlt', hEq'⟩)
        · rcases mem_iUnion.mp hCB with ⟨j, hj⟩
          rcases hCB_zone j (hCBsh_open_sub j hj) with hKo | hO
          · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨outOf j, hKo⟩))
          · exact Or.inl (image_mono subset_closure hO)
        · exact Or.inl (image_mono subset_closure hV.1)
      · obtain ⟨v', -, hEq⟩ := hBranch2 p (not_lt.mp hlt)
        have hp_ge : 1 - η_col ≤ ‖(p.1 : Euc2)‖ := by linarith only [not_lt.mp hlt, hr₀_ηcol, hr₀_lt]
        refine Or.inr (Or.inr ⟨(p.1, v'), by linarith only [not_lt.mp hlt, hr₀_η8, hr₀_lt], hplt, ?_⟩)
        rw [hEq, hS₆_col (p.1, v') hp_ge]; rfl
    · intro α ρ hα0 hα hρs0 hρs
      have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
      have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
      refine ⟨?_, fun h1 => by omega⟩
      have hcarrier_sub : ∀ {b' : FramedDiskBoundary M K} (D' : SmoothCap4D b'),
          SmoothModelGrope4D.carrier (h := 0) D' = Set.range D'.disc.framing := fun D' => by
        change Set.range _ ∪ Set.range _ = _
        exact union_eq_right.mpr (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, D'.disc.agrees_boundary p⟩)
      change Disjoint (SmoothModelGrope4D.carrier (h := 0) (C_fin.subCap hα16 hρs0 hρ32)) _
      rw [hcarrier_sub, hT_supp_eq, Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hx_r6
      let v_sub : ClosedD2 := ⟨WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1],
        mem_closedBall_zero_iff.mpr (by
          have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
            (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
          rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this)⟩
      have hv1_ne : v_sub.1 1 ≠ 0 := by
        simpa [v_sub] using fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
      have hsub_eq : (C_fin.subCap hα16 hρs0 hρ32).disc.framing p = C_fin.disc.framing (p.1, v_sub) := by
        rw [← (C_fin.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C_fin.disc.extMap_eq (p.1, v_sub)]; rfl
      rw [hsub_eq] at hx_r6
      by_cases hlt : ‖(p.1 : Euc2)‖ < r₀ + (1 - r₀) / 32
      · obtain ⟨q, -, hEq⟩ := hBranch1 (p.1, v_sub) hlt
        rw [hEq] at hx_r6
        exact Set.disjoint_left.mp hCsh_disj_r6 ⟨q, rfl⟩ hx_r6
      · obtain ⟨v', hv'_ne, hEq⟩ := hBranch2 (p.1, v_sub) (not_lt.mp hlt)
        have hv'ne0 : v'.1 ≠ 0 := hv'_ne hv1_ne
        have hp_ge : 1 - η_col ≤ ‖(p.1 : Euc2)‖ := by linarith only [not_lt.mp hlt, hr₀_ηcol, hr₀_lt]
        have hcol_eq : C_fin.disc.framing (p.1, v_sub) =
            Φ (r₆.surface.attachingBoundary.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (p.1, v'))))) :=
          hEq.trans (hS₆_col (p.1, v') hp_ge)
        rw [hcol_eq] at hx_r6
        rcases hx_r6 with ⟨x, hx_mem, hEqx⟩
        set ztw := TW (handleToEuc4 (p.1, v'))
        set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
        have hv_eq : (euc4ToEuc2Prod ztw).2 = v'.1 := by
          dsimp [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hv_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1 := by rw [hv_eq]; exact mem_closedBall_zero_iff.mp v'.2
        have hpc2_ne : pc.2 ≠ 0 := fplus_polarCollarMap_snd_ne_zero hρ0 hsgn hv_le (hv_eq ▸ hv'ne0)
        have hpc2_le : ‖pc.2‖ ≤ 2 * ρ_base := fplus_polarCollarMap_snd_norm_le hρ0 hsgn hv_le
        have hpc1_pd : pc.1 ∈ r₆.surface.sites.puncturedDisk :=
          fplus_polarCollar_outer_mem_puncturedDisk r₆.surface.sites hη0 (by linarith only [hη1]) hρ0 hρ_eta hη_sites
            (by dsimp [ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [not_lt.mp hlt, hr₀_η8, hr₀_lt, hη0])
            (by dsimp [ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.1.2)
            hv_le
        have hsrc : (r₆.surface.sites.planeInclusion pc.1, pc.2) ∈ e_r.source ∩ r₆.surface.chart ⁻¹' W :=
          htube_sub0 ⟨hU_sub (r₆.surface.sites.plane_mem_surface hpc1_pd),
            mem_ball_zero_iff.mpr (by change ‖pc.2‖ < ρ_tube0; linarith only [hpc2_le, hρ_tube0, hρ0])⟩
        have hx_is : r₆.surface.chart (r₆.surface.sites.planeInclusion pc.1, pc.2) = x :=
          hΦ_inj hsrc.2 (hr₆_W hx_mem) hEqx.symm
        have hx_V : x ∈ V_supp := by
          rw [← hx_is]
          exact hρVsupp_sub ⟨(r₆.surface.sites.planeInclusion pc.1, pc.2),
            ⟨r₆.surface.sites.plane_mem_surface hpc1_pd,
             mem_closedBall_zero_iff.mpr (by change ‖pc.2‖ ≤ 2 * ρ_Vsupp; linarith only [hpc2_le, hρ_Vsupp])⟩, rfl⟩
        have heq_e : x = e_r (r₆.surface.sites.planeInclusion pc.1, pc.2) := by
          rw [← hx_is, congrFun he_eq]
        rcases (hVsupp_prop x hx_V hx_mem).2 with h0 | ⟨q, hq, θ, htor⟩
        · rw [heq_e, e_r.left_inv hsrc.1] at h0; exact hpc2_ne h0
        · rw [heq_e, e_r.left_inv hsrc.1] at htor
          exact fplus_planeInclusion_ne_coordinateCircle hq hpc1_pd .first θ htor
  · exact fplus_noSites_stage6_coreAvoid r₆ h₆ (Set.not_nonempty_iff_eq_empty.mp hne) h₆_sub
      hWo hΦ_cd hΦ_bij hΦ_inj hr₆_W hW_K hUbox_o hUbox_W hUbox_sub _ _

end Stage6OuterCoreAvoid

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_stage6_realNormal_nbhd_full
#print axioms Poincare4DModern.Core.fplus_glue_detourCap_4band
#print axioms Poincare4DModern.Core.fplus_lift_oaiStage6_outer_coreAvoid
