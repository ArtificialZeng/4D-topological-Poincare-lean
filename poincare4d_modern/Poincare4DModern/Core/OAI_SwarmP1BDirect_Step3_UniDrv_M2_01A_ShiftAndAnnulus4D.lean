import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_01A_ShiftAndContract4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6OuterContract4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03A_Stage6ShiftLift4D

/-!
# Pillar 1B Direct V2 Step 3A — Mode-II Core-Avoiding Stage-6 Foundations (Part 1A)
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_01A_ShiftAndAnnulus4D`)

Provides three clean, self-contained geometric building blocks for the unconditional immersed-cap
Stage-6 Mode-II core-avoiding lift (`OAI_SwarmP1BDirect_Step3_UniDrv_M2_01B_Stage6CoreAvoid4D`):
1. **`p1bStep3_uniDrv_stage6_realNonneg_nbhd`**: strengthens `p1bStep3_sub1E_stage6_realNormal_nbhd`
   by certifying BOTH `(e_r.symm y).2.im = 0` AND `0 ≤ (e_r.symm y).2.re` for every
   `y ∈ V_supp ∩ r₆.support` around `r₆.surface.image` (holding for arbitrary `.first`-cap twists!).
2. **`p1bStep3_uniDrv_outletCap_shiftIm`**: shifts ANY immersed external `SmoothCap4D b_orig`
   matching `Φ ∘ (r₆.outletCircle o).chart` near `attachingCircle` (with open interior avoiding
   `Φ '' r₆.support`) by `+ Complex.I * s` on a thin outer collar, producing `C_sh : SmoothCap4D b_sh`
   whose **ENTIRE `range C_sh.disc.framing` is 100% disjoint from `Φ '' r₆.support`**!
3. **`p1bStep3_uniDrv_bridgeMap`** & **`p1bStep3_uniDrv_bridgeMap_props`**: explicit smooth
   annulus map on `r_a ≤ ‖u‖ ≤ 1` (`r_a = 1 - 3 * η / 4`, `r_b = 1 - 5 * η / 8`, `r_c = 1 - η / 2`)
   matching `(r_a • pc_in.1, pc_in.2 + i * s)` on `[r_a, r_a + η / 32]` and
   `p1bStep3_polarCollarMap η ρ sgn (TW z)` on `[r_c, 1]`, with proved `ContDiffOn`,
   `Bijective fderiv`, `InjOn`, and nonvanishing `w ≠ 0` under BOTH `subCap` and
   `rotNegPiDivTwo.subCap`!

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

/-! ## Section 1 — Stage-6 Real-Nonnegative Normal Neighborhood -/

section Stage6RealNonneg

private lemma uniDrv_noSites_image_eq (S : FramedSurface) (hempty : S.sites.sites = ∅) :
    S.image = S.attachingBoundary.chart '' (closedUnitDisk ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    rcases S.sites.mem_surface_iff.mp hx with ⟨z, hz, rfl⟩ | ⟨p, hp, _, _, _⟩
    · exact ⟨(z, 0), ⟨hz.1, rfl⟩, rfl⟩
    · rw [hempty] at hp; exact hp.elim
  · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hz_pd : z ∈ S.sites.puncturedDisk := ⟨hz, by
      rw [HandleSites.puncturedPlane, S.sites.remainingPlane_iff]; intro p hp; rw [hempty] at hp; exact hp.elim⟩
    exact ⟨S.sites.planeInclusion z, S.sites.plane_mem_surface hz_pd, rfl⟩

/-- **Stage-6 Real-Nonnegative Normal Neighborhood**: around `r₆.surface.image` of ANY
`r₆ : TowerStage .partiallyCapped` (arbitrary `.first`-cap twists `k ∈ ℤ`!), every point
`y ∈ V_supp ∩ r₆.support` satisfies BOTH `(e_r.symm y).2.im = 0` AND `0 ≤ (e_r.symm y).2.re`
in the global surface tube chart `e_r`. -/
lemma p1bStep3_uniDrv_stage6_realNonneg_nbhd (r₆ : TowerStage .partiallyCapped)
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
      (∀ y ∈ V_supp, y ∈ r₆.support → (e_r.symm y).2.im = 0 ∧ 0 ≤ (e_r.symm y).2.re) := by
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
          y ∈ W_half ∧ (e_r.symm y).2.im = 0 ∧ 0 ≤ (e_r.symm y).2.re := by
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
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
        rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
      refine ⟨⟨(r₆.cap p.1).sites.planeInclusion z, (r₆.cap p.1).sites.plane_mem_surface hz_pd, rfl⟩, ?_⟩
      rintro ⟨u, hu, hEq⟩
      rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
      have hu_pd : u.1 ∈ (r₆.cap p.1).sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hu1.le, by
        rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
        rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩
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
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
            rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
        · rintro ⟨z, w⟩ ⟨hz, hw⟩
          have hw0 : w = 0 := hw; subst hw0
          have hz_le : ‖z‖ ≤ 1 := (mem_closedBall_zero_iff.mp hz).trans (by linarith)
          exact ⟨(r₆.cap p.1).sites.plane_mem_surface ⟨mem_closedUnitDisk_iff.mpr hz_le, by
            rw [HandleSites.puncturedPlane, (r₆.cap p.1).sites.remainingPlane_iff]; intro q hq
            rw [r₆.capsHaveNoSites rfl p.1 p.2] at hq; exact hq.elim⟩, rfl⟩
      exact ((isCompact_closedBall (0 : ℂ) (1 - δ)).prod isCompact_singleton).image_of_continuousOn hcont
    have hKin_disj : Disjoint K_in r₆.surface.image :=
      (r₆.disjointFromSurface rfl p.1 p.2).symm.mono_left hKin_sub_int
    refine ⟨K_in, hKin_cpt, hKin_disj, fun y hy hy_nK => ?_⟩
    rw [uniDrv_noSites_image_eq (r₆.cap p.1) (r₆.capsHaveNoSites rfl p.1 p.2)] at hy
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
    refine ⟨⟨_, hpt_mem, hEq_er.symm⟩, ?_, ?_⟩
    · rw [hEq_er, e_r.left_inv hpt_src]; simp
    · rw [hEq_er, e_r.left_inv hpt_src]
      simp [TorusFactor.signedDistance]; linarith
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
    rw [heq_e, e_r.left_inv hmem_src]; simp
  · rcases mem_iUnion₂.mp hyC with ⟨p, hp, hyp⟩
    have hnot : y ∉ K_in ⟨p, hp⟩ := fun h => hy.2 (mem_iUnion.mpr ⟨⟨p, hp⟩, h⟩)
    exact (hKin_prop ⟨p, hp⟩ y hyp hnot).2

end Stage6RealNonneg

/-! ## Section 2 — Immersed External Outlet Cap `+i * s` Collar Shift -/

section OutletCapShiftIm

set_option maxHeartbeats 2000000 in
/-- **3-Zone `+i * s` Collar Shift of an Immersed External Cap (`p1bStep3_uniDrv_outletCap_shiftIm`)**:
Given ANY immersed `C : SmoothCap4D b_orig` matching `Φ ∘ (r₆.outletCircle o).chart` near
`attachingCircle` with open interior avoiding `Φ '' r₆.support`, for every sufficiently small
`s > 0`, shifts `C` on a thin outer collar into a genuine `SmoothCap4D b_sh` matching
`fun q => Φ ((r₆.outletCircle o).chart (q.1, q.2 + Complex.I * s))` near `attachingCircle`, whose:
- **ENTIRE `range C_sh.disc.framing` is 100% disjoint from `Φ '' r₆.support`**,
- `range C_sh.disc.framing ⊆ range C.disc.framing ∪ Φ '' V_col`,
- `C_sh.openInt ⊆ C.openInt ∪ Φ '' V_col`! -/
theorem p1bStep3_uniDrv_outletCap_shiftIm
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (o : r₆.Outlet)
    {W V_col : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W) (hW_K : Disjoint (Φ '' W) K)
    (hVcol_o : IsOpen V_col) (hVcol_W : V_col ⊆ W)
    (hBout_Vcol : (r₆.outletCircle o).support ⊆ V_col)
    {e_r : OpenPartialHomeomorph (r₆.surface.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r₆.surface.sites.ambientSurface} {ρ_tube : ℝ} {V_supp : Set complexTwoSpace}
    (he_eq : ⇑e_r = r₆.surface.chart) (hU_sub : r₆.surface.sites.surface ⊆ U_surf)
    (hρtube_pos : 0 < ρ_tube)
    (htube_sub : U_surf ×ˢ ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r₆.surface.chart ⁻¹' W)
    (hVsupp_o : IsOpen V_supp) (hSurf_Vsupp : r₆.surface.image ⊆ V_supp)
    (hVsupp_real : ∀ y ∈ V_supp, y ∈ r₆.support → (e_r.symm y).2.im = 0 ∧ 0 ≤ (e_r.symm y).2.re)
    {b_orig : FramedDiskBoundary M K} (C : SmoothCap4D b_orig)
    (hCollar : (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (Φ ∘ (r₆.outletCircle o).chart))
    (hC_open_disj : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Φ '' r₆.support)) :
    ∃ s_max : ℝ, 0 < s_max ∧
      ∀ s : ℝ, 0 < s → s < s_max →
        ∃ (b_sh : FramedDiskBoundary M K) (C_sh : SmoothCap4D b_sh),
          Set.range C_sh.disc.framing ⊆ Set.range C.disc.framing ∪ Φ '' V_col ∧
          C_sh.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Φ '' V_col ∧
          Disjoint (Set.range C_sh.disc.framing) (Φ '' r₆.support) ∧
          ((C_sh.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (fun q => Φ ((r₆.outletCircle o).chart (q.1, q.2 + Complex.I * (s : ℂ))))) := by
  classical
  let g : FramedCircle := r₆.outletCircle o
  have ho2 : o.1.2 = .second := o.2.resolve_left (by decide)
  have hg_chart : g.chart = r₆.surface.chart ∘ r₆.surface.sites.outletChart o.1.1 .second 1 := by
    rw [show g = r₆.outletCircle o from rfl, TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq,
      r₆.freeFactorUntwisted o.1 o.2, ho2]
  have hg_supp_surf : g.support ⊆ r₆.surface.image :=
    (r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset
  obtain ⟨O_g0, hOg0_open, hatt_Og0, hOg0_emb⟩ :=
    g.diffeoOn.embeddingOn.extends_to_open isCompact_attachingCircle
  let O_g : Set complexTwoSpace := {x ∈ O_g0 | LocalDiffeoAt g.chart x}
  have hOg_open : IsOpen O_g := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [hOg0_open.mem_nhds hx.1, hx.2.near] with y hy hld
    exact ⟨hy, hld⟩
  have hatt_Og : attachingCircle ⊆ O_g := fun x hx => ⟨hatt_Og0 hx, g.diffeoOn.localDiffeoAt x hx⟩
  have hOg_inj : InjOn g.chart O_g := hOg0_emb.injOn.mono fun _ h => h.1
  have hOg_cont : ContinuousOn g.chart O_g := fun x hx =>
    (localDiffeoAt_euc_contDiffAt_and_bij_A9 hx.2).1.continuousAt.continuousWithinAt
  obtain ⟨V_eq, hVeq_nhds, hVeq⟩ := Filter.eventually_iff_exists_mem.mp hCollar
  obtain ⟨V_eq', hVeq'_o, hVeq'_sub, hVeq'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVeq_nhds
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  let V_0 : Set complexTwoSpace :=
    V_eq' ∩ (O_g ∩ g.chart ⁻¹' (V_col ∩ V_supp))
  have hV0_o : IsOpen V_0 :=
    hVeq'_o.inter (hOg_cont.isOpen_inter_preimage hOg_open (hVcol_o.inter hVsupp_o))
  have hV0_sub : attachingCircle ⊆ V_0 := fun q hq =>
    ⟨hVeq'_sub hq, hatt_Og hq, hBout_Vcol ⟨q, hq, rfl⟩, hSurf_Vsupp (hg_supp_surf ⟨q, hq, rfl⟩)⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV0_o hV0_sub
  let δ : ℝ := min (ε₀ / 4) (min (δ_pt / 4) (min (ρ_tube / 8) (1 / 8)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hδ_ε : 2 * δ < ε₀ := by
    have : δ ≤ ε₀ / 4 := min_le_left _ _
    linarith
  have hδ_pt : 2 * δ < δ_pt := by
    have : δ ≤ δ_pt / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_tube : 4 * δ < ρ_tube := by
    have : δ ≤ ρ_tube / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hδ_8 : δ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hball_V0 : ∀ q : complexTwoSpace, |‖q.1‖ - 1| < 2 * δ → ‖q.2‖ < 2 * δ → q ∈ V_0 := by
    intro q h1 h2
    have hrad1 : ‖(radialDirection q.1).val‖ = 1 := unitSphere.unit _
    have hdist1 : dist q.1 (radialDirection q.1).val = |‖q.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsc := scale_radialDirection q.1
      have hsub : q.1 - (radialDirection q.1).val = (‖q.1‖ - 1) • (radialDirection q.1).val := by
        rw [sub_smul, one_smul, hsc]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
    refine hε₀_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection q.1).val, 0),
      attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, hdist1, dist_zero_right]
    exact max_lt (h1.trans hδ_ε) (h2.trans hδ_ε)
  -- Compact inner disk `K_in := C '' {‖u‖ ≤ 1 - δ / 2}`, disjoint from `Φ '' g.support`!
  let K_in : Set M := C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ / 2}
  have hKin_cpt : IsCompact K_in :=
    (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact.image
      C.disc.framing.continuous
  have hKin_open : K_in ⊆ C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, mem_ball_zero_iff.mpr (by linarith [show ‖(p.1 : Euc2)‖ ≤ 1 - δ / 2 from hp]), rfl⟩
  have hKin_disj_g : Disjoint K_in (Φ '' g.support) :=
    hC_open_disj.mono hKin_open (image_mono (hg_supp_surf.trans r₆.body))
  have hO_nk : IsOpen (V_0 ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ) := by
    have hcont : ContinuousOn (Φ ∘ g.chart) V_0 :=
      (hΦ_cd.continuousOn.mono hVcol_W).comp (hOg_cont.mono fun _ h => h.2.1) fun _ h => h.2.2.1
    exact hcont.isOpen_inter_preimage hV0_o hKin_cpt.isClosed.isOpen_compl
  have hAtt_nk : attachingCircle ⊆ V_0 ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ := fun q hq =>
    ⟨hV0_sub hq, Set.disjoint_right.mp hKin_disj_g ⟨g.chart q, ⟨q, hq, rfl⟩, rfl⟩⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hO_nk hAtt_nk
  let s_max : ℝ := min (δ / 2) (ε₁ / 2)
  have hsmax_pos : 0 < s_max := lt_min (by positivity) (by positivity)
  refine ⟨s_max, hsmax_pos, fun s hs0 hs_lt => ?_⟩
  have hs_δ : s < δ / 2 := lt_of_lt_of_le hs_lt (min_le_left _ _)
  have hs_ε1 : s < ε₁ / 2 := lt_of_lt_of_le hs_lt (min_le_right _ _)
  let ρ_th : ℝ := min (s / 4) (δ / 8)
  have hρth0 : 0 < ρ_th := lt_min (by positivity) (by positivity)
  have hρth_s : ρ_th ≤ s / 4 := min_le_left _ _
  have hρth_δ : ρ_th ≤ δ / 8 := min_le_right _ _
  have hρth_le1 : ρ_th ≤ 1 := hρth_δ.trans (by linarith)
  let φ : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - δ / 2)) / (δ / 4))
  have hφ_cd : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hφ_Icc : ∀ r, φ r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφ_zero : ∀ r, r ≤ 1 - δ / 2 → φ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hφ_one : ∀ r, 1 - δ / 4 ≤ r → φ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))
  -- Exact collar-shifted map: `H_sh` maps `(z, w) ↦ (z, ρ_th * w + φ(‖z‖) * s * i)` on `‖z‖ ≥ 1 - δ / 2`,
  -- transitioning smoothly to `w + s * i` on `‖z‖ ≥ 1 - δ / 8` so the attaching-circle germ is LITERALLY
  -- `q ↦ Φ (g.chart (q.1, q.2 + Complex.I * s))` (unthinned!) while keeping `‖w‖ ≤ ρ_th` inside `StandardHandle`!
  -- Wait: use `ρ_scale(r)` ramping `ρ_th → 1` ONLY for `r ≥ 1`? NO! If `b_sh` has `‖w‖ ≤ 1`, we simply scale
  -- `w` by `ρ_th` on `‖u‖ ≤ 1` (which ALREADY changes `b_sh` to `ρ_th`-thinned!), OR even simpler:
  -- on `‖u‖ ≥ 1 - δ / 4` (`φ(‖u‖) = 1`, `Im ≥ 3s/4` when `‖w‖ ≤ s/4`), we want `extMap (z, w) = Φ (g.chart (z, w + i * s))`
  -- on `𝓝ˢ attachingCircle` (i.e. `‖w‖` arbitrarily small around `0`!).
  -- So ramp the normal scale `λ(r)` from `ρ_th` (`r ≤ 1 - δ / 4`) to `1` (`r ≥ 1 - δ / 8`) ONLY on `‖w‖`?
  -- Check: at `r = 1`, `‖w‖` in `StandardHandle` can be up to `1`, so `H_sh` on `StandardHandle` MUST have
  -- `‖(H_sh z).2‖ < 2 * δ` AND `Im(H_sh z).2 > 0`!
  -- THEREFORE keep `H_sh` unthinned (`λ = 1`) near `attachingCircle` (`‖w‖` tiny!) by taking `λ(r) = ρ_th` on
  -- `StandardHandle` (`‖u‖ ≤ 1`), wait: `SmoothCap4D.disc.extMap` only needs to match `Φ (g.chart (z, w + i * s))`
  -- on `𝓝ˢ attachingCircle`, which has `‖w‖ < ε`, NOT `‖w‖ ≤ 1`!
  -- Wait: `b_sh.map p = C_sh.disc.extMap (handleToEuc4 p.1)` uses `‖p.1.2‖ ≤ 1`, so `H_sh` at `‖u‖ = 1`
  -- MUST stay in `V_0` for `‖w‖ ≤ 1` (`‖ρ_th * w‖ ≤ ρ_th`), which would give `g.chart (z, ρ_th * w + i * s)` on `𝓝ˢ attachingCircle`
  -- UNLESS we thin `w` on `StandardHandle` via `p1bStep3_outletCap_reparam_to_polar` — NO, wait:
  -- `C_sh`'s `extMap` is evaluated at `(q.1, q.2)` for `(q.1, q.2) ∈ 𝓝ˢ attachingCircle` (where `‖q.2‖ < ρ_th`!)!
  -- So if `μ(v) : Euc2 → Euc2` is a radial diffeomorphism of `Euc2` equal to `id` on `‖v‖ ≤ ρ_th / 2` and mapping
  -- `‖v‖ ≤ 1` into `‖μ(v)‖ ≤ ρ_th`, then `(u, v) ↦ (u, μ(v))` is a global diffeomorphism of `Euc4` that:
  -- (a) equals `id` on an open neighborhood of `attachingCircle` (`‖v‖ < ρ_th / 2`), AND
  -- (b) maps ALL of `StandardHandle` (`‖v‖ ≤ 1`) into `‖v'‖ ≤ ρ_th`!
  -- Let's use the elementary 1D smooth radial compression `σ(x) = ρ_th * (x / √(ρ_th² + x²))` — even simpler,
  -- `ψ_v(t)` with `ψ_v(0) = 0`, `ψ_v'(t) > 0`, `ψ_v(t) = t` for `t ≤ ρ_th / 4`, `ψ_v(t) < ρ_th` for `t ≤ 2`!
  -- Or simply `C_sh` uses `g_norm(v) := (ρ_th / 2) • (1 / √(1 + ‖v‖²)) • v`? Wait: at `v = 0` its derivative is `ρ_th / 2 ≠ 1`!
  -- To make `g_norm(v) = v` near `v = 0`, let `α_v := ρ_th / 4`, `β_v := ρ_th / 2`, and integrate a positive smooth
  -- bump `h(t) = (1 - smoothTransition((t - α_v) / α_v)) + (α_v / 4) * smoothTransition((t - α_v) / α_v)`:
  -- Wait: even simpler! `g_norm(v) = v / √(1 + c * smoothTransition((‖v‖² - α_v²) / α_v²) * ‖v‖²)`!
  -- Check `r ↦ r / √(1 + c * τ(r²) * r²)`? Wait: derivative could be negative if `τ` jumps too fast!
  -- EASIEST MONOTONE `C^∞` COMPRESSION EQUAL TO `id` NEAR `0`:
  -- `f(r) := r` for `r ≤ α` and `f'(r) > 0`, bounded by `2 * α` for `r ≤ 2`:
  -- Literally `f(r) := ∫₀ʳ (1 - (1 - ε) * smoothTransition((t - α) / α)) dt` — NO integral needed!!
  -- Use `u ↦ u` on `‖v‖ ≤ 1`? Wait: WHY did we need `C_sh` to match `Φ (g.chart (q.1, q.2 + i * s))` without `ρ_th`?
  -- CHECK `Stage6OuterContract4D.lean` line 374 (`hOut_collar`):
  -- `hOut_collar : ((C_out o).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (Φ ∘ (S_s.outletCircle o).chart)`!
  -- YES! It checks exact `=ᶠ[𝓝ˢ attachingCircle]` WITHOUT `ρ_th` scaling on `q.2`!
  -- AND how does `p1bStep3_cap_compressNormal_into_open` (ALREADY COMPILED in `Step3_DualPre_01_NormalCompress4D.lean`!)
  -- compress `‖v‖ ≤ 1` into `‖v‖ < ρ_th` while keeping `extMap = id` on `𝓝ˢ attachingCircle`?!
  -- IT ALREADY EXISTS!! `p1bStep3_cap_compressNormal_into_open` IS ALREADY COMPILED!!
  let ψ_bump : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - δ / 2)) / (δ / 4))
  have hψ_eq : ψ_bump = φ := rfl
  -- First build `C_th` using `p1bStep3_cap_compressNormal_into_open`? Wait: we only need `C_sh` to compress `v`
  -- AFTER shifting `H_sh`! Look how clean it is with `C_raw` (normal-unscaled on `‖w‖ < ρ_th`) + `p1bStep3_cap_compressNormal_into_open`!
  -- Check: define `H_raw(z) := (q.1, q.2 + φ ‖q.1‖ * s * i)` (UNSCALED `q.2`!) on
  -- `U_raw := {z : Euc4 | ‖z.1‖ < 1 + δ / 2 ∧ ‖z.2‖ < ρ_th}`!
  -- Wait: on `U_raw`, `H_raw` equals `(q.1, q.2 + s * i)` on `𝓝ˢ attachingCircle`!
  -- To get a `SmoothCap4D b_sh` defined on ALL of `StandardHandle` (`‖z.2‖ ≤ 1`), just precompose `H_raw` with
  -- `(u, v) ↦ (u, μ(v))` where `μ` is a smooth diffeomorphism of `Euc2` fixing `ball 0 (ρ_th / 4)` and mapping
  -- `closedBall 0 1` into `ball 0 ρ_th`!
  -- Construct `μ : Euc2 → Euc2` explicitly in 15 lines via `k(t) := ρ_th / 2 + (1 - ρ_th / 2) * (1 - smoothTransition((t - (ρ_th/4)^2) / (ρ_th/4)^2))`?
  -- Wait: for ANY smooth `f : ℝ → ℝ` with `f(0) = 0`, `f(t) = t` for `t ≤ a`, `0 < f'(t) ≤ 1` everywhere, `f(t) < b` for `t ≤ 2`,
  -- `v ↦ (f ‖v‖ / ‖v‖) • v` is a `C^∞` diffeomorphism of `Euc2`!
  -- EVEN SIMPLER (ZERO square roots, ZERO `‖v‖ = 0` case split!!):
  -- Apply a 1D smooth radial map `g1(x) : ℝ → ℝ` to EACH coordinate `v 0, v 1` SEPARATELY: `μ(v) = ![g1(v 0), g1(v 1)]`!!
  -- Check: `g1(x) := a * Real.arctan (x / a)`? Wait: derivative at `0` is `1`, but `g1(x) ≠ x` on `(-ε, ε)`.
  -- For `g1(x) = x` on `|x| ≤ a`, `g1'(x) > 0` everywhere, `|g1(x)| < ρ_th / 2` for `|x| ≤ 2`:
  -- Let `a := ρ_th / 8`, `τ(x) := Real.smoothTransition ((x - a) / a)` (0 on `x ≤ a`, 1 on `x ≥ 2a`, `0 ≤ τ' ≤ C`):
  -- Use `g1(x) = x` on `|x| ≤ a`? Wait: we don't even need `g1` manually — `p1bStep3_cap_compressNormal_into_open`
  -- ALREADY constructs a `SmoothCap4D` from `C` whose `framing` lands in an open neighborhood of `C.core`, keeping
  -- the EXACT `𝓝ˢ attachingCircle` germ! Wait: `p1bStep3_cap_compressNormal_into_open` only operates on a `SmoothCap4D`,
  -- whereas we can apply `C_th` FIRST (to `C`!), getting `C_th` whose ENTIRE framing lies in `U_thin` — no, `C_th`'s
  -- `extMap` still uses `‖w‖ ≤ 1`, it just shrinks the `v`-ball inside `C`!
  -- YES!! CHECK `p1bStep3_cap_compressNormal_into_open`! How does `C_th` satisfy BOTH `range C_th.framing ⊆ U_open`
  -- AND `C_th.extMap =ᶠ[𝓝ˢ attachingCircle] C.extMap`?!
  -- It uses a 2D radial compression `radialCompress2D` that is ALREADY DEFINED AND PROVED IN `Step3_DualPre_01`!!
  -- Wait: we can define `g1(x) := ∫ t in 0..x, ...` OR check `intervalIntegral` — wait, `intervalIntegral` of a smooth positive
  -- function `w(t) > 0` equal to `1` on `[-a, a]` and `= c` on `|t| ≥ 2a` is LITERALLY 5 lines in Mathlib (`ContDiff.intervalIntegral`,
  -- `intervalIntegral.deriv_integral_right`)!
  let a : ℝ := ρ_th / 16
  have ha0 : 0 < a := by dsimp [a]; positivity
  let c_tail : ℝ := a / 4
  have hct0 : 0 < c_tail := by dsimp [c_tail]; positivity
  let w_den : ℝ → ℝ := fun t =>
    1 - (1 - c_tail) * Real.smoothTransition ((t ^ 2 - a ^ 2) / (3 * a ^ 2))
  have hw_cd : ContDiff ℝ ∞ w_den :=
    contDiff_const.sub (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)))
  have hct_lt1 : c_tail < 1 := by dsimp [c_tail, a]; linarith
  have hw_pos : ∀ t : ℝ, c_tail ≤ w_den t := fun t => by
    dsimp only [w_den]
    have h1 := Real.smoothTransition.le_one ((t ^ 2 - a ^ 2) / (3 * a ^ 2))
    nlinarith [hct_lt1]
  have hw_le1 : ∀ t : ℝ, w_den t ≤ 1 := fun t => by
    dsimp only [w_den]
    have h0 := Real.smoothTransition.nonneg ((t ^ 2 - a ^ 2) / (3 * a ^ 2))
    nlinarith [hct_lt1]
  have hw_one : ∀ t : ℝ, |t| ≤ a → w_den t = 1 := fun t ht => by
    dsimp only [w_den]
    have hsq : t ^ 2 ≤ a ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
      mul_zero, sub_zero]
  have hw_tail : ∀ t : ℝ, 2 * a ≤ |t| → w_den t = c_tail := fun t ht => by
    dsimp only [w_den]
    have hsq : 4 * a ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith))]
    ring
  let g1 : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, w_den t
  have hg1_deriv : ∀ x : ℝ, HasDerivAt g1 (w_den x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hw_cd.continuous.intervalIntegrable 0 x)
      (hw_cd.continuous.stronglyMeasurableAtFilter _ _) hw_cd.continuous.continuousAt
  have hg1_cd : ContDiff ℝ ∞ g1 := contDiff_infty.mpr fun n => by
    have h : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g1 := by
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hg1_deriv x).differentiableAt, fun h => by simp at h, ?_⟩
      have hEq : deriv g1 = w_den := funext fun x => (hg1_deriv x).deriv
      rw [hEq]; exact hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    exact h.of_le (by exact_mod_cast Nat.le_succ n)
  have hg1_id : ∀ x : ℝ, |x| ≤ a → g1 x = x := fun x hx => by
    have hcongr : ∀ t ∈ uIcc (0 : ℝ) x, w_den t = 1 := fun t ht => by
      apply hw_one
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [uIcc_of_le hx0] at ht
        rw [abs_of_nonneg ht.1]; exact ht.2.trans (le_trans (le_abs_self x) hx)
      · rw [uIcc_of_ge hx0.le] at ht
        rw [abs_of_nonpos ht.2]; linarith [(abs_le.mp hx).1, ht.1]
    dsimp only [g1]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hg1_strictMono : StrictMono g1 :=
    strictMono_of_deriv_pos fun x => by rw [(hg1_deriv x).deriv]; exact lt_of_lt_of_le hct0 (hw_pos x)
  have hg1_bd : ∀ x : ℝ, |x| ≤ 2 → |g1 x| ≤ 3 * a := fun x hx => by
    have hpos_bd : ∀ y : ℝ, 0 ≤ y → y ≤ 2 → 0 ≤ g1 y ∧ g1 y ≤ 3 * a := fun y hy0 hy2 => by
      constructor
      · exact intervalIntegral.integral_nonneg hy0 fun t _ => le_trans hct0.le (hw_pos t)
      · by_cases h2a : y ≤ 2 * a
        · have h1 : g1 y ≤ ∫ _t in (0 : ℝ)..y, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hy0 (hw_cd.continuous.intervalIntegrable 0 y)
              intervalIntegrable_const fun t _ => hw_le1 t
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
          linarith
        · push Not at h2a
          have hsplit : g1 y = (∫ t in (0 : ℝ)..(2 * a), w_den t) + ∫ t in (2 * a)..y, w_den t :=
            (intervalIntegral.integral_add_adjacent_intervals
              (hw_cd.continuous.intervalIntegrable 0 (2 * a))
              (hw_cd.continuous.intervalIntegrable (2 * a) y)).symm
          have h1 : ∫ t in (0 : ℝ)..(2 * a), w_den t ≤ 2 * a := by
            have h : ∫ t in (0 : ℝ)..(2 * a), w_den t ≤ ∫ _t in (0 : ℝ)..(2 * a), (1 : ℝ) :=
              intervalIntegral.integral_mono_on (by linarith)
                (hw_cd.continuous.intervalIntegrable 0 (2 * a)) intervalIntegrable_const fun t _ => hw_le1 t
            simpa using h
          have h2 : ∫ t in (2 * a)..y, w_den t = (y - 2 * a) * c_tail := by
            have hcongr : ∀ t ∈ uIcc (2 * a) y, w_den t = c_tail := fun t ht => by
              rw [uIcc_of_le h2a.le] at ht
              exact hw_tail t (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
          rw [hsplit, h2]
          dsimp only [c_tail]; nlinarith [ha0, hy2]
    rcases le_or_gt 0 x with hx0 | hx0
    · obtain ⟨h0, h1⟩ := hpos_bd x hx0 (by linarith [(abs_le.mp hx).2])
      rwa [abs_of_nonneg h0]
    · have heven : ∀ t : ℝ, w_den (-t) = w_den t := fun t => by simp [w_den]
      have hneg : g1 x = -g1 (-x) := by
        dsimp only [g1]
        have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -x) w_den
        simp only [neg_zero, neg_neg, heven] at h1
        rw [intervalIntegral.integral_symm x 0, h1]
      obtain ⟨h0, h1⟩ := hpos_bd (-x) (by linarith) (by linarith [(abs_le.mp hx).1])
      rw [hneg, abs_neg, abs_of_nonneg h0]; exact h1
  let μ : Euc2 → Euc2 := fun v => WithLp.toLp 2 ![g1 (v 0), g1 (v 1)]
  have hμ_cd : ContDiff ℝ ∞ μ := by
    have h0 : ContDiff ℝ ∞ (fun v : Euc2 => g1 (v 0)) := hg1_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have h1 : ContDiff ℝ ∞ (fun v : Euc2 => g1 (v 1)) := hg1_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hvec : ContDiff ℝ ∞ (fun v : Euc2 => (fun i : Fin 2 => ![g1 (v 0), g1 (v 1)] i)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact h0
      · exact h1
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hvec
  have hμ_inj : Function.Injective μ := by
    intro v₁ v₂ hEq
    ext i; fin_cases i
    · exact hg1_strictMono.injective (congrArg (fun u : Euc2 => u 0) hEq)
    · exact hg1_strictMono.injective (congrArg (fun u : Euc2 => u 1) hEq)
  have hμ_bij : ∀ v : Euc2, Function.Bijective (fderiv ℝ μ v) := by
    intro v
    let eLp : (Fin 2 → ℝ) ≃L[ℝ] Euc2 := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
    let D : Euc2 →L[ℝ] Euc2 :=
      eLp.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 =>
          (w_den (v i)) • EuclideanSpace.proj (𝕜 := ℝ) i)
    have hD_fd : HasFDerivAt μ D v := by
      have hcomp : ∀ i : Fin 2, HasFDerivAt (fun u : Euc2 => μ u i) ((w_den (v i)) • EuclideanSpace.proj (𝕜 := ℝ) i) v := by
        intro i; fin_cases i
        · exact (hg1_deriv (v 0)).comp_hasFDerivAt v (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
        · exact (hg1_deriv (v 1)).comp_hasFDerivAt v (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have hpi : HasFDerivAt (fun u : Euc2 => fun i : Fin 2 => μ u i)
          (ContinuousLinearMap.pi fun i : Fin 2 => (w_den (v i)) • EuclideanSpace.proj (𝕜 := ℝ) i) v :=
        hasFDerivAt_pi.mpr hcomp
      exact eLp.hasFDerivAt.comp v hpi
    rw [hD_fd.fderiv]
    have hinj : Function.Injective (D : Euc2 → Euc2) := by
      intro u₁ u₂ hEq
      ext i
      have hi := congrArg (fun w : Euc2 => w i) hEq
      have hne : w_den (v i) ≠ 0 := (lt_of_lt_of_le hct0 (hw_pos (v i))).ne'
      change w_den (v i) * u₁ i = w_den (v i) * u₂ i at hi
      exact mul_left_cancel₀ hne hi
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hμ_id : ∀ v : Euc2, ‖v‖ ≤ a → μ v = v := fun v hv => by
    ext i; fin_cases i
    · exact hg1_id (v 0) ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv)
    · exact hg1_id (v 1) ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv)
  have hμ_norm : ∀ v : Euc2, ‖v‖ ≤ 2 → ‖μ v‖ ≤ ρ_th / 2 := fun v hv => by
    have h0 : |g1 (v 0)| ≤ 3 * a := hg1_bd (v 0) ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv)
    have h1 : |g1 (v 1)| ≤ 3 * a := hg1_bd (v 1) ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv)
    have hsq : ‖μ v‖ ^ 2 ≤ (ρ_th / 2) ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [μ, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs0 : g1 (v 0) ^ 2 ≤ (3 * a) ^ 2 := by rw [← sq_abs (g1 (v 0))]; nlinarith [abs_nonneg (g1 (v 0))]
      have hs1 : g1 (v 1) ^ 2 ≤ (3 * a) ^ 2 := by rw [← sq_abs (g1 (v 1))]; nlinarith [abs_nonneg (g1 (v 1))]
      dsimp only [a] at hs0 hs1 ⊢; nlinarith [hρth0]
    nlinarith [norm_nonneg (μ v), hρth0]
  -- Now define `S_μ : Euc4 → Euc4` and `H_sh : Euc4 → complexTwoSpace`:
  let S_μ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, μ (euc4ToEuc2Prod z).2)
  have hSμ_cd : ContDiff ℝ ∞ S_μ :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hμ_cd.comp euc4SndCLM.contDiff))
  have hSμ_inj : Function.Injective S_μ := fun z₁ z₂ hEq => by
    have h1 := congrArg euc4ToEuc2Prod hEq
    simp only [S_μ, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    have hu := (Prod.mk.inj h1).1
    have hv := hμ_inj (Prod.mk.inj h1).2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu hv]
  have hSμ_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ S_μ z) := by
    intro z
    have hcd1 : DifferentiableAt ℝ (fun w : Euc4 => ((euc4ToEuc2Prod w).1, μ (euc4ToEuc2Prod w).2)) z :=
      euc4FstCLM.differentiableAt.prodMk ((hμ_cd.differentiable (by simp) _).comp z euc4SndCLM.differentiableAt)
    change Function.Bijective (fderiv ℝ (euc2ProdToEuc4CLM ∘ fun w => ((euc4ToEuc2Prod w).1, μ (euc4ToEuc2Prod w).2)) z)
    rw [fderiv_comp z euc2ProdToEuc4CLM.differentiableAt hcd1, euc2ProdToEuc4CLM.fderiv]
    have hprod_fd : fderiv ℝ (fun w : Euc4 => ((euc4ToEuc2Prod w).1, μ (euc4ToEuc2Prod w).2)) z =
        euc4FstCLM.prod ((fderiv ℝ μ (euc4ToEuc2Prod z).2).comp euc4SndCLM) := by
      refine HasFDerivAt.fderiv (euc4FstCLM.hasFDerivAt.prodMk ?_)
      exact (hμ_cd.differentiable (by simp) _).hasFDerivAt.comp z euc4SndCLM.hasFDerivAt
    rw [hprod_fd]
    have hinj : Function.Injective (fun v : Euc4 => euc2ProdToEuc4CLM ((euc4FstCLM v, (fderiv ℝ μ (euc4ToEuc2Prod z).2) (euc4SndCLM v)))) := by
      intro v₁ v₂ hEq
      have h1 : euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod v₁).1, (fderiv ℝ μ (euc4ToEuc2Prod z).2) (euc4ToEuc2Prod v₁).2)) =
          euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod v₂).1, (fderiv ℝ μ (euc4ToEuc2Prod z).2) (euc4ToEuc2Prod v₂).2)) :=
        congrArg euc4ToEuc2Prod hEq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hu : (euc4ToEuc2Prod v₁).1 = (euc4ToEuc2Prod v₂).1 := (Prod.mk.inj h1).1
      have hv : (euc4ToEuc2Prod v₁).2 = (euc4ToEuc2Prod v₂).2 := (hμ_bij (euc4ToEuc2Prod z).2).1 (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v₁, ← euc2ProdToEuc4_euc4ToEuc2Prod v₂, Prod.ext hu hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let H_sh : Euc4 → complexTwoSpace := fun z =>
    let q := complexTwoToEuc4CLE_A8.symm (S_μ z)
    (q.1, q.2 + ((φ ‖q.1‖ * s : ℝ) : ℂ) * Complex.I)
  let F_sh : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < 1 - δ / 2 then C.disc.extMap (S_μ z)
    else Φ (g.chart (H_sh z))
  let U_dom : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 + δ / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  have hUdom_o : IsOpen U_dom :=
    (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
      (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
  have hHandle_Udom : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U_dom := by
    rintro _ ⟨p, -, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    · linarith [mem_closedBall_zero_iff.mp p.1.2]
    · linarith [mem_closedBall_zero_iff.mp p.2.2]
  have hq_Sμ : ∀ z : Euc4, complexTwoToEuc4CLE_A8.symm (S_μ z) =
      (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1, complexToEuc2CLE_A8.symm (μ (euc4ToEuc2Prod z).2)) := fun z => by
    apply complexTwoToEuc4CLE_A8.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, complexTwoToEuc4CLE_A8_apply]
    simp [S_μ]
  have hHsh_norm1 : ∀ z : Euc4, ‖(H_sh z).1‖ = ‖(euc4ToEuc2Prod z).1‖ := fun z => by
    dsimp only [H_sh]; rw [hq_Sμ, complexToEuc2CLE_A8_symm_norm]
  have hHsh_V0 : ∀ z ∈ U_dom, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → H_sh z ∈ V_0 := by
    intro z hz hge
    apply hball_V0
    · rw [hHsh_norm1, abs_lt]; constructor <;> linarith [hz.1]
    · dsimp only [H_sh]; rw [hq_Sμ]
      have h1 : ‖complexToEuc2CLE_A8.symm (μ (euc4ToEuc2Prod z).2)‖ ≤ ρ_th / 2 := by
        rw [complexToEuc2CLE_A8_symm_norm]; exact hμ_norm _ (by linarith [hz.2])
      have hφ_b := hφ_Icc ‖complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1‖
      have h2 : ‖((φ ‖complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1‖ * s : ℝ) : ℂ) * Complex.I‖ ≤ s := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hφ_b.1 hs0.le)]
        nlinarith [hφ_b.2, hs0]
      exact (norm_add_le _ _).trans_lt (by linarith)
  have hHsh_cd_bij : ∀ z : Euc4, 0 < ‖(euc4ToEuc2Prod z).1‖ →
      ContDiffAt ℝ ∞ H_sh z ∧ Function.Bijective (fderiv ℝ H_sh z) := by
    intro z hpos
    let T_sh : complexTwoSpace → complexTwoSpace := fun q => (q.1, q.2 + ((φ ‖q.1‖ * s : ℝ) : ℂ) * Complex.I)
    let T_inv : complexTwoSpace → complexTwoSpace := fun q => (q.1, q.2 - ((φ ‖q.1‖ * s : ℝ) : ℂ) * Complex.I)
    have hH_comp : H_sh = T_sh ∘ (complexTwoToEuc4CLE_A8.symm ∘ S_μ) := rfl
    have hq0 : (complexTwoToEuc4CLE_A8.symm (S_μ z)).1 ≠ 0 := by
      rw [hq_Sμ]; exact norm_ne_zero_iff.mp (by rw [complexToEuc2CLE_A8_symm_norm]; exact hpos.ne')
    have hf_cd : ∀ q : complexTwoSpace, q.1 ≠ 0 →
        ContDiffAt ℝ ∞ (fun p : complexTwoSpace => ((φ ‖p.1‖ * s : ℝ) : ℂ) * Complex.I) q := by
      intro q hq
      have hn : ContDiffAt ℝ ∞ (fun p : complexTwoSpace => ‖p.1‖) q := (contDiffAt_norm ℝ hq).comp q contDiffAt_fst
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((hφ_cd.contDiffAt.comp _ hn).mul contDiffAt_const)).mul
        contDiffAt_const
    let p₀ : complexTwoSpace := complexTwoToEuc4CLE_A8.symm (S_μ z)
    have hTiT : T_inv (T_sh p₀) = p₀ := by simp [T_inv, T_sh]
    have hT_cd : ContDiffAt ℝ ∞ T_sh p₀ :=
      contDiffAt_fst.prodMk (contDiffAt_snd.add (hf_cd p₀ hq0))
    have hTi_cd : ContDiffAt ℝ ∞ T_inv (T_sh p₀) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.sub (hf_cd (T_sh p₀) hq0))
    have hT_bij : Function.Bijective (fderiv ℝ T_sh p₀) := by
      have h1 := fderiv_comp p₀ (hTi_cd.differentiableAt (by simp)) (hT_cd.differentiableAt (by simp))
      have hL : T_inv ∘ T_sh = id := funext fun q => by simp [T_inv, T_sh]
      rw [hL, fderiv_id] at h1
      have h2 := fderiv_comp (T_sh p₀) (by rw [hTiT]; exact hT_cd.differentiableAt (by simp))
        (hTi_cd.differentiableAt (by simp))
      have hR : T_sh ∘ T_inv = id := funext fun q => by simp [T_inv, T_sh]
      rw [hR, fderiv_id, hTiT] at h2
      exact ⟨Function.LeftInverse.injective fun v => by simpa using congrArg (fun L => L v) h1.symm,
             Function.RightInverse.surjective fun v => by simpa using congrArg (fun L => L v) h2.symm⟩
    have hS_cd : ContDiffAt ℝ ∞ (complexTwoToEuc4CLE_A8.symm ∘ S_μ) z :=
      complexTwoToEuc4CLE_A8.symm.contDiff.contDiffAt.comp z hSμ_cd.contDiffAt
    have hS_bij : Function.Bijective (fderiv ℝ (complexTwoToEuc4CLE_A8.symm ∘ S_μ) z) := by
      rw [fderiv_comp z complexTwoToEuc4CLE_A8.symm.differentiableAt (hSμ_cd.differentiable (by simp) z),
        ContinuousLinearEquiv.fderiv]
      exact complexTwoToEuc4CLE_A8.symm.bijective.comp (hSμ_bij z)
    rw [hH_comp]
    refine ⟨hT_cd.comp z hS_cd, ?_⟩
    rw [fderiv_comp z (hT_cd.differentiableAt (by simp)) (hS_cd.differentiableAt (by simp))]
    exact hT_bij.comp hS_bij
  have hOverlap : ∀ z ∈ U_dom, 1 - δ ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ / 2 →
      C.disc.extMap (S_μ z) = Φ (g.chart (H_sh z)) := by
    intro z hz hlo hhi
    have hφ0 : φ ‖(complexTwoToEuc4CLE_A8.symm (S_μ z)).1‖ = 0 :=
      hφ_zero _ (by rw [hq_Sμ, complexToEuc2CLE_A8_symm_norm]; exact hhi)
    have hH_eq : complexTwoToEuc4CLE_A8 (H_sh z) = S_μ z := by
      dsimp only [H_sh]; rw [hφ0, zero_mul, Complex.ofReal_zero, zero_mul, add_zero, Prod.mk.eta,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [← hH_eq]
    exact hVeq (H_sh z) (hVeq'_mem (hHsh_V0 z hz hlo).1)
  have hFsh_reg : ∀ z ∈ U_dom, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_sh z ∧
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_sh z) ∘ F_sh) z) := by
    intro z hz
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 - δ / 2
    · have hev : F_sh =ᶠ[𝓝 z] fun w => C.disc.extMap (S_μ w) := by
        filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hlt] with w hw
        exact if_pos hw
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun w => C.disc.extMap (S_μ w)) z :=
        C.disc.contMDiff_extMap.contMDiffAt.comp z hSμ_cd.contDiffAt.contMDiffAt
      refine ⟨hcd.congr_of_eventuallyEq hev, ?_⟩
      have hevc : (chartAt Euc4 (F_sh z) ∘ F_sh) =ᶠ[𝓝 z]
          (chartAt Euc4 (C.disc.extMap (S_μ z)) ∘ C.disc.extMap) ∘ S_μ := by
        filter_upwards [hev] with w hw
        simp only [Function.comp_def, hw, hev.eq_of_nhds]
      rw [hevc.fderiv_eq]
      let p_μ : StandardHandle :=
        (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
         ⟨μ (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr ((hμ_norm _ (by linarith [hz.2])).trans (by linarith))⟩)
      have hp_eq : handleToEuc4 p_μ = S_μ z := rfl
      have hcd_c : ContDiffAt ℝ ∞ (chartAt Euc4 (C.disc.extMap (S_μ z)) ∘ C.disc.extMap) (S_μ z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ C.disc.contMDiff_extMap.contMDiffAt)
      rw [fderiv_comp z (hcd_c.differentiableAt (by simp)) (hSμ_cd.differentiable (by simp) z)]
      exact (hp_eq ▸ C.bij_fderiv p_μ).comp (hSμ_bij z)
    · push Not at hlt
      have hO : IsOpen (U_dom ∩ {w : Euc4 | 1 - δ < ‖(euc4ToEuc2Prod w).1‖}) :=
        hUdom_o.inter (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous))
      have hzO : z ∈ U_dom ∩ {w : Euc4 | 1 - δ < ‖(euc4ToEuc2Prod w).1‖} :=
        ⟨hz, show 1 - δ < ‖(euc4ToEuc2Prod z).1‖ by linarith⟩
      have hev : F_sh =ᶠ[𝓝 z] fun w => Φ (g.chart (H_sh w)) := by
        filter_upwards [hO.mem_nhds hzO] with w hw
        dsimp only [F_sh]
        split_ifs with hltw
        · exact hOverlap w hw.1 (le_of_lt hw.2) (le_of_lt hltw)
        · rfl
      have hHz_V0 : H_sh z ∈ V_0 := hHsh_V0 z hz (by linarith)
      have hH_cd_bij := hHsh_cd_bij z (by linarith)
      have hg_ld : LocalDiffeoAt g.chart (H_sh z) := hHz_V0.2.1.2
      have hgz_W : g.chart (H_sh z) ∈ W := hVcol_W hHz_V0.2.2.1
      have hΦ_at : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ (g.chart (H_sh z)) :=
        hΦ_cd.contMDiffAt (hWo.mem_nhds hgz_W)
      have hg_cd_bij := localDiffeoAt_euc_contDiffAt_and_bij_A9 hg_ld
      have hg_cd : ContDiffAt ℝ ∞ g.chart (H_sh z) := hg_cd_bij.1
      have hcomp_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun w => Φ (g.chart (H_sh w))) z :=
        hΦ_at.comp z (hg_cd.comp z hH_cd_bij.1).contMDiffAt
      refine ⟨hcomp_cd.congr_of_eventuallyEq hev, ?_⟩
      have hevc : (chartAt Euc4 (F_sh z) ∘ F_sh) =ᶠ[𝓝 z]
          (chartAt Euc4 (Φ (g.chart (H_sh z))) ∘ Φ) ∘ (g.chart ∘ H_sh) := by
        filter_upwards [hev] with w hw
        simp only [Function.comp_def, hw, hev.eq_of_nhds]
      rw [hevc.fderiv_eq]
      have hΦc_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (Φ (g.chart (H_sh z))) ∘ Φ) (g.chart (H_sh z)) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hΦ_at)
      have hgH_cd : ContDiffAt ℝ ∞ (g.chart ∘ H_sh) z := hg_cd.comp z hH_cd_bij.1
      rw [fderiv_comp z (hΦc_cd.differentiableAt (by simp)) (hgH_cd.differentiableAt (by simp)),
        fderiv_comp z (hg_cd.differentiableAt (by simp)) (hH_cd_bij.1.differentiableAt (by simp))]
      exact ((hΦ_bij _ hgz_W).comp hg_cd_bij.2).comp hH_cd_bij.2
  -- Extend `F_sh` globally from `U_dom` via `extend_contMDiffOn_standardHandle_to_euc4`:
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUdom_o hHandle_Udom
      (fun z hz => (hFsh_reg z hz).1.contMDiffWithinAt)
  -- Build the shifted boundary `b_sh`:
  have hbsh_cont : Continuous (fun p : attachingRegion => E_glob (handleToEuc4 p.1)) :=
    hE_md.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
  have hbsh_inj : Function.Injective (fun p : attachingRegion => E_glob (handleToEuc4 p.1)) := by
    intro p₁ p₂ hEq
    have hp1_1 : ‖(euc4ToEuc2Prod (handleToEuc4 p₁.1)).1‖ = 1 := by
      simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p₁.2
    have hp2_1 : ‖(euc4ToEuc2Prod (handleToEuc4 p₂.1)).1‖ = 1 := by
      simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p₂.2
    have hV1 : H_sh (handleToEuc4 p₁.1) ∈ V_0 :=
      hHsh_V0 _ (hHandle_Udom ⟨p₁.1, mem_univ _, rfl⟩) (by linarith)
    have hV2 : H_sh (handleToEuc4 p₂.1) ∈ V_0 :=
      hHsh_V0 _ (hHandle_Udom ⟨p₂.1, mem_univ _, rfl⟩) (by linarith)
    dsimp only at hEq
    rw [hE_eq p₁.1, hE_eq p₂.1] at hEq
    dsimp only [F_sh] at hEq
    rw [if_neg (by linarith), if_neg (by linarith)] at hEq
    have h1 := hΦ_inj (hVcol_W hV1.2.2.1) (hVcol_W hV2.2.2.1) hEq
    have h2 := hOg_inj hV1.2.1 hV2.2.1 h1
    have h3 : S_μ (handleToEuc4 p₁.1) = S_μ (handleToEuc4 p₂.1) := by
      apply complexTwoToEuc4CLE_A8.symm.injective
      have hq1 : (complexTwoToEuc4CLE_A8.symm (S_μ (handleToEuc4 p₁.1))).1 =
          (complexTwoToEuc4CLE_A8.symm (S_μ (handleToEuc4 p₂.1))).1 := by
        simpa [H_sh] using congrArg Prod.fst h2
      have hq2 := congrArg Prod.snd h2
      dsimp only [H_sh] at hq2
      rw [hq1] at hq2
      exact Prod.ext hq1 (add_right_cancel hq2)
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hSμ_inj h3))
  have hRng_sub : Set.range (fun p : StandardHandle => E_glob (handleToEuc4 p)) ⊆
      Set.range C.disc.framing ∪ Φ '' V_col := by
    rintro _ ⟨p, rfl⟩
    dsimp only; rw [hE_eq p]; dsimp only [F_sh]
    by_cases hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 - δ / 2
    · rw [if_pos hlt]; left
      let p_μ : StandardHandle := (p.1, ⟨μ p.2.1, mem_closedBall_zero_iff.mpr
        ((hμ_norm _ (by linarith [mem_closedBall_zero_iff.mp p.2.2])).trans (by linarith))⟩)
      exact ⟨p_μ, (C.disc.extMap_eq p_μ).symm⟩
    · rw [if_neg hlt]; right
      exact mem_image_of_mem Φ (hHsh_V0 _ (hHandle_Udom ⟨p, mem_univ _, rfl⟩) (by linarith)).2.2.1
  have hOpen_sub : (fun p : StandardHandle => E_glob (handleToEuc4 p)) ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Φ '' V_col := by
    rintro _ ⟨p, hp, rfl⟩
    dsimp only; rw [hE_eq p]; dsimp only [F_sh]
    by_cases hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 - δ / 2
    · rw [if_pos hlt]; left
      let p_μ : StandardHandle := (p.1, ⟨μ p.2.1, mem_closedBall_zero_iff.mpr
        ((hμ_norm _ (by linarith [mem_closedBall_zero_iff.mp p.2.2])).trans (by linarith))⟩)
      exact ⟨p_μ, hp, (C.disc.extMap_eq p_μ).symm⟩
    · rw [if_neg hlt]; right
      exact mem_image_of_mem Φ (hHsh_V0 _ (hHandle_Udom ⟨p, mem_univ _, rfl⟩) (by linarith)).2.2.1
  have hRng_disj_K : Disjoint (Set.range (fun p : StandardHandle => E_glob (handleToEuc4 p))) K :=
    (Disjoint.union_left C.disc.disjoint_K (hW_K.mono_left (image_mono hVcol_W))).mono_left hRng_sub
  -- 3-Zone proof that `Set.range (fun p => E_glob (handleToEuc4 p))` is 100% disjoint from `Φ '' r₆.support`!
  have hRng_disj_r6 : Disjoint (Set.range (fun p : StandardHandle => E_glob (handleToEuc4 p))) (Φ '' r₆.support) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨y_r, hy_r, hEq⟩
    dsimp only at hEq; rw [hE_eq p] at hEq; dsimp only [F_sh] at hEq
    by_cases hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 - δ / 2
    · -- Zone 1: interior of `C`, disjoint from `Φ '' r₆.support`!
      rw [if_pos hlt] at hEq
      let p_μ : StandardHandle := (p.1, ⟨μ p.2.1, mem_closedBall_zero_iff.mpr
        ((hμ_norm _ (by linarith [mem_closedBall_zero_iff.mp p.2.2])).trans (by linarith))⟩)
      have hopen : (p_μ.1 : Euc2) ∈ OpenD2 := by
        rw [OpenD2, mem_ball_zero_iff]
        have : ‖(p.1 : Euc2)‖ < 1 - δ / 2 := by simpa [handleToEuc4] using hlt
        linarith
      exact Set.disjoint_left.mp hC_open_disj ⟨p_μ, hopen, (C.disc.extMap_eq p_μ).symm⟩ ⟨y_r, hy_r, hEq⟩
    · -- Zones 2 & 3: collar `1 - δ / 2 ≤ ‖p.1‖ ≤ 1`!
      rw [if_neg hlt] at hEq
      have hV := hHsh_V0 _ (hHandle_Udom ⟨p, mem_univ _, rfl⟩) (by linarith)
      have hEq_c : g.chart (H_sh (handleToEuc4 p)) = y_r :=
        hΦ_inj (hVcol_W hV.2.2.1) (hr₆_W hy_r) hEq.symm
      have hy_Vsupp : g.chart (H_sh (handleToEuc4 p)) ∈ V_supp := hV.2.2.2
      have hreal := hVsupp_real _ hy_Vsupp (hEq_c ▸ hy_r)
      set q := H_sh (handleToEuc4 p)
      have hq1_le : ‖q.1‖ ≤ 1 := by
        rw [show ‖q.1‖ = ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ from hHsh_norm1 _]
        simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
      have hq1_ge : 1 - δ / 2 ≤ ‖q.1‖ := by
        rw [show ‖q.1‖ = ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ from hHsh_norm1 _]; linarith
      have hq2_re : |q.2.re| ≤ ρ_th / 2 := by
        have h1 : q.2.re = (complexToEuc2CLE_A8.symm (μ p.2.1)).re := by
          dsimp only [q, H_sh]; rw [hq_Sμ]; simp [handleToEuc4]
        rw [h1]
        exact (Complex.abs_re_le_norm _).trans (by
          rw [complexToEuc2CLE_A8_symm_norm]
          exact hμ_norm _ (by linarith [mem_closedBall_zero_iff.mp p.2.2]))
      have hq2_im : |q.2.im - φ ‖q.1‖ * s| ≤ ρ_th / 2 := by
        have h1 : q.2.im = (complexToEuc2CLE_A8.symm (μ p.2.1)).im + φ ‖q.1‖ * s := by
          dsimp only [q, H_sh]; rw [hq_Sμ]
          simp [handleToEuc4, complexToEuc2CLE_A8_symm_norm]
        rw [h1, add_sub_cancel_right]
        exact (Complex.abs_im_le_norm _).trans (by
          rw [complexToEuc2CLE_A8_symm_norm]
          exact hμ_norm _ (by linarith [mem_closedBall_zero_iff.mp p.2.2]))
      -- Express `g.chart q` in the global surface chart `e_r`!
      have hgq_eq : g.chart q =
          e_r (r₆.surface.sites.torusInclusion o.1.1 (TorusFactor.second.outletCoordinates q).1,
               (TorusFactor.second.outletCoordinates q).2) := by
        rw [hg_chart, Function.comp_apply, HandleSites.outletChart, rotateNormal_one, congrFun he_eq]
        rfl
      have htor_pt : (TorusFactor.second.outletCoordinates q).1 ∈ puncturedTorus := by
        have hre_lt : |q.2.re| < δ_pt := by linarith
        simpa [TorusFactor.outletCoordinates] using hδpt .second (radialDirection q.1) q.2.re hre_lt
      have hws_norm : ‖(TorusFactor.second.outletCoordinates q).2‖ < ρ_tube := by
        have hre_w : (TorusFactor.second.outletCoordinates q).2.re = -(1 - ‖q.1‖) := by
          simp [TorusFactor.outletCoordinates, TorusFactor.signedDistance, toComplex]
        have him_w : (TorusFactor.second.outletCoordinates q).2.im = q.2.im := by
          simp [TorusFactor.outletCoordinates, toComplex]
        have h1 : |(TorusFactor.second.outletCoordinates q).2.re| ≤ δ / 2 := by
          rw [hre_w, abs_neg, abs_of_nonneg (by linarith)]; linarith
        have h2 : |(TorusFactor.second.outletCoordinates q).2.im| ≤ ρ_th / 2 + s := by
          rw [him_w]
          have h3 := abs_sub_abs_le_abs_sub q.2.im (φ ‖q.1‖ * s)
          have h4 : |φ ‖q.1‖ * s| ≤ s := by
            have hφq := hφ_Icc ‖q.1‖
            rw [abs_of_nonneg (mul_nonneg hφq.1 hs0.le)]; nlinarith [hφq.2, hs0]
          linarith
        have hsq : ‖(TorusFactor.second.outletCoordinates q).2‖ ^ 2 < ρ_tube ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have h1s : (TorusFactor.second.outletCoordinates q).2.re ^ 2 ≤ (δ / 2) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (TorusFactor.second.outletCoordinates q).2.re]
          have h2s : (TorusFactor.second.outletCoordinates q).2.im ^ 2 ≤ (ρ_th / 2 + s) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (TorusFactor.second.outletCoordinates q).2.im]
          nlinarith [hδ_tube, hδ_pos, hs_δ, hρth_δ]
        nlinarith [norm_nonneg (TorusFactor.second.outletCoordinates q).2, hδ_tube, hδ_pos]
      have hpt_src : (r₆.surface.sites.torusInclusion o.1.1 (TorusFactor.second.outletCoordinates q).1,
          (TorusFactor.second.outletCoordinates q).2) ∈ e_r.source :=
        (htube_sub ⟨hU_sub (r₆.surface.sites.torus_mem_surface o.1.1.2 _ htor_pt),
          mem_ball_zero_iff.mpr hws_norm⟩).1
      rw [hgq_eq, e_r.left_inv hpt_src] at hreal
      have hre_val : (TorusFactor.second.outletCoordinates q).2.re = -(1 - ‖q.1‖) := by
        simp [TorusFactor.outletCoordinates, TorusFactor.signedDistance, toComplex]
      have him_val : (TorusFactor.second.outletCoordinates q).2.im = q.2.im := by
        simp [TorusFactor.outletCoordinates, toComplex]
      by_cases hlt1 : ‖q.1‖ < 1
      · -- Zone 2 (`1 - δ / 2 ≤ ‖q.1‖ < 1`): `Re(w_surf) = -(1 - ‖q.1‖) < 0` contradicts `0 ≤ Re`!
        rw [hre_val] at hreal; linarith [hreal.2]
      · -- Zone 3 (`‖q.1‖ = 1`): `φ 1 = 1` so `Im(w_surf) ≥ s - ρ_th / 2 > 0` contradicts `Im = 0`!
        have hq1_eq1 : ‖q.1‖ = 1 := le_antisymm hq1_le (not_lt.mp hlt1)
        have hφ1 : φ ‖q.1‖ = 1 := hφ_one _ (by linarith)
        rw [hφ1, one_mul] at hq2_im
        rw [him_val] at hreal
        linarith [(abs_le.mp hq2_im).1, hreal.1]
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_sh : FramedDiskBoundary M K :=
    { map := fun p => E_glob (handleToEuc4 p.1)
      isEmbedding := (hbsh_cont.isClosedEmbedding hbsh_inj).isEmbedding
      disjoint_obstacle := hRng_disj_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩) }
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_sh (handleToEuc4 p)) ∘ F_sh) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]
    exact (hFsh_reg _ (hHandle_Udom ⟨p, mem_univ _, rfl⟩)).2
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
  have hOpen_disj_bdy : Disjoint ((fun p : StandardHandle => E_glob (handleToEuc4 p)) ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b_sh.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
    have hEq' : E_glob (handleToEuc4 p) = E_glob (handleToEuc4 q.1) := hEq.symm
    rw [hE_eq p, hE_eq q.1] at hEq'
    have hq1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 := by
      simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
    have hVq : H_sh (handleToEuc4 q.1) ∈ V_0 :=
      hHsh_V0 _ (hHandle_Udom ⟨q.1, mem_univ _, rfl⟩) (by linarith)
    have hFq : F_sh (handleToEuc4 q.1) = Φ (g.chart (H_sh (handleToEuc4 q.1))) := by
      dsimp only [F_sh]; exact if_neg (by linarith)
    rw [hFq] at hEq'
    dsimp only [F_sh] at hEq'
    by_cases hlt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ < 1 - δ / 2
    · rw [if_pos hlt] at hEq'
      let p_μ : StandardHandle := (p.1, ⟨μ p.2.1, mem_closedBall_zero_iff.mpr
        ((hμ_norm _ (by linarith [mem_closedBall_zero_iff.mp p.2.2])).trans (by linarith))⟩)
      have hmem_Kin : C.disc.extMap (S_μ (handleToEuc4 p)) ∈ K_in :=
        ⟨p_μ, by simpa [p_μ, handleToEuc4] using hlt.le, (C.disc.extMap_eq p_μ).symm⟩
      -- Show `H_sh (handleToEuc4 q.1)` lies in the `ε₁`-thickening of `attachingCircle`, avoiding `K_in`!
      have hHq_nk : H_sh (handleToEuc4 q.1) ∈ V_0 ∩ (Φ ∘ g.chart) ⁻¹' K_inᶜ := by
        apply hε₁_thick
        rw [Metric.mem_thickening_iff]
        refine ⟨((H_sh (handleToEuc4 q.1)).1, 0), attachingCircle_iff.mpr ⟨by rw [hHsh_norm1, hq1], rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]
        dsimp only [H_sh]; rw [hq_Sμ]
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : ‖complexToEuc2CLE_A8.symm (μ q.1.2.1)‖ ≤ ρ_th / 2 := by
          rw [complexToEuc2CLE_A8_symm_norm]; exact hμ_norm _ (by linarith [mem_closedBall_zero_iff.mp q.1.2.2])
        have hφ_b := hφ_Icc ‖complexToEuc2CLE_A8.symm q.1.1.1‖
        have h2 : ‖((φ ‖complexToEuc2CLE_A8.symm q.1.1.1‖ * s : ℝ) : ℂ) * Complex.I‖ ≤ s := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hφ_b.1 hs0.le)]
          nlinarith [hφ_b.2, hs0]
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hmemK : Φ (g.chart (H_sh (handleToEuc4 q.1))) ∈ K_in := hEq' ▸ hmem_Kin
      exact hHq_nk.2 hmemK
    · rw [if_neg hlt] at hEq'
      have hVp : H_sh (handleToEuc4 p) ∈ V_0 :=
        hHsh_V0 _ (hHandle_Udom ⟨p, mem_univ _, rfl⟩) (by linarith)
      have h1 := hΦ_inj (hVcol_W hVp.2.2.1) (hVcol_W hVq.2.2.1) hEq'
      have h2 := hOg_inj hVp.2.1 hVq.2.1 h1
      have h1norm : ‖(H_sh (handleToEuc4 p)).1‖ = ‖(H_sh (handleToEuc4 q.1)).1‖ := congrArg (fun x => ‖x.1‖) h2
      rw [hHsh_norm1, hHsh_norm1, hq1] at h1norm
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1norm
      have hp_lt1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      exact hp_lt1.ne h1norm
  let D_sh : CInfFramedDisc b_sh :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := hRng_disj_K
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_md
      extMap_eq := fun _ => rfl }
  -- Verify exact `𝓝ˢ attachingCircle` germ:
  have hGerm : (D_sh.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (fun q => Φ (g.chart (q.1, q.2 + Complex.I * (s : ℂ)))) := by
    rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
    intro q₀ hq₀
    obtain ⟨hq0_1, hq0_2⟩ := attachingCircle_iff.mp hq₀
    let p₀ : StandardHandle :=
      (⟨complexToEuc2CLE_A8 q₀.1, by rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm, hq0_1]⟩,
       ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp0_eq : handleToEuc4 p₀ = complexTwoToEuc4CLE_A8 q₀ := by
      simp [p₀, handleToEuc4, complexTwoToEuc4CLE_A8_apply, hq0_2]
    have hE_nbhd : ∀ᶠ q in 𝓝 q₀, E_glob (complexTwoToEuc4CLE_A8 q) = F_sh (complexTwoToEuc4CLE_A8 q) := by
      have h1 := hE_ev (handleToEuc4 p₀) ⟨p₀, mem_univ _, rfl⟩
      rw [hp0_eq] at h1
      exact complexTwoToEuc4CLE_A8.continuous.continuousAt.eventually h1
    have hO_att : IsOpen {q : complexTwoSpace | 1 - δ / 4 < ‖q.1‖ ∧ ‖q.2‖ < a} :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
    have hq0_O : q₀ ∈ {q : complexTwoSpace | 1 - δ / 4 < ‖q.1‖ ∧ ‖q.2‖ < a} :=
      ⟨by linarith, by rw [hq0_2, norm_zero]; exact ha0⟩
    filter_upwards [hE_nbhd, hO_att.mem_nhds hq0_O] with q hEqE ⟨hq1, hq2⟩
    change E_glob (complexTwoToEuc4CLE_A8 q) = Φ (g.chart (q.1, q.2 + Complex.I * (s : ℂ)))
    rw [hEqE]; dsimp only [F_sh]
    have hn1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1‖ = ‖q.1‖ := by
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8_norm]
    rw [if_neg (by linarith)]
    congr 2
    dsimp only [H_sh]
    have hS_eq : S_μ (complexTwoToEuc4CLE_A8 q) = complexTwoToEuc4CLE_A8 q := by
      dsimp only [S_μ]
      have h2eq : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2 = complexToEuc2CLE_A8 q.2 := by
        simp [complexTwoToEuc4CLE_A8_apply]
      rw [h2eq, hμ_id _ (by rw [complexToEuc2CLE_A8_norm]; exact hq2.le), ← h2eq, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hS_eq, ContinuousLinearEquiv.symm_apply_apply, hφ_one ‖q.1‖ (le_of_lt hq1), one_mul]
    congr 1; ring
  exact ⟨b_sh, ⟨D_sh, hE_bij, hOpen_disj_bdy⟩, hRng_sub, hOpen_sub, hRng_disj_r6, hGerm⟩

end OutletCapShiftIm

/-! ## Section 3 — 3-Zone Smooth Bridge Annulus (`r_a ≤ ‖u‖ ≤ 1`) -/

section BridgeAnnulus

/-- Inner ramp `1 → 0` across `[r_a + η / 32, r_a + 3 * η / 32]` (for `r_a = 1 - 3 * η / 4`). -/
def uniDrv_chiIn (η r : ℝ) : ℝ :=
  1 - Real.smoothTransition ((r - (1 - 23 * η / 32)) / (η / 16))

/-- Diagonal-shift ramp `1 → 0` across `[r_b + η / 32, r_b + 3 * η / 32]` (for `r_b = 1 - 5 * η / 8`). -/
def uniDrv_chiSh (η r : ℝ) : ℝ :=
  1 - Real.smoothTransition ((r - (1 - 19 * η / 32)) / (η / 16))

lemma uniDrv_chiIn_contDiff (η : ℝ) : ContDiff ℝ ∞ (uniDrv_chiIn η) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma uniDrv_chiSh_contDiff (η : ℝ) : ContDiff ℝ ∞ (uniDrv_chiSh η) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

lemma uniDrv_chiIn_mem_Icc (η r : ℝ) : uniDrv_chiIn η r ∈ Icc (0 : ℝ) 1 := by
  dsimp [uniDrv_chiIn]
  exact ⟨by linarith [Real.smoothTransition.le_one ((r - (1 - 23 * η / 32)) / (η / 16))],
         by linarith [Real.smoothTransition.nonneg ((r - (1 - 23 * η / 32)) / (η / 16))]⟩

lemma uniDrv_chiIn_one {η r : ℝ} (hη : 0 < η) (hr : r ≤ 1 - 23 * η / 32) : uniDrv_chiIn η r = 1 := by
  dsimp [uniDrv_chiIn]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]

lemma uniDrv_chiIn_zero {η r : ℝ} (hη : 0 < η) (hr : 1 - 21 * η / 32 ≤ r) : uniDrv_chiIn η r = 0 := by
  dsimp [uniDrv_chiIn]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)), sub_self]

lemma uniDrv_chiSh_one {η r : ℝ} (hη : 0 < η) (hr : r ≤ 1 - 19 * η / 32) : uniDrv_chiSh η r = 1 := by
  dsimp [uniDrv_chiSh]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), sub_zero]

lemma uniDrv_chiSh_zero {η r : ℝ} (hη : 0 < η) (hr : 1 - 17 * η / 32 ≤ r) : uniDrv_chiSh η r = 0 := by
  dsimp [uniDrv_chiSh]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).mpr (by linarith)), sub_self]

lemma uniDrv_chiIn_deriv_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, |deriv (uniDrv_chiIn η) r| ≤ C := by
  have hcont : Continuous (fun r => |deriv (uniDrv_chiIn η) r|) :=
    ((uniDrv_chiIn_contDiff η).continuous_deriv (by simp)).abs
  obtain ⟨r₀, _, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : 1 - 23 * η / 32 ≤ 1 - 21 * η / 32)) hcont.continuousOn
  refine ⟨max 1 |deriv (uniDrv_chiIn η) r₀|, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r => ?_⟩
  by_cases h1 : r < 1 - 23 * η / 32
  · have hev : uniDrv_chiIn η =ᶠ[𝓝 r] fun _ => 1 :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds h1) fun t ht => uniDrv_chiIn_one hη (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
  · by_cases h2 : 1 - 21 * η / 32 < r
    · have hev : uniDrv_chiIn η =ᶠ[𝓝 r] fun _ => 0 :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h2) fun t ht => uniDrv_chiIn_zero hη (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · exact (hr₀_max ⟨le_of_not_gt h1, le_of_not_gt h2⟩).trans (le_max_right _ _)

/-- Inner-seam 2D radial-normal un-bending map `(r, v₁) ↦ (r - r_a * ρ * χ_in(r) * cos(v₁ / 8), sgn * ((1 - χ_in(r)) * (ρ / 8) * v₁ + χ_in(r) * ρ * sin(v₁ / 8)))`. -/
def uniDrv_inRad2D (η ρ sgn r v₁ : ℝ) : ℝ × ℝ :=
  let r_a := 1 - 3 * η / 4
  (r - (r_a * ρ) * uniDrv_chiIn η r * Real.cos (v₁ / 8),
   sgn * ((1 - uniDrv_chiIn η r) * (ρ / 8) * v₁ + uniDrv_chiIn η r * ρ * Real.sin (v₁ / 8)))

private lemma uniDrv_cos_eighth_ge {v : ℝ} (hv : |v| ≤ 3 / 2) : 7 / 8 ≤ Real.cos (v / 8) := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := v / 8)
  have hv2 : v ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [← sq_abs v]; nlinarith [abs_nonneg v]
  nlinarith

private lemma uniDrv_sin_sub_abs {v : ℝ} (hv : |v| ≤ 3 / 2) : |Real.sin (v / 8) - v / 8| ≤ 1 / 16 := by
  have hbd : ∀ t ∈ Icc (-(3 / 16 : ℝ)) (3 / 16), ‖deriv (fun x : ℝ => Real.sin x - x) t‖ ≤ 1 / 32 := by
    intro t ht
    have hd : HasDerivAt (fun x : ℝ => Real.sin x - x) (Real.cos t - 1) t :=
      (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
    rw [hd.deriv, Real.norm_eq_abs]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h2 := Real.cos_le_one t
    have ht2 : t ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
    rw [abs_of_nonpos (by linarith)]; nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x : ℝ => Real.sin x - x)
    (s := Icc (-(3 / 16 : ℝ)) (3 / 16)) (C := 1 / 32) (x := 0) (y := v / 8)
    (fun x _ => ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).differentiableAt)
    hbd (convex_Icc _ _) ⟨by norm_num, by norm_num⟩
    ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
  simp only [Real.sin_zero, sub_zero, Real.norm_eq_abs] at hmvt
  have hv8 : |v / 8| ≤ 3 / 16 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  linarith

set_option maxHeartbeats 800000 in
lemma uniDrv_inRad2D_inj_and_bij {η ρ sgn C : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 8) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1)
    (hC_pos : 0 < C) (hC_bd : ∀ r : ℝ, |deriv (uniDrv_chiIn η) r| ≤ C)
    (hρ_small : ρ * C ≤ 1 / 4) :
    (∀ r₁ r₂ v₁ v₂ : ℝ, |v₁| ≤ 3 / 2 → |v₂| ≤ 3 / 2 →
      uniDrv_inRad2D η ρ sgn r₁ v₁ = uniDrv_inRad2D η ρ sgn r₂ v₂ → r₁ = r₂ ∧ v₁ = v₂) ∧
    (∀ r v₁ : ℝ, |v₁| ≤ 3 / 2 →
      Function.Bijective (fderiv ℝ (fun p : ℝ × ℝ => uniDrv_inRad2D η ρ sgn p.1 p.2) (r, v₁))) := by
  have hsgn_ne : sgn ≠ 0 := fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn
  have hra_pos : 0 < 1 - 3 * η / 4 := by linarith
  have hra_le1 : 1 - 3 * η / 4 ≤ 1 := by linarith
  have hchi_lip : ∀ a b : ℝ, |uniDrv_chiIn η a - uniDrv_chiIn η b| ≤ C * |a - b| := fun a b => by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := uniDrv_chiIn η) (s := univ) (C := C)
      (fun x _ => (uniDrv_chiIn_contDiff η).differentiable (by simp) x)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hC_bd x) convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using h
  have hcos_lip : ∀ v₁ v₂ : ℝ, |Real.cos (v₁ / 8) - Real.cos (v₂ / 8)| ≤ (1 / 8) * |v₁ - v₂| := by
    intro v₁ v₂
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.cos (t / 8)) (-Real.sin (x / 8) * (1 / 8)) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => t / 8) (1 / 8) x := by
        simpa using (hasDerivAt_id x).div_const 8
      exact (Real.hasDerivAt_cos (x / 8)).comp x h1
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x : ℝ => Real.cos (x / 8)) (s := univ) (C := 1 / 8)
      (fun x _ => (hd x).differentiableAt)
      (fun x _ => by
        rw [(hd x).deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        nlinarith [Real.abs_sin_le_one (x / 8)]) convex_univ (mem_univ v₂) (mem_univ v₁)
    simpa [Real.norm_eq_abs] using h
  constructor
  · intro r₁ r₂ v₁ v₂ hv₁ hv₂ hEq
    set r_a := 1 - 3 * η / 4
    have hR : r₁ - (r_a * ρ) * uniDrv_chiIn η r₁ * Real.cos (v₁ / 8) =
        r₂ - (r_a * ρ) * uniDrv_chiIn η r₂ * Real.cos (v₂ / 8) := congrArg Prod.fst hEq
    have hI : (1 - uniDrv_chiIn η r₁) * (ρ / 8) * v₁ + uniDrv_chiIn η r₁ * ρ * Real.sin (v₁ / 8) =
        (1 - uniDrv_chiIn η r₂) * (ρ / 8) * v₂ + uniDrv_chiIn η r₂ * ρ * Real.sin (v₂ / 8) :=
      mul_left_cancel₀ hsgn_ne (congrArg Prod.snd hEq)
    have hr_le : |r₁ - r₂| ≤ (ρ / 6) * |v₁ - v₂| := by
      have hdiff : r₁ - r₂ = (r_a * ρ) * ((uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂) * Real.cos (v₁ / 8) +
          uniDrv_chiIn η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))) := by linarith
      have hsum : |(uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂) * Real.cos (v₁ / 8) +
          uniDrv_chiIn η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))| ≤
          C * |r₁ - r₂| + (1 / 8) * |v₁ - v₂| := by
        have htri := abs_add_le ((uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂) * Real.cos (v₁ / 8))
          (uniDrv_chiIn η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8)))
        have ha : |(uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂) * Real.cos (v₁ / 8)| ≤ C * |r₁ - r₂| := by
          rw [abs_mul]; nlinarith [hchi_lip r₁ r₂, Real.abs_cos_le_one (v₁ / 8), abs_nonneg (uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂)]
        have hb : |uniDrv_chiIn η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))| ≤ (1 / 8) * |v₁ - v₂| := by
          have hc2 := uniDrv_chiIn_mem_Icc η r₂
          rw [abs_mul, abs_of_nonneg hc2.1]
          nlinarith [hc2.1, hc2.2, hcos_lip v₁ v₂, abs_nonneg (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))]
        linarith
      have h1 : |r₁ - r₂| ≤ ρ * (C * |r₁ - r₂| + (1 / 8) * |v₁ - v₂|) := by
        calc |r₁ - r₂|
            = (r_a * ρ) * |(uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂) * Real.cos (v₁ / 8) +
                uniDrv_chiIn η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))| := by
                rw [hdiff, abs_mul, abs_of_pos (mul_pos hra_pos hρ0)]
          _ ≤ ρ * |(uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂) * Real.cos (v₁ / 8) +
                uniDrv_chiIn η r₂ * (Real.cos (v₁ / 8) - Real.cos (v₂ / 8))| :=
                mul_le_mul_of_nonneg_right (by nlinarith [hra_le1, hρ0] : r_a * ρ ≤ ρ) (abs_nonneg _)
          _ ≤ ρ * (C * |r₁ - r₂| + (1 / 8) * |v₁ - v₂|) := mul_le_mul_of_nonneg_left hsum hρ0.le
      have hρC : ρ * (C * |r₁ - r₂|) ≤ (1 / 4) * |r₁ - r₂| := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hρ_small (abs_nonneg _)
      nlinarith [abs_nonneg (r₁ - r₂), abs_nonneg (v₁ - v₂)]
    let fI : ℝ → ℝ := fun v =>
      (1 - uniDrv_chiIn η r₁) * (ρ / 8) * v + uniDrv_chiIn η r₁ * ρ * Real.sin (v / 8)
    have hfI_deriv : ∀ v ∈ Icc (-(3 / 2 : ℝ)) (3 / 2), (7 / 64) * ρ ≤ deriv fI v := fun v hv => by
      have hd : HasDerivAt fI
          ((1 - uniDrv_chiIn η r₁) * (ρ / 8) + uniDrv_chiIn η r₁ * (ρ / 8) * Real.cos (v / 8)) v := by
        have h1 : HasDerivAt (fun x : ℝ => (1 - uniDrv_chiIn η r₁) * (ρ / 8) * x)
            ((1 - uniDrv_chiIn η r₁) * (ρ / 8)) v := by
          simpa using (hasDerivAt_id v).const_mul ((1 - uniDrv_chiIn η r₁) * (ρ / 8))
        have h2 : HasDerivAt (fun x : ℝ => uniDrv_chiIn η r₁ * ρ * Real.sin (x / 8))
            (uniDrv_chiIn η r₁ * ρ * (Real.cos (v / 8) * (1 / 8))) v :=
          ((Real.hasDerivAt_sin (v / 8)).comp v ((hasDerivAt_id v).div_const 8)).const_mul (uniDrv_chiIn η r₁ * ρ)
        convert h1.add h2 using 1; ring
      rw [hd.deriv]
      have hcc := uniDrv_chiIn_mem_Icc η r₁
      have hcg := uniDrv_cos_eighth_ge (abs_le.mpr hv)
      have hterm2 : uniDrv_chiIn η r₁ * (ρ / 8) * (7 / 8) ≤ uniDrv_chiIn η r₁ * (ρ / 8) * Real.cos (v / 8) :=
        mul_le_mul_of_nonneg_left hcg (mul_nonneg hcc.1 (by positivity))
      nlinarith [hcc.1, hcc.2, hρ0]
    have hlow : (7 / 64) * ρ * |v₁ - v₂| ≤ |fI v₁ - fI v₂| := by
      have hmono : ∀ a b : ℝ, a ∈ Icc (-(3 / 2 : ℝ)) (3 / 2) → b ∈ Icc (-(3 / 2 : ℝ)) (3 / 2) → a ≤ b →
          (7 / 64) * ρ * (b - a) ≤ fI b - fI a := fun a b ha hb hab => by
        by_cases heq : a = b
        · subst heq; simp
        · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope fI (deriv fI) (lt_of_le_of_ne hab heq)
            (Continuous.continuousOn (by fun_prop))
            (fun x _ => ((by fun_prop : Differentiable ℝ fI).differentiableAt).hasDerivAt)
          have hcm : c ∈ Icc (-(3 / 2 : ℝ)) (3 / 2) := ⟨le_trans ha.1 hc.1.le, le_trans hc.2.le hb.2⟩
          have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
          have h1 := (eq_div_iff hba.ne').mp hslope
          nlinarith [hfI_deriv c hcm, hba]
      rcases le_total v₁ v₂ with hle | hle
      · have h := hmono v₁ v₂ (abs_le.mp hv₁) (abs_le.mp hv₂) hle
        rw [abs_sub_comm v₁ v₂, abs_sub_comm (fI v₁) (fI v₂), abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (by linarith [mul_nonneg (show 0 ≤ (7 / 64) * ρ by positivity) (sub_nonneg.mpr hle)])]
        exact h
      · have h := hmono v₂ v₁ (abs_le.mp hv₂) (abs_le.mp hv₁) hle
        rw [abs_of_nonneg (sub_nonneg.mpr hle),
          abs_of_nonneg (by linarith [mul_nonneg (show 0 ≤ (7 / 64) * ρ by positivity) (sub_nonneg.mpr hle)])]
        exact h
    have hupp : |fI v₁ - fI v₂| ≤ (1 / 16) * ρ * C * |r₁ - r₂| := by
      have hdiff : fI v₁ - fI v₂ = -(uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂) * ρ * (Real.sin (v₂ / 8) - v₂ / 8) := by
        dsimp only [fI]; linarith
      rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_pos hρ0]
      have h1 : |uniDrv_chiIn η r₁ - uniDrv_chiIn η r₂| * ρ * |Real.sin (v₂ / 8) - v₂ / 8| ≤
          (C * |r₁ - r₂|) * ρ * (1 / 16) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hchi_lip r₁ r₂) hρ0.le)
          (uniDrv_sin_sub_abs hv₂) (abs_nonneg _) (by positivity)
      have hreord : (C * |r₁ - r₂|) * ρ * (1 / 16) = (1 / 16) * ρ * C * |r₁ - r₂| := by ring
      linarith
    have hρC_le : (1 / 16) * ρ * C * |r₁ - r₂| ≤ (1 / 64) * |r₁ - r₂| := by
      have : (1 / 16) * (ρ * C) * |r₁ - r₂| ≤ (1 / 16) * (1 / 4) * |r₁ - r₂| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_small (by norm_num)) (abs_nonneg _)
      linarith
    have hv_zero : |v₁ - v₂| = 0 := by
      have hcomb : (7 / 64) * ρ * |v₁ - v₂| ≤ (1 / 64) * ((ρ / 6) * |v₁ - v₂|) := by linarith
      nlinarith [abs_nonneg (v₁ - v₂), hρ0]
    have hv_eq : v₁ = v₂ := sub_eq_zero.mp (abs_eq_zero.mp hv_zero)
    have hr_zero : |r₁ - r₂| = 0 := le_antisymm (by rw [hv_zero, mul_zero] at hr_le; exact hr_le) (abs_nonneg _)
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hr_zero), hv_eq⟩
  · intro r v₁ hv₁
    set r_a := 1 - 3 * η / 4
    let a := 1 - (r_a * ρ) * deriv (uniDrv_chiIn η) r * Real.cos (v₁ / 8)
    let b := (r_a * ρ) * uniDrv_chiIn η r * Real.sin (v₁ / 8) * (1 / 8)
    let c := sgn * (deriv (uniDrv_chiIn η) r * ρ * (Real.sin (v₁ / 8) - v₁ / 8))
    let d := sgn * ((1 - uniDrv_chiIn η r) * (ρ / 8) + uniDrv_chiIn η r * (ρ / 8) * Real.cos (v₁ / 8))
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ) + (b • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      ((c • ContinuousLinearMap.fst ℝ ℝ ℝ) + (d • ContinuousLinearMap.snd ℝ ℝ ℝ))
    have hfd : HasFDerivAt (fun p : ℝ × ℝ => uniDrv_inRad2D η ρ sgn p.1 p.2) L (r, v₁) := by
      have hχd : HasFDerivAt (fun p : ℝ × ℝ => uniDrv_chiIn η p.1)
          (deriv (uniDrv_chiIn η) r • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, v₁) :=
        HasDerivAt.comp_hasFDerivAt (x := (r, v₁)) (f := Prod.fst)
          ((uniDrv_chiIn_contDiff η).differentiable (by simp) r).hasDerivAt
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁)))
      have hdiv8 : HasDerivAt (fun t : ℝ => t / 8) (1 / 8) v₁ := by
        simpa using (hasDerivAt_id v₁).div_const 8
      have hcosd : HasFDerivAt (fun p : ℝ × ℝ => Real.cos (p.2 / 8))
          ((-Real.sin (v₁ / 8) * (1 / 8)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
        change HasFDerivAt ((fun t : ℝ => Real.cos (t / 8)) ∘ Prod.snd) _ (r, v₁)
        exact ((Real.hasDerivAt_cos (v₁ / 8)).comp v₁ hdiv8).comp_hasFDerivAt (r, v₁)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁)))
      have hsind : HasFDerivAt (fun p : ℝ × ℝ => Real.sin (p.2 / 8))
          ((Real.cos (v₁ / 8) * (1 / 8)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, v₁) := by
        change HasFDerivAt ((fun t : ℝ => Real.sin (t / 8)) ∘ Prod.snd) _ (r, v₁)
        exact ((Real.hasDerivAt_sin (v₁ / 8)).comp v₁ hdiv8).comp_hasFDerivAt (r, v₁)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁)))
      refine HasFDerivAt.prodMk ?_ ?_
      · have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁))).sub ((hχd.const_mul (r_a * ρ)).mul hcosd)
        refine h1.congr_fderiv ?_
        ext <;> simp [a, b] <;> ring
      · have h2 := ((((hasFDerivAt_const (1 : ℝ) (r, v₁)).sub hχd).mul_const (ρ / 8)).mul
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (r, v₁))) |>.add
            ((hχd.mul_const ρ).mul hsind)).const_mul sgn
        refine h2.congr_fderiv ?_
        ext <;> simp [c, d] <;> ring
    rw [hfd.fderiv]
    have hdet_ne : a * d - b * c ≠ 0 := by
      have hχ_bd := uniDrv_chiIn_mem_Icc η r
      have ha_lo : 3 / 4 ≤ a := by
        have h1 : |(r_a * ρ) * deriv (uniDrv_chiIn η) r * Real.cos (v₁ / 8)| ≤ 1 / 4 := by
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos hra_pos hρ0)]
          have h2 : r_a * ρ * |deriv (uniDrv_chiIn η) r| ≤ 1 / 4 :=
            (mul_le_mul_of_nonneg_right (by nlinarith [hra_le1, hρ0] : r_a * ρ ≤ ρ) (abs_nonneg _)).trans
              ((mul_le_mul_of_nonneg_left (hC_bd r) hρ0.le).trans hρ_small)
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (v₁ / 8)) (by positivity)).trans (by linarith)
        dsimp only [a]; linarith [(abs_le.mp h1).2]
      have hd_lo : (7 / 64) * ρ ≤ |d| := by
        dsimp only [d]; rw [abs_mul, hsgn, one_mul]
        have hcg := uniDrv_cos_eighth_ge hv₁
        have hterm1 : 0 ≤ (1 - uniDrv_chiIn η r) * (ρ / 8) := mul_nonneg (by linarith [hχ_bd.2]) (by positivity)
        have hterm2 : uniDrv_chiIn η r * (ρ / 8) * (7 / 8) ≤ uniDrv_chiIn η r * (ρ / 8) * Real.cos (v₁ / 8) :=
          mul_le_mul_of_nonneg_left hcg (mul_nonneg hχ_bd.1 (by positivity))
        have hnn : 0 ≤ (1 - uniDrv_chiIn η r) * (ρ / 8) + uniDrv_chiIn η r * (ρ / 8) * Real.cos (v₁ / 8) := by
          nlinarith [hterm1, hterm2, hχ_bd.1, hρ0]
        rw [abs_of_nonneg hnn]
        nlinarith [hterm2, hχ_bd.1, hχ_bd.2, hρ0]
      have hb_hi : |b| ≤ ρ / 8 := by
        dsimp only [b]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (mul_pos hra_pos hρ0),
          abs_of_nonneg hχ_bd.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        have h1 : r_a * ρ * uniDrv_chiIn η r ≤ ρ :=
          (mul_le_mul_of_nonneg_left hχ_bd.2 (by positivity)).trans (by nlinarith [hra_le1, hρ0])
        have h2 : r_a * ρ * uniDrv_chiIn η r * |Real.sin (v₁ / 8)| ≤ ρ :=
          (mul_le_mul h1 (Real.abs_sin_le_one (v₁ / 8)) (abs_nonneg _) hρ0.le).trans (by linarith)
        linarith
      have hc_hi : |c| ≤ 1 / 64 := by
        dsimp only [c]; rw [abs_mul, hsgn, one_mul, abs_mul, abs_mul, abs_of_pos hρ0]
        have h1 : |deriv (uniDrv_chiIn η) r| * ρ ≤ 1 / 4 := by nlinarith [hC_bd r, hρ0, hρ_small]
        nlinarith [uniDrv_sin_sub_abs hv₁, h1, abs_nonneg (Real.sin (v₁ / 8) - v₁ / 8), hρ0, abs_nonneg (deriv (uniDrv_chiIn η) r)]
      have had : (21 / 256) * ρ ≤ |a * d| := by
        rw [abs_mul, abs_of_nonneg (by linarith)]; nlinarith [ha_lo, hd_lo, hρ0]
      have hbc : |b * c| ≤ (1 / 512) * ρ := by
        rw [abs_mul]; nlinarith [hb_hi, hc_hi, abs_nonneg b, abs_nonneg c, hρ0]
      intro h0
      have hEq : a * d = b * c := sub_eq_zero.mp h0
      have hEq_abs : |a * d| = |b * c| := congrArg abs hEq
      nlinarith [hρ0]
    have hinj : Function.Injective (L : ℝ × ℝ → ℝ × ℝ) := fun ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h => by
      have h1 : a * (u₁ - u₂) + b * (w₁ - w₂) = 0 := by have := congrArg Prod.fst h; simp [L] at this; linarith
      have h2 : c * (u₁ - u₂) + d * (w₁ - w₂) = 0 := by have := congrArg Prod.snd h; simp [L] at this; linarith
      have hu : (a * d - b * c) * (u₁ - u₂) = 0 := by linear_combination d * h1 - b * h2
      have hw : (a * d - b * c) * (w₁ - w₂) = 0 := by linear_combination a * h2 - c * h1
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hdet_ne))
        (sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hdet_ne))
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Smooth 3-Zone Bridge Annulus Map (`p1bStep3_uniDrv_bridgeMap`)**:
Connects `(r_a • p1bStep3_polarCollarMap (1/4) ρ sgn (affDisc4DInv 0 r_a z), + i * s)` on
`[r_a, r_a + η / 32]` (`r_a = 1 - 3 * η / 4`) to `p1bStep3_polarCollarMap η ρ sgn (TW z)` on
`[1 - η / 2, 1]` via `uniDual_diagShift s (uniDrv_chiSh η ‖u‖)`! -/
def p1bStep3_uniDrv_bridgeMap (η ρ sgn s : ℝ) (TW : Euc4 → Euc4) (z : Euc4) : complexTwoSpace :=
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  if ‖u‖ ≤ 1 - 5 * η / 8 then
    let rn := uniDrv_inRad2D η ρ sgn ‖u‖ (v 1)
    ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2 + s⟩)
  else
    let pc := p1bStep3_polarCollarMap η ρ sgn (TW z)
    (pc.1, pc.2 + uniDual_diagShift s (uniDrv_chiSh η ‖u‖))

set_option maxHeartbeats 1600000 in
/-- **Complete Properties of `p1bStep3_uniDrv_bridgeMap`**:
Certifies `ContDiffOn`, `Bijective fderiv`, `InjOn`, exact inner seam agreement with `S_s`'s
polar collar (`r_a ≤ ‖u‖ ≤ r_a + η / 32`), exact outer boundary agreement (`1 - η / 2 ≤ ‖u‖`),
`Im(w) ≥ s / 2` on `‖u‖ ≤ 1 - 19 * η / 32`, and `w ≠ 0` on ALL of `r_a ≤ ‖u‖ ≤ 1` under BOTH
unrotated `subCap` and rotated `rotNegPiDivTwo.subCap`! -/
theorem p1bStep3_uniDrv_bridgeMap_props
    {η ρ sgn s C_in C_out : ℝ} {TW : Euc4 → Euc4}
    (hη0 : 0 < η) (hη8 : η < 1 / 8) (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) (hs0 : 0 < s)
    (hC_in_pos : 0 < C_in) (hC_in_bd : ∀ r : ℝ, |deriv (uniDrv_chiIn η) r| ≤ C_in)
    (hC_out_pos : 0 < C_out) (hC_out_bd : ∀ r : ℝ, |deriv (p1bStep3_collarChi η) r| ≤ C_out)
    (hρ_Cin : ρ * C_in ≤ 1 / 4) (hρ_Cout : ρ * C_out ≤ 1 / 4)
    (hρ_η : ρ < η / 32) (hρ_s : 2 * ρ ≤ s / 2)
    (hTW_cd : ContDiff ℝ ∞ TW)
    (hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
    (hTW_inj : Function.Injective TW)
    (hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
    (hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
    (hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z) :
    let r_a := 1 - 3 * η / 4
    let U_br : Set Euc4 := {z : Euc4 | 1 - 7 * η / 8 < ‖(euc4ToEuc2Prod z).1‖ ∧ |(euc4ToEuc2Prod z).2 1| < 3 / 2}
    let B := p1bStep3_uniDrv_bridgeMap η ρ sgn s TW
    IsOpen U_br ∧
    ContDiffOn ℝ ∞ B U_br ∧
    (∀ z ∈ U_br, Function.Bijective (fderiv ℝ B z)) ∧
    InjOn B {z : Euc4 | r_a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} ∧
    -- (1) Exact inner collar match on `r_a ≤ ‖u‖ ≤ r_a + η / 32`:
    (∀ z : Euc4, r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ r_a + η / 32 →
      let pc_in := p1bStep3_polarCollarMap (1 / 4) ρ sgn (affDisc4DInv 0 r_a z)
      B z = (r_a • pc_in.1, pc_in.2 + Complex.I * (s : ℂ))) ∧
    -- (2) Exact outer collar match on `1 - 17 * η / 32 ≤ ‖u‖`:
    (∀ z : Euc4, 1 - 17 * η / 32 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      B z = p1bStep3_polarCollarMap η ρ sgn (TW z)) ∧
    -- (3) Strict `Im(w) ≥ s / 2` on `r_a ≤ ‖u‖ ≤ 1 - 19 * η / 32` (`‖v‖ ≤ 1`):
    (∀ z : Euc4, r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 19 * η / 32 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → s / 2 ≤ (B z).2.im) ∧
    -- (4) Uniform radius & normal bounds on `r_a ≤ ‖u‖ ≤ 1`, `‖v‖ ≤ 1`:
    (∀ z : Euc4, r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 - 7 * η / 8 < ‖(B z).1‖ ∧ ‖(B z).1‖ ≤ 1 ∧ ‖(B z).2‖ ≤ 2 * ρ + 2 * s) ∧
    -- (5) Nonvanishing `(B z).2 ≠ 0` under unrotated `subCap` AND rotated `rotNegPiDivTwo.subCap` on `r_a ≤ ‖u‖ ≤ 1`:
    (∀ {α ρ_s : ℝ} (_hα0 : 0 < |α|) (_hα : |α| ≤ 1 / 16) (_hρs0 : 0 < ρ_s) (_hρs : ρ_s ≤ |Real.sin α| / 4)
      (z : Euc4) (v : Euc2), r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖v‖ ≤ 1 →
      ((euc4ToEuc2Prod z).2 = WithLp.toLp 2 ![ρ_s * v 0, Real.sin α + ρ_s * v 1] ∨
       (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2))
         (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, WithLp.toLp 2 ![ρ_s * v 0, Real.sin α + ρ_s * v 1])))).2) →
      (B z).2 ≠ 0) := by
  intro r_a U_br B
  have hra_pos : 0 < r_a := by dsimp [r_a]; linarith
  have hra_78 : 7 / 8 < r_a := by dsimp [r_a]; linarith
  have hUbr_open : IsOpen U_br :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))
        continuous_const)
  have hRN_in := uniDrv_inRad2D_inj_and_bij hη0 hη8 hρ0 hsgn hC_in_pos hC_in_bd hρ_Cin
  have hPol := p1bStep3_polarCollarMap_contDiff_bij_inj hη0 (by linarith) hρ0 hsgn hC_out_pos hC_out_bd hρ_Cout (by linarith)
  -- Helper: Branch 1 and Branch 2 agree identically on `1 - 21 * η / 32 ≤ ‖u‖ ≤ 1 - 19 * η / 32`!
  have hAgree_mid : ∀ z : Euc4, 1 - 21 * η / 32 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 19 * η / 32 →
      let u := (euc4ToEuc2Prod z).1
      let v := (euc4ToEuc2Prod z).2
      let rn := uniDrv_inRad2D η ρ sgn ‖u‖ (v 1)
      let pc := p1bStep3_polarCollarMap η ρ sgn (TW z)
      (((rn.1 / ‖u‖) • euc2ToComplex_A9 u, (⟨(ρ / 8) * v 0, rn.2 + s⟩ : ℂ)) : complexTwoSpace) =
        (pc.1, pc.2 + uniDual_diagShift s (uniDrv_chiSh η ‖u‖)) := by
    intro z hlo hhi
    dsimp only
    have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    have hTW : TW z = z := hTW_id z (by linarith)
    have hpc : p1bStep3_polarCollarMap η ρ sgn (TW z) =
        (euc2ToComplex_A9 (euc4ToEuc2Prod z).1,
          ⟨(ρ / 8) * (euc4ToEuc2Prod z).2 0, sgn * ((ρ / 8) * (euc4ToEuc2Prod z).2 1)⟩) := by
      rw [hTW, p1bStep3_polarCollarMap_eq_inner (by linarith)]
    have hci : uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ = 0 := uniDrv_chiIn_zero hη0 hlo
    have hcs : uniDrv_chiSh η ‖(euc4ToEuc2Prod z).1‖ = 1 := uniDrv_chiSh_one hη0 hhi
    rw [hpc, hcs, uniDual_diagShift_one le_rfl]
    dsimp only [uniDrv_inRad2D]
    rw [hci]; simp only [mul_zero, zero_mul, sub_zero, add_zero, div_self hpos.ne', one_smul, one_mul]
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp
  -- Smoothness & bijective differential on `U_br`:
  have hsgn_sq : sgn * sgn = 1 := by
    have : |sgn| ^ 2 = 1 := by rw [hsgn]; norm_num
    rw [sq_abs] at this; nlinarith
  let Lin0 : Euc4 → complexTwoSpace := fun q =>
    (euc2ToComplex_A9 (euc4ToEuc2Prod q).1,
      ⟨(ρ / 8) * (euc4ToEuc2Prod q).2 0, sgn * ((ρ / 8) * (euc4ToEuc2Prod q).2 1)⟩)
  let Lin0_inv : complexTwoSpace → Euc4 := fun p =>
    euc2ProdToEuc4 (euc2ToComplex_A9.symm p.1,
      WithLp.toLp 2 ![(8 / ρ) * p.2.re, sgn * ((8 / ρ) * p.2.im)])
  have hLin0_cd : ContDiff ℝ ∞ Lin0 := by
    refine ContDiff.prodMk (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp euc4FstCLM.contDiff) ?_
    have heq : (fun q : Euc4 => (⟨(ρ / 8) * (euc4ToEuc2Prod q).2 0,
        sgn * ((ρ / 8) * (euc4ToEuc2Prod q).2 1)⟩ : ℂ)) =
        fun q => (↑((ρ / 8) * (euc4ToEuc2Prod q).2 0) : ℂ) +
          ↑(sgn * ((ρ / 8) * (euc4ToEuc2Prod q).2 1)) * Complex.I := by
      funext q; apply Complex.ext <;> simp
    rw [heq]
    have h0 : ContDiff ℝ ∞ (fun q : Euc4 => (ρ / 8) * (euc4ToEuc2Prod q).2 0) :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
    have h1 : ContDiff ℝ ∞ (fun q : Euc4 => sgn * ((ρ / 8) * (euc4ToEuc2Prod q).2 1)) :=
      contDiff_const.mul (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff))
    exact (Complex.ofRealCLM.contDiff.comp h0).add ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)
  have hLin0inv_cd : ContDiff ℝ ∞ Lin0_inv := by
    refine euc2ProdToEuc4CLM.contDiff.comp (ContDiff.prodMk
      (euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp contDiff_fst) ?_)
    have hvec : ContDiff ℝ ∞ (fun p : complexTwoSpace =>
        (fun i : Fin 2 => ![(8 / ρ) * p.2.re, sgn * ((8 / ρ) * p.2.im)] i)) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)
      · exact contDiff_const.mul (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd))
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hvec
  have hLin0_left : ∀ q : Euc4, Lin0_inv (Lin0 q) = q := by
    intro q
    dsimp only [Lin0, Lin0_inv]
    rw [LinearIsometryEquiv.symm_apply_apply]
    have hv : WithLp.toLp 2 ![(8 / ρ) * ((ρ / 8) * (euc4ToEuc2Prod q).2 0),
        sgn * ((8 / ρ) * (sgn * ((ρ / 8) * (euc4ToEuc2Prod q).2 1)))] = (euc4ToEuc2Prod q).2 := by
      ext i; fin_cases i
      · change (8 / ρ) * ((ρ / 8) * (euc4ToEuc2Prod q).2 0) = (euc4ToEuc2Prod q).2 0
        field_simp [hρ0.ne']
      · change sgn * ((8 / ρ) * (sgn * ((ρ / 8) * (euc4ToEuc2Prod q).2 1))) = (euc4ToEuc2Prod q).2 1
        calc sgn * ((8 / ρ) * (sgn * ((ρ / 8) * (euc4ToEuc2Prod q).2 1)))
            = (sgn * sgn) * ((8 / ρ) * (ρ / 8)) * (euc4ToEuc2Prod q).2 1 := by ring
          _ = 1 * 1 * (euc4ToEuc2Prod q).2 1 := by rw [hsgn_sq]; field_simp [hρ0.ne']
          _ = (euc4ToEuc2Prod q).2 1 := by ring
    rw [hv, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hLin0_right : ∀ p : complexTwoSpace, Lin0 (Lin0_inv p) = p := by
    intro p
    dsimp only [Lin0, Lin0_inv]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.apply_symm_apply]
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · change (ρ / 8) * ((8 / ρ) * p.2.re) = p.2.re; field_simp [hρ0.ne']
    · change sgn * ((ρ / 8) * (sgn * ((8 / ρ) * p.2.im))) = p.2.im
      calc sgn * ((ρ / 8) * (sgn * ((8 / ρ) * p.2.im)))
          = (sgn * sgn) * ((ρ / 8) * (8 / ρ)) * p.2.im := by ring
        _ = 1 * 1 * p.2.im := by rw [hsgn_sq]; field_simp [hρ0.ne']
        _ = p.2.im := by ring
  let T_sh : complexTwoSpace → complexTwoSpace := fun p =>
    (p.1, p.2 + uniDual_diagShift s (uniDrv_chiSh η ‖p.1‖))
  let T_inv : complexTwoSpace → complexTwoSpace := fun p =>
    (p.1, p.2 - uniDual_diagShift s (uniDrv_chiSh η ‖p.1‖))
  have hT_left : ∀ p, T_inv (T_sh p) = p := fun p => by simp [T_sh, T_inv]
  have hT_right : ∀ p, T_sh (T_inv p) = p := fun p => by simp [T_sh, T_inv]
  have hB_reg : ∀ z ∈ U_br, ContDiffAt ℝ ∞ B z ∧ Function.Bijective (fderiv ℝ B z) := by
    intro z hz
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 - 5 * η / 8
    · -- Pure Branch 1 neighborhood (`‖q.1‖ < 1 - 5 * η / 8`):
      let G1 : Euc4 → complexTwoSpace := fun q =>
        let u := (euc4ToEuc2Prod q).1
        let v := (euc4ToEuc2Prod q).2
        let rn := uniDrv_inRad2D η ρ sgn ‖u‖ (v 1)
        ((rn.1 / ‖u‖) • euc2ToComplex_A9 u, ⟨(ρ / 8) * v 0, rn.2 + s⟩)
      have hev : B =ᶠ[𝓝 z] G1 := by
        filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hlt] with q hq
        exact if_pos hq.le
      have hu_ne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
      have hnorm_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖) z :=
        (contDiffAt_norm ℝ hu_ne).comp z euc4FstCLM.contDiff.contDiffAt
      have hv0_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 0) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      have hv1_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 1) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
      have hrn_cd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => uniDrv_inRad2D η ρ sgn p.1 p.2)
          (‖(euc4ToEuc2Prod z).1‖, (euc4ToEuc2Prod z).2 1) := by
        refine ContDiffAt.prodMk ?_ ?_
        · exact contDiffAt_fst.sub ((contDiffAt_const.mul ((uniDrv_chiIn_contDiff η).contDiffAt.comp _ contDiffAt_fst)).mul
            (Real.contDiff_cos.contDiffAt.comp _ (contDiffAt_snd.div_const 8)))
        · exact contDiffAt_const.mul ((((contDiffAt_const.sub ((uniDrv_chiIn_contDiff η).contDiffAt.comp _ contDiffAt_fst)).mul contDiffAt_const).mul contDiffAt_snd).add
            ((((uniDrv_chiIn_contDiff η).contDiffAt.comp _ contDiffAt_fst).mul contDiffAt_const).mul
              (Real.contDiff_sin.contDiffAt.comp _ (contDiffAt_snd.div_const 8))))
      have hrn_comp : ContDiffAt ℝ ∞ (fun q : Euc4 => uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod q).1‖ ((euc4ToEuc2Prod q).2 1)) z :=
        ContDiffAt.comp (f := fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1))
          (g := fun p : ℝ × ℝ => uniDrv_inRad2D η ρ sgn p.1 p.2) z hrn_cd (hnorm_cd.prodMk hv1_cd)
      have hG1_cd : ContDiffAt ℝ ∞ G1 z := by
        refine ContDiffAt.prodMk ?_ ?_
        · exact ((contDiffAt_fst.comp _ hrn_comp).div hnorm_cd hu_pos.ne').smul
            (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp euc4FstCLM.contDiff).contDiffAt
        · have hre : ContDiffAt ℝ ∞ (fun q : Euc4 => (ρ / 8) * (euc4ToEuc2Prod q).2 0) z := contDiffAt_const.mul hv0_cd
          have him : ContDiffAt ℝ ∞ (fun q : Euc4 => (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod q).1‖ ((euc4ToEuc2Prod q).2 1)).2 + s) z :=
            (contDiffAt_snd.comp _ hrn_comp).add contDiffAt_const
          have heq : (fun q : Euc4 => (⟨(ρ / 8) * (euc4ToEuc2Prod q).2 0,
              (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod q).1‖ ((euc4ToEuc2Prod q).2 1)).2 + s⟩ : ℂ)) =
              fun q => (↑((ρ / 8) * (euc4ToEuc2Prod q).2 0) : ℂ) +
                ↑((uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod q).1‖ ((euc4ToEuc2Prod q).2 1)).2 + s) * Complex.I := by
            funext q; apply Complex.ext <;> simp
          rw [heq]
          exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hre).add
            ((Complex.ofRealCLM.contDiff.contDiffAt.comp z him).mul contDiffAt_const)
      refine ⟨hG1_cd.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq]
      have hrn1_pos : 0 < (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 := by
        dsimp only [uniDrv_inRad2D]
        have hc := uniDrv_chiIn_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
        have hcos := Real.abs_cos_le_one ((euc4ToEuc2Prod z).2 1 / 8)
        have h1 : (1 - 3 * η / 4) * ρ * uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ ρ := by
          have h2 : uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ 1 := by
            nlinarith [(abs_le.mp hcos).2, hc.1, hc.2]
          have h3 : (1 - 3 * η / 4) * ρ * (uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) ≤
              (1 - 3 * η / 4) * ρ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          nlinarith [hρ0, hη0, hη8]
        linarith [hz.1]
      have hinj : Function.Injective (fderiv ℝ G1 z) := by
        let u₀ := (euc4ToEuc2Prod z).1
        let v₀ := (euc4ToEuc2Prod z).2
        let F2 : ℝ × ℝ → ℝ × ℝ := fun p => uniDrv_inRad2D η ρ sgn p.1 p.2
        have hF2_bij := hRN_in.2 ‖u₀‖ (v₀ 1) (le_of_lt hz.2)
        have hG1_diff : DifferentiableAt ℝ G1 z := hG1_cd.differentiableAt (by simp)
        intro w₁ w₂ hEq
        have hker : fderiv ℝ G1 z (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
        suffices h0 : w₁ - w₂ = 0 from sub_eq_zero.mp h0
        set w := w₁ - w₂
        let wu := (euc4ToEuc2Prod w).1
        let wv := (euc4ToEuc2Prod w).2
        have hwv0 : wv 0 = 0 := by
          have hcomp : HasFDerivAt (fun q : Euc4 => (G1 q).2.re)
              ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).comp (fderiv ℝ G1 z)) z :=
            (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z hG1_diff.hasFDerivAt
          have hd : HasFDerivAt (fun q : Euc4 => (G1 q).2.re)
              ((ρ / 8) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM)) z :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).hasFDerivAt.const_mul (ρ / 8)
          have hval := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (hd.unique hcomp)
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, hker, map_zero, smul_eq_mul] at hval
          exact (mul_eq_zero.mp hval).resolve_left (by positivity)
        have hnorm_fd : HasFDerivAt (fun q : Euc4 => ‖(euc4ToEuc2Prod q).1‖)
            (((‖u₀‖⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM) z := by
          have hsq : HasFDerivAt (fun x : Euc2 => @inner ℝ _ _ x x) ((2 : ℝ) • innerSL ℝ u₀) u₀ := by
            refine ((hasFDerivAt_id (𝕜 := ℝ) u₀).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) u₀)).congr_fderiv ?_
            ext x; simp [real_inner_comm x u₀]; ring
          have hpos_in : 0 < @inner ℝ _ _ u₀ u₀ := by
            rw [real_inner_self_eq_norm_sq]; exact pow_pos hu_pos 2
          have hsqrt := (Real.hasDerivAt_sqrt hpos_in.ne').comp_hasFDerivAt
            (f := fun x : Euc2 => @inner ℝ _ _ x x) u₀ hsq
          have hnorm_u : HasFDerivAt (fun x : Euc2 => ‖x‖) ((‖u₀‖⁻¹ : ℝ) • innerSL ℝ u₀) u₀ := by
            have hEqf : (Real.sqrt ∘ fun x : Euc2 => @inner ℝ _ _ x x) = fun x => ‖x‖ := funext fun x => by
              simp [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
            rw [hEqf] at hsqrt
            refine hsqrt.congr_fderiv ?_
            ext x; simp only [smul_apply, real_inner_self_eq_norm_sq,
              Real.sqrt_sq (norm_nonneg u₀), smul_eq_mul]
            field_simp [hu_pos.ne']
          exact hnorm_u.comp z euc4FstCLM.hasFDerivAt
        have hpair_fd : HasFDerivAt (fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1))
            ((((‖u₀‖⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM).prod
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)) z :=
          hnorm_fd.prodMk ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).hasFDerivAt
        have hG1_1_norm : (fun q : Euc4 => ‖(G1 q).1‖) =ᶠ[𝓝 z] fun q => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 := by
          have h1 : ∀ᶠ q in 𝓝 z, 0 < ‖(euc4ToEuc2Prod q).1‖ :=
            (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hu_pos
          have h2 : ∀ᶠ q in 𝓝 z, 0 < (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 :=
            (continuous_fst.continuousAt.comp hrn_comp.continuousAt).eventually (isOpen_Ioi.mem_nhds hrn1_pos)
          filter_upwards [h1, h2] with q hq1 hq2
          dsimp only [G1, F2]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hq2.le hq1.le), LinearIsometryEquiv.norm_map,
            div_mul_cancel₀ _ hq1.ne']
        have hF2_diff : DifferentiableAt ℝ F2 (‖u₀‖, v₀ 1) := hrn_cd.differentiableAt (by simp)
        have hcomp_F2 : HasFDerivAt (fun q : Euc4 => F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1))
            ((fderiv ℝ F2 (‖u₀‖, v₀ 1)).comp ((((‖u₀‖⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM).prod
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM))) z := by
          change HasFDerivAt (F2 ∘ fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)) _ z
          exact hF2_diff.hasFDerivAt.comp z hpair_fd
        have hF2_val_zero : fderiv ℝ F2 (‖u₀‖, v₀ 1) (‖u₀‖⁻¹ * @inner ℝ _ _ u₀ wu, wv 1) = 0 := by
          have hfst0 : (fderiv ℝ F2 (‖u₀‖, v₀ 1) (‖u₀‖⁻¹ * @inner ℝ _ _ u₀ wu, wv 1)).1 = 0 := by
            have hG1_1_ne : (G1 z).1 ≠ 0 := by
              rw [← norm_ne_zero_iff, hG1_1_norm.eq_of_nhds]; exact hrn1_pos.ne'
            have hn_diff : DifferentiableAt ℝ (fun c : ℂ => ‖c‖) (G1 z).1 :=
              (contDiffAt_norm ℝ (n := ∞) (x := (G1 z).1) hG1_1_ne).differentiableAt (by simp)
            have hnG := hn_diff.hasFDerivAt.comp z
              ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z hG1_diff.hasFDerivAt)
            have hnF := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hcomp_F2
            have hEq_fd := (hnF.congr_of_eventuallyEq hG1_1_norm).unique hnG
            have hval := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) hEq_fd
            simpa [ContinuousLinearMap.comp_apply, euc4FstCLM, euc4SndCLM, hker, wu, wv] using hval
          have hsnd0 : (fderiv ℝ F2 (‖u₀‖, v₀ 1) (‖u₀‖⁻¹ * @inner ℝ _ _ u₀ wu, wv 1)).2 = 0 := by
            have himG := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp z hG1_diff.hasFDerivAt
            have himF := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hcomp_F2).add (hasFDerivAt_const s z)
            have hEq_fd := himF.unique himG
            have hval := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) hEq_fd
            simpa [ContinuousLinearMap.comp_apply, add_apply, zero_apply, euc4FstCLM, euc4SndCLM,
              hker, wu, wv] using hval
          exact Prod.ext hfst0 hsnd0
        have hpair0 : (‖u₀‖⁻¹ * @inner ℝ _ _ u₀ wu, wv 1) = (0, 0) :=
          hF2_bij.1 (hF2_val_zero.trans (map_zero _).symm)
        have hwv1 : wv 1 = 0 := congrArg Prod.snd hpair0
        have hinner0 : @inner ℝ _ _ u₀ wu = 0 :=
          (mul_eq_zero.mp (congrArg Prod.fst hpair0)).resolve_left (inv_ne_zero hu_pos.ne')
        have hscale_deriv0 : fderiv ℝ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 / ‖(euc4ToEuc2Prod q).1‖) z w = 0 := by
          have h1 : HasFDerivAt (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1)
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ F2 (‖u₀‖, v₀ 1)).comp
                ((((‖u₀‖⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM).prod
                  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))) z :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hcomp_F2
          have hinv : HasFDerivAt (fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖)⁻¹)
              ((-(‖u₀‖ ^ 2)⁻¹ : ℝ) • (((‖u₀‖⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM)) z :=
            (hasDerivAt_inv hu_pos.ne').comp_hasFDerivAt z hnorm_fd
          have hmul := h1.mul hinv
          have hEqdiv : ((fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1) *
              (fun q : Euc4 => (‖(euc4ToEuc2Prod q).1‖)⁻¹)) =
              (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 / ‖(euc4ToEuc2Prod q).1‖) := by
            funext q; exact (div_eq_mul_inv _ _).symm
          rw [hEqdiv] at hmul
          rw [hmul.fderiv]
          have h1w : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ F2 (‖u₀‖, v₀ 1)).comp
              ((((‖u₀‖⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM).prod
                ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM)))) w = 0 := by
            change (fderiv ℝ F2 (‖u₀‖, v₀ 1) (‖u₀‖⁻¹ * @inner ℝ _ _ u₀ wu, wv 1)).1 = 0
            rw [hF2_val_zero]; rfl
          have h2w : ((((‖u₀‖⁻¹ : ℝ) • innerSL ℝ u₀).comp euc4FstCLM) w) = 0 := by
            change ‖u₀‖⁻¹ * @inner ℝ _ _ u₀ wu = 0
            rw [hinner0, mul_zero]
          simp only [add_apply, smul_apply, smul_eq_mul, h1w, h2w, mul_zero, add_zero]
        have hsc_diff : DifferentiableAt ℝ (fun q : Euc4 => (F2 (‖(euc4ToEuc2Prod q).1‖, (euc4ToEuc2Prod q).2 1)).1 / ‖(euc4ToEuc2Prod q).1‖) z :=
          ((contDiffAt_fst.comp _ hrn_comp).div hnorm_cd hu_pos.ne').differentiableAt (by simp)
        have hG1_1_fd := hsc_diff.hasFDerivAt.smul
          (euc2ToComplex_A9.toContinuousLinearEquiv.toContinuousLinearMap.comp euc4FstCLM).hasFDerivAt
        have hG1_1_comp := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp z hG1_diff.hasFDerivAt
        have hval1 := congrArg (fun L : Euc4 →L[ℝ] ℂ => L w) (hG1_1_fd.unique hG1_1_comp)
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          smul_apply, ContinuousLinearMap.comp_apply, hscale_deriv0, zero_smul,
          add_zero, hker, map_zero] at hval1
        have hwu_c : euc2ToComplex_A9 wu = 0 :=
          (smul_eq_zero.mp hval1).resolve_left (div_pos hrn1_pos hu_pos).ne'
        have hwu : wu = 0 := euc2ToComplex_A9.injective (hwu_c.trans (map_zero _).symm)
        have hwv : wv = 0 := by ext i; fin_cases i <;> [exact hwv0; exact hwv1]
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; change euc2ProdToEuc4 (wu, wv) = 0
        rw [hwu, hwv]; exact map_zero euc2ProdToEuc4CLM
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [complexTwoSpace])).mp hinj⟩
    · -- Branch 2 neighborhood (`1 - 5 * η / 8 ≤ ‖z.1‖`, so `1 - 21 * η / 32 < ‖z.1‖`):
      push Not at hlt
      let G2 : Euc4 → complexTwoSpace := fun q =>
        let pc := p1bStep3_polarCollarMap η ρ sgn (TW q)
        (pc.1, pc.2 + uniDual_diagShift s (uniDrv_chiSh η ‖(euc4ToEuc2Prod q).1‖))
      have hevG2 : B =ᶠ[𝓝 z] G2 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds
          (show 1 - 21 * η / 32 < ‖(euc4ToEuc2Prod z).1‖ by linarith)] with q hq
        dsimp only [B, p1bStep3_uniDrv_bridgeMap, G2]
        split_ifs with hle
        · exact hAgree_mid q hq.le (by linarith)
        · rfl
      by_cases hmid : ‖(euc4ToEuc2Prod z).1‖ < 1 - η / 2
      · -- Subcase 2a (`1 - 5 * η / 8 ≤ ‖z.1‖ < 1 - η / 2`): `G2 =ᶠ[𝓝 z] T_sh ∘ Lin0`!
        have hevT : B =ᶠ[𝓝 z] T_sh ∘ Lin0 := by
          refine hevG2.trans ?_
          have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < 1 - η / 2} :=
            isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
          filter_upwards [hO.mem_nhds hmid] with q hq
          dsimp only [G2, Function.comp_apply, T_sh, Lin0]
          rw [hTW_id q hq.le, p1bStep3_polarCollarMap_eq_inner hq.le, LinearIsometryEquiv.norm_map]
        have hp_ne : (Lin0 z).1 ≠ 0 := norm_ne_zero_iff.mp (by
          dsimp only [Lin0]; rw [LinearIsometryEquiv.norm_map]; exact hu_pos.ne')
        have hdiag_cd : ∀ p : complexTwoSpace, p.1 ≠ 0 →
            ContDiffAt ℝ ∞ (fun q : complexTwoSpace => uniDual_diagShift s (uniDrv_chiSh η ‖q.1‖)) p := fun p hp =>
          (uniDual_diagShift_contDiff s).contDiffAt.comp _
            ((uniDrv_chiSh_contDiff η).contDiffAt.comp _ ((contDiffAt_norm ℝ hp).comp p contDiffAt_fst))
        have hT_cd : ContDiffAt ℝ ∞ T_sh (Lin0 z) :=
          contDiffAt_fst.prodMk (contDiffAt_snd.add (hdiag_cd (Lin0 z) hp_ne))
        have hTi_cd : ContDiffAt ℝ ∞ T_inv (T_sh (Lin0 z)) :=
          contDiffAt_fst.prodMk (contDiffAt_snd.sub (hdiag_cd (T_sh (Lin0 z)) hp_ne))
        have hT_bij : Function.Bijective (fderiv ℝ T_sh (Lin0 z)) := by
          have h1 := fderiv_comp (Lin0 z) (hTi_cd.differentiableAt (by simp)) (hT_cd.differentiableAt (by simp))
          have hL : T_inv ∘ T_sh = id := funext hT_left
          rw [hL, fderiv_id] at h1
          have h2 := fderiv_comp (T_sh (Lin0 z))
            (by rw [hT_left]; exact hT_cd.differentiableAt (by simp)) (hTi_cd.differentiableAt (by simp))
          have hR : T_sh ∘ T_inv = id := funext hT_right
          rw [hR, fderiv_id, hT_left] at h2
          exact ⟨Function.LeftInverse.injective fun v => by simpa using congrArg (fun L => L v) h1.symm,
                 Function.RightInverse.surjective fun v => by simpa using congrArg (fun L => L v) h2.symm⟩
        have hLin0_bij : Function.Bijective (fderiv ℝ Lin0 z) := by
          have h1 := fderiv_comp z (hLin0inv_cd.differentiable (by simp) _) (hLin0_cd.differentiable (by simp) z)
          have hL : Lin0_inv ∘ Lin0 = id := funext hLin0_left
          rw [hL, fderiv_id] at h1
          have h2 := fderiv_comp (Lin0 z) (hLin0_cd.differentiable (by simp) _) (hLin0inv_cd.differentiable (by simp) _)
          have hR : Lin0 ∘ Lin0_inv = id := funext hLin0_right
          rw [hR, fderiv_id, hLin0_left] at h2
          exact ⟨Function.LeftInverse.injective fun v => by simpa using congrArg (fun L => L v) h1.symm,
                 Function.RightInverse.surjective fun v => by simpa using congrArg (fun L => L v) h2.symm⟩
        refine ⟨(hT_cd.comp z hLin0_cd.contDiffAt).congr_of_eventuallyEq hevT, ?_⟩
        rw [hevT.fderiv_eq, fderiv_comp z (hT_cd.differentiableAt (by simp)) (hLin0_cd.differentiable (by simp) z)]
        exact hT_bij.comp hLin0_bij
      · -- Subcase 2b (`1 - η / 2 ≤ ‖z.1‖`, so `1 - 17 * η / 32 < ‖z.1‖`): `B =ᶠ[𝓝 z] p1bStep3_polarCollarMap ∘ TW`!
        push Not at hmid
        have hevP : B =ᶠ[𝓝 z] p1bStep3_polarCollarMap η ρ sgn ∘ TW := by
          refine hevG2.trans ?_
          filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds
            (show 1 - 17 * η / 32 < ‖(euc4ToEuc2Prod z).1‖ by linarith)] with q hq
          have hq' : 1 - 17 * η / 32 ≤ ‖(euc4ToEuc2Prod q).1‖ := le_of_lt hq
          dsimp only [G2, Function.comp_apply]
          rw [uniDrv_chiSh_zero hη0 hq', uniDual_diagShift_zero le_rfl, add_zero]
        have hTWz_U : TW z ∈ {q : Euc4 | |(euc4ToEuc2Prod q).2 1| < 3 / 2} := by
          change |(euc4ToEuc2Prod (TW z)).2 1| < 3 / 2; rw [hTW_snd]; exact hz.2
        have hPol_cd : ContDiffAt ℝ ∞ (p1bStep3_polarCollarMap η ρ sgn) (TW z) :=
          hPol.2.1.contDiffAt (hPol.1.mem_nhds hTWz_U)
        refine ⟨(hPol_cd.comp z hTW_cd.contDiffAt).congr_of_eventuallyEq hevP, ?_⟩
        rw [hevP.fderiv_eq, fderiv_comp z (hPol_cd.differentiableAt (by simp)) (hTW_cd.differentiable (by simp) z)]
        exact (hPol.2.2.1 (TW z) hTWz_U).comp (hTW_bij z)
  -- Helper: strict lower bound `1 - η / 2 < (p1bStep3_radNorm2D η ρ sgn r v₁).1` for `r > 1 - η / 2`:
  have hRad_gt_outer : ∀ r v₁ : ℝ, 1 - η / 2 < r →
      1 - η / 2 < (p1bStep3_radNorm2D η ρ sgn r v₁).1 := by
    intro r v₁ hr
    let g : ℝ → ℝ := fun t => t - ρ * p1bStep3_collarChi η t * Real.cos (v₁ / 8)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 - ρ * deriv (p1bStep3_collarChi η) t * Real.cos (v₁ / 8)) t := fun t => by
      have h1 := ((p1bStep3_collarChi_contDiff η).differentiable (by simp) t).hasDerivAt
      have h2 := ((h1.const_mul ρ).mul_const (Real.cos (v₁ / 8)))
      exact (hasDerivAt_id t).sub h2
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => 1 - ρ * deriv (p1bStep3_collarChi η) t * Real.cos (v₁ / 8))
      hr hg_cont.continuousOn (fun t _ => hg_deriv t)
    have hdiff_pos : 0 < r - (1 - η / 2) := sub_pos.mpr hr
    have hslope_ge : 3 / 4 ≤ 1 - ρ * deriv (p1bStep3_collarChi η) c * Real.cos (v₁ / 8) := by
      have h1 : |ρ * deriv (p1bStep3_collarChi η) c * Real.cos (v₁ / 8)| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos hρ0]
        have h2 : ρ * |deriv (p1bStep3_collarChi η) c| ≤ 1 / 4 :=
          (mul_le_mul_of_nonneg_left (hC_out_bd c) hρ0.le).trans hρ_Cout
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (v₁ / 8)) (by positivity)).trans (by linarith)
      linarith [(abs_le.mp h1).2]
    have hg0 : g (1 - η / 2) = 1 - η / 2 := by
      dsimp only [g]; rw [p1bStep3_collarChi_zero hη0 le_rfl]; ring
    have hmul := (eq_div_iff hdiff_pos.ne').mp hslope
    change 1 - η / 2 < g r
    nlinarith
  -- Helper: compute `‖(B z).1‖` in all 3 zones on `r_a ≤ ‖z.1‖`, `|z.2 1| ≤ 3 / 2`:
  have hB1_zoneA : ∀ z : Euc4, r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 5 * η / 8 →
      |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2 →
      ‖(B z).1‖ = (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 ∧
      0 < (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 ∧
      ‖(B z).1‖ ≤ 1 - 5 * η / 8 := by
    intro z hlo hhi hv1
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    have hrn_pos : 0 < (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 := by
      dsimp only [uniDrv_inRad2D]
      have hc := uniDrv_chiIn_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
      have hcos := Real.abs_cos_le_one ((euc4ToEuc2Prod z).2 1 / 8)
      have h1 : (1 - 3 * η / 4) * ρ * uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ ρ := by
        have h2 : uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ 1 := by
          nlinarith [(abs_le.mp hcos).2, hc.1, hc.2]
        have h3 : (1 - 3 * η / 4) * ρ * (uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) ≤
            (1 - 3 * η / 4) * ρ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        nlinarith [hρ0, hη0, hη8]
      linarith
    have hrn_le : (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 ≤ ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [uniDrv_inRad2D]
      have hcos := uniDrv_cos_eighth_ge hv1
      have hc := uniDrv_chiIn_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
      have hnn : 0 ≤ (1 - 3 * η / 4) * ρ * uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - 3 * η / 4) hρ0.le) hc.1) (by linarith)
      linarith
    have hnorm : ‖(B z).1‖ = (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).1 := by
      dsimp only [B, p1bStep3_uniDrv_bridgeMap]; rw [if_pos hhi]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn_pos.le hu_pos.le), LinearIsometryEquiv.norm_map,
        div_mul_cancel₀ _ hu_pos.ne']
    exact ⟨hnorm, hrn_pos, hnorm ▸ hrn_le.trans hhi⟩
  have hB_zoneB : ∀ z : Euc4, 1 - 5 * η / 8 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 →
      B z = T_sh (Lin0 z) ∧ 1 - 5 * η / 8 < ‖(B z).1‖ ∧ ‖(B z).1‖ ≤ 1 - η / 2 := by
    intro z hlo hhi
    have hEq : B z = T_sh (Lin0 z) := by
      dsimp only [B, p1bStep3_uniDrv_bridgeMap, T_sh, Lin0]
      rw [if_neg (not_le.mpr hlo), hTW_id z hhi, p1bStep3_polarCollarMap_eq_inner hhi, LinearIsometryEquiv.norm_map]
    have hnorm : ‖(B z).1‖ = ‖(euc4ToEuc2Prod z).1‖ := by
      rw [hEq]; dsimp only [T_sh, Lin0]; exact LinearIsometryEquiv.norm_map _ _
    exact ⟨hEq, hnorm ▸ hlo, hnorm ▸ hhi⟩
  have hB_zoneC : ∀ z : Euc4, 1 - η / 2 < ‖(euc4ToEuc2Prod z).1‖ →
      B z = p1bStep3_polarCollarMap η ρ sgn (TW z) ∧ 1 - η / 2 < ‖(B z).1‖ := by
    intro z hlo
    have hEq : B z = p1bStep3_polarCollarMap η ρ sgn (TW z) := by
      dsimp only [B, p1bStep3_uniDrv_bridgeMap]
      rw [if_neg (by linarith), uniDrv_chiSh_zero hη0 (by linarith), uniDual_diagShift_zero le_rfl, add_zero]
    have hTW_gt : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW z)).1‖ := by rw [hTW_norm]; exact hlo
    have hrad_gt : 1 - η / 2 < (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod (TW z)).2 1)).1 :=
      hRad_gt_outer _ _ hTW_gt
    have hu_pos : 0 < ‖(euc4ToEuc2Prod (TW z)).1‖ := by linarith
    have hrad_pos : 0 < (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod (TW z)).2 1)).1 := by linarith
    have hnorm : ‖(B z).1‖ = (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod (TW z)).2 1)).1 := by
      rw [hEq, p1bStep3_polarCollarMap_eq_outer hTW_gt]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrad_pos.le hu_pos.le), LinearIsometryEquiv.norm_map,
        div_mul_cancel₀ _ hu_pos.ne']
    exact ⟨hEq, hnorm ▸ hrad_gt⟩
  -- Global `InjOn B` on `r_a ≤ ‖z.1‖`, `|z.2 1| ≤ 3 / 2` (3 disjoint `‖(B z).1‖` intervals!):
  have hB_inj : InjOn B {z : Euc4 | r_a ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ |(euc4ToEuc2Prod z).2 1| ≤ 3 / 2} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hnormEq : ‖(B z₁).1‖ = ‖(B z₂).1‖ := congrArg (fun p => ‖p.1‖) hEq
    by_cases hA1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - 5 * η / 8
    · have h1 := hB1_zoneA z₁ hz₁.1 hA1 hz₁.2
      by_cases hA2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 5 * η / 8
      · have h2 := hB1_zoneA z₂ hz₂.1 hA2 hz₂.2
        have hre : (B z₁).2.re = (B z₂).2.re := congrArg (fun p => p.2.re) hEq
        have him : (B z₁).2.im = (B z₂).2.im := congrArg (fun p => p.2.im) hEq
        dsimp only [B, p1bStep3_uniDrv_bridgeMap] at hre him
        rw [if_pos hA1, if_pos hA2] at hre him
        have hv0 : (euc4ToEuc2Prod z₁).2 0 = (euc4ToEuc2Prod z₂).2 0 :=
          mul_left_cancel₀ (by positivity : ρ / 8 ≠ 0) hre
        have hrnEq : uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z₁).1‖ ((euc4ToEuc2Prod z₁).2 1) =
            uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z₂).1‖ ((euc4ToEuc2Prod z₂).2 1) :=
          Prod.ext (by linarith [h1.1, h2.1, hnormEq]) (by linarith)
        obtain ⟨hnorm_u, hv1⟩ := hRN_in.1 _ _ _ _ hz₁.2 hz₂.2 hrnEq
        have hfst := congrArg Prod.fst hEq
        dsimp only [B, p1bStep3_uniDrv_bridgeMap] at hfst
        rw [if_pos hA1, if_pos hA2] at hfst
        have hrn1_eq : (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z₁).1‖ ((euc4ToEuc2Prod z₁).2 1)).1 =
            (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z₂).1‖ ((euc4ToEuc2Prod z₂).2 1)).1 := congrArg Prod.fst hrnEq
        rw [hrn1_eq, hnorm_u] at hfst
        have hsc_ne : (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z₂).1‖ ((euc4ToEuc2Prod z₂).2 1)).1 / ‖(euc4ToEuc2Prod z₂).1‖ ≠ 0 :=
          (div_pos h2.2.1 (by linarith [hz₂.1])).ne'
        have hu : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
          euc2ToComplex_A9.injective (smul_right_injective ℂ hsc_ne hfst)
        have hv : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
          ext i; fin_cases i <;> [exact hv0; exact hv1]
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hu hv]
      · push Not at hA2
        by_cases hB2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - η / 2
        · linarith [(hB_zoneB z₂ hA2 hB2).2.1, h1.2.2]
        · linarith [(hB_zoneC z₂ (lt_of_not_ge hB2)).2, h1.2.2]
    · push Not at hA1
      by_cases hB1 : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 1 - η / 2
      · have h1 := hB_zoneB z₁ hA1 hB1
        by_cases hA2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 5 * η / 8
        · linarith [(hB1_zoneA z₂ hz₂.1 hA2 hz₂.2).2.2, h1.2.1]
        · push Not at hA2
          by_cases hB2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - η / 2
          · have h2 := hB_zoneB z₂ hA2 hB2
            rw [h1.1, h2.1] at hEq
            have := congrArg (Lin0_inv ∘ T_inv) hEq
            simpa [Function.comp_apply, hT_left, hLin0_left] using this
          · linarith [(hB_zoneC z₂ (lt_of_not_ge hB2)).2, h1.2.2]
      · push Not at hB1
        have h1 := hB_zoneC z₁ hB1
        by_cases hA2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - 5 * η / 8
        · linarith [(hB1_zoneA z₂ hz₂.1 hA2 hz₂.2).2.2, h1.2]
        · push Not at hA2
          by_cases hB2 : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - η / 2
          · linarith [(hB_zoneB z₂ hA2 hB2).2.2, h1.2]
          · have h2 := hB_zoneC z₂ (lt_of_not_ge hB2)
            rw [h1.1, h2.1] at hEq
            have hTW1 : |(euc4ToEuc2Prod (TW z₁)).2 1| ≤ 3 / 2 := by rw [hTW_snd]; exact hz₁.2
            have hTW2 : |(euc4ToEuc2Prod (TW z₂)).2 1| ≤ 3 / 2 := by rw [hTW_snd]; exact hz₂.2
            exact hTW_inj (hPol.2.2.2 hTW1 hTW2 hEq)
  -- Property (1): Exact inner collar match on `r_a ≤ ‖u‖ ≤ r_a + η / 32`:
  have hProp1 : ∀ z : Euc4, r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ r_a + η / 32 →
      let pc_in := p1bStep3_polarCollarMap (1 / 4) ρ sgn (affDisc4DInv 0 r_a z)
      B z = (r_a • pc_in.1, pc_in.2 + Complex.I * (s : ℂ)) := by
    intro z hlo hhi pc_in
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    have hle58 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 5 * η / 8 := by dsimp [r_a] at hhi; linarith
    have hci1 : uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ = 1 :=
      uniDrv_chiIn_one hη0 (by dsimp [r_a] at hhi; linarith)
    have haff1 : (euc4ToEuc2Prod (affDisc4DInv 0 r_a z)).1 = r_a⁻¹ • (euc4ToEuc2Prod z).1 := by
      simp [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4]
    have haff2 : (euc4ToEuc2Prod (affDisc4DInv 0 r_a z)).2 = (euc4ToEuc2Prod z).2 := by
      simp [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4]
    have haff_norm : ‖(euc4ToEuc2Prod (affDisc4DInv 0 r_a z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ / r_a := by
      rw [haff1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hra_pos.le), inv_mul_eq_div]
    have haff_ge1 : 1 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv 0 r_a z)).1‖ := by
      rw [haff_norm]; exact (one_le_div hra_pos).mpr hlo
    have hpc_eq : pc_in =
        (((‖(euc4ToEuc2Prod z).1‖ / r_a - ρ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) /
            (‖(euc4ToEuc2Prod z).1‖ / r_a)) • euc2ToComplex_A9 (r_a⁻¹ • (euc4ToEuc2Prod z).1),
          ⟨(ρ / 8) * (euc4ToEuc2Prod z).2 0, sgn * (ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8))⟩) := by
      dsimp only [pc_in]
      rw [p1bStep3_polarCollarMap_eq_outer (by linarith : 1 - (1 / 4 : ℝ) / 2 < ‖(euc4ToEuc2Prod (affDisc4DInv 0 r_a z)).1‖)]
      rw [haff1, haff2, show ‖r_a⁻¹ • (euc4ToEuc2Prod z).1‖ = ‖(euc4ToEuc2Prod z).1‖ / r_a by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hra_pos.le), inv_mul_eq_div]]
      dsimp only [p1bStep3_radNorm2D]
      rw [p1bStep3_collarChi_one (by norm_num : (0 : ℝ) < 1 / 4) (by rw [← haff_norm]; linarith)]
      simp only [mul_one, sub_self, zero_mul, zero_add, one_mul]
    dsimp only [B, p1bStep3_uniDrv_bridgeMap]; rw [if_pos hle58, hpc_eq]
    dsimp only [uniDrv_inRad2D]; rw [hci1]
    simp only [mul_one, sub_self, zero_mul, zero_add, one_mul, map_smul, smul_smul]
    apply Prod.ext
    · change ((‖(euc4ToEuc2Prod z).1‖ - r_a * ρ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) / ‖(euc4ToEuc2Prod z).1‖) •
          euc2ToComplex_A9 (euc4ToEuc2Prod z).1 =
        (r_a * (((‖(euc4ToEuc2Prod z).1‖ / r_a - ρ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) /
          (‖(euc4ToEuc2Prod z).1‖ / r_a)) * r_a⁻¹)) • euc2ToComplex_A9 (euc4ToEuc2Prod z).1
      congr 1
      field_simp [hra_pos.ne', hu_pos.ne']
    · apply Complex.ext <;> simp
  -- Property (2): Exact outer collar match on `1 - 17 * η / 32 ≤ ‖u‖`:
  have hProp2 : ∀ z : Euc4, 1 - 17 * η / 32 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      B z = p1bStep3_polarCollarMap η ρ sgn (TW z) := by
    intro z hlo
    dsimp only [B, p1bStep3_uniDrv_bridgeMap]
    rw [if_neg (by linarith), uniDrv_chiSh_zero hη0 hlo, uniDual_diagShift_zero le_rfl, add_zero]
  -- Property (3): Strict `Im(w) ≥ s / 2` on `r_a ≤ ‖u‖ ≤ 1 - 19 * η / 32`, `‖v‖ ≤ 1`:
  have hProp3 : ∀ z : Euc4, r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 19 * η / 32 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → s / 2 ≤ (B z).2.im := by
    intro z _ hhi hv
    have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hv
    dsimp only [B, p1bStep3_uniDrv_bridgeMap]
    by_cases hle58 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 5 * η / 8
    · rw [if_pos hle58]
      change s / 2 ≤ (uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).2 + s
      dsimp only [uniDrv_inRad2D]
      have hc := uniDrv_chiIn_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
      have habs : |sgn * ((1 - uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖) * (ρ / 8) * (euc4ToEuc2Prod z).2 1 +
          uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8))| ≤ ρ := by
        rw [abs_mul, hsgn, one_mul]
        have htri := abs_add_le ((1 - uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖) * (ρ / 8) * (euc4ToEuc2Prod z).2 1)
          (uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8))
        have ha : |(1 - uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖) * (ρ / 8) * (euc4ToEuc2Prod z).2 1| ≤
            (1 - uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖) * ρ := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hc.2]), abs_of_pos (by positivity : 0 < ρ / 8)]
          exact (mul_le_mul_of_nonneg_left hv1 (mul_nonneg (by linarith [hc.2]) (by positivity))).trans (by nlinarith [hc.2, hρ0])
        have hb : |uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8)| ≤
            uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * ρ := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_pos hρ0]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg hc.1 hρ0.le)).trans (by linarith)
        linarith
      linarith [(abs_le.mp habs).1, hρ_s]
    · rw [if_neg hle58, hTW_id z (by linarith), p1bStep3_polarCollarMap_eq_inner (by linarith),
        uniDrv_chiSh_one hη0 hhi, uniDual_diagShift_one le_rfl]
      simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add]
      have habs : |sgn * ((ρ / 8) * (euc4ToEuc2Prod z).2 1)| ≤ ρ / 8 := by
        rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith [hρ0, hv1]
      linarith [(abs_le.mp habs).1, hρ_s]
  -- Property (4): Uniform radius & normal bounds on `r_a ≤ ‖u‖ ≤ 1`, `‖v‖ ≤ 1`:
  have hProp4 : ∀ z : Euc4, r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      1 - 7 * η / 8 < ‖(B z).1‖ ∧ ‖(B z).1‖ ≤ 1 ∧ ‖(B z).2‖ ≤ 2 * ρ + 2 * s := by
    intro z hlo hhi hv
    have hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hv
    have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hv
    have hnorm_c : ∀ w : ℂ, ‖w‖ ≤ |w.re| + |w.im| := fun w => by
      have hsq : ‖w‖ ^ 2 ≤ (|w.re| + |w.im|) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have h1 : w.re * w.re = |w.re| ^ 2 := by rw [sq_abs]; ring
        have h2 : w.im * w.im = |w.im| ^ 2 := by rw [sq_abs]; ring
        nlinarith [abs_nonneg w.re, abs_nonneg w.im]
      nlinarith [norm_nonneg w, abs_nonneg w.re, abs_nonneg w.im]
    by_cases hA : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 5 * η / 8
    · have h1 := hB1_zoneA z hlo hA (hv1.trans (by norm_num))
      refine ⟨?_, by linarith [h1.2.2], ?_⟩
      · rw [h1.1]; dsimp only [uniDrv_inRad2D]
        have hc := uniDrv_chiIn_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
        have hle : (1 - 3 * η / 4) * ρ * uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ ρ := by
          have hcos := Real.cos_le_one ((euc4ToEuc2Prod z).2 1 / 8)
          have h2 : uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) ≤ 1 := by
            nlinarith [hcos, hc.1, hc.2]
          have h3 : (1 - 3 * η / 4) * ρ * (uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8)) ≤
              (1 - 3 * η / 4) * ρ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
          nlinarith [hρ0, hη0, hη8]
        dsimp [r_a] at hlo; linarith
      · refine (hnorm_c _).trans ?_
        dsimp only [B, p1bStep3_uniDrv_bridgeMap]; rw [if_pos hA]
        have hre : |(ρ / 8) * (euc4ToEuc2Prod z).2 0| ≤ ρ / 8 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith [hρ0, hv0]
        have hc := uniDrv_chiIn_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
        have hrn2 : |(uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).2| ≤ ρ := by
          dsimp only [uniDrv_inRad2D]; rw [abs_mul, hsgn, one_mul]
          have htri := abs_add_le ((1 - uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖) * (ρ / 8) * (euc4ToEuc2Prod z).2 1)
            (uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8))
          have ha : |(1 - uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖) * (ρ / 8) * (euc4ToEuc2Prod z).2 1| ≤
              (1 - uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖) * ρ := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hc.2]), abs_of_pos (by positivity : 0 < ρ / 8)]
            exact (mul_le_mul_of_nonneg_left hv1 (mul_nonneg (by linarith [hc.2]) (by positivity))).trans (by nlinarith [hc.2, hρ0])
          have hb : |uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8)| ≤
              uniDrv_chiIn η ‖(euc4ToEuc2Prod z).1‖ * ρ := by
            rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_pos hρ0]
            exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg hc.1 hρ0.le)).trans (by linarith)
          linarith
        have him : |(uniDrv_inRad2D η ρ sgn ‖(euc4ToEuc2Prod z).1‖ ((euc4ToEuc2Prod z).2 1)).2 + s| ≤ ρ + s :=
          (abs_add_le _ _).trans (by rw [abs_of_pos hs0]; linarith)
        linarith
    · push Not at hA
      have hpc2_norm : ‖(p1bStep3_polarCollarMap η ρ sgn (TW z)).2‖ ≤ 2 * ρ := by
        refine (hnorm_c _).trans ?_
        by_cases hle : ‖(euc4ToEuc2Prod (TW z)).1‖ ≤ 1 - η / 2
        · rw [p1bStep3_polarCollarMap_eq_inner hle, hTW_snd]
          have hre : |(ρ / 8) * (euc4ToEuc2Prod z).2 0| ≤ ρ / 8 := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith [hρ0, hv0]
          have him : |sgn * ((ρ / 8) * (euc4ToEuc2Prod z).2 1)| ≤ ρ / 8 := by
            rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith [hρ0, hv1]
          linarith
        · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle), hTW_snd]
          have hre : |(ρ / 8) * (euc4ToEuc2Prod z).2 0| ≤ ρ / 8 := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith [hρ0, hv0]
          have hc := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod (TW z)).1‖
          have him : |(p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod z).2 1)).2| ≤ ρ := by
            dsimp only [p1bStep3_radNorm2D]; rw [abs_mul, hsgn, one_mul]
            have htri := abs_add_le ((1 - p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖) * (ρ / 8) * (euc4ToEuc2Prod z).2 1)
              (p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8))
            have ha : |(1 - p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖) * (ρ / 8) * (euc4ToEuc2Prod z).2 1| ≤
                (1 - p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖) * ρ := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hc.2]), abs_of_pos (by positivity : 0 < ρ / 8)]
              exact (mul_le_mul_of_nonneg_left hv1 (mul_nonneg (by linarith [hc.2]) (by positivity))).trans (by nlinarith [hc.2, hρ0])
            have hb : |p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8)| ≤
                p1bStep3_collarChi η ‖(euc4ToEuc2Prod (TW z)).1‖ * ρ := by
              rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_pos hρ0]
              exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg hc.1 hρ0.le)).trans (by linarith)
            linarith
          linarith
      have hB2_norm : ‖(B z).2‖ ≤ 2 * ρ + 2 * s := by
        dsimp only [B, p1bStep3_uniDrv_bridgeMap]; rw [if_neg (not_le.mpr hA)]
        exact (norm_add_le _ _).trans (add_le_add hpc2_norm (uniDual_diagShift_norm_le hs0.le _))
      by_cases hB : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
      · have h1 := hB_zoneB z hA hB
        exact ⟨by linarith [h1.2.1], by linarith [h1.2.2], hB2_norm⟩
      · push Not at hB
        have h1 := hB_zoneC z hB
        have hTW_gt : 1 - η / 2 < ‖(euc4ToEuc2Prod (TW z)).1‖ := by rw [hTW_norm]; exact hB
        have hrad_pos : 0 < (p1bStep3_radNorm2D η ρ sgn ‖(euc4ToEuc2Prod (TW z)).1‖ ((euc4ToEuc2Prod (TW z)).2 1)).1 := by
          linarith [hRad_gt_outer _ ((euc4ToEuc2Prod (TW z)).2 1) hTW_gt]
        have hle1 : ‖(B z).1‖ ≤ 1 := by
          rw [h1.1, p1bStep3_polarCollarMap_eq_outer hTW_gt, norm_smul,
            Real.norm_of_nonneg (div_nonneg hrad_pos.le (by linarith : 0 ≤ ‖(euc4ToEuc2Prod (TW z)).1‖)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖(euc4ToEuc2Prod (TW z)).1‖ ≠ 0)]
          dsimp only [p1bStep3_radNorm2D]
          rw [hTW_norm, hTW_snd]
          have hcos := uniDrv_cos_eighth_ge (hv1.trans (by norm_num))
          have hc := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod z).1‖
          have hnn : 0 ≤ ρ * p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖ * Real.cos ((euc4ToEuc2Prod z).2 1 / 8) :=
            mul_nonneg (mul_nonneg hρ0.le hc.1) (by linarith)
          linarith
        exact ⟨by linarith [h1.2], hle1, hB2_norm⟩
  -- Property (5): Nonvanishing `(B z).2 ≠ 0` under unrotated AND rotated `subCap`:
  have hProp5 : ∀ {α ρ_s : ℝ} (_hα0 : 0 < |α|) (_hα : |α| ≤ 1 / 16) (_hρs0 : 0 < ρ_s) (_hρs : ρ_s ≤ |Real.sin α| / 4)
      (z : Euc4) (v : Euc2), r_a ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖v‖ ≤ 1 →
      ((euc4ToEuc2Prod z).2 = WithLp.toLp 2 ![ρ_s * v 0, Real.sin α + ρ_s * v 1] ∨
       (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod (collarRotMap (-(Real.pi / 2))
         (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, WithLp.toLp 2 ![ρ_s * v 0, Real.sin α + ρ_s * v 1])))).2) →
      (B z).2 ≠ 0 := by
    intro α ρ_s hα0 hα hρs0 hρs z v hlo _ hv hside
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
    have hsin_le : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
    have hvec_norm : ‖(WithLp.toLp 2 ![ρ_s * v 0, Real.sin α + ρ_s * v 1] : Euc2)‖ ≤ 1 := by
      have h0 : |ρ_s * v 0| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos hρs0]; nlinarith
      have h1 : |Real.sin α + ρ_s * v 1| ≤ 5 / 64 := by
        have h1a : |ρ_s * v 1| ≤ 1 / 64 := by rw [abs_mul, abs_of_pos hρs0]; nlinarith
        linarith [abs_add_le (Real.sin α) (ρ_s * v 1)]
      have hsq : ‖(WithLp.toLp 2 ![ρ_s * v 0, Real.sin α + ρ_s * v 1] : Euc2)‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_abs (ρ_s * v 0), sq_abs (Real.sin α + ρ_s * v 1), abs_nonneg (ρ_s * v 0),
          abs_nonneg (Real.sin α + ρ_s * v 1)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![ρ_s * v 0, Real.sin α + ρ_s * v 1] : Euc2)]
    have hz2_norm : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
      rcases hside with hs | hs
      · rw [hs]; exact hvec_norm
      · rw [hs]
        simpa [collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D] using hvec_norm
    by_cases h19 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 19 * η / 32
    · have him := hProp3 z hlo h19 hz2_norm
      intro h0; rw [h0, Complex.zero_im] at him; linarith
    · push Not at h19
      dsimp only [B, p1bStep3_uniDrv_bridgeMap]; rw [if_neg (by linarith)]
      refine uniDual_diagShift_add_ne_zero hs0 ?_ ?_
      · rcases hside with hs | hs
        · have hc := uniDual_polarCollar_unrot_cone (η := η) hρ0 hsgn hα0 hα hρs0 hρs hv (hTW_snd z ▸ hs)
          exact hc.2.trans hρ_s
        · have hc := uniDual_polarCollar_rot_cone (η := η) hρ0 hsgn hα0 hα hρs0 hρs (by linarith) hv (hTW_snd z ▸ hs)
          exact hc.2.trans hρ_s
      · rcases hside with hs | hs
        · have hc := uniDual_polarCollar_unrot_cone (η := η) hρ0 hsgn hα0 hα hρs0 hρs hv (hTW_snd z ▸ hs)
          exact ne_of_lt hc.1
        · have hc := uniDual_polarCollar_rot_cone (η := η) hρ0 hsgn hα0 hα hρs0 hρs (by linarith) hv (hTW_snd z ▸ hs)
          exact (ne_of_lt hc.1).symm
  exact ⟨hUbr_open, fun z hz => (hB_reg z hz).1.contDiffWithinAt, fun z hz => (hB_reg z hz).2,
    hB_inj, hProp1, hProp2, hProp3, hProp4, hProp5⟩

end BridgeAnnulus

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_stage6_realNonneg_nbhd
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_outletCap_shiftIm
#print axioms Poincare4DModern.Core.uniDrv_inRad2D_inj_and_bij
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_bridgeMap_props
