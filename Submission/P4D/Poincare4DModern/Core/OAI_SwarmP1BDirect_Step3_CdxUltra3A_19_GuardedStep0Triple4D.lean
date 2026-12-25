import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C2a_Step0Triple4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Guarded Stage-0 local tube selection

A strengthened version of the compiled RouteB Stage-0 triple construction.
Only the Stage-1 normal tube is forced off the extra closed guard; the
higher lifted child is not required to miss it. All existing triple
geometry and exact collar data are retained.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private rb04c2_ga_rot_cast rb04c2_ga_shrink_cast rb04c2_ga_body_eq
  rb04c2_ga_caps_eq rb04c2_ga_openCaps_eq rb04c2_ga_col_of_base from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C2a_Step0Triple4D

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

attribute [local irreducible] smoothModelGropeLevel
  SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.shrinkOuterCollar

set_option maxHeartbeats 1600000 in
/-- Builds the opaque `(sc, tb, cp, st)` Step 0 stage-1 / height-4 `G_A` / `extCollar` `S_B` bundle. -/
theorem cdxUltra3A_step0_mk_guarded_triple
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet)
    (Z : Set M) (hZcl : IsClosed Z)
    (hZr1 : Disjoint Z ((C1.T6 k).Φ '' (S0.dec k).r₁.surface.image)) :
    ∃ (sc : RB04C2Sc) (tb : RB04C2Tubes S0 k i₁)
      (cp : RB04C2Sets (M := M) S0 k i₁) (st : RB04C2Stages OG.obstacleWExt),
      RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side ∧
      RB04C2GeomProp S0 k i₁ sc tb cp ∧
      RB04C2StageProp S0 k i₁ sc tb cp st ∧
      Disjoint Z st.S₁.toThickened.thickening := by
  classical
  let T6 := C1.T6 k; let dec := S0.dec k
  let r₁ := dec.r₁; let i₁d := fplus_dualStage1Outlet dec i₁
  let r₂ := dec.r₂ i₁; let r₂d := dec.r₂ i₁d
  have ha₁ : (Tower.attach r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂d : (Tower.attach r₂d (dec.h₂ i₁d)).Admissible := dec.eq₂ i₁d ▸ ha₁.sub i₁d
  have hs₁ : (Tower.attach r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hr₁_W : r₁.surface.image ⊆ T6.W := (subset_union_left.trans (Tower.stage dec.h₁)).trans hs₁
  have hh₁_W (o : r₁.Outlet) : (dec.h₁ o).support ⊆ T6.W := (Tower.child_subset dec.h₁ o).trans hs₁
  have hr₂_W : r₂.surface.image ⊆ T6.W :=
    (dec.eq₂ i₁ ▸ (subset_union_left.trans (Tower.stage (dec.h₂ i₁)))).trans (hh₁_W i₁)
  have hW_obs : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have hW_open : IsOpen (T6.Φ '' T6.W) :=
    p1bStep3_open_image_of_contMDiff_bij T6.openW T6.smooth T6.regular T6.openW Subset.rfl
  obtain ⟨hZfor_cl, hZcap_cl, hKcolL_cl, hKh2_cl, hRoom_o, hVext_o,
      hZfor_base, hZcap_r1, hZcap_r2, hKh2_r1, hKh2_r2plane,
      hKcolL_h1d, hKcolL_h1, hCap_core_V, hCap_open_h1d⟩ :=
    routeB_step0_obstacles C1 hCol S0 k i₁
  obtain ⟨hKrest_cl, hKrest_tor, hKrest_h1d, hBase_split⟩ :=
    fplus_stage1_baseRest_props T6 dec i₁
  have hA_cl : IsClosed (rb04c2_Aavoid S0 k i₁) :=
    ((hZcap_cl.union hKh2_cl).union hZfor_cl).union hKrest_cl
  have hZcore_cl : IsClosed (rb04c2_Zcore S0 k i₁) :=
    hKcolL_cl.union ((r₁.surface.isCompact_image.union (dec.h₁ i₁d).compact_support).image_of_continuousOn
      (T6.smooth.continuousOn.mono (union_subset hr₁_W (hh₁_W i₁d)))).isClosed
  have hr1_base : T6.Φ '' r₁.surface.image ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩; exact Or.inl ⟨x, Or.inl (by rw [dec.eq₁]; exact Tower.stage _ (Or.inl hx)), rfl⟩
  have hh1_base (o : r₁.Outlet) : T6.Φ '' (dec.h₁ o).support ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩; exact Or.inl ⟨x, Or.inl (by rw [dec.eq₁]; exact Tower.child_subset _ o hx), rfl⟩
  obtain ⟨e_r1, U_surf1, _, _, ρ_tube1, _, _, he_eq1, _, hsurf1_sub, hρt1_pos, htube1_sub, _⟩ :=
    p1bStep3_oai_stage_openTube r₁.surface T6.openW hr₁_W
  obtain ⟨U_c0, ρ_side, hρside0, hUc0_o, hUc0_W, hUc0_int, hUc0_disj_r1, hUc0_pw, hUc0_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₁ T6.openW hs₁ T6.openW (fun x hx => hs₁ hx.1)
  let U_boxA : Set complexTwoSpace :=
    U_c0 i₁d ∩ (T6.W ∩ T6.Φ ⁻¹' (rb04c2_KcolL C1 k ∪ rb04c2_Zfor C1 k ∪ fplus_stage1_baseRest T6 dec i₁)ᶜ)
  have hUboxA_o : IsOpen U_boxA :=
    (hUc0_o i₁d).inter (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW
      ((hKcolL_cl.union hZfor_cl).union hKrest_cl).isOpen_compl)
  have hUboxA_W : U_boxA ⊆ T6.W := inter_subset_right.trans inter_subset_left
  have hUboxA_int : (dec.h₁ i₁d).interiorSupport ⊆ U_boxA := fun x hx => by
    refine ⟨hUc0_int i₁d hx, hh₁_W i₁d hx.1, ?_⟩
    rintro ((hC | hF) | hR)
    · exact Set.disjoint_left.mp hKcolL_h1d hC ⟨x, hx.1, rfl⟩
    · exact Set.disjoint_left.mp hZfor_base hF (hh1_base i₁d ⟨x, hx.1, rfl⟩)
    · exact Set.disjoint_left.mp hKrest_h1d hR ⟨x, hx.1, rfl⟩
  have hOut1_eq (o : r₁.Outlet) :
      (r₁.outletCircle o).chart = r₁.surface.chart ∘ r₁.surface.sites.outletChart o.1.1.1 o.1.2 1 := by
    rw [TowerStage.outletCircle, r₁.surface.outgoingBoundary_eq, r₁.freeFactorUntwisted o.1 o.2]
  have hGerm_A : SameBoundaryGerm r₂d.surface.attachingBoundary.chart
      (r₁.surface.chart ∘ r₁.surface.sites.outletChart i₁.1.1.1 i₁d.1.2 1) := by
    have h := ha₁.entry i₁d
    change SameBoundaryGerm (dec.h₁ i₁d).attachingBoundary.chart (r₁.outletCircle i₁d).chart at h
    rw [hOut1_eq i₁d, dec.eq₂ i₁d] at h; exact h
  have hGerm_B : SameBoundaryGerm r₂.surface.attachingBoundary.chart
      (r₁.surface.chart ∘ r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1) := by
    have h := ha₁.entry i₁
    change SameBoundaryGerm (dec.h₁ i₁).attachingBoundary.chart (r₁.outletCircle i₁).chart at h
    rw [hOut1_eq i₁, dec.eq₂ i₁] at h; exact h
  obtain ⟨δ_gA, hδgA0, _, hδgA_eq⟩ := rb04c2_sameBoundaryGerm_ball hGerm_A
  obtain ⟨δ_gB, hδgB0, _, hδgB_eq⟩ := rb04c2_sameBoundaryGerm_ball hGerm_B
  obtain ⟨δ_pt, hδpt0, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  obtain ⟨η₁, hη₁0, hη₁_half, hη₁_sites⟩ := p1bStep3_sites_exists_eta r₁.surface.sites
  obtain ⟨η₂, hη₂0, _, hη₂_sites⟩ := p1bStep3_sites_exists_eta r₂.surface.sites
  obtain ⟨η₂d, hη₂d0, _, hη₂d_sites⟩ := p1bStep3_sites_exists_eta r₂d.surface.sites
  let K_tor1 := r₁.surface.sites.torusInclusion i₁.1.1.1 '' puncturedTorus
  have hKtor1_cpt : IsCompact K_tor1 :=
    isCompact_puncturedTorus.image_of_continuousOn
      ((r₁.surface.sites.diffeoOn_torusInclusion i₁.1.1.2).cont.mono puncturedTorus_subset_chart)
  have hKtor1_sub : K_tor1 ⊆ r₁.surface.sites.surface := by
    rintro _ ⟨t, ht, rfl⟩; exact r₁.surface.sites.torus_mem_surface i₁.1.1.2 t ht
  obtain ⟨ρ_torA, hρtorA0, hρtorA_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W
      hKtor1_cpt hKtor1_sub (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hA_cl.isOpen_compl)
      (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          have hsr : r₁.surface.chart (s, 0) ∈ r₁.surface.image := ⟨s, hKtor1_sub hs, rfl⟩
          refine ⟨hr₁_W hsr, ?_⟩
          rintro (((hC | hH) | hF) | hR)
          · exact Set.disjoint_left.mp hZcap_r1 hC ⟨_, hsr, rfl⟩
          · exact Set.disjoint_left.mp hKh2_r1 hH ⟨_, hsr, rfl⟩
          · exact Set.disjoint_left.mp hZfor_base hF (hr1_base ⟨_, hsr, rfl⟩)
          · exact Set.disjoint_left.mp hKrest_tor hR ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, rfl⟩)
  obtain ⟨e_gA, hgA_src, _, hgA_eq⟩ :=
    r₂d.surface.attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨δ_colA, hδcolA0, hδcolA_th⟩ :=
    isCompact_attachingCircle.exists_thickening_subset_open
      ((hgA_eq ▸ e_gA.continuousOn).isOpen_inter_preimage e_gA.open_source
        (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKcolL_cl.isOpen_compl))
      (fun q hq => by
        have hm : r₂d.surface.attachingBoundary.chart q ∈ (dec.h₁ i₁d).support := by
          rw [dec.eq₂ i₁d]; exact Tower.stage _ (Or.inl (r₂d.surface.attachingBoundary_subset_image ⟨q, hq, rfl⟩))
        exact ⟨hgA_src hq, hh₁_W i₁d hm, fun hC => Set.disjoint_left.mp hKcolL_h1d hC ⟨_, hm, rfl⟩⟩)
  obtain ⟨ρ_bdy, hρbdy0, hBdy_build⟩ :=
    fplus_stage_polarBoundary (K := OG.obstacleWExt) r₁.surface T6.openW T6.smooth T6.injective
      hr₁_W hW_obs hη₁0 hη₁_half
  obtain ⟨ρ_1_max, ρ_tube1', hρ1_pos, hρt1'_pos, hS1_build⟩ :=
    p1bStep3_oaiStage_to_smoothModelSurface (K := OG.obstacleWExt) r₁.surface
      ⟨i₁.1.1.1, i₁.1.1.2⟩ T6.openW T6.smooth T6.regular T6.injective hr₁_W hW_obs
      hη₁0 hη₁_half hη₁_sites
  have hKcolL_CA : Disjoint (rb04c2_KcolL C1 k) (T6.Φ '' (r₁.surface.chart ''
      ((r₁.surface.sites.torusInclusion i₁.1.1.1 ''
        range (p1bStep3_swapFactor i₁.1.2).coordinateCircle) ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
    refine hKcolL_h1d.mono_right (image_mono ?_)
    rintro _ ⟨⟨_, w⟩, ⟨⟨_, ⟨θ, rfl⟩, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hm : r₁.surface.chart (r₁.surface.sites.torusInclusion i₁.1.1.1
        (i₁d.1.2.coordinateCircle θ), 0) ∈ (r₁.outletCircle i₁d).support := by
      rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle]
      exact ⟨θ, by rw [FramedSurface.circle_outgoingBoundary]; rfl⟩
    rw [← (ha₁.entry i₁d).framedCircle_image_eq] at hm
    rw [dec.eq₂ i₁d] at hm ⊢
    exact Tower.stage _ (Or.inl (r₂d.surface.attachingBoundary_subset_image hm))
  obtain ⟨α_col, ρ_col_max, hαcol0, hαcol16, hρcol0, _, hKproj_colL⟩ :=
    rb04c2_Kproj_disj_circle_clean (K := OG.obstacleWExt) r₁.surface T6.openW T6.smooth
      hr₁_W i₁.1.1 i₁.1.2 hKcolL_cl hKcolL_CA
  obtain ⟨η_c, hηc0, hηc_q, hηc_s2, hηc_s2d, hηc_dgA, hηc_dgB, hηc_side, hηc_torA,
      hηc_t1, hηc_t1', hηc_colA⟩ :
      ∃ η_c : ℝ, 0 < η_c ∧ η_c < 1 / 4 ∧
        (∀ p ∈ r₂.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c) ∧
        (∀ p ∈ r₂d.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_c) ∧
        η_c < δ_gA ∧ η_c < δ_gB ∧ η_c < ρ_side ∧ η_c < ρ_torA ∧
        η_c < ρ_tube1 ∧ η_c < ρ_tube1' ∧ η_c < δ_colA := by
    let η_lim := min (min η₂ η₂d) (min (1 / 4) (min (min δ_gA δ_gB)
      (min (min ρ_side ρ_torA) (min (min ρ_tube1 ρ_tube1') δ_colA))))
    have hηlim0 : 0 < η_lim := lt_min (lt_min hη₂0 hη₂d0) (lt_min (by norm_num)
      (lt_min (lt_min hδgA0 hδgB0) (lt_min (lt_min hρside0 hρtorA0)
        (lt_min (lt_min hρt1_pos hρt1'_pos) hδcolA0))))
    have hηc_lt : η_lim / 2 < η_lim := by linarith only [hηlim0]
    exact ⟨η_lim / 2, by positivity,
      hηc_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      fun p hp => by linarith only [hη₂_sites p hp, hηc_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))],
      fun p hp => by linarith only [hη₂d_sites p hp, hηc_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))],
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))),
      hηc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  let δ_c := η_c / 8; let Λ_c : ℝ := 1 / 4
  have hδc0 : 0 < δ_c := by positivity
  have hδc8 : δ_c ≤ 1 / 8 := by dsimp only [δ_c]; linarith only [hηc_q]
  have hΛc0 : 0 < Λ_c := by norm_num
  have hΛc2 : Λ_c ≤ 1 / 2 := by norm_num
  obtain ⟨K_hd_in, hKhd_cpt, hKhd_int, hKhd_split⟩ := fplus_towerSupport_split ha₂d hηc0
  obtain ⟨E_caps, E_open, ρ_d_max, K_bd, K_ext, hEcaps_cl, hEopen_sub, hEcaps_Vext, _, _,
      hρd_pos, hKbd_cpt, hKbd_sub, hKext_cpt, hKext_sub, hGA_build⟩ :=
    fplus_lift_stage1_child_modeII_extCollar_coreAvoid T6 dec i₁d hUboxA_o hUboxA_W hUboxA_int
      (S0.cap7_gp k) hVext_o hCap_core_V hCap_open_h1d hηc0 (by linarith only [hηc_q]) hηc_s2d
      hδc0 le_rfl hΛc0 hΛc2
  obtain ⟨e_r2, U_surf2, ρ_s_max, ρ_tube2, he_eq2, hsurf2_sub, htube2_sub, hρs_pos, hρt2_pos, _, hSB_build⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar (K := OG.obstacleWExt) r₂.surface
      (by obtain ⟨x⟩ := dec.ne₂ i₁; exact ⟨x.1, x.2⟩)
      T6.openW T6.smooth T6.regular T6.injective hr₂_W hW_obs hηc0 (by linarith only [hηc_q]) hηc_s2
      hδc0 le_rfl hΛc0 hΛc2
  obtain ⟨ρ_nE', hρnE0', hρnE_sub'⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W
      r₁.surface.sites.isCompact_surface Subset.rfl
      (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hEcaps_cl.isOpen_compl)
      (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          exact ⟨hr₁_W ⟨s, hs, rfl⟩, fun hE => (hEcaps_Vext hE).2 (Or.inr ⟨_, Or.inl ⟨s, hs, rfl⟩, rfl⟩)⟩)
  -- The guard is only on the Stage-1 tube, not on the full lifted child.
  obtain ⟨ρ_guard, hρguard0, hρguard_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W
      r₁.surface.sites.isCompact_surface Subset.rfl
      (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hZcl.isOpen_compl)
      (by rintro _ ⟨⟨s,w⟩, ⟨hs,hw⟩,rfl⟩
          have hw0 : w = 0 := hw
          subst w
          exact ⟨hr₁_W ⟨s,hs,rfl⟩,fun hz =>
            Set.disjoint_left.mp hZr1 hz ⟨_,⟨s,hs,rfl⟩,rfl⟩⟩)
  let ρ_nE := min ρ_nE' ρ_guard
  have hρnE0 : 0 < ρ_nE := lt_min hρnE0' hρguard0
  have hρnE_sub := (image_mono (Set.prod_mono (Subset.rfl : r₁.surface.sites.surface ⊆ _)
    (closedBall_subset_closedBall (show 2 * ρ_nE ≤ 2 * ρ_nE' from
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))))).trans hρnE_sub'
  obtain ⟨ρ_nKbd, hρnKbd0, hρnKbd_disj⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface T6.openW hr₁_W hKbd_cpt
      ((hUc0_disj_r1 i₁d).mono (hKbd_sub.trans inter_subset_left) subset_union_left)
  obtain ⟨ρ_nKhd, hρnKhd0, hρnKhd_disj⟩ :=
    p1bStep3_oai_compact_disj_surfaceTube r₁.surface T6.openW hr₁_W hKhd_cpt
      ((ha₁.interior_disjoint i₁d).mono (fun x hx => dec.eq₂ i₁d ▸ hKhd_int hx) subset_union_left)
  obtain ⟨hKs2_cpt, hKs2_sub, hKs2_disj_bdy⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₂.surface hηc0 (by linarith only [hηc_q]) hηc_s2
  obtain ⟨K_s2, hKs2_eq⟩ : ∃ s : Set r₂.surface.sites.ambientSurface,
      s = r₂.surface.sites.planeInclusion '' (r₂.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η_c / 8)) ∪
        ⋃ p ∈ r₂.surface.sites.sites, r₂.surface.sites.torusInclusion p '' puncturedTorus := ⟨_, rfl⟩
  rw [← hKs2_eq] at hKs2_cpt hKs2_sub hKs2_disj_bdy
  let K_s2_0 := r₂.surface.chart '' (K_s2 ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs2_0_int : K_s2_0 ⊆ (dec.h₁ i₁).interiorSupport := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨by rw [dec.eq₂ i₁]; exact Tower.stage _ (Or.inl ⟨s, hKs2_sub hs, rfl⟩), fun hb => ?_⟩
    rw [dec.eq₂ i₁] at hb; exact Set.disjoint_left.mp hKs2_disj_bdy ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩ hb
  obtain ⟨V_s2, V_r1, hVs2_o, hVr1_o, hKs2_Vs2, hr1_Vr1, hVs2_disj_Vr1⟩ :=
    rb04c2_compact_disj_compact_open
      ((hKs2_cpt.prod isCompact_singleton).image_of_continuousOn
        (r₂.surface.diffeoOn.cont.mono fun _ hx => ⟨hKs2_sub hx.1, hx.2⟩))
      r₁.surface.isCompact_image ((ha₁.interior_disjoint i₁).mono hKs2_0_int subset_union_left)
  obtain ⟨ρ_s2_sep, hρs2_pos, hρs2_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₂.surface T6.openW hr₂_W hKs2_cpt hKs2_sub
      (hVs2_o.inter (hUc0_o i₁)) (fun x hx => ⟨hKs2_Vs2 hx, hUc0_int i₁ (hKs2_0_int hx)⟩)
  obtain ⟨ρ_r1_s2, hρr1s2_pos, hρr1s2_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₁.surface T6.openW hr₁_W
      r₁.surface.sites.isCompact_surface Subset.rfl hVr1_o
      (by rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact hr1_Vr1 ⟨s, hs, rfl⟩)
  obtain ⟨ρ_base, hρb0, hρb_bdy, hρb_1max, hρtor_d, hρtor_s, hρb_nE, hρb_nKbd, hρb_nKhd,
      hρb_torA, hρb_r1s2, hρtor_pi, hρtor_col, hρtor_s2, hρtor_pt, hρb_t1, hρb_t2, hρb_ηc⟩ :
      ∃ ρ_base : ℝ, 0 < ρ_base ∧ ρ_base < ρ_bdy ∧ ρ_base < ρ_1_max ∧
        ρ_base / 8 < ρ_d_max ∧ ρ_base / 8 < ρ_s_max ∧
        ρ_base ≤ ρ_nE ∧ ρ_base ≤ ρ_nKbd ∧ ρ_base ≤ ρ_nKhd ∧
        ρ_base ≤ ρ_torA ∧ ρ_base ≤ ρ_r1_s2 ∧
        ρ_base / 8 ≤ 1 / (16 * Real.pi) ∧ ρ_base / 8 ≤ ρ_col_max ∧
        ρ_base / 8 ≤ ρ_s2_sep ∧ ρ_base / 8 < δ_pt ∧
        ρ_base < ρ_tube1 / 2 ∧ ρ_base < ρ_tube2 / 2 ∧ ρ_base < η_c / 8 := by
    let ρ_lim := min (min (min ρ_bdy ρ_1_max) (min (8 * ρ_d_max) (8 * ρ_s_max)))
      (min (min (min ρ_nE ρ_nKbd) (min ρ_nKhd (min ρ_torA ρ_r1_s2)))
        (min (min (8 * (1 / (16 * Real.pi))) (8 * ρ_col_max))
          (min (min (8 * ρ_s2_sep) (8 * δ_pt)) (min (min (ρ_tube1 / 2) (ρ_tube2 / 2)) (η_c / 8)))))
    have hρlim0 : 0 < ρ_lim :=
      lt_min (lt_min (lt_min hρbdy0 hρ1_pos) (lt_min (by positivity) (by positivity)))
        (lt_min (lt_min (lt_min hρnE0 hρnKbd0) (lt_min hρnKhd0 (lt_min hρtorA0 hρr1s2_pos)))
          (lt_min (lt_min (by positivity) (by positivity))
            (lt_min (lt_min (by positivity) (by positivity))
              (lt_min (lt_min (by positivity) (by positivity)) (by positivity)))))
    have hρb_lt : ρ_lim / 2 < ρ_lim := by linarith only [hρlim0]
    exact ⟨ρ_lim / 2, by positivity,
      hρb_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hρb_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      by linarith only [hρb_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))],
      by linarith only [hρb_lt.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))],
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))),
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))),
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))),
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))),
      by linarith only [hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))],
      by linarith only [hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))],
      by linarith only [hρb_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))],
      by linarith only [hρb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))],
      hρb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))),
      hρb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))),
      hρb_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  let ρ_tor := ρ_base / 8; let lam_tor := 2 * Real.pi * ρ_tor
  have hρtor0 : 0 < ρ_tor := by positivity
  have hρtor_ηc : 8 * ρ_tor < η_c / 8 := by dsimp only [ρ_tor]; linarith only [hρb_ηc]
  have hlam0 : 0 < lam_tor := by positivity
  have hlam1 : lam_tor ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hρtor_pi (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    dsimp only [lam_tor, ρ_tor]; linarith only [h1, h2]
  obtain ⟨b₁, hb₁_eq⟩ := hBdy_build hρb0 hρb_bdy
  obtain ⟨e₁, S₁, hG₁, hS1_W, hS1_tube, _, _, hS1_torNorm, hS1_basis, hS1_torEq, _⟩ :=
    hS1_build ρ_base hρb0 hρb_1max (b := b₁) (TW := id)
      contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb₁_eq
  let j₀ := e₁.symm i₁.1.1
  have hej : e₁ j₀ = i₁.1.1 := e₁.apply_symm_apply i₁.1.1
  let j : Fin S₁.toThickened.genus := j₀.cast hG₁.symm
  have hS1_tor_j : ∀ z : Euc4, S₁.torusMap j z =
      T6.Φ (r₁.surface.chart (Prod.map (r₁.surface.sites.torusInclusion i₁.1.1.1) id
        (p1bStep3_oaiTorusPinchedMapSigned lam_tor ρ_tor 1 z))) := fun z => by
    have h := hS1_torEq j₀ z; rwa [hej] at h
  obtain ⟨b₁', S₁', j', hS1'_th, hS1'_torImg, hS1'_basA, hS1'_basB, hS1'_extB, hS1'_torEq_sec, hS1'_torEq_fst⟩ :=
    rb04c2_swapAB_exists S₁ j i₁.1.2
  obtain ⟨hH_cd, hH_pos, hH_per⟩ := p1bStep3_pinchBridgeLift_props hlam0 hlam1
  obtain ⟨TW_c, hTW_eq⟩ : ∃ f : Euc4 → Euc4,
      f = p1bStep3_collarTwistEuc4 η_c (p1bStep3_pinchBridgeLift lam_tor) := ⟨_, rfl⟩
  obtain ⟨hTW_cd, hTW_bij, hTW_inj, hTW_norm, hTW_snd, hTW_id⟩ :=
    p1bStep3_collarTwistEuc4_props hηc0 (by linarith only [hηc_q]) hH_cd hH_pos hH_per
  rw [← hTW_eq] at hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id
  obtain ⟨sgn_A, sgn_B, hsgnA_eq, hsgnB_eq⟩ :
      ∃ a b : ℝ, a = (match i₁.1.2 with | .second => 1 | .first => -1) ∧
        b = (match i₁.1.2 with | .second => -1 | .first => 1) := ⟨_, _, rfl, rfl⟩
  have hsgnA : |sgn_A| = 1 := by rw [hsgnA_eq]; cases i₁.1.2 <;> norm_num
  have hsgnB : |sgn_B| = 1 := by rw [hsgnB_eq]; cases i₁.1.2 <;> norm_num
  have hCol_germ_A : ∀ (z : Euc4), 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_A (TW_c z)
      r₂d.surface.attachingBoundary.chart w_pol =
        r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 i₁d.1.2 1 w_pol) := fun z hlo hhi hv => by
    have hpr := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith only [hηc_q]) hδc0 le_rfl
      hρtor0 hρtor_pi hΛc0 hΛc2 hsgnA i₁d.1.2 (z := TW_c z) (by rwa [hTW_norm]) (by rwa [hTW_norm]) (by rwa [hTW_snd])
    dsimp only at hpr
    let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_A (TW_c z)
    exact hδgA_eq w_pol.1 w_pol.2 (by linarith only [hpr.2.2.2.2.2.1, hηc_dgA, hρtor_ηc, hηc0, hρtor0])
      hpr.2.2.2.2.1 (by linarith only [hpr.2.2.2.2.2.2.1, hηc_dgA, hρtor_ηc, hηc0, hρtor0])
  have hCol_germ_B : ∀ (z : Euc4), 1 - η_c / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_B (TW_c z)
      r₂.surface.attachingBoundary.chart w_pol =
        r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1 w_pol) := fun z hlo hhi hv => by
    have hpr := uniDual_extPolarCollarMap_outlet_props hηc0 (by linarith only [hηc_q]) hδc0 le_rfl
      hρtor0 hρtor_pi hΛc0 hΛc2 hsgnB i₁.1.2 (z := TW_c z) (by rwa [hTW_norm]) (by rwa [hTW_norm]) (by rwa [hTW_snd])
    dsimp only at hpr
    let w_pol := p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_B (TW_c z)
    exact hδgB_eq w_pol.1 w_pol.2 (by linarith only [hpr.2.2.2.2.2.1, hηc_dgB, hρtor_ηc, hηc0, hρtor0])
      hpr.2.2.2.2.1 (by linarith only [hpr.2.2.2.2.2.2.1, hηc_dgB, hρtor_ηc, hηc0, hρtor0])
  have hbA_eq : ∀ p : attachingRegion, (S₁'.toThickened.basisA j').map p =
      T6.Φ (r₂d.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_A (TW_c (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]
    have hge := hCol_germ_A (handleToEuc4 p.1) (by linarith only [hp1, hηc0]) hp1.le
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2)
    dsimp only at hge; rw [hge,
      uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 le_rfl hδc8 (by rw [hTW_norm, hp1]),
      show TW_c (handleToEuc4 p.1) = _ from hTW_eq ▸ p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc_q]) p,
      hS1'_basA p]
    have hb := hS1_basis j₀ η_c hηc0 p; rw [hej] at hb
    cases h : i₁.1.2
    · rw [show i₁d.1.2 = .second by simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, h],
        show sgn_A = -1 by simp [hsgnA_eq, h]]; exact hb.2
    · rw [show i₁d.1.2 = .first by simp [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, h],
        show sgn_A = 1 by simp [hsgnA_eq, h]]; exact hb.1
  have hbB_eq : ∀ p : attachingRegion, (S₁'.toThickened.basisB j').map p =
      T6.Φ (r₂.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_B (TW_c (handleToEuc4 p.1)))) := fun p => by
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]
    have hge := hCol_germ_B (handleToEuc4 p.1) (by linarith only [hp1, hηc0]) hp1.le
      (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2)
    dsimp only at hge; rw [hge,
      uniDual_extPolarCollarMap_eq_polar_on_sphere hηc0 hδc0 le_rfl hδc8 (by rw [hTW_norm, hp1]),
      show TW_c (handleToEuc4 p.1) = _ from hTW_eq ▸ p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith only [hηc_q]) p,
      hS1'_basB p]
    have hb := hS1_basis j₀ η_c hηc0 p; rw [hej] at hb
    cases h : i₁.1.2
    · rw [show sgn_B = 1 by simp [hsgnB_eq, h]]; exact hb.1
    · rw [show sgn_B = -1 by simp [hsgnB_eq, h]]; exact hb.2
  obtain ⟨G_A, η_colA, hηcA0, hηcA_le, hGA_base, hGA_W, hGA_twoZone, hGA_caps, hGA_openCaps,
      hGA_shrink, hGA_rot⟩ :=
    hGA_build ρ_tor hρtor0 hρtor_d hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgnA hbA_eq
  obtain ⟨_, _, S_B, _, _, _, hSB_twoZone, _, _, _, ⟨η_colB, hηcB0, hηcB_le, hSB_base⟩, _, _⟩ :=
    hSB_build ρ_tor hρtor0 hρtor_s hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgnB hbB_eq
  rw [← hKs2_eq] at hSB_twoZone
  have hS1'_extBasis : ∀ (side : Bool) (z : Euc4), 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      S₁'.torusMap j' (extBasisModel4D side (collarLinMap Λ_c z)) =
        T6.Φ (r₁.surface.chart (r₁.surface.sites.outletChart i₁.1.1.1
          (match side with | false => i₁d.1.2 | true => i₁.1.2) 1
          (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c
            (match side with | false => sgn_A | true => sgn_B) (TW_c z)))) := by
    intro side z hlo hhi hv
    let v : Euc2 := (euc4ToEuc2Prod z).2
    have hv0 : |v 0| ≤ 1 := (Real.norm_eq_abs (v 0) ▸ PiLp.norm_apply_le v 0).trans hv
    have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs (v 1) ▸ PiLp.norm_apply_le v 1).trans hv
    obtain ⟨hcl_pos, hcl_lt2⟩ := rb04c2_collarLinMap_norm hΛc0 hΛc2 (by linarith only [hlo, hδc8]) hhi
    have heq_f := p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith only [hηc_q]) hδc0 le_rfl hδc8
      hρtor0 hρtor_pi hΛc0 hΛc2 (sgn_par := 1) (by norm_num) false hlo hhi hv0 hv1
    have heq_t := p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hηc0 (by linarith only [hηc_q]) hδc0 le_rfl hδc8
      hρtor0 hρtor_pi hΛc0 hΛc2 (sgn_par := 1) (by norm_num) true hlo hhi hv0 hv1
    dsimp only at heq_f heq_t
    rw [hS1'_extB side hcl_pos hcl_lt2]
    cases h : i₁.1.2 <;> cases side
    · simp only [↓reduceIte, Bool.not_false]
      rw [hS1_tor_j, heq_t]
      simp only [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hsgnA_eq, h, HandleSites.outletChart,
        Function.comp_apply, rotateNormal_one, ↓reduceIte, hTW_eq, lam_tor]; rfl
    · simp only [↓reduceIte, Bool.not_true]
      rw [hS1_tor_j, heq_f]
      simp only [hsgnB_eq, h, HandleSites.outletChart, Function.comp_apply, rotateNormal_one,
        Bool.false_eq_true, ↓reduceIte, hTW_eq, lam_tor]; rfl
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hS1_tor_j, heq_f]
      simp only [i₁d, fplus_dualStage1Outlet, p1bStep3_swapFactor, hsgnA_eq, h, HandleSites.outletChart,
        Function.comp_apply, rotateNormal_one, Bool.false_eq_true, ↓reduceIte, hTW_eq, lam_tor]; rfl
    · simp only [reduceCtorEq, ↓reduceIte]
      rw [hS1_tor_j, heq_t]
      simp only [hsgnB_eq, h, HandleSites.outletChart, Function.comp_apply, rotateNormal_one,
        ↓reduceIte, hTW_eq, lam_tor]; rfl
  have hS1_disj_Kbd : Disjoint S₁.toThickened.thickening (T6.Φ '' K_bd) := by
    rw [Set.disjoint_left]; rintro _ hyS ⟨x, hxK, rfl⟩
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, hEq'⟩
    have hm := (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 from
      ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρb_t1])⟩)).2
    exact Set.disjoint_left.mp hρnKbd_disj hxK
      (T6.injective (hUboxA_W (hKbd_sub hxK)) hm hEq'.symm ▸
        ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρb_nKbd]) hw⟩, rfl⟩)
  have hS1_disj_Ecaps : Disjoint S₁.toThickened.thickening E_caps := by
    rw [Set.disjoint_left]; intro y hyS hyE
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact (hρnE_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρb_nE]) hw⟩, rfl⟩).2 hyE
  have hS1_disj_Khd : Disjoint (T6.Φ '' K_hd_in) S₁.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ hyS
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, hEq'⟩
    have hm := (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 from
      ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρb_t1])⟩)).2
    exact Set.disjoint_left.mp hρnKhd_disj hxK
      (T6.injective (hh₁_W i₁d (dec.eq₂ i₁d ▸ (hKhd_int hxK).1)) hm hEq'.symm ▸
        ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρb_nKhd]) hw⟩, rfl⟩)
  have hS1_sub_Vr1 : S₁.toThickened.thickening ⊆ T6.Φ '' (V_r1 ∩ T6.W) := by
    intro _ hyS
    rcases hS1_tube hyS with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨hρr1s2_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith only [hρb_r1s2]) hw⟩, rfl⟩,
      (htube1_sub (show (s, w) ∈ U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 from
        ⟨hsurf1_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, hρb_t1])⟩)).2⟩, rfl⟩
  have hGA_col_eq : ∀ p : StandardHandle, 1 - (4 * η_colA) / 4 ≤ ‖(p.1 : Euc2)‖ →
      T6.Φ (r₂d.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η_c δ_c ρ_tor Λ_c sgn_A (TW_c (handleToEuc4 p)))) =
      S₁'.torusMap j' (extBasisModel4D false (collarLinMap Λ_c (handleToEuc4 p))) := by
    intro p hp
    have hp_c : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hp, hηcA_le]
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hpv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    rw [hS1'_extBasis false _ hp_c hp1 hpv,
      hCol_germ_A _ (by dsimp only [δ_c] at hp_c; linarith only [hp_c, hηc0]) hp1 hpv]
  have hSB_col' : ∀ p : StandardHandle, 1 - 4 * η_colB / 4 ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) =
        S₁'.torusMap j' (extBasisModel4D true (collarLinMap Λ_c (handleToEuc4 p))) := by
    intro p hp
    have hp_c : 1 - δ_c / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hp, hηcB_le]
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hpv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    rw [hSB_base p (by linarith only [hp]), hS1'_extBasis true _ hp_c hp1 hpv,
      hCol_germ_B _ (by dsimp only [δ_c] at hp_c; linarith only [hp_c, hηc0]) hp1 hpv]
  let sc : RB04C2Sc :=
    ⟨δ_gA, δ_gB, δ_pt, δ_colA, ρ_torA, α_col, η_c, δ_c, Λ_c, ρ_tor, 4 * η_colA, 4 * η_colB, sgn_A, sgn_B⟩
  let tb : RB04C2Tubes S0 k i₁ :=
    ⟨e_r1, U_surf1, ρ_tube1, ρ_tube1', e_r2, U_surf2, ρ_tube2, U_c0, ρ_side⟩
  let cp : RB04C2Sets (M := M) S0 k i₁ :=
    ⟨K_hd_in, K_s2, V_s2, V_r1, E_caps, E_open, K_bd, K_ext, TW_c⟩
  let st : RB04C2Stages OG.obstacleWExt :=
    ⟨b₁, S₁, j, b₁', S₁', j', G_A, S_B⟩
  have hsc : RB04C2ScProp sc tb.ρ_tube1 tb.ρ_tube1' tb.ρ_tube2 tb.ρ_side :=
    ⟨hδgA0, hδgB0, hδpt0, hαcol0, hαcol16, hηc0, hηc_q, hηc_dgA, hηc_dgB, hηc_side, hηc_torA,
      hηc_t1, hηc_t1', hηc_colA, hδc0, le_rfl, hδc8, hΛc0, hΛc2, hρtor0, hρtor_pi, hρtor_pt,
      by dsimp only [sc, ρ_tor]; linarith only [hρb_torA, hρb0],
      by dsimp only [sc, tb, ρ_tor]; linarith only [hρb_t1, hρb0],
      by dsimp only [sc, tb, ρ_tor]; linarith only [hρb_t2, hρb0],
      hρtor_ηc,
      by dsimp only [sc]; positivity,
      by dsimp only [sc]; linarith only [hηcA_le],
      by dsimp only [sc]; linarith only [hηcA_le, hδc8],
      by dsimp only [sc]; positivity,
      by dsimp only [sc]; linarith only [hηcB_le],
      by dsimp only [sc]; linarith only [hηcB_le, hδc8],
      hsgnA, hsgnB⟩
  have hgm : RB04C2GeomProp S0 k i₁ sc tb cp :=
    ⟨hZfor_cl, hA_cl, hZcore_cl, hRoom_o, hW_obs, hW_open,
      fun _ hy => p1bStep3_mixedChain_mono (by omega) (by omega)
        (p1bStep3_mixedChain_of_mem_H5U T6 (T6.image_sub hy)),
      hZfor_base, hZcap_r2, hKh2_r2plane, hKcolL_h1, hBase_split,
      he_eq1, hsurf1_sub, hρt1_pos, htube1_sub, he_eq2, hsurf2_sub, hρt2_pos, htube2_sub,
      hUc0_W, hUc0_int, hUc0_disj_r1, hUc0_pw, hUc0_side, hηc_s2, hηc_s2d,
      hδgA_eq, hδgB_eq, hδpt, fun q hq => (hδcolA_th hq).2, hρtorA_sub, hKhd_split, hKs2_eq,
      hVs2_disj_Vr1,
      (image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by dsimp only [sc, ρ_tor]; linarith only [hρtor_s2])))).trans hρs2_sub,
      fun s hs => ⟨hKs2_Vs2 ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, hUc0_int i₁ (hKs2_0_int ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩)⟩,
      hEopen_sub, hEcaps_Vext, hKbd_cpt, fun hx => ⟨(hKbd_sub hx).1, (hKbd_sub hx).2.1, (hKbd_sub hx).2.2⟩,
      hKext_cpt, hKext_sub, hTW_norm, hTW_snd⟩
  have hst : RB04C2StageProp S0 k i₁ sc tb cp st := by
    refine ⟨hS1_W, hS1_tor_j, fun t w ht hm hw => hS1_torNorm j₀ t w ht (by rwa [hej]) hw,
      hS1'_th, hS1'_torImg, hS1'_extB, hS1'_torEq_sec, hS1'_torEq_fst,
      hS1_disj_Kbd, hS1_disj_Ecaps, hS1_disj_Khd, hS1_sub_Vr1,
      fun hα0 hαc hρ0 hρ => hKproj_colL S₁ j S₁' j' hS1'_torEq_sec hS1'_torEq_fst hρtor0 hρtor_col hS1_tor_j hα0 hαc hρ0 hρ,
      hbA_eq, hbB_eq,
      rb04c2_ga_col_of_base rfl G_A st.G_A HEq.rfl hGA_base hGA_col_eq,
      hSB_col', fun p hp => hSB_base p (by linarith only [hp]),
      by rw [← rb04c2_ga_body_eq rfl G_A st.G_A HEq.rfl]; exact hGA_W,
      by rw [← rb04c2_ga_body_eq rfl G_A st.G_A HEq.rfl]; exact hGA_twoZone,
      hSB_twoZone,
      by rw [← rb04c2_ga_caps_eq rfl G_A st.G_A HEq.rfl]; exact hGA_caps,
      by rw [← rb04c2_ga_openCaps_eq rfl G_A st.G_A HEq.rfl]; exact hGA_openCaps, ?_, ?_⟩
    · intro c hc0 hc
      exact rb04c2_ga_shrink_cast rfl G_A st.G_A HEq.rfl hc0 hc (hGA_shrink hc0 hc).2
    · intro c hc0 hc β ρ_s hβ0 hβ hρs0 hρs hρ32
      obtain ⟨h1, h2⟩ := hGA_rot hc0 hc hβ0 hβ hρs0 hρs
      exact rb04c2_ga_rot_cast rfl G_A st.G_A HEq.rfl rfl hc0 hc hβ hρs0 (h2 := hρ32) ⟨h1, h2⟩
  refine ⟨sc, tb, cp, st, hsc, hgm, hst, ?_⟩
  rw [Set.disjoint_left]
  intro y hyZ hyS
  change y ∈ S₁.toThickened.thickening at hyS
  rcases hS1_tube hyS with ⟨_, ⟨⟨s,w⟩, ⟨hs,hw⟩,rfl⟩,rfl⟩
  have hρle : ρ_base ≤ ρ_guard := hρb_nE.trans (min_le_right _ _)
  exact (hρguard_sub ⟨(s,w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩,rfl⟩).2 hyZ


end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_step0_mk_guarded_triple
