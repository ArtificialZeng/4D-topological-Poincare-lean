import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07C1_ResolveOutletsAndCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2A_ExtSubGropeFactory4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `P1Graft` 01A:
# Negative-Body Localization and `Z_core` Projection Clearance
(`OAI_SwarmP1BDirect_Step3_P1Graft_01A_Body5AndProjClear4D`)

Modular helper layer for single-handle resolution on guarded Stage-2 base lifts:
1. **`p1Graft_body5_props`**: localizes `routeB07C1_h2Body5` and replacement Stage-6 supports.
2. **`p1Graft_Zcore_disj_proj`**: proves post-replacement `Z_core` avoids the exterior
   linking-annulus projection `K_proj`.

Standard Lean dependencies only.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private roomT_norm_gt_mem_puncturedDisk
  roomT_extRadUnitProj_mem_torusPunctured2D roomT_Kproj_disj_r3Dual_of_torEq from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D

section P1GraftBody5AndProj

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

lemma p1Graft_body5_props
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let body5 := routeB07C1_h2Body5 dec i₁ i₂d
    body5 ⊆ (dec.h₂ i₁ i₂d).support ∧
    IsCompact body5 ∧
    (∀ q : RouteB07C1MinusIdx dec i₁ i₂,
      O.Φ_new q '' (O.stage_new q).support ⊆ O.V_priv_raw q ∪ T6.Φ '' body5) ∧
    (∀ (x : Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus)
      {z : complexTwoSpace}, z ∈ body5 →
      T6.Φ z ∈ T6.Φ '' (dec.r₃ i₁ i₂d).support ∨
      T6.Φ z ∈ T6.Φ '' ((dec.r₄ i₁ i₂d (B.e_out x)).support ∪
        ⋃ i₄, (dec.r₅ i₁ i₂d (B.e_out x) i₄).support) ∨
      ∃ x', x' ≠ x ∧ T6.Φ z ∈ B.V_room x') := by
  classical
  intro i₂d body5
  let r₃d := dec.r₃ i₁ i₂d
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃d : (Tower.attach r₃d (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hsub : body5 ⊆ (dec.h₂ i₁ i₂d).support := by
    refine union_subset (dec.eq₃ i₁ i₂d ▸ Tower.stage _) (iUnion_subset fun i₃ => ?_)
    have hh3 : (dec.h₃ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support :=
      dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃
    refine (union_subset (dec.eq₄ i₁ i₂d i₃ ▸ Tower.stage _) (iUnion_subset fun i₄ => ?_)).trans hh3
    exact (dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.stage _).trans (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄)
  have hcpt : IsCompact body5 := by
    have : Finite r₃d.Outlet := inferInstance
    have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
    exact r₃d.compact_support.union (isCompact_iUnion fun i₃ =>
      (dec.r₄ i₁ i₂d i₃).compact_support.union
        (isCompact_iUnion fun i₄ => (dec.r₅ i₁ i₂d i₃ i₄).compact_support))
  refine ⟨hsub, hcpt, ?_, ?_⟩
  · rintro q _ ⟨z, hz, rfl⟩
    by_cases hb : z ∈ (O.stage_new q).surface.attachingBoundary.support
    · right
      have hgb := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.1.framedCircle_image_eq
      have hz5 : z ∈ ((dec.r₅ i₁ i₂d q.1 q.2.1).outletCircle q.2.2).support := hgb ▸ hb
      have hΦeq : O.Φ_new q z = T6.Φ z :=
        Filter.EventuallyEq.eq_of_nhds
          ((O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.1.filter_mono (nhds_le_nhdsSet hz5))
      rw [hΦeq]
      exact ⟨z, Or.inr (mem_iUnion.mpr ⟨q.1, Or.inr (mem_iUnion.mpr ⟨q.2.1,
        (dec.r₅ i₁ i₂d q.1 q.2.1).nostrict ((dec.r₅ i₁ i₂d q.1 q.2.1).tips q.2.2 hz5)⟩)⟩), rfl⟩
    · left
      exact (O.hRaw_props q).2.2.2.2.2.2.2.2.2.1
        ⟨z, (O.stage_new q).interiorSupport_eq.symm ▸ ⟨hz, hb⟩, rfl⟩
  · intro x z hz
    rcases hz with hr3d | h45
    · exact Or.inl ⟨z, hr3d, rfl⟩
    · rcases mem_iUnion.mp h45 with ⟨i₃, hi₃⟩
      by_cases heq : i₃ = B.e_out x
      · subst heq; exact Or.inr (Or.inl ⟨z, hi₃, rfl⟩)
      · have hz_h3 : z ∈ (dec.h₃ i₁ i₂d i₃).support := by
          rcases hi₃ with h4 | h5
          · exact (dec.eq₄ i₁ i₂d i₃ ▸ Tower.stage _) h4
          · rcases mem_iUnion.mp h5 with ⟨i₄, hi₄⟩
            exact (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄)
              ((dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.stage _) hi₄)
        by_cases hbd : z ∈ (dec.h₃ i₁ i₂d i₃).attachingBoundary.support
        · rw [(ha₃d.entry i₃).framedCircle_image_eq] at hbd
          exact Or.inl ⟨z, r₃d.body (r₃d.surface.outgoingBoundary_subset_interior i₃.1 hbd).1, rfl⟩
        · refine Or.inr (Or.inr
            ⟨B.e_out.symm i₃, fun h => heq (by rw [← h, B.e_out.apply_symm_apply]), ?_⟩)
          have hmem : T6.Φ z ∈ T6.Φ '' (dec.h₃ i₁ i₂d (B.e_out (B.e_out.symm i₃))).interiorSupport := by
            rw [B.e_out.apply_symm_apply]; exact ⟨z, ⟨hz_h3, hbd⟩, rfl⟩
          exact B.hVroom_h3 (B.e_out.symm i₃) hmem

set_option maxHeartbeats 1600000 in
/-- Post-replacement `Z_core` avoids the exterior linking-annulus projection `K_proj`. -/
lemma p1Graft_Zcore_disj_proj
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let Z_core := Z_Sraw_core ∪ T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d ∪
      T6.Φ '' (dec.r₂ i₁).surface.image ∪
      ⋃ q : RouteB07C1MinusIdx dec i₁ i₂, O.Φ_new q '' (O.stage_new q).support
    Disjoint Z_core
      (B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D routeB07C1_αExt routeB07C1_ρExt) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  classical
  intro i₂d Z_core
  let r₂ := dec.r₂ i₁
  let r₃d := dec.r₃ i₁ i₂d
  let α_ext := routeB07C1_αExt
  let ρ_ext := routeB07C1_ρExt
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W :=
    dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W :=
    dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  obtain ⟨hbody5_sub, _, hZnew_split, _⟩ := p1Graft_body5_props B O
  have hKproj_sub_S2 : B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ B.S₂.toThickened.thickening := by
    rintro _ ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    rw [← B.hS2'_thick, B.S₂'.thickening_eq]; right; refine mem_iUnion.mpr ⟨B.j', _, ?_, rfl⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D routeB07C1_αExt_pos
      routeB07C1_αExt_le16 routeB07C1_ρExt_pos routeB07C1_ρExt_le_sin8 h1 h2 h3]
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [h1]),
        inv_mul_cancel₀ (by linarith only [h1])])⟩
    let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
    let φ : BoundaryS1 := ⟨rotAngle2D φ_a torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let wv : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨((θ, φ), wv), ⟨roomT_extRadUnitProj_mem_torusPunctured2D routeB07C1_αExt_pos
      routeB07C1_αExt_le16 routeB07C1_ρExt_pos routeB07C1_ρExt_le32 h1 h2 h3, trivial⟩, rfl⟩
  have hRdual_split : ∀ y ∈ T6.Φ '' r₃d.surface.image,
      y ∉ B.S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - B.ρ_tube0 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = T6.Φ (r₂.surface.chart
          (r₂.surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1 (z_d, 0))) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxb : x ∈ (dec.h₂ i₁ i₂d).support := by rw [dec.eq₃ i₁ i₂d]; exact Tower.stage _ (r₃d.body hx)
    rcases B.hKhdin_split x hxb with hIn | ⟨z_d, hlo, hhi, hEq⟩
    · left; intro hyS
      have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_base)) ⊆
          r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_hdin)) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith only [B.hρ_hdin_lt])))
      rcases B.hS2_tube hyS with ⟨z', hz', hEq'⟩
      have hz'W : z' ∈ T6.W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (B.htube2_sub ⟨B.hsurf2_sub hs,
          mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, B.hρ_tube0])⟩).2
      exact Set.disjoint_left.mp B.hSep_hdin hIn (T6.injective (hh2d_W hxb) hz'W hEq'.symm ▸ hsub hz')
    · right
      have h1 : 1 - B.ε_gd / 2 < ‖z_d‖ := by
        linarith only [hlo, min_le_left (B.ε_gd / 2) (B.η₃d / 2),
          min_le_left (min (B.ε_gd / 2) (B.η₃d / 2)) (B.ρ_tube0 / 2)]
      have h2 : 1 - B.ρ_tube0 < ‖z_d‖ := by
        linarith only [hlo, min_le_right (min (B.ε_gd / 2) (B.η₃d / 2)) (B.ρ_tube0 / 2), B.hρt0_pos]
      have hrad1 : ‖(radialDirection z_d).val‖ = 1 := unitSphere.unit _
      have hz_V : (z_d, (0 : ℂ)) ∈ B.V_gd := B.hVgd_thick (Metric.mem_thickening_iff.mpr
        ⟨((radialDirection z_d).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
          have hsub : z_d - (radialDirection z_d).val = (‖z_d‖ - 1) • (radialDirection z_d).val := by
            rw [sub_smul, one_smul, scale_radialDirection z_d]
          rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith only [hhi])]
          linarith only [h1, B.hεgd_pos]⟩)
      have hEq2 := B.hVgd_eq (z_d, 0) hz_V
      rw [B.hOut2d_eq] at hEq2
      exact ⟨z_d, h2, hhi, by rw [hEq, hEq2]; rfl⟩
  have hKproj_r3d := roomT_Kproj_disj_r3Dual_of_torEq r₂.surface r₃d.surface T6.injective
    B.he_eq2 B.hsurf2_sub B.htube2_sub i₂.1.1 i₂.1.2 B.S₂ B.S₂' B.j B.j' B.hρtor_pos B.hρtor_le
    (by linarith only [B.hρtor_eq, B.hρ_tube0, B.hρ0]) (fun z => by rw [B.hS2_torEq z, B.hlam_eq])
    B.hS2'_tor_eq hRdual_split routeB07C1_αExt_pos routeB07C1_αExt_le16 routeB07C1_ρExt_pos
    routeB07C1_ρExt_le_sin8
  have hH2d_r2_disj : Disjoint (T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' r₂.surface.image)
      (B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
    refine Disjoint.union_left ?_ ?_
    · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hyP
      rcases B.hKhdin_split x hx with hIn | ⟨z_d, hlo, hhi, hEq⟩
      · have hyS := hKproj_sub_S2 hyP
        have hsub : r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_base)) ⊆
            r₂.surface.chart '' (r₂.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * B.ρ_hdin)) :=
          image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith only [B.hρ_hdin_lt])))
        rcases B.hS2_tube hyS with ⟨z', hz', hEq'⟩
        have hz'W : z' ∈ T6.W := by
          rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          exact (B.htube2_sub ⟨B.hsurf2_sub hs,
            mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, B.hρ_tube0])⟩).2
        exact Set.disjoint_left.mp B.hSep_hdin hIn (T6.injective (hh2d_W hx) hz'W hEq'.symm ▸ hsub hz')
      · have hx_r3d : x ∈ r₃d.surface.image := by
          have hle : min (min (B.ε_gd / 2) (B.η₃d / 2)) (B.ρ_tube0 / 2) ≤ B.η₃d / 2 :=
            (min_le_left _ _).trans (min_le_right _ _)
          have hz_pd := roomT_norm_gt_mem_puncturedDisk r₃d.surface.sites B.hη₃d_sites
            (by linarith only [hlo, hle, hhi]) hhi
          rw [hEq, dec.eq₃ i₁ i₂d]
          exact ⟨r₃d.surface.sites.planeInclusion z_d, r₃d.surface.sites.plane_mem_surface hz_pd, rfl⟩
        exact Set.disjoint_left.mp hKproj_r3d ⟨x, hx_r3d, rfl⟩ hyP
    · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨w, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, hEq⟩
      rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D routeB07C1_αExt_pos
        routeB07C1_αExt_le16 routeB07C1_ρExt_pos routeB07C1_ρExt_le_sin8 h1 h2 h3] at hEq
      let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
      let θ : Euc2 := ‖u‖⁻¹ • u
      let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
      let φ : Euc2 := rotAngle2D φ_a torusAntiE0
      let wv : Euc2 := rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0
      have hθ1 : ‖θ‖ = 1 := by
        dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (by linarith only [h1]), inv_mul_cancel₀ (by linarith only [h1])]
      have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
      have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
      have hq_pt := roomT_extRadUnitProj_mem_torusPunctured2D routeB07C1_αExt_pos
        routeB07C1_αExt_le16 routeB07C1_ρExt_pos routeB07C1_ρExt_le32 h1 h2 h3
      have hS2_eq : ∃ (t : twoTorus) (wc : ℂ), t ∈ puncturedTorus ∧ ‖wc‖ = B.ρ_tor ∧
          B.S₂'.torusMap B.j' (torusThickMap θ φ wv) =
            T6.Φ (r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc)) := by
        rw [B.hS2'_tor_eq]
        cases hf : i₂.1.2
        · simp only; rw [p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith only [hwv1]), B.hS2_torEq]
          let wv' : ClosedD2 := ⟨-wv, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hwv1.le)⟩
          have hwv'1 : ‖wv'.1‖ = 1 := by dsimp [wv']; rw [norm_neg]; exact hwv1
          have hq' : (⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩) ∈
              torusPunctured2D := by
            change (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 + ‖θ - torusBaseE0‖ ^ 2
            change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 at hq_pt
            linarith only [hq_pt]
          refine ⟨(p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap φ θ wv'.1)).1,
            (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap φ θ wv'.1)).2,
            p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus B.hlam0 B.hlam1.le hq' wv', ?_, rfl⟩
          dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
          rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hφ1 hθ1 hwv'1.le]
          simp only [p1bStep3_normalSign, one_mul, Complex.eta]
          rw [norm_smul, Real.norm_of_nonneg B.hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv'1, mul_one]
        · simp only; rw [B.hS2_torEq]
          refine ⟨(p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap θ φ wv)).1,
            (p1bStep3_oaiTorusPinchedMapSigned B.lam_tor B.ρ_tor 1 (torusThickMap θ φ wv)).2,
            p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus B.hlam0 B.hlam1.le hq_pt
              ⟨wv, mem_closedBall_zero_iff.mpr hwv1.le⟩, ?_, rfl⟩
          dsimp only [p1bStep3_oaiTorusPinchedMapSigned]
          rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ1 hφ1 hwv1.le]
          simp only [p1bStep3_normalSign, one_mul, Complex.eta]
          rw [norm_smul, Real.norm_of_nonneg B.hρtor_pos.le, LinearIsometryEquiv.norm_map, hwv1, mul_one]
      obtain ⟨t, wc, ht, hwc_norm, htor_eq⟩ := hS2_eq
      rw [htor_eq] at hEq
      have hs1 := B.htube2_sub (a := (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc))
        ⟨B.hsurf2_sub (r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht),
         mem_ball_zero_iff.mpr (by rw [hwc_norm]; linarith only [B.hρtor_eq, B.hρ_tube0, B.hρ0])⟩
      have hs2 := B.htube2_sub (a := (s, 0)) ⟨B.hsurf2_sub hs, mem_ball_self B.hρt0_pos⟩
      have hpair := B.e_r2.injOn hs1.1 hs2.1
        (by rw [congrFun B.he_eq2, congrFun B.he_eq2]; exact T6.injective hs1.2 hs2.2 hEq)
      have hw0 : wc = 0 := congrArg Prod.snd hpair
      rw [hw0, norm_zero] at hwc_norm; linarith only [hwc_norm, B.hρtor_pos]
  have hBody5_proj := hH2d_r2_disj.mono_left ((image_mono hbody5_sub).trans subset_union_left)
  refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
    (B.hZ_Sraw_disj_proj routeB07C1_αExt_pos routeB07C1_αExt_le16 routeB07C1_ρExt_pos routeB07C1_ρExt_le_sin8)
    hBody5_proj) (hH2d_r2_disj.mono_left subset_union_right)) ?_
  refine disjoint_iUnion_left.mpr fun q => Disjoint.mono_left (hZnew_split q) (Disjoint.union_left ?_ hBody5_proj)
  rw [Set.disjoint_left]; intro y hyV hyP
  exact (B.hVroom_sub (B.e_out.symm q.1) ((O.hRaw_props q).2.1 hyV).1).2
    (Or.inl (Or.inl (Or.inl (Or.inr (B.hS2'_thick ▸ hKproj_sub_S2 hyP)))))

end P1GraftBody5AndProj

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1Graft_body5_props
#print axioms Poincare4DModern.Core.p1Graft_Zcore_disj_proj
