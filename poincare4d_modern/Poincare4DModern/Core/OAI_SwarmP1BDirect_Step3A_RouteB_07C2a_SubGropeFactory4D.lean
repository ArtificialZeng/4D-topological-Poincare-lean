import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07C1_ResolveOutletsAndCollar4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2A_ExtSubGropeFactory4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Route B 07C2a:
# `body5` Decomposition, `Z_core` vs `K_proj` Disjointness & Sub-Grope Factory
(`OAI_SwarmP1BDirect_Step3A_RouteB_07C2a_SubGropeFactory4D`)

Modular fast-compiling helper layer for `RouteB_07C2_ResolveSingleHandle4D`:
1. **`routeB07C2_body5_props`**: localizes `routeB07C1_h2Body5` and replacement Stage-6 supports.
2. **`routeB07C2_Zcore_disj_proj`**: proves post-replacement `Z_core` avoids `K_proj`.
3. **`routeB07C2_subGropeFactory`**: assembles the shifted/contracted height-2 sub-grope pair
   `(G_subNeg, G_subPos)` feeding `04A2A.p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory`.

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

open private roomT_norm_gt_mem_planeChartSource roomT_norm_gt_mem_puncturedDisk
  roomT_extRadUnitProj_mem_torusPunctured2D roomT_Kproj_disj_r3Dual_of_torEq from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D

section RouteB07C2aHelpers

attribute [local irreducible] SmoothModelGrope4D.subGrope SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.shrinkOuterCollar

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

lemma routeB07C2_body5_props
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
    (∀ q : RouteB07C1MinusIdx dec i₁ i₂, O.Φ_new q '' (O.stage_new q).support ⊆ O.V_priv_raw q ∪ T6.Φ '' body5) ∧
    (∀ (x : Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus) {z : complexTwoSpace},
      z ∈ body5 →
      T6.Φ z ∈ T6.Φ '' (dec.r₃ i₁ i₂d).support ∨
      T6.Φ z ∈ T6.Φ '' ((dec.r₄ i₁ i₂d (B.e_out x)).support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d (B.e_out x) i₄).support) ∨
      ∃ x', x' ≠ x ∧ T6.Φ z ∈ B.V_room x') := by
  classical
  intro i₂d body5
  let r₃d := dec.r₃ i₁ i₂d
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃d : (Tower.attach r₃d (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have hsub : body5 ⊆ (dec.h₂ i₁ i₂d).support := by
    refine union_subset (dec.eq₃ i₁ i₂d ▸ Tower.stage _) (iUnion_subset fun i₃ => ?_)
    have hh3 : (dec.h₃ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support := dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃
    refine (union_subset (dec.eq₄ i₁ i₂d i₃ ▸ Tower.stage _) (iUnion_subset fun i₄ => ?_)).trans hh3
    exact (dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.stage _).trans (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄)
  have hcpt : IsCompact body5 := by
    have : Finite r₃d.Outlet := inferInstance
    have : ∀ i₃, Finite (dec.r₄ i₁ i₂d i₃).Outlet := fun _ => inferInstance
    exact r₃d.compact_support.union (isCompact_iUnion fun i₃ =>
      (dec.r₄ i₁ i₂d i₃).compact_support.union (isCompact_iUnion fun i₄ => (dec.r₅ i₁ i₂d i₃ i₄).compact_support))
  refine ⟨hsub, hcpt, ?_, ?_⟩
  · rintro q _ ⟨z, hz, rfl⟩
    by_cases hb : z ∈ (O.stage_new q).surface.attachingBoundary.support
    · right
      have hgb := (O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.2.1.framedCircle_image_eq
      have hz5 : z ∈ ((dec.r₅ i₁ i₂d q.1 q.2.1).outletCircle q.2.2).support := hgb ▸ hb
      have hΦeq : O.Φ_new q z = T6.Φ z :=
        Filter.EventuallyEq.eq_of_nhds ((O.hRaw_props q).2.2.2.2.2.2.2.2.2.2.1.filter_mono (nhds_le_nhdsSet hz5))
      rw [hΦeq]
      exact ⟨z, Or.inr (mem_iUnion.mpr ⟨q.1, Or.inr (mem_iUnion.mpr ⟨q.2.1,
        (dec.r₅ i₁ i₂d q.1 q.2.1).nostrict ((dec.r₅ i₁ i₂d q.1 q.2.1).tips q.2.2 hz5)⟩)⟩), rfl⟩
    · left; exact (O.hRaw_props q).2.2.2.2.2.2.2.2.2.1 ⟨z, (O.stage_new q).interiorSupport_eq.symm ▸ ⟨hz, hb⟩, rfl⟩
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
            exact (dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄) ((dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.stage _) hi₄)
        by_cases hbd : z ∈ (dec.h₃ i₁ i₂d i₃).attachingBoundary.support
        · rw [(ha₃d.entry i₃).framedCircle_image_eq] at hbd
          exact Or.inl ⟨z, r₃d.body (r₃d.surface.outgoingBoundary_subset_interior i₃.1 hbd).1, rfl⟩
        · refine Or.inr (Or.inr ⟨B.e_out.symm i₃, fun h => heq (by rw [← h, B.e_out.apply_symm_apply]), ?_⟩)
          have hmem : T6.Φ z ∈ T6.Φ '' (dec.h₃ i₁ i₂d (B.e_out (B.e_out.symm i₃))).interiorSupport := by
            rw [B.e_out.apply_symm_apply]; exact ⟨z, ⟨hz_h3, hbd⟩, rfl⟩
          exact B.hVroom_h3 (B.e_out.symm i₃) hmem

set_option maxHeartbeats 1600000 in
/-- `Z_core` (post-replacement core) avoids the exterior linking-annulus projection `K_proj`. -/
lemma routeB07C2_Zcore_disj_proj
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
      T6.Φ '' (dec.r₂ i₁).surface.image ∪ ⋃ q : RouteB07C1MinusIdx dec i₁ i₂, O.Φ_new q '' (O.stage_new q).support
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
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hs₂ : (Tower.attach r₂ (dec.h₂ i₁)).support ⊆ T6.W := dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans hs₁
  have hh2d_W : (dec.h₂ i₁ i₂d).support ⊆ T6.W := (Tower.child_subset (dec.h₂ i₁) i₂d).trans hs₂
  obtain ⟨hbody5_sub, _, hZnew_split, _⟩ := routeB07C2_body5_props B O
  have hKproj_sub_S2 : B.S₂'.torusMap B.j' '' ((extRadUnitProj ∘ modelLinkingAnnulus4D α_ext ρ_ext) ''
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ⊆ B.S₂.toThickened.thickening := by
    rintro _ ⟨_, ⟨z, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    rw [← B.hS2'_thick, B.S₂'.thickening_eq]; right; refine mem_iUnion.mpr ⟨B.j', _, ?_, rfl⟩
    rw [Function.comp_apply, p1bStep3A_extRadUnitProj_modelLinkingAnnulus4D routeB07C1_αExt_pos
      routeB07C1_αExt_le16 routeB07C1_ρExt_pos routeB07C1_ρExt_le_sin8 h1 h2 h3]
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [h1]), inv_mul_cancel₀ (by linarith only [h1])])⟩
    let φ_a : ℝ := (1 / 8 : ℝ) * (2 * (‖u‖ - 1)) * (Real.sin α_ext + ρ_ext * v 1)
    let φ : BoundaryS1 := ⟨rotAngle2D φ_a torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let wv : ClosedD2 := ⟨rotAngle2D (Real.pi * (1 - 2 * (‖u‖ - 1)) - (1 / 8 : ℝ) * ρ_ext * v 0) torusBaseE0,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact ⟨((θ, φ), wv), ⟨roomT_extRadUnitProj_mem_torusPunctured2D routeB07C1_αExt_pos routeB07C1_αExt_le16
      routeB07C1_ρExt_pos routeB07C1_ρExt_le32 h1 h2 h3, trivial⟩, rfl⟩
  have hRdual_split : ∀ y ∈ T6.Φ '' r₃d.surface.image,
      y ∉ B.S₂.toThickened.thickening ∨
      ∃ z_d : ℂ, 1 - B.ρ_tube0 < ‖z_d‖ ∧ ‖z_d‖ ≤ 1 ∧
        y = T6.Φ (r₂.surface.chart (r₂.surface.sites.outletChart i₂.1.1.1 (p1bStep3_swapFactor i₂.1.2) 1 (z_d, 0))) := by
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
        exact (B.htube2_sub ⟨B.hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, B.hρ_tube0])⟩).2
      exact Set.disjoint_left.mp B.hSep_hdin hIn (T6.injective (hh2d_W hxb) hz'W hEq'.symm ▸ hsub hz')
    · right
      have h1 : 1 - B.ε_gd / 2 < ‖z_d‖ := by
        linarith only [hlo, min_le_left (B.ε_gd / 2) (B.η₃d / 2), min_le_left (min (B.ε_gd / 2) (B.η₃d / 2)) (B.ρ_tube0 / 2)]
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
    B.hS2'_tor_eq hRdual_split routeB07C1_αExt_pos routeB07C1_αExt_le16 routeB07C1_ρExt_pos routeB07C1_ρExt_le_sin8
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
          exact (B.htube2_sub ⟨B.hsurf2_sub hs, mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hw, B.hρ_tube0])⟩).2
        exact Set.disjoint_left.mp B.hSep_hdin hIn (T6.injective (hh2d_W hx) hz'W hEq'.symm ▸ hsub hz')
      · have hx_r3d : x ∈ r₃d.surface.image := by
          have hle : min (min (B.ε_gd / 2) (B.η₃d / 2)) (B.ρ_tube0 / 2) ≤ B.η₃d / 2 :=
            (min_le_left _ _).trans (min_le_right _ _)
          have hz_pd := roomT_norm_gt_mem_puncturedDisk r₃d.surface.sites B.hη₃d_sites (by linarith only [hlo, hle, B.hη₃d_pos]) hhi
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
      have hθ1 : ‖θ‖ = 1 := by dsimp [θ]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [h1]), inv_mul_cancel₀ (by linarith only [h1])]
      have hφ1 : ‖φ‖ = 1 := by dsimp [φ]; rw [norm_rotAngle2D, norm_torusAntiE0]
      have hwv1 : ‖wv‖ = 1 := by dsimp [wv]; rw [norm_rotAngle2D, norm_torusBaseE0]
      have hq_pt := roomT_extRadUnitProj_mem_torusPunctured2D routeB07C1_αExt_pos routeB07C1_αExt_le16
        routeB07C1_ρExt_pos routeB07C1_ρExt_le32 h1 h2 h3
      have hS2_eq : ∃ (t : twoTorus) (wc : ℂ), t ∈ puncturedTorus ∧ ‖wc‖ = B.ρ_tor ∧
          B.S₂'.torusMap B.j' (torusThickMap θ φ wv) =
            T6.Φ (r₂.surface.chart (r₂.surface.sites.torusInclusion i₂.1.1.1 t, wc)) := by
        rw [B.hS2'_tor_eq]
        cases hf : i₂.1.2
        · simp only; rw [p1bStep3A_torusSwapInv_torusThickMap hθ1 hφ1 (by linarith only [hwv1]), B.hS2_torEq]
          let wv' : ClosedD2 := ⟨-wv, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; exact hwv1.le)⟩
          have hwv'1 : ‖wv'.1‖ = 1 := by dsimp [wv']; rw [norm_neg]; exact hwv1
          have hq' : (⟨φ, mem_sphere_zero_iff_norm.mpr hφ1⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ1⟩) ∈ torusPunctured2D := by
            change (1 / 16 : ℝ) ≤ ‖φ - torusBaseE0‖ ^ 2 + ‖θ - torusBaseE0‖ ^ 2
            change (1 / 16 : ℝ) ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 at hq_pt; linarith only [hq_pt]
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
            p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus B.hlam0 B.hlam1.le hq_pt ⟨wv, mem_closedBall_zero_iff.mpr hwv1.le⟩, ?_, rfl⟩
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
      have hpair := B.e_r2.injOn hs1.1 hs2.1 (by rw [congrFun B.he_eq2, congrFun B.he_eq2]; exact T6.injective hs1.2 hs2.2 hEq)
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

set_option maxHeartbeats 1800000 in
/-- Caller-supplied sub-grope factory `hSubClean` feeding `04A2A.p1bStep3_uniEng_exterior_TMinus_with_subGropeFactory`. -/
lemma routeB07C2_subGropeFactory
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    (hZSraw_disj_Uminus : Disjoint Z_Sraw_core U_minus)
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let Z_core := Z_Sraw_core ∪ T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d ∪
      T6.Φ '' (dec.r₂ i₁).surface.image ∪ ⋃ q : RouteB07C1MinusIdx dec i₁ i₂, O.Φ_new q '' (O.stage_new q).support
    let E_caps_sh := ⋃ x, (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier
    let E_open_sh := ⋃ x, (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier
    let G_A_cut := (B.G_A.shrinkOuterCollar hc0 hc).1
    let b_cut := u04A2A_gropeBdry G_A_cut
    have hnegα : |-routeB07C1_αExt| ≤ gropeShiftBound 3 := routeB07C1_negαExt_gb
    have hαabs : |routeB07C1_αExt| ≤ gropeShiftBound 3 := routeB07C1_αExt_gb
    have hnegα16 : |-routeB07C1_αExt| ≤ 1 / 16 := (hnegα.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
    have hαabs16 : |routeB07C1_αExt| ≤ 1 / 16 := (hαabs.trans (gropeShiftBound_le_200 3)).trans (by norm_num)
    have hρ32 : routeB07C1_ρExt ≤ 1 / 32 := routeB07C1_ρExt_le32
    ∃ (G_subNeg : SmoothModelGrope4D (b_cut.subDiscRot hnegα16 routeB07C1_ρExt_pos hρ32) 2)
      (G_subPos : SmoothModelGrope4D (b_cut.subDiscRot hαabs16 routeB07C1_ρExt_pos hρ32) 2),
      SmoothModelGrope4D.bodyCarrier G_subNeg ⊆
        SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hnegα routeB07C1_ρExt_pos hρ32).1 ∧
      SmoothModelGrope4D.bodyCarrier G_subPos ⊆
        SmoothModelGrope4D.bodyCarrier (G_A_cut.subGropeRot hαabs routeB07C1_ρExt_pos hρ32).1 ∧
      SmoothModelGrope4D.capsCarrier G_subNeg ⊆ E_caps_sh ∧
      SmoothModelGrope4D.capsCarrier G_subPos ⊆ E_caps_sh ∧
      SmoothModelGrope4D.openCapsCarrier G_subNeg ⊆ E_open_sh ∧
      SmoothModelGrope4D.openCapsCarrier G_subPos ⊆ E_open_sh ∧
      Disjoint (SmoothModelGrope4D.openCapsCarrier G_subNeg) (SmoothModelGrope4D.bodyCarrier G_subPos) ∧
      Disjoint (SmoothModelGrope4D.openCapsCarrier G_subPos) (SmoothModelGrope4D.bodyCarrier G_subNeg) ∧
      Disjoint G_subNeg.carrier Z_core ∧
      Disjoint G_subPos.carrier Z_core := by
  classical
  intro i₂d Z_core E_caps_sh E_open_sh G_A_cut b_cut hnegα hαabs hnegα16 hαabs16 hρ32
  let r₃d := dec.r₃ i₁ i₂d
  let α_ext := routeB07C1_αExt
  let ρ_ext := routeB07C1_ρExt
  let Idx3 := Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus
  let CovNeg := uniEngShiftedStageCover B.G_A routeB07C1_negαExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  let CovPos := uniEngShiftedStageCover B.G_A routeB07C1_αExt_gb routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  obtain ⟨hbody5_sub, _, hZnew_split, hBody5_split⟩ := routeB07C2_body5_props B O
  have hCh_in_Vroom (x : Idx3) : (O.out x).chNeg_h1.carrier ⊆ B.V_room x ∧ (O.out x).chPos_h1.carrier ⊆ B.V_room x := by
    let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
    let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
    let chN := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
    let chP := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
    constructor
    · intro y hy
      by_cases hyb : y ∈ Set.range bN.map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1
          (SmoothModelGrope4D.bdry_subset_bodyCarrier chN hyb)))
      · exact ((O.out x).hNeg_car ⟨hy, hyb⟩).1.1
    · intro y hy
      by_cases hyb : y ∈ Set.range bP.map
      · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1
          (SmoothModelGrope4D.bdry_subset_bodyCarrier chP hyb)))
      · exact ((O.out x).hPos_car ⟨hy, hyb⟩).1.1
  have hCh_disj_Vraw (x : Idx3) (q : RouteB07C1MinusIdx dec i₁ i₂) :
      Disjoint (O.out x).chNeg_h1.carrier (O.V_priv_raw q) ∧ Disjoint (O.out x).chPos_h1.carrier (O.V_priv_raw q) := by
    by_cases hq : B.e_out.symm q.1 = x
    · constructor
      · rw [Set.disjoint_left]; intro y hyN hyV
        have hsub := ((O.hRaw_props q).2.1 hyV).2; rw [hq] at hsub; exact hsub (Or.inl (Or.inl (Or.inr hyN)))
      · rw [Set.disjoint_left]; intro y hyP hyV
        have hsub := ((O.hRaw_props q).2.1 hyV).2; rw [hq] at hsub; exact hsub (Or.inl (Or.inr hyP))
    · constructor
      · exact (B.hVroom_pw (Ne.symm hq)).mono (hCh_in_Vroom x).1 ((O.hRaw_props q).2.1.trans sdiff_subset)
      · exact (B.hVroom_pw (Ne.symm hq)).mono (hCh_in_Vroom x).2 ((O.hRaw_props q).2.1.trans sdiff_subset)
  let θ₀ : ℝ := Real.arcsin (8 * α_ext)
  have h8α_pos : 0 < 8 * α_ext := by have := routeB07C1_αExt_pos; positivity
  have h8α_le1 : 8 * α_ext ≤ 1 := by linarith only [routeB07C1_αExt_le16]
  have hθ₀_pos : 0 < θ₀ := Real.arcsin_pos.mpr h8α_pos
  have hsin_θ₀ : Real.sin θ₀ = 8 * α_ext := Real.sin_arcsin (by linarith only [h8α_pos]) h8α_le1
  have hρext_sinθ : ρ_ext ≤ |Real.sin θ₀| / 4 := by
    rw [hsin_θ₀, abs_of_pos h8α_pos]
    have h1 : ρ_ext ≤ Real.sin α_ext / 16 := min_le_left _ _
    have h2 : Real.sin α_ext ≤ α_ext := Real.sin_le routeB07C1_αExt_pos.le
    linarith only [h1, h2, routeB07C1_αExt_pos]
  have hCh_h1_disj_Zcore (x : Idx3) :
      Disjoint (O.out x).chNeg_h1.carrier Z_core ∧ Disjoint (O.out x).chPos_h1.carrier Z_core := by
    have hαneg_eq_θ : |routeB07C1_αNeg x| = θ₀ := by
      cases x with
      | inl _ => dsimp [routeB07C1_αNeg, θ₀, α_ext]; rw [mul_neg, Real.arcsin_neg, abs_neg, abs_of_pos hθ₀_pos]
      | inr _ => dsimp [routeB07C1_αNeg, θ₀, α_ext]; rw [mul_neg, Real.arcsin_neg, neg_neg, abs_of_pos hθ₀_pos]
    have hαpos_eq_θ : |routeB07C1_αPos x| = θ₀ := by
      cases x with
      | inl _ => dsimp [routeB07C1_αPos, θ₀, α_ext]; rw [abs_of_pos hθ₀_pos]
      | inr _ => dsimp [routeB07C1_αPos, θ₀, α_ext]; rw [abs_neg, abs_of_pos hθ₀_pos]
    have hchN_avoid := B.hGA_child_subGrope_avoid x (by rw [hαneg_eq_θ]; exact hθ₀_pos)
      (routeB07C1_αNeg_gb x) routeB07C1_ρExt_pos (by
        cases x with
        | inl _ => dsimp [routeB07C1_αNeg]; rw [mul_neg, Real.arcsin_neg, Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ => dsimp [routeB07C1_αNeg]; rw [mul_neg, Real.arcsin_neg, neg_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hchP_avoid := B.hGA_child_subGrope_avoid x (by rw [hαpos_eq_θ]; exact hθ₀_pos)
      (routeB07C1_αPos_gb x) routeB07C1_ρExt_pos (by
        cases x with
        | inl _ => dsimp [routeB07C1_αPos]; rw [hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos])
        | inr _ => dsimp [routeB07C1_αPos]; rw [Real.sin_neg, abs_neg, hsin_θ₀, abs_of_pos h8α_pos]
                   exact hρext_sinθ.trans (by rw [hsin_θ₀, abs_of_pos h8α_pos]))
    have hGen : ∀ {b' : FramedDiskBoundary M OG.obstacleWExt} {Z_av : Set M} (H : SmoothModelGrope4D b' 1),
        H.carrier ⊆ B.V_room x →
        H.carrier \ Set.range b'.map ⊆ B.V_room x \
          (Z_av ∪ T6.Φ '' ((dec.r₄ i₁ i₂d (B.e_out x)).support ∪ ⋃ i₄, (dec.r₅ i₁ i₂d (B.e_out x) i₄).support)) →
        Disjoint (Set.range b'.map) (T6.Φ '' (r₃d.support ∪ (dec.h₃ i₁ i₂d (B.e_out x)).support)) →
        (∀ q : RouteB07C1MinusIdx dec i₁ i₂, Disjoint H.carrier (O.V_priv_raw q)) →
        Disjoint H.carrier Z_core := fun H hH_V hH_car hb_disj hH_Vraw => by
      have hH_body5 : Disjoint H.carrier (T6.Φ '' routeB07C1_h2Body5 dec i₁ i₂d) := by
        rw [Set.disjoint_left]; rintro y hyH ⟨z, hz, rfl⟩
        rcases hBody5_split x hz with hr3d | h45 | ⟨x', hne', hx'⟩
        · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inl (Or.inl (Or.inl hr3d))))
        · by_cases hyb : T6.Φ z ∈ Set.range b'.map
          · refine Set.disjoint_left.mp hb_disj hyb ?_
            rcases h45 with ⟨z', hz', hEq'⟩
            have hz'_h3 : z' ∈ (dec.h₃ i₁ i₂d (B.e_out x)).support := by
              rcases hz' with h4 | h5
              · exact (dec.eq₄ i₁ i₂d (B.e_out x) ▸ Tower.stage _) h4
              · rcases mem_iUnion.mp h5 with ⟨i₄, hi₄⟩
                exact (dec.eq₄ i₁ i₂d (B.e_out x) ▸ Tower.child_subset _ i₄) ((dec.eq₅ i₁ i₂d (B.e_out x) i₄ ▸ Tower.stage _) hi₄)
            exact ⟨z', Or.inr hz'_h3, hEq'⟩
          · exact (hH_car ⟨hyH, hyb⟩).2 (Or.inr h45)
        · exact Set.disjoint_left.mp (B.hVroom_pw hne') hx' (hH_V hyH)
      rw [Set.disjoint_left]; intro y hyH hyZ
      rcases hyZ with ((hSraw | hb5) | hr2) | hNew
      · exact Set.disjoint_left.mp hZSraw_disj_Uminus hSraw (B.hVroom_sub x (hH_V hyH)).1
      · exact Set.disjoint_left.mp hH_body5 hyH hb5
      · exact (B.hVroom_sub x (hH_V hyH)).2 (Or.inl (Or.inr hr2))
      · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
        rcases hZnew_split q hq with hV | hb5
        · exact Set.disjoint_left.mp (hH_Vraw q) hyH hV
        · exact Set.disjoint_left.mp hH_body5 hyH hb5
    exact ⟨hGen (O.out x).chNeg_h1 (hCh_in_Vroom x).1 ((O.out x).hNeg_car.trans diff_subset)
        (hchN_avoid.2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier _)) (fun q => (hCh_disj_Vraw x q).1),
      hGen (O.out x).chPos_h1 (hCh_in_Vroom x).2 ((O.out x).hPos_car.trans diff_subset)
        (hchP_avoid.2.mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier _)) (fun q => (hCh_disj_Vraw x q).2)⟩
  have hBodySub_A (j : Fin B.G_A.stage.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (O.out (Sum.inl j)).chNeg_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childA j)
          (abs_arcsin_eight_le_gropeShiftBound hnegα) routeB07C1_ρExt_pos hρ32).1 := fun y hy => by
    rw [(O.out (Sum.inl j)).hNeg_body] at hy
    change y ∈ (SmoothModelGrope4D.subGrope (B.G_A.childA j)
      (abs_arcsin_eight_le_gropeShiftBound hnegα) routeB07C1_ρExt_pos hρ32).1.stage.toThickened.thickening at hy
    exact Or.inl (Or.inl hy)
  have hBodySub_B (j : Fin B.G_A.stage.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (O.out (Sum.inr j)).chNeg_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childB j)
          (show |-Real.arcsin (8 * (-routeB07C1_αExt))| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hnegα) routeB07C1_ρExt_pos hρ32).1 := fun y hy => by
    rw [(O.out (Sum.inr j)).hNeg_body] at hy
    change y ∈ (SmoothModelGrope4D.subGrope (B.G_A.childB j)
      (show |-Real.arcsin (8 * (-routeB07C1_αExt))| ≤ gropeShiftBound 2 by
        rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hnegα) routeB07C1_ρExt_pos hρ32).1.stage.toThickened.thickening at hy
    exact Or.inl (Or.inl hy)
  have hOpenN_disj (x : Idx3) : Disjoint (O.out x).chNeg_h1.openCapsCarrier
      (uniEngShiftedStageCover B.G_A hnegα routeB07C1_ρExt_pos hρ32 ∪
        (⋃ l, (O.out (Sum.inl l)).chNeg_h1.bodyCarrier) ∪ (⋃ l, (O.out (Sum.inr l)).chNeg_h1.bodyCarrier)) := by
    rw [Set.disjoint_left]; intro y hyO hBad
    have hO := (O.out x).hNeg_open hyO
    rcases hBad with (hCov | hLA) | hLB
    · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCov)))))
    · rcases mem_iUnion.mp hLA with ⟨l, hl⟩
      by_cases hxl : x = Sum.inl l
      · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (O.out (Sum.inl l)).chNeg_h1) hyO hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).1 (Or.inl hl))
    · rcases mem_iUnion.mp hLB with ⟨l, hl⟩
      by_cases hxl : x = Sum.inr l
      · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (O.out (Sum.inr l)).chNeg_h1) hyO hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).1 (Or.inl hl))
  obtain ⟨G_subNeg, hSN_body, hSN_caps, hSN_open, hSN_car⟩ :=
    p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2 B.G_A hnegα routeB07C1_ρExt_pos hρ32
      (fun j => (O.out (Sum.inl j)).chNeg_h1) (fun j => (O.out (Sum.inr j)).chNeg_h1)
      hBodySub_A hBodySub_B (fun j => hOpenN_disj (Sum.inl j)) (fun j => hOpenN_disj (Sum.inr j)) hc0 hc
  have hBodySub_AP (j : Fin B.G_A.stage.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (O.out (Sum.inl j)).chPos_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childA j)
          (abs_arcsin_eight_le_gropeShiftBound hαabs) routeB07C1_ρExt_pos hρ32).1 := fun y hy => by
    rw [(O.out (Sum.inl j)).hPos_body] at hy
    change y ∈ (SmoothModelGrope4D.subGrope (B.G_A.childA j)
      (abs_arcsin_eight_le_gropeShiftBound hαabs) routeB07C1_ρExt_pos hρ32).1.stage.toThickened.thickening at hy
    exact Or.inl (Or.inl hy)
  have hBodySub_BP (j : Fin B.G_A.stage.toThickened.genus) :
      SmoothModelGrope4D.bodyCarrier (O.out (Sum.inr j)).chPos_h1 ⊆
        SmoothModelGrope4D.bodyCarrier (SmoothModelGrope4D.subGrope (B.G_A.childB j)
          (show |-Real.arcsin (8 * routeB07C1_αExt)| ≤ gropeShiftBound 2 by
            rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hαabs) routeB07C1_ρExt_pos hρ32).1 := fun y hy => by
    rw [(O.out (Sum.inr j)).hPos_body] at hy
    change y ∈ (SmoothModelGrope4D.subGrope (B.G_A.childB j)
      (show |-Real.arcsin (8 * routeB07C1_αExt)| ≤ gropeShiftBound 2 by
        rw [abs_neg]; exact abs_arcsin_eight_le_gropeShiftBound hαabs) routeB07C1_ρExt_pos hρ32).1.stage.toThickened.thickening at hy
    exact Or.inl (Or.inl hy)
  have hOpenP_disj (x : Idx3) : Disjoint (O.out x).chPos_h1.openCapsCarrier
      (uniEngShiftedStageCover B.G_A hαabs routeB07C1_ρExt_pos hρ32 ∪
        (⋃ l, (O.out (Sum.inl l)).chPos_h1.bodyCarrier) ∪ (⋃ l, (O.out (Sum.inr l)).chPos_h1.bodyCarrier)) := by
    rw [Set.disjoint_left]; intro y hyO hBad
    have hO := (O.out x).hPos_open hyO
    rcases hBad with (hCov | hLA) | hLB
    · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inr hCov))))
    · rcases mem_iUnion.mp hLA with ⟨l, hl⟩
      by_cases hxl : x = Sum.inl l
      · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (O.out (Sum.inl l)).chPos_h1) hyO hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).2 (Or.inl hl))
    · rcases mem_iUnion.mp hLB with ⟨l, hl⟩
      by_cases hxl : x = Sum.inr l
      · subst hxl; exact Set.disjoint_left.mp (step1_grope_openCaps_disj_body (O.out (Sum.inr l)).chPos_h1) hyO hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).2 (Or.inl hl))
  obtain ⟨G_subPos, hSP_body, hSP_caps, hSP_open, hSP_car⟩ :=
    p1bStep3_uniEng_subGropeRot_replace_children_h3_to_h2 B.G_A hαabs routeB07C1_ρExt_pos hρ32
      (fun j => (O.out (Sum.inl j)).chPos_h1) (fun j => (O.out (Sum.inr j)).chPos_h1)
      hBodySub_AP hBodySub_BP (fun j => hOpenP_disj (Sum.inl j)) (fun j => hOpenP_disj (Sum.inr j)) hc0 hc
  have hStage_disj_Zcore : ∀ {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 3)
      (hρs : ρ_ext ≤ |Real.sin β| / 8)
      (hCov_sub : uniEngShiftedStageCover B.G_A hβ routeB07C1_ρExt_pos hρ32 ⊆ CovNeg ∪ CovPos),
      Disjoint ((G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3))
        routeB07C1_ρExt_pos hρ32).toThickened.thickening) Z_core := by
    intro β hβ0 hβ hρs hCov_sub
    have hSub_cov := shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hβ routeB07C1_ρExt_pos hρ32 hc0 hc
    have hSub_GA : ((G_A_cut.rotNegPiDivTwo.stage.subStage (hβ.trans (gropeShiftBound_le_200 3))
        routeB07C1_ρExt_pos hρ32).toThickened.thickening) ⊆ B.G_A.carrier :=
      hSub_cov.trans ((uniEngShiftedStageCover_subset_thickening B.G_A hβ routeB07C1_ρExt_pos hρ32).trans
        (fun _ hy => Or.inl (Or.inl (Or.inl hy))))
    have hDisj_h2d := (B.hGA_shiftedCover_avoid hβ0 hβ routeB07C1_ρExt_pos hρs).2 hc0 hc
    rw [Set.disjoint_left]; intro y hyS hyZ
    rcases hyZ with ((hSraw | hb5) | hr2) | hNew
    · exact Set.disjoint_left.mp B.hGA_car_disj_ZSraw (hSub_GA hyS) hSraw
    · exact Set.disjoint_left.mp hDisj_h2d hyS (image_mono hbody5_sub hb5)
    · exact Set.disjoint_left.mp B.hGA_car_disj_r2 (hSub_GA hyS) hr2
    · rcases mem_iUnion.mp hNew with ⟨q, hq⟩
      rcases hZnew_split q hq with hV | hb5
      · rcases hCov_sub (hSub_cov hyS) with hCN | hCP
        · exact ((O.hRaw_props q).2.1 hV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCN)))))))
        · exact ((O.hRaw_props q).2.1 hV).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCP))))))
      · exact Set.disjoint_left.mp hDisj_h2d hyS (image_mono hbody5_sub hb5)
  refine ⟨G_subNeg, G_subPos, hSN_body, hSP_body, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSN_caps]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact subset_union_left.trans (subset_iUnion (fun x => (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) (Sum.inl j))
    · exact subset_union_left.trans (subset_iUnion (fun x => (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) (Sum.inr j))
  · rw [hSP_caps]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact subset_union_right.trans (subset_iUnion (fun x => (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) (Sum.inl j))
    · exact subset_union_right.trans (subset_iUnion (fun x => (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) (Sum.inr j))
  · rw [hSN_open]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact subset_union_left.trans (subset_iUnion (fun x => (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier) (Sum.inl j))
    · exact subset_union_left.trans (subset_iUnion (fun x => (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier) (Sum.inr j))
  · rw [hSP_open]; refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact subset_union_right.trans (subset_iUnion (fun x => (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier) (Sum.inl j))
    · exact subset_union_right.trans (subset_iUnion (fun x => (O.out x).chNeg_h1.openCapsCarrier ∪ (O.out x).chPos_h1.openCapsCarrier) (Sum.inr j))
  · rw [hSN_open, Set.disjoint_left]; intro y hyO hyPB
    have hyx : ∃ x : Idx3, y ∈ (O.out x).chNeg_h1.openCapsCarrier := by
      rcases hyO with hA | hB
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact ⟨Sum.inl j, hj⟩
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact ⟨Sum.inr j, hj⟩
    rcases hyx with ⟨x, hx⟩
    have hO := (O.out x).hNeg_open hx
    rcases hSP_car (Or.inl hyPB) with (hSt | hPA) | hPB
    · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inr
        (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hαabs routeB07C1_ρExt_pos hρ32 hc0 hc hSt)))))
    · rcases mem_iUnion.mp hPA with ⟨l, hl⟩
      by_cases hxl : x = Sum.inl l
      · subst hxl; exact Set.disjoint_left.mp (O.out (Sum.inl l)).hPair_disj (Or.inr (step1_grope_openCaps_sub_caps _ hx)) hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).2 hl)
    · rcases mem_iUnion.mp hPB with ⟨l, hl⟩
      by_cases hxl : x = Sum.inr l
      · subst hxl; exact Set.disjoint_left.mp (O.out (Sum.inr l)).hPair_disj (Or.inr (step1_grope_openCaps_sub_caps _ hx)) hl
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).2 hl)
  · rw [hSP_open, Set.disjoint_left]; intro y hyO hyNB
    have hyx : ∃ x : Idx3, y ∈ (O.out x).chPos_h1.openCapsCarrier := by
      rcases hyO with hA | hB
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩; exact ⟨Sum.inl j, hj⟩
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩; exact ⟨Sum.inr j, hj⟩
    rcases hyx with ⟨x, hx⟩
    have hO := (O.out x).hPos_open hx
    rcases hSN_car (Or.inl hyNB) with (hSt | hNA) | hNB
    · exact hO.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (shrinkOuterCollar_rotSubStage_subset_uniEngShiftedStageCover B.G_A hnegα routeB07C1_ρExt_pos hρ32 hc0 hc hSt))))))
    · rcases mem_iUnion.mp hNA with ⟨l, hl⟩
      by_cases hxl : x = Sum.inl l
      · subst hxl; exact Set.disjoint_left.mp (O.out (Sum.inl l)).hPair_disj hl (Or.inr (step1_grope_openCaps_sub_caps _ hx))
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inl l)).1 hl)
    · rcases mem_iUnion.mp hNB with ⟨l, hl⟩
      by_cases hxl : x = Sum.inr l
      · subst hxl; exact Set.disjoint_left.mp (O.out (Sum.inr l)).hPair_disj hl (Or.inr (step1_grope_openCaps_sub_caps _ hx))
      · exact Set.disjoint_left.mp (B.hVroom_pw hxl) hO.1.1 ((hCh_in_Vroom (Sum.inr l)).1 hl)
  · refine Disjoint.mono_left hSN_car (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
    · exact hStage_disj_Zcore (neg_ne_zero.mpr routeB07C1_αExt_pos.ne') hnegα
        (by rw [Real.sin_neg, abs_neg, abs_of_pos routeB07C1_sin_αExt_pos]; exact routeB07C1_ρExt_le_sin8) subset_union_left
    · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inl j)).1
    · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inr j)).1
  · refine Disjoint.mono_left hSP_car (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
    · exact hStage_disj_Zcore routeB07C1_αExt_pos.ne' hαabs
        (by rw [abs_of_pos routeB07C1_sin_αExt_pos]; exact routeB07C1_ρExt_le_sin8) subset_union_right
    · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inl j)).2
    · exact disjoint_iUnion_left.mpr fun j => (hCh_h1_disj_Zcore (Sum.inr j)).2

end RouteB07C2aHelpers

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB07C2_body5_props
#print axioms Poincare4DModern.Core.routeB07C2_Zcore_disj_proj
#print axioms Poincare4DModern.Core.routeB07C2_subGropeFactory
