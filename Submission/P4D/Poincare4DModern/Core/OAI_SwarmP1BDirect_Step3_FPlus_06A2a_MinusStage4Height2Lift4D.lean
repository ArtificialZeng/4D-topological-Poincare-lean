import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_05A_Height4ContractAndBaseRest4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06A1_CoreSurfaceCover4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6ModelDisk4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_LiftHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Stage-4 Height-2 `extCollar` Lift for Prop. 18.1 Step 1
(`OAI_SwarmP1BDirect_Step3_FPlus_06A2a_MinusStage4Height2Lift4D`)

Builds the clean height-2 smooth model grope `H₂ : SmoothModelGrope4D b₄ 2` lifting any `(-)`-side
Stage-3 child `(r₄, r₅, r₆)` with:
1. Standardized `extBasisModel4D` outer collars on EVERY Stage-5 child `(H₂.childA j).stage` and
   `(H₂.childB j).stage` (ready for `p1bStep3_uniEng_height2_balance_stage2_outlets` in `04A1B2`),
2. Exact `p1bStep3_oaiTorusPinchedMapSigned (2π ρ_tor5) ρ_tor5 sgn₅` torus charts on every Stage-5
   handle (ready for `04A1C` collar restoration),
3. Exact core-surface coverage `Φ '' r₄.surface.image ⊆ H₂.stage.toThickened.coreSurface ∪ K_r4_col`
   and `Φ '' (r₅ i₄).surface.image ⊆ S₅.toThickened.coreSurface ∪ H₂.stage.toThickened.thickening`
   (via `fplus_extCollarStage_covers_oaiImage` from `FPlus_06A1`),
4. `H₂.carrier \ range b₄.map ⊆ Φ '' W_amb \ K_r4_col`, a two-zone localization of `H₂.carrier`
   (`Φ '' U_box` or `S₄`'s `extPolarCollarMap` outer collar), and `DiffeoOn` + sibling-avoiding
   inward collar width bounds on every Stage-5 outlet `(r₅ i₄).outletCircle i₅` at `2 * ρ_tor5`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Stage4Height2Lift

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Collar Radius Strict Bound & Stage-5 Height-1 `extCollar` Lift -/

/-- At `v = 0` and `‖u‖ < 1`, the first coordinate of `p1bStep3A_extPolarCollarMap η δ ρ Λ sgn`
has norm strictly less than `1 - ρ`. -/
lemma fplus_extPolarCollarMap_norm_lt_of_v0
    {η δ ρ Λ sgn : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8)
    (hρ0 : 0 < ρ) (hρ_δ : ρ < δ / 8)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (_hsgn : |sgn| = 1)
    {u : Euc2} (hu_lt : ‖u‖ < 1) :
    ‖(p1bStep3A_extPolarCollarMap η δ ρ Λ sgn (euc2ProdToEuc4 (u, 0))).1‖ < 1 - ρ := by
  have hδ8 : δ ≤ 1 / 8 := by linarith
  by_cases hle : ‖u‖ ≤ 1 - δ / 2
  · rw [p1bStep3A_extPolarCollarMap_eq_polar (by simpa using hle)]
    by_cases hle2 : ‖u‖ ≤ 1 - η / 2
    · rw [p1bStep3_polarCollarMap_eq_inner (by simpa using hle2)]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, LinearIsometryEquiv.norm_map]; linarith
    · rw [p1bStep3_polarCollarMap_eq_outer (by simpa using lt_of_not_ge hle2)]
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply]
      have hpos : 0 < ‖u‖ := by linarith
      have hchi := p1bStep3_collarChi_mem_Icc η ‖u‖
      have hrn : (p1bStep3_radNorm2D η ρ sgn ‖u‖ 0).1 = ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ := by
        unfold p1bStep3_radNorm2D; simp [Real.cos_zero]
      have hrn_pos : 0 < ‖u‖ - ρ * p1bStep3_collarChi η ‖u‖ := by nlinarith [hchi.1, hchi.2]
      rw [hrn, norm_smul, Real.norm_of_nonneg (div_nonneg hrn_pos.le hpos.le),
        LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hpos.ne']
      nlinarith [hchi.1, hchi.2]
  · push Not at hle
    rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 (by simp only [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply]
    have hpos : 0 < ‖u‖ := by linarith
    have hchi := p1bStep3A_extChi_mem_Icc δ ‖u‖
    have hrn : (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ 0).1 =
        ((1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖) -
          ρ * (1 + p1bStep3A_extChi δ ‖u‖ * Λ * (1 - ‖u‖)) := by
      unfold p1bStep3A_extRadNorm2D p1bStep3A_extAmp; simp [Real.cos_zero]
    have hconv_ge : ‖u‖ ≤ (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ := by nlinarith [hchi.1, hchi.2]
    have hamp_le : 1 + p1bStep3A_extChi δ ‖u‖ * Λ * (1 - ‖u‖) ≤ 2 := by nlinarith [hchi.1, hchi.2]
    have hrn_pos : 0 < (p1bStep3A_extRadNorm2D δ ρ Λ sgn ‖u‖ 0).1 := by rw [hrn]; nlinarith
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn_pos.le hpos.le),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hpos.ne', hrn]
    have h1mu : 0 < 1 - ‖u‖ := by linarith
    by_cases hc0 : p1bStep3A_extChi δ ‖u‖ = 0
    · rw [hc0]; nlinarith
    · have hc_pos : 0 < p1bStep3A_extChi δ ‖u‖ := lt_of_le_of_ne hchi.1 (Ne.symm hc0)
      have hterm : 0 < ρ * (p1bStep3A_extChi δ ‖u‖ * Λ * (1 - ‖u‖)) := by positivity
      have hconv_le : (1 - p1bStep3A_extChi δ ‖u‖) * ‖u‖ + p1bStep3A_extChi δ ‖u‖ ≤ 1 := by nlinarith [hchi.1, hchi.2]
      nlinarith

set_option maxHeartbeats 2800000 in
/-- **Height-1 `extCollar` Lift of a Stage-5 Surface + Inner-Contracted Stage-6 Caps**:
Exposes `G₁.stage`'s exact `torusMap`, `hBase_desc`, `hTor_desc`, `extPolarCollarMap` outer collar,
and `coreSurface` coverage for `Φ '' r₅.surface.image`! -/
theorem fplus_lift_stage5_extCollar_height1
    {K : Set M}
    (r₅ : TowerStage .uncapped) (r₆ : r₅.Outlet → TowerStage .partiallyCapped)
    (h₆ : ∀ i₅, (r₆ i₅).Outlet → Tower)
    (hne : r₅.surface.sites.sites.Nonempty)
    (hadm : (Tower.attach r₅ (fun i₅ => Tower.attach (r₆ i₅) (h₆ i₅))).Admissible)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hT_W : (Tower.attach r₅ (fun i₅ => Tower.attach (r₆ i₅) (h₆ i₅))).support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_sub : (Tower.attach r₅ (fun i₅ => Tower.attach (r₆ i₅) (h₆ i₅))).interiorSupport ⊆ U_box)
    {η δ Λ : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r₅.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8) (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) :
    ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
      0 < ρ_max ∧ ρ_max < η / 32 ∧ IsCompact K_body ∧ K_body ⊆ U_box ∧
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
            b.map p = Φ (r₅.surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G₁ : SmoothModelGrope4D b 1)
            (e₅ : Fin G₁.stage.toThickened.genus ≃ r₅.surface.sites.sites)
            (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G₁.stage.baseMap (handleToEuc4 p) =
                Φ (r₅.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            (∀ (l : Fin G₁.stage.toThickened.genus) (z : Euc4),
              G₁.stage.torusMap l z =
                Φ (r₅.surface.chart (Prod.map (r₅.surface.sites.torusInclusion (e₅ l).1) id
                  (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn z)))) ∧
            SmoothModelGrope4D.bodyCarrier G₁ ⊆ Φ '' W ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G₁,
              y ∈ Φ '' K_body ∨
              ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = Φ (r₅.surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.capsCarrier G₁ ⊆ Φ '' K_body ∧
            SmoothModelGrope4D.openCapsCarrier G₁ ⊆ Φ '' K_body ∧
            Φ '' r₅.surface.image ⊆
              G₁.stage.toThickened.coreSurface ∪
                Φ '' (r₅.surface.attachingBoundary.chart ''
                  ({z : ℂ | 1 - ρ_base ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
  classical
  let h₅ : r₅.Outlet → Tower := fun i₅ => Tower.attach (r₆ i₅) (h₆ i₅)
  let _instO : Fintype r₅.Outlet := Fintype.ofFinite r₅.Outlet
  let _instS : Fintype r₅.surface.sites.sites := r₅.surface.sites.finite.fintype
  have hr₅_W : r₅.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h₅)).trans hT_W
  obtain ⟨U_c, ρ_side, hρside_pos, hUc_o, hUc_sub, hUc_int, hUc_disj, hUc_pw, hUc_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes hadm hWo hT_W hUbox_o hUbox_sub
  have hUc_disj_bdy : ∀ o', Disjoint (U_c o') (h₅ o').attachingBoundary.support := fun o' =>
    (hUc_disj o').mono_right ((hadm.entry o').framedCircle_image_eq ▸ ((r₅.tips o').trans r₅.nostrict))
  have hLift_c_spec : ∀ o : r₅.Outlet, FPlusPolarLiftCoreSpec (K := K) 0 (h₅ o) W (U_c o) Φ := fun o =>
    fplus_lift_oaiStage6_inner_coreAvoid (r₆ o) (h₆ o) hWo hΦ_cd hΦ_bij hΦ_inj
      ((Tower.stage (h₆ o)).trans ((Tower.child_subset h₅ o).trans hT_W))
      hW_K (hUc_o o) ((hUc_sub o).trans hUbox_W)
      ((Tower.stageInterior_subset (h₆ o)).trans (hUc_int o))
      (hUc_disj_bdy o)
  choose η_max_c hηc_pos _ hLift_c using hLift_c_spec
  choose δ_germ hδg_pos hδg_eq using fun o : r₅.Outlet => p1bStep3_sameBoundaryGerm_polar_eq (hadm.entry o)
  obtain ⟨e_r, U_surf, ρ_surf, ρ_tube, he_eq, hsurf_sub, htube_sub, hρsurf_pos, hρtube_pos, h2ρ_le, hSurf⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r₅.surface hne hWo hΦ_cd hΦ_bij hΦ_inj
      hr₅_W hW_K hη0 hη1 hη_sites hδ0 hδ_η hΛ0 hΛ2
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₅.surface hη0 hη1 hη_sites
  let K_s0 : Set complexTwoSpace := r₅.surface.chart ''
    ((r₅.surface.sites.planeInclusion '' (r₅.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
      ⋃ p ∈ r₅.surface.sites.sites, r₅.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs0_cpt : IsCompact K_s0 :=
    (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
      (r₅.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
  have hKs0_sub_U : K_s0 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h₅ (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf, hOsurf_o, hKs0_Osurf, hOsurf_cl_cpt, hOsurf_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs0_cpt hUbox_o hKs0_sub_U
  obtain ⟨ρ_Os, hρOs_pos, hρOs_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₅.surface hWo hr₅_W hKs_cpt hKs_sub hOsurf_o hKs0_Osurf
  let S_η : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube / 2) (insert (4 * ρ_Os) (insert (4 * ρ_side)
      ((Finset.univ.image fun o : r₅.Outlet => η_max_c o / 2) ∪
       (Finset.univ.image fun o : r₅.Outlet => δ_germ o / 2)))))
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
  have hηc_child : ∀ o : r₅.Outlet, η_c < η_max_c o := fun o => by
    have hle : η_c ≤ η_max_c o / 2 := Finset.min'_le S_η _ (by simp [S_η])
    linarith [hηc_pos o]
  have hηc_germ : ∀ o : r₅.Outlet, η_c < δ_germ o := fun o => by
    have hle : η_c ≤ δ_germ o / 2 := Finset.min'_le S_η _ (by simp [S_η])
    linarith [hδg_pos o]
  choose ρ_c K_c hρc_pos hKc_cpt hKc_sub hGc using fun o : r₅.Outlet =>
    hLift_c o hηc0 (hηc_child o)
  choose ρ_sep_b hρsb_pos hSep_b using fun o : r₅.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r₅.surface hWo hr₅_W (hKc_cpt o)
      ((hUc_disj o).mono (hKc_sub o) subset_union_left)
  let K_body : Set complexTwoSpace := closure O_surf ∪ ⋃ o : r₅.Outlet, K_c o
  have hKbody_cpt : IsCompact K_body := hOsurf_cl_cpt.union (isCompact_iUnion hKc_cpt)
  have hKbody_sub : K_body ⊆ U_box :=
    union_subset hOsurf_cl_sub (iUnion_subset fun o => (hKc_sub o).trans (hUc_sub o))
  let S_ρ : Finset ℝ :=
    insert ρ_surf (insert (η / 32) (insert (1 / (2 * Real.pi)) (insert (ρ_Os / 2)
      (insert (ρ_tube / 2) (insert (2 * ρ_side) (insert (8 * δ_pt) (insert (2 * η_c)
        ((Finset.univ.image fun o : r₅.Outlet => 8 * ρ_c o) ∪
         ((Finset.univ.image fun o : r₅.Outlet => ρ_sep_b o) ∪
          (Finset.univ.image fun o : r₅.Outlet => 2 * δ_germ o))))))))))
  let ρ_m0 : ℝ := S_ρ.min' (Finset.insert_nonempty _ _)
  have hρm0_pos : 0 < ρ_m0 := by
    dsimp only [ρ_m0]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_ρ, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, rfl⟩
    · exact hρsurf_pos
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · linarith [hρc_pos o]
    · exact hρsb_pos o
    · linarith [hδg_pos o]
  let ρ_max : ℝ := ρ_m0 / 2
  have hρmax_pos : 0 < ρ_max := half_pos hρm0_pos
  have hρmax_lt : ∀ x ∈ S_ρ, ρ_max < x := fun x hx => by
    have hle : ρ_m0 ≤ x := Finset.min'_le S_ρ x hx; dsimp only [ρ_max]; linarith
  refine ⟨ρ_max, K_body, hρmax_pos, hρmax_lt (η / 32) (by simp [S_ρ]), hKbody_cpt, hKbody_sub, ?_⟩
  intro ρ_base hρb0 hρb_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq
  have hρb_surf : ρ_base < ρ_surf := hρb_lt.trans (hρmax_lt ρ_surf (by simp [S_ρ]))
  have hρb_η : ρ_base < η / 32 := hρb_lt.trans (hρmax_lt (η / 32) (by simp [S_ρ]))
  have hρb_pi : ρ_base < 1 / (2 * Real.pi) := hρb_lt.trans (hρmax_lt (1 / (2 * Real.pi)) (by simp [S_ρ]))
  have hρb_Os : ρ_base < ρ_Os / 2 := hρb_lt.trans (hρmax_lt (ρ_Os / 2) (by simp [S_ρ]))
  have hρb_tube : ρ_base < ρ_tube / 2 := hρb_lt.trans (hρmax_lt (ρ_tube / 2) (by simp [S_ρ]))
  have hρb_side : ρ_base < 2 * ρ_side := hρb_lt.trans (hρmax_lt (2 * ρ_side) (by simp [S_ρ]))
  have hρb_pt : ρ_base < 8 * δ_pt := hρb_lt.trans (hρmax_lt (8 * δ_pt) (by simp [S_ρ]))
  have hρb_ηc : ρ_base < 2 * η_c := hρb_lt.trans (hρmax_lt (2 * η_c) (by simp [S_ρ]))
  have hρb_c : ∀ o : r₅.Outlet, ρ_base < 8 * ρ_c o := fun o =>
    hρb_lt.trans (hρmax_lt (8 * ρ_c o) (by simp [S_ρ]))
  have hρb_sb : ∀ o : r₅.Outlet, ρ_base < ρ_sep_b o := fun o =>
    hρb_lt.trans (hρmax_lt (ρ_sep_b o) (by simp [S_ρ]))
  have hρb_g : ∀ o : r₅.Outlet, ρ_base < 2 * δ_germ o := fun o =>
    hρb_lt.trans (hρmax_lt (2 * δ_germ o) (by simp [S_ρ]))
  obtain ⟨g, e, S, hG, hS_W, hS_tube, hS_twoZone, hS_torNorm, hS_basis, hS_torEq,
      ⟨η_col, hηcol0, hηcol_le, hS_col⟩, hBase_desc, hTor_desc⟩ :=
    hSurf ρ_base hρb0 hρb_surf hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  let ρ_tor : ℝ := ρ_base / 8
  let lam_tor : ℝ := 2 * Real.pi * ρ_tor
  have hρtor_pos : 0 < ρ_tor := by positivity
  have hρtor_rad : ρ_tor < (1 - η_c / 8) / 2 := by dsimp only [ρ_tor]; linarith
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
  let e₅ : Fin S.toThickened.genus ≃ r₅.surface.sites.sites := (finCongr hG).trans e
  let outOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → r₅.Outlet :=
    Sum.elim (fun l => ⟨(e₅ l, .first), Or.inl rfl⟩) (fun l => ⟨(e₅ l, .second), Or.inl rfl⟩)
  let sgnOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → ℝ :=
    Sum.elim (fun _ => sgn) (fun _ => -sgn)
  let bdyOf : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus → FramedDiskBoundary M K :=
    Sum.elim S.toThickened.basisA S.toThickened.basisB
  have houtOf_inj : Function.Injective outOf := by
    rintro (l₁ | l₁) (l₂ | l₂) hEq
    · exact congrArg Sum.inl (e₅.injective (congrArg (fun o : r₅.Outlet => o.1.1) hEq))
    · exact nomatch congrArg (fun o : r₅.Outlet => o.1.2) hEq
    · exact nomatch congrArg (fun o : r₅.Outlet => o.1.2) hEq
    · exact congrArg Sum.inr (e₅.injective (congrArg (fun o : r₅.Outlet => o.1.1) hEq))
  have hsgnOf : ∀ x, |sgnOf x| = 1 := by rintro (l | l); exact hsgn; simpa [sgnOf] using hsgn
  have hOutChart_eq : ∀ o : r₅.Outlet,
      (r₅.outletCircle o).chart = r₅.surface.chart ∘ r₅.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r₅.surface.outgoingBoundary_eq o.1, r₅.freeFactorUntwisted o.1 o.2]
  have hb_match : ∀ x (p : attachingRegion),
      (bdyOf x).map p = Φ ((h₅ (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p.1)))) := by
    rintro (l | l) p
    · have h1 := (hS_basis (l.cast hG) η_c hηc0 p).1
      rw [show (l.cast hG).cast hG.symm = l from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inl l)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρb_g (outOf (Sum.inl l))])
        hsgn hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inl]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, e₅, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
    · have h1 := (hS_basis (l.cast hG) η_c hηc0 p).2
      rw [show (l.cast hG).cast hG.symm = l from Fin.ext rfl] at h1
      have hg := hδg_eq (outOf (Sum.inr l)) hηc0 (hηc_germ _) hρtor_pos (by dsimp [ρ_tor]; linarith [hρb_g (outOf (Sum.inr l))])
        (by rwa [abs_neg]) hTWn_norm hTWn_snd p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)
      simp only [bdyOf, sgnOf, Sum.elim_inr]
      rw [h1, hg, hOutChart_eq _, Function.comp_apply]
      dsimp only [outOf, e₅, TW_n, lam_tor, ρ_tor]
      rw [p1bStep3_collarTwistEuc4_on_attaching hηc0 (by linarith) p]; rfl
  choose C_x hCx_W hCx_body hCx_caps hCx_open _ using fun x =>
    hGc (outOf x) ρ_tor hρtor_pos (by dsimp [ρ_tor]; linarith [hρb_c (outOf x)])
      hTWn_cd hTWn_bij hTWn_inj hTWn_norm hTWn_snd hTWn_id (hsgnOf x) (hb_match x)
  have hCol_props : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := outOf x
      let w_pol := p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))
      let t := (o.1.2.outletCoordinates w_pol).1
      let w := (o.1.2.outletCoordinates w_pol).2
      (h₅ o).attachingBoundary.chart w_pol = r₅.surface.chart (r₅.surface.sites.torusInclusion o.1.1.1 t, w) ∧
      t ∈ puncturedTorus ∧ ‖w‖ < ρ_side ∧ ‖w‖ ≤ ρ_Os ∧ ‖w‖ < ρ_tube ∧
      (o.1.2 = .first → 0 < w.re) ∧ (o.1.2 = .second → w.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor < ‖w‖) := by
    intro x p hge o w_pol t w
    let u_t : Euc2 := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).1
    let v_t : Euc2 := (euc4ToEuc2Prod (TW_n (handleToEuc4 p))).2
    have hu_lo : 1 - η_c / 8 ≤ ‖u_t‖ := by
      dsimp only [u_t]; rw [hTWn_norm]; simpa [handleToEuc4] using hge
    have hu_hi : ‖u_t‖ ≤ 1 := by
      dsimp only [u_t]; rw [hTWn_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hp2_le : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hv0 : |v_t 0| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 0).trans hp2_le]
    have hv1 : |v_t 1| ≤ 3 / 2 := by
      dsimp only [v_t]; rw [hTWn_snd]
      linarith [(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (handleToEuc4 p)).2 1).trans hp2_le]
    have hw_eq : w_pol = p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (euc2ProdToEuc4 (u_t, v_t)) := by
      simp [w_pol, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hout := p1bStep3_polarCollarMap_outlet_props hηc0 (by linarith) hρtor_pos (hsgnOf x)
      hρtor_rad hu_lo hu_hi hv0 hv1 o.1.2
    have hwnorm : ‖w‖ ≤ η_c / 8 + ρ_base / 4 := by
      dsimp only [w]; rw [hw_eq]; have h1 := hout.2.2.1; dsimp only [ρ_tor] at h1; linarith
    have hg := hδg_eq o hηc0 (hηc_germ o) hρtor_pos (by dsimp [ρ_tor]; linarith [hρb_g o])
      (hsgnOf x) hTWn_norm hTWn_snd p hge
    have hEq_ch : (h₅ o).attachingBoundary.chart w_pol = r₅.surface.chart (r₅.surface.sites.torusInclusion o.1.1.1 t, w) := by
      rw [hg, hOutChart_eq o, Function.comp_apply, HandleSites.outletChart, Function.comp_apply, rotateNormal_one]; rfl
    refine ⟨hEq_ch, ?_, by linarith, by linarith, by linarith,
      by dsimp [w]; rw [hw_eq]; exact hout.1, by dsimp [w]; rw [hw_eq]; exact hout.2.1, fun hlt => ?_⟩
    · dsimp only [t]; rw [hw_eq]
      exact hδpt o.1.2 _ _ (lt_of_le_of_lt hout.2.2.2 (by dsimp [ρ_tor]; linarith))
    · dsimp only [w]; rw [hw_eq]
      exact p1bStep3_polarCollarMap_exit_norm_gt hηc0 (by linarith) hρtor_pos (hsgnOf x)
        hρtor_rad hu_lo (by dsimp [u_t]; rw [hTWn_norm]; simpa [handleToEuc4] using hlt) hv1 o.1.2
  have hCol_in_Osurf : ∀ x (p : StandardHandle), 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ →
      (h₅ (outOf x)).attachingBoundary.chart
        (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))) ∈ O_surf := by
    intro x p hge
    obtain ⟨heq, ht, _, hOs, _, _, _, _⟩ := hCol_props x p hge
    rw [heq]
    exact hρOs_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(outOf x).1.1.1, (outOf x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
  have hChild_inter_stage : ∀ x, SmoothModelGrope4D.bodyCarrier (C_x x) ∩ S.toThickened.thickening = Set.range (bdyOf x).map := fun x =>
    inter_eq_left.mpr (by rcases x with l | l; exact S.toThickened.basisA_subset l; exact S.toThickened.basisB_subset l)
  have hChild_pw : Pairwise (fun x₁ x₂ => Disjoint (SmoothModelGrope4D.bodyCarrier (C_x x₁)) (SmoothModelGrope4D.bodyCarrier (C_x x₂))) := by
    rintro (l₁ | l₁) (l₂ | l₂) hne <;> exact S.toThickened.basis_pairwiseDisjoint hne
  have hChild_open_disj_S : ∀ x, Disjoint (SmoothModelGrope4D.openCapsCarrier (C_x x)) S.toThickened.thickening := by
    intro x; rw [Set.disjoint_left]; intro y hy_o hy_S
    rcases hCx_open x _ hy_o with ⟨z, hz, rfl⟩ | ⟨p, hge, hlt, rfl⟩
    · rcases hS_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube_sub ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r₅.surface.chart '' (r₅.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_base)) ⊆
          r₅.surface.chart '' (r₅.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep_b (outOf x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρb_sb (outOf x)])))
      exact Set.disjoint_left.mp (hSep_b (outOf x)) hz
        ((hΦ_inj (hUbox_W (hUc_sub _ (hKc_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · obtain ⟨heq, ht, _, _, htube, _, _, hexit⟩ := hCol_props x p hge
      rw [heq] at hy_S
      have hle := hS_torNorm (Sum.elim (fun l => l.cast hG) (fun l => l.cast hG) x) _ _ ht
        (by rcases x with l | l <;> exact hy_S) htube
      have hgt := hexit hlt; dsimp only [ρ_tor] at hgt; linarith
  have hChild_open_disj_one : ∀ x y_idx,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (C_x x)) (SmoothModelGrope4D.bodyCarrier (C_x y_idx)) := by
    intro x y_idx
    exact (hChild_open_disj_S x).mono_right
      (by rcases y_idx with l | l; exact S.toThickened.basisA_subset l; exact S.toThickened.basisB_subset l)
  let G₁ : SmoothModelGrope4D b 1 :=
    { stage := S
      childA := fun l => C_x (Sum.inl l)
      childB := fun l => C_x (Sum.inr l)
      childA_inter_stage := fun l => hChild_inter_stage (Sum.inl l)
      childB_inter_stage := fun l => hChild_inter_stage (Sum.inr l)
      child_body_pw := by rintro (l₁ | l₁) (l₂ | l₂) hne <;> exact hChild_pw hne
      child_openCaps_disj_body := by
        rintro (l | l) <;>
        exact Disjoint.union_right (Disjoint.union_right (hChild_open_disj_S _)
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inl k)))
          (disjoint_iUnion_right.mpr fun k => hChild_open_disj_one _ (Sum.inr k)) }
  have hS_zone_K : ∀ y ∈ S.toThickened.thickening, y ∈ Φ '' K_body ∨
      ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ (r₅.surface.attachingBoundary.chart (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p)))) := by
    intro y hy
    rcases hS_twoZone y hy with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | hcol
    · refine Or.inl ⟨_, Or.inl (subset_closure (hρOs_sub ⟨(s, w), ⟨hs, ?_⟩, rfl⟩)), rfl⟩
      exact closedBall_subset_closedBall (by linarith) hw
    · exact Or.inr hcol
  have hCx_in_K : ∀ x y, (y ∈ Φ '' K_c (outOf x) ∨
      ∃ p : StandardHandle, 1 - η_c / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ ((h₅ (outOf x)).attachingBoundary.chart
          (p1bStep3_polarCollarMap η_c ρ_tor (sgnOf x) (TW_n (handleToEuc4 p))))) →
      y ∈ Φ '' K_body := by
    rintro x y (⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩)
    · exact ⟨z, Or.inr (mem_iUnion.mpr ⟨outOf x, hz⟩), rfl⟩
    · exact ⟨_, Or.inl (subset_closure (hCol_in_Osurf x p hge)), rfl⟩
  have hCoreCov := fplus_extCollarStage_covers_oaiImage r₅.surface hΦ_cd.continuousOn hΦ_inj hr₅_W
    he_eq hsurf_sub htube_sub hη0 hη1 hη_sites hδ0 hδ_η hρb0 hρb_η (by linarith) hΛ0 hΛ2 hsgn S
    hTW_norm hTW_snd hb_eq hBase_desc hTor_desc
  refine ⟨G₁, e₅, η_col, hηcol0, hηcol_le, hS_col, fun l z => ?_, ?_, ?_, ?_, ?_, hCoreCov⟩
  · have hEq := hS_torEq (l.cast hG) z
    rw [show (l.cast hG).cast hG.symm = l from Fin.ext rfl] at hEq
    exact hEq
  · rintro y ((hyS | hyA) | hyB)
    · exact hS_W hyS
    · rcases mem_iUnion.mp hyA with ⟨l, hl⟩; exact hCx_W (Sum.inl l) hl
    · rcases mem_iUnion.mp hyB with ⟨l, hl⟩; exact hCx_W (Sum.inr l) hl
  · rintro y ((hyS | hyA) | hyB)
    · exact hS_zone_K y hyS
    · rcases mem_iUnion.mp hyA with ⟨l, hl⟩; exact hS_zone_K y (S.toThickened.basisA_subset l hl)
    · rcases mem_iUnion.mp hyB with ⟨l, hl⟩; exact hS_zone_K y (S.toThickened.basisB_subset l hl)
  · rintro y (hyA | hyB)
    · rcases mem_iUnion.mp hyA with ⟨l, hl⟩; exact hCx_in_K (Sum.inl l) y (hCx_caps (Sum.inl l) y hl)
    · rcases mem_iUnion.mp hyB with ⟨l, hl⟩; exact hCx_in_K (Sum.inr l) y (hCx_caps (Sum.inr l) y hl)
  · rintro y (hyA | hyB)
    · rcases mem_iUnion.mp hyA with ⟨l, hl⟩
      rcases hCx_open (Sum.inl l) y hl with h1 | ⟨p, hge, _, rfl⟩
      · exact hCx_in_K (Sum.inl l) y (Or.inl h1)
      · exact hCx_in_K (Sum.inl l) _ (Or.inr ⟨p, hge, rfl⟩)
    · rcases mem_iUnion.mp hyB with ⟨l, hl⟩
      rcases hCx_open (Sum.inr l) y hl with h1 | ⟨p, hge, _, rfl⟩
      · exact hCx_in_K (Sum.inr l) y (Or.inl h1)
      · exact hCx_in_K (Sum.inr l) _ (Or.inr ⟨p, hge, rfl⟩)

/-! ## Section 2 — Stage-4 Height-2 `extCollar` Grope Lift (`fplus_stage4_build_height2_grope`) -/

private lemma fplus_outletCircle_exists_annulus_diffeo
    (g : FramedCircle) {U : Set complexTwoSpace} (hUo : IsOpen U) (hgU : g.support ⊆ U) :
    ∃ ε_g : ℝ, 0 < ε_g ∧ ε_g < 1 / 4 ∧
      DiffeoOn g.chart (closedUnitAnnulus (1 - ε_g) ×ˢ ({(0 : ℂ)} : Set ℂ)) ∧
      g.chart '' (closedUnitAnnulus (1 - ε_g) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U := by
  obtain ⟨O_e, hOe_open, hatt_Oe, hOe_dif⟩ := g.diffeoOn.extends_to_open isCompact_attachingCircle
  have hOld_open : IsOpen (O_e ∩ g.chart ⁻¹' U) :=
    hOe_dif.cont.isOpen_inter_preimage hOe_open hUo
  have hatt_Old : attachingCircle ⊆ O_e ∩ g.chart ⁻¹' U := fun x hx =>
    ⟨hatt_Oe hx, hgU ⟨x, hx, rfl⟩⟩
  obtain ⟨ε₀, hε0_pos, hε0_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hOld_open hatt_Old
  let ε_g : ℝ := min (ε₀ / 2) (1 / 8)
  have hεg_pos : 0 < ε_g := lt_min (by positivity) (by norm_num)
  have hεg_4 : ε_g < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsub_Old : closedUnitAnnulus (1 - ε_g) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆ O_e ∩ g.chart ⁻¹' U := by
    rintro ⟨z, w⟩ ⟨⟨hz_lo, hz_hi⟩, hw⟩
    have hw0 : w = 0 := hw; subst hw0
    have hεle : ε_g ≤ ε₀ / 2 := min_le_left _ _
    exact hε0_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection z).val, 0),
      attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection z]
        rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one, abs_of_nonpos (by linarith)]
        linarith⟩)
  refine ⟨ε_g, hεg_pos, hεg_4, hOe_dif.mono (hsub_Old.trans inter_subset_left),
    fun _ ⟨x, hx, hEq⟩ => hEq ▸ (hsub_Old hx).2⟩

set_option maxHeartbeats 3200000 in
/-- **Stage-4 Height-2 `extCollar` Grope Lift (`fplus_stage4_build_height2_grope`)**:
Lifts `(r₄, r₅, r₆)` inside `U_box ⊆ W_amb` into `H₂ : SmoothModelGrope4D b₄ 2` with standardized
`extBasisModel4D` Stage-5 collars, exact `p1bStep3_oaiTorusPinchedMapSigned` Stage-5 torus maps,
full `coreSurface` coverage for `r₄` and all `r₅ i₄`, and inward collar regularity on every Stage-5
outlet `(r₅ i₄).outletCircle i₅`! -/
theorem fplus_stage4_build_height2_grope
    {K_obs : Set M}
    (r₄ : TowerStage .uncapped)
    (r₅ : r₄.Outlet → TowerStage .uncapped)
    (r₆ : ∀ i₄, (r₅ i₄).Outlet → TowerStage .partiallyCapped)
    (h₆ : ∀ i₄ i₅, (r₆ i₄ i₅).Outlet → Tower)
    (hne₄ : r₄.surface.sites.sites.Nonempty)
    (hne₅ : ∀ i₄, (r₅ i₄).surface.sites.sites.Nonempty)
    (h₄_adm : (Tower.attach r₄ (fun i₄ => Tower.attach (r₅ i₄) (fun i₅ => Tower.attach (r₆ i₄ i₅) (h₆ i₄ i₅)))).Admissible)
    {W_amb U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W_amb)
    (hΦ_bij : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W_amb)
    (hT4_W : (Tower.attach r₄ (fun i₄ => Tower.attach (r₅ i₄) (fun i₅ => Tower.attach (r₆ i₄ i₅) (h₆ i₄ i₅)))).support ⊆ W_amb)
    (hW_obs : Disjoint (Φ '' W_amb) K_obs)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W_amb)
    (hUbox_sub : (Tower.attach r₄ (fun i₄ => Tower.attach (r₅ i₄) (fun i₅ => Tower.attach (r₆ i₄ i₅) (h₆ i₄ i₅)))).interiorSupport ⊆ U_box)
    {η₄_cap ρ_cap : ℝ} (hη₄cap0 : 0 < η₄_cap) (hρcap0 : 0 < ρ_cap) :
    ∃ (η₄ δ₄ Λ₄ ρ₄ : ℝ) (b₄ : FramedDiskBoundary M K_obs) (H₂ : SmoothModelGrope4D b₄ 2)
      (e₄ : Fin H₂.stage.toThickened.genus ≃ r₄.surface.sites.sites)
      (δ_A Λ_A δ_B Λ_B : Fin H₂.stage.toThickened.genus → ℝ)
      (e₅A : ∀ j : Fin H₂.stage.toThickened.genus,
        Fin (H₂.childA j).stage.toThickened.genus ≃ (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface.sites.sites)
      (e₅B : ∀ j : Fin H₂.stage.toThickened.genus,
        Fin (H₂.childB j).stage.toThickened.genus ≃ (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface.sites.sites)
      (U_c4 : r₄.Outlet → Set complexTwoSpace),
      let K_r4_col : Set M :=
        Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ₄ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))
      let ρ_tor5 : ℝ := ρ₄ / 64
      0 < η₄ ∧ η₄ < 1 / 2 ∧ η₄ < η₄_cap ∧ δ₄ = η₄ / 8 ∧ Λ₄ = 1 / 4 ∧
      0 < ρ₄ ∧ ρ₄ < ρ_cap ∧ ρ₄ < δ₄ / 8 ∧ ρ_tor5 ≤ 1 / (16 * Real.pi) ∧
      (∀ i₄, IsOpen (U_c4 i₄) ∧ U_c4 i₄ ⊆ U_box ∧
        Disjoint (U_c4 i₄) r₄.surface.image ∧
        (r₅ i₄).surface.image \ (r₅ i₄).surface.attachingBoundary.support ⊆ U_c4 i₄) ∧
      Pairwise (fun i₄ i₄' => Disjoint (U_c4 i₄) (U_c4 i₄')) ∧
      (∀ j, 0 < δ_A j ∧ δ_A j ≤ 1 / 8 ∧ 0 < Λ_A j ∧ Λ_A j ≤ 1 / 2) ∧
      (∀ j, 0 < δ_B j ∧ δ_B j ≤ 1 / 8 ∧ 0 < Λ_B j ∧ Λ_B j ≤ 1 / 2) ∧
      (∀ j (p : StandardHandle), 1 - δ_A j / 4 ≤ ‖(p.1 : Euc2)‖ →
        (H₂.childA j).stage.baseMap (handleToEuc4 p) =
          H₂.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p)))) ∧
      (∀ j (p : StandardHandle), 1 - δ_B j / 4 ≤ ‖(p.1 : Euc2)‖ →
        (H₂.childB j).stage.baseMap (handleToEuc4 p) =
          H₂.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p)))) ∧
      (∀ j (l : Fin (H₂.childA j).stage.toThickened.genus) (z : Euc4),
        (H₂.childA j).stage.torusMap l z =
          Φ ((r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface.chart
            (Prod.map ((r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface.sites.torusInclusion (e₅A j l).1) id
              (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor5) ρ_tor5 1 z)))) ∧
      (∀ j (l : Fin (H₂.childB j).stage.toThickened.genus) (z : Euc4),
        (H₂.childB j).stage.torusMap l z =
          Φ ((r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface.chart
            (Prod.map ((r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface.sites.torusInclusion (e₅B j l).1) id
              (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor5) ρ_tor5 (-1) z)))) ∧
      H₂.carrier \ Set.range b₄.map ⊆ Φ '' W_amb \ K_r4_col ∧
      (∀ y ∈ H₂.carrier,
        y ∈ Φ '' U_box ∨
        ∃ p : StandardHandle, 1 - η₄ / 8 ≤ ‖(p.1 : Euc2)‖ ∧
          y = Φ (r₄.surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η₄ δ₄ ρ₄ Λ₄ 1 (handleToEuc4 p)))) ∧
      Φ '' r₄.surface.image ⊆ H₂.stage.toThickened.coreSurface ∪ K_r4_col ∧
      (∀ j, Φ '' (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface.image ⊆
        (H₂.childA j).stage.toThickened.coreSurface ∪ H₂.stage.toThickened.thickening) ∧
      (∀ j, Φ '' (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface.image ⊆
        (H₂.childB j).stage.toThickened.coreSurface ∪ H₂.stage.toThickened.thickening) ∧
      (∀ i₄ (i₅ : (r₅ i₄).Outlet),
        DiffeoOn ((r₅ i₄).outletCircle i₅).chart (closedUnitAnnulus (1 - 2 * ρ_tor5) ×ˢ ({(0 : ℂ)} : Set ℂ)) ∧
        ((r₅ i₄).outletCircle i₅).chart '' (closedUnitAnnulus (1 - 2 * ρ_tor5) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_c4 i₄) ∧
      (∀ i₄ (i₅ : (r₅ i₄).Outlet), ∀ z : ℂ, 1 - 2 * ρ_tor5 ≤ ‖z‖ → ‖z‖ < 1 →
        ((r₅ i₄).outletCircle i₅).chart (z, 0) ∉ (r₅ i₄).support) ∧
      (∀ i₄ (i₅ i₅' : (r₅ i₄).Outlet), i₅ ≠ i₅' →
        Disjoint
          (((r₅ i₄).outletCircle i₅).chart '' ({z : ℂ | 1 - 2 * ρ_tor5 ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))
          (((r₅ i₄).outletCircle i₅').chart '' ({z : ℂ | 1 - 2 * ρ_tor5 ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
  classical
  let h₄ : r₄.Outlet → Tower := fun i₄ => Tower.attach (r₅ i₄) (fun i₅ => Tower.attach (r₆ i₄ i₅) (h₆ i₄ i₅))
  let _instO4 : Fintype r₄.Outlet := Fintype.ofFinite r₄.Outlet
  let _instS4 : Fintype r₄.surface.sites.sites := r₄.surface.sites.finite.fintype
  have hr₄_W : r₄.surface.image ⊆ W_amb := (subset_union_left.trans (Tower.stage h₄)).trans hT4_W
  -- Step 1: Side-separated open child boxes `U_c4 i₄ ⊆ U_box` for `r₄`.
  obtain ⟨U_c4, ρ_side, hρside_pos, hUc4_o, hUc4_sub, hUc4_int, hUc4_disj, hUc4_pw, hUc4_side⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes h₄_adm hWo hT4_W hUbox_o hUbox_sub
  -- Step 2: Parameters `η₄, δ₄, Λ₄` for `r₄`, and uniform `η₅, δ₅, Λ₅` for all `r₅ i₄`.
  obtain ⟨η₄_raw, hη₄r0, hη₄r_half, hη₄r_sites⟩ := p1bStep3_sites_exists_eta r₄.surface.sites
  let η₄ : ℝ := min η₄_raw (η₄_cap / 2)
  have hη₄0 : 0 < η₄ := lt_min hη₄r0 (by positivity)
  have hη₄_half : η₄ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) hη₄r_half
  have hη₄_cap : η₄ < η₄_cap := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hη₄_sites : ∀ p ∈ r₄.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₄ := fun p hp =>
    lt_of_lt_of_le (hη₄r_sites p hp) (by linarith [min_le_left η₄_raw (η₄_cap / 2)])
  let δ₄ : ℝ := η₄ / 8
  let Λ₄ : ℝ := 1 / 4
  have hδ₄0 : 0 < δ₄ := by dsimp [δ₄]; positivity
  have hδ₄_η : δ₄ ≤ η₄ / 8 := le_rfl
  have hΛ₄0 : 0 < Λ₄ := by dsimp [Λ₄]; norm_num
  have hΛ₄2 : Λ₄ ≤ 1 / 2 := by dsimp [Λ₄]; norm_num
  obtain ⟨ρ_bdy4, hρbdy4_pos, hb4_build⟩ :=
    fplus_stage_polarBoundary r₄.surface hWo hΦ_cd hΦ_inj hr₄_W hW_obs hη₄0 hη₄_half
  obtain ⟨e_r4, U_surf4, ρ_surf4, ρ_tube4, he4_eq, hsurf4_sub, htube4_sub, hρsurf4_pos, hρtube4_pos, _, hSurf4⟩ :=
    p1bStep3A_oaiStage_to_smoothModelSurface_extCollar r₄.surface hne₄ hWo hΦ_cd hΦ_bij hΦ_inj
      hr₄_W hW_obs hη₄0 hη₄_half hη₄_sites hδ₄0 hδ₄_η hΛ₄0 hΛ₄2
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  obtain ⟨hKs4_cpt, hKs4_sub, hKs4_disj⟩ :=
    p1bStep3_oai_surface_innerCore_compact r₄.surface hη₄0 hη₄_half hη₄_sites
  let K_s40 : Set complexTwoSpace := r₄.surface.chart ''
    ((r₄.surface.sites.planeInclusion '' (r₄.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η₄ / 8)) ∪
      ⋃ p ∈ r₄.surface.sites.sites, r₄.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKs40_cpt : IsCompact K_s40 :=
    (hKs4_cpt.prod isCompact_singleton).image_of_continuousOn
      (r₄.surface.diffeoOn.cont.mono fun _ h => ⟨hKs4_sub h.1, h.2⟩)
  have hKs40_sub_U : K_s40 ⊆ U_box := by
    rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hUbox_sub (Tower.stageInterior_subset h₄ (Or.inl ⟨⟨s, hKs4_sub hs, rfl⟩,
      Set.disjoint_left.mp hKs4_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩))
  obtain ⟨O_surf4, hOsurf4_o, hKs40_Osurf, hOsurf4_cl_cpt, hOsurf4_cl_sub⟩ :=
    p1bStep3_compact_sub_open_closure hKs40_cpt hUbox_o hKs40_sub_U
  obtain ⟨ρ_Os4, hρOs4_pos, hρOs4_sub⟩ :=
    p1bStep3_oai_open_contains_surfaceSliceTube r₄.surface hWo hr₄_W hKs4_cpt hKs4_sub hOsurf4_o hKs40_Osurf
  -- Per-child `η₅`, germ radius `ε_g4`, Stage-5 outlet collar widths `δ_col5` & `ε_g5`:
  choose η₅_i hη₅i_pos hη₅i_half hη₅i_sites using fun i₄ : r₄.Outlet => p1bStep3_sites_exists_eta (r₅ i₄).surface.sites
  have hgerm4 : ∀ i₄ : r₄.Outlet,
      SameBoundaryGerm (r₅ i₄).surface.attachingBoundary.chart (r₄.outletCircle i₄).chart := fun i₄ => h₄_adm.entry i₄
  choose V_g4 hVg4_nhds hVg4_eq using fun i₄ => Filter.eventually_iff_exists_mem.mp (hgerm4 i₄)
  choose V_g4' hVg4'_o hVg4'_sub hVg4'_mem using fun i₄ => _root_.mem_nhdsSet_iff_exists.mp (hVg4_nhds i₄)
  choose ε_g4 hεg4_pos hεg4_thick using fun i₄ =>
    isCompact_attachingCircle.exists_thickening_subset_open (hVg4'_o i₄) (hVg4'_sub i₄)
  choose δ_col5 hδcol5_pos hδcol5_lt hδcol5_supp hδcol5_pw using fun i₄ : r₄.Outlet =>
    p1bStep3_stage5_outletCollar_props (r₅ i₄)
  have hOut5_in_Uc4 : ∀ i₄ (i₅ : (r₅ i₄).Outlet), ((r₅ i₄).outletCircle i₅).support ⊆ U_c4 i₄ := fun i₄ i₅ =>
    ((r₅ i₄).tips i₅).trans ((Tower.stageInterior_subset _).trans (hUc4_int i₄))
  choose ε_g5 hεg5_pos hεg5_lt hεg5_dif hεg5_in using fun (i₄ : r₄.Outlet) (i₅ : (r₅ i₄).Outlet) =>
    fplus_outletCircle_exists_annulus_diffeo ((r₅ i₄).outletCircle i₅) (hUc4_o i₄) (hOut5_in_Uc4 i₄ i₅)
  -- Uniform `η₅, δ₅, Λ₅` across all `r₅ i₄`:
  let S_η5 : Finset ℝ :=
    insert (1 / 4 : ℝ) (insert (ρ_tube4 / 2) (insert (4 * ρ_Os4) (insert (4 * ρ_side)
      ((Finset.univ.image η₅_i) ∪ (Finset.univ.image fun i₄ => 2 * ε_g4 i₄)))))
  let η₅ : ℝ := S_η5.min' (Finset.insert_nonempty _ _)
  have hη₅0 : 0 < η₅ := by
    dsimp only [η₅]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_η5, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨i₄, rfl⟩ | ⟨i₄, rfl⟩
    · norm_num
    · positivity
    · positivity
    · positivity
    · exact hη₅i_pos i₄
    · linarith [hεg4_pos i₄]
  have hη₅_4 : η₅ ≤ 1 / 4 := Finset.min'_le S_η5 _ (by simp [S_η5])
  have hη₅_tube : η₅ ≤ ρ_tube4 / 2 := Finset.min'_le S_η5 _ (by simp [S_η5])
  have hη₅_Os : η₅ ≤ 4 * ρ_Os4 := Finset.min'_le S_η5 _ (by simp [S_η5])
  have hη₅_side : η₅ ≤ 4 * ρ_side := Finset.min'_le S_η5 _ (by simp [S_η5])
  have hη₅_sites : ∀ i₄, ∀ p ∈ (r₅ i₄).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η₅ := fun i₄ p hp => by
    have hle : η₅ ≤ η₅_i i₄ := Finset.min'_le S_η5 _ (by simp [S_η5])
    linarith [hη₅i_sites i₄ p hp]
  have hη₅_g4 : ∀ i₄, η₅ / 8 < ε_g4 i₄ / 2 := fun i₄ => by
    have hle : η₅ ≤ 2 * ε_g4 i₄ := Finset.min'_le S_η5 _ (by simp [S_η5])
    linarith [hεg4_pos i₄]
  let δ₅ : ℝ := η₅ / 8
  let Λ₅ : ℝ := 1 / 4
  have hδ₅0 : 0 < δ₅ := by dsimp [δ₅]; positivity
  have hδ₅_η : δ₅ ≤ η₅ / 8 := le_rfl
  have hδ₅8 : δ₅ ≤ 1 / 8 := by dsimp [δ₅]; linarith
  have hΛ₅0 : 0 < Λ₅ := by dsimp [Λ₅]; norm_num
  have hΛ₅2 : Λ₅ ≤ 1 / 2 := by dsimp [Λ₅]; norm_num
  -- Step 3: Build height-1 `extCollar` lift factory for EVERY Stage-5 child `r₅ i₄` inside `U_c4 i₄`!
  choose ρ_c5 K_c5 hρc5_pos _ hKc5_cpt hKc5_sub hG5_build using fun i₄ : r₄.Outlet =>
    fplus_lift_stage5_extCollar_height1 (K := K_obs) (r₅ i₄) (r₆ i₄) (h₆ i₄) (hne₅ i₄) (h₄_adm.sub i₄)
      hWo hΦ_cd hΦ_bij hΦ_inj ((Tower.child_subset h₄ i₄).trans hT4_W) hW_obs
      (hUc4_o i₄) ((hUc4_sub i₄).trans hUbox_W) (hUc4_int i₄)
      hη₅0 (by linarith) (hη₅_sites i₄) hδ₅0 hδ₅_η hΛ₅0 hΛ₅2
  choose ρ_sep5 hρsep5_pos hSep5 using fun i₄ : r₄.Outlet =>
    p1bStep3_oai_compact_disj_surfaceTube r₄.surface hWo hr₄_W (hKc5_cpt i₄)
      ((hUc4_disj i₄).mono (hKc5_sub i₄) subset_union_left)
  -- Also separate `K_c5 i₄` from `r₄`'s outer collar `{1 - η₄ / 8 ≤ ‖z‖ ≤ 1} × {0}` (automatically inside `r₄.surface.image`!):
  -- Step 4: Pick `ρ₄ > 0` below ALL thresholds!
  let _inst5 : ∀ i₄, Fintype (r₅ i₄).Outlet := fun i₄ => Fintype.ofFinite _
  let S_ρ4 : Finset ℝ :=
    insert ρ_cap (insert ρ_bdy4 (insert ρ_surf4 (insert (η₄ / 32) (insert (δ₄ / 8)
      (insert (1 / (2 * Real.pi)) (insert (ρ_Os4 / 2) (insert (ρ_tube4 / 2)
        (insert (ρ_side / 2) (insert (8 * δ_pt)
          ((Finset.univ.image fun i₄ => 8 * ρ_c5 i₄) ∪
           ((Finset.univ.image fun i₄ => ρ_sep5 i₄) ∪
            ((Finset.univ.image fun i₄ => ε_g4 i₄) ∪
             ((Finset.univ.image fun i₄ => 16 * δ_col5 i₄) ∪
              (Finset.univ.biUnion fun i₄ : r₄.Outlet =>
                Finset.univ.image fun i₅ : (r₅ i₄).Outlet => 16 * ε_g5 i₄ i₅))))))))))))))
  let ρ₄_m : ℝ := S_ρ4.min' (Finset.insert_nonempty _ _)
  have hρ₄m_pos : 0 < ρ₄_m := by
    dsimp only [ρ₄_m]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_ρ4, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      ⟨i₄, rfl⟩ | ⟨i₄, rfl⟩ | ⟨i₄, rfl⟩ | ⟨i₄, rfl⟩ | ⟨i₄, i₅, rfl⟩
    · exact hρcap0
    · exact hρbdy4_pos
    · exact hρsurf4_pos
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · positivity
    · linarith [hρc5_pos i₄]
    · exact hρsep5_pos i₄
    · exact hεg4_pos i₄
    · linarith [hδcol5_pos i₄]
    · linarith [hεg5_pos i₄ i₅]
  let ρ₄ : ℝ := ρ₄_m / 2
  have hρ₄0 : 0 < ρ₄ := half_pos hρ₄m_pos
  have hρ₄_lt : ∀ x ∈ S_ρ4, ρ₄ < x := fun x hx => by
    have hle : ρ₄_m ≤ x := Finset.min'_le S_ρ4 x hx; dsimp only [ρ₄]; linarith
  have hρ₄_cap : ρ₄ < ρ_cap := hρ₄_lt ρ_cap (Finset.mem_insert_self _ _)
  have hρ₄_bdy : ρ₄ < ρ_bdy4 := hρ₄_lt ρ_bdy4 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hρ₄_surf : ρ₄ < ρ_surf4 := hρ₄_lt ρ_surf4 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hρ₄_η4 : ρ₄ < η₄ / 32 := hρ₄_lt (η₄ / 32) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hρ₄_δ4 : ρ₄ < δ₄ / 8 := hρ₄_lt (δ₄ / 8) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
  have hρ₄_pi : ρ₄ < 1 / (2 * Real.pi) := hρ₄_lt (1 / (2 * Real.pi)) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
  have hρ₄_Os : ρ₄ < ρ_Os4 / 2 := hρ₄_lt (ρ_Os4 / 2) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))
  have hρ₄_tube : ρ₄ < ρ_tube4 / 2 := hρ₄_lt (ρ_tube4 / 2) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))
  have hρ₄_side : ρ₄ < ρ_side / 2 := hρ₄_lt (ρ_side / 2) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))))))
  have hρ₄_pt : ρ₄ < 8 * δ_pt := hρ₄_lt (8 * δ_pt) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))))))
  have hρ₄_tail : ∀ x, x ∈ ((Finset.univ.image fun i₄ => 8 * ρ_c5 i₄) ∪
           ((Finset.univ.image fun i₄ => ρ_sep5 i₄) ∪
            ((Finset.univ.image fun i₄ => ε_g4 i₄) ∪
             ((Finset.univ.image fun i₄ => 16 * δ_col5 i₄) ∪
              (Finset.univ.biUnion fun i₄ : r₄.Outlet =>
                Finset.univ.image fun i₅ : (r₅ i₄).Outlet => 16 * ε_g5 i₄ i₅))))) → ρ₄ < x := fun x hx =>
    hρ₄_lt x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))))))))))
  have hρ₄_c5 : ∀ i₄, ρ₄ < 8 * ρ_c5 i₄ := fun i₄ =>
    hρ₄_tail _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₄)))
  have hρ₄_sep5 : ∀ i₄, ρ₄ < ρ_sep5 i₄ := fun i₄ =>
    hρ₄_tail _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₄))))
  have hρ₄_eg4 : ∀ i₄, ρ₄ < ε_g4 i₄ := fun i₄ =>
    hρ₄_tail _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₄)))))
  have hρ₄_dcol5 : ∀ i₄, ρ₄ < 16 * δ_col5 i₄ := fun i₄ =>
    hρ₄_tail _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₄))))))
  have hρ₄_eg5 : ∀ i₄ i₅, ρ₄ < 16 * ε_g5 i₄ i₅ := fun i₄ i₅ =>
    hρ₄_tail _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i₄, Finset.mem_univ i₄, Finset.mem_image_of_mem _ (Finset.mem_univ i₅)⟩)))))
  -- Step 5: Build `b₄` and `S₄` on `r₄`!
  obtain ⟨b₄, hb4_pol⟩ := hb4_build hρ₄0 hρ₄_bdy
  have hb4_ext : ∀ p : attachingRegion,
      b₄.map p = Φ (r₄.surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η₄ δ₄ ρ₄ Λ₄ 1 (id (handleToEuc4 p.1)))) := fun p => by
    rw [hb4_pol p]
    have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [id_eq, uniDual_extPolarCollarMap_eq_polar_on_sphere hη₄0 hδ₄0 hδ₄_η (by dsimp [δ₄]; linarith) hp1]
  obtain ⟨g₄, e₄_raw, S₄, hG₄, hS4_W, hS4_tube, hS4_twoZone, hS4_torNorm, hS4_basis, hS4_torEq,
      _, hBase4_desc, hTor4_desc⟩ :=
    hSurf4 ρ₄ hρ₄0 hρ₄_surf contDiff_id (fun _ => by rw [fderiv_id]; exact Function.bijective_id)
      Function.injective_id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (sgn := 1) (by norm_num) hb4_ext
  let e₄ : Fin S₄.toThickened.genus ≃ r₄.surface.sites.sites := (finCongr hG₄).trans e₄_raw
  let ρ_tor4 : ℝ := ρ₄ / 8
  let lam_tor4 : ℝ := 2 * Real.pi * ρ_tor4
  have hρtor4_pos : 0 < ρ_tor4 := by positivity
  have hρtor4_le : ρ_tor4 ≤ 1 / (16 * Real.pi) := by
    dsimp only [ρ_tor4]
    have h1 : (1 / (2 * Real.pi)) / 8 = 1 / (16 * Real.pi) := by ring
    linarith
  have hlam4_0 : 0 < lam_tor4 := by positivity
  have hlam4_1 : lam_tor4 ≤ 1 := by
    dsimp only [lam_tor4]
    have h1 : 2 * Real.pi * ρ_tor4 ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρtor4_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨hH4_cd, hH4_pos, hH4_per⟩ := p1bStep3_pinchBridgeLift_props hlam4_0 hlam4_1
  let TW_n4 : Euc4 → Euc4 := p1bStep3_collarTwistEuc4 η₅ (p1bStep3_pinchBridgeLift lam_tor4)
  obtain ⟨hTWn4_cd, hTWn4_bij, hTWn4_inj, hTWn4_norm, hTWn4_snd, hTWn4_id⟩ :=
    p1bStep3_collarTwistEuc4_props hη₅0 (by linarith) hH4_cd hH4_pos hH4_per
  -- Step 6: Build height-1 Stage-5 children `G₅ x` for `x : Fin g₄ ⊕ Fin g₄`!
  let out4 : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus → r₄.Outlet :=
    Sum.elim (fun j => ⟨(e₄ j, .first), Or.inl rfl⟩) (fun j => ⟨(e₄ j, .second), Or.inl rfl⟩)
  let sgn4 : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus → ℝ :=
    Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))
  let bdy4 : Fin S₄.toThickened.genus ⊕ Fin S₄.toThickened.genus → FramedDiskBoundary M K_obs :=
    Sum.elim S₄.toThickened.basisA S₄.toThickened.basisB
  have hout4_inj : Function.Injective out4 := by
    rintro (j₁ | j₁) (j₂ | j₂) hEq
    · exact congrArg Sum.inl (e₄.injective (congrArg (fun o : r₄.Outlet => o.1.1) hEq))
    · exact nomatch congrArg (fun o : r₄.Outlet => o.1.2) hEq
    · exact nomatch congrArg (fun o : r₄.Outlet => o.1.2) hEq
    · exact congrArg Sum.inr (e₄.injective (congrArg (fun o : r₄.Outlet => o.1.1) hEq))
  have hsgn4 : ∀ x, |sgn4 x| = 1 := by rintro (j | j) <;> simp [sgn4]
  have hOut4_eq : ∀ o : r₄.Outlet,
      (r₄.outletCircle o).chart = r₄.surface.chart ∘ r₄.surface.sites.outletChart o.1.1.1 o.1.2 1 := fun o => by
    rw [TowerStage.outletCircle, r₄.surface.outgoingBoundary_eq o.1, r₄.freeFactorUntwisted o.1 o.2]
  have hCol4_props : ∀ x (p : StandardHandle), 1 - η₅ / 8 ≤ ‖(p.1 : Euc2)‖ →
      let o := out4 x
      let w_pol := p1bStep3A_extPolarCollarMap η₅ δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW_n4 (handleToEuc4 p))
      let out := o.1.2.outletCoordinates w_pol
      (r₅ o).surface.attachingBoundary.chart w_pol =
        r₄.surface.chart (r₄.surface.sites.torusInclusion o.1.1.1 out.1, out.2) ∧
      out.1 ∈ puncturedTorus ∧ ‖out.2‖ < ρ_side ∧ ‖out.2‖ ≤ ρ_Os4 ∧ ‖out.2‖ < ρ_tube4 ∧
      (o.1.2 = .first → 0 < out.2.re) ∧ (o.1.2 = .second → out.2.re < 0) ∧
      (‖(p.1 : Euc2)‖ < 1 → ρ_tor4 < ‖out.2‖) := by
    intro x p hge o w_pol out
    have hu_lo : 1 - η₅ / 8 ≤ ‖(euc4ToEuc2Prod (TW_n4 (handleToEuc4 p))).1‖ := by
      rw [hTWn4_norm]; simpa [handleToEuc4] using hge
    have hu_hi : ‖(euc4ToEuc2Prod (TW_n4 (handleToEuc4 p))).1‖ ≤ 1 := by
      rw [hTWn4_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv_le : ‖(euc4ToEuc2Prod (TW_n4 (handleToEuc4 p))).2‖ ≤ 1 := by
      rw [hTWn4_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    have hp := uniDual_extPolarCollarMap_outlet_props hη₅0 (by linarith) hδ₅0 hδ₅_η hρtor4_pos hρtor4_le
      hΛ₅0 hΛ₅2 (hsgn4 x) o.1.2 hu_lo hu_hi hv_le
    have hw_thick : w_pol ∈ Metric.thickening (ε_g4 o) attachingCircle := by
      have hrad1 : ‖(radialDirection w_pol.1).val‖ = 1 := unitSphere.unit _
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection w_pol.1).val, 0),
        attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
      have hsub : w_pol.1 - (radialDirection w_pol.1).val = (‖w_pol.1‖ - 1) • (radialDirection w_pol.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection w_pol.1]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith [hp.2.2.2.2.1])]
      have h1 := hη₅_g4 o; have h2 := hρ₄_eg4 o
      dsimp only [ρ_tor4] at *; constructor <;> linarith [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1]
    have hEq_ch : (r₅ o).surface.attachingBoundary.chart w_pol =
        r₄.surface.chart (r₄.surface.sites.torusInclusion o.1.1.1 out.1, out.2) := by
      rw [hVg4_eq o w_pol (hVg4'_mem o (hεg4_thick o hw_thick)), hOut4_eq o, Function.comp_apply,
        HandleSites.outletChart, Function.comp_apply, rotateNormal_one]; rfl
    refine ⟨hEq_ch, hδpt o.1.2 _ _ (lt_of_le_of_lt hp.2.2.2.1 (by dsimp [ρ_tor4]; linarith)),
      by dsimp only [out, w_pol, o, ρ_tor4] at *; linarith [hp.2.2.1],
      by dsimp only [out, w_pol, o, ρ_tor4] at *; linarith [hp.2.2.1],
      by dsimp only [out, w_pol, o, ρ_tor4] at *; linarith [hp.2.2.1],
      hp.1, hp.2.1, fun hlt => hp.2.2.2.2.2.2.2 (by rw [hTWn4_norm]; simpa [handleToEuc4] using hlt)⟩
  have hb4_match : ∀ x (p : attachingRegion),
      (bdy4 x).map p = Φ ((r₅ (out4 x)).surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η₅ δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW_n4 (handleToEuc4 p.1)))) := by
    intro x p
    have hp1 : ‖(euc4ToEuc2Prod (TW_n4 (handleToEuc4 p.1))).1‖ = 1 := by
      rw [hTWn4_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    have hEq_ch := (hCol4_props x p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith)).1
    rw [uniDual_extPolarCollarMap_eq_polar_on_sphere hη₅0 hδ₅0 hδ₅_η hδ₅8 hp1] at hEq_ch ⊢
    rw [hEq_ch]; dsimp only [TW_n4]
    rw [p1bStep3_collarTwistEuc4_on_attaching hη₅0 (by linarith) p]
    rcases x with j | j
    · have h1 := (hS4_basis (j.cast hG₄) η₅ hη₅0 p).1
      rw [show (j.cast hG₄).cast hG₄.symm = j from Fin.ext rfl] at h1
      simpa [bdy4, out4, e₄, sgn4, HandleSites.outletChart, lam_tor4, ρ_tor4, Prod.map] using h1
    · have h1 := (hS4_basis (j.cast hG₄) η₅ hη₅0 p).2
      rw [show (j.cast hG₄).cast hG₄.symm = j from Fin.ext rfl] at h1
      simpa [bdy4, out4, e₄, sgn4, HandleSites.outletChart, lam_tor4, ρ_tor4, Prod.map] using h1
  choose G₅ e₅ η_col5 hηcol5_0 hηcol5_le hG5_col hG5_tor hG5_W hG5_body hG5_caps hG5_open hG5_cov using fun x =>
    hG5_build (out4 x) ρ_tor4 hρtor4_pos (by dsimp [ρ_tor4]; linarith [hρ₄_c5 (out4 x)])
      hTWn4_cd hTWn4_bij hTWn4_inj hTWn4_norm hTWn4_snd hTWn4_id (hsgn4 x) (hb4_match x)
  have hCol4_in_Osurf : ∀ x (p : StandardHandle), 1 - η₅ / 8 ≤ ‖(p.1 : Euc2)‖ →
      (r₅ (out4 x)).surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η₅ δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW_n4 (handleToEuc4 p))) ∈ O_surf4 := by
    intro x p hge
    obtain ⟨heq, ht, _, hOs, _, _, _, _⟩ := hCol4_props x p hge
    rw [heq]
    exact hρOs4_sub ⟨_, ⟨Or.inr (mem_iUnion₂.mpr ⟨(out4 x).1.1.1, (out4 x).1.1.2, _, ht, rfl⟩),
      mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
  have hCol4_pw_disj : ∀ x₁ x₂ (p₁ p₂ : StandardHandle), x₁ ≠ x₂ →
      1 - η₅ / 8 ≤ ‖(p₁.1 : Euc2)‖ → 1 - η₅ / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((r₅ (out4 x₁)).surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η₅ δ₅ ρ_tor4 Λ₅ (sgn4 x₁) (TW_n4 (handleToEuc4 p₁)))) ≠
        Φ ((r₅ (out4 x₂)).surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η₅ δ₅ ρ_tor4 Λ₅ (sgn4 x₂) (TW_n4 (handleToEuc4 p₂)))) := by
    intro x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
    obtain ⟨heq₁, ht₁, _, _, ht0₁, hpos₁, hneg₁, _⟩ := hCol4_props x₁ p₁ hge₁
    obtain ⟨heq₂, ht₂, _, _, ht0₂, hpos₂, hneg₂, _⟩ := hCol4_props x₂ p₂ hge₂
    have h1 := hΦ_inj (hUbox_W (hOsurf4_cl_sub (subset_closure (hCol4_in_Osurf x₁ p₁ hge₁))))
      (hUbox_W (hOsurf4_cl_sub (subset_closure (hCol4_in_Osurf x₂ p₂ hge₂)))) hEq
    rw [heq₁, heq₂] at h1
    have h1_src := (htube4_sub (show (r₄.surface.sites.torusInclusion (out4 x₁).1.1.1 _, _) ∈ U_surf4 ×ˢ Metric.ball (0 : ℂ) ρ_tube4 from
      ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x₁).1.1.2 _ ht₁), mem_ball_zero_iff.mpr ht0₁⟩)).1
    have h2_src := (htube4_sub (show (r₄.surface.sites.torusInclusion (out4 x₂).1.1.1 _, _) ∈ U_surf4 ×ˢ Metric.ball (0 : ℂ) ρ_tube4 from
      ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x₂).1.1.2 _ ht₂), mem_ball_zero_iff.mpr ht0₂⟩)).1
    have h2 := e_r4.injOn h1_src h2_src (by rw [congrFun he4_eq, congrFun he4_eq]; exact h1)
    have h3 := r₄.surface.sites.torusInclusion_eq (out4 x₁).1.1.2 (out4 x₂).1.1.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h2)
    have hf_ne : (out4 x₁).1.2 ≠ (out4 x₂).1.2 := fun hf =>
      hne' (hout4_inj (Subtype.ext (Prod.ext (Subtype.ext h3.1) hf)))
    cases hf1 : (out4 x₁).1.2 <;> cases hf2 : (out4 x₂).1.2
    · exact hf_ne (hf1.trans hf2.symm)
    · linarith [hpos₁ hf1, hneg₂ hf2, congrArg (fun q : r₄.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · linarith [hneg₁ hf1, hpos₂ hf2, congrArg (fun q : r₄.surface.sites.ambientSurface × ℂ => q.2.re) h2]
    · exact hf_ne (hf1.trans hf2.symm)
  have hKc5_disj_col4 : ∀ o₁ x₂ (p₂ : StandardHandle), o₁ ≠ out4 x₂ → 1 - η₅ / 8 ≤ ‖(p₂.1 : Euc2)‖ →
      Φ ((r₅ (out4 x₂)).surface.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η₅ δ₅ ρ_tor4 Λ₅ (sgn4 x₂) (TW_n4 (handleToEuc4 p₂)))) ∉ Φ '' U_c4 o₁ := by
    intro o₁ x₂ p₂ hne' hge₂ ⟨y, hy, hEq⟩
    have h1 := hΦ_inj (hUbox_W (hUc4_sub _ hy))
      (hUbox_W (hOsurf4_cl_sub (subset_closure (hCol4_in_Osurf x₂ p₂ hge₂)))) hEq
    obtain ⟨heq₂, ht₂, hside₂, _, _, hpos₂, hneg₂, _⟩ := hCol4_props x₂ p₂ hge₂
    rw [heq₂] at h1
    exact hUc4_side o₁ (out4 x₂) hne' _ _ ht₂ hside₂.le hpos₂ hneg₂ (h1 ▸ hy)
  -- Step 7: Assemble `H₂ : SmoothModelGrope4D b₄ 2`!
  have hChild5_inter : ∀ x, SmoothModelGrope4D.bodyCarrier (G₅ x) ∩ S₄.toThickened.thickening = Set.range (bdy4 x).map := by
    intro x
    apply Subset.antisymm _ (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G₅ x))
      (by rcases x with j | j; exact S₄.toThickened.basisA_subset j; exact S₄.toThickened.basisB_subset j))
    rintro y ⟨hy_b, hy_S⟩
    rcases hG5_body x y hy_b with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
    · exfalso
      rcases hS4_tube hy_S with ⟨z', hz', hEq⟩
      have hz'W : z' ∈ W_amb := by
        rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
        exact (htube4_sub ⟨hsurf4_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
      have hsub : r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ₄)) ⊆
          r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep5 (out4 x))) :=
        image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ₄_sep5 (out4 x)])))
      exact Set.disjoint_left.mp (hSep5 (out4 x)) hz
        ((hΦ_inj (hUbox_W (hUc4_sub _ (hKc5_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
    · by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exfalso
        obtain ⟨heq, ht, _, _, htube, _, _, hexit⟩ := hCol4_props x p hge
        rw [heq] at hy_S
        have hle := hS4_torNorm (Sum.elim (fun j => j.cast hG₄) (fun j => j.cast hG₄) x) _ _ ht
          (by rcases x with j | j <;> exact hy_S) htube
        have hgt := hexit hlt; dsimp only [ρ_tor4] at hgt; linarith
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hb4_match x ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩⟩
  have hChild5_pw : Pairwise (fun x₁ x₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G₅ x₁)) (SmoothModelGrope4D.bodyCarrier (G₅ x₂))) := by
    intro x₁ x₂ hne'; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rcases hG5_body x₁ y hy₁ with ⟨z₁, hz₁, rfl⟩ | ⟨p₁, hge₁, rfl⟩
    · rcases hG5_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc4_pw fun h => hne' (hout4_inj h)) (hKc5_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc4_sub _ (hKc5_sub _ hz₁))) (hUbox_W (hUc4_sub _ (hKc5_sub _ hz₂))) hEq.symm) ▸ hKc5_sub _ hz₂)
      · exact hKc5_disj_col4 (out4 x₁) x₂ p₂ (fun h => hne' (hout4_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc5_sub _ hz₁, rfl⟩)
    · rcases hG5_body x₂ _ hy₂ with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact hKc5_disj_col4 (out4 x₂) x₁ p₁ (fun h => hne'.symm (hout4_inj h)) hge₁ ⟨z₂, hKc5_sub _ hz₂, hEq⟩
      · exact hCol4_pw_disj x₁ x₂ p₁ p₂ hne' hge₁ hge₂ hEq
  have hChild5_open_disj_S4 : ∀ x, Disjoint (SmoothModelGrope4D.openCapsCarrier (G₅ x)) S₄.toThickened.thickening := by
    intro x; rw [Set.disjoint_left]; intro y hy_o hy_S
    rcases hG5_open x hy_o with ⟨z, hz, rfl⟩
    rcases hS4_tube hy_S with ⟨z', hz', hEq⟩
    have hz'W : z' ∈ W_amb := by
      rcases hz' with ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      exact (htube4_sub ⟨hsurf4_sub hs, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hw])⟩).2
    have hsub : r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ₄)) ⊆
        r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep5 (out4 x))) :=
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by linarith [hρ₄_sep5 (out4 x)])))
    exact Set.disjoint_left.mp (hSep5 (out4 x)) hz
      ((hΦ_inj (hUbox_W (hUc4_sub _ (hKc5_sub _ hz))) hz'W hEq.symm) ▸ hsub hz')
  have hChild5_open_disj_one : ∀ x y_idx,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G₅ x)) (SmoothModelGrope4D.bodyCarrier (G₅ y_idx)) := by
    intro x y_idx
    by_cases hxy : x = y_idx
    · rw [hxy]; exact p1bStep3_grope_openCaps_disj_body (G₅ y_idx)
    · rw [Set.disjoint_left]; intro y hy_o hy_b
      rcases hG5_open x hy_o with ⟨z₁, hz₁, rfl⟩
      rcases hG5_body y_idx _ hy_b with ⟨z₂, hz₂, hEq⟩ | ⟨p₂, hge₂, hEq⟩
      · exact Set.disjoint_left.mp (hUc4_pw fun h => hxy (hout4_inj h)) (hKc5_sub _ hz₁)
          ((hΦ_inj (hUbox_W (hUc4_sub _ (hKc5_sub _ hz₁))) (hUbox_W (hUc4_sub _ (hKc5_sub _ hz₂))) hEq.symm) ▸ hKc5_sub _ hz₂)
      · exact hKc5_disj_col4 (out4 x) y_idx p₂ (fun h => hxy (hout4_inj h)) hge₂ (hEq ▸ ⟨z₁, hKc5_sub _ hz₁, rfl⟩)
  let H₂ : SmoothModelGrope4D b₄ 2 :=
    { stage := S₄
      childA := fun j => G₅ (Sum.inl j)
      childB := fun j => G₅ (Sum.inr j)
      childA_inter_stage := fun j => hChild5_inter (Sum.inl j)
      childB_inter_stage := fun j => hChild5_inter (Sum.inr j)
      child_body_pw := by rintro (j₁ | j₁) (j₂ | j₂) hne <;> exact hChild5_pw hne
      child_openCaps_disj_body := by
        rintro (j | j) <;>
        exact Disjoint.union_right (Disjoint.union_right (hChild5_open_disj_S4 _)
          (disjoint_iUnion_right.mpr fun k => hChild5_open_disj_one _ (Sum.inl k)))
          (disjoint_iUnion_right.mpr fun k => hChild5_open_disj_one _ (Sum.inr k)) }
  -- Step 8: Exact `extBasisModel4D` Stage-5 collars, `K_r4_col` avoidance, and core coverage!
  let δ_A : Fin S₄.toThickened.genus → ℝ := fun j => 4 * η_col5 (Sum.inl j)
  let δ_B : Fin S₄.toThickened.genus → ℝ := fun j => 4 * η_col5 (Sum.inr j)
  let Λ_A : Fin S₄.toThickened.genus → ℝ := fun _ => Λ₅
  let Λ_B : Fin S₄.toThickened.genus → ℝ := fun _ => Λ₅
  have hExt_match : ∀ x (p : StandardHandle), 1 - η_col5 x ≤ ‖(p.1 : Euc2)‖ →
      (G₅ x).stage.baseMap (handleToEuc4 p) =
        S₄.torusMap (Sum.elim id id x) (extBasisModel4D (Sum.elim (fun _ => false) (fun _ => true) x)
          (collarLinMap Λ₅ (handleToEuc4 p))) := by
    intro x p hge
    have hge_d : 1 - δ₅ / 4 ≤ ‖(p.1 : Euc2)‖ := by linarith [hηcol5_le x]
    have hp_lo : 1 - δ₅ / 4 ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ := by simpa [handleToEuc4] using hge_d
    have hp_hi : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hv0 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 0| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |(euc4ToEuc2Prod (handleToEuc4 p)).2 1| ≤ 1 := by
      simpa [handleToEuc4] using (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    rw [hG5_col x p hge, (hCol4_props x p (by dsimp [δ₅] at hge_d; linarith)).1]
    rcases x with j | j
    · simp only [Sum.elim_inl, id_eq]
      have htor := hS4_torEq (j.cast hG₄) (extBasisModel4D false (collarLinMap Λ₅ (handleToEuc4 p)))
      rw [show (j.cast hG₄).cast hG₄.symm = j from Fin.ext rfl] at htor
      rw [htor, p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hη₅0 (by linarith) hδ₅0 hδ₅_η hδ₅8
        hρtor4_pos hρtor4_le hΛ₅0 hΛ₅2 (by norm_num : |(1 : ℝ)| = 1) false hp_lo hp_hi hv0 hv1]
      simp [out4, e₄, sgn4, TW_n4, lam_tor4, ρ_tor4]; rfl
    · simp only [Sum.elim_inr, id_eq]
      have htor := hS4_torEq (j.cast hG₄) (extBasisModel4D true (collarLinMap Λ₅ (handleToEuc4 p)))
      rw [show (j.cast hG₄).cast hG₄.symm = j from Fin.ext rfl] at htor
      rw [htor, p1bStep3A_oaiTorusPinchedMapSigned_extBasis_eq hη₅0 (by linarith) hδ₅0 hδ₅_η hδ₅8
        hρtor4_pos hρtor4_le hΛ₅0 hΛ₅2 (by norm_num : |(1 : ℝ)| = 1) true hp_lo hp_hi hv0 hv1]
      simp [out4, e₄, sgn4, TW_n4, lam_tor4, ρ_tor4]; rfl
  let K_r4_col : Set M :=
    Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ₄ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))
  have hKr4col_pd : ∀ z : ℂ, 1 - ρ₄ ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ r₄.surface.sites.puncturedDisk := fun z hlo hhi => by
    refine ⟨mem_closedUnitDisk_iff.mpr hhi, ?_⟩
    rw [HandleSites.puncturedPlane, r₄.surface.sites.remainingPlane_iff]
    intro p hp hmem
    have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
      change (-(p.radius⁻¹)) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
    rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
      ← div_eq_inv_mul, div_lt_one p.radius_pos] at hmem
    have h3 := norm_sub_norm_le z p.center
    linarith [hη₄_sites p hp, p.radius_pos]
  -- Every point of `H₂.carrier \ range b₄.map` lies in `Φ '' W_amb \ K_r4_col`, and `H₂.carrier`
  -- satisfies the clean two-zone localization (`Φ '' U_box` or `S₄`'s outer collar):
  have hH2_in_W : H₂.carrier \ Set.range b₄.map ⊆ Φ '' W_amb \ K_r4_col := by
    intro y ⟨hyC, hynb⟩
    have hy_not_Kr4 : y ∉ K_r4_col := by
      rintro ⟨_, ⟨⟨z_c, w0⟩, ⟨⟨hzc_lo, hzc_hi⟩, hw0⟩, rfl⟩, hEq_c⟩
      rw [mem_singleton_iff] at hw0; subst hw0
      have hzc_pd := hKr4col_pd z_c hzc_lo hzc_hi
      have hsrc_c := htube4_sub (show (r₄.surface.sites.planeInclusion z_c, (0 : ℂ)) ∈ U_surf4 ×ˢ Metric.ball (0 : ℂ) ρ_tube4 from
        ⟨hsurf4_sub (r₄.surface.sites.plane_mem_surface hzc_pd), mem_ball_self hρtube4_pos⟩)
      have hKc_not : ∀ x, ∀ z ∈ K_c5 (out4 x), Φ z ≠ Φ (r₄.surface.attachingBoundary.chart (z_c, 0)) := fun x z hz hEq => by
        have hch := hΦ_inj (hUbox_W (hUc4_sub _ (hKc5_sub _ hz))) hsrc_c.2 hEq
        have hmem_t : r₄.surface.attachingBoundary.chart (z_c, 0) ∈
            r₄.surface.chart '' (r₄.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_sep5 (out4 x))) := by
          rw [r₄.surface.attachingBoundary_eq]
          exact ⟨(r₄.surface.sites.planeInclusion z_c, 0),
            ⟨r₄.surface.sites.plane_mem_surface hzc_pd, mem_closedBall_self (by linarith [hρsep5_pos (out4 x)])⟩, rfl⟩
        exact Set.disjoint_left.mp (hSep5 (out4 x)) hz (hch ▸ hmem_t)
      have hCol_not : ∀ x (p : StandardHandle), 1 - η₅ / 8 ≤ ‖(p.1 : Euc2)‖ →
          Φ ((r₅ (out4 x)).surface.attachingBoundary.chart
            (p1bStep3A_extPolarCollarMap η₅ δ₅ ρ_tor4 Λ₅ (sgn4 x) (TW_n4 (handleToEuc4 p)))) ≠
          Φ (r₄.surface.attachingBoundary.chart (z_c, 0)) := fun x p hge hEq => by
        obtain ⟨heq, ht, _, _, ht0, hpos, hneg, _⟩ := hCol4_props x p hge
        have hch := hΦ_inj (hUbox_W (hOsurf4_cl_sub (subset_closure (hCol4_in_Osurf x p hge)))) hsrc_c.2 hEq
        rw [heq] at hch
        have hsrc_p := htube4_sub (show (r₄.surface.sites.torusInclusion (out4 x).1.1.1 _, _) ∈ U_surf4 ×ˢ Metric.ball (0 : ℂ) ρ_tube4 from
          ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface (out4 x).1.1.2 _ ht), mem_ball_zero_iff.mpr ht0⟩)
        have hpair := e_r4.injOn hsrc_p.1 hsrc_c.1 (by rw [congrFun he4_eq, congrFun he4_eq]; exact hch)
        have hw0 : ((out4 x).1.2.outletCoordinates _).2 = 0 := congrArg Prod.snd hpair
        cases hf : (out4 x).1.2
        · have := hpos hf; rw [hw0, Complex.zero_re] at this; linarith
        · have := hneg hf; rw [hw0, Complex.zero_re] at this; linarith
      rcases hyC with ((hyS4 | hyA) | hyB) | (hyCA | hyCB)
      · rw [S₄.thickening_eq] at hyS4
        rcases hyS4 with ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩ | htor
        · obtain ⟨u', _, hq_pd, hq_w, hbase_eq⟩ := hBase4_desc p hp_pb
          let q := p1bStep3A_extPolarCollarMap η₄ δ₄ ρ₄ Λ₄ 1 (handleToEuc4 (u', p.2))
          have hsrc_q := htube4_sub (show (r₄.surface.sites.planeInclusion q.1, q.2) ∈ U_surf4 ×ˢ Metric.ball (0 : ℂ) ρ_tube4 from
            ⟨hsurf4_sub (r₄.surface.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by
              simp only [id_eq] at hq_w; dsimp only [q] at *; linarith [hq_w, hρ₄_tube])⟩)
          have hch := hΦ_inj hsrc_q.2 hsrc_c.2 (hbase_eq.symm.trans hEq_c.symm)
          have hpair := e_r4.injOn hsrc_q.1 hsrc_c.1 (by rw [congrFun he4_eq, congrFun he4_eq]; exact hch)
          have hq1_eq : q.1 = z_c := r₄.surface.sites.diffeoOn_planeInclusion.injOn
            (r₄.surface.sites.puncturedDisk_subset_chart hq_pd)
            (r₄.surface.sites.puncturedDisk_subset_chart hzc_pd) (congrArg Prod.fst hpair)
          have hq2_zero : q.2 = 0 := congrArg Prod.snd hpair
          have hv0 : (p.2 : Euc2) = 0 := by
            have hre : q.2.re = 0 := by rw [hq2_zero]; rfl
            have him : q.2.im = 0 := by rw [hq2_zero]; rfl
            have hre_val : q.2.re = (ρ₄ / 8) * (p.2 : Euc2) 0 := by
              dsimp only [q]
              by_cases hle : ‖(euc4ToEuc2Prod (handleToEuc4 (u', p.2))).1‖ ≤ 1 - δ₄ / 2
              · rw [p1bStep3A_extPolarCollarMap_eq_polar hle]
                by_cases hle2 : ‖(euc4ToEuc2Prod (handleToEuc4 (u', p.2))).1‖ ≤ 1 - η₄ / 2
                · rw [p1bStep3_polarCollarMap_eq_inner hle2]; rfl
                · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle2)]; rfl
              · rw [p1bStep3A_extPolarCollarMap_eq_outer hη₄0 hδ₄0 hδ₄_η (by dsimp [δ₄]; linarith) (by linarith)]; rfl
            have hv1_bd : |(euc4ToEuc2Prod (handleToEuc4 (u', p.2))).2 1| ≤ 3 / 2 := by
              have h1 : |(p.2 : Euc2) 1| ≤ 1 := by
                simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
              simpa [handleToEuc4] using h1.trans (by norm_num)
            have hv0_1 : (p.2 : Euc2) 1 = 0 :=
              (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη₄0 hδ₄0 hρ₄0 hΛ₄0 hΛ₄2 (by norm_num)
                (by simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp u'.2]) hv1_bd).mp him
            ext i; fin_cases i
            · exact (mul_eq_zero.mp (hre_val.symm.trans hre)).resolve_left (by positivity)
            · exact hv0_1
          by_cases hu1 : ‖(u' : Euc2)‖ = 1
          · -- Wait: `p` is on `S₄.baseMap` with `q.1 = z_c`, `p.2 = 0`, `‖u'‖ = 1`: then `‖p.1‖ = 1`?
            -- Actually `u'` has `‖u'‖ = 1` → `q = extPolarCollarMap (u', 0)` → `‖q.1‖ = 1 - ρ₄`;
            -- check whether `p ∈ attachingRegion` via `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar`!
            -- Wait: on `puncturedDiscBase`, `‖u'‖ = 1` implies `S₄.baseMap (handleToEuc4 p) ∈ range b₄.map` directly!
            let pa : attachingRegion := ⟨(u', p.2), mem_sphere_zero_iff_norm.mpr hu1⟩
            apply hynb; refine ⟨pa, ?_⟩
            rw [hb4_ext pa, id_eq, r₄.surface.attachingBoundary_eq]; exact hbase_eq.symm
          · have hu_lt : ‖(u' : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u'.2) hu1
            have hlt := fplus_extPolarCollarMap_norm_lt_of_v0 hη₄0 hη₄_half hδ₄0 hδ₄_η hρ₄0 hρ₄_δ4 hΛ₄0 hΛ₄2 (sgn := 1) (by norm_num) hu_lt
            have hq_eq' : q = p1bStep3A_extPolarCollarMap η₄ δ₄ ρ₄ Λ₄ 1 (euc2ProdToEuc4 (u'.1, 0)) := by
              dsimp only [q, handleToEuc4]; rw [hv0]
            rw [← hq_eq', hq1_eq] at hlt; linarith
        · rcases mem_iUnion.mp htor with ⟨j, z, hz_mpt, rfl⟩
          obtain ⟨s_t, t, ht_pt, hw_le, htor_eq⟩ := hTor4_desc j z hz_mpt
          let w : ℂ := ⟨(ρ₄ / 8) * (torusThickInvV z) 0, 1 * ((ρ₄ / 8) * (torusThickInvV z) 1)⟩
          have hsrc_w := htube4_sub (show (r₄.surface.sites.torusInclusion s_t.1 t, w) ∈ U_surf4 ×ˢ Metric.ball (0 : ℂ) ρ_tube4 from
            ⟨hsurf4_sub (r₄.surface.sites.torus_mem_surface s_t.2 t ht_pt), mem_ball_zero_iff.mpr (by linarith)⟩)
          have hch := hΦ_inj hsrc_w.2 hsrc_c.2 (htor_eq.symm.trans hEq_c.symm)
          have hpair := e_r4.injOn hsrc_w.1 hsrc_c.1 (by rw [congrFun he4_eq, congrFun he4_eq]; exact hch)
          obtain ⟨x_u, hxu, hxb, _⟩ := r₄.surface.sites.exists_circle_coordinates s_t.2 hzc_pd.2 ht_pt (congrArg Prod.fst hpair).symm
          have h1 : ‖z_c‖ ≤ ‖s_t.1.center‖ + s_t.1.radius := by
            rw [hxb, ScaledDisk.parametrize]
            calc ‖s_t.1.center + s_t.1.radius • x_u‖ ≤ ‖s_t.1.center‖ + ‖s_t.1.radius • x_u‖ := norm_add_le _ _
              _ = ‖s_t.1.center‖ + s_t.1.radius := by
                rw [norm_smul, Real.norm_of_nonneg s_t.1.radius_pos.le, mem_unitCircleSet.mp hxu, mul_one]
          linarith [hη₄_sites s_t.1 s_t.2, s_t.1.radius_pos]
      · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
        rcases hG5_body (Sum.inl j) y hj with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
        · exact hKc_not (Sum.inl j) z hz hEq_c.symm
        · exact hCol_not (Sum.inl j) p hge hEq_c.symm
      · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
        rcases hG5_body (Sum.inr j) y hj with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
        · exact hKc_not (Sum.inr j) z hz hEq_c.symm
        · exact hCol_not (Sum.inr j) p hge hEq_c.symm
      · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
        rcases hG5_caps (Sum.inl j) hj with ⟨z, hz, rfl⟩
        exact hKc_not (Sum.inl j) z hz hEq_c.symm
      · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
        rcases hG5_caps (Sum.inr j) hj with ⟨z, hz, rfl⟩
        exact hKc_not (Sum.inr j) z hz hEq_c.symm
    refine ⟨?_, hy_not_Kr4⟩
    -- Membership in `Φ '' W_amb`:
    rcases hyC with ((hyS4 | hyA) | hyB) | (hyCA | hyCB)
    · exact hS4_W hyS4
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩; exact hG5_W (Sum.inl j) hj
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩; exact hG5_W (Sum.inr j) hj
    · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
      rcases hG5_caps (Sum.inl j) hj with ⟨z, hz, rfl⟩
      exact ⟨z, hUbox_W (hUc4_sub _ (hKc5_sub _ hz)), rfl⟩
    · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
      rcases hG5_caps (Sum.inr j) hj with ⟨z, hz, rfl⟩
      exact ⟨z, hUbox_W (hUc4_sub _ (hKc5_sub _ hz)), rfl⟩
  have hH2_twoZone : ∀ y ∈ H₂.carrier,
      y ∈ Φ '' U_box ∨
      ∃ p : StandardHandle, 1 - η₄ / 8 ≤ ‖(p.1 : Euc2)‖ ∧
        y = Φ (r₄.surface.attachingBoundary.chart
          (p1bStep3A_extPolarCollarMap η₄ δ₄ ρ₄ Λ₄ 1 (handleToEuc4 p))) := by
    intro y hyC
    rcases hyC with ((hyS4 | hyA) | hyB) | (hyCA | hyCB)
    · rcases hS4_twoZone y hyS4 with ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, rfl⟩ | ⟨p, hge, rfl⟩
      · exact Or.inl ⟨_, hOsurf4_cl_sub (subset_closure (hρOs4_sub ⟨(s, w), ⟨hs, closedBall_subset_closedBall (by linarith) hw⟩, rfl⟩)), rfl⟩
      · exact Or.inr ⟨p, hge, rfl⟩
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      rcases hG5_body (Sum.inl j) y hj with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact Or.inl ⟨z, hUc4_sub _ (hKc5_sub _ hz), rfl⟩
      · exact Or.inl ⟨_, hOsurf4_cl_sub (subset_closure (hCol4_in_Osurf (Sum.inl j) p hge)), rfl⟩
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      rcases hG5_body (Sum.inr j) y hj with ⟨z, hz, rfl⟩ | ⟨p, hge, rfl⟩
      · exact Or.inl ⟨z, hUc4_sub _ (hKc5_sub _ hz), rfl⟩
      · exact Or.inl ⟨_, hOsurf4_cl_sub (subset_closure (hCol4_in_Osurf (Sum.inr j) p hge)), rfl⟩
    · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩
      rcases hG5_caps (Sum.inl j) hj with ⟨z, hz, rfl⟩
      exact Or.inl ⟨z, hUc4_sub _ (hKc5_sub _ hz), rfl⟩
    · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩
      rcases hG5_caps (Sum.inr j) hj with ⟨z, hz, rfl⟩
      exact Or.inl ⟨z, hUc4_sub _ (hKc5_sub _ hz), rfl⟩
  -- Step 9: Package all conclusions!
  have hCov4 := fplus_extCollarStage_covers_oaiImage r₄.surface hΦ_cd.continuousOn hΦ_inj hr₄_W
    he4_eq hsurf4_sub htube4_sub hη₄0 hη₄_half hη₄_sites hδ₄0 hδ₄_η hρ₄0 hρ₄_η4 (by linarith) hΛ₄0 hΛ₄2 (by norm_num) S₄
    (fun _ => rfl) (fun _ => rfl) hb4_ext hBase4_desc hTor4_desc
  have hCov5 : ∀ x, Φ '' (r₅ (out4 x)).surface.image ⊆
      (G₅ x).stage.toThickened.coreSurface ∪ S₄.toThickened.thickening := fun x => by
    refine (hG5_cov x).trans (union_subset_union_right _ ?_)
    rintro _ ⟨_, ⟨⟨z, w0⟩, ⟨⟨hz_lo, hz_hi⟩, hw0⟩, rfl⟩, rfl⟩
    rw [mem_singleton_iff] at hw0; subst hw0
    have hzd : (z, (0 : ℂ)) ∈ Metric.thickening (ε_g4 (out4 x)) attachingCircle := by
      have hrad1 : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
      refine Metric.mem_thickening_iff.mpr ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
        rw [sub_smul, one_smul, scale_radialDirection z]
      rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
      have := hρ₄_eg4 (out4 x); dsimp only [ρ_tor4] at *; linarith
    rw [hVg4_eq (out4 x) (z, 0) (hVg4'_mem _ (hεg4_thick _ hzd)), hOut4_eq (out4 x), Function.comp_apply]
    obtain ⟨z_m, hz_m, hz_eq, _⟩ := fplus_outlet_innerBand_mem_thinTorus (Close3AStageThinOf.refl S₄)
      (Sum.elim id id x) r₄.surface (out4 x).1.1.1 hρtor4_pos hρtor4_le
      (fun z_e => by
        have h1 := hS4_torEq ((Sum.elim id id x).cast hG₄) z_e
        rw [show ((Sum.elim id id x).cast hG₄).cast hG₄.symm = Sum.elim id id x from Fin.ext rfl] at h1
        rw [h1]; rcases x with j | j <;> rfl)
      (out4 x).1.2 (by simpa [one_mul] using hz_lo) hz_hi
    rw [hz_eq, S₄.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨_, z_m, hz_m, rfl⟩)
  refine ⟨η₄, δ₄, Λ₄, ρ₄, b₄, H₂, e₄, δ_A, Λ_A, δ_B, Λ_B,
    fun j => e₅ (Sum.inl j), fun j => e₅ (Sum.inr j), U_c4,
    hη₄0, hη₄_half, hη₄_cap, rfl, rfl,
    hρ₄0, hρ₄_cap, hρ₄_δ4, by dsimp only [ρ_tor4] at hρtor4_le; linarith,
    fun i₄ => ⟨hUc4_o i₄, hUc4_sub i₄, (hUc4_disj i₄).mono_right subset_union_left,
      fun _ ⟨hx1, hx2⟩ => hUc4_int i₄ (Tower.stageInterior_subset _ (Or.inl ⟨hx1, hx2⟩))⟩, hUc4_pw,
    fun j => ⟨by dsimp [δ_A]; linarith [hηcol5_0 (Sum.inl j)], by dsimp [δ_A]; linarith [hηcol5_le (Sum.inl j)], hΛ₅0, hΛ₅2⟩,
    fun j => ⟨by dsimp [δ_B]; linarith [hηcol5_0 (Sum.inr j)], by dsimp [δ_B]; linarith [hηcol5_le (Sum.inr j)], hΛ₅0, hΛ₅2⟩,
    fun j p hge => hExt_match (Sum.inl j) p (by dsimp [δ_A] at hge; linarith),
    fun j p hge => hExt_match (Sum.inr j) p (by dsimp [δ_B] at hge; linarith),
    fun j l z => by
      change (G₅ (Sum.inl j)).stage.torusMap l z = _
      rw [hG5_tor (Sum.inl j) l z]
      have hρ : ρ_tor4 / 8 = ρ₄ / 64 := by dsimp only [ρ_tor4]; ring
      dsimp only [out4, sgn4, Sum.elim_inl]; rw [hρ]
      first | rfl | congr!,
    fun j l z => by
      change (G₅ (Sum.inr j)).stage.torusMap l z = _
      rw [hG5_tor (Sum.inr j) l z]
      have hρ : ρ_tor4 / 8 = ρ₄ / 64 := by dsimp only [ρ_tor4]; ring
      dsimp only [out4, sgn4, Sum.elim_inr]; rw [hρ]
      first | rfl | congr!,
    hH2_in_W, hH2_twoZone, hCov4, fun j => hCov5 (Sum.inl j), fun j => hCov5 (Sum.inr j),
    fun i₄ i₅ => ⟨(hεg5_dif i₄ i₅).mono (Set.prod_mono (by
      exact fun z (hz : 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ ∧ ‖z‖ ≤ 1) =>
        (show 1 - ε_g5 i₄ i₅ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 from ⟨by linarith [hρ₄_eg5 i₄ i₅], hz.2⟩)) Subset.rfl),
      (image_mono (Set.prod_mono (by
      exact fun z (hz : 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ ∧ ‖z‖ ≤ 1) =>
        (show 1 - ε_g5 i₄ i₅ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 from ⟨by linarith [hρ₄_eg5 i₄ i₅], hz.2⟩)) Subset.rfl)).trans (hεg5_in i₄ i₅)⟩,
    fun i₄ i₅ z hlo hlt => hδcol5_supp i₄ i₅ z 0 (by linarith [hρ₄_dcol5 i₄]) hlt (by rw [norm_zero]; exact (hδcol5_pos i₄).le),
    fun i₄ i₅ i₅' hne => (hδcol5_pw i₄ i₅ i₅' hne).mono
      (image_mono (Set.prod_mono (by
      exact fun z (hz : 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ ∧ ‖z‖ < 1) =>
        (show 1 - δ_col5 i₄ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 from ⟨by linarith [hρ₄_dcol5 i₄], hz.2.le⟩))
        (fun w (hw : w ∈ ({(0 : ℂ)} : Set ℂ)) => by rw [mem_singleton_iff.mp hw]; exact mem_closedBall_self (hδcol5_pos i₄).le)))
      (image_mono (Set.prod_mono (by
      exact fun z (hz : 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ ∧ ‖z‖ < 1) =>
        (show 1 - δ_col5 i₄ ≤ ‖z‖ ∧ ‖z‖ < 1 from ⟨by linarith [hρ₄_dcol5 i₄], hz.2⟩))
        (fun w (hw : w ∈ ({(0 : ℂ)} : Set ℂ)) => by rw [mem_singleton_iff.mp hw]; exact mem_closedBall_self (hδcol5_pos i₄).le)))⟩

end Stage4Height2Lift

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_extPolarCollarMap_norm_lt_of_v0
#print axioms Poincare4DModern.Core.fplus_lift_stage5_extCollar_height1
#print axioms Poincare4DModern.Core.fplus_stage4_build_height2_grope
